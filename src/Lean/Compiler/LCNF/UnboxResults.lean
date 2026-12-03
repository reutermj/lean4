/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Reuter
-/
module

prelude
public import Lean.Compiler.LCNF.PassManager
import Lean.Compiler.LCNF.PhaseExt
import Lean.Compiler.LCNF.ToImpureType
import Lean.Compiler.LCNF.Util
import Lean.Compiler.ExportAttr
import Lean.Compiler.ExternAttr
import Lean.Compiler.InitAttr
import Lean.Compiler.MetaAttr

/-!
This pass makes functions return values of certain inductive types in two registers instead of
allocating a constructor object for them. It applies to types in which every constructor has at
most one field, and that field is an object, such as `Option`, `Except` and `EST.Out`, the result of
every `IO`, `CoreM` and `MetaM` action. The caller of such a function usually takes the result apart
right away:
```
let r := f x            -- allocates `EST.Out.ok a`
cases r
| EST.Out.ok => let a := proj[0] r; ...
```

The pass gives such a function the result type `res mask` (see `ImpureType.res`), a pair of the
tag and the field. The constructor applications the function returns, the join point parameters
that carry them to a `return`, and the results of calls to such functions get the same type.
Where a `res` reaches code that expects an object, `explicitBoxing` boxes or unboxes it. Closures
and the interpreter call the function's `_boxed` version.

A function keeps its object result if it returns an object that already existed, such as a field of
another object. Unboxing that object would make callers that need an object allocate a new one,
where they used to receive the existing one. The same holds for a function that only returns
objects that other calls returned. If it also returns `res` values, such objects are unboxed: a
`panic` on an unreachable path, for example, does not keep `whnf` from returning a `res`.
-/

namespace Lean.Compiler.LCNF

namespace UnboxResults

open ImpureType

/--
Returns the `res` type of the values of the inductive type `typeName`, if every constructor of the
type has at most one field and that field is an object.
-/
def computeResTypeOf? (typeName : Name) : CoreM (Option Expr) := do
  let some (.inductInfo { ctors, numIndices := 0, .. }) := (← getEnv).find? typeName
    | return none
  if ctors.length < 2 || isRuntimeBuiltinType typeName then return none
  -- The values of a type with computed fields are built by the constructors of `typeName._impl`,
  -- which also hold the computed fields.
  if (← getEnv).contains (typeName ++ `_impl) then return none
  -- The mask has a bit per constructor and is a `size_t` in C, which has 32 bits on some targets.
  if ctors.length > 32 then return none
  let mut mask := 0
  for ctorName in ctors do
    let some ⟨info, fields⟩ ← (try some <$> getCtorLayout ctorName catch _ => pure none)
      | return none
    if info.size > 1 || info.usize != 0 || info.ssize != 0 then return none
    if fields.any (· matches .spilled ..) then return none
    if info.size == 1 then mask := mask ||| (1 <<< info.cidx)
  if mask == 0 then return none
  return some (res mask)

structure State where
  /-- `computeResTypeOf?` of the types seen so far. -/
  resTypes : NameMap (Option Expr) := {}
  /-- The declarations by the names they are exported under, built when first needed. -/
  exports? : Option (NameMap Name) := none

abbrev M := StateRefT State CompilerM

/-- Returns the `res` type of the values of `typeName` (see `computeResTypeOf?`). -/
def resTypeOf? (typeName : Name) : M (Option Expr) := do
  if let some ty? := (← get).resTypes.find? typeName then return ty?
  let ty? ← computeResTypeOf? typeName
  modify fun s => { s with resTypes := s.resTypes.insert typeName ty? }
  return ty?

/-- Returns the `res` type of the values built by the constructor `ctorName`. -/
def ctorResType? (ctorName : Name) : M (Option Expr) := do
  let some (.ctorInfo { induct, .. }) := (← getEnv).find? ctorName | return none
  resTypeOf? induct

/-- Returns the result type of a declaration with `numParams` parameters and mono type `type`. -/
def resultType (type : Expr) (numParams : Nat) : Expr :=
  match numParams, type with
  | n + 1, .forallE _ _ b _ => resultType b n
  | _, type => type

/--
Returns the `res` type `decl` could return. This excludes constants, `main` and initialization
functions, which C code calls expecting an object. An exported function keeps an object result
under its exported name (see `emitExportWrapper`).
-/
def candidateResType? (decl : Decl .impure) : M (Option Expr) := do
  let .code _ := decl.value | return none
  if decl.params.isEmpty || decl.name == `main then return none
  unless decl.type == object || decl.type == tobject do return none
  let env ← getEnv
  if isExtern env decl.name then return none
  if hasInitAttr env decl.name || isIOUnitInitFn env decl.name then return none
  let some monoDecl ← getMonoDecl? decl.name | return none
  let .const typeName _ := (resultType monoDecl.type decl.params.size).getAppFn | return none
  resTypeOf? typeName

/-- Returns the declaration exported under the C name `cName`, if the environment can see one. -/
def exportedDecl? (cName : String) : M (Option Name) := do
  -- Built at most once per run, and only for code calling an `@[extern]` declaration.
  let exports ← match (← get).exports? with
    | some exports => pure exports
    | none =>
      let exports := getExportedDecls (← getEnv)
      modify fun s => { s with exports? := some exports }
      pure exports
  return exports.find? (.mkSimple cName)

/--
Returns whether `caller` may call `f` directly, that is, whether `checkMeta` would accept the
reference. The `@[extern]` declaration whose call is replaced does not ensure that `f`'s module is
imported in the phase `caller` runs in.
-/
def mayReference (env : Environment) (caller f : Name) : Bool :=
  match getIRPhases env f, getIRPhases env caller with
  | .all, _ => true
  | .runtime, .runtime => true
  | _, _ => false

/--
Redirects calls of `@[extern]` declarations to the exported Lean function implementing them, if it
returns a `res` value. Such a pair declares a function in a module imported by the one defining it,
as with `Lean.Meta.inferType`. Callers that can see the definition then receive the result in
registers. Other callers call the exported name, which boxes the result.
-/
partial def redirectExterns (caller : Name) (batch : NameSet) (code : Code .impure) :
    M (Code .impure) := do
  match code with
  | .let decl k =>
    let k ← redirectExterns caller batch k
    if let .fap g args := decl.value then
      if let some cName := getExternNameFor (← getEnv) `c g then
        if let some f ← exportedDecl? cName then
          if f != g && !batch.contains f && mayReference (← getEnv) caller f then
            if let some sig ← getImpureSignature? f then
              if isRes sig.type && sig.params.size == args.size then
                let decl ← decl.update sig.type (.fap f args)
                return code.updateLet! decl k
    return code.updateLet! decl k
  | .jp decl k =>
    let decl ← decl.updateValue (← redirectExterns caller batch decl.value)
    return code.updateFun! decl (← redirectExterns caller batch k)
  | .cases c =>
    let alts ← c.alts.mapMonoM fun alt =>
      return alt.updateCode (← redirectExterns caller batch alt.getCode)
    return code.updateAlts! alts
  | .sset (k := k) .. | .uset (k := k) .. | .oset (k := k) .. | .setTag (k := k) ..
  | .inc (k := k) .. | .dec (k := k) .. | .del (k := k) .. =>
    return code.updateCont! (← redirectExterns caller batch k)
  | .return .. | .jmp .. | .unreach .. => return code

/-- A use of a value, as far as it decides whether the value can be a `res`. -/
inductive Use where
  /-- Returned by the function. -/
  | ret
  /-- The discriminant of a `cases`, or projected from. -/
  | takenApart
  /-- Passed as argument `idx` of a jump to `jp`. -/
  | jmp (jp : FVarId) (idx : Nat)
  /-- Any other use, which needs an object. -/
  | other

/-- What `collect` gathers about a function body. -/
structure Info where
  /-- The uses of each variable. -/
  uses : Std.HashMap FVarId (Array Use) := {}
  /-- Constructor applications that could be `res` values, with their `res` types. -/
  ctors : Std.HashMap FVarId Expr := {}
  /-- Results of calls to functions returning `res` values. -/
  calls : Std.HashMap FVarId Expr := {}
  /-- Results of other calls, which return objects. -/
  objCalls : FVarIdSet := {}
  /-- Join point parameters of object type, by join point and index. -/
  jpParams : Array (FVarId × Nat × FVarId) := #[]
  /-- The arguments of the jumps to each join point. -/
  jumps : Std.HashMap FVarId (Array (Array (Arg .impure))) := {}
  /-- The returned variables. -/
  returns : Array FVarId := #[]

abbrev CollectM := ReaderT (Name → M (Option Expr)) (StateRefT Info M)

def addUse (x : FVarId) (use : Use) : CollectM Unit :=
  modify fun s => { s with uses := s.uses.alter x fun us? => some ((us?.getD #[]).push use) }

def addArgUses (args : Array (Arg .impure)) : CollectM Unit :=
  args.forM fun | .fvar x => addUse x .other | .erased => pure ()

/-- Collects `Info` about `code`. -/
partial def collect (code : Code .impure) : CollectM Unit := do
  match code with
  | .let decl k =>
    match decl.value with
    | .oproj _ x => addUse x .takenApart
    | .ctor info args =>
      addArgUses args
      if let some ty ← ctorResType? info.name then
        modify fun s => { s with ctors := s.ctors.insert decl.fvarId ty }
    | .fap f args =>
      addArgUses args
      if let some ty ← (← read) f then
        modify fun s => { s with calls := s.calls.insert decl.fvarId ty }
      else
        modify fun s => { s with objCalls := s.objCalls.insert decl.fvarId }
    | .pap _ args => addArgUses args
    | .fvar f args =>
      addUse f .other; addArgUses args
      modify fun s => { s with objCalls := s.objCalls.insert decl.fvarId }
    | .reuse x _ _ args => addUse x .other; addArgUses args
    | .uproj _ x | .sproj _ _ x | .reset _ x | .box _ x | .unbox x | .isShared x =>
      addUse x .other
    | .lit .. | .erased => pure ()
    collect k
  | .jp decl k =>
    for h : i in 0...decl.params.size do
      let p := decl.params[i]
      if p.type == object || p.type == tobject then
        modify fun s => { s with jpParams := s.jpParams.push (decl.fvarId, i, p.fvarId) }
    collect decl.value
    collect k
  | .jmp j args =>
    modify fun s => { s with jumps := s.jumps.alter j fun as? => some ((as?.getD #[]).push args) }
    for h : i in 0...args.size do
      if let .fvar x := args[i] then addUse x (.jmp j i)
  | .cases c =>
    addUse c.discr .takenApart
    c.alts.forM (collect ·.getCode)
  | .return x =>
    addUse x .ret
    modify fun s => { s with returns := s.returns.push x }
  | .unreach .. => pure ()
  | .sset x _ _ y _ k | .uset x _ y k =>
    addUse x .other; addUse y .other; collect k
  | .oset x _ y k =>
    addUse x .other; addArgUses #[y]; collect k
  | .setTag x _ k | .inc x _ _ _ k | .dec x _ _ _ _ k | .del x k =>
    addUse x .other; collect k

/--
Returns the values of `code` that become `res` values, with their types, and whether the function
can return a `res`, given that its result type is `result?`.

A constructor application or join point parameter becomes a `res` value if every use of it is one of
the following:
- it is returned,
- it is taken apart,
- it is passed to a join point parameter that becomes a `res` value.

A join point parameter also needs an argument that is a `res` value.
-/
def analyze (code : Code .impure) (result? : Option Expr) (callRes : Name → M (Option Expr)) :
    M (Std.HashMap FVarId Expr × Bool) := do
  let ((), info) ← (collect code).run callRes |>.run {}
  let mut cands : Std.HashMap FVarId Expr := info.ctors
  for (_, _, p) in info.jpParams do
    cands := cands.insert p erasedExpr
  let paramOf : Std.HashMap (FVarId × Nat) FVarId :=
    info.jpParams.foldl (init := {}) fun m (j, i, p) => m.insert (j, i) p
  let mut changed := true
  while changed do
    changed := false
    -- A join point parameter takes the `res` type of its arguments, which must agree.
    for (j, i, p) in info.jpParams do
      unless cands.contains p do continue
      let mut ty? : Option Expr := none
      let mut ok := true
      for args in info.jumps.getD j #[] do
        if let some (.fvar x) := args[i]? then
          let xTy? := info.calls[x]? <|> (cands[x]?.filter (· != erasedExpr))
          if let some xTy := xTy? then
            if ty?.any (· != xTy) then ok := false
            ty? := some xTy
      match ok, ty? with
      | true, some ty =>
        if cands[p]? != some ty then
          cands := cands.insert p ty
          changed := true
      | _, _ =>
        cands := cands.erase p
        changed := true
    -- Every use of a `res` value must accept one.
    for (x, ty) in cands.toList do
      if ty == erasedExpr then continue
      let ok := (info.uses.getD x #[]).all fun
        | .ret => result? == some ty
        | .takenApart => true
        | .jmp j i => (paramOf[(j, i)]? >>= (cands[·]?)) == some ty
        | .other => false
      unless ok do
        cands := cands.erase x
        changed := true
  let decided := cands.filter fun _ ty => ty != erasedExpr
  let resValues := info.calls.fold (init := decided) fun m x ty => m.insert x ty
  -- Unboxing an object another call returned costs only reference counting. Unboxing one that
  -- already existed, such as a field, makes callers that need an object allocate a new one.
  let returnsRes := result?.isSome &&
    info.returns.all (fun x => resValues[x]? == result? || info.objCalls.contains x) &&
    -- A function only passing on objects would unbox each one, for callers to box it again.
    info.returns.any (fun x => resValues[x]? == result?)
  return (resValues, returnsRes)

/-- Gives the `res` values of `code` their `res` types. -/
partial def retype (resValues : Std.HashMap FVarId Expr) (code : Code .impure) :
    CompilerM (Code .impure) := do
  match code with
  | .let decl k =>
    let decl ← match resValues[decl.fvarId]? with
      | some ty => decl.update ty decl.value
      | none => pure decl
    return code.updateLet! decl (← retype resValues k)
  | .jp decl k =>
    let params ← decl.params.mapM fun p =>
      match resValues[p.fvarId]? with
      | some ty => p.update ty
      | none => pure p
    let decl ← decl.update decl.type params (← retype resValues decl.value)
    return code.updateFun! decl (← retype resValues k)
  | .cases c =>
    let alts ← c.alts.mapMonoM fun alt => return alt.updateCode (← retype resValues alt.getCode)
    return code.updateAlts! alts
  | .sset (k := k) .. | .uset (k := k) .. | .oset (k := k) .. | .setTag (k := k) ..
  | .inc (k := k) .. | .dec (k := k) .. | .del (k := k) .. =>
    return code.updateCont! (← retype resValues k)
  | .return .. | .jmp .. | .unreach .. => return code

/--
Returns the `res` type `f` returns, given that `resDecls` are the functions of the current `batch`
that return `res` values.
-/
def callResType? (batch : NameSet) (resDecls : Std.HashMap Name Expr) (f : Name) :
    M (Option Expr) := do
  if let some ty := resDecls[f]? then return some ty
  if batch.contains f then return none
  return (← getImpureSignature? f).bind fun sig => (resMask? sig.type).map fun _ => sig.type

/--
Gives the results of calls to functions returning `res` values their `res` type. Reset/reuse and
boxing rely on these types even when the optimization is switched off, as such functions can come
from other modules.
-/
def typeCallResults (decls : Array (Decl .impure)) : M (Array (Decl .impure)) :=
  let batch : NameSet := decls.foldl (·.insert ·.name) {}
  decls.mapM fun decl => do
    let .code code := decl.value | return decl
    let ((), info) ← (collect code).run (callResType? batch {}) |>.run {}
    if info.calls.isEmpty then return decl
    let decl := { decl with value := .code (← retype info.calls code) }
    decl.saveImpure
    return decl

def run (decls : Array (Decl .impure)) : M (Array (Decl .impure)) := do
  let batch : NameSet := decls.foldl (·.insert ·.name) {}
  let decls ← decls.mapM fun decl => do
    let .code code := decl.value | return decl
    return { decl with value := .code (← redirectExterns decl.name batch code) }
  -- A function that could return a `res` keeps its object result if it would return an object that
  -- already existed. Whether it would can depend on what the other functions of `decls` return.
  let mut resDecls : Std.HashMap Name Expr := {}
  for decl in decls do
    if let some ty ← candidateResType? decl then
      resDecls := resDecls.insert decl.name ty
  let mut changed := true
  while changed do
    changed := false
    let current := resDecls
    for decl in decls do
      let some ty := current[decl.name]? | continue
      let .code code := decl.value | continue
      let (_, returnsRes) ← analyze code (some ty) (callResType? batch current)
      unless returnsRes do
        resDecls := resDecls.erase decl.name
        changed := true
  let final := resDecls
  decls.mapM fun decl => do
    let .code code := decl.value | return decl
    let result? := final[decl.name]?
    let (resValues, _) ← analyze code result? (callResType? batch final)
    if resValues.isEmpty && result?.isNone then return decl
    let code ← retype resValues code
    let decl := { decl with type := result?.getD decl.type, value := .code code }
    decl.saveImpure
    return decl

end UnboxResults

public def unboxResults : Pass where
  phase := .impure
  phaseOut := .impure
  name := `unboxResults
  run := fun decls => do
    if (← getConfig).unboxResults then
      UnboxResults.run decls |>.run' {}
    else
      UnboxResults.typeCallResults decls |>.run' {}

builtin_initialize
  registerTraceClass `Compiler.unboxResults (inherited := true)

end Lean.Compiler.LCNF
