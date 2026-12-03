/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Reuter
-/
module

prelude
public import Lean.Compiler.LCNF.Internalize
public import Lean.Compiler.LCNF.PassManager
import Lean.Compiler.LCNF.MonoTypes
import Lean.Compiler.LCNF.BaseTypes
import Lean.Compiler.LCNF.Util
import Lean.Compiler.LCNF.Simp

public section

namespace Lean.Compiler.LCNF
/-!
# Flattening structure parameters of recursive functions

A loop compiles to a recursive function whose state is a tuple: a structure it only takes apart and
rebuilds for its next iteration.
```
def loop (n : UInt64) (a : Prod Body UInt64) : Prod Body UInt64 :=
  cases a | Prod.mk fst snd =>
    ...
    let _x.6 := Prod.mk ◾ ◾ _x.3 _x.5
    let _x.7 := loop n _x.6
```
Every iteration allocates the tuple, and a field that would otherwise be passed by value, such as a
scalar, is boxed into it. When a recursive function only takes such a parameter apart wherever it
can loop again, this pass gives it a worker taking the fields instead:
```
def loop._flat (n : UInt64) (fst : Body) (snd : UInt64) : Prod Body UInt64 :=
  let a := Prod.mk ◾ ◾ fst snd
  cases a | Prod.mk fst snd => ...
    let _x.7 := loop._flat n (proj[0] _x.6) (proj[1] _x.6)

def loop (n : UInt64) (a : Prod Body UInt64) : Prod Body UInt64 :=
  loop._flat n (proj[0] a) (proj[1] a)   -- inlined at its uses
```
The next `simp` resolves the `cases` and projections of the constructors, after which the tuples are
dead: the fields travel from iteration to iteration in their own representation. Where the function
uses the whole structure on a path that cannot loop again, such as a loop returning its state when
it ends, the worker's rebuilt structure is still used there, and `floatLetIn` moves its
construction into that path, so it is built once, when the loop ends.
-/

namespace FlattenParams

/-- The structure a parameter would be flattened into. -/
structure StructInfo where
  typeName : Name
  ctorName : Name
  /-- The number of the type's parameters, erased in the constructor's applications. -/
  numParams : Nat
  /-- The fields' mono types; an erased field, such as a proof, gets no parameter of its own. -/
  fieldTypes : Array Expr

/--
The structure a parameter of this type would be flattened into, if it is a non-recursive
structure that is not already represented by one of its fields.
-/
def structInfo? (type : Expr) : CoreM (Option StructInfo) := do
  let .const typeName _ := type.getAppFn | return none
  let some (.inductInfo { ctors := [ctorName], isRec := false, numIndices := 0, numParams, .. }) :=
    (← getEnv).find? typeName | return none
  -- The runtime represents these (`Thunk`, `Task`, ...) by objects other than constructors.
  if isRuntimeBuiltinType typeName then return none
  if (← hasTrivialStructure? typeName).isSome then return none
  let args := type.getAppArgs
  unless args.size == numParams do return none
  -- A constructor's type can mention constants this module cannot see (with the module system,
  -- ones imported only privately); such a structure is left alone.
  let some fieldTypes ← (try
      let ctorType ← getOtherDeclBaseType ctorName []
      some <$> (getParamTypes (← instantiateForall ctorType args)).mapM toMonoType
    catch _ => pure none) | return none
  if fieldTypes.all (· == erasedExpr) then return none
  return some { typeName, ctorName, numParams, fieldTypes }

/--
Whether running `code` can lead to another iteration: a call to a declaration of `block` (the
function, or another of its mutual block), a jump to or call of one of `looping` (the local join
points and functions that can), or passing such a local function on.
-/
partial def reachesLoop (block : NameSet) (looping : FVarIdSet) (code : Code .pure) : Bool :=
  match code with
  | .let decl k => loops decl.value || reachesLoop block looping k
  | .fun _ k | .jp _ k => reachesLoop block looping k
  | .jmp j args => looping.contains j || args.any isLooping
  | .cases c => c.alts.any fun alt => reachesLoop block looping alt.getCode
  | .return .. | .unreach .. => false
where
  isLooping (arg : Arg .pure) : Bool := match arg with
    | .fvar y => looping.contains y
    | _ => false
  loops (value : LetValue .pure) : Bool := match value with
    | .const n _ args => block.contains n || args.any isLooping
    | .fvar f args => looping.contains f || args.any isLooping
    | _ => false

/--
The local join points and functions declared in `code` whose bodies can lead to another iteration.
A body can only refer to join points and functions declared before it, so when one is visited,
`acc` holds every earlier one that loops.
-/
partial def loopingLocals (block : NameSet) (code : Code .pure) (acc : FVarIdSet := {}) :
    FVarIdSet :=
  match code with
  | .let _ k => loopingLocals block k acc
  | .fun decl k | .jp decl k =>
    let acc := loopingLocals block decl.value acc
    let acc := if reachesLoop block acc decl.value then acc.insert decl.fvarId else acc
    loopingLocals block k acc
  | .cases c => c.alts.foldl (fun acc alt => loopingLocals block alt.getCode acc) acc
  | .jmp .. | .return .. | .unreach .. => acc

structure UseCtx where
  self : Name
  block : NameSet
  looping : FVarIdSet
  /-- The parameter and its index. -/
  x : FVarId
  idx : Nat
  /--
  Whether the structure may be used whole where the code cannot loop again (see `boxesScalar`).
  -/
  allowExitUses : Bool

/--
Whether the parameter `x` is used in `code` only where flattening it saves work or costs nothing.
The state records whether `code` calls `self`. The allowed uses of `x` are:
- Wherever the code can loop again: the discriminant of a `cases`, the structure of a projection,
  and the argument `idx` of a call to `self`, which the worker passes as fields.
- On a path that cannot loop again, such as the one where a loop returns its state, any use if
  `allowExitUses`. The worker rebuilds the structure there, once.
- Inside a local function: only taking `x` apart, since where that function is called is not
  tracked.
-/
partial def usedWhereFlatteningPays (ctx : UseCtx) (code : Code .pure) (inFun := false) :
    StateT Bool CompilerM Bool := do
  let mentions (arg : Arg .pure) : Bool := match arg with
    | .fvar y => y == ctx.x
    | _ => false
  -- A use of `x` other than taking it apart, in `here`, which must not be able to loop again.
  let exitUse (here : Code .pure) : Bool :=
    ctx.allowExitUses && !inFun && !reachesLoop ctx.block ctx.looping here
  match code with
  | .let decl k =>
    let ok := match decl.value with
      | .proj .. | .erased | .lit .. => true
      | .const n _ args =>
        if n == ctx.self && ctx.idx < args.size then
          -- Passing `x` on unchanged in another position would rebuild it on every iteration.
          (args.mapIdx fun i a => i == ctx.idx || !mentions a).all id
        else
          !args.any mentions || exitUse code
      | .fvar f args => (f != ctx.x && !args.any mentions) || exitUse code
    if let .const n .. := decl.value then
      if n == ctx.self then set true
    if ok then usedWhereFlatteningPays ctx k inFun else return false
  | .fun decl k =>
    return (← usedWhereFlatteningPays ctx decl.value (inFun := true)) &&
      (← usedWhereFlatteningPays ctx k inFun)
  | .jp decl k =>
    return (← usedWhereFlatteningPays ctx decl.value inFun) &&
      (← usedWhereFlatteningPays ctx k inFun)
  | .cases c => c.alts.allM fun alt => usedWhereFlatteningPays ctx alt.getCode inFun
  | .jmp _ args => return !args.any mentions || exitUse code
  | .return y => return y != ctx.x || (ctx.allowExitUses && !inFun)
  | .unreach _ => return true

/--
Whether a value of mono type `type` is boxed in a heap object of its own when stored in a structure.
Updating such a field allocates on every iteration even where the runtime reuses the structure in
place, so flattening a structure holding one saves an allocation per iteration; otherwise a loop
whose state is uniquely owned may allocate nothing, and rebuilding the structure where the loop
ends would only add work.
-/
def boxesScalar (type : Expr) : Bool :=
  match type with
  | .const ``UInt64 _ | .const ``USize _ | .const ``Float _ | .const ``Float32 _ => true
  | _ => false

/--
Whether `arg` is a closed value: built only from literals and constants, so that `extractClosed`
computes it once instead of on every iteration.
-/
partial def isClosedArg (arg : Arg .pure) : CompilerM Bool := do
  match arg with
  | .erased | .type .. => return true
  | .fvar y =>
    match ← findLetValue? (pu := .pure) y with
    | some (.lit ..) | some .erased => return true
    | some (.const _ _ args) => args.allM isClosedArg
    | _ => return false

/--
Whether some call to `self` in `code` passes, as its argument `idx`, a structure built there with
`ctorName` from some value that is not closed. Only then does flattening save work: a parameter
passed on unchanged, such as an environment a loop reads from, would only be split into more
parameters, and a closed structure, such as the `(none, ())` state of a loop that can return
early, is built once by `extractClosed`, while flattening would rebuild it from the fields
wherever it is used whole.
-/
partial def rebuiltForSelf (self : Name) (idx : Nat) (ctorName : Name) (code : Code .pure) :
    CompilerM Bool := do
  match code with
  | .let decl k =>
    if let .const n _ args := decl.value then
      if n == self then
        if let some (.fvar y) := args[idx]? then
          if let some (.const c _ fields) ← findLetValue? (pu := .pure) y then
            if c == ctorName && !(← fields.allM isClosedArg) then return true
    rebuiltForSelf self idx ctorName k
  | .jp decl k | .fun decl k =>
    return (← rebuiltForSelf self idx ctorName decl.value) || (← rebuiltForSelf self idx ctorName k)
  | .cases c => c.alts.anyM fun alt => rebuiltForSelf self idx ctorName alt.getCode
  | .jmp .. | .return .. | .unreach .. => return false

structure Context where
  self : Name
  worker : Name
  idx : Nat
  info : StructInfo
  /-- The flattened parameter, and its type. -/
  x : FVarId
  xType : Expr
  /-- The worker's parameters for the fields, `none` for an erased field. -/
  fieldParams : Array (Option FVarId)

abbrev FlattenM := ReaderT Context CompilerM

/-- Projects the non-erased fields of `arg`, a value of the flattened structure, into new `let`s. -/
def projectFields (arg : Arg .pure) : FlattenM (Array (LetDecl .pure) × Array (Arg .pure)) := do
  let ctx ← read
  let kept := (ctx.info.fieldTypes.mapIdx fun i ty => (i, ty)).filter (·.2 != erasedExpr)
  match arg with
  | .fvar y =>
    let decls ← kept.mapM fun (i, _) => mkAuxLetDecl (.proj ctx.info.typeName i y)
    return (decls, decls.map (Arg.fvar ·.fvarId))
  | _ => return (#[], kept.map fun _ => .erased)

/-- The flattened structure, built from the worker's field parameters. -/
def rebuiltValue : FlattenM (LetValue .pure) := do
  let ctx ← read
  let fields := ctx.fieldParams.map fun p? => match p? with
    | some p => Arg.fvar p
    | none => .erased
  return .const ctx.info.ctorName [] ((Array.replicate ctx.info.numParams .erased) ++ fields)

/-- A new `let` rebuilding the flattened structure from the worker's field parameters. -/
def rebuild : FlattenM (LetDecl .pure) := do
  mkLetDecl (← mkFreshBinderName `_x) (← read).xType (← rebuiltValue)

/--
Rewrites `code`, the worker's body: full calls to `self` become calls to the worker passing the
fields, and each use of the flattened parameter other than taking it apart, which
`usedWhereFlatteningPays` only allows where the code cannot loop again, gets its own rebuilt
structure. The parameter itself is then only taken apart, so the structure rebuilt at the worker's
entry is dead once `simp` resolves the projections.
-/
partial def rewrite (code : Code .pure) : FlattenM (Code .pure) := do
  let ctx ← read
  let mentions (arg : Arg .pure) : Bool := match arg with
    | .fvar y => y == ctx.x
    | _ => false
  let substArgs (args : Array (Arg .pure)) (y : FVarId) : Array (Arg .pure) :=
    args.map fun a => if mentions a then .fvar y else a
  match code with
  | .let decl k =>
    match decl.value with
    | .const n us args =>
      if n == ctx.self && ctx.idx < args.size then
        let (projs, fields) ← projectFields args[ctx.idx]!
        let args := args[*...ctx.idx].toArray ++ fields ++ args[ctx.idx + 1...*].toArray
        let decl ← decl.updateValue (.const ctx.worker [] args)
        return projs.foldr (init := code.updateLet! decl (← rewrite k)) fun p c => .let p c
      else if args.any mentions then
        let r ← rebuild
        let decl ← decl.updateValue (.const n us (substArgs args r.fvarId))
        return .let r (code.updateLet! decl (← rewrite k))
      else
        return code.updateLet! decl (← rewrite k)
    | .fvar f args =>
      if args.any mentions then
        let r ← rebuild
        let decl ← decl.updateValue (.fvar f (substArgs args r.fvarId))
        return .let r (code.updateLet! decl (← rewrite k))
      else
        return code.updateLet! decl (← rewrite k)
    | _ => return code.updateLet! decl (← rewrite k)
  | .fun decl k | .jp decl k =>
    let decl ← decl.updateValue (← rewrite decl.value)
    return code.updateFun! decl (← rewrite k)
  | .cases c =>
    let alts ← c.alts.mapMonoM fun alt => return alt.updateCode (← rewrite alt.getCode)
    return code.updateAlts! alts
  | .jmp j args =>
    if args.any mentions then
      let r ← rebuild
      return .let r (.jmp j (substArgs args r.fvarId))
    else
      return code
  | .return y =>
    if y == ctx.x then
      let r ← rebuild
      return .let r (.return r.fvarId)
    else
      return code
  | .unreach .. => return code

end FlattenParams

open FlattenParams Internalize

/--
Flattens the first parameter of `decl` that qualifies (a further one in the pass's next round),
returning the worker and the wrapper, or `none`. `block` holds the names of the declarations
compiled together with `decl`, which may call each other.
-/
def Decl.flattenParams? (decl : Decl .pure) (block : NameSet) :
    CompilerM (Option (Decl .pure × Decl .pure)) := do
  let .code code := decl.value | return none
  let looping := loopingLocals block code
  for h : idx in *...decl.params.size do
    let p := decl.params[idx]
    let some info ← structInfo? p.type | continue
    -- Rebuilding the structure where it is used whole costs an allocation each time the loop ends,
    -- which only a per-iteration saving pays for.
    let allowExitUses := info.fieldTypes.any boxesScalar
    let useCtx := { self := decl.name, block, looping, x := p.fvarId, idx, allowExitUses }
    let (ok, recursive) ← (usedWhereFlatteningPays useCtx code).run false
    unless ok && recursive do continue
    unless ← rebuiltForSelf decl.name idx info.ctorName code do continue
    let worker := decl.name ++ `_flat
    trace[Compiler.flattenParams] "{decl.name}: flattening {p.binderName}"
    -- The worker takes the fields as parameters.
    let mut fieldParams := #[]
    let mut workerFieldParams := #[]
    for h : i in *...info.fieldTypes.size do
      let ty := info.fieldTypes[i]
      if ty == erasedExpr then
        fieldParams := fieldParams.push none
      else
        let fp ← mkParam (p.binderName.appendIndexAfter i) ty false
        fieldParams := fieldParams.push (some fp.fvarId)
        workerFieldParams := workerFieldParams.push fp
    let ctx := { self := decl.name, worker, idx, info, x := p.fvarId, xType := p.type, fieldParams }
    /- The worker rebuilds the structure at its entry, binding it to the parameter's own `FVarId`,
    so that the body, which only takes it apart there, needs no substitution; `simp` then resolves
    those projections and `cases` and the rebuilt structure is dead. -/
    let entry : LetDecl .pure := ⟨p.fvarId, p.binderName, p.type, ← rebuiltValue.run ctx⟩
    modifyLCtx fun lctx => lctx.addLetDecl entry
    let body ← (rewrite code).run ctx
    let params := decl.params[*...idx].toArray ++ workerFieldParams ++
      decl.params[idx + 1...*].toArray
    let type ← mkForallParams params (← code.inferType)
    let workerDecl := { decl with name := worker, levelParams := [], type, params,
                                  value := .code (.let entry body) }
    workerDecl.saveMono
    -- The wrapper: the original signature, projecting the fields for the worker.
    let wrapper : InternalizeM .pure (Decl .pure) := do
      let params ← decl.params.mapM internalizeParam
      let (projs, fields) ← (projectFields params[idx]!.toArg).run ctx
      let args := (params[*...idx].toArray.map (·.toArg)) ++ fields ++
        (params[idx + 1...*].toArray.map (·.toArg))
      let call ← mkAuxLetDecl (.const worker [] args)
      let body := projs.foldr (init := .let call (.return call.fvarId)) fun d c => .let d c
      let decl := { decl with params, value := .code body, inlineAttr? := some .inline,
                              recursive := false }
      decl.saveMono
      return decl
    return some (workerDecl, ← wrapper |>.run' {})
  return none

/--
The number of rounds of flattening. Each round flattens structures nested one level deeper, as
`do` notation nests the state of a loop over `n` variables `n - 1` levels deep.
-/
private def maxRounds : Nat := 12

def flattenParams : Pass where
  phase := .mono
  phaseOut := .mono
  name := `flattenParams
  run := fun decls => do
    unless (← getConfig).flattenParams do return decls
    let mut block : NameSet := decls.foldl (·.insert ·.name) {}
    let mut done := #[]
    let mut todo := decls
    /- A loop over several variables has a nested state, `(a, (b, c))`, whose inner structure only
    qualifies once `simp` has taken apart the one the worker rebuilds; so each round flattens a
    level and simplifies the new workers for the next. -/
    for _ in *...maxRounds do
      if todo.isEmpty then break
      let mut next := #[]
      for decl in todo do
        match ← decl.flattenParams? block with
        | some (worker, wrapper) =>
          done := done.push wrapper
          block := block.insert worker.name
          let worker ← worker.simp {}
          worker.saveMono
          next := next.push worker
        | none => done := done.push decl
      todo := next
    return done ++ todo

builtin_initialize
  registerTraceClass `Compiler.flattenParams (inherited := true)

end Lean.Compiler.LCNF
