/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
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

/-- The structure a parameter of this type would be flattened into: its constructor and fields'
types, if it is a non-recursive structure that is not already represented by one of its fields. -/
def structFields? (type : Expr) : CoreM (Option (Name × Nat × Array Expr)) := do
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
  if fieldTypes.isEmpty then return none
  return some (ctorName, numParams, fieldTypes)

/--
Whether running `code` can lead to a call to `self`: directly, through a local function that calls
it, or by jumping to one of `looping`, the join points that can.
-/
partial def reachesSelf (self : Name) (looping : FVarIdSet) (code : Code .pure) : Bool :=
  match code with
  | .let decl k =>
    (match decl.value with | .const n .. => n == self | _ => false) || reachesSelf self looping k
  | .fun decl k => reachesSelf self looping decl.value || reachesSelf self looping k
  | .jp _ k => reachesSelf self looping k
  | .jmp j _ => looping.contains j
  | .cases c => c.alts.any fun alt => reachesSelf self looping alt.getCode
  | .return .. | .unreach .. => false

/-- The join points declared in `code` whose bodies can lead to a call to `self`. -/
partial def loopingJps (self : Name) (code : Code .pure) (acc : FVarIdSet := {}) : FVarIdSet :=
  match code with
  | .let _ k => loopingJps self k acc
  | .fun decl k => loopingJps self k (loopingJps self decl.value acc)
  -- A join point's body can only jump to join points declared before it, so `acc` already holds
  -- every one it can reach.
  | .jp decl k =>
    let acc := loopingJps self decl.value acc
    let acc := if reachesSelf self acc decl.value then acc.insert decl.fvarId else acc
    loopingJps self k acc
  | .cases c => c.alts.foldl (fun acc alt => loopingJps self alt.getCode acc) acc
  | .jmp .. | .return .. | .unreach .. => acc

/--
Whether `x` is used in `code` only where flattening it saves work or costs nothing, and whether
`code` calls `self` at all. Where it loops, `x` may only be the discriminant of a `cases`, the
structure of a projection, or an argument of a call to `self` (which the worker rewrites). On a
path that cannot reach a call to `self`, such as the one where a loop returns its state, it may be
used in any way: the worker rebuilds it from its fields there, once, after the loop. Inside a local
function it may only be taken apart, since where that function is called is not tracked.
-/
partial def usedWhereFlatteningPays (self : Name) (looping : FVarIdSet) (x : FVarId)
    (code : Code .pure) (inFun := false) : StateT Bool CompilerM Bool := do
  let mentions (arg : Arg .pure) : Bool := match arg with
    | .fvar y => y == x
    | _ => false
  -- A use of `x` other than taking it apart, followed by `rest`.
  let exitUse (rest : Code .pure) : Bool := !inFun && !reachesSelf self looping rest
  match code with
  | .let decl k =>
    let ok := match decl.value with
      | .proj _ _ _ | .erased | .lit .. => true
      | .const n _ args =>
        if n == self then true
        else !args.any mentions || exitUse k
      | .fvar f args => (f != x && !args.any mentions) || exitUse k
    if let .const n .. := decl.value then
      if n == self then set true
    if ok then usedWhereFlatteningPays self looping x k inFun else return false
  | .fun decl k =>
    return (← usedWhereFlatteningPays self looping x decl.value (inFun := true)) &&
      (← usedWhereFlatteningPays self looping x k inFun)
  | .jp decl k =>
    return (← usedWhereFlatteningPays self looping x decl.value inFun) &&
      (← usedWhereFlatteningPays self looping x k inFun)
  | .cases c => c.alts.allM fun alt => usedWhereFlatteningPays self looping x alt.getCode inFun
  | .jmp j args => return !args.any mentions || (!inFun && !looping.contains j)
  | .return y => return y != x || !inFun
  | .unreach _ => return true

/--
Whether some call to `self` in `code` passes, as its argument `idx`, a structure built there with
`ctorName`. Only then does flattening save work: a parameter passed on unchanged, such as an
environment a loop reads from, would only be split into more parameters.
-/
partial def rebuiltForSelf (self : Name) (idx : Nat) (ctorName : Name) (code : Code .pure) :
    CompilerM Bool := do
  match code with
  | .let decl k =>
    if let .const n _ args := decl.value then
      if n == self then
        if let some (.fvar y) := args[idx]? then
          if let some (.const c _ _) ← findLetValue? (pu := .pure) y then
            if c == ctorName then return true
    rebuiltForSelf self idx ctorName k
  | .jp decl k | .fun decl k =>
    return (← rebuiltForSelf self idx ctorName decl.value) || (← rebuiltForSelf self idx ctorName k)
  | .cases c => c.alts.anyM fun alt => rebuiltForSelf self idx ctorName alt.getCode
  | .jmp .. | .return .. | .unreach .. => return false

structure Context where
  self : Name
  worker : Name
  /-- The index of the flattened parameter, its structure and its fields' types. -/
  idx : Nat
  typeName : Name
  fieldTypes : Array Expr

abbrev FlattenM := ReaderT Context CompilerM

/-- Projects the fields of `arg`, a value of the flattened structure, into new `let`s. -/
def projectFields (arg : Arg .pure) : FlattenM (Array (LetDecl .pure) × Array (Arg .pure)) := do
  let ctx ← read
  match arg with
  | .fvar y =>
    let decls ← ctx.fieldTypes.mapIdxM fun i ty => mkLetDecl `_flat ty (.proj ctx.typeName i y)
    return (decls, decls.map (Arg.fvar ·.fvarId))
  | _ => return (#[], ctx.fieldTypes.map fun _ => .erased)

/-- Rewrites full calls to `self` into calls to the worker, passing the fields. -/
partial def rewrite (code : Code .pure) : FlattenM (Code .pure) := do
  let ctx ← read
  match code with
  | .let decl k =>
    let .const n _ args := decl.value | return code.updateLet! decl (← rewrite k)
    unless n == ctx.self && ctx.idx < args.size do return code.updateLet! decl (← rewrite k)
    let (projs, fields) ← projectFields args[ctx.idx]!
    let args := args[*...ctx.idx].toArray ++ fields ++ args[ctx.idx + 1...*].toArray
    let decl ← decl.updateValue (.const ctx.worker [] args)
    return projs.foldr (init := code.updateLet! decl (← rewrite k)) fun p c => .let p c
  | .fun decl k | .jp decl k =>
    let decl ← decl.updateValue (← rewrite decl.value)
    return code.updateFun! decl (← rewrite k)
  | .cases c =>
    let alts ← c.alts.mapMonoM fun alt => return alt.updateCode (← rewrite alt.getCode)
    return code.updateAlts! alts
  | .unreach .. | .jmp .. | .return .. => return code

end FlattenParams

open FlattenParams Internalize

def Decl.flattenParams (decl : Decl .pure) : CompilerM (Array (Decl .pure)) := do
  let .code code := decl.value | return #[decl]
  -- The first parameter that qualifies; the pass flattens a further one in its next round.
  for h : idx in *...decl.params.size do
    let p := decl.params[idx]
    let some (ctorName, numParams, fieldTypes) ← structFields? p.type | continue
    let looping := loopingJps decl.name code
    let (ok, recursive) ← (usedWhereFlatteningPays decl.name looping p.fvarId code).run false
    unless ok && recursive do continue
    unless ← rebuiltForSelf decl.name idx ctorName code do continue
    let .const typeName _ := p.type.getAppFn | continue
    let worker := decl.name ++ `_flat
    trace[Compiler.flattenParams] "{decl.name}: flattening {p.binderName}"
    let ctx := { self := decl.name, worker, idx, typeName, fieldTypes }
    -- The worker: the fields as parameters, the structure rebuilt from them at entry.
    let fieldParams ← fieldTypes.mapIdxM fun i ty => mkParam (p.binderName.appendIndexAfter i) ty false
    let rebuilt : LetDecl .pure := ⟨p.fvarId, p.binderName, p.type,
      .const ctorName [] ((Array.replicate numParams .erased) ++ fieldParams.map (·.toArg))⟩
    modifyLCtx fun lctx => lctx.addLetDecl rebuilt
    let body ← (rewrite code).run ctx
    let params := decl.params[*...idx].toArray ++ fieldParams ++ decl.params[idx + 1...*].toArray
    let type ← mkForallParams params (← code.inferType)
    let workerDecl := { decl with name := worker, levelParams := [], type, params,
                                  value := .code (.let rebuilt body) }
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
    let wrapperDecl ← wrapper |>.run' {}
    return #[workerDecl, wrapperDecl]
  return #[decl]

/-- Rounds of flattening, each a structure deeper: enough for a loop over a dozen variables. -/
def maxRounds : Nat := 12

def flattenParams : Pass where
  phase := .mono
  phaseOut := .mono
  name := `flattenParams
  run := fun decls => do
    unless (← getConfig).flattenParams do return decls
    let mut done := #[]
    let mut todo := decls
    /- A loop over several variables has a nested state, `(a, (b, c))`, whose inner structure only
    qualifies once `simp` has taken apart the one the worker rebuilds; so each round flattens a
    level and simplifies the new workers for the next. -/
    for _ in *...maxRounds do
      if todo.isEmpty then break
      let mut next := #[]
      for decl in todo do
        match ← decl.flattenParams with
        | #[worker, wrapper] =>
          done := done.push wrapper
          let worker ← worker.simp {}
          worker.saveMono
          next := next.push worker
        | out => done := done ++ out
      todo := next
    return done ++ todo

builtin_initialize
  registerTraceClass `Compiler.flattenParams (inherited := true)

end Lean.Compiler.LCNF
