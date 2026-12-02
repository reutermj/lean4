/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

prelude
public import Lean.Compiler.LCNF.Internalize
public import Lean.Compiler.LCNF.PassManager
import Lean.Compiler.LCNF.InferType
import Lean.Compiler.ExternAttr

public section

namespace Lean.Compiler.LCNF
/-!
# Hoisting loop-invariant calls out of recursive functions

A loop compiles to a recursive function, and a call in its condition runs on every iteration even
when its arguments never change, as in C's `for (i = 0; i < strlen(s); i++)`:
```
def loop (s : Array UInt8) (i : USize) : USize :=
  let n := strlen s
  let c := USize.decLt i n
  cases c | true => ... loop s i' ...
```
A parameter is invariant when every recursive call passes it back unchanged. A call at the start
of the body, before anything branches, whose arguments are invariant parameters runs with the same
arguments on every iteration, and on the first one as soon as the function is called. This pass
computes such calls once, in a wrapper, and passes their results to a worker:
```
def loop._hoist (s : Array UInt8) (i : USize) (n : USize) : USize :=
  let c := USize.decLt i n
  cases c | true => ... loop._hoist s i' n ...

def loop (s : Array UInt8) (i : USize) : USize :=   -- inlined at its uses
  let n := strlen s
  loop._hoist s i n
```
Since a hoisted call ran unconditionally on entry anyway, the program computes nothing it did not
before; it just computes it once.
-/

namespace HoistInvariants

/-- The indices of the parameters every call to `self` in `code` passes back unchanged. -/
partial def invariantParams (self : Name) (params : Array (Param .pure)) (code : Code .pure) :
    StateT (Array Bool) CompilerM Unit := do
  match code with
  | .let decl k =>
    if let .const n _ args := decl.value then
      if n == self then
        modify fun inv => inv.mapIdx fun i b =>
          b && match args[i]?, params[i]? with
            | some (.fvar x), some p => x == p.fvarId
            | _, _ => false
    invariantParams self params k
  | .jp decl k | .fun decl k =>
    invariantParams self params decl.value
    invariantParams self params k
  | .cases c => c.alts.forM fun alt => invariantParams self params alt.getCode
  | .jmp .. | .return .. | .unreach .. => return

/-- Whether `code` calls `self`. -/
partial def callsSelf (self : Name) (code : Code .pure) : Bool :=
  match code with
  | .let decl k => (match decl.value with | .const n .. => n == self | _ => false) || callsSelf self k
  | .jp decl k | .fun decl k => callsSelf self decl.value || callsSelf self k
  | .cases c => c.alts.any fun alt => callsSelf self alt.getCode
  | .jmp .. | .return .. | .unreach .. => false

/--
The calls at the start of `code`, before it branches, whose arguments are invariant (in `inv`),
literals bound there, or earlier such calls: worth computing once when they call a definition,
rather than a constructor or a primitive that compiles to an instruction or two. Also the literals,
which the wrapper binds again for the calls, as in `strnlen s 44`.
-/
partial def entryCalls (self : Name) (inv : FVarIdSet) (code : Code .pure) :
    CompilerM (Array (LetDecl .pure) × Array (LetDecl .pure)) := do
  let rec go (inv : FVarIdSet) (code : Code .pure) (lits acc : Array (LetDecl .pure)) :
      CompilerM (Array (LetDecl .pure) × Array (LetDecl .pure)) := do
    match code with
    | .let decl k =>
      if decl.value matches .lit _ then
        return ← go (inv.insert decl.fvarId) k (lits.push decl) acc
      if let .const f _ args := decl.value then
        -- A call with no variable argument is a closed term, computed once already.
        if f != self && args.any (· matches .fvar _) &&
            args.all (fun | .fvar x => inv.contains x | _ => true) && (← worthHoisting f) then
          return ← go (inv.insert decl.fvarId) k lits (acc.push decl)
      go inv k lits acc
    -- Declaring a local function or join point runs nothing.
    | .jp _ k | .fun _ k => go inv k lits acc
    | _ => return (lits, acc)
  go inv code #[] #[]
where
  worthHoisting (f : Name) : CompilerM Bool := do
    let env ← getEnv
    -- A specialization made for this module is not in the environment yet; it is a definition.
    match env.find? f with
    | some (.ctorInfo _) | some (.recInfo _) | some (.quotInfo _) => return false
    | _ => return !isExtern env f

structure Context where
  self : Name
  arity : Nat
  worker : Name
  /-- The worker's parameters for the hoisted values: in scope everywhere in its body, unlike the
  lets that computed them, which a join point declared before them cannot see. -/
  hoistedParams : Array (Param .pure)

/-- Makes calls to `self` call the worker, passing the hoisted values along. -/
partial def rewrite (ctx : Context) (code : Code .pure) : CompilerM (Code .pure) := do
  match code with
  | .let decl k =>
    if let .const n _ args := decl.value then
      -- A partial application, a closure, keeps calling the original, which computes the values.
      if n == ctx.self && args.size == ctx.arity then
        let decl ← decl.updateValue (.const ctx.worker [] (args ++ ctx.hoistedParams.map (.fvar ·.fvarId)))
        return code.updateLet! decl (← rewrite ctx k)
    return code.updateLet! decl (← rewrite ctx k)
  | .fun decl k | .jp decl k =>
    let decl ← decl.updateValue (← rewrite ctx decl.value)
    return code.updateFun! decl (← rewrite ctx k)
  | .cases c =>
    let alts ← c.alts.mapMonoM fun alt => return alt.updateCode (← rewrite ctx alt.getCode)
    return code.updateAlts! alts
  | .unreach .. | .jmp .. | .return .. => return code

/-- `code` with the lets of the variables in `values` binding the given values instead. -/
partial def rebind (values : Std.HashMap FVarId (LetValue .pure)) (code : Code .pure) :
    CompilerM (Code .pure) := do
  match code with
  | .let decl k =>
    let decl ← match values[decl.fvarId]? with
      | some v => decl.updateValue v
      | none => pure decl
    return code.updateLet! decl (← rebind values k)
  | .fun decl k | .jp decl k =>
    let decl ← decl.updateValue (← rebind values decl.value)
    return code.updateFun! decl (← rebind values k)
  | .cases c =>
    let alts ← c.alts.mapMonoM fun alt => return alt.updateCode (← rebind values alt.getCode)
    return code.updateAlts! alts
  | .unreach .. | .jmp .. | .return .. => return code

end HoistInvariants

open HoistInvariants Internalize

def Decl.hoistInvariants (decl : Decl .pure) : CompilerM (Array (Decl .pure)) := do
  let .code code := decl.value | return #[decl]
  unless (← getConfig).hoistInvariants do return #[decl]
  unless callsSelf decl.name code do return #[decl]
  let ((), invMask) ← (invariantParams decl.name decl.params code).run
    (Array.replicate decl.params.size true)
  let inv : FVarIdSet := decl.params.zip invMask |>.foldl (init := {}) fun s (p, b) =>
    if b then s.insert p.fvarId else s
  if inv.isEmpty then return #[decl]
  let (lits, hoisted) ← entryCalls decl.name inv code
  if hoisted.isEmpty then return #[decl]
  trace[Compiler.hoistInvariants] "{decl.name}: hoisting {hoisted.map (·.binderName)}"
  let worker := decl.name ++ `_hoist
  -- The worker: the hoisted values as parameters, which the lets that computed them now name.
  let newParams ← hoisted.mapM fun h => mkParam h.binderName h.type false
  let ctx := { self := decl.name, arity := decl.params.size, worker, hoistedParams := newParams }
  let body ← rewrite ctx code
  let body ← rebind ((hoisted.zip newParams).foldl (init := {}) fun m (h, p) =>
    m.insert h.fvarId (.fvar p.fvarId #[])) body
  let params := decl.params ++ newParams
  let type ← mkForallParams params (← body.inferType)
  let workerDecl := { decl with name := worker, levelParams := [], type, params, value := .code body }
  workerDecl.saveMono
  -- The wrapper: the original signature, computing the hoisted values for the worker.
  let wrapper : InternalizeM .pure (Decl .pure) := do
    let params ← decl.params.mapM internalizeParam
    -- The literals stay in the worker too, where its code may compare against them.
    let litLets ← lits.mapM fun l => do
      let d ← mkAuxLetDecl (← normLetValue l.value) l.binderName
      addFVarSubst l.fvarId d.fvarId
      return d
    let lets ← hoisted.mapM fun h => do
      let value ← normLetValue h.value
      let d ← mkAuxLetDecl value h.binderName
      addFVarSubst h.fvarId d.fvarId
      return d
    let call ← mkAuxLetDecl (.const worker [] (params.map (·.toArg) ++ lets.map (.fvar ·.fvarId)))
    let body := (litLets ++ lets).foldr (init := .let call (.return call.fvarId)) fun d c => .let d c
    let decl := { decl with params, value := .code body, inlineAttr? := some .inline,
                            recursive := false }
    decl.saveMono
    return decl
  return #[workerDecl, ← wrapper |>.run' {}]

def hoistInvariants : Pass where
  phase := .mono
  phaseOut := .mono
  name := `hoistInvariants
  run := fun decls => do
    decls.foldlM (init := #[]) fun decls decl => return decls ++ (← decl.hoistInvariants)

builtin_initialize
  registerTraceClass `Compiler.hoistInvariants (inherited := true)

end Lean.Compiler.LCNF
