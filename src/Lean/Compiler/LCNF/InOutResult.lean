/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

prelude
public import Lean.Compiler.LCNF.PassManager
public import Lean.Compiler.LCNF.PublicDeclsExt
public import Lean.Compiler.LCNF.Types
import Lean.Compiler.LCNF.PhaseExt
import Lean.Compiler.ExternAttr
import Lean.Compiler.ExportAttr

public section

namespace Lean.Compiler.LCNF
open ImpureType
/-!
# Results returned in a parameter's storage

A loop over a large value passed by pointer returns its state, the updated value among it, as a
tuple: the callee copies the value into the tuple, and the caller copies it back out, though the
loop updated it where it was, in the parameter's storage. An "in-out" field of the result is
instead left in that storage: the callee leaves it out of the tuple, copying it into the parameter
only if it ended up elsewhere, and the caller reads it from the storage it passed.

Whether a function's result has such fields is part of how it is called, so it is decided here,
from the function's impure code, and recorded for callers in other modules.
-/

/-- Structs over this many bytes are passed by pointer (`usesRefABI`). -/
def byRefMinSize : Nat := 16

def isByRef (ty : Expr) : Bool :=
  match ty.struct? with
  | some (_, size) => size > byRefMinSize
  | none => false

/--
Whether calls to `sig` pass struct parameters over `byRefMinSize` bytes as pointers, which the
callee may write in place, and return such a result through a pointer `_ret` first: C would copy
them in and out on every call. Only for Lean functions with parameters: C code calls extern and
exported functions with their declared types, and the interpreter calls the boxed versions.
-/
def usesRefABI (env : Environment) (sig : Signature .impure) : Bool :=
  !sig.params.isEmpty && (getExternAttrData? env sig.name).isNone &&
    (getExportNameFor? env sig.name).isNone &&
    (isByRef sig.type || sig.params.any (isByRef ·.type))

/-- The in-out fields of a function's result: for each, the index of the parameter in whose
storage it is returned and the field's offset in the result. -/
structure InOutResult where
  name : Name
  fields : Array (Nat × Nat)
  deriving Inhabited

private abbrev inOutLt (a b : InOutResult) : Bool :=
  Name.quickLt a.name b.name

builtin_initialize inOutResultExt :
    PersistentEnvExtension InOutResult InOutResult (PHashMap Name InOutResult) ←
  registerPersistentEnvExtension {
    mkInitial := pure {}
    addImportedFn := fun _ => pure {}
    addEntryFn := fun s r => s.insert r.name r
    exportEntriesFnEx env s := Id.run do
      let all := s.foldl (init := #[]) (fun acc _ r => acc.push r) |>.qsort inOutLt
      let exported := all.filter (isDeclPublic env ·.name)
      return { exported, server := exported, «private» := all }
    asyncMode := .sync
  }

/-- The in-out fields of `declName`'s result, if it has any. -/
def getInOutResult? (env : Environment) (declName : Name) : Option InOutResult :=
  findExtEntry? env inOutResultExt declName
    (fun rs n => rs.binSearch { name := n, fields := #[] } inOutLt) (·.find? ·)

/-- The field writes `sset x _ offset v ty` of the struct `x` built right before `return x` in
`k`, as offset, type and value; `none` if `k` does anything else. -/
partial def returnedFields (x : FVarId) (k : Code .impure) (acc : Array (Nat × Expr × FVarId) := #[]) :
    Option (Array (Nat × Expr × FVarId)) :=
  match k with
  | .sset y _ offset v ty k => if y == x then returnedFields x k (acc.push (offset, ty, v)) else none
  | .return y => if y == x then some acc else none
  | _ => none

/--
The struct results `code` builds and returns at once, with their field writes; `none` if it
returns anything else. A call of `self` it returns is a jump back to its start (`EmitC`), which
returns nothing.
-/
partial def returnSites (self : Name) (code : Code .impure)
    (acc : Array (FVarId × Array (Nat × Expr × FVarId)) := #[]) :
    Option (Array (FVarId × Array (Nat × Expr × FVarId))) := do
  match code with
  | .let decl k =>
    if decl.value matches .ctor .. then
      if let some fields := returnedFields decl.fvarId k then
        return acc.push (decl.fvarId, fields)
    if let (.fap f _, .return y) := (decl.value, k) then
      if f == self && y == decl.fvarId then return acc
    returnSites self k acc
  | .jp decl k => returnSites self k (← returnSites self decl.value acc)
  | .del (k := k) .. | .dec (k := k) .. | .inc (k := k) .. | .setTag (k := k) ..
  | .sset (k := k) .. | .uset (k := k) .. | .oset (k := k) .. | .fun _ k _ => returnSites self k acc
  | .cases c => c.alts.foldlM (init := acc) fun acc alt => returnSites self alt.getCode acc
  | .return .. => none
  | .jmp .. | .unreach .. => return acc

/--
The in-out fields of `decl`'s result: for each parameter passed by pointer, in order, a field of
its type that every return writes, at the same offset, not taken by an earlier parameter.
-/
def inOutFields (env : Environment) (decl : Decl .impure) : Array (Nat × Nat) := Id.run do
  unless usesRefABI env decl.toSignature && isByRef decl.type do return #[]
  -- A field left in a parameter's storage would share the references in it.
  if decl.type.structObjs != 0 || decl.params.any (·.type.structObjs != 0) then return #[]
  let .code code := decl.value | return #[]
  let some sites := returnSites decl.name code | return #[]
  if sites.isEmpty then return #[]
  let mut taken : Array Nat := #[]
  let mut result := #[]
  for h : j in *...decl.params.size do
    let p := decl.params[j]
    unless isByRef p.type do continue
    let candidates := sites[0]!.2.filterMap fun (off, ty, _) =>
      if ty == p.type && !taken.contains off then some off else none
    let common := candidates.filter fun off =>
      sites.all fun (_, fields) => fields.any fun (o, ty, _) => o == off && ty == p.type
    if let some off := common[0]? then
      taken := taken.push off
      result := result.push (j, off)
  return result

/-- Records the in-out fields of each declaration's result (`inOutFields`). -/
def inOutResult : Pass where
  phase := .impure
  phaseOut := .impure
  name := `inOutResult
  run := fun decls => do
    for decl in decls do
      let fields := inOutFields (← getEnv) decl
      unless fields.isEmpty do
        modifyEnv fun env => inOutResultExt.addEntry env { name := decl.name, fields }
    return decls

end Lean.Compiler.LCNF
