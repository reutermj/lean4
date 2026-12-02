/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

prelude
public import Lean.Compiler.LCNF.PassManager
public import Lean.Compiler.LCNF.ToImpureType

public section

namespace Lean.Compiler.LCNF
/-!
# Element access on `[unboxed_array]`s

An `[unboxed_array]` `S` is the bytes of its elements, and its `data` field an `Array` copied from
them where it is used. Reading or writing one element through the field,
```
let d := proj[0] s;  let x := Array.getInternal ◾ d i ◾
let d := proj[0] s;  let d' := Array.set ◾ d i v ◾;  let s' := S.mk d' ◾
```
would copy all of them. This pass turns these into reads and writes of the one element,
`Lean.Compiler.uarrGet*`/`uarrSet*`, which compiled code does in place, and `Array.size` of the
field into the length. Any other use of the field still copies it, so the program means what it
did; the copies this pass makes unused are removed by `simp`.
-/

namespace UnboxedArrays

/-- The suffix of the element access intrinsics for an element kind. -/
def kindSuffix (kind : Nat) : String :=
  match kind with
  | 0 => "U8" | 1 => "U16" | 2 => "U32" | 3 => "U64" | 4 => "F32" | 5 => "F64" | _ => "S"

def getName (info : UnboxedArrayInfo) : Name :=
  `Lean.Compiler ++ Name.mkSimple ("uarrGet" ++ kindSuffix info.kind)

def setName (info : UnboxedArrayInfo) : Name :=
  `Lean.Compiler ++ Name.mkSimple ("uarrSet" ++ kindSuffix info.kind)

/-- The array field `proj[0] s` of an `[unboxed_array]` `s : S`. -/
structure Field where
  struct : FVarId
  typeName : Name
  info : UnboxedArrayInfo

/-- An array with one element set: `Array.set ◾ (proj[0] s) i v ◾`, the index a `Nat` or a `USize`. -/
structure SetElem where
  field : Field
  index : Arg .pure
  indexIsUSize : Bool
  value : Arg .pure

structure State where
  fields : Std.HashMap FVarId Field := {}
  sets : Std.HashMap FVarId SetElem := {}

abbrev M := StateRefT State CompilerM

/-- Lets turning a `Nat` index into a `USize`, and the `USize`. -/
def toUSize (i : Arg .pure) (isUSize : Bool) : CompilerM (Array (LetDecl .pure) × Arg .pure) := do
  if isUSize then return (#[], i)
  let d ← mkLetDecl `_i (mkConst ``USize) (.const ``USize.ofNat [] #[i])
  return (#[d], .fvar d.fvarId)

/-- A let binding the size of an `[unboxed_struct]` element, which `uarrGetS`/`uarrSetS` take. -/
def elemSizeDecl (info : UnboxedArrayInfo) : CompilerM (LetDecl .pure) :=
  mkLetDecl `_es (mkConst ``USize) (.lit (.usize info.elemSize.toUInt64))

def prependLets (decls : Array (LetDecl .pure)) (k : Code .pure) : Code .pure :=
  decls.foldr (init := k) fun d c => .let d c

/-- `decl` with element access on an `[unboxed_array]` made direct, and the lets it needs first. -/
def visitLet (decl : LetDecl .pure) : M (Array (LetDecl .pure) × LetDecl .pure) := do
  let s ← get
  let field? (a : Arg .pure) : Option Field := match a with
    | .fvar d => s.fields[d]?
    | _ => none
  match decl.value with
  | .proj typeName 0 struct =>
    if let some info ← unboxedArrayInfo? typeName then
      modify fun s => { s with fields := s.fields.insert decl.fvarId { struct, typeName, info } }
    return (#[], decl)
  | .const ``Array.size _ #[_, a] =>
    let some f := field? a | return (#[], decl)
    return (#[], ← decl.updateValue (.lit (.nat f.info.length)))
  | .const ``Array.getInternal _ #[_, a, i, _] | .const ``Array.uget _ #[_, a, i, _] =>
    let some f := field? a | return (#[], decl)
    let (lets, iu) ← toUSize i (decl.value matches .const ``Array.uget ..)
    if f.info.kind == 6 then
      let es ← elemSizeDecl f.info
      return (lets.push es, ← decl.updateValue
        (.const (getName f.info) [] #[.erased, .erased, .fvar f.struct, iu, .fvar es.fvarId]))
    return (lets, ← decl.updateValue (.const (getName f.info) [] #[.erased, .fvar f.struct, iu]))
  | .const ``Array.set _ #[_, a, i, v, _] | .const ``Array.uset _ #[_, a, i, v, _] =>
    let some f := field? a | return (#[], decl)
    -- The write makes the struct with that element, whose field the written array is: reads of
    -- it, and the constructor of it, then use that struct (`S.mk (Array.uset a ..)` may already
    -- have become the array alone, as `proj[0] (S.mk d) = d` simplifies).
    let n ← mkLetDecl `_n (mkConst ``USize) (.lit (.usize f.info.length.toUInt64))
    let (lets, iu) ← toUSize i (decl.value matches .const ``Array.uset ..)
    let args := if f.info.kind == 6 then none else some #[.erased, .fvar f.struct, .fvar n.fvarId, iu, v]
    let (esLets, args) ← match args with
      | some args => pure (#[], args)
      | none => do
        let es ← elemSizeDecl f.info
        pure (#[es], #[.erased, .erased, .fvar f.struct, .fvar n.fvarId, iu, v, .fvar es.fvarId])
    let s' ← mkLetDecl `_s (mkConst f.typeName) (.const (setName f.info) [] args)
    let field := { f with struct := s'.fvarId }
    modify fun s => { s with fields := s.fields.insert decl.fvarId field }
    return ((lets.push n ++ esLets).push s', ← decl.updateValue (.proj f.typeName 0 s'.fvarId))
  | .const ctor _ args =>
    -- `S.mk` of the array field of an `s : S`, as it is or with one element set.
    let some (.ctorInfo ctorVal) := (← getEnv).find? ctor | return (#[], decl)
    let some (Arg.fvar a) := args[0]? | return (#[], decl)
    if let some f := s.fields[a]? then
      if f.typeName == ctorVal.induct then
        return (#[], ← decl.updateValue (.fvar f.struct #[]))
    if let some e := s.sets[a]? then
      if e.field.typeName == ctorVal.induct then
        let n ← mkLetDecl `_n (mkConst ``USize) (.lit (.usize e.field.info.length.toUInt64))
        let (lets, iu) ← toUSize e.index e.indexIsUSize
        if e.field.info.kind == 6 then
          let es ← elemSizeDecl e.field.info
          let value := .const (setName e.field.info) []
            #[.erased, .erased, .fvar e.field.struct, .fvar n.fvarId, iu, e.value, .fvar es.fvarId]
          return ((lets.push n).push es, ← decl.updateValue value)
        let value := .const (setName e.field.info) []
          #[.erased, .fvar e.field.struct, .fvar n.fvarId, iu, e.value]
        return (lets.push n, ← decl.updateValue value)
    return (#[], decl)
  | _ => return (#[], decl)

partial def visit (code : Code .pure) : M (Code .pure) := do
  match code with
  | .let decl k =>
    let (lets, decl) ← visitLet decl
    return prependLets lets (code.updateLet! decl (← visit k))
  | .fun decl k | .jp decl k =>
    let decl ← decl.updateValue (← visit decl.value)
    return code.updateFun! decl (← visit k)
  | .cases c =>
    let alts ← c.alts.mapMonoM fun alt => return alt.updateCode (← visit alt.getCode)
    return code.updateAlts! alts
  | .unreach .. | .jmp .. | .return .. => return code

end UnboxedArrays

def Decl.unboxedArrays (decl : Decl .pure) : CompilerM (Decl .pure) := do
  let .code code := decl.value | return decl
  return { decl with value := .code (← (UnboxedArrays.visit code).run' {}) }

def unboxedArrays : Pass :=
  .mkPerDeclaration `unboxedArrays .mono Decl.unboxedArrays

builtin_initialize
  registerTraceClass `Compiler.unboxedArrays (inherited := true)

end Lean.Compiler.LCNF
