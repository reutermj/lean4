/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cameron Zwarich, Henrik Böving
-/
module

prelude
public import Lean.Compiler.LCNF.Irrelevant
public import Lean.Compiler.LCNF.UnboxedArray
import Lean.Meta.Offset
import Lean.Compiler.LCNF.MonoTypes
import Lean.Runtime
import Init.Data.Format.Macro

namespace Lean.Compiler.LCNF

open Lean.Compiler.LCNF.ImpureType

def impureTypeForEnum (numCtors : Nat) : Expr :=
  if numCtors == 1 then
    ImpureType.tagged
  else if numCtors < Nat.pow 2 8 then
    ImpureType.uint8
  else if numCtors < Nat.pow 2 16 then
    ImpureType.uint16
  else if numCtors < Nat.pow 2 32 then
    ImpureType.uint32
  else
    ImpureType.tagged

/--
Maps each inductive type to its IR (impure) type representation. Populated eagerly in the type's
defining module by `setImpureType` (driven from `compileDecls`); consumers read it via
`nameToImpureType`. Persisted across modules because computing an inductive's impure type walks each
constructor's field types, which can reference constants from non-transitively (privately) imported
modules.
-/
builtin_initialize impureTypeExt : MapDeclarationExtension Expr ←
  mkMapDeclarationExtension (asyncMode := .sync)

/--
Marks a structure whose fields are all scalars to be passed and stored by value, as a C struct,
instead of as a heap-allocated constructor object.
-/
@[builtin_doc]
public builtin_initialize unboxedStructAttr : TagAttribute ←
  -- Applied before elaboration: the representation of an inductive type is computed when it is
  -- declared. Its shape is checked then, by `unboxedStructType`.
  registerTagAttribute `unboxed_struct
    "pass and store a structure of scalar fields by value instead of as a heap object"
    (fun _ => pure ()) (applicationTime := .beforeElaboration)

builtin_initialize impureTrivialStructureInfoExt :
    MapDeclarationExtension (Option TrivialStructureInfo) ←
  mkMapDeclarationExtension (asyncMode := .sync)

/--
The idea of this function is the same as in `ToMono`, however the notion of "irrelevancy" has
changed because we now have the `void` type which can only be erased in impure context and thus at
earliest at the conversion from mono to impure.
-/
def impureIrrelevantType (type : Expr) : MetaM Bool := do
  let isVoidType type := do
    let type ← Meta.whnfD type
    return type matches .proj ``Subtype 0 (.app (.const ``Void.nonemptyType []) _)
  Meta.isProp type <||> Meta.isTypeFormerType type <||> isVoidType type

/-- Eagerly computes and persists the impure trivial-structure info of `declName`; see `compileDecls`. -/
public def setHasTrivialImpureStructure? (declName : Name) : CoreM Unit :=
  Irrelevant.setHasTrivialStructure? impureTrivialStructureInfoExt impureIrrelevantType declName

public def hasTrivialImpureStructure? (declName : Name) : CoreM (Option TrivialStructureInfo) :=
  Irrelevant.hasTrivialStructure? impureTrivialStructureInfoExt declName

/--
IR representations that are fixed independently of the environment: builtin scalar types and the
compiler's pseudo-constants (`lcErased`/`lcVoid`, which are not inductives). These never need to be
persisted in `impureTypeExt`.
-/
def builtinImpureType? : Name → Option Expr
  | ``UInt8 => some ImpureType.uint8
  | ``UInt16 => some ImpureType.uint16
  | ``UInt32 => some ImpureType.uint32
  | ``UInt64 => some ImpureType.uint64
  | ``USize => some ImpureType.usize
  | ``Float => some ImpureType.float
  | ``Float32 => some ImpureType.float32
  | ``lcErased => some ImpureType.erased
  -- `Int` is specified as an inductive type with two constructors that have relevant arguments,
  -- but it has the same runtime representation as `Nat` and thus needs to be special-cased here.
  | ``Int => some ImpureType.tobject
  | ``lcVoid => some ImpureType.void
  | _ => none

/--
Returns the IR (impure) type representation of `name`. Requires `compileDecls` to have been run for
inductive type `name`.
-/
public def nameToImpureType (name : Name) : CoreM Expr := do
  if let some type := builtinImpureType? name then return type
  let some (.inductInfo _) := (← getEnv).find? name | return ImpureType.tobject
  let some type := impureTypeExt.find? (← getEnv) name
    | throwError "`{name}` was not compiled; `compileDecls` must run on inductive types first"
  return type

def isAnyProducingType (type : Expr) : Bool :=
  match type with
  | .const ``lcAny _ => true
  | .forallE _ _ b _ => isAnyProducingType b
  | _ => false

/-- The C size and alignment of a field of an `[unboxed_struct]`: a scalar, another
`[unboxed_struct]`, which is laid out inline, or an object, a pointer the struct owns. -/
def unboxedFieldLayout? (type : Expr) : Option (Nat × Nat) :=
  match type.struct?, type.cAlign? with
  | some (_, size), some align => some (size, align)
  | none, some align => some (align, align)
  | _, _ => if type.isObj then some (8, 8) else none

/-- The words of a field at `offset` that hold objects, as `struct`'s bit set: an object's own
word, or the objects of an inline struct. -/
def fieldObjs (type : Expr) (offset : Nat) : Nat :=
  if type.isObj then 2 ^ (offset / 8)
  else type.structObjs * 2 ^ (offset / 8)

/--
The number of fields of `Lean.Compiler.UnboxedTuple2` … `UnboxedTuple8`, tuples returned by value.
They are recognized by name rather than by an attribute, since `Init`, where they are declared, may
be compiled by a compiler without them.
-/
public def unboxedTupleArity? (name : Name) : Option Nat :=
  match name with
  | .str (.str (.str .anonymous "Lean") "Compiler") s =>
    if s.startsWith "UnboxedTuple" then
      match (s.drop "UnboxedTuple".length).toNat? with
      | some k => if 2 ≤ k && k ≤ 8 then some k else none
      | none => none
    else none
  | _ => none

mutual

/--
The layout C gives an `UnboxedTuple` of the mono types `args`: each field's IR type and offset,
in order and at its alignment, the size, rounded to the largest alignment, and that alignment.
`none` unless every field is a scalar or an unboxed value.
-/
public partial def unboxedTupleLayout (args : Array Expr) :
    CoreM (Option (Array (Expr × Nat) × Nat × Nat × Nat)) := do
  let mut fields := #[]
  let mut offset := 0
  let mut align := 1
  let mut objs := 0
  for arg in args do
    let type ← toImpureType arg
    let some (size, fieldAlign) := unboxedFieldLayout? type | return none
    offset := (offset + fieldAlign - 1) / fieldAlign * fieldAlign
    fields := fields.push (type, offset)
    objs := objs ||| fieldObjs type offset
    offset := offset + size
    align := max align fieldAlign
  return some (fields, (offset + align - 1) / align * align, align, objs)

public partial def toImpureType (type : Expr) : CoreM Expr := do
  match type with
  | .const name _ => visitApp name #[]
  | .app .. =>
    -- All mono types are in headBeta form.
    let .const name _ := type.getAppFn | unreachable!
    visitApp name type.getAppArgs
  | .forallE _ _ b _ =>
    -- Type formers are erased, but can be used polymorphically as
    -- an arrow type producing `lcAny`. The runtime representation of
    -- erased values is a tagged scalar, so this means that any such
    -- polymorphic type must be represented as `.tobject`.
    if isAnyProducingType b then
      return ImpureType.tobject
    else
      return ImpureType.object
  | .mdata _ b => toImpureType b
  | _ => unreachable!
where
  visitApp (declName : Name) (args : Array Lean.Expr) : CoreM Expr := do
    if (unboxedTupleArity? declName).isSome then
      if let some (_, size, align, objs) ← unboxedTupleLayout args then
        return ImpureType.struct declName size align objs
      return ImpureType.object
    if let some info ← hasTrivialImpureStructure? declName then
      let ctorType ← getOtherDeclBaseType info.ctorName []
      let monoType ← toMonoType (getParamTypes (← instantiateForall ctorType args[*...info.numParams]))[info.fieldIdx]!
      toImpureType monoType
    else
      nameToImpureType declName

end

/--
The layout C gives the struct corresponding to the `[unboxed_struct]` constructor `ctorInfo`: for
each field its impure type and byte offset (`none` for an erased field), then the size and the
alignment. Fields are in declaration order, each at the next multiple of its alignment, and the
size is a multiple of the largest alignment, so the struct's bytes are those of the C struct.
-/
def unboxedLayout (typeName : Name) (ctorInfo : ConstructorVal) :
    CoreM (Array (Option (Expr × Nat)) × Nat × Nat × Nat) :=
  Meta.MetaM.run' <| Meta.forallTelescope ctorInfo.type fun params _ => do
    let mut fields := #[]
    let mut offset := 0
    let mut align := 1
    let mut objs := 0
    for field in params[ctorInfo.numParams...*] do
      let fieldType ← field.fvarId!.getType
      let monoFieldType ← toMonoType (← toLCNFType fieldType)
      if monoFieldType.isErased then
        fields := fields.push none
        continue
      let type ← toImpureType monoFieldType
      let some (size, fieldAlign) := unboxedFieldLayout? type
        | throwError "`[unboxed_struct]` `{typeName}` has field of type `{fieldType}`; only \
            `UInt8`, `UInt16`, `UInt32`, `UInt64`, `Float32`, `Float`, `[unboxed_struct]` \
            and object fields are supported"
      offset := (offset + fieldAlign - 1) / fieldAlign * fieldAlign
      fields := fields.push (some (type, offset))
      objs := objs ||| fieldObjs type offset
      offset := offset + size
      align := max align fieldAlign
    return (fields, (offset + align - 1) / align * align, align, objs)

/-- An `[unboxed_array]`'s length, its element's size in bytes and IR type, and the element kind
the runtime's conversions take: 0 to 3 for `UInt8` to `UInt64`, 4 for `Float32`, 5 for `Float`, 6
for an `[unboxed_struct]`. -/
public structure UnboxedArrayInfo where
  length : Nat
  elemSize : Nat
  elemType : Expr
  kind : Nat
  deriving Inhabited

/-- The layout of `[unboxed_array]` `typeName`: its fields must be an `Array` of scalars and a proof
that its size is a literal. -/
public def unboxedArrayInfo? (typeName : Name) : CoreM (Option UnboxedArrayInfo) := do
  unless unboxedArrayAttr.hasTag (← getEnv) typeName do return none
  let some (.inductInfo { ctors := [ctorName], numIndices := 0, isRec := false, .. }) :=
    (← getEnv).find? typeName
    | throwError "`[unboxed_array]` `{typeName}` must be a non-recursive structure"
  let some (.ctorInfo ctorInfo) := (← getEnv).find? ctorName | unreachable!
  unless ctorInfo.numParams == 0 && ctorInfo.numFields == 2 do
    throwError "`[unboxed_array]` `{typeName}` must have exactly two fields, an array and its size"
  Meta.MetaM.run' <| Meta.forallTelescope ctorInfo.type fun fields _ => do
    let arrayType ← Meta.whnf (← fields[0]!.fvarId!.getType)
    let some elem := arrayType.app1? ``Array
      | throwError "`[unboxed_array]` `{typeName}`'s first field must be an `Array`"
    let elemType ← toImpureType (← toMonoType (← toLCNFType elem))
    let env ← getEnv
    let kindSize? : Option (Nat × Nat) := match elemType with
      | .const ``UInt8 _ => some (0, 1)
      | .const ``UInt16 _ => some (1, 2)
      | .const ``UInt32 _ => some (2, 4)
      | .const ``UInt64 _ => some (3, 8)
      | .const ``Float32 _ => some (4, 4)
      | .const ``Float _ => some (5, 8)
      | _ => match elemType.struct? with
        -- Elements are copied as bytes, so they cannot hold objects.
        | some (n, size) =>
          if unboxedStructAttr.hasTag env n && elemType.structObjs == 0 then some (6, size) else none
        | none => none
    let some (kind, elemSize) := kindSize?
      | throwError "`[unboxed_array]` `{typeName}`'s elements must be `UInt8` … `UInt64`, `Float32`, \
          `Float` or an `[unboxed_struct]`, or a type represented as one"
    let sizeType ← Meta.whnfR (← fields[1]!.fvarId!.getType)
    let some (_, _, rhs) := sizeType.eq?
      | throwError "`[unboxed_array]` `{typeName}`'s second field must be `data.size = n`"
    let some length ← (Meta.evalNat (← instantiateMVars rhs)).run
      | throwError "`[unboxed_array]` `{typeName}`'s length must be a literal"
    if length == 0 then throwError "`[unboxed_array]` `{typeName}` must not be empty"
    return some { length, elemSize, elemType, kind }

/-- The `struct` type of an `[unboxed_struct]`. -/
def unboxedStructType (inductiveVal : InductiveVal) : CoreM Expr := do
  let [ctorName] := inductiveVal.ctors
    | throwError "`[unboxed_struct]` `{inductiveVal.name}` must have exactly one constructor"
  if inductiveVal.isRec || inductiveVal.numIndices != 0 then
    throwError "`[unboxed_struct]` `{inductiveVal.name}` must be a non-recursive structure"
  let some (.ctorInfo ctorInfo) := (← getEnv).find? ctorName | unreachable!
  let (fields, size, align, objs) ← unboxedLayout inductiveVal.name ctorInfo
  if fields.all Option.isNone then
    throwError "`[unboxed_struct]` `{inductiveVal.name}` has no scalar fields"
  return ImpureType.struct inductiveVal.name size align objs

/--
Computes the IR (impure) type of `name` from scratch by inspecting its constructors. For inductives
this walks the constructor field types, so it must run in the defining module, where those types
(including private ones) are accessible.
-/
def computeImpureType (name : Name) : CoreM Expr := do
  if let some type := builtinImpureType? name then return type
  let env ← Lean.getEnv
  let some (.inductInfo inductiveVal) := env.find? name | return ImpureType.tobject
  if unboxedArrayAttr.hasTag env name then
    try
      if let some info ← unboxedArrayInfo? name then
        return ImpureType.struct name (info.length * info.elemSize) info.elemSize
    catch ex => logError ex.toMessageData
  if unboxedStructAttr.hasTag env name then
    -- A structure that cannot be unboxed is reported and keeps its ordinary representation, so
    -- that the declarations depending on it still compile.
    try return ← unboxedStructType inductiveVal
    catch ex => logError ex.toMessageData
  let ctorNames := inductiveVal.ctors
  let numCtors := ctorNames.length
  let mut numScalarCtors := 0
  for ctorName in ctorNames do
    let some (.ctorInfo ctorInfo) := env.find? ctorName | unreachable!
    let hasRelevantField ← Meta.MetaM.run' <|
                           Meta.forallTelescope ctorInfo.type fun params _ => do
      for field in params[ctorInfo.numParams...*] do
        let fieldType ← field.fvarId!.getType
        let lcnfFieldType ← toLCNFType fieldType
        let monoFieldType ← toMonoType lcnfFieldType
        if !monoFieldType.isErased then return true
      return false
    if !hasRelevantField then
      numScalarCtors := numScalarCtors + 1
  if numScalarCtors == numCtors then
    return impureTypeForEnum numCtors
  else if numScalarCtors == 0 then
    return ImpureType.object
  else
    return ImpureType.tobject

/-- Eagerly computes and persists the IR type of inductive `name`; see `compileDecls`. -/
public def setImpureType (name : Name) : CoreM Unit := do
  if (builtinImpureType? name).isSome then return
  unless (impureTypeExt.find? (← getEnv) name).isSome do
    modifyEnv (impureTypeExt.insert · name (← computeImpureType name))

public inductive CtorFieldInfo where
  | erased
  | object (i : Nat) (type : Expr)
  | usize  (i : Nat)
  | scalar (sz : Nat) (offset : Nat) (type : Expr)
  | void
  /--
  An object field that does not fit into the constructor object. It is stored at index `i` of the
  spill object reached by following the field at `spillLinkIdx` `depth` times.
  -/
  | spilled (depth : Nat) (i : Nat) (type : Expr)
  deriving Inhabited

namespace CtorFieldInfo

def format : CtorFieldInfo → Format
  | erased => "◾"
  | void => "void"
  | object i type => f!"obj@{i}:{type}"
  | usize i    => f!"usize@{i}"
  | scalar sz offset type => f!"scalar#{sz}@{offset}:{type}"
  | spilled depth i type => f!"obj@{depth}.{i}:{type}"

/-- The number of spill objects to follow to reach the field. -/
public def spillDepth : CtorFieldInfo → Nat
  | spilled depth .. => depth
  | _ => 0

instance : ToFormat CtorFieldInfo := ⟨format⟩

end CtorFieldInfo

/--
The index of the object field holding the next spill object. A constructor with too many object
fields for one constructor object keeps the first `spillLinkIdx` of them and stores the others in a
chain of spill objects, each of which holds the next `spillLinkIdx` of them.
-/
public def spillLinkIdx : Nat :=
  maxCtorNumObjs - 1

/-- The number of spill objects of a constructor with `numObjs` object fields. -/
public def numSpillObjs (numObjs : Nat) : Nat :=
  if numObjs ≤ maxCtorNumObjs then 0 else (numObjs - 1) / spillLinkIdx

/-- The constructor information of a spill object of constructor `ctorName` with `size` fields. -/
public def spillCtorInfo (ctorName : Name) (size : Nat) : CtorInfo :=
  { name := ctorName ++ `spill, cidx := 0, size, usize := 0, ssize := 0 }

public structure CtorLayout where
  ctorInfo : CtorInfo
  fieldInfo : Array CtorFieldInfo
  deriving Inhabited

builtin_initialize ctorLayoutExt : MapDeclarationExtension CtorLayout ←
  mkMapDeclarationExtension (asyncMode := .sync)

/-- Eagerly computes and persists the layout of constructor `ctorName`; see `compileDecls`. -/
public def setCtorLayout (ctorName : Name) : CoreM Unit := do
  unless (ctorLayoutExt.find? (← getEnv) ctorName).isSome do
    let layout ← fillCache
    checkCtorLayout layout
    modifyEnv (ctorLayoutExt.insert · ctorName layout)
where
  checkCtorLayout (layout : CtorLayout) : CoreM Unit := do
    layout.ctorInfo.checkValid
  fillCache : CoreM CtorLayout := do
    let .some (.ctorInfo ctorInfo) := (← getEnv).find? ctorName | unreachable!
    -- An `[unboxed_array]` is built and taken apart by converting from and to its array
    -- (`ToImpure`), not field by field.
    if (← unboxedArrayInfo? ctorInfo.induct).isSome then
      return {
        ctorInfo := { name := ctorName, cidx := 0, size := 0, usize := 0, ssize := 0 }
        fieldInfo := #[.erased, .erased]
      }
    -- An `[unboxed_struct]`'s fields sit where C puts them, in the value and in its boxed form.
    if (← nameToImpureType ctorInfo.induct).isStruct then
      let (fields, size, _) ← unboxedLayout ctorInfo.induct ctorInfo
      return {
        ctorInfo := { name := ctorName, cidx := ctorInfo.cidx, size := 0, usize := 0, ssize := size }
        fieldInfo := fields.map fun
          | some (type, offset) => .scalar ((unboxedFieldLayout? type).map (·.1) |>.getD 0) offset type
          | none => .erased
      }
    Meta.MetaM.run' <| Meta.forallTelescopeReducing ctorInfo.type fun params _ => do
      let mut fields : Array CtorFieldInfo := .emptyWithCapacity ctorInfo.numFields
      let mut nextIdx := 0
      let mut has1BScalar := false
      let mut has2BScalar := false
      let mut has4BScalar := false
      let mut has8BScalar := false
      for field in params[ctorInfo.numParams...(ctorInfo.numParams + ctorInfo.numFields)] do
        let fieldType ← field.fvarId!.getType
        let lcnfFieldType ← LCNF.toLCNFType fieldType
        let monoFieldType ← LCNF.toMonoType lcnfFieldType
        let irFieldType ← toImpureType monoFieldType
        let ctorField ← match irFieldType with
        | ImpureType.object | ImpureType.tagged | ImpureType.tobject => do
          let i := nextIdx
          nextIdx := nextIdx + 1
          pure <| .object i irFieldType
        | ImpureType.usize => pure <| .usize 0
        | ImpureType.erased => .pure <| .erased
        | ImpureType.void => .pure <| .void
        | ImpureType.uint8 =>
          has1BScalar := true
          .pure <| .scalar 1 0 ImpureType.uint8
        | ImpureType.uint16 =>
          has2BScalar := true
          .pure <| .scalar 2 0 ImpureType.uint16
        | ImpureType.uint32 =>
          has4BScalar := true
          .pure <| .scalar 4 0 ImpureType.uint32
        | ImpureType.uint64 =>
          has8BScalar := true
          .pure <| .scalar 8 0 ImpureType.uint64
        | ImpureType.float32 =>
          has4BScalar := true
          .pure <| .scalar 4 0 ImpureType.float32
        | ImpureType.float =>
          has8BScalar := true
          .pure <| .scalar 8 0 ImpureType.float
        | _ =>
          -- An `[unboxed_struct]` field of another constructor is stored boxed.
          if irFieldType.isStruct then
            let i := nextIdx
            nextIdx := nextIdx + 1
            pure <| .object i ImpureType.object
          else unreachable!
        fields := fields.push ctorField
      if numSpillObjs nextIdx > 0 then
        fields := fields.map fun
          | .object i type =>
            let depth := i / spillLinkIdx
            if depth == 0 then .object i type else .spilled depth (i % spillLinkIdx) type
          | field => field
        nextIdx := spillLinkIdx + 1
      let numObjs := nextIdx
      ⟨fields, nextIdx⟩ := Id.run <| StateT.run (s := nextIdx) <| fields.mapM fun field => do
        match field with
        | .usize _ => do
          let i ← modifyGet fun nextIdx => (nextIdx, nextIdx + 1)
          return .usize i
        | .object .. | .spilled .. | .scalar .. | .erased | .void => return field
      let numUSize := nextIdx - numObjs
      let adjustScalarsForSize (fields : Array CtorFieldInfo) (size : Nat) (nextOffset : Nat)
          : Array CtorFieldInfo × Nat :=
        Id.run <| StateT.run (s := nextOffset) <| fields.mapM fun field => do
          match field with
          | .scalar sz _ type => do
            if sz == size then
              let offset ← modifyGet fun nextOffset => (nextOffset, nextOffset + sz)
              return .scalar sz offset type
            else
              return field
          | .object .. | .spilled .. | .usize _ | .erased | .void => return field
      let mut nextOffset := 0
      if has8BScalar then
        ⟨fields, nextOffset⟩ := adjustScalarsForSize fields 8 nextOffset
      if has4BScalar then
        ⟨fields, nextOffset⟩ := adjustScalarsForSize fields 4 nextOffset
      if has2BScalar then
        ⟨fields, nextOffset⟩ := adjustScalarsForSize fields 2 nextOffset
      if has1BScalar then
        ⟨fields, nextOffset⟩ := adjustScalarsForSize fields 1 nextOffset
      return {
        ctorInfo := {
          name := ctorName
          cidx := ctorInfo.cidx
          size := numObjs
          usize := numUSize
          ssize := nextOffset
        }
        fieldInfo := fields
      }

/--
Returns the runtime layout of constructor `ctorName`. Requires `compileDecls` to have been run for
its inductive type.
-/
public def getCtorLayout (ctorName : Name) : CoreM CtorLayout := do
  let some info := ctorLayoutExt.find? (← getEnv) ctorName
    | throwError "`{ctorName}` was not compiled; `compileDecls` must run on inductive types first"
  return info

/--
Eagerly computes and persists all cross-module compiler caches for the inductive types `typeNames`
(and their constructors) in their defining module; run from `compileDecls`.
-/
public def compileInductives (typeNames : Array Name) : CoreM Unit := do
  let inductiveNames ← typeNames.filterM fun n => return (← getEnv).find? n matches some (.inductInfo _)
  -- The readers are strict, so we fill in dependency phases across the whole (possibly mutual)
  -- block: each phase only reads caches filled by an earlier phase or an imported module.
  for typeName in inductiveNames do
    setHasTrivialStructure? typeName
    setHasTrivialImpureStructure? typeName
  for typeName in inductiveNames do  -- reads the trivial-structure info above
    setOtherDeclMonoType typeName
    setImpureType typeName
  for typeName in inductiveNames do  -- reads the type-level info above
    let .inductInfo iv ← getConstInfo typeName | unreachable!
    let isPred ← Meta.MetaM.run' <| Meta.isPropFormerType iv.type
    for ctorName in iv.ctors do
      setOtherDeclMonoType ctorName
      unless isPred do
        setCtorLayout ctorName

end Lean.Compiler.LCNF
