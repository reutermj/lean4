/-
Copyright (c) 2024 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cameron Zwarich
-/
module

prelude
public import Lean.Compiler.IR.CompilerM
public import Lean.Compiler.IR.ToIRType
import Lean.Compiler.LCNF.UnboxedArray

public section

namespace Lean.IR

open Lean.Compiler.LCNF.ImpureType

open Lean.Compiler (LCNF.Alt LCNF.Arg LCNF.Code LCNF.Decl LCNF.DeclValue LCNF.LCtx LCNF.LetDecl
  LCNF.LetValue LCNF.LitValue LCNF.Param LCNF.FVarSubst LCNF.MonadFVarSubst
  LCNF.MonadFVarSubstState LCNF.addSubst LCNF.normLetValue LCNF.normFVar LCNF.getType LCNF.CtorInfo)

namespace ToIR

structure BuilderState where
  vars : Std.HashMap FVarId Arg := {}
  /-- The types of the variables holding `struct`s with objects, whose objects are object fields
  (`objSlot`). -/
  structTypes : Std.HashMap FVarId Lean.Expr := {}
  joinPoints : Std.HashMap FVarId JoinPointId := {}
  nextVarId : Nat := 1
  nextJpId : Nat := 1

abbrev M := StateRefT BuilderState CoreM

def M.run (x : M α) : CoreM α := do
  x.run' {}

def getFVarValue (fvarId : FVarId) : M Arg := do
  return (← get).vars.get! fvarId

def getJoinPointValue (fvarId : FVarId) : M JoinPointId := do
  return (← get).joinPoints.get! fvarId

def bindVar (fvarId : FVarId) : M VarId := do
  modifyGet fun s =>
    let varId := { idx := s.nextVarId }
    ⟨varId, { s with vars := s.vars.insertIfNew fvarId (.var varId),
                     nextVarId := s.nextVarId + 1 }⟩

def bindJoinPoint (fvarId : FVarId) : M JoinPointId := do
  modifyGet fun s =>
    let joinPointId := { idx := s.nextJpId }
    ⟨joinPointId, { s with joinPoints := s.joinPoints.insertIfNew fvarId joinPointId,
                           nextJpId := s.nextJpId + 1 }⟩

def freshVar : M VarId := do
  modifyGet fun s => ⟨{ idx := s.nextVarId }, { s with nextVarId := s.nextVarId + 1 }⟩

/-- The object field of a boxed `struct` with the bit set `objs` that holds its object at byte
`offset`: the objects are its object fields, in order. -/
def objSlot (objs offset : Nat) : Nat :=
  (List.range (offset / 8)).countP fun w => (objs >>> w) % 2 == 1

def noteStructType (fvarId : FVarId) (type : Lean.Expr) : M Unit := do
  if type.structObjs != 0 then
    modify fun s => { s with structTypes := s.structTypes.insert fvarId type }

/-- The bit set of objects of the `struct` variable `fvarId`, `0` for any other. -/
def structObjsOf (fvarId : FVarId) : M Nat :=
  return ((← get).structTypes.get? fvarId).map (·.structObjs) |>.getD 0

/--
Copies the objects of a `struct` with the bit set `srcObjs`, from offset `srcOff` of `src`, to
offset `dstOff` of `dst` (`dstObjs`), each with a reference of its own.
-/
def copyObjs (dst src : VarId) (srcObjs dstObjs : Nat) (srcOff dstOff : Nat) (objs : Nat)
    (k : FnBody) : M FnBody := do
  let mut body := k
  for off in (objOffsetsFrom objs 0 #[]).reverse do
    let t ← freshVar
    body := .vdecl t .object (.proj (objSlot srcObjs (srcOff + off)) src)
      (.inc t 1 true false (.set dst (objSlot dstObjs (dstOff + off)) (.var t) body))
  return body

/-- The number of object fields of a boxed `struct` with the bit set `objs`, which its scalar
reads and writes skip. -/
def numObjsOf (objs : Nat) : Nat := (objOffsetsFrom objs 0 #[]).size

/-- Copies `n` scalar bytes from offset `srcOff` of object `src` to offset `dstOff` of `dst`,
whose scalar areas follow `srcN` and `dstN` object fields. -/
def copyBytes (dst src : VarId) (srcOff dstOff n : Nat) (k : FnBody) (srcN dstN : Nat := 0) :
    M FnBody := do
  let words := n / 8
  let chunks := (List.range words).map (fun i => (8 * i, IRType.uint64)) ++
    (List.range (n % 8)).map (fun i => (8 * words + i, IRType.uint8))
  let mut body := k
  for (off, ty) in chunks.reverse do
    let t ← freshVar
    body := .vdecl t ty (.sproj srcN (srcOff + off) src) (.sset dst dstN (dstOff + off) t ty body)
  return body

/--
A new object holding the `ssize` bytes of an `[unboxed_struct]` at offset `srcOff` of `src`. The
interpreter represents struct values as objects without reference counts, so boxing, unboxing and
projecting a nested struct copy rather than share.
-/
def copyStruct (dst src : VarId) (typeName : Name) (ssize : Nat) (k : FnBody) (srcOff := 0)
    (objs := 0) (srcObjs := objs) : M FnBody := do
  let numObjs := (objOffsetsFrom objs 0 #[]).size
  return .vdecl dst .object (.ctor ⟨typeName, 0, numObjs, 0, ssize⟩ #[])
    (← copyBytes dst src srcOff 0 ssize (← copyObjs dst src srcObjs objs srcOff 0 objs k)
      (numObjsOf srcObjs) numObjs)

/-- A copy of an `[unboxed_array]`'s `ssize` bytes, a byte array object (`uarrCopy`). -/
def copyUnboxedArray (dst src : VarId) (ssize : Nat) (k : FnBody) : M FnBody := do
  let n ← freshVar
  return .vdecl n .usize (.lit (.num ssize))
    (.vdecl dst .object (.fap `Lean.Compiler.uarrCopy #[.erased, .var src, .var n]) k)

/-- A copy of a struct value's bytes, as `copyStruct` or, for an `[unboxed_array]`, `copyUnboxedArray`. -/
def copyValue (dst src : VarId) (typeName : Name) (ssize : Nat) (k : FnBody) (objs := 0) :
    M FnBody := do
  if Lean.Compiler.LCNF.unboxedArrayAttr.hasTag (← Lean.getEnv) typeName then copyUnboxedArray dst src ssize k
  else copyStruct dst src typeName ssize k (objs := objs)

def isUnboxedArray (typeName : Name) : M Bool :=
  return Lean.Compiler.LCNF.unboxedArrayAttr.hasTag (← Lean.getEnv) typeName

/-- Lets binding `n` to the `USize` literal `v`, and `n`. -/
def usizeLit (v : Nat) (k : VarId → M FnBody) : M FnBody := do
  let n ← freshVar
  return .vdecl n .usize (.lit (.num v)) (← k n)

/--
Copies the `ssize` bytes of the struct value `y` to offset `offset` of `dst`. An `[unboxed_array]`
is a byte array object rather than a constructor object's scalars, so `uarrWriteScalars` copies it.
-/
def setStructField (dst y : VarId) (typeName : Name) (offset ssize : Nat) (k : FnBody)
    (dstObjs yObjs : Nat := 0) : M FnBody := do
  unless ← isUnboxedArray typeName do
    return ← copyBytes dst y 0 offset ssize (← copyObjs dst y yObjs dstObjs 0 offset yObjs k)
      (numObjsOf yObjs) (numObjsOf dstObjs)
  let u ← freshVar
  usizeLit offset fun off => usizeLit ssize fun n =>
    return .vdecl u .object
      (.fap `Lean.Compiler.uarrWriteScalars #[.erased, .erased, .var dst, .var off, .var y, .var n]) k

/-- A copy of the struct value at offset `offset` of `src`, as `copyStruct` or `uarrOfScalars`. -/
def projStructField (dst src : VarId) (typeName : Name) (offset ssize : Nat) (k : FnBody)
    (objs srcObjs : Nat := 0) : M FnBody := do
  unless ← isUnboxedArray typeName do
    return ← copyStruct dst src typeName ssize k (srcOff := offset) (objs := objs) (srcObjs := srcObjs)
  usizeLit offset fun off => usizeLit ssize fun n =>
    return .vdecl dst .object
      (.fap `Lean.Compiler.uarrOfScalars #[.erased, .erased, .var src, .var off, .var n]) k

def bindErased (fvarId : FVarId) : M Unit := do
  modify fun s => { s with vars := s.vars.insertIfNew fvarId .erased }

def addDecl (d : Decl) : M Unit :=
  Lean.modifyEnv fun env => declMapExt.addEntry env d

def lowerLitValue (v : LCNF.LitValue) : LitVal × IRType :=
  match v with
  | .nat n =>
    let type := if n < UInt32.size then .tagged else .tobject
    ⟨.num n, type⟩
  | .str s => ⟨.str s, .object⟩
  | .uint8 v => ⟨.num (UInt8.toNat v), .uint8⟩
  | .uint16 v => ⟨.num (UInt16.toNat v), .uint16⟩
  | .uint32 v => ⟨.num (UInt32.toNat v), .uint32⟩
  | .uint64 v => ⟨.num (UInt64.toNat v), .uint64⟩
  | .usize v => ⟨.num (UInt64.toNat v), .usize⟩

def lowerArg (a : LCNF.Arg .impure) : M Arg := do
  match a with
  | .fvar fvarId => getFVarValue fvarId
  | .erased => return .erased

def lowerParam (p : LCNF.Param .impure) : M Param := do
  noteStructType p.fvarId p.type
  let x ← bindVar p.fvarId
  let ty := toIRType p.type
  return { x, borrow := p.borrow && !ty.isScalar, ty }

@[inline]
def lowerCtorInfo (i : LCNF.CtorInfo) : CtorInfo :=
  ⟨i.name, i.cidx, i.size, i.usize, i.ssize⟩

mutual
partial def lowerCode (c : LCNF.Code .impure) : M FnBody := do
  match c with
  | .let decl k => lowerLet decl k
  | .jp decl k =>
    let joinPoint ← bindJoinPoint decl.fvarId
    let params ← decl.params.mapM lowerParam
    let body ← lowerCode decl.value
    return .jdecl joinPoint params body (← lowerCode k)
  | .jmp fvarId args =>
    let joinPointId ← getJoinPointValue fvarId
    return .jmp joinPointId (← args.mapM lowerArg)
  | .cases cases =>
    let .var varId := (← getFVarValue cases.discr) | unreachable!
    return .case cases.typeName
                 varId
                 (nameToIRType cases.typeName)
                 (← cases.alts.mapM (lowerAlt))
  | .return fvarId =>
    let ret ← getFVarValue fvarId
    return .ret ret
  | .unreach .. => return .unreachable
  | .oset fvarId i y k _ =>
    let y ← lowerArg y
    let .var fvarId ← getFVarValue fvarId | unreachable!
    return .set fvarId i y (← lowerCode k)
  | .sset fvarId i offset y type k _ =>
    let fvarIdL := fvarId
    let .var y ← getFVarValue y | unreachable!
    let .var fvarId ← getFVarValue fvarId | unreachable!
    let dstObjs ← structObjsOf fvarIdL
    if let some (typeName, ssize) := type.struct? then
      return ← setStructField fvarId y typeName offset ssize (← lowerCode k) dstObjs type.structObjs
    -- An object of a `struct` is an object field of its boxed form.
    if dstObjs != 0 && type.isObj then
      return .set fvarId (objSlot dstObjs offset) (.var y) (← lowerCode k)
    let i := if dstObjs != 0 then numObjsOf dstObjs else i
    return .sset fvarId i offset y (toIRType type) (← lowerCode k)
  | .uset fvarId i y k _ =>
    let .var y ← getFVarValue y | unreachable!
    let .var fvarId ← getFVarValue fvarId | unreachable!
    return .uset fvarId i y (← lowerCode k)
  | .setTag fvarId cidx k _ =>
    let .var var ← getFVarValue fvarId | unreachable!
    return .setTag var cidx (← lowerCode k)
  | .inc fvarId n check persistent k _ =>
    let .var var ← getFVarValue fvarId | unreachable!
    return .inc var n check persistent (← lowerCode k)
  | .dec fvarId n check persistent _ k _ =>
    let .var var ← getFVarValue fvarId | unreachable!
    return .dec var n check persistent (← lowerCode k)
  | .del fvarId k _ =>
    let .var var ← getFVarValue fvarId | unreachable!
    return .del var (← lowerCode k)
  | .fun .. => panic! "all local functions should be λ-lifted"

partial def lowerLet (decl : LCNF.LetDecl .impure) (k : LCNF.Code .impure) : M FnBody := do
  noteStructType decl.fvarId decl.type
  let type := toIRType decl.type
  let continueLet (e : Expr) : M FnBody := do
    let letVar ← bindVar decl.fvarId
    return .vdecl letVar type e (← lowerCode k)
  match decl.value with
  | .lit litValue =>
    let ⟨litValue, _⟩ := lowerLitValue litValue
    continueLet (.lit litValue)
  | .oproj i var _ =>
    withGetFVarValue var fun var =>
      continueLet (.proj i var)
  | .uproj i var _ =>
    withGetFVarValue var fun var =>
      continueLet (.uproj i var)
  | .sproj i offset var _ =>
    let srcObjs ← structObjsOf var
    withGetFVarValue var fun var => do
      if let some (typeName, ssize) := decl.type.struct? then
        let dst ← bindVar decl.fvarId
        return ← projStructField dst var typeName offset ssize (← lowerCode k)
          decl.type.structObjs srcObjs
      if srcObjs != 0 && decl.type.isObj then
        return ← continueLet (.proj (objSlot srcObjs offset) var)
      continueLet (.sproj (if srcObjs != 0 then numObjsOf srcObjs else i) offset var)
  | .ctor info args _ =>
    -- A `struct` with objects has them as object fields (`copyObjs`).
    let info := lowerCtorInfo info
    let objs := decl.type.structObjs
    let info := if objs != 0 then
        { info with size := (Lean.Expr.structObjOffsets decl.type).size } else info
    continueLet (.ctor info (← args.mapM lowerArg))
  | .fap fn args =>
    if args.isEmpty then
      if let some (typeName, ssize) := decl.type.struct? then
        -- The interpreter caches a constant's object and frees it once; a struct value, which
        -- nothing counts references to, is a copy of it, as boxing and projecting copy.
        let shared ← freshVar
        let dst ← bindVar decl.fvarId
        return .vdecl shared .object (.fap fn #[])
          (← copyValue dst shared typeName ssize (← lowerCode k) decl.type.structObjs)
    continueLet (.fap fn (← args.mapM lowerArg))
  | .pap fn args => continueLet (.pap fn (← args.mapM lowerArg))
  | .fvar fvarId args =>
    withGetFVarValue fvarId fun id => do
      let irArgs ← args.mapM lowerArg
      continueLet (.ap id irArgs)
  | .reset n var _ =>
    withGetFVarValue var fun var => do
      continueLet (.reset n var)
  | .reuse var i updateHeader args _ =>
    withGetFVarValue var fun var => do
      let irArgs ← args.mapM lowerArg
      continueLet (.reuse var (lowerCtorInfo i) updateHeader irArgs)
  | .box ty var =>
    withGetFVarValue var fun var => do
      if let some (typeName, ssize) := ty.struct? then
        let dst ← bindVar decl.fvarId
        copyValue dst var typeName ssize (← lowerCode k) ty.structObjs
      else
        continueLet (.box (toIRType ty) var)
  | .unbox var =>
    withGetFVarValue var fun var => do
      if let some (typeName, ssize) := decl.type.struct? then
        let dst ← bindVar decl.fvarId
        copyValue dst var typeName ssize (← lowerCode k) decl.type.structObjs
      else
        continueLet (.unbox var)
  | .isShared var =>
    withGetFVarValue var fun var => do
      continueLet (.isShared var)
  | .erased => mkErased ()
where
  mkErased (_ : Unit) : M FnBody := do
    bindErased decl.fvarId
    lowerCode k

  withGetFVarValue (fvarId : FVarId) (f : VarId → M FnBody) : M FnBody := do
    match (← getFVarValue fvarId) with
    | .var id => f id
    | .erased => mkErased ()

partial def lowerAlt (a : LCNF.Alt .impure) : M Alt := do
  match a with
  | .ctorAlt info k => return .ctor (lowerCtorInfo info) (← lowerCode k)
  | .default code => return .default (← lowerCode code)
end

def lowerDecl (d : LCNF.Decl .impure) : M (Option Decl) := do
  let params ← d.params.mapM lowerParam
  let resultType := toIRType d.type
  match d.value with
  | .code code =>
    let body ← lowerCode code
    let maxJp := (← get).nextJpId - 1
    let maxVar := (← get).nextVarId - 1
    pure <| some <| .fdecl d.name params resultType body { maxJp , maxVar }
  | .extern externAttrData =>
    if externAttrData.entries.isEmpty then
      -- TODO: This matches the behavior of the old compiler, but we should
      -- find a better way to handle this.
      addDecl (mkDummyExternDecl d.name params resultType)
      pure <| none
    else
      pure <| some <| .extern d.name params resultType externAttrData

end ToIR

def toIR (decls: Array (LCNF.Decl .impure)) : CoreM (Array Decl) := do
  let mut irDecls := #[]
  for decl in decls do
    if let some irDecl ← ToIR.lowerDecl decl |>.run then
      irDecls := irDecls.push irDecl
  return irDecls

end Lean.IR
