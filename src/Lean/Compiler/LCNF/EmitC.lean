/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Henrik Böving
-/
module

prelude
public import Lean.Compiler.LCNF.CompilerM
import Lean.Compiler.LCNF.UnboxedArray
import Lean.Compiler.LCNF.InOutResult
import Lean.Compiler.LCNF.EmitUtil
import Lean.Compiler.NameMangling
import Lean.Compiler.LCNF.PhaseExt
import Lean.Compiler.ExportAttr
import Lean.Compiler.ModPkgExt
import Lean.Compiler.LCNF.SimpleGroundExpr
import Lean.Compiler.ClosedTermCache
import Lean.Runtime
import Lean.Compiler.LCNF.Internalize
import Lean.Compiler.InitAttr
import Init.Omega
import Init.While
import Lean.Compiler.LCNF.SimpCase
import Lean.Compiler.LCNF.PrettyPrinter

namespace Lean.Compiler.LCNF

def leanMainFn := "_lean_main"

namespace ImpureType

def Lean.Expr.toCType : Expr → String
  | float => "double"
  | float32 => "float"
  | uint8 => "uint8_t"
  | uint16 => "uint16_t"
  | uint32 => "uint32_t"
  | uint64 => "uint64_t"
  | usize => "size_t"
  | object => "lean_object*"
  | tagged => "lean_object*"
  | tobject => "lean_object*"
  | erased => "lean_object*"
  | void => "lean_object*"
  | t => match Lean.Expr.struct? t with
    | some (_, ssize) => s!"lean_sstruct_{ssize}"
    | none => unreachable!

/--
The C type of a local variable of type `t`. C aligns a local array of 16 bytes or more to 16
(System V x86-64 ABI 3.1.2), which lets vectorized loops over it use aligned loads folded into
their operations; the struct type itself stays 8-aligned, so its size and how it is passed do not
change.
-/
def Lean.Expr.toLocalCType (t : Expr) : String :=
  match Lean.Expr.struct? t with
  | some (_, size) => if size ≥ 16 then s!"_Alignas(16) {Lean.Expr.toCType t}" else Lean.Expr.toCType t
  | none => Lean.Expr.toCType t

def Lean.Expr.unboxOpName (t : Expr) : String :=
  match t with
  | usize => "lean_unbox_usize"
  | uint32 => "lean_unbox_uint32"
  | uint64 => "lean_unbox_uint64"
  | float => "lean_unbox_float"
  | float32 => "lean_unbox_float32"
  | _ => "lean_unbox"

def Lean.Expr.boxOpName (t : Expr) : String :=
  match t with
  | usize => "lean_box_usize"
  | uint32 => "lean_box_uint32"
  | uint64 => "lean_box_uint64"
  | float => "lean_box_float"
  | float32 => "lean_box_float32"
  | _ => "lean_box"

def Lean.Expr.sprojOpName (t : Expr) : String :=
  match t with
  | float => "lean_ctor_get_float"
  | float32 => "lean_ctor_get_float32"
  | uint8 => "lean_ctor_get_uint8"
  | uint16 => "lean_ctor_get_uint16"
  | uint32 => "lean_ctor_get_uint32"
  | uint64 => "lean_ctor_get_uint64"
  | _ => unreachable!

def Lean.Expr.ssetOpName (t : Expr) : String :=
  match t with
  | float => "lean_ctor_set_float"
  | float32 => "lean_ctor_set_float32"
  | uint8 => "lean_ctor_set_uint8"
  | uint16 => "lean_ctor_set_uint16"
  | uint32 => "lean_ctor_set_uint32"
  | uint64 => "lean_ctor_set_uint64"
  | _ => unreachable!

def Lean.Expr.closedTermReadOpName (t : Expr) : String :=
  match t with
  | float => "lean_float_once"
  | float32 => "lean_float32_once"
  | uint8 => "lean_uint8_once"
  | uint16 => "lean_uint16_once"
  | uint32 => "lean_uint32_once"
  | uint64 => "lean_uint64_once"
  | usize => "lean_usize_once"
  | object | tobject | tagged | void => "lean_obj_once"
  | _ => unreachable!

end ImpureType

open ImpureType

structure Context where
  /--
  Declarations from the current module in topologically sorted order.
  -/
  localDecls : Array (Decl .impure)
  /--
  Signatures of declarations from other modules.
  -/
  otherModuleDecls : Array (Signature .impure)
  /--
  The name of the current module
  -/
  modName : Name
  /--
  The function that is currently being emitted.
  -/
  currFn : Name := default
  /--
  The parameters of the function that is currently being emitted.
  -/
  currParams : Array (Param .impure) := #[]
  /--
  Results of `[unboxed_array]` element writes done in place: each is the C variable of the array
  written, which is not used after the write (`planInPlaceWrites`).
  -/
  inPlace : FVarIdHashSet := {}
  /-- Whether the current function returns its result through `_ret` (`usesRefABI`). -/
  retByRef : Bool := false
  /--
  Arguments passed by pointer that the caller copies first, as calls and the variables:
  those the caller still uses after the call, which the callee may write in place.
  -/
  refCopies : Std.HashSet (FVarId × FVarId) := {}
  /--
  Variables holding a struct-typed closed term (`planGlobalReads`): they name its global rather
  than a copy of it, and are never written in place.
  -/
  globalReads : FVarIdHashSet := {}
  /--
  Variables renamed to the join point parameter they are passed to (`planInPlaceWrites`), which
  are therefore not declared themselves.
  -/
  coalesced : FVarIdHashSet := {}
  /--
  Struct constructors that rebuild a struct in the C variable of one it replaces
  (`planCtorInPlace`), and the field writes they skip as already there.
  -/
  ctorInPlace : FVarIdHashSet := {}
  sameFields : Std.HashSet (FVarId × Nat) := {}
  /--
  The current function's in-out result fields (`InOutResult`), as offset and parameter, and the
  value each return writes to them, by the struct returned: written to the parameter instead.
  -/
  inOutRet : Array (Nat × Param .impure) := #[]
  /--
  Element writes of `[unboxed_array]`s that write only the fields their struct changes
  (`planElemFieldWrites`), each field as offset, value and type, and the structs they would have
  written, which are not built.
  -/
  elemFieldWrites : Std.HashMap FVarId (Array (Nat × FVarId × Expr)) := {}
  unbuiltCtors : FVarIdHashSet := {}
  /--
  Array fields projected from a struct, written in place and put back where they were
  (`planCtorInPlace`): the projection names the field in the struct, by struct and offset.
  -/
  fieldAliases : Std.HashMap FVarId (FVarId × Nat) := {}
  retFields : Std.HashMap (FVarId × Nat) FVarId := {}
  /-- The current function's join points, and the code after the let being emitted. -/
  fnJps : FVarIdMap (Code .impure) := {}
  letCont : Option (Code .impure) := none

structure State where
  buf : String := ""
  varMangleCache : Std.HashMap Name String := {}
  funMangleCache : Std.HashMap Name String := {}
  funInitMangleCache : Std.HashMap Name String := {}
  /--
  For each function of this module emitted so far, which of its parameters it never writes: a
  caller passes a value by pointer to such a parameter without copying it, even when it uses the
  value afterwards (`planRefCopies`).
  -/
  readOnlyParams : Std.HashMap Name (Array Bool) := {}
  /-- Loops inlined into their callers (`emitFns`). -/
  inlineLoops : NameSet := {}
  /-- Field aliases found by `planCtorInPlace`, and the names of those emitted in the current
  function, undefined at its end. -/
  pendingAliases : Array (FVarId × FVarId × Nat) := #[]
  aliasNames : Array Name := #[]
  /--
  Closed terms of `[unboxed_array]` type computed while compiling (`planConstTables`): `static const`
  data, read as C reads a constant table, which the C compiler can fold.
  -/
  constTables : Std.HashMap Name ByteArray := {}
  /--
  In-out fields of call results the caller reads from the C variable it passed (`InOutResult`):
  the result's variable and the field's offset, and that variable's name.
  -/
  inOutFields : Std.HashMap (FVarId × Nat) Name := {}
  /--
  The scalar arrays of the current function known not to be shared, whose writes need no check
  (`emitSarraySet`): results of writes, which nothing has incremented since, and the arrays a loop
  writes, made exclusive once on entering it (`sarraySetTargets`).
  -/
  exclusive : FVarIdHashSet := {}
  /-- The arrays the current function's writes write, and those its join points' writes do. -/
  setTargets : FVarIdHashSet := {}

abbrev EmitM := ReaderT Context StateRefT State CompilerM

/-- The C functions writing an element of a scalar array that have an `_excl` variant, for an array
not shared (`State.exclusive`). -/
def sarraySetters : List String :=
  ["lean_byte_array_uset", "lean_byte_array_uset_u16", "lean_byte_array_uset_u32",
   "lean_byte_array_uset_u64", "lean_byte_array_uset_f32", "lean_float_array_uset"]

/-- The C function `fn` is, if it is a standard extern. -/
def externCName? (env : Environment) (fn : Name) : Option String :=
  match getExternAttrData? env fn |>.bind (getExternEntryFor · `c) with
  | some (.standard _ c) => some c
  | _ => none

/-- The arrays `code` writes with `sarraySetters`. -/
partial def sarraySetTargets (env : Environment) (code : Code .impure)
    (acc : FVarIdHashSet := {}) : FVarIdHashSet :=
  match code with
  | .let decl k =>
    let acc := match decl.value with
      | .fap fn args =>
        match externCName? env fn, args[0]? with
        | some c, some (Arg.fvar x) => if sarraySetters.contains c then acc.insert x else acc
        | _, _ => acc
      | _ => acc
    sarraySetTargets env k acc
  | .jp decl k => sarraySetTargets env k (sarraySetTargets env decl.value acc)
  | .cases c => c.alts.foldl (init := acc) fun acc alt => sarraySetTargets env alt.getCode acc
  | .del (k := k) .. | .dec (k := k) .. | .inc (k := k) .. | .setTag (k := k) ..
  | .sset (k := k) .. | .uset (k := k) .. | .oset (k := k) .. | .fun _ k _ => sarraySetTargets env k acc
  | .return .. | .jmp .. | .unreach .. => acc

@[inline] def getModName : EmitM Name := return (← read).modName

@[inline] def getModInitFn (phases : IRPhases) : EmitM String := do
  let pkg? := (← getEnv).getModulePackage?
  return mkModuleInitializationFunctionName (phases := phases) (← getModName) pkg?

@[inline] def getCurrFn : EmitM Name := return (← read).currFn

@[inline] def getCurrParams : EmitM (Array (Param .impure)) := return (← read).currParams

@[inline] def getLocalDecls : EmitM (Array (Decl .impure)) := return (← read).localDecls

@[inline] def getOtherModuleDecls : EmitM (Array (Signature .impure)) :=
  return (← read).otherModuleDecls

class EmitToString (α : Type) where
  toEmitString : α → EmitM String

instance (priority := low) [ToString α] : EmitToString α where
  toEmitString x := return toString x

instance : EmitToString Name where
  toEmitString v := do
    modifyGet fun s =>
      if let some mangled := s.varMangleCache[v]? then
        (mangled, s)
      else
        let mangled := v.mangle (pre := "v_")
        (mangled, { s with varMangleCache := s.varMangleCache.insert v mangled })

instance : EmitToString FVarId where
  toEmitString fvarId := do EmitToString.toEmitString (← getBinderName fvarId)

def Arg.toCString (a : Arg .impure) : EmitM String := do
  match a with
  | .fvar fvarId => EmitToString.toEmitString fvarId
  | .erased => return "lean_box(0)"

instance : EmitToString (Arg .impure) where
  toEmitString a := a.toCString


@[inline] def emit [EmitToString α] (a : α) : EmitM Unit := do
  let str ← EmitToString.toEmitString a
  modify fun out => { out with buf := out.buf ++ str }

@[inline] def emitLn [EmitToString α] (a : α) : EmitM Unit := do
  emit a; emit "\n"

@[inline]
def emitCApp1 {α : Type} [EmitToString α] (fn : String) (arg : α) : EmitM Unit := do
  emit fn; emit "("; emit arg; emit ")"

@[inline]
def emitCApp2 {α β : Type} [EmitToString α] [EmitToString β] (fn : String) (arg1 : α) (arg2 : β) :
    EmitM Unit := do
  emit fn; emit "("; emit arg1; emit ", "; emit arg2; emit ")"

@[inline]
def emitCApp3 {α β γ : Type} [EmitToString α] [EmitToString β] [EmitToString γ] (fn : String)
    (arg1 : α) (arg2 : β) (arg3 : γ) : EmitM Unit := do
  emit fn; emit "("; emit arg1; emit ", "; emit arg2; emit ", "; emit arg3; emit ")"

def toStringArgs (ys : Array (Arg .impure)) : EmitM (List String) :=
  ys.toList.mapM (·.toCString)

def emitArgs (args : Array (Arg .impure)) : EmitM Unit := do
  for h : i in 0...args.size do
    if i > 0 then emit ", "
    emit args[i]

def emitLns [EmitToString α] (as : List α) : EmitM Unit :=
  as.forM fun a => emitLn a

@[inline] def withEmitBlock (x : EmitM α) : EmitM α := do
  emitLn "{"
  let ret ← x
  emitLn "}"
  return ret

def toDigit (c : Nat) : String :=
  String.singleton c.digitChar

def quoteString (s : String) : String :=
  let q := "\"";
  let q := s.foldl
    (fun q c => q ++
      if c == '\n' then "\\n"
      else if c == '\r' then "\\r"
      else if c == '\t' then "\\t"
      else if c == '\\' then "\\\\"
      else if c == '\"' then "\\\""
      else if c == '?' then "\\?" -- avoid trigraphs
      else if c.toNat <= 31 then
        -- Use octal escapes instead of hex escapes because C hex escapes are
        -- greedy: "\x01abc" would be parsed as the single escape \x01abc rather
        -- than \x01 followed by "abc".  Octal escapes consume at most 3 digits.
        let n := c.toNat
        "\\" ++ toDigit (n / 64) ++ toDigit ((n / 8) % 8) ++ toDigit (n % 8)
      -- TODO(Leo): we should use `\unnnn` for escaping unicode characters.
      else String.singleton c)
    q;
  q ++ "\""

def throwInvalidExportName (n : Name) : EmitM α :=
  throwError s!"invalid export name '{n}'"

def toCName (n : Name) : EmitM String := do
  if let some cached := (← get).funMangleCache[n]? then
    return cached
  let mangled ← go
  modify fun s => { s with funMangleCache := s.funMangleCache.insert n mangled }
  return mangled
where
  go : EmitM String := do
    let env ← getEnv
    -- TODO: we should support simple export names only
    match getExportNameFor? env n with
    | some (.str .anonymous s) => return s
    | some _                   => throwInvalidExportName n
    | none                     => return if n == `main then leanMainFn else getSymbolStem env n

def emitCName (n : Name) : EmitM Unit :=
  toCName n >>= emit

def toCInitName (n : Name) : EmitM String := do
  if let some cached := (← get).funInitMangleCache[n]? then
    return cached
  let mangled ← go
  modify fun s => { s with funInitMangleCache := s.funInitMangleCache.insert n mangled }
  return mangled
where
  go : EmitM String := do
    let env ← getEnv;
    -- TODO: we should support simple export names only
    match getExportNameFor? env n with
    | some (.str .anonymous s) => return "_init_" ++ s
    | some _                   => throwInvalidExportName n
    | none                     => return "_init_" ++ getSymbolStem env n

def emitCInitName (n : Name) : EmitM Unit :=
  toCInitName n >>= emit

def emitFileHeader : EmitM Unit := do
  let env ← getEnv
  let modName ← getModName
  emitLn "// Lean compiler output"
  emitLn s!"// Module: {modName}"
  emit "// Imports:"
  env.imports.forM fun m => emit (" " ++ toString m)
  emitLn ""
  emitLn "#include <lean/lean.h>"
  emitLn "#include <string.h>"
  -- Struct values are copied with `__builtin_memcpy` rather than `memcpy`: under
  -- `_FORTIFY_SOURCE`, glibc's `memcpy` is a checked call, which keeps the C compiler from turning
  -- element reads and writes into loads and stores, and so from vectorizing loops over arrays.
  emitLns [
    "#if defined(__clang__)",
    "#pragma clang diagnostic ignored \"-Wunused-parameter\"",
    "#pragma clang diagnostic ignored \"-Wunused-label\"",
    "#elif defined(__GNUC__) && !defined(__CLANG__)",
    "#pragma GCC diagnostic ignored \"-Wunused-parameter\"",
    "#pragma GCC diagnostic ignored \"-Wunused-label\"",
    "#pragma GCC diagnostic ignored \"-Wunused-but-set-variable\"",
    "#endif",
    "#ifdef __cplusplus",
    "extern \"C\" {",
    "#endif"
  ]

def ctorScalarSizeExpression (usize : Nat) (ssize : Nat) : String :=
  if usize == 0 then
    s!"{ssize}"
  else if ssize == 0 then
    s!"sizeof(size_t)*{usize}"
  else
    s!"sizeof(size_t)*{usize} + {ssize}"

structure GroundState where
  auxCounter : Nat := 0

abbrev GroundM := StateRefT GroundState EmitM

partial def emitGroundDecl (decl : Decl .impure) (cppBaseName : String) : EmitM Unit := do
  let some ground := getSimpleGroundExpr (← getEnv) decl.name | unreachable!
  discard <| compileGround ground |>.run {}
where
  compileGround (e : SimpleGroundExpr) : GroundM Unit := do
    let valueName ← compileGroundToValue e
    let declPrefix := if isClosedTermName (← getEnv) decl.name then "static" else "LEAN_EXPORT"
    emitLn <| s!"{declPrefix} const lean_object* {cppBaseName} = (const lean_object*)&{valueName};"

  compileGroundToValue (e : SimpleGroundExpr) : GroundM String := do
    match e with
    | .ctor cidx objArgs usizeArgs scalarArgs =>
      let val ← compileCtor cidx objArgs usizeArgs scalarArgs
      mkValueCLit "lean_ctor_object" val
    | .string data =>
      let leanStringTag := 249
      let header := mkHeader 0 0 leanStringTag
      let size := data.utf8ByteSize + 1 -- null byte
      let length := data.length
      let data : String := quoteString data
      mkValueCLit
        "lean_string_object"
        s!"\{.m_header = {header}, .m_size = {size}, .m_capacity = {size}, .m_length = {length}, .m_data = {data}}"
    | .pap func args =>
      let numFixed := args.size
      let leanClosureTag := 245
      let header := mkHeader s!"sizeof(lean_closure_object) + sizeof(void*)*{numFixed}" 0 leanClosureTag
      let funPtr := s!"(void*){← toCName func}"
      let arity := (← getImpureSignature? func).get!.params.size
      let args ← args.mapM groundArgToCLit
      let argArray := String.intercalate "," args.toList
      mkValueCLit
        "lean_closure_object"
        s!"\{.m_header = {header}, .m_fun = {funPtr}, .m_arity = {arity}, .m_num_fixed = {numFixed}, .m_objs = \{{argArray}} }"
    | .nameMkStr args =>
      let obj ← groundNameMkStrToCLit args
      mkValueCLit "lean_ctor_object" obj
    | .array elems =>
      let leanArrayTag := 246
      let header := mkHeader s!"sizeof(lean_array_object) + sizeof(void*)*{elems.size}" 0 leanArrayTag
      let elemLits ← elems.mapM groundArgToCLit
      let dataArray := String.intercalate "," elemLits.toList
      mkValueCLit
        "lean_array_object"
        s!"\{.m_header = {header}, .m_size = {elems.size}, .m_capacity = {elems.size}, .m_data = \{{dataArray}}}"
    | .byteArray data =>
      let leanScalarArrayTag := 248
      let elemSize : Nat := 1
      let header := mkHeader s!"sizeof(lean_sarray_object) + {data.size}" elemSize leanScalarArrayTag
      let dataLits := data.map toString
      let dataArray := String.intercalate "," dataLits.toList
      mkValueCLit
        "lean_sarray_object"
        s!"\{.m_header = {header}, .m_size = {data.size}, .m_capacity = {data.size}, .m_data = \{{dataArray}}}"
    | .reference refDecl => findValueDecl refDecl

  mkValueName (name : String) : String :=
    name ++ "_value"

  mkAuxValueName (name : String) (idx : Nat) : String :=
    mkValueName name ++ s!"_aux_{idx}"

  mkAuxDecl (type value : String) : GroundM String := do
    let idx ← modifyGet fun s => (s.auxCounter, { s with auxCounter := s.auxCounter + 1 })
    let name := mkAuxValueName cppBaseName idx
    emitLn <| s!"static const {type} {name} = {value};"
    return name

  mkValueCLit (type value : String) : GroundM String := do
    let valueName := mkValueName cppBaseName
    emitLn <| s!"static const {type} {valueName} = {value};"
    return valueName

  groundNameMkStrToCLit (args : Array (Name × UInt64)) : GroundM String := do
    assert! args.size > 0
    if h : args.size = 1 then
      let (ref, hash) := args[0]
      let hash := uint64ToByteArrayLE hash
      compileCtor 1 #[.tagged 0, .reference ref] #[] hash
    else
      let (ref, hash) := args.back!
      let args := args.pop
      let lit ← groundNameMkStrToCLit args
      let auxName ← mkAuxDecl "lean_ctor_object" lit
      let hash := uint64ToByteArrayLE hash
      compileCtor 1 #[.rawReference auxName, .reference ref] #[] hash

  groundArgToCLit (a : SimpleGroundArg) : GroundM String := do
    match a with
    | .tagged val => return s!"((lean_object*)(((size_t)({val}) << 1) | 1))"
    | .reference decl =>  return s!"((lean_object*)&{← findValueDecl decl})"
    | .rawReference decl => return s!"((lean_object*)&{decl})"

  findValueDecl (decl : Name) : GroundM String := do
    let mut decl := decl
    while true do
      if let some (.reference ref) := getSimpleGroundExpr (← getEnv) decl then
        decl := ref
      else
        break
    return mkValueName (← toCName decl)

  compileCtor (cidx : Nat) (objArgs : Array SimpleGroundArg) (usizeArgs : Array UInt64)
      (scalarArgs : Array UInt8) : GroundM String := do
    let header := mkCtorHeader objArgs.size usizeArgs.size scalarArgs.size cidx
    let objArgs ← objArgs.mapM groundArgToCLit
    let usizeArgs : Array String := usizeArgs.map fun val => s!"(lean_object*)(size_t)({val}ULL)"
    assert! scalarArgs.size % 8 == 0
    let scalarArgs : Array String := Id.run do
      let chunks := scalarArgs.size / 8
      let mut packed := Array.emptyWithCapacity chunks
      for h : idx in 0...chunks do
        have : idx * 8 + 7 < scalarArgs.size := by
          have : idx < scalarArgs.size / 8 := Std.Rco.lt_upper_of_mem h
          omega
        let b1 := scalarArgs[idx * 8]
        let b2 := scalarArgs[idx * 8 + 1]
        let b3 := scalarArgs[idx * 8 + 2]
        let b4 := scalarArgs[idx * 8 + 3]
        let b5 := scalarArgs[idx * 8 + 4]
        let b6 := scalarArgs[idx * 8 + 5]
        let b7 := scalarArgs[idx * 8 + 6]
        let b8 := scalarArgs[idx * 8 + 7]
        let lit := s!"LEAN_SCALAR_PTR_LITERAL({b1}, {b2}, {b3}, {b4}, {b5}, {b6}, {b7}, {b8})"
        packed := packed.push lit
      return packed
    let argArray := String.intercalate "," (objArgs ++ usizeArgs ++ scalarArgs).toList
    return s!"\{.m_header = {header}, .m_objs = \{{argArray}}}"

  mkCtorHeader (numObjs : Nat) (usize : Nat) (ssize : Nat) (tag : Nat) : String :=
    let size := s!"sizeof(lean_ctor_object) + sizeof(void*)*{numObjs} + {ctorScalarSizeExpression usize ssize}"
    mkHeader size numObjs tag

  mkHeader {α : Type} [ToString α] (csSz : α) (other : Nat) (tag : Nat) : String :=
    s!"\{.m_rc = 0, .m_cs_sz = {csSz}, .m_other = {other}, .m_tag = {tag}}"

def toOnceTokenName (cppBaseName : String) : String :=
  s!"{cppBaseName}_once"

@[inline]
def paramsWithoutVoid (ps : Array (Param .impure)) :=
  ps.filter (!·.type.isVoid)

@[inline]
def paramsWithoutErased (ps : Array (Param .impure)) :=
  ps.filter (!·.type.isErased)

/-- Struct values over this many bytes are passed to and returned from Lean functions by pointer. -/
unsafe def evalBytesUnsafe (env : Environment) (opts : Options) (n : Name) :
    Except String ByteArray :=
  env.evalConst ByteArray opts n (checkMeta := false)

/-- The value of the closed term `n` of an `[unboxed_array]` type, run by the interpreter, which
boxes it as a byte array of its bytes. -/
@[implemented_by evalBytesUnsafe]
opaque evalBytes (env : Environment) (opts : Options) (n : Name) : Except String ByteArray

/--
Constant tables up to this many bytes stay filled in when first read: Clang folds a comparison of
an element of a constant global into bit tests on the index, in a loop's function before inlining
gives the loop its start, which then is no longer unrolled (a 16-byte table, 1.7x -> 2.2x of C).
-/
def constTableMinSize : Nat := 33

/--
The closed terms of `[unboxed_array]` types this module computes, by their value: a table such
as `double m[16]`, computed from constants, that C would fold into the code reading it, is
otherwise filled in when first read, behind a check the C compiler cannot see through.
-/
def planConstTables : EmitM Unit := do
  let env ← getEnv
  let mut tables := {}
  for d in ← getLocalDecls do
    unless d.params.isEmpty && isClosedTermName env d.name do continue
    let some (typeName, ssize) := d.type.struct? | continue
    unless unboxedArrayAttr.hasTag env typeName && constTableMinSize ≤ ssize do continue
    -- A closed term the interpreter cannot run, as one calling another module's code it has
    -- neither the code nor the compiled function of, is computed when first read instead.
    if let .ok bytes := evalBytes env (← getOptions) d.name then
      if bytes.size == ssize then tables := tables.insert d.name bytes
  modify fun s => { s with constTables := tables }

/--
For each parameter of `name`, whether it is a `Bool`, which C declares `_Bool`: the C compiler then
knows it is 0 or 1, as C's `bool`, and treats a loop's toggled flag as C's (Clang merges it with
the index's parity, which it does not for a byte it must test against 0). Passed as `uint8_t` is,
a zero-extended byte, so a module that declares it `uint8_t`, not seeing the function's mono
declaration, calls it alike. Not for extern and exported functions, whose C types are their own.
-/
def boolParamFlags (name : Name) (params : Array (Param .impure)) : EmitM (Array Bool) := do
  let env ← getEnv
  let none' := params.map fun _ => false
  if (getExternAttrData? env name).isSome || (getExportNameFor? env name).isSome then return none'
  let some mono ← getMonoDecl? name | return none'
  if mono.params.size != params.size then return none'
  return (mono.params.zip params).map fun (m, p) =>
    m.type.isConstOf ``Bool && p.type == ImpureType.uint8

/-- `ty`'s C type, `_Bool` for a `Bool` parameter (`boolParamFlags`). -/
def paramCType (ty : Expr) (isBool : Bool) : String :=
  if isBool then "_Bool" else ty.toCType

def emitFnDecls : EmitM Unit := do
  (← getOtherModuleDecls).forM fun sig => do
    match getExternNameFor (← getEnv) `c sig.name with
    | some externName => emitExternDecl sig externName
    | none => emitFnDeclStandard sig true
  (← getLocalDecls).forM fun decl => do
    match getExternNameFor (← getEnv) `c decl.name with
    | some externName => emitExternDecl decl.toSignature externName
    | none => emitFnDecl decl false
where
  emitExternDecl (sig : Signature .impure) (externName : String) : EmitM Unit := do
    let env ← getEnv
    let extC := isExternC env sig.name
    emitFnDeclAux sig externName extC

  emitFnDecl (decl : Decl .impure) (isExternal : Bool) : EmitM Unit := do
    let env ← getEnv
    let cppBaseName ← toCName decl.name
    if isSimpleGroundDecl env decl.name then
      emitGroundDecl decl cppBaseName
    else if isClosedTermName env decl.name then
      emitFnDeclClosed decl cppBaseName
    else
      emitFnDeclStandard decl.toSignature isExternal

  emitFnDeclClosed (decl : Decl .impure) (cppBaseName : String) : EmitM Unit := do
    if let some bytes := (← get).constTables[decl.name]? then
      let elems := ", ".intercalate (bytes.toList.map toString)
      emitLn s!"static const {decl.type.toCType} {cppBaseName} = \{\{{elems}}};"
      return
    emitLn s!"static lean_once_cell_t {toOnceTokenName cppBaseName} = LEAN_ONCE_CELL_INITIALIZER;"
    emitLn s!"static {decl.type.toCType} {cppBaseName};"
    if decl.type.isStruct then
      emitLn s!"static void {← toCInitName decl.name}_into(void*);"

  emitFnDeclStandard (sig : Signature .impure) (isExternal : Bool) : EmitM Unit := do
    let env ← getEnv
    let cppBaseName ← toCName sig.name
    emitFnDeclAux sig cppBaseName isExternal

  emitFnDeclAux (sig : Signature .impure) (cppBaseName : String) (isExternal : Bool) :
      EmitM Unit := do
    let ps := sig.params
    let env ← getEnv

    if ps.isEmpty then
      if isExternal then
        emit "extern "
      else
        emit "LEAN_EXPORT "
    else if !isExternal then
      emit "LEAN_EXPORT "
    let refABI := usesRefABI env sig
    let retRef := refABI && isByRef sig.type
    emit <| (if retRef then "void" else sig.type.toCType) ++ " " ++ cppBaseName
    unless ps.isEmpty do
      emit "("
      let flags ← boolParamFlags sig.name ps
      -- We omit void parameters, note that they are guaranteed not to occur in boxed functions
      let flags := (ps.zip flags).filter (!·.1.type.isVoid) |>.map (·.2)
      let ps := paramsWithoutVoid ps
      -- We omit erased parameters for extern constants
      let (ps, flags) := if isExternC env sig.name then
          ((ps.zip flags).filter (!·.1.type.isErased)).unzip
        else (ps, flags)
      if ps.size > closureMaxArgs && isBoxedName sig.name then
        emit "lean_object**"
      else
        if retRef then
          emit sig.type.toCType; emit "*"
          if ps.size > 0 then emit ", "
        ps.size.forM fun i _ => do
          if i > 0 then emit ", "
          emit (paramCType ps[i].type (flags[i]?.getD false))
          if refABI && isByRef ps[i].type then emit "*"
      emit ")"
    emitLn ";"

def offsetExpression (i : Nat) (offset : Nat) : String :=
  if i > 0 then
    if offset > 0 then
      s!"sizeof(void*)*{i} + {offset}"
    else
      s!"sizeof(void*)*{i}"
  else
    s!"{offset}"

def isTailCall (code : Code .impure) : EmitM Bool  :=
  match code with
  | .let { fvarId := fvarId, value := .fap declName _, .. } (.return fvarId') =>
    return fvarId == fvarId' && (← getCurrFn) == declName
  | _ => return false

/-- The join points declared in `code`, by variable. -/
partial def collectJps (code : Code .impure) (acc : FVarIdMap (Code .impure) := {}) :
    FVarIdMap (Code .impure) :=
  match code with
  | .jp decl k => collectJps k (collectJps decl.value (acc.insert decl.fvarId decl.value))
  | .let _ k | .del (k := k) .. | .dec (k := k) .. | .inc (k := k) .. | .setTag (k := k) ..
  | .sset (k := k) .. | .uset (k := k) .. | .oset (k := k) .. | .fun _ k _ => collectJps k acc
  | .cases c => c.alts.foldl (init := acc) fun acc alt => collectJps alt.getCode acc
  | .return .. | .jmp .. | .unreach .. => acc

/-- The variables `code` uses, including in the join points it may jump to. -/
partial def usedFrom (jps : FVarIdMap (Code .impure)) (code : Code .impure) : FVarIdHashSet :=
  go [code] {} {}
where
  go (todo : List (Code .impure)) (visited : FVarIdHashSet) (acc : FVarIdHashSet) : FVarIdHashSet :=
    match todo with
    | [] => acc
    | c :: todo =>
      let used := c.collectUsed
      let next := used.fold (init := (([] : List (Code .impure)), visited)) fun (n, v) x =>
        match jps.get? x with
        | some body => if v.contains x then (n, v) else (body :: n, v.insert x)
        | none => (n, v)
      go (next.1 ++ todo) next.2 (used.fold (init := acc) fun acc x => acc.insert x)

/-- The array an element write `x := uarrSet* src ..` in `code` writes. -/
partial def findWrite (x : FVarId) (code : Code .impure) : Option FVarId :=
  match code with
  | .let decl k =>
    if decl.fvarId == x then
      match decl.value with
      | .fap f args => match unboxedArrayAccessArgs? f args with
        | some (Arg.fvar src, _, some _) => some src
        | _ => none
      | _ => none
    else findWrite x k
  | .jp decl k => (findWrite x decl.value).or (findWrite x k)
  | .del (k := k) .. | .dec (k := k) .. | .inc (k := k) .. | .setTag (k := k) ..
  | .sset (k := k) .. | .uset (k := k) .. | .oset (k := k) .. | .fun _ k _ => findWrite x k
  | .cases c => c.alts.foldl (init := none) fun r alt => r.or (findWrite x alt.getCode)
  | .return .. | .jmp .. | .unreach .. => none
/-- The variable an in-place result names. -/
partial def inPlaceRoot (aliases : FVarIdHashSet) (x : FVarId) (code : Code .impure) : FVarId :=
  match findWrite x code with
  | some src => if aliases.contains x then inPlaceRoot aliases src code else x
  | none => x
/-- The arguments of the jumps to each join point in `code`. -/
partial def collectJumps (code : Code .impure) (acc : FVarIdMap (Array (Array (Arg .impure)))) :
  FVarIdMap (Array (Array (Arg .impure))) :=
  match code with
  | .jmp jp args => acc.insert jp ((acc.getD jp #[]).push args)
  | .jp decl k => collectJumps k (collectJumps decl.value acc)
  | .let _ k | .del (k := k) .. | .dec (k := k) .. | .inc (k := k) .. | .setTag (k := k) ..
  | .sset (k := k) .. | .uset (k := k) .. | .oset (k := k) .. | .fun _ k _ => collectJumps k acc
  | .cases c => c.alts.foldl (init := acc) fun acc alt => collectJumps alt.getCode acc
  | .return .. | .unreach .. => acc

/--
The variables bound to a struct-typed closed term in `code`. Each names the term's global, as C reads
a `static const` table where it is: a copy would cost a copy of the whole value on every read, for
a table read in a loop on every iteration.
-/
partial def planGlobalReads (code : Code .impure) : EmitM FVarIdHashSet :=
  go code {}
where
  go (code : Code .impure) (acc : FVarIdHashSet) : EmitM FVarIdHashSet := do
    match code with
    | .let decl k =>
      let acc ← match decl.value with
        | .fap f #[] =>
          if decl.type.isStruct && isClosedTermName (← getEnv) f then pure (acc.insert decl.fvarId)
          else pure acc
        | _ => pure acc
      go k acc
    | .jp decl k => go k (← go decl.value acc)
    | .del (k := k) .. | .dec (k := k) .. | .inc (k := k) .. | .setTag (k := k) ..
    | .sset (k := k) .. | .uset (k := k) .. | .oset (k := k) .. | .fun _ k _ => go k acc
    | .cases c => c.alts.foldlM (init := acc) fun acc alt => go alt.getCode acc
    | .return .. | .jmp .. | .unreach .. => return acc

/-- The code after each join point's declaration in `code`: where the jumps to it are. -/
partial def collectJpConts (code : Code .impure) (acc : FVarIdMap (Code .impure) := {}) :
    FVarIdMap (Code .impure) :=
  match code with
  | .jp decl k => collectJpConts k (collectJpConts decl.value (acc.insert decl.fvarId k))
  | .let _ k | .del (k := k) .. | .dec (k := k) .. | .inc (k := k) .. | .setTag (k := k) ..
  | .sset (k := k) .. | .uset (k := k) .. | .oset (k := k) .. | .fun _ k _ => collectJpConts k acc
  | .cases c => c.alts.foldl (init := acc) fun acc alt => collectJpConts alt.getCode acc
  | .return .. | .jmp .. | .unreach .. => acc

/-- The variables `code` binds: its lets and join point parameters. -/
partial def boundIn (code : Code .impure) (acc : FVarIdHashSet := {}) : FVarIdHashSet :=
  match code with
  | .let decl k => boundIn k (acc.insert decl.fvarId)
  | .jp decl k =>
    boundIn k (boundIn decl.value (decl.params.foldl (init := acc) (·.insert ·.fvarId)))
  | .del (k := k) .. | .dec (k := k) .. | .inc (k := k) .. | .setTag (k := k) ..
  | .sset (k := k) .. | .uset (k := k) .. | .oset (k := k) .. | .fun _ k _ => boundIn k acc
  | .cases c => c.alts.foldl (init := acc) fun acc alt => boundIn alt.getCode acc
  | .return .. | .jmp .. | .unreach .. => acc

/-- Gives the variable `x` the C name of `name`'s variable. -/
def renameBinder (x : FVarId) (name : Name) : EmitM Unit :=
  modifyLCtx fun lctx =>
    if let some p := lctx.paramsImpure[x]? then lctx.addParam (pu := .impure) { p with binderName := name }
    else if let some d := lctx.letDeclsImpure[x]? then lctx.addLetDecl { d with binderName := name }
    else lctx

/-- The variables `code` binds: its lets and its join points' parameters. -/
partial def boundVars (code : Code .impure) (acc : Array FVarId := #[]) : Array FVarId :=
  match code with
  | .let decl k => boundVars k (acc.push decl.fvarId)
  | .jp decl k => boundVars k (boundVars decl.value (acc ++ decl.params.map (·.fvarId)))
  | .cases c => c.alts.foldl (init := acc) fun acc alt => boundVars alt.getCode acc
  | .del (k := k) .. | .dec (k := k) .. | .inc (k := k) .. | .setTag (k := k) ..
  | .sset (k := k) .. | .uset (k := k) .. | .oset (k := k) .. | .fun _ k _ => boundVars k acc
  | .return .. | .jmp .. | .unreach .. => acc

/-- Renames `x`, and every variable in `code` sharing its C variable (named as it is), to `name`. -/
def renameSharing (code : Code .impure) (x : FVarId) (name : Name) : EmitM Unit := do
  let old ← getBinderName x
  for y in boundVars code do
    if (← getBinderName y) == old then renameBinder y name
  renameBinder x name

/-- `code` with each let's binder name the one its variable has now: planning renames variables
that share a C variable (`planInPlaceWrites`), and a let's statement is emitted from its binder. -/
partial def syncBinderNames (code : Code .impure) : EmitM (Code .impure) := do
  match code with
  | .let decl k =>
    let name ← getBinderName decl.fvarId
    let decl := if name == decl.binderName then decl else { decl with binderName := name }
    return .let decl (← syncBinderNames k)
  | .jp decl k =>
    let decl ← decl.updateValue (← syncBinderNames decl.value)
    return code.updateFun! decl (← syncBinderNames k)
  | .cases c =>
    let alts ← c.alts.mapMonoM fun alt => return alt.updateCode (← syncBinderNames alt.getCode)
    return code.updateAlts! alts
  | .del fvarId k info => return .del fvarId (← syncBinderNames k) info
  | .dec fvarId n check persistent objs? k info =>
    return .dec fvarId n check persistent objs? (← syncBinderNames k) info
  | .inc fvarId n check persistent k info => return .inc fvarId n check persistent (← syncBinderNames k) info
  | .setTag fvarId cidx k info => return .setTag fvarId cidx (← syncBinderNames k) info
  | .sset fvarId i offset y ty k info => return .sset fvarId i offset y ty (← syncBinderNames k) info
  | .uset fvarId i y k info => return .uset fvarId i y (← syncBinderNames k) info
  | .oset fvarId i y k info => return .oset fvarId i y (← syncBinderNames k) info
  | .fun .. | .return .. | .jmp .. | .unreach .. => return code

/-- The types of the variables `code` binds. -/
partial def collectLetTypes (code : Code .impure) (acc : Array Expr := #[]) : Array Expr :=
  match code with
  | .let decl k => collectLetTypes k (acc.push decl.type)
  | .jp decl k => collectLetTypes k (collectLetTypes decl.value (acc ++ decl.params.map (·.type)))
  | .cases c => c.alts.foldl (init := acc) fun acc alt => collectLetTypes alt.getCode acc
  | .del (k := k) .. | .dec (k := k) .. | .inc (k := k) .. | .setTag (k := k) ..
  | .sset (k := k) .. | .uset (k := k) .. | .oset (k := k) .. | .fun _ k _ => collectLetTypes k acc
  | .return .. | .jmp .. | .unreach .. => acc

/--
The element writes `x := uarrSet* s n i v` on an `[unboxed_array]` value `s` that nothing reads
afterwards, neither the code after it nor a join point it may jump to: they are done on `s`
itself, which `x` then names. Otherwise each write would copy the whole array, as C would for
`t = s; t[i] = v;`.
-/
partial def planInPlaceWrites (code : Code .impure) : EmitM (FVarIdHashSet × FVarIdHashSet) := do
  let jps := collectJps code
  let writes ← go code jps {}
  planJpParams code jps writes
where
  /--
  A join point's struct parameter `p` that every jump passes the same value `r` (or a write done in
  place on it), which its body does not otherwise use, shares `r`'s C variable: jumping to it then
  copies nothing, where a loop body would copy a whole array at each join. `p` takes `r`'s name
  when `r` is a function parameter; `r`, and each variable sharing its C variable, takes `p`'s
  when `r` is bound after the join point, where `p` is in scope (the second set).
  -/
  planJpParams (code : Code .impure) (jps : FVarIdMap (Code .impure)) (acc : FVarIdHashSet) :
      EmitM (FVarIdHashSet × FVarIdHashSet) := do
    let params := (← read).currParams.map (·.fvarId)
    let conts := collectJpConts code
    let all := boundIn code
    -- Each variable's C variable, by name: in-place writes share their array's.
    let nameOf (x : FVarId) : EmitM Name := getBinderName x
    -- The scope of a join point parameter: the code after its join point's declaration.
    let mut scopeOf : FVarIdMap FVarIdHashSet := {}
    -- Union-find over C variable names: an edge joins a parameter and the value every jump to it
    -- passes, when its join point's body does not otherwise use that value.
    let mut parent : Std.HashMap Name Name := {}
    let find (parent : Std.HashMap Name Name) (n : Name) : Name := Id.run do
      let mut n := n
      for _ in [0:1000] do
        match parent[n]? with
        | some m => if m == n then return n else n := m
        | none => return n
      return n
    for (jp, argss) in (collectJumps code {}).toList do
      let some jpDecl ← findFunDecl? (pu := .impure) jp | continue
      let some body := jps.get? jp | continue
      let used := body.collectUsed
      let scope := (conts.get? jp).map boundIn |>.getD {}
      for h : i in *...jpDecl.params.size do
        let p := jpDecl.params[i]
        unless p.type.isStruct do continue
        let roots := argss.filterMap fun args => match args[i]? with
          | some (Arg.fvar x) => some (inPlaceRoot acc x code)
          | _ => none
        let some r := roots[0]? | continue
        unless roots.size == argss.size && roots.all (· == r) do continue
        if used.contains r || (← read).globalReads.contains r then continue
        unless params.contains r || scope.contains r do continue
        scopeOf := scopeOf.insert p.fvarId scope
        let a := find parent (← nameOf p.fvarId)
        let b := find parent (← nameOf r)
        if a != b then parent := parent.insert b a
    -- Each class's name: its function parameter's, or its join point parameter's whose scope holds
    -- every other member, so that it is declared where all of them are visible.
    let mut members : Std.HashMap Name (Array FVarId) := {}
    for x in params ++ all.toList do
      let n ← nameOf x
      if parent.contains n || parent.toList.any (·.2 == n) then
        members := members.alter (find parent n) fun ms? => some ((ms?.getD #[]).push x)
    let mut coalesced : FVarIdHashSet := {}
    for (_, ms) in members.toList do
      let ps := ms.filter params.contains
      let rep? : Option FVarId ←
        if ps.size > 1 then pure none
        else if let some q := ps[0]? then pure (some q)
        else pure <| ms.find? fun m => (scopeOf.get? m).any fun sc =>
          ms.all fun x => x == m || sc.contains x
      let some rep := rep? | continue
      let repName ← nameOf rep
      for x in ms do
        if x != rep && !params.contains x then
          renameBinder x repName
          coalesced := coalesced.insert x
    return (acc, coalesced)
  go (code : Code .impure) (jps : FVarIdMap (Code .impure)) (acc : FVarIdHashSet) :
      EmitM FVarIdHashSet := do
    match code with
    | .let decl k =>
      let mut acc := acc
      if let .fap f args := decl.value then
        if let some (Arg.fvar src, _, some _) := unboxedArrayAccessArgs? f args then
          if (← getType src).isStruct && !(usedFrom jps k).contains src &&
              !(← read).globalReads.contains src then
            let name ← getBinderName src
            modifyLCtx fun lctx => lctx.addLetDecl { decl with binderName := name }
            acc := acc.insert decl.fvarId
      go k jps acc
    | .jp decl k => go k jps (← go decl.value jps acc)
    | .del (k := k) .. | .dec (k := k) .. | .inc (k := k) .. | .setTag (k := k) ..
    | .sset (k := k) .. | .uset (k := k) .. | .oset (k := k) .. | .fun _ k _ => go k jps acc
    | .cases c => c.alts.foldlM (init := acc) fun acc alt => go alt.getCode jps acc
    | .return .. | .jmp .. | .unreach .. => return acc

/--
The arguments passed by pointer (`usesRefABI`) that each call in `code` copies first: those whose
variable, or a variable sharing its C variable (`planInPlaceWrites`), the code after the call uses,
since the callee may write them in place, and a variable passed twice.
-/
partial def planRefCopies (code : Code .impure) :
    EmitM (Std.HashSet (FVarId × FVarId) × Array (FVarId × FVarId)) := do
  let jps := collectJps code
  go code jps ({}, #[])
where
  /-
  The second array: results `x` returned through `_ret` into the variable `y` of an argument passed
  as it is, of the same type. The callee writes `_ret` only when it returns, after its last read of
  the argument, and the caller no longer uses `y`, so `x` can be `y`: a loop taking an array and
  returning it updated then writes it where it is, with no copy back.
  -/
  go (code : Code .impure) (jps : FVarIdMap (Code .impure))
      (acc : Std.HashSet (FVarId × FVarId) × Array (FVarId × FVarId)) :
      EmitM (Std.HashSet (FVarId × FVarId) × Array (FVarId × FVarId)) := do
    match code with
    | .let decl k =>
      let mut (copies, into) := acc
      if let .fap fn args := decl.value then
        if let some sig ← getImpureSignature? fn then
          if usesRefABI (← getEnv) sig && !(← isTailCall code) then
            let mut usedNames : Std.HashSet Name := {}
            for x in (usedFrom jps k).toList do
              usedNames := usedNames.insert (← getBinderName x)
            let mut passed : Std.HashSet Name := {}
            let mut target : Option FVarId := none
            let readOnly := (← getThe State).readOnlyParams.getD fn #[]
            for p in sig.params, a in args, j in [0:sig.params.size] do
              if isByRef p.type then
                if let .fvar x := a then
                  let name ← getBinderName x
                  let live := usedNames.contains name || (← read).globalReads.contains x
                  if passed.contains name || (live && !readOnly[j]?.getD false) then
                    copies := copies.insert (decl.fvarId, x)
                  else if !live && target.isNone && isByRef sig.type && (← getType x) == decl.type then
                    target := some x
                  passed := passed.insert name
            if let some y := target then
              into := into.push (decl.fvarId, y)
      go k jps (copies, into)
    | .jp decl k => go k jps (← go decl.value jps acc)
    | .del (k := k) .. | .dec (k := k) .. | .inc (k := k) .. | .setTag (k := k) ..
    | .sset (k := k) .. | .uset (k := k) .. | .oset (k := k) .. | .fun _ k _ => go k jps acc
    | .cases c => c.alts.foldlM (init := acc) fun acc alt => go alt.getCode jps acc
    | .return .. | .jmp .. | .unreach .. => return acc

/--
Which of the current function's parameters its code, as planned, never writes: no other variable
shares its C variable (an in-place write, a coalesced join point parameter, a result written into
it), its tail calls pass it back as it is, and it is passed by pointer only to parameters that are
themselves read-only.
-/
partial def readOnlyParams (fn : Name) (ps : Array (Param .impure)) (code : Code .impure) :
    EmitM (Array Bool) := do
  let mut names : Std.HashMap Name Nat := {}
  for x in (boundIn code).toList do
    let n ← getBinderName x
    names := names.insert n (names.getD n 0 + 1)
  let written ← go code {}
  ps.mapM fun p => do
    return isByRef p.type && !names.contains p.binderName && !written.contains p.binderName
where
  go (code : Code .impure) (acc : Std.HashSet Name) : EmitM (Std.HashSet Name) := do
    match code with
    | .let decl k =>
      let mut acc := acc
      if let .fap f args := decl.value then
        if let some sig ← getImpureSignature? f then
          if f == fn && (k matches .return _) then
            -- A tail call assigns each parameter its argument.
            for q in ps, a in args do
              if let .fvar x := a then
                if (← getBinderName x) != q.binderName then acc := acc.insert q.binderName
              else acc := acc.insert q.binderName
          else if usesRefABI (← getEnv) sig then
            let readOnly := (← getThe State).readOnlyParams.getD f #[]
            for q in sig.params, a in args, j in [0:sig.params.size] do
              if isByRef q.type && !readOnly[j]?.getD false then
                if let .fvar x := a then
                  unless (← read).refCopies.contains (decl.fvarId, x) do
                    acc := acc.insert (← getBinderName x)
      go k acc
    | .jp decl k => go k (← go decl.value acc)
    | .del (k := k) .. | .dec (k := k) .. | .inc (k := k) .. | .setTag (k := k) ..
    | .sset (k := k) .. | .uset (k := k) .. | .oset (k := k) .. | .fun _ k _ => go k acc
    | .cases c => c.alts.foldlM (init := acc) fun acc alt => go alt.getCode acc
    | .return .. | .jmp .. | .unreach .. => return acc

/-- The C name of the value a function returning through `_ret` builds there (`planReturnInPlace`). -/
def retValueName : Name := `_retv

/--
The struct results that `code` builds by a constructor, field by field, and returns at once: built
in `*_ret` itself
rather than in a local copied there. Only when no parameter has the result's type, since a caller
may pass such an argument's storage as `_ret` (`planRefCopies`), which building would overwrite
while the argument is still read.
-/
partial def planReturnInPlace (resultType : Expr) (code : Code .impure) (acc : Array FVarId := #[]) :
    Array FVarId :=
  match code with
  | .let decl k =>
    -- Only a constructor builds its value from nothing; an element write, for one, names the
    -- array it writes (`planInPlaceWrites`).
    let acc := if decl.type == resultType && decl.value matches .ctor .. &&
        buildsThenReturns decl.fvarId k then acc.push decl.fvarId
      else acc
    planReturnInPlace resultType k acc
  | .jp decl k => planReturnInPlace resultType k (planReturnInPlace resultType decl.value acc)
  | .del (k := k) .. | .dec (k := k) .. | .inc (k := k) .. | .setTag (k := k) ..
  | .sset (k := k) .. | .uset (k := k) .. | .oset (k := k) .. | .fun _ k _ =>
    planReturnInPlace resultType k acc
  | .cases c => c.alts.foldl (init := acc) fun acc alt => planReturnInPlace resultType alt.getCode acc
  | .return .. | .jmp .. | .unreach .. => acc
where
  buildsThenReturns (x : FVarId) (k : Code .impure) : Bool :=
    match k with
    | .sset y _ _ _ _ k _ => y == x && buildsThenReturns x k
    | .return y => y == x
    | _ => false

/-- The code after each let and the body after each join point's parameters: where their
variables are live. -/
partial def collectConts (code : Code .impure) (acc : FVarIdMap (Code .impure) := {}) :
    FVarIdMap (Code .impure) :=
  match code with
  | .let decl k => collectConts k (acc.insert decl.fvarId k)
  | .jp decl k =>
    let acc := decl.params.foldl (init := acc) fun acc p => acc.insert p.fvarId decl.value
    collectConts k (collectConts decl.value acc)
  | .del (k := k) .. | .dec (k := k) .. | .inc (k := k) .. | .setTag (k := k) ..
  | .sset (k := k) .. | .uset (k := k) .. | .oset (k := k) .. | .fun _ k _ => collectConts k acc
  | .cases c => c.alts.foldl (init := acc) fun acc alt => collectConts alt.getCode acc
  | .return .. | .jmp .. | .unreach .. => acc

/-- The self tail calls in `code`, by their arguments. -/
partial def collectTailCalls (fn : Name) (code : Code .impure) (acc : Array (Array (Arg .impure)) := #[]) :
    Array (Array (Arg .impure)) :=
  match code with
  | .let decl k =>
    let acc := match decl.value, k with
      | .fap f args, .return y => if f == fn && y == decl.fvarId then acc.push args else acc
      | _, _ => acc
    collectTailCalls fn k acc
  | .jp decl k => collectTailCalls fn k (collectTailCalls fn decl.value acc)
  | .del (k := k) .. | .dec (k := k) .. | .inc (k := k) .. | .setTag (k := k) ..
  | .sset (k := k) .. | .uset (k := k) .. | .oset (k := k) .. | .fun _ k _ => collectTailCalls fn k acc
  | .cases c => c.alts.foldl (init := acc) fun acc alt => collectTailCalls fn alt.getCode acc
  | .return .. | .jmp .. | .unreach .. => acc

/--
Struct values `x` that a self tail call passes as parameter `p`, renamed to `p`: `p` is not used
from `x`'s definition on, so `x` can be built where `p` is, and the jump back to the loop's start
copies nothing. Renaming goes by C variable, one candidate at a time, so a later candidate sees the
earlier renames.
-/
def planTailParams (code : Code .impure) : EmitM FVarIdHashSet := do
  let ps := (← read).currParams
  let jps := collectJps code
  let conts := collectConts code
  let all := boundIn code
  let mut renamed : FVarIdHashSet := {}
  for args in collectTailCalls (← read).currFn code do
    for p in ps, a in args do
      unless p.type.isStruct do continue
      let .fvar x := a | continue
      if ps.any (·.fvarId == x) || !all.contains x || (← read).globalReads.contains x then continue
      let xName ← getBinderName x
      let pName ← getBinderName p.fvarId
      if xName == pName then continue
      unless conts.contains x do continue
      -- Every variable of `x`'s C variable, and where it is live.
      let mut sharing := #[]
      for y in all.toList do
        if (← getBinderName y) == xName then sharing := sharing.push y
      let mut free := true
      for y in sharing do
        let some ky := conts.get? y | free := false; break
        for z in (usedFrom jps ky).toList do
          if (← getBinderName z) == pName then free := false
        if let some (.let decl _) := (← findLetDecl? (pu := .impure) y).map (Code.let · (.return y)) then
          for z in (Code.let decl (.return decl.fvarId)).collectUsed.toList do
            if (← getBinderName z) == pName then free := false
      unless free do continue
      for y in sharing do
        renameBinder y pName
        renamed := renamed.insert y
  return renamed

/-- The field writes `sset x _ offset y` right after `x`'s constructor in `k`. -/
partial def fieldWrites (x : FVarId) (k : Code .impure) (acc : Array (Nat × FVarId) := #[]) :
    Array (Nat × FVarId) :=
  match k with
  | .sset y _ offset v _ k _ => if y == x then fieldWrites x k (acc.push (offset, v)) else acc
  | _ => acc

/--
Struct values rebuilt from another of their type, `x := S.mk (s.f₁) .. v ..` as an update of one
field compiles to, where `s` is not used afterwards: `x` is built in `s`'s C variable, keeping the
fields read from it where they are and writing only the others, as C updates `s.f = v` in place.
-/
partial def planCtorInPlace (code : Code .impure) :
    EmitM (FVarIdHashSet × Std.HashSet (FVarId × Nat) × Std.HashMap FVarId (FVarId × Nat)) := do
  let jps := collectJps code
  let all := boundIn code
  let conts := collectConts code
  let (ctors, same) ← go code jps all conts ({}, {})
  let aliases := (← get).pendingAliases.foldl (init := {}) fun m (p, src, off) =>
    m.insert p (src, off)
  modify fun st => { st with pendingAliases := #[] }
  return (ctors, same, aliases)
where
  /-- The array a chain of in-place element writes ending in `v` started from. -/
  writeRoot (v : FVarId) (fuel : Nat := 1000) : EmitM FVarId := do
    match fuel, findWrite v code with
    | fuel + 1, some prev =>
      if (← read).inPlace.contains v then writeRoot prev fuel else return v
    | _, _ => return v
  /-- Whether the code from `k` to the let of `x` runs straight through, reading no field of
  `src` at `off` (only other fields, by projections). -/
  untouched (src : FVarId) (off : Nat) (x : FVarId) (k : Code .impure) : Bool :=
    match k with
    | .let decl k =>
      if decl.fvarId == x then true
      else if (Code.let decl (.return decl.fvarId)).collectUsed.contains src then
        match decl.value with
        | .sproj _ o y => y == src && o != off && untouched src off x k
        | _ => false
      else untouched src off x k
    | .sset _ _ _ v _ k => v != src && untouched src off x k
    | _ => false
  go (code : Code .impure) (jps : FVarIdMap (Code .impure)) (all : FVarIdHashSet)
      (conts : FVarIdMap (Code .impure))
      (acc : FVarIdHashSet × Std.HashSet (FVarId × Nat)) :
      EmitM (FVarIdHashSet × Std.HashSet (FVarId × Nat)) := do
    match code with
    | .let decl k =>
      let mut acc := acc
      -- Only over `byRefMinSize` bytes: a small struct built anew stays in a register, where
      -- updating it in memory field by field would stall the wider load of it that follows.
      if decl.value matches .ctor .. && isByRef decl.type &&
          !unboxedArrayAttr.hasTag (← getEnv) (decl.type.struct?.map (·.1) |>.getD .anonymous) then
        -- The fields read from a struct of the same type at the offset they are written to.
        let writes := fieldWrites decl.fvarId k
        let mut kept : Array (Nat × FVarId) := #[]
        -- Array fields projected from the struct at the same offset and written in place.
        let mut aliased : Array (Nat × FVarId × FVarId) := #[]
        for (off, v) in writes do
          let some vDecl ← findLetDecl? (pu := .impure) v | continue
          if let LetValue.sproj 0 off' src _ := vDecl.value then
            if off' == off && (← getType src) == decl.type then
              kept := kept.push (off, src)
              continue
          let root ← writeRoot v
          if root == v then continue
          let some rDecl ← findLetDecl? (pu := .impure) root | continue
          if let LetValue.sproj 0 off' src _ := rDecl.value then
            if off' == off && (← getType src) == decl.type then
              if let some rk := conts.get? root then
                if untouched src off decl.fvarId rk then aliased := aliased.push (off, src, root)
        let xName ← getBinderName decl.fvarId
        let mut chosen : Option Name := none
        for src in kept.map (·.2) ++ aliased.map (·.2.1) do
          if chosen.isSome then break
          let sName ← getBinderName src
          if sName == xName then chosen := some sName; break
          if (← read).globalReads.contains src || (← read).coalesced.contains decl.fvarId then continue
          let mut dead := true
          for z in (usedFrom jps k).toList do
            if (← getBinderName z) == sName then dead := false
          if dead then
            for y in all.toList do
              if (← getBinderName y) == xName then renameBinder y sName
            chosen := some sName
        if let some sName := chosen then
          let (ctors, same) := acc
          let mut same := same
          for (off, src) in kept do
            if (← getBinderName src) == sName then same := same.insert (decl.fvarId, off)
          for (off, src, root) in aliased do
            if (← getBinderName src) == sName then
              same := same.insert (decl.fvarId, off)
              modify fun st => { st with pendingAliases := st.pendingAliases.push (root, src, off) }
          acc := (ctors.insert decl.fvarId, same)
      go k jps all conts acc
    | .jp decl k => go k jps all conts (← go decl.value jps all conts acc)
    | .del (k := k) .. | .dec (k := k) .. | .inc (k := k) .. | .setTag (k := k) ..
    | .sset (k := k) .. | .uset (k := k) .. | .oset (k := k) .. | .fun _ k _ => go k jps all conts acc
    | .cases c => c.alts.foldlM (init := acc) fun acc alt => go alt.getCode jps all conts acc
    | .return .. | .jmp .. | .unreach .. => return acc

/-- The field writes `sset x _ offset v ty` right after `x`'s constructor in `k`, with their types. -/
partial def fieldWritesTyped (x : FVarId) (k : Code .impure) (acc : Array (Nat × FVarId × Expr) := #[]) :
    Array (Nat × FVarId × Expr) :=
  match k with
  | .sset y _ offset v ty k => if y == x then fieldWritesTyped x k (acc.push (offset, v, ty)) else acc
  | _ => acc

/--
Whether `code` reaches the let of `target` by lets and field writes alone, none of them using
`avoid` (other than as the struct a field write writes) or writing an array in place.
-/
partial def reachesStraight (target : FVarId) (avoid : Option FVarId) (code : Code .impure) :
    EmitM Bool := do
  match code with
  | .let decl k =>
    if decl.fvarId == target then return true
    if let some y := avoid then
      if (Code.let decl (.return decl.fvarId)).collectUsed.contains y then return false
    if let .fap f args := decl.value then
      if (unboxedArrayAccessArgs? f args).any (·.2.2.isSome) then return false
      if let some sig ← getImpureSignature? f then
        if usesRefABI (← getEnv) sig then return false
    reachesStraight target avoid k
  | .sset _ _ _ v _ k => if avoid == some v then return false else reachesStraight target avoid k
  | _ => return false

/--
Element writes `a' := uarrSetS a n i v` of a struct `v` built just for them, field by field, some
fields read from the element itself, `sproj (uarrGetS a i)`, with nothing written in between: as C's
`a[i].f = x`, only the other fields are written, at their offsets in the array, and `v` is not
built.
-/
partial def planElemFieldWrites (code : Code .impure) :
    EmitM (Std.HashMap FVarId (Array (Nat × FVarId × Expr)) × FVarIdHashSet) := do
  let conts := collectConts code
  let mut plans := {}
  let mut unbuilt := {}
  for (x, _) in conts.toList do
    let some setDecl ← findLetDecl? (pu := .impure) x | continue
    let .fap f args := setDecl.value | continue
    unless f == `Lean.Compiler.uarrSetS do continue
    let some (.fvar a, .fvar i, some (.fvar v)) := unboxedArrayAccessArgs? f args | continue
    let some vDecl ← findLetDecl? (pu := .impure) v | continue
    unless vDecl.value matches .ctor .. do continue
    if (← read).ctorInPlace.contains v then continue
    let some vCont := conts.get? v | continue
    let some setCont := conts.get? x | continue
    -- `v` is used by its field writes and this element write only.
    if setCont.collectUsed.contains v then continue
    let fields := fieldWritesTyped v vCont
    if fields.isEmpty then continue
    unless ← reachesStraight x (some v) vCont do continue
    let aName ← getBinderName a
    let iName ← getBinderName i
    let mut changed := #[]
    for (off, val, ty) in fields do
      let mut same := false
      if let some valDecl ← findLetDecl? (pu := .impure) val then
        if let .sproj _ off' e := valDecl.value then
          if off' == off then
            if let some eDecl ← findLetDecl? (pu := .impure) e then
              if let .fap g gargs := eDecl.value then
                if g == `Lean.Compiler.uarrGetS then
                  if let some (.fvar a2, .fvar i2, none) := unboxedArrayAccessArgs? g gargs then
                    if (← getBinderName a2) == aName && (← getBinderName i2) == iName then
                      if let some eCont := conts.get? e then
                        same ← reachesStraight x none eCont
      unless same do changed := changed.push (off, val, ty)
    if changed.size == fields.size then continue
    plans := plans.insert x changed
    unbuilt := unbuilt.insert v
  return (plans, unbuilt)

def declareVars (code : Code .impure) : EmitM Bool :=
  go code false
where
  go (code : Code .impure) (didChange : Bool) : EmitM Bool := do
    match code with
    | .let decl k =>
      if ← isTailCall code then
        return didChange
      else if (← read).inPlace.contains decl.fvarId || (← read).globalReads.contains decl.fvarId ||
          (← read).coalesced.contains decl.fvarId then
        go k didChange
      else
        declareVar decl.binderName decl.type
        go k true
    | .jp decl k =>
      let ctx ← read
      let ps := decl.params.filter fun p =>
        !ctx.inPlace.contains p.fvarId && !ctx.coalesced.contains p.fvarId
      declareParams ps
      go k (didChange || !ps.isEmpty)
    | .del (k := k) .. | .dec (k := k) .. | .inc (k := k) .. | .setTag (k := k) ..
    | .sset (k := k) .. | .uset (k := k) .. | .oset (k := k) .. => go k didChange
    | .cases .. | .return .. | .jmp .. | .unreach .. => return didChange


  declareVar (binderName : Name) (type : Expr) : EmitM Unit := do
    emit type.toLocalCType; emit " "; emit binderName; emit "; "

  declareParams (ps : Array (Param .impure)) : EmitM Unit := do
    ps.forM fun p => declareVar p.binderName p.type

def emitLetDecl (decl : LetDecl .impure) : EmitM Unit := do
  match decl.value with
  | .ctor info args => emitCtor info args
  | .reset n fvarId => emitReset n fvarId
  | .reuse fvarId info update args => emitReuse fvarId info update args
  | .oproj i fvarId => emitOproj i fvarId
  | .uproj i fvarId => emitUproj i fvarId
  | .sproj n offset fvarId => emitSproj n offset fvarId
  | .fap fn args => emitFap fn args
  | .pap fn args => emitPap fn args
  | .fvar fvarId args => emitAp fvarId args
  | .box ty fvarId => emitBox ty fvarId
  | .unbox fvarId => emitUnbox fvarId
  | .isShared fvarId => emitIsShared fvarId
  | .lit v => emitLit v
  | .erased => emitErased
where
  emitAllocCtor (info : CtorInfo) : EmitM Unit :=
    emitCApp3 "lean_alloc_ctor" info.cidx info.size (ctorScalarSizeExpression info.usize info.ssize)

  emitCtorSetArgs (targetId : FVarId) (args : Array (Arg .impure)) : EmitM Unit := do
    for h : i in 0...args.size do
      let arg := args[i]
      emitCApp3 "lean_ctor_set" targetId i arg; emitLn ";"

  emitCtor (info : CtorInfo) (args : Array (Arg .impure)) : EmitM Unit := do
    -- Its changed fields are written into the array element instead (`planElemFieldWrites`).
    if (← read).unbuiltCtors.contains decl.fvarId then return
    if decl.type.isStruct && (← read).ctorInPlace.contains decl.fvarId then
      -- Rebuilt in the struct it replaces (`planCtorInPlace`): its padding and kept fields are there.
      return
    if decl.type.isStruct then
      -- The `sset`s that follow fill the fields; zero the padding between them, as C code
      -- reading the bytes may compare or copy them.
      emit "__builtin_memset(&"; emit decl.binderName; emit ", 0, sizeof("; emit decl.binderName; emitLn "));"
    else if info.size == 0 && info.usize == 0 && info.ssize == 0 then do
      withEmitAssignment do emitCApp1 "lean_box" info.cidx
    else do
      withEmitAssignment do emitAllocCtor info
      emitCtorSetArgs decl.fvarId args

  emitReset (n : Nat) (fvarId : FVarId) : EmitM Unit := do
    emit "if("; emitCApp1 "lean_is_exclusive" fvarId; emit ")"
    withEmitBlock do
      for i in 0...n do
        emitCApp2 "lean_ctor_release" fvarId i; emitLn ";"
      withEmitAssignment do emit fvarId
    emit "else"
    withEmitBlock do
      emitCApp1 "lean_dec_ref" fvarId; emitLn ";"
      withEmitAssignment do emit "lean_box(0)"

  emitReuse (fvarId : FVarId) (info : CtorInfo) (update : Bool) (args : Array (Arg .impure)) :
      EmitM Unit := do
    emit "if("; emitCApp1 "lean_is_scalar" fvarId; emit ")"
    withEmitBlock do
      withEmitAssignment do emitAllocCtor info
    emit "else"
    withEmitBlock do
      withEmitAssignment do emit fvarId
      if update then
        emitCApp2 "lean_ctor_set_tag" decl.fvarId info.cidx; emitLn ";"
    emitCtorSetArgs decl.fvarId args

  emitOproj (i : Nat) (fvarId : FVarId) : EmitM Unit := do
    withEmitAssignment do
      emitCApp2 "lean_ctor_get" fvarId i

  emitUproj (i : Nat) (fvarId : FVarId) : EmitM Unit := do
    withEmitAssignment do
      emitCApp2 "lean_ctor_get_usize" fvarId i

  emitSproj (n : Nat) (offset : Nat) (fvarId : FVarId) : EmitM Unit := do
    if (← read).fieldAliases.contains decl.fvarId then
      -- The field itself, written in place (`planCtorInPlace`).
      emit "#define "; emit decl.binderName; emit " (*("; emit decl.type.toCType; emit "*)("
      emit fvarId; emit ".data + "; emit offset; emitLn "))"
      modify fun st => { st with aliasNames := st.aliasNames.push decl.binderName }
      return
    if let some s := (← get).inOutFields[(fvarId, offset)]? then
      -- An in-out field, in the variable the call was passed (`emitRefCall`).
      unless (← getBinderName decl.fvarId) == s do
        emit "__builtin_memcpy(&"; emit decl.binderName; emit ", &"; emit s; emit ", sizeof("
        emit decl.binderName; emitLn "));"
      return
    let nm ← EmitToString.toEmitString decl.binderName
    -- A nested struct's C type is padded to its alignment: copy exactly its bytes.
    let size := match decl.type.struct? with
      | some (_, ssize) => toString ssize
      | none => s!"sizeof({nm})"
    if (← getType fvarId).isStruct then
      emit "__builtin_memcpy(&"; emit decl.binderName; emit ", "; emit fvarId; emit ".data + "; emit offset
      emit ", "; emit size; emitLn ");"
    else if decl.type.isStruct then
      -- A struct field of a constructor object: its bytes are in the object's scalar area.
      emit "__builtin_memcpy(&"; emit decl.binderName; emit ", (uint8_t*)lean_ctor_obj_cptr("; emit fvarId
      emit ") + "; emit (offsetExpression n offset); emit ", "; emit size; emitLn ");"
    else
      withEmitAssignment do
        emitCApp2 decl.type.sprojOpName fvarId (offsetExpression n offset)

  emitLeanFunReference (ty : Expr) (f : Name) : EmitM Unit := do
    let env ← getEnv
    if isSimpleGroundDecl env f then
      emit s!"((lean_object*)({← toCName f}))"
    else if isClosedTermName env f then
      let cname ← toCName f
      let cnameRef := s!"&{cname}"
      let tokenRef := s!"&{toOnceTokenName cname}"
      let initName ← toCInitName f
      if (← get).constTables.contains f then
        emit cname
      else if ty.isStruct then
        emit s!"(lean_struct_once({cnameRef}, {tokenRef}, {initName}_into), {cname})"
      else
        emitCApp3 ty.closedTermReadOpName cnameRef tokenRef initName
    else
      emitCName f

  emitFap (fn : Name) (args : Array (Arg .impure)) : EmitM Unit := do
    if (← read).globalReads.contains decl.fvarId then
      -- Initialized at the function's entry (`emitDecl`).
      emit "#define "; emit decl.binderName; emitLn s!" ({← toCName fn})"
      return
    -- An element of an `[unboxed_array]` value, read or written in place.
    if let some (Arg.fvar s, i, v?) := unboxedArrayAccessArgs? fn args then
      if (← getType s).isStruct then
        if v?.isNone then
          emit "__builtin_memcpy(&"; emit decl.binderName; emit ", "; emit s; emit ".data + "; emit i
          emit " * sizeof("; emit decl.binderName; emit "), sizeof("; emit decl.binderName
          emitLn "));"
          return
        if let some v := v? then
          unless (← read).inPlace.contains decl.fvarId do
            emit decl.binderName; emit " = "; emit s; emitLn ";"
          -- An in-place write's result names the array written (`planInPlaceWrites`).
          if let some fields := (← read).elemFieldWrites[decl.fvarId]? then
            for (off, val, ty) in fields do
              let size ← match ty.struct? with
                | some (_, ssize) => pure (toString ssize)
                | none => pure s!"sizeof({← EmitToString.toEmitString val})"
              emit "__builtin_memcpy("; emit decl.fvarId; emit ".data + "; emit i; emit " * sizeof("; emit v
              emit ") + "; emit off; emit ", &"; emit val; emit ", "; emit size; emitLn ");"
            return
          emit "__builtin_memcpy("; emit decl.fvarId; emit ".data + "; emit i; emit " * sizeof("; emit v
          emit "), &"; emit v; emit ", sizeof("; emit v; emitLn "));"
          return
    if let some cfn := cCallAttr.getParam? (← getEnv) fn then
      return ← emitCCall cfn args
    let some sig ← getImpureSignature? fn | unreachable!
    let ps := sig.params
    if usesRefABI (← getEnv) sig then
      return ← emitRefCall fn sig args
    withEmitAssignment do
      match getExternAttrData? (← getEnv) fn |>.bind (getExternEntryFor · `c) with
      | some (.standard _ fn) =>
        let (_, args) :=
          ps.zip args
            |>.filter (fun (p, _) => !(p.type.isVoid || p.type.isErased))
            |>.unzip
        -- A write of a scalar array known not to be shared skips the check; its result is not
        -- shared either.
        let excl := (← get).exclusive
        let known := match args[0]? with
          | some (Arg.fvar x) => excl.contains x
          | _ => false
        let fn := if sarraySetters.contains fn && known then fn ++ "_excl" else fn
        emit fn; emit "("
        for h : i in 0...args.size do
          if i > 0 then emit ", "
          emit args[i]
        emit ")"
      | some (.inline _ pat) =>
        emit (expandExternPattern pat (← toStringArgs args))
      | some .opaque | none =>
        emitLeanFunReference decl.type fn
        if args.size > 0 then
          let (_, args) :=
            ps.zip args
              |>.filter (fun (p, _) => !p.type.isVoid)
              |>.unzip
          emit "("; emitArgs args; emit ")"
      | _ => throwError s!"failed to emit extern application '{fn}'"

  /-- A call compiled to the C library function `cfn` (`c_call`). -/
  emitCCall (cfn : Name) (args : Array (Arg .impure)) : EmitM Unit := do
    match cfn, args with
    | `strnlen, #[.fvar s, n] =>
      withEmitAssignment do
        emit "strnlen((const char*)"; emit s; emit ".data, "; emit n; emit ")"
      -- What `strnlen` guarantees, which the C compiler does not know of a library call: indices
      -- below the length are then below `n`, and a check of them against the array's size,
      -- which `n` usually is, can go.
      emit "if ("; emit decl.binderName; emit " > "; emit n; emitLn ") __builtin_unreachable();"
    | `memcmp, #[.fvar a, .fvar b, n] | `strncmp, #[.fvar a, .fvar b, n] =>
      let some (_, size) := (← getType a).struct? | throwError "`c_call` of `{cfn}` on a non-array"
      -- The bound clamped to the arrays, which C would read past, and C's sign of any size made
      -- the -1, 0 or 1 the definition returns.
      withEmitAssignment do
        emit (if cfn == `memcmp then "memcmp(" else "strncmp((const char*)"); emit a; emit ".data, "
        if cfn == `strncmp then emit "(const char*)"
        emit b; emit ".data, "; emit n; emit s!" < {size} ? "; emit n; emit s!" : {size})"
      emit decl.binderName; emit " = (uint32_t)(((int32_t)"; emit decl.binderName; emit " > 0) - ((int32_t)"
      emit decl.binderName; emitLn " < 0));"
    | _, _ => throwError "unsupported `c_call` of `{cfn}` with {args.size} arguments"

  /-- A call passing large struct values by pointer (`usesRefABI`). -/
  emitRefCall (fn : Name) (sig : Signature .impure) (args : Array (Arg .impure)) : EmitM Unit := do
    let inOut := (getInOutResult? (← getEnv) fn).map (·.fields) |>.getD #[]
    -- The in-out parameters' arguments, by their index among the non-void ones.
    let mut inOutArgs : Array (Nat × Nat × FVarId × Expr) := #[]
    let mut idx := 0
    for h : j in *...sig.params.size do
      let p := sig.params[j]
      if p.type.isVoid then continue
      if let some (_, off) := inOut.find? (·.1 == j) then
        if let .fvar x := args[j]! then inOutArgs := inOutArgs.push (idx, off, x, p.type)
      idx := idx + 1
    let (ps, args) := sig.params.zip args |>.filter (fun (p, _) => !p.type.isVoid) |>.unzip
    let copies := (← read).refCopies
    emit "{ "
    let mut cargs := #[]
    if isByRef sig.type then
      cargs := cargs.push s!"&{← EmitToString.toEmitString decl.binderName}"
    for h : i in *...ps.size do
      let p := ps[i]
      match args[i]! with
      | .fvar x =>
        if isByRef p.type then
          let name ← EmitToString.toEmitString x
          if copies.contains (decl.fvarId, x) then
            emit p.type.toLocalCType; emit s!" _c{i} = {name}; "
            cargs := cargs.push s!"&_c{i}"
          else if (← read).globalReads.contains x then
            -- A constant table may be `const`: the callee only reads it, or it would be copied.
            cargs := cargs.push s!"({p.type.toCType}*)&{name}"
          else
            cargs := cargs.push s!"&{name}"
        else
          cargs := cargs.push (← EmitToString.toEmitString x)
      | .erased => cargs := cargs.push "lean_box(0)"
    unless isByRef sig.type do
      emitLhs decl.binderName
    emitCName fn; emit "("; emit (", ".intercalate cargs.toList); emit "); "
    for (i, off, x, ty) in inOutArgs do
      let size := (ty.struct?.map (·.2)).getD 0
      if copies.contains (decl.fvarId, x) then
        emit s!"__builtin_memcpy({← EmitToString.toEmitString decl.binderName}.data + {off}, &_c{i}, {size}); "
      else
        let s ← getBinderName x
        if ← projectedAt decl.fvarId off s then
          modify fun st => { st with inOutFields := st.inOutFields.insert (decl.fvarId, off) s }
        else
          emit s!"__builtin_memcpy({← EmitToString.toEmitString decl.binderName}.data + {off}, &{← EmitToString.toEmitString s}, {size}); "
    emitLn "}"

  /--
  Whether the code after the call binding `x` uses `x` only to project its fields, at once, among
  them the one at `off`, with no projection before it writing the C variable `s`: that field can be
  read from `s`, where the callee left it.
  -/
  projectedAt (x : FVarId) (off : Nat) (s : Name) : EmitM Bool := do
    let some k := (← read).letCont | return false
    let mut code := k
    let mut found := false
    repeat
      let .let d k' := code | break
      let .sproj _ o y := d.value | break
      unless y == x do break
      if o == off then found := true
      else if !found && (← getBinderName d.fvarId) == s then return false
      code := k'
    return found && !(usedFrom (← read).fnJps code).contains x

  emitPap (fn : Name) (args : Array (Arg .impure)) : EmitM Unit := do
    let some sig ← getImpureSignature? fn | unreachable!
    let arity := sig.params.size
    withEmitAssignment do
      emitCApp3 "lean_alloc_closure" s!"(void*)({← toCName fn})" arity args.size
    for h : i in 0...args.size do
      let arg := args[i]
      emitCApp3 "lean_closure_set" decl.fvarId i arg; emitLn ";"

  emitAp (fvarId : FVarId) (args : Array (Arg .impure)) : EmitM Unit := do
    assert! !args.isEmpty
    if args.size > closureMaxArgs then
      withEmitBlock do
        emit "lean_object* _aargs[] = {"; emitArgs args; emitLn "};"
        withEmitAssignment do
          emitCApp3 "lean_apply_m" fvarId args.size "_aargs"
    else
      withEmitAssignment do
        emit s!"lean_apply_{args.size}("; emit fvarId; emit ", "; emitArgs args; emit ")"

  emitBox (ty : Expr) (fvarId : FVarId) : EmitM Unit := do
    if let some (typeName, ssize) := ty.struct? then
      if unboxedArrayAttr.hasTag (← getEnv) typeName then
        -- An `[unboxed_array]` boxes to a byte array object, which has room for any length.
        withEmitAssignment do emitCApp3 "lean_alloc_sarray" 1 ssize ssize
        emit "__builtin_memcpy(lean_sarray_cptr("; emit decl.binderName; emit "), "; emit fvarId
        emitLn s!".data, {ssize});"
        return
      -- The boxed form is a constructor object with the struct's objects in its object fields,
      -- which the runtime counts and frees, and the struct's bytes in its scalar area. The struct
      -- keeps its own references: boxing copies them.
      let offs := ty.structObjOffsets
      withEmitAssignment do emitCApp3 "lean_alloc_ctor" 0 offs.size ssize
      emit "__builtin_memcpy(lean_ctor_scalar_cptr("; emit decl.binderName; emit "), "; emit fvarId
      emitLn s!".data, {ssize});"
      let x ← EmitToString.toEmitString fvarId
      let dst ← EmitToString.toEmitString decl.binderName
      for (off, i) in offs.zipIdx do
        emitLn s!"\{ lean_object* _o = *(lean_object**)({x}.data + {off}); lean_inc(_o); lean_ctor_set({dst}, {i}, _o); }"
    else
      withEmitAssignment do
        emitCApp1 ty.boxOpName fvarId

  emitUnbox (fvarId : FVarId) : EmitM Unit := do
    if let some (typeName, ssize) := decl.type.struct? then
      if unboxedArrayAttr.hasTag (← getEnv) typeName then
        emit "__builtin_memcpy("; emit decl.binderName; emit ".data, lean_sarray_cptr("; emit fvarId
        emitLn s!"), {ssize});"
        return
      emit "__builtin_memcpy("; emit decl.binderName; emit ".data, lean_ctor_scalar_cptr("; emit fvarId
      emitLn s!"), {ssize});"
      -- The objects are the box's object fields; the struct takes references of its own.
      let y ← EmitToString.toEmitString fvarId
      let dst ← EmitToString.toEmitString decl.binderName
      for (off, i) in decl.type.structObjOffsets.zipIdx do
        emitLn s!"\{ lean_object* _o = lean_ctor_get({y}, {i}); lean_inc(_o); *(lean_object**)({dst}.data + {off}) = _o; }"
    else
      withEmitAssignment do
        emitCApp1 decl.type.unboxOpName fvarId

  emitIsShared (fvarId : FVarId) : EmitM Unit := do
    withEmitAssignment do
      emit "!"; emitCApp1 "lean_is_exclusive" fvarId

  emitLit (v : LitValue) : EmitM Unit := do
    withEmitAssignment do
      match v with
      | .uint8 v | .uint16 v | .uint32 v => emit v
      | .uint64 v => emit v; emit "ULL"
      | .usize v => emit "((size_t)"; emit v; emit "ULL)"
      | .nat v =>
        if v < UInt32.size then
          emit "lean_unsigned_to_nat("; emit v; emit "u)"
        else
          emit "lean_cstr_to_nat(\""; emit v; emit "\")"
      | .str v =>
        emitCApp3 "lean_mk_string_unchecked" (quoteString v) v.utf8ByteSize v.length

  emitErased : EmitM Unit := do
    withEmitAssignment do
      emit "lean_box(0)"

  emitLhs (binderName : Name) : EmitM Unit := do
    emit binderName; emit " = "

  @[inline]
  withEmitAssignment {α : Type} (x : EmitM α) : EmitM α := do
    emitLhs decl.binderName
    let ret ← x
    emitLn ";"
    return ret

/-- The variables of `code` incremented somewhere in it. -/
partial def incrementedVars (code : Code .impure) (acc : FVarIdHashSet := {}) : FVarIdHashSet :=
  match code with
  | .inc x _ _ _ k _ => incrementedVars k (acc.insert x)
  | .let _ k | .del (k := k) .. | .dec (k := k) .. | .setTag (k := k) .. | .sset (k := k) ..
  | .uset (k := k) .. | .oset (k := k) .. | .fun _ k _ => incrementedVars k acc
  | .jp decl k => incrementedVars k (incrementedVars decl.value acc)
  | .cases c => c.alts.foldl (init := acc) fun acc alt => incrementedVars alt.getCode acc
  | .return .. | .jmp .. | .unreach .. => acc

/--
The scalar arrays of `code` not shared where they are visible: the results of writes, the parameters
`entry` made exclusive on entry, and the join points' parameters that writes write, made exclusive
at each jump (`ensureExclusiveArg`); in each case unless something increments them. A variable is
bound once, so only an increment can share its array.
-/
partial def exclusiveVars (env : Environment) (code : Code .impure) (entry : Array FVarId)
    (targets : FVarIdHashSet) : FVarIdHashSet :=
  let incs := incrementedVars code
  let made := go code (entry.foldl (·.insert ·) {})
  made.fold (init := {}) fun acc x => if incs.contains x then acc else acc.insert x
where
  go (code : Code .impure) (acc : FVarIdHashSet) : FVarIdHashSet :=
    match code with
    | .let decl k =>
      let acc := match decl.value with
        | .fap fn _ => match externCName? env fn with
          | some c => if sarraySetters.contains c then acc.insert decl.fvarId else acc
          | none => acc
        | _ => acc
      go k acc
    | .jp decl k =>
      let acc := decl.params.foldl (init := acc) fun acc p =>
        if targets.contains p.fvarId then acc.insert p.fvarId else acc
      go k (go decl.value acc)
    | .cases c => c.alts.foldl (init := acc) fun acc alt => go alt.getCode acc
    | .del (k := k) .. | .dec (k := k) .. | .inc (k := k) .. | .setTag (k := k) ..
    | .sset (k := k) .. | .uset (k := k) .. | .oset (k := k) .. | .fun _ k _ => go k acc
    | .return .. | .jmp .. | .unreach .. => acc

/-- Makes the argument `arg` for a parameter `p` written as a scalar array exclusive, unless it is
known to be, so that the loop or join point it enters writes it without checks. -/
def ensureExclusiveArg (p : FVarId) (arg : Arg .impure) : EmitM Unit := do
  let x ← match arg with
    | .fvar x => pure x
    | .erased => return
  unless (← get).setTargets.contains p && !(← get).exclusive.contains x do return
  emit x; emit " = lean_sarray_ensure_exclusive("; emit x; emitLn ");"

def emitTailCall (decl : LetDecl .impure) : EmitM Unit := do
  let .fap _ args := decl.value | unreachable!
  for p in ← getCurrParams, arg in args do
    unless p.borrow do ensureExclusiveArg p.fvarId arg
  let ps ← getCurrParams
  assert! ps.size == args.size
  let (ps, args) := ps.zip args |>.filter (fun (p, _) => !p.type.isVoid) |>.unzip
  if overwriteParam ps args then
    withEmitBlock do
      for h : i in 0...ps.size do
        let p := ps[i]
        let arg := args[i]!
        unless paramEqArg p arg do
          emit p.type.toLocalCType; emit " _tmp_"; emit i; emit " = "; emit arg; emitLn ";"

      for h : i in 0...ps.size do
        let p := ps[i]
        let arg := args[i]!
        unless paramEqArg p arg do
          emit p.binderName; emit " = _tmp_"; emit i; emitLn ";"
  else
    for p in ps, arg in args do
      unless paramEqArg p arg || (← sameVariable p arg) do
        emit p.binderName; emit " = "; emit arg; emitLn ";"
  emitLn "goto _start;"
where
  /--
  Given `[p_0, ..., p_{n-1}]`, `[arg_0, ..., arg_{n-1}]`, representing the assignments
  ```
  p_0 := arg_0,
  ...
  p_{n-1} := arg_{n-1}
  ```
  Return true iff we have `(i, j)` where `j > i`, and `arg_j == p_i`.
  That is, we have
  ```
  p_i := arg_i,
  ...
  p_j := p_i, -- p_i was overwritten above
  ```
  -/
  overwriteParam (ps : Array (Param .impure)) (args : Array (Arg .impure)) : Bool := Id.run do
    for h1 : i in 0...ps.size do
      let p := ps[i]
      for h2 : j in (i+1)...args.size do
        if paramEqArg p args[j] then
          return true
    return false

  /-- Whether `arg` is `p`'s C variable, as a result written into its argument's (`planRefCopies`). -/
  sameVariable (p : Param .impure) (arg : Arg .impure) : EmitM Bool := do
    match arg with
    | .fvar x => return (← getBinderName x) == p.binderName
    | .erased => return false

  paramEqArg (p : Param .impure) (arg : Arg .impure) : Bool :=
    match arg with
    | .fvar fvarId => p.fvarId == fvarId
    | .erased => false


mutual

partial def emitBasicBlock (code : Code .impure) : EmitM Unit := do
  match code with
  | .jp (k := k) .. => emitBasicBlock k
  | .let decl k =>
    if ← isTailCall code then
      emitTailCall decl
    else
      withReader (fun ctx => { ctx with letCont := some k }) (emitLetDecl decl)
      emitBasicBlock k
  | .inc fvarId n check persistent k =>
    unless persistent do emitInc fvarId n check
    emitBasicBlock k
  | .dec fvarId n check persistent objs? k =>
    unless persistent do emitDec fvarId n check objs?
    emitBasicBlock k
  | .del fvarId k =>
    emitDel fvarId
    emitBasicBlock k
  | .setTag fvarId cidx k =>
    emitSetTag fvarId cidx
    emitBasicBlock k
  | .oset fvarId i y k =>
    emitOset fvarId i y
    emitBasicBlock k
  | .uset fvarId i y k =>
    emitUset fvarId i y
    emitBasicBlock k
  | .sset fvarId i offset y ty k =>
    emitSset fvarId i offset y ty
    emitBasicBlock k
  | .cases cs => emitCases cs
  | .return fvarId => emitReturn fvarId
  | .jmp fvarId args => emitJmp fvarId args
  | .unreach .. => emitUnreach
where
  emitInc (fvarId : FVarId) (n : Nat) (check : Bool) : EmitM Unit := do
    -- A `struct` holding objects: each of them.
    let ty ← getType fvarId
    if ty.structObjs != 0 then
      let x ← EmitToString.toEmitString fvarId
      for off in ty.structObjOffsets do
        emitLn s!"lean_inc_n(*(lean_object**)({x}.data + {off}), {n});"
      return
    if n == 1 then
      let incFn := if check then "lean_inc" else "lean_inc_ref"
      emitCApp1 incFn fvarId
    else
      let incFn := if check then "lean_inc_n" else "lean_inc_ref_n"
      emitCApp2 incFn fvarId n
    emitLn ";"

  emitDec (fvarId : FVarId) (n : Nat) (check : Bool) (objs? : Option Nat) : EmitM Unit := do
    -- Anything else is unsupported at the moment
    assert! n == 1
    let ty ← getType fvarId
    if ty.structObjs != 0 then
      let x ← EmitToString.toEmitString fvarId
      for off in ty.structObjOffsets do
        emitLn s!"lean_dec(*(lean_object**)({x}.data + {off}));"
      return
    match objs? with
    | some objs =>
      emitCApp2 "lean_dec_ref_known" fvarId objs
    | none =>
      let decFn := if check then "lean_dec" else "lean_dec_ref"
      emitCApp1 decFn fvarId
    emitLn ";"

  emitDel (fvarId : FVarId) : EmitM Unit := do
    emitCApp1 "lean_del_object" fvarId
    emitLn ";"

  emitSetTag (fvarId : FVarId) (cidx : Nat) : EmitM Unit := do
    emitCApp2 "lean_ctor_set_tag" fvarId cidx
    emitLn ";"

  emitOset (fvarId : FVarId) (i : Nat) (y : Arg .impure) : EmitM Unit := do
    emitCApp3 "lean_ctor_set" fvarId i y
    emitLn ";"

  emitUset (fvarId : FVarId) (i : Nat) (y : FVarId) : EmitM Unit := do
    emitCApp3 "lean_ctor_set_usize" fvarId i y
    emitLn ";"

  emitSset (fvarId : FVarId) (i : Nat) (offset : Nat) (y : FVarId) (ty : Expr) : EmitM Unit := do
    if (← read).sameFields.contains (fvarId, offset) then return
    if (← read).unbuiltCtors.contains fvarId then return
    -- An in-out field, which the return writes to its parameter instead.
    if (← read).retFields.contains (fvarId, offset) &&
        (← read).inOutRet.any (·.1 == offset) then return
    let nm ← EmitToString.toEmitString y
    let size := match ty.struct? with
      | some (_, ssize) => toString ssize
      | none => s!"sizeof({nm})"
    if (← getType fvarId).isStruct then
      emit "__builtin_memcpy("; emit fvarId; emit ".data + "; emit offset; emit ", &"; emit y
      emit ", "; emit size; emitLn ");"
    else if ty.isStruct then
      emit "__builtin_memcpy((uint8_t*)lean_ctor_obj_cptr("; emit fvarId; emit ") + "
      emit (offsetExpression i offset); emit ", &"; emit y; emit ", "; emit size; emitLn ");"
    else
      emitCApp3 ty.ssetOpName fvarId (offsetExpression i offset) y
      emitLn ";"

  isIf (cs : Cases .impure) : EmitM (Option (Nat × Code .impure × Code .impure)) := do
    if h : cs.alts.size = 2 then
      match cs.alts[0] with
      | .ctorAlt info k => return some (info.cidx, k, cs.alts[1].getCode)
      | _ => return none
    else
      return none

  emitTag (fvarId : FVarId) : EmitM Unit := do
    let type ← getType fvarId
    if type.isObj then do
      emitCApp1 "lean_obj_tag" fvarId
    else
      emit fvarId

  emitCases (cs : Cases .impure) : EmitM Unit := do
    match ← isIf cs with
    | some (tag, t, e) =>
      -- A test for zero as `!x`: on a `_Bool` (`boolParamFlags`) Clang then keeps the flag a
      -- truth value, which it can merge with an index's parity, where `x == 0` widens it to a byte.
      if tag == 0 then
        emit "if (!"; emitTag cs.discr; emitLn ")"
      else
        emit "if ("; emitTag cs.discr; emit " == "; emit tag; emitLn ")"
      emitCode t
      emitLn "else"
      emitCode e
    | none =>
      emit "switch("; emitTag cs.discr; emitLn ")"
      withEmitBlock do
        let alts := ensureHasDefault cs.alts
        -- TODO: consider UB if no default?
        alts.forM fun alt => do
          match alt with
          | .ctorAlt info k =>
            emit "case "; emit info.cidx; emitLn ":"
            emitCode k
          | .default k =>
            emitLn "default: ";
            emitCode k

  emitReturn (fvarId : FVarId) : EmitM Unit := do
    for (off, p) in (← read).inOutRet do
      if let some v := (← read).retFields[(fvarId, off)]? then
        -- Usually the parameter's own variable, updated where it is.
        unless (← getBinderName v) == p.binderName do
          emit "__builtin_memcpy(&"; emit p.binderName; emit ", &"; emit v; emit ", sizeof("
          emit p.binderName; emitLn "));"
    if (← read).retByRef then
      -- A caller may pass the argument's own storage as `_ret` (`planRefCopies`): the result is
      -- then there already, and copying it onto itself would cost as much as a large loop.
      emit "if (_ret != &"; emit fvarId; emit ") *_ret = "; emit fvarId; emitLn "; return;"
    else
      emit "return "; emit fvarId; emitLn ";"

  emitJmp (fvarId : FVarId) (args : Array (Arg .impure)) : EmitM Unit := do
    let some jpDecl ← findFunDecl? (pu := .impure) fvarId | unreachable!
    let ps := jpDecl.params
    if args.size != ps.size then
      throwError "invalid jump"
    for arg in args, p in ps do
      ensureExclusiveArg p.fvarId arg
    for arg in args, p in ps do
      -- A parameter that names its argument's variable (`planInPlaceWrites`) is assigned already.
      let same ← match arg with
        | .fvar x => pure ((← getBinderName x) == (← getBinderName p.fvarId))
        | .erased => pure false
      unless (← read).inPlace.contains p.fvarId || same do
        emit p.fvarId; emit " = "; emit arg; emitLn ";"
    emit "goto "; emit fvarId; emitLn ";"

  emitUnreach : EmitM Unit := do
    emitLn "lean_internal_panic_unreachable();"

partial def emitJoinPoints (code : Code .impure) : EmitM Unit := do
  match code with
  | .jp decl k =>
    emit decl.binderName; emitLn ":"
    emitCode decl.value
    emitJoinPoints k
  | .let (k := k) .. | .del (k := k) .. | .dec (k := k) .. | .inc (k := k) .. | .setTag (k := k) ..
  | .sset (k := k) .. | .uset (k := k) .. | .oset (k := k) .. => emitJoinPoints k
  | .cases .. | .return .. | .jmp .. | .unreach .. => return ()

partial def emitCode (code : Code .impure) : EmitM Unit := do
  withEmitBlock do
    let declared ← declareVars code
    if declared then emitLn ""
    emitBasicBlock code
    emitJoinPoints code

end

def emitDecl (decl : Decl .impure) : EmitM Unit := do
  let env ← getEnv
  if hasInitAttr env decl.name || isSimpleGroundDecl env decl.name ||
      (← get).constTables.contains decl.name then
    return ()
  match decl.value with
  | .extern .. => return ()
  | .code code =>
    let baseName ← toCName decl.name
    let ps := decl.params
    if ps.isEmpty then
      emit "static "
    else
      -- make the symbol visible to the interpreter for native execution
      emit "LEAN_EXPORT "
      if (← get).inlineLoops.contains decl.name then emit "__attribute__((always_inline)) "

    let refABI := usesRefABI env decl.toSignature
    let retRef := refABI && isByRef decl.type
    -- Parameters passed by pointer: their names stand for what the pointer points to.
    let refParams := if refABI then (paramsWithoutVoid ps).filter (isByRef ·.type) else #[]
    emit (if retRef then "void" else decl.type.toCType); emit " "

    if ps.isEmpty then
      emitCInitName decl.name
      emit "(void)"
    else
      emit baseName
      emit "("
      let flags ← boolParamFlags decl.name ps
      let flags := (ps.zip flags).filter (!·.1.type.isVoid) |>.map (·.2)
      let ps := paramsWithoutVoid ps
      if ps.size > closureMaxArgs && isBoxedName decl.name then
        emit "lean_object** _args"
      else
        if retRef then
          emit decl.type.toCType; emit "* _ret"
          if ps.size > 0 then emit ", "
        ps.size.forM fun i _ => do
          if i > 0 then emit ", "
          let p := ps[i]
          if refABI && isByRef p.type then
            emit p.type.toCType; emit "* "; emit p.binderName; emit "ref"
          else
            emit (paramCType p.type (flags[i]?.getD false)); emit " "; emit p.binderName
      emit ")"

    withEmitBlock do
      for p in refParams do
        emit "#define "; emit p.binderName; emit " (*"; emit p.binderName; emitLn "ref)"
      if retRef then
        emit "#define "; emit retValueName; emitLn " (*_ret)"
      if ps.size > closureMaxArgs && isBoxedName decl.name then
        ps.size.forM fun i _ => do
          let p := ps[i]
          emit "lean_object* "; emit p.binderName; emit " = _args["; emit i; emitLn "];"
      -- The constant tables the function reads (`planGlobalReads`), initialized once on entry
      -- rather than checked at each read: a loop reading one would test its initialization on
      -- every iteration. Initializing a constant has no effect but its value.
      let globalReads ← planGlobalReads code
      let mut initialized : NameSet := {}
      for x in globalReads.toList do
        let some xDecl ← findLetDecl? (pu := .impure) x | continue
        let .fap fn _ := xDecl.value | continue
        if initialized.contains fn || (← get).constTables.contains fn then continue
        initialized := initialized.insert fn
        let cname ← toCName fn
        emitLn s!"lean_struct_once(&{cname}, &{toOnceTokenName cname}, {← toCInitName fn}_into);"
      -- goto marker for tail recursion
      -- The arrays the function's loops write, owned, made exclusive once on entry
      -- (`exclusiveVars`).
      let targets := sarraySetTargets env code
      let entry := ps.filter fun p => !p.borrow && targets.contains p.fvarId && p.type.isObj
      for p in entry do
        emit p.binderName; emit " = lean_sarray_ensure_exclusive("; emit p.binderName; emitLn ");"
      modify fun s => { s with setTargets := targets,
                               exclusive := exclusiveVars env code (entry.map (·.fvarId)) targets }
      emitLn "_start:"
      withReader (fun ctx => { ctx with currFn := decl.name, currParams := ps, retByRef := retRef }) do
        withReader (fun ctx => { ctx with globalReads }) do
          -- The plans below share and reuse structs' storage, which for a struct holding objects
          -- would copy or overwrite references the reference counting does not know of.
          let holdsObjects := ps.any (·.type.structObjs != 0) || decl.type.structObjs != 0 ||
            (collectLetTypes code).any (·.structObjs != 0)
          let (inPlace, coalesced) ← if holdsObjects then pure ({}, {}) else planInPlaceWrites code
          withReader (fun ctx => { ctx with inPlace, coalesced }) do
            let code ← syncBinderNames code
            let (refCopies, into) ← planRefCopies code
            let into := if holdsObjects then #[] else into
            let mut coalesced := coalesced
            for (x, y) in into do
              -- The element writes done on `x` in place (`planInPlaceWrites`) took its name.
              renameSharing code x (← getBinderName y)
              coalesced := coalesced.insert x
            if retRef && !holdsObjects && !ps.any (·.type == decl.type) then
              for x in planReturnInPlace decl.type code do
                renameBinder x retValueName
                coalesced := coalesced.insert x
            let tails ← if holdsObjects then pure {} else
              withReader (fun ctx => { ctx with coalesced }) (planTailParams code)
            coalesced := tails.fold (init := coalesced) (·.insert ·)
            let code ← syncBinderNames code
            let (ctorInPlace, sameFields, fieldAliases) ← if holdsObjects then pure ({}, {}, {}) else
              withReader (fun ctx => { ctx with coalesced }) (planCtorInPlace code)
            coalesced := ctorInPlace.fold (init := coalesced) (·.insert ·)
            let code ← syncBinderNames code
            let inOut := (getInOutResult? env decl.name).map (·.fields) |>.getD #[]
            let inOutRet := inOut.map fun (j, off) => (off, decl.params[j]!)
            let mut retFields := {}
            if !inOut.isEmpty then
              for (y, fields) in (returnSites decl.name code).getD #[] do
                for (off, _, v) in fields do
                  retFields := retFields.insert (y, off) v
            let fnJps := collectJps code
            let (elemFieldWrites, unbuiltCtors) ← if holdsObjects then pure ({}, {}) else
              withReader (fun ctx => { ctx with ctorInPlace }) (planElemFieldWrites code)
            let withPlans (x : EmitM Unit) : EmitM Unit :=
              withReader (fun ctx => { ctx with refCopies, coalesced, ctorInPlace, sameFields }) <|
                withReader (fun ctx => { ctx with inOutRet, retFields, fnJps }) <|
                  withReader (fun ctx => { ctx with elemFieldWrites, unbuiltCtors, fieldAliases }) x
            withPlans do
              let mut readOnly ← readOnlyParams decl.name ps code
              -- A return writes an in-out field to its parameter.
              for (j, _) in inOut do
                readOnly := readOnly.set! j false
              modify fun s => { s with readOnlyParams := s.readOnlyParams.insert decl.name readOnly }
              emitCode code
    for p in refParams do
      emit "#undef "; emit p.binderName; emitLn ""
    for n in (← get).aliasNames do
      emit "#undef "; emit n; emitLn ""
    modify fun st => { st with aliasNames := #[] }
    if refABI && isByRef decl.type then
      emit "#undef "; emit retValueName; emitLn ""
    for x in (← planGlobalReads code).toList do
      emit "#undef "; emit (← getBinderName x); emitLn ""
    if ps.isEmpty && decl.type.isStruct && isClosedTermName env decl.name then
      -- `lean_struct_once` initializes a value of any size through a pointer to it.
      let initName ← toCInitName decl.name
      emit "static void "; emit initName; emit "_into(void* out) { *("; emit decl.type.toCType
      emit "*)out = "; emit initName; emitLn "(); }"

/-- The functions `code` calls. -/
partial def calledFns (code : Code .impure) (acc : NameSet := {}) : NameSet :=
  match code with
  | .let decl k =>
    calledFns k (match decl.value with | .fap f _ => acc.insert f | _ => acc)
  | .jp decl k => calledFns k (calledFns decl.value acc)
  | .del (k := k) .. | .dec (k := k) .. | .inc (k := k) .. | .setTag (k := k) ..
  | .sset (k := k) .. | .uset (k := k) .. | .oset (k := k) .. | .fun _ k _ => calledFns k acc
  | .cases c => c.alts.foldl (init := acc) fun acc alt => calledFns alt.getCode acc
  | .return .. | .jmp .. | .unreach .. => acc

def emitFns : EmitM Unit := do
  let decls ← getLocalDecls
  let callees : NameMap NameSet := decls.foldl (init := {}) fun m d =>
    match d.value with | .code c => m.insert d.name (calledFns c) | _ => m
  let mut loops : NameSet := {}
  for d in decls do
    if let .code c := d.value then
      if !(collectTailCalls d.name c).isEmpty then loops := loops.insert d.name
  let mut inl : NameSet := {}
  for d in decls do
    if isBoxedName d.name then continue
    for f in (callees.find? d.name).getD {} do
      if f != d.name && loops.contains f then inl := inl.insert f
  for f in inl.toList do
    if ((callees.find? f).getD {}).toList.any fun g => g != f && ((callees.find? g).getD {}).contains f then
      inl := inl.erase f
  modify fun s => { s with inlineLoops := inl }
  decls.forM go
where
  go (decl : Decl .impure) : EmitM Unit := do
    let decl ← decl.internalize (uniqueIdents := true)
    try
      emitDecl decl
    catch err =>
      throwError m!"{err.toMessageData}\ncompiling:\n{decl.name}"

def withErrRet (emitIORes : EmitM Unit) : EmitM Unit := do
  emit "res = "; emitIORes; emitLn ";"
  emitLn "if (lean_io_result_is_error(res)) return res;"

def emitMarkPersistent (decl : Decl .impure) : EmitM Unit := do
  if decl.type.isObj then
    emitCApp1 "lean_mark_persistent" (← toCName decl.name); emitLn ";"

def emitDeclInit (decl : Decl .impure) (isBuiltin : Bool) : EmitM Unit := do
  let env ← getEnv
  if (isBuiltin && isIOUnitBuiltinInitFn env decl.name) || isIOUnitInitFn env decl.name then
    withErrRet do
      emitCName decl.name; emit "()"
    emitLn "lean_dec_ref(res);"
  else if decl.params.isEmpty then
    if let some initFn := (guard isBuiltin *> getBuiltinInitFnNameFor? env decl.name) <|> getInitFnNameFor? env decl.name then
      withErrRet do
        emitCName initFn; emit "()"
      emitCName decl.name
      if let some (_, ssize) := decl.type.struct? then
        emitLn ";"
        emit "__builtin_memcpy("; emitCName decl.name
        emitLn s!".data, lean_ctor_scalar_cptr(lean_io_result_get_value(res)), {ssize});"
      else if decl.type.isScalar then
        emitLn <| " = " ++ decl.type.unboxOpName ++ "(lean_io_result_get_value(res));"
      else
        emitLn " = lean_io_result_get_value(res);"
        emitMarkPersistent decl
      emitLn "lean_dec_ref(res);"
    else if !(isClosedTermName env decl.name || isSimpleGroundDecl env decl.name) then
      emitCName decl.name; emit " = "; emitCInitName decl.name; emitLn "();"
      emitMarkPersistent decl

def emitInitFn (phases : IRPhases) : EmitM Unit := do
  let env ← getEnv
  let impInitFns ← env.imports.filterMapM fun imp => do
    if phases != .all && imp.isMeta != (phases == .comptime) then
      return none
    let some idx := env.getModuleIdx? imp.module
      | throwError "(internal) import without module index" -- should be unreachable
    let pkg? := env.getModulePackageByIdx? idx
    let fn := mkModuleInitializationFunctionName (phases := if phases == .all then .all else if imp.isMeta then .runtime else phases) imp.module pkg?
    emitLn s!"lean_object* {fn}(uint8_t builtin);"
    return some fn
  -- Every module initializes the runtime for itself so that external users of a Lean library do
  -- not have to. Modules using the `Lean` package call the full `lean_initialize` instead as
  -- module visibility can hide such an import from downstream modules (including the final
  -- executable's root); the `Lean` modules themselves are initialized by `lean_initialize` and so
  -- must not call it themselves.
  let modName ← getModName
  let leanInitFn? :=
    if phases == .comptime then
      none
    else if usesModuleFrom env `Lean && !(`Lean).isPrefixOf modName then
      some "lean_initialize"
    else
      some "lean_initialize_runtime_module"
  if let some fn := leanInitFn? then
    emitLn s!"void {fn}();"
  let initialized := s!"_G_{mkModuleInitializationPrefix phases}initialized"
  emitLns [
    s!"static bool {initialized} = false;",
    s!"LEAN_EXPORT lean_object* {← getModInitFn (phases := phases)}(uint8_t builtin) \{",
    "lean_object * res;",
    s!"if ({initialized}) return lean_io_result_mk_ok(lean_box(0));",
    s!"{initialized} = true;"
  ]
  if let some fn := leanInitFn? then
    emitLn s!"{fn}();"
  impInitFns.forM fun fn => do
    withErrRet do
      emit s!"{fn}(builtin)"
    emitLn "lean_dec_ref(res);"
  for decl in (← getLocalDecls) do
    if phases == .all || (phases == .comptime) == isMarkedMeta env decl.name then
      emitDeclInit decl (isBuiltin := phases != .comptime)
  emitLn "return lean_io_result_mk_ok(lean_box(0));"
  emitLn "}"

/-- Init function used before phase split under module system, keep for compatibility. -/
def emitLegacyInitFn : EmitM Unit := do
  let env ← getEnv
  let impInitFns ← env.imports.filterMapM fun imp => do
    let some idx := env.getModuleIdx? imp.module
      | throwError "(internal) import without module index" -- should be unreachable
    let pkg? := env.getModulePackageByIdx? idx
    let fn := mkModuleInitializationFunctionName imp.module pkg?
    emitLn s!"lean_object* {fn}(uint8_t builtin);"
    return some fn
  let initialized := s!"_G_initialized"
  emitLns [
    s!"static bool {initialized} = false;",
    s!"LEAN_EXPORT lean_object* {← getModInitFn (phases := .all)}(uint8_t builtin) \{",
    "lean_object * res;",
    s!"if ({initialized}) return lean_io_result_mk_ok(lean_box(0));",
    s!"{initialized} = true;"
  ]
  impInitFns.forM fun fn => do
    withErrRet do
      emit s!"{fn}(builtin)"
    emitLn "lean_dec_ref(res);"
  withErrRet do
    emit s!"{← getModInitFn (phases := .runtime)}(builtin)"
  emitLn "lean_dec_ref(res);"
  withErrRet do
    emit s!"{← getModInitFn (phases := .comptime)}(builtin)"
  emitLn "lean_dec_ref(res);"
  emitLn s!"return {← getModInitFn (phases := .all)}(builtin);"
  emitLn "}"

def emitMainFnIfNeeded : EmitM Unit := do
  if let some mainFn ← hasMainFn then
    emitMainFn mainFn
where
  hasMainFn : EmitM (Option (Decl .impure)) := do
    return (← getLocalDecls).find? (·.name == `main)

  emitMainFn (decl : Decl .impure) : EmitM Unit := do
    let .code .. := decl.value | throwError "Expected Lean function declaration as `main`"
    let ps := decl.params
    if ps.size != 1 && ps.size != 2 then
      throwError "invalid main function, incorrect arity when generating code"
    let env ← getEnv
    emitLns [
      "char ** lean_setup_args(int argc, char ** argv);",
      "#if defined(WIN32) || defined(_WIN32)",
      "#include <windows.h>",
      "#endif",
      "lean_object* run_main(int argc, char ** argv) {"
    ]
    if ps.size == 2 then
      emitLns [
        "    lean_object* in = lean_box(0);",
        "    int i = argc;",
        "    while (i > 1) {",
        "      lean_object* n;",
        "      i--;",
        "      n = lean_alloc_ctor(1,2,0); lean_ctor_set(n, 0, lean_mk_string(argv[i])); lean_ctor_set(n, 1, in);",
        "      in = n;",
        "    }"
      ]
      emitLn <| "    return " ++ leanMainFn ++ "(in);"
    else
      emitLn <| "    return " ++ leanMainFn ++ "();"
    emitLns [
      "}",
      "int main(int argc, char ** argv) {",
      "#if defined(WIN32) || defined(_WIN32)",
      "  SetErrorMode(SEM_FAILCRITICALERRORS);",
      "  SetConsoleOutputCP(CP_UTF8);",
      "#endif",
      "  lean_object* res;",
      "  argv = lean_setup_args(argc, argv);",
      s!"  res = {← getModInitFn (phases := if env.header.isModule then .runtime else .all)}(1 /* builtin */);",
      "  lean_io_mark_end_initialization();",
      "  if (lean_io_result_is_ok(res)) {",
      "    lean_dec_ref(res);",
      "    lean_init_task_manager();",
      "    res = lean_run_main(&run_main, argc, argv);",
      "  }"
    ]
    -- `IO _`
    let retTy := env.find? `main |>.get! |>.type |>.getForallBody
    -- either `UInt32` or `(P)Unit`
    let retTy := retTy.appArg!
    let hasExitCode := retTy.isConstOf ``UInt32
    -- finalize at least the task manager to avoid leak sanitizer false positives from tasks outliving the main thread
    emitLns [
      "  lean_finalize_task_manager();",
      "  if (lean_io_result_is_ok(res)) {",
      "    int ret = " ++ if hasExitCode then "lean_unbox_uint32(lean_io_result_get_value(res));" else "0;",
      "    lean_dec_ref(res);",
      "    return ret;",
      "  } else {",
      "    lean_io_result_show_error(res);",
      "    lean_dec_ref(res);",
      "    return 1;",
      "  }"]
    emitLn "}"

def emitFileFooter : EmitM Unit :=
  emitLns [
   "#ifdef __cplusplus",
   "}",
   "#endif"
  ]

/-- The scalar sizes of the `[unboxed_struct]` types in the declarations this module emits or calls. -/
partial def structSizes : EmitM (Array Nat) := do
  let mut sizes : Std.HashSet Nat := {}
  let add (sizes : Std.HashSet Nat) (type : Expr) : Std.HashSet Nat :=
    match type.struct? with
    | some (_, ssize) => sizes.insert ssize
    | none => sizes
  for sig in (← getOtherModuleDecls) do
    sizes := sig.params.foldl (fun acc p => add acc p.type) (add sizes sig.type)
  for decl in (← getLocalDecls) do
    sizes := decl.params.foldl (fun acc p => add acc p.type) (add sizes decl.type)
    if let .code code := decl.value then
      sizes := go add sizes code
  return sizes.toArray.qsort (· < ·)
where
  go (add : Std.HashSet Nat → Expr → Std.HashSet Nat) (sizes : Std.HashSet Nat) :
      Code .impure → Std.HashSet Nat
    | .let decl k => go add (add sizes decl.type) k
    | .jp decl k => go add (go add (decl.params.foldl (fun acc p => add acc p.type) sizes) decl.value) k
    | .cases cs => cs.alts.foldl (fun acc alt => go add acc alt.getCode) sizes
    | .del (k := k) .. | .dec (k := k) .. | .inc (k := k) .. | .setTag (k := k) ..
    | .sset (k := k) .. | .uset (k := k) .. | .oset (k := k) .. => go add sizes k
    | .return .. | .jmp .. | .unreach .. => sizes

/-- A C struct for each `[unboxed_struct]` scalar size: the fields' bytes, aligned like a pointer. -/
def emitStructTypedefs : EmitM Unit := do
  for ssize in ← structSizes do
    emitLn s!"typedef struct \{ _Alignas(8) uint8_t data[{ssize}]; } lean_sstruct_{ssize};"

def main : EmitM Unit := do
  emitFileHeader
  emitStructTypedefs
  planConstTables
  emitFnDecls
  emitFns
  if (← getEnv).header.isModule then
    emitInitFn (phases := .runtime)
    emitInitFn (phases := .comptime)
    emitLegacyInitFn
  else
    emitInitFn (phases := .all)
  emitMainFnIfNeeded
  emitFileFooter

public def emitCForDecls (modName : Name) (decls : Array Name) : CoreM String := do
  let (localDecls, otherModuleDecls) ← collectUsedDecls decls
  let env ← getEnv
  let indexMap := getImpureDeclIndices env decls
  let localDecls := localDecls.qsort fun l r => indexMap[l.name]! < indexMap[r.name]!
  let (_, { buf, .. }) ←
    main
      |>.run { localDecls, otherModuleDecls, modName }
      |>.run {}
      |>.run (phase := .impure)
  return buf

public def emitC (modName : Name) : CoreM String := do
  emitCForDecls modName (← getLocalImpureDecls)

end Lean.Compiler.LCNF
