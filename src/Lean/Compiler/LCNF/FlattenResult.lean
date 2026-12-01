/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

prelude
public import Lean.Compiler.LCNF.Internalize
public import Lean.Compiler.LCNF.PassManager
import Lean.Compiler.LCNF.InferType
import Lean.Compiler.LCNF.FlattenParams
import Lean.Compiler.LCNF.ToImpureType
import Lean.Compiler.ExportAttr

public section

namespace Lean.Compiler.LCNF
/-!
# Returning structures of scalars unboxed

A loop returns its state when it exits, and a C function with pointer out-parameters returns them
with its result, both as a tuple of scalars that the caller takes apart at once:
```
def loop (n : UInt64) (acc : UInt64) (i : UInt64) : Prod UInt64 UInt64 :=
  ... let r := Prod.mk ◾ ◾ acc i; return r ...
```
The tuple and every scalar in it are heap objects. When a function's result is a structure whose
fields are, through nested structures, all scalars or unboxed values (`[unboxed_struct]`,
`[unboxed_array]`), this pass gives the function a worker that returns them in a
`Lean.Compiler.UnboxedTuple2` … `UnboxedTuple8` of their types, a value the code generator returns
like a C struct (or the value itself when there is one):
```
def loop._ret (n : UInt64) (acc : UInt64) (i : UInt64) : Lean.Compiler.UnboxedTuple2 UInt64 UInt64 :=
  ... let r := Lean.Compiler.UnboxedTuple2.mk ◾ ◾ acc i; return r ...

def loop (n acc i : UInt64) : Prod UInt64 UInt64 :=   -- inlined at its uses
  let r := loop._ret n acc i
  let r := Prod.mk ◾ ◾ (proj[0] r) (proj[1] r)
  return r
```
A caller that takes the tuple apart then never builds it. Calls of the function to itself in tail
position stay tail calls, so a loop stays a loop.
-/

namespace FlattenResult

open ImpureType

/-- A scalar field of the result: the projections leading to it and its type. -/
structure Leaf where
  path : List (Name × Nat)
  type : Expr
  deriving Inhabited

/-- How a value of a type is rebuilt from leaves. -/
inductive Shape where
  /-- A scalar, the leaf at this index. -/
  | leaf (idx : Nat)
  /-- A constructor without fields, such as `PUnit.unit`. -/
  | unit (ctor : Name)
  /-- A structure: its constructor, number of parameters, and its fields' shapes (`none`: erased). -/
  | struct (ctor : Name) (numParams : Nat) (fields : Array (Option Shape))
  deriving Inhabited

def isScalarType (type : Expr) : Bool :=
  match type with
  | .const n [] => [``UInt8, ``UInt16, ``UInt32, ``UInt64, ``Float, ``Float32, ``Bool].contains n
  | _ => false

/-- The leaves of `type` and how to rebuild it, if every part of it is a scalar. -/
partial def analyze (type : Expr) (path : List (Name × Nat)) :
    StateT (Array Leaf) CompilerM (Option Shape) := do
  if isScalarType type || (← toImpureType type).isStruct then
    let idx := (← get).size
    modify (·.push { path, type })
    return some (.leaf idx)
  let .const typeName _ := type.getAppFn | return none
  if let some (.inductInfo { ctors := [ctor], isRec := false, numIndices := 0, .. }) := (← getEnv).find? typeName then
    if let some (.ctorInfo { numFields := 0, .. }) := (← getEnv).find? ctor then
      return some (.unit ctor)
  -- Only Lean's own tuples, which loops and pairs of results are built from: a user's structure may
  -- have fields that importers cannot see, and its layout is then not theirs to rely on.
  unless [``Prod, ``MProd, ``PProd].contains typeName do return none
  let some (ctorName, numParams, fieldTypes) ← FlattenParams.structFields? type | return none
  let mut fields := #[]
  for h : i in *...fieldTypes.size do
    let ft := fieldTypes[i]
    if ft.isErased then
      fields := fields.push none
    else
      let some s ← analyze ft ((typeName, i) :: path) | return none
      fields := fields.push (some s)
  return some (.struct ctorName numParams fields)

structure Context where
  self : Name
  arity : Nat
  worker : Name
  leaves : Array Leaf
  shape : Shape

/-- The tuple a result of `k` values is returned in. -/
def tupleName (k : Nat) : Name := `Lean.Compiler ++ Name.mkSimple s!"UnboxedTuple{k}"

def Context.single (ctx : Context) : Bool := ctx.leaves.size == 1

/-- The type the worker returns: the value itself if there is one, else a tuple of them. -/
def Context.auxType (ctx : Context) : Expr :=
  if ctx.single then ctx.leaves[0]!.type
  else mkAppN (.const (tupleName ctx.leaves.size) []) (ctx.leaves.map (·.type))

/-- Lets building a value of shape `shape` from the leaves in `leafVars`; the value's variable. -/
partial def build (shape : Shape) (type : Expr) (leafVars : Array FVarId) :
    StateT (Array (LetDecl .pure)) CompilerM (Arg .pure) := do
  match shape with
  | .leaf idx => return .fvar leafVars[idx]!
  | .unit ctor =>
    let d ← mkLetDecl `_r type (.const ctor [] #[])
    modify (·.push d)
    return .fvar d.fvarId
  | .struct ctor numParams fields =>
    let fieldTypes ← match ← FlattenParams.structFields? type with
      | some (_, _, ts) => pure ts
      | none => pure (Array.replicate fields.size (mkConst ``lcAny))
    let mut args := Array.replicate numParams Arg.erased
    for h : i in *...fields.size do
      match fields[i] with
      | none => args := args.push .erased
      | some s => args := args.push (← build s (fieldTypes[i]?.getD (mkConst ``lcAny)) leafVars)
    let d ← mkLetDecl `_r type (.const ctor [] args)
    modify (·.push d)
    return .fvar d.fvarId

/-- Lets turning `r`, the worker's result, back into the result `x : type`. -/
def rebuild (ctx : Context) (r : FVarId) (type : Expr) : CompilerM (Array (LetDecl .pure) × Arg .pure) := do
  let mut lets := #[]
  let mut vars := #[]
  if ctx.single then
    vars := #[r]
  else
    for h : i in *...ctx.leaves.size do
      let v ← mkLetDecl `_v ctx.leaves[i].type (.proj (tupleName ctx.leaves.size) i r)
      lets := lets.push v
      vars := vars.push v.fvarId
  let (arg, built) ← (build ctx.shape type vars).run #[]
  return (lets ++ built, arg)

/-- Lets packing the result `x` into the worker's result, and the packed variable. -/
def pack (ctx : Context) (x : FVarId) : CompilerM (Array (LetDecl .pure) × FVarId) := do
  -- Each leaf's projections from the outside in, sharing common prefixes.
  let mut cache : Std.HashMap (List (Name × Nat)) FVarId := {}
  let mut decls := #[]
  let mut vars := #[]
  for leaf in ctx.leaves do
    let mut cur := x
    let mut pre := []
    for (typeName, i) in leaf.path.reverse do
      pre := (typeName, i) :: pre
      if let some y := cache[pre]? then
        cur := y
      else
        let ty := if pre.length == leaf.path.length then leaf.type else mkConst ``lcAny
        let d ← mkLetDecl `_r ty (.proj typeName i cur)
        decls := decls.push d
        cache := cache.insert pre d.fvarId
        cur := d.fvarId
    vars := vars.push cur
  if ctx.single then return (decls, vars[0]!)
  let k := ctx.leaves.size
  let packed ← mkLetDecl `_r ctx.auxType
    (.const (tupleName k ++ `mk) [] (Array.replicate k .erased ++ vars.map (.fvar ·)))
  return (decls.push packed, packed.fvarId)

def prependLets (decls : Array (LetDecl .pure)) (k : Code .pure) : Code .pure :=
  decls.foldr (init := k) fun d c => .let d c

/-- The worker's body: returns pack the result; calls to itself call the worker. -/
partial def rewrite (ctx : Context) (code : Code .pure) : CompilerM (Code .pure) := do
  match code with
  | .let decl k =>
    if let .const n _ args := decl.value then
      -- A partial application is a closure of the original, not a call returning the result.
      if n == ctx.self && args.size == ctx.arity then
        let call ← mkLetDecl `_r ctx.auxType (.const ctx.worker [] args)
        if let .return y := k then
          if y == decl.fvarId then
            -- A tail call stays one.
            eraseLetDecl decl
            return .let call (.return call.fvarId)
        let (lets, arg) ← rebuild ctx call.fvarId decl.type
        let decl ← decl.updateValue (match arg with | .fvar y => .fvar y #[] | _ => .erased)
        return .let call (prependLets lets (.let decl (← rewrite ctx k)))
    return code.updateLet! decl (← rewrite ctx k)
  | .fun decl k => return code.updateFun! decl (← rewrite ctx k)
  | .jp decl k =>
    let value ← rewrite ctx decl.value
    let decl ← decl.update' (← mkForallParams decl.params (← value.inferType)) value
    return code.updateFun! decl (← rewrite ctx k)
  | .cases c =>
    let alts ← c.alts.mapMonoM (·.mapCodeM (rewrite ctx))
    return code.updateCases! ctx.auxType c.discr alts
  | .return y =>
    let (lets, packed) ← pack ctx y
    return prependLets lets (.return packed)
  | .unreach _ => return .unreach ctx.auxType
  | .jmp .. => return code

end FlattenResult

open FlattenResult Internalize

/-- The declarations returning `leaves` unboxed uses. -/
def neededConsts (leaves : Array Leaf) : List Name :=
  if leaves.size == 1 then [] else [tupleName leaves.size, tupleName leaves.size ++ `mk]

/-- Results of up to this many values are returned unboxed: the largest `Lean.Compiler.UnboxedTuple`. -/
def maxUnboxedResultLeaves : Nat := 8

/-- `LEAN_MAX_CTOR_SCALARS_SIZE`. -/
def maxUnboxedTupleBytes : Nat := 1023

def Decl.flattenResult (decl : Decl .pure) : CompilerM (Array (Decl .pure)) := do
  let .code code := decl.value | return #[decl]
  unless (← getConfig).flattenResult do return #[decl]
  -- A constant is computed once, often into a static object; its result is no call's to flatten.
  if decl.params.isEmpty then return #[decl]
  if (getExportNameFor? (← getEnv) decl.name).isSome then return #[decl]
  let resultType ← code.inferType
  if isScalarType resultType then return #[decl]
  let (some shape, leaves) ← (analyze resultType []).run #[] | return #[decl]
  unless shape matches .struct .. do return #[decl]
  if leaves.isEmpty || leaves.size > maxUnboxedResultLeaves then return #[decl]
  -- Early in `Init`, the words or the conversions to and from them may not be declared yet.
  unless (neededConsts leaves).all (← getEnv).contains do return #[decl]
  -- A tuple is boxed, and kept by the interpreter, as a constructor object, whose scalars the
  -- runtime limits to `LEAN_MAX_CTOR_SCALARS_SIZE` bytes.
  if leaves.size > 1 then
    let some (_, size, _) ← unboxedTupleLayout (leaves.map (·.type)) | return #[decl]
    if size > maxUnboxedTupleBytes then return #[decl]
  trace[Compiler.flattenResult] "{decl.name}: returning {leaves.size} values unboxed"
  let worker := decl.name ++ `_ret
  let ctx : FlattenResult.Context := { self := decl.name, arity := decl.params.size, worker, leaves, shape }
  let body ← rewrite ctx code
  let type ← mkForallParams decl.params ctx.auxType
  let workerDecl := { decl with name := worker, levelParams := [], type, value := .code body,
                                inlineAttr? := none }
  workerDecl.saveMono
  let wrapper : InternalizeM .pure (Decl .pure) := do
    let params ← decl.params.mapM internalizeParam
    let call ← mkAuxLetDecl (.const worker [] (params.map (·.toArg)))
    let (lets, arg) ← rebuild ctx call.fvarId resultType
    let ret ← match arg with
      | .fvar y => pure y
      | _ => return decl
    let body := Code.let call (prependLets lets (.return ret))
    let decl := { decl with params, value := .code body, inlineAttr? := some .inline,
                            recursive := false }
    decl.saveMono
    return decl
  return #[workerDecl, ← wrapper |>.run' {}]

def flattenResult : Pass where
  phase := .mono
  phaseOut := .mono
  name := `flattenResult
  run := fun decls => do
    decls.foldlM (init := #[]) fun decls decl => return decls ++ (← decl.flattenResult)

builtin_initialize
  registerTraceClass `Compiler.flattenResult (inherited := true)

end Lean.Compiler.LCNF
