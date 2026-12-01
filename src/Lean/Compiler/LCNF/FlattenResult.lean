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
  /-- Which leaves the worker returns: those its callers read. -/
  live : Array Bool

/-- The tuple a result of `k` values is returned in. -/
def tupleName (k : Nat) : Name := `Lean.Compiler ++ Name.mkSimple s!"UnboxedTuple{k}"

def Context.liveLeaves (ctx : Context) : Array Leaf :=
  (ctx.leaves.zip ctx.live).filterMap fun (leaf, live) => if live then some leaf else none

def Context.single (ctx : Context) : Bool := ctx.liveLeaves.size == 1

/-- The type the worker returns: the value itself if there is one, else a tuple of them. -/
def Context.auxType (ctx : Context) : Expr :=
  let leaves := ctx.liveLeaves
  if leaves.size == 1 then leaves[0]!.type
  else mkAppN (.const (tupleName leaves.size) []) (leaves.map (·.type))

/-- Lets building a value of shape `shape` from the leaves in `leafVars`; the value's variable. -/
partial def build (shape : Shape) (type : Expr) (leafVars : Array (Arg .pure)) :
    StateT (Array (LetDecl .pure)) CompilerM (Arg .pure) := do
  match shape with
  | .leaf idx => return leafVars[idx]!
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

/-- Lets turning `r`, the worker's result, back into the result `x : type`; the leaves it does not
return are erased, which their callers never read. -/
def rebuild (ctx : Context) (r : FVarId) (type : Expr) : CompilerM (Array (LetDecl .pure) × Arg .pure) := do
  let mut lets := #[]
  let mut vars := #[]
  let numLive := ctx.liveLeaves.size
  let mut j := 0
  for h : i in *...ctx.leaves.size do
    if !ctx.live[i]! then
      vars := vars.push .erased
    else
      if numLive == 1 then
        vars := vars.push (.fvar r)
      else
        let v ← mkLetDecl `_v ctx.leaves[i].type (.proj (tupleName numLive) j r)
        lets := lets.push v
        vars := vars.push (.fvar v.fvarId)
      j := j + 1
  let (arg, built) ← (build ctx.shape type vars).run #[]
  return (lets ++ built, arg)

/-- Lets packing the result `x` into the worker's result, and the packed variable. -/
def pack (ctx : Context) (x : FVarId) : CompilerM (Array (LetDecl .pure) × FVarId) := do
  -- Each leaf's projections from the outside in, sharing common prefixes.
  let mut cache : Std.HashMap (List (Name × Nat)) FVarId := {}
  let mut decls := #[]
  let mut vars := #[]
  for leaf in ctx.liveLeaves do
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
  let k := vars.size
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

structure UseState where
  live : Array Bool
  /-- Variables holding part of a result: the projections leading to it, innermost first. -/
  paths : Std.HashMap FVarId (List (Name × Nat)) := {}
  /-- Declarations returning the whole result as theirs, whose callers' reads count. -/
  forwards : Array Name := #[]
  /-- The declaration being visited. -/
  current : Name := .anonymous

abbrev UseM := StateM UseState

/-- Marks the leaves inside the part of the result at `path` as read. -/
def markPath (leaves : Array Leaf) (path : List (Name × Nat)) : UseM Unit :=
  modify fun s => { s with live := s.live.mapIdx fun i live =>
    live || (let lp := leaves[i]!.path; lp.length ≥ path.length && lp.drop (lp.length - path.length) == path) }

def useFVar (leaves : Array Leaf) (x : FVarId) : UseM Unit := do
  if let some path := (← get).paths[x]? then markPath leaves path

def track (x : FVarId) (path : List (Name × Nat)) : UseM Unit :=
  modify fun s => { s with paths := s.paths.insert x path }

/--
Marks the leaves of `self`'s result that `code` reads from results of calls to `self`: a part taken
apart by projections and `cases` is read only where the leaves inside it are used. `self`'s own tail
calls return its result, which reads nothing.
-/
partial def markUses (self : Name) (arity : Nat) (leaves : Array Leaf) (inSelf : Bool)
    (code : Code .pure) : UseM Unit := do
  let useArg (a : Arg .pure) : UseM Unit := match a with
    | .fvar x => useFVar leaves x
    | _ => pure ()
  let isLeafPath (p : List (Name × Nat)) := leaves.any (·.path == p)
  match code with
  | .let decl k =>
    match decl.value with
    | .proj typeName i z =>
      if let some p := (← get).paths[z]? then
        if isLeafPath p then markPath leaves p else track decl.fvarId ((typeName, i) :: p)
    | .const n _ args =>
      args.forM useArg
      if n == self then
        if args.size == arity then
          let tail := inSelf && match k with | .return y => y == decl.fvarId | _ => false
          unless tail do track decl.fvarId []
        else
          markPath leaves []
    | .fvar f args => useFVar leaves f; args.forM useArg
    | _ => pure ()
    markUses self arity leaves inSelf k
  | .fun decl k | .jp decl k =>
    markUses self arity leaves inSelf decl.value
    markUses self arity leaves inSelf k
  | .cases c =>
    if let some p := (← get).paths[c.discr]? then
      if isLeafPath p then
        markPath leaves p
      else
        for alt in c.alts do
          if let .alt _ params _ := alt then
            for h : j in *...params.size do
              track params[j].fvarId ((c.typeName, j) :: p)
    for alt in c.alts do
      markUses self arity leaves inSelf alt.getCode
  | .return y =>
    if !inSelf && (← get).paths[y]? == some [] then
      modify fun s => { s with forwards := s.forwards.push s.current }
    else
      useFVar leaves y
  | .jmp _ args => args.forM useArg
  | .unreach _ => pure ()

/--
Which of the leaves of `decl`'s result the calls to it in `batch` read. A declaration returning the
result as its own, such as a wrapper inlined at calls, reads what its callers read.
-/
partial def liveLeaves (decl : Decl .pure) (resultType : Expr) (leaves : Array Leaf)
    (batch : Array (Decl .pure)) (visited : List Name := []) : CompilerM (Array Bool) := do
  let all := Array.replicate leaves.size true
  if visited.contains decl.name then return all
  let mut s : UseState := { live := Array.replicate leaves.size false }
  for d in batch do
    if let .code c := d.value then
      s := ((markUses decl.name decl.params.size leaves (d.name == decl.name) c).run
        { s with current := d.name }).2
  for f in s.forwards do
    let some d := batch.find? (·.name == f) | return all
    let .code c := d.value | return all
    -- Only a result of the same type has the same leaves.
    unless (← c.inferType) == resultType do return all
    let live ← liveLeaves d resultType leaves batch (decl.name :: visited)
    s := { s with live := s.live.zipWith (· || ·) live }
  return s.live

/-- `code` with its calls to `f` with `arity` arguments calling `g` instead. -/
partial def redirectCalls (f g : Name) (arity : Nat) (code : Code .pure) : CompilerM (Code .pure) := do
  match code with
  | .let decl k =>
    let decl ← match decl.value with
      | .const n us args => if n == f && args.size == arity then decl.updateValue (.const g us args) else pure decl
      | _ => pure decl
    return code.updateLet! decl (← redirectCalls f g arity k)
  | .fun decl k | .jp decl k =>
    let decl ← decl.updateValue (← redirectCalls f g arity decl.value)
    return code.updateFun! decl (← redirectCalls f g arity k)
  | .cases c =>
    let alts ← c.alts.mapMonoM (·.mapCodeM (redirectCalls f g arity))
    return code.updateAlts! alts
  | .return .. | .jmp .. | .unreach .. => return code

end FlattenResult

open FlattenResult Internalize

/-- The declarations returning `leaves` unboxed uses. -/
def neededConsts (leaves : Array Leaf) : List Name :=
  if leaves.size == 1 then [] else [tupleName leaves.size, tupleName leaves.size ++ `mk]

/-- Results of up to this many values are returned unboxed: the largest `Lean.Compiler.UnboxedTuple`. -/
def maxUnboxedResultLeaves : Nat := 8

/-- `LEAN_MAX_CTOR_SCALARS_SIZE`. -/
def maxUnboxedTupleBytes : Nat := 1023

/-- Whether a worker can return `leaves`: within the tuples `Init` declares and their size. -/
def canReturn (leaves : Array Leaf) : CompilerM Bool := do
  if leaves.isEmpty || leaves.size > maxUnboxedResultLeaves then return false
  -- Early in `Init`, the tuples may not be declared yet.
  unless (neededConsts leaves).all (← getEnv).contains do return false
  -- A tuple is boxed, and kept by the interpreter, as a constructor object, whose scalars the
  -- runtime limits to `LEAN_MAX_CTOR_SCALARS_SIZE` bytes.
  if leaves.size > 1 then
    let some (_, size, _) ← unboxedTupleLayout (leaves.map (·.type)) | return false
    if size > maxUnboxedTupleBytes then return false
  return true

/-- The worker for `ctx` with the body `code` of `decl`, and the wrapper `wrapperName` inlined at
calls, which turns the worker's result back into `resultType`. -/
def mkWorker (decl : Decl .pure) (code : Code .pure) (resultType : Expr) (ctx : FlattenResult.Context)
    (wrapperName : Name) : CompilerM (Array (Decl .pure)) := do
  trace[Compiler.flattenResult] "{wrapperName}: returning {ctx.liveLeaves.size} of {ctx.leaves.size} values unboxed"
  let body ← rewrite ctx code
  let type ← mkForallParams decl.params ctx.auxType
  let workerDecl := { decl with name := ctx.worker, levelParams := [], type, value := .code body,
                                inlineAttr? := none }
  workerDecl.saveMono
  let wrapper : InternalizeM .pure (Decl .pure) := do
    let params ← decl.params.mapM internalizeParam
    let call ← mkAuxLetDecl (.const ctx.worker [] (params.map (·.toArg)))
    let (lets, arg) ← rebuild ctx call.fvarId resultType
    let ret ← match arg with
      | .fvar y => pure y
      | _ => return decl
    let body := Code.let call (prependLets lets (.return ret))
    let decl := { decl with name := wrapperName, params, value := .code body,
                            inlineAttr? := some .inline, recursive := false }
    decl.saveMono
    return decl
  return #[workerDecl, ← wrapper |>.run' {}]

/--
`decl` with its result returned unboxed, and, when the calls to it in `batch` read only some of the
result, which `decl`'s callers then call instead: a worker returning only those, such as a loop's
array without its finished counter, with no size limit when one value remains.
-/
def Decl.flattenResult (decl : Decl .pure) (batch : Array (Decl .pure)) :
    CompilerM (Array (Decl .pure) × Option Name) := do
  let .code code := decl.value | return (#[decl], none)
  unless (← getConfig).flattenResult do return (#[decl], none)
  -- A constant is computed once, often into a static object; its result is no call's to flatten.
  if decl.params.isEmpty then return (#[decl], none)
  if (getExportNameFor? (← getEnv) decl.name).isSome then return (#[decl], none)
  let resultType ← code.inferType
  if isScalarType resultType then return (#[decl], none)
  let (some shape, leaves) ← (analyze resultType []).run #[] | return (#[decl], none)
  unless shape matches .struct .. do return (#[decl], none)
  let ctx : FlattenResult.Context := {
    self := decl.name, arity := decl.params.size, worker := decl.name ++ `_ret, leaves, shape,
    live := Array.replicate leaves.size true }
  let mut out := #[]
  let mut redirect := none
  let live ← if (← getConfig).liveResult then liveLeaves decl resultType leaves batch else pure #[]
  if live.any id && live.any (!·) then
    let liveCtx := { ctx with worker := decl.name ++ `_live ++ `_ret, live }
    if ← canReturn liveCtx.liveLeaves then
      let copy ← decl.internalize
      if let .code liveCode := copy.value then
        out := out ++ (← mkWorker copy liveCode resultType liveCtx (decl.name ++ `_live))
        redirect := some (decl.name ++ `_live)
  if ← canReturn leaves then
    out := out ++ (← mkWorker decl code resultType ctx decl.name)
  else
    out := out.push decl
  return (out, redirect)

def flattenResult : Pass where
  phase := .mono
  phaseOut := .mono
  name := `flattenResult
  run := fun decls => do
    let mut out := #[]
    let mut redirects := #[]
    for decl in decls do
      let (newDecls, redirect?) ← decl.flattenResult decls
      out := out ++ newDecls
      if let some g := redirect? then redirects := redirects.push (decl.name, decl.params.size, g)
    -- Calls in this batch read only what the `_live` workers return.
    for (f, arity, g) in redirects do
      out ← out.mapM fun d => do
        if d.name == g then return d
        let .code c := d.value | return d
        return { d with value := .code (← redirectCalls f g arity c) }
    return out

builtin_initialize
  registerTraceClass `Compiler.flattenResult (inherited := true)

end Lean.Compiler.LCNF
