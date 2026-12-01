/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

prelude
public import Init.Data.Float.Float
public import Init.Data.Float.Float32

public section

namespace Lean.Compiler

/-!
Operations the code generator uses on an `[unboxed_array]` (`Lean.Compiler.LCNF.unboxedArrayAttr`):
a structure of an array of `n` scalars and a proof of its size, kept as the `n` elements' bytes.
Compiled code reads and writes an element in place; these functions are for the interpreter, which
keeps the value as a byte array object (`lean_sarray_object`) of those bytes. The compiler calls them, with an index it
has checked against `n`; their bodies are never run.

`kind` is the element's: 0 to 3 for `UInt8` to `UInt64`, 4 for `Float32`, 5 for `Float`.
-/

/-- The bytes of the first `n` elements of `a` as an `[unboxed_array]`, zero past its end. -/
@[extern "lean_uarr_of_array"] unsafe def uarrOfArray {S α : Type} (a : @& Array α) (n : USize)
    (kind : UInt8) : S :=
  unsafeCast (a, n, kind)

/-- A copy of an `[unboxed_array]`'s `nbytes` bytes, for the interpreter, which keeps values as
objects without reference counts and copies them where compiled code would copy the value. -/
@[extern "lean_uarr_copy"] unsafe def uarrCopy {S : Type} (s : @& S) (nbytes : USize) : S :=
  unsafeCast (s, nbytes)

/-- An `[unboxed_array]` of the `nbytes` bytes at offset `off` of the scalars of `src`, a struct
value holding it, for the interpreter. -/
@[extern "lean_uarr_of_scalars"] unsafe def uarrOfScalars {S T : Type} (src : @& T) (off nbytes : USize) :
    S :=
  unsafeCast (src, off, nbytes)

/-- Writes the `nbytes` bytes of the `[unboxed_array]` `src` at offset `off` of the scalars of
`dst`, a struct value the interpreter is building, in place. -/
@[extern "lean_uarr_write_scalars"] unsafe def uarrWriteScalars {S T : Type} (dst : @& T) (off : USize)
    (src : @& S) (nbytes : USize) : Unit :=
  unsafeCast (dst, off, src, nbytes)

/-- The `n` elements of an `[unboxed_array]` as an `Array`. -/
@[extern "lean_uarr_to_array"] unsafe def uarrToArray {S α : Type} (s : @& S) (n : USize)
    (kind : UInt8) : Array α :=
  unsafeCast (s, n, kind)

@[extern "lean_uarr_get_u8"] unsafe def uarrGetU8 {S : Type} (s : @& S) (i : USize) : UInt8 :=
  unsafeCast (s, i)

@[extern "lean_uarr_set_u8"] unsafe def uarrSetU8 {S : Type} (s : @& S) (n i : USize) (v : UInt8) : S :=
  unsafeCast (s, n, i, v)

@[extern "lean_uarr_get_u16"] unsafe def uarrGetU16 {S : Type} (s : @& S) (i : USize) : UInt16 :=
  unsafeCast (s, i)

@[extern "lean_uarr_set_u16"] unsafe def uarrSetU16 {S : Type} (s : @& S) (n i : USize) (v : UInt16) : S :=
  unsafeCast (s, n, i, v)

@[extern "lean_uarr_get_u32"] unsafe def uarrGetU32 {S : Type} (s : @& S) (i : USize) : UInt32 :=
  unsafeCast (s, i)

@[extern "lean_uarr_set_u32"] unsafe def uarrSetU32 {S : Type} (s : @& S) (n i : USize) (v : UInt32) : S :=
  unsafeCast (s, n, i, v)

@[extern "lean_uarr_get_u64"] unsafe def uarrGetU64 {S : Type} (s : @& S) (i : USize) : UInt64 :=
  unsafeCast (s, i)

@[extern "lean_uarr_set_u64"] unsafe def uarrSetU64 {S : Type} (s : @& S) (n i : USize) (v : UInt64) : S :=
  unsafeCast (s, n, i, v)

@[extern "lean_uarr_get_f32"] unsafe def uarrGetF32 {S : Type} (s : @& S) (i : USize) : Float32 :=
  unsafeCast (s, i)

@[extern "lean_uarr_set_f32"] unsafe def uarrSetF32 {S : Type} (s : @& S) (n i : USize) (v : Float32) : S :=
  unsafeCast (s, n, i, v)

@[extern "lean_uarr_get_f64"] unsafe def uarrGetF64 {S : Type} (s : @& S) (i : USize) : Float :=
  unsafeCast (s, i)

@[extern "lean_uarr_set_f64"] unsafe def uarrSetF64 {S : Type} (s : @& S) (n i : USize) (v : Float) : S :=
  unsafeCast (s, n, i, v)

/-!
Elements that are `[unboxed_struct]`s (`kind` 6), of `esize` bytes each. The interpreter boxes an
element as the constructor object of its scalars, as compiled code boxes the structure.
-/

/-- The bytes of the first `n` elements of `a` as an `[unboxed_array]`, zero past its end. -/
@[extern "lean_uarr_of_array_struct"] unsafe def uarrOfArrayS {S E : Type} (a : @& Array E) (n : USize)
    (esize : USize) : S :=
  unsafeCast (a, n, esize)

/-- The `n` elements of an `[unboxed_array]` as an `Array`. -/
@[extern "lean_uarr_to_array_struct"] unsafe def uarrToArrayS {S E : Type} (s : @& S) (n : USize)
    (esize : USize) : Array E :=
  unsafeCast (s, n, esize)

@[extern "lean_uarr_get_struct"] unsafe def uarrGetS {S E : Type} (s : @& S) (i : USize)
    (esize : USize) : E :=
  unsafeCast (s, i, esize)

@[extern "lean_uarr_set_struct"] unsafe def uarrSetS {S E : Type} (s : @& S) (n i : USize) (v : @& E)
    (esize : USize) : S :=
  unsafeCast (s, n, i, v, esize)

end Lean.Compiler
