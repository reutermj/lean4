/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

prelude
public import Init.Data.ByteArray.Basic
public import Init.Data.Float.Float32

public section

/-!
Reading and writing a 2, 4 or 8 byte scalar at element index `i` of a `ByteArray`, in its bytes
`2 * i`, `4 * i` or `8 * i` onwards, little-endian. Compiled code loads and stores it whole, so a
byte array can hold an array of `UInt32`s unboxed, as C holds a `uint32_t[]`. The precondition, an
index below the number of elements as a `USize`, is what makes the access safe in C; a check of it
compiles to a shift and a comparison.
-/

namespace ByteArray

/-- The `UInt16` at element index `i`, its bytes `2 * i` and `2 * i + 1`. -/
@[extern "lean_byte_array_uget_u16"]
def ugetU16 (a : @& ByteArray) (i : USize) (_h : i < a.usize / 2) : UInt16 :=
  let j := i.toNat * 2
  (a.get! j).toUInt16 ||| ((a.get! (j + 1)).toUInt16 <<< 8)

/-- `a` with the `UInt16` at element index `i` set to `v`, in place if `a` is not shared. -/
@[extern "lean_byte_array_uset_u16"]
def usetU16 (a : ByteArray) (i : USize) (v : UInt16) (_h : i < a.usize / 2) : ByteArray :=
  let j := i.toNat * 2
  (a.set! j v.toUInt8).set! (j + 1) (v >>> 8).toUInt8

/-- The `UInt32` at element index `i`, its bytes `4 * i` to `4 * i + 3`. -/
@[extern "lean_byte_array_uget_u32"]
def ugetU32 (a : @& ByteArray) (i : USize) (_h : i < a.usize / 4) : UInt32 :=
  let j := i.toNat * 4
  (a.get! j).toUInt32 ||| ((a.get! (j + 1)).toUInt32 <<< 8) |||
    ((a.get! (j + 2)).toUInt32 <<< 16) ||| ((a.get! (j + 3)).toUInt32 <<< 24)

/-- `a` with the `UInt32` at element index `i` set to `v`, in place if `a` is not shared. -/
@[extern "lean_byte_array_uset_u32"]
def usetU32 (a : ByteArray) (i : USize) (v : UInt32) (_h : i < a.usize / 4) : ByteArray :=
  let j := i.toNat * 4
  (((a.set! j v.toUInt8).set! (j + 1) (v >>> 8).toUInt8).set! (j + 2) (v >>> 16).toUInt8).set!
    (j + 3) (v >>> 24).toUInt8

/-- The `UInt64` at element index `i`, its bytes `8 * i` to `8 * i + 7`. -/
@[extern "lean_byte_array_uget_u64"]
def ugetU64 (a : @& ByteArray) (i : USize) (_h : i < a.usize / 8) : UInt64 :=
  let j := i.toNat * 8
  (List.range 8).foldl (fun acc k => acc ||| ((a.get! (j + k)).toUInt64 <<< (8 * k).toUInt64)) 0

/-- `a` with the `UInt64` at element index `i` set to `v`, in place if `a` is not shared. -/
@[extern "lean_byte_array_uset_u64"]
def usetU64 (a : ByteArray) (i : USize) (v : UInt64) (_h : i < a.usize / 8) : ByteArray :=
  let j := i.toNat * 8
  (List.range 8).foldl (fun acc k => acc.set! (j + k) (v >>> (8 * k).toUInt64).toUInt8) a

/-- The `Float32` at element index `i`, its bits a `UInt32` (`ugetU32`). -/
@[extern "lean_byte_array_uget_f32"]
def ugetF32 (a : @& ByteArray) (i : USize) (h : i < a.usize / 4) : Float32 :=
  Float32.ofBits (a.ugetU32 i h)

/-- `a` with the `Float32` at element index `i` set to `v`, its bits a `UInt32` (`usetU32`). -/
@[extern "lean_byte_array_uset_f32"]
def usetF32 (a : ByteArray) (i : USize) (v : Float32) (h : i < a.usize / 4) : ByteArray :=
  a.usetU32 i v.toBits h

end ByteArray
