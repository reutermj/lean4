/-! `[unboxed_array]`: a fixed-size array of scalars kept as its elements' bytes. Element reads and
writes through `data` are done in place, other uses of `data` convert, and every path that boxes
the value (polymorphic code, the interpreter) copies the bytes. -/

@[unboxed_array] structure U64x4 where
  data : Array UInt64
  size_eq : data.size = 4

@[unboxed_array] structure F32x3 where
  data : Array Float32
  size_eq : data.size = 3

@[unboxed_array] structure U8x300 where
  data : Array UInt8
  size_eq : data.size = 300

@[inline] def U64x4.get (a : U64x4) (i : UInt32) : UInt64 :=
  if h : i.toNat < 4 then a.data[i.toNat]'(by rw [a.size_eq]; exact h) else 0
@[inline] def U64x4.set (a : U64x4) (i : UInt32) (v : UInt64) : U64x4 :=
  if h : i.toNat < 4 then ⟨a.data.set i.toNat v (by rw [a.size_eq]; exact h), by simp [a.size_eq]⟩
  else a

@[inline] def U8x300.get (a : U8x300) (i : UInt32) : UInt8 :=
  if h : i.toNat < 300 then a.data[i.toNat]'(by rw [a.size_eq]; exact h) else 0
@[inline] def U8x300.set (a : U8x300) (i : UInt32) (v : UInt8) : U8x300 :=
  if h : i.toNat < 300 then ⟨a.data.set i.toNat v (by rw [a.size_eq]; exact h), by simp [a.size_eq]⟩
  else a

/-- Writes in a loop, done in place on the value. -/
@[noinline] def fill (k : UInt64) : U64x4 := Id.run do
  let mut a : U64x4 := ⟨#[0, 0, 0, 0], rfl⟩
  let mut i : UInt32 := 0
  while i < 4 do
    a := a.set i (k * i.toUInt64 + a.get i)
    i := i + 1
  return a

/-- A write whose source is still read afterwards: it must copy. -/
@[noinline] def both (a : U64x4) : U64x4 × U64x4 := (a.set 0 99, a)

/-- Over 1023 bytes, more than a constructor object holds. -/
@[noinline] def bytes (n : UInt32) : U8x300 := Id.run do
  let mut a : U8x300 := ⟨Array.replicate 300 0, by simp⟩
  let mut i : UInt32 := 0
  while i < 300 do
    a := a.set i (i * n).toUInt8
    i := i + 1
  return a

def main : IO Unit := do
  let a := fill 5
  IO.println s!"fill: {a.data}"
  let (b, a') := both a
  IO.println s!"both: {b.data} {a'.data}"
  let xs : List U64x4 := [a, b]  -- boxed in a list
  IO.println s!"list: {xs.map (·.get 0)}"
  let f : F32x3 := ⟨#[1.5, 2.5, 3.5], rfl⟩
  IO.println s!"float32: {f.data[2]!} {f.data.size}"
  let c := bytes 7
  IO.println s!"bytes: {c.get 1} {c.get 37} {c.get 299} {c.data.foldl (fun s x => s + x.toNat) 0}"
