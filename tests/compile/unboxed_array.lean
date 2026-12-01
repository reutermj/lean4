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

/-- Elements that are `[unboxed_struct]`s. -/
@[unboxed_struct] structure Pt where
  x : Int32
  y : Int32
  deriving Inhabited

@[unboxed_array] structure Pts where
  data : Array Pt
  size_eq : data.size = 5

@[inline] def Pts.get (a : Pts) (i : UInt32) : Pt :=
  if h : i.toNat < 5 then a.data[i.toNat]'(by rw [a.size_eq]; exact h) else default
@[inline] def Pts.set (a : Pts) (i : UInt32) (v : Pt) : Pts :=
  if h : i.toNat < 5 then ⟨a.data.set i.toNat v (by rw [a.size_eq]; exact h), by simp [a.size_eq]⟩
  else a

@[noinline] def walk (n : UInt32) : Pts := Id.run do
  let mut a : Pts := ⟨#[⟨1, -1⟩, ⟨2, -2⟩, ⟨3, -3⟩, ⟨4, -4⟩, ⟨5, -5⟩], rfl⟩
  let mut r : UInt32 := 0
  while r < n do
    let mut i : UInt32 := 0
    while i < 5 do
      let p := a.get i
      a := a.set i ⟨p.x + (p.y &&& 7), p.y ^^^ p.x⟩
      i := i + 1
    r := r + 1
  return a

/-- A constant table, a global: read in place, and copied before a write, which must not change it. -/
def table : U64x4 := ⟨#[3, 1, 4, 1], rfl⟩

@[noinline] def lookup (n : UInt32) : UInt64 := Id.run do
  let mut acc : UInt64 := 0
  let mut i : UInt32 := 0
  while i < n do
    acc := acc + table.get (i % 4)
    i := i + 1
  return acc

@[noinline] def bump (k : UInt64) : U64x4 := table.set 0 k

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
  IO.println s!"table: {lookup 10} {(bump 7).data} {(bump 8).data} {table.data}"
  let w := walk 3
  IO.println s!"structs: {w.data.map fun p => (p.x, p.y)} {(w.set 2 ⟨9, 9⟩).get 2 |>.x}"
