/-! `[unboxed_struct]` structures are passed by value; check every path that boxes them. -/

@[unboxed_struct] structure W2 where
  a : UInt64
  b : UInt64
  deriving DecidableEq, Inhabited

@[unboxed_struct] structure Mixed where
  x : UInt8
  y : UInt32
  z : Float
  w : UInt16

/-- Laid out as C would: `tag` at 0, `p` at 1 (3 bytes, aligned to 1), `w` at 4, `f` at 8; 16 bytes. -/
@[unboxed_struct] structure Pixel where
  r : UInt8
  g : UInt8
  b : UInt8
  deriving DecidableEq, Inhabited

@[unboxed_struct] structure Px where
  tag : UInt8
  p : Pixel
  w : UInt32
  f : Float
  deriving Inhabited

@[noinline] def brighten (x : Px) : Px := { x with p := { x.p with g := x.p.g + 1 }, w := x.w * 2 }

structure Holder where
  w : W2
  n : Nat

@[noinline] def mk (x : UInt64) : W2 := ⟨x, x + 1⟩
@[noinline] def swap (w : W2) : W2 := ⟨w.b, w.a⟩
@[noinline] def mixed (m : Mixed) : Mixed := { m with y := m.y + 1, z := m.z * 2 }
@[noinline] def total : W2 → UInt64
  | ⟨a, b⟩ => a + b

def origin : W2 := ⟨10, 20⟩

def fib (n : Nat) : W2 := Id.run do
  let mut w : W2 := ⟨0, 1⟩
  for _ in [0:n] do
    w := ⟨w.b, w.a + w.b⟩
  return w

@[noinline] def pair (x : UInt64) : W2 × W2 := (mk x, swap (mk x))

@[noinline] def ioMk (x : UInt64) : IO W2 := return mk x

/-- A loop whose state tuple holds the struct and two counters: the tuple is flattened into the
loop's parameters, so the struct is never boxed between iterations. -/
def walk (n : Nat) : W2 × UInt64 := Id.run do
  let mut w : W2 := ⟨1, 0⟩
  let mut steps : UInt64 := 0
  let mut i := 0
  while i < n do
    w := ⟨w.b + 1, w.a⟩
    steps := steps + 2
    i := i + 1
  return (w, steps)

def main : IO Unit := do
  let w := swap (mk 5)
  IO.println s!"swap: {w.a} {w.b}"
  let arr : Array W2 := #[mk 1, mk 2, swap (mk 3)]
  IO.println s!"array: {arr[2]!.a} {arr.size} {arr.foldl (fun s v => s + total v) 0}"
  let h : Holder := ⟨mk 7, 3⟩
  IO.println s!"holder: {h.w.b} {h.n}"
  IO.println s!"eq: {decide (mk 1 = mk 1)} {decide (mk 1 = mk 2)}"
  let m := mixed ⟨1, 2, 1.5, 3⟩
  IO.println s!"mixed: {m.x} {m.y} {m.z} {m.w}"
  IO.println s!"fib: {(fib 10).a}"
  IO.println s!"constant: {origin.a + origin.b}"
  let f := fun (v : W2) => v.a * 10 + v.b
  IO.println s!"closure: {f (mk 4)} {(arr.map swap)[0]!.a}"
  let o : Option W2 := some (mk 8)
  IO.println s!"option: {o.map (·.b)}"
  let (p, q) := pair 2
  IO.println s!"pair: {p.a} {q.a}"
  let v ← ioMk 9
  IO.println s!"io: {v.b}"
  let (wl, st) := walk 7
  IO.println s!"loop: {wl.a} {wl.b} {st}"
  let px := brighten ⟨7, ⟨1, 2, 3⟩, 10, 0.5⟩
  let pxs : Array Px := #[px, brighten px]
  IO.println s!"nested: {px.tag} {px.p.r} {px.p.g} {px.p.b} {px.w} {px.f} {pxs[1]!.p.g} {decide (px.p = ⟨1, 3, 3⟩)}"
  match mk 30 with
  | ⟨a, b⟩ => IO.println s!"match: {a} {b}"
