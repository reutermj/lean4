/-! Loops as C code compiles to them: the state of a loop over several variables, the code after an
`if` inside it, calls whose arguments do not change, results returned as tuples of scalars, and
signed constants. -/

/-- Four loop variables (a nested state), an `if` in the loop, and a `Float`, `Bool` and `UInt8`
in the result. -/
@[noinline] def collatz (limit : UInt64) : UInt64 × Float × Bool × UInt8 := Id.run do
  let mut steps : UInt64 := 0
  let mut sum : Float := 0
  let mut odd := false
  let mut last : UInt8 := 0
  for s in [1:limit.toNat] do
    let mut x := s.toUInt64
    while x != 1 do
      if x % 2 == 1 then
        x := 3 * x + 1
        odd := !odd
      else
        x := x / 2
      steps := steps + 1
    sum := sum + s.toFloat / 2
    last := s.toUInt8
  return (steps, sum, odd, last)

/-- A pure function of an unchanging argument in the loop's condition, as `strlen` is in C. -/
@[noinline] def len (xs : Array UInt8) : Nat := Id.run do
  let mut n := 0
  for x in xs do
    if x == 0 then return n
    n := n + 1
  return n

@[noinline] def countIn (c : UInt8) (xs : Array UInt8) : Nat := Id.run do
  let mut k := 0
  let mut i := 0
  while i < len xs do
    if xs[i]! == c then k := k + 1
    i := i + 1
  return k

/-- Two results, as through C's pointer out-parameters. -/
@[noinline] def divmod (v d : UInt32) : Unit × UInt32 × UInt32 := ((), v / d, v % d)

@[noinline] def digits (v : UInt32) : UInt32 := Id.run do
  let mut v := v
  let mut sum := 0
  while v != 0 do
    let (_, q, r) := divmod v 10
    sum := sum + r
    v := q
  return sum

/-- Signed constants and a state machine over them. -/
@[noinline] def states (n : Nat) : Int32 × Int8 := Id.run do
  let mut s : Int32 := -1
  let mut t : Int8 := -3
  for i in [0:n] do
    if s == -1 then s := 2
    else if s == 2 then s := (if i % 3 == 0 then -7 else 2)
    else s := -1
    t := t - 3
  return (s, t)

/-- An early `return` from a loop: the loop exits with an `Option` of the result, returned unboxed. -/
@[noinline] def firstDivisor (v : UInt32) : UInt32 := Id.run do
  for d in [2:64] do
    if v % d.toUInt32 == 0 then return d.toUInt32
  return 0

@[noinline] def firstFloat (n : UInt64) : Float := Id.run do
  let mut x : Float := 1
  for _ in [0:n.toNat] do
    x := x * 1.5
    if x > 100 then return x
  return -1

def main : IO Unit := do
  let (steps, sum, odd, last) := collatz 1000
  IO.println s!"collatz: {steps} {sum} {odd} {last}"
  IO.println s!"count: {countIn 111 "hello world foo".toUTF8.toList.toArray}"
  IO.println s!"digits: {digits 987654321}"
  let (s, t) := states 10
  IO.println s!"states: {s} {t}"
  IO.println s!"early: {firstDivisor 35} {firstDivisor 97} {firstDivisor 64} {firstFloat 20} {firstFloat 3}"
