/-!
Loops whose state is a structure, which parameter flattening passes as separate fields. These check
that the loops compute the same results whether or not their state is flattened, including where
the state is used whole: returned when the loop ends, passed to a function on every iteration, or
captured by a closure.
-/

/-- State taken apart only, passed back into the loop. -/
def collatzSteps (n : UInt64) : UInt64 := Id.run do
  let mut x := n
  let mut steps : UInt64 := 0
  while x != 1 do
    if x % 2 == 0 then
      x := x / 2
    else
      x := 3 * x + 1
    steps := steps + 1
  return steps

/-- The whole state is returned when the loop ends. -/
def minMax (xs : Array UInt64) : UInt64 × UInt64 := Id.run do
  let mut lo : UInt64 := 0xFFFFFFFFFFFFFFFF
  let mut hi : UInt64 := 0
  for x in xs do
    lo := min lo x
    hi := max hi x
  return (lo, hi)

/-- State holding objects. -/
def splitByParity (xs : List Nat) : List Nat × List Nat × Nat := Id.run do
  let mut evens : List Nat := []
  let mut odds : List Nat := []
  let mut total := 0
  for x in xs do
    if x % 2 == 0 then
      evens := x :: evens
    else
      odds := x :: odds
    total := total + x
  return (evens.reverse, odds.reverse, total)

/-- Three variables: a nested state, flattened one level per round. -/
def stats (xs : Array Float) : Float × Float × Float := Id.run do
  let mut sum := 0.0
  let mut sumSq := 0.0
  let mut count := 0.0
  for x in xs do
    sum := sum + x
    sumSq := sumSq + x * x
    count := count + 1.0
  return (sum, sumSq, count)

/-- A helper taking the whole state, called on every iteration: the state is not flattened. -/
@[noinline] def score (s : Nat × Nat) : Nat := s.1 * 3 + s.2

def scoredSum (n : Nat) : Nat := Id.run do
  let mut s : Nat × Nat := (0, 0)
  let mut acc := 0
  for i in [0:n] do
    s := (s.1 + i, s.2 + 1)
    acc := acc + score s
  return acc + s.1

/-- The state captured by a closure on the way out. -/
def labelled (xs : List String) : String := Id.run do
  let mut count := 0
  let mut longest := ""
  for x in xs do
    count := count + 1
    if x.length > longest.length then
      longest := x
  let describe := fun (pre : String) => s!"{pre}{count} words, longest {longest}"
  return describe "> "

/-- An early `return` of the state from inside the loop. -/
def firstRepeat (xs : List Nat) : Option (Nat × Nat) := Id.run do
  let mut prev := 0
  let mut i := 0
  for x in xs do
    if i > 0 && x == prev then
      return some (i, x)
    prev := x
    i := i + 1
  return none

/-- The whole state returned on two different paths out of the loop. -/
def twoExits (i : Nat) (s : UInt64 × UInt64) : UInt64 × UInt64 :=
  match i with
  | 0 => s
  | i + 1 => if s.1 > 100 then s else twoExits i (s.2, s.1 + s.2)

mutual
/-- Mutual recursion passing the state on: not flattened, as each call would rebuild it. -/
def evenSteps (i : Nat) (s : Nat × Nat) : Nat :=
  match i with
  | 0 => s.1 + s.2
  | i + 1 => if s.1 % 3 == 0 then oddSteps i s else evenSteps i (s.1 + 1, s.2)
def oddSteps (i : Nat) (s : Nat × Nat) : Nat :=
  match i with
  | 0 => s.1 * s.2
  | i + 1 => evenSteps i (s.1 + 2, s.2 + 1)
end

/-- State carrying a proof, which gets no parameter of its own. -/
structure Bounded where
  n : Nat
  h : n < 1000
  tag : UInt8

def countUp (i : Nat) (b : Bounded) : Nat :=
  match i with
  | 0 => b.n + b.tag.toNat
  | i + 1 =>
    if h : b.n + 1 < 1000 then countUp i ⟨b.n + 1, h, b.tag + 1⟩ else countUp i b

def main : IO Unit := do
  IO.println (collatzSteps 27)
  IO.println (minMax #[5, 3, 9, 1, 7])
  IO.println (minMax #[])
  IO.println (splitByParity [1, 2, 3, 4, 5, 6, 7])
  IO.println (stats #[1.0, 2.0, 3.0, 4.0])
  IO.println (scoredSum 10)
  IO.println (labelled ["a", "bbb", "cc"])
  IO.println (firstRepeat [1, 2, 2, 3])
  IO.println (firstRepeat [1, 2, 3])
  IO.println (twoExits 20 (1, 1))
  IO.println (twoExits 3 (1, 1))
  IO.println (evenSteps 25 (1, 1))
  IO.println (countUp 50 ⟨990, by decide, 3⟩)
