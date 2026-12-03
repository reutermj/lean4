/-!
Loops whose bodies continue after an `if`, which `do` notation compiles to a local function called
from each branch with its result passed to the loop's join point. Contification turns such a local
function into a join point; these check that the loops compute the same results either way.
-/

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

/-- Code after an `if` with no `else`, over an array. -/
def countAndSum (xs : Array Nat) : Nat × Nat := Id.run do
  let mut count := 0
  let mut total := 0
  for x in xs do
    if x > 3 then
      count := count + 1
    total := total + x
  return (count, total)

/-- `break` and `continue` in the branches, so the join point also sees `done`. -/
def firstOverSkippingOdd (xs : List Nat) (limit : Nat) : Option Nat := Id.run do
  let mut found := none
  let mut seen := 0
  for x in xs do
    if x % 2 == 1 then
      continue
    if x > limit then
      found := some x
      break
    seen := seen + 1
  return found.map (· + seen)

/-- Two `if`s in a row: two local functions, the second called from inside the first. -/
def classify (xs : Array Int) : Nat × Nat × Int := Id.run do
  let mut neg := 0
  let mut big := 0
  let mut acc : Int := 0
  for x in xs do
    if x < 0 then
      neg := neg + 1
    if x.natAbs > 10 then
      big := big + 1
    acc := acc + x
  return (neg, big, acc)

/-- A loop nested in another, each with code after an `if`. -/
def nested (n : Nat) : Nat := Id.run do
  let mut total := 0
  for i in [0:n] do
    let mut row := 0
    for j in [0:n] do
      if (i + j) % 3 == 0 then
        row := row + j
      row := row + 1
    if row % 2 == 0 then
      total := total + row
    total := total + i
  return total

/-- Early `return` from inside the loop. -/
def indexOfFirstNeg (xs : Array Int) : Int := Id.run do
  let mut i := 0
  for x in xs do
    if x < 0 then
      return i
    i := i + 1
  return -1

/-- The same shape in a monad with effects. -/
def logEvens (xs : List Nat) : StateM (Array String) Nat := do
  let mut kept := 0
  for x in xs do
    if x % 2 == 0 then
      modify (·.push s!"even {x}")
      kept := kept + 1
    modify (·.push s!"saw {x}")
  return kept

@[noinline] def big (n : Nat) : Nat := n * 3 + 7

/--
A local function tail-called from inside another that is contified. It must stay a function:
as a join point, its `return` would skip the code after the `let`.
-/
def tailCalleeOfContified (c d e : Bool) (n : Nat) : Nat :=
  let r :=
    if c then
      let g := fun (x : Nat) => big (big x + n) + big (x + big n)
      let h := fun (y : Nat) => if d then g (big y) else g (big (y + 2))
      if e then h (big n) else h (big (n + 5))
    else big (big n)
  r + 1

def main : IO Unit := do
  IO.println (collatzSteps 27)
  IO.println (countAndSum #[1, 5, 2, 8, 3, 4])
  IO.println (firstOverSkippingOdd [1, 2, 4, 3, 10, 12] 5)
  IO.println (firstOverSkippingOdd [2, 4] 5)
  IO.println (classify #[-20, 3, 15, -1, 0, 11])
  IO.println (nested 7)
  IO.println (indexOfFirstNeg #[3, 1, -4, 1, -5])
  IO.println (indexOfFirstNeg #[3, 1])
  let (kept, log) := (logEvens [1, 2, 3, 4]).run #[]
  IO.println kept
  IO.println log
  IO.println [tailCalleeOfContified true true true 1, tailCalleeOfContified true false true 1,
    tailCalleeOfContified true true false 1, tailCalleeOfContified false true true 1]
