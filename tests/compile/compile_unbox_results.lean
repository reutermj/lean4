/-!
Functions returning values of types whose constructors have at most one field each, such as
`Option`, `Except` and the results of `IO` actions, return them in registers instead of allocating
a constructor object. These check that results are the same whether they are taken apart by the
caller, passed through closures, the interpreter or join points, returned by functions compiled
without the optimization, or returned under an exported name.
-/

@[noinline] def half? (n : Nat) : Option Nat := if n % 2 == 0 then some (n / 2) else none

@[noinline] def firstHalf : List Nat → Option Nat
  | [] => none
  | x :: xs => match half? x with
    | some h => some h
    | none => firstHalf xs

-- The result flows through a join point before being returned.
@[noinline] def pick (b : Bool) (x : Nat) : Option Nat :=
  let o := if b then half? x else some x
  match o with
  | some v => some (v + 1)
  | none => none

@[noinline] def checked (n : Nat) : Except String Nat :=
  if n > 100 then .error s!"too big: {n}" else .ok (n * 2)

@[noinline] def sumChecked (xs : List Nat) : Except String Nat := do
  let mut s := 0
  for x in xs do
    s := s + (← checked x)
  return s

inductive Shape where
  | point
  | circle (r : Nat)
  | square (side : Nat)
  deriving Repr

@[noinline] def grow : Shape → Nat → Shape
  | .point, _ => .point
  | .circle r, k => .circle (r + k)
  | .square s, k => if s > 10 then .point else .square (s * k)

@[noinline] def step (r : IO.Ref Nat) (k : Nat) : IO Nat := do
  if k > 50 then throw (IO.userError s!"step {k}")
  r.modify (· + k)
  r.get

@[noinline] def steps (r : IO.Ref Nat) : Nat → IO Nat
  | 0 => r.get
  | n + 1 => do let _ ← step r n; steps r n

@[noinline] def tryStep (r : IO.Ref Nat) (k : Nat) : IO String := do
  try return s!"ok {← step r k}"
  catch e => return s!"caught {e}"

mutual
@[noinline] def evenFirst : List Nat → Option Nat
  | [] => none
  | x :: xs => if x % 2 == 0 then some x else oddFirst xs
@[noinline] def oddFirst : List Nat → Option Nat
  | [] => none
  | x :: xs => if x % 2 == 1 then some x else evenFirst xs
end

-- Only passes on another function's result.
@[noinline] def viaHalf (n : Nat) : Option Nat := half? (n + 1)

set_option compiler.unboxResults false in
-- Compiled without the optimization, calling and called by functions compiled with it.
@[noinline] def plainHalf (n : Nat) : Option Nat := (half? n).map (· * 10)

@[noinline] def usesPlain (n : Nat) : Option Nat := do
  let v ← plainHalf n
  return v + 1

-- Declared before it is implemented, as `Lean.Meta.inferType` is.
@[extern "lean_test_unbox_results_find"]
opaque findAbove (xs : List Nat) (k : Nat) : IO (Option Nat)

@[export lean_test_unbox_results_find]
def findAboveImpl (xs : List Nat) (k : Nat) : IO (Option Nat) := do
  if k > 100 then throw (IO.userError s!"bad key {k}")
  return xs.find? (· > k)

def describeFind (k : Nat) : IO String := do
  try
    match ← findAbove [1, 5, 9] k with
    | some v => return s!"found {v}"
    | none => return "none"
  catch e => return s!"error {e}"

-- More constructors than the bits of a result's mask: results of this type stay objects.
inductive Many where
  | c0 | c1 | c2 | c3 | c4 | c5 | c6 | c7 | c8 | c9 | c10 | c11 | c12 | c13 | c14 | c15 | c16
  | c17 | c18 | c19 | c20 | c21 | c22 | c23 | c24 | c25 | c26 | c27 | c28 | c29 | c30 | c31 | c32
  | some (n : Nat)
  deriving Repr

@[noinline] def mkMany : Nat → Many
  | 0 => .c32
  | n + 1 => .some n

-- A join point taking either an unboxed argument or a constructor, after some other work.
@[noinline] def tick (r : IO.Ref Nat) : IO Unit := r.modify (· + 1)

@[noinline] def sizes (ref : IO.Ref Nat) (b c : Bool) (o : Option (Array Nat)) (n : Nat) :
    IO Nat := do
  let r := if b then o else if c then o else none
  tick ref
  match r with
  | some a => return a.size + n
  | none => return n * 7 + 3

-- Types with computed fields keep object results: their constructor objects hold the computed
-- fields too.
inductive Token where
  | num (n : Nat)
  | ident (s : String)
with
  @[computed_field] width : Token → Nat
    | .num _ => 1
    | .ident s => s.length

@[noinline] def lexToken (s : String) : Token :=
  if s.isNat then .num s.toNat! else .ident s

@[noinline] def describeToken (s : String) : String :=
  match lexToken s with
  | t@(.num n) => s!"num {n} width {t.width}"
  | t@(.ident x) => s!"ident {x} width {t.width}"

inductive Proved where
  | num (n : Nat)
  | ident (s : String)
with
  @[computed_field] valid : Proved → Prop
    | _ => True

@[noinline] def mkProved (n : Nat) (s : String) : Proved :=
  if n == 0 then .ident s else .num n

@[noinline] def describeProved (n : Nat) : String :=
  match mkProved n "zero" with
  | .num n => s!"num {n}"
  | .ident s => s!"ident {s}"

def main : IO Unit := do
  IO.println (firstHalf [3, 5, 8, 10], firstHalf [3, 5])
  IO.println (pick true 6, pick true 7, pick false 7)
  IO.println (repr (sumChecked [1, 2, 3]), repr (sumChecked [1, 200, 3]))
  IO.println (repr (grow .point 2), repr (grow (.circle 1) 2), repr (grow (.square 3) 4),
    repr (grow (.square 20) 1))
  let r ← IO.mkRef 0
  IO.println (← steps r 5)
  IO.println (← tryStep r 1)
  IO.println (← tryStep r 100)
  IO.println (evenFirst [1, 3, 4, 5], evenFirst [3, 5, 7], oddFirst [2, 4, 6])
  IO.println (viaHalf 3, viaHalf 4)
  IO.println (plainHalf 4, usesPlain 4, usesPlain 3)
  -- Through closures, which receive objects.
  let fs : List (Nat → Option Nat) :=
    [half?, viaHalf, plainHalf, usesPlain, fun n => pick (n > 3) n]
  IO.println (fs.map (· 8))
  let acts : List (IO Nat) := [step r 1000, step r 1]
  for a in acts do
    try IO.println (← a) catch e => IO.println s!"error {e}"
  for k in [0, 5, 9, 200] do
    IO.println (← describeFind k)
  let find : Nat → IO (Option Nat) := findAbove [2, 4]
  IO.println (← find 3)
  let many : List (Nat → Many) := [mkMany]
  IO.println (repr ((many.map (· 0)) ++ (many.map (· 5))))
  IO.println (← sizes r true false (some #[1, 2]) 1, ← sizes r false false (some #[1]) 1)
  IO.println (["12", "abc", "x"].map describeToken)
  IO.println (([0, 4].map describeProved), (([0, 4].map (mkProved · "z"))).map (·.ctorIdx))
