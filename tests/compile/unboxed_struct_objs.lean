/-!
`[unboxed_struct]` structures with object fields: the struct holds a reference to each, which
copying it increments and dropping it decrements. Each case checks a path that copies, drops,
boxes or reads them; a miscount shows as a wrong value, a crash, or a leak under `LEAN_CHECK`.
-/

@[unboxed_struct] structure Named where
  id : UInt32
  name : String
  weight : Float
  tags : Array String


@[noinline] def mkNamed (i : UInt32) (s : String) : Named :=
  { id := i, name := s ++ "!", weight := i.toFloat / 2, tags := #[s, s ++ s] }

@[noinline] def rename (n : Named) (s : String) : Named := { n with name := s }

@[noinline] def describe (n : Named) : String :=
  s!"{n.id} {n.name} {n.weight} {n.tags}"

/-- Keeps one, drops the other: the dropped one's strings are freed, the kept one's not. -/
@[noinline] def pick (a b : Named) (first : Bool) : Named := if first then a else b

/-- Boxes each into an array, then reads them back. -/
@[noinline] def roundTrip (xs : Array Named) : String :=
  xs.foldl (fun acc n => acc ++ describe n ++ ";") ""

/-- A struct in a polymorphic position, through `Option`. -/
@[noinline] def maybe (n : Named) (b : Bool) : Option Named := if b then some n else none

@[noinline] def loop (n : Nat) (acc : Named) : Named :=
  match n with
  | 0 => acc
  | n + 1 => loop n { acc with tags := acc.tags.push s!"t{n}", id := acc.id + 1 }

/-- A result of a scalar and objects, returned as an unboxed tuple holding the objects. -/
@[noinline] def find (xs : List String) (s : String) : Bool × List String :=
  match xs with
  | [] => (false, [])
  | x :: rest =>
    if x == s then (true, rest) else
    let (found, rest') := find rest s
    (found, x :: rest')

def main : IO Unit := do
  let a := mkNamed 1 "a"
  let b := mkNamed 2 "b"
  IO.println (describe a)
  IO.println (describe (rename a "z"))
  IO.println (describe a)
  IO.println (describe (pick a b true))
  IO.println (describe (pick a b false))
  IO.println (roundTrip #[a, b, rename b "c"])
  match maybe b true with
  | some n => IO.println (describe n)
  | none => IO.println "none"
  IO.println (describe (loop 3 a))
  IO.println (describe a)
  IO.println (find ["a", "b", "c"] "b")
  IO.println (find ["a", "b", "c"] "z")
