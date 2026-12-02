/-!
Writes of a scalar array the compiler knows is not shared skip the check (`EmitC`'s `exclusive`): a
loop writing an array makes it exclusive once on entering. An array shared on entry is copied then,
so the other reference still sees the original.
-/

@[noinline] partial def fill (a : ByteArray) (i : USize) (v : UInt8) : ByteArray :=
  if h : i.toNat < a.size then
    let a := a.uset i v h
    let a := if h2 : i.toNat < a.size then a.uset i (v + 1) h2 else a
    fill a (i + 1) (v + 2)
  else a

@[noinline] partial def fill32 (a : ByteArray) (i : USize) : ByteArray :=
  if h : i < a.usize / 4 then
    let a := a.usetU32 i (i.toUInt32 * 1000) h
    fill32 a (i + 1)
  else a

def main : IO Unit := do
  let a : ByteArray := ⟨#[0, 0, 0, 0]⟩
  let b := fill a 0 10
  IO.println s!"{a.data} {b.data}"
  let c := fill b 2 50
  IO.println s!"{b.data} {c.data}"
  let d : ByteArray := ⟨Array.replicate 12 0⟩
  let e := fill32 d 0
  IO.println s!"{d.data} {e.data}"
