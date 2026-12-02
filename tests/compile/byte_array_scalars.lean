/-! `ByteArray.ugetU32` and the like: scalars read and written whole, copying a shared array. -/
def test : IO Unit := do
  let mut a : ByteArray := ⟨Array.replicate 32 0⟩
  if h : (1 : USize).toNat * 4 + 4 ≤ a.size then
    a := a.usetU32 1 0xDEADBEEF h
  let w := if h : (1 : USize).toNat * 4 + 4 ≤ a.size then a.ugetU32 1 h else 0
  let b := a.get! 4
  let mut c := a
  if h : (2 : USize).toNat * 8 + 8 ≤ c.size then c := c.usetU64 2 0x0102030405060708 h
  let q := if h : (2 : USize).toNat * 8 + 8 ≤ c.size then c.ugetU64 2 h else 0
  let f := if h : (3 : USize).toNat * 4 + 4 ≤ c.size then (c.usetF32 3 1.5 h) else c
  let g := if h : (3 : USize).toNat * 4 + 4 ≤ f.size then f.ugetF32 3 h else 0
  IO.println s!"{w} {b} {q} {g} {a.get! 4} {c.get! 16}"
def main : IO Unit := test
