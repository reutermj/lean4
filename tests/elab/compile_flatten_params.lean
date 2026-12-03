/-!
Parameter flattening: a recursive function whose structure parameter is only taken apart where it
can loop again gets a worker taking the structure's fields. Where the structure is used whole on a
path out of the loop, it is rebuilt there, once.
-/

set_option trace.Compiler.saveMono true

/-!
A loop over an array returning its whole state when it ends.
-/
/--
trace: [Compiler.saveMono] size: 21
    def _private.Init.Data.Array.Basic.0.Array.forIn'Unsafe.loop._at_.minMax.spec_0._flat as sz i b_0 b_1 : Prod UInt64
      UInt64 :=
      jp _jp.1 _y.2 _y.3 : Prod UInt64 UInt64 :=
        let _x.4 := 1;
        let _x.5 := USize.add i _x.4;
        let _x.6 := _private.Init.Data.Array.Basic.0.Array.forIn'Unsafe.loop._at_.minMax.spec_0._flat as sz _x.5 _y.2 _y.3;
        return _x.6;
      let _x.7 := USize.decLt i sz;
      cases _x.7 : Prod UInt64 UInt64
      | Bool.false =>
        let _x.8 := Prod.mk ◾ ◾ b_0 b_1;
        return _x.8
      | Bool.true =>
        let a := Array.uget ◾ as i ◾;
        jp _jp.9 _y.10 : Prod UInt64 UInt64 :=
          let _x.11 := UInt64.decLe b_1 a;
          cases _x.11 : Prod UInt64 UInt64
          | Bool.false =>
            goto _jp.1 _y.10 b_1
          | Bool.true =>
            goto _jp.1 _y.10 a;
        let _x.12 := UInt64.decLe b_0 a;
        cases _x.12 : Prod UInt64 UInt64
        | Bool.false =>
          goto _jp.9 a
        | Bool.true =>
          goto _jp.9 b_0
[Compiler.saveMono] size: 8
    def minMax xs : Prod UInt64 UInt64 :=
      let lo := 18446744073709551615;
      let hi := 0;
      let sz := Array.usize ◾ xs;
      let _x.1 := 0;
      let _x.2 := _private.Init.Data.Array.Basic.0.Array.forIn'Unsafe.loop._at_.minMax.spec_0._flat xs sz _x.1 lo hi;
      cases _x.2 : Prod UInt64 UInt64
      | Prod.mk fst snd =>
        let _x.3 := Prod.mk ◾ ◾ fst snd;
        return _x.3
[Compiler.saveMono] size: 3
    def _private.Init.Data.Array.Basic.0.Array.forIn'Unsafe.loop._at_.minMax.spec_0 as sz i b : Prod UInt64 UInt64 :=
      let _x.1 := b # 0;
      let _x.2 := b # 1;
      let _x.3 := _private.Init.Data.Array.Basic.0.Array.forIn'Unsafe.loop._at_.minMax.spec_0._flat as sz i _x.1 _x.2;
      return _x.3
-/
#guard_msgs in
def minMax (xs : Array UInt64) : UInt64 × UInt64 := Id.run do
  let mut lo : UInt64 := 0xFFFFFFFFFFFFFFFF
  let mut hi : UInt64 := 0
  for x in xs do
    lo := min lo x
    hi := max hi x
  return (lo, hi)

/-!
The state, holding boxed scalars, returned on two paths out of the loop: each rebuilds it,
the loop does not.
-/
/--
trace: [Compiler.saveMono] size: 16
    def twoExits._flat i s_0 s_1 : Prod UInt64 UInt64 :=
      let zero := 0;
      let isZero := Nat.decEq i zero;
      cases isZero : Prod UInt64 UInt64
      | Bool.true =>
        let _x.1 := Prod.mk ◾ ◾ s_0 s_1;
        return _x.1
      | Bool.false =>
        let _x.2 := 100;
        let _x.3 := UInt64.decLt _x.2 s_0;
        cases _x.3 : Prod UInt64 UInt64
        | Bool.false =>
          let one := 1;
          let n.4 := Nat.sub i one;
          let _x.5 := UInt64.add s_0 s_1;
          let _x.6 := twoExits._flat n.4 s_1 _x.5;
          return _x.6
        | Bool.true =>
          let _x.7 := Prod.mk ◾ ◾ s_0 s_1;
          return _x.7
[Compiler.saveMono] size: 3
    def twoExits i s : Prod UInt64 UInt64 :=
      let _x.1 := s # 0;
      let _x.2 := s # 1;
      let _x.3 := twoExits._flat i _x.1 _x.2;
      return _x.3
-/
#guard_msgs in
def twoExits (i : Nat) (s : UInt64 × UInt64) : UInt64 × UInt64 :=
  match i with
  | 0 => s
  | i + 1 => if s.1 > 100 then s else twoExits i (s.2, s.1 + s.2)

/-!
A state without boxed scalars, returned whole: the loop allocates nothing per iteration when the
runtime reuses the pair in place, so flattening would only add a rebuild where it ends. Not
flattened.
-/
/--
trace: [Compiler.saveMono] size: 12
    def fibPair i s : Prod Nat Nat :=
      let zero := 0;
      let isZero := Nat.decEq i zero;
      cases isZero : Prod Nat Nat
      | Bool.true =>
        return s
      | Bool.false =>
        cases s : Prod Nat Nat
        | Prod.mk fst snd =>
          let one := 1;
          let n.1 := Nat.sub i one;
          let _x.2 := Nat.add fst snd;
          let _x.3 := Prod.mk ◾ ◾ snd _x.2;
          let _x.4 := fibPair n.1 _x.3;
          return _x.4
-/
#guard_msgs in
def fibPair (i : Nat) (s : Nat × Nat) : Nat × Nat :=
  match i with
  | 0 => s
  | i + 1 => fibPair i (s.2, s.1 + s.2)

/-!
Passing the state on to another function of the mutual block would rebuild it on every call,
so it is not flattened.
-/
/--
trace: [Compiler.saveMono] size: 17
    def oddSteps i s : Nat :=
      let zero := 0;
      let isZero := Nat.decEq i zero;
      cases isZero : Nat
      | Bool.true =>
        cases s : Nat
        | Prod.mk fst snd =>
          let _x.1 := Nat.mul fst snd;
          return _x.1
      | Bool.false =>
        cases s : Nat
        | Prod.mk fst snd =>
          let one := 1;
          let n.2 := Nat.sub i one;
          let _x.3 := 2;
          let _x.4 := Nat.add fst _x.3;
          let _x.5 := Nat.add snd one;
          let _x.6 := Prod.mk ◾ ◾ _x.4 _x.5;
          let _x.7 := evenSteps n.2 _x.6;
          return _x.7
[Compiler.saveMono] size: 22
    def evenSteps i s : Nat :=
      let zero := 0;
      let isZero := Nat.decEq i zero;
      cases isZero : Nat
      | Bool.true =>
        cases s : Nat
        | Prod.mk fst snd =>
          let _x.1 := Nat.add fst snd;
          return _x.1
      | Bool.false =>
        cases s : Nat
        | Prod.mk fst snd =>
          let one := 1;
          let n.2 := Nat.sub i one;
          let _x.3 := 3;
          let _x.4 := Nat.mod fst _x.3;
          let _x.5 := Nat.decEq _x.4 zero;
          cases _x.5 : Nat
          | Bool.false =>
            let _x.6 := Nat.add fst one;
            let _x.7 := Prod.mk ◾ ◾ _x.6 snd;
            let _x.8 := evenSteps n.2 _x.7;
            return _x.8
          | Bool.true =>
            let _x.9 := oddSteps n.2 s;
            return _x.9
-/
#guard_msgs in
mutual
def evenSteps (i : Nat) (s : Nat × Nat) : Nat :=
  match i with
  | 0 => s.1 + s.2
  | i + 1 => if s.1 % 3 == 0 then oddSteps i s else evenSteps i (s.1 + 1, s.2)
def oddSteps (i : Nat) (s : Nat × Nat) : Nat :=
  match i with
  | 0 => s.1 * s.2
  | i + 1 => evenSteps i (s.1 + 2, s.2 + 1)
end

/-!
With `compiler.flattenParams` switched off, the state stays a tuple.
-/
set_option compiler.flattenParams false in
/--
trace: [Compiler.saveMono] size: 17
    def twoExitsPlain i s : Prod UInt64 UInt64 :=
      let zero := 0;
      let isZero := Nat.decEq i zero;
      cases isZero : Prod UInt64 UInt64
      | Bool.true =>
        return s
      | Bool.false =>
        cases s : Prod UInt64 UInt64
        | Prod.mk fst snd =>
          let _x.1 := 100;
          let _x.2 := UInt64.decLt _x.1 fst;
          cases _x.2 : Prod UInt64 UInt64
          | Bool.false =>
            let one := 1;
            let n.3 := Nat.sub i one;
            let _x.4 := UInt64.add fst snd;
            let _x.5 := Prod.mk ◾ ◾ snd _x.4;
            let _x.6 := twoExitsPlain n.3 _x.5;
            return _x.6
          | Bool.true =>
            return s
-/
#guard_msgs in
def twoExitsPlain (i : Nat) (s : UInt64 × UInt64) : UInt64 × UInt64 :=
  match i with
  | 0 => s
  | i + 1 => if s.1 > 100 then s else twoExitsPlain i (s.2, s.1 + s.2)
