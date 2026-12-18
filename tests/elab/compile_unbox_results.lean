/-!
Functions returning values of types whose constructors have at most one field each return them in
registers: their result type is a `res`, and so are the constructor applications they return. These
pin which functions do.
-/

/-!
An `IO` action: both the result and the error are returned in registers.
-/
set_option trace.Compiler.unboxResults true in
/--
trace: [Compiler.unboxResults] size: 1
    def bump._closed_0 : obj :=
      let _x.1 := "too big";
      return _x.1
[Compiler.unboxResults] size: 2
    def bump._closed_1 : tobj :=
      let _x.1 := bump._closed_0;
      let _x.2 := ctor_18[IO.Error.userError] _x.1;
      return _x.2
[Compiler.unboxResults] size: 12
    def bump r k a.1 : res 3 :=
      let _x.2 := 50;
      let _x.3 := Nat.decLt _x.2 k;
      cases _x.3 : obj
      | Bool.false =>
        let _x.4 := ST.Prim.Ref.take ◾ ◾ r ◾;
        let _x.5 := Nat.add _x.4 k;
        let _x.6 := ST.Prim.Ref.put ◾ ◾ r _x.5 ◾;
        let _x.7 := ST.Prim.Ref.get ◾ ◾ r ◾;
        let _x.8 := ctor_0[EST.Out.ok] _x.7;
        return _x.8
      | Bool.true =>
        let _x.9 := bump._closed_1;
        let _x.10 := ctor_1[EST.Out.error] _x.9;
        return _x.10
-/
#guard_msgs in
@[noinline] def bump (r : IO.Ref Nat) (k : Nat) : IO Nat := do
  if k > 50 then throw (IO.userError "too big")
  r.modify (· + k)
  r.get

/-!
An `Option` reaching the `return` through a join point.
-/
set_option trace.Compiler.unboxResults true in
/--
trace: [Compiler.unboxResults] size: 18
    def pick b x : res 2 :=
      jp _jp.1 val.2 : tobj :=
        let _x.3 := 1;
        let _x.4 := Nat.add val.2 _x.3;
        let _x.5 := ctor_1[Option.some] _x.4;
        return _x.5;
      cases b : tobj
      | Bool.false =>
        goto _jp.1 x
      | Bool.true =>
        let _x.6 := 2;
        let _x.7 := Nat.mod x _x.6;
        let _x.8 := 0;
        let _x.9 := Nat.decEq _x.7 _x.8;
        cases _x.9 : tobj
        | Bool.false =>
          let _x.10 := ctor_0[Option.none];
          return _x.10
        | Bool.true =>
          let _x.11 := 1;
          let _x.12 := Nat.shiftRight x _x.11;
          goto _jp.1 _x.12
-/
#guard_msgs in
@[noinline] def pick (b : Bool) (x : Nat) : Option Nat :=
  let o := if b then (if x % 2 == 0 then some (x / 2) else none) else some x
  match o with
  | some v => some (v + 1)
  | none => none

/-!
Only passes on its argument's field: unboxing it would make callers needing an object allocate
one, so the result stays an object.
-/
set_option trace.Compiler.unboxResults true in
/--
trace: [Compiler.unboxResults] size: 4
    def first? p : tobj :=
      cases p : tobj
      | Prod.mk =>
        let fst := oproj[0] p;
        let snd := oproj[1] p;
        return fst
-/
#guard_msgs in
@[noinline] def first? (p : Option Nat × Nat) : Option Nat := p.1

/-!
The optimization switched off: the result stays an object, while the call's result is a `res`.
-/
set_option compiler.unboxResults false in
set_option trace.Compiler.unboxResults true in
/--
trace: [Compiler.unboxResults] size: 9
    def bumpTwice r a.1 : obj :=
      let _x.2 := 1;
      let _x.3 := bump r _x.2 ◾;
      cases _x.3 : obj
      | EST.Out.ok =>
        let a.4 := oproj[0] _x.3;
        let _x.5 := 2;
        let _x.6 := bump r _x.5 ◾;
        return _x.6
      | EST.Out.error =>
        let a.7 := oproj[0] _x.3;
        return _x.3
-/
#guard_msgs in
@[noinline] def bumpTwice (r : IO.Ref Nat) : IO Nat := do
  let _ ← bump r 1
  bump r 2

/-!
A join point parameter receiving an argument that boxing unboxes from an object must own it.
-/
@[noinline] def tick (r : IO.Ref Nat) : IO Unit := r.modify (· + 1)

/-!
Borrow inference decides this, so the test shows the final code.
-/
set_option trace.Compiler.saveImpure true in
/--
trace: [Compiler.saveImpure] size: 33
    def sizes @&ref b c o @&n a.1 : res 3 :=
      jp _jp.2 _y.3 : res 3 :=
        let _x.4 := tick ref ◾;
        dec _x.4;
        cases _y.3 : res 3
        | Option.none =>
          let _x.5 := 7;
          let _x.6 := Nat.mul n _x.5;
          let _x.7 := 3;
          let _x.8 := Nat.add _x.6 _x.7;
          dec _x.6;
          let _x.9 := ctor_0[EST.Out.ok] _x.8;
          return _x.9
        | Option.some =>
          let val.10 := oproj[0] _y.3;
          inc val.10;
          dec[ref][1 objs] _y.3;
          let _x.11 := Array.size ◾ val.10;
          dec val.10;
          let _x.12 := Nat.add _x.11 n;
          let _x.13 := ctor_0[EST.Out.ok] _x.12;
          return _x.13;
      cases b : res 3
      | Bool.false =>
        cases c : res 3
        | Bool.false =>
          dec o;
          let _x.14 := ctor_0[Option.none];
          goto _jp.2 _x.14
        | Bool.true =>
          let _x.15 := unbox o;
          dec o;
          goto _jp.2 _x.15
      | Bool.true =>
        let _x.16 := unbox o;
        dec o;
        goto _jp.2 _x.16
[Compiler.saveImpure] size: 7
    def sizes._boxed ref b c o n a.1 : tobj :=
      let b.boxed := unbox b;
      let c.boxed := unbox c;
      let res := sizes ref b.boxed c.boxed o n a.1;
      dec n;
      dec ref;
      let r := box res;
      dec res;
      return r
-/
#guard_msgs in
@[noinline] def sizes (ref : IO.Ref Nat) (b c : Bool) (o : Option (Array Nat)) (n : Nat) :
    IO Nat := do
  let r := if b then o else if c then o else none
  tick ref
  match r with
  | some a => return a.size + n
  | none => return n * 7 + 3

/-!
Types with computed fields are left alone: their values are built by the constructors of
`Token._impl`, which also hold the computed fields.
-/
inductive Token where
  | num (n : Nat)
  | ident (s : String)
with
  @[computed_field] width : Token → Nat
    | .num _ => 1
    | .ident s => s.length

set_option trace.Compiler.unboxResults true in
/--
trace: [Compiler.unboxResults] size: 10
    def lexToken s : obj :=
      let _x.1 := 0;
      let _x.2 := String.utf8ByteSize s;
      let _x.3 := ctor_0[String.Slice.mk] s _x.1 _x.2;
      let _x.4 := String.Slice.isNat _x.3;
      cases _x.4 : obj
      | Bool.false =>
        let _x.5 := Token.ident._override s;
        return _x.5
      | Bool.true =>
        let _x.6 := String.Slice.toNatImpl! _x.3;
        let _x.7 := Token.num._override _x.6;
        return _x.7
-/
#guard_msgs in
@[noinline] def lexToken (s : String) : Token :=
  if s.isNat then .num s.toNat! else .ident s

/-!
This holds even where the computed field is erased, so that the constructors of `Proved._impl` have
the same layout as those of `Proved`.
-/
inductive Proved where
  | num (n : Nat)
  | ident (s : String)
with
  @[computed_field] valid : Proved → Prop
    | _ => True

set_option trace.Compiler.unboxResults true in
/--
trace: [Compiler.unboxResults] size: 7
    def mkProved n s : obj :=
      let _x.1 := 0;
      let _x.2 := Nat.decEq n _x.1;
      cases _x.2 : obj
      | Bool.false =>
        let _x.3 := ctor_0[Proved.num._impl] n;
        return _x.3
      | Bool.true =>
        let _x.4 := ctor_1[Proved.ident._impl] s;
        return _x.4
-/
#guard_msgs in
@[noinline] def mkProved (n : Nat) (s : String) : Proved :=
  if n == 0 then .ident s else .num n
