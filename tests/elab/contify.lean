/-!
Contification: a local function whose calls all pass their result straight to the same join point
becomes a join point itself. `do` notation produces such functions for the code after an `if` in a
loop body; without contification each iteration allocates the `ForInStep` they return.
-/

set_option trace.Compiler.saveMono true

/--
trace: [Compiler.saveMono] size: 21
    def _private.Init.While.0.repeatM.erased._at_.collatzSteps.spec_0._redArg._flat a_0 a_1 : Prod UInt64 UInt64 :=
      let _x.1 := 1;
      jp _jp.2 x : Prod UInt64 UInt64 :=
        let _x.3 := UInt64.add a_1 _x.1;
        let _x.4 := _private.Init.While.0.repeatM.erased._at_.collatzSteps.spec_0._redArg._flat x _x.3;
        return _x.4;
      let _x.5 := UInt64.decEq a_0 _x.1;
      cases _x.5 : Prod UInt64 UInt64
      | Bool.false =>
        let steps := 0;
        let _x.6 := 2;
        let _x.7 := UInt64.mod a_0 _x.6;
        let _x.8 := UInt64.decEq _x.7 steps;
        cases _x.8 : Prod UInt64 UInt64
        | Bool.false =>
          let _x.9 := 3;
          let _x.10 := UInt64.mul _x.9 a_0;
          let _x.11 := UInt64.add _x.10 _x.1;
          goto _jp.2 _x.11
        | Bool.true =>
          let _x.12 := UInt64.shiftRight a_0 _x.1;
          goto _jp.2 _x.12
      | Bool.true =>
        let _x.13 := Prod.mk ◾ ◾ a_0 a_1;
        return _x.13
[Compiler.saveMono] size: 4
    def collatzSteps n : UInt64 :=
      let steps := 0;
      let _x.1 := _private.Init.While.0.repeatM.erased._at_.collatzSteps.spec_0._redArg._flat n steps;
      cases _x.1 : lcAny
      | Prod.mk fst snd =>
        return snd
[Compiler.saveMono] size: 3
    def _private.Init.While.0.repeatM.erased._at_.collatzSteps.spec_0._redArg a : Prod UInt64 UInt64 :=
      let _flat := a # 0;
      let _flat := a # 1;
      let _x.1 := _private.Init.While.0.repeatM.erased._at_.collatzSteps.spec_0._redArg._flat _flat _flat;
      return _x.1
[Compiler.saveMono] size: 3
    def _private.Init.While.0.repeatM.erased._at_.collatzSteps.spec_0 inst.1 a : Prod UInt64 UInt64 :=
      let _flat := a # 0;
      let _flat := a # 1;
      let _x.2 := _private.Init.While.0.repeatM.erased._at_.collatzSteps.spec_0._redArg._flat _flat _flat;
      return _x.2
-/
#guard_msgs in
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

/-! With `compiler.contify` off, the code after the `if` stays a separate function. -/

set_option compiler.contify false in
/--
trace: [Compiler.saveMono] size: 3
    def _private.Init.While.0.repeatM.erased._at_.collatzStepsNoContify.spec_0._redArg._lam_0 snd _x.1 __r.2 x : ForInStep
      (Prod UInt64 UInt64) :=
      let _x.3 := UInt64.add snd _x.1;
      let _x.4 := Prod.mk ◾ ◾ x _x.3;
      let _x.5 := ForInStep.yield ◾ _x.4;
      return _x.5
[Compiler.saveMono] size: 29
    def _private.Init.While.0.repeatM.erased._at_.collatzStepsNoContify.spec_0._redArg a : Prod UInt64 UInt64 :=
      jp _jp.1 _y.2 : Prod UInt64 UInt64 :=
        cases _y.2 : Prod UInt64 UInt64
        | ForInStep.done a.3 =>
          return a.3
        | ForInStep.yield a.4 =>
          let _x.5 := _private.Init.While.0.repeatM.erased._at_.collatzStepsNoContify.spec_0._redArg a.4;
          return _x.5;
      cases a : Prod UInt64 UInt64
      | Prod.mk fst snd =>
        let _x.6 := 1;
        let _x.7 := UInt64.decEq fst _x.6;
        cases _x.7 : Prod UInt64 UInt64
        | Bool.false =>
          let steps := 0;
          let _x.8 := 2;
          let _x.9 := UInt64.mod fst _x.8;
          let _x.10 := UInt64.decEq _x.9 steps;
          cases _x.10 : Prod UInt64 UInt64
          | Bool.false =>
            let _x.11 := 3;
            let _x.12 := UInt64.mul _x.11 fst;
            let _x.13 := UInt64.add _x.12 _x.6;
            let _x.14 := PUnit.unit;
            let _x.15 := _private.Init.While.0.repeatM.erased._at_.collatzStepsNoContify.spec_0._redArg._lam_0 snd _x.6 _x.14 _x.13;
            goto _jp.1 _x.15
          | Bool.true =>
            let _x.16 := UInt64.shiftRight fst _x.6;
            let _x.17 := PUnit.unit;
            let _x.18 := _private.Init.While.0.repeatM.erased._at_.collatzStepsNoContify.spec_0._redArg._lam_0 snd _x.6 _x.17 _x.16;
            goto _jp.1 _x.18
        | Bool.true =>
          let _x.19 := Prod.mk ◾ ◾ fst snd;
          return _x.19
[Compiler.saveMono] size: 5
    def collatzStepsNoContify n : UInt64 :=
      let steps := 0;
      let _x.1 := Prod.mk ◾ ◾ n steps;
      let _x.2 := _private.Init.While.0.repeatM.erased._at_.collatzStepsNoContify.spec_0._redArg _x.1;
      cases _x.2 : lcAny
      | Prod.mk fst snd =>
        return snd
[Compiler.saveMono] size: 1
    def _private.Init.While.0.repeatM.erased._at_.collatzStepsNoContify.spec_0 inst.1 a : Prod UInt64 UInt64 :=
      let _x.2 := _private.Init.While.0.repeatM.erased._at_.collatzStepsNoContify.spec_0._redArg a;
      return _x.2
-/
#guard_msgs in
def collatzStepsNoContify (n : UInt64) : UInt64 := Id.run do
  let mut x := n
  let mut steps : UInt64 := 0
  while x != 1 do
    if x % 2 == 0 then
      x := x / 2
    else
      x := 3 * x + 1
    steps := steps + 1
  return steps
