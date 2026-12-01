/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

prelude
public import Init.Prelude

public section

namespace Lean.Compiler

/-!
Tuples of scalars and unboxed values that the code generator passes by value, as C structs laid out
from their fields' types, instead of as heap objects. A function returning a structure of such
values, such as a loop returning its state, returns them in one of these (see
`Lean.Compiler.LCNF.FlattenResult`). The compiler recognizes them by name: `Init` is compiled by a
compiler that may predate them.
-/

/-- 2 values returned together by value. -/
structure UnboxedTuple2 (α β : Type) where
  v0 : α
  v1 : β

/-- 3 values returned together by value. -/
structure UnboxedTuple3 (α β γ : Type) where
  v0 : α
  v1 : β
  v2 : γ

/-- 4 values returned together by value. -/
structure UnboxedTuple4 (α β γ δ : Type) where
  v0 : α
  v1 : β
  v2 : γ
  v3 : δ

/-- 5 values returned together by value. -/
structure UnboxedTuple5 (α β γ δ ε : Type) where
  v0 : α
  v1 : β
  v2 : γ
  v3 : δ
  v4 : ε

/-- 6 values returned together by value. -/
structure UnboxedTuple6 (α β γ δ ε ζ : Type) where
  v0 : α
  v1 : β
  v2 : γ
  v3 : δ
  v4 : ε
  v5 : ζ

/-- 7 values returned together by value. -/
structure UnboxedTuple7 (α β γ δ ε ζ η : Type) where
  v0 : α
  v1 : β
  v2 : γ
  v3 : δ
  v4 : ε
  v5 : ζ
  v6 : η

/-- 8 values returned together by value. -/
structure UnboxedTuple8 (α β γ δ ε ζ η θ : Type) where
  v0 : α
  v1 : β
  v2 : γ
  v3 : δ
  v4 : ε
  v5 : ζ
  v6 : η
  v7 : θ

end Lean.Compiler
