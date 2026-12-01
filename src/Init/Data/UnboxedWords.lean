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
Values of up to eight machine words that the code generator passes by value, as C structs, instead
of as heap objects. A function returning a structure of scalars, such as a loop returning its state,
returns them instead (see `Lean.Compiler.LCNF.FlattenResult`). The compiler recognizes these by name:
`Init` is compiled by a compiler that may predate them.
-/

/-- 1 machine word, returned by value. -/
structure UnboxedWords1 where
  w0 : UInt64

/-- 2 machine words, returned by value. -/
structure UnboxedWords2 where
  w0 : UInt64
  w1 : UInt64

/-- 3 machine words, returned by value. -/
structure UnboxedWords3 where
  w0 : UInt64
  w1 : UInt64
  w2 : UInt64

/-- 4 machine words, returned by value. -/
structure UnboxedWords4 where
  w0 : UInt64
  w1 : UInt64
  w2 : UInt64
  w3 : UInt64

/-- 5 machine words, returned by value. -/
structure UnboxedWords5 where
  w0 : UInt64
  w1 : UInt64
  w2 : UInt64
  w3 : UInt64
  w4 : UInt64

/-- 6 machine words, returned by value. -/
structure UnboxedWords6 where
  w0 : UInt64
  w1 : UInt64
  w2 : UInt64
  w3 : UInt64
  w4 : UInt64
  w5 : UInt64

/-- 7 machine words, returned by value. -/
structure UnboxedWords7 where
  w0 : UInt64
  w1 : UInt64
  w2 : UInt64
  w3 : UInt64
  w4 : UInt64
  w5 : UInt64
  w6 : UInt64

/-- 8 machine words, returned by value. -/
structure UnboxedWords8 where
  w0 : UInt64
  w1 : UInt64
  w2 : UInt64
  w3 : UInt64
  w4 : UInt64
  w5 : UInt64
  w6 : UInt64
  w7 : UInt64

end Lean.Compiler
