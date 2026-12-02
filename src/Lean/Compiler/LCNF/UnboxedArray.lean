/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

prelude
public import Lean.Attributes

public section

namespace Lean.Compiler.LCNF

/--
Marks a structure of an array of scalars and a proof of its size,
```
@[unboxed_array] structure U32x256 where
  data : Array UInt32
  size_eq : data.size = 256
```
to be passed and stored by value, as a C array of its elements, instead of as a heap-allocated
array of boxed elements. Its meaning is the array: the compiler reads and writes the elements in
place, and converts to and from an `Array` where the field itself is used.
-/
@[builtin_doc]
builtin_initialize unboxedArrayAttr : TagAttribute ←
  -- Applied before elaboration: the representation of an inductive type is computed when it is
  -- declared. Its shape is checked then.
  registerTagAttribute `unboxed_array
    "pass and store a structure of a fixed-size array of scalars by value, as a C array"
    (fun _ => pure ()) (applicationTime := .beforeElaboration)

/--
The C library functions a call can compile to (`c_call`): each a pure function of its arguments
that reads at most the bytes its length bounds, so that a Lean definition can state exactly what
it computes. `strnlen s n`: the bytes of `s` before its first zero, at most `n`. `memcmp a b n` and
`strncmp a b n`, of two arrays of the same type: the sign of their first difference, as -1, 0
or 1, with `n` at most the arrays' size.
-/
def cCallFunctions : List Name := [`strnlen, `memcmp, `strncmp]

/--
`@[c_call f]` on a function of `[unboxed_array]`s of bytes and a `USize` bound compiles its calls to
the C library function `f` (`cCallFunctions`), passing the array's bytes by address, as C passes
an array. The definition is its meaning: the function is compiled from it as usual, for the
interpreter and for other callers, and `f` must compute the same, which is trusted as `@[extern]`
is.
-/
@[builtin_doc]
builtin_initialize cCallAttr : ParametricAttribute Name ←
  registerParametricAttribute {
    name := `c_call
    descr := "compile calls to a C library function that computes the same as the definition"
    getParam := fun _ stx => do
      let f := (← Attribute.Builtin.getIdent stx).getId.eraseMacroScopes
      unless cCallFunctions.contains f do
        throwError "`c_call` supports {cCallFunctions}, not `{f}`"
      return f
  }

/-- Whether `f` reads or writes an element of an `[unboxed_array]` (`Lean.Compiler.uarrGet*` and
`uarrSet*`). -/
def isUnboxedArrayAccess (f : Name) : Bool :=
  match f with
  | .str `Lean.Compiler s => s.startsWith "uarrGet" || s.startsWith "uarrSet"
  | _ => false

/--
The array, index and, for a write, value arguments of an element access `f` applied to `args`:
after the type arguments, `s i` for a read and `s n i v` for a write. Accesses to `[unboxed_struct]`
elements (`uarrGetS`, `uarrSetS`) take the element type as a second type argument and the element's
size last.
-/
def unboxedArrayAccessArgs? (f : Name) (args : Array α) : Option (α × α × Option α) :=
  match f with
  | .str `Lean.Compiler s =>
    if s == "uarrGetS" then
      match args with | #[_, _, a, i, _] => some (a, i, none) | _ => none
    else if s == "uarrSetS" then
      match args with | #[_, _, a, _, i, v, _] => some (a, i, some v) | _ => none
    else if s.startsWith "uarrGet" then
      match args with | #[_, a, i] => some (a, i, none) | _ => none
    else if s.startsWith "uarrSet" then
      match args with | #[_, a, _, i, v] => some (a, i, some v) | _ => none
    else none
  | _ => none

end Lean.Compiler.LCNF
