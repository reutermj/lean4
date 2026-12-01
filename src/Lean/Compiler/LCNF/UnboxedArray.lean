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

/-- Whether `f` reads or writes an element of an `[unboxed_array]` (`Lean.Compiler.uarrGet*` and
`uarrSet*`). -/
def isUnboxedArrayAccess (f : Name) : Bool :=
  match f with
  | .str `Lean.Compiler s => s.startsWith "uarrGet" || s.startsWith "uarrSet"
  | _ => false

end Lean.Compiler.LCNF
