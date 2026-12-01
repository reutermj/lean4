@[unboxed_struct] structure HasObject where
  a : UInt64
  n : Nat

@[unboxed_struct] inductive TwoCtors where
  | a (x : UInt64)
  | b (y : UInt64)

@[unboxed_struct] structure NoFields where
