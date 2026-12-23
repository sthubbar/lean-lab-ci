import Mathlib
#check Nat.sqrt
#check Nat.sqrt_le
#check Nat.le_sqrt
#check Nat.sqrt_lt
example (L p : ℕ) (hpL : p * p < L) : p ≤ Nat.sqrt L :=
  (Nat.le_sqrt).2 (Nat.le_of_lt hpL)
