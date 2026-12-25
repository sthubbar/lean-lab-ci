import Mathlib

/-! W11000 PHEL. The target `leaf_le_of_forall_prime_le_F6575` is FALSE as stated; this file
proves its negation, Mathlib only. AI wrote this Lean code. -/

namespace LeanLab.HelfgottMajor.PHEL

theorem not_leaf_le_of_forall_prime_le_F6575 :
    ¬ ∀ (n p : ℕ), (∀ q : ℕ, Nat.Prime q → q ≤ n → q ≤ p) → p ≤ n := by
  intro H
  have := H 2 3 (fun q hq hq2 => by omega)
  omega

end LeanLab.HelfgottMajor.PHEL

#print axioms LeanLab.HelfgottMajor.PHEL.not_leaf_le_of_forall_prime_le_F6575
