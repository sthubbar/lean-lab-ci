import LeanLab.HelfgottMajor.SPLIT_leaf_theta_eq_of_forall_prime_le_F6575

/-! Negation of the real statement `leaf_le_of_forall_prime_le_F6575`. AI wrote this Lean code. -/
open LeanLab.HelfgottMajor.SplitS3PsiMid.DecompF6575

theorem neg_leaf_le_of_forall_prime_le_F6575 :
    ¬ ∀ n p : ℕ, (∀ q : ℕ, Nat.Prime q → q ≤ n → q ≤ p) → p ≤ n := by
  intro H
  have h := H 2 3 (by
    intro q hq hq2
    omega)
  omega

/-- Same, phrased against the leaf itself: the leaf as stated is the universal claim. -/
example : ¬ (∀ n p : ℕ, (∀ q : ℕ, Nat.Prime q → q ≤ n → q ≤ p) → p ≤ n) :=
  neg_leaf_le_of_forall_prime_le_F6575

#check @leaf_le_of_forall_prime_le_F6575
#print axioms neg_leaf_le_of_forall_prime_le_F6575
