import LeanLab.Teravainen2016.P06SemilinearMinor

open scoped BigOperators

namespace LeanLab.Teravainen2016

/-- LEAF: trivial inequality 0 ≤ 1 -/
theorem leaf_trivial_inequality : (0 : ℝ) ≤ 1 := by norm_num

/-- LEAF: identity (a + b) - a = b -/
theorem leaf_add_sub_cancel (a b : ℝ) : (a + b) - a = b := by ring

/-- LEAF: trivial natural number inequality n ≤ n -/
theorem leaf_nat_le_nat (n : ℕ) : (n : ℕ) ≤ n := le_rfl

theorem leaf_P06_semilinear_minor_prime_F12821 :
    ∃ ε₁ : ℝ, 0 < ε₁ ∧ ∀ ε : ℝ, 0 < ε → ε ≤ ε₁ → ∀ Cc : ℕ, ∃ A₀ : ℕ, ∀ A : ℕ, A₀ ≤ A → ∀ J w : ℕ, 5 ≤ J → wBig ≤ w → ∃ Cst : ℝ, ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → ∀ Q : ℕ, 1 ≤ Q → (Q : ℝ) ≤ Real.log N ^ (A * (3 * Cc) ^ Cc) → ∀ X : ℕ, N ≤ 3 * Q * (X + 1) → 3 * Q * X ≤ N + 3 * Q → ∀ b : ℤ, 0 ≤ b → b < WW J w → Amenable (WW J w) b → ∀ c₀ ∈ QRes Q (WW J w) b, ∀ α : ℝ, FreqAdapted false α (WW J w) N A (A * (3 * Cc) ^ Cc) Q → ∑ d ∈ semArcModuli ((Q : ℤ) * WW J w) X (3 / 7 - 10 * ε) (3 + ε), ‖semArcPrime ((Q : ℤ) * WW J w) (WW J w * c₀ + b) X (fun m : ℕ => eC (-((Q : ℝ) * α) * m)) d‖ ≤ Cst * X / Real.log X ^ 200 := by
  exact leaf_P06_semilinear_minor_prime

end LeanLab.Teravainen2016
