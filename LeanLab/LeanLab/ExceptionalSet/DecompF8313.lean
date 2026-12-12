/-
Split of the empty product relative window estimate.

The argument first bounds the exceptional mean term with a factor one minus the zero.
It then packages that estimate for every small positive theta.
The existing relative window reduction turns the packaged estimate into the desired
positive thresholds, constants, and signed major arc bound.

AI wrote the Lean code. Binary Goldbach is open.
-/
import LeanLab.ExceptionalSet.SPLIT_Decomp559b_leaf_near_zero_selected
import LeanLab.ExceptionalSet.RelativeMean779

namespace LeanLab.ExceptionalSet.UpJ200.Decomp559b

open Real Filter
open LeanLab.ExceptionalSet.U1539 (R1 nu calE)
open LeanLab.ExceptionalSet.BrudernPerelli1998 (F)
open LeanLab.ExceptionalSet.UpJ200.DecompJ200 (window)
open LeanLab.ExceptionalSet.UpJ200.Decomp527a (divisorError)
open LeanLab.ExceptionalSet.UpJ200.Lemma3MVSplit (mvWtilde)

/-- LEAF. Step one: bound the exceptional mean term. For every positive strip width there
are positive constants B and c6. For every positive theta below six hundredths, beyond a
scale threshold the exceptional mean term is at most B times the square root of X, the
factor one minus beta, the exponential of minus c6 divided by theta, and the logarithm of
the power X to the theta. One uniform mean estimate. -/
theorem leaf_F8313_mean_estimate : ∀ a : ℝ, 0 < a → ∃ B c₆ : ℝ, 0 < B ∧ 0 < c₆ ∧
    ∀ θ : ℝ, 0 < θ → θ < 6 / 100 → ∃ P₀ : ℝ, ∀ X : ℝ, 0 < X → P₀ ≤ X ^ θ →
    ∀ r : ℕ, 1 ≤ r → r ≠ 1 → (r : ℝ) ≤ X ^ θ → SelectedRealZero a (X ^ θ) r →
    ∀ (_ : NeZero r) (χ : DirichletCharacter ℂ r) (β : ℝ),
      χ.IsPrimitive → χ ^ 2 = 1 → χ ≠ 1 → 1 - a / Real.log (X ^ θ) ≤ β → β < 1 →
      χ.LFunction β = 0 →
        |mvWtilde β (X ^ θ) X χ| ≤
          B * Real.sqrt X * (1 - β) * Real.exp (-(c₆ / θ)) * Real.log (X ^ θ) := by
  sorry

/-- LEAF. Step two: package the mean estimate at one fixed positive theta cap. The
constants from the mean estimate are unchanged. The cap six hundredths replaces the
open upper endpoint of the theta range. One threshold packaging step. -/
theorem leaf_F8313_small_mean : ∀ a : ℝ, 0 < a → ∃ B c₆ θ₀ : ℝ, 0 < B ∧ 0 < c₆ ∧ 0 < θ₀ ∧
    θ₀ ≤ 6 / 100 ∧
    ∀ θ : ℝ, 0 < θ → θ < θ₀ → ∃ P₀ : ℝ, ∀ X : ℝ, 0 < X → P₀ ≤ X ^ θ →
    ∀ r : ℕ, 1 ≤ r → r ≠ 1 → (r : ℝ) ≤ X ^ θ → SelectedRealZero a (X ^ θ) r →
    ∀ (_ : NeZero r) (χ : DirichletCharacter ℂ r) (β : ℝ),
      χ.IsPrimitive → χ ^ 2 = 1 → χ ≠ 1 → 1 - a / Real.log (X ^ θ) ≤ β → β < 1 →
      χ.LFunction β = 0 →
        |mvWtilde β (X ^ θ) X χ| ≤
          B * Real.sqrt X * (1 - β) * Real.exp (-(c₆ / θ)) * Real.log (X ^ θ) := by
  intro a ha
  obtain ⟨B, c₆, hB, hc₆, hW⟩ := leaf_F8313_mean_estimate a ha
  exact ⟨B, c₆, 6 / 100, hB, hc₆, by norm_num, le_rfl, hW⟩

/-- Assembly. The exact target statement, obtained from the packaged mean estimate
through the checked relative window reduction. -/
theorem leaf_empty_product_relative_window_F8313 (γ : ℝ) (h1 : 1 < γ) (h2 : γ < 3 / 2)
    (a : ℝ) (ha : 0 < a) :
    ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ δ : ℝ, 0 < δ → δ < δ₀ → ∃ κ₀ : ℝ, 0 < κ₀ ∧ ∀ κ : ℝ, 0 < κ → κ ≤ κ₀ → ∃ b A K : ℝ, 0 < b ∧ 0 < A ∧ 0 < K ∧ ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → let X := F γ N let P := X ^ (6 * δ) let E := calE γ κ N ∀ r : ℕ, 1 ≤ r → (r : ℝ) ≤ P → SelectedRealZero a P r → ∀ j : ℤ, (j = 0 ∨ j = 1) → ∀ n ∈ window γ N, let m := nu γ n + j Even m → (m : ℝ) ≤ X → 1 < Int.gcd m r → (¬ ∃ p : ℕ, p.Prime ∧ p ∣ r ∧ 3 < p ∧ ¬ (p : ℤ) ∣ m) → (r : ℝ) ≤ E ^ (1 / 7 : ℝ) → ∀ (_ : NeZero r) (χ : DirichletCharacter ℂ r) (β : ℝ), χ.IsPrimitive → χ ^ 2 = 1 → χ ≠ 1 → 0 < β → 1 - a / Real.log P ≤ β → β < 1 → χ.LFunction β = 0 → b * X * (1 - β) ≤ (R1 P X m).re + A * X * divisorError r P m + K * X * E ^ (-(1 / 9 : ℝ)) := by
  apply relative_window_of_small_mv71
  exact leaf_F8313_small_mean

end LeanLab.ExceptionalSet.UpJ200.Decomp559b
