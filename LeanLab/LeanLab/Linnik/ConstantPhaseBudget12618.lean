import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith

namespace LeanLab.Linnik.ConstantPhaseBudget12618

/-- Task12618 eighth cut. For N at least one and nonnegative theta, the two
larger upper bounds add no restriction to the smallest shift filter. -/
theorem eighth_cut_iff_t12618 (N : ℕ) (hN : 1 ≤ N) (θ : ℝ) (hθ : 0 ≤ θ) (n : ℤ) :
    (n ≠ 0 ∧ |(n : ℝ)| ≤ (N : ℝ) ^ (θ / 8) ∧
      |(n : ℝ)| ≤ (N : ℝ) ^ (θ / 2) ∧ |(n : ℝ)| ≤ (N : ℝ) ^ θ) ↔
      (n ≠ 0 ∧ |(n : ℝ)| ≤ (N : ℝ) ^ (θ / 8)) := by
  have hN' : (1 : ℝ) ≤ N := by exact_mod_cast hN
  constructor
  · intro h
    exact ⟨h.1, h.2.1⟩
  · rintro ⟨hn, h8⟩
    exact ⟨hn, h8,
      h8.trans (Real.rpow_le_rpow_of_exponent_le hN' (by linarith)),
      h8.trans (Real.rpow_le_rpow_of_exponent_le hN' (by linarith))⟩

/-- Gallagher 1975 p.127 Theorem 3 and p.138 display 5 retain a fixed
exponential error. A positive multiple of this error cannot fit every positive
task budget. This does not refute the correlation estimate itself. -/
theorem fixed_exponential_not_budget_t12618 (c C θ M : ℝ) (hC : 0 < C) (hM : 0 < M) :
    ¬ ∀ δ : ℝ, 0 < δ → M * (C * Real.exp (-c / θ)) ≤ M * (δ / 24) := by
  intro h
  have he : 0 < C * Real.exp (-c / θ) := mul_pos hC (Real.exp_pos _)
  have hb := h (12 * (C * Real.exp (-c / θ))) (mul_pos (by norm_num) he)
  have hhalf : 12 * (C * Real.exp (-c / θ)) / 24 =
      (C * Real.exp (-c / θ)) / 2 := by ring
  rw [hhalf] at hb
  have hprod : 0 < M * (C * Real.exp (-c / θ)) := mul_pos hM he
  nlinarith

end LeanLab.Linnik.ConstantPhaseBudget12618

#print axioms LeanLab.Linnik.ConstantPhaseBudget12618.eighth_cut_iff_t12618
#print axioms LeanLab.Linnik.ConstantPhaseBudget12618.fixed_exponential_not_budget_t12618
