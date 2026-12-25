import Mathlib

/-! W11000 PHEL. The target `conductor_log_le_exp_sixty_div_four` is FALSE as stated; negation,
Mathlib only. AI wrote this Lean code. -/

namespace LeanLab.HelfgottMajor.PHEL
open Real

theorem not_conductor_log_le_exp_sixty_div_four :
    ¬ ∀ (q : ℕ), q ≠ 0 → 0.15 * log q + 3.389 ≤ exp (0.6 * (100 : ℝ)) / 4 := by
  intro H
  set E := exp (0.6 * (100 : ℝ)) with hE
  have hEpos : 0 < E := Real.exp_pos _
  obtain ⟨q, hq⟩ := exists_nat_ge (Real.exp (2 * E))
  have hpos : (0 : ℝ) < q := lt_of_lt_of_le (Real.exp_pos _) hq
  have hq0 : q ≠ 0 := by rintro rfl; simp at hpos
  have h1 := H q hq0
  have h2 : 2 * E ≤ Real.log q := (Real.le_log_iff_exp_le hpos).2 hq
  linarith

end LeanLab.HelfgottMajor.PHEL

#print axioms LeanLab.HelfgottMajor.PHEL.not_conductor_log_le_exp_sixty_div_four
