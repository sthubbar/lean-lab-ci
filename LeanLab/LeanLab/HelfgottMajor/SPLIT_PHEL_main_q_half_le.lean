import Mathlib

/-! W11000 PHEL. The target `main_q_half_le` is FALSE as stated; negation, Mathlib only.
AI wrote this Lean code. -/

namespace LeanLab.HelfgottMajor.PHEL

theorem not_main_q_half_le :
    ¬ ∀ (q : ℕ) [NeZero q] (t : ℝ), 100 ≤ t →
      (t + 1) / (2 * Real.pi) * Real.log (q : ℝ) ≤ Real.exp (0.6 * t) / 4 := by
  intro H
  set E := Real.exp (0.6 * (100 : ℝ)) with hE
  have hEpos : 0 < E := Real.exp_pos _
  obtain ⟨q, hq⟩ := exists_nat_ge (Real.exp E)
  have hpos : (0 : ℝ) < q := lt_of_lt_of_le (Real.exp_pos _) hq
  haveI : NeZero q := ⟨by rintro rfl; simp at hpos⟩
  have h1 := H q 100 (le_refl _)
  have h2 : E ≤ Real.log q := (Real.le_log_iff_exp_le hpos).2 hq
  have hpi : Real.pi < 4 := Real.pi_lt_four
  have hpi0 : 0 < Real.pi := Real.pi_pos
  have hc : 1 ≤ ((100 : ℝ) + 1) / (2 * Real.pi) := by
    rw [le_div_iff₀ (by positivity)]; linarith
  have : E ≤ ((100 : ℝ) + 1) / (2 * Real.pi) * Real.log q := by nlinarith
  linarith

end LeanLab.HelfgottMajor.PHEL

#print axioms LeanLab.HelfgottMajor.PHEL.not_main_q_half_le
