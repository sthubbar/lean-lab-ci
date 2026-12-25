import Mathlib

/-! W11000 PHEL. The target `log_q_le_point_one_t_sq` is FALSE as stated; negation, Mathlib only.
AI wrote this Lean code. -/

namespace LeanLab.HelfgottMajor.PHEL

theorem not_log_q_le_point_one_t_sq :
    ¬ ∀ (q : ℕ) [NeZero q] (t : ℝ), 100 ≤ t → Real.log (q : ℝ) ≤ 0.1 * t ^ 2 := by
  intro H
  obtain ⟨q, hq⟩ := exists_nat_ge (Real.exp 1001)
  have hpos : (0 : ℝ) < q := lt_of_lt_of_le (Real.exp_pos _) hq
  haveI : NeZero q := ⟨by rintro rfl; simp at hpos⟩
  have h1 := H q 100 (le_refl _)
  have h2 : (1001 : ℝ) ≤ Real.log q := (Real.le_log_iff_exp_le hpos).2 hq
  norm_num at h1
  linarith

end LeanLab.HelfgottMajor.PHEL

#print axioms LeanLab.HelfgottMajor.PHEL.not_log_q_le_point_one_t_sq
