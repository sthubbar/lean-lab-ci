/- AI wrote the Lean code. Goldbach is open. -/
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic

namespace LeanLab.KumchevLiu2007.Task768

open Filter Real

/-- LEAF. Class EASY. P0088 page 7 hypothesis A2.3. At H equal to N and
Y equal to the square of twice N, the dyadic prime mass lower bound
exceeds the mass allowed by a bulk estimate with two logarithms saved,
including the single endpoint lost by restricting to the bulk. -/
theorem low_H_mass_exceeds_bulk_threshold (C : ℝ) (hC : 0 ≤ C) :
    ∀ᶠ n : ℝ in atTop,
      1 + C * n / Real.log ((2 * n) ^ 2) ^ 2 < n / (2 * Real.log n) := by
  have hs := (isLittleO_log_id_atTop).bound (show (0 : ℝ) < 1 / 8 by norm_num)
  filter_upwards [eventually_gt_atTop (2 : ℝ), hs, Real.tendsto_log_atTop.eventually_gt_atTop (8 * C)]
    with n hn hs hCsmall
  have hn0 : 0 < n := by linarith
  have hl : 0 < Real.log n := Real.log_pos (by linarith)
  change ‖Real.log n‖ ≤ 1 / 8 * ‖n‖ at hs
  rw [Real.norm_of_nonneg hl.le, Real.norm_of_nonneg hn0.le] at hs
  have hL := Real.log_le_log hn0 (show n ≤ (2 * n) ^ 2 by nlinarith)
  have hdiv := div_le_div_of_nonneg_left (mul_nonneg hC hn0.le) (sq_pos_of_pos hl)
    (sq_le_sq₀ hl.le (hl.le.trans hL) |>.mpr hL)
  refine lt_of_le_of_lt (add_le_add_right hdiv 1) ?_
  rw [lt_div_iff₀ (by positivity)]
  field_simp [hl.ne']
  nlinarith [mul_le_mul_of_nonneg_right hs hl.le, mul_lt_mul_of_pos_right hCsmall hn0]

end LeanLab.KumchevLiu2007.Task768
#print axioms LeanLab.KumchevLiu2007.Task768.low_H_mass_exceeds_bulk_threshold
