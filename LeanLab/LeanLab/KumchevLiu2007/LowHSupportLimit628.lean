/-
The support bound in the unwritten H range below display 53 of P0088.
AI wrote the Lean code. Goldbach is open.
-/
import LeanLab.KumchevLiu2007.Decomp556a

namespace LeanLab.KumchevLiu2007.BlockSplit628

open Filter Real Task556a

/-- P0088 page 16 display 53 and the unwritten low H range. At epsilon
five sixths choose H equal to X to one third. Even the smaller trivial
support scale H falls short of any prescribed logarithmic saving. -/
theorem low_H_support_scale_too_large (A C : ℝ) (hA : 0 < A) :
    ∀ᶠ X : ℝ in atTop,
      let ε : ℝ := 5 / 6
      let H := X ^ (1 / 3 : ℝ)
      X ^ (1 - ε) < H ∧ H ≤ X ∧ H ≤ windowY X ε ∧
        H < X ^ (7 / 18 + ε) ∧ C * H / Real.log X ^ A < H := by
  have hLog := ((tendsto_rpow_atTop hA).comp Real.tendsto_log_atTop).eventually_gt_atTop C
  filter_upwards [hLog, Filter.eventually_gt_atTop (1 : ℝ)] with X hLC hX
  dsimp only [Function.comp_apply] at hLC
  dsimp only
  have hY : windowY X (5 / 6 : ℝ) = X := by
    rw [windowY, show 7 / 12 + (5 / 6 : ℝ) / 2 = 1 by norm_num, Real.rpow_one]
  have hHX : X ^ (1 / 3 : ℝ) ≤ X := by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hX.le
      (show (1 / 3 : ℝ) ≤ 1 by norm_num)
  have hlo := Real.rpow_lt_rpow_of_exponent_lt hX (show 1 - (5 / 6 : ℝ) < 1 / 3 by norm_num)
  have hhi := Real.rpow_lt_rpow_of_exponent_lt hX (show (1 / 3 : ℝ) < 7 / 18 + 5 / 6 by norm_num)
  refine ⟨hlo, hHX, hY.symm ▸ hHX, hhi, ?_⟩
  rw [div_lt_iff₀ (Real.rpow_pos_of_pos (Real.log_pos hX) A), mul_comm (_ ^ (1 / 3 : ℝ))]
  exact mul_lt_mul_of_pos_right hLC (Real.rpow_pos_of_pos (by linarith) _)

end LeanLab.KumchevLiu2007.BlockSplit628
