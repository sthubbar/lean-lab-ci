import LeanLab.KumchevLiu2007.Decomp556a

/-!
P0088 pages 10 and 11. The Type II bound for the clipped window has an
upper cutoff on its dyadic first factor. AI wrote the Lean code.
Goldbach is open.
-/

namespace LeanLab.KumchevLiu2007.Task556a

/-- At the lower written value of H, the Type II cutoff used in the square
window is below the balanced factor for epsilon below seven ninetieths. -/
theorem type_two_balanced_cutoff_fails (X B ε : ℝ) (hX : Real.exp 1 ≤ X)
    (hB : 0 ≤ B) (hε : 0 < ε) (hε' : ε < 7 / 90) :
    X ^ (7 / 18 + ε) / Real.sqrt (windowY X ε) / Real.log X ^ B <
      windowY X ε ^ (1 / 4 : ℝ) := by
  have hx : 1 < X := (Real.one_lt_exp_iff.mpr (by norm_num : (0 : ℝ) < 1)).trans_le hX
  have hx0 : 0 < X := by linarith
  have hY : 0 < windowY X ε := Real.rpow_pos_of_pos hx0 _
  have hl : 1 ≤ Real.log X := (Real.le_log_iff_exp_le hx0).mpr hX
  have hH : X ^ (7 / 18 + ε) < windowY X ε ^ (3 / 4 : ℝ) := by
    rw [windowY, ← Real.rpow_mul hx0.le]
    exact Real.rpow_lt_rpow_of_exponent_lt hx (by linarith)
  calc
    _ ≤ X ^ (7 / 18 + ε) / Real.sqrt (windowY X ε) :=
      div_le_self (by positivity) (Real.one_le_rpow hl hB)
    _ < _ := by
      apply (div_lt_iff₀ (Real.sqrt_pos.mpr hY)).mpr
      rw [Real.sqrt_eq_rpow, ← Real.rpow_add hY,
        show (1 / 4 : ℝ) + 1 / 2 = 3 / 4 by norm_num]
      exact hH

end LeanLab.KumchevLiu2007.Task556a
