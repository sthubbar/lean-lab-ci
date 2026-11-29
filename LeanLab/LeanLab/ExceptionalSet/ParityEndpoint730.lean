import LeanLab.ExceptionalSet.BrudernPerelli1998

/-!
P0082 page 370, the parity criterion after display 40.
AI wrote the Lean code. Binary Goldbach is open.
-/

namespace LeanLab.ExceptionalSet.U1539

open Real LeanLab.ExceptionalSet.BrudernPerelli1998

/-- P0082 page 370 after display 40. The printed weak endpoint includes an odd floor
at a value attained by the paper's function. -/
theorem printed_parity_endpoint_counterexample :
    ∃ γ : ℝ, 1 < γ ∧ γ < 3 / 2 ∧ F γ 9 = 11 ∧
      Int.fract (F γ 9 / 2) ≤ 1 / 2 ∧ ¬ Even ⌊F γ 9⌋ := by
  have h9 : 2 < Real.log 9 := by
    apply (Real.lt_log_iff_exp_lt (by norm_num : (0 : ℝ) < 9)).2
    rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]
    calc
      _ < (3 : ℝ) * 3 := mul_lt_mul Real.exp_one_lt_three Real.exp_one_lt_three.le
        (Real.exp_pos 1) (by norm_num)
      _ = 9 := by norm_num
  have h9pos : 0 < Real.log 9 := by linarith
  have h11 : Real.log 9 < Real.log 11 := Real.log_lt_log (by norm_num) (by norm_num)
  have h11pos : 0 < Real.log 11 := h9pos.trans h11
  have h11upper : Real.log 11 ≤ Real.log 9 + 2 / 9 := by
    have hb := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 11 / 9)
    rw [Real.log_div (by norm_num) (by norm_num)] at hb
    linarith
  have hsqrt : (4 / 3 : ℝ) ≤ Real.sqrt (Real.log 9) := by
    apply (Real.le_sqrt (by norm_num) h9pos.le).2
    linarith
  have hpow : Real.log 11 < Real.log 9 ^ (3 / 2 : ℝ) := by
    rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add h9pos,
      Real.rpow_one, ← Real.sqrt_eq_rpow]
    nlinarith [mul_le_mul_of_nonneg_left hsqrt h9pos.le]
  let γ := Real.log (Real.log 11) / Real.log (Real.log 9)
  have hden : 0 < Real.log (Real.log 9) := Real.log_pos (by linarith)
  have hγ : Real.log 9 ^ γ = Real.log 11 := by
    rw [Real.rpow_def_of_pos h9pos, show Real.log (Real.log 9) * γ = Real.log (Real.log 11) by
      dsimp [γ]; field_simp, Real.exp_log h11pos]
  have hlow : 1 < γ := by
    rw [← Real.rpow_lt_rpow_left_iff (show 1 < Real.log 9 by linarith), Real.rpow_one, hγ]
    exact h11
  have hhigh : γ < 3 / 2 := by
    rw [← Real.rpow_lt_rpow_left_iff (show 1 < Real.log 9 by linarith), hγ]
    exact hpow
  have hF : F γ 9 = 11 := by rw [F, hγ, Real.exp_log (by norm_num)]
  refine ⟨γ, hlow, hhigh, hF, ?_, ?_⟩
  · rw [hF]
    have hfract : Int.fract (11 / 2 : ℝ) = 1 / 2 := by
      exact Int.fract_eq_iff.mpr ⟨by norm_num, by norm_num, 5, by norm_num⟩
    rw [hfract]
  · rw [hF, show ⌊(11 : ℝ)⌋ = 11 by norm_num]
    norm_num [Even]

end LeanLab.ExceptionalSet.U1539

#print axioms LeanLab.ExceptionalSet.U1539.printed_parity_endpoint_counterexample
