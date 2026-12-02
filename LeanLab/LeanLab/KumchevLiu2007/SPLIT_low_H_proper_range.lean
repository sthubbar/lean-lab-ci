/- AI wrote the Lean code. Goldbach is open. -/
import LeanLab.KumchevLiu2007.LargeEpsilon628

namespace LeanLab.KumchevLiu2007.Task768

open Real Filter Task556a

/-- LEAF. Class EASY. P0088 page 16 display 53. For epsilon above eleven
thirty sixths and at most seven eighteenths, any fixed logarithmic discount of the original block
lies strictly inside the sealed low H range for all large X. The power
witness from task711 lies strictly below that length in the same range. -/
theorem low_H_proper_range {ε D : ℝ} (hlo : 11 / 36 < ε) (hhi : ε ≤ 7 / 18) (hD : 0 < D) :
    ∀ᶠ X : ℝ in atTop,
      let J := X ^ (7 / 18 + ε)
      let H := J * (Real.log X ^ D) ^ (-4 : ℤ)
      X ^ (1 - ε) < X ^ (25 / 36 : ℝ) ∧ X ^ (25 / 36 : ℝ) < H ∧
        H < J ∧ J ≤ windowY X ε ∧ windowY X ε ≤ X := by
  filter_upwards [Task711.low_H_enlargement_loss ε (4 * D) 1 hlo one_pos,
    eventually_gt_atTop (Real.exp 1 + 1)] with X hlarge hX
  have hX1 : 1 < X := by linarith [Real.exp_pos 1]
  have hL1 : 1 < Real.log X := Real.lt_log_iff_exp_lt (zero_lt_one.trans hX1) |>.mpr (by linarith)
  have hP : 1 < Real.log X ^ D := Real.one_lt_rpow hL1 hD
  have h4 : (Real.log X ^ D) ^ (4 : ℕ) = Real.log X ^ (4 * D) := by
    rw [mul_comm]; exact (Real.rpow_mul_natCast (zero_lt_one.trans hL1).le D 4).symm
  have ht : 1 < (Real.log X ^ D) ^ (4 : ℕ) := one_lt_pow₀ hP (by norm_num)
  dsimp only
  refine ⟨(Task711.low_H_power_witness X ε hX1 hlo).1, ?_, ?_, ?_, ?_⟩
  · rw [zpow_neg, zpow_ofNat, ← div_eq_mul_inv, lt_div_iff₀ (zero_lt_one.trans ht), h4]
    simpa only [one_mul] using hlarge
  · rw [zpow_neg, zpow_ofNat, ← div_eq_mul_inv]
    exact div_lt_self (Real.rpow_pos_of_pos (zero_lt_one.trans hX1) _) ht
  · unfold windowY
    exact Real.rpow_le_rpow_of_exponent_le hX1.le (by linarith)
  · unfold windowY
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hX1.le
      (show 7 / 12 + ε / 2 ≤ (1 : ℝ) by linarith)

end LeanLab.KumchevLiu2007.Task768

#print axioms LeanLab.KumchevLiu2007.Task768.low_H_proper_range
