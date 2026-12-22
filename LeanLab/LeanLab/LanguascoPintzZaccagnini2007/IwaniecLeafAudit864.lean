import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Complex.ExponentialBounds

namespace LeanLab.LPZ2007

noncomputable section

/-- The radius defined on Iwaniec page 97 exceeds one half at level three and height zero.
The input lies in the range considered at the start of the proof of Lemma 8 on page 101. -/
theorem iwaniec_radius_three_half864 :
    1 / 2 < (Real.sqrt (Real.log 9) * Real.log (2 * Real.log 9) ^ (3 / 4 : ℝ))⁻¹ := by
  let l := Real.log 9
  let L := Real.log (2 * l)
  have hl₂ : 2 ≤ l := by
    dsimp [l]
    rw [Real.le_log_iff_exp_le (by norm_num), show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]
    nlinarith [Real.exp_one_lt_d9, Real.exp_pos 1]
  have hl_hi : l ≤ 11 / 5 := by
    have h3 : (3 : ℝ) ≤ Real.exp (11 / 10) := by
      have h := Real.sum_le_exp_of_nonneg (show (0 : ℝ) ≤ 11 / 10 by norm_num) 8
      norm_num [Finset.sum_range_succ, Nat.factorial] at h
      linarith
    dsimp [l]
    rw [show (9 : ℝ) = 3 * 3 by norm_num, Real.log_mul (by norm_num) (by norm_num)]
    have hlog := (Real.log_le_iff_le_exp (by norm_num : (0 : ℝ) < 3)).mpr h3
    linarith
  have hL₀ : 0 < L := Real.log_pos (by linarith)
  have hL_hi : L ≤ 297 / 200 := by
    have hE : (22 / 5 : ℝ) ≤ Real.exp (297 / 200) := by
      have h := Real.sum_le_exp_of_nonneg (show (0 : ℝ) ≤ 297 / 200 by norm_num) 8
      norm_num [Finset.sum_range_succ, Nat.factorial] at h
      linarith
    dsimp [L]
    exact (Real.log_le_iff_le_exp (by linarith : 0 < 2 * l)).mpr (by linarith)
  have hL4 : (L ^ (3 / 4 : ℝ)) ^ (4 : ℕ) = L ^ (3 : ℕ) := by
    rw [← Real.rpow_natCast (L ^ (3 / 4 : ℝ)) 4, ← Real.rpow_mul hL₀.le]
    norm_num [Real.rpow_ofNat]
  have hprod : (Real.sqrt l * L ^ (3 / 4 : ℝ)) ^ 4 = l ^ 2 * L ^ 3 := by
    rw [mul_pow, hL4, show Real.sqrt l ^ 4 = (Real.sqrt l ^ 2) ^ 2 by ring,
      Real.sq_sqrt (by linarith)]
  have hbound : l ^ 2 * L ^ 3 < 2 ^ 4 := by
    have hl := pow_le_pow_left₀ (by linarith : 0 ≤ l) hl_hi 2
    have hL := pow_le_pow_left₀ hL₀.le hL_hi 3
    refine (mul_le_mul hl hL (by positivity) (by norm_num)).trans_lt ?_
    norm_num
  have hpos : 0 < Real.sqrt l * L ^ (3 / 4 : ℝ) := by positivity
  have hlt : Real.sqrt l * L ^ (3 / 4 : ℝ) < 2 :=
    (pow_lt_pow_iff_left₀ hpos.le (by norm_num) (by decide : (4 : ℕ) ≠ 0)).mp
      (hprod.symm ▸ hbound)
  simpa only [one_div] using one_div_lt_one_div_of_lt hpos hlt

end

end LeanLab.LPZ2007

#print axioms LeanLab.LPZ2007.iwaniec_radius_three_half864
