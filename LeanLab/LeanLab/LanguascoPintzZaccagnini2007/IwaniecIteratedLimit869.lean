import LeanLab.LanguascoPintzZaccagnini2007.SPLIT_iwaniec_blocks_lemma7_1129

/-!
Iwaniec 1974 pages 99 and 101, Lemmas 4 and 7.
The exponential scale for an iteration order of at least half z is
smaller than the exponent required by Lemma 7 for large z.
AI wrote the Lean code. Goldbach is open.
-/

namespace LeanLab.LPZ2007

/-- For sufficiently large z, a saving exponent bounded by two to the
power minus z over two cannot reach Iwaniec's explicit exponent. -/
theorem iwaniec_iterated_exponent_too_small869 {z : ℝ} (hz : 10 ^ (15 : ℕ) ≤ z) :
    (2 : ℝ) ^ (-z / 2) < iwEpsK1129 (600 * z) := by
  have hzpos : 0 < z := (by norm_num : (0 : ℝ) < 10 ^ (15 : ℕ)).trans_le hz
  let k := 600 * z
  have hk : 0 < k := by dsimp [k]; positivity
  have hk₁ : 1 < 6 * k := by dsimp [k]; linarith
  have hlogK : 0 < Real.log (6 * k) := Real.log_pos hk₁
  have hlogK' : Real.log (6 * k) ≤ 6 * k := by
    linarith [Real.log_le_sub_one_of_pos (show 0 < 6 * k by positivity)]
  have hden : (3 * k) ^ 2 * Real.log (6 * k) ≤ 54 * k ^ 3 := by
    calc
      _ ≤ (3 * k) ^ 2 * (6 * k) := mul_le_mul_of_nonneg_left hlogK' (sq_nonneg _)
      _ = _ := by ring
  have hquartic : 54 * k ^ 3 < (z / 4) ^ 4 / 24 := by
    have hlarge : (54 * 600 ^ (3 : ℕ) * 4 ^ (4 : ℕ) * 24 : ℝ) < z :=
      (by norm_num : (54 * 600 ^ (3 : ℕ) * 4 ^ (4 : ℕ) * 24 : ℝ) < 10 ^ (15 : ℕ)).trans_le hz
    have hp := mul_lt_mul_of_pos_right hlarge (pow_pos hzpos 3)
    dsimp [k]
    nlinarith only [hp]
  have hExp : (z / 4) ^ 4 / 24 ≤ Real.exp (z / 4) := by
    simpa only [show Nat.factorial 4 = 24 by decide, Nat.cast_ofNat] using
      Real.pow_div_factorial_le_exp (z / 4) (by positivity) 4
  have hArg : z / 4 ≤ Real.log 2 * (z / 2) := by
    have hlog : (1 / 2 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
    linarith only [mul_le_mul_of_nonneg_right hlog (show 0 ≤ z / 2 by positivity)]
  have hstrict : (3 * k) ^ 2 * Real.log (6 * k) < Real.exp (Real.log 2 * (z / 2)) :=
    (hden.trans_lt hquartic).trans_le (hExp.trans (Real.exp_le_exp.mpr hArg))
  rw [Real.rpow_def_of_pos (by norm_num), show Real.log 2 * (-z / 2) =
    -(Real.log 2 * (z / 2)) by ring, Real.exp_neg, iwEpsK1129, ← mul_inv]
  exact (inv_lt_inv₀ (Real.exp_pos _) (mul_pos (sq_pos_of_pos (by positivity : 0 < 3 * k)) hlogK)).2 hstrict

end LeanLab.LPZ2007

#print axioms LeanLab.LPZ2007.iwaniec_iterated_exponent_too_small869
