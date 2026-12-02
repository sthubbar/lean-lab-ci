import Mathlib

/-!
Comparisons of the explicit argument bounds used with Helfgott Part I display 3.63.
AI wrote this Lean code. Binary Goldbach is open.
-/

namespace LeanLab.HelfgottMajor.BookArgument756

/-- Bellotti and Wong display 1.2 exceeds the Trudgian Theorem 1 envelope at height 14. -/
theorem low_bound_exceeds_trudgian_at_fourteen :
    (0.17 : ℝ) * Real.log 14 + 1.998 < 2.5167 := by
  have he : (5 / 2 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  have hcube : (5 / 2 : ℝ) ^ 3 ≤ Real.exp 1 ^ (3 : ℕ) :=
    pow_le_pow_left₀ (by norm_num) he _
  have h14 : (14 : ℝ) ≤ Real.exp 3 := by
    have h : Real.exp 1 ^ (3 : ℕ) = Real.exp 3 := by rw [← Real.exp_nat_mul]; norm_num
    rw [← h]
    exact (by norm_num : (14 : ℝ) ≤ (5 / 2) ^ 3).trans hcube
  have hlog : Real.log 14 ≤ 3 := (Real.log_le_iff_le_exp (by norm_num)).mpr h14
  linarith

/-- At log height 1000 the Bellotti and Wong Table 2 row 3 envelope exceeds
the second envelope of Hasanalizade, Shen and Wong Corollary 1.4. -/
theorem bw_row_three_exceeds_hsw_at_log_thousand :
    (0.1095 : ℝ) * 1000 + 0.2042 * Real.log 1000 + 3.0305 <
      0.112 * 1000 + 0.12567 * Real.log 1000 + 2.89916 := by
  have he : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  have hpow : (2 : ℝ) ^ 10 ≤ Real.exp 1 ^ (10 : ℕ) :=
    pow_le_pow_left₀ (by norm_num) he _
  have hwide : (1000 : ℝ) ≤ Real.exp 10 := by
    have h : Real.exp 1 ^ (10 : ℕ) = Real.exp 10 := by rw [← Real.exp_nat_mul]; norm_num
    rw [← h]
    exact (by norm_num : (1000 : ℝ) ≤ 2 ^ 10).trans hpow
  have hlog : Real.log 1000 ≤ 10 := (Real.log_le_iff_le_exp (by norm_num)).mpr hwide
  linarith

/-- A single Jensen radius ratio of seven sixths leaves a large logarithmic
coefficient even if the zero count is divided by two as in Trudgian page 1054. -/
theorem coarse_jensen_coefficient :
    (3 : ℝ) ≤ 1 / (2 * Real.log (7 / 6)) := by
  have hlog0 : 0 < Real.log (7 / 6) := Real.log_pos (by norm_num)
  have hlog1 : Real.log (7 / 6) ≤ 1 / 6 := by
    have h := Real.log_le_sub_one_of_pos (x := 7 / 6) (by norm_num)
    linarith
  rw [le_div_iff₀ (by positivity)]
  linarith

/-- The high Bellotti and Wong envelope is above the low constant as soon as log height is at least one. -/
theorem low_constant_lt_row_three {x : ℝ} (hx : 1 ≤ x) :
    2.5167 < 0.112 * x + 0.12567 * Real.log x + 2.89916 := by
  linarith [Real.log_nonneg hx]

/-- At log height forty, the remaining four rows of Bellotti and Wong Table 2
each give an envelope strictly greater than the first branch of row three. -/
theorem other_bw_rows_exceed_row_three_at_log_forty :
    let b := (0.112 : ℝ) * 40 + 0.12567 * Real.log 40 + 2.89916
    b < 0.10076 * 40 + min (0.24460 * Real.log 40 + 7.20844) (1.68845 * Real.log 40 + 1.50956) ∧
    b < 0.11000 * 40 + min (0.17447 * Real.log 40 + 2.83567) (1.54543 * Real.log 40 + 1.27892) ∧
    b < 0.12355 * 40 + min (0.06782 * Real.log 40 + 5.38296) (0.97933 * Real.log 40 + 1.18354) ∧
    b < 0.16732 * 40 + min (0.17266 * Real.log 40 + 1.08834) (1.61679 * Real.log 40 + 0.52771) := by
  have he : Real.exp 1 ≤ (3 : ℝ) := by linarith [Real.exp_one_lt_d9]
  have hpow := pow_le_pow_left₀ (Real.exp_pos 1).le he 3
  rw [← Real.exp_nat_mul] at hpow
  norm_num at hpow
  have hlower : 3 ≤ Real.log 40 := (Real.le_log_iff_exp_le (by norm_num)).2 (by linarith)
  have hupper := Real.log_le_sub_one_of_pos (x := 40) (by norm_num)
  dsimp only
  simp only [add_min, lt_min_iff]
  refine ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩,
    ⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩

private theorem log_tangent {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    Real.log x ≤ x / y - 1 + Real.log y := by
  have h := Real.log_le_sub_one_of_pos (div_pos hx hy)
  rw [Real.log_div hx.ne' hy.ne'] at h
  linarith

private theorem log_five_le_two : Real.log 5 ≤ 2 := by
  apply (Real.log_le_iff_le_exp (by norm_num)).2
  have he : (5 / 2 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  have hsq := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 5 / 2) he 2
  rw [← Real.exp_nat_mul] at hsq
  norm_num at hsq
  linarith

/-- Ismail Theorem 1.1 row 2 gives a lower envelope than Trudgian 2012 Theorem 1. -/
theorem ismail_row_two_le_trudgian {x : ℝ} (hx : 0 < x) :
    0.134791 * x + 0.159606 * Real.log x + 1.505817 ≤ 0.17 * x + 1.998 := by
  have h := log_tangent hx (by norm_num : 0 < (5 : ℝ))
  linarith [log_five_le_two]

/-- Ismail Theorem 1.1 row 7 gives a lower envelope than Bellotti and Wong Table 2 row 3. -/
theorem ismail_row_seven_le_bw {x : ℝ} (hx : 0 < x) :
    0.111259 * x + 0.154570 * Real.log x + 2.730936 ≤ 0.112 * x + 0.12567 * Real.log x + 2.89916 := by
  have he : (27 / 10 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  have hpow := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 27 / 10) he 4
  rw [← Real.exp_nat_mul] at hpow
  norm_num at hpow
  have hlog : Real.log 40 ≤ 4 := (Real.log_le_iff_le_exp (by norm_num)).2 (by linarith)
  have h := log_tangent hx (by norm_num : 0 < (40 : ℝ))
  linarith

/-- Ismail Theorem 1.1 row 8 gives a lower envelope than the second term of
Hasanalizade, Shen and Wong Corollary 1.4. -/
theorem ismail_row_eight_le_hsw {x : ℝ} (hx : 0 < x) :
    0.108109 * x + 0.207558 * Real.log x + 2.795522 ≤ 0.1095 * x + 0.2042 * Real.log x + 3.0305 := by
  have hlog : Real.log 3 ≤ 2 :=
    (Real.log_le_log (by norm_num) (by norm_num : (3 : ℝ) ≤ 5)).trans log_five_le_two
  have h := log_tangent hx (by norm_num : 0 < (3 : ℝ))
  linarith

end LeanLab.HelfgottMajor.BookArgument756
