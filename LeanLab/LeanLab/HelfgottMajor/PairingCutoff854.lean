import LeanLab.HelfgottMajor.ZeroCount1623

/-!
The error in the one sided zero count can exceed the main term
increment across a cutoff window. Helfgott Part IV, page 431,
proof of Lemma 16.9 and display 16.21.
AI wrote this Lean code. Binary Goldbach is open.
-/

namespace LeanLab.HelfgottMajor
open Real

/-- Subtracting the two endpoint error bounds gives a negative lower
bound for the count across this ten unit window. -/
theorem book_ten_unit_window_lower_bound_negative :
    ZeroCount1623.bookMain 5 110 - ZeroCount1623.bookMain 5 100 -
      (ZeroCount1623.bookError 5 110 + ZeroCount1623.bookError 5 100) < 0 := by
  simp only [ZeroCount1623.bookMain, ZeroCount1623.bookError, Nat.cast_ofNat,
    show (5 : ℝ) * 110 = 550 by norm_num, show (5 : ℝ) * 100 = 500 by norm_num]
  have hrewrite : 550 / (2 * π * exp 1) =
      (500 / (2 * π * exp 1)) * (11 / 10) := by ring
  rw [hrewrite, log_mul (by positivity) (by norm_num)]
  have hmain : 110 / (2 * π) *
      (log (500 / (2 * π * exp 1)) + log (11 / 10)) -
      100 / (2 * π) * log (500 / (2 * π * exp 1)) =
        (10 * log (500 / (2 * π * exp 1)) + 110 * log (11 / 10)) / (2 * π) := by ring
  rw [hmain]
  have hd : (15 : ℝ) ≤ 2 * π * exp 1 := by
    have h₁ : 6 ≤ 2 * π := by linarith [pi_gt_three]
    have h₂ : (5 / 2 : ℝ) ≤ exp 1 := by linarith [exp_one_gt_d9]
    nlinarith only [mul_le_mul h₁ h₂ (by norm_num : (0 : ℝ) ≤ 5 / 2)
      (by positivity : 0 ≤ 2 * π)]
  have h500 : 500 / (2 * π * exp 1) ≤ (100 / 3 : ℝ) := by
    rw [div_le_iff₀ (by positivity)]
    linarith only [hd]
  have he4 : (100 / 3 : ℝ) < exp 4 := by
    rw [show (4 : ℝ) = (4 : ℕ) * 1 by norm_num, exp_nat_mul]
    exact (show (100 / 3 : ℝ) < 2.7 ^ 4 by norm_num).trans_le
      (pow_le_pow_left₀ (by norm_num) (by linarith [exp_one_gt_d9]) 4)
  have ha : log (500 / (2 * π * exp 1)) < 4 :=
    (log_lt_iff_lt_exp (by positivity)).mpr (h500.trans_lt he4)
  have hb := log_le_sub_one_of_pos (show (0 : ℝ) < 11 / 10 by norm_num)
  have hc : (10 * log (500 / (2 * π * exp 1)) + 110 * log (11 / 10)) / (2 * π) < 8.5 := by
    rw [div_lt_iff₀ (by positivity)]
    linarith [pi_gt_three]
  have he6 : exp 6 < (500 : ℝ) := by
    rw [show (6 : ℝ) = (6 : ℕ) * 1 by norm_num, exp_nat_mul]
    exact (pow_le_pow_left₀ (exp_nonneg _) (show exp 1 ≤ 2.8 by linarith [exp_one_lt_d9]) 6).trans_lt
      (by norm_num)
  have hlog : 6 < log 500 := (lt_log_iff_exp_lt (by norm_num)).mpr he6
  have hlog' : 6 < log 550 := hlog.trans_le (log_le_log (by norm_num) (by norm_num))
  linarith

end LeanLab.HelfgottMajor
