import LeanLab.HelfgottMajor.BookZeroHonest1123

/-!
The explicit constants in Ismail, Explicit bounds for S of T at finite heights, page 2,
Theorem 1.1 and Table 1. https://doi.org/10.5281/zenodo.23301655
AI wrote the Lean code. Binary Goldbach is open.
-/

namespace LeanLab.HelfgottMajor.BookZeroWindow757

/-- The row 2 argument bound is below 6.3 throughout the log height window. -/
theorem ismail_row_two_le_window {x : ℝ} (hx : 1 ≤ x) (h31 : x ≤ 31) :
    0.134791 * x + 0.159606 * Real.log x + 1.505817 ≤ 6.242959 := by
  have hlog : Real.log x ≤ 3.5 :=
    (Real.log_le_log (lt_of_lt_of_le zero_lt_one hx) h31).trans BookZeroHonest1123.log_31_le
  linarith

/-- Rows 2 and 9 of Ismail Table 1 together imply the second Hasanalizade, Shen and Wong bound. -/
theorem ismail_rows_le_hsw {x : ℝ} (hx : 1 ≤ x) :
    min (0.134791 * x + 0.159606 * Real.log x + 1.505817)
        (0.105234 * x + 0.214408 * Real.log x + 3.175432) ≤
      0.1095 * x + 0.2042 * Real.log x + 3.0305 := by
  rcases le_or_gt x 60 with hlow | hhigh
  · apply (min_le_left _ _).trans
    linarith [Real.log_nonneg hx]
  · apply (min_le_right _ _).trans
    have hx0 := lt_of_lt_of_le zero_lt_one hx
    have h12 : Real.log 12 ≤ 3.5 :=
      (Real.log_le_log (by norm_num) (by norm_num : (12 : ℝ) ≤ 31)).trans
        BookZeroHonest1123.log_31_le
    have htan := Real.log_le_sub_one_of_pos (div_pos hx0 (by norm_num : (0 : ℝ) < 12))
    rw [Real.log_div hx0.ne' (by norm_num)] at htan
    have hlog : Real.log x ≤ x / 6 := by linarith
    linarith

end LeanLab.HelfgottMajor.BookZeroWindow757
