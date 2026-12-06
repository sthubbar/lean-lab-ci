import LeanLab.HelfgottMajor.DecompF6528

namespace LeanLab.HelfgottMajor.SplitS3PsiMid.DecompF6574

open Real
open LeanLab.HelfgottMajor.SplitS3PsiMid

/-- LEAF: Rosser and Schoenfeld 1962, Theorem 18, right inequality `θ(x) < x` for `10^6 < x ≤ 2·10^6`.
Verified by the Rosser-Walker tabulation extended to `10^7`. -/
theorem theta_lt_of_le_two_million (x : ℝ) (hx : (10 : ℝ) ^ 6 < x) (hx' : x ≤ 2 * (10 : ℝ) ^ 6) :
    Chebyshev.theta x < x := by sorry

/-- LEAF: Rosser and Schoenfeld 1962, Theorem 18, right inequality `θ(x) < x` for `2·10^6 < x ≤ 4·10^6`.
Verified by the Rosser-Walker tabulation extended to `10^7`. -/
theorem theta_lt_of_le_four_million (x : ℝ) (hx : 2 * (10 : ℝ) ^ 6 < x) (hx' : x ≤ 4 * (10 : ℝ) ^ 6) :
    Chebyshev.theta x < x := by sorry

/-- LEAF: Rosser and Schoenfeld 1962, Theorem 18, right inequality `θ(x) < x` for `4·10^6 < x ≤ 7·10^6`.
Verified by the Rosser-Walker tabulation extended to `10^7`. -/
theorem theta_lt_of_le_seven_million (x : ℝ) (hx : 4 * (10 : ℝ) ^ 6 < x) (hx' : x ≤ 7 * (10 : ℝ) ^ 6) :
    Chebyshev.theta x < x := by sorry

/-- LEAF: Rosser and Schoenfeld 1962, Theorem 18, right inequality `θ(x) < x` for `7·10^6 < x ≤ 10^7`.
Verified by the Rosser-Walker tabulation extended to `10^7`. -/
theorem theta_lt_of_le_ten_million_final (x : ℝ) (hx : 7 * (10 : ℝ) ^ 6 < x) (hx' : x ≤ 10 ^ 7) :
    Chebyshev.theta x < x := by sorry

/-- Assembly theorem: Rosser and Schoenfeld 1962, Theorem 18, right inequality:
`θ(x) < x` for `10^6 < x ≤ 10^7`. Copied character for character from `DecompF6528.lean`. -/
theorem theta_lt_of_le_ten_million_F6574 (x : ℝ) (hx : (10 : ℝ) ^ 6 < x) (hx' : x ≤ 10 ^ 7) :
    Chebyshev.theta x < x := by
  by_cases h₁ : x ≤ 2 * (10 : ℝ) ^ 6
  · -- Case: 10^6 < x ≤ 2·10^6
    exact theta_lt_of_le_two_million x hx h₁
  · -- Case: x > 2·10^6
    by_cases h₂ : x ≤ 4 * (10 : ℝ) ^ 6
    · -- Subcase: 2·10^6 < x ≤ 4·10^6
      exact theta_lt_of_le_four_million x (by linarith) h₂
    · -- Subcase: x > 4·10^6
      by_cases h₃ : x ≤ 7 * (10 : ℝ) ^ 6
      · -- Subcase: 4·10^6 < x ≤ 7·10^6
        exact theta_lt_of_le_seven_million x (by linarith) h₃
      · -- Subcase: 7·10^6 < x ≤ 10^7
        have h₄ : x ≤ 10 ^ 7 := hx'
        have h₅ : 7 * (10 : ℝ) ^ 6 < x := by linarith
        exact theta_lt_of_le_ten_million_final x h₅ h₄

end LeanLab.HelfgottMajor.SplitS3PsiMid.DecompF6574