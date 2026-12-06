import LeanLab.HelfgottMajor.SPLIT_S3_psi_le_mid_range

namespace LeanLab.HelfgottMajor.SplitS3PsiMid.DecompF6528

open Real
open LeanLab.HelfgottMajor.SplitS3PsiMid

/-- LEAF: Rosser and Schoenfeld 1962, Theorem 18, right inequality `θ(x) < x` for `0 < x ≤ 1000`.
Verified by direct computation using Lehmer's table of primes (the computation extended to `10^6` in Rosser [12]). -/
theorem theta_lt_of_le_thousand (x : ℝ) (hx : 0 < x) (hx' : x ≤ 1000) :
    Chebyshev.theta x < x := by sorry

/-- LEAF: Rosser and Schoenfeld 1962, Theorem 18, right inequality `θ(x) < x` for `1000 < x ≤ 10^4`.
Verified by the first major computation cited in Section 1 of the paper. -/
theorem theta_lt_of_le_ten_thousand (x : ℝ) (hx : 1000 < x) (hx' : x ≤ 10 ^ 4) :
    Chebyshev.theta x < x := by sorry

/-- LEAF: Rosser and Schoenfeld 1962, Theorem 18, right inequality `θ(x) < x` for `10^4 < x ≤ 10^6`.
Verified by the first major computation cited in Section 1 of the paper (Rosser and Walker tabulation). -/
theorem theta_lt_of_le_million (x : ℝ) (hx : (10 : ℝ) ^ 4 < x) (hx' : x ≤ 10 ^ 6) :
    Chebyshev.theta x < x := by sorry

/-- LEAF: Rosser and Schoenfeld 1962, Theorem 18, right inequality `θ(x) < x` for `10^6 < x ≤ 10^7`.
Verified by the second major computation cited in Section 1 of the paper. -/
theorem theta_lt_of_le_ten_million (x : ℝ) (hx : (10 : ℝ) ^ 6 < x) (hx' : x ≤ 10 ^ 7) :
    Chebyshev.theta x < x := by sorry

/-- LEAF: Rosser and Schoenfeld 1962, Theorem 18, right inequality `θ(x) < x` for `10^7 < x ≤ 10^8`.
Verified by the third major computation cited in Section 1 of the paper (Appel and Rosser tabulation). -/
theorem theta_lt_of_le_hundred_million (x : ℝ) (hx : (10 : ℝ) ^ 7 < x) (hx' : x ≤ 10 ^ 8) :
    Chebyshev.theta x < x := by sorry

/-- Assembly theorem: Rosser and Schoenfeld 1962, Theorem 18, right inequality:
`θ(x) < x` for `0 < x ≤ 10^8`. Copied character for character from `SPLIT_S3_psi_le_mid_range.lean`. -/
theorem rs1962_theorem18_theta_lt_F6528 (x : ℝ) (hx : 0 < x) (hx' : x ≤ 10 ^ 8) :
    Chebyshev.theta x < x := by
  by_cases h₁ : x ≤ 1000
  · -- Case: 0 < x ≤ 1000
    exact theta_lt_of_le_thousand x hx h₁
  · -- Case: x > 1000
    by_cases h₂ : x ≤ 10 ^ 4
    · -- Subcase: 1000 < x ≤ 10^4
      exact theta_lt_of_le_ten_thousand x (by linarith) h₂
    · -- Subcase: x > 10^4
      by_cases h₃ : x ≤ 10 ^ 6
      · -- Subcase: 10^4 < x ≤ 10^6
        exact theta_lt_of_le_million x (by linarith) h₃
      · -- Subcase: x > 10^6
        by_cases h₄ : x ≤ 10 ^ 7
        · -- Subcase: 10^6 < x ≤ 10^7
          exact theta_lt_of_le_ten_million x (by linarith) h₄
        · -- Subcase: 10^7 < x ≤ 10^8
          have h₅ : x ≤ 10 ^ 8 := hx'
          have h₆ : (10 : ℝ) ^ 7 < x := by linarith
          exact theta_lt_of_le_hundred_million x h₆ h₅

end LeanLab.HelfgottMajor.SplitS3PsiMid.DecompF6528