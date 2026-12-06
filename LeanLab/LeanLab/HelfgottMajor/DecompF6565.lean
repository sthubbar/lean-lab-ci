import LeanLab.HelfgottMajor.DecompF6528

/-!
# Split of `theta_lt_of_le_hundred_million`

The source verifies the right side of Theorem 18 on this range by a tabulation of prime
functions through `10^8`.  This file divides that verification into eight consecutive range
checks.  The assembly is only interval arithmetic.

AI wrote this Lean code.  Binary Goldbach is OPEN.
-/

namespace LeanLab.HelfgottMajor.SplitS3PsiMid.DecompF6565

open Real
open LeanLab.HelfgottMajor.SplitS3PsiMid

/-- LEAF: First tabulation block, the theta upper bound from above `10^7` through `2 * 10^7`. -/
theorem theta_lt_of_le_twenty_million_F6565 (x : ℝ) (hx : (10 : ℝ) ^ 7 < x)
    (hx' : x ≤ 2 * 10 ^ 7) : Chebyshev.theta x < x := by
  sorry

/-- LEAF: Second tabulation block, the theta upper bound from above `2 * 10^7` through `3 * 10^7`. -/
theorem theta_lt_of_le_thirty_million_F6565 (x : ℝ) (hx : 2 * (10 : ℝ) ^ 7 < x)
    (hx' : x ≤ 3 * 10 ^ 7) : Chebyshev.theta x < x := by
  sorry

/-- LEAF: Third tabulation block, the theta upper bound from above `3 * 10^7` through `4 * 10^7`. -/
theorem theta_lt_of_le_forty_million_F6565 (x : ℝ) (hx : 3 * (10 : ℝ) ^ 7 < x)
    (hx' : x ≤ 4 * 10 ^ 7) : Chebyshev.theta x < x := by
  sorry

/-- LEAF: Fourth tabulation block, the theta upper bound from above `4 * 10^7` through `5 * 10^7`. -/
theorem theta_lt_of_le_fifty_million_F6565 (x : ℝ) (hx : 4 * (10 : ℝ) ^ 7 < x)
    (hx' : x ≤ 5 * 10 ^ 7) : Chebyshev.theta x < x := by
  sorry

/-- LEAF: Fifth tabulation block, the theta upper bound from above `5 * 10^7` through `6 * 10^7`. -/
theorem theta_lt_of_le_sixty_million_F6565 (x : ℝ) (hx : 5 * (10 : ℝ) ^ 7 < x)
    (hx' : x ≤ 6 * 10 ^ 7) : Chebyshev.theta x < x := by
  sorry

/-- LEAF: Sixth tabulation block, the theta upper bound from above `6 * 10^7` through `7 * 10^7`. -/
theorem theta_lt_of_le_seventy_million_F6565 (x : ℝ) (hx : 6 * (10 : ℝ) ^ 7 < x)
    (hx' : x ≤ 7 * 10 ^ 7) : Chebyshev.theta x < x := by
  sorry

/-- LEAF: Seventh tabulation block, the theta upper bound from above `7 * 10^7` through `8 * 10^7`. -/
theorem theta_lt_of_le_eighty_million_F6565 (x : ℝ) (hx : 7 * (10 : ℝ) ^ 7 < x)
    (hx' : x ≤ 8 * 10 ^ 7) : Chebyshev.theta x < x := by
  sorry

/-- LEAF: Final tabulation block, the theta upper bound from above `8 * 10^7` through `10^8`. -/
theorem theta_lt_of_le_hundred_million_block_F6565 (x : ℝ) (hx : 8 * (10 : ℝ) ^ 7 < x)
    (hx' : x ≤ 10 ^ 8) : Chebyshev.theta x < x := by
  sorry

/-- Assembly of the eight consecutive tabulation blocks. -/
theorem theta_lt_of_le_hundred_million_F6565 (x : ℝ) (hx : (10 : ℝ) ^ 7 < x) (hx' : x ≤ 10 ^ 8) : Chebyshev.theta x < x := by
  by_cases h₂ : x ≤ 2 * 10 ^ 7
  · exact theta_lt_of_le_twenty_million_F6565 x hx h₂
  · by_cases h₃ : x ≤ 3 * 10 ^ 7
    · exact theta_lt_of_le_thirty_million_F6565 x (by linarith) h₃
    · by_cases h₄ : x ≤ 4 * 10 ^ 7
      · exact theta_lt_of_le_forty_million_F6565 x (by linarith) h₄
      · by_cases h₅ : x ≤ 5 * 10 ^ 7
        · exact theta_lt_of_le_fifty_million_F6565 x (by linarith) h₅
        · by_cases h₆ : x ≤ 6 * 10 ^ 7
          · exact theta_lt_of_le_sixty_million_F6565 x (by linarith) h₆
          · by_cases h₇ : x ≤ 7 * 10 ^ 7
            · exact theta_lt_of_le_seventy_million_F6565 x (by linarith) h₇
            · by_cases h₈ : x ≤ 8 * 10 ^ 7
              · exact theta_lt_of_le_eighty_million_F6565 x (by linarith) h₈
              · exact theta_lt_of_le_hundred_million_block_F6565 x (by linarith) hx'

end LeanLab.HelfgottMajor.SplitS3PsiMid.DecompF6565
