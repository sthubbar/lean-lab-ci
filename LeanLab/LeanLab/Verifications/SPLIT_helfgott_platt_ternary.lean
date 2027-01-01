/-
Split of the ternary Goldbach verification range into four consecutive bands.

The target states that every odd `n` from 7 through
8875694145621773516800000000000 is a sum of three primes. The four leaves
below each assert that same conclusion on one band of the interval, which
is strictly weaker than the full range, and the assembly derives the target
from them with no sorry.
-/
import LeanLab.Verifications.Statements

namespace LeanLab.Verifications
open LeanLab.SchnirelmannConstant LeanLab.Tao2012

/-- LEAF: Step 1 of the proof, the low band: every odd `n` from 7 up to
`10 ^ 24` is a sum of three primes. -/
theorem leaf_ternary_low (n : ℕ) (ho : Odd n) (h7 : 7 ≤ n) (hhi : n ≤ 10 ^ 24) :
    IsTernarySum n := by
  sorry

/-- LEAF: Step 2 of the proof, the lower middle band: every odd `n` strictly
above `10 ^ 24` and at most `10 ^ 27` is a sum of three primes. -/
theorem leaf_ternary_mid_low (n : ℕ) (ho : Odd n) (h7 : 7 ≤ n)
    (hlo : 10 ^ 24 < n) (hhi : n ≤ 10 ^ 27) :
    IsTernarySum n := by
  sorry

/-- LEAF: Step 3 of the proof, the upper middle band: every odd `n` strictly
above `10 ^ 27` and at most `10 ^ 29` is a sum of three primes. -/
theorem leaf_ternary_mid_high (n : ℕ) (ho : Odd n) (h7 : 7 ≤ n)
    (hlo : 10 ^ 27 < n) (hhi : n ≤ 10 ^ 29) :
    IsTernarySum n := by
  sorry

/-- LEAF: Step 4 of the proof, the top band: every odd `n` strictly above
`10 ^ 29` and at most `8875694145621773516800000000000` is a sum of three
primes. -/
theorem leaf_ternary_high (n : ℕ) (ho : Odd n) (h7 : 7 ≤ n)
    (hlo : 10 ^ 29 < n) (hhi : n ≤ 8875694145621773516800000000000) :
    IsTernarySum n := by
  sorry

/-- The full ternary Goldbach verification range, assembled from the four
consecutive band leaves with no sorry. -/
theorem helfgott_platt_ternary_split :
    TernaryGoldbachUpTo 8875694145621773516800000000000 := by
  intro n ho h7 hN
  by_cases h1 : n ≤ 10 ^ 24
  · exact leaf_ternary_low n ho h7 h1
  · have h1' : 10 ^ 24 < n := by omega
    by_cases h2 : n ≤ 10 ^ 27
    · exact leaf_ternary_mid_low n ho h7 h1' h2
    · have h2' : 10 ^ 27 < n := by omega
      by_cases h3 : n ≤ 10 ^ 29
      · exact leaf_ternary_mid_high n ho h7 h2' h3
      · exact leaf_ternary_high n ho h7 (by omega) hN

end LeanLab.Verifications
