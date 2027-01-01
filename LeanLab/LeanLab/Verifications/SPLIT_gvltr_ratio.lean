/-
Split of the least-prime-in-a-Goldbach-partition ratio bound on the range
`6 ≤ n ≤ 2 * 10 ^ 10`.

The bound comes from a finite, exhaustive verification over the even numbers up to
`2 * 10 ^ 10`, so the leaves below cut the work into two verified segments and into the
logarithmic comparison that lifts the tail maximum bound to the ratio bound. The assembly
`gvltr_ratio_split` derives the target statement from the four leaves and uses no sorry.

AI-written Lean code. Checked only by the Lean kernel.
-/
import LeanLab.Verifications.Statements

namespace LeanLab.Verifications

open LeanLab.SchnirelmannConstant LeanLab.Tao2012

/-- LEAF low segment of the verified range: for every even `n` with `6 ≤ n ≤ 300000000`,
the least prime `minGB n` in a Goldbach partition is below `1.603 * Real.log n ^ 2 *
Real.log (Real.log n)`. This is the lowest slice of the exhaustive verification behind the
target bound; the split cuts the verified range into consecutive segments. -/
theorem gvltr_ratio_leaf_low : ∀ n : ℕ, Even n → 6 ≤ n → n ≤ 300000000 →
    (minGB n : ℝ) < 1.603 * Real.log n ^ 2 * Real.log (Real.log n) := by
  sorry

/-- LEAF middle segment of the verified range: for every even `n` with
`300000000 < n ≤ 10 ^ 9`, the least prime `minGB n` in a Goldbach partition is below
`1.603 * Real.log n ^ 2 * Real.log (Real.log n)`. This is the middle slice of the
exhaustive verification behind the target bound; the split cuts the verified range into
consecutive segments. -/
theorem gvltr_ratio_leaf_middle : ∀ n : ℕ, Even n → 300000000 < n → n ≤ 10 ^ 9 →
    (minGB n : ℝ) < 1.603 * Real.log n ^ 2 * Real.log (Real.log n) := by
  sorry

/-- LEAF tail maximum bound: for every even `n` with `10 ^ 9 < n ≤ 2 * 10 ^ 10`, the least
prime `minGB n` in a Goldbach partition is at most 2029. This is the uniform upper bound on
the least partition prime on the tail segment, the input the logarithmic comparison turns
into the ratio bound there. -/
theorem gvltr_ratio_leaf_tail_max : ∀ n : ℕ, Even n → 10 ^ 9 < n → n ≤ 2 * 10 ^ 10 →
    minGB n ≤ 2029 := by
  sorry

/-- LEAF logarithmic comparison for the tail: for every natural `n` with `10 ^ 9 ≤ n`, the
constant 2029 is strictly below `1.603 * Real.log n ^ 2 * Real.log (Real.log n)`. This is a
pure estimate, with room to spare at the boundary, needed to turn the tail maximum bound
into the ratio bound. -/
theorem gvltr_ratio_leaf_tail_log : ∀ n : ℕ, 10 ^ 9 ≤ n →
    (2029 : ℝ) < 1.603 * Real.log n ^ 2 * Real.log (Real.log n) := by
  sorry

/-- The ratio bound on the whole target range, assembled from the four leaves. The low and
middle leaves cover every `n ≤ 10 ^ 9` in range; above `10 ^ 9` the tail maximum bound and
the logarithmic comparison chain through `(minGB n : ℝ) ≤ 2029 < 1.603 * Real.log n ^ 2 *
Real.log (Real.log n)`. No sorry appears in this proof. -/
theorem gvltr_ratio_split : ∀ n : ℕ, Even n → 6 ≤ n → n ≤ 2 * 10 ^ 10 →
    (minGB n : ℝ) < 1.603 * Real.log n ^ 2 * Real.log (Real.log n) := by
  intro n hn h6 hN
  by_cases h1 : n ≤ 300000000
  · exact gvltr_ratio_leaf_low n hn h6 h1
  · by_cases h2 : n ≤ 10 ^ 9
    · exact gvltr_ratio_leaf_middle n hn (by omega) h2
    · have hmax := gvltr_ratio_leaf_tail_max n hn (by omega) hN
      have hlog := gvltr_ratio_leaf_tail_log n (by omega)
      have hcast : (minGB n : ℝ) ≤ (2029 : ℝ) := by exact_mod_cast hmax
      exact lt_of_le_of_lt hcast hlog

end LeanLab.Verifications
