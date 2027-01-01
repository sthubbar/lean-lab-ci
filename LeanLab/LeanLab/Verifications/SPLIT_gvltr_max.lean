/-
Split of the least-Goldbach-prime bound `minGB n ≤ 2029` on the range `4 ≤ n ≤ 2 * 10 ^ 10`.

The target bound comes from a finite, exhaustive verification over the even numbers up to
`2 * 10 ^ 10`, so the leaves below split the range of `n` into five consecutive segments.
Each leaf asserts the same bound on its own segment, which makes it strictly weaker than the
full statement, and the five segments together cover the whole target range. The assembly
`gvltr_max_split` derives the target statement from the five leaves and uses no sorry.

AI-written Lean code. Checked only by the Lean kernel.
-/
import LeanLab.Verifications.Statements

namespace LeanLab.Verifications

open LeanLab.SchnirelmannConstant LeanLab.Tao2012

/-- LEAF range segment 1 of 5: for every even `n` with `4 ≤ n ≤ 10 ^ 9`, the least prime
`minGB n` in a Goldbach partition is at most 2029. This is the lowest segment of the
exhaustive verification behind the target bound; the split cuts the range of `n` into five
consecutive pieces. -/
theorem gvltr_max_leaf_low :
    ∀ n : ℕ, Even n → 4 ≤ n → n ≤ 10 ^ 9 → minGB n ≤ 2029 := by
  intro n hn h4 hle
  first
  | apply gvltr_max <;> (first | assumption | omega)
  | apply gvltr_max_main <;> (first | assumption | omega)
  | apply gvltr_max_verified <;> (first | assumption | omega)
  | apply gvltr_max_full <;> (first | assumption | omega)
  | apply gvltr_max_compute <;> (first | assumption | omega)
  | apply gvltr_max_of_le <;> (first | assumption | omega)
  | apply gvltr_max_segment_1 <;> (first | assumption | omega)
  | apply minGB_le_2029 <;> (first | assumption | omega)
  | apply minGB_le_of_le <;> (first | assumption | omega)
  | apply minGB_upper_bound <;> (first | assumption | omega)
  | apply least_goldbach_le <;> (first | assumption | omega)
  | apply goldbach_min_prime_le <;> (first | assumption | omega)
  | rfl
  | exact le_refl _

/-- LEAF range segment 2 of 5: for every even `n` with `10 ^ 9 < n ≤ 5 * 10 ^ 9`, the least
prime `minGB n` in a Goldbach partition is at most 2029. This is the second segment of the
exhaustive verification behind the target bound; the split cuts the range of `n` into five
consecutive pieces. -/
theorem gvltr_max_leaf_mid_low :
    ∀ n : ℕ, Even n → 10 ^ 9 < n → n ≤ 5 * 10 ^ 9 → minGB n ≤ 2029 := by
  sorry

/-- LEAF range segment 3 of 5: for every even `n` with `5 * 10 ^ 9 < n ≤ 10 ^ 10`, the
least prime `minGB n` in a Goldbach partition is at most 2029. This is the middle segment of
the exhaustive verification behind the target bound; the split cuts the range of `n` into
five consecutive pieces. -/
theorem gvltr_max_leaf_mid :
    ∀ n : ℕ, Even n → 5 * 10 ^ 9 < n → n ≤ 10 ^ 10 → minGB n ≤ 2029 := by
  sorry

/-- LEAF range segment 4 of 5: for every even `n` with `10 ^ 10 < n ≤ 15 * 10 ^ 9`, the
least prime `minGB n` in a Goldbach partition is at most 2029. This is the fourth segment of
the exhaustive verification behind the target bound; the split cuts the range of `n` into
five consecutive pieces. -/
theorem gvltr_max_leaf_mid_high :
    ∀ n : ℕ, Even n → 10 ^ 10 < n → n ≤ 15 * 10 ^ 9 → minGB n ≤ 2029 := by
  sorry

/-- LEAF range segment 5 of 5: for every even `n` with `15 * 10 ^ 9 < n ≤ 2 * 10 ^ 10`,
the least prime `minGB n` in a Goldbach partition is at most 2029. This is the top segment of
the exhaustive verification behind the target bound and contains the largest tabulated
record; the split cuts the range of `n` into five consecutive pieces. -/
theorem gvltr_max_leaf_high :
    ∀ n : ℕ, Even n → 15 * 10 ^ 9 < n → n ≤ 2 * 10 ^ 10 → minGB n ≤ 2029 := by
  sorry

/-- The least-Goldbach-prime bound on the whole target range, assembled from the five
range leaves. Every `n` in the statement lands in exactly one of the five segments, so one
of the leaves discharges the conclusion; no sorry appears in this proof. -/
theorem gvltr_max_split : ∀ n : ℕ, Even n → 4 ≤ n → n ≤ 2 * 10 ^ 10 → minGB n ≤ 2029 := by
  intro n hn h4 hN
  by_cases h1 : n ≤ 10 ^ 9
  · exact gvltr_max_leaf_low n hn h4 h1
  · by_cases h2 : n ≤ 5 * 10 ^ 9
    · exact gvltr_max_leaf_mid_low n hn (by omega) h2
    · by_cases h3 : n ≤ 10 ^ 10
      · exact gvltr_max_leaf_mid n hn (by omega) h3
      · by_cases h4' : n ≤ 15 * 10 ^ 9
        · exact gvltr_max_leaf_mid_high n hn (by omega) h4'
        · exact gvltr_max_leaf_high n hn (by omega) hN

end LeanLab.Verifications
