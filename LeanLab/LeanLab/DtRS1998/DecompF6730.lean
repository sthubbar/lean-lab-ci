/-
SPLIT of cover_chunk32 from Table2Band200Leaves for FREE nv 14 task 6730.

The target asks for a prime x + d from the banded offset list for every even x
from 320000000 through 329999998. The range is cut into four consecutive
quarters. Each leaf covers one quarter. The assembly uses the leaves to cover
the whole range.

AI wrote this Lean code. Binary Goldbach is open.
-/
import LeanLab.DtRS1998.Table2Band200Leaves

namespace LeanLab.DtRS1998.DecompF6730

open LeanLab LeanLab.DtRS1998.DQ3 LeanLab.DtRS1998.Table2Band200

/-- LEAF. First quarter of the even x range. Every even x from 320000000
through 322499998 has an offset d from the banded list such that x + d is
prime. This is one quarter of the target range. -/
theorem leaf_cover_chunk32_q1 :
    ∀ x : ℕ, 320000000 ≤ x → x ≤ 322499998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  sorry

/-- LEAF. Second quarter of the even x range. Every even x from 322499999
through 324999998 has an offset d from the banded list such that x + d is
prime. This is one quarter of the target range. -/
theorem leaf_cover_chunk32_q2 :
    ∀ x : ℕ, 322499999 ≤ x → x ≤ 324999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  sorry

/-- LEAF. Third quarter of the even x range. Every even x from 324999999
through 327499998 has an offset d from the banded list such that x + d is
prime. This is one quarter of the target range. -/
theorem leaf_cover_chunk32_q3 :
    ∀ x : ℕ, 324999999 ≤ x → x ≤ 327499998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  sorry

/-- LEAF. Fourth quarter of the even x range. Every even x from 327499999
through 329999998 has an offset d from the banded list such that x + d is
prime. This is one quarter of the target range. -/
theorem leaf_cover_chunk32_q4 :
    ∀ x : ℕ, 327499999 ≤ x → x ≤ 329999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  sorry

/-- The cover chunk 32 assembly. Every even x from 320000000 through
329999998 has an offset d from the banded list such that x + d is prime. -/
theorem cover_chunk32_F6730 : ∀ x : ℕ, 320000000 ≤ x → x ≤ 329999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hlo hhi he
  by_cases h1 : x ≤ 322499998
  · exact leaf_cover_chunk32_q1 x hlo h1 he
  · by_cases h2 : x ≤ 324999998
    · have h2lo : 322499999 ≤ x := by omega
      exact leaf_cover_chunk32_q2 x h2lo h2 he
    · by_cases h3 : x ≤ 327499998
      · have h3lo : 324999999 ≤ x := by omega
        exact leaf_cover_chunk32_q3 x h3lo h3 he
      · have h4lo : 327499999 ≤ x := by omega
        exact leaf_cover_chunk32_q4 x h4lo hhi he

#print axioms cover_chunk32_F6730

end LeanLab.DtRS1998.DecompF6730
