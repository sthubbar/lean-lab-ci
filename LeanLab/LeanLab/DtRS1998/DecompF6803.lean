/-
SPLIT of cover_chunk66 from Table2Band200Leaves for FREE-nv-7 task6803.

The target asks for a prime x + d from the banded offset list for every even x
from 660000000 through 669999998. The range is cut into four consecutive
quarters. Each leaf covers one quarter. The assembly uses the leaves to cover
the whole range.

AI wrote this Lean code. Binary Goldbach is open.
-/
import LeanLab.DtRS1998.Table2Band200Leaves

namespace LeanLab.DtRS1998.DecompF6803

open LeanLab LeanLab.DtRS1998.DQ3 LeanLab.DtRS1998.Table2Band200

/-- LEAF. First quarter of the even x range. Every even x from 660000000
through 662499998 has an offset d from the banded list such that x + d is
prime. This is one quarter of the target range. -/
theorem leaf_cover_chunk66_q1 :
    ∀ x : ℕ, 660000000 ≤ x → x ≤ 662499998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  sorry

/-- LEAF. Second quarter of the even x range. Every even x from 662499999
through 664999998 has an offset d from the banded list such that x + d is
prime. This is one quarter of the target range. -/
theorem leaf_cover_chunk66_q2 :
    ∀ x : ℕ, 662499999 ≤ x → x ≤ 664999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  sorry

/-- LEAF. Third quarter of the even x range. Every even x from 664999999
through 667499998 has an offset d from the banded list such that x + d is
prime. This is one quarter of the target range. -/
theorem leaf_cover_chunk66_q3 :
    ∀ x : ℕ, 664999999 ≤ x → x ≤ 667499998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  sorry

/-- LEAF. Fourth quarter of the even x range. Every even x from 667499999
through 669999998 has an offset d from the banded list such that x + d is
prime. This is one quarter of the target range. -/
theorem leaf_cover_chunk66_q4 :
    ∀ x : ℕ, 667499999 ≤ x → x ≤ 669999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  sorry

/-- The cover chunk 66 assembly. Every even x from 660000000 through
669999998 has an offset d from the banded list such that x + d is prime. -/
theorem cover_chunk66_F6803 : ∀ x : ℕ, 660000000 ≤ x → x ≤ 669999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hlo hhi he
  by_cases h1 : x ≤ 662499998
  · exact leaf_cover_chunk66_q1 x hlo h1 he
  · by_cases h2 : x ≤ 664999998
    · have h2lo : 662499999 ≤ x := by omega
      exact leaf_cover_chunk66_q2 x h2lo h2 he
    · by_cases h3 : x ≤ 667499998
      · have h3lo : 664999999 ≤ x := by omega
        exact leaf_cover_chunk66_q3 x h3lo h3 he
      · have h4lo : 667499999 ≤ x := by omega
        exact leaf_cover_chunk66_q4 x h4lo hhi he

#print axioms cover_chunk66_F6803

end LeanLab.DtRS1998.DecompF6803
