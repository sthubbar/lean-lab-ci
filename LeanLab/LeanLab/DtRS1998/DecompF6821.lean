/-
Decomposition of `cover_chunk82` from `Table2Band200Leaves.lean` into five
consecutive coverage leaves for FREE-nv-8 task6821.

AI wrote the Lean code. Binary Goldbach is open.
-/
import LeanLab.DtRS1998.Table2Band200Leaves

namespace LeanLab.DtRS1998.Table2Band200

open LeanLab LeanLab.DtRS1998.DQ3

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false

/-- LEAF: The first fifth of the target range, from 820000000 through 821999998, uses four consecutive half-million windows to show that every even number has a prime small complement in the banded list. -/
theorem leaf_chunk82_first_fifth : ∀ x : ℕ, 820000000 ≤ x → x ≤ 821999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  sorry

/-- LEAF: The second fifth of the target range, from 822000000 through 823999998, uses four consecutive half-million windows to show that every even number has a prime small complement in the banded list. -/
theorem leaf_chunk82_second_fifth : ∀ x : ℕ, 822000000 ≤ x → x ≤ 823999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  sorry

/-- LEAF: The third fifth of the target range, from 824000000 through 825999998, uses four consecutive half-million windows to show that every even number has a prime small complement in the banded list. -/
theorem leaf_chunk82_third_fifth : ∀ x : ℕ, 824000000 ≤ x → x ≤ 825999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  sorry

/-- LEAF: The fourth fifth of the target range, from 826000000 through 827999998, uses four consecutive half-million windows to show that every even number has a prime small complement in the banded list. -/
theorem leaf_chunk82_fourth_fifth : ∀ x : ℕ, 826000000 ≤ x → x ≤ 827999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  sorry

/-- LEAF: The fifth fifth of the target range, from 828000000 through 829999998, uses four consecutive half-million windows to show that every even number has a prime small complement in the banded list. -/
theorem leaf_chunk82_fifth_fifth : ∀ x : ℕ, 828000000 ≤ x → x ≤ 829999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  sorry

/-- Assembly of the split of `cover_chunk82`: the five fifth-range leaves cover the whole interval by four consecutive range comparisons. -/
theorem cover_chunk82_F6821 : ∀ x : ℕ, 820000000 ≤ x → x ≤ 829999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  by_cases h1 : x ≤ 821999998
  · exact leaf_chunk82_first_fifth x hx0 h1 he
  · by_cases h2 : x ≤ 823999998
    · exact leaf_chunk82_second_fifth x (by omega) h2 he
    · by_cases h3 : x ≤ 825999998
      · exact leaf_chunk82_third_fifth x (by omega) h3 he
      · by_cases h4 : x ≤ 827999998
        · exact leaf_chunk82_fourth_fifth x (by omega) h4 he
        · exact leaf_chunk82_fifth_fifth x (by omega) hx1 he

#print axioms cover_chunk82_F6821

end LeanLab.DtRS1998.Table2Band200
