/-
Decomposition of `cover_chunk81` from `Table2Band200Leaves.lean` into four
consecutive coverage leaves for FREE-nv-7 task6820.

AI wrote the Lean code. Binary Goldbach is open.
-/
import LeanLab.DtRS1998.Table2Band200Leaves

namespace LeanLab.DtRS1998.Table2Band200

open LeanLab LeanLab.DtRS1998.DQ3

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false

/-- LEAF: The first fifth of the target range uses five consecutive half-million windows to show that every even number has a prime small complement in the banded list. -/
theorem leaf_chunk81_first_fifth : ∀ x : ℕ, 810000000 ≤ x → x ≤ 812499998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  sorry

/-- LEAF: The second fifth of the target range uses five consecutive half-million windows to show that every even number has a prime small complement in the banded list. -/
theorem leaf_chunk81_second_fifth : ∀ x : ℕ, 812500000 ≤ x → x ≤ 814999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  sorry

/-- LEAF: The third fifth of the target range uses five consecutive half-million windows to show that every even number has a prime small complement in the banded list. -/
theorem leaf_chunk81_third_fifth : ∀ x : ℕ, 815000000 ≤ x → x ≤ 817499998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  sorry

/-- LEAF: The fourth fifth of the target range uses five consecutive half-million windows to show that every even number has a prime small complement in the banded list. -/
theorem leaf_chunk81_fourth_fifth : ∀ x : ℕ, 817500000 ≤ x → x ≤ 819999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  sorry

/-- Assembly of the split of `cover_chunk81`: the four fifth-range leaves cover the whole interval by three consecutive range comparisons. -/
theorem cover_chunk81_F6820 : ∀ x : ℕ, 810000000 ≤ x → x ≤ 819999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  by_cases h1 : x ≤ 812499998
  · exact leaf_chunk81_first_fifth x hx0 h1 he
  · by_cases h2 : x ≤ 814999998
    · exact leaf_chunk81_second_fifth x (by omega) h2 he
    · by_cases h3 : x ≤ 817499998
      · exact leaf_chunk81_third_fifth x (by omega) h3 he
      · exact leaf_chunk81_fourth_fifth x (by omega) hx1 he

#print axioms cover_chunk81_F6820

end LeanLab.DtRS1998.Table2Band200
