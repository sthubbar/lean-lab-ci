/-
Decomposition of `cover_chunk75` from `Table2Band200Leaves.lean` into four
consecutive coverage leaves for FREE-nv-9 task6814.

AI wrote the Lean code. Binary Goldbach is open.
-/
import LeanLab.DtRS1998.Table2Band200Leaves

namespace LeanLab.DtRS1998.Table2Band200

open LeanLab LeanLab.DtRS1998.DQ3

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false

/-- LEAF: The first quarter of the target range uses five consecutive half-million windows to show that every even number has a prime small complement in the banded list. -/
theorem leaf_chunk75_first_quarter : ∀ x : ℕ, 750000000 ≤ x → x ≤ 752499998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  sorry

/-- LEAF: The second quarter of the target range uses five consecutive half-million windows to show that every even number has a prime small complement in the banded list. -/
theorem leaf_chunk75_second_quarter : ∀ x : ℕ, 752500000 ≤ x → x ≤ 754999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  sorry

/-- LEAF: The third quarter of the target range uses five consecutive half-million windows to show that every even number has a prime small complement in the banded list. -/
theorem leaf_chunk75_third_quarter : ∀ x : ℕ, 755000000 ≤ x → x ≤ 757499998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  sorry

/-- LEAF: The fourth quarter of the target range uses five consecutive half-million windows to show that every even number has a prime small complement in the banded list. -/
theorem leaf_chunk75_fourth_quarter : ∀ x : ℕ, 757500000 ≤ x → x ≤ 759999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  sorry

/-- Assembly of the split of `cover_chunk75`: the four quarter-range leaves cover the whole interval by three consecutive range comparisons. -/
theorem cover_chunk75_F6814 : ∀ x : ℕ, 750000000 ≤ x → x ≤ 759999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  by_cases h1 : x ≤ 752499998
  · exact leaf_chunk75_first_quarter x hx0 h1 he
  · by_cases h2 : x ≤ 754999998
    · exact leaf_chunk75_second_quarter x (by omega) h2 he
    · by_cases h3 : x ≤ 757499998
      · exact leaf_chunk75_third_quarter x (by omega) h3 he
      · exact leaf_chunk75_fourth_quarter x (by omega) hx1 he

#print axioms cover_chunk75_F6814

end LeanLab.DtRS1998.Table2Band200
