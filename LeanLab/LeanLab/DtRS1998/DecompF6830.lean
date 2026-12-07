/-
SPLIT of `cover_chunk91` from `Table2Band200Leaves.lean` for FREE-nv-6 task6830.
The target is divided into five consecutive two-million offset ranges.
AI wrote the Lean code. Binary Goldbach is open.
-/
import LeanLab.DtRS1998.Table2Band200Leaves

namespace LeanLab.DtRS1998.Table2Band200

open LeanLab LeanLab.DtRS1998.DQ3

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false

/-- Assembly of the split of `cover_chunk91`: the five consecutive leaves cover the whole interval. Each branch supplies the range bounds needed by its leaf. -/
theorem cover_chunk91_F6830 : ∀ x : ℕ, 910000000 ≤ x → x ≤ 919999998 → 2 ∣ x → ∃ d ∈ offsets, (x + d).Prime := by
  intro x hlo hhi he
  have hranges : x ≤ 911999998 ∨
      (912000000 ≤ x ∧ x ≤ 913999998) ∨
      (914000000 ≤ x ∧ x ≤ 915999998) ∨
      (916000000 ≤ x ∧ x ≤ 917999998) ∨
      (918000000 ≤ x ∧ x ≤ 919999998) := by
    omega
  rcases hranges with (hr | hr | hr | hr | hr)
  · exact leaf_chunk91_0 x hlo hr.1 he
  · exact leaf_chunk91_1 x hr.1 hr.2 he
  · exact leaf_chunk91_2 x hr.1 hr.2 he
  · exact leaf_chunk91_3 x hr.1 hr.2 he
  · exact leaf_chunk91_4 x hr.1 hr.2 he

/-- LEAF: The first two-million offset range of the split, from 910000000 through 911999998, has a prime small complement in the banded list. -/
theorem leaf_chunk91_0 : ∀ x : ℕ, 910000000 ≤ x → x ≤ 911999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by sorry

/-- LEAF: The second two-million offset range of the split, from 912000000 through 913999998, has a prime small complement in the banded list. -/
theorem leaf_chunk91_1 : ∀ x : ℕ, 912000000 ≤ x → x ≤ 913999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by sorry

/-- LEAF: The third two-million offset range of the split, from 914000000 through 915999998, has a prime small complement in the banded list. -/
theorem leaf_chunk91_2 : ∀ x : ℕ, 914000000 ≤ x → x ≤ 915999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by sorry

/-- LEAF: The fourth two-million offset range of the split, from 916000000 through 917999998, has a prime small complement in the banded list. -/
theorem leaf_chunk91_3 : ∀ x : ℕ, 916000000 ≤ x → x ≤ 917999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by sorry

/-- LEAF: The fifth two-million offset range of the split, from 918000000 through 919999998, has a prime small complement in the banded list. -/
theorem leaf_chunk91_4 : ∀ x : ℕ, 918000000 ≤ x → x ≤ 919999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by sorry

#print axioms cover_chunk91_F6830

end LeanLab.DtRS1998.Table2Band200
