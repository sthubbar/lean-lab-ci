/-
SPLIT of cover_chunk35 for FREE-nv-7 task8104.
AI wrote this Lean code. Binary Goldbach is open.

This file splits the chunk-35 coverage statement into five banded-list windows and re-assembles it.
The windows are LEAF lemmas (left open for the other workers); the assembly is proved from them.
-/
import LeanLab.DtRS1998.Table2Band200Leaves

namespace LeanLab.DtRS1998.Table2Band200

open LeanLab LeanLab.DtRS1998.DQ3

/-- LEAF: banded-list coverage of the even offsets from 350000000 through 351999998, the first sub-range of the chunk-35 target; strictly easier than the full range. -/
theorem leaf_cover_3500 :
  ∀ x : ℕ, 350000000 ≤ x → x ≤ 351999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by sorry

/-- LEAF: banded-list coverage of the even offsets from 352000000 through 353999998, the second sub-range of the chunk-35 target; strictly easier than the full range. -/
theorem leaf_cover_3501 :
  ∀ x : ℕ, 352000000 ≤ x → x ≤ 353999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by sorry

/-- LEAF: banded-list coverage of the even offsets from 354000000 through 355999998, the third sub-range of the chunk-35 target; strictly easier than the full range. -/
theorem leaf_cover_3502 :
  ∀ x : ℕ, 354000000 ≤ x → x ≤ 355999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by sorry

/-- LEAF: banded-list coverage of the even offsets from 356000000 through 357999998, the fourth sub-range of the chunk-35 target; strictly easier than the full range. -/
theorem leaf_cover_3503 :
  ∀ x : ℕ, 356000000 ≤ x → x ≤ 357999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by sorry

/-- LEAF: banded-list coverage of the even offsets from 358000000 through 359999998, the fifth sub-range of the chunk-35 target; strictly easier than the full range. -/
theorem leaf_cover_3504 :
  ∀ x : ℕ, 358000000 ≤ x → x ≤ 359999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by sorry

/-- Assembly: the chunk-35 statement, proved from the five banded-list coverage leaves by a range split; no sorry. -/
theorem cover_chunk35_F8104 : ∀ x : ℕ, 350000000 ≤ x → x ≤ 359999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hlo hhi he
  have hsplit :
      x ≤ 351999998 ∨
      (352000000 ≤ x ∧ x ≤ 353999998) ∨
      (354000000 ≤ x ∧ x ≤ 355999998) ∨
      (356000000 ≤ x ∧ x ≤ 357999998) ∨
      (358000000 ≤ x ∧ x ≤ 359999998) := by
    omega
  rcases hsplit with (h | h | h | h | h)
  · exact leaf_cover_3500 x hlo h he
  · exact leaf_cover_3501 x h.1 h.2 he
  · exact leaf_cover_3502 x h.1 h.2 he
  · exact leaf_cover_3503 x h.1 h.2 he
  · exact leaf_cover_3504 x h.1 h.2 he

end LeanLab.DtRS1998.Table2Band200
