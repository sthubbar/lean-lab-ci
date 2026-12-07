/-
SPLIT of `cover_chunk89` from `Table2Band200Leaves.lean` for FREE-nv-5 task6828.
The argument is the finite shifted-sieve check for Table 2 row 200.  Two
half-domain coverage estimates replace the single full-domain estimate.
AI wrote the Lean code.  Binary Goldbach is open.
-/
import LeanLab.DtRS1998.Table2Band200Leaves

namespace LeanLab.DtRS1998.Table2Band200

open LeanLab LeanLab.DtRS1998.DQ3

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false

/-- LEAF: First half of chunk 89.  Every even integer from 890000000 up to
but excluding 895000000 has a prime small complement in the banded list.
This finite coverage estimate uses only half of the original domain. -/
theorem leaf_chunk89_first_half : ∀ x : ℕ, 890000000 ≤ x → x < 895000000 → 2 ∣ x → ∃ d ∈ offsets, (x + d).Prime := by
  sorry

/-- The lower endpoint satisfies the first-half hypotheses. -/
example : 890000000 ≤ 890000000 ∧ 890000000 < 895000000 ∧ 2 ∣ 890000000 := by
  norm_num

/-- LEAF: Second half of chunk 89.  Every even integer from 895000000 through
899999998 has a prime small complement in the banded list.  This finite
coverage estimate uses only half of the original domain. -/
theorem leaf_chunk89_second_half : ∀ x : ℕ, 895000000 ≤ x → x ≤ 899999998 → 2 ∣ x → ∃ d ∈ offsets, (x + d).Prime := by
  sorry

/-- The lower endpoint satisfies the second-half hypotheses. -/
example : 895000000 ≤ 895000000 ∧ 895000000 ≤ 899999998 ∧ 2 ∣ 895000000 := by
  norm_num

/-- Assembly of the split.  A midpoint case split selects the corresponding
half-domain leaf.  No sorry appears in this assembly. -/
theorem cover_chunk89_F6828 : ∀ x : ℕ, 890000000 ≤ x → x ≤ 899999998 → 2 ∣ x → ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  by_cases h : x < 895000000
  · exact leaf_chunk89_first_half x hx0 h he
  · exact leaf_chunk89_second_half x (by omega) hx1 he

#print axioms cover_chunk89_F6828

end LeanLab.DtRS1998.Table2Band200
