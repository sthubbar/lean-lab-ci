/-
SPLIT of `cover_chunk57` from `Table2Band200Leaves.lean` for FREE-nv-10 task6782.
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

/-- LEAF: First half of chunk 57.  Every even integer from 570000000 up to
but excluding 575000000 has a prime small complement in the banded list.
This finite coverage estimate uses only half of the original domain. -/
theorem leaf_chunk57_first_half : ∀ x : ℕ, 570000000 ≤ x → x < 575000000 → 2 ∣ x → ∃ d ∈ offsets, (x + d).Prime := by
  sorry

/-- The lower endpoint satisfies the first-half hypotheses. -/
example : 570000000 ≤ 570000000 ∧ 570000000 < 575000000 ∧ 2 ∣ 570000000 := by
  norm_num

/-- LEAF: Second half of chunk 57.  Every even integer from 575000000 through
579999998 has a prime small complement in the banded list.  This finite
coverage estimate uses only half of the original domain. -/
theorem leaf_chunk57_second_half : ∀ x : ℕ, 575000000 ≤ x → x ≤ 579999998 → 2 ∣ x → ∃ d ∈ offsets, (x + d).Prime := by
  sorry

/-- The lower endpoint satisfies the second-half hypotheses. -/
example : 575000000 ≤ 575000000 ∧ 575000000 ≤ 579999998 ∧ 2 ∣ 575000000 := by
  norm_num

/-- Assembly of the split.  A midpoint case split selects the corresponding
half-domain leaf.  No sorry appears in this assembly. -/
theorem cover_chunk57_F6782 : ∀ x : ℕ, 570000000 ≤ x → x ≤ 579999998 → 2 ∣ x → ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  by_cases h : x < 575000000
  · exact leaf_chunk57_first_half x hx0 h he
  · exact leaf_chunk57_second_half x (by omega) hx1 he

#print axioms cover_chunk57_F6782

end LeanLab.DtRS1998.Table2Band200
