/-
SPLIT of cover_chunk61 from Table2Band200Leaves.lean for FREE-nv-5 task8158.
The argument divides the target interval into four consecutive quarter intervals.
Each quarter is five consecutive half-million windows of the banded-list coverage
computation. The assembly uses only interval comparisons and the four leaves.

AI wrote the Lean code. Binary Goldbach is open.
-/
import LeanLab.DtRS1998.Table2Band200Leaves

namespace LeanLab.DtRS1998.Table2Band200

open LeanLab LeanLab.DtRS1998.DQ3

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false

/-- LEAF: First quarter coverage step. Every even integer from 610000000 through 612499998 has a prime small complement in the banded list. This restricts the target to one quarter of its domain. -/
theorem leaf_chunk61_q1 : ∀ x : ℕ, 610000000 ≤ x → x ≤ 612499998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  sorry

#eval decide (610000000 ≤ 610000000 ∧ 610000000 ≤ 612499998 ∧ 2 ∣ 610000000)

/-- LEAF: Second quarter coverage step. Every even integer from 612500000 through 614999998 has a prime small complement in the banded list. This restricts the target to one quarter of its domain. -/
theorem leaf_chunk61_q2 : ∀ x : ℕ, 612500000 ≤ x → x ≤ 614999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  sorry

#eval decide (612500000 ≤ 612500000 ∧ 612500000 ≤ 614999998 ∧ 2 ∣ 612500000)

/-- LEAF: Third quarter coverage step. Every even integer from 615000000 through 617499998 has a prime small complement in the banded list. This restricts the target to one quarter of its domain. -/
theorem leaf_chunk61_q3 : ∀ x : ℕ, 615000000 ≤ x → x ≤ 617499998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  sorry

#eval decide (615000000 ≤ 615000000 ∧ 615000000 ≤ 617499998 ∧ 2 ∣ 615000000)

/-- LEAF: Fourth quarter coverage step. Every even integer from 617500000 through 619999998 has a prime small complement in the banded list. This restricts the target to one quarter of its domain. -/
theorem leaf_chunk61_q4 : ∀ x : ℕ, 617500000 ≤ x → x ≤ 619999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  sorry

#eval decide (617500000 ≤ 617500000 ∧ 617500000 ≤ 619999998 ∧ 2 ∣ 617500000)

/-- Assembly of cover_chunk61 from four consecutive quarter-interval leaves. -/
theorem cover_chunk61_F8158 : ∀ x : ℕ, 610000000 ≤ x → x ≤ 619999998 → 2 ∣ x → ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  by_cases h1 : x < 612500000
  · exact leaf_chunk61_q1 x hx0 (by omega) he
  · by_cases h2 : x < 615000000
    · exact leaf_chunk61_q2 x (by omega) (by omega) he
    · by_cases h3 : x < 617500000
      · exact leaf_chunk61_q3 x (by omega) (by omega) he
      · exact leaf_chunk61_q4 x (by omega) hx1 he

#print axioms cover_chunk61_F8158

end LeanLab.DtRS1998.Table2Band200
