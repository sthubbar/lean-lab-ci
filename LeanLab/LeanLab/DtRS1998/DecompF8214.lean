/-
SPLIT of cover_chunk97 for FREE-nv-14 task8214.
The argument is the finite shifted-sieve check from Section 2 page 207 and
Table 2 page 214 row 200. Four quarter-domain coverage estimates replace the
single full-domain estimate. AI wrote the Lean code. Binary Goldbach is open.
-/
import LeanLab.DtRS1998.Table2Band200Leaves

namespace LeanLab.DtRS1998.Table2Band200

open LeanLab LeanLab.DtRS1998.DQ3

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false

/-- LEAF: First quarter of chunk 97. Every even integer from 970000000 through
972499998 has a prime small complement in the banded list. This finite coverage
estimate uses five shifted windows, one quarter of the original domain. -/
theorem leaf_chunk97_q0 : ∀ x : ℕ, 970000000 ≤ x → x ≤ 972499998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  sorry

#eval decide (970000000 ≤ 970000000 ∧ 970000000 ≤ 972499998 ∧ 2 ∣ 970000000)

/-- LEAF: Second quarter of chunk 97. Every even integer from 972500000 through
974999998 has a prime small complement in the banded list. This finite coverage
estimate uses five shifted windows, one quarter of the original domain. -/
theorem leaf_chunk97_q1 : ∀ x : ℕ, 972500000 ≤ x → x ≤ 974999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  sorry

#eval decide (972500000 ≤ 972500000 ∧ 972500000 ≤ 974999998 ∧ 2 ∣ 972500000)

/-- LEAF: Third quarter of chunk 97. Every even integer from 975000000 through
977499998 has a prime small complement in the banded list. This finite coverage
estimate uses five shifted windows, one quarter of the original domain. -/
theorem leaf_chunk97_q2 : ∀ x : ℕ, 975000000 ≤ x → x ≤ 977499998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  sorry

#eval decide (975000000 ≤ 975000000 ∧ 975000000 ≤ 977499998 ∧ 2 ∣ 975000000)

/-- LEAF: Fourth quarter of chunk 97. Every even integer from 977500000 through
979999998 has a prime small complement in the banded list. This finite coverage
estimate uses five shifted windows, one quarter of the original domain. -/
theorem leaf_chunk97_q3 : ∀ x : ℕ, 977500000 ≤ x → x ≤ 979999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  sorry

#eval decide (977500000 ≤ 977500000 ∧ 977500000 ≤ 979999998 ∧ 2 ∣ 977500000)

/-- Assembly of the split. Three interval splits select the quarter-domain leaf. -/
theorem cover_chunk97_F8214 : ∀ x : ℕ, 970000000 ≤ x → x ≤ 979999998 → 2 ∣ x → ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  by_cases h0 : x ≤ 972499998
  · exact leaf_chunk97_q0 x hx0 h0 he
  by_cases h1 : x ≤ 974999998
  · exact leaf_chunk97_q1 x (by omega) h1 he
  by_cases h2 : x ≤ 977499998
  · exact leaf_chunk97_q2 x (by omega) h2 he
  · exact leaf_chunk97_q3 x (by omega) hx1 he

end LeanLab.DtRS1998.Table2Band200
