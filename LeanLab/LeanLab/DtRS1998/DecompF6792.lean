/-
SPLIT of Table2Band200.cover_chunk59 for FREE-nv-9 task6792.

The ten million offset range is divided into four consecutive blocks of
2500000 integers. Each block contains five of the 500000 integer windows
used by the shifted prime sieve. The assembly selects a block by comparing
the input with the three internal endpoints.

AI wrote the Lean code. Binary Goldbach is open.
-/
import LeanLab.DtRS1998.Table2Band200Leaves

namespace LeanLab.DtRS1998.Table2Band200

open LeanLab LeanLab.DtRS1998.DQ3

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false

/-- LEAF. First five sieve windows: every even x from 590000000 through
592499998 has an offset in the banded list whose sum with x is prime. -/
theorem leaf_chunk59_0 : ∀ x : ℕ, 590000000 ≤ x → x ≤ 592499998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  sorry

/-- LEAF. Second five sieve windows: every even x from 592500000 through
594999998 has an offset in the banded list whose sum with x is prime. -/
theorem leaf_chunk59_1 : ∀ x : ℕ, 592500000 ≤ x → x ≤ 594999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  sorry

/-- LEAF. Third five sieve windows: every even x from 595000000 through
597499998 has an offset in the banded list whose sum with x is prime. -/
theorem leaf_chunk59_2 : ∀ x : ℕ, 595000000 ≤ x → x ≤ 597499998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  sorry

/-- LEAF. Last five sieve windows: every even x from 597500000 through
599999998 has an offset in the banded list whose sum with x is prime. -/
theorem leaf_chunk59_3 : ∀ x : ℕ, 597500000 ≤ x → x ≤ 599999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  sorry

/-- The four consecutive blocks cover the original ten million offset range. -/
theorem cover_chunk59_F6792 : ∀ x : ℕ, 590000000 ≤ x → x ≤ 599999998 → 2 ∣ x → ∃ d ∈ offsets, (x + d).Prime := by
  intro x hlo hhi he
  by_cases h0 : x ≤ 592499998
  · exact leaf_chunk59_0 x hlo h0 he
  by_cases h1 : x ≤ 594999998
  · exact leaf_chunk59_1 x (by omega) h1 he
  by_cases h2 : x ≤ 597499998
  · exact leaf_chunk59_2 x (by omega) h2 he
  exact leaf_chunk59_3 x (by omega) hhi he

#print axioms cover_chunk59_F6792

end LeanLab.DtRS1998.Table2Band200
