/-
SPLIT of leaf_chunk74_2 from DecompF6813 for FREE-nv-9 task7944.
The target covers the even offsets from 744000000 through 745999998.
This file splits that range into four consecutive half-million leaves and
assembles them into leaf_chunk74_2_F7944.
AI wrote the Lean code. Binary Goldbach is open.
-/
import LeanLab.DtRS1998.DecompF6813

namespace LeanLab.DtRS1998.Table2Band200

open LeanLab LeanLab.DtRS1998.DQ3

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false

/-- LEAF: first half-million quarter of the target range, 744000000 through 744499998: every even x in it has a prime small complement x + d in the banded list. One kernel window step of the cover argument. -/
theorem leaf_chunk74_2_q0 : ∀ x : ℕ, 744000000 ≤ x → x ≤ 744499998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by sorry

/-- LEAF: second half-million quarter of the target range, 744500000 through 744999998: every even x in it has a prime small complement x + d in the banded list. One kernel window step of the cover argument. -/
theorem leaf_chunk74_2_q1 : ∀ x : ℕ, 744500000 ≤ x → x ≤ 744999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by sorry

/-- LEAF: third half-million quarter of the target range, 745000000 through 745499998: every even x in it has a prime small complement x + d in the banded list. One kernel window step of the cover argument. -/
theorem leaf_chunk74_2_q2 : ∀ x : ℕ, 745000000 ≤ x → x ≤ 745499998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by sorry

/-- LEAF: fourth half-million quarter of the target range, 745500000 through 745999998: every even x in it has a prime small complement x + d in the banded list. One kernel window step of the cover argument. -/
theorem leaf_chunk74_2_q3 : ∀ x : ℕ, 745500000 ≤ x → x ≤ 745999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by sorry

/-- Assembly of the split of leaf_chunk74_2: the four half-million quarter leaves cover the whole target interval by four consecutive range comparisons, so every even x from 744000000 through 745999998 has a prime small complement in the banded list. -/
theorem leaf_chunk74_2_F7944 : ∀ x : ℕ, 744000000 ≤ x → x ≤ 745999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  by_cases h1 : x ≤ 744499998
  · exact leaf_chunk74_2_q0 x hx0 h1 he
  · by_cases h2 : x ≤ 744999998
    · exact leaf_chunk74_2_q1 x (by omega) h2 he
    · by_cases h3 : x ≤ 745499998
      · exact leaf_chunk74_2_q2 x (by omega) h3 he
      · exact leaf_chunk74_2_q3 x (by omega) hx1 he

end LeanLab.DtRS1998.Table2Band200
