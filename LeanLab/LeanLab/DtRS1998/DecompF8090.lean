/-
Split of cover_chunk24 from Table2Band200Leaves.lean (FREE-nv-3 task8090).
P0037, Deshouillers, te Riele and Saouter 1998, Section 2 page 207, Table 2
page 214, row log10 B = 200.
AI wrote the Lean code. Binary Goldbach is open.
-/
import LeanLab.DtRS1998.Table2Band200Leaves
import LeanLab.task7974.DecompLeavesA7974

namespace LeanLab.DtRS1998.Table2Band200

open LeanLab LeanLab.DtRS1998.DQ3

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false

/-- LEAF: P0037 page 207, the F recurrence, for Table 2 page 214 row 200: every even offset from 240000000 through 242499998 has a prime small complement in the banded list. First quarter of chunk 24. -/
theorem leaf_chunk24_range0 : ∀ x : ℕ, 240000000 ≤ x → x ≤ 242499998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime :=
  @_root_.LeanLab.DtRS1998.DecompLeavesA7974.leaf_chunk24_range0_F7974

/-- LEAF: P0037 page 207, the F recurrence, for Table 2 page 214 row 200: every even offset from 242500000 through 244999998 has a prime small complement in the banded list. Second quarter of chunk 24. -/
theorem leaf_chunk24_range1 : ∀ x : ℕ, 242500000 ≤ x → x ≤ 244999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime :=
  @_root_.LeanLab.DtRS1998.DecompLeavesA7974.leaf_chunk24_range1_F7974

/-- LEAF: P0037 page 207, the F recurrence, for Table 2 page 214 row 200: every even offset from 245000000 through 247499998 has a prime small complement in the banded list. Third quarter of chunk 24. -/
theorem leaf_chunk24_range2 : ∀ x : ℕ, 245000000 ≤ x → x ≤ 247499998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime :=
  @_root_.LeanLab.DtRS1998.DecompLeavesA7974.leaf_chunk24_range2_F7974

/-- LEAF: P0037 page 207, the F recurrence, for Table 2 page 214 row 200: every even offset from 247500000 through 249999998 has a prime small complement in the banded list. Fourth quarter of chunk 24. -/
theorem leaf_chunk24_range3 : ∀ x : ℕ, 247500000 ≤ x → x ≤ 249999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime :=
  @_root_.LeanLab.DtRS1998.DecompLeavesA7974.leaf_chunk24_range3_F7974

/-- Assembly theorem for cover_chunk24: every even offset from 240000000 through 249999998 has a prime small complement in the banded list. Proved from the 4 quarter-range leaves above. -/
theorem cover_chunk24_F8090 : ∀ x : ℕ, 240000000 ≤ x → x ≤ 249999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hlo hhi he
  have h₁ : x ≤ 249999998 := hhi
  have h₂ : 240000000 ≤ x := hlo
  -- Split into the 4 quarter ranges
  have h₃ : x ≤ 242499998 ∨ (242500000 ≤ x ∧ x ≤ 244999998) ∨ (245000000 ≤ x ∧ x ≤ 247499998) ∨ (247500000 ≤ x ∧ x ≤ 249999998) := by
    omega
  rcases h₃ with (h₃ | h₃ | h₃ | h₃)
  · -- Case: 240000000 ≤ x ≤ 242499998
    have h₄ : ∃ d ∈ offsets, (x + d).Prime := leaf_chunk24_range0 x h₂ h₃ he
    exact h₄
  · -- Case: 242500000 ≤ x ≤ 244999998
    have h₄ : ∃ d ∈ offsets, (x + d).Prime := leaf_chunk24_range1 x h₃.1 h₃.2 he
    exact h₄
  · -- Case: 245000000 ≤ x ≤ 247499998
    have h₄ : ∃ d ∈ offsets, (x + d).Prime := leaf_chunk24_range2 x h₃.1 h₃.2 he
    exact h₄
  · -- Case: 247500000 ≤ x ≤ 249999998
    have h₄ : ∃ d ∈ offsets, (x + d).Prime := leaf_chunk24_range3 x h₃.1 h₃.2 he
    exact h₄

end LeanLab.DtRS1998.Table2Band200
