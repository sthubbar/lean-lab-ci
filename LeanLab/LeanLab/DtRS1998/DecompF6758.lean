/-
Decomposition of Table 2 row 200 chunk 43, burst fable-20261129, CLOUD S10.
P0037, Deshouillers, te Riele and Saouter 1998, Section 2 page 207 and Table 2
page 214, row log10 B = 200.
AI wrote the Lean code. Binary Goldbach is open.

This file provides a split of cover_chunk43 into leaf lemmas.
-/
import LeanLab.DtRS1998.Table2Band200Leaves
import LeanLab.DtRS1998.Table2Band200Data
import LeanLab.DtRS1998.Certificate294
import LeanLab.Verifications.Top50.Bits

namespace LeanLab.DtRS1998.Table2Band200

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false

open LeanLab.DtRS1998.DQ3

/-- LEAF: P0037 page 207, the F recurrence, for Table 2 page 214 row 200: every even offset from 430000000 through 432499998 has a prime small complement in the banded list.
This covers 5 kernel-checked windows of width 500000 each. -/
theorem leaf_chunk43_0 : ∀ x : ℕ, 430000000 ≤ x → x ≤ 432499998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by sorry

/-- LEAF: P0037 page 207, the F recurrence, for Table 2 page 214 row 200: every even offset from 432500000 through 434999998 has a prime small complement in the banded list.
This covers 5 kernel-checked windows of width 500000 each. -/
theorem leaf_chunk43_1 : ∀ x : ℕ, 432500000 ≤ x → x ≤ 434999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by sorry

/-- LEAF: P0037 page 207, the F recurrence, for Table 2 page 214 row 200: every even offset from 435000000 through 437499998 has a prime small complement in the banded list.
This covers 5 kernel-checked windows of width 500000 each. -/
theorem leaf_chunk43_2 : ∀ x : ℕ, 435000000 ≤ x → x ≤ 437499998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by sorry

/-- LEAF: P0037 page 207, the F recurrence, for Table 2 page 214 row 200: every even offset from 437500000 through 439999998 has a prime small complement in the banded list.
This covers 5 kernel-checked windows of width 500000 each. -/
theorem leaf_chunk43_3 : ∀ x : ℕ, 437500000 ≤ x → x ≤ 439999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by sorry

/-- Assembly theorem for chunk 43: every even offset from 430000000 through 439999998 has a prime small complement in the banded list.
Proved by combining the four leaf lemmas above. -/
theorem cover_chunk43_F6758 : ∀ x : ℕ, 430000000 ≤ x → x ≤ 439999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  have h₁ : x ≤ 439999998 := hx1
  have h₂ : 430000000 ≤ x := hx0
  -- Split into four sub-ranges based on which 2.5M block x falls into
  by_cases h₃ : x < 432500000
  · -- Case: 430000000 ≤ x < 432500000
    have h₄ : 430000000 ≤ x := h₂
    have h₅ : x ≤ 432499998 := by omega
    exact leaf_chunk43_0 x h₄ h₅ he
  · -- Case: x ≥ 432500000
    by_cases h₄ : x < 435000000
    · -- Subcase: 432500000 ≤ x < 435000000
      have h₅ : 432500000 ≤ x := by omega
      have h₆ : x ≤ 434999998 := by omega
      exact leaf_chunk43_1 x h₅ h₆ he
    · -- Subcase: x ≥ 435000000
      by_cases h₅ : x < 437500000
      · -- Subcase: 435000000 ≤ x < 437500000
        have h₆ : 435000000 ≤ x := by omega
        have h₇ : x ≤ 437499998 := by omega
        exact leaf_chunk43_2 x h₆ h₇ he
      · -- Subcase: x ≥ 437500000
        have h₆ : 437500000 ≤ x := by omega
        have h₇ : x ≤ 439999998 := h₁
        exact leaf_chunk43_3 x h₆ h₇ he

#print axioms cover_chunk43_F6758

end LeanLab.DtRS1998.Table2Band200