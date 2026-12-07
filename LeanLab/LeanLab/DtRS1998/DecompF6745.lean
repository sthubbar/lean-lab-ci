/-
SPLIT of cover_chunk42 for FREE-nv-4 task6745.
AI wrote this Lean code. Binary Goldbach is open.
The target theorem cover_chunk42 in Table2Band200 asks that every even x
in [420000000, 429999998] has a prime complement x + d with d ∈ offsets.

This file splits the x-domain into five consecutive blocks of 2,000,000 each:

  block one   420000000 ≤ x ≤ 421999998  (2,000,000 range, 4 windows)
  block two   422000000 ≤ x ≤ 423999998  (2,000,000 range, 4 windows)
  block three 424000000 ≤ x ≤ 425999998  (2,000,000 range, 4 windows)
  block four  426000000 ≤ x ≤ 427999998  (2,000,000 range, 4 windows)
  block five  428000000 ≤ x ≤ 429999998  (2,000,000 range, 4 windows)

Each leaf is a finite verification over one block, strictly easier than the
whole chunk. The assembly theorem combines the five blocks by case analysis.
-/
import LeanLab.DtRS1998.Table2Band200Leaves

namespace LeanLab.DtRS1998.DecompF6745

open LeanLab LeanLab.DtRS1998.Table2Band200

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false

/-- LEAF. Block one: every even x in [420000000, 421999998] has a prime
complement in the banded list. This covers the first 4 windows of chunk 42,
each window being a kernel-checked bitmap range of 500,000. -/
theorem leaf_block_one : ∀ x : ℕ, 420000000 ≤ x → x ≤ 421999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by sorry

/-- LEAF. Block two: every even x in [422000000, 423999998] has a prime
complement in the banded list. This covers the second 4 windows of chunk 42. -/
theorem leaf_block_two : ∀ x : ℕ, 422000000 ≤ x → x ≤ 423999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by sorry

/-- LEAF. Block three: every even x in [424000000, 425999998] has a prime
complement in the banded list. This covers the third 4 windows of chunk 42. -/
theorem leaf_block_three : ∀ x : ℕ, 424000000 ≤ x → x ≤ 425999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by sorry

/-- LEAF. Block four: every even x in [426000000, 427999998] has a prime
complement in the banded list. This covers the fourth 4 windows of chunk 42. -/
theorem leaf_block_four : ∀ x : ℕ, 426000000 ≤ x → x ≤ 427999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by sorry

/-- LEAF. Block five: every even x in [428000000, 429999998] has a prime
complement in the banded list. This covers the last 4 windows of chunk 42. -/
theorem leaf_block_five : ∀ x : ℕ, 428000000 ≤ x → x ≤ 429999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by sorry

/-- Assembly theorem: every even x in [420000000, 429999998] has a prime
complement in the banded list. Proved from the five block leaves by case
analysis on which 2,000,000 block x falls into. -/
theorem cover_chunk42_F6745 : ∀ x : ℕ, 420000000 ≤ x → x ≤ 429999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hlo hhi he
  have h : x ≤ 429999998 := hhi
  have h₁ : 420000000 ≤ x := hlo
  -- Split into the five 2,000,000 blocks
  by_cases h₂ : x < 422000000
  · -- Block one: 420000000 ≤ x < 422000000
    have h₃ : x ≤ 421999998 := by omega
    exact leaf_block_one x h₁ h₃ he
  · -- x ≥ 422000000
    have h₂' : 422000000 ≤ x := by omega
    by_cases h₃ : x < 424000000
    · -- Block two: 422000000 ≤ x < 424000000
      have h₄ : x ≤ 423999998 := by omega
      exact leaf_block_two x h₂' h₄ he
    · -- x ≥ 424000000
      have h₃' : 424000000 ≤ x := by omega
      by_cases h₄ : x < 426000000
      · -- Block three: 424000000 ≤ x < 426000000
        have h₅ : x ≤ 425999998 := by omega
        exact leaf_block_three x h₃' h₅ he
      · -- x ≥ 426000000
        have h₄' : 426000000 ≤ x := by omega
        by_cases h₅ : x < 428000000
        · -- Block four: 426000000 ≤ x < 428000000
          have h₆ : x ≤ 427999998 := by omega
          exact leaf_block_four x h₄' h₆ he
        · -- Block five: 428000000 ≤ x ≤ 429999998
          have h₅' : 428000000 ≤ x := by omega
          have h₆ : x ≤ 429999998 := h
          exact leaf_block_five x h₅' h₆ he

#print axioms cover_chunk42_F6745

end LeanLab.DtRS1998.DecompF6745