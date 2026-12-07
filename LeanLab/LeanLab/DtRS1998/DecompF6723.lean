/-
Split of `cover_chunk25` from `Table2Band200Leaves.lean` into two half-domain coverage leaves for FREE-nv-4 task6723.
AI wrote the Lean code. Binary Goldbach is open.
-/
import LeanLab.DtRS1998.Table2Band200Leaves

namespace LeanLab.DtRS1998.Table2Band200

open LeanLab LeanLab.DtRS1998.DQ3

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false

/-- LEAF: First half of chunk 25: every even offset from 250000000 through 254999998 has a prime small complement in the banded list. This is half of the cover_chunk25 domain, hence strictly easier than the full statement. -/
theorem leaf_chunk25_first_half : ∀ x : ℕ, 250000000 ≤ x → x ≤ 254999998 → 2 ∣ x → ∃ d ∈ offsets, (x + d).Prime := by sorry

/-- LEAF: Second half of chunk 25: every even offset from 255000000 through 259999998 has a prime small complement in the banded list. This is half of the cover_chunk25 domain, hence strictly easier than the full statement. -/
theorem leaf_chunk25_second_half : ∀ x : ℕ, 255000000 ≤ x → x ≤ 259999998 → 2 ∣ x → ∃ d ∈ offsets, (x + d).Prime := by sorry

/-- Assembly of the split of cover_chunk25: the two half-domain leaves cover the whole range by a single case split on whether x is below the midpoint, and each leaf is applied with its own range hypotheses. No sorry appears in the assembly. -/
theorem cover_chunk25_F6723 : ∀ x : ℕ, 250000000 ≤ x → x ≤ 259999998 → 2 ∣ x → ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  have h : x ≤ 254999998 ∨ 255000000 ≤ x := by
    by_cases h₂ : x ≤ 254999998
    · exact Or.inl h₂
    · have h₃ : 254999999 ≤ x := by omega
      have h₄ : 255000000 ≤ x := by
        by_contra h₄
        have h₅ : x ≤ 254999999 := by omega
        have h₆ : x = 254999999 := by omega
        rw [h₆] at he
        norm_num at he
        <;> omega
      exact Or.inr h₄
  cases h with
  | inl h =>
    exact leaf_chunk25_first_half x hx0 (by omega) he
  | inr h =>
    exact leaf_chunk25_second_half x h hx1 he

#print axioms cover_chunk25_F6723

end LeanLab.DtRS1998.Table2Band200
