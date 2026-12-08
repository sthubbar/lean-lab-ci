/-
Split of `cover_chunk64` from `Table2Band200Leaves.lean` into four quarter-domain coverage leaves for FREE-nv-2 task6798.
AI wrote the Lean code. Binary Goldbach is open.
-/
import LeanLab.DtRS1998.Table2Band200Leaves
import LeanLab.task6881.Chunk64Windows

namespace LeanLab.DtRS1998.Table2Band200

open LeanLab LeanLab.DtRS1998.DQ3

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false

/-- PROVED 2026-12-08 from task6881/Chunk64Windows.lean `chunk64_q1_windows`, formerly a LEAF: First quarter of chunk 64: every even offset from 640000000 through 642499998 has a prime small complement in the banded list. This is a quarter of the cover_chunk64 domain, hence strictly easier than the full statement. -/
theorem leaf_chunk64_q1 : ∀ x : ℕ, 640000000 ≤ x → x ≤ 642499998 → 2 ∣ x → ∃ d ∈ offsets, (x + d).Prime := chunk64_q1_windows

/-- PROVED 2026-12-08 from task6881/Chunk64Windows.lean `chunk64_q2_windows`, formerly a LEAF: Second quarter of chunk 64: every even offset from 642500000 through 644999998 has a prime small complement in the banded list. This is a quarter of the cover_chunk64 domain, hence strictly easier than the full statement. -/
theorem leaf_chunk64_q2 : ∀ x : ℕ, 642500000 ≤ x → x ≤ 644999998 → 2 ∣ x → ∃ d ∈ offsets, (x + d).Prime := chunk64_q2_windows

/-- PROVED 2026-12-08 from task6881/Chunk64Windows.lean `chunk64_q3_windows`, formerly a LEAF: Third quarter of chunk 64: every even offset from 645000000 through 647499998 has a prime small complement in the banded list. This is a quarter of the cover_chunk64 domain, hence strictly easier than the full statement. -/
theorem leaf_chunk64_q3 : ∀ x : ℕ, 645000000 ≤ x → x ≤ 647499998 → 2 ∣ x → ∃ d ∈ offsets, (x + d).Prime := chunk64_q3_windows

/-- PROVED 2026-12-08 from task6881/Chunk64Windows.lean `chunk64_q4_windows`, formerly a LEAF: Fourth quarter of chunk 64: every even offset from 647500000 through 649999998 has a prime small complement in the banded list. This is a quarter of the cover_chunk64 domain, hence strictly easier than the full statement. -/
theorem leaf_chunk64_q4 : ∀ x : ℕ, 647500000 ≤ x → x ≤ 649999998 → 2 ∣ x → ∃ d ∈ offsets, (x + d).Prime := chunk64_q4_windows

/-- Assembly of the split of cover_chunk64: the four quarter-domain leaves cover the whole range by case splits on whether x is below each quarter boundary, and each leaf is applied with its own range hypotheses. No sorry appears in the assembly. -/
theorem cover_chunk64_F6798 : ∀ x : ℕ, 640000000 ≤ x → x ≤ 649999998 → 2 ∣ x → ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  have h₁ : x ≤ 642499998 ∨ 642500000 ≤ x := by
    by_cases h₂ : x ≤ 642499998
    · exact Or.inl h₂
    · have h₃ : 642499999 ≤ x := by omega
      have h₄ : 642500000 ≤ x := by
        by_contra h₄
        have h₅ : x ≤ 642499999 := by omega
        have h₆ : x = 642499999 := by omega
        rw [h₆] at he
        norm_num at he
        <;> omega
      exact Or.inr h₄
  cases h₁ with
  | inl h₁ =>
    -- First quarter: 640000000 ≤ x ≤ 642499998
    exact leaf_chunk64_q1 x hx0 (by omega) he
  | inr h₁ =>
    -- x ≥ 642500000, now split at 645000000
    have h₂ : x ≤ 644999998 ∨ 645000000 ≤ x := by
      by_cases h₃ : x ≤ 644999998
      · exact Or.inl h₃
      · have h₄ : 644999999 ≤ x := by omega
        have h₅ : 645000000 ≤ x := by
          by_contra h₅
          have h₆ : x ≤ 644999999 := by omega
          have h₇ : x = 644999999 := by omega
          rw [h₇] at he
          norm_num at he
          <;> omega
        exact Or.inr h₅
    cases h₂ with
    | inl h₂ =>
      -- Second quarter: 642500000 ≤ x ≤ 644999998
      exact leaf_chunk64_q2 x h₁ (by omega) he
    | inr h₂ =>
      -- x ≥ 645000000, now split at 647500000
      have h₃ : x ≤ 647499998 ∨ 647500000 ≤ x := by
        by_cases h₄ : x ≤ 647499998
        · exact Or.inl h₄
        · have h₅ : 647499999 ≤ x := by omega
          have h₆ : 647500000 ≤ x := by
            by_contra h₆
            have h₇ : x ≤ 647499999 := by omega
            have h₈ : x = 647499999 := by omega
            rw [h₈] at he
            norm_num at he
            <;> omega
          exact Or.inr h₆
      cases h₃ with
      | inl h₃ =>
        -- Third quarter: 645000000 ≤ x ≤ 647499998
        exact leaf_chunk64_q3 x h₂ (by omega) he
      | inr h₃ =>
        -- Fourth quarter: 647500000 ≤ x ≤ 649999998
        exact leaf_chunk64_q4 x h₃ hx1 he

#print axioms cover_chunk64_F6798

end LeanLab.DtRS1998.Table2Band200