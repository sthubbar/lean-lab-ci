/-
Decomposition of `leaf_chunk50_1` from `DecompF6769.lean` into four
consecutive half-million coverage leaves for FREE-nv-9 task6872.

AI wrote the Lean code. Binary Goldbach is open.
-/
import LeanLab.DtRS1998.DecompF6769

namespace LeanLab.DtRS1998.Table2Band200

open LeanLab LeanLab.DtRS1998.DQ3

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false

/-- LEAF: First quarter of the target range 502000000–503999998.
Uses the kernel-checked window covering even offsets 502000000 through 502499998
to show that every even number has a prime small complement in the banded list. -/
theorem leaf_chunk50_1_a : ∀ x : ℕ, 502000000 ≤ x → x ≤ 502499998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  sorry

/-- LEAF: Second quarter of the target range 502000000–503999998.
Uses the kernel-checked window covering even offsets 502500000 through 502999998
to show that every even number has a prime small complement in the banded list. -/
theorem leaf_chunk50_1_b : ∀ x : ℕ, 502500000 ≤ x → x ≤ 502999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  sorry

/-- LEAF: Third quarter of the target range 502000000–503999998.
Uses the kernel-checked window covering even offsets 503000000 through 503499998
to show that every even number has a prime small complement in the banded list. -/
theorem leaf_chunk50_1_c : ∀ x : ℕ, 503000000 ≤ x → x ≤ 503499998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  sorry

/-- LEAF: Fourth quarter of the target range 502000000–503999998.
Uses the kernel-checked window covering even offsets 503500000 through 503999998
to show that every even number has a prime small complement in the banded list. -/
theorem leaf_chunk50_1_d : ∀ x : ℕ, 503500000 ≤ x → x ≤ 503999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  sorry

/-- Assembly of the split of `leaf_chunk50_1`: the four quarter-range leaves
cover the whole interval 502000000–503999998 by range case splits.
The statement is character-for-character the same as `leaf_chunk50_1` in `DecompF6769.lean`.
No sorry appears in the assembly. -/
theorem leaf_chunk50_1_F6872 : ∀ x : ℕ, 502000000 ≤ x → x ≤ 503999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  by_cases h1 : x ≤ 502499998
  · -- Case: 502000000 ≤ x ≤ 502499998
    exact leaf_chunk50_1_a x hx0 h1 he
  · by_cases h2 : x ≤ 502999998
    · -- Case: 502500000 ≤ x ≤ 502999998
      have h3 : 502500000 ≤ x := by
        by_contra h3
        have h4 : x ≤ 502499999 := by omega
        have h5 : x ≤ 502499998 := by
          by_contra h5
          have h6 : x = 502499999 := by omega
          rw [h6] at he
          norm_num at he
          <;> omega
        omega
      exact leaf_chunk50_1_b x h3 h2 he
    · by_cases h3 : x ≤ 503499998
      · -- Case: 503000000 ≤ x ≤ 503499998
        have h4 : 503000000 ≤ x := by
          by_contra h4
          have h5 : x ≤ 502999999 := by omega
          have h6 : x ≤ 502999998 := by
            by_contra h6
            have h7 : x = 502999999 := by omega
            rw [h7] at he
            norm_num at he
            <;> omega
          omega
        exact leaf_chunk50_1_c x h4 h3 he
      · -- Case: 503500000 ≤ x ≤ 503999998
        have h4 : 503500000 ≤ x := by
          by_contra h4
          have h5 : x ≤ 503499999 := by omega
          have h6 : x ≤ 503499998 := by
            by_contra h6
            have h7 : x = 503499999 := by omega
            rw [h7] at he
            norm_num at he
            <;> omega
          omega
        exact leaf_chunk50_1_d x h4 hx1 he

end LeanLab.DtRS1998.Table2Band200