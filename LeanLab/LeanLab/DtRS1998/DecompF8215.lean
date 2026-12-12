/-
SPLIT of cover_chunk96 for FREE-nv-13 task8215.
AI wrote this Lean code. Binary Goldbach is open.

The target theorem cover_chunk96 in Table2Band200Leaves asks for a proof that every
even offset from 960000000 through 969999998 has a prime small complement in the
banded list. This is 9999998 range (roughly 10 million), which is proved by 20
kernel-checked windows of 500000 each.

This file splits the index domain into five consecutive blocks, each covering
2 million (4 windows), so each leaf is strictly easier than the target.
-/
import LeanLab.DtRS1998.Table2Band200Leaves

namespace LeanLab.DtRS1998.DecompF8215

open LeanLab LeanLab.DtRS1998.Table2Band200

/-- LEAF: First sub-block of cover_chunk96: even offsets 960000000 through
961999998 (windows 960 to 963). This is a finite check on 2 million range,
one quarter of the chunk, hence strictly easier than the target. -/
theorem leaf_chunk96_block0 :
    ∀ x : ℕ, 960000000 ≤ x → x ≤ 961999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  sorry

/-- LEAF: Second sub-block of cover_chunk96: even offsets 962000000 through
963999998 (windows 964 to 967). This is a finite check on 2 million range,
one quarter of the chunk, hence strictly easier than the target. -/
theorem leaf_chunk96_block1 :
    ∀ x : ℕ, 962000000 ≤ x → x ≤ 963999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  sorry

/-- LEAF: Third sub-block of cover_chunk96: even offsets 964000000 through
965999998 (windows 968 to 971). This is a finite check on 2 million range,
one quarter of the chunk, hence strictly easier than the target. -/
theorem leaf_chunk96_block2 :
    ∀ x : ℕ, 964000000 ≤ x → x ≤ 965999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  sorry

/-- LEAF: Fourth sub-block of cover_chunk96: even offsets 966000000 through
967999998 (windows 972 to 975). This is a finite check on 2 million range,
one quarter of the chunk, hence strictly easier than the target. -/
theorem leaf_chunk96_block3 :
    ∀ x : ℕ, 966000000 ≤ x → x ≤ 967999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  sorry

/-- LEAF: Fifth sub-block of cover_chunk96: even offsets 968000000 through
969999998 (windows 976 to 979). This is a finite check on 2 million range,
one quarter of the chunk, hence strictly easier than the target. -/
theorem leaf_chunk96_block4 :
    ∀ x : ℕ, 968000000 ≤ x → x ≤ 969999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  sorry

/-- The cover_chunk96 assembly: proved from the five sub-block leaves. The
assembly does a case split on which sub-block x falls in and calls the
corresponding leaf. No sorry of its own. -/
theorem cover_chunk96_F8215 : ∀ x : ℕ, 960000000 ≤ x → x ≤ 969999998 → 2 ∣ x → ∃ d ∈ offsets, (x + d).Prime := by
  intro x hlo hhi he
  have h : x ≤ 969999998 := hhi
  have h₀ : 960000000 ≤ x := hlo
  -- Split into the five sub-blocks
  by_cases h₁ : x < 962000000
  · -- Block 0: 960000000 ≤ x < 962000000, so x ≤ 961999999
    have h₂ : x ≤ 961999998 := by
      by_contra h₃
      have h₄ : x ≥ 961999999 := by omega
      have h₅ : x < 962000000 := h₁
      omega
    exact leaf_chunk96_block0 x h₀ h₂ he
  · -- x ≥ 962000000
    by_cases h₂ : x < 964000000
    · -- Block 1: 962000000 ≤ x < 964000000, so x ≤ 963999999
      have h₃ : x ≤ 963999998 := by
        by_contra h₄
        have h₅ : x ≥ 963999999 := by omega
        have h₆ : x < 964000000 := h₂
        omega
      exact leaf_chunk96_block1 x (by omega) h₃ he
    · -- x ≥ 964000000
      by_cases h₃ : x < 966000000
      · -- Block 2: 964000000 ≤ x < 966000000, so x ≤ 965999999
        have h₄ : x ≤ 965999998 := by
          by_contra h₅
          have h₆ : x ≥ 965999999 := by omega
          have h₇ : x < 966000000 := h₃
          omega
        exact leaf_chunk96_block2 x (by omega) h₄ he
      · -- x ≥ 966000000
        by_cases h₄ : x < 968000000
        · -- Block 3: 966000000 ≤ x < 968000000, so x ≤ 967999999
          have h₅ : x ≤ 967999998 := by
            by_contra h₆
            have h₇ : x ≥ 967999999 := by omega
            have h₈ : x < 968000000 := h₄
            omega
          exact leaf_chunk96_block3 x (by omega) h₅ he
        · -- Block 4: 968000000 ≤ x ≤ 969999998
          have h₅ : 968000000 ≤ x := by omega
          have h₆ : x ≤ 969999998 := hhi
          exact leaf_chunk96_block4 x h₅ h₆ he

#print axioms cover_chunk96_F8215

end LeanLab.DtRS1998.DecompF8215