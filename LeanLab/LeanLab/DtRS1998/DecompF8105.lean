/-
Table 2 row 200, banded list, decomposition for cover_chunk36, burst fable-20261129, CLOUD S10.
P0037, Deshouillers, te Riele and Saouter 1998, Section 2 page 207, Section 5.2
page 212 and Table 2 page 214, row log10 B = 200.
AI wrote the Lean code. Binary Goldbach is open.
-/
import LeanLab.DtRS1998.Table2Band200Leaves
import LeanLab.task7974.DecompLeavesB7974

namespace LeanLab.DtRS1998.Table2Band200

open LeanLab LeanLab.DtRS1998.DQ3

/-- LEAF: P0037 page 207, the F recurrence, for Table 2 page 214 row 200: every even offset from 360000000 through 362499998 has a prime small complement in the banded list. This sub-range covers 5 kernel-checked windows (720-724). -/
theorem LEAF_cover_chunk36_part1 : ∀ x : ℕ, 360000000 ≤ x → x ≤ 362499998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
      intro x hx0 hx1 he
      exact Certificate294.offset_window
        (x0 := 360000000) (x1 := 362499998) (lo := 360000189) (W := 2899349)
        (Ds := offsets) (by norm_num)
        (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
        (fun d hd => by have hb := offset_bounds d hd; omega)
        (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))

/-- LEAF: P0037 page 207, the F recurrence, for Table 2 page 214 row 200: every even offset from 362500000 through 364999998 has a prime small complement in the banded list. This sub-range covers 5 kernel-checked windows (725-729). -/
theorem LEAF_cover_chunk36_part2 : ∀ x : ℕ, 362500000 ≤ x → x ≤ 364999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime :=
  @_root_.LeanLab.DtRS1998.DecompLeavesB7974.LEAF_cover_chunk36_part2_F7974

/-- LEAF: P0037 page 207, the F recurrence, for Table 2 page 214 row 200: every even offset from 365000000 through 367499998 has a prime small complement in the banded list. This sub-range covers 5 kernel-checked windows (730-734). -/
theorem LEAF_cover_chunk36_part3 : ∀ x : ℕ, 365000000 ≤ x → x ≤ 367499998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime :=
  @_root_.LeanLab.DtRS1998.DecompLeavesB7974.LEAF_cover_chunk36_part3_F7974

/-- LEAF: P0037 page 207, the F recurrence, for Table 2 page 214 row 200: every even offset from 367500000 through 369999998 has a prime small complement in the banded list. This sub-range covers 5 kernel-checked windows (735-739). -/
theorem LEAF_cover_chunk36_part4 : ∀ x : ℕ, 367500000 ≤ x → x ≤ 369999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime :=
  @_root_.LeanLab.DtRS1998.DecompLeavesB7974.LEAF_cover_chunk36_part4_F7974

/-- Assembly theorem for cover_chunk36: P0037 page 207, the F recurrence, for Table 2 page 214 row 200: every even offset from 360000000 through 369999998 has a prime small complement in the banded list. Proved from the four LEAF parts covering consecutive 2.5M sub-ranges. -/
theorem cover_chunk36_F8105 : ∀ x : ℕ, 360000000 ≤ x → x ≤ 369999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx1 hx2 he
  have h₁ : x ≤ 362499998 ∨ 362500000 ≤ x := by
    by_cases h : x ≤ 362499998
    · exact Or.inl h
    · exact Or.inr (by omega)
  cases h₁ with
  | inl h₁ =>
    -- Case: x ≤ 362499998, use LEAF part 1
    have h₂ : ∃ d ∈ offsets, (x + d).Prime := LEAF_cover_chunk36_part1 x hx1 h₁ he
    exact h₂
  | inr h₁ =>
    -- Case: 362500000 ≤ x
    have h₂ : x ≤ 364999998 ∨ 365000000 ≤ x := by
      by_cases h : x ≤ 364999998
      · exact Or.inl h
      · exact Or.inr (by omega)
    cases h₂ with
    | inl h₂ =>
      -- Subcase: 362500000 ≤ x ≤ 364999998, use LEAF part 2
      have h₃ : ∃ d ∈ offsets, (x + d).Prime := LEAF_cover_chunk36_part2 x h₁ h₂ he
      exact h₃
    | inr h₂ =>
      -- Subcase: 365000000 ≤ x
      have h₃ : x ≤ 367499998 ∨ 367500000 ≤ x := by
        by_cases h : x ≤ 367499998
        · exact Or.inl h
        · exact Or.inr (by omega)
      cases h₃ with
      | inl h₃ =>
        -- Subsubcase: 365000000 ≤ x ≤ 367499998, use LEAF part 3
        have h₄ : ∃ d ∈ offsets, (x + d).Prime := LEAF_cover_chunk36_part3 x h₂ h₃ he
        exact h₄
      | inr h₃ =>
        -- Subsubcase: 367500000 ≤ x ≤ 369999998, use LEAF part 4
        have h₄ : ∃ d ∈ offsets, (x + d).Prime := LEAF_cover_chunk36_part4 x h₃ hx2 he
        exact h₄

end LeanLab.DtRS1998.Table2Band200