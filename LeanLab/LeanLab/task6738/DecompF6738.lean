/-
Decomposition of cover_chunk39 for FREE-nv-11 task6738.
P0037, Deshouillers, te Riele and Saouter 1998, Section 2 page 207, Table 2
page 214, row log10 B = 200.
AI wrote the Lean code. Binary Goldbach is open.
-/
import LeanLab.DtRS1998.Table2Band200Leaves

namespace LeanLab.DtRS1998.Table2Band200

open LeanLab LeanLab.DtRS1998.DQ3

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false

/-- LEAF: P0037 page 207, the F recurrence, for Table 2 page 214 row 200: every even offset from 390000000 through 392499998 has a prime small complement in the banded list.
EASY. 5 windows (780-784) as in Table2Band200Windows0.lean, each one kernel check. -/
theorem cover_chunk39_part0 : ∀ x : ℕ, 390000000 ≤ x → x ≤ 392499998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by sorry

/-- LEAF: P0037 page 207, the F recurrence, for Table 2 page 214 row 200: every even offset from 392500000 through 394999998 has a prime small complement in the banded list.
EASY. 5 windows (785-789) as in Table2Band200Windows0.lean, each one kernel check. -/
theorem cover_chunk39_part1 : ∀ x : ℕ, 392500000 ≤ x → x ≤ 394999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
      intro x hx0 hx1 he
      generalize hk : x / 500000 = k
      have h1 : 785 ≤ k := by omega
      have h2 : k ≤ 789 := by omega
      interval_cases k
      · exact Certificate294.offset_window (x0 := 392500000) (x1 := 392999998) (lo := 392500189) (W := 899349)
          (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
          (by decide +kernel) (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))
      · exact Certificate294.offset_window (x0 := 393000000) (x1 := 393499998) (lo := 393000189) (W := 899349)
          (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
          (by decide +kernel) (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))
      · exact Certificate294.offset_window (x0 := 393500000) (x1 := 393999998) (lo := 393500189) (W := 899349)
          (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
          (by decide +kernel) (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))
      · exact Certificate294.offset_window (x0 := 394000000) (x1 := 394499998) (lo := 394000189) (W := 899349)
          (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
          (by decide +kernel) (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))
      · exact Certificate294.offset_window (x0 := 394500000) (x1 := 394999998) (lo := 394500189) (W := 899349)
          (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
          (by decide +kernel) (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))

/-- LEAF: P0037 page 207, the F recurrence, for Table 2 page 214 row 200: every even offset from 395000000 through 397499998 has a prime small complement in the banded list.
EASY. 5 windows (790-794) as in Table2Band200Windows0.lean, each one kernel check. -/
theorem cover_chunk39_part2 : ∀ x : ℕ, 395000000 ≤ x → x ≤ 397499998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by sorry

/-- LEAF: P0037 page 207, the F recurrence, for Table 2 page 214 row 200: every even offset from 397500000 through 399999998 has a prime small complement in the banded list.
EASY. 5 windows (795-799) as in Table2Band200Windows0.lean, each one kernel check. -/
theorem cover_chunk39_part3 : ∀ x : ℕ, 397500000 ≤ x → x ≤ 399999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by sorry

/-- P0037 page 207, the F recurrence, for Table 2 page 214 row 200: every even offset from 390000000 through 399999998 has a prime small complement in the banded list.
Assembly proved from the four LEAF lemmas above, with no gap left. -/
theorem cover_chunk39_F6738 : ∀ x : ℕ, 390000000 ≤ x → x ≤ 399999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  have h : x ≤ 392499998 ∨ 392500000 ≤ x := by omega
  cases h with
  | inl h =>
    -- Case: x ≤ 392499998
    have h₂ : x ≤ 392499998 := h
    exact cover_chunk39_part0 x hx0 h₂ he
  | inr h =>
    -- Case: 392500000 ≤ x
    have h₂ : 392500000 ≤ x := h
    have h₃ : x ≤ 394999998 ∨ 395000000 ≤ x := by omega
    cases h₃ with
    | inl h₃ =>
      -- Subcase: x ≤ 394999998
      have h₄ : x ≤ 394999998 := h₃
      exact cover_chunk39_part1 x h₂ h₄ he
    | inr h₃ =>
      -- Subcase: 395000000 ≤ x
      have h₄ : 395000000 ≤ x := h₃
      have h₅ : x ≤ 397499998 ∨ 397500000 ≤ x := by omega
      cases h₅ with
      | inl h₅ =>
        -- Subsubcase: x ≤ 397499998
        have h₆ : x ≤ 397499998 := h₅
        exact cover_chunk39_part2 x h₄ h₆ he
      | inr h₅ =>
        -- Subsubcase: 397500000 ≤ x
        have h₆ : 397500000 ≤ x := h₅
        have h₇ : x ≤ 399999998 := hx1
        exact cover_chunk39_part3 x h₆ h₇ he

#print axioms cover_chunk39_F6738

end LeanLab.DtRS1998.Table2Band200