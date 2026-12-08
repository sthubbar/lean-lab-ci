/-
Decomposition of cover_chunk90 for Table 2 row 200, banded list, FREE-or-1 task6829.
P0037, Deshouillers, te Riele and Saouter 1998, Section 2 page 207 and Table 2
page 214, row log10 B = 200.
AI wrote the Lean code. Binary Goldbach is open.
-/
import LeanLab.DtRS1998.Table2Band200Leaves
import LeanLab.DtRS1998.Table2Band200Data

namespace LeanLab.DtRS1998.Table2Band200

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false

/-- LEAF: covers the first quarter of chunk 90, even offsets 900000000 through 902499998.
This is 5 kernel-checked windows of 500000 each. -/
theorem cover_chunk90_leaf0 : ∀ x : ℕ, 900000000 ≤ x → x ≤ 902499998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hlo hhi he
  generalize hk : x / 500000 = k
  have h1 : 1800 ≤ k := by omega
  have h2 : k ≤ 1804 := by omega
  interval_cases k
  · exact Certificate294.offset_window (x0 := 900000000) (x1 := 900499998) (lo := 900000189) (W := 899349)
      (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
      (by decide +kernel) (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))
  · exact Certificate294.offset_window (x0 := 900500000) (x1 := 900999998) (lo := 900500189) (W := 899349)
      (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
      (by decide +kernel) (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))
  · exact Certificate294.offset_window (x0 := 901000000) (x1 := 901499998) (lo := 901000189) (W := 899349)
      (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
      (by decide +kernel) (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))
  · exact Certificate294.offset_window (x0 := 901500000) (x1 := 901999998) (lo := 901500189) (W := 899349)
      (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
      (by decide +kernel) (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))
  · exact Certificate294.offset_window (x0 := 902000000) (x1 := 902499998) (lo := 902000189) (W := 899349)
      (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
      (by decide +kernel) (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))

/-- LEAF: covers the second quarter of chunk 90, even offsets 902500000 through 904999998.
This is 5 kernel-checked windows of 500000 each. -/
theorem cover_chunk90_leaf1 : ∀ x : ℕ, 902500000 ≤ x → x ≤ 904999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hlo hhi he
  generalize hk : x / 500000 = k
  have h1 : 1805 ≤ k := by omega
  have h2 : k ≤ 1809 := by omega
  interval_cases k
  · exact Certificate294.offset_window (x0 := 902500000) (x1 := 902999998) (lo := 902500189) (W := 899349)
      (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
      (by decide +kernel) (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))
  · exact Certificate294.offset_window (x0 := 903000000) (x1 := 903499998) (lo := 903000189) (W := 899349)
      (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
      (by decide +kernel) (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))
  · exact Certificate294.offset_window (x0 := 903500000) (x1 := 903999998) (lo := 903500189) (W := 899349)
      (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
      (by decide +kernel) (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))
  · exact Certificate294.offset_window (x0 := 904000000) (x1 := 904499998) (lo := 904000189) (W := 899349)
      (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
      (by decide +kernel) (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))
  · exact Certificate294.offset_window (x0 := 904500000) (x1 := 904999998) (lo := 904500189) (W := 899349)
      (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
      (by decide +kernel) (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))

/-- LEAF: covers the third quarter of chunk 90, even offsets 905000000 through 907499998.
This is 5 kernel-checked windows of 500000 each. -/
theorem cover_chunk90_leaf2 : ∀ x : ℕ, 905000000 ≤ x → x ≤ 907499998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hlo hhi he
  generalize hk : x / 500000 = k
  have h1 : 1810 ≤ k := by omega
  have h2 : k ≤ 1814 := by omega
  interval_cases k
  · exact Certificate294.offset_window (x0 := 905000000) (x1 := 905499998) (lo := 905000189) (W := 899349)
      (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
      (by decide +kernel) (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))
  · exact Certificate294.offset_window (x0 := 905500000) (x1 := 905999998) (lo := 905500189) (W := 899349)
      (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
      (by decide +kernel) (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))
  · exact Certificate294.offset_window (x0 := 906000000) (x1 := 906499998) (lo := 906000189) (W := 899349)
      (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
      (by decide +kernel) (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))
  · exact Certificate294.offset_window (x0 := 906500000) (x1 := 906999998) (lo := 906500189) (W := 899349)
      (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
      (by decide +kernel) (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))
  · exact Certificate294.offset_window (x0 := 907000000) (x1 := 907499998) (lo := 907000189) (W := 899349)
      (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
      (by decide +kernel) (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))

/-- LEAF: covers the fourth quarter of chunk 90, even offsets 907500000 through 909999998.
This is 5 kernel-checked windows of 500000 each. -/
theorem cover_chunk90_leaf3 : ∀ x : ℕ, 907500000 ≤ x → x ≤ 909999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hlo hhi he
  generalize hk : x / 500000 = k
  have h1 : 1815 ≤ k := by omega
  have h2 : k ≤ 1819 := by omega
  interval_cases k
  · exact Certificate294.offset_window (x0 := 907500000) (x1 := 907999998) (lo := 907500189) (W := 899349)
      (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
      (by decide +kernel) (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))
  · exact Certificate294.offset_window (x0 := 908000000) (x1 := 908499998) (lo := 908000189) (W := 899349)
      (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
      (by decide +kernel) (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))
  · exact Certificate294.offset_window (x0 := 908500000) (x1 := 908999998) (lo := 908500189) (W := 899349)
      (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
      (by decide +kernel) (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))
  · exact Certificate294.offset_window (x0 := 909000000) (x1 := 909499998) (lo := 909000189) (W := 899349)
      (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
      (by decide +kernel) (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))
  · exact Certificate294.offset_window (x0 := 909500000) (x1 := 909999998) (lo := 909500189) (W := 899349)
      (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
      (by decide +kernel) (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))

/-- Assembly theorem for cover_chunk90: every even offset from 900000000 through 909999998
has a prime small complement in the banded list. Union of the four leaf quarters. -/
theorem cover_chunk90_F6829 : ∀ x : ℕ, 900000000 ≤ x → x ≤ 909999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  have h₁ : x ≤ 902499998 ∨ 902500000 ≤ x := by omega
  cases h₁ with
  | inl h₁ =>
    -- First quarter: 900000000 ≤ x ≤ 902499998
    have h₂ : ∃ d ∈ offsets, (x + d).Prime := cover_chunk90_leaf0 x hx0 h₁ he
    exact h₂
  | inr h₁ =>
    have h₂ : x ≤ 904999998 ∨ 905000000 ≤ x := by omega
    cases h₂ with
    | inl h₂ =>
      -- Second quarter: 902500000 ≤ x ≤ 904999998
      have h₃ : ∃ d ∈ offsets, (x + d).Prime := cover_chunk90_leaf1 x h₁ h₂ he
      exact h₃
    | inr h₂ =>
      have h₃ : x ≤ 907499998 ∨ 907500000 ≤ x := by omega
      cases h₃ with
      | inl h₃ =>
        -- Third quarter: 905000000 ≤ x ≤ 907499998
        have h₄ : ∃ d ∈ offsets, (x + d).Prime := cover_chunk90_leaf2 x h₂ h₃ he
        exact h₄
      | inr h₃ =>
        -- Fourth quarter: 907500000 ≤ x ≤ 909999998
        have h₄ : ∃ d ∈ offsets, (x + d).Prime := cover_chunk90_leaf3 x h₃ hx1 he
        exact h₄

end LeanLab.DtRS1998.Table2Band200