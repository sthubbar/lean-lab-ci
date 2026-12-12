/-
Decomposition of cover_chunk53 for Table 2 row 200, banded list.
FREE-nv-8 task8141, 2026-12-11.
P0037, Deshouillers, te Riele and Saouter 1998, Section 2 page 207 and Table 2
page 214, row log10 B = 200.
This file proves cover_chunk53 (530000000 ≤ x ≤ 539999998, even x)
by splitting into 5 leaves of 2M each (4 windows of 500K per leaf).
AI wrote the Lean code. Binary Goldbach is open.
-/
import LeanLab.DtRS1998.Table2Band200Leaves
import LeanLab.DtRS1998.Table2Band200Data
import LeanLab.DtRS1998.Certificate294

namespace LeanLab.DtRS1998.Table2Band200

open LeanLab LeanLab.DtRS1998.DQ3 LeanLab.DtRS1998.Certificate294

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false

/-- LEAF: P0037 page 207, the F recurrence, for Table 2 page 214 row 200:
every even offset from 530000000 through 531999998 has a prime small
complement in the banded list. This leaf covers 4 kernel-checked windows
of 500000 each (k = 1060 to 1063). -/
theorem leaf_530M_532M : ∀ x : ℕ, 530000000 ≤ x → x ≤ 531999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  have h₂ : x ≤ 530499998 ∨ 530500000 ≤ x := by omega
  cases h₂ with
  | inl h₂ =>
    -- x ∈ [530000000, 530499998]
    exact Certificate294.offset_window (x0 := 530000000) (x1 := 530499998) (lo := 530000189) (W := 899349)
      (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
      (by decide +kernel) (by decide +kernel) hx0 h₂ (Nat.dvd_sub he (by decide))
  | inr h₂ =>
    have h₃ : x ≤ 530999998 ∨ 531000000 ≤ x := by omega
    cases h₃ with
    | inl h₃ =>
      -- x ∈ [530500000, 530999998]
      exact Certificate294.offset_window (x0 := 530500000) (x1 := 530999998) (lo := 530500189) (W := 899349)
        (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
        (by decide +kernel) (by decide +kernel) h₂ h₃ (Nat.dvd_sub he (by decide))
    | inr h₃ =>
      have h₄ : x ≤ 531499998 ∨ 531500000 ≤ x := by omega
      cases h₄ with
      | inl h₄ =>
        -- x ∈ [531000000, 531499998]
        exact Certificate294.offset_window (x0 := 531000000) (x1 := 531499998) (lo := 531000189) (W := 899349)
          (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
          (by decide +kernel) (by decide +kernel) h₃ h₄ (Nat.dvd_sub he (by decide))
      | inr h₄ =>
        -- x ∈ [531500000, 531999998]
        exact Certificate294.offset_window (x0 := 531500000) (x1 := 531999998) (lo := 531500189) (W := 899349)
          (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
          (by decide +kernel) (by decide +kernel) h₄ hx1 (Nat.dvd_sub he (by decide))

/-- LEAF: P0037 page 207, the F recurrence, for Table 2 page 214 row 200:
every even offset from 532000000 through 533999998 has a prime small
complement in the banded list. This leaf covers 4 kernel-checked windows
of 500000 each (k = 1064 to 1067). -/
theorem leaf_532M_534M : ∀ x : ℕ, 532000000 ≤ x → x ≤ 533999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  have h₂ : x ≤ 532499998 ∨ 532500000 ≤ x := by omega
  cases h₂ with
  | inl h₂ =>
    -- x ∈ [532000000, 532499998]
    exact Certificate294.offset_window (x0 := 532000000) (x1 := 532499998) (lo := 532000189) (W := 899349)
      (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
      (by decide +kernel) (by decide +kernel) hx0 h₂ (Nat.dvd_sub he (by decide))
  | inr h₂ =>
    have h₃ : x ≤ 532999998 ∨ 533000000 ≤ x := by omega
    cases h₃ with
    | inl h₃ =>
      -- x ∈ [532500000, 532999998]
      exact Certificate294.offset_window (x0 := 532500000) (x1 := 532999998) (lo := 532500189) (W := 899349)
        (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
        (by decide +kernel) (by decide +kernel) h₂ h₃ (Nat.dvd_sub he (by decide))
    | inr h₃ =>
      have h₄ : x ≤ 533499998 ∨ 533500000 ≤ x := by omega
      cases h₄ with
      | inl h₄ =>
        -- x ∈ [533000000, 533499998]
        exact Certificate294.offset_window (x0 := 533000000) (x1 := 533499998) (lo := 533000189) (W := 899349)
          (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
          (by decide +kernel) (by decide +kernel) h₃ h₄ (Nat.dvd_sub he (by decide))
      | inr h₄ =>
        -- x ∈ [533500000, 533999998]
        exact Certificate294.offset_window (x0 := 533500000) (x1 := 533999998) (lo := 533500189) (W := 899349)
          (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
          (by decide +kernel) (by decide +kernel) h₄ hx1 (Nat.dvd_sub he (by decide))

/-- LEAF: P0037 page 207, the F recurrence, for Table 2 page 214 row 200:
every even offset from 534000000 through 535999998 has a prime small
complement in the banded list. This leaf covers 4 kernel-checked windows
of 500000 each (k = 1068 to 1071). -/
theorem leaf_534M_536M : ∀ x : ℕ, 534000000 ≤ x → x ≤ 535999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  have h₂ : x ≤ 534499998 ∨ 534500000 ≤ x := by omega
  cases h₂ with
  | inl h₂ =>
    -- x ∈ [534000000, 534499998]
    exact Certificate294.offset_window (x0 := 534000000) (x1 := 534499998) (lo := 534000189) (W := 899349)
      (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
      (by decide +kernel) (by decide +kernel) hx0 h₂ (Nat.dvd_sub he (by decide))
  | inr h₂ =>
    have h₃ : x ≤ 534999998 ∨ 535000000 ≤ x := by omega
    cases h₃ with
    | inl h₃ =>
      -- x ∈ [534500000, 534999998]
      exact Certificate294.offset_window (x0 := 534500000) (x1 := 534999998) (lo := 534500189) (W := 899349)
        (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
        (by decide +kernel) (by decide +kernel) h₂ h₃ (Nat.dvd_sub he (by decide))
    | inr h₃ =>
      have h₄ : x ≤ 535499998 ∨ 535500000 ≤ x := by omega
      cases h₄ with
      | inl h₄ =>
        -- x ∈ [535000000, 535499998]
        exact Certificate294.offset_window (x0 := 535000000) (x1 := 535499998) (lo := 535000189) (W := 899349)
          (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
          (by decide +kernel) (by decide +kernel) h₃ h₄ (Nat.dvd_sub he (by decide))
      | inr h₄ =>
        -- x ∈ [535500000, 535999998]
        exact Certificate294.offset_window (x0 := 535500000) (x1 := 535999998) (lo := 535500189) (W := 899349)
          (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
          (by decide +kernel) (by decide +kernel) h₄ hx1 (Nat.dvd_sub he (by decide))

/-- LEAF: P0037 page 207, the F recurrence, for Table 2 page 214 row 200:
every even offset from 536000000 through 537999998 has a prime small
complement in the banded list. This leaf covers 4 kernel-checked windows
of 500000 each (k = 1072 to 1075). -/
theorem leaf_536M_538M : ∀ x : ℕ, 536000000 ≤ x → x ≤ 537999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  have h₂ : x ≤ 536499998 ∨ 536500000 ≤ x := by omega
  cases h₂ with
  | inl h₂ =>
    -- x ∈ [536000000, 536499998]
    exact Certificate294.offset_window (x0 := 536000000) (x1 := 536499998) (lo := 536000189) (W := 899349)
      (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
      (by decide +kernel) (by decide +kernel) hx0 h₂ (Nat.dvd_sub he (by decide))
  | inr h₂ =>
    have h₃ : x ≤ 536999998 ∨ 537000000 ≤ x := by omega
    cases h₃ with
    | inl h₃ =>
      -- x ∈ [536500000, 536999998]
      exact Certificate294.offset_window (x0 := 536500000) (x1 := 536999998) (lo := 536500189) (W := 899349)
        (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
        (by decide +kernel) (by decide +kernel) h₂ h₃ (Nat.dvd_sub he (by decide))
    | inr h₃ =>
      have h₄ : x ≤ 537499998 ∨ 537500000 ≤ x := by omega
      cases h₄ with
      | inl h₄ =>
        -- x ∈ [537000000, 537499998]
        exact Certificate294.offset_window (x0 := 537000000) (x1 := 537499998) (lo := 537000189) (W := 899349)
          (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
          (by decide +kernel) (by decide +kernel) h₃ h₄ (Nat.dvd_sub he (by decide))
      | inr h₄ =>
        -- x ∈ [537500000, 537999998]
        exact Certificate294.offset_window (x0 := 537500000) (x1 := 537999998) (lo := 537500189) (W := 899349)
          (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
          (by decide +kernel) (by decide +kernel) h₄ hx1 (Nat.dvd_sub he (by decide))

/-- LEAF: P0037 page 207, the F recurrence, for Table 2 page 214 row 200:
every even offset from 538000000 through 539999998 has a prime small
complement in the banded list. This leaf covers 4 kernel-checked windows
of 500000 each (k = 1076 to 1079). -/
theorem leaf_538M_540M : ∀ x : ℕ, 538000000 ≤ x → x ≤ 539999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  have h₂ : x ≤ 538499998 ∨ 538500000 ≤ x := by omega
  cases h₂ with
  | inl h₂ =>
    -- x ∈ [538000000, 538499998]
    exact Certificate294.offset_window (x0 := 538000000) (x1 := 538499998) (lo := 538000189) (W := 899349)
      (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
      (by decide +kernel) (by decide +kernel) hx0 h₂ (Nat.dvd_sub he (by decide))
  | inr h₂ =>
    have h₃ : x ≤ 538999998 ∨ 539000000 ≤ x := by omega
    cases h₃ with
    | inl h₃ =>
      -- x ∈ [538500000, 538999998]
      exact Certificate294.offset_window (x0 := 538500000) (x1 := 538999998) (lo := 538500189) (W := 899349)
        (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
        (by decide +kernel) (by decide +kernel) h₂ h₃ (Nat.dvd_sub he (by decide))
    | inr h₃ =>
      have h₄ : x ≤ 539499998 ∨ 539500000 ≤ x := by omega
      cases h₄ with
      | inl h₄ =>
        -- x ∈ [539000000, 539499998]
        exact Certificate294.offset_window (x0 := 539000000) (x1 := 539499998) (lo := 539000189) (W := 899349)
          (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
          (by decide +kernel) (by decide +kernel) h₃ h₄ (Nat.dvd_sub he (by decide))
      | inr h₄ =>
        -- x ∈ [539500000, 539999998]
        exact Certificate294.offset_window (x0 := 539500000) (x1 := 539999998) (lo := 539500189) (W := 899349)
          (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
          (by decide +kernel) (by decide +kernel) h₄ hx1 (Nat.dvd_sub he (by decide))

/-- Assembly theorem for cover_chunk53: P0037 page 207, the F recurrence,
for Table 2 page 214 row 200: every even offset from 530000000 through
539999998 has a prime small complement in the banded list.
Proved by combining the five 2M leaves above. -/
theorem cover_chunk53_F8141 : ∀ x : ℕ, 530000000 ≤ x → x ≤ 539999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  have h₁ : x ≤ 531999998 ∨ 532000000 ≤ x := by omega
  cases h₁ with
  | inl h₁ =>
    -- x ∈ [530000000, 531999998]
    have h₂ : ∃ d ∈ offsets, (x + d).Prime := leaf_530M_532M x hx0 h₁ he
    exact h₂
  | inr h₁ =>
    have h₂ : x ≤ 533999998 ∨ 534000000 ≤ x := by omega
    cases h₂ with
    | inl h₂ =>
      -- x ∈ [532000000, 533999998]
      have h₃ : ∃ d ∈ offsets, (x + d).Prime := leaf_532M_534M x h₁ h₂ he
      exact h₃
    | inr h₂ =>
      have h₃ : x ≤ 535999998 ∨ 536000000 ≤ x := by omega
      cases h₃ with
      | inl h₃ =>
        -- x ∈ [534000000, 535999998]
        have h₄ : ∃ d ∈ offsets, (x + d).Prime := leaf_534M_536M x h₂ h₃ he
        exact h₄
      | inr h₃ =>
        have h₄ : x ≤ 537999998 ∨ 538000000 ≤ x := by omega
        cases h₄ with
        | inl h₄ =>
          -- x ∈ [536000000, 537999998]
          have h₅ : ∃ d ∈ offsets, (x + d).Prime := leaf_536M_538M x h₃ h₄ he
          exact h₅
        | inr h₄ =>
          -- x ∈ [538000000, 539999998]
          have h₅ : ∃ d ∈ offsets, (x + d).Prime := leaf_538M_540M x h₄ hx1 he
          exact h₅

#print axioms cover_chunk53_F8141

end LeanLab.DtRS1998.Table2Band200