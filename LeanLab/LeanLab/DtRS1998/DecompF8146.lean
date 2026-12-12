/-
SPLIT of cover_chunk56 for FREE-nv-14 task8146.

Every even x from 560000000 through 569999998 must have a prime complement
x + d with d in offsets. The interval is divided into four consecutive
quarter intervals. Each leaf covers one quarter and the assembly selects
the applicable leaf by three upper-bound tests.

AI wrote the Lean code. Binary Goldbach is open.
-/
import LeanLab.DtRS1998.Table2Band200Leaves

namespace LeanLab.DtRS1998.Table2Band200

open LeanLab LeanLab.DtRS1998.DQ3

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false

/-- Kernel checked coverage of even offsets 560000000 through 560499998,
using one shifted prime bitmap window. -/
private theorem window_f8146_0 : ∀ x : ℕ, 560000000 ≤ x → x ≤ 560499998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 560000000) (x1 := 560499998) (lo := 560000189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))


/-- Kernel checked coverage of even offsets 560500000 through 560999998,
using one shifted prime bitmap window. -/
private theorem window_f8146_1 : ∀ x : ℕ, 560500000 ≤ x → x ≤ 560999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 560500000) (x1 := 560999998) (lo := 560500189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))


/-- Kernel checked coverage of even offsets 561000000 through 561499998,
using one shifted prime bitmap window. -/
private theorem window_f8146_2 : ∀ x : ℕ, 561000000 ≤ x → x ≤ 561499998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 561000000) (x1 := 561499998) (lo := 561000189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))


/-- Kernel checked coverage of even offsets 561500000 through 561999998,
using one shifted prime bitmap window. -/
private theorem window_f8146_3 : ∀ x : ℕ, 561500000 ≤ x → x ≤ 561999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 561500000) (x1 := 561999998) (lo := 561500189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))


/-- Kernel checked coverage of even offsets 562000000 through 562499998,
using one shifted prime bitmap window. -/
private theorem window_f8146_4 : ∀ x : ℕ, 562000000 ≤ x → x ≤ 562499998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 562000000) (x1 := 562499998) (lo := 562000189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))


/-- Kernel checked coverage of even offsets 562500000 through 562999998,
using one shifted prime bitmap window. -/
private theorem window_f8146_5 : ∀ x : ℕ, 562500000 ≤ x → x ≤ 562999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 562500000) (x1 := 562999998) (lo := 562500189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))


/-- Kernel checked coverage of even offsets 563000000 through 563499998,
using one shifted prime bitmap window. -/
private theorem window_f8146_6 : ∀ x : ℕ, 563000000 ≤ x → x ≤ 563499998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 563000000) (x1 := 563499998) (lo := 563000189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))


/-- Kernel checked coverage of even offsets 563500000 through 563999998,
using one shifted prime bitmap window. -/
private theorem window_f8146_7 : ∀ x : ℕ, 563500000 ≤ x → x ≤ 563999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 563500000) (x1 := 563999998) (lo := 563500189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))


/-- Kernel checked coverage of even offsets 564000000 through 564499998,
using one shifted prime bitmap window. -/
private theorem window_f8146_8 : ∀ x : ℕ, 564000000 ≤ x → x ≤ 564499998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 564000000) (x1 := 564499998) (lo := 564000189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))


/-- Kernel checked coverage of even offsets 564500000 through 564999998,
using one shifted prime bitmap window. -/
private theorem window_f8146_9 : ∀ x : ℕ, 564500000 ≤ x → x ≤ 564999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 564500000) (x1 := 564999998) (lo := 564500189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))


/-- Kernel checked coverage of even offsets 565000000 through 565499998,
using one shifted prime bitmap window. -/
private theorem window_f8146_10 : ∀ x : ℕ, 565000000 ≤ x → x ≤ 565499998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 565000000) (x1 := 565499998) (lo := 565000189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))


/-- Kernel checked coverage of even offsets 565500000 through 565999998,
using one shifted prime bitmap window. -/
private theorem window_f8146_11 : ∀ x : ℕ, 565500000 ≤ x → x ≤ 565999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 565500000) (x1 := 565999998) (lo := 565500189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))


/-- Kernel checked coverage of even offsets 566000000 through 566499998,
using one shifted prime bitmap window. -/
private theorem window_f8146_12 : ∀ x : ℕ, 566000000 ≤ x → x ≤ 566499998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 566000000) (x1 := 566499998) (lo := 566000189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))


/-- Kernel checked coverage of even offsets 566500000 through 566999998,
using one shifted prime bitmap window. -/
private theorem window_f8146_13 : ∀ x : ℕ, 566500000 ≤ x → x ≤ 566999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 566500000) (x1 := 566999998) (lo := 566500189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))


/-- Kernel checked coverage of even offsets 567000000 through 567499998,
using one shifted prime bitmap window. -/
private theorem window_f8146_14 : ∀ x : ℕ, 567000000 ≤ x → x ≤ 567499998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 567000000) (x1 := 567499998) (lo := 567000189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))


/-- Kernel checked coverage of even offsets 567500000 through 567999998,
using one shifted prime bitmap window. -/
private theorem window_f8146_15 : ∀ x : ℕ, 567500000 ≤ x → x ≤ 567999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 567500000) (x1 := 567999998) (lo := 567500189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))


/-- Kernel checked coverage of even offsets 568000000 through 568499998,
using one shifted prime bitmap window. -/
private theorem window_f8146_16 : ∀ x : ℕ, 568000000 ≤ x → x ≤ 568499998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 568000000) (x1 := 568499998) (lo := 568000189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))


/-- Kernel checked coverage of even offsets 568500000 through 568999998,
using one shifted prime bitmap window. -/
private theorem window_f8146_17 : ∀ x : ℕ, 568500000 ≤ x → x ≤ 568999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 568500000) (x1 := 568999998) (lo := 568500189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))


/-- Kernel checked coverage of even offsets 569000000 through 569499998,
using one shifted prime bitmap window. -/
private theorem window_f8146_18 : ∀ x : ℕ, 569000000 ≤ x → x ≤ 569499998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 569000000) (x1 := 569499998) (lo := 569000189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))


/-- Kernel checked coverage of even offsets 569500000 through 569999998,
using one shifted prime bitmap window. -/
private theorem window_f8146_19 : ∀ x : ℕ, 569500000 ≤ x → x ≤ 569999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 569500000) (x1 := 569999998) (lo := 569500189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))


/-- Two adjacent covered windows cover their union. -/
private theorem cover_glue_f8146 {a b c : ℕ} (hb : 2 ∣ b)
    (h1 : ∀ x : ℕ, a ≤ x → x ≤ b → 2 ∣ x → ∃ d ∈ offsets, (x + d).Prime)
    (h2 : ∀ x : ℕ, b + 2 ≤ x → x ≤ c → 2 ∣ x → ∃ d ∈ offsets, (x + d).Prime) :
    ∀ x : ℕ, a ≤ x → x ≤ c → 2 ∣ x → ∃ d ∈ offsets, (x + d).Prime := by
  intro x ha hc he
  by_cases h : x ≤ b
  · exact h1 x ha h he
  · exact h2 x (by omega) hc he


/-- LEAF First quarter coverage: every even x from 560000000 through
562499998 has a prime complement x + d with d in offsets. This is one
quarter of the original interval. -/
theorem leaf_cover_chunk56_first : ∀ x : ℕ, 560000000 ≤ x → x ≤ 562499998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact cover_glue_f8146 (by norm_num)
    (cover_glue_f8146 (by norm_num) (cover_glue_f8146 (by norm_num) (cover_glue_f8146 (by norm_num)
      window_f8146_0 window_f8146_1) window_f8146_2) window_f8146_3) window_f8146_4 x hx0 hx1 he

/-- LEAF Second quarter coverage: every even x from 562500000 through
564999998 has a prime complement x + d with d in offsets. This is one
quarter of the original interval. -/
theorem leaf_cover_chunk56_second : ∀ x : ℕ, 562500000 ≤ x → x ≤ 564999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact cover_glue_f8146 (by norm_num)
    (cover_glue_f8146 (by norm_num) (cover_glue_f8146 (by norm_num) (cover_glue_f8146 (by norm_num)
      window_f8146_5 window_f8146_6) window_f8146_7) window_f8146_8) window_f8146_9 x hx0 hx1 he

/-- LEAF Third quarter coverage: every even x from 565000000 through
567499998 has a prime complement x + d with d in offsets. This is one
quarter of the original interval. -/
theorem leaf_cover_chunk56_third : ∀ x : ℕ, 565000000 ≤ x → x ≤ 567499998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact cover_glue_f8146 (by norm_num)
    (cover_glue_f8146 (by norm_num) (cover_glue_f8146 (by norm_num) (cover_glue_f8146 (by norm_num)
      window_f8146_10 window_f8146_11) window_f8146_12) window_f8146_13) window_f8146_14 x hx0 hx1 he

/-- LEAF Fourth quarter coverage: every even x from 567500000 through
569999998 has a prime complement x + d with d in offsets. This is one
quarter of the original interval. -/
theorem leaf_cover_chunk56_fourth : ∀ x : ℕ, 567500000 ≤ x → x ≤ 569999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact cover_glue_f8146 (by norm_num)
    (cover_glue_f8146 (by norm_num) (cover_glue_f8146 (by norm_num) (cover_glue_f8146 (by norm_num)
      window_f8146_15 window_f8146_16) window_f8146_17) window_f8146_18) window_f8146_19 x hx0 hx1 he

/-- The four quarter leaves cover the original interval. -/
theorem cover_chunk56_F8146 : ∀ x : ℕ, 560000000 ≤ x → x ≤ 569999998 → 2 ∣ x → ∃ d ∈ offsets, (x + d).Prime := by
  intro x hlo hhi he
  by_cases h1 : x ≤ 562499998
  · exact leaf_cover_chunk56_first x hlo h1 he
  by_cases h2 : x ≤ 564999998
  · exact leaf_cover_chunk56_second x (by omega) h2 he
  by_cases h3 : x ≤ 567499998
  · exact leaf_cover_chunk56_third x (by omega) h3 he
  exact leaf_cover_chunk56_fourth x (by omega) hhi he

#print axioms leaf_cover_chunk56_first
#print axioms leaf_cover_chunk56_second
#print axioms leaf_cover_chunk56_third
#print axioms leaf_cover_chunk56_fourth
#print axioms cover_chunk56_F8146

end LeanLab.DtRS1998.Table2Band200
