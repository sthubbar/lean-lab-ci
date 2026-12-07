/-
Decomposition of `cover_chunk79` from `Table2Band200Leaves.lean` into four
consecutive coverage leaves for FREE-nv-11 task6904.

AI wrote the Lean code. Binary Goldbach is open.
-/
import LeanLab.DtRS1998.Table2Band200Leaves

namespace LeanLab.DtRS1998.Table2Band200

open LeanLab LeanLab.DtRS1998.DQ3

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false

/-- LEAF: The first quarter of the target range uses five consecutive half-million windows to show that every even number has a prime small complement in the banded list. -/
theorem leaf_chunk79_first_quarter : ∀ x : ℕ, 790000000 ≤ x → x ≤ 792499998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  generalize hk : x / 500000 = k
  have h0 : 1580 ≤ k := by omega
  have h1 : k ≤ 1584 := by omega
  interval_cases k
  · exact Certificate294.offset_window (x0 := 790000000) (x1 := 790499998)
      (lo := 790000189) (W := 899349) (Ds := offsets)
      (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
      (by decide +kernel) (by decide +kernel)
      (by omega) (by omega) (Nat.dvd_sub he (by decide))
  · exact Certificate294.offset_window (x0 := 790500000) (x1 := 790999998)
      (lo := 790500189) (W := 899349) (Ds := offsets)
      (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
      (by decide +kernel) (by decide +kernel)
      (by omega) (by omega) (Nat.dvd_sub he (by decide))
  · exact Certificate294.offset_window (x0 := 791000000) (x1 := 791499998)
      (lo := 791000189) (W := 899349) (Ds := offsets)
      (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
      (by decide +kernel) (by decide +kernel)
      (by omega) (by omega) (Nat.dvd_sub he (by decide))
  · exact Certificate294.offset_window (x0 := 791500000) (x1 := 791999998)
      (lo := 791500189) (W := 899349) (Ds := offsets)
      (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
      (by decide +kernel) (by decide +kernel)
      (by omega) (by omega) (Nat.dvd_sub he (by decide))
  · exact Certificate294.offset_window (x0 := 792000000) (x1 := 792499998)
      (lo := 792000189) (W := 899349) (Ds := offsets)
      (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
      (by decide +kernel) (by decide +kernel)
      (by omega) (by omega) (Nat.dvd_sub he (by decide))

/-- LEAF: The second quarter of the target range uses five consecutive half-million windows to show that every even number has a prime small complement in the banded list. -/
theorem leaf_chunk79_second_quarter : ∀ x : ℕ, 792500000 ≤ x → x ≤ 794999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  generalize hk : x / 500000 = k
  have h0 : 1585 ≤ k := by omega
  have h1 : k ≤ 1589 := by omega
  interval_cases k
  · exact Certificate294.offset_window (x0 := 792500000) (x1 := 792999998)
      (lo := 792500189) (W := 899349) (Ds := offsets)
      (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
      (by decide +kernel) (by decide +kernel)
      (by omega) (by omega) (Nat.dvd_sub he (by decide))
  · exact Certificate294.offset_window (x0 := 793000000) (x1 := 793499998)
      (lo := 793000189) (W := 899349) (Ds := offsets)
      (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
      (by decide +kernel) (by decide +kernel)
      (by omega) (by omega) (Nat.dvd_sub he (by decide))
  · exact Certificate294.offset_window (x0 := 793500000) (x1 := 793999998)
      (lo := 793500189) (W := 899349) (Ds := offsets)
      (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
      (by decide +kernel) (by decide +kernel)
      (by omega) (by omega) (Nat.dvd_sub he (by decide))
  · exact Certificate294.offset_window (x0 := 794000000) (x1 := 794499998)
      (lo := 794000189) (W := 899349) (Ds := offsets)
      (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
      (by decide +kernel) (by decide +kernel)
      (by omega) (by omega) (Nat.dvd_sub he (by decide))
  · exact Certificate294.offset_window (x0 := 794500000) (x1 := 794999998)
      (lo := 794500189) (W := 899349) (Ds := offsets)
      (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
      (by decide +kernel) (by decide +kernel)
      (by omega) (by omega) (Nat.dvd_sub he (by decide))

/-- LEAF: The third quarter of the target range uses five consecutive half-million windows to show that every even number has a prime small complement in the banded list. -/
theorem leaf_chunk79_third_quarter : ∀ x : ℕ, 795000000 ≤ x → x ≤ 797499998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  generalize hk : x / 500000 = k
  have h0 : 1590 ≤ k := by omega
  have h1 : k ≤ 1594 := by omega
  interval_cases k
  · exact Certificate294.offset_window (x0 := 795000000) (x1 := 795499998)
      (lo := 795000189) (W := 899349) (Ds := offsets)
      (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
      (by decide +kernel) (by decide +kernel)
      (by omega) (by omega) (Nat.dvd_sub he (by decide))
  · exact Certificate294.offset_window (x0 := 795500000) (x1 := 795999998)
      (lo := 795500189) (W := 899349) (Ds := offsets)
      (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
      (by decide +kernel) (by decide +kernel)
      (by omega) (by omega) (Nat.dvd_sub he (by decide))
  · exact Certificate294.offset_window (x0 := 796000000) (x1 := 796499998)
      (lo := 796000189) (W := 899349) (Ds := offsets)
      (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
      (by decide +kernel) (by decide +kernel)
      (by omega) (by omega) (Nat.dvd_sub he (by decide))
  · exact Certificate294.offset_window (x0 := 796500000) (x1 := 796999998)
      (lo := 796500189) (W := 899349) (Ds := offsets)
      (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
      (by decide +kernel) (by decide +kernel)
      (by omega) (by omega) (Nat.dvd_sub he (by decide))
  · exact Certificate294.offset_window (x0 := 797000000) (x1 := 797499998)
      (lo := 797000189) (W := 899349) (Ds := offsets)
      (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
      (by decide +kernel) (by decide +kernel)
      (by omega) (by omega) (Nat.dvd_sub he (by decide))

/-- LEAF: The fourth quarter of the target range uses five consecutive half-million windows to show that every even number has a prime small complement in the banded list. -/
theorem leaf_chunk79_fourth_quarter : ∀ x : ℕ, 797500000 ≤ x → x ≤ 799999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  generalize hk : x / 500000 = k
  have h0 : 1595 ≤ k := by omega
  have h1 : k ≤ 1599 := by omega
  interval_cases k
  · exact Certificate294.offset_window (x0 := 797500000) (x1 := 797999998)
      (lo := 797500189) (W := 899349) (Ds := offsets)
      (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
      (by decide +kernel) (by decide +kernel)
      (by omega) (by omega) (Nat.dvd_sub he (by decide))
  · exact Certificate294.offset_window (x0 := 798000000) (x1 := 798499998)
      (lo := 798000189) (W := 899349) (Ds := offsets)
      (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
      (by decide +kernel) (by decide +kernel)
      (by omega) (by omega) (Nat.dvd_sub he (by decide))
  · exact Certificate294.offset_window (x0 := 798500000) (x1 := 798999998)
      (lo := 798500189) (W := 899349) (Ds := offsets)
      (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
      (by decide +kernel) (by decide +kernel)
      (by omega) (by omega) (Nat.dvd_sub he (by decide))
  · exact Certificate294.offset_window (x0 := 799000000) (x1 := 799499998)
      (lo := 799000189) (W := 899349) (Ds := offsets)
      (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
      (by decide +kernel) (by decide +kernel)
      (by omega) (by omega) (Nat.dvd_sub he (by decide))
  · exact Certificate294.offset_window (x0 := 799500000) (x1 := 799999998)
      (lo := 799500189) (W := 899349) (Ds := offsets)
      (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
      (by decide +kernel) (by decide +kernel)
      (by omega) (by omega) (Nat.dvd_sub he (by decide))
