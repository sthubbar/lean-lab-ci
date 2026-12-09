/-
Decomposition of `cover_chunk75` from `Table2Band200Leaves.lean` into four
consecutive coverage leaves for FREE-nv-9 task6814.

AI wrote the Lean code. Binary Goldbach is open.
-/
import LeanLab.DtRS1998.Table2Band200Leaves

namespace LeanLab.DtRS1998.Table2Band200

open LeanLab LeanLab.DtRS1998.DQ3

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false

/-- P0037 page 207, the F recurrence, for Table 2 page 214 row 200: this kernel
checked window covers the even offsets 750000000 through 750499998. -/
private theorem windowF6814_750000000 : ∀ x : ℕ, 750000000 ≤ x → x ≤ 750499998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 750000000) (x1 := 750499998) (lo := 750000189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- P0037 page 207, the F recurrence, for Table 2 page 214 row 200: this kernel
checked window covers the even offsets 750500000 through 750999998. -/
private theorem windowF6814_750500000 : ∀ x : ℕ, 750500000 ≤ x → x ≤ 750999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 750500000) (x1 := 750999998) (lo := 750500189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- P0037 page 207, the F recurrence, for Table 2 page 214 row 200: this kernel
checked window covers the even offsets 751000000 through 751499998. -/
private theorem windowF6814_751000000 : ∀ x : ℕ, 751000000 ≤ x → x ≤ 751499998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 751000000) (x1 := 751499998) (lo := 751000189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- P0037 page 207, the F recurrence, for Table 2 page 214 row 200: this kernel
checked window covers the even offsets 751500000 through 751999998. -/
private theorem windowF6814_751500000 : ∀ x : ℕ, 751500000 ≤ x → x ≤ 751999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 751500000) (x1 := 751999998) (lo := 751500189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- P0037 page 207, the F recurrence, for Table 2 page 214 row 200: this kernel
checked window covers the even offsets 752000000 through 752499998. -/
private theorem windowF6814_752000000 : ∀ x : ℕ, 752000000 ≤ x → x ≤ 752499998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 752000000) (x1 := 752499998) (lo := 752000189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- P0037 page 207, the F recurrence, for Table 2 page 214 row 200: this kernel
checked window covers the even offsets 752500000 through 752999998. -/
private theorem windowF6814_752500000 : ∀ x : ℕ, 752500000 ≤ x → x ≤ 752999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 752500000) (x1 := 752999998) (lo := 752500189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- P0037 page 207, the F recurrence, for Table 2 page 214 row 200: this kernel
checked window covers the even offsets 753000000 through 753499998. -/
private theorem windowF6814_753000000 : ∀ x : ℕ, 753000000 ≤ x → x ≤ 753499998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 753000000) (x1 := 753499998) (lo := 753000189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- P0037 page 207, the F recurrence, for Table 2 page 214 row 200: this kernel
checked window covers the even offsets 753500000 through 753999998. -/
private theorem windowF6814_753500000 : ∀ x : ℕ, 753500000 ≤ x → x ≤ 753999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 753500000) (x1 := 753999998) (lo := 753500189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- P0037 page 207, the F recurrence, for Table 2 page 214 row 200: this kernel
checked window covers the even offsets 754000000 through 754499998. -/
private theorem windowF6814_754000000 : ∀ x : ℕ, 754000000 ≤ x → x ≤ 754499998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 754000000) (x1 := 754499998) (lo := 754000189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- P0037 page 207, the F recurrence, for Table 2 page 214 row 200: this kernel
checked window covers the even offsets 754500000 through 754999998. -/
private theorem windowF6814_754500000 : ∀ x : ℕ, 754500000 ≤ x → x ≤ 754999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 754500000) (x1 := 754999998) (lo := 754500189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- P0037 page 207, the F recurrence, for Table 2 page 214 row 200: this kernel
checked window covers the even offsets 755000000 through 755499998. -/
private theorem windowF6814_755000000 : ∀ x : ℕ, 755000000 ≤ x → x ≤ 755499998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 755000000) (x1 := 755499998) (lo := 755000189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- P0037 page 207, the F recurrence, for Table 2 page 214 row 200: this kernel
checked window covers the even offsets 755500000 through 755999998. -/
private theorem windowF6814_755500000 : ∀ x : ℕ, 755500000 ≤ x → x ≤ 755999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 755500000) (x1 := 755999998) (lo := 755500189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- P0037 page 207, the F recurrence, for Table 2 page 214 row 200: this kernel
checked window covers the even offsets 756000000 through 756499998. -/
private theorem windowF6814_756000000 : ∀ x : ℕ, 756000000 ≤ x → x ≤ 756499998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 756000000) (x1 := 756499998) (lo := 756000189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- P0037 page 207, the F recurrence, for Table 2 page 214 row 200: this kernel
checked window covers the even offsets 756500000 through 756999998. -/
private theorem windowF6814_756500000 : ∀ x : ℕ, 756500000 ≤ x → x ≤ 756999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 756500000) (x1 := 756999998) (lo := 756500189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- P0037 page 207, the F recurrence, for Table 2 page 214 row 200: this kernel
checked window covers the even offsets 757000000 through 757499998. -/
private theorem windowF6814_757000000 : ∀ x : ℕ, 757000000 ≤ x → x ≤ 757499998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 757000000) (x1 := 757499998) (lo := 757000189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- P0037 page 207, the F recurrence, for Table 2 page 214 row 200: this kernel
checked window covers the even offsets 757500000 through 757999998. -/
private theorem windowF6814_757500000 : ∀ x : ℕ, 757500000 ≤ x → x ≤ 757999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 757500000) (x1 := 757999998) (lo := 757500189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- P0037 page 207, the F recurrence, for Table 2 page 214 row 200: this kernel
checked window covers the even offsets 758000000 through 758499998. -/
private theorem windowF6814_758000000 : ∀ x : ℕ, 758000000 ≤ x → x ≤ 758499998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 758000000) (x1 := 758499998) (lo := 758000189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- P0037 page 207, the F recurrence, for Table 2 page 214 row 200: this kernel
checked window covers the even offsets 758500000 through 758999998. -/
private theorem windowF6814_758500000 : ∀ x : ℕ, 758500000 ≤ x → x ≤ 758999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 758500000) (x1 := 758999998) (lo := 758500189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- P0037 page 207, the F recurrence, for Table 2 page 214 row 200: this kernel
checked window covers the even offsets 759000000 through 759499998. -/
private theorem windowF6814_759000000 : ∀ x : ℕ, 759000000 ≤ x → x ≤ 759499998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 759000000) (x1 := 759499998) (lo := 759000189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- P0037 page 207, the F recurrence, for Table 2 page 214 row 200: this kernel
checked window covers the even offsets 759500000 through 759999998. -/
private theorem windowF6814_759500000 : ∀ x : ℕ, 759500000 ≤ x → x ≤ 759999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 759500000) (x1 := 759999998) (lo := 759500189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- LEAF: The first quarter of the target range uses five consecutive half-million windows to show that every even number has a prime small complement in the banded list. -/
theorem leaf_chunk75_first_quarter : ∀ x : ℕ, 750000000 ≤ x → x ≤ 752499998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hlo hhi he
  generalize hk : x / 500000 = k
  have h1 : 1500 ≤ k := by omega
  have h2 : k ≤ 1504 := by omega
  interval_cases k
  · exact windowF6814_750000000 x (by omega) (by omega) he
  · exact windowF6814_750500000 x (by omega) (by omega) he
  · exact windowF6814_751000000 x (by omega) (by omega) he
  · exact windowF6814_751500000 x (by omega) (by omega) he
  · exact windowF6814_752000000 x (by omega) (by omega) he

/-- LEAF: The second quarter of the target range uses five consecutive half-million windows to show that every even number has a prime small complement in the banded list. -/
theorem leaf_chunk75_second_quarter : ∀ x : ℕ, 752500000 ≤ x → x ≤ 754999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hlo hhi he
  generalize hk : x / 500000 = k
  have h1 : 1505 ≤ k := by omega
  have h2 : k ≤ 1509 := by omega
  interval_cases k
  · exact windowF6814_752500000 x (by omega) (by omega) he
  · exact windowF6814_753000000 x (by omega) (by omega) he
  · exact windowF6814_753500000 x (by omega) (by omega) he
  · exact windowF6814_754000000 x (by omega) (by omega) he
  · exact windowF6814_754500000 x (by omega) (by omega) he

/-- LEAF: The third quarter of the target range uses five consecutive half-million windows to show that every even number has a prime small complement in the banded list. -/
theorem leaf_chunk75_third_quarter : ∀ x : ℕ, 755000000 ≤ x → x ≤ 757499998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hlo hhi he
  generalize hk : x / 500000 = k
  have h1 : 1510 ≤ k := by omega
  have h2 : k ≤ 1514 := by omega
  interval_cases k
  · exact windowF6814_755000000 x (by omega) (by omega) he
  · exact windowF6814_755500000 x (by omega) (by omega) he
  · exact windowF6814_756000000 x (by omega) (by omega) he
  · exact windowF6814_756500000 x (by omega) (by omega) he
  · exact windowF6814_757000000 x (by omega) (by omega) he

/-- LEAF: The fourth quarter of the target range uses five consecutive half-million windows to show that every even number has a prime small complement in the banded list. -/
theorem leaf_chunk75_fourth_quarter : ∀ x : ℕ, 757500000 ≤ x → x ≤ 759999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hlo hhi he
  generalize hk : x / 500000 = k
  have h1 : 1515 ≤ k := by omega
  have h2 : k ≤ 1519 := by omega
  interval_cases k
  · exact windowF6814_757500000 x (by omega) (by omega) he
  · exact windowF6814_758000000 x (by omega) (by omega) he
  · exact windowF6814_758500000 x (by omega) (by omega) he
  · exact windowF6814_759000000 x (by omega) (by omega) he
  · exact windowF6814_759500000 x (by omega) (by omega) he

/-- Assembly of the split of `cover_chunk75`: the four quarter-range leaves cover the whole interval by three consecutive range comparisons. -/
theorem cover_chunk75_F6814 : ∀ x : ℕ, 750000000 ≤ x → x ≤ 759999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  by_cases h1 : x ≤ 752499998
  · exact leaf_chunk75_first_quarter x hx0 h1 he
  · by_cases h2 : x ≤ 754999998
    · exact leaf_chunk75_second_quarter x (by omega) h2 he
    · by_cases h3 : x ≤ 757499998
      · exact leaf_chunk75_third_quarter x (by omega) h3 he
      · exact leaf_chunk75_fourth_quarter x (by omega) hx1 he

#print axioms cover_chunk75_F6814

end LeanLab.DtRS1998.Table2Band200
