/-
Decomposition of `cover_chunk79` from `Table2Band200Leaves.lean` into four
consecutive coverage leaves for FREE-nv-15 task6818.

AI wrote the Lean code. Binary Goldbach is open.
-/
import LeanLab.DtRS1998.Table2Band200Leaves

namespace LeanLab.DtRS1998.Table2Band200

open LeanLab LeanLab.DtRS1998.DQ3

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false

/-- P0037 page 207, the F recurrence, for Table 2 page 214 row 200: this kernel
checked window covers the even offsets 790000000 through 790499998. It proves
primality of small complements only. -/
private theorem window_chunk79_0 : ∀ x : ℕ, 790000000 ≤ x → x ≤ 790499998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 790000000) (x1 := 790499998) (lo := 790000189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- P0037 page 207, the F recurrence, for Table 2 page 214 row 200: this kernel
checked window covers the even offsets 790500000 through 790999998. It proves
primality of small complements only. -/
private theorem window_chunk79_1 : ∀ x : ℕ, 790500000 ≤ x → x ≤ 790999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 790500000) (x1 := 790999998) (lo := 790500189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- P0037 page 207, the F recurrence, for Table 2 page 214 row 200: this kernel
checked window covers the even offsets 791000000 through 791499998. It proves
primality of small complements only. -/
private theorem window_chunk79_2 : ∀ x : ℕ, 791000000 ≤ x → x ≤ 791499998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 791000000) (x1 := 791499998) (lo := 791000189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- P0037 page 207, the F recurrence, for Table 2 page 214 row 200: this kernel
checked window covers the even offsets 791500000 through 791999998. It proves
primality of small complements only. -/
private theorem window_chunk79_3 : ∀ x : ℕ, 791500000 ≤ x → x ≤ 791999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 791500000) (x1 := 791999998) (lo := 791500189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- P0037 page 207, the F recurrence, for Table 2 page 214 row 200: this kernel
checked window covers the even offsets 792000000 through 792499998. It proves
primality of small complements only. -/
private theorem window_chunk79_4 : ∀ x : ℕ, 792000000 ≤ x → x ≤ 792499998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 792000000) (x1 := 792499998) (lo := 792000189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- P0037 page 207, the F recurrence, for Table 2 page 214 row 200: this kernel
checked window covers the even offsets 792500000 through 792999998. It proves
primality of small complements only. -/
private theorem window_chunk79_5 : ∀ x : ℕ, 792500000 ≤ x → x ≤ 792999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 792500000) (x1 := 792999998) (lo := 792500189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- P0037 page 207, the F recurrence, for Table 2 page 214 row 200: this kernel
checked window covers the even offsets 793000000 through 793499998. It proves
primality of small complements only. -/
private theorem window_chunk79_6 : ∀ x : ℕ, 793000000 ≤ x → x ≤ 793499998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 793000000) (x1 := 793499998) (lo := 793000189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- P0037 page 207, the F recurrence, for Table 2 page 214 row 200: this kernel
checked window covers the even offsets 793500000 through 793999998. It proves
primality of small complements only. -/
private theorem window_chunk79_7 : ∀ x : ℕ, 793500000 ≤ x → x ≤ 793999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 793500000) (x1 := 793999998) (lo := 793500189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- P0037 page 207, the F recurrence, for Table 2 page 214 row 200: this kernel
checked window covers the even offsets 794000000 through 794499998. It proves
primality of small complements only. -/
private theorem window_chunk79_8 : ∀ x : ℕ, 794000000 ≤ x → x ≤ 794499998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 794000000) (x1 := 794499998) (lo := 794000189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- P0037 page 207, the F recurrence, for Table 2 page 214 row 200: this kernel
checked window covers the even offsets 794500000 through 794999998. It proves
primality of small complements only. -/
private theorem window_chunk79_9 : ∀ x : ℕ, 794500000 ≤ x → x ≤ 794999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 794500000) (x1 := 794999998) (lo := 794500189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- P0037 page 207, the F recurrence, for Table 2 page 214 row 200: this kernel
checked window covers the even offsets 795000000 through 795499998. It proves
primality of small complements only. -/
private theorem window_chunk79_10 : ∀ x : ℕ, 795000000 ≤ x → x ≤ 795499998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 795000000) (x1 := 795499998) (lo := 795000189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- P0037 page 207, the F recurrence, for Table 2 page 214 row 200: this kernel
checked window covers the even offsets 795500000 through 795999998. It proves
primality of small complements only. -/
private theorem window_chunk79_11 : ∀ x : ℕ, 795500000 ≤ x → x ≤ 795999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 795500000) (x1 := 795999998) (lo := 795500189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- P0037 page 207, the F recurrence, for Table 2 page 214 row 200: this kernel
checked window covers the even offsets 796000000 through 796499998. It proves
primality of small complements only. -/
private theorem window_chunk79_12 : ∀ x : ℕ, 796000000 ≤ x → x ≤ 796499998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 796000000) (x1 := 796499998) (lo := 796000189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- P0037 page 207, the F recurrence, for Table 2 page 214 row 200: this kernel
checked window covers the even offsets 796500000 through 796999998. It proves
primality of small complements only. -/
private theorem window_chunk79_13 : ∀ x : ℕ, 796500000 ≤ x → x ≤ 796999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 796500000) (x1 := 796999998) (lo := 796500189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- P0037 page 207, the F recurrence, for Table 2 page 214 row 200: this kernel
checked window covers the even offsets 797000000 through 797499998. It proves
primality of small complements only. -/
private theorem window_chunk79_14 : ∀ x : ℕ, 797000000 ≤ x → x ≤ 797499998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 797000000) (x1 := 797499998) (lo := 797000189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- P0037 page 207, the F recurrence, for Table 2 page 214 row 200: this kernel
checked window covers the even offsets 797500000 through 797999998. It proves
primality of small complements only. -/
private theorem window_chunk79_15 : ∀ x : ℕ, 797500000 ≤ x → x ≤ 797999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 797500000) (x1 := 797999998) (lo := 797500189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- P0037 page 207, the F recurrence, for Table 2 page 214 row 200: this kernel
checked window covers the even offsets 798000000 through 798499998. It proves
primality of small complements only. -/
private theorem window_chunk79_16 : ∀ x : ℕ, 798000000 ≤ x → x ≤ 798499998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 798000000) (x1 := 798499998) (lo := 798000189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- P0037 page 207, the F recurrence, for Table 2 page 214 row 200: this kernel
checked window covers the even offsets 798500000 through 798999998. It proves
primality of small complements only. -/
private theorem window_chunk79_17 : ∀ x : ℕ, 798500000 ≤ x → x ≤ 798999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 798500000) (x1 := 798999998) (lo := 798500189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- P0037 page 207, the F recurrence, for Table 2 page 214 row 200: this kernel
checked window covers the even offsets 799000000 through 799499998. It proves
primality of small complements only. -/
private theorem window_chunk79_18 : ∀ x : ℕ, 799000000 ≤ x → x ≤ 799499998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 799000000) (x1 := 799499998) (lo := 799000189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- P0037 page 207, the F recurrence, for Table 2 page 214 row 200: this kernel
checked window covers the even offsets 799500000 through 799999998. It proves
primality of small complements only. -/
private theorem window_chunk79_19 : ∀ x : ℕ, 799500000 ≤ x → x ≤ 799999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 799500000) (x1 := 799999998) (lo := 799500189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- PROVED 2026-12-08, formerly a LEAF: The first quarter of the target range uses five consecutive half-million windows to show that every even number has a prime small complement in the banded list. -/
theorem leaf_chunk79_first_quarter : ∀ x : ℕ, 790000000 ≤ x → x ≤ 792499998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  by_cases h1 : x ≤ 790499998
  · exact window_chunk79_0 x hx0 h1 he
  by_cases h2 : x ≤ 790999998
  · exact window_chunk79_1 x (by omega) h2 he
  by_cases h3 : x ≤ 791499998
  · exact window_chunk79_2 x (by omega) h3 he
  by_cases h4 : x ≤ 791999998
  · exact window_chunk79_3 x (by omega) h4 he
  · exact window_chunk79_4 x (by omega) hx1 he

/-- PROVED 2026-12-08, formerly a LEAF: The second quarter of the target range uses five consecutive half-million windows to show that every even number has a prime small complement in the banded list. -/
theorem leaf_chunk79_second_quarter : ∀ x : ℕ, 792500000 ≤ x → x ≤ 794999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  by_cases h1 : x ≤ 792999998
  · exact window_chunk79_5 x hx0 h1 he
  by_cases h2 : x ≤ 793499998
  · exact window_chunk79_6 x (by omega) h2 he
  by_cases h3 : x ≤ 793999998
  · exact window_chunk79_7 x (by omega) h3 he
  by_cases h4 : x ≤ 794499998
  · exact window_chunk79_8 x (by omega) h4 he
  · exact window_chunk79_9 x (by omega) hx1 he

/-- PROVED 2026-12-08, formerly a LEAF: The third quarter of the target range uses five consecutive half-million windows to show that every even number has a prime small complement in the banded list. -/
theorem leaf_chunk79_third_quarter : ∀ x : ℕ, 795000000 ≤ x → x ≤ 797499998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  by_cases h1 : x ≤ 795499998
  · exact window_chunk79_10 x hx0 h1 he
  by_cases h2 : x ≤ 795999998
  · exact window_chunk79_11 x (by omega) h2 he
  by_cases h3 : x ≤ 796499998
  · exact window_chunk79_12 x (by omega) h3 he
  by_cases h4 : x ≤ 796999998
  · exact window_chunk79_13 x (by omega) h4 he
  · exact window_chunk79_14 x (by omega) hx1 he

/-- PROVED 2026-12-08, formerly a LEAF: The fourth quarter of the target range uses five consecutive half-million windows to show that every even number has a prime small complement in the banded list. -/
theorem leaf_chunk79_fourth_quarter : ∀ x : ℕ, 797500000 ≤ x → x ≤ 799999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  by_cases h1 : x ≤ 797999998
  · exact window_chunk79_15 x hx0 h1 he
  by_cases h2 : x ≤ 798499998
  · exact window_chunk79_16 x (by omega) h2 he
  by_cases h3 : x ≤ 798999998
  · exact window_chunk79_17 x (by omega) h3 he
  by_cases h4 : x ≤ 799499998
  · exact window_chunk79_18 x (by omega) h4 he
  · exact window_chunk79_19 x (by omega) hx1 he

/-- Assembly of the split of `cover_chunk79`: the four quarter-range leaves cover the whole interval by three consecutive range comparisons. -/
theorem cover_chunk79_F6818 : ∀ x : ℕ, 790000000 ≤ x → x ≤ 799999998 → 2 ∣ x → ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  by_cases h1 : x ≤ 792499998
  · exact leaf_chunk79_first_quarter x hx0 h1 he
  · by_cases h2 : x ≤ 794999998
    · exact leaf_chunk79_second_quarter x (by omega) h2 he
    · by_cases h3 : x ≤ 797499998
      · exact leaf_chunk79_third_quarter x (by omega) h3 he
      · exact leaf_chunk79_fourth_quarter x (by omega) hx1 he

#print axioms leaf_chunk79_first_quarter
#print axioms leaf_chunk79_second_quarter
#print axioms leaf_chunk79_third_quarter
#print axioms leaf_chunk79_fourth_quarter
#print axioms cover_chunk79_F6818

end LeanLab.DtRS1998.Table2Band200
