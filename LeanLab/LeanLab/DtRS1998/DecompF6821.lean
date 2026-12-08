/-
Decomposition of `cover_chunk82` from `Table2Band200Leaves.lean` into five
consecutive coverage leaves for FREE-nv-8 task6821.

AI wrote the Lean code. Binary Goldbach is open.
-/
import LeanLab.DtRS1998.Table2Band200Leaves

namespace LeanLab.DtRS1998.Table2Band200

open LeanLab LeanLab.DtRS1998.DQ3

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false

/-- P0037 page 207, the F recurrence, for Table 2 page 214 row 200: this kernel
checked window covers the even offsets 820000000 through 820499998, one of the four half-million
windows of the first fifth of the target range. It proves primality of small complements only. -/
theorem window82_00 : ∀ x : ℕ, 820000000 ≤ x → x ≤ 820499998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact LeanLab.DtRS1998.Certificate294.offset_window (x0 := 820000000) (x1 := 820499998)
    (lo := 820000189) (W := 899349) (Ds := offsets) (by norm_num)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- P0037 page 207, the F recurrence, for Table 2 page 214 row 200: this kernel
checked window covers the even offsets 820500000 through 820999998, one of the four half-million
windows of the first fifth of the target range. It proves primality of small complements only. -/
theorem window82_01 : ∀ x : ℕ, 820500000 ≤ x → x ≤ 820999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact LeanLab.DtRS1998.Certificate294.offset_window (x0 := 820500000) (x1 := 820999998)
    (lo := 820500189) (W := 899349) (Ds := offsets) (by norm_num)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- P0037 page 207, the F recurrence, for Table 2 page 214 row 200: this kernel
checked window covers the even offsets 821000000 through 821499998, one of the four half-million
windows of the first fifth of the target range. It proves primality of small complements only. -/
theorem window82_02 : ∀ x : ℕ, 821000000 ≤ x → x ≤ 821499998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact LeanLab.DtRS1998.Certificate294.offset_window (x0 := 821000000) (x1 := 821499998)
    (lo := 821000189) (W := 899349) (Ds := offsets) (by norm_num)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- P0037 page 207, the F recurrence, for Table 2 page 214 row 200: this kernel
checked window covers the even offsets 821500000 through 821999998, one of the four half-million
windows of the first fifth of the target range. It proves primality of small complements only. -/
theorem window82_03 : ∀ x : ℕ, 821500000 ≤ x → x ≤ 821999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact LeanLab.DtRS1998.Certificate294.offset_window (x0 := 821500000) (x1 := 821999998)
    (lo := 821500189) (W := 899349) (Ds := offsets) (by norm_num)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- P0037 page 207, the F recurrence, for Table 2 page 214 row 200: this kernel
checked window covers the even offsets 822000000 through 822499998, one of the four half-million
windows of the second fifth of the target range. It proves primality of small complements only. -/
theorem window82_04 : ∀ x : ℕ, 822000000 ≤ x → x ≤ 822499998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact LeanLab.DtRS1998.Certificate294.offset_window (x0 := 822000000) (x1 := 822499998)
    (lo := 822000189) (W := 899349) (Ds := offsets) (by norm_num)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- P0037 page 207, the F recurrence, for Table 2 page 214 row 200: this kernel
checked window covers the even offsets 822500000 through 822999998, one of the four half-million
windows of the second fifth of the target range. It proves primality of small complements only. -/
theorem window82_05 : ∀ x : ℕ, 822500000 ≤ x → x ≤ 822999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact LeanLab.DtRS1998.Certificate294.offset_window (x0 := 822500000) (x1 := 822999998)
    (lo := 822500189) (W := 899349) (Ds := offsets) (by norm_num)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- P0037 page 207, the F recurrence, for Table 2 page 214 row 200: this kernel
checked window covers the even offsets 823000000 through 823499998, one of the four half-million
windows of the second fifth of the target range. It proves primality of small complements only. -/
theorem window82_06 : ∀ x : ℕ, 823000000 ≤ x → x ≤ 823499998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact LeanLab.DtRS1998.Certificate294.offset_window (x0 := 823000000) (x1 := 823499998)
    (lo := 823000189) (W := 899349) (Ds := offsets) (by norm_num)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- P0037 page 207, the F recurrence, for Table 2 page 214 row 200: this kernel
checked window covers the even offsets 823500000 through 823999998, one of the four half-million
windows of the second fifth of the target range. It proves primality of small complements only. -/
theorem window82_07 : ∀ x : ℕ, 823500000 ≤ x → x ≤ 823999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact LeanLab.DtRS1998.Certificate294.offset_window (x0 := 823500000) (x1 := 823999998)
    (lo := 823500189) (W := 899349) (Ds := offsets) (by norm_num)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- P0037 page 207, the F recurrence, for Table 2 page 214 row 200: this kernel
checked window covers the even offsets 824000000 through 824499998, one of the four half-million
windows of the third fifth of the target range. It proves primality of small complements only. -/
theorem window82_08 : ∀ x : ℕ, 824000000 ≤ x → x ≤ 824499998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact LeanLab.DtRS1998.Certificate294.offset_window (x0 := 824000000) (x1 := 824499998)
    (lo := 824000189) (W := 899349) (Ds := offsets) (by norm_num)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- P0037 page 207, the F recurrence, for Table 2 page 214 row 200: this kernel
checked window covers the even offsets 824500000 through 824999998, one of the four half-million
windows of the third fifth of the target range. It proves primality of small complements only. -/
theorem window82_09 : ∀ x : ℕ, 824500000 ≤ x → x ≤ 824999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact LeanLab.DtRS1998.Certificate294.offset_window (x0 := 824500000) (x1 := 824999998)
    (lo := 824500189) (W := 899349) (Ds := offsets) (by norm_num)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- P0037 page 207, the F recurrence, for Table 2 page 214 row 200: this kernel
checked window covers the even offsets 825000000 through 825499998, one of the four half-million
windows of the third fifth of the target range. It proves primality of small complements only. -/
theorem window82_10 : ∀ x : ℕ, 825000000 ≤ x → x ≤ 825499998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact LeanLab.DtRS1998.Certificate294.offset_window (x0 := 825000000) (x1 := 825499998)
    (lo := 825000189) (W := 899349) (Ds := offsets) (by norm_num)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- P0037 page 207, the F recurrence, for Table 2 page 214 row 200: this kernel
checked window covers the even offsets 825500000 through 825999998, one of the four half-million
windows of the third fifth of the target range. It proves primality of small complements only. -/
theorem window82_11 : ∀ x : ℕ, 825500000 ≤ x → x ≤ 825999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact LeanLab.DtRS1998.Certificate294.offset_window (x0 := 825500000) (x1 := 825999998)
    (lo := 825500189) (W := 899349) (Ds := offsets) (by norm_num)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- P0037 page 207, the F recurrence, for Table 2 page 214 row 200: this kernel
checked window covers the even offsets 826000000 through 826499998, one of the four half-million
windows of the fourth fifth of the target range. It proves primality of small complements only. -/
theorem window82_12 : ∀ x : ℕ, 826000000 ≤ x → x ≤ 826499998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact LeanLab.DtRS1998.Certificate294.offset_window (x0 := 826000000) (x1 := 826499998)
    (lo := 826000189) (W := 899349) (Ds := offsets) (by norm_num)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- P0037 page 207, the F recurrence, for Table 2 page 214 row 200: this kernel
checked window covers the even offsets 826500000 through 826999998, one of the four half-million
windows of the fourth fifth of the target range. It proves primality of small complements only. -/
theorem window82_13 : ∀ x : ℕ, 826500000 ≤ x → x ≤ 826999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact LeanLab.DtRS1998.Certificate294.offset_window (x0 := 826500000) (x1 := 826999998)
    (lo := 826500189) (W := 899349) (Ds := offsets) (by norm_num)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- P0037 page 207, the F recurrence, for Table 2 page 214 row 200: this kernel
checked window covers the even offsets 827000000 through 827499998, one of the four half-million
windows of the fourth fifth of the target range. It proves primality of small complements only. -/
theorem window82_14 : ∀ x : ℕ, 827000000 ≤ x → x ≤ 827499998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact LeanLab.DtRS1998.Certificate294.offset_window (x0 := 827000000) (x1 := 827499998)
    (lo := 827000189) (W := 899349) (Ds := offsets) (by norm_num)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- P0037 page 207, the F recurrence, for Table 2 page 214 row 200: this kernel
checked window covers the even offsets 827500000 through 827999998, one of the four half-million
windows of the fourth fifth of the target range. It proves primality of small complements only. -/
theorem window82_15 : ∀ x : ℕ, 827500000 ≤ x → x ≤ 827999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact LeanLab.DtRS1998.Certificate294.offset_window (x0 := 827500000) (x1 := 827999998)
    (lo := 827500189) (W := 899349) (Ds := offsets) (by norm_num)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- P0037 page 207, the F recurrence, for Table 2 page 214 row 200: this kernel
checked window covers the even offsets 828000000 through 828499998, one of the four half-million
windows of the fifth fifth of the target range. It proves primality of small complements only. -/
theorem window82_16 : ∀ x : ℕ, 828000000 ≤ x → x ≤ 828499998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact LeanLab.DtRS1998.Certificate294.offset_window (x0 := 828000000) (x1 := 828499998)
    (lo := 828000189) (W := 899349) (Ds := offsets) (by norm_num)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- P0037 page 207, the F recurrence, for Table 2 page 214 row 200: this kernel
checked window covers the even offsets 828500000 through 828999998, one of the four half-million
windows of the fifth fifth of the target range. It proves primality of small complements only. -/
theorem window82_17 : ∀ x : ℕ, 828500000 ≤ x → x ≤ 828999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact LeanLab.DtRS1998.Certificate294.offset_window (x0 := 828500000) (x1 := 828999998)
    (lo := 828500189) (W := 899349) (Ds := offsets) (by norm_num)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- P0037 page 207, the F recurrence, for Table 2 page 214 row 200: this kernel
checked window covers the even offsets 829000000 through 829499998, one of the four half-million
windows of the fifth fifth of the target range. It proves primality of small complements only. -/
theorem window82_18 : ∀ x : ℕ, 829000000 ≤ x → x ≤ 829499998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact LeanLab.DtRS1998.Certificate294.offset_window (x0 := 829000000) (x1 := 829499998)
    (lo := 829000189) (W := 899349) (Ds := offsets) (by norm_num)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- P0037 page 207, the F recurrence, for Table 2 page 214 row 200: this kernel
checked window covers the even offsets 829500000 through 829999998, one of the four half-million
windows of the fifth fifth of the target range. It proves primality of small complements only. -/
theorem window82_19 : ∀ x : ℕ, 829500000 ≤ x → x ≤ 829999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact LeanLab.DtRS1998.Certificate294.offset_window (x0 := 829500000) (x1 := 829999998)
    (lo := 829500189) (W := 899349) (Ds := offsets) (by norm_num)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- LEAF: The first fifth of the target range, from 820000000 through 821999998, uses four consecutive half-million windows to show that every even number has a prime small complement in the banded list. -/
theorem leaf_chunk82_first_fifth : ∀ x : ℕ, 820000000 ≤ x → x ≤ 821999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  by_cases h1 : x ≤ 820499998
  · exact window82_00 x hx0 h1 he
  · by_cases h2 : x ≤ 820999998
    · exact window82_01 x (by omega) h2 he
    · by_cases h3 : x ≤ 821499998
      · exact window82_02 x (by omega) h3 he
      · exact window82_03 x (by omega) hx1 he


/-- LEAF: The second fifth of the target range, from 822000000 through 823999998, uses four consecutive half-million windows to show that every even number has a prime small complement in the banded list. -/
theorem leaf_chunk82_second_fifth : ∀ x : ℕ, 822000000 ≤ x → x ≤ 823999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  by_cases h1 : x ≤ 822499998
  · exact window82_04 x hx0 h1 he
  · by_cases h2 : x ≤ 822999998
    · exact window82_05 x (by omega) h2 he
    · by_cases h3 : x ≤ 823499998
      · exact window82_06 x (by omega) h3 he
      · exact window82_07 x (by omega) hx1 he


/-- LEAF: The third fifth of the target range, from 824000000 through 825999998, uses four consecutive half-million windows to show that every even number has a prime small complement in the banded list. -/
theorem leaf_chunk82_third_fifth : ∀ x : ℕ, 824000000 ≤ x → x ≤ 825999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  by_cases h1 : x ≤ 824499998
  · exact window82_08 x hx0 h1 he
  · by_cases h2 : x ≤ 824999998
    · exact window82_09 x (by omega) h2 he
    · by_cases h3 : x ≤ 825499998
      · exact window82_10 x (by omega) h3 he
      · exact window82_11 x (by omega) hx1 he


/-- LEAF: The fourth fifth of the target range, from 826000000 through 827999998, uses four consecutive half-million windows to show that every even number has a prime small complement in the banded list. -/
theorem leaf_chunk82_fourth_fifth : ∀ x : ℕ, 826000000 ≤ x → x ≤ 827999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  by_cases h1 : x ≤ 826499998
  · exact window82_12 x hx0 h1 he
  · by_cases h2 : x ≤ 826999998
    · exact window82_13 x (by omega) h2 he
    · by_cases h3 : x ≤ 827499998
      · exact window82_14 x (by omega) h3 he
      · exact window82_15 x (by omega) hx1 he


/-- LEAF: The fifth fifth of the target range, from 828000000 through 829999998, uses four consecutive half-million windows to show that every even number has a prime small complement in the banded list. -/
theorem leaf_chunk82_fifth_fifth : ∀ x : ℕ, 828000000 ≤ x → x ≤ 829999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  by_cases h1 : x ≤ 828499998
  · exact window82_16 x hx0 h1 he
  · by_cases h2 : x ≤ 828999998
    · exact window82_17 x (by omega) h2 he
    · by_cases h3 : x ≤ 829499998
      · exact window82_18 x (by omega) h3 he
      · exact window82_19 x (by omega) hx1 he


/-- Assembly of the split of `cover_chunk82`: the five fifth-range leaves cover the whole interval by four consecutive range comparisons. -/
theorem cover_chunk82_F6821 : ∀ x : ℕ, 820000000 ≤ x → x ≤ 829999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  by_cases h1 : x ≤ 821999998
  · exact leaf_chunk82_first_fifth x hx0 h1 he
  · by_cases h2 : x ≤ 823999998
    · exact leaf_chunk82_second_fifth x (by omega) h2 he
    · by_cases h3 : x ≤ 825999998
      · exact leaf_chunk82_third_fifth x (by omega) h3 he
      · by_cases h4 : x ≤ 827999998
        · exact leaf_chunk82_fourth_fifth x (by omega) h4 he
        · exact leaf_chunk82_fifth_fifth x (by omega) hx1 he

#print axioms cover_chunk82_F6821

end LeanLab.DtRS1998.Table2Band200
