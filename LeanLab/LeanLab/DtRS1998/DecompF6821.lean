/-
Decomposition of `cover_chunk82` from `Table2Band200Leaves.lean` into five
consecutive coverage leaves for FREE-nv-8 task6821.

AI wrote the Lean code. Binary Goldbach is open.
-/
import LeanLab.DtRS1998.Table2Band200Data

namespace LeanLab.DtRS1998.Table2Band200

open LeanLab LeanLab.DtRS1998.DQ3

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false

/-- LEAF: The first fifth of the target range, from 820000000 through 821999998, uses four consecutive half-million windows to show that every even number has a prime small complement in the banded list. -/
theorem leaf_chunk82_first_fifth : ∀ x : ℕ, 820000000 ≤ x → x ≤ 821999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  by_cases h0 : x ≤ 820499998
  · exact Certificate294.offset_window (x0 := 820000000) (x1 := 820499998)
      (lo := 820000189) (W := 899349) (Ds := offsets)
      (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
      (by decide +kernel) (by decide +kernel) (by omega) (by omega)
      (Nat.dvd_sub he (by decide))
  · by_cases h1 : x ≤ 820999998
    · exact Certificate294.offset_window (x0 := 820500000) (x1 := 820999998)
        (lo := 820500189) (W := 899349) (Ds := offsets)
        (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
        (by decide +kernel) (by decide +kernel) (by omega) (by omega)
        (Nat.dvd_sub he (by decide))
    · by_cases h2 : x ≤ 821499998
      · exact Certificate294.offset_window (x0 := 821000000) (x1 := 821499998)
          (lo := 821000189) (W := 899349) (Ds := offsets)
          (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
          (by decide +kernel) (by decide +kernel) (by omega) (by omega)
          (Nat.dvd_sub he (by decide))
      · exact Certificate294.offset_window (x0 := 821500000) (x1 := 821999998)
          (lo := 821500189) (W := 899349) (Ds := offsets)
          (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
          (by decide +kernel) (by decide +kernel) (by omega) (by omega)
          (Nat.dvd_sub he (by decide))

/-- LEAF: The second fifth of the target range, from 822000000 through 823999998, uses four consecutive half-million windows to show that every even number has a prime small complement in the banded list. -/
theorem leaf_chunk82_second_fifth : ∀ x : ℕ, 822000000 ≤ x → x ≤ 823999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  by_cases h0 : x ≤ 822499998
  · exact Certificate294.offset_window (x0 := 822000000) (x1 := 822499998)
      (lo := 822000189) (W := 899349) (Ds := offsets)
      (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
      (by decide +kernel) (by decide +kernel) (by omega) (by omega)
      (Nat.dvd_sub he (by decide))
  · by_cases h1 : x ≤ 822999998
    · exact Certificate294.offset_window (x0 := 822500000) (x1 := 822999998)
        (lo := 822500189) (W := 899349) (Ds := offsets)
        (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
        (by decide +kernel) (by decide +kernel) (by omega) (by omega)
        (Nat.dvd_sub he (by decide))
    · by_cases h2 : x ≤ 823499998
      · exact Certificate294.offset_window (x0 := 823000000) (x1 := 823499998)
          (lo := 823000189) (W := 899349) (Ds := offsets)
          (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
          (by decide +kernel) (by decide +kernel) (by omega) (by omega)
          (Nat.dvd_sub he (by decide))
      · exact Certificate294.offset_window (x0 := 823500000) (x1 := 823999998)
          (lo := 823500189) (W := 899349) (Ds := offsets)
          (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
          (by decide +kernel) (by decide +kernel) (by omega) (by omega)
          (Nat.dvd_sub he (by decide))

/-- LEAF: The third fifth of the target range, from 824000000 through 825999998, uses four consecutive half-million windows to show that every even number has a prime small complement in the banded list. -/
theorem leaf_chunk82_third_fifth : ∀ x : ℕ, 824000000 ≤ x → x ≤ 825999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  by_cases h0 : x ≤ 824499998
  · exact Certificate294.offset_window (x0 := 824000000) (x1 := 824499998)
      (lo := 824000189) (W := 899349) (Ds := offsets)
      (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
      (by decide +kernel) (by decide +kernel) (by omega) (by omega)
      (Nat.dvd_sub he (by decide))
  · by_cases h1 : x ≤ 824999998
    · exact Certificate294.offset_window (x0 := 824500000) (x1 := 824999998)
        (lo := 824500189) (W := 899349) (Ds := offsets)
        (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
        (by decide +kernel) (by decide +kernel) (by omega) (by omega)
        (Nat.dvd_sub he (by decide))
    · by_cases h2 : x ≤ 825499998
      · exact Certificate294.offset_window (x0 := 825000000) (x1 := 825499998)
          (lo := 825000189) (W := 899349) (Ds := offsets)
          (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
          (by decide +kernel) (by decide +kernel) (by omega) (by omega)
          (Nat.dvd_sub he (by decide))
      · exact Certificate294.offset_window (x0 := 825500000) (x1 := 825999998)
          (lo := 825500189) (W := 899349) (Ds := offsets)
          (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
          (by decide +kernel) (by decide +kernel) (by omega) (by omega)
          (Nat.dvd_sub he (by decide))

/-- LEAF: The fourth fifth of the target range, from 826000000 through 827999998, uses four consecutive half-million windows to show that every even number has a prime small complement in the banded list. -/
theorem leaf_chunk82_fourth_fifth : ∀ x : ℕ, 826000000 ≤ x → x ≤ 827999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  by_cases h0 : x ≤ 826499998
  · exact Certificate294.offset_window (x0 := 826000000) (x1 := 826499998)
      (lo := 826000189) (W := 899349) (Ds := offsets)
      (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
      (by decide +kernel) (by decide +kernel) (by omega) (by omega)
      (Nat.dvd_sub he (by decide))
  · by_cases h1 : x ≤ 826999998
    · exact Certificate294.offset_window (x0 := 826500000) (x1 := 826999998)
        (lo := 826500189) (W := 899349) (Ds := offsets)
        (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
        (by decide +kernel) (by decide +kernel) (by omega) (by omega)
        (Nat.dvd_sub he (by decide))
    · by_cases h2 : x ≤ 827499998
      · exact Certificate294.offset_window (x0 := 827000000) (x1 := 827499998)
          (lo := 827000189) (W := 899349) (Ds := offsets)
          (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
          (by decide +kernel) (by decide +kernel) (by omega) (by omega)
          (Nat.dvd_sub he (by decide))
      · exact Certificate294.offset_window (x0 := 827500000) (x1 := 827999998)
          (lo := 827500189) (W := 899349) (Ds := offsets)
          (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
          (by decide +kernel) (by decide +kernel) (by omega) (by omega)
          (Nat.dvd_sub he (by decide))

/-- LEAF: The fifth fifth of the target range, from 828000000 through 829999998, uses four consecutive half-million windows to show that every even number has a prime small complement in the banded list. -/
theorem leaf_chunk82_fifth_fifth : ∀ x : ℕ, 828000000 ≤ x → x ≤ 829999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  by_cases h0 : x ≤ 828499998
  · exact Certificate294.offset_window (x0 := 828000000) (x1 := 828499998)
      (lo := 828000189) (W := 899349) (Ds := offsets)
      (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
      (by decide +kernel) (by decide +kernel) (by omega) (by omega)
      (Nat.dvd_sub he (by decide))
  · by_cases h1 : x ≤ 828999998
    · exact Certificate294.offset_window (x0 := 828500000) (x1 := 828999998)
        (lo := 828500189) (W := 899349) (Ds := offsets)
        (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
        (by decide +kernel) (by decide +kernel) (by omega) (by omega)
        (Nat.dvd_sub he (by decide))
    · by_cases h2 : x ≤ 829499998
      · exact Certificate294.offset_window (x0 := 829000000) (x1 := 829499998)
          (lo := 829000189) (W := 899349) (Ds := offsets)
          (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
          (by decide +kernel) (by decide +kernel) (by omega) (by omega)
          (Nat.dvd_sub he (by decide))
      · exact Certificate294.offset_window (x0 := 829500000) (x1 := 829999998)
          (lo := 829500189) (W := 899349) (Ds := offsets)
          (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
          (by decide +kernel) (by decide +kernel) (by omega) (by omega)
          (Nat.dvd_sub he (by decide))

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
