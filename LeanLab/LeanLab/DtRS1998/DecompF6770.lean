/-
Decomposition of `cover_chunk51` from `Table2Band200Leaves.lean` into four
consecutive coverage leaves for FREE-nv-7 task6770.

AI wrote the Lean code. Binary Goldbach is open.
-/
import LeanLab.DtRS1998.Table2Band200Data

namespace LeanLab.DtRS1998.Table2Band200

open LeanLab LeanLab.DtRS1998.DQ3

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false

/-- LEAF: The first fifth of the target range uses five consecutive half-million windows to show that every even number has a prime small complement in the banded list. -/
theorem leaf_chunk51_first_fifth : ∀ x : ℕ, 510000000 ≤ x → x ≤ 512499998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  generalize hk : x / 500000 = k
  have h1 : 1020 ≤ k := by omega
  have h2 : k ≤ 1024 := by omega
  interval_cases k
  · exact Certificate294.offset_window (x0 := 510000000) (x1 := 510499998) (lo := 510000189) (W := 899349)
      (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
      (by decide +kernel) (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))
  · exact Certificate294.offset_window (x0 := 510500000) (x1 := 510999998) (lo := 510500189) (W := 899349)
      (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
      (by decide +kernel) (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))
  · exact Certificate294.offset_window (x0 := 511000000) (x1 := 511499998) (lo := 511000189) (W := 899349)
      (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
      (by decide +kernel) (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))
  · exact Certificate294.offset_window (x0 := 511500000) (x1 := 511999998) (lo := 511500189) (W := 899349)
      (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
      (by decide +kernel) (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))
  · exact Certificate294.offset_window (x0 := 512000000) (x1 := 512499998) (lo := 512000189) (W := 899349)
      (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
      (by decide +kernel) (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))

/-- LEAF: The second fifth of the target range uses five consecutive half-million windows to show that every even number has a prime small complement in the banded list. -/
theorem leaf_chunk51_second_fifth : ∀ x : ℕ, 512500000 ≤ x → x ≤ 514999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  generalize hk : x / 500000 = k
  have h1 : 1025 ≤ k := by omega
  have h2 : k ≤ 1029 := by omega
  interval_cases k
  · exact Certificate294.offset_window (x0 := 512500000) (x1 := 512999998) (lo := 512500189) (W := 899349)
      (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
      (by decide +kernel) (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))
  · exact Certificate294.offset_window (x0 := 513000000) (x1 := 513499998) (lo := 513000189) (W := 899349)
      (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
      (by decide +kernel) (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))
  · exact Certificate294.offset_window (x0 := 513500000) (x1 := 513999998) (lo := 513500189) (W := 899349)
      (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
      (by decide +kernel) (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))
  · exact Certificate294.offset_window (x0 := 514000000) (x1 := 514499998) (lo := 514000189) (W := 899349)
      (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
      (by decide +kernel) (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))
  · exact Certificate294.offset_window (x0 := 514500000) (x1 := 514999998) (lo := 514500189) (W := 899349)
      (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
      (by decide +kernel) (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))

/-- LEAF: The third fifth of the target range uses five consecutive half-million windows to show that every even number has a prime small complement in the banded list. -/
theorem leaf_chunk51_third_fifth : ∀ x : ℕ, 515000000 ≤ x → x ≤ 517499998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  generalize hk : x / 500000 = k
  have h1 : 1030 ≤ k := by omega
  have h2 : k ≤ 1034 := by omega
  interval_cases k
  · exact Certificate294.offset_window (x0 := 515000000) (x1 := 515499998) (lo := 515000189) (W := 899349)
      (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
      (by decide +kernel) (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))
  · exact Certificate294.offset_window (x0 := 515500000) (x1 := 515999998) (lo := 515500189) (W := 899349)
      (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
      (by decide +kernel) (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))
  · exact Certificate294.offset_window (x0 := 516000000) (x1 := 516499998) (lo := 516000189) (W := 899349)
      (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
      (by decide +kernel) (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))
  · exact Certificate294.offset_window (x0 := 516500000) (x1 := 516999998) (lo := 516500189) (W := 899349)
      (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
      (by decide +kernel) (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))
  · exact Certificate294.offset_window (x0 := 517000000) (x1 := 517499998) (lo := 517000189) (W := 899349)
      (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
      (by decide +kernel) (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))

/-- LEAF: The fourth fifth of the target range uses five consecutive half-million windows to show that every even number has a prime small complement in the banded list. -/
theorem leaf_chunk51_fourth_fifth : ∀ x : ℕ, 517500000 ≤ x → x ≤ 519999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  generalize hk : x / 500000 = k
  have h1 : 1035 ≤ k := by omega
  have h2 : k ≤ 1039 := by omega
  interval_cases k
  · exact Certificate294.offset_window (x0 := 517500000) (x1 := 517999998) (lo := 517500189) (W := 899349)
      (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
      (by decide +kernel) (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))
  · exact Certificate294.offset_window (x0 := 518000000) (x1 := 518499998) (lo := 518000189) (W := 899349)
      (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
      (by decide +kernel) (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))
  · exact Certificate294.offset_window (x0 := 518500000) (x1 := 518999998) (lo := 518500189) (W := 899349)
      (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
      (by decide +kernel) (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))
  · exact Certificate294.offset_window (x0 := 519000000) (x1 := 519499998) (lo := 519000189) (W := 899349)
      (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
      (by decide +kernel) (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))
  · exact Certificate294.offset_window (x0 := 519500000) (x1 := 519999998) (lo := 519500189) (W := 899349)
      (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
      (by decide +kernel) (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))

/-- Assembly of the split of `cover_chunk51`: the four fifth-range leaves cover the whole interval by three consecutive range comparisons. -/
theorem cover_chunk51_F6770 : ∀ x : ℕ, 510000000 ≤ x → x ≤ 519999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  by_cases h1 : x ≤ 512499998
  · exact leaf_chunk51_first_fifth x hx0 h1 he
  · by_cases h2 : x ≤ 514999998
    · exact leaf_chunk51_second_fifth x (by omega) h2 he
    · by_cases h3 : x ≤ 517499998
      · exact leaf_chunk51_third_fifth x (by omega) h3 he
      · exact leaf_chunk51_fourth_fifth x (by omega) hx1 he

#print axioms cover_chunk51_F6770

end LeanLab.DtRS1998.Table2Band200
