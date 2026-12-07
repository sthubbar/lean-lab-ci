/-
Decomposition of `cover_chunk73` from `Table2Band200Leaves.lean` into five
consecutive coverage leaves for FREE-cursor task6812.

AI wrote the Lean code. Binary Goldbach is open.
-/
import LeanLab.DtRS1998.Table2Band200Data

namespace LeanLab.DtRS1998.Table2Band200

open LeanLab LeanLab.DtRS1998.DQ3

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false

/-- LEAF: The first fifth of the target range uses four consecutive half-million windows to show that every even number has a prime small complement in the banded list. -/
theorem leaf_chunk73_0 : ∀ x : ℕ, 730000000 ≤ x → x ≤ 731999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  generalize hk : x / 500000 = k
  have h0 : 1460 ≤ k := by omega
  have h1 : k ≤ 1463 := by omega
  interval_cases k
  · exact Certificate294.offset_window (x0 := 730000000) (x1 := 730499998)
      (lo := 730000189) (W := 899349) (Ds := offsets)
      (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
      (by decide +kernel) (by decide +kernel)
      (by omega) (by omega) (Nat.dvd_sub he (by decide))
  · exact Certificate294.offset_window (x0 := 730500000) (x1 := 730999998)
      (lo := 730500189) (W := 899349) (Ds := offsets)
      (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
      (by decide +kernel) (by decide +kernel)
      (by omega) (by omega) (Nat.dvd_sub he (by decide))
  · exact Certificate294.offset_window (x0 := 731000000) (x1 := 731499998)
      (lo := 731000189) (W := 899349) (Ds := offsets)
      (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
      (by decide +kernel) (by decide +kernel)
      (by omega) (by omega) (Nat.dvd_sub he (by decide))
  · exact Certificate294.offset_window (x0 := 731500000) (x1 := 731999998)
      (lo := 731500189) (W := 899349) (Ds := offsets)
      (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
      (by decide +kernel) (by decide +kernel)
      (by omega) (by omega) (Nat.dvd_sub he (by decide))

#print axioms leaf_chunk73_0

/-- LEAF: The second fifth of the target range uses four consecutive half-million windows to show that every even number has a prime small complement in the banded list. -/
theorem leaf_chunk73_1 : ∀ x : ℕ, 732000000 ≤ x → x ≤ 733999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  generalize hk : x / 500000 = k
  have h0 : 1464 ≤ k := by omega
  have h1 : k ≤ 1467 := by omega
  interval_cases k
  · exact Certificate294.offset_window (x0 := 732000000) (x1 := 732499998)
      (lo := 732000189) (W := 899349) (Ds := offsets)
      (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
      (by decide +kernel) (by decide +kernel)
      (by omega) (by omega) (Nat.dvd_sub he (by decide))
  · exact Certificate294.offset_window (x0 := 732500000) (x1 := 732999998)
      (lo := 732500189) (W := 899349) (Ds := offsets)
      (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
      (by decide +kernel) (by decide +kernel)
      (by omega) (by omega) (Nat.dvd_sub he (by decide))
  · exact Certificate294.offset_window (x0 := 733000000) (x1 := 733499998)
      (lo := 733000189) (W := 899349) (Ds := offsets)
      (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
      (by decide +kernel) (by decide +kernel)
      (by omega) (by omega) (Nat.dvd_sub he (by decide))
  · exact Certificate294.offset_window (x0 := 733500000) (x1 := 733999998)
      (lo := 733500189) (W := 899349) (Ds := offsets)
      (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
      (by decide +kernel) (by decide +kernel)
      (by omega) (by omega) (Nat.dvd_sub he (by decide))

#print axioms leaf_chunk73_1

/-- LEAF: The third fifth of the target range uses four consecutive half-million windows to show that every even number has a prime small complement in the banded list. -/
theorem leaf_chunk73_2 : ∀ x : ℕ, 734000000 ≤ x → x ≤ 735999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  generalize hk : x / 500000 = k
  have h0 : 1468 ≤ k := by omega
  have h1 : k ≤ 1471 := by omega
  interval_cases k
  · exact Certificate294.offset_window (x0 := 734000000) (x1 := 734499998)
      (lo := 734000189) (W := 899349) (Ds := offsets)
      (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
      (by decide +kernel) (by decide +kernel)
      (by omega) (by omega) (Nat.dvd_sub he (by decide))
  · exact Certificate294.offset_window (x0 := 734500000) (x1 := 734999998)
      (lo := 734500189) (W := 899349) (Ds := offsets)
      (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
      (by decide +kernel) (by decide +kernel)
      (by omega) (by omega) (Nat.dvd_sub he (by decide))
  · exact Certificate294.offset_window (x0 := 735000000) (x1 := 735499998)
      (lo := 735000189) (W := 899349) (Ds := offsets)
      (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
      (by decide +kernel) (by decide +kernel)
      (by omega) (by omega) (Nat.dvd_sub he (by decide))
  · exact Certificate294.offset_window (x0 := 735500000) (x1 := 735999998)
      (lo := 735500189) (W := 899349) (Ds := offsets)
      (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
      (by decide +kernel) (by decide +kernel)
      (by omega) (by omega) (Nat.dvd_sub he (by decide))

#print axioms leaf_chunk73_2

/-- LEAF: The fourth fifth of the target range uses four consecutive half-million windows to show that every even number has a prime small complement in the banded list. -/
theorem leaf_chunk73_3 : ∀ x : ℕ, 736000000 ≤ x → x ≤ 737999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  generalize hk : x / 500000 = k
  have h0 : 1472 ≤ k := by omega
  have h1 : k ≤ 1475 := by omega
  interval_cases k
  · exact Certificate294.offset_window (x0 := 736000000) (x1 := 736499998)
      (lo := 736000189) (W := 899349) (Ds := offsets)
      (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
      (by decide +kernel) (by decide +kernel)
      (by omega) (by omega) (Nat.dvd_sub he (by decide))
  · exact Certificate294.offset_window (x0 := 736500000) (x1 := 736999998)
      (lo := 736500189) (W := 899349) (Ds := offsets)
      (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
      (by decide +kernel) (by decide +kernel)
      (by omega) (by omega) (Nat.dvd_sub he (by decide))
  · exact Certificate294.offset_window (x0 := 737000000) (x1 := 737499998)
      (lo := 737000189) (W := 899349) (Ds := offsets)
      (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
      (by decide +kernel) (by decide +kernel)
      (by omega) (by omega) (Nat.dvd_sub he (by decide))
  · exact Certificate294.offset_window (x0 := 737500000) (x1 := 737999998)
      (lo := 737500189) (W := 899349) (Ds := offsets)
      (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
      (by decide +kernel) (by decide +kernel)
      (by omega) (by omega) (Nat.dvd_sub he (by decide))

#print axioms leaf_chunk73_3

/-- LEAF: The fifth fifth of the target range uses four consecutive half-million windows to show that every even number has a prime small complement in the banded list. -/
theorem leaf_chunk73_4 : ∀ x : ℕ, 738000000 ≤ x → x ≤ 739999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  generalize hk : x / 500000 = k
  have h0 : 1476 ≤ k := by omega
  have h1 : k ≤ 1479 := by omega
  interval_cases k
  · exact Certificate294.offset_window (x0 := 738000000) (x1 := 738499998)
      (lo := 738000189) (W := 899349) (Ds := offsets)
      (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
      (by decide +kernel) (by decide +kernel)
      (by omega) (by omega) (Nat.dvd_sub he (by decide))
  · exact Certificate294.offset_window (x0 := 738500000) (x1 := 738999998)
      (lo := 738500189) (W := 899349) (Ds := offsets)
      (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
      (by decide +kernel) (by decide +kernel)
      (by omega) (by omega) (Nat.dvd_sub he (by decide))
  · exact Certificate294.offset_window (x0 := 739000000) (x1 := 739499998)
      (lo := 739000189) (W := 899349) (Ds := offsets)
      (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
      (by decide +kernel) (by decide +kernel)
      (by omega) (by omega) (Nat.dvd_sub he (by decide))
  · exact Certificate294.offset_window (x0 := 739500000) (x1 := 739999998)
      (lo := 739500189) (W := 899349) (Ds := offsets)
      (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
      (by decide +kernel) (by decide +kernel)
      (by omega) (by omega) (Nat.dvd_sub he (by decide))

#print axioms leaf_chunk73_4

/-- Assembly of the split of `cover_chunk73`: the five fifth-range leaves cover the whole interval by four consecutive range comparisons. -/
theorem cover_chunk73_F6812 : ∀ x : ℕ, 730000000 ≤ x → x ≤ 739999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  by_cases h1 : x ≤ 731999998
  · exact leaf_chunk73_0 x hx0 h1 he
  · by_cases h2 : x ≤ 733999998
    · exact leaf_chunk73_1 x (by omega) h2 he
    · by_cases h3 : x ≤ 735999998
      · exact leaf_chunk73_2 x (by omega) h3 he
      · by_cases h4 : x ≤ 737999998
        · exact leaf_chunk73_3 x (by omega) h4 he
        · exact leaf_chunk73_4 x (by omega) hx1 he

#print axioms cover_chunk73_F6812

end LeanLab.DtRS1998.Table2Band200
