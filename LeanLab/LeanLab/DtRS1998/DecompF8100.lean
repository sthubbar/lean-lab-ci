/-
Decomposition of `cover_chunk34` from `Table2Band200Leaves.lean` into five
consecutive coverage leaves for FREE-nv-13 task8100.

AI wrote the Lean code. Binary Goldbach is open.
-/
import LeanLab.DtRS1998.Table2Band200Data

namespace LeanLab.DtRS1998.Table2Band200

open LeanLab LeanLab.DtRS1998.DQ3

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false

/-- LEAF: window step of the split of `cover_chunk34`, first fifth of the range:
four consecutive half-million kernel checked shifted bitmaps of the banded list
show every even offset from 340000000 through 341999998 has a prime small
complement. -/
theorem leaf_chunk34_0 : ∀ x : ℕ, 340000000 ≤ x → x ≤ 341999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  generalize hk : x / 500000 = k
  have h0 : 680 ≤ k := by omega
  have h1 : k ≤ 683 := by omega
  interval_cases k
  · exact Certificate294.offset_window (x0 := 340000000) (x1 := 340499998)
      (lo := 340000189) (W := 899349) (Ds := offsets)
      (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
      (by decide +kernel) (by decide +kernel)
      (by omega) (by omega) (Nat.dvd_sub he (by decide))
  · exact Certificate294.offset_window (x0 := 340500000) (x1 := 340999998)
      (lo := 340500189) (W := 899349) (Ds := offsets)
      (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
      (by decide +kernel) (by decide +kernel)
      (by omega) (by omega) (Nat.dvd_sub he (by decide))
  · exact Certificate294.offset_window (x0 := 341000000) (x1 := 341499998)
      (lo := 341000189) (W := 899349) (Ds := offsets)
      (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
      (by decide +kernel) (by decide +kernel)
      (by omega) (by omega) (Nat.dvd_sub he (by decide))
  · exact Certificate294.offset_window (x0 := 341500000) (x1 := 341999998)
      (lo := 341500189) (W := 899349) (Ds := offsets)
      (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
      (by decide +kernel) (by decide +kernel)
      (by omega) (by omega) (Nat.dvd_sub he (by decide))

#print axioms leaf_chunk34_0

/-- LEAF: window step of the split of `cover_chunk34`, second fifth of the range:
four consecutive half-million kernel checked shifted bitmaps of the banded list
show every even offset from 342000000 through 343999998 has a prime small
complement. -/
theorem leaf_chunk34_1 : ∀ x : ℕ, 342000000 ≤ x → x ≤ 343999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  generalize hk : x / 500000 = k
  have h0 : 684 ≤ k := by omega
  have h1 : k ≤ 687 := by omega
  interval_cases k
  · exact Certificate294.offset_window (x0 := 342000000) (x1 := 342499998)
      (lo := 342000189) (W := 899349) (Ds := offsets)
      (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
      (by decide +kernel) (by decide +kernel)
      (by omega) (by omega) (Nat.dvd_sub he (by decide))
  · exact Certificate294.offset_window (x0 := 342500000) (x1 := 342999998)
      (lo := 342500189) (W := 899349) (Ds := offsets)
      (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
      (by decide +kernel) (by decide +kernel)
      (by omega) (by omega) (Nat.dvd_sub he (by decide))
  · exact Certificate294.offset_window (x0 := 343000000) (x1 := 343499998)
      (lo := 343000189) (W := 899349) (Ds := offsets)
      (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
      (by decide +kernel) (by decide +kernel)
      (by omega) (by omega) (Nat.dvd_sub he (by decide))
  · exact Certificate294.offset_window (x0 := 343500000) (x1 := 343999998)
      (lo := 343500189) (W := 899349) (Ds := offsets)
      (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
      (by decide +kernel) (by decide +kernel)
      (by omega) (by omega) (Nat.dvd_sub he (by decide))

#print axioms leaf_chunk34_1

/-- LEAF: window step of the split of `cover_chunk34`, third fifth of the range:
four consecutive half-million kernel checked shifted bitmaps of the banded list
show every even offset from 344000000 through 345999998 has a prime small
complement. -/
theorem leaf_chunk34_2 : ∀ x : ℕ, 344000000 ≤ x → x ≤ 345999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  generalize hk : x / 500000 = k
  have h0 : 688 ≤ k := by omega
  have h1 : k ≤ 691 := by omega
  interval_cases k
  · exact Certificate294.offset_window (x0 := 344000000) (x1 := 344499998)
      (lo := 344000189) (W := 899349) (Ds := offsets)
      (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
      (by decide +kernel) (by decide +kernel)
      (by omega) (by omega) (Nat.dvd_sub he (by decide))
  · exact Certificate294.offset_window (x0 := 344500000) (x1 := 344999998)
      (lo := 344500189) (W := 899349) (Ds := offsets)
      (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
      (by decide +kernel) (by decide +kernel)
      (by omega) (by omega) (Nat.dvd_sub he (by decide))
  · exact Certificate294.offset_window (x0 := 345000000) (x1 := 345499998)
      (lo := 345000189) (W := 899349) (Ds := offsets)
      (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
      (by decide +kernel) (by decide +kernel)
      (by omega) (by omega) (Nat.dvd_sub he (by decide))
  · exact Certificate294.offset_window (x0 := 345500000) (x1 := 345999998)
      (lo := 345500189) (W := 899349) (Ds := offsets)
      (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
      (by decide +kernel) (by decide +kernel)
      (by omega) (by omega) (Nat.dvd_sub he (by decide))

#print axioms leaf_chunk34_2

/-- LEAF: window step of the split of `cover_chunk34`, fourth fifth of the range:
four consecutive half-million kernel checked shifted bitmaps of the banded list
show every even offset from 346000000 through 347999998 has a prime small
complement. -/
theorem leaf_chunk34_3 : ∀ x : ℕ, 346000000 ≤ x → x ≤ 347999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  generalize hk : x / 500000 = k
  have h0 : 692 ≤ k := by omega
  have h1 : k ≤ 695 := by omega
  interval_cases k
  · exact Certificate294.offset_window (x0 := 346000000) (x1 := 346499998)
      (lo := 346000189) (W := 899349) (Ds := offsets)
      (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
      (by decide +kernel) (by decide +kernel)
      (by omega) (by omega) (Nat.dvd_sub he (by decide))
  · exact Certificate294.offset_window (x0 := 346500000) (x1 := 346999998)
      (lo := 346500189) (W := 899349) (Ds := offsets)
      (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
      (by decide +kernel) (by decide +kernel)
      (by omega) (by omega) (Nat.dvd_sub he (by decide))
  · exact Certificate294.offset_window (x0 := 347000000) (x1 := 347499998)
      (lo := 347000189) (W := 899349) (Ds := offsets)
      (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
      (by decide +kernel) (by decide +kernel)
      (by omega) (by omega) (Nat.dvd_sub he (by decide))
  · exact Certificate294.offset_window (x0 := 347500000) (x1 := 347999998)
      (lo := 347500189) (W := 899349) (Ds := offsets)
      (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
      (by decide +kernel) (by decide +kernel)
      (by omega) (by omega) (Nat.dvd_sub he (by decide))

#print axioms leaf_chunk34_3

/-- LEAF: window step of the split of `cover_chunk34`, fifth fifth of the range:
four consecutive half-million kernel checked shifted bitmaps of the banded list
show every even offset from 348000000 through 349999998 has a prime small
complement. -/
theorem leaf_chunk34_4 : ∀ x : ℕ, 348000000 ≤ x → x ≤ 349999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  generalize hk : x / 500000 = k
  have h0 : 696 ≤ k := by omega
  have h1 : k ≤ 699 := by omega
  interval_cases k
  · exact Certificate294.offset_window (x0 := 348000000) (x1 := 348499998)
      (lo := 348000189) (W := 899349) (Ds := offsets)
      (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
      (by decide +kernel) (by decide +kernel)
      (by omega) (by omega) (Nat.dvd_sub he (by decide))
  · exact Certificate294.offset_window (x0 := 348500000) (x1 := 348999998)
      (lo := 348500189) (W := 899349) (Ds := offsets)
      (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
      (by decide +kernel) (by decide +kernel)
      (by omega) (by omega) (Nat.dvd_sub he (by decide))
  · exact Certificate294.offset_window (x0 := 349000000) (x1 := 349499998)
      (lo := 349000189) (W := 899349) (Ds := offsets)
      (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
      (by decide +kernel) (by decide +kernel)
      (by omega) (by omega) (Nat.dvd_sub he (by decide))
  · exact Certificate294.offset_window (x0 := 349500000) (x1 := 349999998)
      (lo := 349500189) (W := 899349) (Ds := offsets)
      (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
      (by decide +kernel) (by decide +kernel)
      (by omega) (by omega) (Nat.dvd_sub he (by decide))

#print axioms leaf_chunk34_4

/-- Assembly of the split of `cover_chunk34`: the five fifth-range leaves cover
the whole interval by four consecutive range comparisons, with no sorry. -/
theorem cover_chunk34_F8100 : ∀ x : ℕ, 340000000 ≤ x → x ≤ 349999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  by_cases h1 : x ≤ 341999998
  · exact leaf_chunk34_0 x hx0 h1 he
  · by_cases h2 : x ≤ 343999998
    · exact leaf_chunk34_1 x (by omega) h2 he
    · by_cases h3 : x ≤ 345999998
      · exact leaf_chunk34_2 x (by omega) h3 he
      · by_cases h4 : x ≤ 347999998
        · exact leaf_chunk34_3 x (by omega) h4 he
        · exact leaf_chunk34_4 x (by omega) hx1 he

#print axioms cover_chunk34_F8100

end LeanLab.DtRS1998.Table2Band200
