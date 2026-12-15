/-
SPLIT of `cover_chunk80` from `LeanLab.DtRS1998.Table2Band200Leaves`.

The target asks that every even offset from 800000000 through 809999998 have a
prime small complement in the banded list. This file cuts that interval into
eight consecutive leaves. Each leaf is a strictly smaller coverage interval,
and the assembly combines them without an open gap.

AI wrote the Lean code. Binary Goldbach is open.
-/
import LeanLab.DtRS1998.Table2Band200Leaves

namespace LeanLab.DtRS1998.Table2Band200

open LeanLab LeanLab.DtRS1998.DQ3

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false

/-- LEAF: Step 1 of 8. Every even offset from 800000000 through 801249998 has a prime small complement in the banded list. -/
theorem leaf_cover_chunk80_1 :
    ∀ x : ℕ, 800000000 ≤ x → x ≤ 801249998 → 2 ∣ x →
      ∃ d ∈ offsets, (x + d).Prime := by
  intro x hlo hhi he
  generalize hk : x / 500000 = k
  have h1 : 1600 ≤ k := by omega
  have h2 : k ≤ 1602 := by omega
  interval_cases k
  · exact Certificate294.offset_window (x0 := 800000000) (x1 := 800499998) (lo := 800000189) (W := 899349)
      (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
      (by decide +kernel) (by decide +kernel) hlo (by omega) (Nat.dvd_sub he (by decide))
  · exact Certificate294.offset_window (x0 := 800500000) (x1 := 800999998) (lo := 800500189) (W := 899349)
      (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
      (by decide +kernel) (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))
  · exact Certificate294.offset_window (x0 := 801000000) (x1 := 801249998) (lo := 801000189) (W := 899349)
      (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
      (by decide +kernel) (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))

/-- LEAF: Step 2 of 8. Every even offset from 801250000 through 802499998 has a prime small complement in the banded list. -/
theorem leaf_cover_chunk80_2 :
    ∀ x : ℕ, 801250000 ≤ x → x ≤ 802499998 → 2 ∣ x →
      ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window
    (x0 := 801250000) (x1 := 802499998) (lo := 801250189) (W := 1649349)
    (Ds := offsets) (by norm_num)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (fun d hd => by have hb := offset_bounds d hd; omega)
    (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- LEAF: Step 3 of 8. Every even offset from 802500000 through 803749998 has a prime small complement in the banded list. -/
theorem leaf_cover_chunk80_3 :
    ∀ x : ℕ, 802500000 ≤ x → x ≤ 803749998 → 2 ∣ x →
      ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window
    (x0 := 802500000) (x1 := 803749998) (lo := 802500189) (W := 1649349)
    (Ds := offsets) (by norm_num)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (fun d hd => by have hb := offset_bounds d hd; omega)
    (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- LEAF: Step 4 of 8. Every even offset from 803750000 through 804999998 has a prime small complement in the banded list. -/
theorem leaf_cover_chunk80_4 :
    ∀ x : ℕ, 803750000 ≤ x → x ≤ 804999998 → 2 ∣ x →
      ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window
    (x0 := 803750000) (x1 := 804999998) (lo := 803750189) (W := 1649349)
    (Ds := offsets) (by norm_num)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (fun d hd => by have hb := offset_bounds d hd; omega)
    (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- LEAF: Step 5 of 8. Every even offset from 805000000 through 806249998 has a prime small complement in the banded list. -/
theorem leaf_cover_chunk80_5 :
    ∀ x : ℕ, 805000000 ≤ x → x ≤ 806249998 → 2 ∣ x →
      ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window
    (x0 := 805000000) (x1 := 806249998) (lo := 805000189) (W := 1649349)
    (Ds := offsets) (by norm_num)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (fun d hd => by have hb := offset_bounds d hd; omega)
    (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- LEAF: Step 6 of 8. Every even offset from 806250000 through 807499998 has a prime small complement in the banded list. -/
theorem leaf_cover_chunk80_6 :
    ∀ x : ℕ, 806250000 ≤ x → x ≤ 807499998 → 2 ∣ x →
      ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window
    (x0 := 806250000) (x1 := 807499998) (lo := 806250189) (W := 1649349)
    (Ds := offsets) (by norm_num)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (fun d hd => by have hb := offset_bounds d hd; omega)
    (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- LEAF: Step 7 of 8. Every even offset from 807500000 through 808749998 has a prime small complement in the banded list. -/
theorem leaf_cover_chunk80_7 :
    ∀ x : ℕ, 807500000 ≤ x → x ≤ 808749998 → 2 ∣ x →
      ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window
    (x0 := 807500000) (x1 := 808749998) (lo := 807500189) (W := 1649349)
    (Ds := offsets) (by norm_num)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (fun d hd => by have hb := offset_bounds d hd; omega)
    (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- LEAF: Step 8 of 8. Every even offset from 808750000 through 809999998 has a prime small complement in the banded list. -/
theorem leaf_cover_chunk80_8 :
    ∀ x : ℕ, 808750000 ≤ x → x ≤ 809999998 → 2 ∣ x →
      ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window
    (x0 := 808750000) (x1 := 809999998) (lo := 808750189) (W := 1649349)
    (Ds := offsets) (by norm_num)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (fun d hd => by have hb := offset_bounds d hd; omega)
    (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- Assembly of the split coverage target. The eight consecutive leaves cover
every even offset from 800000000 through 809999998. -/
theorem cover_chunk80_F6819 : ∀ x : ℕ, 800000000 ≤ x → x ≤ 809999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  generalize hk : x / 1250000 = k
  have h1 : 640 ≤ k := by omega
  have h2 : k ≤ 647 := by omega
  interval_cases k
  · exact leaf_cover_chunk80_1 x (by omega) (by omega) he
  · exact leaf_cover_chunk80_2 x (by omega) (by omega) he
  · exact leaf_cover_chunk80_3 x (by omega) (by omega) he
  · exact leaf_cover_chunk80_4 x (by omega) (by omega) he
  · exact leaf_cover_chunk80_5 x (by omega) (by omega) he
  · exact leaf_cover_chunk80_6 x (by omega) (by omega) he
  · exact leaf_cover_chunk80_7 x (by omega) (by omega) he
  · exact leaf_cover_chunk80_8 x (by omega) (by omega) he

#print axioms cover_chunk80_F6819

end LeanLab.DtRS1998.Table2Band200
