/-
The ten tenth-of-a-window leaves of two sibling units, proved here under fresh
names with their statements character for character unchanged:
leaf_window1560_1 to leaf_window1560_5 of DecompF7951.lean (FREE-nv-11
task7951, its split of window1560) and window1564_part0 to window1564_part4 of
DecompF7960.lean (its split of window1564). Those two files keep their own
statements and their own sorries; this file does not edit them.

Each leaf is one Certificate294.offset_window call: lo = x0 + 189 and
W = 500000, since the banded list offsets of Table2Band200 run from 189 to
399539, so every bit index (x - x0) + (d - 189) is at most
99998 + 399350 = 499348 while the sieve reaches to x0 + 500189, well below
B2 = 31700 * 31700 = 1004890000.

AI wrote the Lean code for REPAIR/free-nv-13~task7974. Binary Goldbach is open.
-/
import LeanLab.DtRS1998.DecompF6817
import LeanLab.DtRS1998.Certificate294

namespace LeanLab.DtRS1998.LeavesF7951F7960

open LeanLab.DtRS1998.Table2Band200

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false

/-- The statement of leaf_window1560_1 in its own unit, unchanged: every even offset from
780000000 through 780099998 has a prime small complement in the banded list. -/
theorem leaf_window1560_1_F7974 : ∀ x : ℕ, 780000000 ≤ x → x ≤ 780099998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact LeanLab.DtRS1998.Certificate294.offset_window
    (x0 := 780000000) (x1 := 780099998) (lo := 780000189) (W := 500000)
    (Ds := offsets) (by norm_num)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (fun d hd => by have hb := offset_bounds d hd; omega)
    (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))

/-- The statement of leaf_window1560_2 in its own unit, unchanged: every even offset from
780100000 through 780199998 has a prime small complement in the banded list. -/
theorem leaf_window1560_2_F7974 : ∀ x : ℕ, 780100000 ≤ x → x ≤ 780199998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact LeanLab.DtRS1998.Certificate294.offset_window
    (x0 := 780100000) (x1 := 780199998) (lo := 780100189) (W := 500000)
    (Ds := offsets) (by norm_num)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (fun d hd => by have hb := offset_bounds d hd; omega)
    (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))

/-- The statement of leaf_window1560_3 in its own unit, unchanged: every even offset from
780200000 through 780299998 has a prime small complement in the banded list. -/
theorem leaf_window1560_3_F7974 : ∀ x : ℕ, 780200000 ≤ x → x ≤ 780299998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact LeanLab.DtRS1998.Certificate294.offset_window
    (x0 := 780200000) (x1 := 780299998) (lo := 780200189) (W := 500000)
    (Ds := offsets) (by norm_num)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (fun d hd => by have hb := offset_bounds d hd; omega)
    (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))

/-- The statement of leaf_window1560_4 in its own unit, unchanged: every even offset from
780300000 through 780399998 has a prime small complement in the banded list. -/
theorem leaf_window1560_4_F7974 : ∀ x : ℕ, 780300000 ≤ x → x ≤ 780399998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact LeanLab.DtRS1998.Certificate294.offset_window
    (x0 := 780300000) (x1 := 780399998) (lo := 780300189) (W := 500000)
    (Ds := offsets) (by norm_num)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (fun d hd => by have hb := offset_bounds d hd; omega)
    (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))

/-- The statement of leaf_window1560_5 in its own unit, unchanged: every even offset from
780400000 through 780499998 has a prime small complement in the banded list. -/
theorem leaf_window1560_5_F7974 : ∀ x : ℕ, 780400000 ≤ x → x ≤ 780499998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact LeanLab.DtRS1998.Certificate294.offset_window
    (x0 := 780400000) (x1 := 780499998) (lo := 780400189) (W := 500000)
    (Ds := offsets) (by norm_num)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (fun d hd => by have hb := offset_bounds d hd; omega)
    (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))

/-- The statement of window1564_part0 in its own unit, unchanged: every even offset from
782000000 through 782099998 has a prime small complement in the banded list. -/
theorem window1564_part0_F7974 : ∀ x : ℕ, 782000000 ≤ x → x ≤ 782099998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact LeanLab.DtRS1998.Certificate294.offset_window
    (x0 := 782000000) (x1 := 782099998) (lo := 782000189) (W := 500000)
    (Ds := offsets) (by norm_num)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (fun d hd => by have hb := offset_bounds d hd; omega)
    (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))

/-- The statement of window1564_part1 in its own unit, unchanged: every even offset from
782100000 through 782199998 has a prime small complement in the banded list. -/
theorem window1564_part1_F7974 : ∀ x : ℕ, 782100000 ≤ x → x ≤ 782199998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact LeanLab.DtRS1998.Certificate294.offset_window
    (x0 := 782100000) (x1 := 782199998) (lo := 782100189) (W := 500000)
    (Ds := offsets) (by norm_num)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (fun d hd => by have hb := offset_bounds d hd; omega)
    (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))

/-- The statement of window1564_part2 in its own unit, unchanged: every even offset from
782200000 through 782299998 has a prime small complement in the banded list. -/
theorem window1564_part2_F7974 : ∀ x : ℕ, 782200000 ≤ x → x ≤ 782299998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact LeanLab.DtRS1998.Certificate294.offset_window
    (x0 := 782200000) (x1 := 782299998) (lo := 782200189) (W := 500000)
    (Ds := offsets) (by norm_num)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (fun d hd => by have hb := offset_bounds d hd; omega)
    (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))

/-- The statement of window1564_part3 in its own unit, unchanged: every even offset from
782300000 through 782399998 has a prime small complement in the banded list. -/
theorem window1564_part3_F7974 : ∀ x : ℕ, 782300000 ≤ x → x ≤ 782399998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact LeanLab.DtRS1998.Certificate294.offset_window
    (x0 := 782300000) (x1 := 782399998) (lo := 782300189) (W := 500000)
    (Ds := offsets) (by norm_num)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (fun d hd => by have hb := offset_bounds d hd; omega)
    (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))

/-- The statement of window1564_part4 in its own unit, unchanged: every even offset from
782400000 through 782499998 has a prime small complement in the banded list. -/
theorem window1564_part4_F7974 : ∀ x : ℕ, 782400000 ≤ x → x ≤ 782499998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact LeanLab.DtRS1998.Certificate294.offset_window
    (x0 := 782400000) (x1 := 782499998) (lo := 782400189) (W := 500000)
    (Ds := offsets) (by norm_num)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (fun d hd => by have hb := offset_bounds d hd; omega)
    (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))


end LeanLab.DtRS1998.LeavesF7951F7960
