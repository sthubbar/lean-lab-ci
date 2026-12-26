/-
Every window leaf of DecompF6817.lean, P0037 page 207, the F recurrence for
Table 2 page 214 row 200, proved here as fresh declarations so the unit folder
holds the whole chunk. The statements below are character for character the
statements of window1560 to window1579 and of cover_chunk78_F6817 in
DecompF6817.lean, which this file does not edit.

Each window is one Certificate294.offset_window call: lo = x0 + 189 and
W = 899349, since the banded list offsets of Table2Band200 run from 189 to
399539, so every bit index (x - x0) + (d - 189) is at most
499998 + 399350 = 899348 and the sieve reaches to x0 + 189 + 899349, well below
B2 = 31700 * 31700 = 1004890000.

AI wrote the Lean code for REPAIR/free-nv-13~task7974. Binary Goldbach is open.
-/
import LeanLab.DtRS1998.Table2Band200Windows0
import LeanLab.DtRS1998.Certificate294

namespace LeanLab.DtRS1998.DecompF6817Windows7974

open LeanLab.DtRS1998.Table2Band200

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false

/-- P0037 page 207, the F recurrence, window 1560 of the banded list: every even
offset from 780000000 through 780499998 has a prime small complement in the banded list. -/
theorem window1560_F7974 : ∀ x : ℕ, 780000000 ≤ x → x ≤ 780499998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact LeanLab.DtRS1998.Certificate294.offset_window
    (x0 := 780000000) (x1 := 780499998) (lo := 780000189) (W := 899349)
    (Ds := offsets) (by norm_num)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (fun d hd => by have hb := offset_bounds d hd; omega)
    (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))

/-- P0037 page 207, the F recurrence, window 1561 of the banded list: every even
offset from 780500000 through 780999998 has a prime small complement in the banded list. -/
theorem window1561_F7974 : ∀ x : ℕ, 780500000 ≤ x → x ≤ 780999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact LeanLab.DtRS1998.Certificate294.offset_window
    (x0 := 780500000) (x1 := 780999998) (lo := 780500189) (W := 899349)
    (Ds := offsets) (by norm_num)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (fun d hd => by have hb := offset_bounds d hd; omega)
    (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))

/-- P0037 page 207, the F recurrence, window 1562 of the banded list: every even
offset from 781000000 through 781499998 has a prime small complement in the banded list. -/
theorem window1562_F7974 : ∀ x : ℕ, 781000000 ≤ x → x ≤ 781499998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact LeanLab.DtRS1998.Certificate294.offset_window
    (x0 := 781000000) (x1 := 781499998) (lo := 781000189) (W := 899349)
    (Ds := offsets) (by norm_num)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (fun d hd => by have hb := offset_bounds d hd; omega)
    (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))

/-- P0037 page 207, the F recurrence, window 1563 of the banded list: every even
offset from 781500000 through 781999998 has a prime small complement in the banded list. -/
theorem window1563_F7974 : ∀ x : ℕ, 781500000 ≤ x → x ≤ 781999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact LeanLab.DtRS1998.Certificate294.offset_window
    (x0 := 781500000) (x1 := 781999998) (lo := 781500189) (W := 899349)
    (Ds := offsets) (by norm_num)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (fun d hd => by have hb := offset_bounds d hd; omega)
    (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))

/-- P0037 page 207, the F recurrence, window 1564 of the banded list: every even
offset from 782000000 through 782499998 has a prime small complement in the banded list. -/
theorem window1564_F7974 : ∀ x : ℕ, 782000000 ≤ x → x ≤ 782499998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact LeanLab.DtRS1998.Certificate294.offset_window
    (x0 := 782000000) (x1 := 782499998) (lo := 782000189) (W := 899349)
    (Ds := offsets) (by norm_num)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (fun d hd => by have hb := offset_bounds d hd; omega)
    (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))

/-- P0037 page 207, the F recurrence, window 1565 of the banded list: every even
offset from 782500000 through 782999998 has a prime small complement in the banded list. -/
theorem window1565_F7974 : ∀ x : ℕ, 782500000 ≤ x → x ≤ 782999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact LeanLab.DtRS1998.Certificate294.offset_window
    (x0 := 782500000) (x1 := 782999998) (lo := 782500189) (W := 899349)
    (Ds := offsets) (by norm_num)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (fun d hd => by have hb := offset_bounds d hd; omega)
    (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))

/-- P0037 page 207, the F recurrence, window 1566 of the banded list: every even
offset from 783000000 through 783499998 has a prime small complement in the banded list. -/
theorem window1566_F7974 : ∀ x : ℕ, 783000000 ≤ x → x ≤ 783499998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact LeanLab.DtRS1998.Certificate294.offset_window
    (x0 := 783000000) (x1 := 783499998) (lo := 783000189) (W := 899349)
    (Ds := offsets) (by norm_num)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (fun d hd => by have hb := offset_bounds d hd; omega)
    (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))

/-- P0037 page 207, the F recurrence, window 1567 of the banded list: every even
offset from 783500000 through 783999998 has a prime small complement in the banded list. -/
theorem window1567_F7974 : ∀ x : ℕ, 783500000 ≤ x → x ≤ 783999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact LeanLab.DtRS1998.Certificate294.offset_window
    (x0 := 783500000) (x1 := 783999998) (lo := 783500189) (W := 899349)
    (Ds := offsets) (by norm_num)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (fun d hd => by have hb := offset_bounds d hd; omega)
    (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))

/-- P0037 page 207, the F recurrence, window 1568 of the banded list: every even
offset from 784000000 through 784499998 has a prime small complement in the banded list. -/
theorem window1568_F7974 : ∀ x : ℕ, 784000000 ≤ x → x ≤ 784499998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact LeanLab.DtRS1998.Certificate294.offset_window
    (x0 := 784000000) (x1 := 784499998) (lo := 784000189) (W := 899349)
    (Ds := offsets) (by norm_num)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (fun d hd => by have hb := offset_bounds d hd; omega)
    (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))

/-- P0037 page 207, the F recurrence, window 1569 of the banded list: every even
offset from 784500000 through 784999998 has a prime small complement in the banded list. -/
theorem window1569_F7974 : ∀ x : ℕ, 784500000 ≤ x → x ≤ 784999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact LeanLab.DtRS1998.Certificate294.offset_window
    (x0 := 784500000) (x1 := 784999998) (lo := 784500189) (W := 899349)
    (Ds := offsets) (by norm_num)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (fun d hd => by have hb := offset_bounds d hd; omega)
    (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))

/-- P0037 page 207, the F recurrence, window 1570 of the banded list: every even
offset from 785000000 through 785499998 has a prime small complement in the banded list. -/
theorem window1570_F7974 : ∀ x : ℕ, 785000000 ≤ x → x ≤ 785499998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact LeanLab.DtRS1998.Certificate294.offset_window
    (x0 := 785000000) (x1 := 785499998) (lo := 785000189) (W := 899349)
    (Ds := offsets) (by norm_num)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (fun d hd => by have hb := offset_bounds d hd; omega)
    (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))

/-- P0037 page 207, the F recurrence, window 1571 of the banded list: every even
offset from 785500000 through 785999998 has a prime small complement in the banded list. -/
theorem window1571_F7974 : ∀ x : ℕ, 785500000 ≤ x → x ≤ 785999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact LeanLab.DtRS1998.Certificate294.offset_window
    (x0 := 785500000) (x1 := 785999998) (lo := 785500189) (W := 899349)
    (Ds := offsets) (by norm_num)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (fun d hd => by have hb := offset_bounds d hd; omega)
    (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))

/-- P0037 page 207, the F recurrence, window 1572 of the banded list: every even
offset from 786000000 through 786499998 has a prime small complement in the banded list. -/
theorem window1572_F7974 : ∀ x : ℕ, 786000000 ≤ x → x ≤ 786499998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact LeanLab.DtRS1998.Certificate294.offset_window
    (x0 := 786000000) (x1 := 786499998) (lo := 786000189) (W := 899349)
    (Ds := offsets) (by norm_num)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (fun d hd => by have hb := offset_bounds d hd; omega)
    (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))

/-- P0037 page 207, the F recurrence, window 1573 of the banded list: every even
offset from 786500000 through 786999998 has a prime small complement in the banded list. -/
theorem window1573_F7974 : ∀ x : ℕ, 786500000 ≤ x → x ≤ 786999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact LeanLab.DtRS1998.Certificate294.offset_window
    (x0 := 786500000) (x1 := 786999998) (lo := 786500189) (W := 899349)
    (Ds := offsets) (by norm_num)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (fun d hd => by have hb := offset_bounds d hd; omega)
    (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))

/-- P0037 page 207, the F recurrence, window 1574 of the banded list: every even
offset from 787000000 through 787499998 has a prime small complement in the banded list. -/
theorem window1574_F7974 : ∀ x : ℕ, 787000000 ≤ x → x ≤ 787499998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact LeanLab.DtRS1998.Certificate294.offset_window
    (x0 := 787000000) (x1 := 787499998) (lo := 787000189) (W := 899349)
    (Ds := offsets) (by norm_num)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (fun d hd => by have hb := offset_bounds d hd; omega)
    (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))

/-- P0037 page 207, the F recurrence, window 1575 of the banded list: every even
offset from 787500000 through 787999998 has a prime small complement in the banded list. -/
theorem window1575_F7974 : ∀ x : ℕ, 787500000 ≤ x → x ≤ 787999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact LeanLab.DtRS1998.Certificate294.offset_window
    (x0 := 787500000) (x1 := 787999998) (lo := 787500189) (W := 899349)
    (Ds := offsets) (by norm_num)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (fun d hd => by have hb := offset_bounds d hd; omega)
    (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))

/-- P0037 page 207, the F recurrence, window 1576 of the banded list: every even
offset from 788000000 through 788499998 has a prime small complement in the banded list. -/
theorem window1576_F7974 : ∀ x : ℕ, 788000000 ≤ x → x ≤ 788499998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact LeanLab.DtRS1998.Certificate294.offset_window
    (x0 := 788000000) (x1 := 788499998) (lo := 788000189) (W := 899349)
    (Ds := offsets) (by norm_num)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (fun d hd => by have hb := offset_bounds d hd; omega)
    (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))

/-- P0037 page 207, the F recurrence, window 1577 of the banded list: every even
offset from 788500000 through 788999998 has a prime small complement in the banded list. -/
theorem window1577_F7974 : ∀ x : ℕ, 788500000 ≤ x → x ≤ 788999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact LeanLab.DtRS1998.Certificate294.offset_window
    (x0 := 788500000) (x1 := 788999998) (lo := 788500189) (W := 899349)
    (Ds := offsets) (by norm_num)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (fun d hd => by have hb := offset_bounds d hd; omega)
    (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))

/-- P0037 page 207, the F recurrence, window 1578 of the banded list: every even
offset from 789000000 through 789499998 has a prime small complement in the banded list. -/
theorem window1578_F7974 : ∀ x : ℕ, 789000000 ≤ x → x ≤ 789499998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact LeanLab.DtRS1998.Certificate294.offset_window
    (x0 := 789000000) (x1 := 789499998) (lo := 789000189) (W := 899349)
    (Ds := offsets) (by norm_num)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (fun d hd => by have hb := offset_bounds d hd; omega)
    (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))

/-- P0037 page 207, the F recurrence, window 1579 of the banded list: every even
offset from 789500000 through 789999998 has a prime small complement in the banded list. -/
theorem window1579_F7974 : ∀ x : ℕ, 789500000 ≤ x → x ≤ 789999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact LeanLab.DtRS1998.Certificate294.offset_window
    (x0 := 789500000) (x1 := 789999998) (lo := 789500189) (W := 899349)
    (Ds := offsets) (by norm_num)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (fun d hd => by have hb := offset_bounds d hd; omega)
    (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))

/-- Assembly of the 20 windows, character for character the statement of
cover_chunk78_F6817: every even offset from 780000000 through 789999998 has a
prime small complement in the banded list. -/
theorem cover_chunk78_F7974 : ∀ x : ℕ, 780000000 ≤ x → x ≤ 789999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hlo hhi he
  generalize hk : x / 500000 = k
  have h1 : 1560 ≤ k := by omega
  have h2 : k ≤ 1579 := by omega
  interval_cases k
  · exact window1560_F7974 x (by omega) (by omega) he
  · exact window1561_F7974 x (by omega) (by omega) he
  · exact window1562_F7974 x (by omega) (by omega) he
  · exact window1563_F7974 x (by omega) (by omega) he
  · exact window1564_F7974 x (by omega) (by omega) he
  · exact window1565_F7974 x (by omega) (by omega) he
  · exact window1566_F7974 x (by omega) (by omega) he
  · exact window1567_F7974 x (by omega) (by omega) he
  · exact window1568_F7974 x (by omega) (by omega) he
  · exact window1569_F7974 x (by omega) (by omega) he
  · exact window1570_F7974 x (by omega) (by omega) he
  · exact window1571_F7974 x (by omega) (by omega) he
  · exact window1572_F7974 x (by omega) (by omega) he
  · exact window1573_F7974 x (by omega) (by omega) he
  · exact window1574_F7974 x (by omega) (by omega) he
  · exact window1575_F7974 x (by omega) (by omega) he
  · exact window1576_F7974 x (by omega) (by omega) he
  · exact window1577_F7974 x (by omega) (by omega) he
  · exact window1578_F7974 x (by omega) (by omega) he
  · exact window1579_F7974 x (by omega) (by omega) he

end LeanLab.DtRS1998.DecompF6817Windows7974
