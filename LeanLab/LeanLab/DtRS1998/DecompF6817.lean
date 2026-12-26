/-
SPLIT of cover_chunk78 from Table2Band200Leaves.lean, FREE-nv-14 task6817.
P0037, Deshouillers, te Riele and Saouter 1998, Section 2 page 207 and Table 2
page 214, row log10 B = 200. The chunk covers even offsets 780000000 through
789999998 as 20 windows of 500000 each, window1560 through window1579.
AI wrote the Lean code. Binary Goldbach is open.
-/
import LeanLab.task7974.WindowsF6817
import LeanLab.DtRS1998.Table2Band200Leaves

namespace LeanLab.DtRS1998.DecompF6817

open LeanLab.DtRS1998.Table2Band200

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false

/-- LEAF. P0037 page 207, the F recurrence, window 1560 of the banded list:
every even offset from 780000000 through 780499998 has a prime small complement
in the banded list. One kernel check. -/
theorem window1560 : ∀ x : ℕ, 780000000 ≤ x → x ≤ 780499998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  exact _root_.LeanLab.DtRS1998.DecompF6817Windows7974.window1560_F7974

/-- LEAF. P0037 page 207, the F recurrence, window 1561 of the banded list:
every even offset from 780500000 through 780999998 has a prime small complement
in the banded list. One kernel check. -/
theorem window1561 : ∀ x : ℕ, 780500000 ≤ x → x ≤ 780999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact LeanLab.DtRS1998.Certificate294.offset_window (x0 := 780500000) (x1 := 780999998) (lo := 780500189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))

/-- LEAF. P0037 page 207, the F recurrence, window 1562 of the banded list:
every even offset from 781000000 through 781499998 has a prime small complement
in the banded list. One kernel check. -/
theorem window1562 : ∀ x : ℕ, 781000000 ≤ x → x ≤ 781499998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  exact _root_.LeanLab.DtRS1998.DecompF6817Windows7974.window1562_F7974

/-- LEAF. P0037 page 207, the F recurrence, window 1563 of the banded list:
every even offset from 781500000 through 781999998 has a prime small complement
in the banded list. One kernel check. -/
theorem window1563 : ∀ x : ℕ, 781500000 ≤ x → x ≤ 781999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  exact _root_.LeanLab.DtRS1998.DecompF6817Windows7974.window1563_F7974

/-- LEAF. P0037 page 207, the F recurrence, window 1564 of the banded list:
every even offset from 782000000 through 782499998 has a prime small complement
in the banded list. One kernel check. -/
theorem window1564 : ∀ x : ℕ, 782000000 ≤ x → x ≤ 782499998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact LeanLab.DtRS1998.Certificate294.offset_window (x0 := 782000000) (x1 := 782499998) (lo := 782000189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))

/-- LEAF. P0037 page 207, the F recurrence, window 1565 of the banded list:
every even offset from 782500000 through 782999998 has a prime small complement
in the banded list. One kernel check. -/
theorem window1565 : ∀ x : ℕ, 782500000 ≤ x → x ≤ 782999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  exact _root_.LeanLab.DtRS1998.DecompF6817Windows7974.window1565_F7974

/-- LEAF. P0037 page 207, the F recurrence, window 1566 of the banded list:
every even offset from 783000000 through 783499998 has a prime small complement
in the banded list. One kernel check. -/
theorem window1566 : ∀ x : ℕ, 783000000 ≤ x → x ≤ 783499998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  exact _root_.LeanLab.DtRS1998.DecompF6817Windows7974.window1566_F7974

/-- LEAF. P0037 page 207, the F recurrence, window 1567 of the banded list:
every even offset from 783500000 through 783999998 has a prime small complement
in the banded list. One kernel check. -/
theorem window1567 : ∀ x : ℕ, 783500000 ≤ x → x ≤ 783999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  exact _root_.LeanLab.DtRS1998.DecompF6817Windows7974.window1567_F7974

/-- LEAF. P0037 page 207, the F recurrence, window 1568 of the banded list:
every even offset from 784000000 through 784499998 has a prime small complement
in the banded list. One kernel check. -/
theorem window1568 : ∀ x : ℕ, 784000000 ≤ x → x ≤ 784499998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  exact _root_.LeanLab.DtRS1998.DecompF6817Windows7974.window1568_F7974

/-- LEAF. P0037 page 207, the F recurrence, window 1569 of the banded list:
every even offset from 784500000 through 784999998 has a prime small complement
in the banded list. One kernel check. -/
theorem window1569 : ∀ x : ℕ, 784500000 ≤ x → x ≤ 784999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 784500000) (x1 := 784999998)
    (lo := 784500189) (W := 900000) (Ds := offsets)
    (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- LEAF. P0037 page 207, the F recurrence, window 1570 of the banded list:
every even offset from 785000000 through 785499998 has a prime small complement
in the banded list. One kernel check. -/
theorem window1570 : ∀ x : ℕ, 785000000 ≤ x → x ≤ 785499998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  exact _root_.LeanLab.DtRS1998.DecompF6817Windows7974.window1570_F7974

/-- LEAF. P0037 page 207, the F recurrence, window 1571 of the banded list:
every even offset from 785500000 through 785999998 has a prime small complement
in the banded list. One kernel check. -/
theorem window1571 : ∀ x : ℕ, 785500000 ≤ x → x ≤ 785999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  exact _root_.LeanLab.DtRS1998.DecompF6817Windows7974.window1571_F7974

/-- LEAF. P0037 page 207, the F recurrence, window 1572 of the banded list:
every even offset from 786000000 through 786499998 has a prime small complement
in the banded list. One kernel check. -/
theorem window1572 : ∀ x : ℕ, 786000000 ≤ x → x ≤ 786499998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  exact _root_.LeanLab.DtRS1998.DecompF6817Windows7974.window1572_F7974

/-- LEAF. P0037 page 207, the F recurrence, window 1573 of the banded list:
every even offset from 786500000 through 786999998 has a prime small complement
in the banded list. One kernel check. -/
theorem window1573 : ∀ x : ℕ, 786500000 ≤ x → x ≤ 786999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  exact _root_.LeanLab.DtRS1998.DecompF6817Windows7974.window1573_F7974

/-- LEAF. P0037 page 207, the F recurrence, window 1574 of the banded list:
every even offset from 787000000 through 787499998 has a prime small complement
in the banded list. One kernel check. -/
theorem window1574 : ∀ x : ℕ, 787000000 ≤ x → x ≤ 787499998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  exact _root_.LeanLab.DtRS1998.DecompF6817Windows7974.window1574_F7974

/-- LEAF. P0037 page 207, the F recurrence, window 1575 of the banded list:
every even offset from 787500000 through 787999998 has a prime small complement
in the banded list. One kernel check. -/
theorem window1575 : ∀ x : ℕ, 787500000 ≤ x → x ≤ 787999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  exact _root_.LeanLab.DtRS1998.DecompF6817Windows7974.window1575_F7974

/-- LEAF. P0037 page 207, the F recurrence, window 1576 of the banded list:
every even offset from 788000000 through 788499998 has a prime small complement
in the banded list. One kernel check. -/
theorem window1576 : ∀ x : ℕ, 788000000 ≤ x → x ≤ 788499998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  exact _root_.LeanLab.DtRS1998.DecompF6817Windows7974.window1576_F7974

/-- LEAF. P0037 page 207, the F recurrence, window 1577 of the banded list:
every even offset from 788500000 through 788999998 has a prime small complement
in the banded list. One kernel check. -/
theorem window1577 : ∀ x : ℕ, 788500000 ≤ x → x ≤ 788999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  exact _root_.LeanLab.DtRS1998.DecompF6817Windows7974.window1577_F7974

/-- LEAF. P0037 page 207, the F recurrence, window 1578 of the banded list:
every even offset from 789000000 through 789499998 has a prime small complement
in the banded list. One kernel check. -/
theorem window1578 : ∀ x : ℕ, 789000000 ≤ x → x ≤ 789499998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  exact _root_.LeanLab.DtRS1998.DecompF6817Windows7974.window1578_F7974

/-- LEAF. P0037 page 207, the F recurrence, window 1579 of the banded list:
every even offset from 789500000 through 789999998 has a prime small complement
in the banded list. One kernel check. -/
theorem window1579 : ∀ x : ℕ, 789500000 ≤ x → x ≤ 789999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  exact _root_.LeanLab.DtRS1998.DecompF6817Windows7974.window1579_F7974

/-- Assembly of cover_chunk78 from the 20 window leaves above.
P0037 page 207, the F recurrence, for Table 2 page 214 row 200:
every even offset from 780000000 through 789999998 has a prime small complement
in the banded list. -/
theorem cover_chunk78_F6817 : ∀ x : ℕ, 780000000 ≤ x → x ≤ 789999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hlo hhi he
  generalize hk : x / 500000 = k
  have h1 : 1560 ≤ k := by omega
  have h2 : k ≤ 1579 := by omega
  interval_cases k
  · exact window1560 x (by omega) (by omega) he
  · exact window1561 x (by omega) (by omega) he
  · exact window1562 x (by omega) (by omega) he
  · exact window1563 x (by omega) (by omega) he
  · exact window1564 x (by omega) (by omega) he
  · exact window1565 x (by omega) (by omega) he
  · exact window1566 x (by omega) (by omega) he
  · exact window1567 x (by omega) (by omega) he
  · exact window1568 x (by omega) (by omega) he
  · exact window1569 x (by omega) (by omega) he
  · exact window1570 x (by omega) (by omega) he
  · exact window1571 x (by omega) (by omega) he
  · exact window1572 x (by omega) (by omega) he
  · exact window1573 x (by omega) (by omega) he
  · exact window1574 x (by omega) (by omega) he
  · exact window1575 x (by omega) (by omega) he
  · exact window1576 x (by omega) (by omega) he
  · exact window1577 x (by omega) (by omega) he
  · exact window1578 x (by omega) (by omega) he
  · exact window1579 x (by omega) (by omega) he

end LeanLab.DtRS1998.DecompF6817
