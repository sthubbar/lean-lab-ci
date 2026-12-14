/-
Decomposition of window1573 in DecompF6817.lean into four quarter windows,
FREE-nv-13 task7974. Repair unit REPAIR/free-nv-13~task7974.

All four quarter leaves are proved here, each by one
Certificate294.offset_window call on a single 125000 wide window. W = 525000
keeps lo + W below B2 = 31700 * 31700 and puts every bit index
(x - x0) + (d - 189) inside the sieve, because the banded list offsets run
from 189 to 399539.

AI wrote the Lean code. Binary Goldbach is open.
-/
import LeanLab.DtRS1998.DecompF6817
import LeanLab.DtRS1998.Certificate294

namespace LeanLab.DtRS1998.DecompF7974

open LeanLab.DtRS1998.Table2Band200

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false

/-- LEAF. First step of the window 1573 split: every even offset from
786500000 through 786624998 has a prime small complement in the banded list. -/
theorem leaf1573_q0 : ∀ x : ℕ, 786500000 ≤ x → x ≤ 786624998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact LeanLab.DtRS1998.Certificate294.offset_window
    (x0 := 786500000) (x1 := 786624998) (lo := 786500189) (W := 525000)
    (Ds := offsets) (by norm_num)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (fun d hd => by have hb := offset_bounds d hd; omega)
    (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))

/-- LEAF. Second step of the window 1573 split: every even offset from
786625000 through 786749998 has a prime small complement in the banded list. -/
theorem leaf1573_q1 : ∀ x : ℕ, 786625000 ≤ x → x ≤ 786749998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact LeanLab.DtRS1998.Certificate294.offset_window
    (x0 := 786625000) (x1 := 786749998) (lo := 786625189) (W := 525000)
    (Ds := offsets) (by norm_num)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (fun d hd => by have hb := offset_bounds d hd; omega)
    (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))

/-- LEAF. Third step of the window 1573 split: every even offset from
786750000 through 786874998 has a prime small complement in the banded list. -/
theorem leaf1573_q2 : ∀ x : ℕ, 786750000 ≤ x → x ≤ 786874998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact LeanLab.DtRS1998.Certificate294.offset_window
    (x0 := 786750000) (x1 := 786874998) (lo := 786750189) (W := 525000)
    (Ds := offsets) (by norm_num)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (fun d hd => by have hb := offset_bounds d hd; omega)
    (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))

/-- LEAF. Fourth step of the window 1573 split: every even offset from
786875000 through 786999998 has a prime small complement in the banded list. -/
theorem leaf1573_q3 : ∀ x : ℕ, 786875000 ≤ x → x ≤ 786999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact LeanLab.DtRS1998.Certificate294.offset_window
    (x0 := 786875000) (x1 := 786999998) (lo := 786875189) (W := 525000)
    (Ds := offsets) (by norm_num)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (fun d hd => by have hb := offset_bounds d hd; omega)
    (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))

/-- Assembly of window1573 from the four quarter-window leaves above. -/
theorem window1573_F7974 : ∀ x : ℕ, 786500000 ≤ x → x ≤ 786999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hlo hhi he
  have hcases : x ≤ 786624998 ∨
      (786625000 ≤ x ∧ x ≤ 786749998) ∨
      (786750000 ≤ x ∧ x ≤ 786874998) ∨
      (786875000 ≤ x ∧ x ≤ 786999998) := by
    omega
  rcases hcases with hcase | hcase | hcase | hcase
  · exact leaf1573_q0 x hlo hcase he
  · exact leaf1573_q1 x hcase.1 hcase.2 he
  · exact leaf1573_q2 x hcase.1 hcase.2 he
  · exact leaf1573_q3 x hcase.1 hcase.2 he


end LeanLab.DtRS1998.DecompF7974
