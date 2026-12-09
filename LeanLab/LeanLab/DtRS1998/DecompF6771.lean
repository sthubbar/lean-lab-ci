/-
SPLIT of cover_chunk52 for FREE-nv-8 task6771.
AI wrote this Lean code. Binary Goldbach is open.
The target theorem cover_chunk52 in Table2Band200Leaves covers the even offsets
520000000 through 529999998 of the banded list of Table 2 row 200. This file
splits that range into the 20 kernel windows of width 500000, window 1040
through window 1059, each one a strictly smaller interval of the same kind, and
assembles them into cover_chunk52_F6771 with the identical statement.
-/
import LeanLab.DtRS1998.Table2Band200Leaves

namespace LeanLab.DtRS1998.DecompF6771

open LeanLab LeanLab.DtRS1998.DQ3 LeanLab.DtRS1998.Table2Band200

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false

/-- LEAF. Step one of the split: every even offset from 520000000 through
520499998 has a prime small complement in the banded list. One kernel window
of width 500000, strictly inside the target range. -/
theorem leaf_window1040 : ∀ x : ℕ, 520000000 ≤ x → x ≤ 520499998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 520000000) (x1 := 520499998) (lo := 520000189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- LEAF. Step two of the split: every even offset from 520500000 through
520999998 has a prime small complement in the banded list. One kernel window
of width 500000, strictly inside the target range. -/
theorem leaf_window1041 : ∀ x : ℕ, 520500000 ≤ x → x ≤ 520999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 520500000) (x1 := 520999998) (lo := 520500189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- LEAF. Step three of the split: every even offset from 521000000 through
521499998 has a prime small complement in the banded list. One kernel window
of width 500000, strictly inside the target range. -/
theorem leaf_window1042 : ∀ x : ℕ, 521000000 ≤ x → x ≤ 521499998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 521000000) (x1 := 521499998) (lo := 521000189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- LEAF. Step four of the split: every even offset from 521500000 through
521999998 has a prime small complement in the banded list. One kernel window
of width 500000, strictly inside the target range. -/
theorem leaf_window1043 : ∀ x : ℕ, 521500000 ≤ x → x ≤ 521999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 521500000) (x1 := 521999998) (lo := 521500189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- LEAF. Step five of the split: every even offset from 522000000 through
522499998 has a prime small complement in the banded list. One kernel window
of width 500000, strictly inside the target range. -/
theorem leaf_window1044 : ∀ x : ℕ, 522000000 ≤ x → x ≤ 522499998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 522000000) (x1 := 522499998) (lo := 522000189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- LEAF. Step six of the split: every even offset from 522500000 through
522999998 has a prime small complement in the banded list. One kernel window
of width 500000, strictly inside the target range. -/
theorem leaf_window1045 : ∀ x : ℕ, 522500000 ≤ x → x ≤ 522999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 522500000) (x1 := 522999998) (lo := 522500189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- LEAF. Step seven of the split: every even offset from 523000000 through
523499998 has a prime small complement in the banded list. One kernel window
of width 500000, strictly inside the target range. -/
theorem leaf_window1046 : ∀ x : ℕ, 523000000 ≤ x → x ≤ 523499998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 523000000) (x1 := 523499998) (lo := 523000189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- LEAF. Step eight of the split: every even offset from 523500000 through
523999998 has a prime small complement in the banded list. One kernel window
of width 500000, strictly inside the target range. -/
theorem leaf_window1047 : ∀ x : ℕ, 523500000 ≤ x → x ≤ 523999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 523500000) (x1 := 523999998) (lo := 523500189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- LEAF. Step nine of the split: every even offset from 524000000 through
524499998 has a prime small complement in the banded list. One kernel window
of width 500000, strictly inside the target range. -/
theorem leaf_window1048 : ∀ x : ℕ, 524000000 ≤ x → x ≤ 524499998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 524000000) (x1 := 524499998) (lo := 524000189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- LEAF. Step ten of the split: every even offset from 524500000 through
524999998 has a prime small complement in the banded list. One kernel window
of width 500000, strictly inside the target range. -/
theorem leaf_window1049 : ∀ x : ℕ, 524500000 ≤ x → x ≤ 524999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 524500000) (x1 := 524999998) (lo := 524500189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- LEAF. Step eleven of the split: every even offset from 525000000 through
525499998 has a prime small complement in the banded list. One kernel window
of width 500000, strictly inside the target range. -/
theorem leaf_window1050 : ∀ x : ℕ, 525000000 ≤ x → x ≤ 525499998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 525000000) (x1 := 525499998) (lo := 525000189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- LEAF. Step twelve of the split: every even offset from 525500000 through
525999998 has a prime small complement in the banded list. One kernel window
of width 500000, strictly inside the target range. -/
theorem leaf_window1051 : ∀ x : ℕ, 525500000 ≤ x → x ≤ 525999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 525500000) (x1 := 525999998) (lo := 525500189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- LEAF. Step thirteen of the split: every even offset from 526000000 through
526499998 has a prime small complement in the banded list. One kernel window
of width 500000, strictly inside the target range. -/
theorem leaf_window1052 : ∀ x : ℕ, 526000000 ≤ x → x ≤ 526499998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 526000000) (x1 := 526499998) (lo := 526000189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- LEAF. Step fourteen of the split: every even offset from 526500000 through
526999998 has a prime small complement in the banded list. One kernel window
of width 500000, strictly inside the target range. -/
theorem leaf_window1053 : ∀ x : ℕ, 526500000 ≤ x → x ≤ 526999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 526500000) (x1 := 526999998) (lo := 526500189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- LEAF. Step fifteen of the split: every even offset from 527000000 through
527499998 has a prime small complement in the banded list. One kernel window
of width 500000, strictly inside the target range. -/
theorem leaf_window1054 : ∀ x : ℕ, 527000000 ≤ x → x ≤ 527499998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 527000000) (x1 := 527499998) (lo := 527000189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- LEAF. Step sixteen of the split: every even offset from 527500000 through
527999998 has a prime small complement in the banded list. One kernel window
of width 500000, strictly inside the target range. -/
theorem leaf_window1055 : ∀ x : ℕ, 527500000 ≤ x → x ≤ 527999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 527500000) (x1 := 527999998) (lo := 527500189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- LEAF. Step seventeen of the split: every even offset from 528000000 through
528499998 has a prime small complement in the banded list. One kernel window
of width 500000, strictly inside the target range. -/
theorem leaf_window1056 : ∀ x : ℕ, 528000000 ≤ x → x ≤ 528499998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 528000000) (x1 := 528499998) (lo := 528000189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- LEAF. Step eighteen of the split: every even offset from 528500000 through
528999998 has a prime small complement in the banded list. One kernel window
of width 500000, strictly inside the target range. -/
theorem leaf_window1057 : ∀ x : ℕ, 528500000 ≤ x → x ≤ 528999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 528500000) (x1 := 528999998) (lo := 528500189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- LEAF. Step nineteen of the split: every even offset from 529000000 through
529499998 has a prime small complement in the banded list. One kernel window
of width 500000, strictly inside the target range. -/
theorem leaf_window1058 : ∀ x : ℕ, 529000000 ≤ x → x ≤ 529499998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 529000000) (x1 := 529499998) (lo := 529000189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- LEAF. Step twenty of the split: every even offset from 529500000 through
529999998 has a prime small complement in the banded list. One kernel window
of width 500000, strictly inside the target range. -/
theorem leaf_window1059 : ∀ x : ℕ, 529500000 ≤ x → x ≤ 529999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 529500000) (x1 := 529999998) (lo := 529500189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- Assembly of the twenty leaves: the quotient x / 500000 lies between 1040 and
1059 for every even x in the target range, so one of the twenty windows covers
x. Statement identical to cover_chunk52. -/
theorem cover_chunk52_F6771 : ∀ x : ℕ, 520000000 ≤ x → x ≤ 529999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hlo hhi he
  generalize hk : x / 500000 = k
  have h1 : 1040 ≤ k := by omega
  have h2 : k ≤ 1059 := by omega
  interval_cases k
  · exact leaf_window1040 x (by omega) (by omega) he
  · exact leaf_window1041 x (by omega) (by omega) he
  · exact leaf_window1042 x (by omega) (by omega) he
  · exact leaf_window1043 x (by omega) (by omega) he
  · exact leaf_window1044 x (by omega) (by omega) he
  · exact leaf_window1045 x (by omega) (by omega) he
  · exact leaf_window1046 x (by omega) (by omega) he
  · exact leaf_window1047 x (by omega) (by omega) he
  · exact leaf_window1048 x (by omega) (by omega) he
  · exact leaf_window1049 x (by omega) (by omega) he
  · exact leaf_window1050 x (by omega) (by omega) he
  · exact leaf_window1051 x (by omega) (by omega) he
  · exact leaf_window1052 x (by omega) (by omega) he
  · exact leaf_window1053 x (by omega) (by omega) he
  · exact leaf_window1054 x (by omega) (by omega) he
  · exact leaf_window1055 x (by omega) (by omega) he
  · exact leaf_window1056 x (by omega) (by omega) he
  · exact leaf_window1057 x (by omega) (by omega) he
  · exact leaf_window1058 x (by omega) (by omega) he
  · exact leaf_window1059 x (by omega) (by omega) he

end LeanLab.DtRS1998.DecompF6771
