/-
The chunk covers cover_chunk91, cover_chunk92, cover_chunk93, cover_chunk94, cover_chunk95, cover_chunk96, cover_chunk97, cover_chunk98, cover_chunk99 of
DtRS1998/Table2Band200Leaves.lean, each split into eight windows and proved
here under fresh names with the statements character for character unchanged.
Table2Band200Leaves.lean keeps its own statements and its own sorries; this
file does not edit it.

A chunk is 10 ^ 7 wide and a single Certificate294.offset_window call at that
width is killed with exit 137 on this VM: the kernel builds a 10 ^ 7 bit
natural 3400 times over. So each chunk is cut into eight windows of 1250000,
each of which is one kernel check, exactly the cut the in-tree Decomp splits
use. lo = x0 + 189 and W = 1649349 per window, because the banded list offsets
of Table2Band200 run from 189 to 399539, so every bit index
(x - x0) + (d - 189) is at most 1249998 + 399350 = 1649348 while the sieve
reaches to x0 + 1649538, well below B2 = 31700 * 31700 = 1004890000.

AI wrote the Lean code for REPAIR/free-nv-13~task7974. Binary Goldbach is open.
-/
import LeanLab.DtRS1998.Table2Band200Leaves
import LeanLab.DtRS1998.Certificate294

namespace LeanLab.DtRS1998.ChunksD27974

open LeanLab.DtRS1998.Table2Band200

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false

/-- Window 1 of 8 of cover_chunk91: every even offset from 910000000 through 911249998
has a prime small complement in the banded list. -/
theorem cover_chunk91_w1 : ∀ x : ℕ, 910000000 ≤ x → x ≤ 911249998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact LeanLab.DtRS1998.Certificate294.offset_window
    (x0 := 910000000) (x1 := 911249998) (lo := 910000189) (W := 1649349)
    (Ds := offsets) (by norm_num)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (fun d hd => by have hb := offset_bounds d hd; omega)
    (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))

/-- Window 2 of 8 of cover_chunk91: every even offset from 911250000 through 912499998
has a prime small complement in the banded list. -/
theorem cover_chunk91_w2 : ∀ x : ℕ, 911250000 ≤ x → x ≤ 912499998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact LeanLab.DtRS1998.Certificate294.offset_window
    (x0 := 911250000) (x1 := 912499998) (lo := 911250189) (W := 1649349)
    (Ds := offsets) (by norm_num)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (fun d hd => by have hb := offset_bounds d hd; omega)
    (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))

/-- Window 3 of 8 of cover_chunk91: every even offset from 912500000 through 913749998
has a prime small complement in the banded list. -/
theorem cover_chunk91_w3 : ∀ x : ℕ, 912500000 ≤ x → x ≤ 913749998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact LeanLab.DtRS1998.Certificate294.offset_window
    (x0 := 912500000) (x1 := 913749998) (lo := 912500189) (W := 1649349)
    (Ds := offsets) (by norm_num)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (fun d hd => by have hb := offset_bounds d hd; omega)
    (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))

/-- Window 4 of 8 of cover_chunk91: every even offset from 913750000 through 914999998
has a prime small complement in the banded list. -/
theorem cover_chunk91_w4 : ∀ x : ℕ, 913750000 ≤ x → x ≤ 914999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact LeanLab.DtRS1998.Certificate294.offset_window
    (x0 := 913750000) (x1 := 914999998) (lo := 913750189) (W := 1649349)
    (Ds := offsets) (by norm_num)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (fun d hd => by have hb := offset_bounds d hd; omega)
    (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))

/-- Window 5 of 8 of cover_chunk91: every even offset from 915000000 through 916249998
has a prime small complement in the banded list. -/
theorem cover_chunk91_w5 : ∀ x : ℕ, 915000000 ≤ x → x ≤ 916249998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact LeanLab.DtRS1998.Certificate294.offset_window
    (x0 := 915000000) (x1 := 916249998) (lo := 915000189) (W := 1649349)
    (Ds := offsets) (by norm_num)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (fun d hd => by have hb := offset_bounds d hd; omega)
    (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))

/-- Window 6 of 8 of cover_chunk91: every even offset from 916250000 through 917499998
has a prime small complement in the banded list. -/
theorem cover_chunk91_w6 : ∀ x : ℕ, 916250000 ≤ x → x ≤ 917499998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact LeanLab.DtRS1998.Certificate294.offset_window
    (x0 := 916250000) (x1 := 917499998) (lo := 916250189) (W := 1649349)
    (Ds := offsets) (by norm_num)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (fun d hd => by have hb := offset_bounds d hd; omega)
    (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))

/-- Window 7 of 8 of cover_chunk91: every even offset from 917500000 through 918749998
has a prime small complement in the banded list. -/
theorem cover_chunk91_w7 : ∀ x : ℕ, 917500000 ≤ x → x ≤ 918749998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact LeanLab.DtRS1998.Certificate294.offset_window
    (x0 := 917500000) (x1 := 918749998) (lo := 917500189) (W := 1649349)
    (Ds := offsets) (by norm_num)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (fun d hd => by have hb := offset_bounds d hd; omega)
    (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))

/-- Window 8 of 8 of cover_chunk91: every even offset from 918750000 through 919999998
has a prime small complement in the banded list. -/
theorem cover_chunk91_w8 : ∀ x : ℕ, 918750000 ≤ x → x ≤ 919999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact LeanLab.DtRS1998.Certificate294.offset_window
    (x0 := 918750000) (x1 := 919999998) (lo := 918750189) (W := 1649349)
    (Ds := offsets) (by norm_num)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (fun d hd => by have hb := offset_bounds d hd; omega)
    (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))

/-- Assembly of the eight windows, character for character the statement of
cover_chunk91: every even offset from 910000000 through 919999998 has a prime small
complement in the banded list. -/
theorem cover_chunk91_F7974 : ∀ x : ℕ, 910000000 ≤ x → x ≤ 919999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hlo hhi he
  have hcases : (910000000 ≤ x ∧ x ≤ 911249998) ∨
      (911250000 ≤ x ∧ x ≤ 912499998) ∨
      (912500000 ≤ x ∧ x ≤ 913749998) ∨
      (913750000 ≤ x ∧ x ≤ 914999998) ∨
      (915000000 ≤ x ∧ x ≤ 916249998) ∨
      (916250000 ≤ x ∧ x ≤ 917499998) ∨
      (917500000 ≤ x ∧ x ≤ 918749998) ∨
      (918750000 ≤ x ∧ x ≤ 919999998) := by
    omega
  rcases hcases with h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8
  · exact cover_chunk91_w1 x h1.1 h1.2 he
  · exact cover_chunk91_w2 x h2.1 h2.2 he
  · exact cover_chunk91_w3 x h3.1 h3.2 he
  · exact cover_chunk91_w4 x h4.1 h4.2 he
  · exact cover_chunk91_w5 x h5.1 h5.2 he
  · exact cover_chunk91_w6 x h6.1 h6.2 he
  · exact cover_chunk91_w7 x h7.1 h7.2 he
  · exact cover_chunk91_w8 x h8.1 h8.2 he

/-- Window 1 of 8 of cover_chunk92: every even offset from 920000000 through 921249998
has a prime small complement in the banded list. -/
theorem cover_chunk92_w1 : ∀ x : ℕ, 920000000 ≤ x → x ≤ 921249998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact LeanLab.DtRS1998.Certificate294.offset_window
    (x0 := 920000000) (x1 := 921249998) (lo := 920000189) (W := 1649349)
    (Ds := offsets) (by norm_num)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (fun d hd => by have hb := offset_bounds d hd; omega)
    (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))

/-- Window 2 of 8 of cover_chunk92: every even offset from 921250000 through 922499998
has a prime small complement in the banded list. -/
theorem cover_chunk92_w2 : ∀ x : ℕ, 921250000 ≤ x → x ≤ 922499998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact LeanLab.DtRS1998.Certificate294.offset_window
    (x0 := 921250000) (x1 := 922499998) (lo := 921250189) (W := 1649349)
    (Ds := offsets) (by norm_num)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (fun d hd => by have hb := offset_bounds d hd; omega)
    (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))

/-- Window 3 of 8 of cover_chunk92: every even offset from 922500000 through 923749998
has a prime small complement in the banded list. -/
theorem cover_chunk92_w3 : ∀ x : ℕ, 922500000 ≤ x → x ≤ 923749998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact LeanLab.DtRS1998.Certificate294.offset_window
    (x0 := 922500000) (x1 := 923749998) (lo := 922500189) (W := 1649349)
    (Ds := offsets) (by norm_num)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (fun d hd => by have hb := offset_bounds d hd; omega)
    (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))

/-- Window 4 of 8 of cover_chunk92: every even offset from 923750000 through 924999998
has a prime small complement in the banded list. -/
theorem cover_chunk92_w4 : ∀ x : ℕ, 923750000 ≤ x → x ≤ 924999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact LeanLab.DtRS1998.Certificate294.offset_window
    (x0 := 923750000) (x1 := 924999998) (lo := 923750189) (W := 1649349)
    (Ds := offsets) (by norm_num)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (fun d hd => by have hb := offset_bounds d hd; omega)
    (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))

/-- Window 5 of 8 of cover_chunk92: every even offset from 925000000 through 926249998
has a prime small complement in the banded list. -/
theorem cover_chunk92_w5 : ∀ x : ℕ, 925000000 ≤ x → x ≤ 926249998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact LeanLab.DtRS1998.Certificate294.offset_window
    (x0 := 925000000) (x1 := 926249998) (lo := 925000189) (W := 1649349)
    (Ds := offsets) (by norm_num)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (fun d hd => by have hb := offset_bounds d hd; omega)
    (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))

/-- Window 6 of 8 of cover_chunk92: every even offset from 926250000 through 927499998
has a prime small complement in the banded list. -/
theorem cover_chunk92_w6 : ∀ x : ℕ, 926250000 ≤ x → x ≤ 927499998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact LeanLab.DtRS1998.Certificate294.offset_window
    (x0 := 926250000) (x1 := 927499998) (lo := 926250189) (W := 1649349)
    (Ds := offsets) (by norm_num)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (fun d hd => by have hb := offset_bounds d hd; omega)
    (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))

/-- Window 7 of 8 of cover_chunk92: every even offset from 927500000 through 928749998
has a prime small complement in the banded list. -/
theorem cover_chunk92_w7 : ∀ x : ℕ, 927500000 ≤ x → x ≤ 928749998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact LeanLab.DtRS1998.Certificate294.offset_window
    (x0 := 927500000) (x1 := 928749998) (lo := 927500189) (W := 1649349)
    (Ds := offsets) (by norm_num)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (fun d hd => by have hb := offset_bounds d hd; omega)
    (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))

/-- Window 8 of 8 of cover_chunk92: every even offset from 928750000 through 929999998
has a prime small complement in the banded list. -/
theorem cover_chunk92_w8 : ∀ x : ℕ, 928750000 ≤ x → x ≤ 929999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact LeanLab.DtRS1998.Certificate294.offset_window
    (x0 := 928750000) (x1 := 929999998) (lo := 928750189) (W := 1649349)
    (Ds := offsets) (by norm_num)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (fun d hd => by have hb := offset_bounds d hd; omega)
    (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))

/-- Assembly of the eight windows, character for character the statement of
cover_chunk92: every even offset from 920000000 through 929999998 has a prime small
complement in the banded list. -/
theorem cover_chunk92_F7974 : ∀ x : ℕ, 920000000 ≤ x → x ≤ 929999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hlo hhi he
  have hcases : (920000000 ≤ x ∧ x ≤ 921249998) ∨
      (921250000 ≤ x ∧ x ≤ 922499998) ∨
      (922500000 ≤ x ∧ x ≤ 923749998) ∨
      (923750000 ≤ x ∧ x ≤ 924999998) ∨
      (925000000 ≤ x ∧ x ≤ 926249998) ∨
      (926250000 ≤ x ∧ x ≤ 927499998) ∨
      (927500000 ≤ x ∧ x ≤ 928749998) ∨
      (928750000 ≤ x ∧ x ≤ 929999998) := by
    omega
  rcases hcases with h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8
  · exact cover_chunk92_w1 x h1.1 h1.2 he
  · exact cover_chunk92_w2 x h2.1 h2.2 he
  · exact cover_chunk92_w3 x h3.1 h3.2 he
  · exact cover_chunk92_w4 x h4.1 h4.2 he
  · exact cover_chunk92_w5 x h5.1 h5.2 he
  · exact cover_chunk92_w6 x h6.1 h6.2 he
  · exact cover_chunk92_w7 x h7.1 h7.2 he
  · exact cover_chunk92_w8 x h8.1 h8.2 he

/-- Window 1 of 8 of cover_chunk93: every even offset from 930000000 through 931249998
has a prime small complement in the banded list. -/
theorem cover_chunk93_w1 : ∀ x : ℕ, 930000000 ≤ x → x ≤ 931249998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact LeanLab.DtRS1998.Certificate294.offset_window
    (x0 := 930000000) (x1 := 931249998) (lo := 930000189) (W := 1649349)
    (Ds := offsets) (by norm_num)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (fun d hd => by have hb := offset_bounds d hd; omega)
    (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))

/-- Window 2 of 8 of cover_chunk93: every even offset from 931250000 through 932499998
has a prime small complement in the banded list. -/
theorem cover_chunk93_w2 : ∀ x : ℕ, 931250000 ≤ x → x ≤ 932499998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact LeanLab.DtRS1998.Certificate294.offset_window
    (x0 := 931250000) (x1 := 932499998) (lo := 931250189) (W := 1649349)
    (Ds := offsets) (by norm_num)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (fun d hd => by have hb := offset_bounds d hd; omega)
    (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))

/-- Window 3 of 8 of cover_chunk93: every even offset from 932500000 through 933749998
has a prime small complement in the banded list. -/
theorem cover_chunk93_w3 : ∀ x : ℕ, 932500000 ≤ x → x ≤ 933749998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact LeanLab.DtRS1998.Certificate294.offset_window
    (x0 := 932500000) (x1 := 933749998) (lo := 932500189) (W := 1649349)
    (Ds := offsets) (by norm_num)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (fun d hd => by have hb := offset_bounds d hd; omega)
    (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))

/-- Window 4 of 8 of cover_chunk93: every even offset from 933750000 through 934999998
has a prime small complement in the banded list. -/
theorem cover_chunk93_w4 : ∀ x : ℕ, 933750000 ≤ x → x ≤ 934999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact LeanLab.DtRS1998.Certificate294.offset_window
    (x0 := 933750000) (x1 := 934999998) (lo := 933750189) (W := 1649349)
    (Ds := offsets) (by norm_num)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (fun d hd => by have hb := offset_bounds d hd; omega)
    (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))

/-- Window 5 of 8 of cover_chunk93: every even offset from 935000000 through 936249998
has a prime small complement in the banded list. -/
theorem cover_chunk93_w5 : ∀ x : ℕ, 935000000 ≤ x → x ≤ 936249998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact LeanLab.DtRS1998.Certificate294.offset_window
    (x0 := 935000000) (x1 := 936249998) (lo := 935000189) (W := 1649349)
    (Ds := offsets) (by norm_num)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (fun d hd => by have hb := offset_bounds d hd; omega)
    (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))

/-- Window 6 of 8 of cover_chunk93: every even offset from 936250000 through 937499998
has a prime small complement in the banded list. -/
theorem cover_chunk93_w6 : ∀ x : ℕ, 936250000 ≤ x → x ≤ 937499998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact LeanLab.DtRS1998.Certificate294.offset_window
    (x0 := 936250000) (x1 := 937499998) (lo := 936250189) (W := 1649349)
    (Ds := offsets) (by norm_num)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (fun d hd => by have hb := offset_bounds d hd; omega)
    (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))

/-- Window 7 of 8 of cover_chunk93: every even offset from 937500000 through 938749998
has a prime small complement in the banded list. -/
theorem cover_chunk93_w7 : ∀ x : ℕ, 937500000 ≤ x → x ≤ 938749998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact LeanLab.DtRS1998.Certificate294.offset_window
    (x0 := 937500000) (x1 := 938749998) (lo := 937500189) (W := 1649349)
    (Ds := offsets) (by norm_num)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (fun d hd => by have hb := offset_bounds d hd; omega)
    (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))

/-- Window 8 of 8 of cover_chunk93: every even offset from 938750000 through 939999998
has a prime small complement in the banded list. -/
theorem cover_chunk93_w8 : ∀ x : ℕ, 938750000 ≤ x → x ≤ 939999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact LeanLab.DtRS1998.Certificate294.offset_window
    (x0 := 938750000) (x1 := 939999998) (lo := 938750189) (W := 1649349)
    (Ds := offsets) (by norm_num)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (fun d hd => by have hb := offset_bounds d hd; omega)
    (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))

/-- Assembly of the eight windows, character for character the statement of
cover_chunk93: every even offset from 930000000 through 939999998 has a prime small
complement in the banded list. -/
theorem cover_chunk93_F7974 : ∀ x : ℕ, 930000000 ≤ x → x ≤ 939999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hlo hhi he
  have hcases : (930000000 ≤ x ∧ x ≤ 931249998) ∨
      (931250000 ≤ x ∧ x ≤ 932499998) ∨
      (932500000 ≤ x ∧ x ≤ 933749998) ∨
      (933750000 ≤ x ∧ x ≤ 934999998) ∨
      (935000000 ≤ x ∧ x ≤ 936249998) ∨
      (936250000 ≤ x ∧ x ≤ 937499998) ∨
      (937500000 ≤ x ∧ x ≤ 938749998) ∨
      (938750000 ≤ x ∧ x ≤ 939999998) := by
    omega
  rcases hcases with h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8
  · exact cover_chunk93_w1 x h1.1 h1.2 he
  · exact cover_chunk93_w2 x h2.1 h2.2 he
  · exact cover_chunk93_w3 x h3.1 h3.2 he
  · exact cover_chunk93_w4 x h4.1 h4.2 he
  · exact cover_chunk93_w5 x h5.1 h5.2 he
  · exact cover_chunk93_w6 x h6.1 h6.2 he
  · exact cover_chunk93_w7 x h7.1 h7.2 he
  · exact cover_chunk93_w8 x h8.1 h8.2 he

/-- Window 1 of 8 of cover_chunk94: every even offset from 940000000 through 941249998
has a prime small complement in the banded list. -/
theorem cover_chunk94_w1 : ∀ x : ℕ, 940000000 ≤ x → x ≤ 941249998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact LeanLab.DtRS1998.Certificate294.offset_window
    (x0 := 940000000) (x1 := 941249998) (lo := 940000189) (W := 1649349)
    (Ds := offsets) (by norm_num)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (fun d hd => by have hb := offset_bounds d hd; omega)
    (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))

/-- Window 2 of 8 of cover_chunk94: every even offset from 941250000 through 942499998
has a prime small complement in the banded list. -/
theorem cover_chunk94_w2 : ∀ x : ℕ, 941250000 ≤ x → x ≤ 942499998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact LeanLab.DtRS1998.Certificate294.offset_window
    (x0 := 941250000) (x1 := 942499998) (lo := 941250189) (W := 1649349)
    (Ds := offsets) (by norm_num)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (fun d hd => by have hb := offset_bounds d hd; omega)
    (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))

/-- Window 3 of 8 of cover_chunk94: every even offset from 942500000 through 943749998
has a prime small complement in the banded list. -/
theorem cover_chunk94_w3 : ∀ x : ℕ, 942500000 ≤ x → x ≤ 943749998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact LeanLab.DtRS1998.Certificate294.offset_window
    (x0 := 942500000) (x1 := 943749998) (lo := 942500189) (W := 1649349)
    (Ds := offsets) (by norm_num)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (fun d hd => by have hb := offset_bounds d hd; omega)
    (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))

/-- Window 4 of 8 of cover_chunk94: every even offset from 943750000 through 944999998
has a prime small complement in the banded list. -/
theorem cover_chunk94_w4 : ∀ x : ℕ, 943750000 ≤ x → x ≤ 944999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact LeanLab.DtRS1998.Certificate294.offset_window
    (x0 := 943750000) (x1 := 944999998) (lo := 943750189) (W := 1649349)
    (Ds := offsets) (by norm_num)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (fun d hd => by have hb := offset_bounds d hd; omega)
    (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))

/-- Window 5 of 8 of cover_chunk94: every even offset from 945000000 through 946249998
has a prime small complement in the banded list. -/
theorem cover_chunk94_w5 : ∀ x : ℕ, 945000000 ≤ x → x ≤ 946249998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact LeanLab.DtRS1998.Certificate294.offset_window
    (x0 := 945000000) (x1 := 946249998) (lo := 945000189) (W := 1649349)
    (Ds := offsets) (by norm_num)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (fun d hd => by have hb := offset_bounds d hd; omega)
    (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))

/-- Window 6 of 8 of cover_chunk94: every even offset from 946250000 through 947499998
has a prime small complement in the banded list. -/
theorem cover_chunk94_w6 : ∀ x : ℕ, 946250000 ≤ x → x ≤ 947499998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact LeanLab.DtRS1998.Certificate294.offset_window
    (x0 := 946250000) (x1 := 947499998) (lo := 946250189) (W := 1649349)
    (Ds := offsets) (by norm_num)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (fun d hd => by have hb := offset_bounds d hd; omega)
    (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))

/-- Window 7 of 8 of cover_chunk94: every even offset from 947500000 through 948749998
has a prime small complement in the banded list. -/
theorem cover_chunk94_w7 : ∀ x : ℕ, 947500000 ≤ x → x ≤ 948749998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact LeanLab.DtRS1998.Certificate294.offset_window
    (x0 := 947500000) (x1 := 948749998) (lo := 947500189) (W := 1649349)
    (Ds := offsets) (by norm_num)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (fun d hd => by have hb := offset_bounds d hd; omega)
    (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))

/-- Window 8 of 8 of cover_chunk94: every even offset from 948750000 through 949999998
has a prime small complement in the banded list. -/
theorem cover_chunk94_w8 : ∀ x : ℕ, 948750000 ≤ x → x ≤ 949999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact LeanLab.DtRS1998.Certificate294.offset_window
    (x0 := 948750000) (x1 := 949999998) (lo := 948750189) (W := 1649349)
    (Ds := offsets) (by norm_num)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (fun d hd => by have hb := offset_bounds d hd; omega)
    (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))

/-- Assembly of the eight windows, character for character the statement of
cover_chunk94: every even offset from 940000000 through 949999998 has a prime small
complement in the banded list. -/
theorem cover_chunk94_F7974 : ∀ x : ℕ, 940000000 ≤ x → x ≤ 949999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hlo hhi he
  have hcases : (940000000 ≤ x ∧ x ≤ 941249998) ∨
      (941250000 ≤ x ∧ x ≤ 942499998) ∨
      (942500000 ≤ x ∧ x ≤ 943749998) ∨
      (943750000 ≤ x ∧ x ≤ 944999998) ∨
      (945000000 ≤ x ∧ x ≤ 946249998) ∨
      (946250000 ≤ x ∧ x ≤ 947499998) ∨
      (947500000 ≤ x ∧ x ≤ 948749998) ∨
      (948750000 ≤ x ∧ x ≤ 949999998) := by
    omega
  rcases hcases with h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8
  · exact cover_chunk94_w1 x h1.1 h1.2 he
  · exact cover_chunk94_w2 x h2.1 h2.2 he
  · exact cover_chunk94_w3 x h3.1 h3.2 he
  · exact cover_chunk94_w4 x h4.1 h4.2 he
  · exact cover_chunk94_w5 x h5.1 h5.2 he
  · exact cover_chunk94_w6 x h6.1 h6.2 he
  · exact cover_chunk94_w7 x h7.1 h7.2 he
  · exact cover_chunk94_w8 x h8.1 h8.2 he

/-- Window 1 of 8 of cover_chunk95: every even offset from 950000000 through 951249998
has a prime small complement in the banded list. -/
theorem cover_chunk95_w1 : ∀ x : ℕ, 950000000 ≤ x → x ≤ 951249998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact LeanLab.DtRS1998.Certificate294.offset_window
    (x0 := 950000000) (x1 := 951249998) (lo := 950000189) (W := 1649349)
    (Ds := offsets) (by norm_num)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (fun d hd => by have hb := offset_bounds d hd; omega)
    (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))

/-- Window 2 of 8 of cover_chunk95: every even offset from 951250000 through 952499998
has a prime small complement in the banded list. -/
theorem cover_chunk95_w2 : ∀ x : ℕ, 951250000 ≤ x → x ≤ 952499998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact LeanLab.DtRS1998.Certificate294.offset_window
    (x0 := 951250000) (x1 := 952499998) (lo := 951250189) (W := 1649349)
    (Ds := offsets) (by norm_num)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (fun d hd => by have hb := offset_bounds d hd; omega)
    (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))

/-- Window 3 of 8 of cover_chunk95: every even offset from 952500000 through 953749998
has a prime small complement in the banded list. -/
theorem cover_chunk95_w3 : ∀ x : ℕ, 952500000 ≤ x → x ≤ 953749998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact LeanLab.DtRS1998.Certificate294.offset_window
    (x0 := 952500000) (x1 := 953749998) (lo := 952500189) (W := 1649349)
    (Ds := offsets) (by norm_num)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (fun d hd => by have hb := offset_bounds d hd; omega)
    (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))

/-- Window 4 of 8 of cover_chunk95: every even offset from 953750000 through 954999998
has a prime small complement in the banded list. -/
theorem cover_chunk95_w4 : ∀ x : ℕ, 953750000 ≤ x → x ≤ 954999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact LeanLab.DtRS1998.Certificate294.offset_window
    (x0 := 953750000) (x1 := 954999998) (lo := 953750189) (W := 1649349)
    (Ds := offsets) (by norm_num)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (fun d hd => by have hb := offset_bounds d hd; omega)
    (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))

/-- Window 5 of 8 of cover_chunk95: every even offset from 955000000 through 956249998
has a prime small complement in the banded list. -/
theorem cover_chunk95_w5 : ∀ x : ℕ, 955000000 ≤ x → x ≤ 956249998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact LeanLab.DtRS1998.Certificate294.offset_window
    (x0 := 955000000) (x1 := 956249998) (lo := 955000189) (W := 1649349)
    (Ds := offsets) (by norm_num)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (fun d hd => by have hb := offset_bounds d hd; omega)
    (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))

/-- Window 6 of 8 of cover_chunk95: every even offset from 956250000 through 957499998
has a prime small complement in the banded list. -/
theorem cover_chunk95_w6 : ∀ x : ℕ, 956250000 ≤ x → x ≤ 957499998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact LeanLab.DtRS1998.Certificate294.offset_window
    (x0 := 956250000) (x1 := 957499998) (lo := 956250189) (W := 1649349)
    (Ds := offsets) (by norm_num)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (fun d hd => by have hb := offset_bounds d hd; omega)
    (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))

/-- Window 7 of 8 of cover_chunk95: every even offset from 957500000 through 958749998
has a prime small complement in the banded list. -/
theorem cover_chunk95_w7 : ∀ x : ℕ, 957500000 ≤ x → x ≤ 958749998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact LeanLab.DtRS1998.Certificate294.offset_window
    (x0 := 957500000) (x1 := 958749998) (lo := 957500189) (W := 1649349)
    (Ds := offsets) (by norm_num)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (fun d hd => by have hb := offset_bounds d hd; omega)
    (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))

/-- Window 8 of 8 of cover_chunk95: every even offset from 958750000 through 959999998
has a prime small complement in the banded list. -/
theorem cover_chunk95_w8 : ∀ x : ℕ, 958750000 ≤ x → x ≤ 959999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact LeanLab.DtRS1998.Certificate294.offset_window
    (x0 := 958750000) (x1 := 959999998) (lo := 958750189) (W := 1649349)
    (Ds := offsets) (by norm_num)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (fun d hd => by have hb := offset_bounds d hd; omega)
    (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))

/-- Assembly of the eight windows, character for character the statement of
cover_chunk95: every even offset from 950000000 through 959999998 has a prime small
complement in the banded list. -/
theorem cover_chunk95_F7974 : ∀ x : ℕ, 950000000 ≤ x → x ≤ 959999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hlo hhi he
  have hcases : (950000000 ≤ x ∧ x ≤ 951249998) ∨
      (951250000 ≤ x ∧ x ≤ 952499998) ∨
      (952500000 ≤ x ∧ x ≤ 953749998) ∨
      (953750000 ≤ x ∧ x ≤ 954999998) ∨
      (955000000 ≤ x ∧ x ≤ 956249998) ∨
      (956250000 ≤ x ∧ x ≤ 957499998) ∨
      (957500000 ≤ x ∧ x ≤ 958749998) ∨
      (958750000 ≤ x ∧ x ≤ 959999998) := by
    omega
  rcases hcases with h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8
  · exact cover_chunk95_w1 x h1.1 h1.2 he
  · exact cover_chunk95_w2 x h2.1 h2.2 he
  · exact cover_chunk95_w3 x h3.1 h3.2 he
  · exact cover_chunk95_w4 x h4.1 h4.2 he
  · exact cover_chunk95_w5 x h5.1 h5.2 he
  · exact cover_chunk95_w6 x h6.1 h6.2 he
  · exact cover_chunk95_w7 x h7.1 h7.2 he
  · exact cover_chunk95_w8 x h8.1 h8.2 he

/-- Window 1 of 8 of cover_chunk96: every even offset from 960000000 through 961249998
has a prime small complement in the banded list. -/
theorem cover_chunk96_w1 : ∀ x : ℕ, 960000000 ≤ x → x ≤ 961249998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact LeanLab.DtRS1998.Certificate294.offset_window
    (x0 := 960000000) (x1 := 961249998) (lo := 960000189) (W := 1649349)
    (Ds := offsets) (by norm_num)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (fun d hd => by have hb := offset_bounds d hd; omega)
    (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))

/-- Window 2 of 8 of cover_chunk96: every even offset from 961250000 through 962499998
has a prime small complement in the banded list. -/
theorem cover_chunk96_w2 : ∀ x : ℕ, 961250000 ≤ x → x ≤ 962499998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact LeanLab.DtRS1998.Certificate294.offset_window
    (x0 := 961250000) (x1 := 962499998) (lo := 961250189) (W := 1649349)
    (Ds := offsets) (by norm_num)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (fun d hd => by have hb := offset_bounds d hd; omega)
    (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))

/-- Window 3 of 8 of cover_chunk96: every even offset from 962500000 through 963749998
has a prime small complement in the banded list. -/
theorem cover_chunk96_w3 : ∀ x : ℕ, 962500000 ≤ x → x ≤ 963749998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact LeanLab.DtRS1998.Certificate294.offset_window
    (x0 := 962500000) (x1 := 963749998) (lo := 962500189) (W := 1649349)
    (Ds := offsets) (by norm_num)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (fun d hd => by have hb := offset_bounds d hd; omega)
    (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))

/-- Window 4 of 8 of cover_chunk96: every even offset from 963750000 through 964999998
has a prime small complement in the banded list. -/
theorem cover_chunk96_w4 : ∀ x : ℕ, 963750000 ≤ x → x ≤ 964999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact LeanLab.DtRS1998.Certificate294.offset_window
    (x0 := 963750000) (x1 := 964999998) (lo := 963750189) (W := 1649349)
    (Ds := offsets) (by norm_num)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (fun d hd => by have hb := offset_bounds d hd; omega)
    (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))

/-- Window 5 of 8 of cover_chunk96: every even offset from 965000000 through 966249998
has a prime small complement in the banded list. -/
theorem cover_chunk96_w5 : ∀ x : ℕ, 965000000 ≤ x → x ≤ 966249998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact LeanLab.DtRS1998.Certificate294.offset_window
    (x0 := 965000000) (x1 := 966249998) (lo := 965000189) (W := 1649349)
    (Ds := offsets) (by norm_num)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (fun d hd => by have hb := offset_bounds d hd; omega)
    (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))

/-- Window 6 of 8 of cover_chunk96: every even offset from 966250000 through 967499998
has a prime small complement in the banded list. -/
theorem cover_chunk96_w6 : ∀ x : ℕ, 966250000 ≤ x → x ≤ 967499998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact LeanLab.DtRS1998.Certificate294.offset_window
    (x0 := 966250000) (x1 := 967499998) (lo := 966250189) (W := 1649349)
    (Ds := offsets) (by norm_num)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (fun d hd => by have hb := offset_bounds d hd; omega)
    (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))

/-- Window 7 of 8 of cover_chunk96: every even offset from 967500000 through 968749998
has a prime small complement in the banded list. -/
theorem cover_chunk96_w7 : ∀ x : ℕ, 967500000 ≤ x → x ≤ 968749998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact LeanLab.DtRS1998.Certificate294.offset_window
    (x0 := 967500000) (x1 := 968749998) (lo := 967500189) (W := 1649349)
    (Ds := offsets) (by norm_num)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (fun d hd => by have hb := offset_bounds d hd; omega)
    (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))

/-- Window 8 of 8 of cover_chunk96: every even offset from 968750000 through 969999998
has a prime small complement in the banded list. -/
theorem cover_chunk96_w8 : ∀ x : ℕ, 968750000 ≤ x → x ≤ 969999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact LeanLab.DtRS1998.Certificate294.offset_window
    (x0 := 968750000) (x1 := 969999998) (lo := 968750189) (W := 1649349)
    (Ds := offsets) (by norm_num)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (fun d hd => by have hb := offset_bounds d hd; omega)
    (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))

/-- Assembly of the eight windows, character for character the statement of
cover_chunk96: every even offset from 960000000 through 969999998 has a prime small
complement in the banded list. -/
theorem cover_chunk96_F7974 : ∀ x : ℕ, 960000000 ≤ x → x ≤ 969999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hlo hhi he
  have hcases : (960000000 ≤ x ∧ x ≤ 961249998) ∨
      (961250000 ≤ x ∧ x ≤ 962499998) ∨
      (962500000 ≤ x ∧ x ≤ 963749998) ∨
      (963750000 ≤ x ∧ x ≤ 964999998) ∨
      (965000000 ≤ x ∧ x ≤ 966249998) ∨
      (966250000 ≤ x ∧ x ≤ 967499998) ∨
      (967500000 ≤ x ∧ x ≤ 968749998) ∨
      (968750000 ≤ x ∧ x ≤ 969999998) := by
    omega
  rcases hcases with h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8
  · exact cover_chunk96_w1 x h1.1 h1.2 he
  · exact cover_chunk96_w2 x h2.1 h2.2 he
  · exact cover_chunk96_w3 x h3.1 h3.2 he
  · exact cover_chunk96_w4 x h4.1 h4.2 he
  · exact cover_chunk96_w5 x h5.1 h5.2 he
  · exact cover_chunk96_w6 x h6.1 h6.2 he
  · exact cover_chunk96_w7 x h7.1 h7.2 he
  · exact cover_chunk96_w8 x h8.1 h8.2 he

/-- Window 1 of 8 of cover_chunk97: every even offset from 970000000 through 971249998
has a prime small complement in the banded list. -/
theorem cover_chunk97_w1 : ∀ x : ℕ, 970000000 ≤ x → x ≤ 971249998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact LeanLab.DtRS1998.Certificate294.offset_window
    (x0 := 970000000) (x1 := 971249998) (lo := 970000189) (W := 1649349)
    (Ds := offsets) (by norm_num)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (fun d hd => by have hb := offset_bounds d hd; omega)
    (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))

/-- Window 2 of 8 of cover_chunk97: every even offset from 971250000 through 972499998
has a prime small complement in the banded list. -/
theorem cover_chunk97_w2 : ∀ x : ℕ, 971250000 ≤ x → x ≤ 972499998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact LeanLab.DtRS1998.Certificate294.offset_window
    (x0 := 971250000) (x1 := 972499998) (lo := 971250189) (W := 1649349)
    (Ds := offsets) (by norm_num)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (fun d hd => by have hb := offset_bounds d hd; omega)
    (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))

/-- Window 3 of 8 of cover_chunk97: every even offset from 972500000 through 973749998
has a prime small complement in the banded list. -/
theorem cover_chunk97_w3 : ∀ x : ℕ, 972500000 ≤ x → x ≤ 973749998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact LeanLab.DtRS1998.Certificate294.offset_window
    (x0 := 972500000) (x1 := 973749998) (lo := 972500189) (W := 1649349)
    (Ds := offsets) (by norm_num)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (fun d hd => by have hb := offset_bounds d hd; omega)
    (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))

/-- Window 4 of 8 of cover_chunk97: every even offset from 973750000 through 974999998
has a prime small complement in the banded list. -/
theorem cover_chunk97_w4 : ∀ x : ℕ, 973750000 ≤ x → x ≤ 974999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact LeanLab.DtRS1998.Certificate294.offset_window
    (x0 := 973750000) (x1 := 974999998) (lo := 973750189) (W := 1649349)
    (Ds := offsets) (by norm_num)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (fun d hd => by have hb := offset_bounds d hd; omega)
    (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))

/-- Window 5 of 8 of cover_chunk97: every even offset from 975000000 through 976249998
has a prime small complement in the banded list. -/
theorem cover_chunk97_w5 : ∀ x : ℕ, 975000000 ≤ x → x ≤ 976249998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact LeanLab.DtRS1998.Certificate294.offset_window
    (x0 := 975000000) (x1 := 976249998) (lo := 975000189) (W := 1649349)
    (Ds := offsets) (by norm_num)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (fun d hd => by have hb := offset_bounds d hd; omega)
    (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))

/-- Window 6 of 8 of cover_chunk97: every even offset from 976250000 through 977499998
has a prime small complement in the banded list. -/
theorem cover_chunk97_w6 : ∀ x : ℕ, 976250000 ≤ x → x ≤ 977499998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact LeanLab.DtRS1998.Certificate294.offset_window
    (x0 := 976250000) (x1 := 977499998) (lo := 976250189) (W := 1649349)
    (Ds := offsets) (by norm_num)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (fun d hd => by have hb := offset_bounds d hd; omega)
    (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))

/-- Window 7 of 8 of cover_chunk97: every even offset from 977500000 through 978749998
has a prime small complement in the banded list. -/
theorem cover_chunk97_w7 : ∀ x : ℕ, 977500000 ≤ x → x ≤ 978749998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact LeanLab.DtRS1998.Certificate294.offset_window
    (x0 := 977500000) (x1 := 978749998) (lo := 977500189) (W := 1649349)
    (Ds := offsets) (by norm_num)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (fun d hd => by have hb := offset_bounds d hd; omega)
    (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))

/-- Window 8 of 8 of cover_chunk97: every even offset from 978750000 through 979999998
has a prime small complement in the banded list. -/
theorem cover_chunk97_w8 : ∀ x : ℕ, 978750000 ≤ x → x ≤ 979999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact LeanLab.DtRS1998.Certificate294.offset_window
    (x0 := 978750000) (x1 := 979999998) (lo := 978750189) (W := 1649349)
    (Ds := offsets) (by norm_num)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (fun d hd => by have hb := offset_bounds d hd; omega)
    (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))

/-- Assembly of the eight windows, character for character the statement of
cover_chunk97: every even offset from 970000000 through 979999998 has a prime small
complement in the banded list. -/
theorem cover_chunk97_F7974 : ∀ x : ℕ, 970000000 ≤ x → x ≤ 979999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hlo hhi he
  have hcases : (970000000 ≤ x ∧ x ≤ 971249998) ∨
      (971250000 ≤ x ∧ x ≤ 972499998) ∨
      (972500000 ≤ x ∧ x ≤ 973749998) ∨
      (973750000 ≤ x ∧ x ≤ 974999998) ∨
      (975000000 ≤ x ∧ x ≤ 976249998) ∨
      (976250000 ≤ x ∧ x ≤ 977499998) ∨
      (977500000 ≤ x ∧ x ≤ 978749998) ∨
      (978750000 ≤ x ∧ x ≤ 979999998) := by
    omega
  rcases hcases with h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8
  · exact cover_chunk97_w1 x h1.1 h1.2 he
  · exact cover_chunk97_w2 x h2.1 h2.2 he
  · exact cover_chunk97_w3 x h3.1 h3.2 he
  · exact cover_chunk97_w4 x h4.1 h4.2 he
  · exact cover_chunk97_w5 x h5.1 h5.2 he
  · exact cover_chunk97_w6 x h6.1 h6.2 he
  · exact cover_chunk97_w7 x h7.1 h7.2 he
  · exact cover_chunk97_w8 x h8.1 h8.2 he

/-- Window 1 of 8 of cover_chunk98: every even offset from 980000000 through 981249998
has a prime small complement in the banded list. -/
theorem cover_chunk98_w1 : ∀ x : ℕ, 980000000 ≤ x → x ≤ 981249998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact LeanLab.DtRS1998.Certificate294.offset_window
    (x0 := 980000000) (x1 := 981249998) (lo := 980000189) (W := 1649349)
    (Ds := offsets) (by norm_num)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (fun d hd => by have hb := offset_bounds d hd; omega)
    (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))

/-- Window 2 of 8 of cover_chunk98: every even offset from 981250000 through 982499998
has a prime small complement in the banded list. -/
theorem cover_chunk98_w2 : ∀ x : ℕ, 981250000 ≤ x → x ≤ 982499998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact LeanLab.DtRS1998.Certificate294.offset_window
    (x0 := 981250000) (x1 := 982499998) (lo := 981250189) (W := 1649349)
    (Ds := offsets) (by norm_num)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (fun d hd => by have hb := offset_bounds d hd; omega)
    (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))

/-- Window 3 of 8 of cover_chunk98: every even offset from 982500000 through 983749998
has a prime small complement in the banded list. -/
theorem cover_chunk98_w3 : ∀ x : ℕ, 982500000 ≤ x → x ≤ 983749998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact LeanLab.DtRS1998.Certificate294.offset_window
    (x0 := 982500000) (x1 := 983749998) (lo := 982500189) (W := 1649349)
    (Ds := offsets) (by norm_num)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (fun d hd => by have hb := offset_bounds d hd; omega)
    (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))

/-- Window 4 of 8 of cover_chunk98: every even offset from 983750000 through 984999998
has a prime small complement in the banded list. -/
theorem cover_chunk98_w4 : ∀ x : ℕ, 983750000 ≤ x → x ≤ 984999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact LeanLab.DtRS1998.Certificate294.offset_window
    (x0 := 983750000) (x1 := 984999998) (lo := 983750189) (W := 1649349)
    (Ds := offsets) (by norm_num)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (fun d hd => by have hb := offset_bounds d hd; omega)
    (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))

/-- Window 5 of 8 of cover_chunk98: every even offset from 985000000 through 986249998
has a prime small complement in the banded list. -/
theorem cover_chunk98_w5 : ∀ x : ℕ, 985000000 ≤ x → x ≤ 986249998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact LeanLab.DtRS1998.Certificate294.offset_window
    (x0 := 985000000) (x1 := 986249998) (lo := 985000189) (W := 1649349)
    (Ds := offsets) (by norm_num)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (fun d hd => by have hb := offset_bounds d hd; omega)
    (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))

/-- Window 6 of 8 of cover_chunk98: every even offset from 986250000 through 987499998
has a prime small complement in the banded list. -/
theorem cover_chunk98_w6 : ∀ x : ℕ, 986250000 ≤ x → x ≤ 987499998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact LeanLab.DtRS1998.Certificate294.offset_window
    (x0 := 986250000) (x1 := 987499998) (lo := 986250189) (W := 1649349)
    (Ds := offsets) (by norm_num)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (fun d hd => by have hb := offset_bounds d hd; omega)
    (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))

/-- Window 7 of 8 of cover_chunk98: every even offset from 987500000 through 988749998
has a prime small complement in the banded list. -/
theorem cover_chunk98_w7 : ∀ x : ℕ, 987500000 ≤ x → x ≤ 988749998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact LeanLab.DtRS1998.Certificate294.offset_window
    (x0 := 987500000) (x1 := 988749998) (lo := 987500189) (W := 1649349)
    (Ds := offsets) (by norm_num)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (fun d hd => by have hb := offset_bounds d hd; omega)
    (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))

/-- Window 8 of 8 of cover_chunk98: every even offset from 988750000 through 989999998
has a prime small complement in the banded list. -/
theorem cover_chunk98_w8 : ∀ x : ℕ, 988750000 ≤ x → x ≤ 989999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact LeanLab.DtRS1998.Certificate294.offset_window
    (x0 := 988750000) (x1 := 989999998) (lo := 988750189) (W := 1649349)
    (Ds := offsets) (by norm_num)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (fun d hd => by have hb := offset_bounds d hd; omega)
    (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))

/-- Assembly of the eight windows, character for character the statement of
cover_chunk98: every even offset from 980000000 through 989999998 has a prime small
complement in the banded list. -/
theorem cover_chunk98_F7974 : ∀ x : ℕ, 980000000 ≤ x → x ≤ 989999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hlo hhi he
  have hcases : (980000000 ≤ x ∧ x ≤ 981249998) ∨
      (981250000 ≤ x ∧ x ≤ 982499998) ∨
      (982500000 ≤ x ∧ x ≤ 983749998) ∨
      (983750000 ≤ x ∧ x ≤ 984999998) ∨
      (985000000 ≤ x ∧ x ≤ 986249998) ∨
      (986250000 ≤ x ∧ x ≤ 987499998) ∨
      (987500000 ≤ x ∧ x ≤ 988749998) ∨
      (988750000 ≤ x ∧ x ≤ 989999998) := by
    omega
  rcases hcases with h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8
  · exact cover_chunk98_w1 x h1.1 h1.2 he
  · exact cover_chunk98_w2 x h2.1 h2.2 he
  · exact cover_chunk98_w3 x h3.1 h3.2 he
  · exact cover_chunk98_w4 x h4.1 h4.2 he
  · exact cover_chunk98_w5 x h5.1 h5.2 he
  · exact cover_chunk98_w6 x h6.1 h6.2 he
  · exact cover_chunk98_w7 x h7.1 h7.2 he
  · exact cover_chunk98_w8 x h8.1 h8.2 he

/-- Window 1 of 8 of cover_chunk99: every even offset from 990000000 through 991250000
has a prime small complement in the banded list. -/
theorem cover_chunk99_w1 : ∀ x : ℕ, 990000000 ≤ x → x ≤ 991250000 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact LeanLab.DtRS1998.Certificate294.offset_window
    (x0 := 990000000) (x1 := 991250000) (lo := 990000189) (W := 1649351)
    (Ds := offsets) (by norm_num)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (fun d hd => by have hb := offset_bounds d hd; omega)
    (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))

/-- Window 2 of 8 of cover_chunk99: every even offset from 991250002 through 992500002
has a prime small complement in the banded list. -/
theorem cover_chunk99_w2 : ∀ x : ℕ, 991250002 ≤ x → x ≤ 992500002 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact LeanLab.DtRS1998.Certificate294.offset_window
    (x0 := 991250002) (x1 := 992500002) (lo := 991250191) (W := 1649351)
    (Ds := offsets) (by norm_num)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (fun d hd => by have hb := offset_bounds d hd; omega)
    (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))

/-- Window 3 of 8 of cover_chunk99: every even offset from 992500004 through 993750004
has a prime small complement in the banded list. -/
theorem cover_chunk99_w3 : ∀ x : ℕ, 992500004 ≤ x → x ≤ 993750004 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact LeanLab.DtRS1998.Certificate294.offset_window
    (x0 := 992500004) (x1 := 993750004) (lo := 992500193) (W := 1649351)
    (Ds := offsets) (by norm_num)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (fun d hd => by have hb := offset_bounds d hd; omega)
    (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))

/-- Window 4 of 8 of cover_chunk99: every even offset from 993750006 through 995000006
has a prime small complement in the banded list. -/
theorem cover_chunk99_w4 : ∀ x : ℕ, 993750006 ≤ x → x ≤ 995000006 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact LeanLab.DtRS1998.Certificate294.offset_window
    (x0 := 993750006) (x1 := 995000006) (lo := 993750195) (W := 1649351)
    (Ds := offsets) (by norm_num)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (fun d hd => by have hb := offset_bounds d hd; omega)
    (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))

/-- Window 5 of 8 of cover_chunk99: every even offset from 995000008 through 996250008
has a prime small complement in the banded list. -/
theorem cover_chunk99_w5 : ∀ x : ℕ, 995000008 ≤ x → x ≤ 996250008 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact LeanLab.DtRS1998.Certificate294.offset_window
    (x0 := 995000008) (x1 := 996250008) (lo := 995000197) (W := 1649351)
    (Ds := offsets) (by norm_num)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (fun d hd => by have hb := offset_bounds d hd; omega)
    (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))

/-- Window 6 of 8 of cover_chunk99: every even offset from 996250010 through 997500010
has a prime small complement in the banded list. -/
theorem cover_chunk99_w6 : ∀ x : ℕ, 996250010 ≤ x → x ≤ 997500010 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact LeanLab.DtRS1998.Certificate294.offset_window
    (x0 := 996250010) (x1 := 997500010) (lo := 996250199) (W := 1649351)
    (Ds := offsets) (by norm_num)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (fun d hd => by have hb := offset_bounds d hd; omega)
    (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))

/-- Window 7 of 8 of cover_chunk99: every even offset from 997500012 through 998750012
has a prime small complement in the banded list. -/
theorem cover_chunk99_w7 : ∀ x : ℕ, 997500012 ≤ x → x ≤ 998750012 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact LeanLab.DtRS1998.Certificate294.offset_window
    (x0 := 997500012) (x1 := 998750012) (lo := 997500201) (W := 1649351)
    (Ds := offsets) (by norm_num)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (fun d hd => by have hb := offset_bounds d hd; omega)
    (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))

/-- Window 8 of 8 of cover_chunk99: every even offset from 998750014 through 1000000000
has a prime small complement in the banded list. -/
theorem cover_chunk99_w8 : ∀ x : ℕ, 998750014 ≤ x → x ≤ 1000000000 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact LeanLab.DtRS1998.Certificate294.offset_window
    (x0 := 998750014) (x1 := 1000000000) (lo := 998750203) (W := 1649337)
    (Ds := offsets) (by norm_num)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (fun d hd => by have hb := offset_bounds d hd; omega)
    (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))

/-- Assembly of the eight windows, character for character the statement of
cover_chunk99: every even offset from 990000000 through 1000000000 has a prime small
complement in the banded list. -/
theorem cover_chunk99_F7974 : ∀ x : ℕ, 990000000 ≤ x → x ≤ 1000000000 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hlo hhi he
  have hcases : (990000000 ≤ x ∧ x ≤ 991250000) ∨
      (991250002 ≤ x ∧ x ≤ 992500002) ∨
      (992500004 ≤ x ∧ x ≤ 993750004) ∨
      (993750006 ≤ x ∧ x ≤ 995000006) ∨
      (995000008 ≤ x ∧ x ≤ 996250008) ∨
      (996250010 ≤ x ∧ x ≤ 997500010) ∨
      (997500012 ≤ x ∧ x ≤ 998750012) ∨
      (998750014 ≤ x ∧ x ≤ 1000000000) := by
    omega
  rcases hcases with h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8
  · exact cover_chunk99_w1 x h1.1 h1.2 he
  · exact cover_chunk99_w2 x h2.1 h2.2 he
  · exact cover_chunk99_w3 x h3.1 h3.2 he
  · exact cover_chunk99_w4 x h4.1 h4.2 he
  · exact cover_chunk99_w5 x h5.1 h5.2 he
  · exact cover_chunk99_w6 x h6.1 h6.2 he
  · exact cover_chunk99_w7 x h7.1 h7.2 he
  · exact cover_chunk99_w8 x h8.1 h8.2 he


end LeanLab.DtRS1998.ChunksD27974
