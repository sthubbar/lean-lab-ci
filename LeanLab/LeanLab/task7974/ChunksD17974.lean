/-
The chunk covers cover_chunk82, cover_chunk83, cover_chunk84, cover_chunk85, cover_chunk86, cover_chunk87, cover_chunk88, cover_chunk89, cover_chunk90 of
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

namespace LeanLab.DtRS1998.ChunksD17974

open LeanLab.DtRS1998.Table2Band200

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false

/-- Window 1 of 8 of cover_chunk82: every even offset from 820000000 through 821249998
has a prime small complement in the banded list. -/
theorem cover_chunk82_w1 : ∀ x : ℕ, 820000000 ≤ x → x ≤ 821249998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact LeanLab.DtRS1998.Certificate294.offset_window
    (x0 := 820000000) (x1 := 821249998) (lo := 820000189) (W := 1649349)
    (Ds := offsets) (by norm_num)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (fun d hd => by have hb := offset_bounds d hd; omega)
    (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))

/-- Window 2 of 8 of cover_chunk82: every even offset from 821250000 through 822499998
has a prime small complement in the banded list. -/
theorem cover_chunk82_w2 : ∀ x : ℕ, 821250000 ≤ x → x ≤ 822499998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact LeanLab.DtRS1998.Certificate294.offset_window
    (x0 := 821250000) (x1 := 822499998) (lo := 821250189) (W := 1649349)
    (Ds := offsets) (by norm_num)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (fun d hd => by have hb := offset_bounds d hd; omega)
    (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))

/-- Window 3 of 8 of cover_chunk82: every even offset from 822500000 through 823749998
has a prime small complement in the banded list. -/
theorem cover_chunk82_w3 : ∀ x : ℕ, 822500000 ≤ x → x ≤ 823749998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact LeanLab.DtRS1998.Certificate294.offset_window
    (x0 := 822500000) (x1 := 823749998) (lo := 822500189) (W := 1649349)
    (Ds := offsets) (by norm_num)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (fun d hd => by have hb := offset_bounds d hd; omega)
    (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))

/-- Window 4 of 8 of cover_chunk82: every even offset from 823750000 through 824999998
has a prime small complement in the banded list. -/
theorem cover_chunk82_w4 : ∀ x : ℕ, 823750000 ≤ x → x ≤ 824999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact LeanLab.DtRS1998.Certificate294.offset_window
    (x0 := 823750000) (x1 := 824999998) (lo := 823750189) (W := 1649349)
    (Ds := offsets) (by norm_num)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (fun d hd => by have hb := offset_bounds d hd; omega)
    (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))

/-- Window 5 of 8 of cover_chunk82: every even offset from 825000000 through 826249998
has a prime small complement in the banded list. -/
theorem cover_chunk82_w5 : ∀ x : ℕ, 825000000 ≤ x → x ≤ 826249998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact LeanLab.DtRS1998.Certificate294.offset_window
    (x0 := 825000000) (x1 := 826249998) (lo := 825000189) (W := 1649349)
    (Ds := offsets) (by norm_num)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (fun d hd => by have hb := offset_bounds d hd; omega)
    (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))

/-- Window 6 of 8 of cover_chunk82: every even offset from 826250000 through 827499998
has a prime small complement in the banded list. -/
theorem cover_chunk82_w6 : ∀ x : ℕ, 826250000 ≤ x → x ≤ 827499998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact LeanLab.DtRS1998.Certificate294.offset_window
    (x0 := 826250000) (x1 := 827499998) (lo := 826250189) (W := 1649349)
    (Ds := offsets) (by norm_num)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (fun d hd => by have hb := offset_bounds d hd; omega)
    (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))

/-- Window 7 of 8 of cover_chunk82: every even offset from 827500000 through 828749998
has a prime small complement in the banded list. -/
theorem cover_chunk82_w7 : ∀ x : ℕ, 827500000 ≤ x → x ≤ 828749998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact LeanLab.DtRS1998.Certificate294.offset_window
    (x0 := 827500000) (x1 := 828749998) (lo := 827500189) (W := 1649349)
    (Ds := offsets) (by norm_num)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (fun d hd => by have hb := offset_bounds d hd; omega)
    (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))

/-- Window 8 of 8 of cover_chunk82: every even offset from 828750000 through 829999998
has a prime small complement in the banded list. -/
theorem cover_chunk82_w8 : ∀ x : ℕ, 828750000 ≤ x → x ≤ 829999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact LeanLab.DtRS1998.Certificate294.offset_window
    (x0 := 828750000) (x1 := 829999998) (lo := 828750189) (W := 1649349)
    (Ds := offsets) (by norm_num)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (fun d hd => by have hb := offset_bounds d hd; omega)
    (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))

/-- Assembly of the eight windows, character for character the statement of
cover_chunk82: every even offset from 820000000 through 829999998 has a prime small
complement in the banded list. -/
theorem cover_chunk82_F7974 : ∀ x : ℕ, 820000000 ≤ x → x ≤ 829999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hlo hhi he
  have hcases : (820000000 ≤ x ∧ x ≤ 821249998) ∨
      (821250000 ≤ x ∧ x ≤ 822499998) ∨
      (822500000 ≤ x ∧ x ≤ 823749998) ∨
      (823750000 ≤ x ∧ x ≤ 824999998) ∨
      (825000000 ≤ x ∧ x ≤ 826249998) ∨
      (826250000 ≤ x ∧ x ≤ 827499998) ∨
      (827500000 ≤ x ∧ x ≤ 828749998) ∨
      (828750000 ≤ x ∧ x ≤ 829999998) := by
    omega
  rcases hcases with h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8
  · exact cover_chunk82_w1 x h1.1 h1.2 he
  · exact cover_chunk82_w2 x h2.1 h2.2 he
  · exact cover_chunk82_w3 x h3.1 h3.2 he
  · exact cover_chunk82_w4 x h4.1 h4.2 he
  · exact cover_chunk82_w5 x h5.1 h5.2 he
  · exact cover_chunk82_w6 x h6.1 h6.2 he
  · exact cover_chunk82_w7 x h7.1 h7.2 he
  · exact cover_chunk82_w8 x h8.1 h8.2 he

/-- Window 1 of 8 of cover_chunk83: every even offset from 830000000 through 831249998
has a prime small complement in the banded list. -/
theorem cover_chunk83_w1 : ∀ x : ℕ, 830000000 ≤ x → x ≤ 831249998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact LeanLab.DtRS1998.Certificate294.offset_window
    (x0 := 830000000) (x1 := 831249998) (lo := 830000189) (W := 1649349)
    (Ds := offsets) (by norm_num)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (fun d hd => by have hb := offset_bounds d hd; omega)
    (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))

/-- Window 2 of 8 of cover_chunk83: every even offset from 831250000 through 832499998
has a prime small complement in the banded list. -/
theorem cover_chunk83_w2 : ∀ x : ℕ, 831250000 ≤ x → x ≤ 832499998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact LeanLab.DtRS1998.Certificate294.offset_window
    (x0 := 831250000) (x1 := 832499998) (lo := 831250189) (W := 1649349)
    (Ds := offsets) (by norm_num)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (fun d hd => by have hb := offset_bounds d hd; omega)
    (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))

/-- Window 3 of 8 of cover_chunk83: every even offset from 832500000 through 833749998
has a prime small complement in the banded list. -/
theorem cover_chunk83_w3 : ∀ x : ℕ, 832500000 ≤ x → x ≤ 833749998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact LeanLab.DtRS1998.Certificate294.offset_window
    (x0 := 832500000) (x1 := 833749998) (lo := 832500189) (W := 1649349)
    (Ds := offsets) (by norm_num)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (fun d hd => by have hb := offset_bounds d hd; omega)
    (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))

/-- Window 4 of 8 of cover_chunk83: every even offset from 833750000 through 834999998
has a prime small complement in the banded list. -/
theorem cover_chunk83_w4 : ∀ x : ℕ, 833750000 ≤ x → x ≤ 834999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact LeanLab.DtRS1998.Certificate294.offset_window
    (x0 := 833750000) (x1 := 834999998) (lo := 833750189) (W := 1649349)
    (Ds := offsets) (by norm_num)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (fun d hd => by have hb := offset_bounds d hd; omega)
    (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))

/-- Window 5 of 8 of cover_chunk83: every even offset from 835000000 through 836249998
has a prime small complement in the banded list. -/
theorem cover_chunk83_w5 : ∀ x : ℕ, 835000000 ≤ x → x ≤ 836249998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact LeanLab.DtRS1998.Certificate294.offset_window
    (x0 := 835000000) (x1 := 836249998) (lo := 835000189) (W := 1649349)
    (Ds := offsets) (by norm_num)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (fun d hd => by have hb := offset_bounds d hd; omega)
    (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))

/-- Window 6 of 8 of cover_chunk83: every even offset from 836250000 through 837499998
has a prime small complement in the banded list. -/
theorem cover_chunk83_w6 : ∀ x : ℕ, 836250000 ≤ x → x ≤ 837499998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact LeanLab.DtRS1998.Certificate294.offset_window
    (x0 := 836250000) (x1 := 837499998) (lo := 836250189) (W := 1649349)
    (Ds := offsets) (by norm_num)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (fun d hd => by have hb := offset_bounds d hd; omega)
    (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))

/-- Window 7 of 8 of cover_chunk83: every even offset from 837500000 through 838749998
has a prime small complement in the banded list. -/
theorem cover_chunk83_w7 : ∀ x : ℕ, 837500000 ≤ x → x ≤ 838749998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact LeanLab.DtRS1998.Certificate294.offset_window
    (x0 := 837500000) (x1 := 838749998) (lo := 837500189) (W := 1649349)
    (Ds := offsets) (by norm_num)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (fun d hd => by have hb := offset_bounds d hd; omega)
    (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))

/-- Window 8 of 8 of cover_chunk83: every even offset from 838750000 through 839999998
has a prime small complement in the banded list. -/
theorem cover_chunk83_w8 : ∀ x : ℕ, 838750000 ≤ x → x ≤ 839999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact LeanLab.DtRS1998.Certificate294.offset_window
    (x0 := 838750000) (x1 := 839999998) (lo := 838750189) (W := 1649349)
    (Ds := offsets) (by norm_num)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (fun d hd => by have hb := offset_bounds d hd; omega)
    (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))

/-- Assembly of the eight windows, character for character the statement of
cover_chunk83: every even offset from 830000000 through 839999998 has a prime small
complement in the banded list. -/
theorem cover_chunk83_F7974 : ∀ x : ℕ, 830000000 ≤ x → x ≤ 839999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hlo hhi he
  have hcases : (830000000 ≤ x ∧ x ≤ 831249998) ∨
      (831250000 ≤ x ∧ x ≤ 832499998) ∨
      (832500000 ≤ x ∧ x ≤ 833749998) ∨
      (833750000 ≤ x ∧ x ≤ 834999998) ∨
      (835000000 ≤ x ∧ x ≤ 836249998) ∨
      (836250000 ≤ x ∧ x ≤ 837499998) ∨
      (837500000 ≤ x ∧ x ≤ 838749998) ∨
      (838750000 ≤ x ∧ x ≤ 839999998) := by
    omega
  rcases hcases with h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8
  · exact cover_chunk83_w1 x h1.1 h1.2 he
  · exact cover_chunk83_w2 x h2.1 h2.2 he
  · exact cover_chunk83_w3 x h3.1 h3.2 he
  · exact cover_chunk83_w4 x h4.1 h4.2 he
  · exact cover_chunk83_w5 x h5.1 h5.2 he
  · exact cover_chunk83_w6 x h6.1 h6.2 he
  · exact cover_chunk83_w7 x h7.1 h7.2 he
  · exact cover_chunk83_w8 x h8.1 h8.2 he

/-- Window 1 of 8 of cover_chunk84: every even offset from 840000000 through 841249998
has a prime small complement in the banded list. -/
theorem cover_chunk84_w1 : ∀ x : ℕ, 840000000 ≤ x → x ≤ 841249998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact LeanLab.DtRS1998.Certificate294.offset_window
    (x0 := 840000000) (x1 := 841249998) (lo := 840000189) (W := 1649349)
    (Ds := offsets) (by norm_num)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (fun d hd => by have hb := offset_bounds d hd; omega)
    (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))

/-- Window 2 of 8 of cover_chunk84: every even offset from 841250000 through 842499998
has a prime small complement in the banded list. -/
theorem cover_chunk84_w2 : ∀ x : ℕ, 841250000 ≤ x → x ≤ 842499998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact LeanLab.DtRS1998.Certificate294.offset_window
    (x0 := 841250000) (x1 := 842499998) (lo := 841250189) (W := 1649349)
    (Ds := offsets) (by norm_num)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (fun d hd => by have hb := offset_bounds d hd; omega)
    (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))

/-- Window 3 of 8 of cover_chunk84: every even offset from 842500000 through 843749998
has a prime small complement in the banded list. -/
theorem cover_chunk84_w3 : ∀ x : ℕ, 842500000 ≤ x → x ≤ 843749998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact LeanLab.DtRS1998.Certificate294.offset_window
    (x0 := 842500000) (x1 := 843749998) (lo := 842500189) (W := 1649349)
    (Ds := offsets) (by norm_num)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (fun d hd => by have hb := offset_bounds d hd; omega)
    (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))

/-- Window 4 of 8 of cover_chunk84: every even offset from 843750000 through 844999998
has a prime small complement in the banded list. -/
theorem cover_chunk84_w4 : ∀ x : ℕ, 843750000 ≤ x → x ≤ 844999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact LeanLab.DtRS1998.Certificate294.offset_window
    (x0 := 843750000) (x1 := 844999998) (lo := 843750189) (W := 1649349)
    (Ds := offsets) (by norm_num)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (fun d hd => by have hb := offset_bounds d hd; omega)
    (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))

/-- Window 5 of 8 of cover_chunk84: every even offset from 845000000 through 846249998
has a prime small complement in the banded list. -/
theorem cover_chunk84_w5 : ∀ x : ℕ, 845000000 ≤ x → x ≤ 846249998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact LeanLab.DtRS1998.Certificate294.offset_window
    (x0 := 845000000) (x1 := 846249998) (lo := 845000189) (W := 1649349)
    (Ds := offsets) (by norm_num)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (fun d hd => by have hb := offset_bounds d hd; omega)
    (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))

/-- Window 6 of 8 of cover_chunk84: every even offset from 846250000 through 847499998
has a prime small complement in the banded list. -/
theorem cover_chunk84_w6 : ∀ x : ℕ, 846250000 ≤ x → x ≤ 847499998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact LeanLab.DtRS1998.Certificate294.offset_window
    (x0 := 846250000) (x1 := 847499998) (lo := 846250189) (W := 1649349)
    (Ds := offsets) (by norm_num)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (fun d hd => by have hb := offset_bounds d hd; omega)
    (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))

/-- Window 7 of 8 of cover_chunk84: every even offset from 847500000 through 848749998
has a prime small complement in the banded list. -/
theorem cover_chunk84_w7 : ∀ x : ℕ, 847500000 ≤ x → x ≤ 848749998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact LeanLab.DtRS1998.Certificate294.offset_window
    (x0 := 847500000) (x1 := 848749998) (lo := 847500189) (W := 1649349)
    (Ds := offsets) (by norm_num)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (fun d hd => by have hb := offset_bounds d hd; omega)
    (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))

/-- Window 8 of 8 of cover_chunk84: every even offset from 848750000 through 849999998
has a prime small complement in the banded list. -/
theorem cover_chunk84_w8 : ∀ x : ℕ, 848750000 ≤ x → x ≤ 849999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact LeanLab.DtRS1998.Certificate294.offset_window
    (x0 := 848750000) (x1 := 849999998) (lo := 848750189) (W := 1649349)
    (Ds := offsets) (by norm_num)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (fun d hd => by have hb := offset_bounds d hd; omega)
    (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))

/-- Assembly of the eight windows, character for character the statement of
cover_chunk84: every even offset from 840000000 through 849999998 has a prime small
complement in the banded list. -/
theorem cover_chunk84_F7974 : ∀ x : ℕ, 840000000 ≤ x → x ≤ 849999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hlo hhi he
  have hcases : (840000000 ≤ x ∧ x ≤ 841249998) ∨
      (841250000 ≤ x ∧ x ≤ 842499998) ∨
      (842500000 ≤ x ∧ x ≤ 843749998) ∨
      (843750000 ≤ x ∧ x ≤ 844999998) ∨
      (845000000 ≤ x ∧ x ≤ 846249998) ∨
      (846250000 ≤ x ∧ x ≤ 847499998) ∨
      (847500000 ≤ x ∧ x ≤ 848749998) ∨
      (848750000 ≤ x ∧ x ≤ 849999998) := by
    omega
  rcases hcases with h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8
  · exact cover_chunk84_w1 x h1.1 h1.2 he
  · exact cover_chunk84_w2 x h2.1 h2.2 he
  · exact cover_chunk84_w3 x h3.1 h3.2 he
  · exact cover_chunk84_w4 x h4.1 h4.2 he
  · exact cover_chunk84_w5 x h5.1 h5.2 he
  · exact cover_chunk84_w6 x h6.1 h6.2 he
  · exact cover_chunk84_w7 x h7.1 h7.2 he
  · exact cover_chunk84_w8 x h8.1 h8.2 he

/-- Window 1 of 8 of cover_chunk85: every even offset from 850000000 through 851249998
has a prime small complement in the banded list. -/
theorem cover_chunk85_w1 : ∀ x : ℕ, 850000000 ≤ x → x ≤ 851249998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact LeanLab.DtRS1998.Certificate294.offset_window
    (x0 := 850000000) (x1 := 851249998) (lo := 850000189) (W := 1649349)
    (Ds := offsets) (by norm_num)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (fun d hd => by have hb := offset_bounds d hd; omega)
    (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))

/-- Window 2 of 8 of cover_chunk85: every even offset from 851250000 through 852499998
has a prime small complement in the banded list. -/
theorem cover_chunk85_w2 : ∀ x : ℕ, 851250000 ≤ x → x ≤ 852499998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact LeanLab.DtRS1998.Certificate294.offset_window
    (x0 := 851250000) (x1 := 852499998) (lo := 851250189) (W := 1649349)
    (Ds := offsets) (by norm_num)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (fun d hd => by have hb := offset_bounds d hd; omega)
    (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))

/-- Window 3 of 8 of cover_chunk85: every even offset from 852500000 through 853749998
has a prime small complement in the banded list. -/
theorem cover_chunk85_w3 : ∀ x : ℕ, 852500000 ≤ x → x ≤ 853749998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact LeanLab.DtRS1998.Certificate294.offset_window
    (x0 := 852500000) (x1 := 853749998) (lo := 852500189) (W := 1649349)
    (Ds := offsets) (by norm_num)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (fun d hd => by have hb := offset_bounds d hd; omega)
    (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))

/-- Window 4 of 8 of cover_chunk85: every even offset from 853750000 through 854999998
has a prime small complement in the banded list. -/
theorem cover_chunk85_w4 : ∀ x : ℕ, 853750000 ≤ x → x ≤ 854999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact LeanLab.DtRS1998.Certificate294.offset_window
    (x0 := 853750000) (x1 := 854999998) (lo := 853750189) (W := 1649349)
    (Ds := offsets) (by norm_num)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (fun d hd => by have hb := offset_bounds d hd; omega)
    (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))

/-- Window 5 of 8 of cover_chunk85: every even offset from 855000000 through 856249998
has a prime small complement in the banded list. -/
theorem cover_chunk85_w5 : ∀ x : ℕ, 855000000 ≤ x → x ≤ 856249998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact LeanLab.DtRS1998.Certificate294.offset_window
    (x0 := 855000000) (x1 := 856249998) (lo := 855000189) (W := 1649349)
    (Ds := offsets) (by norm_num)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (fun d hd => by have hb := offset_bounds d hd; omega)
    (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))

/-- Window 6 of 8 of cover_chunk85: every even offset from 856250000 through 857499998
has a prime small complement in the banded list. -/
theorem cover_chunk85_w6 : ∀ x : ℕ, 856250000 ≤ x → x ≤ 857499998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact LeanLab.DtRS1998.Certificate294.offset_window
    (x0 := 856250000) (x1 := 857499998) (lo := 856250189) (W := 1649349)
    (Ds := offsets) (by norm_num)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (fun d hd => by have hb := offset_bounds d hd; omega)
    (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))

/-- Window 7 of 8 of cover_chunk85: every even offset from 857500000 through 858749998
has a prime small complement in the banded list. -/
theorem cover_chunk85_w7 : ∀ x : ℕ, 857500000 ≤ x → x ≤ 858749998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact LeanLab.DtRS1998.Certificate294.offset_window
    (x0 := 857500000) (x1 := 858749998) (lo := 857500189) (W := 1649349)
    (Ds := offsets) (by norm_num)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (fun d hd => by have hb := offset_bounds d hd; omega)
    (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))

/-- Window 8 of 8 of cover_chunk85: every even offset from 858750000 through 859999998
has a prime small complement in the banded list. -/
theorem cover_chunk85_w8 : ∀ x : ℕ, 858750000 ≤ x → x ≤ 859999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact LeanLab.DtRS1998.Certificate294.offset_window
    (x0 := 858750000) (x1 := 859999998) (lo := 858750189) (W := 1649349)
    (Ds := offsets) (by norm_num)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (fun d hd => by have hb := offset_bounds d hd; omega)
    (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))

/-- Assembly of the eight windows, character for character the statement of
cover_chunk85: every even offset from 850000000 through 859999998 has a prime small
complement in the banded list. -/
theorem cover_chunk85_F7974 : ∀ x : ℕ, 850000000 ≤ x → x ≤ 859999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hlo hhi he
  have hcases : (850000000 ≤ x ∧ x ≤ 851249998) ∨
      (851250000 ≤ x ∧ x ≤ 852499998) ∨
      (852500000 ≤ x ∧ x ≤ 853749998) ∨
      (853750000 ≤ x ∧ x ≤ 854999998) ∨
      (855000000 ≤ x ∧ x ≤ 856249998) ∨
      (856250000 ≤ x ∧ x ≤ 857499998) ∨
      (857500000 ≤ x ∧ x ≤ 858749998) ∨
      (858750000 ≤ x ∧ x ≤ 859999998) := by
    omega
  rcases hcases with h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8
  · exact cover_chunk85_w1 x h1.1 h1.2 he
  · exact cover_chunk85_w2 x h2.1 h2.2 he
  · exact cover_chunk85_w3 x h3.1 h3.2 he
  · exact cover_chunk85_w4 x h4.1 h4.2 he
  · exact cover_chunk85_w5 x h5.1 h5.2 he
  · exact cover_chunk85_w6 x h6.1 h6.2 he
  · exact cover_chunk85_w7 x h7.1 h7.2 he
  · exact cover_chunk85_w8 x h8.1 h8.2 he

/-- Window 1 of 8 of cover_chunk86: every even offset from 860000000 through 861249998
has a prime small complement in the banded list. -/
theorem cover_chunk86_w1 : ∀ x : ℕ, 860000000 ≤ x → x ≤ 861249998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact LeanLab.DtRS1998.Certificate294.offset_window
    (x0 := 860000000) (x1 := 861249998) (lo := 860000189) (W := 1649349)
    (Ds := offsets) (by norm_num)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (fun d hd => by have hb := offset_bounds d hd; omega)
    (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))

/-- Window 2 of 8 of cover_chunk86: every even offset from 861250000 through 862499998
has a prime small complement in the banded list. -/
theorem cover_chunk86_w2 : ∀ x : ℕ, 861250000 ≤ x → x ≤ 862499998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact LeanLab.DtRS1998.Certificate294.offset_window
    (x0 := 861250000) (x1 := 862499998) (lo := 861250189) (W := 1649349)
    (Ds := offsets) (by norm_num)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (fun d hd => by have hb := offset_bounds d hd; omega)
    (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))

/-- Window 3 of 8 of cover_chunk86: every even offset from 862500000 through 863749998
has a prime small complement in the banded list. -/
theorem cover_chunk86_w3 : ∀ x : ℕ, 862500000 ≤ x → x ≤ 863749998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact LeanLab.DtRS1998.Certificate294.offset_window
    (x0 := 862500000) (x1 := 863749998) (lo := 862500189) (W := 1649349)
    (Ds := offsets) (by norm_num)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (fun d hd => by have hb := offset_bounds d hd; omega)
    (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))

/-- Window 4 of 8 of cover_chunk86: every even offset from 863750000 through 864999998
has a prime small complement in the banded list. -/
theorem cover_chunk86_w4 : ∀ x : ℕ, 863750000 ≤ x → x ≤ 864999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact LeanLab.DtRS1998.Certificate294.offset_window
    (x0 := 863750000) (x1 := 864999998) (lo := 863750189) (W := 1649349)
    (Ds := offsets) (by norm_num)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (fun d hd => by have hb := offset_bounds d hd; omega)
    (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))

/-- Window 5 of 8 of cover_chunk86: every even offset from 865000000 through 866249998
has a prime small complement in the banded list. -/
theorem cover_chunk86_w5 : ∀ x : ℕ, 865000000 ≤ x → x ≤ 866249998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact LeanLab.DtRS1998.Certificate294.offset_window
    (x0 := 865000000) (x1 := 866249998) (lo := 865000189) (W := 1649349)
    (Ds := offsets) (by norm_num)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (fun d hd => by have hb := offset_bounds d hd; omega)
    (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))

/-- Window 6 of 8 of cover_chunk86: every even offset from 866250000 through 867499998
has a prime small complement in the banded list. -/
theorem cover_chunk86_w6 : ∀ x : ℕ, 866250000 ≤ x → x ≤ 867499998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact LeanLab.DtRS1998.Certificate294.offset_window
    (x0 := 866250000) (x1 := 867499998) (lo := 866250189) (W := 1649349)
    (Ds := offsets) (by norm_num)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (fun d hd => by have hb := offset_bounds d hd; omega)
    (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))

/-- Window 7 of 8 of cover_chunk86: every even offset from 867500000 through 868749998
has a prime small complement in the banded list. -/
theorem cover_chunk86_w7 : ∀ x : ℕ, 867500000 ≤ x → x ≤ 868749998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact LeanLab.DtRS1998.Certificate294.offset_window
    (x0 := 867500000) (x1 := 868749998) (lo := 867500189) (W := 1649349)
    (Ds := offsets) (by norm_num)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (fun d hd => by have hb := offset_bounds d hd; omega)
    (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))

/-- Window 8 of 8 of cover_chunk86: every even offset from 868750000 through 869999998
has a prime small complement in the banded list. -/
theorem cover_chunk86_w8 : ∀ x : ℕ, 868750000 ≤ x → x ≤ 869999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact LeanLab.DtRS1998.Certificate294.offset_window
    (x0 := 868750000) (x1 := 869999998) (lo := 868750189) (W := 1649349)
    (Ds := offsets) (by norm_num)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (fun d hd => by have hb := offset_bounds d hd; omega)
    (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))

/-- Assembly of the eight windows, character for character the statement of
cover_chunk86: every even offset from 860000000 through 869999998 has a prime small
complement in the banded list. -/
theorem cover_chunk86_F7974 : ∀ x : ℕ, 860000000 ≤ x → x ≤ 869999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hlo hhi he
  have hcases : (860000000 ≤ x ∧ x ≤ 861249998) ∨
      (861250000 ≤ x ∧ x ≤ 862499998) ∨
      (862500000 ≤ x ∧ x ≤ 863749998) ∨
      (863750000 ≤ x ∧ x ≤ 864999998) ∨
      (865000000 ≤ x ∧ x ≤ 866249998) ∨
      (866250000 ≤ x ∧ x ≤ 867499998) ∨
      (867500000 ≤ x ∧ x ≤ 868749998) ∨
      (868750000 ≤ x ∧ x ≤ 869999998) := by
    omega
  rcases hcases with h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8
  · exact cover_chunk86_w1 x h1.1 h1.2 he
  · exact cover_chunk86_w2 x h2.1 h2.2 he
  · exact cover_chunk86_w3 x h3.1 h3.2 he
  · exact cover_chunk86_w4 x h4.1 h4.2 he
  · exact cover_chunk86_w5 x h5.1 h5.2 he
  · exact cover_chunk86_w6 x h6.1 h6.2 he
  · exact cover_chunk86_w7 x h7.1 h7.2 he
  · exact cover_chunk86_w8 x h8.1 h8.2 he

/-- Window 1 of 8 of cover_chunk87: every even offset from 870000000 through 871249998
has a prime small complement in the banded list. -/
theorem cover_chunk87_w1 : ∀ x : ℕ, 870000000 ≤ x → x ≤ 871249998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact LeanLab.DtRS1998.Certificate294.offset_window
    (x0 := 870000000) (x1 := 871249998) (lo := 870000189) (W := 1649349)
    (Ds := offsets) (by norm_num)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (fun d hd => by have hb := offset_bounds d hd; omega)
    (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))

/-- Window 2 of 8 of cover_chunk87: every even offset from 871250000 through 872499998
has a prime small complement in the banded list. -/
theorem cover_chunk87_w2 : ∀ x : ℕ, 871250000 ≤ x → x ≤ 872499998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact LeanLab.DtRS1998.Certificate294.offset_window
    (x0 := 871250000) (x1 := 872499998) (lo := 871250189) (W := 1649349)
    (Ds := offsets) (by norm_num)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (fun d hd => by have hb := offset_bounds d hd; omega)
    (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))

/-- Window 3 of 8 of cover_chunk87: every even offset from 872500000 through 873749998
has a prime small complement in the banded list. -/
theorem cover_chunk87_w3 : ∀ x : ℕ, 872500000 ≤ x → x ≤ 873749998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact LeanLab.DtRS1998.Certificate294.offset_window
    (x0 := 872500000) (x1 := 873749998) (lo := 872500189) (W := 1649349)
    (Ds := offsets) (by norm_num)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (fun d hd => by have hb := offset_bounds d hd; omega)
    (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))

/-- Window 4 of 8 of cover_chunk87: every even offset from 873750000 through 874999998
has a prime small complement in the banded list. -/
theorem cover_chunk87_w4 : ∀ x : ℕ, 873750000 ≤ x → x ≤ 874999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact LeanLab.DtRS1998.Certificate294.offset_window
    (x0 := 873750000) (x1 := 874999998) (lo := 873750189) (W := 1649349)
    (Ds := offsets) (by norm_num)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (fun d hd => by have hb := offset_bounds d hd; omega)
    (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))

/-- Window 5 of 8 of cover_chunk87: every even offset from 875000000 through 876249998
has a prime small complement in the banded list. -/
theorem cover_chunk87_w5 : ∀ x : ℕ, 875000000 ≤ x → x ≤ 876249998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact LeanLab.DtRS1998.Certificate294.offset_window
    (x0 := 875000000) (x1 := 876249998) (lo := 875000189) (W := 1649349)
    (Ds := offsets) (by norm_num)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (fun d hd => by have hb := offset_bounds d hd; omega)
    (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))

/-- Window 6 of 8 of cover_chunk87: every even offset from 876250000 through 877499998
has a prime small complement in the banded list. -/
theorem cover_chunk87_w6 : ∀ x : ℕ, 876250000 ≤ x → x ≤ 877499998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact LeanLab.DtRS1998.Certificate294.offset_window
    (x0 := 876250000) (x1 := 877499998) (lo := 876250189) (W := 1649349)
    (Ds := offsets) (by norm_num)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (fun d hd => by have hb := offset_bounds d hd; omega)
    (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))

/-- Window 7 of 8 of cover_chunk87: every even offset from 877500000 through 878749998
has a prime small complement in the banded list. -/
theorem cover_chunk87_w7 : ∀ x : ℕ, 877500000 ≤ x → x ≤ 878749998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact LeanLab.DtRS1998.Certificate294.offset_window
    (x0 := 877500000) (x1 := 878749998) (lo := 877500189) (W := 1649349)
    (Ds := offsets) (by norm_num)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (fun d hd => by have hb := offset_bounds d hd; omega)
    (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))

/-- Window 8 of 8 of cover_chunk87: every even offset from 878750000 through 879999998
has a prime small complement in the banded list. -/
theorem cover_chunk87_w8 : ∀ x : ℕ, 878750000 ≤ x → x ≤ 879999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact LeanLab.DtRS1998.Certificate294.offset_window
    (x0 := 878750000) (x1 := 879999998) (lo := 878750189) (W := 1649349)
    (Ds := offsets) (by norm_num)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (fun d hd => by have hb := offset_bounds d hd; omega)
    (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))

/-- Assembly of the eight windows, character for character the statement of
cover_chunk87: every even offset from 870000000 through 879999998 has a prime small
complement in the banded list. -/
theorem cover_chunk87_F7974 : ∀ x : ℕ, 870000000 ≤ x → x ≤ 879999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hlo hhi he
  have hcases : (870000000 ≤ x ∧ x ≤ 871249998) ∨
      (871250000 ≤ x ∧ x ≤ 872499998) ∨
      (872500000 ≤ x ∧ x ≤ 873749998) ∨
      (873750000 ≤ x ∧ x ≤ 874999998) ∨
      (875000000 ≤ x ∧ x ≤ 876249998) ∨
      (876250000 ≤ x ∧ x ≤ 877499998) ∨
      (877500000 ≤ x ∧ x ≤ 878749998) ∨
      (878750000 ≤ x ∧ x ≤ 879999998) := by
    omega
  rcases hcases with h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8
  · exact cover_chunk87_w1 x h1.1 h1.2 he
  · exact cover_chunk87_w2 x h2.1 h2.2 he
  · exact cover_chunk87_w3 x h3.1 h3.2 he
  · exact cover_chunk87_w4 x h4.1 h4.2 he
  · exact cover_chunk87_w5 x h5.1 h5.2 he
  · exact cover_chunk87_w6 x h6.1 h6.2 he
  · exact cover_chunk87_w7 x h7.1 h7.2 he
  · exact cover_chunk87_w8 x h8.1 h8.2 he

/-- Window 1 of 8 of cover_chunk88: every even offset from 880000000 through 881249998
has a prime small complement in the banded list. -/
theorem cover_chunk88_w1 : ∀ x : ℕ, 880000000 ≤ x → x ≤ 881249998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact LeanLab.DtRS1998.Certificate294.offset_window
    (x0 := 880000000) (x1 := 881249998) (lo := 880000189) (W := 1649349)
    (Ds := offsets) (by norm_num)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (fun d hd => by have hb := offset_bounds d hd; omega)
    (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))

/-- Window 2 of 8 of cover_chunk88: every even offset from 881250000 through 882499998
has a prime small complement in the banded list. -/
theorem cover_chunk88_w2 : ∀ x : ℕ, 881250000 ≤ x → x ≤ 882499998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact LeanLab.DtRS1998.Certificate294.offset_window
    (x0 := 881250000) (x1 := 882499998) (lo := 881250189) (W := 1649349)
    (Ds := offsets) (by norm_num)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (fun d hd => by have hb := offset_bounds d hd; omega)
    (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))

/-- Window 3 of 8 of cover_chunk88: every even offset from 882500000 through 883749998
has a prime small complement in the banded list. -/
theorem cover_chunk88_w3 : ∀ x : ℕ, 882500000 ≤ x → x ≤ 883749998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact LeanLab.DtRS1998.Certificate294.offset_window
    (x0 := 882500000) (x1 := 883749998) (lo := 882500189) (W := 1649349)
    (Ds := offsets) (by norm_num)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (fun d hd => by have hb := offset_bounds d hd; omega)
    (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))

/-- Window 4 of 8 of cover_chunk88: every even offset from 883750000 through 884999998
has a prime small complement in the banded list. -/
theorem cover_chunk88_w4 : ∀ x : ℕ, 883750000 ≤ x → x ≤ 884999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact LeanLab.DtRS1998.Certificate294.offset_window
    (x0 := 883750000) (x1 := 884999998) (lo := 883750189) (W := 1649349)
    (Ds := offsets) (by norm_num)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (fun d hd => by have hb := offset_bounds d hd; omega)
    (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))

/-- Window 5 of 8 of cover_chunk88: every even offset from 885000000 through 886249998
has a prime small complement in the banded list. -/
theorem cover_chunk88_w5 : ∀ x : ℕ, 885000000 ≤ x → x ≤ 886249998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact LeanLab.DtRS1998.Certificate294.offset_window
    (x0 := 885000000) (x1 := 886249998) (lo := 885000189) (W := 1649349)
    (Ds := offsets) (by norm_num)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (fun d hd => by have hb := offset_bounds d hd; omega)
    (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))

/-- Window 6 of 8 of cover_chunk88: every even offset from 886250000 through 887499998
has a prime small complement in the banded list. -/
theorem cover_chunk88_w6 : ∀ x : ℕ, 886250000 ≤ x → x ≤ 887499998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact LeanLab.DtRS1998.Certificate294.offset_window
    (x0 := 886250000) (x1 := 887499998) (lo := 886250189) (W := 1649349)
    (Ds := offsets) (by norm_num)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (fun d hd => by have hb := offset_bounds d hd; omega)
    (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))

/-- Window 7 of 8 of cover_chunk88: every even offset from 887500000 through 888749998
has a prime small complement in the banded list. -/
theorem cover_chunk88_w7 : ∀ x : ℕ, 887500000 ≤ x → x ≤ 888749998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact LeanLab.DtRS1998.Certificate294.offset_window
    (x0 := 887500000) (x1 := 888749998) (lo := 887500189) (W := 1649349)
    (Ds := offsets) (by norm_num)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (fun d hd => by have hb := offset_bounds d hd; omega)
    (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))

/-- Window 8 of 8 of cover_chunk88: every even offset from 888750000 through 889999998
has a prime small complement in the banded list. -/
theorem cover_chunk88_w8 : ∀ x : ℕ, 888750000 ≤ x → x ≤ 889999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact LeanLab.DtRS1998.Certificate294.offset_window
    (x0 := 888750000) (x1 := 889999998) (lo := 888750189) (W := 1649349)
    (Ds := offsets) (by norm_num)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (fun d hd => by have hb := offset_bounds d hd; omega)
    (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))

/-- Assembly of the eight windows, character for character the statement of
cover_chunk88: every even offset from 880000000 through 889999998 has a prime small
complement in the banded list. -/
theorem cover_chunk88_F7974 : ∀ x : ℕ, 880000000 ≤ x → x ≤ 889999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hlo hhi he
  have hcases : (880000000 ≤ x ∧ x ≤ 881249998) ∨
      (881250000 ≤ x ∧ x ≤ 882499998) ∨
      (882500000 ≤ x ∧ x ≤ 883749998) ∨
      (883750000 ≤ x ∧ x ≤ 884999998) ∨
      (885000000 ≤ x ∧ x ≤ 886249998) ∨
      (886250000 ≤ x ∧ x ≤ 887499998) ∨
      (887500000 ≤ x ∧ x ≤ 888749998) ∨
      (888750000 ≤ x ∧ x ≤ 889999998) := by
    omega
  rcases hcases with h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8
  · exact cover_chunk88_w1 x h1.1 h1.2 he
  · exact cover_chunk88_w2 x h2.1 h2.2 he
  · exact cover_chunk88_w3 x h3.1 h3.2 he
  · exact cover_chunk88_w4 x h4.1 h4.2 he
  · exact cover_chunk88_w5 x h5.1 h5.2 he
  · exact cover_chunk88_w6 x h6.1 h6.2 he
  · exact cover_chunk88_w7 x h7.1 h7.2 he
  · exact cover_chunk88_w8 x h8.1 h8.2 he

/-- Window 1 of 8 of cover_chunk89: every even offset from 890000000 through 891249998
has a prime small complement in the banded list. -/
theorem cover_chunk89_w1 : ∀ x : ℕ, 890000000 ≤ x → x ≤ 891249998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact LeanLab.DtRS1998.Certificate294.offset_window
    (x0 := 890000000) (x1 := 891249998) (lo := 890000189) (W := 1649349)
    (Ds := offsets) (by norm_num)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (fun d hd => by have hb := offset_bounds d hd; omega)
    (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))

/-- Window 2 of 8 of cover_chunk89: every even offset from 891250000 through 892499998
has a prime small complement in the banded list. -/
theorem cover_chunk89_w2 : ∀ x : ℕ, 891250000 ≤ x → x ≤ 892499998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact LeanLab.DtRS1998.Certificate294.offset_window
    (x0 := 891250000) (x1 := 892499998) (lo := 891250189) (W := 1649349)
    (Ds := offsets) (by norm_num)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (fun d hd => by have hb := offset_bounds d hd; omega)
    (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))

/-- Window 3 of 8 of cover_chunk89: every even offset from 892500000 through 893749998
has a prime small complement in the banded list. -/
theorem cover_chunk89_w3 : ∀ x : ℕ, 892500000 ≤ x → x ≤ 893749998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact LeanLab.DtRS1998.Certificate294.offset_window
    (x0 := 892500000) (x1 := 893749998) (lo := 892500189) (W := 1649349)
    (Ds := offsets) (by norm_num)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (fun d hd => by have hb := offset_bounds d hd; omega)
    (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))

/-- Window 4 of 8 of cover_chunk89: every even offset from 893750000 through 894999998
has a prime small complement in the banded list. -/
theorem cover_chunk89_w4 : ∀ x : ℕ, 893750000 ≤ x → x ≤ 894999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact LeanLab.DtRS1998.Certificate294.offset_window
    (x0 := 893750000) (x1 := 894999998) (lo := 893750189) (W := 1649349)
    (Ds := offsets) (by norm_num)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (fun d hd => by have hb := offset_bounds d hd; omega)
    (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))

/-- Window 5 of 8 of cover_chunk89: every even offset from 895000000 through 896249998
has a prime small complement in the banded list. -/
theorem cover_chunk89_w5 : ∀ x : ℕ, 895000000 ≤ x → x ≤ 896249998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact LeanLab.DtRS1998.Certificate294.offset_window
    (x0 := 895000000) (x1 := 896249998) (lo := 895000189) (W := 1649349)
    (Ds := offsets) (by norm_num)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (fun d hd => by have hb := offset_bounds d hd; omega)
    (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))

/-- Window 6 of 8 of cover_chunk89: every even offset from 896250000 through 897499998
has a prime small complement in the banded list. -/
theorem cover_chunk89_w6 : ∀ x : ℕ, 896250000 ≤ x → x ≤ 897499998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact LeanLab.DtRS1998.Certificate294.offset_window
    (x0 := 896250000) (x1 := 897499998) (lo := 896250189) (W := 1649349)
    (Ds := offsets) (by norm_num)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (fun d hd => by have hb := offset_bounds d hd; omega)
    (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))

/-- Window 7 of 8 of cover_chunk89: every even offset from 897500000 through 898749998
has a prime small complement in the banded list. -/
theorem cover_chunk89_w7 : ∀ x : ℕ, 897500000 ≤ x → x ≤ 898749998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact LeanLab.DtRS1998.Certificate294.offset_window
    (x0 := 897500000) (x1 := 898749998) (lo := 897500189) (W := 1649349)
    (Ds := offsets) (by norm_num)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (fun d hd => by have hb := offset_bounds d hd; omega)
    (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))

/-- Window 8 of 8 of cover_chunk89: every even offset from 898750000 through 899999998
has a prime small complement in the banded list. -/
theorem cover_chunk89_w8 : ∀ x : ℕ, 898750000 ≤ x → x ≤ 899999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact LeanLab.DtRS1998.Certificate294.offset_window
    (x0 := 898750000) (x1 := 899999998) (lo := 898750189) (W := 1649349)
    (Ds := offsets) (by norm_num)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (fun d hd => by have hb := offset_bounds d hd; omega)
    (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))

/-- Assembly of the eight windows, character for character the statement of
cover_chunk89: every even offset from 890000000 through 899999998 has a prime small
complement in the banded list. -/
theorem cover_chunk89_F7974 : ∀ x : ℕ, 890000000 ≤ x → x ≤ 899999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hlo hhi he
  have hcases : (890000000 ≤ x ∧ x ≤ 891249998) ∨
      (891250000 ≤ x ∧ x ≤ 892499998) ∨
      (892500000 ≤ x ∧ x ≤ 893749998) ∨
      (893750000 ≤ x ∧ x ≤ 894999998) ∨
      (895000000 ≤ x ∧ x ≤ 896249998) ∨
      (896250000 ≤ x ∧ x ≤ 897499998) ∨
      (897500000 ≤ x ∧ x ≤ 898749998) ∨
      (898750000 ≤ x ∧ x ≤ 899999998) := by
    omega
  rcases hcases with h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8
  · exact cover_chunk89_w1 x h1.1 h1.2 he
  · exact cover_chunk89_w2 x h2.1 h2.2 he
  · exact cover_chunk89_w3 x h3.1 h3.2 he
  · exact cover_chunk89_w4 x h4.1 h4.2 he
  · exact cover_chunk89_w5 x h5.1 h5.2 he
  · exact cover_chunk89_w6 x h6.1 h6.2 he
  · exact cover_chunk89_w7 x h7.1 h7.2 he
  · exact cover_chunk89_w8 x h8.1 h8.2 he

/-- Window 1 of 8 of cover_chunk90: every even offset from 900000000 through 901249998
has a prime small complement in the banded list. -/
theorem cover_chunk90_w1 : ∀ x : ℕ, 900000000 ≤ x → x ≤ 901249998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact LeanLab.DtRS1998.Certificate294.offset_window
    (x0 := 900000000) (x1 := 901249998) (lo := 900000189) (W := 1649349)
    (Ds := offsets) (by norm_num)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (fun d hd => by have hb := offset_bounds d hd; omega)
    (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))

/-- Window 2 of 8 of cover_chunk90: every even offset from 901250000 through 902499998
has a prime small complement in the banded list. -/
theorem cover_chunk90_w2 : ∀ x : ℕ, 901250000 ≤ x → x ≤ 902499998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact LeanLab.DtRS1998.Certificate294.offset_window
    (x0 := 901250000) (x1 := 902499998) (lo := 901250189) (W := 1649349)
    (Ds := offsets) (by norm_num)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (fun d hd => by have hb := offset_bounds d hd; omega)
    (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))

/-- Window 3 of 8 of cover_chunk90: every even offset from 902500000 through 903749998
has a prime small complement in the banded list. -/
theorem cover_chunk90_w3 : ∀ x : ℕ, 902500000 ≤ x → x ≤ 903749998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact LeanLab.DtRS1998.Certificate294.offset_window
    (x0 := 902500000) (x1 := 903749998) (lo := 902500189) (W := 1649349)
    (Ds := offsets) (by norm_num)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (fun d hd => by have hb := offset_bounds d hd; omega)
    (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))

/-- Window 4 of 8 of cover_chunk90: every even offset from 903750000 through 904999998
has a prime small complement in the banded list. -/
theorem cover_chunk90_w4 : ∀ x : ℕ, 903750000 ≤ x → x ≤ 904999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact LeanLab.DtRS1998.Certificate294.offset_window
    (x0 := 903750000) (x1 := 904999998) (lo := 903750189) (W := 1649349)
    (Ds := offsets) (by norm_num)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (fun d hd => by have hb := offset_bounds d hd; omega)
    (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))

/-- Window 5 of 8 of cover_chunk90: every even offset from 905000000 through 906249998
has a prime small complement in the banded list. -/
theorem cover_chunk90_w5 : ∀ x : ℕ, 905000000 ≤ x → x ≤ 906249998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact LeanLab.DtRS1998.Certificate294.offset_window
    (x0 := 905000000) (x1 := 906249998) (lo := 905000189) (W := 1649349)
    (Ds := offsets) (by norm_num)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (fun d hd => by have hb := offset_bounds d hd; omega)
    (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))

/-- Window 6 of 8 of cover_chunk90: every even offset from 906250000 through 907499998
has a prime small complement in the banded list. -/
theorem cover_chunk90_w6 : ∀ x : ℕ, 906250000 ≤ x → x ≤ 907499998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact LeanLab.DtRS1998.Certificate294.offset_window
    (x0 := 906250000) (x1 := 907499998) (lo := 906250189) (W := 1649349)
    (Ds := offsets) (by norm_num)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (fun d hd => by have hb := offset_bounds d hd; omega)
    (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))

/-- Window 7 of 8 of cover_chunk90: every even offset from 907500000 through 908749998
has a prime small complement in the banded list. -/
theorem cover_chunk90_w7 : ∀ x : ℕ, 907500000 ≤ x → x ≤ 908749998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact LeanLab.DtRS1998.Certificate294.offset_window
    (x0 := 907500000) (x1 := 908749998) (lo := 907500189) (W := 1649349)
    (Ds := offsets) (by norm_num)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (fun d hd => by have hb := offset_bounds d hd; omega)
    (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))

/-- Window 8 of 8 of cover_chunk90: every even offset from 908750000 through 909999998
has a prime small complement in the banded list. -/
theorem cover_chunk90_w8 : ∀ x : ℕ, 908750000 ≤ x → x ≤ 909999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact LeanLab.DtRS1998.Certificate294.offset_window
    (x0 := 908750000) (x1 := 909999998) (lo := 908750189) (W := 1649349)
    (Ds := offsets) (by norm_num)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (fun d hd => by have hb := offset_bounds d hd; omega)
    (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))

/-- Assembly of the eight windows, character for character the statement of
cover_chunk90: every even offset from 900000000 through 909999998 has a prime small
complement in the banded list. -/
theorem cover_chunk90_F7974 : ∀ x : ℕ, 900000000 ≤ x → x ≤ 909999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hlo hhi he
  have hcases : (900000000 ≤ x ∧ x ≤ 901249998) ∨
      (901250000 ≤ x ∧ x ≤ 902499998) ∨
      (902500000 ≤ x ∧ x ≤ 903749998) ∨
      (903750000 ≤ x ∧ x ≤ 904999998) ∨
      (905000000 ≤ x ∧ x ≤ 906249998) ∨
      (906250000 ≤ x ∧ x ≤ 907499998) ∨
      (907500000 ≤ x ∧ x ≤ 908749998) ∨
      (908750000 ≤ x ∧ x ≤ 909999998) := by
    omega
  rcases hcases with h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8
  · exact cover_chunk90_w1 x h1.1 h1.2 he
  · exact cover_chunk90_w2 x h2.1 h2.2 he
  · exact cover_chunk90_w3 x h3.1 h3.2 he
  · exact cover_chunk90_w4 x h4.1 h4.2 he
  · exact cover_chunk90_w5 x h5.1 h5.2 he
  · exact cover_chunk90_w6 x h6.1 h6.2 he
  · exact cover_chunk90_w7 x h7.1 h7.2 he
  · exact cover_chunk90_w8 x h8.1 h8.2 he


end LeanLab.DtRS1998.ChunksD17974
