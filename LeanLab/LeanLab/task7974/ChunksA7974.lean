/-
The chunk covers cover_chunk22, cover_chunk23, cover_chunk24, cover_chunk25, cover_chunk26, cover_chunk27, cover_chunk28, cover_chunk29, cover_chunk30, cover_chunk31, cover_chunk32, cover_chunk33, cover_chunk34, cover_chunk35, cover_chunk36, cover_chunk37, cover_chunk38, cover_chunk39, cover_chunk40, cover_chunk41 of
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

namespace LeanLab.DtRS1998.ChunksA7974

open LeanLab.DtRS1998.Table2Band200

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false

/-- Window 1 of 8 of cover_chunk22: every even offset from 220000000 through 221249998
has a prime small complement in the banded list. -/
theorem cover_chunk22_w1 : ∀ x : ℕ, 220000000 ≤ x → x ≤ 221249998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact LeanLab.DtRS1998.Certificate294.offset_window
    (x0 := 220000000) (x1 := 221249998) (lo := 220000189) (W := 1649349)
    (Ds := offsets) (by norm_num)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (fun d hd => by have hb := offset_bounds d hd; omega)
    (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))

/-- Window 2 of 8 of cover_chunk22: every even offset from 221250000 through 222499998
has a prime small complement in the banded list. -/
theorem cover_chunk22_w2 : ∀ x : ℕ, 221250000 ≤ x → x ≤ 222499998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact LeanLab.DtRS1998.Certificate294.offset_window
    (x0 := 221250000) (x1 := 222499998) (lo := 221250189) (W := 1649349)
    (Ds := offsets) (by norm_num)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (fun d hd => by have hb := offset_bounds d hd; omega)
    (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))

/-- Window 3 of 8 of cover_chunk22: every even offset from 222500000 through 223749998
has a prime small complement in the banded list. -/
theorem cover_chunk22_w3 : ∀ x : ℕ, 222500000 ≤ x → x ≤ 223749998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact LeanLab.DtRS1998.Certificate294.offset_window
    (x0 := 222500000) (x1 := 223749998) (lo := 222500189) (W := 1649349)
    (Ds := offsets) (by norm_num)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (fun d hd => by have hb := offset_bounds d hd; omega)
    (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))

/-- Window 4 of 8 of cover_chunk22: every even offset from 223750000 through 224999998
has a prime small complement in the banded list. -/
theorem cover_chunk22_w4 : ∀ x : ℕ, 223750000 ≤ x → x ≤ 224999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact LeanLab.DtRS1998.Certificate294.offset_window
    (x0 := 223750000) (x1 := 224999998) (lo := 223750189) (W := 1649349)
    (Ds := offsets) (by norm_num)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (fun d hd => by have hb := offset_bounds d hd; omega)
    (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))

/-- Window 5 of 8 of cover_chunk22: every even offset from 225000000 through 226249998
has a prime small complement in the banded list. -/
theorem cover_chunk22_w5 : ∀ x : ℕ, 225000000 ≤ x → x ≤ 226249998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact LeanLab.DtRS1998.Certificate294.offset_window
    (x0 := 225000000) (x1 := 226249998) (lo := 225000189) (W := 1649349)
    (Ds := offsets) (by norm_num)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (fun d hd => by have hb := offset_bounds d hd; omega)
    (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))

/-- Window 6 of 8 of cover_chunk22: every even offset from 226250000 through 227499998
has a prime small complement in the banded list. -/
theorem cover_chunk22_w6 : ∀ x : ℕ, 226250000 ≤ x → x ≤ 227499998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact LeanLab.DtRS1998.Certificate294.offset_window
    (x0 := 226250000) (x1 := 227499998) (lo := 226250189) (W := 1649349)
    (Ds := offsets) (by norm_num)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (fun d hd => by have hb := offset_bounds d hd; omega)
    (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))

/-- Window 7 of 8 of cover_chunk22: every even offset from 227500000 through 228749998
has a prime small complement in the banded list. -/
theorem cover_chunk22_w7 : ∀ x : ℕ, 227500000 ≤ x → x ≤ 228749998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact LeanLab.DtRS1998.Certificate294.offset_window
    (x0 := 227500000) (x1 := 228749998) (lo := 227500189) (W := 1649349)
    (Ds := offsets) (by norm_num)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (fun d hd => by have hb := offset_bounds d hd; omega)
    (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))

/-- Window 8 of 8 of cover_chunk22: every even offset from 228750000 through 229999998
has a prime small complement in the banded list. -/
theorem cover_chunk22_w8 : ∀ x : ℕ, 228750000 ≤ x → x ≤ 229999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact LeanLab.DtRS1998.Certificate294.offset_window
    (x0 := 228750000) (x1 := 229999998) (lo := 228750189) (W := 1649349)
    (Ds := offsets) (by norm_num)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (fun d hd => by have hb := offset_bounds d hd; omega)
    (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))

/-- Assembly of the eight windows, character for character the statement of
cover_chunk22: every even offset from 220000000 through 229999998 has a prime small
complement in the banded list. -/
theorem cover_chunk22_F7974 : ∀ x : ℕ, 220000000 ≤ x → x ≤ 229999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hlo hhi he
  have hcases : (220000000 ≤ x ∧ x ≤ 221249998) ∨
      (221250000 ≤ x ∧ x ≤ 222499998) ∨
      (222500000 ≤ x ∧ x ≤ 223749998) ∨
      (223750000 ≤ x ∧ x ≤ 224999998) ∨
      (225000000 ≤ x ∧ x ≤ 226249998) ∨
      (226250000 ≤ x ∧ x ≤ 227499998) ∨
      (227500000 ≤ x ∧ x ≤ 228749998) ∨
      (228750000 ≤ x ∧ x ≤ 229999998) := by
    omega
  rcases hcases with h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8
  · exact cover_chunk22_w1 x h1.1 h1.2 he
  · exact cover_chunk22_w2 x h2.1 h2.2 he
  · exact cover_chunk22_w3 x h3.1 h3.2 he
  · exact cover_chunk22_w4 x h4.1 h4.2 he
  · exact cover_chunk22_w5 x h5.1 h5.2 he
  · exact cover_chunk22_w6 x h6.1 h6.2 he
  · exact cover_chunk22_w7 x h7.1 h7.2 he
  · exact cover_chunk22_w8 x h8.1 h8.2 he

/-- Window 1 of 8 of cover_chunk23: every even offset from 230000000 through 231249998
has a prime small complement in the banded list. -/
theorem cover_chunk23_w1 : ∀ x : ℕ, 230000000 ≤ x → x ≤ 231249998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact LeanLab.DtRS1998.Certificate294.offset_window
    (x0 := 230000000) (x1 := 231249998) (lo := 230000189) (W := 1649349)
    (Ds := offsets) (by norm_num)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (fun d hd => by have hb := offset_bounds d hd; omega)
    (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))

/-- Window 2 of 8 of cover_chunk23: every even offset from 231250000 through 232499998
has a prime small complement in the banded list. -/
theorem cover_chunk23_w2 : ∀ x : ℕ, 231250000 ≤ x → x ≤ 232499998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact LeanLab.DtRS1998.Certificate294.offset_window
    (x0 := 231250000) (x1 := 232499998) (lo := 231250189) (W := 1649349)
    (Ds := offsets) (by norm_num)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (fun d hd => by have hb := offset_bounds d hd; omega)
    (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))

/-- Window 3 of 8 of cover_chunk23: every even offset from 232500000 through 233749998
has a prime small complement in the banded list. -/
theorem cover_chunk23_w3 : ∀ x : ℕ, 232500000 ≤ x → x ≤ 233749998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact LeanLab.DtRS1998.Certificate294.offset_window
    (x0 := 232500000) (x1 := 233749998) (lo := 232500189) (W := 1649349)
    (Ds := offsets) (by norm_num)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (fun d hd => by have hb := offset_bounds d hd; omega)
    (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))

/-- Window 4 of 8 of cover_chunk23: every even offset from 233750000 through 234999998
has a prime small complement in the banded list. -/
theorem cover_chunk23_w4 : ∀ x : ℕ, 233750000 ≤ x → x ≤ 234999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact LeanLab.DtRS1998.Certificate294.offset_window
    (x0 := 233750000) (x1 := 234999998) (lo := 233750189) (W := 1649349)
    (Ds := offsets) (by norm_num)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (fun d hd => by have hb := offset_bounds d hd; omega)
    (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))

/-- Window 5 of 8 of cover_chunk23: every even offset from 235000000 through 236249998
has a prime small complement in the banded list. -/
theorem cover_chunk23_w5 : ∀ x : ℕ, 235000000 ≤ x → x ≤ 236249998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact LeanLab.DtRS1998.Certificate294.offset_window
    (x0 := 235000000) (x1 := 236249998) (lo := 235000189) (W := 1649349)
    (Ds := offsets) (by norm_num)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (fun d hd => by have hb := offset_bounds d hd; omega)
    (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))

/-- Window 6 of 8 of cover_chunk23: every even offset from 236250000 through 237499998
has a prime small complement in the banded list. -/
theorem cover_chunk23_w6 : ∀ x : ℕ, 236250000 ≤ x → x ≤ 237499998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact LeanLab.DtRS1998.Certificate294.offset_window
    (x0 := 236250000) (x1 := 237499998) (lo := 236250189) (W := 1649349)
    (Ds := offsets) (by norm_num)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (fun d hd => by have hb := offset_bounds d hd; omega)
    (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))

/-- Window 7 of 8 of cover_chunk23: every even offset from 237500000 through 238749998
has a prime small complement in the banded list. -/
theorem cover_chunk23_w7 : ∀ x : ℕ, 237500000 ≤ x → x ≤ 238749998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact LeanLab.DtRS1998.Certificate294.offset_window
    (x0 := 237500000) (x1 := 238749998) (lo := 237500189) (W := 1649349)
    (Ds := offsets) (by norm_num)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (fun d hd => by have hb := offset_bounds d hd; omega)
    (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))

/-- Window 8 of 8 of cover_chunk23: every even offset from 238750000 through 239999998
has a prime small complement in the banded list. -/
theorem cover_chunk23_w8 : ∀ x : ℕ, 238750000 ≤ x → x ≤ 239999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact LeanLab.DtRS1998.Certificate294.offset_window
    (x0 := 238750000) (x1 := 239999998) (lo := 238750189) (W := 1649349)
    (Ds := offsets) (by norm_num)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (fun d hd => by have hb := offset_bounds d hd; omega)
    (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))

/-- Assembly of the eight windows, character for character the statement of
cover_chunk23: every even offset from 230000000 through 239999998 has a prime small
complement in the banded list. -/
theorem cover_chunk23_F7974 : ∀ x : ℕ, 230000000 ≤ x → x ≤ 239999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hlo hhi he
  have hcases : (230000000 ≤ x ∧ x ≤ 231249998) ∨
      (231250000 ≤ x ∧ x ≤ 232499998) ∨
      (232500000 ≤ x ∧ x ≤ 233749998) ∨
      (233750000 ≤ x ∧ x ≤ 234999998) ∨
      (235000000 ≤ x ∧ x ≤ 236249998) ∨
      (236250000 ≤ x ∧ x ≤ 237499998) ∨
      (237500000 ≤ x ∧ x ≤ 238749998) ∨
      (238750000 ≤ x ∧ x ≤ 239999998) := by
    omega
  rcases hcases with h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8
  · exact cover_chunk23_w1 x h1.1 h1.2 he
  · exact cover_chunk23_w2 x h2.1 h2.2 he
  · exact cover_chunk23_w3 x h3.1 h3.2 he
  · exact cover_chunk23_w4 x h4.1 h4.2 he
  · exact cover_chunk23_w5 x h5.1 h5.2 he
  · exact cover_chunk23_w6 x h6.1 h6.2 he
  · exact cover_chunk23_w7 x h7.1 h7.2 he
  · exact cover_chunk23_w8 x h8.1 h8.2 he

/-- Window 1 of 8 of cover_chunk24: every even offset from 240000000 through 241249998
has a prime small complement in the banded list. -/
theorem cover_chunk24_w1 : ∀ x : ℕ, 240000000 ≤ x → x ≤ 241249998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact LeanLab.DtRS1998.Certificate294.offset_window
    (x0 := 240000000) (x1 := 241249998) (lo := 240000189) (W := 1649349)
    (Ds := offsets) (by norm_num)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (fun d hd => by have hb := offset_bounds d hd; omega)
    (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))

/-- Window 2 of 8 of cover_chunk24: every even offset from 241250000 through 242499998
has a prime small complement in the banded list. -/
theorem cover_chunk24_w2 : ∀ x : ℕ, 241250000 ≤ x → x ≤ 242499998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact LeanLab.DtRS1998.Certificate294.offset_window
    (x0 := 241250000) (x1 := 242499998) (lo := 241250189) (W := 1649349)
    (Ds := offsets) (by norm_num)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (fun d hd => by have hb := offset_bounds d hd; omega)
    (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))

/-- Window 3 of 8 of cover_chunk24: every even offset from 242500000 through 243749998
has a prime small complement in the banded list. -/
theorem cover_chunk24_w3 : ∀ x : ℕ, 242500000 ≤ x → x ≤ 243749998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact LeanLab.DtRS1998.Certificate294.offset_window
    (x0 := 242500000) (x1 := 243749998) (lo := 242500189) (W := 1649349)
    (Ds := offsets) (by norm_num)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (fun d hd => by have hb := offset_bounds d hd; omega)
    (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))

/-- Window 4 of 8 of cover_chunk24: every even offset from 243750000 through 244999998
has a prime small complement in the banded list. -/
theorem cover_chunk24_w4 : ∀ x : ℕ, 243750000 ≤ x → x ≤ 244999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact LeanLab.DtRS1998.Certificate294.offset_window
    (x0 := 243750000) (x1 := 244999998) (lo := 243750189) (W := 1649349)
    (Ds := offsets) (by norm_num)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (fun d hd => by have hb := offset_bounds d hd; omega)
    (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))

/-- Window 5 of 8 of cover_chunk24: every even offset from 245000000 through 246249998
has a prime small complement in the banded list. -/
theorem cover_chunk24_w5 : ∀ x : ℕ, 245000000 ≤ x → x ≤ 246249998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact LeanLab.DtRS1998.Certificate294.offset_window
    (x0 := 245000000) (x1 := 246249998) (lo := 245000189) (W := 1649349)
    (Ds := offsets) (by norm_num)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (fun d hd => by have hb := offset_bounds d hd; omega)
    (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))

/-- Window 6 of 8 of cover_chunk24: every even offset from 246250000 through 247499998
has a prime small complement in the banded list. -/
theorem cover_chunk24_w6 : ∀ x : ℕ, 246250000 ≤ x → x ≤ 247499998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact LeanLab.DtRS1998.Certificate294.offset_window
    (x0 := 246250000) (x1 := 247499998) (lo := 246250189) (W := 1649349)
    (Ds := offsets) (by norm_num)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (fun d hd => by have hb := offset_bounds d hd; omega)
    (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))

/-- Window 7 of 8 of cover_chunk24: every even offset from 247500000 through 248749998
has a prime small complement in the banded list. -/
theorem cover_chunk24_w7 : ∀ x : ℕ, 247500000 ≤ x → x ≤ 248749998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact LeanLab.DtRS1998.Certificate294.offset_window
    (x0 := 247500000) (x1 := 248749998) (lo := 247500189) (W := 1649349)
    (Ds := offsets) (by norm_num)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (fun d hd => by have hb := offset_bounds d hd; omega)
    (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))

/-- Window 8 of 8 of cover_chunk24: every even offset from 248750000 through 249999998
has a prime small complement in the banded list. -/
theorem cover_chunk24_w8 : ∀ x : ℕ, 248750000 ≤ x → x ≤ 249999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact LeanLab.DtRS1998.Certificate294.offset_window
    (x0 := 248750000) (x1 := 249999998) (lo := 248750189) (W := 1649349)
    (Ds := offsets) (by norm_num)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (fun d hd => by have hb := offset_bounds d hd; omega)
    (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))

/-- Assembly of the eight windows, character for character the statement of
cover_chunk24: every even offset from 240000000 through 249999998 has a prime small
complement in the banded list. -/
theorem cover_chunk24_F7974 : ∀ x : ℕ, 240000000 ≤ x → x ≤ 249999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hlo hhi he
  have hcases : (240000000 ≤ x ∧ x ≤ 241249998) ∨
      (241250000 ≤ x ∧ x ≤ 242499998) ∨
      (242500000 ≤ x ∧ x ≤ 243749998) ∨
      (243750000 ≤ x ∧ x ≤ 244999998) ∨
      (245000000 ≤ x ∧ x ≤ 246249998) ∨
      (246250000 ≤ x ∧ x ≤ 247499998) ∨
      (247500000 ≤ x ∧ x ≤ 248749998) ∨
      (248750000 ≤ x ∧ x ≤ 249999998) := by
    omega
  rcases hcases with h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8
  · exact cover_chunk24_w1 x h1.1 h1.2 he
  · exact cover_chunk24_w2 x h2.1 h2.2 he
  · exact cover_chunk24_w3 x h3.1 h3.2 he
  · exact cover_chunk24_w4 x h4.1 h4.2 he
  · exact cover_chunk24_w5 x h5.1 h5.2 he
  · exact cover_chunk24_w6 x h6.1 h6.2 he
  · exact cover_chunk24_w7 x h7.1 h7.2 he
  · exact cover_chunk24_w8 x h8.1 h8.2 he

/-- Window 1 of 8 of cover_chunk25: every even offset from 250000000 through 251249998
has a prime small complement in the banded list. -/
theorem cover_chunk25_w1 : ∀ x : ℕ, 250000000 ≤ x → x ≤ 251249998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact LeanLab.DtRS1998.Certificate294.offset_window
    (x0 := 250000000) (x1 := 251249998) (lo := 250000189) (W := 1649349)
    (Ds := offsets) (by norm_num)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (fun d hd => by have hb := offset_bounds d hd; omega)
    (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))

/-- Window 2 of 8 of cover_chunk25: every even offset from 251250000 through 252499998
has a prime small complement in the banded list. -/
theorem cover_chunk25_w2 : ∀ x : ℕ, 251250000 ≤ x → x ≤ 252499998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact LeanLab.DtRS1998.Certificate294.offset_window
    (x0 := 251250000) (x1 := 252499998) (lo := 251250189) (W := 1649349)
    (Ds := offsets) (by norm_num)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (fun d hd => by have hb := offset_bounds d hd; omega)
    (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))

/-- Window 3 of 8 of cover_chunk25: every even offset from 252500000 through 253749998
has a prime small complement in the banded list. -/
theorem cover_chunk25_w3 : ∀ x : ℕ, 252500000 ≤ x → x ≤ 253749998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact LeanLab.DtRS1998.Certificate294.offset_window
    (x0 := 252500000) (x1 := 253749998) (lo := 252500189) (W := 1649349)
    (Ds := offsets) (by norm_num)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (fun d hd => by have hb := offset_bounds d hd; omega)
    (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))

/-- Window 4 of 8 of cover_chunk25: every even offset from 253750000 through 254999998
has a prime small complement in the banded list. -/
theorem cover_chunk25_w4 : ∀ x : ℕ, 253750000 ≤ x → x ≤ 254999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact LeanLab.DtRS1998.Certificate294.offset_window
    (x0 := 253750000) (x1 := 254999998) (lo := 253750189) (W := 1649349)
    (Ds := offsets) (by norm_num)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (fun d hd => by have hb := offset_bounds d hd; omega)
    (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))

/-- Window 5 of 8 of cover_chunk25: every even offset from 255000000 through 256249998
has a prime small complement in the banded list. -/
theorem cover_chunk25_w5 : ∀ x : ℕ, 255000000 ≤ x → x ≤ 256249998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact LeanLab.DtRS1998.Certificate294.offset_window
    (x0 := 255000000) (x1 := 256249998) (lo := 255000189) (W := 1649349)
    (Ds := offsets) (by norm_num)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (fun d hd => by have hb := offset_bounds d hd; omega)
    (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))

/-- Window 6 of 8 of cover_chunk25: every even offset from 256250000 through 257499998
has a prime small complement in the banded list. -/
theorem cover_chunk25_w6 : ∀ x : ℕ, 256250000 ≤ x → x ≤ 257499998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact LeanLab.DtRS1998.Certificate294.offset_window
    (x0 := 256250000) (x1 := 257499998) (lo := 256250189) (W := 1649349)
    (Ds := offsets) (by norm_num)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (fun d hd => by have hb := offset_bounds d hd; omega)
    (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))

/-- Window 7 of 8 of cover_chunk25: every even offset from 257500000 through 258749998
has a prime small complement in the banded list. -/
theorem cover_chunk25_w7 : ∀ x : ℕ, 257500000 ≤ x → x ≤ 258749998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact LeanLab.DtRS1998.Certificate294.offset_window
    (x0 := 257500000) (x1 := 258749998) (lo := 257500189) (W := 1649349)
    (Ds := offsets) (by norm_num)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (fun d hd => by have hb := offset_bounds d hd; omega)
    (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))

/-- Window 8 of 8 of cover_chunk25: every even offset from 258750000 through 259999998
has a prime small complement in the banded list. -/
theorem cover_chunk25_w8 : ∀ x : ℕ, 258750000 ≤ x → x ≤ 259999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact LeanLab.DtRS1998.Certificate294.offset_window
    (x0 := 258750000) (x1 := 259999998) (lo := 258750189) (W := 1649349)
    (Ds := offsets) (by norm_num)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (fun d hd => by have hb := offset_bounds d hd; omega)
    (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))

/-- Assembly of the eight windows, character for character the statement of
cover_chunk25: every even offset from 250000000 through 259999998 has a prime small
complement in the banded list. -/
theorem cover_chunk25_F7974 : ∀ x : ℕ, 250000000 ≤ x → x ≤ 259999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hlo hhi he
  have hcases : (250000000 ≤ x ∧ x ≤ 251249998) ∨
      (251250000 ≤ x ∧ x ≤ 252499998) ∨
      (252500000 ≤ x ∧ x ≤ 253749998) ∨
      (253750000 ≤ x ∧ x ≤ 254999998) ∨
      (255000000 ≤ x ∧ x ≤ 256249998) ∨
      (256250000 ≤ x ∧ x ≤ 257499998) ∨
      (257500000 ≤ x ∧ x ≤ 258749998) ∨
      (258750000 ≤ x ∧ x ≤ 259999998) := by
    omega
  rcases hcases with h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8
  · exact cover_chunk25_w1 x h1.1 h1.2 he
  · exact cover_chunk25_w2 x h2.1 h2.2 he
  · exact cover_chunk25_w3 x h3.1 h3.2 he
  · exact cover_chunk25_w4 x h4.1 h4.2 he
  · exact cover_chunk25_w5 x h5.1 h5.2 he
  · exact cover_chunk25_w6 x h6.1 h6.2 he
  · exact cover_chunk25_w7 x h7.1 h7.2 he
  · exact cover_chunk25_w8 x h8.1 h8.2 he

/-- Window 1 of 8 of cover_chunk26: every even offset from 260000000 through 261249998
has a prime small complement in the banded list. -/
theorem cover_chunk26_w1 : ∀ x : ℕ, 260000000 ≤ x → x ≤ 261249998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact LeanLab.DtRS1998.Certificate294.offset_window
    (x0 := 260000000) (x1 := 261249998) (lo := 260000189) (W := 1649349)
    (Ds := offsets) (by norm_num)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (fun d hd => by have hb := offset_bounds d hd; omega)
    (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))

/-- Window 2 of 8 of cover_chunk26: every even offset from 261250000 through 262499998
has a prime small complement in the banded list. -/
theorem cover_chunk26_w2 : ∀ x : ℕ, 261250000 ≤ x → x ≤ 262499998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact LeanLab.DtRS1998.Certificate294.offset_window
    (x0 := 261250000) (x1 := 262499998) (lo := 261250189) (W := 1649349)
    (Ds := offsets) (by norm_num)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (fun d hd => by have hb := offset_bounds d hd; omega)
    (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))

/-- Window 3 of 8 of cover_chunk26: every even offset from 262500000 through 263749998
has a prime small complement in the banded list. -/
theorem cover_chunk26_w3 : ∀ x : ℕ, 262500000 ≤ x → x ≤ 263749998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact LeanLab.DtRS1998.Certificate294.offset_window
    (x0 := 262500000) (x1 := 263749998) (lo := 262500189) (W := 1649349)
    (Ds := offsets) (by norm_num)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (fun d hd => by have hb := offset_bounds d hd; omega)
    (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))

/-- Window 4 of 8 of cover_chunk26: every even offset from 263750000 through 264999998
has a prime small complement in the banded list. -/
theorem cover_chunk26_w4 : ∀ x : ℕ, 263750000 ≤ x → x ≤ 264999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact LeanLab.DtRS1998.Certificate294.offset_window
    (x0 := 263750000) (x1 := 264999998) (lo := 263750189) (W := 1649349)
    (Ds := offsets) (by norm_num)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (fun d hd => by have hb := offset_bounds d hd; omega)
    (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))

/-- Window 5 of 8 of cover_chunk26: every even offset from 265000000 through 266249998
has a prime small complement in the banded list. -/
theorem cover_chunk26_w5 : ∀ x : ℕ, 265000000 ≤ x → x ≤ 266249998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact LeanLab.DtRS1998.Certificate294.offset_window
    (x0 := 265000000) (x1 := 266249998) (lo := 265000189) (W := 1649349)
    (Ds := offsets) (by norm_num)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (fun d hd => by have hb := offset_bounds d hd; omega)
    (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))

/-- Window 6 of 8 of cover_chunk26: every even offset from 266250000 through 267499998
has a prime small complement in the banded list. -/
theorem cover_chunk26_w6 : ∀ x : ℕ, 266250000 ≤ x → x ≤ 267499998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact LeanLab.DtRS1998.Certificate294.offset_window
    (x0 := 266250000) (x1 := 267499998) (lo := 266250189) (W := 1649349)
    (Ds := offsets) (by norm_num)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (fun d hd => by have hb := offset_bounds d hd; omega)
    (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))

/-- Window 7 of 8 of cover_chunk26: every even offset from 267500000 through 268749998
has a prime small complement in the banded list. -/
theorem cover_chunk26_w7 : ∀ x : ℕ, 267500000 ≤ x → x ≤ 268749998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact LeanLab.DtRS1998.Certificate294.offset_window
    (x0 := 267500000) (x1 := 268749998) (lo := 267500189) (W := 1649349)
    (Ds := offsets) (by norm_num)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (fun d hd => by have hb := offset_bounds d hd; omega)
    (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))

/-- Window 8 of 8 of cover_chunk26: every even offset from 268750000 through 269999998
has a prime small complement in the banded list. -/
theorem cover_chunk26_w8 : ∀ x : ℕ, 268750000 ≤ x → x ≤ 269999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact LeanLab.DtRS1998.Certificate294.offset_window
    (x0 := 268750000) (x1 := 269999998) (lo := 268750189) (W := 1649349)
    (Ds := offsets) (by norm_num)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (fun d hd => by have hb := offset_bounds d hd; omega)
    (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))

/-- Assembly of the eight windows, character for character the statement of
cover_chunk26: every even offset from 260000000 through 269999998 has a prime small
complement in the banded list. -/
theorem cover_chunk26_F7974 : ∀ x : ℕ, 260000000 ≤ x → x ≤ 269999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hlo hhi he
  have hcases : (260000000 ≤ x ∧ x ≤ 261249998) ∨
      (261250000 ≤ x ∧ x ≤ 262499998) ∨
      (262500000 ≤ x ∧ x ≤ 263749998) ∨
      (263750000 ≤ x ∧ x ≤ 264999998) ∨
      (265000000 ≤ x ∧ x ≤ 266249998) ∨
      (266250000 ≤ x ∧ x ≤ 267499998) ∨
      (267500000 ≤ x ∧ x ≤ 268749998) ∨
      (268750000 ≤ x ∧ x ≤ 269999998) := by
    omega
  rcases hcases with h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8
  · exact cover_chunk26_w1 x h1.1 h1.2 he
  · exact cover_chunk26_w2 x h2.1 h2.2 he
  · exact cover_chunk26_w3 x h3.1 h3.2 he
  · exact cover_chunk26_w4 x h4.1 h4.2 he
  · exact cover_chunk26_w5 x h5.1 h5.2 he
  · exact cover_chunk26_w6 x h6.1 h6.2 he
  · exact cover_chunk26_w7 x h7.1 h7.2 he
  · exact cover_chunk26_w8 x h8.1 h8.2 he

/-- Window 1 of 8 of cover_chunk27: every even offset from 270000000 through 271249998
has a prime small complement in the banded list. -/
theorem cover_chunk27_w1 : ∀ x : ℕ, 270000000 ≤ x → x ≤ 271249998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact LeanLab.DtRS1998.Certificate294.offset_window
    (x0 := 270000000) (x1 := 271249998) (lo := 270000189) (W := 1649349)
    (Ds := offsets) (by norm_num)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (fun d hd => by have hb := offset_bounds d hd; omega)
    (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))

/-- Window 2 of 8 of cover_chunk27: every even offset from 271250000 through 272499998
has a prime small complement in the banded list. -/
theorem cover_chunk27_w2 : ∀ x : ℕ, 271250000 ≤ x → x ≤ 272499998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact LeanLab.DtRS1998.Certificate294.offset_window
    (x0 := 271250000) (x1 := 272499998) (lo := 271250189) (W := 1649349)
    (Ds := offsets) (by norm_num)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (fun d hd => by have hb := offset_bounds d hd; omega)
    (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))

/-- Window 3 of 8 of cover_chunk27: every even offset from 272500000 through 273749998
has a prime small complement in the banded list. -/
theorem cover_chunk27_w3 : ∀ x : ℕ, 272500000 ≤ x → x ≤ 273749998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact LeanLab.DtRS1998.Certificate294.offset_window
    (x0 := 272500000) (x1 := 273749998) (lo := 272500189) (W := 1649349)
    (Ds := offsets) (by norm_num)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (fun d hd => by have hb := offset_bounds d hd; omega)
    (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))

/-- Window 4 of 8 of cover_chunk27: every even offset from 273750000 through 274999998
has a prime small complement in the banded list. -/
theorem cover_chunk27_w4 : ∀ x : ℕ, 273750000 ≤ x → x ≤ 274999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact LeanLab.DtRS1998.Certificate294.offset_window
    (x0 := 273750000) (x1 := 274999998) (lo := 273750189) (W := 1649349)
    (Ds := offsets) (by norm_num)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (fun d hd => by have hb := offset_bounds d hd; omega)
    (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))

/-- Window 5 of 8 of cover_chunk27: every even offset from 275000000 through 276249998
has a prime small complement in the banded list. -/
theorem cover_chunk27_w5 : ∀ x : ℕ, 275000000 ≤ x → x ≤ 276249998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact LeanLab.DtRS1998.Certificate294.offset_window
    (x0 := 275000000) (x1 := 276249998) (lo := 275000189) (W := 1649349)
    (Ds := offsets) (by norm_num)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (fun d hd => by have hb := offset_bounds d hd; omega)
    (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))

/-- Window 6 of 8 of cover_chunk27: every even offset from 276250000 through 277499998
has a prime small complement in the banded list. -/
theorem cover_chunk27_w6 : ∀ x : ℕ, 276250000 ≤ x → x ≤ 277499998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact LeanLab.DtRS1998.Certificate294.offset_window
    (x0 := 276250000) (x1 := 277499998) (lo := 276250189) (W := 1649349)
    (Ds := offsets) (by norm_num)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (fun d hd => by have hb := offset_bounds d hd; omega)
    (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))

/-- Window 7 of 8 of cover_chunk27: every even offset from 277500000 through 278749998
has a prime small complement in the banded list. -/
theorem cover_chunk27_w7 : ∀ x : ℕ, 277500000 ≤ x → x ≤ 278749998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact LeanLab.DtRS1998.Certificate294.offset_window
    (x0 := 277500000) (x1 := 278749998) (lo := 277500189) (W := 1649349)
    (Ds := offsets) (by norm_num)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (fun d hd => by have hb := offset_bounds d hd; omega)
    (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))

/-- Window 8 of 8 of cover_chunk27: every even offset from 278750000 through 279999998
has a prime small complement in the banded list. -/
theorem cover_chunk27_w8 : ∀ x : ℕ, 278750000 ≤ x → x ≤ 279999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact LeanLab.DtRS1998.Certificate294.offset_window
    (x0 := 278750000) (x1 := 279999998) (lo := 278750189) (W := 1649349)
    (Ds := offsets) (by norm_num)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (fun d hd => by have hb := offset_bounds d hd; omega)
    (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))

/-- Assembly of the eight windows, character for character the statement of
cover_chunk27: every even offset from 270000000 through 279999998 has a prime small
complement in the banded list. -/
theorem cover_chunk27_F7974 : ∀ x : ℕ, 270000000 ≤ x → x ≤ 279999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hlo hhi he
  have hcases : (270000000 ≤ x ∧ x ≤ 271249998) ∨
      (271250000 ≤ x ∧ x ≤ 272499998) ∨
      (272500000 ≤ x ∧ x ≤ 273749998) ∨
      (273750000 ≤ x ∧ x ≤ 274999998) ∨
      (275000000 ≤ x ∧ x ≤ 276249998) ∨
      (276250000 ≤ x ∧ x ≤ 277499998) ∨
      (277500000 ≤ x ∧ x ≤ 278749998) ∨
      (278750000 ≤ x ∧ x ≤ 279999998) := by
    omega
  rcases hcases with h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8
  · exact cover_chunk27_w1 x h1.1 h1.2 he
  · exact cover_chunk27_w2 x h2.1 h2.2 he
  · exact cover_chunk27_w3 x h3.1 h3.2 he
  · exact cover_chunk27_w4 x h4.1 h4.2 he
  · exact cover_chunk27_w5 x h5.1 h5.2 he
  · exact cover_chunk27_w6 x h6.1 h6.2 he
  · exact cover_chunk27_w7 x h7.1 h7.2 he
  · exact cover_chunk27_w8 x h8.1 h8.2 he

/-- Window 1 of 8 of cover_chunk28: every even offset from 280000000 through 281249998
has a prime small complement in the banded list. -/
theorem cover_chunk28_w1 : ∀ x : ℕ, 280000000 ≤ x → x ≤ 281249998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact LeanLab.DtRS1998.Certificate294.offset_window
    (x0 := 280000000) (x1 := 281249998) (lo := 280000189) (W := 1649349)
    (Ds := offsets) (by norm_num)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (fun d hd => by have hb := offset_bounds d hd; omega)
    (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))

/-- Window 2 of 8 of cover_chunk28: every even offset from 281250000 through 282499998
has a prime small complement in the banded list. -/
theorem cover_chunk28_w2 : ∀ x : ℕ, 281250000 ≤ x → x ≤ 282499998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact LeanLab.DtRS1998.Certificate294.offset_window
    (x0 := 281250000) (x1 := 282499998) (lo := 281250189) (W := 1649349)
    (Ds := offsets) (by norm_num)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (fun d hd => by have hb := offset_bounds d hd; omega)
    (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))

/-- Window 3 of 8 of cover_chunk28: every even offset from 282500000 through 283749998
has a prime small complement in the banded list. -/
theorem cover_chunk28_w3 : ∀ x : ℕ, 282500000 ≤ x → x ≤ 283749998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact LeanLab.DtRS1998.Certificate294.offset_window
    (x0 := 282500000) (x1 := 283749998) (lo := 282500189) (W := 1649349)
    (Ds := offsets) (by norm_num)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (fun d hd => by have hb := offset_bounds d hd; omega)
    (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))

/-- Window 4 of 8 of cover_chunk28: every even offset from 283750000 through 284999998
has a prime small complement in the banded list. -/
theorem cover_chunk28_w4 : ∀ x : ℕ, 283750000 ≤ x → x ≤ 284999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact LeanLab.DtRS1998.Certificate294.offset_window
    (x0 := 283750000) (x1 := 284999998) (lo := 283750189) (W := 1649349)
    (Ds := offsets) (by norm_num)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (fun d hd => by have hb := offset_bounds d hd; omega)
    (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))

/-- Window 5 of 8 of cover_chunk28: every even offset from 285000000 through 286249998
has a prime small complement in the banded list. -/
theorem cover_chunk28_w5 : ∀ x : ℕ, 285000000 ≤ x → x ≤ 286249998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact LeanLab.DtRS1998.Certificate294.offset_window
    (x0 := 285000000) (x1 := 286249998) (lo := 285000189) (W := 1649349)
    (Ds := offsets) (by norm_num)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (fun d hd => by have hb := offset_bounds d hd; omega)
    (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))

/-- Window 6 of 8 of cover_chunk28: every even offset from 286250000 through 287499998
has a prime small complement in the banded list. -/
theorem cover_chunk28_w6 : ∀ x : ℕ, 286250000 ≤ x → x ≤ 287499998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact LeanLab.DtRS1998.Certificate294.offset_window
    (x0 := 286250000) (x1 := 287499998) (lo := 286250189) (W := 1649349)
    (Ds := offsets) (by norm_num)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (fun d hd => by have hb := offset_bounds d hd; omega)
    (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))

/-- Window 7 of 8 of cover_chunk28: every even offset from 287500000 through 288749998
has a prime small complement in the banded list. -/
theorem cover_chunk28_w7 : ∀ x : ℕ, 287500000 ≤ x → x ≤ 288749998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact LeanLab.DtRS1998.Certificate294.offset_window
    (x0 := 287500000) (x1 := 288749998) (lo := 287500189) (W := 1649349)
    (Ds := offsets) (by norm_num)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (fun d hd => by have hb := offset_bounds d hd; omega)
    (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))

/-- Window 8 of 8 of cover_chunk28: every even offset from 288750000 through 289999998
has a prime small complement in the banded list. -/
theorem cover_chunk28_w8 : ∀ x : ℕ, 288750000 ≤ x → x ≤ 289999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact LeanLab.DtRS1998.Certificate294.offset_window
    (x0 := 288750000) (x1 := 289999998) (lo := 288750189) (W := 1649349)
    (Ds := offsets) (by norm_num)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (fun d hd => by have hb := offset_bounds d hd; omega)
    (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))

/-- Assembly of the eight windows, character for character the statement of
cover_chunk28: every even offset from 280000000 through 289999998 has a prime small
complement in the banded list. -/
theorem cover_chunk28_F7974 : ∀ x : ℕ, 280000000 ≤ x → x ≤ 289999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hlo hhi he
  have hcases : (280000000 ≤ x ∧ x ≤ 281249998) ∨
      (281250000 ≤ x ∧ x ≤ 282499998) ∨
      (282500000 ≤ x ∧ x ≤ 283749998) ∨
      (283750000 ≤ x ∧ x ≤ 284999998) ∨
      (285000000 ≤ x ∧ x ≤ 286249998) ∨
      (286250000 ≤ x ∧ x ≤ 287499998) ∨
      (287500000 ≤ x ∧ x ≤ 288749998) ∨
      (288750000 ≤ x ∧ x ≤ 289999998) := by
    omega
  rcases hcases with h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8
  · exact cover_chunk28_w1 x h1.1 h1.2 he
  · exact cover_chunk28_w2 x h2.1 h2.2 he
  · exact cover_chunk28_w3 x h3.1 h3.2 he
  · exact cover_chunk28_w4 x h4.1 h4.2 he
  · exact cover_chunk28_w5 x h5.1 h5.2 he
  · exact cover_chunk28_w6 x h6.1 h6.2 he
  · exact cover_chunk28_w7 x h7.1 h7.2 he
  · exact cover_chunk28_w8 x h8.1 h8.2 he

/-- Window 1 of 8 of cover_chunk29: every even offset from 290000000 through 291249998
has a prime small complement in the banded list. -/
theorem cover_chunk29_w1 : ∀ x : ℕ, 290000000 ≤ x → x ≤ 291249998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact LeanLab.DtRS1998.Certificate294.offset_window
    (x0 := 290000000) (x1 := 291249998) (lo := 290000189) (W := 1649349)
    (Ds := offsets) (by norm_num)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (fun d hd => by have hb := offset_bounds d hd; omega)
    (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))

/-- Window 2 of 8 of cover_chunk29: every even offset from 291250000 through 292499998
has a prime small complement in the banded list. -/
theorem cover_chunk29_w2 : ∀ x : ℕ, 291250000 ≤ x → x ≤ 292499998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact LeanLab.DtRS1998.Certificate294.offset_window
    (x0 := 291250000) (x1 := 292499998) (lo := 291250189) (W := 1649349)
    (Ds := offsets) (by norm_num)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (fun d hd => by have hb := offset_bounds d hd; omega)
    (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))

/-- Window 3 of 8 of cover_chunk29: every even offset from 292500000 through 293749998
has a prime small complement in the banded list. -/
theorem cover_chunk29_w3 : ∀ x : ℕ, 292500000 ≤ x → x ≤ 293749998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact LeanLab.DtRS1998.Certificate294.offset_window
    (x0 := 292500000) (x1 := 293749998) (lo := 292500189) (W := 1649349)
    (Ds := offsets) (by norm_num)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (fun d hd => by have hb := offset_bounds d hd; omega)
    (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))

/-- Window 4 of 8 of cover_chunk29: every even offset from 293750000 through 294999998
has a prime small complement in the banded list. -/
theorem cover_chunk29_w4 : ∀ x : ℕ, 293750000 ≤ x → x ≤ 294999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact LeanLab.DtRS1998.Certificate294.offset_window
    (x0 := 293750000) (x1 := 294999998) (lo := 293750189) (W := 1649349)
    (Ds := offsets) (by norm_num)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (fun d hd => by have hb := offset_bounds d hd; omega)
    (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))

/-- Window 5 of 8 of cover_chunk29: every even offset from 295000000 through 296249998
has a prime small complement in the banded list. -/
theorem cover_chunk29_w5 : ∀ x : ℕ, 295000000 ≤ x → x ≤ 296249998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact LeanLab.DtRS1998.Certificate294.offset_window
    (x0 := 295000000) (x1 := 296249998) (lo := 295000189) (W := 1649349)
    (Ds := offsets) (by norm_num)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (fun d hd => by have hb := offset_bounds d hd; omega)
    (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))

/-- Window 6 of 8 of cover_chunk29: every even offset from 296250000 through 297499998
has a prime small complement in the banded list. -/
theorem cover_chunk29_w6 : ∀ x : ℕ, 296250000 ≤ x → x ≤ 297499998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact LeanLab.DtRS1998.Certificate294.offset_window
    (x0 := 296250000) (x1 := 297499998) (lo := 296250189) (W := 1649349)
    (Ds := offsets) (by norm_num)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (fun d hd => by have hb := offset_bounds d hd; omega)
    (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))

/-- Window 7 of 8 of cover_chunk29: every even offset from 297500000 through 298749998
has a prime small complement in the banded list. -/
theorem cover_chunk29_w7 : ∀ x : ℕ, 297500000 ≤ x → x ≤ 298749998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact LeanLab.DtRS1998.Certificate294.offset_window
    (x0 := 297500000) (x1 := 298749998) (lo := 297500189) (W := 1649349)
    (Ds := offsets) (by norm_num)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (fun d hd => by have hb := offset_bounds d hd; omega)
    (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))

/-- Window 8 of 8 of cover_chunk29: every even offset from 298750000 through 299999998
has a prime small complement in the banded list. -/
theorem cover_chunk29_w8 : ∀ x : ℕ, 298750000 ≤ x → x ≤ 299999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact LeanLab.DtRS1998.Certificate294.offset_window
    (x0 := 298750000) (x1 := 299999998) (lo := 298750189) (W := 1649349)
    (Ds := offsets) (by norm_num)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (fun d hd => by have hb := offset_bounds d hd; omega)
    (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))

/-- Assembly of the eight windows, character for character the statement of
cover_chunk29: every even offset from 290000000 through 299999998 has a prime small
complement in the banded list. -/
theorem cover_chunk29_F7974 : ∀ x : ℕ, 290000000 ≤ x → x ≤ 299999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hlo hhi he
  have hcases : (290000000 ≤ x ∧ x ≤ 291249998) ∨
      (291250000 ≤ x ∧ x ≤ 292499998) ∨
      (292500000 ≤ x ∧ x ≤ 293749998) ∨
      (293750000 ≤ x ∧ x ≤ 294999998) ∨
      (295000000 ≤ x ∧ x ≤ 296249998) ∨
      (296250000 ≤ x ∧ x ≤ 297499998) ∨
      (297500000 ≤ x ∧ x ≤ 298749998) ∨
      (298750000 ≤ x ∧ x ≤ 299999998) := by
    omega
  rcases hcases with h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8
  · exact cover_chunk29_w1 x h1.1 h1.2 he
  · exact cover_chunk29_w2 x h2.1 h2.2 he
  · exact cover_chunk29_w3 x h3.1 h3.2 he
  · exact cover_chunk29_w4 x h4.1 h4.2 he
  · exact cover_chunk29_w5 x h5.1 h5.2 he
  · exact cover_chunk29_w6 x h6.1 h6.2 he
  · exact cover_chunk29_w7 x h7.1 h7.2 he
  · exact cover_chunk29_w8 x h8.1 h8.2 he

/-- Window 1 of 8 of cover_chunk30: every even offset from 300000000 through 301249998
has a prime small complement in the banded list. -/
theorem cover_chunk30_w1 : ∀ x : ℕ, 300000000 ≤ x → x ≤ 301249998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact LeanLab.DtRS1998.Certificate294.offset_window
    (x0 := 300000000) (x1 := 301249998) (lo := 300000189) (W := 1649349)
    (Ds := offsets) (by norm_num)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (fun d hd => by have hb := offset_bounds d hd; omega)
    (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))

/-- Window 2 of 8 of cover_chunk30: every even offset from 301250000 through 302499998
has a prime small complement in the banded list. -/
theorem cover_chunk30_w2 : ∀ x : ℕ, 301250000 ≤ x → x ≤ 302499998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact LeanLab.DtRS1998.Certificate294.offset_window
    (x0 := 301250000) (x1 := 302499998) (lo := 301250189) (W := 1649349)
    (Ds := offsets) (by norm_num)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (fun d hd => by have hb := offset_bounds d hd; omega)
    (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))

/-- Window 3 of 8 of cover_chunk30: every even offset from 302500000 through 303749998
has a prime small complement in the banded list. -/
theorem cover_chunk30_w3 : ∀ x : ℕ, 302500000 ≤ x → x ≤ 303749998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact LeanLab.DtRS1998.Certificate294.offset_window
    (x0 := 302500000) (x1 := 303749998) (lo := 302500189) (W := 1649349)
    (Ds := offsets) (by norm_num)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (fun d hd => by have hb := offset_bounds d hd; omega)
    (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))

/-- Window 4 of 8 of cover_chunk30: every even offset from 303750000 through 304999998
has a prime small complement in the banded list. -/
theorem cover_chunk30_w4 : ∀ x : ℕ, 303750000 ≤ x → x ≤ 304999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact LeanLab.DtRS1998.Certificate294.offset_window
    (x0 := 303750000) (x1 := 304999998) (lo := 303750189) (W := 1649349)
    (Ds := offsets) (by norm_num)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (fun d hd => by have hb := offset_bounds d hd; omega)
    (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))

/-- Window 5 of 8 of cover_chunk30: every even offset from 305000000 through 306249998
has a prime small complement in the banded list. -/
theorem cover_chunk30_w5 : ∀ x : ℕ, 305000000 ≤ x → x ≤ 306249998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact LeanLab.DtRS1998.Certificate294.offset_window
    (x0 := 305000000) (x1 := 306249998) (lo := 305000189) (W := 1649349)
    (Ds := offsets) (by norm_num)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (fun d hd => by have hb := offset_bounds d hd; omega)
    (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))

/-- Window 6 of 8 of cover_chunk30: every even offset from 306250000 through 307499998
has a prime small complement in the banded list. -/
theorem cover_chunk30_w6 : ∀ x : ℕ, 306250000 ≤ x → x ≤ 307499998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact LeanLab.DtRS1998.Certificate294.offset_window
    (x0 := 306250000) (x1 := 307499998) (lo := 306250189) (W := 1649349)
    (Ds := offsets) (by norm_num)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (fun d hd => by have hb := offset_bounds d hd; omega)
    (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))

/-- Window 7 of 8 of cover_chunk30: every even offset from 307500000 through 308749998
has a prime small complement in the banded list. -/
theorem cover_chunk30_w7 : ∀ x : ℕ, 307500000 ≤ x → x ≤ 308749998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact LeanLab.DtRS1998.Certificate294.offset_window
    (x0 := 307500000) (x1 := 308749998) (lo := 307500189) (W := 1649349)
    (Ds := offsets) (by norm_num)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (fun d hd => by have hb := offset_bounds d hd; omega)
    (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))

/-- Window 8 of 8 of cover_chunk30: every even offset from 308750000 through 309999998
has a prime small complement in the banded list. -/
theorem cover_chunk30_w8 : ∀ x : ℕ, 308750000 ≤ x → x ≤ 309999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact LeanLab.DtRS1998.Certificate294.offset_window
    (x0 := 308750000) (x1 := 309999998) (lo := 308750189) (W := 1649349)
    (Ds := offsets) (by norm_num)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (fun d hd => by have hb := offset_bounds d hd; omega)
    (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))

/-- Assembly of the eight windows, character for character the statement of
cover_chunk30: every even offset from 300000000 through 309999998 has a prime small
complement in the banded list. -/
theorem cover_chunk30_F7974 : ∀ x : ℕ, 300000000 ≤ x → x ≤ 309999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hlo hhi he
  have hcases : (300000000 ≤ x ∧ x ≤ 301249998) ∨
      (301250000 ≤ x ∧ x ≤ 302499998) ∨
      (302500000 ≤ x ∧ x ≤ 303749998) ∨
      (303750000 ≤ x ∧ x ≤ 304999998) ∨
      (305000000 ≤ x ∧ x ≤ 306249998) ∨
      (306250000 ≤ x ∧ x ≤ 307499998) ∨
      (307500000 ≤ x ∧ x ≤ 308749998) ∨
      (308750000 ≤ x ∧ x ≤ 309999998) := by
    omega
  rcases hcases with h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8
  · exact cover_chunk30_w1 x h1.1 h1.2 he
  · exact cover_chunk30_w2 x h2.1 h2.2 he
  · exact cover_chunk30_w3 x h3.1 h3.2 he
  · exact cover_chunk30_w4 x h4.1 h4.2 he
  · exact cover_chunk30_w5 x h5.1 h5.2 he
  · exact cover_chunk30_w6 x h6.1 h6.2 he
  · exact cover_chunk30_w7 x h7.1 h7.2 he
  · exact cover_chunk30_w8 x h8.1 h8.2 he

/-- Window 1 of 8 of cover_chunk31: every even offset from 310000000 through 311249998
has a prime small complement in the banded list. -/
theorem cover_chunk31_w1 : ∀ x : ℕ, 310000000 ≤ x → x ≤ 311249998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact LeanLab.DtRS1998.Certificate294.offset_window
    (x0 := 310000000) (x1 := 311249998) (lo := 310000189) (W := 1649349)
    (Ds := offsets) (by norm_num)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (fun d hd => by have hb := offset_bounds d hd; omega)
    (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))

/-- Window 2 of 8 of cover_chunk31: every even offset from 311250000 through 312499998
has a prime small complement in the banded list. -/
theorem cover_chunk31_w2 : ∀ x : ℕ, 311250000 ≤ x → x ≤ 312499998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact LeanLab.DtRS1998.Certificate294.offset_window
    (x0 := 311250000) (x1 := 312499998) (lo := 311250189) (W := 1649349)
    (Ds := offsets) (by norm_num)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (fun d hd => by have hb := offset_bounds d hd; omega)
    (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))

/-- Window 3 of 8 of cover_chunk31: every even offset from 312500000 through 313749998
has a prime small complement in the banded list. -/
theorem cover_chunk31_w3 : ∀ x : ℕ, 312500000 ≤ x → x ≤ 313749998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact LeanLab.DtRS1998.Certificate294.offset_window
    (x0 := 312500000) (x1 := 313749998) (lo := 312500189) (W := 1649349)
    (Ds := offsets) (by norm_num)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (fun d hd => by have hb := offset_bounds d hd; omega)
    (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))

/-- Window 4 of 8 of cover_chunk31: every even offset from 313750000 through 314999998
has a prime small complement in the banded list. -/
theorem cover_chunk31_w4 : ∀ x : ℕ, 313750000 ≤ x → x ≤ 314999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact LeanLab.DtRS1998.Certificate294.offset_window
    (x0 := 313750000) (x1 := 314999998) (lo := 313750189) (W := 1649349)
    (Ds := offsets) (by norm_num)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (fun d hd => by have hb := offset_bounds d hd; omega)
    (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))

/-- Window 5 of 8 of cover_chunk31: every even offset from 315000000 through 316249998
has a prime small complement in the banded list. -/
theorem cover_chunk31_w5 : ∀ x : ℕ, 315000000 ≤ x → x ≤ 316249998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact LeanLab.DtRS1998.Certificate294.offset_window
    (x0 := 315000000) (x1 := 316249998) (lo := 315000189) (W := 1649349)
    (Ds := offsets) (by norm_num)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (fun d hd => by have hb := offset_bounds d hd; omega)
    (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))

/-- Window 6 of 8 of cover_chunk31: every even offset from 316250000 through 317499998
has a prime small complement in the banded list. -/
theorem cover_chunk31_w6 : ∀ x : ℕ, 316250000 ≤ x → x ≤ 317499998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact LeanLab.DtRS1998.Certificate294.offset_window
    (x0 := 316250000) (x1 := 317499998) (lo := 316250189) (W := 1649349)
    (Ds := offsets) (by norm_num)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (fun d hd => by have hb := offset_bounds d hd; omega)
    (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))

/-- Window 7 of 8 of cover_chunk31: every even offset from 317500000 through 318749998
has a prime small complement in the banded list. -/
theorem cover_chunk31_w7 : ∀ x : ℕ, 317500000 ≤ x → x ≤ 318749998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact LeanLab.DtRS1998.Certificate294.offset_window
    (x0 := 317500000) (x1 := 318749998) (lo := 317500189) (W := 1649349)
    (Ds := offsets) (by norm_num)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (fun d hd => by have hb := offset_bounds d hd; omega)
    (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))

/-- Window 8 of 8 of cover_chunk31: every even offset from 318750000 through 319999998
has a prime small complement in the banded list. -/
theorem cover_chunk31_w8 : ∀ x : ℕ, 318750000 ≤ x → x ≤ 319999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact LeanLab.DtRS1998.Certificate294.offset_window
    (x0 := 318750000) (x1 := 319999998) (lo := 318750189) (W := 1649349)
    (Ds := offsets) (by norm_num)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (fun d hd => by have hb := offset_bounds d hd; omega)
    (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))

/-- Assembly of the eight windows, character for character the statement of
cover_chunk31: every even offset from 310000000 through 319999998 has a prime small
complement in the banded list. -/
theorem cover_chunk31_F7974 : ∀ x : ℕ, 310000000 ≤ x → x ≤ 319999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hlo hhi he
  have hcases : (310000000 ≤ x ∧ x ≤ 311249998) ∨
      (311250000 ≤ x ∧ x ≤ 312499998) ∨
      (312500000 ≤ x ∧ x ≤ 313749998) ∨
      (313750000 ≤ x ∧ x ≤ 314999998) ∨
      (315000000 ≤ x ∧ x ≤ 316249998) ∨
      (316250000 ≤ x ∧ x ≤ 317499998) ∨
      (317500000 ≤ x ∧ x ≤ 318749998) ∨
      (318750000 ≤ x ∧ x ≤ 319999998) := by
    omega
  rcases hcases with h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8
  · exact cover_chunk31_w1 x h1.1 h1.2 he
  · exact cover_chunk31_w2 x h2.1 h2.2 he
  · exact cover_chunk31_w3 x h3.1 h3.2 he
  · exact cover_chunk31_w4 x h4.1 h4.2 he
  · exact cover_chunk31_w5 x h5.1 h5.2 he
  · exact cover_chunk31_w6 x h6.1 h6.2 he
  · exact cover_chunk31_w7 x h7.1 h7.2 he
  · exact cover_chunk31_w8 x h8.1 h8.2 he

/-- Window 1 of 8 of cover_chunk32: every even offset from 320000000 through 321249998
has a prime small complement in the banded list. -/
theorem cover_chunk32_w1 : ∀ x : ℕ, 320000000 ≤ x → x ≤ 321249998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact LeanLab.DtRS1998.Certificate294.offset_window
    (x0 := 320000000) (x1 := 321249998) (lo := 320000189) (W := 1649349)
    (Ds := offsets) (by norm_num)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (fun d hd => by have hb := offset_bounds d hd; omega)
    (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))

/-- Window 2 of 8 of cover_chunk32: every even offset from 321250000 through 322499998
has a prime small complement in the banded list. -/
theorem cover_chunk32_w2 : ∀ x : ℕ, 321250000 ≤ x → x ≤ 322499998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact LeanLab.DtRS1998.Certificate294.offset_window
    (x0 := 321250000) (x1 := 322499998) (lo := 321250189) (W := 1649349)
    (Ds := offsets) (by norm_num)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (fun d hd => by have hb := offset_bounds d hd; omega)
    (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))

/-- Window 3 of 8 of cover_chunk32: every even offset from 322500000 through 323749998
has a prime small complement in the banded list. -/
theorem cover_chunk32_w3 : ∀ x : ℕ, 322500000 ≤ x → x ≤ 323749998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact LeanLab.DtRS1998.Certificate294.offset_window
    (x0 := 322500000) (x1 := 323749998) (lo := 322500189) (W := 1649349)
    (Ds := offsets) (by norm_num)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (fun d hd => by have hb := offset_bounds d hd; omega)
    (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))

/-- Window 4 of 8 of cover_chunk32: every even offset from 323750000 through 324999998
has a prime small complement in the banded list. -/
theorem cover_chunk32_w4 : ∀ x : ℕ, 323750000 ≤ x → x ≤ 324999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact LeanLab.DtRS1998.Certificate294.offset_window
    (x0 := 323750000) (x1 := 324999998) (lo := 323750189) (W := 1649349)
    (Ds := offsets) (by norm_num)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (fun d hd => by have hb := offset_bounds d hd; omega)
    (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))

/-- Window 5 of 8 of cover_chunk32: every even offset from 325000000 through 326249998
has a prime small complement in the banded list. -/
theorem cover_chunk32_w5 : ∀ x : ℕ, 325000000 ≤ x → x ≤ 326249998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact LeanLab.DtRS1998.Certificate294.offset_window
    (x0 := 325000000) (x1 := 326249998) (lo := 325000189) (W := 1649349)
    (Ds := offsets) (by norm_num)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (fun d hd => by have hb := offset_bounds d hd; omega)
    (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))

/-- Window 6 of 8 of cover_chunk32: every even offset from 326250000 through 327499998
has a prime small complement in the banded list. -/
theorem cover_chunk32_w6 : ∀ x : ℕ, 326250000 ≤ x → x ≤ 327499998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact LeanLab.DtRS1998.Certificate294.offset_window
    (x0 := 326250000) (x1 := 327499998) (lo := 326250189) (W := 1649349)
    (Ds := offsets) (by norm_num)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (fun d hd => by have hb := offset_bounds d hd; omega)
    (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))

/-- Window 7 of 8 of cover_chunk32: every even offset from 327500000 through 328749998
has a prime small complement in the banded list. -/
theorem cover_chunk32_w7 : ∀ x : ℕ, 327500000 ≤ x → x ≤ 328749998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact LeanLab.DtRS1998.Certificate294.offset_window
    (x0 := 327500000) (x1 := 328749998) (lo := 327500189) (W := 1649349)
    (Ds := offsets) (by norm_num)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (fun d hd => by have hb := offset_bounds d hd; omega)
    (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))

/-- Window 8 of 8 of cover_chunk32: every even offset from 328750000 through 329999998
has a prime small complement in the banded list. -/
theorem cover_chunk32_w8 : ∀ x : ℕ, 328750000 ≤ x → x ≤ 329999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact LeanLab.DtRS1998.Certificate294.offset_window
    (x0 := 328750000) (x1 := 329999998) (lo := 328750189) (W := 1649349)
    (Ds := offsets) (by norm_num)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (fun d hd => by have hb := offset_bounds d hd; omega)
    (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))

/-- Assembly of the eight windows, character for character the statement of
cover_chunk32: every even offset from 320000000 through 329999998 has a prime small
complement in the banded list. -/
theorem cover_chunk32_F7974 : ∀ x : ℕ, 320000000 ≤ x → x ≤ 329999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hlo hhi he
  have hcases : (320000000 ≤ x ∧ x ≤ 321249998) ∨
      (321250000 ≤ x ∧ x ≤ 322499998) ∨
      (322500000 ≤ x ∧ x ≤ 323749998) ∨
      (323750000 ≤ x ∧ x ≤ 324999998) ∨
      (325000000 ≤ x ∧ x ≤ 326249998) ∨
      (326250000 ≤ x ∧ x ≤ 327499998) ∨
      (327500000 ≤ x ∧ x ≤ 328749998) ∨
      (328750000 ≤ x ∧ x ≤ 329999998) := by
    omega
  rcases hcases with h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8
  · exact cover_chunk32_w1 x h1.1 h1.2 he
  · exact cover_chunk32_w2 x h2.1 h2.2 he
  · exact cover_chunk32_w3 x h3.1 h3.2 he
  · exact cover_chunk32_w4 x h4.1 h4.2 he
  · exact cover_chunk32_w5 x h5.1 h5.2 he
  · exact cover_chunk32_w6 x h6.1 h6.2 he
  · exact cover_chunk32_w7 x h7.1 h7.2 he
  · exact cover_chunk32_w8 x h8.1 h8.2 he

/-- Window 1 of 8 of cover_chunk33: every even offset from 330000000 through 331249998
has a prime small complement in the banded list. -/
theorem cover_chunk33_w1 : ∀ x : ℕ, 330000000 ≤ x → x ≤ 331249998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact LeanLab.DtRS1998.Certificate294.offset_window
    (x0 := 330000000) (x1 := 331249998) (lo := 330000189) (W := 1649349)
    (Ds := offsets) (by norm_num)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (fun d hd => by have hb := offset_bounds d hd; omega)
    (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))

/-- Window 2 of 8 of cover_chunk33: every even offset from 331250000 through 332499998
has a prime small complement in the banded list. -/
theorem cover_chunk33_w2 : ∀ x : ℕ, 331250000 ≤ x → x ≤ 332499998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact LeanLab.DtRS1998.Certificate294.offset_window
    (x0 := 331250000) (x1 := 332499998) (lo := 331250189) (W := 1649349)
    (Ds := offsets) (by norm_num)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (fun d hd => by have hb := offset_bounds d hd; omega)
    (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))

/-- Window 3 of 8 of cover_chunk33: every even offset from 332500000 through 333749998
has a prime small complement in the banded list. -/
theorem cover_chunk33_w3 : ∀ x : ℕ, 332500000 ≤ x → x ≤ 333749998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact LeanLab.DtRS1998.Certificate294.offset_window
    (x0 := 332500000) (x1 := 333749998) (lo := 332500189) (W := 1649349)
    (Ds := offsets) (by norm_num)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (fun d hd => by have hb := offset_bounds d hd; omega)
    (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))

/-- Window 4 of 8 of cover_chunk33: every even offset from 333750000 through 334999998
has a prime small complement in the banded list. -/
theorem cover_chunk33_w4 : ∀ x : ℕ, 333750000 ≤ x → x ≤ 334999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact LeanLab.DtRS1998.Certificate294.offset_window
    (x0 := 333750000) (x1 := 334999998) (lo := 333750189) (W := 1649349)
    (Ds := offsets) (by norm_num)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (fun d hd => by have hb := offset_bounds d hd; omega)
    (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))

/-- Window 5 of 8 of cover_chunk33: every even offset from 335000000 through 336249998
has a prime small complement in the banded list. -/
theorem cover_chunk33_w5 : ∀ x : ℕ, 335000000 ≤ x → x ≤ 336249998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact LeanLab.DtRS1998.Certificate294.offset_window
    (x0 := 335000000) (x1 := 336249998) (lo := 335000189) (W := 1649349)
    (Ds := offsets) (by norm_num)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (fun d hd => by have hb := offset_bounds d hd; omega)
    (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))

/-- Window 6 of 8 of cover_chunk33: every even offset from 336250000 through 337499998
has a prime small complement in the banded list. -/
theorem cover_chunk33_w6 : ∀ x : ℕ, 336250000 ≤ x → x ≤ 337499998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact LeanLab.DtRS1998.Certificate294.offset_window
    (x0 := 336250000) (x1 := 337499998) (lo := 336250189) (W := 1649349)
    (Ds := offsets) (by norm_num)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (fun d hd => by have hb := offset_bounds d hd; omega)
    (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))

/-- Window 7 of 8 of cover_chunk33: every even offset from 337500000 through 338749998
has a prime small complement in the banded list. -/
theorem cover_chunk33_w7 : ∀ x : ℕ, 337500000 ≤ x → x ≤ 338749998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact LeanLab.DtRS1998.Certificate294.offset_window
    (x0 := 337500000) (x1 := 338749998) (lo := 337500189) (W := 1649349)
    (Ds := offsets) (by norm_num)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (fun d hd => by have hb := offset_bounds d hd; omega)
    (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))

/-- Window 8 of 8 of cover_chunk33: every even offset from 338750000 through 339999998
has a prime small complement in the banded list. -/
theorem cover_chunk33_w8 : ∀ x : ℕ, 338750000 ≤ x → x ≤ 339999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact LeanLab.DtRS1998.Certificate294.offset_window
    (x0 := 338750000) (x1 := 339999998) (lo := 338750189) (W := 1649349)
    (Ds := offsets) (by norm_num)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (fun d hd => by have hb := offset_bounds d hd; omega)
    (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))

/-- Assembly of the eight windows, character for character the statement of
cover_chunk33: every even offset from 330000000 through 339999998 has a prime small
complement in the banded list. -/
theorem cover_chunk33_F7974 : ∀ x : ℕ, 330000000 ≤ x → x ≤ 339999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hlo hhi he
  have hcases : (330000000 ≤ x ∧ x ≤ 331249998) ∨
      (331250000 ≤ x ∧ x ≤ 332499998) ∨
      (332500000 ≤ x ∧ x ≤ 333749998) ∨
      (333750000 ≤ x ∧ x ≤ 334999998) ∨
      (335000000 ≤ x ∧ x ≤ 336249998) ∨
      (336250000 ≤ x ∧ x ≤ 337499998) ∨
      (337500000 ≤ x ∧ x ≤ 338749998) ∨
      (338750000 ≤ x ∧ x ≤ 339999998) := by
    omega
  rcases hcases with h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8
  · exact cover_chunk33_w1 x h1.1 h1.2 he
  · exact cover_chunk33_w2 x h2.1 h2.2 he
  · exact cover_chunk33_w3 x h3.1 h3.2 he
  · exact cover_chunk33_w4 x h4.1 h4.2 he
  · exact cover_chunk33_w5 x h5.1 h5.2 he
  · exact cover_chunk33_w6 x h6.1 h6.2 he
  · exact cover_chunk33_w7 x h7.1 h7.2 he
  · exact cover_chunk33_w8 x h8.1 h8.2 he

/-- Window 1 of 8 of cover_chunk34: every even offset from 340000000 through 341249998
has a prime small complement in the banded list. -/
theorem cover_chunk34_w1 : ∀ x : ℕ, 340000000 ≤ x → x ≤ 341249998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact LeanLab.DtRS1998.Certificate294.offset_window
    (x0 := 340000000) (x1 := 341249998) (lo := 340000189) (W := 1649349)
    (Ds := offsets) (by norm_num)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (fun d hd => by have hb := offset_bounds d hd; omega)
    (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))

/-- Window 2 of 8 of cover_chunk34: every even offset from 341250000 through 342499998
has a prime small complement in the banded list. -/
theorem cover_chunk34_w2 : ∀ x : ℕ, 341250000 ≤ x → x ≤ 342499998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact LeanLab.DtRS1998.Certificate294.offset_window
    (x0 := 341250000) (x1 := 342499998) (lo := 341250189) (W := 1649349)
    (Ds := offsets) (by norm_num)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (fun d hd => by have hb := offset_bounds d hd; omega)
    (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))

/-- Window 3 of 8 of cover_chunk34: every even offset from 342500000 through 343749998
has a prime small complement in the banded list. -/
theorem cover_chunk34_w3 : ∀ x : ℕ, 342500000 ≤ x → x ≤ 343749998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact LeanLab.DtRS1998.Certificate294.offset_window
    (x0 := 342500000) (x1 := 343749998) (lo := 342500189) (W := 1649349)
    (Ds := offsets) (by norm_num)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (fun d hd => by have hb := offset_bounds d hd; omega)
    (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))

/-- Window 4 of 8 of cover_chunk34: every even offset from 343750000 through 344999998
has a prime small complement in the banded list. -/
theorem cover_chunk34_w4 : ∀ x : ℕ, 343750000 ≤ x → x ≤ 344999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact LeanLab.DtRS1998.Certificate294.offset_window
    (x0 := 343750000) (x1 := 344999998) (lo := 343750189) (W := 1649349)
    (Ds := offsets) (by norm_num)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (fun d hd => by have hb := offset_bounds d hd; omega)
    (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))

/-- Window 5 of 8 of cover_chunk34: every even offset from 345000000 through 346249998
has a prime small complement in the banded list. -/
theorem cover_chunk34_w5 : ∀ x : ℕ, 345000000 ≤ x → x ≤ 346249998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact LeanLab.DtRS1998.Certificate294.offset_window
    (x0 := 345000000) (x1 := 346249998) (lo := 345000189) (W := 1649349)
    (Ds := offsets) (by norm_num)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (fun d hd => by have hb := offset_bounds d hd; omega)
    (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))

/-- Window 6 of 8 of cover_chunk34: every even offset from 346250000 through 347499998
has a prime small complement in the banded list. -/
theorem cover_chunk34_w6 : ∀ x : ℕ, 346250000 ≤ x → x ≤ 347499998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact LeanLab.DtRS1998.Certificate294.offset_window
    (x0 := 346250000) (x1 := 347499998) (lo := 346250189) (W := 1649349)
    (Ds := offsets) (by norm_num)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (fun d hd => by have hb := offset_bounds d hd; omega)
    (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))

/-- Window 7 of 8 of cover_chunk34: every even offset from 347500000 through 348749998
has a prime small complement in the banded list. -/
theorem cover_chunk34_w7 : ∀ x : ℕ, 347500000 ≤ x → x ≤ 348749998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact LeanLab.DtRS1998.Certificate294.offset_window
    (x0 := 347500000) (x1 := 348749998) (lo := 347500189) (W := 1649349)
    (Ds := offsets) (by norm_num)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (fun d hd => by have hb := offset_bounds d hd; omega)
    (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))

/-- Window 8 of 8 of cover_chunk34: every even offset from 348750000 through 349999998
has a prime small complement in the banded list. -/
theorem cover_chunk34_w8 : ∀ x : ℕ, 348750000 ≤ x → x ≤ 349999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact LeanLab.DtRS1998.Certificate294.offset_window
    (x0 := 348750000) (x1 := 349999998) (lo := 348750189) (W := 1649349)
    (Ds := offsets) (by norm_num)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (fun d hd => by have hb := offset_bounds d hd; omega)
    (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))

/-- Assembly of the eight windows, character for character the statement of
cover_chunk34: every even offset from 340000000 through 349999998 has a prime small
complement in the banded list. -/
theorem cover_chunk34_F7974 : ∀ x : ℕ, 340000000 ≤ x → x ≤ 349999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hlo hhi he
  have hcases : (340000000 ≤ x ∧ x ≤ 341249998) ∨
      (341250000 ≤ x ∧ x ≤ 342499998) ∨
      (342500000 ≤ x ∧ x ≤ 343749998) ∨
      (343750000 ≤ x ∧ x ≤ 344999998) ∨
      (345000000 ≤ x ∧ x ≤ 346249998) ∨
      (346250000 ≤ x ∧ x ≤ 347499998) ∨
      (347500000 ≤ x ∧ x ≤ 348749998) ∨
      (348750000 ≤ x ∧ x ≤ 349999998) := by
    omega
  rcases hcases with h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8
  · exact cover_chunk34_w1 x h1.1 h1.2 he
  · exact cover_chunk34_w2 x h2.1 h2.2 he
  · exact cover_chunk34_w3 x h3.1 h3.2 he
  · exact cover_chunk34_w4 x h4.1 h4.2 he
  · exact cover_chunk34_w5 x h5.1 h5.2 he
  · exact cover_chunk34_w6 x h6.1 h6.2 he
  · exact cover_chunk34_w7 x h7.1 h7.2 he
  · exact cover_chunk34_w8 x h8.1 h8.2 he

/-- Window 1 of 8 of cover_chunk35: every even offset from 350000000 through 351249998
has a prime small complement in the banded list. -/
theorem cover_chunk35_w1 : ∀ x : ℕ, 350000000 ≤ x → x ≤ 351249998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact LeanLab.DtRS1998.Certificate294.offset_window
    (x0 := 350000000) (x1 := 351249998) (lo := 350000189) (W := 1649349)
    (Ds := offsets) (by norm_num)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (fun d hd => by have hb := offset_bounds d hd; omega)
    (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))

/-- Window 2 of 8 of cover_chunk35: every even offset from 351250000 through 352499998
has a prime small complement in the banded list. -/
theorem cover_chunk35_w2 : ∀ x : ℕ, 351250000 ≤ x → x ≤ 352499998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact LeanLab.DtRS1998.Certificate294.offset_window
    (x0 := 351250000) (x1 := 352499998) (lo := 351250189) (W := 1649349)
    (Ds := offsets) (by norm_num)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (fun d hd => by have hb := offset_bounds d hd; omega)
    (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))

/-- Window 3 of 8 of cover_chunk35: every even offset from 352500000 through 353749998
has a prime small complement in the banded list. -/
theorem cover_chunk35_w3 : ∀ x : ℕ, 352500000 ≤ x → x ≤ 353749998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact LeanLab.DtRS1998.Certificate294.offset_window
    (x0 := 352500000) (x1 := 353749998) (lo := 352500189) (W := 1649349)
    (Ds := offsets) (by norm_num)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (fun d hd => by have hb := offset_bounds d hd; omega)
    (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))

/-- Window 4 of 8 of cover_chunk35: every even offset from 353750000 through 354999998
has a prime small complement in the banded list. -/
theorem cover_chunk35_w4 : ∀ x : ℕ, 353750000 ≤ x → x ≤ 354999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact LeanLab.DtRS1998.Certificate294.offset_window
    (x0 := 353750000) (x1 := 354999998) (lo := 353750189) (W := 1649349)
    (Ds := offsets) (by norm_num)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (fun d hd => by have hb := offset_bounds d hd; omega)
    (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))

/-- Window 5 of 8 of cover_chunk35: every even offset from 355000000 through 356249998
has a prime small complement in the banded list. -/
theorem cover_chunk35_w5 : ∀ x : ℕ, 355000000 ≤ x → x ≤ 356249998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact LeanLab.DtRS1998.Certificate294.offset_window
    (x0 := 355000000) (x1 := 356249998) (lo := 355000189) (W := 1649349)
    (Ds := offsets) (by norm_num)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (fun d hd => by have hb := offset_bounds d hd; omega)
    (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))

/-- Window 6 of 8 of cover_chunk35: every even offset from 356250000 through 357499998
has a prime small complement in the banded list. -/
theorem cover_chunk35_w6 : ∀ x : ℕ, 356250000 ≤ x → x ≤ 357499998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact LeanLab.DtRS1998.Certificate294.offset_window
    (x0 := 356250000) (x1 := 357499998) (lo := 356250189) (W := 1649349)
    (Ds := offsets) (by norm_num)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (fun d hd => by have hb := offset_bounds d hd; omega)
    (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))

/-- Window 7 of 8 of cover_chunk35: every even offset from 357500000 through 358749998
has a prime small complement in the banded list. -/
theorem cover_chunk35_w7 : ∀ x : ℕ, 357500000 ≤ x → x ≤ 358749998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact LeanLab.DtRS1998.Certificate294.offset_window
    (x0 := 357500000) (x1 := 358749998) (lo := 357500189) (W := 1649349)
    (Ds := offsets) (by norm_num)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (fun d hd => by have hb := offset_bounds d hd; omega)
    (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))

/-- Window 8 of 8 of cover_chunk35: every even offset from 358750000 through 359999998
has a prime small complement in the banded list. -/
theorem cover_chunk35_w8 : ∀ x : ℕ, 358750000 ≤ x → x ≤ 359999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact LeanLab.DtRS1998.Certificate294.offset_window
    (x0 := 358750000) (x1 := 359999998) (lo := 358750189) (W := 1649349)
    (Ds := offsets) (by norm_num)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (fun d hd => by have hb := offset_bounds d hd; omega)
    (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))

/-- Assembly of the eight windows, character for character the statement of
cover_chunk35: every even offset from 350000000 through 359999998 has a prime small
complement in the banded list. -/
theorem cover_chunk35_F7974 : ∀ x : ℕ, 350000000 ≤ x → x ≤ 359999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hlo hhi he
  have hcases : (350000000 ≤ x ∧ x ≤ 351249998) ∨
      (351250000 ≤ x ∧ x ≤ 352499998) ∨
      (352500000 ≤ x ∧ x ≤ 353749998) ∨
      (353750000 ≤ x ∧ x ≤ 354999998) ∨
      (355000000 ≤ x ∧ x ≤ 356249998) ∨
      (356250000 ≤ x ∧ x ≤ 357499998) ∨
      (357500000 ≤ x ∧ x ≤ 358749998) ∨
      (358750000 ≤ x ∧ x ≤ 359999998) := by
    omega
  rcases hcases with h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8
  · exact cover_chunk35_w1 x h1.1 h1.2 he
  · exact cover_chunk35_w2 x h2.1 h2.2 he
  · exact cover_chunk35_w3 x h3.1 h3.2 he
  · exact cover_chunk35_w4 x h4.1 h4.2 he
  · exact cover_chunk35_w5 x h5.1 h5.2 he
  · exact cover_chunk35_w6 x h6.1 h6.2 he
  · exact cover_chunk35_w7 x h7.1 h7.2 he
  · exact cover_chunk35_w8 x h8.1 h8.2 he

/-- Window 1 of 8 of cover_chunk36: every even offset from 360000000 through 361249998
has a prime small complement in the banded list. -/
theorem cover_chunk36_w1 : ∀ x : ℕ, 360000000 ≤ x → x ≤ 361249998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact LeanLab.DtRS1998.Certificate294.offset_window
    (x0 := 360000000) (x1 := 361249998) (lo := 360000189) (W := 1649349)
    (Ds := offsets) (by norm_num)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (fun d hd => by have hb := offset_bounds d hd; omega)
    (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))

/-- Window 2 of 8 of cover_chunk36: every even offset from 361250000 through 362499998
has a prime small complement in the banded list. -/
theorem cover_chunk36_w2 : ∀ x : ℕ, 361250000 ≤ x → x ≤ 362499998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact LeanLab.DtRS1998.Certificate294.offset_window
    (x0 := 361250000) (x1 := 362499998) (lo := 361250189) (W := 1649349)
    (Ds := offsets) (by norm_num)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (fun d hd => by have hb := offset_bounds d hd; omega)
    (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))

/-- Window 3 of 8 of cover_chunk36: every even offset from 362500000 through 363749998
has a prime small complement in the banded list. -/
theorem cover_chunk36_w3 : ∀ x : ℕ, 362500000 ≤ x → x ≤ 363749998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact LeanLab.DtRS1998.Certificate294.offset_window
    (x0 := 362500000) (x1 := 363749998) (lo := 362500189) (W := 1649349)
    (Ds := offsets) (by norm_num)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (fun d hd => by have hb := offset_bounds d hd; omega)
    (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))

/-- Window 4 of 8 of cover_chunk36: every even offset from 363750000 through 364999998
has a prime small complement in the banded list. -/
theorem cover_chunk36_w4 : ∀ x : ℕ, 363750000 ≤ x → x ≤ 364999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact LeanLab.DtRS1998.Certificate294.offset_window
    (x0 := 363750000) (x1 := 364999998) (lo := 363750189) (W := 1649349)
    (Ds := offsets) (by norm_num)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (fun d hd => by have hb := offset_bounds d hd; omega)
    (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))

/-- Window 5 of 8 of cover_chunk36: every even offset from 365000000 through 366249998
has a prime small complement in the banded list. -/
theorem cover_chunk36_w5 : ∀ x : ℕ, 365000000 ≤ x → x ≤ 366249998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact LeanLab.DtRS1998.Certificate294.offset_window
    (x0 := 365000000) (x1 := 366249998) (lo := 365000189) (W := 1649349)
    (Ds := offsets) (by norm_num)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (fun d hd => by have hb := offset_bounds d hd; omega)
    (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))

/-- Window 6 of 8 of cover_chunk36: every even offset from 366250000 through 367499998
has a prime small complement in the banded list. -/
theorem cover_chunk36_w6 : ∀ x : ℕ, 366250000 ≤ x → x ≤ 367499998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact LeanLab.DtRS1998.Certificate294.offset_window
    (x0 := 366250000) (x1 := 367499998) (lo := 366250189) (W := 1649349)
    (Ds := offsets) (by norm_num)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (fun d hd => by have hb := offset_bounds d hd; omega)
    (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))

/-- Window 7 of 8 of cover_chunk36: every even offset from 367500000 through 368749998
has a prime small complement in the banded list. -/
theorem cover_chunk36_w7 : ∀ x : ℕ, 367500000 ≤ x → x ≤ 368749998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact LeanLab.DtRS1998.Certificate294.offset_window
    (x0 := 367500000) (x1 := 368749998) (lo := 367500189) (W := 1649349)
    (Ds := offsets) (by norm_num)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (fun d hd => by have hb := offset_bounds d hd; omega)
    (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))

/-- Window 8 of 8 of cover_chunk36: every even offset from 368750000 through 369999998
has a prime small complement in the banded list. -/
theorem cover_chunk36_w8 : ∀ x : ℕ, 368750000 ≤ x → x ≤ 369999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact LeanLab.DtRS1998.Certificate294.offset_window
    (x0 := 368750000) (x1 := 369999998) (lo := 368750189) (W := 1649349)
    (Ds := offsets) (by norm_num)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (fun d hd => by have hb := offset_bounds d hd; omega)
    (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))

/-- Assembly of the eight windows, character for character the statement of
cover_chunk36: every even offset from 360000000 through 369999998 has a prime small
complement in the banded list. -/
theorem cover_chunk36_F7974 : ∀ x : ℕ, 360000000 ≤ x → x ≤ 369999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hlo hhi he
  have hcases : (360000000 ≤ x ∧ x ≤ 361249998) ∨
      (361250000 ≤ x ∧ x ≤ 362499998) ∨
      (362500000 ≤ x ∧ x ≤ 363749998) ∨
      (363750000 ≤ x ∧ x ≤ 364999998) ∨
      (365000000 ≤ x ∧ x ≤ 366249998) ∨
      (366250000 ≤ x ∧ x ≤ 367499998) ∨
      (367500000 ≤ x ∧ x ≤ 368749998) ∨
      (368750000 ≤ x ∧ x ≤ 369999998) := by
    omega
  rcases hcases with h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8
  · exact cover_chunk36_w1 x h1.1 h1.2 he
  · exact cover_chunk36_w2 x h2.1 h2.2 he
  · exact cover_chunk36_w3 x h3.1 h3.2 he
  · exact cover_chunk36_w4 x h4.1 h4.2 he
  · exact cover_chunk36_w5 x h5.1 h5.2 he
  · exact cover_chunk36_w6 x h6.1 h6.2 he
  · exact cover_chunk36_w7 x h7.1 h7.2 he
  · exact cover_chunk36_w8 x h8.1 h8.2 he

/-- Window 1 of 8 of cover_chunk37: every even offset from 370000000 through 371249998
has a prime small complement in the banded list. -/
theorem cover_chunk37_w1 : ∀ x : ℕ, 370000000 ≤ x → x ≤ 371249998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact LeanLab.DtRS1998.Certificate294.offset_window
    (x0 := 370000000) (x1 := 371249998) (lo := 370000189) (W := 1649349)
    (Ds := offsets) (by norm_num)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (fun d hd => by have hb := offset_bounds d hd; omega)
    (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))

/-- Window 2 of 8 of cover_chunk37: every even offset from 371250000 through 372499998
has a prime small complement in the banded list. -/
theorem cover_chunk37_w2 : ∀ x : ℕ, 371250000 ≤ x → x ≤ 372499998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact LeanLab.DtRS1998.Certificate294.offset_window
    (x0 := 371250000) (x1 := 372499998) (lo := 371250189) (W := 1649349)
    (Ds := offsets) (by norm_num)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (fun d hd => by have hb := offset_bounds d hd; omega)
    (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))

/-- Window 3 of 8 of cover_chunk37: every even offset from 372500000 through 373749998
has a prime small complement in the banded list. -/
theorem cover_chunk37_w3 : ∀ x : ℕ, 372500000 ≤ x → x ≤ 373749998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact LeanLab.DtRS1998.Certificate294.offset_window
    (x0 := 372500000) (x1 := 373749998) (lo := 372500189) (W := 1649349)
    (Ds := offsets) (by norm_num)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (fun d hd => by have hb := offset_bounds d hd; omega)
    (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))

/-- Window 4 of 8 of cover_chunk37: every even offset from 373750000 through 374999998
has a prime small complement in the banded list. -/
theorem cover_chunk37_w4 : ∀ x : ℕ, 373750000 ≤ x → x ≤ 374999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact LeanLab.DtRS1998.Certificate294.offset_window
    (x0 := 373750000) (x1 := 374999998) (lo := 373750189) (W := 1649349)
    (Ds := offsets) (by norm_num)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (fun d hd => by have hb := offset_bounds d hd; omega)
    (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))

/-- Window 5 of 8 of cover_chunk37: every even offset from 375000000 through 376249998
has a prime small complement in the banded list. -/
theorem cover_chunk37_w5 : ∀ x : ℕ, 375000000 ≤ x → x ≤ 376249998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact LeanLab.DtRS1998.Certificate294.offset_window
    (x0 := 375000000) (x1 := 376249998) (lo := 375000189) (W := 1649349)
    (Ds := offsets) (by norm_num)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (fun d hd => by have hb := offset_bounds d hd; omega)
    (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))

/-- Window 6 of 8 of cover_chunk37: every even offset from 376250000 through 377499998
has a prime small complement in the banded list. -/
theorem cover_chunk37_w6 : ∀ x : ℕ, 376250000 ≤ x → x ≤ 377499998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact LeanLab.DtRS1998.Certificate294.offset_window
    (x0 := 376250000) (x1 := 377499998) (lo := 376250189) (W := 1649349)
    (Ds := offsets) (by norm_num)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (fun d hd => by have hb := offset_bounds d hd; omega)
    (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))

/-- Window 7 of 8 of cover_chunk37: every even offset from 377500000 through 378749998
has a prime small complement in the banded list. -/
theorem cover_chunk37_w7 : ∀ x : ℕ, 377500000 ≤ x → x ≤ 378749998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact LeanLab.DtRS1998.Certificate294.offset_window
    (x0 := 377500000) (x1 := 378749998) (lo := 377500189) (W := 1649349)
    (Ds := offsets) (by norm_num)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (fun d hd => by have hb := offset_bounds d hd; omega)
    (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))

/-- Window 8 of 8 of cover_chunk37: every even offset from 378750000 through 379999998
has a prime small complement in the banded list. -/
theorem cover_chunk37_w8 : ∀ x : ℕ, 378750000 ≤ x → x ≤ 379999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact LeanLab.DtRS1998.Certificate294.offset_window
    (x0 := 378750000) (x1 := 379999998) (lo := 378750189) (W := 1649349)
    (Ds := offsets) (by norm_num)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (fun d hd => by have hb := offset_bounds d hd; omega)
    (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))

/-- Assembly of the eight windows, character for character the statement of
cover_chunk37: every even offset from 370000000 through 379999998 has a prime small
complement in the banded list. -/
theorem cover_chunk37_F7974 : ∀ x : ℕ, 370000000 ≤ x → x ≤ 379999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hlo hhi he
  have hcases : (370000000 ≤ x ∧ x ≤ 371249998) ∨
      (371250000 ≤ x ∧ x ≤ 372499998) ∨
      (372500000 ≤ x ∧ x ≤ 373749998) ∨
      (373750000 ≤ x ∧ x ≤ 374999998) ∨
      (375000000 ≤ x ∧ x ≤ 376249998) ∨
      (376250000 ≤ x ∧ x ≤ 377499998) ∨
      (377500000 ≤ x ∧ x ≤ 378749998) ∨
      (378750000 ≤ x ∧ x ≤ 379999998) := by
    omega
  rcases hcases with h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8
  · exact cover_chunk37_w1 x h1.1 h1.2 he
  · exact cover_chunk37_w2 x h2.1 h2.2 he
  · exact cover_chunk37_w3 x h3.1 h3.2 he
  · exact cover_chunk37_w4 x h4.1 h4.2 he
  · exact cover_chunk37_w5 x h5.1 h5.2 he
  · exact cover_chunk37_w6 x h6.1 h6.2 he
  · exact cover_chunk37_w7 x h7.1 h7.2 he
  · exact cover_chunk37_w8 x h8.1 h8.2 he

/-- Window 1 of 8 of cover_chunk38: every even offset from 380000000 through 381249998
has a prime small complement in the banded list. -/
theorem cover_chunk38_w1 : ∀ x : ℕ, 380000000 ≤ x → x ≤ 381249998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact LeanLab.DtRS1998.Certificate294.offset_window
    (x0 := 380000000) (x1 := 381249998) (lo := 380000189) (W := 1649349)
    (Ds := offsets) (by norm_num)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (fun d hd => by have hb := offset_bounds d hd; omega)
    (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))

/-- Window 2 of 8 of cover_chunk38: every even offset from 381250000 through 382499998
has a prime small complement in the banded list. -/
theorem cover_chunk38_w2 : ∀ x : ℕ, 381250000 ≤ x → x ≤ 382499998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact LeanLab.DtRS1998.Certificate294.offset_window
    (x0 := 381250000) (x1 := 382499998) (lo := 381250189) (W := 1649349)
    (Ds := offsets) (by norm_num)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (fun d hd => by have hb := offset_bounds d hd; omega)
    (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))

/-- Window 3 of 8 of cover_chunk38: every even offset from 382500000 through 383749998
has a prime small complement in the banded list. -/
theorem cover_chunk38_w3 : ∀ x : ℕ, 382500000 ≤ x → x ≤ 383749998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact LeanLab.DtRS1998.Certificate294.offset_window
    (x0 := 382500000) (x1 := 383749998) (lo := 382500189) (W := 1649349)
    (Ds := offsets) (by norm_num)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (fun d hd => by have hb := offset_bounds d hd; omega)
    (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))

/-- Window 4 of 8 of cover_chunk38: every even offset from 383750000 through 384999998
has a prime small complement in the banded list. -/
theorem cover_chunk38_w4 : ∀ x : ℕ, 383750000 ≤ x → x ≤ 384999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact LeanLab.DtRS1998.Certificate294.offset_window
    (x0 := 383750000) (x1 := 384999998) (lo := 383750189) (W := 1649349)
    (Ds := offsets) (by norm_num)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (fun d hd => by have hb := offset_bounds d hd; omega)
    (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))

/-- Window 5 of 8 of cover_chunk38: every even offset from 385000000 through 386249998
has a prime small complement in the banded list. -/
theorem cover_chunk38_w5 : ∀ x : ℕ, 385000000 ≤ x → x ≤ 386249998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact LeanLab.DtRS1998.Certificate294.offset_window
    (x0 := 385000000) (x1 := 386249998) (lo := 385000189) (W := 1649349)
    (Ds := offsets) (by norm_num)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (fun d hd => by have hb := offset_bounds d hd; omega)
    (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))

/-- Window 6 of 8 of cover_chunk38: every even offset from 386250000 through 387499998
has a prime small complement in the banded list. -/
theorem cover_chunk38_w6 : ∀ x : ℕ, 386250000 ≤ x → x ≤ 387499998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact LeanLab.DtRS1998.Certificate294.offset_window
    (x0 := 386250000) (x1 := 387499998) (lo := 386250189) (W := 1649349)
    (Ds := offsets) (by norm_num)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (fun d hd => by have hb := offset_bounds d hd; omega)
    (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))

/-- Window 7 of 8 of cover_chunk38: every even offset from 387500000 through 388749998
has a prime small complement in the banded list. -/
theorem cover_chunk38_w7 : ∀ x : ℕ, 387500000 ≤ x → x ≤ 388749998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact LeanLab.DtRS1998.Certificate294.offset_window
    (x0 := 387500000) (x1 := 388749998) (lo := 387500189) (W := 1649349)
    (Ds := offsets) (by norm_num)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (fun d hd => by have hb := offset_bounds d hd; omega)
    (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))

/-- Window 8 of 8 of cover_chunk38: every even offset from 388750000 through 389999998
has a prime small complement in the banded list. -/
theorem cover_chunk38_w8 : ∀ x : ℕ, 388750000 ≤ x → x ≤ 389999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact LeanLab.DtRS1998.Certificate294.offset_window
    (x0 := 388750000) (x1 := 389999998) (lo := 388750189) (W := 1649349)
    (Ds := offsets) (by norm_num)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (fun d hd => by have hb := offset_bounds d hd; omega)
    (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))

/-- Assembly of the eight windows, character for character the statement of
cover_chunk38: every even offset from 380000000 through 389999998 has a prime small
complement in the banded list. -/
theorem cover_chunk38_F7974 : ∀ x : ℕ, 380000000 ≤ x → x ≤ 389999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hlo hhi he
  have hcases : (380000000 ≤ x ∧ x ≤ 381249998) ∨
      (381250000 ≤ x ∧ x ≤ 382499998) ∨
      (382500000 ≤ x ∧ x ≤ 383749998) ∨
      (383750000 ≤ x ∧ x ≤ 384999998) ∨
      (385000000 ≤ x ∧ x ≤ 386249998) ∨
      (386250000 ≤ x ∧ x ≤ 387499998) ∨
      (387500000 ≤ x ∧ x ≤ 388749998) ∨
      (388750000 ≤ x ∧ x ≤ 389999998) := by
    omega
  rcases hcases with h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8
  · exact cover_chunk38_w1 x h1.1 h1.2 he
  · exact cover_chunk38_w2 x h2.1 h2.2 he
  · exact cover_chunk38_w3 x h3.1 h3.2 he
  · exact cover_chunk38_w4 x h4.1 h4.2 he
  · exact cover_chunk38_w5 x h5.1 h5.2 he
  · exact cover_chunk38_w6 x h6.1 h6.2 he
  · exact cover_chunk38_w7 x h7.1 h7.2 he
  · exact cover_chunk38_w8 x h8.1 h8.2 he

/-- Window 1 of 8 of cover_chunk39: every even offset from 390000000 through 391249998
has a prime small complement in the banded list. -/
theorem cover_chunk39_w1 : ∀ x : ℕ, 390000000 ≤ x → x ≤ 391249998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact LeanLab.DtRS1998.Certificate294.offset_window
    (x0 := 390000000) (x1 := 391249998) (lo := 390000189) (W := 1649349)
    (Ds := offsets) (by norm_num)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (fun d hd => by have hb := offset_bounds d hd; omega)
    (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))

/-- Window 2 of 8 of cover_chunk39: every even offset from 391250000 through 392499998
has a prime small complement in the banded list. -/
theorem cover_chunk39_w2 : ∀ x : ℕ, 391250000 ≤ x → x ≤ 392499998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact LeanLab.DtRS1998.Certificate294.offset_window
    (x0 := 391250000) (x1 := 392499998) (lo := 391250189) (W := 1649349)
    (Ds := offsets) (by norm_num)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (fun d hd => by have hb := offset_bounds d hd; omega)
    (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))

/-- Window 3 of 8 of cover_chunk39: every even offset from 392500000 through 393749998
has a prime small complement in the banded list. -/
theorem cover_chunk39_w3 : ∀ x : ℕ, 392500000 ≤ x → x ≤ 393749998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact LeanLab.DtRS1998.Certificate294.offset_window
    (x0 := 392500000) (x1 := 393749998) (lo := 392500189) (W := 1649349)
    (Ds := offsets) (by norm_num)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (fun d hd => by have hb := offset_bounds d hd; omega)
    (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))

/-- Window 4 of 8 of cover_chunk39: every even offset from 393750000 through 394999998
has a prime small complement in the banded list. -/
theorem cover_chunk39_w4 : ∀ x : ℕ, 393750000 ≤ x → x ≤ 394999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact LeanLab.DtRS1998.Certificate294.offset_window
    (x0 := 393750000) (x1 := 394999998) (lo := 393750189) (W := 1649349)
    (Ds := offsets) (by norm_num)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (fun d hd => by have hb := offset_bounds d hd; omega)
    (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))

/-- Window 5 of 8 of cover_chunk39: every even offset from 395000000 through 396249998
has a prime small complement in the banded list. -/
theorem cover_chunk39_w5 : ∀ x : ℕ, 395000000 ≤ x → x ≤ 396249998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact LeanLab.DtRS1998.Certificate294.offset_window
    (x0 := 395000000) (x1 := 396249998) (lo := 395000189) (W := 1649349)
    (Ds := offsets) (by norm_num)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (fun d hd => by have hb := offset_bounds d hd; omega)
    (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))

/-- Window 6 of 8 of cover_chunk39: every even offset from 396250000 through 397499998
has a prime small complement in the banded list. -/
theorem cover_chunk39_w6 : ∀ x : ℕ, 396250000 ≤ x → x ≤ 397499998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact LeanLab.DtRS1998.Certificate294.offset_window
    (x0 := 396250000) (x1 := 397499998) (lo := 396250189) (W := 1649349)
    (Ds := offsets) (by norm_num)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (fun d hd => by have hb := offset_bounds d hd; omega)
    (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))

/-- Window 7 of 8 of cover_chunk39: every even offset from 397500000 through 398749998
has a prime small complement in the banded list. -/
theorem cover_chunk39_w7 : ∀ x : ℕ, 397500000 ≤ x → x ≤ 398749998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact LeanLab.DtRS1998.Certificate294.offset_window
    (x0 := 397500000) (x1 := 398749998) (lo := 397500189) (W := 1649349)
    (Ds := offsets) (by norm_num)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (fun d hd => by have hb := offset_bounds d hd; omega)
    (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))

/-- Window 8 of 8 of cover_chunk39: every even offset from 398750000 through 399999998
has a prime small complement in the banded list. -/
theorem cover_chunk39_w8 : ∀ x : ℕ, 398750000 ≤ x → x ≤ 399999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact LeanLab.DtRS1998.Certificate294.offset_window
    (x0 := 398750000) (x1 := 399999998) (lo := 398750189) (W := 1649349)
    (Ds := offsets) (by norm_num)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (fun d hd => by have hb := offset_bounds d hd; omega)
    (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))

/-- Assembly of the eight windows, character for character the statement of
cover_chunk39: every even offset from 390000000 through 399999998 has a prime small
complement in the banded list. -/
theorem cover_chunk39_F7974 : ∀ x : ℕ, 390000000 ≤ x → x ≤ 399999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hlo hhi he
  have hcases : (390000000 ≤ x ∧ x ≤ 391249998) ∨
      (391250000 ≤ x ∧ x ≤ 392499998) ∨
      (392500000 ≤ x ∧ x ≤ 393749998) ∨
      (393750000 ≤ x ∧ x ≤ 394999998) ∨
      (395000000 ≤ x ∧ x ≤ 396249998) ∨
      (396250000 ≤ x ∧ x ≤ 397499998) ∨
      (397500000 ≤ x ∧ x ≤ 398749998) ∨
      (398750000 ≤ x ∧ x ≤ 399999998) := by
    omega
  rcases hcases with h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8
  · exact cover_chunk39_w1 x h1.1 h1.2 he
  · exact cover_chunk39_w2 x h2.1 h2.2 he
  · exact cover_chunk39_w3 x h3.1 h3.2 he
  · exact cover_chunk39_w4 x h4.1 h4.2 he
  · exact cover_chunk39_w5 x h5.1 h5.2 he
  · exact cover_chunk39_w6 x h6.1 h6.2 he
  · exact cover_chunk39_w7 x h7.1 h7.2 he
  · exact cover_chunk39_w8 x h8.1 h8.2 he

/-- Window 1 of 8 of cover_chunk40: every even offset from 400000000 through 401249998
has a prime small complement in the banded list. -/
theorem cover_chunk40_w1 : ∀ x : ℕ, 400000000 ≤ x → x ≤ 401249998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact LeanLab.DtRS1998.Certificate294.offset_window
    (x0 := 400000000) (x1 := 401249998) (lo := 400000189) (W := 1649349)
    (Ds := offsets) (by norm_num)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (fun d hd => by have hb := offset_bounds d hd; omega)
    (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))

/-- Window 2 of 8 of cover_chunk40: every even offset from 401250000 through 402499998
has a prime small complement in the banded list. -/
theorem cover_chunk40_w2 : ∀ x : ℕ, 401250000 ≤ x → x ≤ 402499998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact LeanLab.DtRS1998.Certificate294.offset_window
    (x0 := 401250000) (x1 := 402499998) (lo := 401250189) (W := 1649349)
    (Ds := offsets) (by norm_num)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (fun d hd => by have hb := offset_bounds d hd; omega)
    (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))

/-- Window 3 of 8 of cover_chunk40: every even offset from 402500000 through 403749998
has a prime small complement in the banded list. -/
theorem cover_chunk40_w3 : ∀ x : ℕ, 402500000 ≤ x → x ≤ 403749998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact LeanLab.DtRS1998.Certificate294.offset_window
    (x0 := 402500000) (x1 := 403749998) (lo := 402500189) (W := 1649349)
    (Ds := offsets) (by norm_num)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (fun d hd => by have hb := offset_bounds d hd; omega)
    (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))

/-- Window 4 of 8 of cover_chunk40: every even offset from 403750000 through 404999998
has a prime small complement in the banded list. -/
theorem cover_chunk40_w4 : ∀ x : ℕ, 403750000 ≤ x → x ≤ 404999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact LeanLab.DtRS1998.Certificate294.offset_window
    (x0 := 403750000) (x1 := 404999998) (lo := 403750189) (W := 1649349)
    (Ds := offsets) (by norm_num)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (fun d hd => by have hb := offset_bounds d hd; omega)
    (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))

/-- Window 5 of 8 of cover_chunk40: every even offset from 405000000 through 406249998
has a prime small complement in the banded list. -/
theorem cover_chunk40_w5 : ∀ x : ℕ, 405000000 ≤ x → x ≤ 406249998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact LeanLab.DtRS1998.Certificate294.offset_window
    (x0 := 405000000) (x1 := 406249998) (lo := 405000189) (W := 1649349)
    (Ds := offsets) (by norm_num)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (fun d hd => by have hb := offset_bounds d hd; omega)
    (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))

/-- Window 6 of 8 of cover_chunk40: every even offset from 406250000 through 407499998
has a prime small complement in the banded list. -/
theorem cover_chunk40_w6 : ∀ x : ℕ, 406250000 ≤ x → x ≤ 407499998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact LeanLab.DtRS1998.Certificate294.offset_window
    (x0 := 406250000) (x1 := 407499998) (lo := 406250189) (W := 1649349)
    (Ds := offsets) (by norm_num)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (fun d hd => by have hb := offset_bounds d hd; omega)
    (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))

/-- Window 7 of 8 of cover_chunk40: every even offset from 407500000 through 408749998
has a prime small complement in the banded list. -/
theorem cover_chunk40_w7 : ∀ x : ℕ, 407500000 ≤ x → x ≤ 408749998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact LeanLab.DtRS1998.Certificate294.offset_window
    (x0 := 407500000) (x1 := 408749998) (lo := 407500189) (W := 1649349)
    (Ds := offsets) (by norm_num)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (fun d hd => by have hb := offset_bounds d hd; omega)
    (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))

/-- Window 8 of 8 of cover_chunk40: every even offset from 408750000 through 409999998
has a prime small complement in the banded list. -/
theorem cover_chunk40_w8 : ∀ x : ℕ, 408750000 ≤ x → x ≤ 409999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact LeanLab.DtRS1998.Certificate294.offset_window
    (x0 := 408750000) (x1 := 409999998) (lo := 408750189) (W := 1649349)
    (Ds := offsets) (by norm_num)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (fun d hd => by have hb := offset_bounds d hd; omega)
    (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))

/-- Assembly of the eight windows, character for character the statement of
cover_chunk40: every even offset from 400000000 through 409999998 has a prime small
complement in the banded list. -/
theorem cover_chunk40_F7974 : ∀ x : ℕ, 400000000 ≤ x → x ≤ 409999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hlo hhi he
  have hcases : (400000000 ≤ x ∧ x ≤ 401249998) ∨
      (401250000 ≤ x ∧ x ≤ 402499998) ∨
      (402500000 ≤ x ∧ x ≤ 403749998) ∨
      (403750000 ≤ x ∧ x ≤ 404999998) ∨
      (405000000 ≤ x ∧ x ≤ 406249998) ∨
      (406250000 ≤ x ∧ x ≤ 407499998) ∨
      (407500000 ≤ x ∧ x ≤ 408749998) ∨
      (408750000 ≤ x ∧ x ≤ 409999998) := by
    omega
  rcases hcases with h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8
  · exact cover_chunk40_w1 x h1.1 h1.2 he
  · exact cover_chunk40_w2 x h2.1 h2.2 he
  · exact cover_chunk40_w3 x h3.1 h3.2 he
  · exact cover_chunk40_w4 x h4.1 h4.2 he
  · exact cover_chunk40_w5 x h5.1 h5.2 he
  · exact cover_chunk40_w6 x h6.1 h6.2 he
  · exact cover_chunk40_w7 x h7.1 h7.2 he
  · exact cover_chunk40_w8 x h8.1 h8.2 he

/-- Window 1 of 8 of cover_chunk41: every even offset from 410000000 through 411249998
has a prime small complement in the banded list. -/
theorem cover_chunk41_w1 : ∀ x : ℕ, 410000000 ≤ x → x ≤ 411249998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact LeanLab.DtRS1998.Certificate294.offset_window
    (x0 := 410000000) (x1 := 411249998) (lo := 410000189) (W := 1649349)
    (Ds := offsets) (by norm_num)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (fun d hd => by have hb := offset_bounds d hd; omega)
    (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))

/-- Window 2 of 8 of cover_chunk41: every even offset from 411250000 through 412499998
has a prime small complement in the banded list. -/
theorem cover_chunk41_w2 : ∀ x : ℕ, 411250000 ≤ x → x ≤ 412499998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact LeanLab.DtRS1998.Certificate294.offset_window
    (x0 := 411250000) (x1 := 412499998) (lo := 411250189) (W := 1649349)
    (Ds := offsets) (by norm_num)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (fun d hd => by have hb := offset_bounds d hd; omega)
    (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))

/-- Window 3 of 8 of cover_chunk41: every even offset from 412500000 through 413749998
has a prime small complement in the banded list. -/
theorem cover_chunk41_w3 : ∀ x : ℕ, 412500000 ≤ x → x ≤ 413749998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact LeanLab.DtRS1998.Certificate294.offset_window
    (x0 := 412500000) (x1 := 413749998) (lo := 412500189) (W := 1649349)
    (Ds := offsets) (by norm_num)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (fun d hd => by have hb := offset_bounds d hd; omega)
    (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))

/-- Window 4 of 8 of cover_chunk41: every even offset from 413750000 through 414999998
has a prime small complement in the banded list. -/
theorem cover_chunk41_w4 : ∀ x : ℕ, 413750000 ≤ x → x ≤ 414999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact LeanLab.DtRS1998.Certificate294.offset_window
    (x0 := 413750000) (x1 := 414999998) (lo := 413750189) (W := 1649349)
    (Ds := offsets) (by norm_num)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (fun d hd => by have hb := offset_bounds d hd; omega)
    (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))

/-- Window 5 of 8 of cover_chunk41: every even offset from 415000000 through 416249998
has a prime small complement in the banded list. -/
theorem cover_chunk41_w5 : ∀ x : ℕ, 415000000 ≤ x → x ≤ 416249998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact LeanLab.DtRS1998.Certificate294.offset_window
    (x0 := 415000000) (x1 := 416249998) (lo := 415000189) (W := 1649349)
    (Ds := offsets) (by norm_num)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (fun d hd => by have hb := offset_bounds d hd; omega)
    (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))

/-- Window 6 of 8 of cover_chunk41: every even offset from 416250000 through 417499998
has a prime small complement in the banded list. -/
theorem cover_chunk41_w6 : ∀ x : ℕ, 416250000 ≤ x → x ≤ 417499998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact LeanLab.DtRS1998.Certificate294.offset_window
    (x0 := 416250000) (x1 := 417499998) (lo := 416250189) (W := 1649349)
    (Ds := offsets) (by norm_num)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (fun d hd => by have hb := offset_bounds d hd; omega)
    (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))

/-- Window 7 of 8 of cover_chunk41: every even offset from 417500000 through 418749998
has a prime small complement in the banded list. -/
theorem cover_chunk41_w7 : ∀ x : ℕ, 417500000 ≤ x → x ≤ 418749998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact LeanLab.DtRS1998.Certificate294.offset_window
    (x0 := 417500000) (x1 := 418749998) (lo := 417500189) (W := 1649349)
    (Ds := offsets) (by norm_num)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (fun d hd => by have hb := offset_bounds d hd; omega)
    (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))

/-- Window 8 of 8 of cover_chunk41: every even offset from 418750000 through 419999998
has a prime small complement in the banded list. -/
theorem cover_chunk41_w8 : ∀ x : ℕ, 418750000 ≤ x → x ≤ 419999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact LeanLab.DtRS1998.Certificate294.offset_window
    (x0 := 418750000) (x1 := 419999998) (lo := 418750189) (W := 1649349)
    (Ds := offsets) (by norm_num)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (fun d hd => by have hb := offset_bounds d hd; omega)
    (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))

/-- Assembly of the eight windows, character for character the statement of
cover_chunk41: every even offset from 410000000 through 419999998 has a prime small
complement in the banded list. -/
theorem cover_chunk41_F7974 : ∀ x : ℕ, 410000000 ≤ x → x ≤ 419999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hlo hhi he
  have hcases : (410000000 ≤ x ∧ x ≤ 411249998) ∨
      (411250000 ≤ x ∧ x ≤ 412499998) ∨
      (412500000 ≤ x ∧ x ≤ 413749998) ∨
      (413750000 ≤ x ∧ x ≤ 414999998) ∨
      (415000000 ≤ x ∧ x ≤ 416249998) ∨
      (416250000 ≤ x ∧ x ≤ 417499998) ∨
      (417500000 ≤ x ∧ x ≤ 418749998) ∨
      (418750000 ≤ x ∧ x ≤ 419999998) := by
    omega
  rcases hcases with h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8
  · exact cover_chunk41_w1 x h1.1 h1.2 he
  · exact cover_chunk41_w2 x h2.1 h2.2 he
  · exact cover_chunk41_w3 x h3.1 h3.2 he
  · exact cover_chunk41_w4 x h4.1 h4.2 he
  · exact cover_chunk41_w5 x h5.1 h5.2 he
  · exact cover_chunk41_w6 x h6.1 h6.2 he
  · exact cover_chunk41_w7 x h7.1 h7.2 he
  · exact cover_chunk41_w8 x h8.1 h8.2 he

end LeanLab.DtRS1998.ChunksA7974
