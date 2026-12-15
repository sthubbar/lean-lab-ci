/-
The chunk covers cover_chunk62, cover_chunk63, cover_chunk64, cover_chunk65, cover_chunk66, cover_chunk67, cover_chunk68, cover_chunk69, cover_chunk70, cover_chunk71, cover_chunk72, cover_chunk73, cover_chunk74, cover_chunk75, cover_chunk76, cover_chunk77, cover_chunk78, cover_chunk79, cover_chunk80, cover_chunk81 of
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

namespace LeanLab.DtRS1998.ChunksC7974

open LeanLab.DtRS1998.Table2Band200

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false

/-- Window 1 of 8 of cover_chunk62: every even offset from 620000000 through 621249998
has a prime small complement in the banded list. -/
theorem cover_chunk62_w1 : ∀ x : ℕ, 620000000 ≤ x → x ≤ 621249998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact LeanLab.DtRS1998.Certificate294.offset_window
    (x0 := 620000000) (x1 := 621249998) (lo := 620000189) (W := 1649349)
    (Ds := offsets) (by norm_num)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (fun d hd => by have hb := offset_bounds d hd; omega)
    (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))

/-- Window 2 of 8 of cover_chunk62: every even offset from 621250000 through 622499998
has a prime small complement in the banded list. -/
theorem cover_chunk62_w2 : ∀ x : ℕ, 621250000 ≤ x → x ≤ 622499998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact LeanLab.DtRS1998.Certificate294.offset_window
    (x0 := 621250000) (x1 := 622499998) (lo := 621250189) (W := 1649349)
    (Ds := offsets) (by norm_num)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (fun d hd => by have hb := offset_bounds d hd; omega)
    (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))

/-- Window 3 of 8 of cover_chunk62: every even offset from 622500000 through 623749998
has a prime small complement in the banded list. -/
theorem cover_chunk62_w3 : ∀ x : ℕ, 622500000 ≤ x → x ≤ 623749998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact LeanLab.DtRS1998.Certificate294.offset_window
    (x0 := 622500000) (x1 := 623749998) (lo := 622500189) (W := 1649349)
    (Ds := offsets) (by norm_num)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (fun d hd => by have hb := offset_bounds d hd; omega)
    (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))

/-- Window 4 of 8 of cover_chunk62: every even offset from 623750000 through 624999998
has a prime small complement in the banded list. -/
theorem cover_chunk62_w4 : ∀ x : ℕ, 623750000 ≤ x → x ≤ 624999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact LeanLab.DtRS1998.Certificate294.offset_window
    (x0 := 623750000) (x1 := 624999998) (lo := 623750189) (W := 1649349)
    (Ds := offsets) (by norm_num)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (fun d hd => by have hb := offset_bounds d hd; omega)
    (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))

/-- Window 5 of 8 of cover_chunk62: every even offset from 625000000 through 626249998
has a prime small complement in the banded list. -/
theorem cover_chunk62_w5 : ∀ x : ℕ, 625000000 ≤ x → x ≤ 626249998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact LeanLab.DtRS1998.Certificate294.offset_window
    (x0 := 625000000) (x1 := 626249998) (lo := 625000189) (W := 1649349)
    (Ds := offsets) (by norm_num)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (fun d hd => by have hb := offset_bounds d hd; omega)
    (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))

/-- Window 6 of 8 of cover_chunk62: every even offset from 626250000 through 627499998
has a prime small complement in the banded list. -/
theorem cover_chunk62_w6 : ∀ x : ℕ, 626250000 ≤ x → x ≤ 627499998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact LeanLab.DtRS1998.Certificate294.offset_window
    (x0 := 626250000) (x1 := 627499998) (lo := 626250189) (W := 1649349)
    (Ds := offsets) (by norm_num)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (fun d hd => by have hb := offset_bounds d hd; omega)
    (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))

/-- Window 7 of 8 of cover_chunk62: every even offset from 627500000 through 628749998
has a prime small complement in the banded list. -/
theorem cover_chunk62_w7 : ∀ x : ℕ, 627500000 ≤ x → x ≤ 628749998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact LeanLab.DtRS1998.Certificate294.offset_window
    (x0 := 627500000) (x1 := 628749998) (lo := 627500189) (W := 1649349)
    (Ds := offsets) (by norm_num)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (fun d hd => by have hb := offset_bounds d hd; omega)
    (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))

/-- Window 8 of 8 of cover_chunk62: every even offset from 628750000 through 629999998
has a prime small complement in the banded list. -/
theorem cover_chunk62_w8 : ∀ x : ℕ, 628750000 ≤ x → x ≤ 629999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact LeanLab.DtRS1998.Certificate294.offset_window
    (x0 := 628750000) (x1 := 629999998) (lo := 628750189) (W := 1649349)
    (Ds := offsets) (by norm_num)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (fun d hd => by have hb := offset_bounds d hd; omega)
    (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))

/-- Assembly of the eight windows, character for character the statement of
cover_chunk62: every even offset from 620000000 through 629999998 has a prime small
complement in the banded list. -/
theorem cover_chunk62_F7974 : ∀ x : ℕ, 620000000 ≤ x → x ≤ 629999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hlo hhi he
  have hcases : (620000000 ≤ x ∧ x ≤ 621249998) ∨
      (621250000 ≤ x ∧ x ≤ 622499998) ∨
      (622500000 ≤ x ∧ x ≤ 623749998) ∨
      (623750000 ≤ x ∧ x ≤ 624999998) ∨
      (625000000 ≤ x ∧ x ≤ 626249998) ∨
      (626250000 ≤ x ∧ x ≤ 627499998) ∨
      (627500000 ≤ x ∧ x ≤ 628749998) ∨
      (628750000 ≤ x ∧ x ≤ 629999998) := by
    omega
  rcases hcases with h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8
  · exact cover_chunk62_w1 x h1.1 h1.2 he
  · exact cover_chunk62_w2 x h2.1 h2.2 he
  · exact cover_chunk62_w3 x h3.1 h3.2 he
  · exact cover_chunk62_w4 x h4.1 h4.2 he
  · exact cover_chunk62_w5 x h5.1 h5.2 he
  · exact cover_chunk62_w6 x h6.1 h6.2 he
  · exact cover_chunk62_w7 x h7.1 h7.2 he
  · exact cover_chunk62_w8 x h8.1 h8.2 he

/-- Window 1 of 8 of cover_chunk63: every even offset from 630000000 through 631249998
has a prime small complement in the banded list. -/
theorem cover_chunk63_w1 : ∀ x : ℕ, 630000000 ≤ x → x ≤ 631249998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact LeanLab.DtRS1998.Certificate294.offset_window
    (x0 := 630000000) (x1 := 631249998) (lo := 630000189) (W := 1649349)
    (Ds := offsets) (by norm_num)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (fun d hd => by have hb := offset_bounds d hd; omega)
    (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))

/-- Window 2 of 8 of cover_chunk63: every even offset from 631250000 through 632499998
has a prime small complement in the banded list. -/
theorem cover_chunk63_w2 : ∀ x : ℕ, 631250000 ≤ x → x ≤ 632499998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact LeanLab.DtRS1998.Certificate294.offset_window
    (x0 := 631250000) (x1 := 632499998) (lo := 631250189) (W := 1649349)
    (Ds := offsets) (by norm_num)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (fun d hd => by have hb := offset_bounds d hd; omega)
    (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))

/-- Window 3 of 8 of cover_chunk63: every even offset from 632500000 through 633749998
has a prime small complement in the banded list. -/
theorem cover_chunk63_w3 : ∀ x : ℕ, 632500000 ≤ x → x ≤ 633749998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact LeanLab.DtRS1998.Certificate294.offset_window
    (x0 := 632500000) (x1 := 633749998) (lo := 632500189) (W := 1649349)
    (Ds := offsets) (by norm_num)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (fun d hd => by have hb := offset_bounds d hd; omega)
    (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))

/-- Window 4 of 8 of cover_chunk63: every even offset from 633750000 through 634999998
has a prime small complement in the banded list. -/
theorem cover_chunk63_w4 : ∀ x : ℕ, 633750000 ≤ x → x ≤ 634999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact LeanLab.DtRS1998.Certificate294.offset_window
    (x0 := 633750000) (x1 := 634999998) (lo := 633750189) (W := 1649349)
    (Ds := offsets) (by norm_num)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (fun d hd => by have hb := offset_bounds d hd; omega)
    (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))

/-- Window 5 of 8 of cover_chunk63: every even offset from 635000000 through 636249998
has a prime small complement in the banded list. -/
theorem cover_chunk63_w5 : ∀ x : ℕ, 635000000 ≤ x → x ≤ 636249998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact LeanLab.DtRS1998.Certificate294.offset_window
    (x0 := 635000000) (x1 := 636249998) (lo := 635000189) (W := 1649349)
    (Ds := offsets) (by norm_num)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (fun d hd => by have hb := offset_bounds d hd; omega)
    (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))

/-- Window 6 of 8 of cover_chunk63: every even offset from 636250000 through 637499998
has a prime small complement in the banded list. -/
theorem cover_chunk63_w6 : ∀ x : ℕ, 636250000 ≤ x → x ≤ 637499998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact LeanLab.DtRS1998.Certificate294.offset_window
    (x0 := 636250000) (x1 := 637499998) (lo := 636250189) (W := 1649349)
    (Ds := offsets) (by norm_num)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (fun d hd => by have hb := offset_bounds d hd; omega)
    (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))

/-- Window 7 of 8 of cover_chunk63: every even offset from 637500000 through 638749998
has a prime small complement in the banded list. -/
theorem cover_chunk63_w7 : ∀ x : ℕ, 637500000 ≤ x → x ≤ 638749998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact LeanLab.DtRS1998.Certificate294.offset_window
    (x0 := 637500000) (x1 := 638749998) (lo := 637500189) (W := 1649349)
    (Ds := offsets) (by norm_num)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (fun d hd => by have hb := offset_bounds d hd; omega)
    (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))

/-- Window 8 of 8 of cover_chunk63: every even offset from 638750000 through 639999998
has a prime small complement in the banded list. -/
theorem cover_chunk63_w8 : ∀ x : ℕ, 638750000 ≤ x → x ≤ 639999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact LeanLab.DtRS1998.Certificate294.offset_window
    (x0 := 638750000) (x1 := 639999998) (lo := 638750189) (W := 1649349)
    (Ds := offsets) (by norm_num)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (fun d hd => by have hb := offset_bounds d hd; omega)
    (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))

/-- Assembly of the eight windows, character for character the statement of
cover_chunk63: every even offset from 630000000 through 639999998 has a prime small
complement in the banded list. -/
theorem cover_chunk63_F7974 : ∀ x : ℕ, 630000000 ≤ x → x ≤ 639999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hlo hhi he
  have hcases : (630000000 ≤ x ∧ x ≤ 631249998) ∨
      (631250000 ≤ x ∧ x ≤ 632499998) ∨
      (632500000 ≤ x ∧ x ≤ 633749998) ∨
      (633750000 ≤ x ∧ x ≤ 634999998) ∨
      (635000000 ≤ x ∧ x ≤ 636249998) ∨
      (636250000 ≤ x ∧ x ≤ 637499998) ∨
      (637500000 ≤ x ∧ x ≤ 638749998) ∨
      (638750000 ≤ x ∧ x ≤ 639999998) := by
    omega
  rcases hcases with h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8
  · exact cover_chunk63_w1 x h1.1 h1.2 he
  · exact cover_chunk63_w2 x h2.1 h2.2 he
  · exact cover_chunk63_w3 x h3.1 h3.2 he
  · exact cover_chunk63_w4 x h4.1 h4.2 he
  · exact cover_chunk63_w5 x h5.1 h5.2 he
  · exact cover_chunk63_w6 x h6.1 h6.2 he
  · exact cover_chunk63_w7 x h7.1 h7.2 he
  · exact cover_chunk63_w8 x h8.1 h8.2 he

/-- Window 1 of 8 of cover_chunk64: every even offset from 640000000 through 641249998
has a prime small complement in the banded list. -/
theorem cover_chunk64_w1 : ∀ x : ℕ, 640000000 ≤ x → x ≤ 641249998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact LeanLab.DtRS1998.Certificate294.offset_window
    (x0 := 640000000) (x1 := 641249998) (lo := 640000189) (W := 1649349)
    (Ds := offsets) (by norm_num)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (fun d hd => by have hb := offset_bounds d hd; omega)
    (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))

/-- Window 2 of 8 of cover_chunk64: every even offset from 641250000 through 642499998
has a prime small complement in the banded list. -/
theorem cover_chunk64_w2 : ∀ x : ℕ, 641250000 ≤ x → x ≤ 642499998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact LeanLab.DtRS1998.Certificate294.offset_window
    (x0 := 641250000) (x1 := 642499998) (lo := 641250189) (W := 1649349)
    (Ds := offsets) (by norm_num)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (fun d hd => by have hb := offset_bounds d hd; omega)
    (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))

/-- Window 3 of 8 of cover_chunk64: every even offset from 642500000 through 643749998
has a prime small complement in the banded list. -/
theorem cover_chunk64_w3 : ∀ x : ℕ, 642500000 ≤ x → x ≤ 643749998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact LeanLab.DtRS1998.Certificate294.offset_window
    (x0 := 642500000) (x1 := 643749998) (lo := 642500189) (W := 1649349)
    (Ds := offsets) (by norm_num)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (fun d hd => by have hb := offset_bounds d hd; omega)
    (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))

/-- Window 4 of 8 of cover_chunk64: every even offset from 643750000 through 644999998
has a prime small complement in the banded list. -/
theorem cover_chunk64_w4 : ∀ x : ℕ, 643750000 ≤ x → x ≤ 644999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact LeanLab.DtRS1998.Certificate294.offset_window
    (x0 := 643750000) (x1 := 644999998) (lo := 643750189) (W := 1649349)
    (Ds := offsets) (by norm_num)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (fun d hd => by have hb := offset_bounds d hd; omega)
    (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))

/-- Window 5 of 8 of cover_chunk64: every even offset from 645000000 through 646249998
has a prime small complement in the banded list. -/
theorem cover_chunk64_w5 : ∀ x : ℕ, 645000000 ≤ x → x ≤ 646249998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact LeanLab.DtRS1998.Certificate294.offset_window
    (x0 := 645000000) (x1 := 646249998) (lo := 645000189) (W := 1649349)
    (Ds := offsets) (by norm_num)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (fun d hd => by have hb := offset_bounds d hd; omega)
    (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))

/-- Window 6 of 8 of cover_chunk64: every even offset from 646250000 through 647499998
has a prime small complement in the banded list. -/
theorem cover_chunk64_w6 : ∀ x : ℕ, 646250000 ≤ x → x ≤ 647499998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact LeanLab.DtRS1998.Certificate294.offset_window
    (x0 := 646250000) (x1 := 647499998) (lo := 646250189) (W := 1649349)
    (Ds := offsets) (by norm_num)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (fun d hd => by have hb := offset_bounds d hd; omega)
    (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))

/-- Window 7 of 8 of cover_chunk64: every even offset from 647500000 through 648749998
has a prime small complement in the banded list. -/
theorem cover_chunk64_w7 : ∀ x : ℕ, 647500000 ≤ x → x ≤ 648749998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact LeanLab.DtRS1998.Certificate294.offset_window
    (x0 := 647500000) (x1 := 648749998) (lo := 647500189) (W := 1649349)
    (Ds := offsets) (by norm_num)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (fun d hd => by have hb := offset_bounds d hd; omega)
    (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))

/-- Window 8 of 8 of cover_chunk64: every even offset from 648750000 through 649999998
has a prime small complement in the banded list. -/
theorem cover_chunk64_w8 : ∀ x : ℕ, 648750000 ≤ x → x ≤ 649999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact LeanLab.DtRS1998.Certificate294.offset_window
    (x0 := 648750000) (x1 := 649999998) (lo := 648750189) (W := 1649349)
    (Ds := offsets) (by norm_num)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (fun d hd => by have hb := offset_bounds d hd; omega)
    (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))

/-- Assembly of the eight windows, character for character the statement of
cover_chunk64: every even offset from 640000000 through 649999998 has a prime small
complement in the banded list. -/
theorem cover_chunk64_F7974 : ∀ x : ℕ, 640000000 ≤ x → x ≤ 649999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hlo hhi he
  have hcases : (640000000 ≤ x ∧ x ≤ 641249998) ∨
      (641250000 ≤ x ∧ x ≤ 642499998) ∨
      (642500000 ≤ x ∧ x ≤ 643749998) ∨
      (643750000 ≤ x ∧ x ≤ 644999998) ∨
      (645000000 ≤ x ∧ x ≤ 646249998) ∨
      (646250000 ≤ x ∧ x ≤ 647499998) ∨
      (647500000 ≤ x ∧ x ≤ 648749998) ∨
      (648750000 ≤ x ∧ x ≤ 649999998) := by
    omega
  rcases hcases with h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8
  · exact cover_chunk64_w1 x h1.1 h1.2 he
  · exact cover_chunk64_w2 x h2.1 h2.2 he
  · exact cover_chunk64_w3 x h3.1 h3.2 he
  · exact cover_chunk64_w4 x h4.1 h4.2 he
  · exact cover_chunk64_w5 x h5.1 h5.2 he
  · exact cover_chunk64_w6 x h6.1 h6.2 he
  · exact cover_chunk64_w7 x h7.1 h7.2 he
  · exact cover_chunk64_w8 x h8.1 h8.2 he

/-- Window 1 of 8 of cover_chunk65: every even offset from 650000000 through 651249998
has a prime small complement in the banded list. -/
theorem cover_chunk65_w1 : ∀ x : ℕ, 650000000 ≤ x → x ≤ 651249998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact LeanLab.DtRS1998.Certificate294.offset_window
    (x0 := 650000000) (x1 := 651249998) (lo := 650000189) (W := 1649349)
    (Ds := offsets) (by norm_num)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (fun d hd => by have hb := offset_bounds d hd; omega)
    (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))

/-- Window 2 of 8 of cover_chunk65: every even offset from 651250000 through 652499998
has a prime small complement in the banded list. -/
theorem cover_chunk65_w2 : ∀ x : ℕ, 651250000 ≤ x → x ≤ 652499998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact LeanLab.DtRS1998.Certificate294.offset_window
    (x0 := 651250000) (x1 := 652499998) (lo := 651250189) (W := 1649349)
    (Ds := offsets) (by norm_num)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (fun d hd => by have hb := offset_bounds d hd; omega)
    (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))

/-- Window 3 of 8 of cover_chunk65: every even offset from 652500000 through 653749998
has a prime small complement in the banded list. -/
theorem cover_chunk65_w3 : ∀ x : ℕ, 652500000 ≤ x → x ≤ 653749998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact LeanLab.DtRS1998.Certificate294.offset_window
    (x0 := 652500000) (x1 := 653749998) (lo := 652500189) (W := 1649349)
    (Ds := offsets) (by norm_num)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (fun d hd => by have hb := offset_bounds d hd; omega)
    (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))

/-- Window 4 of 8 of cover_chunk65: every even offset from 653750000 through 654999998
has a prime small complement in the banded list. -/
theorem cover_chunk65_w4 : ∀ x : ℕ, 653750000 ≤ x → x ≤ 654999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact LeanLab.DtRS1998.Certificate294.offset_window
    (x0 := 653750000) (x1 := 654999998) (lo := 653750189) (W := 1649349)
    (Ds := offsets) (by norm_num)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (fun d hd => by have hb := offset_bounds d hd; omega)
    (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))

/-- Window 5 of 8 of cover_chunk65: every even offset from 655000000 through 656249998
has a prime small complement in the banded list. -/
theorem cover_chunk65_w5 : ∀ x : ℕ, 655000000 ≤ x → x ≤ 656249998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact LeanLab.DtRS1998.Certificate294.offset_window
    (x0 := 655000000) (x1 := 656249998) (lo := 655000189) (W := 1649349)
    (Ds := offsets) (by norm_num)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (fun d hd => by have hb := offset_bounds d hd; omega)
    (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))

/-- Window 6 of 8 of cover_chunk65: every even offset from 656250000 through 657499998
has a prime small complement in the banded list. -/
theorem cover_chunk65_w6 : ∀ x : ℕ, 656250000 ≤ x → x ≤ 657499998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact LeanLab.DtRS1998.Certificate294.offset_window
    (x0 := 656250000) (x1 := 657499998) (lo := 656250189) (W := 1649349)
    (Ds := offsets) (by norm_num)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (fun d hd => by have hb := offset_bounds d hd; omega)
    (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))

/-- Window 7 of 8 of cover_chunk65: every even offset from 657500000 through 658749998
has a prime small complement in the banded list. -/
theorem cover_chunk65_w7 : ∀ x : ℕ, 657500000 ≤ x → x ≤ 658749998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact LeanLab.DtRS1998.Certificate294.offset_window
    (x0 := 657500000) (x1 := 658749998) (lo := 657500189) (W := 1649349)
    (Ds := offsets) (by norm_num)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (fun d hd => by have hb := offset_bounds d hd; omega)
    (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))

/-- Window 8 of 8 of cover_chunk65: every even offset from 658750000 through 659999998
has a prime small complement in the banded list. -/
theorem cover_chunk65_w8 : ∀ x : ℕ, 658750000 ≤ x → x ≤ 659999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact LeanLab.DtRS1998.Certificate294.offset_window
    (x0 := 658750000) (x1 := 659999998) (lo := 658750189) (W := 1649349)
    (Ds := offsets) (by norm_num)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (fun d hd => by have hb := offset_bounds d hd; omega)
    (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))

/-- Assembly of the eight windows, character for character the statement of
cover_chunk65: every even offset from 650000000 through 659999998 has a prime small
complement in the banded list. -/
theorem cover_chunk65_F7974 : ∀ x : ℕ, 650000000 ≤ x → x ≤ 659999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hlo hhi he
  have hcases : (650000000 ≤ x ∧ x ≤ 651249998) ∨
      (651250000 ≤ x ∧ x ≤ 652499998) ∨
      (652500000 ≤ x ∧ x ≤ 653749998) ∨
      (653750000 ≤ x ∧ x ≤ 654999998) ∨
      (655000000 ≤ x ∧ x ≤ 656249998) ∨
      (656250000 ≤ x ∧ x ≤ 657499998) ∨
      (657500000 ≤ x ∧ x ≤ 658749998) ∨
      (658750000 ≤ x ∧ x ≤ 659999998) := by
    omega
  rcases hcases with h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8
  · exact cover_chunk65_w1 x h1.1 h1.2 he
  · exact cover_chunk65_w2 x h2.1 h2.2 he
  · exact cover_chunk65_w3 x h3.1 h3.2 he
  · exact cover_chunk65_w4 x h4.1 h4.2 he
  · exact cover_chunk65_w5 x h5.1 h5.2 he
  · exact cover_chunk65_w6 x h6.1 h6.2 he
  · exact cover_chunk65_w7 x h7.1 h7.2 he
  · exact cover_chunk65_w8 x h8.1 h8.2 he

/-- Window 1 of 8 of cover_chunk66: every even offset from 660000000 through 661249998
has a prime small complement in the banded list. -/
theorem cover_chunk66_w1 : ∀ x : ℕ, 660000000 ≤ x → x ≤ 661249998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact LeanLab.DtRS1998.Certificate294.offset_window
    (x0 := 660000000) (x1 := 661249998) (lo := 660000189) (W := 1649349)
    (Ds := offsets) (by norm_num)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (fun d hd => by have hb := offset_bounds d hd; omega)
    (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))

/-- Window 2 of 8 of cover_chunk66: every even offset from 661250000 through 662499998
has a prime small complement in the banded list. -/
theorem cover_chunk66_w2 : ∀ x : ℕ, 661250000 ≤ x → x ≤ 662499998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact LeanLab.DtRS1998.Certificate294.offset_window
    (x0 := 661250000) (x1 := 662499998) (lo := 661250189) (W := 1649349)
    (Ds := offsets) (by norm_num)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (fun d hd => by have hb := offset_bounds d hd; omega)
    (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))

/-- Window 3 of 8 of cover_chunk66: every even offset from 662500000 through 663749998
has a prime small complement in the banded list. -/
theorem cover_chunk66_w3 : ∀ x : ℕ, 662500000 ≤ x → x ≤ 663749998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact LeanLab.DtRS1998.Certificate294.offset_window
    (x0 := 662500000) (x1 := 663749998) (lo := 662500189) (W := 1649349)
    (Ds := offsets) (by norm_num)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (fun d hd => by have hb := offset_bounds d hd; omega)
    (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))

/-- Window 4 of 8 of cover_chunk66: every even offset from 663750000 through 664999998
has a prime small complement in the banded list. -/
theorem cover_chunk66_w4 : ∀ x : ℕ, 663750000 ≤ x → x ≤ 664999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact LeanLab.DtRS1998.Certificate294.offset_window
    (x0 := 663750000) (x1 := 664999998) (lo := 663750189) (W := 1649349)
    (Ds := offsets) (by norm_num)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (fun d hd => by have hb := offset_bounds d hd; omega)
    (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))

/-- Window 5 of 8 of cover_chunk66: every even offset from 665000000 through 666249998
has a prime small complement in the banded list. -/
theorem cover_chunk66_w5 : ∀ x : ℕ, 665000000 ≤ x → x ≤ 666249998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact LeanLab.DtRS1998.Certificate294.offset_window
    (x0 := 665000000) (x1 := 666249998) (lo := 665000189) (W := 1649349)
    (Ds := offsets) (by norm_num)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (fun d hd => by have hb := offset_bounds d hd; omega)
    (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))

/-- Window 6 of 8 of cover_chunk66: every even offset from 666250000 through 667499998
has a prime small complement in the banded list. -/
theorem cover_chunk66_w6 : ∀ x : ℕ, 666250000 ≤ x → x ≤ 667499998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact LeanLab.DtRS1998.Certificate294.offset_window
    (x0 := 666250000) (x1 := 667499998) (lo := 666250189) (W := 1649349)
    (Ds := offsets) (by norm_num)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (fun d hd => by have hb := offset_bounds d hd; omega)
    (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))

/-- Window 7 of 8 of cover_chunk66: every even offset from 667500000 through 668749998
has a prime small complement in the banded list. -/
theorem cover_chunk66_w7 : ∀ x : ℕ, 667500000 ≤ x → x ≤ 668749998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact LeanLab.DtRS1998.Certificate294.offset_window
    (x0 := 667500000) (x1 := 668749998) (lo := 667500189) (W := 1649349)
    (Ds := offsets) (by norm_num)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (fun d hd => by have hb := offset_bounds d hd; omega)
    (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))

/-- Window 8 of 8 of cover_chunk66: every even offset from 668750000 through 669999998
has a prime small complement in the banded list. -/
theorem cover_chunk66_w8 : ∀ x : ℕ, 668750000 ≤ x → x ≤ 669999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact LeanLab.DtRS1998.Certificate294.offset_window
    (x0 := 668750000) (x1 := 669999998) (lo := 668750189) (W := 1649349)
    (Ds := offsets) (by norm_num)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (fun d hd => by have hb := offset_bounds d hd; omega)
    (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))

/-- Assembly of the eight windows, character for character the statement of
cover_chunk66: every even offset from 660000000 through 669999998 has a prime small
complement in the banded list. -/
theorem cover_chunk66_F7974 : ∀ x : ℕ, 660000000 ≤ x → x ≤ 669999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hlo hhi he
  have hcases : (660000000 ≤ x ∧ x ≤ 661249998) ∨
      (661250000 ≤ x ∧ x ≤ 662499998) ∨
      (662500000 ≤ x ∧ x ≤ 663749998) ∨
      (663750000 ≤ x ∧ x ≤ 664999998) ∨
      (665000000 ≤ x ∧ x ≤ 666249998) ∨
      (666250000 ≤ x ∧ x ≤ 667499998) ∨
      (667500000 ≤ x ∧ x ≤ 668749998) ∨
      (668750000 ≤ x ∧ x ≤ 669999998) := by
    omega
  rcases hcases with h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8
  · exact cover_chunk66_w1 x h1.1 h1.2 he
  · exact cover_chunk66_w2 x h2.1 h2.2 he
  · exact cover_chunk66_w3 x h3.1 h3.2 he
  · exact cover_chunk66_w4 x h4.1 h4.2 he
  · exact cover_chunk66_w5 x h5.1 h5.2 he
  · exact cover_chunk66_w6 x h6.1 h6.2 he
  · exact cover_chunk66_w7 x h7.1 h7.2 he
  · exact cover_chunk66_w8 x h8.1 h8.2 he

/-- Window 1 of 8 of cover_chunk67: every even offset from 670000000 through 671249998
has a prime small complement in the banded list. -/
theorem cover_chunk67_w1 : ∀ x : ℕ, 670000000 ≤ x → x ≤ 671249998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact LeanLab.DtRS1998.Certificate294.offset_window
    (x0 := 670000000) (x1 := 671249998) (lo := 670000189) (W := 1649349)
    (Ds := offsets) (by norm_num)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (fun d hd => by have hb := offset_bounds d hd; omega)
    (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))

/-- Window 2 of 8 of cover_chunk67: every even offset from 671250000 through 672499998
has a prime small complement in the banded list. -/
theorem cover_chunk67_w2 : ∀ x : ℕ, 671250000 ≤ x → x ≤ 672499998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact LeanLab.DtRS1998.Certificate294.offset_window
    (x0 := 671250000) (x1 := 672499998) (lo := 671250189) (W := 1649349)
    (Ds := offsets) (by norm_num)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (fun d hd => by have hb := offset_bounds d hd; omega)
    (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))

/-- Window 3 of 8 of cover_chunk67: every even offset from 672500000 through 673749998
has a prime small complement in the banded list. -/
theorem cover_chunk67_w3 : ∀ x : ℕ, 672500000 ≤ x → x ≤ 673749998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact LeanLab.DtRS1998.Certificate294.offset_window
    (x0 := 672500000) (x1 := 673749998) (lo := 672500189) (W := 1649349)
    (Ds := offsets) (by norm_num)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (fun d hd => by have hb := offset_bounds d hd; omega)
    (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))

/-- Window 4 of 8 of cover_chunk67: every even offset from 673750000 through 674999998
has a prime small complement in the banded list. -/
theorem cover_chunk67_w4 : ∀ x : ℕ, 673750000 ≤ x → x ≤ 674999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact LeanLab.DtRS1998.Certificate294.offset_window
    (x0 := 673750000) (x1 := 674999998) (lo := 673750189) (W := 1649349)
    (Ds := offsets) (by norm_num)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (fun d hd => by have hb := offset_bounds d hd; omega)
    (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))

/-- Window 5 of 8 of cover_chunk67: every even offset from 675000000 through 676249998
has a prime small complement in the banded list. -/
theorem cover_chunk67_w5 : ∀ x : ℕ, 675000000 ≤ x → x ≤ 676249998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact LeanLab.DtRS1998.Certificate294.offset_window
    (x0 := 675000000) (x1 := 676249998) (lo := 675000189) (W := 1649349)
    (Ds := offsets) (by norm_num)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (fun d hd => by have hb := offset_bounds d hd; omega)
    (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))

/-- Window 6 of 8 of cover_chunk67: every even offset from 676250000 through 677499998
has a prime small complement in the banded list. -/
theorem cover_chunk67_w6 : ∀ x : ℕ, 676250000 ≤ x → x ≤ 677499998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact LeanLab.DtRS1998.Certificate294.offset_window
    (x0 := 676250000) (x1 := 677499998) (lo := 676250189) (W := 1649349)
    (Ds := offsets) (by norm_num)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (fun d hd => by have hb := offset_bounds d hd; omega)
    (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))

/-- Window 7 of 8 of cover_chunk67: every even offset from 677500000 through 678749998
has a prime small complement in the banded list. -/
theorem cover_chunk67_w7 : ∀ x : ℕ, 677500000 ≤ x → x ≤ 678749998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact LeanLab.DtRS1998.Certificate294.offset_window
    (x0 := 677500000) (x1 := 678749998) (lo := 677500189) (W := 1649349)
    (Ds := offsets) (by norm_num)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (fun d hd => by have hb := offset_bounds d hd; omega)
    (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))

/-- Window 8 of 8 of cover_chunk67: every even offset from 678750000 through 679999998
has a prime small complement in the banded list. -/
theorem cover_chunk67_w8 : ∀ x : ℕ, 678750000 ≤ x → x ≤ 679999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact LeanLab.DtRS1998.Certificate294.offset_window
    (x0 := 678750000) (x1 := 679999998) (lo := 678750189) (W := 1649349)
    (Ds := offsets) (by norm_num)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (fun d hd => by have hb := offset_bounds d hd; omega)
    (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))

/-- Assembly of the eight windows, character for character the statement of
cover_chunk67: every even offset from 670000000 through 679999998 has a prime small
complement in the banded list. -/
theorem cover_chunk67_F7974 : ∀ x : ℕ, 670000000 ≤ x → x ≤ 679999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hlo hhi he
  have hcases : (670000000 ≤ x ∧ x ≤ 671249998) ∨
      (671250000 ≤ x ∧ x ≤ 672499998) ∨
      (672500000 ≤ x ∧ x ≤ 673749998) ∨
      (673750000 ≤ x ∧ x ≤ 674999998) ∨
      (675000000 ≤ x ∧ x ≤ 676249998) ∨
      (676250000 ≤ x ∧ x ≤ 677499998) ∨
      (677500000 ≤ x ∧ x ≤ 678749998) ∨
      (678750000 ≤ x ∧ x ≤ 679999998) := by
    omega
  rcases hcases with h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8
  · exact cover_chunk67_w1 x h1.1 h1.2 he
  · exact cover_chunk67_w2 x h2.1 h2.2 he
  · exact cover_chunk67_w3 x h3.1 h3.2 he
  · exact cover_chunk67_w4 x h4.1 h4.2 he
  · exact cover_chunk67_w5 x h5.1 h5.2 he
  · exact cover_chunk67_w6 x h6.1 h6.2 he
  · exact cover_chunk67_w7 x h7.1 h7.2 he
  · exact cover_chunk67_w8 x h8.1 h8.2 he

/-- Window 1 of 8 of cover_chunk68: every even offset from 680000000 through 681249998
has a prime small complement in the banded list. -/
theorem cover_chunk68_w1 : ∀ x : ℕ, 680000000 ≤ x → x ≤ 681249998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact LeanLab.DtRS1998.Certificate294.offset_window
    (x0 := 680000000) (x1 := 681249998) (lo := 680000189) (W := 1649349)
    (Ds := offsets) (by norm_num)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (fun d hd => by have hb := offset_bounds d hd; omega)
    (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))

/-- Window 2 of 8 of cover_chunk68: every even offset from 681250000 through 682499998
has a prime small complement in the banded list. -/
theorem cover_chunk68_w2 : ∀ x : ℕ, 681250000 ≤ x → x ≤ 682499998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact LeanLab.DtRS1998.Certificate294.offset_window
    (x0 := 681250000) (x1 := 682499998) (lo := 681250189) (W := 1649349)
    (Ds := offsets) (by norm_num)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (fun d hd => by have hb := offset_bounds d hd; omega)
    (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))

/-- Window 3 of 8 of cover_chunk68: every even offset from 682500000 through 683749998
has a prime small complement in the banded list. -/
theorem cover_chunk68_w3 : ∀ x : ℕ, 682500000 ≤ x → x ≤ 683749998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact LeanLab.DtRS1998.Certificate294.offset_window
    (x0 := 682500000) (x1 := 683749998) (lo := 682500189) (W := 1649349)
    (Ds := offsets) (by norm_num)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (fun d hd => by have hb := offset_bounds d hd; omega)
    (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))

/-- Window 4 of 8 of cover_chunk68: every even offset from 683750000 through 684999998
has a prime small complement in the banded list. -/
theorem cover_chunk68_w4 : ∀ x : ℕ, 683750000 ≤ x → x ≤ 684999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact LeanLab.DtRS1998.Certificate294.offset_window
    (x0 := 683750000) (x1 := 684999998) (lo := 683750189) (W := 1649349)
    (Ds := offsets) (by norm_num)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (fun d hd => by have hb := offset_bounds d hd; omega)
    (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))

/-- Window 5 of 8 of cover_chunk68: every even offset from 685000000 through 686249998
has a prime small complement in the banded list. -/
theorem cover_chunk68_w5 : ∀ x : ℕ, 685000000 ≤ x → x ≤ 686249998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact LeanLab.DtRS1998.Certificate294.offset_window
    (x0 := 685000000) (x1 := 686249998) (lo := 685000189) (W := 1649349)
    (Ds := offsets) (by norm_num)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (fun d hd => by have hb := offset_bounds d hd; omega)
    (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))

/-- Window 6 of 8 of cover_chunk68: every even offset from 686250000 through 687499998
has a prime small complement in the banded list. -/
theorem cover_chunk68_w6 : ∀ x : ℕ, 686250000 ≤ x → x ≤ 687499998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact LeanLab.DtRS1998.Certificate294.offset_window
    (x0 := 686250000) (x1 := 687499998) (lo := 686250189) (W := 1649349)
    (Ds := offsets) (by norm_num)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (fun d hd => by have hb := offset_bounds d hd; omega)
    (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))

/-- Window 7 of 8 of cover_chunk68: every even offset from 687500000 through 688749998
has a prime small complement in the banded list. -/
theorem cover_chunk68_w7 : ∀ x : ℕ, 687500000 ≤ x → x ≤ 688749998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact LeanLab.DtRS1998.Certificate294.offset_window
    (x0 := 687500000) (x1 := 688749998) (lo := 687500189) (W := 1649349)
    (Ds := offsets) (by norm_num)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (fun d hd => by have hb := offset_bounds d hd; omega)
    (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))

/-- Window 8 of 8 of cover_chunk68: every even offset from 688750000 through 689999998
has a prime small complement in the banded list. -/
theorem cover_chunk68_w8 : ∀ x : ℕ, 688750000 ≤ x → x ≤ 689999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact LeanLab.DtRS1998.Certificate294.offset_window
    (x0 := 688750000) (x1 := 689999998) (lo := 688750189) (W := 1649349)
    (Ds := offsets) (by norm_num)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (fun d hd => by have hb := offset_bounds d hd; omega)
    (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))

/-- Assembly of the eight windows, character for character the statement of
cover_chunk68: every even offset from 680000000 through 689999998 has a prime small
complement in the banded list. -/
theorem cover_chunk68_F7974 : ∀ x : ℕ, 680000000 ≤ x → x ≤ 689999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hlo hhi he
  have hcases : (680000000 ≤ x ∧ x ≤ 681249998) ∨
      (681250000 ≤ x ∧ x ≤ 682499998) ∨
      (682500000 ≤ x ∧ x ≤ 683749998) ∨
      (683750000 ≤ x ∧ x ≤ 684999998) ∨
      (685000000 ≤ x ∧ x ≤ 686249998) ∨
      (686250000 ≤ x ∧ x ≤ 687499998) ∨
      (687500000 ≤ x ∧ x ≤ 688749998) ∨
      (688750000 ≤ x ∧ x ≤ 689999998) := by
    omega
  rcases hcases with h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8
  · exact cover_chunk68_w1 x h1.1 h1.2 he
  · exact cover_chunk68_w2 x h2.1 h2.2 he
  · exact cover_chunk68_w3 x h3.1 h3.2 he
  · exact cover_chunk68_w4 x h4.1 h4.2 he
  · exact cover_chunk68_w5 x h5.1 h5.2 he
  · exact cover_chunk68_w6 x h6.1 h6.2 he
  · exact cover_chunk68_w7 x h7.1 h7.2 he
  · exact cover_chunk68_w8 x h8.1 h8.2 he

/-- Window 1 of 8 of cover_chunk69: every even offset from 690000000 through 691249998
has a prime small complement in the banded list. -/
theorem cover_chunk69_w1 : ∀ x : ℕ, 690000000 ≤ x → x ≤ 691249998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact LeanLab.DtRS1998.Certificate294.offset_window
    (x0 := 690000000) (x1 := 691249998) (lo := 690000189) (W := 1649349)
    (Ds := offsets) (by norm_num)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (fun d hd => by have hb := offset_bounds d hd; omega)
    (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))

/-- Window 2 of 8 of cover_chunk69: every even offset from 691250000 through 692499998
has a prime small complement in the banded list. -/
theorem cover_chunk69_w2 : ∀ x : ℕ, 691250000 ≤ x → x ≤ 692499998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact LeanLab.DtRS1998.Certificate294.offset_window
    (x0 := 691250000) (x1 := 692499998) (lo := 691250189) (W := 1649349)
    (Ds := offsets) (by norm_num)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (fun d hd => by have hb := offset_bounds d hd; omega)
    (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))

/-- Window 3 of 8 of cover_chunk69: every even offset from 692500000 through 693749998
has a prime small complement in the banded list. -/
theorem cover_chunk69_w3 : ∀ x : ℕ, 692500000 ≤ x → x ≤ 693749998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact LeanLab.DtRS1998.Certificate294.offset_window
    (x0 := 692500000) (x1 := 693749998) (lo := 692500189) (W := 1649349)
    (Ds := offsets) (by norm_num)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (fun d hd => by have hb := offset_bounds d hd; omega)
    (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))

/-- Window 4 of 8 of cover_chunk69: every even offset from 693750000 through 694999998
has a prime small complement in the banded list. -/
theorem cover_chunk69_w4 : ∀ x : ℕ, 693750000 ≤ x → x ≤ 694999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact LeanLab.DtRS1998.Certificate294.offset_window
    (x0 := 693750000) (x1 := 694999998) (lo := 693750189) (W := 1649349)
    (Ds := offsets) (by norm_num)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (fun d hd => by have hb := offset_bounds d hd; omega)
    (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))

/-- Window 5 of 8 of cover_chunk69: every even offset from 695000000 through 696249998
has a prime small complement in the banded list. -/
theorem cover_chunk69_w5 : ∀ x : ℕ, 695000000 ≤ x → x ≤ 696249998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact LeanLab.DtRS1998.Certificate294.offset_window
    (x0 := 695000000) (x1 := 696249998) (lo := 695000189) (W := 1649349)
    (Ds := offsets) (by norm_num)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (fun d hd => by have hb := offset_bounds d hd; omega)
    (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))

/-- Window 6 of 8 of cover_chunk69: every even offset from 696250000 through 697499998
has a prime small complement in the banded list. -/
theorem cover_chunk69_w6 : ∀ x : ℕ, 696250000 ≤ x → x ≤ 697499998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact LeanLab.DtRS1998.Certificate294.offset_window
    (x0 := 696250000) (x1 := 697499998) (lo := 696250189) (W := 1649349)
    (Ds := offsets) (by norm_num)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (fun d hd => by have hb := offset_bounds d hd; omega)
    (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))

/-- Window 7 of 8 of cover_chunk69: every even offset from 697500000 through 698749998
has a prime small complement in the banded list. -/
theorem cover_chunk69_w7 : ∀ x : ℕ, 697500000 ≤ x → x ≤ 698749998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact LeanLab.DtRS1998.Certificate294.offset_window
    (x0 := 697500000) (x1 := 698749998) (lo := 697500189) (W := 1649349)
    (Ds := offsets) (by norm_num)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (fun d hd => by have hb := offset_bounds d hd; omega)
    (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))

/-- Window 8 of 8 of cover_chunk69: every even offset from 698750000 through 699999998
has a prime small complement in the banded list. -/
theorem cover_chunk69_w8 : ∀ x : ℕ, 698750000 ≤ x → x ≤ 699999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact LeanLab.DtRS1998.Certificate294.offset_window
    (x0 := 698750000) (x1 := 699999998) (lo := 698750189) (W := 1649349)
    (Ds := offsets) (by norm_num)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (fun d hd => by have hb := offset_bounds d hd; omega)
    (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))

/-- Assembly of the eight windows, character for character the statement of
cover_chunk69: every even offset from 690000000 through 699999998 has a prime small
complement in the banded list. -/
theorem cover_chunk69_F7974 : ∀ x : ℕ, 690000000 ≤ x → x ≤ 699999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hlo hhi he
  have hcases : (690000000 ≤ x ∧ x ≤ 691249998) ∨
      (691250000 ≤ x ∧ x ≤ 692499998) ∨
      (692500000 ≤ x ∧ x ≤ 693749998) ∨
      (693750000 ≤ x ∧ x ≤ 694999998) ∨
      (695000000 ≤ x ∧ x ≤ 696249998) ∨
      (696250000 ≤ x ∧ x ≤ 697499998) ∨
      (697500000 ≤ x ∧ x ≤ 698749998) ∨
      (698750000 ≤ x ∧ x ≤ 699999998) := by
    omega
  rcases hcases with h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8
  · exact cover_chunk69_w1 x h1.1 h1.2 he
  · exact cover_chunk69_w2 x h2.1 h2.2 he
  · exact cover_chunk69_w3 x h3.1 h3.2 he
  · exact cover_chunk69_w4 x h4.1 h4.2 he
  · exact cover_chunk69_w5 x h5.1 h5.2 he
  · exact cover_chunk69_w6 x h6.1 h6.2 he
  · exact cover_chunk69_w7 x h7.1 h7.2 he
  · exact cover_chunk69_w8 x h8.1 h8.2 he

/-- Window 1 of 8 of cover_chunk70: every even offset from 700000000 through 701249998
has a prime small complement in the banded list. -/
theorem cover_chunk70_w1 : ∀ x : ℕ, 700000000 ≤ x → x ≤ 701249998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact LeanLab.DtRS1998.Certificate294.offset_window
    (x0 := 700000000) (x1 := 701249998) (lo := 700000189) (W := 1649349)
    (Ds := offsets) (by norm_num)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (fun d hd => by have hb := offset_bounds d hd; omega)
    (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))

/-- Window 2 of 8 of cover_chunk70: every even offset from 701250000 through 702499998
has a prime small complement in the banded list. -/
theorem cover_chunk70_w2 : ∀ x : ℕ, 701250000 ≤ x → x ≤ 702499998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact LeanLab.DtRS1998.Certificate294.offset_window
    (x0 := 701250000) (x1 := 702499998) (lo := 701250189) (W := 1649349)
    (Ds := offsets) (by norm_num)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (fun d hd => by have hb := offset_bounds d hd; omega)
    (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))

/-- Window 3 of 8 of cover_chunk70: every even offset from 702500000 through 703749998
has a prime small complement in the banded list. -/
theorem cover_chunk70_w3 : ∀ x : ℕ, 702500000 ≤ x → x ≤ 703749998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact LeanLab.DtRS1998.Certificate294.offset_window
    (x0 := 702500000) (x1 := 703749998) (lo := 702500189) (W := 1649349)
    (Ds := offsets) (by norm_num)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (fun d hd => by have hb := offset_bounds d hd; omega)
    (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))

/-- Window 4 of 8 of cover_chunk70: every even offset from 703750000 through 704999998
has a prime small complement in the banded list. -/
theorem cover_chunk70_w4 : ∀ x : ℕ, 703750000 ≤ x → x ≤ 704999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact LeanLab.DtRS1998.Certificate294.offset_window
    (x0 := 703750000) (x1 := 704999998) (lo := 703750189) (W := 1649349)
    (Ds := offsets) (by norm_num)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (fun d hd => by have hb := offset_bounds d hd; omega)
    (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))

/-- Window 5 of 8 of cover_chunk70: every even offset from 705000000 through 706249998
has a prime small complement in the banded list. -/
theorem cover_chunk70_w5 : ∀ x : ℕ, 705000000 ≤ x → x ≤ 706249998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact LeanLab.DtRS1998.Certificate294.offset_window
    (x0 := 705000000) (x1 := 706249998) (lo := 705000189) (W := 1649349)
    (Ds := offsets) (by norm_num)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (fun d hd => by have hb := offset_bounds d hd; omega)
    (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))

/-- Window 6 of 8 of cover_chunk70: every even offset from 706250000 through 707499998
has a prime small complement in the banded list. -/
theorem cover_chunk70_w6 : ∀ x : ℕ, 706250000 ≤ x → x ≤ 707499998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact LeanLab.DtRS1998.Certificate294.offset_window
    (x0 := 706250000) (x1 := 707499998) (lo := 706250189) (W := 1649349)
    (Ds := offsets) (by norm_num)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (fun d hd => by have hb := offset_bounds d hd; omega)
    (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))

/-- Window 7 of 8 of cover_chunk70: every even offset from 707500000 through 708749998
has a prime small complement in the banded list. -/
theorem cover_chunk70_w7 : ∀ x : ℕ, 707500000 ≤ x → x ≤ 708749998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact LeanLab.DtRS1998.Certificate294.offset_window
    (x0 := 707500000) (x1 := 708749998) (lo := 707500189) (W := 1649349)
    (Ds := offsets) (by norm_num)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (fun d hd => by have hb := offset_bounds d hd; omega)
    (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))

/-- Window 8 of 8 of cover_chunk70: every even offset from 708750000 through 709999998
has a prime small complement in the banded list. -/
theorem cover_chunk70_w8 : ∀ x : ℕ, 708750000 ≤ x → x ≤ 709999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact LeanLab.DtRS1998.Certificate294.offset_window
    (x0 := 708750000) (x1 := 709999998) (lo := 708750189) (W := 1649349)
    (Ds := offsets) (by norm_num)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (fun d hd => by have hb := offset_bounds d hd; omega)
    (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))

/-- Assembly of the eight windows, character for character the statement of
cover_chunk70: every even offset from 700000000 through 709999998 has a prime small
complement in the banded list. -/
theorem cover_chunk70_F7974 : ∀ x : ℕ, 700000000 ≤ x → x ≤ 709999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hlo hhi he
  have hcases : (700000000 ≤ x ∧ x ≤ 701249998) ∨
      (701250000 ≤ x ∧ x ≤ 702499998) ∨
      (702500000 ≤ x ∧ x ≤ 703749998) ∨
      (703750000 ≤ x ∧ x ≤ 704999998) ∨
      (705000000 ≤ x ∧ x ≤ 706249998) ∨
      (706250000 ≤ x ∧ x ≤ 707499998) ∨
      (707500000 ≤ x ∧ x ≤ 708749998) ∨
      (708750000 ≤ x ∧ x ≤ 709999998) := by
    omega
  rcases hcases with h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8
  · exact cover_chunk70_w1 x h1.1 h1.2 he
  · exact cover_chunk70_w2 x h2.1 h2.2 he
  · exact cover_chunk70_w3 x h3.1 h3.2 he
  · exact cover_chunk70_w4 x h4.1 h4.2 he
  · exact cover_chunk70_w5 x h5.1 h5.2 he
  · exact cover_chunk70_w6 x h6.1 h6.2 he
  · exact cover_chunk70_w7 x h7.1 h7.2 he
  · exact cover_chunk70_w8 x h8.1 h8.2 he

/-- Window 1 of 8 of cover_chunk71: every even offset from 710000000 through 711249998
has a prime small complement in the banded list. -/
theorem cover_chunk71_w1 : ∀ x : ℕ, 710000000 ≤ x → x ≤ 711249998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact LeanLab.DtRS1998.Certificate294.offset_window
    (x0 := 710000000) (x1 := 711249998) (lo := 710000189) (W := 1649349)
    (Ds := offsets) (by norm_num)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (fun d hd => by have hb := offset_bounds d hd; omega)
    (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))

/-- Window 2 of 8 of cover_chunk71: every even offset from 711250000 through 712499998
has a prime small complement in the banded list. -/
theorem cover_chunk71_w2 : ∀ x : ℕ, 711250000 ≤ x → x ≤ 712499998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact LeanLab.DtRS1998.Certificate294.offset_window
    (x0 := 711250000) (x1 := 712499998) (lo := 711250189) (W := 1649349)
    (Ds := offsets) (by norm_num)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (fun d hd => by have hb := offset_bounds d hd; omega)
    (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))

/-- Window 3 of 8 of cover_chunk71: every even offset from 712500000 through 713749998
has a prime small complement in the banded list. -/
theorem cover_chunk71_w3 : ∀ x : ℕ, 712500000 ≤ x → x ≤ 713749998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact LeanLab.DtRS1998.Certificate294.offset_window
    (x0 := 712500000) (x1 := 713749998) (lo := 712500189) (W := 1649349)
    (Ds := offsets) (by norm_num)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (fun d hd => by have hb := offset_bounds d hd; omega)
    (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))

/-- Window 4 of 8 of cover_chunk71: every even offset from 713750000 through 714999998
has a prime small complement in the banded list. -/
theorem cover_chunk71_w4 : ∀ x : ℕ, 713750000 ≤ x → x ≤ 714999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact LeanLab.DtRS1998.Certificate294.offset_window
    (x0 := 713750000) (x1 := 714999998) (lo := 713750189) (W := 1649349)
    (Ds := offsets) (by norm_num)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (fun d hd => by have hb := offset_bounds d hd; omega)
    (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))

/-- Window 5 of 8 of cover_chunk71: every even offset from 715000000 through 716249998
has a prime small complement in the banded list. -/
theorem cover_chunk71_w5 : ∀ x : ℕ, 715000000 ≤ x → x ≤ 716249998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact LeanLab.DtRS1998.Certificate294.offset_window
    (x0 := 715000000) (x1 := 716249998) (lo := 715000189) (W := 1649349)
    (Ds := offsets) (by norm_num)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (fun d hd => by have hb := offset_bounds d hd; omega)
    (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))

/-- Window 6 of 8 of cover_chunk71: every even offset from 716250000 through 717499998
has a prime small complement in the banded list. -/
theorem cover_chunk71_w6 : ∀ x : ℕ, 716250000 ≤ x → x ≤ 717499998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact LeanLab.DtRS1998.Certificate294.offset_window
    (x0 := 716250000) (x1 := 717499998) (lo := 716250189) (W := 1649349)
    (Ds := offsets) (by norm_num)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (fun d hd => by have hb := offset_bounds d hd; omega)
    (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))

/-- Window 7 of 8 of cover_chunk71: every even offset from 717500000 through 718749998
has a prime small complement in the banded list. -/
theorem cover_chunk71_w7 : ∀ x : ℕ, 717500000 ≤ x → x ≤ 718749998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact LeanLab.DtRS1998.Certificate294.offset_window
    (x0 := 717500000) (x1 := 718749998) (lo := 717500189) (W := 1649349)
    (Ds := offsets) (by norm_num)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (fun d hd => by have hb := offset_bounds d hd; omega)
    (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))

/-- Window 8 of 8 of cover_chunk71: every even offset from 718750000 through 719999998
has a prime small complement in the banded list. -/
theorem cover_chunk71_w8 : ∀ x : ℕ, 718750000 ≤ x → x ≤ 719999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact LeanLab.DtRS1998.Certificate294.offset_window
    (x0 := 718750000) (x1 := 719999998) (lo := 718750189) (W := 1649349)
    (Ds := offsets) (by norm_num)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (fun d hd => by have hb := offset_bounds d hd; omega)
    (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))

/-- Assembly of the eight windows, character for character the statement of
cover_chunk71: every even offset from 710000000 through 719999998 has a prime small
complement in the banded list. -/
theorem cover_chunk71_F7974 : ∀ x : ℕ, 710000000 ≤ x → x ≤ 719999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hlo hhi he
  have hcases : (710000000 ≤ x ∧ x ≤ 711249998) ∨
      (711250000 ≤ x ∧ x ≤ 712499998) ∨
      (712500000 ≤ x ∧ x ≤ 713749998) ∨
      (713750000 ≤ x ∧ x ≤ 714999998) ∨
      (715000000 ≤ x ∧ x ≤ 716249998) ∨
      (716250000 ≤ x ∧ x ≤ 717499998) ∨
      (717500000 ≤ x ∧ x ≤ 718749998) ∨
      (718750000 ≤ x ∧ x ≤ 719999998) := by
    omega
  rcases hcases with h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8
  · exact cover_chunk71_w1 x h1.1 h1.2 he
  · exact cover_chunk71_w2 x h2.1 h2.2 he
  · exact cover_chunk71_w3 x h3.1 h3.2 he
  · exact cover_chunk71_w4 x h4.1 h4.2 he
  · exact cover_chunk71_w5 x h5.1 h5.2 he
  · exact cover_chunk71_w6 x h6.1 h6.2 he
  · exact cover_chunk71_w7 x h7.1 h7.2 he
  · exact cover_chunk71_w8 x h8.1 h8.2 he

/-- Window 1 of 8 of cover_chunk72: every even offset from 720000000 through 721249998
has a prime small complement in the banded list. -/
theorem cover_chunk72_w1 : ∀ x : ℕ, 720000000 ≤ x → x ≤ 721249998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact LeanLab.DtRS1998.Certificate294.offset_window
    (x0 := 720000000) (x1 := 721249998) (lo := 720000189) (W := 1649349)
    (Ds := offsets) (by norm_num)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (fun d hd => by have hb := offset_bounds d hd; omega)
    (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))

/-- Window 2 of 8 of cover_chunk72: every even offset from 721250000 through 722499998
has a prime small complement in the banded list. -/
theorem cover_chunk72_w2 : ∀ x : ℕ, 721250000 ≤ x → x ≤ 722499998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact LeanLab.DtRS1998.Certificate294.offset_window
    (x0 := 721250000) (x1 := 722499998) (lo := 721250189) (W := 1649349)
    (Ds := offsets) (by norm_num)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (fun d hd => by have hb := offset_bounds d hd; omega)
    (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))

/-- Window 3 of 8 of cover_chunk72: every even offset from 722500000 through 723749998
has a prime small complement in the banded list. -/
theorem cover_chunk72_w3 : ∀ x : ℕ, 722500000 ≤ x → x ≤ 723749998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact LeanLab.DtRS1998.Certificate294.offset_window
    (x0 := 722500000) (x1 := 723749998) (lo := 722500189) (W := 1649349)
    (Ds := offsets) (by norm_num)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (fun d hd => by have hb := offset_bounds d hd; omega)
    (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))

/-- Window 4 of 8 of cover_chunk72: every even offset from 723750000 through 724999998
has a prime small complement in the banded list. -/
theorem cover_chunk72_w4 : ∀ x : ℕ, 723750000 ≤ x → x ≤ 724999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact LeanLab.DtRS1998.Certificate294.offset_window
    (x0 := 723750000) (x1 := 724999998) (lo := 723750189) (W := 1649349)
    (Ds := offsets) (by norm_num)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (fun d hd => by have hb := offset_bounds d hd; omega)
    (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))

/-- Window 5 of 8 of cover_chunk72: every even offset from 725000000 through 726249998
has a prime small complement in the banded list. -/
theorem cover_chunk72_w5 : ∀ x : ℕ, 725000000 ≤ x → x ≤ 726249998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact LeanLab.DtRS1998.Certificate294.offset_window
    (x0 := 725000000) (x1 := 726249998) (lo := 725000189) (W := 1649349)
    (Ds := offsets) (by norm_num)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (fun d hd => by have hb := offset_bounds d hd; omega)
    (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))

/-- Window 6 of 8 of cover_chunk72: every even offset from 726250000 through 727499998
has a prime small complement in the banded list. -/
theorem cover_chunk72_w6 : ∀ x : ℕ, 726250000 ≤ x → x ≤ 727499998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact LeanLab.DtRS1998.Certificate294.offset_window
    (x0 := 726250000) (x1 := 727499998) (lo := 726250189) (W := 1649349)
    (Ds := offsets) (by norm_num)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (fun d hd => by have hb := offset_bounds d hd; omega)
    (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))

/-- Window 7 of 8 of cover_chunk72: every even offset from 727500000 through 728749998
has a prime small complement in the banded list. -/
theorem cover_chunk72_w7 : ∀ x : ℕ, 727500000 ≤ x → x ≤ 728749998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact LeanLab.DtRS1998.Certificate294.offset_window
    (x0 := 727500000) (x1 := 728749998) (lo := 727500189) (W := 1649349)
    (Ds := offsets) (by norm_num)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (fun d hd => by have hb := offset_bounds d hd; omega)
    (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))

/-- Window 8 of 8 of cover_chunk72: every even offset from 728750000 through 729999998
has a prime small complement in the banded list. -/
theorem cover_chunk72_w8 : ∀ x : ℕ, 728750000 ≤ x → x ≤ 729999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact LeanLab.DtRS1998.Certificate294.offset_window
    (x0 := 728750000) (x1 := 729999998) (lo := 728750189) (W := 1649349)
    (Ds := offsets) (by norm_num)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (fun d hd => by have hb := offset_bounds d hd; omega)
    (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))

/-- Assembly of the eight windows, character for character the statement of
cover_chunk72: every even offset from 720000000 through 729999998 has a prime small
complement in the banded list. -/
theorem cover_chunk72_F7974 : ∀ x : ℕ, 720000000 ≤ x → x ≤ 729999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hlo hhi he
  have hcases : (720000000 ≤ x ∧ x ≤ 721249998) ∨
      (721250000 ≤ x ∧ x ≤ 722499998) ∨
      (722500000 ≤ x ∧ x ≤ 723749998) ∨
      (723750000 ≤ x ∧ x ≤ 724999998) ∨
      (725000000 ≤ x ∧ x ≤ 726249998) ∨
      (726250000 ≤ x ∧ x ≤ 727499998) ∨
      (727500000 ≤ x ∧ x ≤ 728749998) ∨
      (728750000 ≤ x ∧ x ≤ 729999998) := by
    omega
  rcases hcases with h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8
  · exact cover_chunk72_w1 x h1.1 h1.2 he
  · exact cover_chunk72_w2 x h2.1 h2.2 he
  · exact cover_chunk72_w3 x h3.1 h3.2 he
  · exact cover_chunk72_w4 x h4.1 h4.2 he
  · exact cover_chunk72_w5 x h5.1 h5.2 he
  · exact cover_chunk72_w6 x h6.1 h6.2 he
  · exact cover_chunk72_w7 x h7.1 h7.2 he
  · exact cover_chunk72_w8 x h8.1 h8.2 he

/-- Window 1 of 8 of cover_chunk73: every even offset from 730000000 through 731249998
has a prime small complement in the banded list. -/
theorem cover_chunk73_w1 : ∀ x : ℕ, 730000000 ≤ x → x ≤ 731249998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact LeanLab.DtRS1998.Certificate294.offset_window
    (x0 := 730000000) (x1 := 731249998) (lo := 730000189) (W := 1649349)
    (Ds := offsets) (by norm_num)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (fun d hd => by have hb := offset_bounds d hd; omega)
    (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))

/-- Window 2 of 8 of cover_chunk73: every even offset from 731250000 through 732499998
has a prime small complement in the banded list. -/
theorem cover_chunk73_w2 : ∀ x : ℕ, 731250000 ≤ x → x ≤ 732499998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact LeanLab.DtRS1998.Certificate294.offset_window
    (x0 := 731250000) (x1 := 732499998) (lo := 731250189) (W := 1649349)
    (Ds := offsets) (by norm_num)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (fun d hd => by have hb := offset_bounds d hd; omega)
    (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))

/-- Window 3 of 8 of cover_chunk73: every even offset from 732500000 through 733749998
has a prime small complement in the banded list. -/
theorem cover_chunk73_w3 : ∀ x : ℕ, 732500000 ≤ x → x ≤ 733749998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact LeanLab.DtRS1998.Certificate294.offset_window
    (x0 := 732500000) (x1 := 733749998) (lo := 732500189) (W := 1649349)
    (Ds := offsets) (by norm_num)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (fun d hd => by have hb := offset_bounds d hd; omega)
    (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))

/-- Window 4 of 8 of cover_chunk73: every even offset from 733750000 through 734999998
has a prime small complement in the banded list. -/
theorem cover_chunk73_w4 : ∀ x : ℕ, 733750000 ≤ x → x ≤ 734999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact LeanLab.DtRS1998.Certificate294.offset_window
    (x0 := 733750000) (x1 := 734999998) (lo := 733750189) (W := 1649349)
    (Ds := offsets) (by norm_num)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (fun d hd => by have hb := offset_bounds d hd; omega)
    (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))

/-- Window 5 of 8 of cover_chunk73: every even offset from 735000000 through 736249998
has a prime small complement in the banded list. -/
theorem cover_chunk73_w5 : ∀ x : ℕ, 735000000 ≤ x → x ≤ 736249998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact LeanLab.DtRS1998.Certificate294.offset_window
    (x0 := 735000000) (x1 := 736249998) (lo := 735000189) (W := 1649349)
    (Ds := offsets) (by norm_num)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (fun d hd => by have hb := offset_bounds d hd; omega)
    (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))

/-- Window 6 of 8 of cover_chunk73: every even offset from 736250000 through 737499998
has a prime small complement in the banded list. -/
theorem cover_chunk73_w6 : ∀ x : ℕ, 736250000 ≤ x → x ≤ 737499998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact LeanLab.DtRS1998.Certificate294.offset_window
    (x0 := 736250000) (x1 := 737499998) (lo := 736250189) (W := 1649349)
    (Ds := offsets) (by norm_num)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (fun d hd => by have hb := offset_bounds d hd; omega)
    (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))

/-- Window 7 of 8 of cover_chunk73: every even offset from 737500000 through 738749998
has a prime small complement in the banded list. -/
theorem cover_chunk73_w7 : ∀ x : ℕ, 737500000 ≤ x → x ≤ 738749998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact LeanLab.DtRS1998.Certificate294.offset_window
    (x0 := 737500000) (x1 := 738749998) (lo := 737500189) (W := 1649349)
    (Ds := offsets) (by norm_num)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (fun d hd => by have hb := offset_bounds d hd; omega)
    (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))

/-- Window 8 of 8 of cover_chunk73: every even offset from 738750000 through 739999998
has a prime small complement in the banded list. -/
theorem cover_chunk73_w8 : ∀ x : ℕ, 738750000 ≤ x → x ≤ 739999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact LeanLab.DtRS1998.Certificate294.offset_window
    (x0 := 738750000) (x1 := 739999998) (lo := 738750189) (W := 1649349)
    (Ds := offsets) (by norm_num)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (fun d hd => by have hb := offset_bounds d hd; omega)
    (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))

/-- Assembly of the eight windows, character for character the statement of
cover_chunk73: every even offset from 730000000 through 739999998 has a prime small
complement in the banded list. -/
theorem cover_chunk73_F7974 : ∀ x : ℕ, 730000000 ≤ x → x ≤ 739999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hlo hhi he
  have hcases : (730000000 ≤ x ∧ x ≤ 731249998) ∨
      (731250000 ≤ x ∧ x ≤ 732499998) ∨
      (732500000 ≤ x ∧ x ≤ 733749998) ∨
      (733750000 ≤ x ∧ x ≤ 734999998) ∨
      (735000000 ≤ x ∧ x ≤ 736249998) ∨
      (736250000 ≤ x ∧ x ≤ 737499998) ∨
      (737500000 ≤ x ∧ x ≤ 738749998) ∨
      (738750000 ≤ x ∧ x ≤ 739999998) := by
    omega
  rcases hcases with h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8
  · exact cover_chunk73_w1 x h1.1 h1.2 he
  · exact cover_chunk73_w2 x h2.1 h2.2 he
  · exact cover_chunk73_w3 x h3.1 h3.2 he
  · exact cover_chunk73_w4 x h4.1 h4.2 he
  · exact cover_chunk73_w5 x h5.1 h5.2 he
  · exact cover_chunk73_w6 x h6.1 h6.2 he
  · exact cover_chunk73_w7 x h7.1 h7.2 he
  · exact cover_chunk73_w8 x h8.1 h8.2 he

/-- Window 1 of 8 of cover_chunk74: every even offset from 740000000 through 741249998
has a prime small complement in the banded list. -/
theorem cover_chunk74_w1 : ∀ x : ℕ, 740000000 ≤ x → x ≤ 741249998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact LeanLab.DtRS1998.Certificate294.offset_window
    (x0 := 740000000) (x1 := 741249998) (lo := 740000189) (W := 1649349)
    (Ds := offsets) (by norm_num)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (fun d hd => by have hb := offset_bounds d hd; omega)
    (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))

/-- Window 2 of 8 of cover_chunk74: every even offset from 741250000 through 742499998
has a prime small complement in the banded list. -/
theorem cover_chunk74_w2 : ∀ x : ℕ, 741250000 ≤ x → x ≤ 742499998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact LeanLab.DtRS1998.Certificate294.offset_window
    (x0 := 741250000) (x1 := 742499998) (lo := 741250189) (W := 1649349)
    (Ds := offsets) (by norm_num)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (fun d hd => by have hb := offset_bounds d hd; omega)
    (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))

/-- Window 3 of 8 of cover_chunk74: every even offset from 742500000 through 743749998
has a prime small complement in the banded list. -/
theorem cover_chunk74_w3 : ∀ x : ℕ, 742500000 ≤ x → x ≤ 743749998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact LeanLab.DtRS1998.Certificate294.offset_window
    (x0 := 742500000) (x1 := 743749998) (lo := 742500189) (W := 1649349)
    (Ds := offsets) (by norm_num)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (fun d hd => by have hb := offset_bounds d hd; omega)
    (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))

/-- Window 4 of 8 of cover_chunk74: every even offset from 743750000 through 744999998
has a prime small complement in the banded list. -/
theorem cover_chunk74_w4 : ∀ x : ℕ, 743750000 ≤ x → x ≤ 744999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact LeanLab.DtRS1998.Certificate294.offset_window
    (x0 := 743750000) (x1 := 744999998) (lo := 743750189) (W := 1649349)
    (Ds := offsets) (by norm_num)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (fun d hd => by have hb := offset_bounds d hd; omega)
    (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))

/-- Window 5 of 8 of cover_chunk74: every even offset from 745000000 through 746249998
has a prime small complement in the banded list. -/
theorem cover_chunk74_w5 : ∀ x : ℕ, 745000000 ≤ x → x ≤ 746249998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact LeanLab.DtRS1998.Certificate294.offset_window
    (x0 := 745000000) (x1 := 746249998) (lo := 745000189) (W := 1649349)
    (Ds := offsets) (by norm_num)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (fun d hd => by have hb := offset_bounds d hd; omega)
    (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))

/-- Window 6 of 8 of cover_chunk74: every even offset from 746250000 through 747499998
has a prime small complement in the banded list. -/
theorem cover_chunk74_w6 : ∀ x : ℕ, 746250000 ≤ x → x ≤ 747499998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact LeanLab.DtRS1998.Certificate294.offset_window
    (x0 := 746250000) (x1 := 747499998) (lo := 746250189) (W := 1649349)
    (Ds := offsets) (by norm_num)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (fun d hd => by have hb := offset_bounds d hd; omega)
    (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))

/-- Window 7 of 8 of cover_chunk74: every even offset from 747500000 through 748749998
has a prime small complement in the banded list. -/
theorem cover_chunk74_w7 : ∀ x : ℕ, 747500000 ≤ x → x ≤ 748749998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact LeanLab.DtRS1998.Certificate294.offset_window
    (x0 := 747500000) (x1 := 748749998) (lo := 747500189) (W := 1649349)
    (Ds := offsets) (by norm_num)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (fun d hd => by have hb := offset_bounds d hd; omega)
    (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))

/-- Window 8 of 8 of cover_chunk74: every even offset from 748750000 through 749999998
has a prime small complement in the banded list. -/
theorem cover_chunk74_w8 : ∀ x : ℕ, 748750000 ≤ x → x ≤ 749999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact LeanLab.DtRS1998.Certificate294.offset_window
    (x0 := 748750000) (x1 := 749999998) (lo := 748750189) (W := 1649349)
    (Ds := offsets) (by norm_num)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (fun d hd => by have hb := offset_bounds d hd; omega)
    (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))

/-- Assembly of the eight windows, character for character the statement of
cover_chunk74: every even offset from 740000000 through 749999998 has a prime small
complement in the banded list. -/
theorem cover_chunk74_F7974 : ∀ x : ℕ, 740000000 ≤ x → x ≤ 749999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hlo hhi he
  have hcases : (740000000 ≤ x ∧ x ≤ 741249998) ∨
      (741250000 ≤ x ∧ x ≤ 742499998) ∨
      (742500000 ≤ x ∧ x ≤ 743749998) ∨
      (743750000 ≤ x ∧ x ≤ 744999998) ∨
      (745000000 ≤ x ∧ x ≤ 746249998) ∨
      (746250000 ≤ x ∧ x ≤ 747499998) ∨
      (747500000 ≤ x ∧ x ≤ 748749998) ∨
      (748750000 ≤ x ∧ x ≤ 749999998) := by
    omega
  rcases hcases with h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8
  · exact cover_chunk74_w1 x h1.1 h1.2 he
  · exact cover_chunk74_w2 x h2.1 h2.2 he
  · exact cover_chunk74_w3 x h3.1 h3.2 he
  · exact cover_chunk74_w4 x h4.1 h4.2 he
  · exact cover_chunk74_w5 x h5.1 h5.2 he
  · exact cover_chunk74_w6 x h6.1 h6.2 he
  · exact cover_chunk74_w7 x h7.1 h7.2 he
  · exact cover_chunk74_w8 x h8.1 h8.2 he

/-- Window 1 of 8 of cover_chunk75: every even offset from 750000000 through 751249998
has a prime small complement in the banded list. -/
theorem cover_chunk75_w1 : ∀ x : ℕ, 750000000 ≤ x → x ≤ 751249998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact LeanLab.DtRS1998.Certificate294.offset_window
    (x0 := 750000000) (x1 := 751249998) (lo := 750000189) (W := 1649349)
    (Ds := offsets) (by norm_num)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (fun d hd => by have hb := offset_bounds d hd; omega)
    (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))

/-- Window 2 of 8 of cover_chunk75: every even offset from 751250000 through 752499998
has a prime small complement in the banded list. -/
theorem cover_chunk75_w2 : ∀ x : ℕ, 751250000 ≤ x → x ≤ 752499998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact LeanLab.DtRS1998.Certificate294.offset_window
    (x0 := 751250000) (x1 := 752499998) (lo := 751250189) (W := 1649349)
    (Ds := offsets) (by norm_num)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (fun d hd => by have hb := offset_bounds d hd; omega)
    (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))

/-- Window 3 of 8 of cover_chunk75: every even offset from 752500000 through 753749998
has a prime small complement in the banded list. -/
theorem cover_chunk75_w3 : ∀ x : ℕ, 752500000 ≤ x → x ≤ 753749998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact LeanLab.DtRS1998.Certificate294.offset_window
    (x0 := 752500000) (x1 := 753749998) (lo := 752500189) (W := 1649349)
    (Ds := offsets) (by norm_num)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (fun d hd => by have hb := offset_bounds d hd; omega)
    (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))

/-- Window 4 of 8 of cover_chunk75: every even offset from 753750000 through 754999998
has a prime small complement in the banded list. -/
theorem cover_chunk75_w4 : ∀ x : ℕ, 753750000 ≤ x → x ≤ 754999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact LeanLab.DtRS1998.Certificate294.offset_window
    (x0 := 753750000) (x1 := 754999998) (lo := 753750189) (W := 1649349)
    (Ds := offsets) (by norm_num)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (fun d hd => by have hb := offset_bounds d hd; omega)
    (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))

/-- Window 5 of 8 of cover_chunk75: every even offset from 755000000 through 756249998
has a prime small complement in the banded list. -/
theorem cover_chunk75_w5 : ∀ x : ℕ, 755000000 ≤ x → x ≤ 756249998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact LeanLab.DtRS1998.Certificate294.offset_window
    (x0 := 755000000) (x1 := 756249998) (lo := 755000189) (W := 1649349)
    (Ds := offsets) (by norm_num)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (fun d hd => by have hb := offset_bounds d hd; omega)
    (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))

/-- Window 6 of 8 of cover_chunk75: every even offset from 756250000 through 757499998
has a prime small complement in the banded list. -/
theorem cover_chunk75_w6 : ∀ x : ℕ, 756250000 ≤ x → x ≤ 757499998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact LeanLab.DtRS1998.Certificate294.offset_window
    (x0 := 756250000) (x1 := 757499998) (lo := 756250189) (W := 1649349)
    (Ds := offsets) (by norm_num)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (fun d hd => by have hb := offset_bounds d hd; omega)
    (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))

/-- Window 7 of 8 of cover_chunk75: every even offset from 757500000 through 758749998
has a prime small complement in the banded list. -/
theorem cover_chunk75_w7 : ∀ x : ℕ, 757500000 ≤ x → x ≤ 758749998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact LeanLab.DtRS1998.Certificate294.offset_window
    (x0 := 757500000) (x1 := 758749998) (lo := 757500189) (W := 1649349)
    (Ds := offsets) (by norm_num)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (fun d hd => by have hb := offset_bounds d hd; omega)
    (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))

/-- Window 8 of 8 of cover_chunk75: every even offset from 758750000 through 759999998
has a prime small complement in the banded list. -/
theorem cover_chunk75_w8 : ∀ x : ℕ, 758750000 ≤ x → x ≤ 759999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact LeanLab.DtRS1998.Certificate294.offset_window
    (x0 := 758750000) (x1 := 759999998) (lo := 758750189) (W := 1649349)
    (Ds := offsets) (by norm_num)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (fun d hd => by have hb := offset_bounds d hd; omega)
    (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))

/-- Assembly of the eight windows, character for character the statement of
cover_chunk75: every even offset from 750000000 through 759999998 has a prime small
complement in the banded list. -/
theorem cover_chunk75_F7974 : ∀ x : ℕ, 750000000 ≤ x → x ≤ 759999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hlo hhi he
  have hcases : (750000000 ≤ x ∧ x ≤ 751249998) ∨
      (751250000 ≤ x ∧ x ≤ 752499998) ∨
      (752500000 ≤ x ∧ x ≤ 753749998) ∨
      (753750000 ≤ x ∧ x ≤ 754999998) ∨
      (755000000 ≤ x ∧ x ≤ 756249998) ∨
      (756250000 ≤ x ∧ x ≤ 757499998) ∨
      (757500000 ≤ x ∧ x ≤ 758749998) ∨
      (758750000 ≤ x ∧ x ≤ 759999998) := by
    omega
  rcases hcases with h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8
  · exact cover_chunk75_w1 x h1.1 h1.2 he
  · exact cover_chunk75_w2 x h2.1 h2.2 he
  · exact cover_chunk75_w3 x h3.1 h3.2 he
  · exact cover_chunk75_w4 x h4.1 h4.2 he
  · exact cover_chunk75_w5 x h5.1 h5.2 he
  · exact cover_chunk75_w6 x h6.1 h6.2 he
  · exact cover_chunk75_w7 x h7.1 h7.2 he
  · exact cover_chunk75_w8 x h8.1 h8.2 he

/-- Window 1 of 8 of cover_chunk76: every even offset from 760000000 through 761249998
has a prime small complement in the banded list. -/
theorem cover_chunk76_w1 : ∀ x : ℕ, 760000000 ≤ x → x ≤ 761249998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact LeanLab.DtRS1998.Certificate294.offset_window
    (x0 := 760000000) (x1 := 761249998) (lo := 760000189) (W := 1649349)
    (Ds := offsets) (by norm_num)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (fun d hd => by have hb := offset_bounds d hd; omega)
    (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))

/-- Window 2 of 8 of cover_chunk76: every even offset from 761250000 through 762499998
has a prime small complement in the banded list. -/
theorem cover_chunk76_w2 : ∀ x : ℕ, 761250000 ≤ x → x ≤ 762499998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact LeanLab.DtRS1998.Certificate294.offset_window
    (x0 := 761250000) (x1 := 762499998) (lo := 761250189) (W := 1649349)
    (Ds := offsets) (by norm_num)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (fun d hd => by have hb := offset_bounds d hd; omega)
    (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))

/-- Window 3 of 8 of cover_chunk76: every even offset from 762500000 through 763749998
has a prime small complement in the banded list. -/
theorem cover_chunk76_w3 : ∀ x : ℕ, 762500000 ≤ x → x ≤ 763749998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact LeanLab.DtRS1998.Certificate294.offset_window
    (x0 := 762500000) (x1 := 763749998) (lo := 762500189) (W := 1649349)
    (Ds := offsets) (by norm_num)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (fun d hd => by have hb := offset_bounds d hd; omega)
    (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))

/-- Window 4 of 8 of cover_chunk76: every even offset from 763750000 through 764999998
has a prime small complement in the banded list. -/
theorem cover_chunk76_w4 : ∀ x : ℕ, 763750000 ≤ x → x ≤ 764999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact LeanLab.DtRS1998.Certificate294.offset_window
    (x0 := 763750000) (x1 := 764999998) (lo := 763750189) (W := 1649349)
    (Ds := offsets) (by norm_num)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (fun d hd => by have hb := offset_bounds d hd; omega)
    (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))

/-- Window 5 of 8 of cover_chunk76: every even offset from 765000000 through 766249998
has a prime small complement in the banded list. -/
theorem cover_chunk76_w5 : ∀ x : ℕ, 765000000 ≤ x → x ≤ 766249998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact LeanLab.DtRS1998.Certificate294.offset_window
    (x0 := 765000000) (x1 := 766249998) (lo := 765000189) (W := 1649349)
    (Ds := offsets) (by norm_num)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (fun d hd => by have hb := offset_bounds d hd; omega)
    (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))

/-- Window 6 of 8 of cover_chunk76: every even offset from 766250000 through 767499998
has a prime small complement in the banded list. -/
theorem cover_chunk76_w6 : ∀ x : ℕ, 766250000 ≤ x → x ≤ 767499998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact LeanLab.DtRS1998.Certificate294.offset_window
    (x0 := 766250000) (x1 := 767499998) (lo := 766250189) (W := 1649349)
    (Ds := offsets) (by norm_num)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (fun d hd => by have hb := offset_bounds d hd; omega)
    (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))

/-- Window 7 of 8 of cover_chunk76: every even offset from 767500000 through 768749998
has a prime small complement in the banded list. -/
theorem cover_chunk76_w7 : ∀ x : ℕ, 767500000 ≤ x → x ≤ 768749998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact LeanLab.DtRS1998.Certificate294.offset_window
    (x0 := 767500000) (x1 := 768749998) (lo := 767500189) (W := 1649349)
    (Ds := offsets) (by norm_num)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (fun d hd => by have hb := offset_bounds d hd; omega)
    (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))

/-- Window 8 of 8 of cover_chunk76: every even offset from 768750000 through 769999998
has a prime small complement in the banded list. -/
theorem cover_chunk76_w8 : ∀ x : ℕ, 768750000 ≤ x → x ≤ 769999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact LeanLab.DtRS1998.Certificate294.offset_window
    (x0 := 768750000) (x1 := 769999998) (lo := 768750189) (W := 1649349)
    (Ds := offsets) (by norm_num)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (fun d hd => by have hb := offset_bounds d hd; omega)
    (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))

/-- Assembly of the eight windows, character for character the statement of
cover_chunk76: every even offset from 760000000 through 769999998 has a prime small
complement in the banded list. -/
theorem cover_chunk76_F7974 : ∀ x : ℕ, 760000000 ≤ x → x ≤ 769999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hlo hhi he
  have hcases : (760000000 ≤ x ∧ x ≤ 761249998) ∨
      (761250000 ≤ x ∧ x ≤ 762499998) ∨
      (762500000 ≤ x ∧ x ≤ 763749998) ∨
      (763750000 ≤ x ∧ x ≤ 764999998) ∨
      (765000000 ≤ x ∧ x ≤ 766249998) ∨
      (766250000 ≤ x ∧ x ≤ 767499998) ∨
      (767500000 ≤ x ∧ x ≤ 768749998) ∨
      (768750000 ≤ x ∧ x ≤ 769999998) := by
    omega
  rcases hcases with h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8
  · exact cover_chunk76_w1 x h1.1 h1.2 he
  · exact cover_chunk76_w2 x h2.1 h2.2 he
  · exact cover_chunk76_w3 x h3.1 h3.2 he
  · exact cover_chunk76_w4 x h4.1 h4.2 he
  · exact cover_chunk76_w5 x h5.1 h5.2 he
  · exact cover_chunk76_w6 x h6.1 h6.2 he
  · exact cover_chunk76_w7 x h7.1 h7.2 he
  · exact cover_chunk76_w8 x h8.1 h8.2 he

/-- Window 1 of 8 of cover_chunk77: every even offset from 770000000 through 771249998
has a prime small complement in the banded list. -/
theorem cover_chunk77_w1 : ∀ x : ℕ, 770000000 ≤ x → x ≤ 771249998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact LeanLab.DtRS1998.Certificate294.offset_window
    (x0 := 770000000) (x1 := 771249998) (lo := 770000189) (W := 1649349)
    (Ds := offsets) (by norm_num)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (fun d hd => by have hb := offset_bounds d hd; omega)
    (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))

/-- Window 2 of 8 of cover_chunk77: every even offset from 771250000 through 772499998
has a prime small complement in the banded list. -/
theorem cover_chunk77_w2 : ∀ x : ℕ, 771250000 ≤ x → x ≤ 772499998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact LeanLab.DtRS1998.Certificate294.offset_window
    (x0 := 771250000) (x1 := 772499998) (lo := 771250189) (W := 1649349)
    (Ds := offsets) (by norm_num)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (fun d hd => by have hb := offset_bounds d hd; omega)
    (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))

/-- Window 3 of 8 of cover_chunk77: every even offset from 772500000 through 773749998
has a prime small complement in the banded list. -/
theorem cover_chunk77_w3 : ∀ x : ℕ, 772500000 ≤ x → x ≤ 773749998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact LeanLab.DtRS1998.Certificate294.offset_window
    (x0 := 772500000) (x1 := 773749998) (lo := 772500189) (W := 1649349)
    (Ds := offsets) (by norm_num)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (fun d hd => by have hb := offset_bounds d hd; omega)
    (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))

/-- Window 4 of 8 of cover_chunk77: every even offset from 773750000 through 774999998
has a prime small complement in the banded list. -/
theorem cover_chunk77_w4 : ∀ x : ℕ, 773750000 ≤ x → x ≤ 774999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact LeanLab.DtRS1998.Certificate294.offset_window
    (x0 := 773750000) (x1 := 774999998) (lo := 773750189) (W := 1649349)
    (Ds := offsets) (by norm_num)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (fun d hd => by have hb := offset_bounds d hd; omega)
    (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))

/-- Window 5 of 8 of cover_chunk77: every even offset from 775000000 through 776249998
has a prime small complement in the banded list. -/
theorem cover_chunk77_w5 : ∀ x : ℕ, 775000000 ≤ x → x ≤ 776249998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact LeanLab.DtRS1998.Certificate294.offset_window
    (x0 := 775000000) (x1 := 776249998) (lo := 775000189) (W := 1649349)
    (Ds := offsets) (by norm_num)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (fun d hd => by have hb := offset_bounds d hd; omega)
    (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))

/-- Window 6 of 8 of cover_chunk77: every even offset from 776250000 through 777499998
has a prime small complement in the banded list. -/
theorem cover_chunk77_w6 : ∀ x : ℕ, 776250000 ≤ x → x ≤ 777499998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact LeanLab.DtRS1998.Certificate294.offset_window
    (x0 := 776250000) (x1 := 777499998) (lo := 776250189) (W := 1649349)
    (Ds := offsets) (by norm_num)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (fun d hd => by have hb := offset_bounds d hd; omega)
    (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))

/-- Window 7 of 8 of cover_chunk77: every even offset from 777500000 through 778749998
has a prime small complement in the banded list. -/
theorem cover_chunk77_w7 : ∀ x : ℕ, 777500000 ≤ x → x ≤ 778749998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact LeanLab.DtRS1998.Certificate294.offset_window
    (x0 := 777500000) (x1 := 778749998) (lo := 777500189) (W := 1649349)
    (Ds := offsets) (by norm_num)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (fun d hd => by have hb := offset_bounds d hd; omega)
    (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))

/-- Window 8 of 8 of cover_chunk77: every even offset from 778750000 through 779999998
has a prime small complement in the banded list. -/
theorem cover_chunk77_w8 : ∀ x : ℕ, 778750000 ≤ x → x ≤ 779999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact LeanLab.DtRS1998.Certificate294.offset_window
    (x0 := 778750000) (x1 := 779999998) (lo := 778750189) (W := 1649349)
    (Ds := offsets) (by norm_num)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (fun d hd => by have hb := offset_bounds d hd; omega)
    (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))

/-- Assembly of the eight windows, character for character the statement of
cover_chunk77: every even offset from 770000000 through 779999998 has a prime small
complement in the banded list. -/
theorem cover_chunk77_F7974 : ∀ x : ℕ, 770000000 ≤ x → x ≤ 779999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hlo hhi he
  have hcases : (770000000 ≤ x ∧ x ≤ 771249998) ∨
      (771250000 ≤ x ∧ x ≤ 772499998) ∨
      (772500000 ≤ x ∧ x ≤ 773749998) ∨
      (773750000 ≤ x ∧ x ≤ 774999998) ∨
      (775000000 ≤ x ∧ x ≤ 776249998) ∨
      (776250000 ≤ x ∧ x ≤ 777499998) ∨
      (777500000 ≤ x ∧ x ≤ 778749998) ∨
      (778750000 ≤ x ∧ x ≤ 779999998) := by
    omega
  rcases hcases with h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8
  · exact cover_chunk77_w1 x h1.1 h1.2 he
  · exact cover_chunk77_w2 x h2.1 h2.2 he
  · exact cover_chunk77_w3 x h3.1 h3.2 he
  · exact cover_chunk77_w4 x h4.1 h4.2 he
  · exact cover_chunk77_w5 x h5.1 h5.2 he
  · exact cover_chunk77_w6 x h6.1 h6.2 he
  · exact cover_chunk77_w7 x h7.1 h7.2 he
  · exact cover_chunk77_w8 x h8.1 h8.2 he

/-- Window 1 of 8 of cover_chunk78: every even offset from 780000000 through 781249998
has a prime small complement in the banded list. -/
theorem cover_chunk78_w1 : ∀ x : ℕ, 780000000 ≤ x → x ≤ 781249998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact LeanLab.DtRS1998.Certificate294.offset_window
    (x0 := 780000000) (x1 := 781249998) (lo := 780000189) (W := 1649349)
    (Ds := offsets) (by norm_num)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (fun d hd => by have hb := offset_bounds d hd; omega)
    (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))

/-- Window 2 of 8 of cover_chunk78: every even offset from 781250000 through 782499998
has a prime small complement in the banded list. -/
theorem cover_chunk78_w2 : ∀ x : ℕ, 781250000 ≤ x → x ≤ 782499998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact LeanLab.DtRS1998.Certificate294.offset_window
    (x0 := 781250000) (x1 := 782499998) (lo := 781250189) (W := 1649349)
    (Ds := offsets) (by norm_num)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (fun d hd => by have hb := offset_bounds d hd; omega)
    (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))

/-- Window 3 of 8 of cover_chunk78: every even offset from 782500000 through 783749998
has a prime small complement in the banded list. -/
theorem cover_chunk78_w3 : ∀ x : ℕ, 782500000 ≤ x → x ≤ 783749998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact LeanLab.DtRS1998.Certificate294.offset_window
    (x0 := 782500000) (x1 := 783749998) (lo := 782500189) (W := 1649349)
    (Ds := offsets) (by norm_num)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (fun d hd => by have hb := offset_bounds d hd; omega)
    (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))

/-- Window 4 of 8 of cover_chunk78: every even offset from 783750000 through 784999998
has a prime small complement in the banded list. -/
theorem cover_chunk78_w4 : ∀ x : ℕ, 783750000 ≤ x → x ≤ 784999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact LeanLab.DtRS1998.Certificate294.offset_window
    (x0 := 783750000) (x1 := 784999998) (lo := 783750189) (W := 1649349)
    (Ds := offsets) (by norm_num)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (fun d hd => by have hb := offset_bounds d hd; omega)
    (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))

/-- Window 5 of 8 of cover_chunk78: every even offset from 785000000 through 786249998
has a prime small complement in the banded list. -/
theorem cover_chunk78_w5 : ∀ x : ℕ, 785000000 ≤ x → x ≤ 786249998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact LeanLab.DtRS1998.Certificate294.offset_window
    (x0 := 785000000) (x1 := 786249998) (lo := 785000189) (W := 1649349)
    (Ds := offsets) (by norm_num)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (fun d hd => by have hb := offset_bounds d hd; omega)
    (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))

/-- Window 6 of 8 of cover_chunk78: every even offset from 786250000 through 787499998
has a prime small complement in the banded list. -/
theorem cover_chunk78_w6 : ∀ x : ℕ, 786250000 ≤ x → x ≤ 787499998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact LeanLab.DtRS1998.Certificate294.offset_window
    (x0 := 786250000) (x1 := 787499998) (lo := 786250189) (W := 1649349)
    (Ds := offsets) (by norm_num)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (fun d hd => by have hb := offset_bounds d hd; omega)
    (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))

/-- Window 7 of 8 of cover_chunk78: every even offset from 787500000 through 788749998
has a prime small complement in the banded list. -/
theorem cover_chunk78_w7 : ∀ x : ℕ, 787500000 ≤ x → x ≤ 788749998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact LeanLab.DtRS1998.Certificate294.offset_window
    (x0 := 787500000) (x1 := 788749998) (lo := 787500189) (W := 1649349)
    (Ds := offsets) (by norm_num)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (fun d hd => by have hb := offset_bounds d hd; omega)
    (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))

/-- Window 8 of 8 of cover_chunk78: every even offset from 788750000 through 789999998
has a prime small complement in the banded list. -/
theorem cover_chunk78_w8 : ∀ x : ℕ, 788750000 ≤ x → x ≤ 789999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact LeanLab.DtRS1998.Certificate294.offset_window
    (x0 := 788750000) (x1 := 789999998) (lo := 788750189) (W := 1649349)
    (Ds := offsets) (by norm_num)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (fun d hd => by have hb := offset_bounds d hd; omega)
    (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))

/-- Assembly of the eight windows, character for character the statement of
cover_chunk78: every even offset from 780000000 through 789999998 has a prime small
complement in the banded list. -/
theorem cover_chunk78_F7974 : ∀ x : ℕ, 780000000 ≤ x → x ≤ 789999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hlo hhi he
  have hcases : (780000000 ≤ x ∧ x ≤ 781249998) ∨
      (781250000 ≤ x ∧ x ≤ 782499998) ∨
      (782500000 ≤ x ∧ x ≤ 783749998) ∨
      (783750000 ≤ x ∧ x ≤ 784999998) ∨
      (785000000 ≤ x ∧ x ≤ 786249998) ∨
      (786250000 ≤ x ∧ x ≤ 787499998) ∨
      (787500000 ≤ x ∧ x ≤ 788749998) ∨
      (788750000 ≤ x ∧ x ≤ 789999998) := by
    omega
  rcases hcases with h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8
  · exact cover_chunk78_w1 x h1.1 h1.2 he
  · exact cover_chunk78_w2 x h2.1 h2.2 he
  · exact cover_chunk78_w3 x h3.1 h3.2 he
  · exact cover_chunk78_w4 x h4.1 h4.2 he
  · exact cover_chunk78_w5 x h5.1 h5.2 he
  · exact cover_chunk78_w6 x h6.1 h6.2 he
  · exact cover_chunk78_w7 x h7.1 h7.2 he
  · exact cover_chunk78_w8 x h8.1 h8.2 he

/-- Window 1 of 8 of cover_chunk79: every even offset from 790000000 through 791249998
has a prime small complement in the banded list. -/
theorem cover_chunk79_w1 : ∀ x : ℕ, 790000000 ≤ x → x ≤ 791249998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact LeanLab.DtRS1998.Certificate294.offset_window
    (x0 := 790000000) (x1 := 791249998) (lo := 790000189) (W := 1649349)
    (Ds := offsets) (by norm_num)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (fun d hd => by have hb := offset_bounds d hd; omega)
    (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))

/-- Window 2 of 8 of cover_chunk79: every even offset from 791250000 through 792499998
has a prime small complement in the banded list. -/
theorem cover_chunk79_w2 : ∀ x : ℕ, 791250000 ≤ x → x ≤ 792499998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact LeanLab.DtRS1998.Certificate294.offset_window
    (x0 := 791250000) (x1 := 792499998) (lo := 791250189) (W := 1649349)
    (Ds := offsets) (by norm_num)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (fun d hd => by have hb := offset_bounds d hd; omega)
    (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))

/-- Window 3 of 8 of cover_chunk79: every even offset from 792500000 through 793749998
has a prime small complement in the banded list. -/
theorem cover_chunk79_w3 : ∀ x : ℕ, 792500000 ≤ x → x ≤ 793749998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact LeanLab.DtRS1998.Certificate294.offset_window
    (x0 := 792500000) (x1 := 793749998) (lo := 792500189) (W := 1649349)
    (Ds := offsets) (by norm_num)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (fun d hd => by have hb := offset_bounds d hd; omega)
    (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))

/-- Window 4 of 8 of cover_chunk79: every even offset from 793750000 through 794999998
has a prime small complement in the banded list. -/
theorem cover_chunk79_w4 : ∀ x : ℕ, 793750000 ≤ x → x ≤ 794999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact LeanLab.DtRS1998.Certificate294.offset_window
    (x0 := 793750000) (x1 := 794999998) (lo := 793750189) (W := 1649349)
    (Ds := offsets) (by norm_num)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (fun d hd => by have hb := offset_bounds d hd; omega)
    (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))

/-- Window 5 of 8 of cover_chunk79: every even offset from 795000000 through 796249998
has a prime small complement in the banded list. -/
theorem cover_chunk79_w5 : ∀ x : ℕ, 795000000 ≤ x → x ≤ 796249998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact LeanLab.DtRS1998.Certificate294.offset_window
    (x0 := 795000000) (x1 := 796249998) (lo := 795000189) (W := 1649349)
    (Ds := offsets) (by norm_num)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (fun d hd => by have hb := offset_bounds d hd; omega)
    (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))

/-- Window 6 of 8 of cover_chunk79: every even offset from 796250000 through 797499998
has a prime small complement in the banded list. -/
theorem cover_chunk79_w6 : ∀ x : ℕ, 796250000 ≤ x → x ≤ 797499998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact LeanLab.DtRS1998.Certificate294.offset_window
    (x0 := 796250000) (x1 := 797499998) (lo := 796250189) (W := 1649349)
    (Ds := offsets) (by norm_num)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (fun d hd => by have hb := offset_bounds d hd; omega)
    (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))

/-- Window 7 of 8 of cover_chunk79: every even offset from 797500000 through 798749998
has a prime small complement in the banded list. -/
theorem cover_chunk79_w7 : ∀ x : ℕ, 797500000 ≤ x → x ≤ 798749998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact LeanLab.DtRS1998.Certificate294.offset_window
    (x0 := 797500000) (x1 := 798749998) (lo := 797500189) (W := 1649349)
    (Ds := offsets) (by norm_num)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (fun d hd => by have hb := offset_bounds d hd; omega)
    (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))

/-- Window 8 of 8 of cover_chunk79: every even offset from 798750000 through 799999998
has a prime small complement in the banded list. -/
theorem cover_chunk79_w8 : ∀ x : ℕ, 798750000 ≤ x → x ≤ 799999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact LeanLab.DtRS1998.Certificate294.offset_window
    (x0 := 798750000) (x1 := 799999998) (lo := 798750189) (W := 1649349)
    (Ds := offsets) (by norm_num)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (fun d hd => by have hb := offset_bounds d hd; omega)
    (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))

/-- Assembly of the eight windows, character for character the statement of
cover_chunk79: every even offset from 790000000 through 799999998 has a prime small
complement in the banded list. -/
theorem cover_chunk79_F7974 : ∀ x : ℕ, 790000000 ≤ x → x ≤ 799999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hlo hhi he
  have hcases : (790000000 ≤ x ∧ x ≤ 791249998) ∨
      (791250000 ≤ x ∧ x ≤ 792499998) ∨
      (792500000 ≤ x ∧ x ≤ 793749998) ∨
      (793750000 ≤ x ∧ x ≤ 794999998) ∨
      (795000000 ≤ x ∧ x ≤ 796249998) ∨
      (796250000 ≤ x ∧ x ≤ 797499998) ∨
      (797500000 ≤ x ∧ x ≤ 798749998) ∨
      (798750000 ≤ x ∧ x ≤ 799999998) := by
    omega
  rcases hcases with h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8
  · exact cover_chunk79_w1 x h1.1 h1.2 he
  · exact cover_chunk79_w2 x h2.1 h2.2 he
  · exact cover_chunk79_w3 x h3.1 h3.2 he
  · exact cover_chunk79_w4 x h4.1 h4.2 he
  · exact cover_chunk79_w5 x h5.1 h5.2 he
  · exact cover_chunk79_w6 x h6.1 h6.2 he
  · exact cover_chunk79_w7 x h7.1 h7.2 he
  · exact cover_chunk79_w8 x h8.1 h8.2 he

/-- Window 1 of 8 of cover_chunk80: every even offset from 800000000 through 801249998
has a prime small complement in the banded list. -/
theorem cover_chunk80_w1 : ∀ x : ℕ, 800000000 ≤ x → x ≤ 801249998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact LeanLab.DtRS1998.Certificate294.offset_window
    (x0 := 800000000) (x1 := 801249998) (lo := 800000189) (W := 1649349)
    (Ds := offsets) (by norm_num)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (fun d hd => by have hb := offset_bounds d hd; omega)
    (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))

/-- Window 2 of 8 of cover_chunk80: every even offset from 801250000 through 802499998
has a prime small complement in the banded list. -/
theorem cover_chunk80_w2 : ∀ x : ℕ, 801250000 ≤ x → x ≤ 802499998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact LeanLab.DtRS1998.Certificate294.offset_window
    (x0 := 801250000) (x1 := 802499998) (lo := 801250189) (W := 1649349)
    (Ds := offsets) (by norm_num)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (fun d hd => by have hb := offset_bounds d hd; omega)
    (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))

/-- Window 3 of 8 of cover_chunk80: every even offset from 802500000 through 803749998
has a prime small complement in the banded list. -/
theorem cover_chunk80_w3 : ∀ x : ℕ, 802500000 ≤ x → x ≤ 803749998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact LeanLab.DtRS1998.Certificate294.offset_window
    (x0 := 802500000) (x1 := 803749998) (lo := 802500189) (W := 1649349)
    (Ds := offsets) (by norm_num)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (fun d hd => by have hb := offset_bounds d hd; omega)
    (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))

/-- Window 4 of 8 of cover_chunk80: every even offset from 803750000 through 804999998
has a prime small complement in the banded list. -/
theorem cover_chunk80_w4 : ∀ x : ℕ, 803750000 ≤ x → x ≤ 804999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact LeanLab.DtRS1998.Certificate294.offset_window
    (x0 := 803750000) (x1 := 804999998) (lo := 803750189) (W := 1649349)
    (Ds := offsets) (by norm_num)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (fun d hd => by have hb := offset_bounds d hd; omega)
    (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))

/-- Window 5 of 8 of cover_chunk80: every even offset from 805000000 through 806249998
has a prime small complement in the banded list. -/
theorem cover_chunk80_w5 : ∀ x : ℕ, 805000000 ≤ x → x ≤ 806249998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact LeanLab.DtRS1998.Certificate294.offset_window
    (x0 := 805000000) (x1 := 806249998) (lo := 805000189) (W := 1649349)
    (Ds := offsets) (by norm_num)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (fun d hd => by have hb := offset_bounds d hd; omega)
    (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))

/-- Window 6 of 8 of cover_chunk80: every even offset from 806250000 through 807499998
has a prime small complement in the banded list. -/
theorem cover_chunk80_w6 : ∀ x : ℕ, 806250000 ≤ x → x ≤ 807499998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact LeanLab.DtRS1998.Certificate294.offset_window
    (x0 := 806250000) (x1 := 807499998) (lo := 806250189) (W := 1649349)
    (Ds := offsets) (by norm_num)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (fun d hd => by have hb := offset_bounds d hd; omega)
    (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))

/-- Window 7 of 8 of cover_chunk80: every even offset from 807500000 through 808749998
has a prime small complement in the banded list. -/
theorem cover_chunk80_w7 : ∀ x : ℕ, 807500000 ≤ x → x ≤ 808749998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact LeanLab.DtRS1998.Certificate294.offset_window
    (x0 := 807500000) (x1 := 808749998) (lo := 807500189) (W := 1649349)
    (Ds := offsets) (by norm_num)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (fun d hd => by have hb := offset_bounds d hd; omega)
    (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))

/-- Window 8 of 8 of cover_chunk80: every even offset from 808750000 through 809999998
has a prime small complement in the banded list. -/
theorem cover_chunk80_w8 : ∀ x : ℕ, 808750000 ≤ x → x ≤ 809999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact LeanLab.DtRS1998.Certificate294.offset_window
    (x0 := 808750000) (x1 := 809999998) (lo := 808750189) (W := 1649349)
    (Ds := offsets) (by norm_num)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (fun d hd => by have hb := offset_bounds d hd; omega)
    (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))

/-- Assembly of the eight windows, character for character the statement of
cover_chunk80: every even offset from 800000000 through 809999998 has a prime small
complement in the banded list. -/
theorem cover_chunk80_F7974 : ∀ x : ℕ, 800000000 ≤ x → x ≤ 809999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hlo hhi he
  have hcases : (800000000 ≤ x ∧ x ≤ 801249998) ∨
      (801250000 ≤ x ∧ x ≤ 802499998) ∨
      (802500000 ≤ x ∧ x ≤ 803749998) ∨
      (803750000 ≤ x ∧ x ≤ 804999998) ∨
      (805000000 ≤ x ∧ x ≤ 806249998) ∨
      (806250000 ≤ x ∧ x ≤ 807499998) ∨
      (807500000 ≤ x ∧ x ≤ 808749998) ∨
      (808750000 ≤ x ∧ x ≤ 809999998) := by
    omega
  rcases hcases with h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8
  · exact cover_chunk80_w1 x h1.1 h1.2 he
  · exact cover_chunk80_w2 x h2.1 h2.2 he
  · exact cover_chunk80_w3 x h3.1 h3.2 he
  · exact cover_chunk80_w4 x h4.1 h4.2 he
  · exact cover_chunk80_w5 x h5.1 h5.2 he
  · exact cover_chunk80_w6 x h6.1 h6.2 he
  · exact cover_chunk80_w7 x h7.1 h7.2 he
  · exact cover_chunk80_w8 x h8.1 h8.2 he

/-- Window 1 of 8 of cover_chunk81: every even offset from 810000000 through 811249998
has a prime small complement in the banded list. -/
theorem cover_chunk81_w1 : ∀ x : ℕ, 810000000 ≤ x → x ≤ 811249998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact LeanLab.DtRS1998.Certificate294.offset_window
    (x0 := 810000000) (x1 := 811249998) (lo := 810000189) (W := 1649349)
    (Ds := offsets) (by norm_num)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (fun d hd => by have hb := offset_bounds d hd; omega)
    (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))

/-- Window 2 of 8 of cover_chunk81: every even offset from 811250000 through 812499998
has a prime small complement in the banded list. -/
theorem cover_chunk81_w2 : ∀ x : ℕ, 811250000 ≤ x → x ≤ 812499998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact LeanLab.DtRS1998.Certificate294.offset_window
    (x0 := 811250000) (x1 := 812499998) (lo := 811250189) (W := 1649349)
    (Ds := offsets) (by norm_num)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (fun d hd => by have hb := offset_bounds d hd; omega)
    (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))

/-- Window 3 of 8 of cover_chunk81: every even offset from 812500000 through 813749998
has a prime small complement in the banded list. -/
theorem cover_chunk81_w3 : ∀ x : ℕ, 812500000 ≤ x → x ≤ 813749998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact LeanLab.DtRS1998.Certificate294.offset_window
    (x0 := 812500000) (x1 := 813749998) (lo := 812500189) (W := 1649349)
    (Ds := offsets) (by norm_num)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (fun d hd => by have hb := offset_bounds d hd; omega)
    (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))

/-- Window 4 of 8 of cover_chunk81: every even offset from 813750000 through 814999998
has a prime small complement in the banded list. -/
theorem cover_chunk81_w4 : ∀ x : ℕ, 813750000 ≤ x → x ≤ 814999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact LeanLab.DtRS1998.Certificate294.offset_window
    (x0 := 813750000) (x1 := 814999998) (lo := 813750189) (W := 1649349)
    (Ds := offsets) (by norm_num)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (fun d hd => by have hb := offset_bounds d hd; omega)
    (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))

/-- Window 5 of 8 of cover_chunk81: every even offset from 815000000 through 816249998
has a prime small complement in the banded list. -/
theorem cover_chunk81_w5 : ∀ x : ℕ, 815000000 ≤ x → x ≤ 816249998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact LeanLab.DtRS1998.Certificate294.offset_window
    (x0 := 815000000) (x1 := 816249998) (lo := 815000189) (W := 1649349)
    (Ds := offsets) (by norm_num)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (fun d hd => by have hb := offset_bounds d hd; omega)
    (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))

/-- Window 6 of 8 of cover_chunk81: every even offset from 816250000 through 817499998
has a prime small complement in the banded list. -/
theorem cover_chunk81_w6 : ∀ x : ℕ, 816250000 ≤ x → x ≤ 817499998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact LeanLab.DtRS1998.Certificate294.offset_window
    (x0 := 816250000) (x1 := 817499998) (lo := 816250189) (W := 1649349)
    (Ds := offsets) (by norm_num)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (fun d hd => by have hb := offset_bounds d hd; omega)
    (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))

/-- Window 7 of 8 of cover_chunk81: every even offset from 817500000 through 818749998
has a prime small complement in the banded list. -/
theorem cover_chunk81_w7 : ∀ x : ℕ, 817500000 ≤ x → x ≤ 818749998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact LeanLab.DtRS1998.Certificate294.offset_window
    (x0 := 817500000) (x1 := 818749998) (lo := 817500189) (W := 1649349)
    (Ds := offsets) (by norm_num)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (fun d hd => by have hb := offset_bounds d hd; omega)
    (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))

/-- Window 8 of 8 of cover_chunk81: every even offset from 818750000 through 819999998
has a prime small complement in the banded list. -/
theorem cover_chunk81_w8 : ∀ x : ℕ, 818750000 ≤ x → x ≤ 819999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact LeanLab.DtRS1998.Certificate294.offset_window
    (x0 := 818750000) (x1 := 819999998) (lo := 818750189) (W := 1649349)
    (Ds := offsets) (by norm_num)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (fun d hd => by have hb := offset_bounds d hd; omega)
    (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))

/-- Assembly of the eight windows, character for character the statement of
cover_chunk81: every even offset from 810000000 through 819999998 has a prime small
complement in the banded list. -/
theorem cover_chunk81_F7974 : ∀ x : ℕ, 810000000 ≤ x → x ≤ 819999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hlo hhi he
  have hcases : (810000000 ≤ x ∧ x ≤ 811249998) ∨
      (811250000 ≤ x ∧ x ≤ 812499998) ∨
      (812500000 ≤ x ∧ x ≤ 813749998) ∨
      (813750000 ≤ x ∧ x ≤ 814999998) ∨
      (815000000 ≤ x ∧ x ≤ 816249998) ∨
      (816250000 ≤ x ∧ x ≤ 817499998) ∨
      (817500000 ≤ x ∧ x ≤ 818749998) ∨
      (818750000 ≤ x ∧ x ≤ 819999998) := by
    omega
  rcases hcases with h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8
  · exact cover_chunk81_w1 x h1.1 h1.2 he
  · exact cover_chunk81_w2 x h2.1 h2.2 he
  · exact cover_chunk81_w3 x h3.1 h3.2 he
  · exact cover_chunk81_w4 x h4.1 h4.2 he
  · exact cover_chunk81_w5 x h5.1 h5.2 he
  · exact cover_chunk81_w6 x h6.1 h6.2 he
  · exact cover_chunk81_w7 x h7.1 h7.2 he
  · exact cover_chunk81_w8 x h8.1 h8.2 he

end LeanLab.DtRS1998.ChunksC7974
