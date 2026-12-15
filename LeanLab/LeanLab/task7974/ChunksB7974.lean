/-
The chunk covers cover_chunk42, cover_chunk43, cover_chunk44, cover_chunk45, cover_chunk46, cover_chunk47, cover_chunk48, cover_chunk49, cover_chunk50, cover_chunk51, cover_chunk52, cover_chunk53, cover_chunk54, cover_chunk55, cover_chunk56, cover_chunk57, cover_chunk58, cover_chunk59, cover_chunk60, cover_chunk61 of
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

namespace LeanLab.DtRS1998.ChunksB7974

open LeanLab.DtRS1998.Table2Band200

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false

/-- Window 1 of 8 of cover_chunk42: every even offset from 420000000 through 421249998
has a prime small complement in the banded list. -/
theorem cover_chunk42_w1 : ∀ x : ℕ, 420000000 ≤ x → x ≤ 421249998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact LeanLab.DtRS1998.Certificate294.offset_window
    (x0 := 420000000) (x1 := 421249998) (lo := 420000189) (W := 1649349)
    (Ds := offsets) (by norm_num)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (fun d hd => by have hb := offset_bounds d hd; omega)
    (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))

/-- Window 2 of 8 of cover_chunk42: every even offset from 421250000 through 422499998
has a prime small complement in the banded list. -/
theorem cover_chunk42_w2 : ∀ x : ℕ, 421250000 ≤ x → x ≤ 422499998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact LeanLab.DtRS1998.Certificate294.offset_window
    (x0 := 421250000) (x1 := 422499998) (lo := 421250189) (W := 1649349)
    (Ds := offsets) (by norm_num)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (fun d hd => by have hb := offset_bounds d hd; omega)
    (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))

/-- Window 3 of 8 of cover_chunk42: every even offset from 422500000 through 423749998
has a prime small complement in the banded list. -/
theorem cover_chunk42_w3 : ∀ x : ℕ, 422500000 ≤ x → x ≤ 423749998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact LeanLab.DtRS1998.Certificate294.offset_window
    (x0 := 422500000) (x1 := 423749998) (lo := 422500189) (W := 1649349)
    (Ds := offsets) (by norm_num)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (fun d hd => by have hb := offset_bounds d hd; omega)
    (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))

/-- Window 4 of 8 of cover_chunk42: every even offset from 423750000 through 424999998
has a prime small complement in the banded list. -/
theorem cover_chunk42_w4 : ∀ x : ℕ, 423750000 ≤ x → x ≤ 424999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact LeanLab.DtRS1998.Certificate294.offset_window
    (x0 := 423750000) (x1 := 424999998) (lo := 423750189) (W := 1649349)
    (Ds := offsets) (by norm_num)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (fun d hd => by have hb := offset_bounds d hd; omega)
    (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))

/-- Window 5 of 8 of cover_chunk42: every even offset from 425000000 through 426249998
has a prime small complement in the banded list. -/
theorem cover_chunk42_w5 : ∀ x : ℕ, 425000000 ≤ x → x ≤ 426249998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact LeanLab.DtRS1998.Certificate294.offset_window
    (x0 := 425000000) (x1 := 426249998) (lo := 425000189) (W := 1649349)
    (Ds := offsets) (by norm_num)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (fun d hd => by have hb := offset_bounds d hd; omega)
    (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))

/-- Window 6 of 8 of cover_chunk42: every even offset from 426250000 through 427499998
has a prime small complement in the banded list. -/
theorem cover_chunk42_w6 : ∀ x : ℕ, 426250000 ≤ x → x ≤ 427499998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact LeanLab.DtRS1998.Certificate294.offset_window
    (x0 := 426250000) (x1 := 427499998) (lo := 426250189) (W := 1649349)
    (Ds := offsets) (by norm_num)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (fun d hd => by have hb := offset_bounds d hd; omega)
    (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))

/-- Window 7 of 8 of cover_chunk42: every even offset from 427500000 through 428749998
has a prime small complement in the banded list. -/
theorem cover_chunk42_w7 : ∀ x : ℕ, 427500000 ≤ x → x ≤ 428749998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact LeanLab.DtRS1998.Certificate294.offset_window
    (x0 := 427500000) (x1 := 428749998) (lo := 427500189) (W := 1649349)
    (Ds := offsets) (by norm_num)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (fun d hd => by have hb := offset_bounds d hd; omega)
    (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))

/-- Window 8 of 8 of cover_chunk42: every even offset from 428750000 through 429999998
has a prime small complement in the banded list. -/
theorem cover_chunk42_w8 : ∀ x : ℕ, 428750000 ≤ x → x ≤ 429999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact LeanLab.DtRS1998.Certificate294.offset_window
    (x0 := 428750000) (x1 := 429999998) (lo := 428750189) (W := 1649349)
    (Ds := offsets) (by norm_num)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (fun d hd => by have hb := offset_bounds d hd; omega)
    (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))

/-- Assembly of the eight windows, character for character the statement of
cover_chunk42: every even offset from 420000000 through 429999998 has a prime small
complement in the banded list. -/
theorem cover_chunk42_F7974 : ∀ x : ℕ, 420000000 ≤ x → x ≤ 429999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hlo hhi he
  have hcases : (420000000 ≤ x ∧ x ≤ 421249998) ∨
      (421250000 ≤ x ∧ x ≤ 422499998) ∨
      (422500000 ≤ x ∧ x ≤ 423749998) ∨
      (423750000 ≤ x ∧ x ≤ 424999998) ∨
      (425000000 ≤ x ∧ x ≤ 426249998) ∨
      (426250000 ≤ x ∧ x ≤ 427499998) ∨
      (427500000 ≤ x ∧ x ≤ 428749998) ∨
      (428750000 ≤ x ∧ x ≤ 429999998) := by
    omega
  rcases hcases with h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8
  · exact cover_chunk42_w1 x h1.1 h1.2 he
  · exact cover_chunk42_w2 x h2.1 h2.2 he
  · exact cover_chunk42_w3 x h3.1 h3.2 he
  · exact cover_chunk42_w4 x h4.1 h4.2 he
  · exact cover_chunk42_w5 x h5.1 h5.2 he
  · exact cover_chunk42_w6 x h6.1 h6.2 he
  · exact cover_chunk42_w7 x h7.1 h7.2 he
  · exact cover_chunk42_w8 x h8.1 h8.2 he

/-- Window 1 of 8 of cover_chunk43: every even offset from 430000000 through 431249998
has a prime small complement in the banded list. -/
theorem cover_chunk43_w1 : ∀ x : ℕ, 430000000 ≤ x → x ≤ 431249998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact LeanLab.DtRS1998.Certificate294.offset_window
    (x0 := 430000000) (x1 := 431249998) (lo := 430000189) (W := 1649349)
    (Ds := offsets) (by norm_num)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (fun d hd => by have hb := offset_bounds d hd; omega)
    (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))

/-- Window 2 of 8 of cover_chunk43: every even offset from 431250000 through 432499998
has a prime small complement in the banded list. -/
theorem cover_chunk43_w2 : ∀ x : ℕ, 431250000 ≤ x → x ≤ 432499998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact LeanLab.DtRS1998.Certificate294.offset_window
    (x0 := 431250000) (x1 := 432499998) (lo := 431250189) (W := 1649349)
    (Ds := offsets) (by norm_num)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (fun d hd => by have hb := offset_bounds d hd; omega)
    (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))

/-- Window 3 of 8 of cover_chunk43: every even offset from 432500000 through 433749998
has a prime small complement in the banded list. -/
theorem cover_chunk43_w3 : ∀ x : ℕ, 432500000 ≤ x → x ≤ 433749998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact LeanLab.DtRS1998.Certificate294.offset_window
    (x0 := 432500000) (x1 := 433749998) (lo := 432500189) (W := 1649349)
    (Ds := offsets) (by norm_num)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (fun d hd => by have hb := offset_bounds d hd; omega)
    (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))

/-- Window 4 of 8 of cover_chunk43: every even offset from 433750000 through 434999998
has a prime small complement in the banded list. -/
theorem cover_chunk43_w4 : ∀ x : ℕ, 433750000 ≤ x → x ≤ 434999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact LeanLab.DtRS1998.Certificate294.offset_window
    (x0 := 433750000) (x1 := 434999998) (lo := 433750189) (W := 1649349)
    (Ds := offsets) (by norm_num)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (fun d hd => by have hb := offset_bounds d hd; omega)
    (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))

/-- Window 5 of 8 of cover_chunk43: every even offset from 435000000 through 436249998
has a prime small complement in the banded list. -/
theorem cover_chunk43_w5 : ∀ x : ℕ, 435000000 ≤ x → x ≤ 436249998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact LeanLab.DtRS1998.Certificate294.offset_window
    (x0 := 435000000) (x1 := 436249998) (lo := 435000189) (W := 1649349)
    (Ds := offsets) (by norm_num)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (fun d hd => by have hb := offset_bounds d hd; omega)
    (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))

/-- Window 6 of 8 of cover_chunk43: every even offset from 436250000 through 437499998
has a prime small complement in the banded list. -/
theorem cover_chunk43_w6 : ∀ x : ℕ, 436250000 ≤ x → x ≤ 437499998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact LeanLab.DtRS1998.Certificate294.offset_window
    (x0 := 436250000) (x1 := 437499998) (lo := 436250189) (W := 1649349)
    (Ds := offsets) (by norm_num)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (fun d hd => by have hb := offset_bounds d hd; omega)
    (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))

/-- Window 7 of 8 of cover_chunk43: every even offset from 437500000 through 438749998
has a prime small complement in the banded list. -/
theorem cover_chunk43_w7 : ∀ x : ℕ, 437500000 ≤ x → x ≤ 438749998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact LeanLab.DtRS1998.Certificate294.offset_window
    (x0 := 437500000) (x1 := 438749998) (lo := 437500189) (W := 1649349)
    (Ds := offsets) (by norm_num)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (fun d hd => by have hb := offset_bounds d hd; omega)
    (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))

/-- Window 8 of 8 of cover_chunk43: every even offset from 438750000 through 439999998
has a prime small complement in the banded list. -/
theorem cover_chunk43_w8 : ∀ x : ℕ, 438750000 ≤ x → x ≤ 439999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact LeanLab.DtRS1998.Certificate294.offset_window
    (x0 := 438750000) (x1 := 439999998) (lo := 438750189) (W := 1649349)
    (Ds := offsets) (by norm_num)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (fun d hd => by have hb := offset_bounds d hd; omega)
    (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))

/-- Assembly of the eight windows, character for character the statement of
cover_chunk43: every even offset from 430000000 through 439999998 has a prime small
complement in the banded list. -/
theorem cover_chunk43_F7974 : ∀ x : ℕ, 430000000 ≤ x → x ≤ 439999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hlo hhi he
  have hcases : (430000000 ≤ x ∧ x ≤ 431249998) ∨
      (431250000 ≤ x ∧ x ≤ 432499998) ∨
      (432500000 ≤ x ∧ x ≤ 433749998) ∨
      (433750000 ≤ x ∧ x ≤ 434999998) ∨
      (435000000 ≤ x ∧ x ≤ 436249998) ∨
      (436250000 ≤ x ∧ x ≤ 437499998) ∨
      (437500000 ≤ x ∧ x ≤ 438749998) ∨
      (438750000 ≤ x ∧ x ≤ 439999998) := by
    omega
  rcases hcases with h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8
  · exact cover_chunk43_w1 x h1.1 h1.2 he
  · exact cover_chunk43_w2 x h2.1 h2.2 he
  · exact cover_chunk43_w3 x h3.1 h3.2 he
  · exact cover_chunk43_w4 x h4.1 h4.2 he
  · exact cover_chunk43_w5 x h5.1 h5.2 he
  · exact cover_chunk43_w6 x h6.1 h6.2 he
  · exact cover_chunk43_w7 x h7.1 h7.2 he
  · exact cover_chunk43_w8 x h8.1 h8.2 he

/-- Window 1 of 8 of cover_chunk44: every even offset from 440000000 through 441249998
has a prime small complement in the banded list. -/
theorem cover_chunk44_w1 : ∀ x : ℕ, 440000000 ≤ x → x ≤ 441249998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact LeanLab.DtRS1998.Certificate294.offset_window
    (x0 := 440000000) (x1 := 441249998) (lo := 440000189) (W := 1649349)
    (Ds := offsets) (by norm_num)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (fun d hd => by have hb := offset_bounds d hd; omega)
    (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))

/-- Window 2 of 8 of cover_chunk44: every even offset from 441250000 through 442499998
has a prime small complement in the banded list. -/
theorem cover_chunk44_w2 : ∀ x : ℕ, 441250000 ≤ x → x ≤ 442499998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact LeanLab.DtRS1998.Certificate294.offset_window
    (x0 := 441250000) (x1 := 442499998) (lo := 441250189) (W := 1649349)
    (Ds := offsets) (by norm_num)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (fun d hd => by have hb := offset_bounds d hd; omega)
    (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))

/-- Window 3 of 8 of cover_chunk44: every even offset from 442500000 through 443749998
has a prime small complement in the banded list. -/
theorem cover_chunk44_w3 : ∀ x : ℕ, 442500000 ≤ x → x ≤ 443749998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact LeanLab.DtRS1998.Certificate294.offset_window
    (x0 := 442500000) (x1 := 443749998) (lo := 442500189) (W := 1649349)
    (Ds := offsets) (by norm_num)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (fun d hd => by have hb := offset_bounds d hd; omega)
    (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))

/-- Window 4 of 8 of cover_chunk44: every even offset from 443750000 through 444999998
has a prime small complement in the banded list. -/
theorem cover_chunk44_w4 : ∀ x : ℕ, 443750000 ≤ x → x ≤ 444999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact LeanLab.DtRS1998.Certificate294.offset_window
    (x0 := 443750000) (x1 := 444999998) (lo := 443750189) (W := 1649349)
    (Ds := offsets) (by norm_num)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (fun d hd => by have hb := offset_bounds d hd; omega)
    (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))

/-- Window 5 of 8 of cover_chunk44: every even offset from 445000000 through 446249998
has a prime small complement in the banded list. -/
theorem cover_chunk44_w5 : ∀ x : ℕ, 445000000 ≤ x → x ≤ 446249998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact LeanLab.DtRS1998.Certificate294.offset_window
    (x0 := 445000000) (x1 := 446249998) (lo := 445000189) (W := 1649349)
    (Ds := offsets) (by norm_num)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (fun d hd => by have hb := offset_bounds d hd; omega)
    (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))

/-- Window 6 of 8 of cover_chunk44: every even offset from 446250000 through 447499998
has a prime small complement in the banded list. -/
theorem cover_chunk44_w6 : ∀ x : ℕ, 446250000 ≤ x → x ≤ 447499998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact LeanLab.DtRS1998.Certificate294.offset_window
    (x0 := 446250000) (x1 := 447499998) (lo := 446250189) (W := 1649349)
    (Ds := offsets) (by norm_num)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (fun d hd => by have hb := offset_bounds d hd; omega)
    (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))

/-- Window 7 of 8 of cover_chunk44: every even offset from 447500000 through 448749998
has a prime small complement in the banded list. -/
theorem cover_chunk44_w7 : ∀ x : ℕ, 447500000 ≤ x → x ≤ 448749998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact LeanLab.DtRS1998.Certificate294.offset_window
    (x0 := 447500000) (x1 := 448749998) (lo := 447500189) (W := 1649349)
    (Ds := offsets) (by norm_num)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (fun d hd => by have hb := offset_bounds d hd; omega)
    (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))

/-- Window 8 of 8 of cover_chunk44: every even offset from 448750000 through 449999998
has a prime small complement in the banded list. -/
theorem cover_chunk44_w8 : ∀ x : ℕ, 448750000 ≤ x → x ≤ 449999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact LeanLab.DtRS1998.Certificate294.offset_window
    (x0 := 448750000) (x1 := 449999998) (lo := 448750189) (W := 1649349)
    (Ds := offsets) (by norm_num)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (fun d hd => by have hb := offset_bounds d hd; omega)
    (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))

/-- Assembly of the eight windows, character for character the statement of
cover_chunk44: every even offset from 440000000 through 449999998 has a prime small
complement in the banded list. -/
theorem cover_chunk44_F7974 : ∀ x : ℕ, 440000000 ≤ x → x ≤ 449999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hlo hhi he
  have hcases : (440000000 ≤ x ∧ x ≤ 441249998) ∨
      (441250000 ≤ x ∧ x ≤ 442499998) ∨
      (442500000 ≤ x ∧ x ≤ 443749998) ∨
      (443750000 ≤ x ∧ x ≤ 444999998) ∨
      (445000000 ≤ x ∧ x ≤ 446249998) ∨
      (446250000 ≤ x ∧ x ≤ 447499998) ∨
      (447500000 ≤ x ∧ x ≤ 448749998) ∨
      (448750000 ≤ x ∧ x ≤ 449999998) := by
    omega
  rcases hcases with h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8
  · exact cover_chunk44_w1 x h1.1 h1.2 he
  · exact cover_chunk44_w2 x h2.1 h2.2 he
  · exact cover_chunk44_w3 x h3.1 h3.2 he
  · exact cover_chunk44_w4 x h4.1 h4.2 he
  · exact cover_chunk44_w5 x h5.1 h5.2 he
  · exact cover_chunk44_w6 x h6.1 h6.2 he
  · exact cover_chunk44_w7 x h7.1 h7.2 he
  · exact cover_chunk44_w8 x h8.1 h8.2 he

/-- Window 1 of 8 of cover_chunk45: every even offset from 450000000 through 451249998
has a prime small complement in the banded list. -/
theorem cover_chunk45_w1 : ∀ x : ℕ, 450000000 ≤ x → x ≤ 451249998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact LeanLab.DtRS1998.Certificate294.offset_window
    (x0 := 450000000) (x1 := 451249998) (lo := 450000189) (W := 1649349)
    (Ds := offsets) (by norm_num)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (fun d hd => by have hb := offset_bounds d hd; omega)
    (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))

/-- Window 2 of 8 of cover_chunk45: every even offset from 451250000 through 452499998
has a prime small complement in the banded list. -/
theorem cover_chunk45_w2 : ∀ x : ℕ, 451250000 ≤ x → x ≤ 452499998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact LeanLab.DtRS1998.Certificate294.offset_window
    (x0 := 451250000) (x1 := 452499998) (lo := 451250189) (W := 1649349)
    (Ds := offsets) (by norm_num)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (fun d hd => by have hb := offset_bounds d hd; omega)
    (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))

/-- Window 3 of 8 of cover_chunk45: every even offset from 452500000 through 453749998
has a prime small complement in the banded list. -/
theorem cover_chunk45_w3 : ∀ x : ℕ, 452500000 ≤ x → x ≤ 453749998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact LeanLab.DtRS1998.Certificate294.offset_window
    (x0 := 452500000) (x1 := 453749998) (lo := 452500189) (W := 1649349)
    (Ds := offsets) (by norm_num)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (fun d hd => by have hb := offset_bounds d hd; omega)
    (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))

/-- Window 4 of 8 of cover_chunk45: every even offset from 453750000 through 454999998
has a prime small complement in the banded list. -/
theorem cover_chunk45_w4 : ∀ x : ℕ, 453750000 ≤ x → x ≤ 454999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact LeanLab.DtRS1998.Certificate294.offset_window
    (x0 := 453750000) (x1 := 454999998) (lo := 453750189) (W := 1649349)
    (Ds := offsets) (by norm_num)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (fun d hd => by have hb := offset_bounds d hd; omega)
    (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))

/-- Window 5 of 8 of cover_chunk45: every even offset from 455000000 through 456249998
has a prime small complement in the banded list. -/
theorem cover_chunk45_w5 : ∀ x : ℕ, 455000000 ≤ x → x ≤ 456249998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact LeanLab.DtRS1998.Certificate294.offset_window
    (x0 := 455000000) (x1 := 456249998) (lo := 455000189) (W := 1649349)
    (Ds := offsets) (by norm_num)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (fun d hd => by have hb := offset_bounds d hd; omega)
    (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))

/-- Window 6 of 8 of cover_chunk45: every even offset from 456250000 through 457499998
has a prime small complement in the banded list. -/
theorem cover_chunk45_w6 : ∀ x : ℕ, 456250000 ≤ x → x ≤ 457499998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact LeanLab.DtRS1998.Certificate294.offset_window
    (x0 := 456250000) (x1 := 457499998) (lo := 456250189) (W := 1649349)
    (Ds := offsets) (by norm_num)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (fun d hd => by have hb := offset_bounds d hd; omega)
    (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))

/-- Window 7 of 8 of cover_chunk45: every even offset from 457500000 through 458749998
has a prime small complement in the banded list. -/
theorem cover_chunk45_w7 : ∀ x : ℕ, 457500000 ≤ x → x ≤ 458749998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact LeanLab.DtRS1998.Certificate294.offset_window
    (x0 := 457500000) (x1 := 458749998) (lo := 457500189) (W := 1649349)
    (Ds := offsets) (by norm_num)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (fun d hd => by have hb := offset_bounds d hd; omega)
    (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))

/-- Window 8 of 8 of cover_chunk45: every even offset from 458750000 through 459999998
has a prime small complement in the banded list. -/
theorem cover_chunk45_w8 : ∀ x : ℕ, 458750000 ≤ x → x ≤ 459999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact LeanLab.DtRS1998.Certificate294.offset_window
    (x0 := 458750000) (x1 := 459999998) (lo := 458750189) (W := 1649349)
    (Ds := offsets) (by norm_num)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (fun d hd => by have hb := offset_bounds d hd; omega)
    (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))

/-- Assembly of the eight windows, character for character the statement of
cover_chunk45: every even offset from 450000000 through 459999998 has a prime small
complement in the banded list. -/
theorem cover_chunk45_F7974 : ∀ x : ℕ, 450000000 ≤ x → x ≤ 459999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hlo hhi he
  have hcases : (450000000 ≤ x ∧ x ≤ 451249998) ∨
      (451250000 ≤ x ∧ x ≤ 452499998) ∨
      (452500000 ≤ x ∧ x ≤ 453749998) ∨
      (453750000 ≤ x ∧ x ≤ 454999998) ∨
      (455000000 ≤ x ∧ x ≤ 456249998) ∨
      (456250000 ≤ x ∧ x ≤ 457499998) ∨
      (457500000 ≤ x ∧ x ≤ 458749998) ∨
      (458750000 ≤ x ∧ x ≤ 459999998) := by
    omega
  rcases hcases with h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8
  · exact cover_chunk45_w1 x h1.1 h1.2 he
  · exact cover_chunk45_w2 x h2.1 h2.2 he
  · exact cover_chunk45_w3 x h3.1 h3.2 he
  · exact cover_chunk45_w4 x h4.1 h4.2 he
  · exact cover_chunk45_w5 x h5.1 h5.2 he
  · exact cover_chunk45_w6 x h6.1 h6.2 he
  · exact cover_chunk45_w7 x h7.1 h7.2 he
  · exact cover_chunk45_w8 x h8.1 h8.2 he

/-- Window 1 of 8 of cover_chunk46: every even offset from 460000000 through 461249998
has a prime small complement in the banded list. -/
theorem cover_chunk46_w1 : ∀ x : ℕ, 460000000 ≤ x → x ≤ 461249998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact LeanLab.DtRS1998.Certificate294.offset_window
    (x0 := 460000000) (x1 := 461249998) (lo := 460000189) (W := 1649349)
    (Ds := offsets) (by norm_num)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (fun d hd => by have hb := offset_bounds d hd; omega)
    (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))

/-- Window 2 of 8 of cover_chunk46: every even offset from 461250000 through 462499998
has a prime small complement in the banded list. -/
theorem cover_chunk46_w2 : ∀ x : ℕ, 461250000 ≤ x → x ≤ 462499998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact LeanLab.DtRS1998.Certificate294.offset_window
    (x0 := 461250000) (x1 := 462499998) (lo := 461250189) (W := 1649349)
    (Ds := offsets) (by norm_num)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (fun d hd => by have hb := offset_bounds d hd; omega)
    (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))

/-- Window 3 of 8 of cover_chunk46: every even offset from 462500000 through 463749998
has a prime small complement in the banded list. -/
theorem cover_chunk46_w3 : ∀ x : ℕ, 462500000 ≤ x → x ≤ 463749998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact LeanLab.DtRS1998.Certificate294.offset_window
    (x0 := 462500000) (x1 := 463749998) (lo := 462500189) (W := 1649349)
    (Ds := offsets) (by norm_num)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (fun d hd => by have hb := offset_bounds d hd; omega)
    (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))

/-- Window 4 of 8 of cover_chunk46: every even offset from 463750000 through 464999998
has a prime small complement in the banded list. -/
theorem cover_chunk46_w4 : ∀ x : ℕ, 463750000 ≤ x → x ≤ 464999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact LeanLab.DtRS1998.Certificate294.offset_window
    (x0 := 463750000) (x1 := 464999998) (lo := 463750189) (W := 1649349)
    (Ds := offsets) (by norm_num)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (fun d hd => by have hb := offset_bounds d hd; omega)
    (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))

/-- Window 5 of 8 of cover_chunk46: every even offset from 465000000 through 466249998
has a prime small complement in the banded list. -/
theorem cover_chunk46_w5 : ∀ x : ℕ, 465000000 ≤ x → x ≤ 466249998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact LeanLab.DtRS1998.Certificate294.offset_window
    (x0 := 465000000) (x1 := 466249998) (lo := 465000189) (W := 1649349)
    (Ds := offsets) (by norm_num)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (fun d hd => by have hb := offset_bounds d hd; omega)
    (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))

/-- Window 6 of 8 of cover_chunk46: every even offset from 466250000 through 467499998
has a prime small complement in the banded list. -/
theorem cover_chunk46_w6 : ∀ x : ℕ, 466250000 ≤ x → x ≤ 467499998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact LeanLab.DtRS1998.Certificate294.offset_window
    (x0 := 466250000) (x1 := 467499998) (lo := 466250189) (W := 1649349)
    (Ds := offsets) (by norm_num)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (fun d hd => by have hb := offset_bounds d hd; omega)
    (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))

/-- Window 7 of 8 of cover_chunk46: every even offset from 467500000 through 468749998
has a prime small complement in the banded list. -/
theorem cover_chunk46_w7 : ∀ x : ℕ, 467500000 ≤ x → x ≤ 468749998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact LeanLab.DtRS1998.Certificate294.offset_window
    (x0 := 467500000) (x1 := 468749998) (lo := 467500189) (W := 1649349)
    (Ds := offsets) (by norm_num)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (fun d hd => by have hb := offset_bounds d hd; omega)
    (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))

/-- Window 8 of 8 of cover_chunk46: every even offset from 468750000 through 469999998
has a prime small complement in the banded list. -/
theorem cover_chunk46_w8 : ∀ x : ℕ, 468750000 ≤ x → x ≤ 469999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact LeanLab.DtRS1998.Certificate294.offset_window
    (x0 := 468750000) (x1 := 469999998) (lo := 468750189) (W := 1649349)
    (Ds := offsets) (by norm_num)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (fun d hd => by have hb := offset_bounds d hd; omega)
    (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))

/-- Assembly of the eight windows, character for character the statement of
cover_chunk46: every even offset from 460000000 through 469999998 has a prime small
complement in the banded list. -/
theorem cover_chunk46_F7974 : ∀ x : ℕ, 460000000 ≤ x → x ≤ 469999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hlo hhi he
  have hcases : (460000000 ≤ x ∧ x ≤ 461249998) ∨
      (461250000 ≤ x ∧ x ≤ 462499998) ∨
      (462500000 ≤ x ∧ x ≤ 463749998) ∨
      (463750000 ≤ x ∧ x ≤ 464999998) ∨
      (465000000 ≤ x ∧ x ≤ 466249998) ∨
      (466250000 ≤ x ∧ x ≤ 467499998) ∨
      (467500000 ≤ x ∧ x ≤ 468749998) ∨
      (468750000 ≤ x ∧ x ≤ 469999998) := by
    omega
  rcases hcases with h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8
  · exact cover_chunk46_w1 x h1.1 h1.2 he
  · exact cover_chunk46_w2 x h2.1 h2.2 he
  · exact cover_chunk46_w3 x h3.1 h3.2 he
  · exact cover_chunk46_w4 x h4.1 h4.2 he
  · exact cover_chunk46_w5 x h5.1 h5.2 he
  · exact cover_chunk46_w6 x h6.1 h6.2 he
  · exact cover_chunk46_w7 x h7.1 h7.2 he
  · exact cover_chunk46_w8 x h8.1 h8.2 he

/-- Window 1 of 8 of cover_chunk47: every even offset from 470000000 through 471249998
has a prime small complement in the banded list. -/
theorem cover_chunk47_w1 : ∀ x : ℕ, 470000000 ≤ x → x ≤ 471249998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact LeanLab.DtRS1998.Certificate294.offset_window
    (x0 := 470000000) (x1 := 471249998) (lo := 470000189) (W := 1649349)
    (Ds := offsets) (by norm_num)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (fun d hd => by have hb := offset_bounds d hd; omega)
    (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))

/-- Window 2 of 8 of cover_chunk47: every even offset from 471250000 through 472499998
has a prime small complement in the banded list. -/
theorem cover_chunk47_w2 : ∀ x : ℕ, 471250000 ≤ x → x ≤ 472499998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact LeanLab.DtRS1998.Certificate294.offset_window
    (x0 := 471250000) (x1 := 472499998) (lo := 471250189) (W := 1649349)
    (Ds := offsets) (by norm_num)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (fun d hd => by have hb := offset_bounds d hd; omega)
    (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))

/-- Window 3 of 8 of cover_chunk47: every even offset from 472500000 through 473749998
has a prime small complement in the banded list. -/
theorem cover_chunk47_w3 : ∀ x : ℕ, 472500000 ≤ x → x ≤ 473749998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact LeanLab.DtRS1998.Certificate294.offset_window
    (x0 := 472500000) (x1 := 473749998) (lo := 472500189) (W := 1649349)
    (Ds := offsets) (by norm_num)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (fun d hd => by have hb := offset_bounds d hd; omega)
    (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))

/-- Window 4 of 8 of cover_chunk47: every even offset from 473750000 through 474999998
has a prime small complement in the banded list. -/
theorem cover_chunk47_w4 : ∀ x : ℕ, 473750000 ≤ x → x ≤ 474999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact LeanLab.DtRS1998.Certificate294.offset_window
    (x0 := 473750000) (x1 := 474999998) (lo := 473750189) (W := 1649349)
    (Ds := offsets) (by norm_num)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (fun d hd => by have hb := offset_bounds d hd; omega)
    (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))

/-- Window 5 of 8 of cover_chunk47: every even offset from 475000000 through 476249998
has a prime small complement in the banded list. -/
theorem cover_chunk47_w5 : ∀ x : ℕ, 475000000 ≤ x → x ≤ 476249998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact LeanLab.DtRS1998.Certificate294.offset_window
    (x0 := 475000000) (x1 := 476249998) (lo := 475000189) (W := 1649349)
    (Ds := offsets) (by norm_num)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (fun d hd => by have hb := offset_bounds d hd; omega)
    (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))

/-- Window 6 of 8 of cover_chunk47: every even offset from 476250000 through 477499998
has a prime small complement in the banded list. -/
theorem cover_chunk47_w6 : ∀ x : ℕ, 476250000 ≤ x → x ≤ 477499998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact LeanLab.DtRS1998.Certificate294.offset_window
    (x0 := 476250000) (x1 := 477499998) (lo := 476250189) (W := 1649349)
    (Ds := offsets) (by norm_num)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (fun d hd => by have hb := offset_bounds d hd; omega)
    (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))

/-- Window 7 of 8 of cover_chunk47: every even offset from 477500000 through 478749998
has a prime small complement in the banded list. -/
theorem cover_chunk47_w7 : ∀ x : ℕ, 477500000 ≤ x → x ≤ 478749998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact LeanLab.DtRS1998.Certificate294.offset_window
    (x0 := 477500000) (x1 := 478749998) (lo := 477500189) (W := 1649349)
    (Ds := offsets) (by norm_num)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (fun d hd => by have hb := offset_bounds d hd; omega)
    (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))

/-- Window 8 of 8 of cover_chunk47: every even offset from 478750000 through 479999998
has a prime small complement in the banded list. -/
theorem cover_chunk47_w8 : ∀ x : ℕ, 478750000 ≤ x → x ≤ 479999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact LeanLab.DtRS1998.Certificate294.offset_window
    (x0 := 478750000) (x1 := 479999998) (lo := 478750189) (W := 1649349)
    (Ds := offsets) (by norm_num)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (fun d hd => by have hb := offset_bounds d hd; omega)
    (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))

/-- Assembly of the eight windows, character for character the statement of
cover_chunk47: every even offset from 470000000 through 479999998 has a prime small
complement in the banded list. -/
theorem cover_chunk47_F7974 : ∀ x : ℕ, 470000000 ≤ x → x ≤ 479999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hlo hhi he
  have hcases : (470000000 ≤ x ∧ x ≤ 471249998) ∨
      (471250000 ≤ x ∧ x ≤ 472499998) ∨
      (472500000 ≤ x ∧ x ≤ 473749998) ∨
      (473750000 ≤ x ∧ x ≤ 474999998) ∨
      (475000000 ≤ x ∧ x ≤ 476249998) ∨
      (476250000 ≤ x ∧ x ≤ 477499998) ∨
      (477500000 ≤ x ∧ x ≤ 478749998) ∨
      (478750000 ≤ x ∧ x ≤ 479999998) := by
    omega
  rcases hcases with h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8
  · exact cover_chunk47_w1 x h1.1 h1.2 he
  · exact cover_chunk47_w2 x h2.1 h2.2 he
  · exact cover_chunk47_w3 x h3.1 h3.2 he
  · exact cover_chunk47_w4 x h4.1 h4.2 he
  · exact cover_chunk47_w5 x h5.1 h5.2 he
  · exact cover_chunk47_w6 x h6.1 h6.2 he
  · exact cover_chunk47_w7 x h7.1 h7.2 he
  · exact cover_chunk47_w8 x h8.1 h8.2 he

/-- Window 1 of 8 of cover_chunk48: every even offset from 480000000 through 481249998
has a prime small complement in the banded list. -/
theorem cover_chunk48_w1 : ∀ x : ℕ, 480000000 ≤ x → x ≤ 481249998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact LeanLab.DtRS1998.Certificate294.offset_window
    (x0 := 480000000) (x1 := 481249998) (lo := 480000189) (W := 1649349)
    (Ds := offsets) (by norm_num)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (fun d hd => by have hb := offset_bounds d hd; omega)
    (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))

/-- Window 2 of 8 of cover_chunk48: every even offset from 481250000 through 482499998
has a prime small complement in the banded list. -/
theorem cover_chunk48_w2 : ∀ x : ℕ, 481250000 ≤ x → x ≤ 482499998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact LeanLab.DtRS1998.Certificate294.offset_window
    (x0 := 481250000) (x1 := 482499998) (lo := 481250189) (W := 1649349)
    (Ds := offsets) (by norm_num)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (fun d hd => by have hb := offset_bounds d hd; omega)
    (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))

/-- Window 3 of 8 of cover_chunk48: every even offset from 482500000 through 483749998
has a prime small complement in the banded list. -/
theorem cover_chunk48_w3 : ∀ x : ℕ, 482500000 ≤ x → x ≤ 483749998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact LeanLab.DtRS1998.Certificate294.offset_window
    (x0 := 482500000) (x1 := 483749998) (lo := 482500189) (W := 1649349)
    (Ds := offsets) (by norm_num)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (fun d hd => by have hb := offset_bounds d hd; omega)
    (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))

/-- Window 4 of 8 of cover_chunk48: every even offset from 483750000 through 484999998
has a prime small complement in the banded list. -/
theorem cover_chunk48_w4 : ∀ x : ℕ, 483750000 ≤ x → x ≤ 484999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact LeanLab.DtRS1998.Certificate294.offset_window
    (x0 := 483750000) (x1 := 484999998) (lo := 483750189) (W := 1649349)
    (Ds := offsets) (by norm_num)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (fun d hd => by have hb := offset_bounds d hd; omega)
    (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))

/-- Window 5 of 8 of cover_chunk48: every even offset from 485000000 through 486249998
has a prime small complement in the banded list. -/
theorem cover_chunk48_w5 : ∀ x : ℕ, 485000000 ≤ x → x ≤ 486249998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact LeanLab.DtRS1998.Certificate294.offset_window
    (x0 := 485000000) (x1 := 486249998) (lo := 485000189) (W := 1649349)
    (Ds := offsets) (by norm_num)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (fun d hd => by have hb := offset_bounds d hd; omega)
    (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))

/-- Window 6 of 8 of cover_chunk48: every even offset from 486250000 through 487499998
has a prime small complement in the banded list. -/
theorem cover_chunk48_w6 : ∀ x : ℕ, 486250000 ≤ x → x ≤ 487499998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact LeanLab.DtRS1998.Certificate294.offset_window
    (x0 := 486250000) (x1 := 487499998) (lo := 486250189) (W := 1649349)
    (Ds := offsets) (by norm_num)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (fun d hd => by have hb := offset_bounds d hd; omega)
    (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))

/-- Window 7 of 8 of cover_chunk48: every even offset from 487500000 through 488749998
has a prime small complement in the banded list. -/
theorem cover_chunk48_w7 : ∀ x : ℕ, 487500000 ≤ x → x ≤ 488749998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact LeanLab.DtRS1998.Certificate294.offset_window
    (x0 := 487500000) (x1 := 488749998) (lo := 487500189) (W := 1649349)
    (Ds := offsets) (by norm_num)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (fun d hd => by have hb := offset_bounds d hd; omega)
    (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))

/-- Window 8 of 8 of cover_chunk48: every even offset from 488750000 through 489999998
has a prime small complement in the banded list. -/
theorem cover_chunk48_w8 : ∀ x : ℕ, 488750000 ≤ x → x ≤ 489999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact LeanLab.DtRS1998.Certificate294.offset_window
    (x0 := 488750000) (x1 := 489999998) (lo := 488750189) (W := 1649349)
    (Ds := offsets) (by norm_num)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (fun d hd => by have hb := offset_bounds d hd; omega)
    (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))

/-- Assembly of the eight windows, character for character the statement of
cover_chunk48: every even offset from 480000000 through 489999998 has a prime small
complement in the banded list. -/
theorem cover_chunk48_F7974 : ∀ x : ℕ, 480000000 ≤ x → x ≤ 489999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hlo hhi he
  have hcases : (480000000 ≤ x ∧ x ≤ 481249998) ∨
      (481250000 ≤ x ∧ x ≤ 482499998) ∨
      (482500000 ≤ x ∧ x ≤ 483749998) ∨
      (483750000 ≤ x ∧ x ≤ 484999998) ∨
      (485000000 ≤ x ∧ x ≤ 486249998) ∨
      (486250000 ≤ x ∧ x ≤ 487499998) ∨
      (487500000 ≤ x ∧ x ≤ 488749998) ∨
      (488750000 ≤ x ∧ x ≤ 489999998) := by
    omega
  rcases hcases with h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8
  · exact cover_chunk48_w1 x h1.1 h1.2 he
  · exact cover_chunk48_w2 x h2.1 h2.2 he
  · exact cover_chunk48_w3 x h3.1 h3.2 he
  · exact cover_chunk48_w4 x h4.1 h4.2 he
  · exact cover_chunk48_w5 x h5.1 h5.2 he
  · exact cover_chunk48_w6 x h6.1 h6.2 he
  · exact cover_chunk48_w7 x h7.1 h7.2 he
  · exact cover_chunk48_w8 x h8.1 h8.2 he

/-- Window 1 of 8 of cover_chunk49: every even offset from 490000000 through 491249998
has a prime small complement in the banded list. -/
theorem cover_chunk49_w1 : ∀ x : ℕ, 490000000 ≤ x → x ≤ 491249998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact LeanLab.DtRS1998.Certificate294.offset_window
    (x0 := 490000000) (x1 := 491249998) (lo := 490000189) (W := 1649349)
    (Ds := offsets) (by norm_num)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (fun d hd => by have hb := offset_bounds d hd; omega)
    (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))

/-- Window 2 of 8 of cover_chunk49: every even offset from 491250000 through 492499998
has a prime small complement in the banded list. -/
theorem cover_chunk49_w2 : ∀ x : ℕ, 491250000 ≤ x → x ≤ 492499998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact LeanLab.DtRS1998.Certificate294.offset_window
    (x0 := 491250000) (x1 := 492499998) (lo := 491250189) (W := 1649349)
    (Ds := offsets) (by norm_num)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (fun d hd => by have hb := offset_bounds d hd; omega)
    (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))

/-- Window 3 of 8 of cover_chunk49: every even offset from 492500000 through 493749998
has a prime small complement in the banded list. -/
theorem cover_chunk49_w3 : ∀ x : ℕ, 492500000 ≤ x → x ≤ 493749998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact LeanLab.DtRS1998.Certificate294.offset_window
    (x0 := 492500000) (x1 := 493749998) (lo := 492500189) (W := 1649349)
    (Ds := offsets) (by norm_num)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (fun d hd => by have hb := offset_bounds d hd; omega)
    (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))

/-- Window 4 of 8 of cover_chunk49: every even offset from 493750000 through 494999998
has a prime small complement in the banded list. -/
theorem cover_chunk49_w4 : ∀ x : ℕ, 493750000 ≤ x → x ≤ 494999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact LeanLab.DtRS1998.Certificate294.offset_window
    (x0 := 493750000) (x1 := 494999998) (lo := 493750189) (W := 1649349)
    (Ds := offsets) (by norm_num)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (fun d hd => by have hb := offset_bounds d hd; omega)
    (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))

/-- Window 5 of 8 of cover_chunk49: every even offset from 495000000 through 496249998
has a prime small complement in the banded list. -/
theorem cover_chunk49_w5 : ∀ x : ℕ, 495000000 ≤ x → x ≤ 496249998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact LeanLab.DtRS1998.Certificate294.offset_window
    (x0 := 495000000) (x1 := 496249998) (lo := 495000189) (W := 1649349)
    (Ds := offsets) (by norm_num)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (fun d hd => by have hb := offset_bounds d hd; omega)
    (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))

/-- Window 6 of 8 of cover_chunk49: every even offset from 496250000 through 497499998
has a prime small complement in the banded list. -/
theorem cover_chunk49_w6 : ∀ x : ℕ, 496250000 ≤ x → x ≤ 497499998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact LeanLab.DtRS1998.Certificate294.offset_window
    (x0 := 496250000) (x1 := 497499998) (lo := 496250189) (W := 1649349)
    (Ds := offsets) (by norm_num)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (fun d hd => by have hb := offset_bounds d hd; omega)
    (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))

/-- Window 7 of 8 of cover_chunk49: every even offset from 497500000 through 498749998
has a prime small complement in the banded list. -/
theorem cover_chunk49_w7 : ∀ x : ℕ, 497500000 ≤ x → x ≤ 498749998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact LeanLab.DtRS1998.Certificate294.offset_window
    (x0 := 497500000) (x1 := 498749998) (lo := 497500189) (W := 1649349)
    (Ds := offsets) (by norm_num)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (fun d hd => by have hb := offset_bounds d hd; omega)
    (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))

/-- Window 8 of 8 of cover_chunk49: every even offset from 498750000 through 499999998
has a prime small complement in the banded list. -/
theorem cover_chunk49_w8 : ∀ x : ℕ, 498750000 ≤ x → x ≤ 499999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact LeanLab.DtRS1998.Certificate294.offset_window
    (x0 := 498750000) (x1 := 499999998) (lo := 498750189) (W := 1649349)
    (Ds := offsets) (by norm_num)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (fun d hd => by have hb := offset_bounds d hd; omega)
    (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))

/-- Assembly of the eight windows, character for character the statement of
cover_chunk49: every even offset from 490000000 through 499999998 has a prime small
complement in the banded list. -/
theorem cover_chunk49_F7974 : ∀ x : ℕ, 490000000 ≤ x → x ≤ 499999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hlo hhi he
  have hcases : (490000000 ≤ x ∧ x ≤ 491249998) ∨
      (491250000 ≤ x ∧ x ≤ 492499998) ∨
      (492500000 ≤ x ∧ x ≤ 493749998) ∨
      (493750000 ≤ x ∧ x ≤ 494999998) ∨
      (495000000 ≤ x ∧ x ≤ 496249998) ∨
      (496250000 ≤ x ∧ x ≤ 497499998) ∨
      (497500000 ≤ x ∧ x ≤ 498749998) ∨
      (498750000 ≤ x ∧ x ≤ 499999998) := by
    omega
  rcases hcases with h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8
  · exact cover_chunk49_w1 x h1.1 h1.2 he
  · exact cover_chunk49_w2 x h2.1 h2.2 he
  · exact cover_chunk49_w3 x h3.1 h3.2 he
  · exact cover_chunk49_w4 x h4.1 h4.2 he
  · exact cover_chunk49_w5 x h5.1 h5.2 he
  · exact cover_chunk49_w6 x h6.1 h6.2 he
  · exact cover_chunk49_w7 x h7.1 h7.2 he
  · exact cover_chunk49_w8 x h8.1 h8.2 he

/-- Window 1 of 8 of cover_chunk50: every even offset from 500000000 through 501249998
has a prime small complement in the banded list. -/
theorem cover_chunk50_w1 : ∀ x : ℕ, 500000000 ≤ x → x ≤ 501249998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact LeanLab.DtRS1998.Certificate294.offset_window
    (x0 := 500000000) (x1 := 501249998) (lo := 500000189) (W := 1649349)
    (Ds := offsets) (by norm_num)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (fun d hd => by have hb := offset_bounds d hd; omega)
    (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))

/-- Window 2 of 8 of cover_chunk50: every even offset from 501250000 through 502499998
has a prime small complement in the banded list. -/
theorem cover_chunk50_w2 : ∀ x : ℕ, 501250000 ≤ x → x ≤ 502499998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact LeanLab.DtRS1998.Certificate294.offset_window
    (x0 := 501250000) (x1 := 502499998) (lo := 501250189) (W := 1649349)
    (Ds := offsets) (by norm_num)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (fun d hd => by have hb := offset_bounds d hd; omega)
    (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))

/-- Window 3 of 8 of cover_chunk50: every even offset from 502500000 through 503749998
has a prime small complement in the banded list. -/
theorem cover_chunk50_w3 : ∀ x : ℕ, 502500000 ≤ x → x ≤ 503749998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact LeanLab.DtRS1998.Certificate294.offset_window
    (x0 := 502500000) (x1 := 503749998) (lo := 502500189) (W := 1649349)
    (Ds := offsets) (by norm_num)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (fun d hd => by have hb := offset_bounds d hd; omega)
    (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))

/-- Window 4 of 8 of cover_chunk50: every even offset from 503750000 through 504999998
has a prime small complement in the banded list. -/
theorem cover_chunk50_w4 : ∀ x : ℕ, 503750000 ≤ x → x ≤ 504999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact LeanLab.DtRS1998.Certificate294.offset_window
    (x0 := 503750000) (x1 := 504999998) (lo := 503750189) (W := 1649349)
    (Ds := offsets) (by norm_num)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (fun d hd => by have hb := offset_bounds d hd; omega)
    (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))

/-- Window 5 of 8 of cover_chunk50: every even offset from 505000000 through 506249998
has a prime small complement in the banded list. -/
theorem cover_chunk50_w5 : ∀ x : ℕ, 505000000 ≤ x → x ≤ 506249998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact LeanLab.DtRS1998.Certificate294.offset_window
    (x0 := 505000000) (x1 := 506249998) (lo := 505000189) (W := 1649349)
    (Ds := offsets) (by norm_num)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (fun d hd => by have hb := offset_bounds d hd; omega)
    (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))

/-- Window 6 of 8 of cover_chunk50: every even offset from 506250000 through 507499998
has a prime small complement in the banded list. -/
theorem cover_chunk50_w6 : ∀ x : ℕ, 506250000 ≤ x → x ≤ 507499998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact LeanLab.DtRS1998.Certificate294.offset_window
    (x0 := 506250000) (x1 := 507499998) (lo := 506250189) (W := 1649349)
    (Ds := offsets) (by norm_num)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (fun d hd => by have hb := offset_bounds d hd; omega)
    (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))

/-- Window 7 of 8 of cover_chunk50: every even offset from 507500000 through 508749998
has a prime small complement in the banded list. -/
theorem cover_chunk50_w7 : ∀ x : ℕ, 507500000 ≤ x → x ≤ 508749998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact LeanLab.DtRS1998.Certificate294.offset_window
    (x0 := 507500000) (x1 := 508749998) (lo := 507500189) (W := 1649349)
    (Ds := offsets) (by norm_num)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (fun d hd => by have hb := offset_bounds d hd; omega)
    (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))

/-- Window 8 of 8 of cover_chunk50: every even offset from 508750000 through 509999998
has a prime small complement in the banded list. -/
theorem cover_chunk50_w8 : ∀ x : ℕ, 508750000 ≤ x → x ≤ 509999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact LeanLab.DtRS1998.Certificate294.offset_window
    (x0 := 508750000) (x1 := 509999998) (lo := 508750189) (W := 1649349)
    (Ds := offsets) (by norm_num)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (fun d hd => by have hb := offset_bounds d hd; omega)
    (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))

/-- Assembly of the eight windows, character for character the statement of
cover_chunk50: every even offset from 500000000 through 509999998 has a prime small
complement in the banded list. -/
theorem cover_chunk50_F7974 : ∀ x : ℕ, 500000000 ≤ x → x ≤ 509999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hlo hhi he
  have hcases : (500000000 ≤ x ∧ x ≤ 501249998) ∨
      (501250000 ≤ x ∧ x ≤ 502499998) ∨
      (502500000 ≤ x ∧ x ≤ 503749998) ∨
      (503750000 ≤ x ∧ x ≤ 504999998) ∨
      (505000000 ≤ x ∧ x ≤ 506249998) ∨
      (506250000 ≤ x ∧ x ≤ 507499998) ∨
      (507500000 ≤ x ∧ x ≤ 508749998) ∨
      (508750000 ≤ x ∧ x ≤ 509999998) := by
    omega
  rcases hcases with h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8
  · exact cover_chunk50_w1 x h1.1 h1.2 he
  · exact cover_chunk50_w2 x h2.1 h2.2 he
  · exact cover_chunk50_w3 x h3.1 h3.2 he
  · exact cover_chunk50_w4 x h4.1 h4.2 he
  · exact cover_chunk50_w5 x h5.1 h5.2 he
  · exact cover_chunk50_w6 x h6.1 h6.2 he
  · exact cover_chunk50_w7 x h7.1 h7.2 he
  · exact cover_chunk50_w8 x h8.1 h8.2 he

/-- Window 1 of 8 of cover_chunk51: every even offset from 510000000 through 511249998
has a prime small complement in the banded list. -/
theorem cover_chunk51_w1 : ∀ x : ℕ, 510000000 ≤ x → x ≤ 511249998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact LeanLab.DtRS1998.Certificate294.offset_window
    (x0 := 510000000) (x1 := 511249998) (lo := 510000189) (W := 1649349)
    (Ds := offsets) (by norm_num)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (fun d hd => by have hb := offset_bounds d hd; omega)
    (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))

/-- Window 2 of 8 of cover_chunk51: every even offset from 511250000 through 512499998
has a prime small complement in the banded list. -/
theorem cover_chunk51_w2 : ∀ x : ℕ, 511250000 ≤ x → x ≤ 512499998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact LeanLab.DtRS1998.Certificate294.offset_window
    (x0 := 511250000) (x1 := 512499998) (lo := 511250189) (W := 1649349)
    (Ds := offsets) (by norm_num)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (fun d hd => by have hb := offset_bounds d hd; omega)
    (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))

/-- Window 3 of 8 of cover_chunk51: every even offset from 512500000 through 513749998
has a prime small complement in the banded list. -/
theorem cover_chunk51_w3 : ∀ x : ℕ, 512500000 ≤ x → x ≤ 513749998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact LeanLab.DtRS1998.Certificate294.offset_window
    (x0 := 512500000) (x1 := 513749998) (lo := 512500189) (W := 1649349)
    (Ds := offsets) (by norm_num)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (fun d hd => by have hb := offset_bounds d hd; omega)
    (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))

/-- Window 4 of 8 of cover_chunk51: every even offset from 513750000 through 514999998
has a prime small complement in the banded list. -/
theorem cover_chunk51_w4 : ∀ x : ℕ, 513750000 ≤ x → x ≤ 514999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact LeanLab.DtRS1998.Certificate294.offset_window
    (x0 := 513750000) (x1 := 514999998) (lo := 513750189) (W := 1649349)
    (Ds := offsets) (by norm_num)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (fun d hd => by have hb := offset_bounds d hd; omega)
    (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))

/-- Window 5 of 8 of cover_chunk51: every even offset from 515000000 through 516249998
has a prime small complement in the banded list. -/
theorem cover_chunk51_w5 : ∀ x : ℕ, 515000000 ≤ x → x ≤ 516249998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact LeanLab.DtRS1998.Certificate294.offset_window
    (x0 := 515000000) (x1 := 516249998) (lo := 515000189) (W := 1649349)
    (Ds := offsets) (by norm_num)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (fun d hd => by have hb := offset_bounds d hd; omega)
    (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))

/-- Window 6 of 8 of cover_chunk51: every even offset from 516250000 through 517499998
has a prime small complement in the banded list. -/
theorem cover_chunk51_w6 : ∀ x : ℕ, 516250000 ≤ x → x ≤ 517499998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact LeanLab.DtRS1998.Certificate294.offset_window
    (x0 := 516250000) (x1 := 517499998) (lo := 516250189) (W := 1649349)
    (Ds := offsets) (by norm_num)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (fun d hd => by have hb := offset_bounds d hd; omega)
    (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))

/-- Window 7 of 8 of cover_chunk51: every even offset from 517500000 through 518749998
has a prime small complement in the banded list. -/
theorem cover_chunk51_w7 : ∀ x : ℕ, 517500000 ≤ x → x ≤ 518749998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact LeanLab.DtRS1998.Certificate294.offset_window
    (x0 := 517500000) (x1 := 518749998) (lo := 517500189) (W := 1649349)
    (Ds := offsets) (by norm_num)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (fun d hd => by have hb := offset_bounds d hd; omega)
    (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))

/-- Window 8 of 8 of cover_chunk51: every even offset from 518750000 through 519999998
has a prime small complement in the banded list. -/
theorem cover_chunk51_w8 : ∀ x : ℕ, 518750000 ≤ x → x ≤ 519999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact LeanLab.DtRS1998.Certificate294.offset_window
    (x0 := 518750000) (x1 := 519999998) (lo := 518750189) (W := 1649349)
    (Ds := offsets) (by norm_num)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (fun d hd => by have hb := offset_bounds d hd; omega)
    (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))

/-- Assembly of the eight windows, character for character the statement of
cover_chunk51: every even offset from 510000000 through 519999998 has a prime small
complement in the banded list. -/
theorem cover_chunk51_F7974 : ∀ x : ℕ, 510000000 ≤ x → x ≤ 519999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hlo hhi he
  have hcases : (510000000 ≤ x ∧ x ≤ 511249998) ∨
      (511250000 ≤ x ∧ x ≤ 512499998) ∨
      (512500000 ≤ x ∧ x ≤ 513749998) ∨
      (513750000 ≤ x ∧ x ≤ 514999998) ∨
      (515000000 ≤ x ∧ x ≤ 516249998) ∨
      (516250000 ≤ x ∧ x ≤ 517499998) ∨
      (517500000 ≤ x ∧ x ≤ 518749998) ∨
      (518750000 ≤ x ∧ x ≤ 519999998) := by
    omega
  rcases hcases with h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8
  · exact cover_chunk51_w1 x h1.1 h1.2 he
  · exact cover_chunk51_w2 x h2.1 h2.2 he
  · exact cover_chunk51_w3 x h3.1 h3.2 he
  · exact cover_chunk51_w4 x h4.1 h4.2 he
  · exact cover_chunk51_w5 x h5.1 h5.2 he
  · exact cover_chunk51_w6 x h6.1 h6.2 he
  · exact cover_chunk51_w7 x h7.1 h7.2 he
  · exact cover_chunk51_w8 x h8.1 h8.2 he

/-- Window 1 of 8 of cover_chunk52: every even offset from 520000000 through 521249998
has a prime small complement in the banded list. -/
theorem cover_chunk52_w1 : ∀ x : ℕ, 520000000 ≤ x → x ≤ 521249998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact LeanLab.DtRS1998.Certificate294.offset_window
    (x0 := 520000000) (x1 := 521249998) (lo := 520000189) (W := 1649349)
    (Ds := offsets) (by norm_num)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (fun d hd => by have hb := offset_bounds d hd; omega)
    (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))

/-- Window 2 of 8 of cover_chunk52: every even offset from 521250000 through 522499998
has a prime small complement in the banded list. -/
theorem cover_chunk52_w2 : ∀ x : ℕ, 521250000 ≤ x → x ≤ 522499998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact LeanLab.DtRS1998.Certificate294.offset_window
    (x0 := 521250000) (x1 := 522499998) (lo := 521250189) (W := 1649349)
    (Ds := offsets) (by norm_num)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (fun d hd => by have hb := offset_bounds d hd; omega)
    (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))

/-- Window 3 of 8 of cover_chunk52: every even offset from 522500000 through 523749998
has a prime small complement in the banded list. -/
theorem cover_chunk52_w3 : ∀ x : ℕ, 522500000 ≤ x → x ≤ 523749998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact LeanLab.DtRS1998.Certificate294.offset_window
    (x0 := 522500000) (x1 := 523749998) (lo := 522500189) (W := 1649349)
    (Ds := offsets) (by norm_num)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (fun d hd => by have hb := offset_bounds d hd; omega)
    (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))

/-- Window 4 of 8 of cover_chunk52: every even offset from 523750000 through 524999998
has a prime small complement in the banded list. -/
theorem cover_chunk52_w4 : ∀ x : ℕ, 523750000 ≤ x → x ≤ 524999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact LeanLab.DtRS1998.Certificate294.offset_window
    (x0 := 523750000) (x1 := 524999998) (lo := 523750189) (W := 1649349)
    (Ds := offsets) (by norm_num)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (fun d hd => by have hb := offset_bounds d hd; omega)
    (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))

/-- Window 5 of 8 of cover_chunk52: every even offset from 525000000 through 526249998
has a prime small complement in the banded list. -/
theorem cover_chunk52_w5 : ∀ x : ℕ, 525000000 ≤ x → x ≤ 526249998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact LeanLab.DtRS1998.Certificate294.offset_window
    (x0 := 525000000) (x1 := 526249998) (lo := 525000189) (W := 1649349)
    (Ds := offsets) (by norm_num)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (fun d hd => by have hb := offset_bounds d hd; omega)
    (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))

/-- Window 6 of 8 of cover_chunk52: every even offset from 526250000 through 527499998
has a prime small complement in the banded list. -/
theorem cover_chunk52_w6 : ∀ x : ℕ, 526250000 ≤ x → x ≤ 527499998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact LeanLab.DtRS1998.Certificate294.offset_window
    (x0 := 526250000) (x1 := 527499998) (lo := 526250189) (W := 1649349)
    (Ds := offsets) (by norm_num)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (fun d hd => by have hb := offset_bounds d hd; omega)
    (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))

/-- Window 7 of 8 of cover_chunk52: every even offset from 527500000 through 528749998
has a prime small complement in the banded list. -/
theorem cover_chunk52_w7 : ∀ x : ℕ, 527500000 ≤ x → x ≤ 528749998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact LeanLab.DtRS1998.Certificate294.offset_window
    (x0 := 527500000) (x1 := 528749998) (lo := 527500189) (W := 1649349)
    (Ds := offsets) (by norm_num)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (fun d hd => by have hb := offset_bounds d hd; omega)
    (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))

/-- Window 8 of 8 of cover_chunk52: every even offset from 528750000 through 529999998
has a prime small complement in the banded list. -/
theorem cover_chunk52_w8 : ∀ x : ℕ, 528750000 ≤ x → x ≤ 529999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact LeanLab.DtRS1998.Certificate294.offset_window
    (x0 := 528750000) (x1 := 529999998) (lo := 528750189) (W := 1649349)
    (Ds := offsets) (by norm_num)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (fun d hd => by have hb := offset_bounds d hd; omega)
    (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))

/-- Assembly of the eight windows, character for character the statement of
cover_chunk52: every even offset from 520000000 through 529999998 has a prime small
complement in the banded list. -/
theorem cover_chunk52_F7974 : ∀ x : ℕ, 520000000 ≤ x → x ≤ 529999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hlo hhi he
  have hcases : (520000000 ≤ x ∧ x ≤ 521249998) ∨
      (521250000 ≤ x ∧ x ≤ 522499998) ∨
      (522500000 ≤ x ∧ x ≤ 523749998) ∨
      (523750000 ≤ x ∧ x ≤ 524999998) ∨
      (525000000 ≤ x ∧ x ≤ 526249998) ∨
      (526250000 ≤ x ∧ x ≤ 527499998) ∨
      (527500000 ≤ x ∧ x ≤ 528749998) ∨
      (528750000 ≤ x ∧ x ≤ 529999998) := by
    omega
  rcases hcases with h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8
  · exact cover_chunk52_w1 x h1.1 h1.2 he
  · exact cover_chunk52_w2 x h2.1 h2.2 he
  · exact cover_chunk52_w3 x h3.1 h3.2 he
  · exact cover_chunk52_w4 x h4.1 h4.2 he
  · exact cover_chunk52_w5 x h5.1 h5.2 he
  · exact cover_chunk52_w6 x h6.1 h6.2 he
  · exact cover_chunk52_w7 x h7.1 h7.2 he
  · exact cover_chunk52_w8 x h8.1 h8.2 he

/-- Window 1 of 8 of cover_chunk53: every even offset from 530000000 through 531249998
has a prime small complement in the banded list. -/
theorem cover_chunk53_w1 : ∀ x : ℕ, 530000000 ≤ x → x ≤ 531249998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact LeanLab.DtRS1998.Certificate294.offset_window
    (x0 := 530000000) (x1 := 531249998) (lo := 530000189) (W := 1649349)
    (Ds := offsets) (by norm_num)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (fun d hd => by have hb := offset_bounds d hd; omega)
    (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))

/-- Window 2 of 8 of cover_chunk53: every even offset from 531250000 through 532499998
has a prime small complement in the banded list. -/
theorem cover_chunk53_w2 : ∀ x : ℕ, 531250000 ≤ x → x ≤ 532499998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact LeanLab.DtRS1998.Certificate294.offset_window
    (x0 := 531250000) (x1 := 532499998) (lo := 531250189) (W := 1649349)
    (Ds := offsets) (by norm_num)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (fun d hd => by have hb := offset_bounds d hd; omega)
    (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))

/-- Window 3 of 8 of cover_chunk53: every even offset from 532500000 through 533749998
has a prime small complement in the banded list. -/
theorem cover_chunk53_w3 : ∀ x : ℕ, 532500000 ≤ x → x ≤ 533749998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact LeanLab.DtRS1998.Certificate294.offset_window
    (x0 := 532500000) (x1 := 533749998) (lo := 532500189) (W := 1649349)
    (Ds := offsets) (by norm_num)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (fun d hd => by have hb := offset_bounds d hd; omega)
    (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))

/-- Window 4 of 8 of cover_chunk53: every even offset from 533750000 through 534999998
has a prime small complement in the banded list. -/
theorem cover_chunk53_w4 : ∀ x : ℕ, 533750000 ≤ x → x ≤ 534999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact LeanLab.DtRS1998.Certificate294.offset_window
    (x0 := 533750000) (x1 := 534999998) (lo := 533750189) (W := 1649349)
    (Ds := offsets) (by norm_num)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (fun d hd => by have hb := offset_bounds d hd; omega)
    (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))

/-- Window 5 of 8 of cover_chunk53: every even offset from 535000000 through 536249998
has a prime small complement in the banded list. -/
theorem cover_chunk53_w5 : ∀ x : ℕ, 535000000 ≤ x → x ≤ 536249998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact LeanLab.DtRS1998.Certificate294.offset_window
    (x0 := 535000000) (x1 := 536249998) (lo := 535000189) (W := 1649349)
    (Ds := offsets) (by norm_num)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (fun d hd => by have hb := offset_bounds d hd; omega)
    (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))

/-- Window 6 of 8 of cover_chunk53: every even offset from 536250000 through 537499998
has a prime small complement in the banded list. -/
theorem cover_chunk53_w6 : ∀ x : ℕ, 536250000 ≤ x → x ≤ 537499998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact LeanLab.DtRS1998.Certificate294.offset_window
    (x0 := 536250000) (x1 := 537499998) (lo := 536250189) (W := 1649349)
    (Ds := offsets) (by norm_num)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (fun d hd => by have hb := offset_bounds d hd; omega)
    (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))

/-- Window 7 of 8 of cover_chunk53: every even offset from 537500000 through 538749998
has a prime small complement in the banded list. -/
theorem cover_chunk53_w7 : ∀ x : ℕ, 537500000 ≤ x → x ≤ 538749998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact LeanLab.DtRS1998.Certificate294.offset_window
    (x0 := 537500000) (x1 := 538749998) (lo := 537500189) (W := 1649349)
    (Ds := offsets) (by norm_num)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (fun d hd => by have hb := offset_bounds d hd; omega)
    (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))

/-- Window 8 of 8 of cover_chunk53: every even offset from 538750000 through 539999998
has a prime small complement in the banded list. -/
theorem cover_chunk53_w8 : ∀ x : ℕ, 538750000 ≤ x → x ≤ 539999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact LeanLab.DtRS1998.Certificate294.offset_window
    (x0 := 538750000) (x1 := 539999998) (lo := 538750189) (W := 1649349)
    (Ds := offsets) (by norm_num)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (fun d hd => by have hb := offset_bounds d hd; omega)
    (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))

/-- Assembly of the eight windows, character for character the statement of
cover_chunk53: every even offset from 530000000 through 539999998 has a prime small
complement in the banded list. -/
theorem cover_chunk53_F7974 : ∀ x : ℕ, 530000000 ≤ x → x ≤ 539999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hlo hhi he
  have hcases : (530000000 ≤ x ∧ x ≤ 531249998) ∨
      (531250000 ≤ x ∧ x ≤ 532499998) ∨
      (532500000 ≤ x ∧ x ≤ 533749998) ∨
      (533750000 ≤ x ∧ x ≤ 534999998) ∨
      (535000000 ≤ x ∧ x ≤ 536249998) ∨
      (536250000 ≤ x ∧ x ≤ 537499998) ∨
      (537500000 ≤ x ∧ x ≤ 538749998) ∨
      (538750000 ≤ x ∧ x ≤ 539999998) := by
    omega
  rcases hcases with h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8
  · exact cover_chunk53_w1 x h1.1 h1.2 he
  · exact cover_chunk53_w2 x h2.1 h2.2 he
  · exact cover_chunk53_w3 x h3.1 h3.2 he
  · exact cover_chunk53_w4 x h4.1 h4.2 he
  · exact cover_chunk53_w5 x h5.1 h5.2 he
  · exact cover_chunk53_w6 x h6.1 h6.2 he
  · exact cover_chunk53_w7 x h7.1 h7.2 he
  · exact cover_chunk53_w8 x h8.1 h8.2 he

/-- Window 1 of 8 of cover_chunk54: every even offset from 540000000 through 541249998
has a prime small complement in the banded list. -/
theorem cover_chunk54_w1 : ∀ x : ℕ, 540000000 ≤ x → x ≤ 541249998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact LeanLab.DtRS1998.Certificate294.offset_window
    (x0 := 540000000) (x1 := 541249998) (lo := 540000189) (W := 1649349)
    (Ds := offsets) (by norm_num)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (fun d hd => by have hb := offset_bounds d hd; omega)
    (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))

/-- Window 2 of 8 of cover_chunk54: every even offset from 541250000 through 542499998
has a prime small complement in the banded list. -/
theorem cover_chunk54_w2 : ∀ x : ℕ, 541250000 ≤ x → x ≤ 542499998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact LeanLab.DtRS1998.Certificate294.offset_window
    (x0 := 541250000) (x1 := 542499998) (lo := 541250189) (W := 1649349)
    (Ds := offsets) (by norm_num)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (fun d hd => by have hb := offset_bounds d hd; omega)
    (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))

/-- Window 3 of 8 of cover_chunk54: every even offset from 542500000 through 543749998
has a prime small complement in the banded list. -/
theorem cover_chunk54_w3 : ∀ x : ℕ, 542500000 ≤ x → x ≤ 543749998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact LeanLab.DtRS1998.Certificate294.offset_window
    (x0 := 542500000) (x1 := 543749998) (lo := 542500189) (W := 1649349)
    (Ds := offsets) (by norm_num)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (fun d hd => by have hb := offset_bounds d hd; omega)
    (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))

/-- Window 4 of 8 of cover_chunk54: every even offset from 543750000 through 544999998
has a prime small complement in the banded list. -/
theorem cover_chunk54_w4 : ∀ x : ℕ, 543750000 ≤ x → x ≤ 544999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact LeanLab.DtRS1998.Certificate294.offset_window
    (x0 := 543750000) (x1 := 544999998) (lo := 543750189) (W := 1649349)
    (Ds := offsets) (by norm_num)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (fun d hd => by have hb := offset_bounds d hd; omega)
    (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))

/-- Window 5 of 8 of cover_chunk54: every even offset from 545000000 through 546249998
has a prime small complement in the banded list. -/
theorem cover_chunk54_w5 : ∀ x : ℕ, 545000000 ≤ x → x ≤ 546249998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact LeanLab.DtRS1998.Certificate294.offset_window
    (x0 := 545000000) (x1 := 546249998) (lo := 545000189) (W := 1649349)
    (Ds := offsets) (by norm_num)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (fun d hd => by have hb := offset_bounds d hd; omega)
    (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))

/-- Window 6 of 8 of cover_chunk54: every even offset from 546250000 through 547499998
has a prime small complement in the banded list. -/
theorem cover_chunk54_w6 : ∀ x : ℕ, 546250000 ≤ x → x ≤ 547499998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact LeanLab.DtRS1998.Certificate294.offset_window
    (x0 := 546250000) (x1 := 547499998) (lo := 546250189) (W := 1649349)
    (Ds := offsets) (by norm_num)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (fun d hd => by have hb := offset_bounds d hd; omega)
    (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))

/-- Window 7 of 8 of cover_chunk54: every even offset from 547500000 through 548749998
has a prime small complement in the banded list. -/
theorem cover_chunk54_w7 : ∀ x : ℕ, 547500000 ≤ x → x ≤ 548749998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact LeanLab.DtRS1998.Certificate294.offset_window
    (x0 := 547500000) (x1 := 548749998) (lo := 547500189) (W := 1649349)
    (Ds := offsets) (by norm_num)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (fun d hd => by have hb := offset_bounds d hd; omega)
    (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))

/-- Window 8 of 8 of cover_chunk54: every even offset from 548750000 through 549999998
has a prime small complement in the banded list. -/
theorem cover_chunk54_w8 : ∀ x : ℕ, 548750000 ≤ x → x ≤ 549999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact LeanLab.DtRS1998.Certificate294.offset_window
    (x0 := 548750000) (x1 := 549999998) (lo := 548750189) (W := 1649349)
    (Ds := offsets) (by norm_num)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (fun d hd => by have hb := offset_bounds d hd; omega)
    (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))

/-- Assembly of the eight windows, character for character the statement of
cover_chunk54: every even offset from 540000000 through 549999998 has a prime small
complement in the banded list. -/
theorem cover_chunk54_F7974 : ∀ x : ℕ, 540000000 ≤ x → x ≤ 549999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hlo hhi he
  have hcases : (540000000 ≤ x ∧ x ≤ 541249998) ∨
      (541250000 ≤ x ∧ x ≤ 542499998) ∨
      (542500000 ≤ x ∧ x ≤ 543749998) ∨
      (543750000 ≤ x ∧ x ≤ 544999998) ∨
      (545000000 ≤ x ∧ x ≤ 546249998) ∨
      (546250000 ≤ x ∧ x ≤ 547499998) ∨
      (547500000 ≤ x ∧ x ≤ 548749998) ∨
      (548750000 ≤ x ∧ x ≤ 549999998) := by
    omega
  rcases hcases with h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8
  · exact cover_chunk54_w1 x h1.1 h1.2 he
  · exact cover_chunk54_w2 x h2.1 h2.2 he
  · exact cover_chunk54_w3 x h3.1 h3.2 he
  · exact cover_chunk54_w4 x h4.1 h4.2 he
  · exact cover_chunk54_w5 x h5.1 h5.2 he
  · exact cover_chunk54_w6 x h6.1 h6.2 he
  · exact cover_chunk54_w7 x h7.1 h7.2 he
  · exact cover_chunk54_w8 x h8.1 h8.2 he

/-- Window 1 of 8 of cover_chunk55: every even offset from 550000000 through 551249998
has a prime small complement in the banded list. -/
theorem cover_chunk55_w1 : ∀ x : ℕ, 550000000 ≤ x → x ≤ 551249998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact LeanLab.DtRS1998.Certificate294.offset_window
    (x0 := 550000000) (x1 := 551249998) (lo := 550000189) (W := 1649349)
    (Ds := offsets) (by norm_num)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (fun d hd => by have hb := offset_bounds d hd; omega)
    (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))

/-- Window 2 of 8 of cover_chunk55: every even offset from 551250000 through 552499998
has a prime small complement in the banded list. -/
theorem cover_chunk55_w2 : ∀ x : ℕ, 551250000 ≤ x → x ≤ 552499998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact LeanLab.DtRS1998.Certificate294.offset_window
    (x0 := 551250000) (x1 := 552499998) (lo := 551250189) (W := 1649349)
    (Ds := offsets) (by norm_num)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (fun d hd => by have hb := offset_bounds d hd; omega)
    (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))

/-- Window 3 of 8 of cover_chunk55: every even offset from 552500000 through 553749998
has a prime small complement in the banded list. -/
theorem cover_chunk55_w3 : ∀ x : ℕ, 552500000 ≤ x → x ≤ 553749998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact LeanLab.DtRS1998.Certificate294.offset_window
    (x0 := 552500000) (x1 := 553749998) (lo := 552500189) (W := 1649349)
    (Ds := offsets) (by norm_num)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (fun d hd => by have hb := offset_bounds d hd; omega)
    (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))

/-- Window 4 of 8 of cover_chunk55: every even offset from 553750000 through 554999998
has a prime small complement in the banded list. -/
theorem cover_chunk55_w4 : ∀ x : ℕ, 553750000 ≤ x → x ≤ 554999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact LeanLab.DtRS1998.Certificate294.offset_window
    (x0 := 553750000) (x1 := 554999998) (lo := 553750189) (W := 1649349)
    (Ds := offsets) (by norm_num)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (fun d hd => by have hb := offset_bounds d hd; omega)
    (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))

/-- Window 5 of 8 of cover_chunk55: every even offset from 555000000 through 556249998
has a prime small complement in the banded list. -/
theorem cover_chunk55_w5 : ∀ x : ℕ, 555000000 ≤ x → x ≤ 556249998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact LeanLab.DtRS1998.Certificate294.offset_window
    (x0 := 555000000) (x1 := 556249998) (lo := 555000189) (W := 1649349)
    (Ds := offsets) (by norm_num)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (fun d hd => by have hb := offset_bounds d hd; omega)
    (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))

/-- Window 6 of 8 of cover_chunk55: every even offset from 556250000 through 557499998
has a prime small complement in the banded list. -/
theorem cover_chunk55_w6 : ∀ x : ℕ, 556250000 ≤ x → x ≤ 557499998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact LeanLab.DtRS1998.Certificate294.offset_window
    (x0 := 556250000) (x1 := 557499998) (lo := 556250189) (W := 1649349)
    (Ds := offsets) (by norm_num)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (fun d hd => by have hb := offset_bounds d hd; omega)
    (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))

/-- Window 7 of 8 of cover_chunk55: every even offset from 557500000 through 558749998
has a prime small complement in the banded list. -/
theorem cover_chunk55_w7 : ∀ x : ℕ, 557500000 ≤ x → x ≤ 558749998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact LeanLab.DtRS1998.Certificate294.offset_window
    (x0 := 557500000) (x1 := 558749998) (lo := 557500189) (W := 1649349)
    (Ds := offsets) (by norm_num)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (fun d hd => by have hb := offset_bounds d hd; omega)
    (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))

/-- Window 8 of 8 of cover_chunk55: every even offset from 558750000 through 559999998
has a prime small complement in the banded list. -/
theorem cover_chunk55_w8 : ∀ x : ℕ, 558750000 ≤ x → x ≤ 559999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact LeanLab.DtRS1998.Certificate294.offset_window
    (x0 := 558750000) (x1 := 559999998) (lo := 558750189) (W := 1649349)
    (Ds := offsets) (by norm_num)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (fun d hd => by have hb := offset_bounds d hd; omega)
    (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))

/-- Assembly of the eight windows, character for character the statement of
cover_chunk55: every even offset from 550000000 through 559999998 has a prime small
complement in the banded list. -/
theorem cover_chunk55_F7974 : ∀ x : ℕ, 550000000 ≤ x → x ≤ 559999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hlo hhi he
  have hcases : (550000000 ≤ x ∧ x ≤ 551249998) ∨
      (551250000 ≤ x ∧ x ≤ 552499998) ∨
      (552500000 ≤ x ∧ x ≤ 553749998) ∨
      (553750000 ≤ x ∧ x ≤ 554999998) ∨
      (555000000 ≤ x ∧ x ≤ 556249998) ∨
      (556250000 ≤ x ∧ x ≤ 557499998) ∨
      (557500000 ≤ x ∧ x ≤ 558749998) ∨
      (558750000 ≤ x ∧ x ≤ 559999998) := by
    omega
  rcases hcases with h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8
  · exact cover_chunk55_w1 x h1.1 h1.2 he
  · exact cover_chunk55_w2 x h2.1 h2.2 he
  · exact cover_chunk55_w3 x h3.1 h3.2 he
  · exact cover_chunk55_w4 x h4.1 h4.2 he
  · exact cover_chunk55_w5 x h5.1 h5.2 he
  · exact cover_chunk55_w6 x h6.1 h6.2 he
  · exact cover_chunk55_w7 x h7.1 h7.2 he
  · exact cover_chunk55_w8 x h8.1 h8.2 he

/-- Window 1 of 8 of cover_chunk56: every even offset from 560000000 through 561249998
has a prime small complement in the banded list. -/
theorem cover_chunk56_w1 : ∀ x : ℕ, 560000000 ≤ x → x ≤ 561249998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact LeanLab.DtRS1998.Certificate294.offset_window
    (x0 := 560000000) (x1 := 561249998) (lo := 560000189) (W := 1649349)
    (Ds := offsets) (by norm_num)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (fun d hd => by have hb := offset_bounds d hd; omega)
    (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))

/-- Window 2 of 8 of cover_chunk56: every even offset from 561250000 through 562499998
has a prime small complement in the banded list. -/
theorem cover_chunk56_w2 : ∀ x : ℕ, 561250000 ≤ x → x ≤ 562499998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact LeanLab.DtRS1998.Certificate294.offset_window
    (x0 := 561250000) (x1 := 562499998) (lo := 561250189) (W := 1649349)
    (Ds := offsets) (by norm_num)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (fun d hd => by have hb := offset_bounds d hd; omega)
    (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))

/-- Window 3 of 8 of cover_chunk56: every even offset from 562500000 through 563749998
has a prime small complement in the banded list. -/
theorem cover_chunk56_w3 : ∀ x : ℕ, 562500000 ≤ x → x ≤ 563749998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact LeanLab.DtRS1998.Certificate294.offset_window
    (x0 := 562500000) (x1 := 563749998) (lo := 562500189) (W := 1649349)
    (Ds := offsets) (by norm_num)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (fun d hd => by have hb := offset_bounds d hd; omega)
    (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))

/-- Window 4 of 8 of cover_chunk56: every even offset from 563750000 through 564999998
has a prime small complement in the banded list. -/
theorem cover_chunk56_w4 : ∀ x : ℕ, 563750000 ≤ x → x ≤ 564999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact LeanLab.DtRS1998.Certificate294.offset_window
    (x0 := 563750000) (x1 := 564999998) (lo := 563750189) (W := 1649349)
    (Ds := offsets) (by norm_num)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (fun d hd => by have hb := offset_bounds d hd; omega)
    (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))

/-- Window 5 of 8 of cover_chunk56: every even offset from 565000000 through 566249998
has a prime small complement in the banded list. -/
theorem cover_chunk56_w5 : ∀ x : ℕ, 565000000 ≤ x → x ≤ 566249998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact LeanLab.DtRS1998.Certificate294.offset_window
    (x0 := 565000000) (x1 := 566249998) (lo := 565000189) (W := 1649349)
    (Ds := offsets) (by norm_num)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (fun d hd => by have hb := offset_bounds d hd; omega)
    (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))

/-- Window 6 of 8 of cover_chunk56: every even offset from 566250000 through 567499998
has a prime small complement in the banded list. -/
theorem cover_chunk56_w6 : ∀ x : ℕ, 566250000 ≤ x → x ≤ 567499998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact LeanLab.DtRS1998.Certificate294.offset_window
    (x0 := 566250000) (x1 := 567499998) (lo := 566250189) (W := 1649349)
    (Ds := offsets) (by norm_num)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (fun d hd => by have hb := offset_bounds d hd; omega)
    (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))

/-- Window 7 of 8 of cover_chunk56: every even offset from 567500000 through 568749998
has a prime small complement in the banded list. -/
theorem cover_chunk56_w7 : ∀ x : ℕ, 567500000 ≤ x → x ≤ 568749998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact LeanLab.DtRS1998.Certificate294.offset_window
    (x0 := 567500000) (x1 := 568749998) (lo := 567500189) (W := 1649349)
    (Ds := offsets) (by norm_num)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (fun d hd => by have hb := offset_bounds d hd; omega)
    (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))

/-- Window 8 of 8 of cover_chunk56: every even offset from 568750000 through 569999998
has a prime small complement in the banded list. -/
theorem cover_chunk56_w8 : ∀ x : ℕ, 568750000 ≤ x → x ≤ 569999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact LeanLab.DtRS1998.Certificate294.offset_window
    (x0 := 568750000) (x1 := 569999998) (lo := 568750189) (W := 1649349)
    (Ds := offsets) (by norm_num)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (fun d hd => by have hb := offset_bounds d hd; omega)
    (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))

/-- Assembly of the eight windows, character for character the statement of
cover_chunk56: every even offset from 560000000 through 569999998 has a prime small
complement in the banded list. -/
theorem cover_chunk56_F7974 : ∀ x : ℕ, 560000000 ≤ x → x ≤ 569999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hlo hhi he
  have hcases : (560000000 ≤ x ∧ x ≤ 561249998) ∨
      (561250000 ≤ x ∧ x ≤ 562499998) ∨
      (562500000 ≤ x ∧ x ≤ 563749998) ∨
      (563750000 ≤ x ∧ x ≤ 564999998) ∨
      (565000000 ≤ x ∧ x ≤ 566249998) ∨
      (566250000 ≤ x ∧ x ≤ 567499998) ∨
      (567500000 ≤ x ∧ x ≤ 568749998) ∨
      (568750000 ≤ x ∧ x ≤ 569999998) := by
    omega
  rcases hcases with h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8
  · exact cover_chunk56_w1 x h1.1 h1.2 he
  · exact cover_chunk56_w2 x h2.1 h2.2 he
  · exact cover_chunk56_w3 x h3.1 h3.2 he
  · exact cover_chunk56_w4 x h4.1 h4.2 he
  · exact cover_chunk56_w5 x h5.1 h5.2 he
  · exact cover_chunk56_w6 x h6.1 h6.2 he
  · exact cover_chunk56_w7 x h7.1 h7.2 he
  · exact cover_chunk56_w8 x h8.1 h8.2 he

/-- Window 1 of 8 of cover_chunk57: every even offset from 570000000 through 571249998
has a prime small complement in the banded list. -/
theorem cover_chunk57_w1 : ∀ x : ℕ, 570000000 ≤ x → x ≤ 571249998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact LeanLab.DtRS1998.Certificate294.offset_window
    (x0 := 570000000) (x1 := 571249998) (lo := 570000189) (W := 1649349)
    (Ds := offsets) (by norm_num)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (fun d hd => by have hb := offset_bounds d hd; omega)
    (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))

/-- Window 2 of 8 of cover_chunk57: every even offset from 571250000 through 572499998
has a prime small complement in the banded list. -/
theorem cover_chunk57_w2 : ∀ x : ℕ, 571250000 ≤ x → x ≤ 572499998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact LeanLab.DtRS1998.Certificate294.offset_window
    (x0 := 571250000) (x1 := 572499998) (lo := 571250189) (W := 1649349)
    (Ds := offsets) (by norm_num)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (fun d hd => by have hb := offset_bounds d hd; omega)
    (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))

/-- Window 3 of 8 of cover_chunk57: every even offset from 572500000 through 573749998
has a prime small complement in the banded list. -/
theorem cover_chunk57_w3 : ∀ x : ℕ, 572500000 ≤ x → x ≤ 573749998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact LeanLab.DtRS1998.Certificate294.offset_window
    (x0 := 572500000) (x1 := 573749998) (lo := 572500189) (W := 1649349)
    (Ds := offsets) (by norm_num)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (fun d hd => by have hb := offset_bounds d hd; omega)
    (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))

/-- Window 4 of 8 of cover_chunk57: every even offset from 573750000 through 574999998
has a prime small complement in the banded list. -/
theorem cover_chunk57_w4 : ∀ x : ℕ, 573750000 ≤ x → x ≤ 574999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact LeanLab.DtRS1998.Certificate294.offset_window
    (x0 := 573750000) (x1 := 574999998) (lo := 573750189) (W := 1649349)
    (Ds := offsets) (by norm_num)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (fun d hd => by have hb := offset_bounds d hd; omega)
    (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))

/-- Window 5 of 8 of cover_chunk57: every even offset from 575000000 through 576249998
has a prime small complement in the banded list. -/
theorem cover_chunk57_w5 : ∀ x : ℕ, 575000000 ≤ x → x ≤ 576249998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact LeanLab.DtRS1998.Certificate294.offset_window
    (x0 := 575000000) (x1 := 576249998) (lo := 575000189) (W := 1649349)
    (Ds := offsets) (by norm_num)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (fun d hd => by have hb := offset_bounds d hd; omega)
    (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))

/-- Window 6 of 8 of cover_chunk57: every even offset from 576250000 through 577499998
has a prime small complement in the banded list. -/
theorem cover_chunk57_w6 : ∀ x : ℕ, 576250000 ≤ x → x ≤ 577499998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact LeanLab.DtRS1998.Certificate294.offset_window
    (x0 := 576250000) (x1 := 577499998) (lo := 576250189) (W := 1649349)
    (Ds := offsets) (by norm_num)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (fun d hd => by have hb := offset_bounds d hd; omega)
    (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))

/-- Window 7 of 8 of cover_chunk57: every even offset from 577500000 through 578749998
has a prime small complement in the banded list. -/
theorem cover_chunk57_w7 : ∀ x : ℕ, 577500000 ≤ x → x ≤ 578749998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact LeanLab.DtRS1998.Certificate294.offset_window
    (x0 := 577500000) (x1 := 578749998) (lo := 577500189) (W := 1649349)
    (Ds := offsets) (by norm_num)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (fun d hd => by have hb := offset_bounds d hd; omega)
    (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))

/-- Window 8 of 8 of cover_chunk57: every even offset from 578750000 through 579999998
has a prime small complement in the banded list. -/
theorem cover_chunk57_w8 : ∀ x : ℕ, 578750000 ≤ x → x ≤ 579999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact LeanLab.DtRS1998.Certificate294.offset_window
    (x0 := 578750000) (x1 := 579999998) (lo := 578750189) (W := 1649349)
    (Ds := offsets) (by norm_num)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (fun d hd => by have hb := offset_bounds d hd; omega)
    (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))

/-- Assembly of the eight windows, character for character the statement of
cover_chunk57: every even offset from 570000000 through 579999998 has a prime small
complement in the banded list. -/
theorem cover_chunk57_F7974 : ∀ x : ℕ, 570000000 ≤ x → x ≤ 579999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hlo hhi he
  have hcases : (570000000 ≤ x ∧ x ≤ 571249998) ∨
      (571250000 ≤ x ∧ x ≤ 572499998) ∨
      (572500000 ≤ x ∧ x ≤ 573749998) ∨
      (573750000 ≤ x ∧ x ≤ 574999998) ∨
      (575000000 ≤ x ∧ x ≤ 576249998) ∨
      (576250000 ≤ x ∧ x ≤ 577499998) ∨
      (577500000 ≤ x ∧ x ≤ 578749998) ∨
      (578750000 ≤ x ∧ x ≤ 579999998) := by
    omega
  rcases hcases with h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8
  · exact cover_chunk57_w1 x h1.1 h1.2 he
  · exact cover_chunk57_w2 x h2.1 h2.2 he
  · exact cover_chunk57_w3 x h3.1 h3.2 he
  · exact cover_chunk57_w4 x h4.1 h4.2 he
  · exact cover_chunk57_w5 x h5.1 h5.2 he
  · exact cover_chunk57_w6 x h6.1 h6.2 he
  · exact cover_chunk57_w7 x h7.1 h7.2 he
  · exact cover_chunk57_w8 x h8.1 h8.2 he

/-- Window 1 of 8 of cover_chunk58: every even offset from 580000000 through 581249998
has a prime small complement in the banded list. -/
theorem cover_chunk58_w1 : ∀ x : ℕ, 580000000 ≤ x → x ≤ 581249998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact LeanLab.DtRS1998.Certificate294.offset_window
    (x0 := 580000000) (x1 := 581249998) (lo := 580000189) (W := 1649349)
    (Ds := offsets) (by norm_num)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (fun d hd => by have hb := offset_bounds d hd; omega)
    (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))

/-- Window 2 of 8 of cover_chunk58: every even offset from 581250000 through 582499998
has a prime small complement in the banded list. -/
theorem cover_chunk58_w2 : ∀ x : ℕ, 581250000 ≤ x → x ≤ 582499998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact LeanLab.DtRS1998.Certificate294.offset_window
    (x0 := 581250000) (x1 := 582499998) (lo := 581250189) (W := 1649349)
    (Ds := offsets) (by norm_num)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (fun d hd => by have hb := offset_bounds d hd; omega)
    (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))

/-- Window 3 of 8 of cover_chunk58: every even offset from 582500000 through 583749998
has a prime small complement in the banded list. -/
theorem cover_chunk58_w3 : ∀ x : ℕ, 582500000 ≤ x → x ≤ 583749998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact LeanLab.DtRS1998.Certificate294.offset_window
    (x0 := 582500000) (x1 := 583749998) (lo := 582500189) (W := 1649349)
    (Ds := offsets) (by norm_num)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (fun d hd => by have hb := offset_bounds d hd; omega)
    (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))

/-- Window 4 of 8 of cover_chunk58: every even offset from 583750000 through 584999998
has a prime small complement in the banded list. -/
theorem cover_chunk58_w4 : ∀ x : ℕ, 583750000 ≤ x → x ≤ 584999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact LeanLab.DtRS1998.Certificate294.offset_window
    (x0 := 583750000) (x1 := 584999998) (lo := 583750189) (W := 1649349)
    (Ds := offsets) (by norm_num)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (fun d hd => by have hb := offset_bounds d hd; omega)
    (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))

/-- Window 5 of 8 of cover_chunk58: every even offset from 585000000 through 586249998
has a prime small complement in the banded list. -/
theorem cover_chunk58_w5 : ∀ x : ℕ, 585000000 ≤ x → x ≤ 586249998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact LeanLab.DtRS1998.Certificate294.offset_window
    (x0 := 585000000) (x1 := 586249998) (lo := 585000189) (W := 1649349)
    (Ds := offsets) (by norm_num)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (fun d hd => by have hb := offset_bounds d hd; omega)
    (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))

/-- Window 6 of 8 of cover_chunk58: every even offset from 586250000 through 587499998
has a prime small complement in the banded list. -/
theorem cover_chunk58_w6 : ∀ x : ℕ, 586250000 ≤ x → x ≤ 587499998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact LeanLab.DtRS1998.Certificate294.offset_window
    (x0 := 586250000) (x1 := 587499998) (lo := 586250189) (W := 1649349)
    (Ds := offsets) (by norm_num)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (fun d hd => by have hb := offset_bounds d hd; omega)
    (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))

/-- Window 7 of 8 of cover_chunk58: every even offset from 587500000 through 588749998
has a prime small complement in the banded list. -/
theorem cover_chunk58_w7 : ∀ x : ℕ, 587500000 ≤ x → x ≤ 588749998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact LeanLab.DtRS1998.Certificate294.offset_window
    (x0 := 587500000) (x1 := 588749998) (lo := 587500189) (W := 1649349)
    (Ds := offsets) (by norm_num)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (fun d hd => by have hb := offset_bounds d hd; omega)
    (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))

/-- Window 8 of 8 of cover_chunk58: every even offset from 588750000 through 589999998
has a prime small complement in the banded list. -/
theorem cover_chunk58_w8 : ∀ x : ℕ, 588750000 ≤ x → x ≤ 589999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact LeanLab.DtRS1998.Certificate294.offset_window
    (x0 := 588750000) (x1 := 589999998) (lo := 588750189) (W := 1649349)
    (Ds := offsets) (by norm_num)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (fun d hd => by have hb := offset_bounds d hd; omega)
    (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))

/-- Assembly of the eight windows, character for character the statement of
cover_chunk58: every even offset from 580000000 through 589999998 has a prime small
complement in the banded list. -/
theorem cover_chunk58_F7974 : ∀ x : ℕ, 580000000 ≤ x → x ≤ 589999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hlo hhi he
  have hcases : (580000000 ≤ x ∧ x ≤ 581249998) ∨
      (581250000 ≤ x ∧ x ≤ 582499998) ∨
      (582500000 ≤ x ∧ x ≤ 583749998) ∨
      (583750000 ≤ x ∧ x ≤ 584999998) ∨
      (585000000 ≤ x ∧ x ≤ 586249998) ∨
      (586250000 ≤ x ∧ x ≤ 587499998) ∨
      (587500000 ≤ x ∧ x ≤ 588749998) ∨
      (588750000 ≤ x ∧ x ≤ 589999998) := by
    omega
  rcases hcases with h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8
  · exact cover_chunk58_w1 x h1.1 h1.2 he
  · exact cover_chunk58_w2 x h2.1 h2.2 he
  · exact cover_chunk58_w3 x h3.1 h3.2 he
  · exact cover_chunk58_w4 x h4.1 h4.2 he
  · exact cover_chunk58_w5 x h5.1 h5.2 he
  · exact cover_chunk58_w6 x h6.1 h6.2 he
  · exact cover_chunk58_w7 x h7.1 h7.2 he
  · exact cover_chunk58_w8 x h8.1 h8.2 he

/-- Window 1 of 8 of cover_chunk59: every even offset from 590000000 through 591249998
has a prime small complement in the banded list. -/
theorem cover_chunk59_w1 : ∀ x : ℕ, 590000000 ≤ x → x ≤ 591249998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact LeanLab.DtRS1998.Certificate294.offset_window
    (x0 := 590000000) (x1 := 591249998) (lo := 590000189) (W := 1649349)
    (Ds := offsets) (by norm_num)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (fun d hd => by have hb := offset_bounds d hd; omega)
    (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))

/-- Window 2 of 8 of cover_chunk59: every even offset from 591250000 through 592499998
has a prime small complement in the banded list. -/
theorem cover_chunk59_w2 : ∀ x : ℕ, 591250000 ≤ x → x ≤ 592499998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact LeanLab.DtRS1998.Certificate294.offset_window
    (x0 := 591250000) (x1 := 592499998) (lo := 591250189) (W := 1649349)
    (Ds := offsets) (by norm_num)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (fun d hd => by have hb := offset_bounds d hd; omega)
    (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))

/-- Window 3 of 8 of cover_chunk59: every even offset from 592500000 through 593749998
has a prime small complement in the banded list. -/
theorem cover_chunk59_w3 : ∀ x : ℕ, 592500000 ≤ x → x ≤ 593749998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact LeanLab.DtRS1998.Certificate294.offset_window
    (x0 := 592500000) (x1 := 593749998) (lo := 592500189) (W := 1649349)
    (Ds := offsets) (by norm_num)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (fun d hd => by have hb := offset_bounds d hd; omega)
    (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))

/-- Window 4 of 8 of cover_chunk59: every even offset from 593750000 through 594999998
has a prime small complement in the banded list. -/
theorem cover_chunk59_w4 : ∀ x : ℕ, 593750000 ≤ x → x ≤ 594999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact LeanLab.DtRS1998.Certificate294.offset_window
    (x0 := 593750000) (x1 := 594999998) (lo := 593750189) (W := 1649349)
    (Ds := offsets) (by norm_num)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (fun d hd => by have hb := offset_bounds d hd; omega)
    (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))

/-- Window 5 of 8 of cover_chunk59: every even offset from 595000000 through 596249998
has a prime small complement in the banded list. -/
theorem cover_chunk59_w5 : ∀ x : ℕ, 595000000 ≤ x → x ≤ 596249998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact LeanLab.DtRS1998.Certificate294.offset_window
    (x0 := 595000000) (x1 := 596249998) (lo := 595000189) (W := 1649349)
    (Ds := offsets) (by norm_num)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (fun d hd => by have hb := offset_bounds d hd; omega)
    (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))

/-- Window 6 of 8 of cover_chunk59: every even offset from 596250000 through 597499998
has a prime small complement in the banded list. -/
theorem cover_chunk59_w6 : ∀ x : ℕ, 596250000 ≤ x → x ≤ 597499998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact LeanLab.DtRS1998.Certificate294.offset_window
    (x0 := 596250000) (x1 := 597499998) (lo := 596250189) (W := 1649349)
    (Ds := offsets) (by norm_num)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (fun d hd => by have hb := offset_bounds d hd; omega)
    (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))

/-- Window 7 of 8 of cover_chunk59: every even offset from 597500000 through 598749998
has a prime small complement in the banded list. -/
theorem cover_chunk59_w7 : ∀ x : ℕ, 597500000 ≤ x → x ≤ 598749998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact LeanLab.DtRS1998.Certificate294.offset_window
    (x0 := 597500000) (x1 := 598749998) (lo := 597500189) (W := 1649349)
    (Ds := offsets) (by norm_num)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (fun d hd => by have hb := offset_bounds d hd; omega)
    (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))

/-- Window 8 of 8 of cover_chunk59: every even offset from 598750000 through 599999998
has a prime small complement in the banded list. -/
theorem cover_chunk59_w8 : ∀ x : ℕ, 598750000 ≤ x → x ≤ 599999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact LeanLab.DtRS1998.Certificate294.offset_window
    (x0 := 598750000) (x1 := 599999998) (lo := 598750189) (W := 1649349)
    (Ds := offsets) (by norm_num)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (fun d hd => by have hb := offset_bounds d hd; omega)
    (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))

/-- Assembly of the eight windows, character for character the statement of
cover_chunk59: every even offset from 590000000 through 599999998 has a prime small
complement in the banded list. -/
theorem cover_chunk59_F7974 : ∀ x : ℕ, 590000000 ≤ x → x ≤ 599999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hlo hhi he
  have hcases : (590000000 ≤ x ∧ x ≤ 591249998) ∨
      (591250000 ≤ x ∧ x ≤ 592499998) ∨
      (592500000 ≤ x ∧ x ≤ 593749998) ∨
      (593750000 ≤ x ∧ x ≤ 594999998) ∨
      (595000000 ≤ x ∧ x ≤ 596249998) ∨
      (596250000 ≤ x ∧ x ≤ 597499998) ∨
      (597500000 ≤ x ∧ x ≤ 598749998) ∨
      (598750000 ≤ x ∧ x ≤ 599999998) := by
    omega
  rcases hcases with h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8
  · exact cover_chunk59_w1 x h1.1 h1.2 he
  · exact cover_chunk59_w2 x h2.1 h2.2 he
  · exact cover_chunk59_w3 x h3.1 h3.2 he
  · exact cover_chunk59_w4 x h4.1 h4.2 he
  · exact cover_chunk59_w5 x h5.1 h5.2 he
  · exact cover_chunk59_w6 x h6.1 h6.2 he
  · exact cover_chunk59_w7 x h7.1 h7.2 he
  · exact cover_chunk59_w8 x h8.1 h8.2 he

/-- Window 1 of 8 of cover_chunk60: every even offset from 600000000 through 601249998
has a prime small complement in the banded list. -/
theorem cover_chunk60_w1 : ∀ x : ℕ, 600000000 ≤ x → x ≤ 601249998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact LeanLab.DtRS1998.Certificate294.offset_window
    (x0 := 600000000) (x1 := 601249998) (lo := 600000189) (W := 1649349)
    (Ds := offsets) (by norm_num)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (fun d hd => by have hb := offset_bounds d hd; omega)
    (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))

/-- Window 2 of 8 of cover_chunk60: every even offset from 601250000 through 602499998
has a prime small complement in the banded list. -/
theorem cover_chunk60_w2 : ∀ x : ℕ, 601250000 ≤ x → x ≤ 602499998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact LeanLab.DtRS1998.Certificate294.offset_window
    (x0 := 601250000) (x1 := 602499998) (lo := 601250189) (W := 1649349)
    (Ds := offsets) (by norm_num)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (fun d hd => by have hb := offset_bounds d hd; omega)
    (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))

/-- Window 3 of 8 of cover_chunk60: every even offset from 602500000 through 603749998
has a prime small complement in the banded list. -/
theorem cover_chunk60_w3 : ∀ x : ℕ, 602500000 ≤ x → x ≤ 603749998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact LeanLab.DtRS1998.Certificate294.offset_window
    (x0 := 602500000) (x1 := 603749998) (lo := 602500189) (W := 1649349)
    (Ds := offsets) (by norm_num)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (fun d hd => by have hb := offset_bounds d hd; omega)
    (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))

/-- Window 4 of 8 of cover_chunk60: every even offset from 603750000 through 604999998
has a prime small complement in the banded list. -/
theorem cover_chunk60_w4 : ∀ x : ℕ, 603750000 ≤ x → x ≤ 604999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact LeanLab.DtRS1998.Certificate294.offset_window
    (x0 := 603750000) (x1 := 604999998) (lo := 603750189) (W := 1649349)
    (Ds := offsets) (by norm_num)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (fun d hd => by have hb := offset_bounds d hd; omega)
    (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))

/-- Window 5 of 8 of cover_chunk60: every even offset from 605000000 through 606249998
has a prime small complement in the banded list. -/
theorem cover_chunk60_w5 : ∀ x : ℕ, 605000000 ≤ x → x ≤ 606249998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact LeanLab.DtRS1998.Certificate294.offset_window
    (x0 := 605000000) (x1 := 606249998) (lo := 605000189) (W := 1649349)
    (Ds := offsets) (by norm_num)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (fun d hd => by have hb := offset_bounds d hd; omega)
    (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))

/-- Window 6 of 8 of cover_chunk60: every even offset from 606250000 through 607499998
has a prime small complement in the banded list. -/
theorem cover_chunk60_w6 : ∀ x : ℕ, 606250000 ≤ x → x ≤ 607499998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact LeanLab.DtRS1998.Certificate294.offset_window
    (x0 := 606250000) (x1 := 607499998) (lo := 606250189) (W := 1649349)
    (Ds := offsets) (by norm_num)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (fun d hd => by have hb := offset_bounds d hd; omega)
    (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))

/-- Window 7 of 8 of cover_chunk60: every even offset from 607500000 through 608749998
has a prime small complement in the banded list. -/
theorem cover_chunk60_w7 : ∀ x : ℕ, 607500000 ≤ x → x ≤ 608749998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact LeanLab.DtRS1998.Certificate294.offset_window
    (x0 := 607500000) (x1 := 608749998) (lo := 607500189) (W := 1649349)
    (Ds := offsets) (by norm_num)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (fun d hd => by have hb := offset_bounds d hd; omega)
    (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))

/-- Window 8 of 8 of cover_chunk60: every even offset from 608750000 through 609999998
has a prime small complement in the banded list. -/
theorem cover_chunk60_w8 : ∀ x : ℕ, 608750000 ≤ x → x ≤ 609999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact LeanLab.DtRS1998.Certificate294.offset_window
    (x0 := 608750000) (x1 := 609999998) (lo := 608750189) (W := 1649349)
    (Ds := offsets) (by norm_num)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (fun d hd => by have hb := offset_bounds d hd; omega)
    (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))

/-- Assembly of the eight windows, character for character the statement of
cover_chunk60: every even offset from 600000000 through 609999998 has a prime small
complement in the banded list. -/
theorem cover_chunk60_F7974 : ∀ x : ℕ, 600000000 ≤ x → x ≤ 609999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hlo hhi he
  have hcases : (600000000 ≤ x ∧ x ≤ 601249998) ∨
      (601250000 ≤ x ∧ x ≤ 602499998) ∨
      (602500000 ≤ x ∧ x ≤ 603749998) ∨
      (603750000 ≤ x ∧ x ≤ 604999998) ∨
      (605000000 ≤ x ∧ x ≤ 606249998) ∨
      (606250000 ≤ x ∧ x ≤ 607499998) ∨
      (607500000 ≤ x ∧ x ≤ 608749998) ∨
      (608750000 ≤ x ∧ x ≤ 609999998) := by
    omega
  rcases hcases with h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8
  · exact cover_chunk60_w1 x h1.1 h1.2 he
  · exact cover_chunk60_w2 x h2.1 h2.2 he
  · exact cover_chunk60_w3 x h3.1 h3.2 he
  · exact cover_chunk60_w4 x h4.1 h4.2 he
  · exact cover_chunk60_w5 x h5.1 h5.2 he
  · exact cover_chunk60_w6 x h6.1 h6.2 he
  · exact cover_chunk60_w7 x h7.1 h7.2 he
  · exact cover_chunk60_w8 x h8.1 h8.2 he

/-- Window 1 of 8 of cover_chunk61: every even offset from 610000000 through 611249998
has a prime small complement in the banded list. -/
theorem cover_chunk61_w1 : ∀ x : ℕ, 610000000 ≤ x → x ≤ 611249998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact LeanLab.DtRS1998.Certificate294.offset_window
    (x0 := 610000000) (x1 := 611249998) (lo := 610000189) (W := 1649349)
    (Ds := offsets) (by norm_num)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (fun d hd => by have hb := offset_bounds d hd; omega)
    (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))

/-- Window 2 of 8 of cover_chunk61: every even offset from 611250000 through 612499998
has a prime small complement in the banded list. -/
theorem cover_chunk61_w2 : ∀ x : ℕ, 611250000 ≤ x → x ≤ 612499998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact LeanLab.DtRS1998.Certificate294.offset_window
    (x0 := 611250000) (x1 := 612499998) (lo := 611250189) (W := 1649349)
    (Ds := offsets) (by norm_num)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (fun d hd => by have hb := offset_bounds d hd; omega)
    (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))

/-- Window 3 of 8 of cover_chunk61: every even offset from 612500000 through 613749998
has a prime small complement in the banded list. -/
theorem cover_chunk61_w3 : ∀ x : ℕ, 612500000 ≤ x → x ≤ 613749998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact LeanLab.DtRS1998.Certificate294.offset_window
    (x0 := 612500000) (x1 := 613749998) (lo := 612500189) (W := 1649349)
    (Ds := offsets) (by norm_num)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (fun d hd => by have hb := offset_bounds d hd; omega)
    (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))

/-- Window 4 of 8 of cover_chunk61: every even offset from 613750000 through 614999998
has a prime small complement in the banded list. -/
theorem cover_chunk61_w4 : ∀ x : ℕ, 613750000 ≤ x → x ≤ 614999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact LeanLab.DtRS1998.Certificate294.offset_window
    (x0 := 613750000) (x1 := 614999998) (lo := 613750189) (W := 1649349)
    (Ds := offsets) (by norm_num)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (fun d hd => by have hb := offset_bounds d hd; omega)
    (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))

/-- Window 5 of 8 of cover_chunk61: every even offset from 615000000 through 616249998
has a prime small complement in the banded list. -/
theorem cover_chunk61_w5 : ∀ x : ℕ, 615000000 ≤ x → x ≤ 616249998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact LeanLab.DtRS1998.Certificate294.offset_window
    (x0 := 615000000) (x1 := 616249998) (lo := 615000189) (W := 1649349)
    (Ds := offsets) (by norm_num)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (fun d hd => by have hb := offset_bounds d hd; omega)
    (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))

/-- Window 6 of 8 of cover_chunk61: every even offset from 616250000 through 617499998
has a prime small complement in the banded list. -/
theorem cover_chunk61_w6 : ∀ x : ℕ, 616250000 ≤ x → x ≤ 617499998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact LeanLab.DtRS1998.Certificate294.offset_window
    (x0 := 616250000) (x1 := 617499998) (lo := 616250189) (W := 1649349)
    (Ds := offsets) (by norm_num)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (fun d hd => by have hb := offset_bounds d hd; omega)
    (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))

/-- Window 7 of 8 of cover_chunk61: every even offset from 617500000 through 618749998
has a prime small complement in the banded list. -/
theorem cover_chunk61_w7 : ∀ x : ℕ, 617500000 ≤ x → x ≤ 618749998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact LeanLab.DtRS1998.Certificate294.offset_window
    (x0 := 617500000) (x1 := 618749998) (lo := 617500189) (W := 1649349)
    (Ds := offsets) (by norm_num)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (fun d hd => by have hb := offset_bounds d hd; omega)
    (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))

/-- Window 8 of 8 of cover_chunk61: every even offset from 618750000 through 619999998
has a prime small complement in the banded list. -/
theorem cover_chunk61_w8 : ∀ x : ℕ, 618750000 ≤ x → x ≤ 619999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact LeanLab.DtRS1998.Certificate294.offset_window
    (x0 := 618750000) (x1 := 619999998) (lo := 618750189) (W := 1649349)
    (Ds := offsets) (by norm_num)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (fun d hd => by have hb := offset_bounds d hd; omega)
    (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))

/-- Assembly of the eight windows, character for character the statement of
cover_chunk61: every even offset from 610000000 through 619999998 has a prime small
complement in the banded list. -/
theorem cover_chunk61_F7974 : ∀ x : ℕ, 610000000 ≤ x → x ≤ 619999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hlo hhi he
  have hcases : (610000000 ≤ x ∧ x ≤ 611249998) ∨
      (611250000 ≤ x ∧ x ≤ 612499998) ∨
      (612500000 ≤ x ∧ x ≤ 613749998) ∨
      (613750000 ≤ x ∧ x ≤ 614999998) ∨
      (615000000 ≤ x ∧ x ≤ 616249998) ∨
      (616250000 ≤ x ∧ x ≤ 617499998) ∨
      (617500000 ≤ x ∧ x ≤ 618749998) ∨
      (618750000 ≤ x ∧ x ≤ 619999998) := by
    omega
  rcases hcases with h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8
  · exact cover_chunk61_w1 x h1.1 h1.2 he
  · exact cover_chunk61_w2 x h2.1 h2.2 he
  · exact cover_chunk61_w3 x h3.1 h3.2 he
  · exact cover_chunk61_w4 x h4.1 h4.2 he
  · exact cover_chunk61_w5 x h5.1 h5.2 he
  · exact cover_chunk61_w6 x h6.1 h6.2 he
  · exact cover_chunk61_w7 x h7.1 h7.2 he
  · exact cover_chunk61_w8 x h8.1 h8.2 he

end LeanLab.DtRS1998.ChunksB7974
