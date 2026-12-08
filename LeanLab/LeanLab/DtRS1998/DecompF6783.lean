/-
SPLIT of cover_chunk58 for FREE-nv-12 task6783.
AI wrote this Lean code. Binary Goldbach is open.
The target theorem cover_chunk58 in Table2Band200Leaves.lean covers the even
offsets 580000000 through 589999998. This file splits that 10 million range into
four consecutive blocks of 2500000 each, and asks for a covering leaf per block.
Each leaf is five kernel checked windows of 500000, one fifth of the target
range, hence strictly easier than the whole statement.
-/
import LeanLab.DtRS1998.Table2Band200Leaves

namespace LeanLab.DtRS1998.DecompF6783

open LeanLab.DtRS1998.Table2Band200

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false

/-! ### The twenty kernel checked windows of 500000 offsets each.

Each window is one equality of naturals read by `decide +kernel` against the
shifted prime bitmap `wpm2`: `lo = x0 + 189` and `W = 899349` are the exact
bounds that make the largest shift `x1 + 399539 - lo = 899348` the last bit of
the window, and `lo + W = x0 + 899538 ≤ B2 = 31700 * 31700` keeps the sieve
sound at every window of the range. -/

/-- P0037 page 207, the F recurrence: one kernel checked window of 500000 even
offsets, from 580000000 through 580499998, for the banded list of Table 2 page 214 row 200. -/
private theorem w_580000000 : ∀ x : ℕ, 580000000 ≤ x → x ≤ 580499998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact LeanLab.DtRS1998.Certificate294.offset_window (x0 := 580000000) (x1 := 580499998)
    (lo := 580000189) (W := 899349) (Ds := offsets) (by norm_num)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))


/-- P0037 page 207, the F recurrence: one kernel checked window of 500000 even
offsets, from 580500000 through 580999998, for the banded list of Table 2 page 214 row 200. -/
private theorem w_580500000 : ∀ x : ℕ, 580500000 ≤ x → x ≤ 580999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact LeanLab.DtRS1998.Certificate294.offset_window (x0 := 580500000) (x1 := 580999998)
    (lo := 580500189) (W := 899349) (Ds := offsets) (by norm_num)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))


/-- P0037 page 207, the F recurrence: one kernel checked window of 500000 even
offsets, from 581000000 through 581499998, for the banded list of Table 2 page 214 row 200. -/
private theorem w_581000000 : ∀ x : ℕ, 581000000 ≤ x → x ≤ 581499998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact LeanLab.DtRS1998.Certificate294.offset_window (x0 := 581000000) (x1 := 581499998)
    (lo := 581000189) (W := 899349) (Ds := offsets) (by norm_num)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))


/-- P0037 page 207, the F recurrence: one kernel checked window of 500000 even
offsets, from 581500000 through 581999998, for the banded list of Table 2 page 214 row 200. -/
private theorem w_581500000 : ∀ x : ℕ, 581500000 ≤ x → x ≤ 581999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact LeanLab.DtRS1998.Certificate294.offset_window (x0 := 581500000) (x1 := 581999998)
    (lo := 581500189) (W := 899349) (Ds := offsets) (by norm_num)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))


/-- P0037 page 207, the F recurrence: one kernel checked window of 500000 even
offsets, from 582000000 through 582499998, for the banded list of Table 2 page 214 row 200. -/
private theorem w_582000000 : ∀ x : ℕ, 582000000 ≤ x → x ≤ 582499998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact LeanLab.DtRS1998.Certificate294.offset_window (x0 := 582000000) (x1 := 582499998)
    (lo := 582000189) (W := 899349) (Ds := offsets) (by norm_num)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))


/-- P0037 page 207, the F recurrence: one kernel checked window of 500000 even
offsets, from 582500000 through 582999998, for the banded list of Table 2 page 214 row 200. -/
private theorem w_582500000 : ∀ x : ℕ, 582500000 ≤ x → x ≤ 582999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact LeanLab.DtRS1998.Certificate294.offset_window (x0 := 582500000) (x1 := 582999998)
    (lo := 582500189) (W := 899349) (Ds := offsets) (by norm_num)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))


/-- P0037 page 207, the F recurrence: one kernel checked window of 500000 even
offsets, from 583000000 through 583499998, for the banded list of Table 2 page 214 row 200. -/
private theorem w_583000000 : ∀ x : ℕ, 583000000 ≤ x → x ≤ 583499998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact LeanLab.DtRS1998.Certificate294.offset_window (x0 := 583000000) (x1 := 583499998)
    (lo := 583000189) (W := 899349) (Ds := offsets) (by norm_num)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))


/-- P0037 page 207, the F recurrence: one kernel checked window of 500000 even
offsets, from 583500000 through 583999998, for the banded list of Table 2 page 214 row 200. -/
private theorem w_583500000 : ∀ x : ℕ, 583500000 ≤ x → x ≤ 583999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact LeanLab.DtRS1998.Certificate294.offset_window (x0 := 583500000) (x1 := 583999998)
    (lo := 583500189) (W := 899349) (Ds := offsets) (by norm_num)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))


/-- P0037 page 207, the F recurrence: one kernel checked window of 500000 even
offsets, from 584000000 through 584499998, for the banded list of Table 2 page 214 row 200. -/
private theorem w_584000000 : ∀ x : ℕ, 584000000 ≤ x → x ≤ 584499998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact LeanLab.DtRS1998.Certificate294.offset_window (x0 := 584000000) (x1 := 584499998)
    (lo := 584000189) (W := 899349) (Ds := offsets) (by norm_num)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))


/-- P0037 page 207, the F recurrence: one kernel checked window of 500000 even
offsets, from 584500000 through 584999998, for the banded list of Table 2 page 214 row 200. -/
private theorem w_584500000 : ∀ x : ℕ, 584500000 ≤ x → x ≤ 584999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact LeanLab.DtRS1998.Certificate294.offset_window (x0 := 584500000) (x1 := 584999998)
    (lo := 584500189) (W := 899349) (Ds := offsets) (by norm_num)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))


/-- P0037 page 207, the F recurrence: one kernel checked window of 500000 even
offsets, from 585000000 through 585499998, for the banded list of Table 2 page 214 row 200. -/
private theorem w_585000000 : ∀ x : ℕ, 585000000 ≤ x → x ≤ 585499998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact LeanLab.DtRS1998.Certificate294.offset_window (x0 := 585000000) (x1 := 585499998)
    (lo := 585000189) (W := 899349) (Ds := offsets) (by norm_num)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))


/-- P0037 page 207, the F recurrence: one kernel checked window of 500000 even
offsets, from 585500000 through 585999998, for the banded list of Table 2 page 214 row 200. -/
private theorem w_585500000 : ∀ x : ℕ, 585500000 ≤ x → x ≤ 585999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact LeanLab.DtRS1998.Certificate294.offset_window (x0 := 585500000) (x1 := 585999998)
    (lo := 585500189) (W := 899349) (Ds := offsets) (by norm_num)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))


/-- P0037 page 207, the F recurrence: one kernel checked window of 500000 even
offsets, from 586000000 through 586499998, for the banded list of Table 2 page 214 row 200. -/
private theorem w_586000000 : ∀ x : ℕ, 586000000 ≤ x → x ≤ 586499998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact LeanLab.DtRS1998.Certificate294.offset_window (x0 := 586000000) (x1 := 586499998)
    (lo := 586000189) (W := 899349) (Ds := offsets) (by norm_num)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))


/-- P0037 page 207, the F recurrence: one kernel checked window of 500000 even
offsets, from 586500000 through 586999998, for the banded list of Table 2 page 214 row 200. -/
private theorem w_586500000 : ∀ x : ℕ, 586500000 ≤ x → x ≤ 586999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact LeanLab.DtRS1998.Certificate294.offset_window (x0 := 586500000) (x1 := 586999998)
    (lo := 586500189) (W := 899349) (Ds := offsets) (by norm_num)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))


/-- P0037 page 207, the F recurrence: one kernel checked window of 500000 even
offsets, from 587000000 through 587499998, for the banded list of Table 2 page 214 row 200. -/
private theorem w_587000000 : ∀ x : ℕ, 587000000 ≤ x → x ≤ 587499998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact LeanLab.DtRS1998.Certificate294.offset_window (x0 := 587000000) (x1 := 587499998)
    (lo := 587000189) (W := 899349) (Ds := offsets) (by norm_num)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))


/-- P0037 page 207, the F recurrence: one kernel checked window of 500000 even
offsets, from 587500000 through 587999998, for the banded list of Table 2 page 214 row 200. -/
private theorem w_587500000 : ∀ x : ℕ, 587500000 ≤ x → x ≤ 587999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact LeanLab.DtRS1998.Certificate294.offset_window (x0 := 587500000) (x1 := 587999998)
    (lo := 587500189) (W := 899349) (Ds := offsets) (by norm_num)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))


/-- P0037 page 207, the F recurrence: one kernel checked window of 500000 even
offsets, from 588000000 through 588499998, for the banded list of Table 2 page 214 row 200. -/
private theorem w_588000000 : ∀ x : ℕ, 588000000 ≤ x → x ≤ 588499998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact LeanLab.DtRS1998.Certificate294.offset_window (x0 := 588000000) (x1 := 588499998)
    (lo := 588000189) (W := 899349) (Ds := offsets) (by norm_num)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))


/-- P0037 page 207, the F recurrence: one kernel checked window of 500000 even
offsets, from 588500000 through 588999998, for the banded list of Table 2 page 214 row 200. -/
private theorem w_588500000 : ∀ x : ℕ, 588500000 ≤ x → x ≤ 588999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact LeanLab.DtRS1998.Certificate294.offset_window (x0 := 588500000) (x1 := 588999998)
    (lo := 588500189) (W := 899349) (Ds := offsets) (by norm_num)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))


/-- P0037 page 207, the F recurrence: one kernel checked window of 500000 even
offsets, from 589000000 through 589499998, for the banded list of Table 2 page 214 row 200. -/
private theorem w_589000000 : ∀ x : ℕ, 589000000 ≤ x → x ≤ 589499998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact LeanLab.DtRS1998.Certificate294.offset_window (x0 := 589000000) (x1 := 589499998)
    (lo := 589000189) (W := 899349) (Ds := offsets) (by norm_num)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))


/-- P0037 page 207, the F recurrence: one kernel checked window of 500000 even
offsets, from 589500000 through 589999998, for the banded list of Table 2 page 214 row 200. -/
private theorem w_589500000 : ∀ x : ℕ, 589500000 ≤ x → x ≤ 589999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact LeanLab.DtRS1998.Certificate294.offset_window (x0 := 589500000) (x1 := 589999998)
    (lo := 589500189) (W := 899349) (Ds := offsets) (by norm_num)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))


/-- PROVED. Block one of the split range: every even offset from 580000000 through
582499998 has a prime small complement in the banded list. Five kernel checked
windows of 500000 each. -/
theorem leaf_cover_580000000_582499998 : ∀ x : ℕ, 580000000 ≤ x → x ≤ 582499998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  rcases Nat.lt_or_ge x 580500000 with h1 | h1
  · exact w_580000000 x hx0 (by omega) he
  · rcases Nat.lt_or_ge x 581000000 with h2 | h2
    · exact w_580500000 x h1 (by omega) he
    · rcases Nat.lt_or_ge x 581500000 with h3 | h3
      · exact w_581000000 x h2 (by omega) he
      · rcases Nat.lt_or_ge x 582000000 with h4 | h4
        · exact w_581500000 x h3 (by omega) he
        · exact w_582000000 x h4 (by omega) he

/-- PROVED. Block two of the split range: every even offset from 582500000 through
584999998 has a prime small complement in the banded list. Five kernel checked
windows of 500000 each. -/
theorem leaf_cover_582500000_584999998 : ∀ x : ℕ, 582500000 ≤ x → x ≤ 584999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  rcases Nat.lt_or_ge x 583000000 with h1 | h1
  · exact w_582500000 x hx0 (by omega) he
  · rcases Nat.lt_or_ge x 583500000 with h2 | h2
    · exact w_583000000 x h1 (by omega) he
    · rcases Nat.lt_or_ge x 584000000 with h3 | h3
      · exact w_583500000 x h2 (by omega) he
      · rcases Nat.lt_or_ge x 584500000 with h4 | h4
        · exact w_584000000 x h3 (by omega) he
        · exact w_584500000 x h4 (by omega) he

/-- PROVED. Block three of the split range: every even offset from 585000000 through
587499998 has a prime small complement in the banded list. Five kernel checked
windows of 500000 each. -/
theorem leaf_cover_585000000_587499998 : ∀ x : ℕ, 585000000 ≤ x → x ≤ 587499998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  rcases Nat.lt_or_ge x 585500000 with h1 | h1
  · exact w_585000000 x hx0 (by omega) he
  · rcases Nat.lt_or_ge x 586000000 with h2 | h2
    · exact w_585500000 x h1 (by omega) he
    · rcases Nat.lt_or_ge x 586500000 with h3 | h3
      · exact w_586000000 x h2 (by omega) he
      · rcases Nat.lt_or_ge x 587000000 with h4 | h4
        · exact w_586500000 x h3 (by omega) he
        · exact w_587000000 x h4 (by omega) he

/-- PROVED. Block four of the split range: every even offset from 587500000 through
589999998 has a prime small complement in the banded list. Five kernel checked
windows of 500000 each. -/
theorem leaf_cover_587500000_589999998 : ∀ x : ℕ, 587500000 ≤ x → x ≤ 589999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  rcases Nat.lt_or_ge x 588000000 with h1 | h1
  · exact w_587500000 x hx0 (by omega) he
  · rcases Nat.lt_or_ge x 588500000 with h2 | h2
    · exact w_588000000 x h1 (by omega) he
    · rcases Nat.lt_or_ge x 589000000 with h3 | h3
      · exact w_588500000 x h2 (by omega) he
      · rcases Nat.lt_or_ge x 589500000 with h4 | h4
        · exact w_589000000 x h3 (by omega) he
        · exact w_589500000 x h4 (by omega) he

/-- Assembly of cover_chunk58 from the four block leaves. The range 580000000 to
589999998 is partitioned into four consecutive blocks; each x falls in exactly one
block, and the corresponding leaf supplies the prime complement. -/
theorem cover_chunk58_F6783 : ∀ x : ℕ, 580000000 ≤ x → x ≤ 589999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hlo hhi he
  rcases Nat.lt_or_ge x 582500000 with hb1 | hb1
  · exact leaf_cover_580000000_582499998 x hlo (by omega) he
  · rcases Nat.lt_or_ge x 585000000 with hb2 | hb2
    · exact leaf_cover_582500000_584999998 x (by omega) (by omega) he
    · rcases Nat.lt_or_ge x 587500000 with hb3 | hb3
      · exact leaf_cover_585000000_587499998 x (by omega) (by omega) he
      · exact leaf_cover_587500000_589999998 x (by omega) hhi he

#print axioms cover_chunk58_F6783

end LeanLab.DtRS1998.DecompF6783
