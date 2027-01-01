/-
Split of the second quarter of the cover chunk 39 band into five
consecutive banded windows, one LEAF theorem per window. The assembly
below is proved from those five leaves and does not use the target theorem.

The statement is the same band as the one in DecompF6738.lean for the quarter
395000000 through 397499998, even x: some offset of the banded list makes
x + d prime. All five leaves are open; each is one banded window of the same
shape as the proved windows in that module and is closed from a kernel window
check, which is proving work for the worker who takes the leaf.
-/
import LeanLab.task6738.DecompF6738

namespace LeanLab.DtRS1998.Table2Band200

open LeanLab LeanLab.DtRS1998.DQ3

/-- LEAF: step 1 of 5 of the 395000000 through 397499998 band; the block 395000000 through 395499998, even x: some offset d of the banded list makes x + d prime. One banded kernel window, window 790 of the band. -/
theorem cover_chunk39_part2_w790 : ∀ x : ℕ, 395000000 ≤ x → x ≤ 395499998 → 2 ∣ x → ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 395000000) (x1 := 395499998) (lo := 395000189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- LEAF: step 2 of 5 of the 395000000 through 397499998 band; the block 395500000 through 395999998, even x: some offset d of the banded list makes x + d prime. One banded kernel window, window 791 of the band. -/
theorem cover_chunk39_part2_w791 : ∀ x : ℕ, 395500000 ≤ x → x ≤ 395999998 → 2 ∣ x → ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 395500000) (x1 := 395999998) (lo := 395500189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- LEAF: step 3 of 5 of the 395000000 through 397499998 band; the block 396000000 through 396499998, even x: some offset d of the banded list makes x + d prime. One banded kernel window, window 792 of the band. -/
theorem cover_chunk39_part2_w792 : ∀ x : ℕ, 396000000 ≤ x → x ≤ 396499998 → 2 ∣ x → ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 396000000) (x1 := 396499998) (lo := 396000189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- LEAF: step 4 of 5 of the 395000000 through 397499998 band; the block 396500000 through 396999998, even x: some offset d of the banded list makes x + d prime. One banded kernel window, window 793 of the band. -/
theorem cover_chunk39_part2_w793 : ∀ x : ℕ, 396500000 ≤ x → x ≤ 396999998 → 2 ∣ x → ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 396500000) (x1 := 396999998) (lo := 396500189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- LEAF: step 5 of 5 of the 395000000 through 397499998 band; the block 397000000 through 397499998, even x: some offset d of the banded list makes x + d prime. One banded kernel window, window 794 of the band. -/
theorem cover_chunk39_part2_w794 : ∀ x : ℕ, 397000000 ≤ x → x ≤ 397499998 → 2 ∣ x → ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 397000000) (x1 := 397499998) (lo := 397000189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- The five window leaves together give the statement of the band 395000000 through 397499998, even x: some offset of the banded list makes x + d prime. Assembly from the five leaves above, with no leaf closed here and no use of the target theorem. -/
theorem cover_chunk39_part2_split : ∀ x : ℕ, 395000000 ≤ x → x ≤ 397499998 → 2 ∣ x → ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  have h : x ≤ 395499998 ∨ 395500000 ≤ x := by omega
  cases h with
  | inl h => exact cover_chunk39_part2_w790 x hx0 h he
  | inr h =>
    have h1 : x ≤ 395999998 ∨ 396000000 ≤ x := by omega
    cases h1 with
    | inl h1 => exact cover_chunk39_part2_w791 x h h1 he
    | inr h1 =>
      have h2 : x ≤ 396499998 ∨ 396500000 ≤ x := by omega
      cases h2 with
      | inl h2 => exact cover_chunk39_part2_w792 x h1 h2 he
      | inr h2 =>
        have h3 : x ≤ 396999998 ∨ 397000000 ≤ x := by omega
        cases h3 with
        | inl h3 => exact cover_chunk39_part2_w793 x h2 h3 he
        | inr h3 => exact cover_chunk39_part2_w794 x h3 hx1 he

end LeanLab.DtRS1998.Table2Band200
