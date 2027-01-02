/-
Split of the first quarter of the cover chunk 39 statement into five
consecutive banded windows, one LEAF theorem per window. The assembly below
is proved from those five leaves and does not use the target theorem.

The statement is the same band as the one in DecompF6738.lean for the quarter
390000000 through 392499998, even x: some offset of the banded list makes
x + d prime. All five leaves are open; each is one banded window of the same
shape as the proved windows in that module and is closed from a kernel window
check, which is proving work for the worker who takes the leaf.
-/
import LeanLab.task6738.DecompF6738

namespace LeanLab.DtRS1998.Table2Band200

open LeanLab LeanLab.DtRS1998.DQ3

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false

/-- LEAF: step 1 of 5 of the 390000000 through 392499998 band; the block 390000000 through 390499998, even x: some offset d of the banded list makes x + d prime. One banded kernel window, window 780 of the band. -/
theorem cover_chunk39_part0_w780 : ∀ x : ℕ, 390000000 ≤ x → x ≤ 390499998 → 2 ∣ x → ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 390000000) (x1 := 390499998) (lo := 390000189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (fun d hd => by have hb := offset_bounds d hd; omega)
    (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- LEAF: step 2 of 5 of the 390000000 through 392499998 band; the block 390500000 through 390999998, even x: some offset d of the banded list makes x + d prime. One banded kernel window, window 781 of the band. -/
theorem cover_chunk39_part0_w781 : ∀ x : ℕ, 390500000 ≤ x → x ≤ 390999998 → 2 ∣ x → ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 390500000) (x1 := 390999998) (lo := 390500189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (fun d hd => by have hb := offset_bounds d hd; omega)
    (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- LEAF: step 3 of 5 of the 390000000 through 392499998 band; the block 391000000 through 391499998, even x: some offset d of the banded list makes x + d prime. One banded kernel window, window 782 of the band. -/
theorem cover_chunk39_part0_w782 : ∀ x : ℕ, 391000000 ≤ x → x ≤ 391499998 → 2 ∣ x → ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 391000000) (x1 := 391499998) (lo := 391000189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (fun d hd => by have hb := offset_bounds d hd; omega)
    (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- LEAF: step 4 of 5 of the 390000000 through 392499998 band; the block 391500000 through 391999998, even x: some offset d of the banded list makes x + d prime. One banded kernel window, window 783 of the band. -/
theorem cover_chunk39_part0_w783 : ∀ x : ℕ, 391500000 ≤ x → x ≤ 391999998 → 2 ∣ x → ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 391500000) (x1 := 391999998) (lo := 391500189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (fun d hd => by have hb := offset_bounds d hd; omega)
    (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- LEAF: step 5 of 5 of the 390000000 through 392499998 band; the block 392000000 through 392499998, even x: some offset d of the banded list makes x + d prime. One banded kernel window, window 784 of the band. -/
theorem cover_chunk39_part0_w784 : ∀ x : ℕ, 392000000 ≤ x → x ≤ 392499998 → 2 ∣ x → ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 392000000) (x1 := 392499998) (lo := 392000189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (fun d hd => by have hb := offset_bounds d hd; omega)
    (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- The five window leaves together give the statement of the band 390000000 through 392499998, even x: some offset of the banded list makes x + d prime. Assembly from the five leaves above, with no leaf closed here and no use of the target theorem. -/
theorem cover_chunk39_part0_split : ∀ x : ℕ, 390000000 ≤ x → x ≤ 392499998 → 2 ∣ x → ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  have h : x ≤ 390499998 ∨ 390500000 ≤ x := by omega
  cases h with
  | inl h => exact cover_chunk39_part0_w780 x hx0 h he
  | inr h =>
    have h1 : x ≤ 390999998 ∨ 391000000 ≤ x := by omega
    cases h1 with
    | inl h1 => exact cover_chunk39_part0_w781 x h h1 he
    | inr h1 =>
      have h2 : x ≤ 391499998 ∨ 391500000 ≤ x := by omega
      cases h2 with
      | inl h2 => exact cover_chunk39_part0_w782 x h1 h2 he
      | inr h2 =>
        have h3 : x ≤ 391999998 ∨ 392000000 ≤ x := by omega
        cases h3 with
        | inl h3 => exact cover_chunk39_part0_w783 x h2 h3 he
        | inr h3 => exact cover_chunk39_part0_w784 x h3 hx1 he

end LeanLab.DtRS1998.Table2Band200
