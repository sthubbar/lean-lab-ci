/-
Split of the third quarter of the cover chunk 39 statement into five
consecutive banded windows, one LEAF theorem per window. The assembly below
is proved from those five leaves and does not use the target theorem.

The statement is the same band as the one in DecompF6738.lean for the quarter
397500000 through 399999998, even x: some offset of the banded list makes
x + d prime. All five leaves are open; each is one banded window of the same
shape as the proved windows in that module and is closed from a kernel window
check, which is proving work for the worker who takes the leaf.
-/
import LeanLab.task6738.DecompF6738

namespace LeanLab.DtRS1998.Table2Band200

open LeanLab LeanLab.DtRS1998.DQ3

/-- LEAF: step 1 of 5 of the 397500000 through 399999998 band; the block 397500000 through 397999998, even x: some offset d of the banded list makes x + d prime. One banded kernel window, window 795 of the band. -/
theorem cover_chunk39_part3_w795 : ∀ x : ℕ, 397500000 ≤ x → x ≤ 397999998 → 2 ∣ x → ∃ d ∈ offsets, (x + d).Prime := by sorry

/-- LEAF: step 2 of 5 of the 397500000 through 399999998 band; the block 398000000 through 398499998, even x: some offset d of the banded list makes x + d prime. One banded kernel window, window 796 of the band. -/
theorem cover_chunk39_part3_w796 : ∀ x : ℕ, 398000000 ≤ x → x ≤ 398499998 → 2 ∣ x → ∃ d ∈ offsets, (x + d).Prime := by sorry

/-- LEAF: step 3 of 5 of the 397500000 through 399999998 band; the block 398500000 through 398999998, even x: some offset d of the banded list makes x + d prime. One banded kernel window, window 797 of the band. -/
theorem cover_chunk39_part3_w797 : ∀ x : ℕ, 398500000 ≤ x → x ≤ 398999998 → 2 ∣ x → ∃ d ∈ offsets, (x + d).Prime := by sorry

/-- LEAF: step 4 of 5 of the 397500000 through 399999998 band; the block 399000000 through 399499998, even x: some offset d of the banded list makes x + d prime. One banded kernel window, window 798 of the band. -/
theorem cover_chunk39_part3_w798 : ∀ x : ℕ, 399000000 ≤ x → x ≤ 399499998 → 2 ∣ x → ∃ d ∈ offsets, (x + d).Prime := by sorry

/-- LEAF: step 5 of 5 of the 397500000 through 399999998 band; the block 399500000 through 399999998, even x: some offset d of the banded list makes x + d prime. One banded kernel window, window 799 of the band. -/
theorem cover_chunk39_part3_w799 : ∀ x : ℕ, 399500000 ≤ x → x ≤ 399999998 → 2 ∣ x → ∃ d ∈ offsets, (x + d).Prime := by sorry

/-- The five window leaves together give the statement of the band 397500000 through 399999998, even x: some offset of the banded list makes x + d prime. Assembly from the five leaves above, with no leaf closed here and no use of the target theorem. -/
theorem cover_chunk39_part3_split : ∀ x : ℕ, 397500000 ≤ x → x ≤ 399999998 → 2 ∣ x → ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  have h : x ≤ 397999998 ∨ 398000000 ≤ x := by omega
  cases h with
  | inl h => exact cover_chunk39_part3_w795 x hx0 h he
  | inr h =>
    have h1 : x ≤ 398499998 ∨ 398500000 ≤ x := by omega
    cases h1 with
    | inl h1 => exact cover_chunk39_part3_w796 x h h1 he
    | inr h1 =>
      have h2 : x ≤ 398999998 ∨ 399000000 ≤ x := by omega
      cases h2 with
      | inl h2 => exact cover_chunk39_part3_w797 x h1 h2 he
      | inr h2 =>
        have h3 : x ≤ 399499998 ∨ 399500000 ≤ x := by omega
        cases h3 with
        | inl h3 => exact cover_chunk39_part3_w798 x h2 h3 he
        | inr h3 => exact cover_chunk39_part3_w799 x h3 hx1 he

end LeanLab.DtRS1998.Table2Band200
