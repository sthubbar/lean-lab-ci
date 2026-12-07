/-
SPLIT of cover_chunk92 for FREE-nv-10 task6832.
AI wrote this Lean code. Binary Goldbach is open.

The target theorem cover_chunk92 in Table2Band200Leaves.lean asks that every
even x with 920000000 <= x <= 929999998 has some offset d in the banded list
of Table2Band200Data.lean with x + d prime. This file splits that range into
four consecutive quarters of width 2500000:

  quarter one   920000000 <= x <= 922499998
  quarter two   922500000 <= x <= 924999998
  quarter three 925000000 <= x <= 927499998
  quarter four  927500000 <= x <= 929999998

Each leaf is the coverage statement for one quarter only, hence strictly
easier than the whole chunk. The assembly reassembles the four quarters by
an interval case split.
-/
import LeanLab.DtRS1998.Table2Band200Leaves

namespace LeanLab.DtRS1998.DecompF6832

open LeanLab LeanLab.DtRS1998.DQ3 LeanLab.DtRS1998.Table2Band200

/-- LEAF. Quarter one of the split range: every even x with
920000000 <= x <= 922499998 has an offset d in the banded list with x + d
prime. One finite coverage check over a quarter of the chunk range. -/
theorem leaf_quarter_one : ∀ x : ℕ, 920000000 ≤ x → x ≤ 922499998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  sorry

/-- LEAF. Quarter two of the split range: every even x with
922500000 <= x <= 924999998 has an offset d in the banded list with x + d
prime. One finite coverage check over a quarter of the chunk range. -/
theorem leaf_quarter_two : ∀ x : ℕ, 922500000 ≤ x → x ≤ 924999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  sorry

/-- LEAF. Quarter three of the split range: every even x with
925000000 <= x <= 927499998 has an offset d in the banded list with x + d
prime. One finite coverage check over a quarter of the chunk range. -/
theorem leaf_quarter_three : ∀ x : ℕ, 925000000 ≤ x → x ≤ 927499998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  sorry

/-- LEAF. Quarter four of the split range: every even x with
927500000 <= x <= 929999998 has an offset d in the banded list with x + d
prime. One finite coverage check over a quarter of the chunk range. -/
theorem leaf_quarter_four : ∀ x : ℕ, 927500000 ≤ x → x ≤ 929999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  sorry

/-- The whole chunk, assembled from the four quarter leaves by an interval
case split: any even x in 920000000 <= x <= 929999998 lies in exactly one of
the four quarters. -/
theorem cover_chunk92_F6832 : ∀ x : ℕ, 920000000 ≤ x → x ≤ 929999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  rcases Nat.lt_or_ge x 922500000 with h | h
  · rcases Nat.lt_or_ge x 920000000 with _ | h'
    · exact leaf_quarter_one x hx0 (by omega) he
    · omega
  · rcases Nat.lt_or_ge x 925000000 with h2 | h2
    · exact leaf_quarter_two x h (by omega) he
    · rcases Nat.lt_or_ge x 927500000 with h3 | h3
      · exact leaf_quarter_three x h2 (by omega) he
      · exact leaf_quarter_four x h3 hx1 he

#print axioms cover_chunk92_F6832

end LeanLab.DtRS1998.DecompF6832
