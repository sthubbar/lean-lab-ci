/-
SPLIT of leaf_chunk50_0 in DecompF6769 for FREE-nv-2 task6868.
AI wrote this Lean code. Binary Goldbach is open.
The target leaf_chunk50_0 asks that every even x with 500000000 <= x <=
501999998 has some d in the banded list offsets with x + d prime.

This file splits the range into four consecutive sub-ranges of width 500000
(the four kernel windows 10000-10003):

  sub-range A   500000000 <= x <= 500499998
  sub-range B   500500000 <= x <= 500999998
  sub-range C   501000000 <= x <= 501499998
  sub-range D   501500000 <= x <= 501999998

Each leaf is the same covering statement restricted to one sub-range, hence
strictly easier than the whole range. The assembly leaf_chunk50_0_F6868
dispatches on which sub-range x lies in.

Repair note, OMOS-fix for the branch free-nv-2/task6868: this file first landed
as LeanLab/DtRS1998/DecompF6868.lean and is moved here with its statements and
its namespace unchanged. LeanLab.DtRS1998.DecompF6769 does not import it: the
lab import rule admits a new import only when the closure is sorry free, and
this closure has four open leaves, so leaf_chunk50_0 keeps its own LEAF sorry
in DecompF6769 and the two statements stay in step by hand.
-/
import LeanLab.DtRS1998.DecompF6769

namespace LeanLab.DtRS1998.Table2Band200

open LeanLab LeanLab.DtRS1998.DQ3

/-- LEAF: Sub-range A of the split: every even x with 500000000 <= x <=
500499998 has some d in offsets with x + d prime. This is the first quarter
of the target range, kernel window 10000. -/
theorem leaf_chunk50_0_a : ∀ x : ℕ, 500000000 ≤ x → x ≤ 500499998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by sorry

/-- LEAF: Sub-range B of the split: every even x with 500500000 <= x <=
500999998 has some d in offsets with x + d prime. This is the second quarter
of the target range, kernel window 10001. -/
theorem leaf_chunk50_0_b : ∀ x : ℕ, 500500000 ≤ x → x ≤ 500999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by sorry

/-- LEAF: Sub-range C of the split: every even x with 501000000 <= x <=
501499998 has some d in offsets with x + d prime. This is the third quarter
of the target range, kernel window 10002. -/
theorem leaf_chunk50_0_c : ∀ x : ℕ, 501000000 ≤ x → x ≤ 501499998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by sorry

/-- LEAF: Sub-range D of the split: every even x with 501500000 <= x <=
501999998 has some d in offsets with x + d prime. This is the last quarter
of the target range, kernel window 10003. -/
theorem leaf_chunk50_0_d : ∀ x : ℕ, 501500000 ≤ x → x ≤ 501999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by sorry

/-- The whole target range of leaf_chunk50_0, proved from the four sub-range
leaves by dispatching on which quarter of the range x lies in. -/
theorem leaf_chunk50_0_F6868 : ∀ x : ℕ, 500000000 ≤ x → x ≤ 501999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hlo hhi he
  rcases Nat.lt_or_ge x 500500000 with h | h
  · exact leaf_chunk50_0_a x hlo (by omega) he
  · rcases Nat.lt_or_ge x 501000000 with h2 | h2
    · exact leaf_chunk50_0_b x (by omega) (by omega) he
    · rcases Nat.lt_or_ge x 501500000 with h3 | h3
      · exact leaf_chunk50_0_c x (by omega) (by omega) he
      · exact leaf_chunk50_0_d x (by omega) hhi he

end LeanLab.DtRS1998.Table2Band200
