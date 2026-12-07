/-
SPLIT of cover_chunk48 for FREE-nv-4 task6767, burst DecompF6767.
Target: theorem cover_chunk48 in Table2Band200Leaves.lean, class CITED, the
coverage of the even offsets 480000000 through 489999998 by the banded list of
Table2Band200Data. AI wrote this Lean code. Binary Goldbach is open.

The chunk splits into four consecutive quarters of width 2500000. Each quarter
is one LEAF: five kernel checked windows of width 500000 in the scheme of
Table2Band200Windows0, each window a shifted bitmap check through
Certificate294.offset_window with lo = x0 + 189 and W = 899349. A quarter is
strictly easier than the whole chunk because its interval is four times
shorter. The assembly below combines the four leaves by division and has no
sorry.
-/
import LeanLab.DtRS1998.Table2Band200Leaves

namespace LeanLab.DtRS1998.DecompF6767

open LeanLab LeanLab.DtRS1998.DQ3 LeanLab.DtRS1998.Table2Band200

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false

/-- LEAF. First quarter of the chunk: every even offset x with 480000000 <= x
<= 482499998 has a prime complement x + d in the banded list. This is the
union of five kernel checked windows of width 500000, so the interval is four
times shorter than the chunk. -/
theorem leaf_48_a : ∀ x : ℕ, 480000000 ≤ x → x ≤ 482499998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  sorry

/-- LEAF. Second quarter of the chunk: every even offset x with 482500000 <= x
<= 484999998 has a prime complement x + d in the banded list. This is the
union of five kernel checked windows of width 500000, so the interval is four
times shorter than the chunk. -/
theorem leaf_48_b : ∀ x : ℕ, 482500000 ≤ x → x ≤ 484999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  sorry

/-- LEAF. Third quarter of the chunk: every even offset x with 485000000 <= x
<= 487499998 has a prime complement x + d in the banded list. This is the
union of five kernel checked windows of width 500000, so the interval is four
times shorter than the chunk. -/
theorem leaf_48_c : ∀ x : ℕ, 485000000 ≤ x → x ≤ 487499998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  sorry

/-- LEAF. Fourth quarter of the chunk: every even offset x with 487500000 <= x
<= 489999998 has a prime complement x + d in the banded list. This is the
union of five kernel checked windows of width 500000, so the interval is four
times shorter than the chunk. -/
theorem leaf_48_d : ∀ x : ℕ, 487500000 ≤ x → x ≤ 489999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  sorry

/-- Assembly of the four quarter leaves: every x in the chunk falls in exactly
one quarter by division by 2500000, and each quarter leaf covers its block.
The statement after the name is copied character for character from
cover_chunk48 in Table2Band200Leaves.lean. -/
theorem cover_chunk48_F6767 : ∀ x : ℕ, 480000000 ≤ x → x ≤ 489999998 → 2 ∣ x → ∃ d ∈ offsets, (x + d).Prime := by
  intro x hlo hhi he
  generalize hk : x / 2500000 = k
  have h1 : 192 ≤ k := by omega
  have h2 : k ≤ 195 := by omega
  interval_cases k
  · exact leaf_48_a x (by omega) (by omega) he
  · exact leaf_48_b x (by omega) (by omega) he
  · exact leaf_48_c x (by omega) (by omega) he
  · exact leaf_48_d x (by omega) (by omega) he

#print axioms cover_chunk48_F6767

end LeanLab.DtRS1998.DecompF6767
