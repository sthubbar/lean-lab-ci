/-
Split of `cover_chunk46` from `Table2Band200Leaves.lean`.

The interval from 460000000 through 469999998 is divided into four consecutive
blocks of 2500000 even offsets each.  Each block is a separate coverage leaf.
The assembly selects the block containing x after division by 2500000.

AI wrote the Lean code. Binary Goldbach is open.
-/
import LeanLab.DtRS1998.Table2Band200Leaves

namespace LeanLab.DtRS1998.Table2Band200

open LeanLab LeanLab.DtRS1998.DQ3

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false

/-- LEAF: The first quarter of the coverage interval. Every even offset from
460000000 through 462499998 has a prime small complement in the banded list. -/
theorem leaf_cover_chunk46_first : ∀ x : ℕ, 460000000 ≤ x → x ≤ 462499998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  sorry

/-- LEAF: The second quarter of the coverage interval. Every even offset from
462500000 through 464999998 has a prime small complement in the banded list. -/
theorem leaf_cover_chunk46_second : ∀ x : ℕ, 462500000 ≤ x → x ≤ 464999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  sorry

/-- LEAF: The third quarter of the coverage interval. Every even offset from
465000000 through 467499998 has a prime small complement in the banded list. -/
theorem leaf_cover_chunk46_third : ∀ x : ℕ, 465000000 ≤ x → x ≤ 467499998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  sorry

/-- LEAF: The fourth quarter of the coverage interval. Every even offset from
467500000 through 469999998 has a prime small complement in the banded list. -/
theorem leaf_cover_chunk46_fourth : ∀ x : ℕ, 467500000 ≤ x → x ≤ 469999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  sorry

/-- The four quarter leaves cover the whole interval. Division by 2500000
identifies the quarter containing x, and each case uses the corresponding leaf. -/
theorem cover_chunk46_F6765 : ∀ x : ℕ, 460000000 ≤ x → x ≤ 469999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hlo hhi he
  generalize hk : x / 2500000 = k
  have h1 : 184 ≤ k := by omega
  have h2 : k ≤ 187 := by omega
  interval_cases k
  · exact leaf_cover_chunk46_first x (by omega) (by omega) he
  · exact leaf_cover_chunk46_second x (by omega) (by omega) he
  · exact leaf_cover_chunk46_third x (by omega) (by omega) he
  · exact leaf_cover_chunk46_fourth x (by omega) (by omega) he

#print axioms cover_chunk46_F6765

end LeanLab.DtRS1998.Table2Band200
