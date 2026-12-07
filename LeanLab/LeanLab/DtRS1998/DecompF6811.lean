/-
SPLIT of `cover_chunk72` from `Table2Band200Leaves.lean`.

The interval from 720000000 through 729999998 is divided into four consecutive
blocks of 2500000 even offsets each. Each block is a separate coverage leaf.
The assembly selects the block containing x after division by 2500000.

The underlying method is the shifted prime sieve on page 207 of P0037. The
banded offsets are the Table 2 row 200 data. A later worker can close each
block with five 500000-wide kernel-checked sieve windows.

AI wrote the Lean code. Binary Goldbach is open.
-/
import LeanLab.DtRS1998.Table2Band200Leaves

namespace LeanLab.DtRS1998.Table2Band200

open LeanLab LeanLab.DtRS1998.DQ3

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false

/-- LEAF: The first quarter of the coverage interval. Every even offset from
720000000 through 722499998 has a prime small complement in the banded list. -/
theorem leaf_cover_chunk72_first : ∀ x : ℕ, 720000000 ≤ x → x ≤ 722499998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hlo hhi he
  sorry

/-- LEAF: The second quarter of the coverage interval. Every even offset from
722500000 through 724999998 has a prime small complement in the banded list. -/
theorem leaf_cover_chunk72_second : ∀ x : ℕ, 722500000 ≤ x → x ≤ 724999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hlo hhi he
  sorry

/-- LEAF: The third quarter of the coverage interval. Every even offset from
725000000 through 727499998 has a prime small complement in the banded list. -/
theorem leaf_cover_chunk72_third : ∀ x : ℕ, 725000000 ≤ x → x ≤ 727499998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hlo hhi he
  sorry

/-- LEAF: The fourth quarter of the coverage interval. Every even offset from
727500000 through 729999998 has a prime small complement in the banded list. -/
theorem leaf_cover_chunk72_fourth : ∀ x : ℕ, 727500000 ≤ x → x ≤ 729999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hlo hhi he
  sorry

/-- The four quarter leaves cover the whole interval. Division by 2500000
identifies the quarter containing x, and each case uses the corresponding leaf. -/
theorem cover_chunk72_F6811 : ∀ x : ℕ, 720000000 ≤ x → x ≤ 729999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hlo hhi he
  generalize hk : x / 2500000 = k
  have h1 : 288 ≤ k := by omega
  have h2 : k ≤ 291 := by omega
  interval_cases k
  · exact leaf_cover_chunk72_first x (by omega) (by omega) he
  · exact leaf_cover_chunk72_second x (by omega) (by omega) he
  · exact leaf_cover_chunk72_third x (by omega) (by omega) he
  · exact leaf_cover_chunk72_fourth x (by omega) (by omega) he

#print axioms cover_chunk72_F6811

end LeanLab.DtRS1998.Table2Band200
