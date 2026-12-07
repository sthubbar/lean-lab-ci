/-
SPLIT of `cover_chunk27` from `Table2Band200Leaves.lean`.

The interval is partitioned into four consecutive blocks of five 500000-wide
coverage windows. Each block is one finite bitmap check. The assembly only
dispatches an input to its block.

AI wrote the Lean code. Binary Goldbach is open.
-/
import LeanLab.DtRS1998.Table2Band200Leaves

namespace LeanLab.DtRS1998.Table2Band200

open LeanLab LeanLab.DtRS1998.DQ3

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false

#eval 270000000 / 500000
#eval (279999998 - 270000000) / 500000 + 1

/-- LEAF: The first five-window block covers every even offset from 270000000 through 272499998 by a prime small complement in the banded list. -/
theorem leaf_chunk27_block_one :
    ∀ x : ℕ, 270000000 ≤ x → x ≤ 272499998 → 2 ∣ x →
      ∃ d ∈ offsets, (x + d).Prime := by
  sorry

/-- LEAF: The second five-window block covers every even offset from 272500000 through 274999998 by a prime small complement in the banded list. -/
theorem leaf_chunk27_block_two :
    ∀ x : ℕ, 272500000 ≤ x → x ≤ 274999998 → 2 ∣ x →
      ∃ d ∈ offsets, (x + d).Prime := by
  sorry

/-- LEAF: The third five-window block covers every even offset from 275000000 through 277499998 by a prime small complement in the banded list. -/
theorem leaf_chunk27_block_three :
    ∀ x : ℕ, 275000000 ≤ x → x ≤ 277499998 → 2 ∣ x →
      ∃ d ∈ offsets, (x + d).Prime := by
  sorry

/-- LEAF: The fourth five-window block covers every even offset from 277500000 through 279999998 by a prime small complement in the banded list. -/
theorem leaf_chunk27_block_four :
    ∀ x : ℕ, 277500000 ≤ x → x ≤ 279999998 → 2 ∣ x →
      ∃ d ∈ offsets, (x + d).Prime := by
  sorry

/-- The four consecutive blocks cover the whole interval from 270000000 through 279999998. -/
theorem cover_chunk27_F6725 : ∀ x : ℕ, 270000000 ≤ x → x ≤ 279999998 → 2 ∣ x → ∃ d ∈ offsets, (x + d).Prime := by
  intro x hlo hhi he
  rcases Nat.lt_or_ge x 272500000 with hsplit | hsplit
  · exact leaf_chunk27_block_one x hlo (by omega) he
  · rcases Nat.lt_or_ge x 275000000 with hsplit | hsplit
    · exact leaf_chunk27_block_two x (by omega) (by omega) he
    · rcases Nat.lt_or_ge x 277500000 with hsplit | hsplit
      · exact leaf_chunk27_block_three x (by omega) (by omega) he
      · exact leaf_chunk27_block_four x (by omega) (by omega) he

#print axioms cover_chunk27_F6725

end LeanLab.DtRS1998.Table2Band200
