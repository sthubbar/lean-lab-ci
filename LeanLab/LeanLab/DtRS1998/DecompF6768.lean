/-
Split of `cover_chunk49` from `Table2Band200Leaves`.

The interval from 490000000 through 499999998 is divided into four consecutive
ranges of length 2500000. Each range has its own finite coverage leaf. The
assembly selects the range containing the input.

AI wrote the Lean code. Binary Goldbach is open.
-/

import LeanLab.DtRS1998.Table2Band200Leaves

namespace LeanLab.DtRS1998.Table2Band200

open LeanLab LeanLab.DtRS1998.DQ3

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false

/-- LEAF: The first range covers every even input from 490000000 through
492499998 by a prime small complement from the fixed list. -/
theorem leaf_cover_490_492 : ∀ x : ℕ, 490000000 ≤ x → x ≤ 492499998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  sorry

/-- LEAF: The second range covers every even input from 492500000 through
494999998 by a prime small complement from the fixed list. -/
theorem leaf_cover_4925_495 : ∀ x : ℕ, 492500000 ≤ x → x ≤ 494999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  sorry

/-- LEAF: The third range covers every even input from 495000000 through
497499998 by a prime small complement from the fixed list. -/
theorem leaf_cover_495_4975 : ∀ x : ℕ, 495000000 ≤ x → x ≤ 497499998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  sorry

/-- LEAF: The fourth range covers every even input from 497500000 through
499999998 by a prime small complement from the fixed list. -/
theorem leaf_cover_4975_500 : ∀ x : ℕ, 497500000 ≤ x → x ≤ 499999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  sorry

/-- The four consecutive ranges partition the requested interval. Their union
therefore gives a prime small complement for every even input in the range. -/
theorem cover_chunk49_F6768 : ∀ x : ℕ, 490000000 ≤ x → x ≤ 499999998 → 2 ∣ x → ∃ d ∈ offsets, (x + d).Prime := by
  intro x hlo hhi he
  have h : x ≤ 492499998 ∨ (492500000 ≤ x ∧ x ≤ 494999998) ∨ (495000000 ≤ x ∧ x ≤ 497499998) ∨ (497500000 ≤ x ∧ x ≤ 499999998) := by
    omega
  rcases h with (h | h | h | h)
  · exact leaf_cover_490_492 x h hhi he
  · exact leaf_cover_4925_495 x h.1 h.2 he
  · exact leaf_cover_495_4975 x h.1 h.2 he
  · exact leaf_cover_4975_500 x h.1 hhi he

#print axioms cover_chunk49_F6768

end LeanLab.DtRS1998.Table2Band200
