/-
SPLIT of cover_chunk58 for FREE-nv-12 task6783.
AI wrote this Lean code. Binary Goldbach is open.
The target theorem cover_chunk58 in Table2Band200Leaves.lean covers the even
offsets 580000000 through 589999998. This file splits that 10 million range into
four consecutive blocks of 2500000 each, and asks for a covering leaf per block.
Each leaf is five kernel checked windows of 500000, one fifth of the target
range, hence strictly easier than the whole statement.
-/
import LeanLab.DtRS1998.Table2Band200Leaves

namespace LeanLab.DtRS1998.DecompF6783

open LeanLab.DtRS1998.Table2Band200

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false

/-- LEAF. Block one of the split range: every even offset from 580000000 through
582499998 has a prime small complement in the banded list. Five kernel checked
windows of 500000 each. -/
theorem leaf_cover_580000000_582499998 : ∀ x : ℕ, 580000000 ≤ x → x ≤ 582499998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  sorry

/-- LEAF. Block two of the split range: every even offset from 582500000 through
584999998 has a prime small complement in the banded list. Five kernel checked
windows of 500000 each. -/
theorem leaf_cover_582500000_584999998 : ∀ x : ℕ, 582500000 ≤ x → x ≤ 584999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  sorry

/-- LEAF. Block three of the split range: every even offset from 585000000 through
587499998 has a prime small complement in the banded list. Five kernel checked
windows of 500000 each. -/
theorem leaf_cover_585000000_587499998 : ∀ x : ℕ, 585000000 ≤ x → x ≤ 587499998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  sorry

/-- LEAF. Block four of the split range: every even offset from 587500000 through
589999998 has a prime small complement in the banded list. Five kernel checked
windows of 500000 each. -/
theorem leaf_cover_587500000_589999998 : ∀ x : ℕ, 587500000 ≤ x → x ≤ 589999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  sorry

/-- Assembly of cover_chunk58 from the four block leaves. The range 580000000 to
589999998 is partitioned into four consecutive blocks; each x falls in exactly one
block, and the corresponding leaf supplies the prime complement. -/
theorem cover_chunk58_F6783 : ∀ x : ℕ, 580000000 ≤ x → x ≤ 589999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hlo hhi he
  rcases Nat.lt_or_ge x 582500000 with hb1 | hb1
  · exact leaf_cover_580000000_582499998 x hlo (by omega) he
  · rcases Nat.lt_or_ge x 585000000 with hb2 | hb2
    · exact leaf_cover_582500000_584999998 x (by omega) (by omega) he
    · rcases Nat.lt_or_ge x 587500000 with hb3 | hb3
      · exact leaf_cover_585000000_587499998 x (by omega) (by omega) he
      · exact leaf_cover_587500000_589999998 x (by omega) hhi he

#print axioms cover_chunk58_F6783

end LeanLab.DtRS1998.DecompF6783
