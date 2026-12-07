/-
SPLIT of cover_chunk67, FREE-nv-8 task6804, burst 20261207.
Target: LeanLab/LeanLab/DtRS1998/Table2Band200Leaves.lean, theorem cover_chunk67:
  ∀ x : ℕ, 670000000 ≤ x → x ≤ 679999998 → 2 ∣ x → ∃ d ∈ offsets, (x + d).Prime
The range 670000000 through 679999998 is split into four quarter-ranges of width
2500000; each LEAF below covers one quarter and is strictly easier than the target.
The assembly cover_chunk67_F6804 is proved from the four leaves with no sorry.
AI wrote the Lean code. Binary Goldbach is open.
-/
import LeanLab.DtRS1998.Table2Band200Leaves

namespace LeanLab.DtRS1998.Table2Band200

open LeanLab LeanLab.DtRS1998.DQ3

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false

/-- LEAF: first quarter of the split of cover_chunk67: every even offset from
670000000 through 672499998 has a prime small complement in the banded list.
One inequality-range step of the coverage argument, strictly easier than the target. -/
theorem leaf67_quarter0 : ∀ x : ℕ, 670000000 ≤ x → x ≤ 672499998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by sorry

/-- LEAF: second quarter of the split of cover_chunk67: every even offset from
672500000 through 674999998 has a prime small complement in the banded list.
One inequality-range step of the coverage argument, strictly easier than the target. -/
theorem leaf67_quarter1 : ∀ x : ℕ, 672500000 ≤ x → x ≤ 674999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by sorry

/-- LEAF: third quarter of the split of cover_chunk67: every even offset from
675000000 through 677499998 has a prime small complement in the banded list.
One inequality-range step of the coverage argument, strictly easier than the target. -/
theorem leaf67_quarter2 : ∀ x : ℕ, 675000000 ≤ x → x ≤ 677499998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by sorry

/-- LEAF: fourth quarter of the split of cover_chunk67: every even offset from
677500000 through 679999998 has a prime small complement in the banded list.
One inequality-range step of the coverage argument, strictly easier than the target. -/
theorem leaf67_quarter3 : ∀ x : ℕ, 677500000 ≤ x → x ≤ 679999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by sorry

/-- Assembly of the SPLIT of cover_chunk67: the statement of
Table2Band200Leaves.cover_chunk67 copied character for character, proved from the
four quarter leaves with no sorry. -/
theorem cover_chunk67_F6804 : ∀ x : ℕ, 670000000 ≤ x → x ≤ 679999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hlo hhi he
  generalize hk : x / 2500000 = k
  have h1 : 268 ≤ k := by omega
  have h2 : k ≤ 271 := by omega
  interval_cases k
  · exact leaf67_quarter0 x (by omega) (by omega) he
  · exact leaf67_quarter1 x (by omega) (by omega) he
  · exact leaf67_quarter2 x (by omega) (by omega) he
  · exact leaf67_quarter3 x (by omega) (by omega) he

end LeanLab.DtRS1998.Table2Band200
