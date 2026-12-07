-- SPLIT of `cover_chunk54` from Table2Band200Leaves.lean (Table 2 row 200, log10 B = 200, chunk 54).
-- The even x-range [540000000, 549999998] is cut into four consecutive sub-ranges.
-- Each leaf covers one sub-range with the same banded offset list; every leaf is a
-- finite coverage check strictly easier than the target and is left open for other
-- workers. The assembly is proved outright from the leaves with no sorry.
-- AI wrote the Lean code. Binary Goldbach is open.

import LeanLab.DtRS1998.Table2Band200Leaves

namespace LeanLab.DtRS1998.Table2Band200

open LeanLab LeanLab.DtRS1998.DQ3
open Nat List

/-- LEAF Coverage of the first sub-range 540000000 ≤ x ≤ 542500000: every even x in this
sub-range has a prime small complement x + d with d ∈ offsets in the banded list. -/
theorem leaf_cover_chunk54_range0 :
    ∀ x : ℕ, 540000000 ≤ x → x ≤ 542500000 → 2 ∣ x → ∃ d ∈ offsets, (x + d).Prime := by sorry

/-- LEAF Coverage of the second sub-range 542500000 ≤ x ≤ 545000000: every even x in this
sub-range has a prime small complement x + d with d ∈ offsets in the banded list. -/
theorem leaf_cover_chunk54_range1 :
    ∀ x : ℕ, 542500000 ≤ x → x ≤ 545000000 → 2 ∣ x → ∃ d ∈ offsets, (x + d).Prime := by sorry

/-- LEAF Coverage of the third sub-range 545000000 ≤ x ≤ 547500000: every even x in this
sub-range has a prime small complement x + d with d ∈ offsets in the banded list. -/
theorem leaf_cover_chunk54_range2 :
    ∀ x : ℕ, 545000000 ≤ x → x ≤ 547500000 → 2 ∣ x → ∃ d ∈ offsets, (x + d).Prime := by sorry

/-- LEAF Coverage of the fourth sub-range 547500000 ≤ x ≤ 549999998: every even x in this
sub-range has a prime small complement x + d with d ∈ offsets in the banded list. -/
theorem leaf_cover_chunk54_range3 :
    ∀ x : ℕ, 547500000 ≤ x → x ≤ 549999998 → 2 ∣ x → ∃ d ∈ offsets, (x + d).Prime := by sorry

/-- The cover_chunk54 assembly: for every even x in [540000000, 549999998], a case split on
the four sub-ranges reduces the goal to the corresponding leaf. Proved outright from the
leaves with no sorry. -/
theorem cover_chunk54_F6773 :
    ∀ x : ℕ, 540000000 ≤ x → x ≤ 549999998 → 2 ∣ x → ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx₁ hx₂ he
  have h₀ : x ≤ 542500000 ∨ 542500000 < x := by omega
  cases h₀ with
  | inl h₀ =>
    exact leaf_cover_chunk54_range0 x hx₁ h₀ he
  | inr h₀ =>
    have h₁ : x ≤ 545000000 ∨ 545000000 < x := by omega
    cases h₁ with
    | inl h₁ =>
      have h₀' : 542500000 ≤ x := by linarith
      exact leaf_cover_chunk54_range1 x h₀' h₁ he
    | inr h₁ =>
      have h₂ : x ≤ 547500000 ∨ 547500000 < x := by omega
      cases h₂ with
      | inl h₂ =>
        have h₁' : 545000000 ≤ x := by linarith
        exact leaf_cover_chunk54_range2 x h₁' h₂ he
      | inr h₂ =>
        have h₂' : 547500000 ≤ x := by linarith
        exact leaf_cover_chunk54_range3 x h₂' hx₂ he

#print axioms cover_chunk54_F6773

end LeanLab.DtRS1998.Table2Band200
