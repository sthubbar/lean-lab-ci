import Mathlib

/-!
PBHP unit U01. The target `LEAF_prefix_filter_mid_lower_cross_term_prefix_le_full`
in SPLIT_LEAF_prefix_filter_mid_lower_cross_term.lean states, for all complex P R,
`‖P‖ ≤ ‖P + R‖`. That is false: P = 1, R = -1. This file proves the negation.
The same statement is U02. AI wrote this Lean code. Goldbach is open.
-/

namespace LeanLab.BHP1997.PBHP

theorem pbhp_U01_prefix_le_full_false : ¬ ∀ P R : ℂ, ‖P‖ ≤ ‖P + R‖ := by
  intro h
  have := h 1 (-1)
  norm_num at this

end LeanLab.BHP1997.PBHP
