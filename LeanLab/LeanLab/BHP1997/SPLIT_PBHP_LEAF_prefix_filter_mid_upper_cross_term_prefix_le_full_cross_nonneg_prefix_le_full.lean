import Mathlib

/-!
PBHP unit U02. The target
`LEAF_prefix_filter_mid_upper_cross_term_prefix_le_full_cross_nonneg_prefix_le_full`
states, for all complex P R, `‖P‖ ≤ ‖P + R‖`. False: P = 1, R = -1.
AI wrote this Lean code. Goldbach is open.
-/

namespace LeanLab.BHP1997.PBHP

theorem pbhp_U02_prefix_le_full_false : ¬ ∀ P R : ℂ, ‖P‖ ≤ ‖P + R‖ := by
  intro h
  have := h 1 (-1)
  norm_num at this

end LeanLab.BHP1997.PBHP
