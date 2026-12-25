import Mathlib

/-!
PBHP unit U03. The target `LEAF_prefix_filter_mid_upper_cross_term_prefix_le_full_cross_nonneg`
states, for all complex P R, `0 ≤ 2 * (P * conj R).re + ‖R‖ ^ 2`. False: P = 1, R = -1
gives -2 + 1 = -1. AI wrote this Lean code. Goldbach is open.
-/

namespace LeanLab.BHP1997.PBHP

theorem pbhp_U03_cross_nonneg_false :
    ¬ ∀ P R : ℂ, 0 ≤ 2 * (P * (starRingEnd ℂ) R).re + ‖R‖ ^ 2 := by
  intro h
  have := h 1 (-1)
  norm_num at this

end LeanLab.BHP1997.PBHP
