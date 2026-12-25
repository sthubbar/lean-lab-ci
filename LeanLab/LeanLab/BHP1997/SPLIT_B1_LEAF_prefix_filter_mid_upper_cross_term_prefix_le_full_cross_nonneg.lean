/- Job B1 unit 3: proof of LEAF_prefix_filter_mid_upper_cross_term_prefix_le_full_cross_nonneg. AI wrote the Lean code. -/
/-
The target leaf is FALSE as stated: with P = -1 and R = 1 the quantity
2 * Re (P * conj R) + ‖R‖ ^ 2 equals -2 + 1 = -1 < 0.  This file proves the
negation of the universally quantified statement.  Goldbach is open.
-/
import LeanLab.BHP1997.SPLIT_LEAF_prefix_filter_mid_upper_cross_term

namespace LeanLab.BHP1997.DecompC165d
open Classical Complex Decomp132 DecompC165b

/-- The cross-term nonnegativity leaf fails at `P = -1`, `R = 1`. -/
theorem LEAF_prefix_filter_mid_upper_cross_term_prefix_le_full_cross_nonneg_b1_false :
    ¬ ∀ P R : ℂ, 0 ≤ 2 * (P * (starRingEnd ℂ) R).re + ‖R‖ ^ 2 := by
  intro h
  have h1 := h (-1) 1
  norm_num at h1

end LeanLab.BHP1997.DecompC165d
