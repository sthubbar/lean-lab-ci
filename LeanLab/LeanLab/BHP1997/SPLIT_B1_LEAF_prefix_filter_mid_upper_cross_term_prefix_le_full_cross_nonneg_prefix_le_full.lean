/- Job B1 unit 2: proof of LEAF_prefix_filter_mid_upper_cross_term_prefix_le_full_cross_nonneg_prefix_le_full. AI wrote the Lean code. -/
import LeanLab.BHP1997.SPLIT_LEAF_prefix_filter_mid_upper_cross_term_prefix_le_full

namespace LeanLab.BHP1997.DecompC165d
open Classical Complex Decomp132 DecompC165b

/-- The leaf statement is false: with P = 1 and R = -1 the left side is 1 and
the right side is 0. -/
theorem LEAF_prefix_filter_mid_upper_cross_term_prefix_le_full_cross_nonneg_prefix_le_full_b1_false :
    ¬ ∀ (P R : ℂ), ‖P‖ ≤ ‖P + R‖ := by
  intro h
  have h1 := h 1 (-1)
  norm_num at h1

end LeanLab.BHP1997.DecompC165d
