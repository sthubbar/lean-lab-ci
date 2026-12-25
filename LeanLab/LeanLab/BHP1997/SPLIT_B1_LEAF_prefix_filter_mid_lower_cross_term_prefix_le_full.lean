/- Job B1 unit 1: proof of LEAF_prefix_filter_mid_lower_cross_term_prefix_le_full. AI wrote the Lean code. -/
import LeanLab.BHP1997.SPLIT_LEAF_prefix_filter_mid_lower

namespace LeanLab.BHP1997.DecompC165d
open Classical Complex Decomp132 DecompC165b

/-- The target statement is false: with `P = 1` and `R = -1` the left side is
one and the right side is zero. -/
theorem LEAF_prefix_filter_mid_lower_cross_term_prefix_le_full_b1_false :
    ¬ ∀ (P R : ℂ), ‖P‖ ≤ ‖P + R‖ := by
  intro h
  have h1 := h 1 (-1)
  simp at h1
  norm_num at h1

end LeanLab.BHP1997.DecompC165d
