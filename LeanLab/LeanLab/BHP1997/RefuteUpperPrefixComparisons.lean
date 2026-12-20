/-
P0069 page 3, display 1.8. Audit of two lab prefix comparison leaves.
AI wrote the Lean code. Goldbach is open.
-/
import Mathlib.Analysis.Complex.Norm
import Mathlib.Tactic.NormNum

namespace LeanLab.BHP1997.DecompC165d

/-- P0069 page 3, display 1.8, audit of the lab prefix comparison.
Opposite complex numbers refute both the universal prefix norm comparison
and the proposed nonnegativity of its cross term. -/
theorem upper_prefix_cancellation_refutes_comparisons :
    (¬ ∀ P R : ℂ, ‖P‖ ≤ ‖P + R‖) ∧
      (¬ ∀ P R : ℂ, 0 ≤ 2 * (P * (starRingEnd ℂ) R).re + ‖R‖ ^ 2) := by
  constructor
  · intro h
    have contra := h (-1) 1
    norm_num [Complex.norm_def, Complex.normSq_apply] at contra
  · intro h
    have contra := h (-1) 1
    norm_num [Complex.norm_def, Complex.normSq_apply] at contra

end LeanLab.BHP1997.DecompC165d
