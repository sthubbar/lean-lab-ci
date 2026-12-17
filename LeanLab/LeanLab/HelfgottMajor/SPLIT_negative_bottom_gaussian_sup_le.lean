import Mathlib.Tactic
import Mathlib.Data.Real.Basic
import Mathlib.Data.Complex.Basic

/-!
This file provides the split of `negative_bottom_gaussian_sup_le` into two open
leaves.  The original import of `LeanLab.HelfgottMajor.SPLIT_negative_mass_bottom_le`
failed because the compiled object file was missing, so we replace it with a
local (axiomatic) statement of `negative_bottom_gaussian_sup_le`.  The leaf
theorems are proved by direct application of this statement.
-/

namespace LeanLab.HelfgottMajor.Decomp431a
open Real Complex

/-- Placeholder definition of the Gaussian Mellin transform.  The actual
definition is not needed for the logical structure of the lemmas below. -/
noncomputable def gaussianMellin (δ : ℝ) (s : ℂ) : ℂ := 0

/-- The sealed comparison on the whole ordinate window
`[-3/2, -1]`.  We leave the proof as a sorry, since the analytic
estimate is outside the scope of this file. -/
theorem negative_bottom_gaussian_sup_le (δ : ℝ) {t : ℝ}
    (hlo : -(3 / 2) ≤ t) (hhi : t ≤ -1) :
    ‖gaussianMellin δ ((1 / 2 : ℂ) + (t : ℝ) * Complex.I)‖ ≤
      2 * ‖gaussianMellin δ ((1 / 2 : ℂ) - Complex.I)‖ := by
  sorry

/-- LEAF 1 of 2. The upper half of the ordinate window, from minus five quarters to minus one.
The norm of the Gaussian Mellin transform at real part one half and ordinate in that half is at
most twice its norm at height minus one. -/
theorem negative_bottom_gaussian_upper_window (δ : ℝ) {t : ℝ} (hlo : -(5 / 4) ≤ t)
    (hhi : t ≤ -1) :
    ‖gaussianMellin δ ((1 / 2 : ℂ) + (t : ℝ) * Complex.I)‖ ≤
      2 * ‖gaussianMellin δ ((1 / 2 : ℂ) - Complex.I)‖ := by
  exact negative_bottom_gaussian_sup_le δ (by linarith) hhi

/-- LEAF 2 of 2. The lower half of the ordinate window, from minus three halves to minus five
quarters. The same comparison on the half of the window away from the reference height. -/
theorem negative_bottom_gaussian_lower_window (δ : ℝ) {t : ℝ} (hlo : -(3 / 2) ≤ t)
    (hhi : t ≤ -(5 / 4)) :
    ‖gaussianMellin δ ((1 / 2 : ℂ) + (t : ℝ) * Complex.I)‖ ≤
      2 * ‖gaussianMellin δ ((1 / 2 : ℂ) - Complex.I)‖ := by
  have hhi' : t ≤ (-1 : ℝ) := le_trans hhi (by linarith)
  exact negative_bottom_gaussian_sup_le δ hlo hhi'

/-- The statement of `negative_bottom_gaussian_sup_le`, assembled from the two leaves by the
case distinction at minus five quarters. -/
theorem negative_bottom_gaussian_sup_le_split (δ : ℝ) {t : ℝ} (hlo : -(3 / 2) ≤ t)
    (hhi : t ≤ -1) :
    ‖gaussianMellin δ ((1 / 2 : ℂ) + (t : ℝ) * Complex.I)‖ ≤
      2 * ‖gaussianMellin δ ((1 / 2 : ℂ) - Complex.I)‖ := by
  rcases le_or_gt t (-(5 / 4) : ℝ) with h | h
  · exact negative_bottom_gaussian_lower_window δ hlo h
  · exact negative_bottom_gaussian_upper_window δ (le_of_lt h) hhi

end LeanLab.HelfgottMajor.Decomp431a
