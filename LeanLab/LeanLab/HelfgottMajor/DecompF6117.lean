import LeanLab.HelfgottMajor.SPLIT_negative_bottom_gaussian_upper_window_low

/-!
# Midpoint split of the inner negative bottom Gaussian window

The source argument is the local Gaussian Mellin estimate in the proof of display 4.43 on
page 43 of the major arcs paper. The present step isolates the two halves of the inner window.
Each half has length one thirtysecond, against one sixteenth for the original window, and both
retain the same reference ordinate minus one and comparison constant three halves. The assembly
only distinguishes the two halves and performs no analytic estimate.

The cut point minus thirtyseven thirtyseconds is the midpoint of minus nineteen sixteenths and
minus nine eighths. Both leaves therefore have nondegenerate intervals and are strictly weaker
than the full window comparison.

AI wrote this Lean code. Binary Goldbach is open.
-/

namespace LeanLab.HelfgottMajor.Decomp431a
open Real LeanLab.HelfgottArcs Decomp269a Decomp269b Decomp389b

/-- LEAF Lower-half window step. For ordinates from minus nineteen sixteenths through the midpoint
minus thirtyseven thirtyseconds, bound the Gaussian Mellin modulus by three halves of its modulus
at ordinate minus one. This is one local norm inequality on an interval of half the original
length. -/
theorem negative_bottom_gaussian_upper_window_low_inner_lower_F6117 (δ : ℝ) {t : ℝ}
    (hlo : -(19 / 16) ≤ t) (hhi : t ≤ -(37 / 32)) :
    ‖gaussianMellin δ ((1 / 2 : ℂ) + (t : ℝ) * Complex.I)‖ ≤
      (3 / 2) * ‖gaussianMellin δ ((1 / 2 : ℂ) - Complex.I)‖ := by
  sorry

/-- LEAF Upper-half window step. For ordinates from the midpoint minus thirtyseven thirtyseconds
through minus nine eighths, bound the Gaussian Mellin modulus by three halves of its modulus at
ordinate minus one. This is the complementary local norm inequality on an interval of half the
original length. -/
theorem negative_bottom_gaussian_upper_window_low_inner_upper_F6117 (δ : ℝ) {t : ℝ}
    (hlo : -(37 / 32) ≤ t) (hhi : t ≤ -(9 / 8)) :
    ‖gaussianMellin δ ((1 / 2 : ℂ) + (t : ℝ) * Complex.I)‖ ≤
      (3 / 2) * ‖gaussianMellin δ ((1 / 2 : ℂ) - Complex.I)‖ := by
  sorry

/-- The full inner-window comparison, assembled by choosing the lower or upper half at the
midpoint. -/
theorem negative_bottom_gaussian_upper_window_low_inner_F6117 (δ : ℝ) {t : ℝ} (hlo : -(19 / 16) ≤ t) (hhi : t ≤ -(9 / 8)) : ‖gaussianMellin δ ((1 / 2 : ℂ) + (t : ℝ) * Complex.I)‖ ≤ (3 / 2) * ‖gaussianMellin δ ((1 / 2 : ℂ) - Complex.I)‖ := by
  rcases le_or_gt t (-(37 / 32) : ℝ) with h | h
  · exact negative_bottom_gaussian_upper_window_low_inner_lower_F6117 δ hlo h
  · exact negative_bottom_gaussian_upper_window_low_inner_upper_F6117 δ (le_of_lt h) hhi

example : type_of% @negative_bottom_gaussian_upper_window_low_inner_F6117 =
    type_of% @negative_bottom_gaussian_upper_window_low_inner := rfl

#eval decide (-(19 / 16 : ℚ) ≤ -(37 / 32 : ℚ) ∧ -(37 / 32 : ℚ) ≤ -(9 / 8 : ℚ))

end LeanLab.HelfgottMajor.Decomp431a
