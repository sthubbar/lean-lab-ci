import LeanLab.HelfgottMajor.SPLIT_negative_bottom_gaussian_upper_window_low

/-!
Split of `negative_bottom_gaussian_upper_window_low_middle` in
`LeanLab.HelfgottMajor.SPLIT_negative_bottom_gaussian_upper_window_low`, class OPEN, into two
leaves by shrinking the ordinate window.

The sealed statement (P0014 page 43, proof of display 4.43) compares the norm of the Gaussian
Mellin transform F_delta at real part one half and ordinate t in [-39/32, -19/16], a window of
width one thirtysecond, with three halves of its norm at ordinate minus one, uniform in the
smoothing parameter delta.

The window is cut at its midpoint -77/64 into two pieces of length one sixty-fourth each, both
strictly shorter than the sealed window. Each leaf carries the same comparison with the same factor
three halves against the same reference ordinate minus one, so each leaf is strictly weaker than the
target: it holds for fewer ordinates and introduces no intermediate value, no extra factor and no
continuity assumption.

The assembly cases on whether t lies on the lower or the upper piece and applies the leaf covering
that piece. It carries no estimate of its own and no sorry; every leaf is left OPEN for the other
workers.

Both leaves are OPEN. AI wrote this Lean code. Binary Goldbach is open.
-/

namespace LeanLab.HelfgottMajor.Decomp431a
open Real LeanLab.HelfgottArcs Decomp269a Decomp269b Decomp389b

/-- LEAF 1 of 2. The lower piece of the window, from -39/32 to its midpoint -77/64, length one
sixty-fourth. On it the norm of F_delta at real part one half is at most three halves of its norm at
ordinate minus one, stated against the same reference ordinate directly. Strictly weaker than the
target because the ordinate interval is strictly shorter. -/
theorem negative_bottom_gaussian_upper_window_low_middle_low (δ : ℝ) {t : ℝ}
    (hlo : -(39 / 32) ≤ t) (hmi : t ≤ -(77 / 64)) :
    ‖gaussianMellin δ ((1 / 2 : ℂ) + (t : ℝ) * Complex.I)‖ ≤
      (3 / 2) * ‖gaussianMellin δ ((1 / 2 : ℂ) - Complex.I)‖ := by
  sorry

/-- LEAF 2 of 2. The upper piece of the window, from its midpoint -77/64 to -19/16, length one
sixty-fourth. On it the norm of F_delta at real part one half is at most three halves of its norm at
ordinate minus one, stated against the same reference ordinate directly. Strictly weaker than the
target because the ordinate interval is strictly shorter. -/
theorem negative_bottom_gaussian_upper_window_low_middle_high (δ : ℝ) {t : ℝ}
    (hmi : -(77 / 64) ≤ t) (hhi : t ≤ -(19 / 16)) :
    ‖gaussianMellin δ ((1 / 2 : ℂ) + (t : ℝ) * Complex.I)‖ ≤
      (3 / 2) * ‖gaussianMellin δ ((1 / 2 : ℂ) - Complex.I)‖ := by
  sorry

/-- The statement of `negative_bottom_gaussian_upper_window_low_middle`, assembled from the two
leaves by the case distinction at the midpoint -77/64. Each leaf already carries the comparison on
its own piece of the interval with the factor three halves, so the assembly only selects the piece
holding the ordinate. It carries no estimate of its own and no sorry. -/
theorem negative_bottom_gaussian_upper_window_low_middle_F6118 (δ : ℝ) {t : ℝ}
    (hlo : -(39 / 32) ≤ t) (hhi : t ≤ -(19 / 16)) :
    ‖gaussianMellin δ ((1 / 2 : ℂ) + (t : ℝ) * Complex.I)‖ ≤
      (3 / 2) * ‖gaussianMellin δ ((1 / 2 : ℂ) - Complex.I)‖ := by
  by_cases h : t ≤ -(77 / 64 : ℝ)
  · exact negative_bottom_gaussian_upper_window_low_middle_low δ hlo h
  · have h₁ : -(77 / 64 : ℝ) ≤ t := by
      by_contra h₁
      have h₂ : t ≤ -(77 / 64 : ℝ) := by
        linarith [lt_iff_not_ge.mpr h₁]
      exact h h₂
    exact negative_bottom_gaussian_upper_window_low_middle_high δ h₁ hhi

end LeanLab.HelfgottMajor.Decomp431a
