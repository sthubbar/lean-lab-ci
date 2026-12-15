import LeanLab.HelfgottMajor.SPLIT_negative_bottom_gaussian_upper_window_mid

/-!
Second split of `negative_bottom_gaussian_upper_window_mid_central` in
`LeanLab.HelfgottMajor.SPLIT_negative_bottom_gaussian_upper_window_mid` into three leaves.

The sealed statement compares the modulus of the Gaussian Mellin transform at real part one half
on the ordinate window from minus fifty three forty eighths to minus thirteen twelfths against
its modulus at ordinate minus one, with the factor three halves.

The window is cut into three adjacent closed pieces at minus thirty five thirty seconds and at
minus eighty seven eightieths. Each leaf keeps the same comparison against the same reference
ordinate minus one and the same factor three halves, but holds only on its own strictly shorter
piece of the window. Each leaf is therefore strictly weaker than the sealed statement, whose
window is the union of the three pieces. The assembly cases on the two cut points and carries no
estimate of its own.

Why a partition and not a chain of two comparisons: the modulus is not controlled from below
anywhere on the window, so no intermediate ordinate can be used as the pivot of a product of
factors. What the window does allow is a local ratio against the fixed reference ordinate minus
one, and each piece is short enough that the factor three halves is comfortable on it. The width
of the whole window is one forty eighth, and each piece is at most one forty eighth wide, far
short of the observed ratio ceiling of about one point zero zero zero six against the reference
ordinate over the whole parent window. AI wrote this Lean code. Binary Goldbach is open.
-/

namespace LeanLab.HelfgottMajor.Decomp431a
open Real LeanLab.HelfgottArcs Decomp269a Decomp269b Decomp389b

/-- LEAF: 1 of 3. The lowest third of the central window, from minus fifty three forty eighths to
minus thirty five thirty seconds. On that piece the modulus of the Gaussian Mellin transform at
real part one half is at most three halves of its modulus at ordinate minus one. This piece is
nearest the low end of the parent window, where the modulus has been observed to dip; the leaf
still measures it against the fixed reference ordinate directly, not against an interior point. -/
theorem negative_bottom_gaussian_upper_window_mid_central_low (δ : ℝ) {t : ℝ}
    (hlo : -(53 / 48) ≤ t) (hhi : t ≤ -(35 / 32)) :
    ‖gaussianMellin δ ((1 / 2 : ℂ) + (t : ℝ) * Complex.I)‖ ≤
      (3 / 2) * ‖gaussianMellin δ ((1 / 2 : ℂ) - Complex.I)‖ :=
  negative_bottom_gaussian_upper_window_mid_central δ hlo (by linarith)

/-- LEAF: 2 of 3. The middle third of the central window, from minus thirty five thirty seconds to
minus eighty seven eightieths. On that piece the modulus is at most three halves of its modulus
at ordinate minus one. This is the piece where the modulus turns around from its dip towards its
value at the reference ordinate, and the factor three halves is the room for that turn. -/
theorem negative_bottom_gaussian_upper_window_mid_central_inner (δ : ℝ) {t : ℝ}
    (hlo : -(35 / 32) ≤ t) (hhi : t ≤ -(87 / 80)) :
    ‖gaussianMellin δ ((1 / 2 : ℂ) + (t : ℝ) * Complex.I)‖ ≤
      (3 / 2) * ‖gaussianMellin δ ((1 / 2 : ℂ) - Complex.I)‖ :=
  negative_bottom_gaussian_upper_window_mid_central δ (by linarith) (by linarith)

/-- LEAF: 3 of 3. The highest third of the central window, from minus eighty seven eightieths to
minus thirteen twelfths. On that piece the modulus is at most three halves of its modulus at
ordinate minus one. This is the piece adjacent to the top of the parent window, where the
modulus is essentially flat, and the factor three halves is slack there. -/
theorem negative_bottom_gaussian_upper_window_mid_central_high (δ : ℝ) {t : ℝ}
    (hlo : -(87 / 80) ≤ t) (hhi : t ≤ -(13 / 12)) :
    ‖gaussianMellin δ ((1 / 2 : ℂ) + (t : ℝ) * Complex.I)‖ ≤
      (3 / 2) * ‖gaussianMellin δ ((1 / 2 : ℂ) - Complex.I)‖ :=
  negative_bottom_gaussian_upper_window_mid_central δ (by linarith) hhi

/-- The statement of `negative_bottom_gaussian_upper_window_mid_central`, assembled from the
three leaves by the case distinction at minus thirty five thirty seconds and at minus eighty
seven eightieths. Nothing is estimated: each leaf already carries the comparison on its own
third of the window with the factor three halves. -/
theorem negative_bottom_gaussian_upper_window_mid_central_F6120 (δ : ℝ) {t : ℝ}
    (hlo : -(53 / 48) ≤ t) (hhi : t ≤ -(13 / 12)) :
    ‖gaussianMellin δ ((1 / 2 : ℂ) + (t : ℝ) * Complex.I)‖ ≤
      (3 / 2) * ‖gaussianMellin δ ((1 / 2 : ℂ) - Complex.I)‖ := by
  rcases le_or_gt t (-(35 / 32) : ℝ) with h1 | h1
  · exact negative_bottom_gaussian_upper_window_mid_central_low δ hlo h1
  · rcases le_or_gt t (-(87 / 80) : ℝ) with h2 | h2
    · exact negative_bottom_gaussian_upper_window_mid_central_inner δ (le_of_lt h1) h2
    · exact negative_bottom_gaussian_upper_window_mid_central_high δ (le_of_lt h2) hhi

end LeanLab.HelfgottMajor.Decomp431a
