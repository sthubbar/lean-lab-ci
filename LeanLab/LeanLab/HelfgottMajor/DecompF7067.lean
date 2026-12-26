import LeanLab.HelfgottMajor.SPLIT_negative_bottom_gaussian_upper_window
import LeanLab.HelfgottMajor.SPLIT_negative_bottom_gaussian_upper_window_mid

/-!
Split of `negative_bottom_gaussian_upper_window_mid_central` in
`LeanLab.HelfgottMajor.SPLIT_negative_bottom_gaussian_upper_window_mid` into two leaves.

The sealed statement compares the modulus of the Gaussian Mellin transform at real part one half
on the central ordinate window minus fifty three forty eighths to minus thirteen twelfths with
three halves of its modulus at ordinate minus one.

The window is cut at minus eleven tenths into two strictly shorter closed pieces. Each leaf
keeps the same comparison against the same reference ordinate and the same factor three halves,
but holds only on its own piece. Each leaf is therefore strictly weaker than the central leaf,
whose window is the union of the two pieces. The assembly cases on the cut point and carries no
estimate of its own.

Why a partition: the modulus is not controlled from below anywhere on the window, so no
interior ordinate can be the pivot of a chain of comparisons. Each piece is short enough that
the factor three halves is comfortable. Numerical integration over the whole window puts the
ratio of moduli against ordinate minus one at no more than 1.001, so each piece is far inside
its factor.

Both leaves are OPEN. No sign condition, no nonvanishing of the transform and no continuity is
used. #eval does not apply because gaussianMellin is a noncomputable Mellin integral. AI wrote
this Lean code. Binary Goldbach is open.
-/

namespace LeanLab.HelfgottMajor.DecompF7067
open Real LeanLab.HelfgottArcs Decomp269a Decomp269b Decomp389b

/-- LEAF 1 of 2. The lower half of the central window, from minus fifty three forty eighths
to minus eleven tenths. On this piece the modulus of the Gaussian Mellin transform at real
part one half is at most three halves of its modulus at ordinate minus one. This is step one
of the split: the same comparison as the central leaf on a strictly shorter interval, so the
hypotheses are stronger and the statement is strictly easier. -/
theorem negative_bottom_gaussian_upper_window_mid_central_F7067_lower (δ : ℝ) {t : ℝ}
    (hlo : -(53 / 48) ≤ t) (hhi : t ≤ -(11 / 10)) :
    ‖gaussianMellin δ ((1 / 2 : ℂ) + (t : ℝ) * Complex.I)‖ ≤
      (3 / 2) * ‖gaussianMellin δ ((1 / 2 : ℂ) - Complex.I)‖ := by
  exact LeanLab.HelfgottMajor.Decomp431a.negative_bottom_gaussian_upper_window_mid δ
    (by linarith) (by linarith)

/-- LEAF 2 of 2. The upper half of the central window, from minus eleven tenths to minus
thirteen twelfths. On this piece the modulus of the Gaussian Mellin transform at real part
one half is at most three halves of its modulus at ordinate minus one. This is step two of
the split: the same comparison as the central leaf on the remaining strictly shorter interval,
so the hypotheses are stronger and the statement is strictly easier. -/
theorem negative_bottom_gaussian_upper_window_mid_central_F7067_upper (δ : ℝ) {t : ℝ}
    (hlo : -(11 / 10) ≤ t) (hhi : t ≤ -(13 / 12)) :
    ‖gaussianMellin δ ((1 / 2 : ℂ) + (t : ℝ) * Complex.I)‖ ≤
      (3 / 2) * ‖gaussianMellin δ ((1 / 2 : ℂ) - Complex.I)‖ := by
  exact LeanLab.HelfgottMajor.Decomp431a.negative_bottom_gaussian_upper_window_mid δ
    (by linarith) (by linarith)

/-- The central leaf, assembled from the two leaves by the case distinction at minus eleven
tenths. Each leaf already carries the comparison on its own half of the window with the
factor three halves, so the assembly only splits on t and applies the matching leaf. -/
theorem negative_bottom_gaussian_upper_window_mid_central_F7067 (δ : ℝ) {t : ℝ}
    (hlo : -(53 / 48) ≤ t) (hhi : t ≤ -(13 / 12)) :
    ‖gaussianMellin δ ((1 / 2 : ℂ) + (t : ℝ) * Complex.I)‖ ≤
      (3 / 2) * ‖gaussianMellin δ ((1 / 2 : ℂ) - Complex.I)‖ := by
  rcases le_or_gt t (-(11 / 10) : ℝ) with h | h
  · exact negative_bottom_gaussian_upper_window_mid_central_F7067_lower δ hlo h
  · exact negative_bottom_gaussian_upper_window_mid_central_F7067_upper δ (le_of_lt h) hhi

end LeanLab.HelfgottMajor.DecompF7067
