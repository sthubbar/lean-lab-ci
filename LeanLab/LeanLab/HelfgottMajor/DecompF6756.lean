import LeanLab.HelfgottMajor.SPLIT_tail_mass_window_nonneg_shift
import LeanLab.HelfgottMajor.Decomp511b
import LeanLab.HelfgottMajor.SPLIT_book_opposite_mellin_positive_of_contour

/-!
Split of `tail_window_book_mellin_neg` for task FREE-nv-15 task6756.

The lower half plane is reduced to the upper half plane by conjugation. The
upper half plane estimate is assembled from the Gamma factor and the vertical
contour. AI wrote the Lean code. Binary Goldbach is open.
-/

namespace LeanLab.HelfgottMajor.SplitGaussian123
open Real LeanLab.HelfgottArcs
open scoped ComplexConjugate

/-- LEAF: The conjugation identity reflects the twist and the Mellin argument
together, so the norm is unchanged when both signs are reversed. -/
theorem leaf_conjugation_norm_F6756 (δ : ℝ) (s : ℂ) :
    ‖gaussianMellin δ s‖ = ‖gaussianMellin (-δ) (conj s)‖ := by
  have h := congrArg norm (Decomp511b.twisted_mellin_conjugate δ s)
  rw [Complex.norm_conj] at h
  simpa only [map_neg] using h

/-- LEAF: The sharp upper half plane estimate follows from the Gamma factor
estimate and the vertical contour estimate. -/
theorem leaf_upper_book_estimate_F6756 (δ : ℝ) (s : ℂ) (ht : 40 ≤ s.im)
    (hGamma : ‖Complex.Gamma s‖ * exp (π * s.im / 2) ≤
      (1 + 2 / (9 * s.im)) * (√(2 * π) * s.im ^ (s.re - 1 / 2)))
    (hContour : ‖gaussianMellin δ s‖ ≤
      (‖Complex.Gamma s‖ * exp (π * s.im / 2)) *
        exp (-BookE.E (s.im / (π * δ) ^ 2) * s.im) *
        ((1 + 5.34309 / s.im) / (max (√s.im) (2 * π * |δ|)) ^ s.re)) :
    ‖gaussianMellin δ s‖ ≤
      (1 + 5.6 / s.im) *
        (√(2 * π) * s.im ^ (s.re - 1 / 2) / (max (√s.im) (2 * π * |δ|)) ^ s.re) *
        exp (-BookE.E (s.im / (π * δ) ^ 2) * s.im) := by
  exact LeanLab.HelfgottMajor.book_opposite_mellin_positive_of_contour δ s ht hGamma hContour

/-- LEAF: The Gamma factor on the closed unit strip has the explicit Stirling
bound used by the vertical contour. -/
theorem leaf_gamma_upper_F6756 (s : ℂ) (hσ0 : 0 ≤ s.re) (hσ1 : s.re ≤ 1)
    (ht : 40 ≤ s.im) :
    ‖Complex.Gamma s‖ * exp (π * s.im / 2) ≤
      (1 + 2 / (9 * s.im)) * (√(2 * π) * s.im ^ (s.re - 1 / 2)) := by
  sorry

/-- LEAF: The vertical contour for a negative shift has the exponential factor
and the power denominator used in the upper half plane estimate. -/
theorem leaf_contour_upper_F6756 (δ : ℝ) (s : ℂ) (hδ : δ < 0)
    (hσ0 : 0 ≤ s.re) (hσ1 : s.re ≤ 1) (ht : 40 ≤ s.im) :
    ‖gaussianMellin δ s‖ ≤
      (‖Complex.Gamma s‖ * exp (π * s.im / 2)) *
        exp (-BookE.E (s.im / (π * δ) ^ 2) * s.im) *
        ((1 + 5.34309 / s.im) / (max (√s.im) (2 * π * |δ|)) ^ s.re) := by
  sorry

/-- The sharp Gaussian Mellin estimate at positive shift and negative imaginary
part, assembled from the lower half plane reduction and the upper half plane
estimate. -/
theorem tail_window_book_mellin_neg_F6756 (δ : ℝ) (s : ℂ) (hσ0 : 0 ≤ s.re) (hσ1 : s.re ≤ 1)
    (hδ : 0 < δ) (him : s.im < 0) (ht : max (4 * π * δ) 40 ≤ |s.im|) :
    ‖gaussianMellin δ s‖ ≤
      (1 + 5.6 / |s.im|) *
        (√(2 * π) * |s.im| ^ (s.re - 1 / 2) / (max (√|s.im|) (2 * π * δ)) ^ s.re) *
        exp (-BookE.E (|s.im| / (π * δ) ^ 2) * |s.im|) := by
  have ht40 : 40 ≤ |s.im| := (le_max_right _ _).trans ht
  have htupper : 40 ≤ (conj s).im := by
    rw [Complex.conj_im, abs_of_neg him] at ht40
    linarith
  have hGamma := leaf_gamma_upper_F6756 (conj s) (by simpa using hσ0)
    (by simpa using hσ1) htupper
  have hContour := leaf_contour_upper_F6756 (-δ) (conj s) (by linarith)
    (by simpa using hσ0) (by simpa using hσ1) htupper
  have hupper := leaf_upper_book_estimate_F6756 (-δ) (conj s) htupper hGamma hContour
  rw [leaf_conjugation_norm_F6756 δ s]
  simpa only [Complex.conj_re, Complex.conj_im, abs_neg, abs_of_neg him,
    mul_neg, neg_sq] using hupper

end LeanLab.HelfgottMajor.SplitGaussian123
