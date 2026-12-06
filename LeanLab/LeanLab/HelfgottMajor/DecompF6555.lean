import LeanLab.HelfgottMajor.SPLIT_negative_bottom_gaussian_lower_window_high_large_delta_high

/-!
Decomposition of the large-parameter endpoint estimate for the twisted Gaussian Mellin
transform on the lower high ordinate window.

The argument separates the real and imaginary coordinates of the endpoint error.  Each
coordinate is bounded by one twenty fourth of the main-term norm, with the inverse square
of the smoothing parameter as factor.  The Euclidean norm of the two coordinates then gives
the requested one sixteenth bound because `sqrt 2 < 3 / 2`.

AI wrote this Lean code. Binary Goldbach is open.
-/

namespace LeanLab.HelfgottMajor.Decomp431a
open Real LeanLab.HelfgottArcs Decomp269a Decomp269b Decomp389b

/-- The assembled endpoint estimate.  The two coordinate leaves and the elementary scalar
leaves give the exact norm inequality without any analytic input in this proof. -/
theorem negative_bottom_gaussian_lower_window_high_large_delta_high_main_term_approx_F6555
    (δ : ℝ) (hδ : 1 ≤ |δ|) {u : ℝ} (hlo : -(21 / 16) ≤ u) (hhi : u ≤ -1) :
    ‖gaussianMellin δ ((1 / 2 : ℂ) + (u : ℝ) * Complex.I) -
        Complex.Gamma ((1 / 2 : ℂ) + (u : ℝ) * Complex.I) *
          (-(2 * (π : ℂ) * (δ : ℂ) * Complex.I)) ^ (-((1 / 2 : ℂ) + (u : ℝ) * Complex.I))‖ ≤
      (1 / (16 * δ ^ 2)) * ‖Complex.Gamma ((1 / 2 : ℂ) + (u : ℝ) * Complex.I) *
          (-(2 * (π : ℂ) * (δ : ℂ) * Complex.I)) ^ (-((1 / 2 : ℂ) + (u : ℝ) * Complex.I))‖ := by
  let E : ℂ := gaussianMellin δ ((1 / 2 : ℂ) + (u : ℝ) * Complex.I) -
      Complex.Gamma ((1 / 2 : ℂ) + (u : ℝ) * Complex.I) *
        (-(2 * (π : ℂ) * (δ : ℂ) * Complex.I)) ^ (-((1 / 2 : ℂ) + (u : ℝ) * Complex.I))
  let G : ℂ := Complex.Gamma ((1 / 2 : ℂ) + (u : ℝ) * Complex.I) *
      (-(2 * (π : ℂ) * (δ : ℂ) * Complex.I)) ^ (-((1 / 2 : ℂ) + (u : ℝ) * Complex.I))
  have hr := f6555_real_component_bound δ hδ hlo hhi
  have hi := f6555_imag_component_bound δ hδ hlo hhi
  have hm : max |E.re| |E.im| ≤ (1 / (24 * δ ^ 2)) * ‖G‖ := by
    dsimp [E, G]
    exact max_le hr hi
  have hsq := f6555_delta_sq_pos δ hδ
  have hroot := f6555_sqrt_two_le_three_halves
  have hcoef : Real.sqrt 2 * (1 / (24 * δ ^ 2)) ≤ 1 / (16 * δ ^ 2) := by
    have h24 : 0 < 24 * δ ^ 2 := by positivity
    have h16 : 0 < 16 * δ ^ 2 := by positivity
    apply (div_le_div_iff₀ h24 h16).2
    have hmul := mul_le_mul_of_nonneg_left hroot (by positivity : 0 ≤ 16 * δ ^ 2)
    nlinarith
  calc
    ‖E‖ ≤ Real.sqrt 2 * max |E.re| |E.im| := Complex.norm_le_sqrt_two_mul_max E
    _ ≤ Real.sqrt 2 * ((1 / (24 * δ ^ 2)) * ‖G‖) :=
      mul_le_mul_of_nonneg_left hm (Real.sqrt_nonneg 2)
    _ = (Real.sqrt 2 * (1 / (24 * δ ^ 2))) * ‖G‖ := by ring
    _ ≤ (1 / (16 * δ ^ 2)) * ‖G‖ :=
      mul_le_mul_of_nonneg_right hcoef (norm_nonneg G)

/-- LEAF Real component step.  The absolute value of the real part of the endpoint error is
at most one twenty fourth of the main-term norm, with the inverse square of the smoothing
parameter as factor. -/
theorem f6555_real_component_bound (δ : ℝ) (hδ : 1 ≤ |δ|) {u : ℝ}
    (hlo : -(21 / 16) ≤ u) (hhi : u ≤ -1) :
    |Complex.re (gaussianMellin δ ((1 / 2 : ℂ) + (u : ℝ) * Complex.I) -
      Complex.Gamma ((1 / 2 : ℂ) + (u : ℝ) * Complex.I) *
        (-(2 * (π : ℂ) * (δ : ℂ) * Complex.I)) ^ (-((1 / 2 : ℂ) + (u : ℝ) * Complex.I)))| ≤
      (1 / (24 * δ ^ 2)) *
        ‖Complex.Gamma ((1 / 2 : ℂ) + (u : ℝ) * Complex.I) *
          (-(2 * (π : ℂ) * (δ : ℂ) * Complex.I)) ^ (-((1 / 2 : ℂ) + (u : ℝ) * Complex.I))‖ := by
  sorry

/-- LEAF Imaginary component step.  The absolute value of the imaginary part of the endpoint
error is at most one twenty fourth of the main-term norm, with the inverse square of the
smoothing parameter as factor. -/
theorem f6555_imag_component_bound (δ : ℝ) (hδ : 1 ≤ |δ|) {u : ℝ}
    (hlo : -(21 / 16) ≤ u) (hhi : u ≤ -1) :
    |Complex.im (gaussianMellin δ ((1 / 2 : ℂ) + (u : ℝ) * Complex.I) -
      Complex.Gamma ((1 / 2 : ℂ) + (u : ℝ) * Complex.I) *
        (-(2 * (π : ℂ) * (δ : ℂ) * Complex.I)) ^ (-((1 / 2 : ℂ) + (u : ℝ) * Complex.I)))| ≤
      (1 / (24 * δ ^ 2)) *
        ‖Complex.Gamma ((1 / 2 : ℂ) + (u : ℝ) * Complex.I) *
          (-(2 * (π : ℂ) * (δ : ℂ) * Complex.I)) ^ (-((1 / 2 : ℂ) + (u : ℝ) * Complex.I))‖ := by
  sorry

/-- LEAF Scalar root step.  The square root of two is at most three halves, so two coordinate
bounds with coefficient one twenty fourth give a norm bound with coefficient one sixteenth. -/
theorem f6555_sqrt_two_le_three_halves : Real.sqrt 2 ≤ 3 / 2 := by
  have hs : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hn : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg 2
  nlinarith

/-- LEAF Parameter step.  The square of the smoothing parameter is positive whenever its
absolute value is at least one. -/
theorem f6555_delta_sq_pos (δ : ℝ) (hδ : 1 ≤ |δ|) : 0 < δ ^ 2 := by
  have hs := sq_abs δ
  nlinarith [abs_nonneg δ]

end LeanLab.HelfgottMajor.Decomp431a
