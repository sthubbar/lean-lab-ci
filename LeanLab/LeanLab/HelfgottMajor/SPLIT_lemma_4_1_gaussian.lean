import LeanLab.HelfgottMajor.Gaussian123Base

/-!
Split of the explicit formula with its residue and its contour error for the Gaussian
weight, `lemma_4_1_gaussian` in `Gaussian123Base.lean`.

The single inequality of the target combines two analytic facts of very different kinds:

* an identity, the explicit formula, in which the twisted von Mangoldt sum minus its
  conductor one main term plus the two zero sums plus the main part of the residue is
  minus the remaining vertical integral of the logarithmic derivative against the
  continued Gaussian transform;
* an estimate, the Cauchy Schwarz bound for that vertical integral, with the mean square
  of the logarithmic derivative carrying the factor `log q + 6.01` and the mean square of
  the continued Gaussian transform carrying the two norms `sqrt (sqrt pi / 4)` and
  `sqrt nTwo` of the weight and of its derivative.

The identity is one leaf, the estimate is another, and the two mean square inputs of the
estimate are two further leaves, one for each Cauchy Schwarz factor. The assembly at the
end is only the choice of the error term `c` equal to zero, whose norm is bounded by any
nonnegative right side, and the rewrite of the identity followed by the estimate.

Every admissible parameter point is covered: the scale is at least one, so no integral of
a power at a nonpositive base occurs, the logarithm is that of a conductor at least one,
and the continued Gaussian transform is written out through the recurrence so that the
vertical line of real part minus one half is reached without a divergent Mellin integral.
The branching main term is kept verbatim, so it is present at conductor one and zero
elsewhere, and the residue has its conductor one value and its general value.
-/

namespace LeanLab.HelfgottMajor.SplitGaussian123
open Real MeasureTheory LeanLab.HelfgottArcs

/-- LEAF: the explicit formula step, the whole identity with the vertical integral kept
as it stands. The twisted von Mangoldt sum minus its conductor one main term plus the zero
sums below and above the height plus the main part of the residue equals minus the
integral over the line of real part minus one half of the logarithmic derivative of the
L-function against the continued Gaussian transform and the scale factor. No size
estimate is asserted for the integral, and no hypothesis on the zeros is used. -/
theorem explicit_formula_gaussian_contour (x : ℝ) (hx : 1 ≤ x) (q : ℕ) [NeZero q]
    (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive) (δ T : ℝ)
    (hT : max (4 * π ^ 2 * |δ|) 100 ≤ T) :
    Schi etaHeart χ δ x - (if q = 1 then fhat etaHeart (-δ) * x else 0) +
      lowZeros χ δ x T + highZeros χ δ x T + residueMain χ =
      -((1 / (2 * π) : ℂ) * ∫ t : ℝ,
        logDeriv (DirichletCharacter.LFunction χ) ((-1 / 2 : ℂ) + t * Complex.I) *
          ((gaussianMellin δ ((-1 / 2 : ℂ) + t * Complex.I + 2) -
            (2 * π * Complex.I * δ) * gaussianMellin δ ((-1 / 2 : ℂ) + t * Complex.I + 1)) /
              ((-1 / 2 : ℂ) + t * Complex.I)) *
          (x : ℂ) ^ ((-1 / 2 : ℂ) + t * Complex.I)) := by
  sorry

/-- LEAF: the first Cauchy Schwarz factor, the mean square of the logarithmic derivative
on the line of real part minus one half is at most the square of `log q + 6.01`, up to the
fixed factor `2 * pi` of the contour normalization. This is the arithmetic factor of the
contour error and it says nothing about the Gaussian or the zeros. -/
theorem log_derivative_mean_square (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q)
    (hχ : χ.IsPrimitive) :
    (1 / (2 * π)) * sqrt (∫ t : ℝ,
      ‖logDeriv (DirichletCharacter.LFunction χ) ((-1 / 2 : ℂ) + t * Complex.I)‖ ^ 2) ≤
      log q + 6.01 := by
  sorry

/-- LEAF: the second Cauchy Schwarz factor, the mean square of the continued Gaussian
transform on the line of real part minus one half is at most the square of the sum of its
two norms, the weight norm `sqrt (sqrt pi / 4)` and the derivative norm `sqrt nTwo`
carried with the shift factor `2 * pi * |δ|`. This is the Gaussian factor of the contour
error and it says nothing about the conductor or the zeros. -/
theorem gaussian_contour_mean_square (δ : ℝ) :
    sqrt (∫ t : ℝ,
      ‖(gaussianMellin δ ((-1 / 2 : ℂ) + t * Complex.I + 2) -
        (2 * π * Complex.I * δ) * gaussianMellin δ ((-1 / 2 : ℂ) + t * Complex.I + 1)) /
          ((-1 / 2 : ℂ) + t * Complex.I)‖ ^ 2) ≤
      sqrt (sqrt π / 4) + 2 * π * |δ| * sqrt Sec45.nTwo := by
  sorry

/-- LEAF: the estimate step, the Cauchy Schwarz consequence of the two mean square leaves,
one inequality and nothing else. The norm of the normalized vertical integral is at most
the arithmetic factor `log q + 6.01` times the Gaussian factor, divided by `sqrt x`. The
identity of the first leaf is not used and not asserted here. -/
theorem contour_integral_bound (x : ℝ) (hx : 1 ≤ x) (q : ℕ) [NeZero q]
    (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive) (δ : ℝ) :
    ‖(1 / (2 * π) : ℂ) * ∫ t : ℝ,
      logDeriv (DirichletCharacter.LFunction χ) ((-1 / 2 : ℂ) + t * Complex.I) *
        ((gaussianMellin δ ((-1 / 2 : ℂ) + t * Complex.I + 2) -
          (2 * π * Complex.I * δ) * gaussianMellin δ ((-1 / 2 : ℂ) + t * Complex.I + 1)) /
            ((-1 / 2 : ℂ) + t * Complex.I)) *
        (x : ℂ) ^ ((-1 / 2 : ℂ) + t * Complex.I)‖ ≤
      (log q + 6.01) * (sqrt (sqrt π / 4) + 2 * π * |δ| * sqrt Sec45.nTwo) / sqrt x := by
  sorry

/-- The target of the split, assembled from the identity leaf and the estimate leaf. The
error term is taken to be zero, which is allowed since its norm is bounded by any
nonnegative right side, the c0 of the weight norms being `2 / 3` times a sum of
nonnegative terms. The identity turns the left side into the vertical integral and the
estimate bounds it. -/
theorem lemma_4_1_gaussian_split (x : ℝ) (hx : 1 ≤ x) (q : ℕ) [NeZero q]
    (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive) (δ T : ℝ)
    (hT : max (4 * π ^ 2 * |δ|) 100 ≤ T) :
    ∃ c : ℂ, ‖c‖ ≤ Lemma41Terms.c0 1.03045 1.07791 2.15581 1.03045 |δ| ∧
      ‖Schi etaHeart χ δ x - (if q = 1 then fhat etaHeart (-δ) * x else 0) +
        lowZeros χ δ x T + highZeros χ δ x T + (residueMain χ + c)‖ ≤
        (log q + 6.01) * (sqrt (sqrt π / 4) + 2 * π * |δ| * sqrt Sec45.nTwo) / sqrt x := by
  have hc0 : (0 : ℝ) ≤ Lemma41Terms.c0 1.03045 1.07791 2.15581 1.03045 |δ| := by
    unfold Lemma41Terms.c0
    have h1 : (0 : ℝ) ≤ |δ| := abs_nonneg δ
    have h2 : (0 : ℝ) ≤ π := pi_pos.le
    positivity
  refine ⟨0, by simpa using hc0, ?_⟩
  have hid := explicit_formula_gaussian_contour x hx q χ hχ δ T hT
  have hcont := contour_integral_bound x hx q χ hχ δ
  simp only [add_zero]
  rw [hid]
  simpa using hcont

end LeanLab.HelfgottMajor.SplitGaussian123

#print axioms LeanLab.HelfgottMajor.SplitGaussian123.lemma_4_1_gaussian_split
