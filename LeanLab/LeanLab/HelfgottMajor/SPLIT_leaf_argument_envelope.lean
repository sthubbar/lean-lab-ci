import LeanLab.HelfgottMajor.DecompF8490

/-!
# Height split of the sharper explicit argument envelope

This file splits the sealed leaf `DecompF8490.leaf_argument_envelope` into four height ranges.
The conclusion is the same explicit envelope on each strictly shorter range: the low range below
the first zero height, the finite-height range, the intermediate finite-height range, and the
unbounded high range. Each leaf is an OPEN estimate on its own range; the assembly
`leaf_argument_envelope_split` combines them by cases on the real height `T`.

AI wrote this Lean code. Binary Goldbach is open.
-/

namespace LeanLab.HelfgottMajor.DecompF8490
open LeanLab.HelfgottMajor.BookZeroS1127
open Complex

/-- LEAF Step one of four in the height split: the low range from `exp 1` up to `14`. On this
range the argument path lies below the first critical strip zero ordinate, and the explicit
envelope reduces to the short-range contour estimate for `zetaS`. -/
theorem leaf_argument_envelope_low {T : ℝ} (hT : Real.exp 1 ≤ T) (hT1 : T ≤ 14)
    (hord : ∀ ρ : ℂ, riemannZeta ρ = 0 → 0 < ρ.re → ρ.re < 1 → ρ.im ≠ T) :
    |zetaS T| ≤
      0.134791 * Real.log T + 0.159606 * Real.log (Real.log T) + 1.505817 := by
  sorry

/-- LEAF Step two of four in the height split: the finite-height range from `14` to `6800000`.
On this range the envelope is reduced to the certified finite-height quadrature and zero-count
estimates for the path of `zetaS`. -/
theorem leaf_argument_envelope_finite {T : ℝ} (hT : 14 ≤ T) (hT1 : T ≤ 6800000)
    (hord : ∀ ρ : ℂ, riemannZeta ρ = 0 → 0 < ρ.re → ρ.re < 1 → ρ.im ≠ T) :
    |zetaS T| ≤
      0.134791 * Real.log T + 0.159606 * Real.log (Real.log T) + 1.505817 := by
  sorry

/-- LEAF Step three of four in the height split: the intermediate range from `6800000` to
`30610046000`. On this range the envelope is reduced to the intermediate-height quadrature and
explicit convexity estimates on the contour for `zetaS`. -/
theorem leaf_argument_envelope_intermediate {T : ℝ} (hT : 6800000 ≤ T)
    (hT1 : T ≤ 30610046000)
    (hord : ∀ ρ : ℂ, riemannZeta ρ = 0 → 0 < ρ.re → ρ.re < 1 → ρ.im ≠ T) :
    |zetaS T| ≤
      0.134791 * Real.log T + 0.159606 * Real.log (Real.log T) + 1.505817 := by
  sorry

/-- LEAF Step four of four in the height split: the unbounded high range from `30610046000`
onward. On this range the envelope is reduced to explicit multi-line convexity and subconvexity
bounds, complex Stirling bounds for the functional-equation factor, and the Jensen circle
integral estimates at intermediate heights. -/
theorem leaf_argument_envelope_high {T : ℝ} (hT : 30610046000 ≤ T)
    (hord : ∀ ρ : ℂ, riemannZeta ρ = 0 → 0 < ρ.re → ρ.re < 1 → ρ.im ≠ T) :
    |zetaS T| ≤
      0.134791 * Real.log T + 0.159606 * Real.log (Real.log T) + 1.505817 := by
  sorry

/-- Assembly of the height split for `DecompF8490.leaf_argument_envelope`. The real height `T`
is split into four exhaustive ranges at `14`, `6800000`, and `30610046000`, and the matching
range leaf gives the envelope on each piece. No sorry, and the sealed target theorem is not used. -/
theorem leaf_argument_envelope_split {T : ℝ} (hT : Real.exp 1 ≤ T)
    (hord : ∀ ρ : ℂ, riemannZeta ρ = 0 → 0 < ρ.re → ρ.re < 1 → ρ.im ≠ T) :
    |zetaS T| ≤
      0.134791 * Real.log T + 0.159606 * Real.log (Real.log T) + 1.505817 := by
  rcases le_or_gt T 14 with h1 | h1
  · exact leaf_argument_envelope_low hT h1 hord
  · rcases le_or_gt T 6800000 with h2 | h2
    · exact leaf_argument_envelope_finite (by linarith) h2 hord
    · rcases le_or_gt T 30610046000 with h3 | h3
      · exact leaf_argument_envelope_intermediate (by linarith) h3 hord
      · exact leaf_argument_envelope_high (by linarith) hord

end LeanLab.HelfgottMajor.DecompF8490
