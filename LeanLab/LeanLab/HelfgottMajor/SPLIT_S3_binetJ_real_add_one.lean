import LeanLab.HelfgottMajor.SPLIT_tail_neg_digamma_stirling_five_half
import Mathlib
import LeanLab.HelfgottMajor.BinetRealLaplace726

/-!
Split of `BinetSecondSplit.binetJ_real_add_one` in
`LeanLab.HelfgottMajor.SPLIT_S3_digamma_binet_second`, burst 20261127 S3, unit S3-08p5.

The Binet integral `J(y) = ∫₀^∞ t dt / ((t² + y²)(e^{2πt} - 1))`, `BinetSecondSplit.binetJ`, is
written out as the integral here, so this file neither imports its parent nor adds a definition.

Route, Whittaker and Watson 12.31 and 12.32:
* `t/(t²+y²) = ∫₀^∞ sin(ts) e^{-ys} ds`, swap the integrals, and use
  `∫₀^∞ sin(ts)/(e^{2πt}-1) dt = coth(s/2)/4 - 1/(2s) = (1/2)(1/2 - 1/s + 1/(e^s-1))`;
  this gives `2 J(y) = ∫₀^∞ e^{-ys} (1/2 - 1/s + 1/(e^s-1)) ds`, LEAF `two_binetJ_eq_laplace`;
* the difference in `y` of that Laplace integral is elementary: since
  `(e^{-s}-1)/(e^s-1) = -e^{-s}`, it is a Frullani integral for `log((x+1)/x)` plus
  `1/(2(x+1)) - 1/(2x) - 1/(x+1)`, LEAF `binetLaplace_sub`;
* the assembly `binetJ_real_add_one` casts to `ℂ`, PROVED from the two leaves.
Source audit CODEX task726, 2026-11-28. Both integral leaves now follow from the
proved complex Binet formulas and Mathlib digamma recurrence. The helper uses the
same Laplace kernel as DLMF 5.9.13. No new leaf or admission is introduced.
Every sealed statement is unchanged.
AI wrote this Lean code. Binary Goldbach is open.
-/

namespace LeanLab.HelfgottMajor.Decomp457b
namespace SqShortLeftLeaves
namespace BinetS3
namespace BinetAddOneSplit
open Complex MeasureTheory Set Filter Topology
open scoped Real

/-- LEAF: Binet's first formula in Laplace form, Whittaker and Watson 12.31 and 12.32:
from `t/(t²+y²) = ∫₀^∞ sin(ts) e^{-ys} ds`, Fubini, and
`∫₀^∞ sin(ts)/(e^{2πt}-1) dt = coth(s/2)/4 - 1/(2s)`, for real `y > 0`,
`2 J(y) = ∫₀^∞ e^{-ys} (1/2 - 1/s + 1/(e^s-1)) ds`.
Class HARD. -/
theorem two_binetJ_eq_laplace (y : ℝ) (hy : 0 < y) :
    2 * (∫ t in Ioi (0 : ℝ), (t : ℂ) / (((t : ℂ) ^ 2 + (y : ℂ) ^ 2) * ((Real.exp (2 * π * t) : ℂ) - 1))) =
      ((∫ s in Ioi (0 : ℝ), Real.exp (-(y * s)) * (1 / 2 - 1 / s + 1 / (Real.exp s - 1)) : ℝ) : ℂ) := by
  rw [LeanLab.HelfgottMajor.BinetRealLaplace726.real_binet_laplace_formula y hy]
  have h := Prep1122BinetSplit.binet_formula (y : ℂ) (by simpa)
  linear_combination h

/-- LEAF: the elementary difference of the Laplace integrals, Whittaker and Watson 12.32:
using `(e^{-s}-1)/(e^s-1) = -e^{-s}` and the Frullani integral
`∫₀^∞ (e^{-xs} - e^{-(x+1)s})/s ds = log((x+1)/x)`, for real `x > 0`,
`I(x+1) - I(x) = log(x+1) - log x - 1/(2(x+1)) - 1/(2x)` with
`I(y) = ∫₀^∞ e^{-ys} (1/2 - 1/s + 1/(e^s-1)) ds`.
Class MEDIUM. -/
theorem binetLaplace_sub (x : ℝ) (hx : 0 < x) :
    (∫ s in Ioi (0 : ℝ), Real.exp (-((x + 1) * s)) * (1 / 2 - 1 / s + 1 / (Real.exp s - 1))) -
      (∫ s in Ioi (0 : ℝ), Real.exp (-(x * s)) * (1 / 2 - 1 / s + 1 / (Real.exp s - 1))) =
      Real.log (x + 1) - Real.log x - 1 / (2 * (x + 1)) - 1 / (2 * x) := by
  have hI1 := LeanLab.HelfgottMajor.BinetRealLaplace726.real_binet_laplace_formula (x+1) (by linarith)
  have hI0 := LeanLab.HelfgottMajor.BinetRealLaplace726.real_binet_laplace_formula x hx
  have hrec : Complex.digamma ((x+1 : ℝ) : ℂ) =
      Complex.digamma (x : ℂ) + 1/(x : ℂ) := by
    have hne : ∀ m : ℕ, (x : ℂ) ≠ -(m : ℂ) := by
      intro m hm
      have h := congrArg Complex.re hm
      simp only [Complex.ofReal_re, Complex.neg_re, Complex.natCast_re] at h
      have : (0 : ℝ) ≤ m := by positivity
      linarith
    simpa only [Complex.ofReal_add, Complex.ofReal_one, one_div] using
      Complex.digamma_apply_add_one (x : ℂ) hne
  apply Complex.ofReal_injective
  rw [Complex.ofReal_sub, hI1, hI0, hrec]
  push_cast
  rw [Complex.ofReal_log (by linarith : (0 : ℝ) ≤ x+1), Complex.ofReal_log hx.le]
  push_cast
  field_simp
  ring

/-- PROVED from the two leaves: the difference equation of the Binet integral, the exact
statement of `BinetSecondSplit.binetJ_real_add_one`. -/
theorem binetJ_real_add_one (x : ℝ) (hx : 0 < x) :
    2 * ((∫ t in Ioi (0 : ℝ), (t : ℂ) / (((t : ℂ) ^ 2 + ((x : ℂ) + 1) ^ 2) * ((Real.exp (2 * π * t) : ℂ) - 1))) -
      (∫ t in Ioi (0 : ℝ), (t : ℂ) / (((t : ℂ) ^ 2 + (x : ℂ) ^ 2) * ((Real.exp (2 * π * t) : ℂ) - 1)))) =
      Complex.log ((x : ℂ) + 1) - Complex.log (x : ℂ) - 1 / (2 * ((x : ℂ) + 1)) -
        1 / (2 * (x : ℂ)) := by
  have h1 := two_binetJ_eq_laplace (x + 1) (by linarith)
  have h0 := two_binetJ_eq_laplace x hx
  have hd := binetLaplace_sub x hx
  have hc : ((x + 1 : ℝ) : ℂ) = (x : ℂ) + 1 := by push_cast; ring
  rw [hc] at h1
  rw [mul_sub, h1, h0, ← Complex.ofReal_sub, hd]
  have hl1 : Complex.log ((x : ℂ) + 1) = ((Real.log (x + 1) : ℝ) : ℂ) := by
    rw [← hc, Complex.ofReal_log (by linarith)]
  have hl0 : Complex.log (x : ℂ) = ((Real.log x : ℝ) : ℂ) := by
    rw [Complex.ofReal_log hx.le]
  rw [hl1, hl0]
  push_cast
  ring

end BinetAddOneSplit
end BinetS3
end SqShortLeftLeaves
end LeanLab.HelfgottMajor.Decomp457b

#print axioms LeanLab.HelfgottMajor.Decomp457b.SqShortLeftLeaves.BinetS3.BinetAddOneSplit.binetJ_real_add_one
