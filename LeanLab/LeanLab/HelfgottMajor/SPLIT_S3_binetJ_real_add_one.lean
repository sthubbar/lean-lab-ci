import LeanLab.HelfgottMajor.SPLIT_tail_neg_digamma_stirling_five_half
import Mathlib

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
  have hp : 0 < (y : ℂ).re := hy
  have hJ := Prep1122BinetSplit.binet_formula (y : ℂ) hp
  have hD := Prep1122BinetSplit.digamma_log_laplace (y : ℂ) hp
  let K (t : ℝ) := (1 / (t : ℂ) - 1 / (1 - (Real.exp (-t) : ℂ))) *
    Complex.exp (-(t : ℂ) * y)
  let E (t : ℝ) := Complex.exp (-(y : ℂ) * t)
  have hK : IntegrableOn K (Ioi 0) := binet_laplace_kernel_integrable _ hp
  have hE : IntegrableOn E (Ioi 0) := integrableOn_exp_mul_complex_Ioi (by simp; linarith) 0
  have hv : ∫ t in Ioi (0:ℝ), E t = 1 / (y:ℂ) := by
    unfold E
    rw [integral_exp_mul_complex_Ioi (by simp; linarith) 0]
    simp
  rw [← integral_complex_ofReal]
  have heq : (∫ t in Ioi (0:ℝ), ((Real.exp (-(y*t)) *
      (1/2-1/t+1/(Real.exp t-1)) : ℝ) : ℂ)) =
      ∫ t in Ioi (0:ℝ), -K t - (1/2:ℂ)*E t := by
    apply setIntegral_congr_fun measurableSet_Ioi
    intro t ht
    have ht0 : 0 < t := ht
    have hb : 1 < Real.exp t := Real.one_lt_exp_iff.mpr ht0
    have he : (Real.exp t : ℂ) ≠ 0 := ofReal_ne_zero.mpr (Real.exp_pos _).ne'
    have he1 : (Real.exp t : ℂ) ≠ 1 := by exact_mod_cast hb.ne'
    have hrat : (1 : ℂ) / ((Real.exp t : ℂ)-1) =
        1/(1-(Real.exp t : ℂ)⁻¹)-1 := by
      field_simp
      ring
    dsimp [K,E]
    push_cast
    push_cast at hrat
    rw [Complex.exp_neg (t : ℂ), hrat]
    rw [show -(t:ℂ)*y = -(y:ℂ)*t by ring, show -((y:ℂ)*t) = -(y:ℂ)*t by ring]
    ring
  rw [heq, integral_sub (f := fun t => -K t) (g := fun t => (1/2:ℂ)*E t) hK.neg (hE.const_mul _), integral_neg, integral_const_mul, hv]
  change _ = - (∫ t in Ioi (0:ℝ), K t) - _
  change digamma (y:ℂ) = Complex.log (y:ℂ) + ∫ t in Ioi (0:ℝ), K t at hD
  have hyinv : 1 / (2*(y : ℂ)) = (1/2:ℂ)*(1/y) := by ring
  rw [hyinv] at hJ
  linear_combination hJ - hD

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
  have h0 := two_binetJ_eq_laplace x hx
  have h1 := two_binetJ_eq_laplace (x+1) (by linarith)
  have b0 := Prep1122BinetSplit.binet_formula (x:ℂ) (by simpa using hx)
  have b1 := Prep1122BinetSplit.binet_formula ((x:ℂ)+1) (by simp; linarith)
  have hrec := digamma_apply_add_one (x:ℂ) (by
    intro m h
    have := congrArg Complex.re h
    simp at this
    linarith [Nat.cast_nonneg (α := ℝ) m])
  apply Complex.ofReal_injective
  push_cast
  push_cast at h1
  rw [← h0, ← h1]
  rw [← Complex.ofReal_log hx.le] at b0
  rw [show (x:ℂ)+1 = ((x+1 : ℝ):ℂ) by push_cast; rfl, ← Complex.ofReal_log (by linarith)] at b1
  push_cast at b1
  have hi : 1 / (x:ℂ) = 2 * (1 / (2*(x:ℂ))) := by ring
  rw [← one_div, hi] at hrec
  linear_combination b1 - b0 - hrec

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
