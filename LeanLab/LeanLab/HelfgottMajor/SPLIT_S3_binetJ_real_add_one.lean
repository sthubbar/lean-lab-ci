import Mathlib
import LeanLab.HelfgottMajor.Prep1122BinetSplit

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

Burst 20261129 S1, units S1-21 and S1-22: both leaves are PROVED here from
`Prep1122BinetSplit.digamma_log_laplace`, DLMF 5.9.13, and `Prep1122BinetSplit.binet_formula`,
DLMF 5.9.15, both sorry free. Since `1/(1 - e^{-s}) = 1 + 1/(e^s - 1)`, the integrand
`e^{-ys}(1/2 - 1/s + 1/(e^s-1))` equals `-(1/s - 1/(1 - e^{-s})) e^{-ys} - e^{-ys}/2`, so
`I(y) = log y - 1/(2y) - ψ(y)`, `binetLaplace_eq`; Binet's second formula turns this into `2 J(y)`,
and the recurrence `ψ(x+1) = ψ(x) + 1/x`, Mathlib `Complex.digamma_apply_add_one`, gives the
difference. The integrability helpers copy the private kernel bounds of `Prep1122BinetSplit`.
AI wrote this Lean code. Binary Goldbach is open.
-/

namespace LeanLab.HelfgottMajor.Decomp457b
namespace SqShortLeftLeaves
namespace BinetS3
namespace BinetAddOneSplit
open Complex MeasureTheory Set Filter Topology
open scoped Real

/-- The kernel `1/t - 1/(1 - e^{-t})` lies in `[-1, 0]` for `t > 0`, from `1 - t ≤ e^{-t}` and
`1 + t ≤ e^t`; a copy of the private `Prep1122BinetSplit.kernel_bound_1122b`. -/
private lemma kernel_bound_binetJ (t : ℝ) (ht : 0 < t) :
    -1 ≤ 1 / t - 1 / (1 - Real.exp (-t)) ∧ 1 / t - 1 / (1 - Real.exp (-t)) ≤ 0 := by
  have h1 : 1 - t ≤ Real.exp (-t) := by linarith [Real.add_one_le_exp (-t)]
  have h2 : Real.exp (-t) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have h3 : (1 + t) * Real.exp (-t) ≤ 1 := by
    have := Real.add_one_le_exp t
    have hm : Real.exp t * Real.exp (-t) = 1 := by rw [← Real.exp_add]; simp
    nlinarith [Real.exp_pos (-t)]
  have hd : 0 < 1 - Real.exp (-t) := by linarith
  constructor
  · rw [div_sub_div _ _ ht.ne' hd.ne', le_div_iff₀ (mul_pos ht hd)]
    nlinarith
  · rw [sub_nonpos, div_le_div_iff₀ ht hd]
    linarith

/-- The complex kernel has norm at most `1` for `t > 0`; a copy of the private
`Prep1122BinetSplit.kernel_norm_1122b`. -/
private lemma kernel_norm_binetJ (t : ℝ) (ht : 0 < t) :
    ‖1 / (t : ℂ) - 1 / (1 - (Real.exp (-t) : ℂ))‖ ≤ 1 := by
  have hc : (1 / (t : ℂ) - 1 / (1 - (Real.exp (-t) : ℂ))) =
      ((1 / t - 1 / (1 - Real.exp (-t)) : ℝ) : ℂ) := by push_cast; ring
  rw [hc, Complex.norm_real, Real.norm_eq_abs, abs_le]
  obtain ⟨a, b⟩ := kernel_bound_binetJ t ht
  exact ⟨a, by linarith⟩

/-- The Laplace transform of the kernel is absolutely convergent for `re w > 0`; the
integrability half of the private `Prep1122BinetSplit.kernel_laplace_1122b`. -/
private lemma kernel_integrable_binetJ (w : ℂ) (hw : 0 < w.re) :
    IntegrableOn (fun t : ℝ =>
        (1 / (t : ℂ) - 1 / (1 - (Real.exp (-t) : ℂ))) * Complex.exp (-(t : ℂ) * w)) (Ioi 0) := by
  have hg : IntegrableOn (fun t : ℝ => Real.exp (-w.re * t)) (Ioi 0) :=
    integrableOn_exp_mul_Ioi (by linarith) 0
  have hb : ∀ᵐ t : ℝ ∂(volume.restrict (Ioi (0 : ℝ))),
      ‖(1 / (t : ℂ) - 1 / (1 - (Real.exp (-t) : ℂ))) * Complex.exp (-(t : ℂ) * w)‖ ≤
        Real.exp (-w.re * t) := by
    rw [ae_restrict_iff' measurableSet_Ioi]
    refine Filter.Eventually.of_forall (fun t ht => ?_)
    rw [norm_mul, Complex.norm_exp]
    have hre : (-(t : ℂ) * w).re = -w.re * t := by simp; ring
    rw [hre]
    calc ‖1 / (t : ℂ) - 1 / (1 - (Real.exp (-t) : ℂ))‖ * Real.exp (-w.re * t)
        ≤ 1 * Real.exp (-w.re * t) :=
          mul_le_mul_of_nonneg_right (kernel_norm_binetJ t ht) (Real.exp_pos _).le
      _ = Real.exp (-w.re * t) := one_mul _
  have hm : AEStronglyMeasurable (fun t : ℝ =>
      (1 / (t : ℂ) - 1 / (1 - (Real.exp (-t) : ℂ))) * Complex.exp (-(t : ℂ) * w))
        (volume.restrict (Ioi (0 : ℝ))) := by
    refine Measurable.aestronglyMeasurable ?_
    fun_prop
  exact Integrable.mono' hg hm hb

/-- The pointwise kernel identity, Whittaker and Watson 12.32: since
`1/(1 - e^{-s}) = 1 + 1/(e^s - 1)`, for `s > 0`,
`e^{-ys}(1/2 - 1/s + 1/(e^s-1)) = -(1/s - 1/(1 - e^{-s})) e^{-sy} - e^{-sy}/2`. -/
private lemma binetKernel_pt (y s : ℝ) (hs : 0 < s) :
    ((Real.exp (-(y * s)) * (1 / 2 - 1 / s + 1 / (Real.exp s - 1)) : ℝ) : ℂ) =
      -((1 / (s : ℂ) - 1 / (1 - (Real.exp (-s) : ℂ))) * Complex.exp (-(s : ℂ) * (y : ℂ))) -
        1 / 2 * Complex.exp (-(s : ℂ) * (y : ℂ)) := by
  have he : 1 < Real.exp s := Real.one_lt_exp_iff.mpr hs
  have hd1 : Real.exp s - 1 ≠ 0 := (by linarith : 0 < Real.exp s - 1).ne'
  have hne : Real.exp s ≠ 0 := (Real.exp_pos s).ne'
  have hsne : s ≠ 0 := hs.ne'
  have hd2 : 1 - Real.exp (-s) = (Real.exp s - 1) / Real.exp s := by
    rw [Real.exp_neg]; field_simp
  have key : 1 / 2 - 1 / s + 1 / (Real.exp s - 1) =
      -(1 / s - 1 / (1 - Real.exp (-s))) - 1 / 2 := by
    rw [hd2, one_div_div]
    field_simp
    ring
  have hE : Complex.exp (-(s : ℂ) * (y : ℂ)) = ((Real.exp (-(y * s)) : ℝ) : ℂ) := by
    rw [Complex.ofReal_exp]; congr 1; push_cast; ring
  rw [hE, key]
  push_cast
  ring

/-- The Laplace integral of the Binet kernel through the digamma function, DLMF 5.9.13 with
`1/(1 - e^{-s}) = 1 + 1/(e^s - 1)`: for real `y > 0`,
`∫₀^∞ e^{-ys} (1/2 - 1/s + 1/(e^s-1)) ds = log y - 1/(2y) - ψ(y)`. PROVED from
`Prep1122BinetSplit.digamma_log_laplace`. -/
theorem binetLaplace_eq (y : ℝ) (hy : 0 < y) :
    ((∫ s in Ioi (0 : ℝ), Real.exp (-(y * s)) * (1 / 2 - 1 / s + 1 / (Real.exp s - 1)) : ℝ) : ℂ) =
      Complex.log (y : ℂ) - 1 / (2 * (y : ℂ)) - Complex.digamma (y : ℂ) := by
  have hyc : 0 < (y : ℂ).re := by simpa using hy
  have h' : (-(y : ℂ)).re < 0 := by simp; linarith
  have hfun : (fun s : ℝ => Complex.exp (-(s : ℂ) * (y : ℂ))) =
      fun s : ℝ => Complex.exp (-(y : ℂ) * s) := by
    funext s; ring_nf
  have hE : Integrable (fun s : ℝ => 1 / 2 * Complex.exp (-(s : ℂ) * (y : ℂ)))
      (volume.restrict (Ioi (0 : ℝ))) := by
    have hI : IntegrableOn (fun s : ℝ => Complex.exp (-(s : ℂ) * (y : ℂ))) (Ioi 0) := by
      rw [hfun]; exact integrableOn_exp_mul_complex_Ioi h' 0
    exact hI.const_mul _
  have hEv : ∫ s in Ioi (0 : ℝ), Complex.exp (-(s : ℂ) * (y : ℂ)) = 1 / (y : ℂ) := by
    rw [hfun, integral_exp_mul_complex_Ioi h' 0]
    simp
  have hK : Integrable (fun s : ℝ =>
      -((1 / (s : ℂ) - 1 / (1 - (Real.exp (-s) : ℂ))) * Complex.exp (-(s : ℂ) * (y : ℂ))))
      (volume.restrict (Ioi (0 : ℝ))) := (kernel_integrable_binetJ (y : ℂ) hyc).neg
  have hcast : ((∫ s in Ioi (0 : ℝ),
      Real.exp (-(y * s)) * (1 / 2 - 1 / s + 1 / (Real.exp s - 1)) : ℝ) : ℂ) =
      ∫ s in Ioi (0 : ℝ),
        ((Real.exp (-(y * s)) * (1 / 2 - 1 / s + 1 / (Real.exp s - 1)) : ℝ) : ℂ) :=
    integral_complex_ofReal.symm
  have hcongr : ∫ s in Ioi (0 : ℝ),
      ((Real.exp (-(y * s)) * (1 / 2 - 1 / s + 1 / (Real.exp s - 1)) : ℝ) : ℂ) =
      ∫ s in Ioi (0 : ℝ),
        (-((1 / (s : ℂ) - 1 / (1 - (Real.exp (-s) : ℂ))) * Complex.exp (-(s : ℂ) * (y : ℂ))) -
          1 / 2 * Complex.exp (-(s : ℂ) * (y : ℂ))) :=
    setIntegral_congr_fun measurableSet_Ioi (fun s hs => binetKernel_pt y s hs)
  rw [hcast, hcongr, integral_sub hK hE, integral_neg, integral_const_mul, hEv,
    LeanLab.HelfgottMajor.Prep1122BinetSplit.digamma_log_laplace (y : ℂ) hyc]
  ring

/-- LEAF: Binet's first formula in Laplace form, Whittaker and Watson 12.31 and 12.32:
from `t/(t²+y²) = ∫₀^∞ sin(ts) e^{-ys} ds`, Fubini, and
`∫₀^∞ sin(ts)/(e^{2πt}-1) dt = coth(s/2)/4 - 1/(2s)`, for real `y > 0`,
`2 J(y) = ∫₀^∞ e^{-ys} (1/2 - 1/s + 1/(e^s-1)) ds`.
Class HARD. PROVED here, burst 20261129 S1 unit S1-22, from `binetLaplace_eq` and
`Prep1122BinetSplit.binet_formula`. -/
theorem two_binetJ_eq_laplace (y : ℝ) (hy : 0 < y) :
    2 * (∫ t in Ioi (0 : ℝ), (t : ℂ) / (((t : ℂ) ^ 2 + (y : ℂ) ^ 2) * ((Real.exp (2 * π * t) : ℂ) - 1))) =
      ((∫ s in Ioi (0 : ℝ), Real.exp (-(y * s)) * (1 / 2 - 1 / s + 1 / (Real.exp s - 1)) : ℝ) : ℂ) := by
  have hyc : 0 < (y : ℂ).re := by simpa using hy
  rw [binetLaplace_eq y hy, LeanLab.HelfgottMajor.Prep1122BinetSplit.binet_formula (y : ℂ) hyc]
  ring

/-- LEAF: the elementary difference of the Laplace integrals, Whittaker and Watson 12.32:
using `(e^{-s}-1)/(e^s-1) = -e^{-s}` and the Frullani integral
`∫₀^∞ (e^{-xs} - e^{-(x+1)s})/s ds = log((x+1)/x)`, for real `x > 0`,
`I(x+1) - I(x) = log(x+1) - log x - 1/(2(x+1)) - 1/(2x)` with
`I(y) = ∫₀^∞ e^{-ys} (1/2 - 1/s + 1/(e^s-1)) ds`.
Class MEDIUM. PROVED here, burst 20261129 S1 unit S1-21, from `binetLaplace_eq` and the
digamma recurrence `Complex.digamma_apply_add_one`. -/
theorem binetLaplace_sub (x : ℝ) (hx : 0 < x) :
    (∫ s in Ioi (0 : ℝ), Real.exp (-((x + 1) * s)) * (1 / 2 - 1 / s + 1 / (Real.exp s - 1))) -
      (∫ s in Ioi (0 : ℝ), Real.exp (-(x * s)) * (1 / 2 - 1 / s + 1 / (Real.exp s - 1))) =
      Real.log (x + 1) - Real.log x - 1 / (2 * (x + 1)) - 1 / (2 * x) := by
  apply Complex.ofReal_injective
  have h1 := binetLaplace_eq (x + 1) (by linarith)
  have h0 := binetLaplace_eq x hx
  have hc : ((x + 1 : ℝ) : ℂ) = (x : ℂ) + 1 := by push_cast; ring
  rw [hc] at h1
  have hs : ∀ m : ℕ, (x : ℂ) ≠ -(m : ℂ) := by
    intro m h
    have hre := congrArg Complex.re h
    simp at hre
    have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    linarith
  rw [Complex.ofReal_sub, h1, h0, Complex.digamma_apply_add_one (x : ℂ) hs]
  have hl1 : Complex.log ((x : ℂ) + 1) = ((Real.log (x + 1) : ℝ) : ℂ) := by
    rw [← hc, Complex.ofReal_log (by linarith)]
  have hl0 : Complex.log (x : ℂ) = ((Real.log x : ℝ) : ℂ) := by
    rw [Complex.ofReal_log hx.le]
  have hx0 : (x : ℂ) ≠ 0 := by exact_mod_cast hx.ne'
  have hx1 : (x : ℂ) + 1 ≠ 0 := by
    rw [← hc]; exact_mod_cast (by linarith : (0 : ℝ) < x + 1).ne'
  rw [hl1, hl0]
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
#print axioms LeanLab.HelfgottMajor.Decomp457b.SqShortLeftLeaves.BinetS3.BinetAddOneSplit.two_binetJ_eq_laplace
#print axioms LeanLab.HelfgottMajor.Decomp457b.SqShortLeftLeaves.BinetS3.BinetAddOneSplit.binetLaplace_sub
#print axioms LeanLab.HelfgottMajor.Decomp457b.SqShortLeftLeaves.BinetS3.BinetAddOneSplit.binetLaplace_eq
