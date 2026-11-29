import Mathlib
import LeanLab.HelfgottMajor.Prep1122BinetSplit
import LeanLab.HelfgottMajor.SPLIT_S3_digamma_binet_three_halves_le

/-!
Split of `SqShortLeaves.logDeriv_zeta_left_short_le` in
`LeanLab.HelfgottMajor.SPLIT_principal_log_weight_sq_short`, burst 20261124 S4.

The target is `‖ζ'/ζ(-1/2 + it)‖ ≤ 1.78` for `|t| ≤ 2`. Helfgott, arXiv 1305.2897, page 33
and 34, estimates `L'/L` on `ℜ s = -1/2` from the functional equation 4.8 with 4.9, the
Binet type bound 4.10 for `ψ` on `ℜ z = 3/2`, and the Dirichlet series 4.11 at `1 - s`.
Here, with `z = 3/2 - it = 1 - s`:

* the functional equation in logarithmic derivative form, 4.8 with 4.9 for `q = 1`, is
  Mathlib's `logDeriv_riemannZeta_one_sub`, and `-ζ'/ζ(z)` is the von Mangoldt Dirichlet series
  by Mathlib's `LSeries_vonMangoldt_eq_deriv_riemannZeta_div`; both are proved inputs, so
  `ζ'/ζ(s) = L(Λ, z) + log 2π - ψ(z) + (π/2) tan(π z / 2)` is proved below;
* LEAF `digamma_binet_three_halves_le` is display 4.10 in its intermediate form,
  `ψ(z) = log z - 1/(2z) + O*(1/27)` for `ℜ z = 3/2`;
* LEAF `logDeriv_zeta_left_short_main_le` is the rigorous numerical evaluation of the remaining
  elementary expression plus the Dirichlet series, with signs kept, since the triangle
  inequality of 4.12 loses too much. Its numerical maximum over `|t| ≤ 2` is about `1.70018`
  at `t = 0`, against the allowed `1.78 - 1/27 ≈ 1.74296`.

The assembly `logDeriv_zeta_left_short_le_of_leaves` has no sorry of its own.
AI wrote this Lean code. Binary Goldbach is open.
-/

namespace LeanLab.HelfgottMajor.Decomp457b
namespace SqShortLeftLeaves
open Complex
open scoped Real

section
open MeasureTheory Set
open scoped Topology

private lemma exp_neg_mul_one_sub (a : ℝ) :
    Real.exp a * (1 - Real.exp (-a)) = Real.exp a - 1 := by
  rw [mul_sub, mul_one, ← Real.exp_add, add_neg_cancel, Real.exp_zero]

private lemma hasSum_exp_shift (a : ℝ) (ha : 0 < a) :
    HasSum (fun n : ℕ => Real.exp (-a) ^ (n + 1)) (Real.exp (-a) * (1 - Real.exp (-a))⁻¹) := by
  have hr0 : (0 : ℝ) ≤ Real.exp (-a) := (Real.exp_pos _).le
  have hr1 : Real.exp (-a) < 1 := by
    rw [← Real.exp_zero]
    exact Real.exp_lt_exp.mpr (by linarith)
  simpa [pow_succ'] using (hasSum_geometric_of_lt_one hr0 hr1).mul_left (Real.exp (-a))

private lemma geom_val (a : ℝ) (ha : 0 < a) :
    Real.exp (-a) * (1 - Real.exp (-a))⁻¹ = 1 / (Real.exp a - 1) := by
  have h1 : (1 : ℝ) - Real.exp (-a) ≠ 0 := by
    have h : Real.exp (-a) < 1 := by
      rw [← Real.exp_zero]
      exact Real.exp_lt_exp.mpr (by linarith)
    linarith
  have hE : Real.exp a - 1 ≠ 0 := by
    have h : 1 < Real.exp a := Real.one_lt_exp_iff.mpr ha
    linarith
  have hEE : Real.exp a * Real.exp (-a) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  rw [eq_div_iff hE, ← exp_neg_mul_one_sub a]
  have hc : Real.exp (-a) * (1 - Real.exp (-a))⁻¹ * (Real.exp a * (1 - Real.exp (-a)))
      = Real.exp (-a) * Real.exp a := by
    field_simp
  rw [hc, mul_comm (Real.exp (-a)) (Real.exp a), hEE]

private lemma planck_pointwise (t : ℝ) (ht : 0 < t) :
    t / (Real.exp (2 * Real.pi * t) - 1)
      = ∑' n : ℕ, t * Real.exp (-((2 * Real.pi * ((n : ℝ) + 1)) * t)) := by
  set a : ℝ := 2 * Real.pi * t with ha
  have ha0 : 0 < a := by rw [ha]; positivity
  have hterm : ∀ n : ℕ, Real.exp (-a) ^ (n + 1) = Real.exp (-(a * ((n : ℝ) + 1))) := by
    intro n
    rw [← Real.exp_nat_mul]
    congr 1
    push_cast
    ring
  have hshift : ∀ n : ℕ, Real.exp (-(a * ((n : ℝ) + 1))) =
      Real.exp (-((2 * Real.pi * ((n : ℝ) + 1)) * t)) := by
    intro n
    congr 1
    rw [ha]
    ring
  have hmul : HasSum (fun n : ℕ => t * Real.exp (-((2 * Real.pi * ((n : ℝ) + 1)) * t)))
      (t / (Real.exp (2 * Real.pi * t) - 1)) := by
    have h := (hasSum_exp_shift a ha0).mul_left t
    have h' : HasSum (fun n : ℕ => t * Real.exp (-a) ^ (n + 1))
        (t * (Real.exp (-a) * (1 - Real.exp (-a))⁻¹)) := h
    rw [geom_val a ha0, mul_one_div] at h'
    have hfun : (fun n : ℕ => t * Real.exp (-a) ^ (n + 1)) =
        (fun n : ℕ => t * Real.exp (-((2 * Real.pi * ((n : ℝ) + 1)) * t))) := by
      funext n
      rw [hterm n, hshift n]
    rw [hfun] at h'
    rw [ha] at h'
    exact h'
  exact hmul.tsum_eq.symm

private lemma integral_single (n : ℕ) :
    ∫ t in Ioi (0 : ℝ), t * Real.exp (-((2 * Real.pi * ((n : ℝ) + 1)) * t))
      = (1 : ℝ) / (2 * Real.pi * ((n : ℝ) + 1)) ^ 2 := by
  have hc : 0 < 2 * Real.pi * ((n : ℝ) + 1) := by positivity
  have h := Real.integral_rpow_mul_exp_neg_mul_Ioi (a := 2)
    (r := 2 * Real.pi * ((n : ℝ) + 1)) (by norm_num) hc
  have hG : Real.Gamma 2 = 1 := by simpa using Real.Gamma_nat_eq_factorial 1
  have hpow : ∀ t : ℝ, t ^ ((2 : ℝ) - 1) = t := fun t => by
    rw [show (2 : ℝ) - 1 = 1 by norm_num, Real.rpow_one]
  simp only [hpow] at h
  rw [hG, mul_one] at h
  rw [h, Real.rpow_two, div_pow, one_pow]

private lemma integrable_single (n : ℕ) :
    Integrable (fun t : ℝ => t * Real.exp (-((2 * Real.pi * ((n : ℝ) + 1)) * t)))
      (volume.restrict (Ioi (0 : ℝ))) := by
  have hc : 0 < 2 * Real.pi * ((n : ℝ) + 1) := by positivity
  have := integrableOn_rpow_mul_exp_neg_mul_rpow (p := 1) (s := 1)
    (b := 2 * Real.pi * ((n : ℝ) + 1)) (by norm_num) one_pos hc
  simpa [IntegrableOn, Real.rpow_one] using this

private lemma integral_single_norm (n : ℕ) :
    ∫ t in Ioi (0 : ℝ), ‖t * Real.exp (-((2 * Real.pi * ((n : ℝ) + 1)) * t))‖
      = (1 : ℝ) / (2 * Real.pi * ((n : ℝ) + 1)) ^ 2 := by
  rw [← integral_single n]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro t ht
  simp only [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg ht.le (Real.exp_pos _).le)]

private lemma sum_inv_sq_shift :
    HasSum (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 1) ^ 2) (Real.pi ^ 2 / 6) := by
  have hz : HasSum (fun n : ℕ => (1 : ℝ) / (n : ℝ) ^ 2) (Real.pi ^ 2 / 6) := hasSum_zeta_two
  have h := (hasSum_nat_add_iff (f := fun n : ℕ => (1 : ℝ) / (n : ℝ) ^ 2) 1).mpr (by
    simpa using hz)
  simpa [Nat.cast_add, Nat.cast_one] using h

private lemma sum_planck_hasSum :
    HasSum (fun n : ℕ => (1 : ℝ) / (2 * Real.pi * ((n : ℝ) + 1)) ^ 2) (1 / 24) := by
  have hbase : ∀ n : ℕ, (1 : ℝ) / (2 * Real.pi * ((n : ℝ) + 1)) ^ 2
      = (1 / (2 * Real.pi) ^ 2) * (1 / ((n : ℝ) + 1) ^ 2) := by
    intro n
    have hpi : (0:ℝ) < Real.pi := Real.pi_pos
    field_simp
  have hsum : HasSum (fun n : ℕ => (1 : ℝ) / (2 * Real.pi * ((n : ℝ) + 1)) ^ 2)
      ((1 / (2 * Real.pi) ^ 2) * (Real.pi ^ 2 / 6)) := by
    have := sum_inv_sq_shift.mul_left (1 / (2 * Real.pi) ^ 2)
    have hfun : (fun n : ℕ => (1 / (2 * Real.pi) ^ 2) * ((1 : ℝ) / ((n : ℝ) + 1) ^ 2)) =
        (fun n : ℕ => (1 : ℝ) / (2 * Real.pi * ((n : ℝ) + 1)) ^ 2) := by
      funext n
      exact (hbase n).symm
    rw [hfun] at this
    exact this
  have hval : (1 / (2 * Real.pi) ^ 2) * (Real.pi ^ 2 / 6) = 1 / 24 := by
    have hpi : (0:ℝ) < Real.pi := Real.pi_pos
    field_simp
    ring
  rw [← hval]
  exact hsum

private theorem integral_planck :
    ∫ t in Ioi (0 : ℝ), t / (Real.exp (2 * Real.pi * t) - 1) = 1 / 24 := by
  have hcongr : ∫ t in Ioi (0:ℝ), t / (Real.exp (2 * Real.pi * t) - 1)
      = ∫ t in Ioi (0:ℝ),
          ∑' n : ℕ, t * Real.exp (-((2 * Real.pi * ((n : ℝ) + 1)) * t)) := by
    apply setIntegral_congr_fun measurableSet_Ioi
    intro t ht
    exact planck_pointwise t ht
  rw [hcongr]
  have hsumm : Summable (fun n : ℕ =>
      ∫ t in Ioi (0:ℝ), ‖t * Real.exp (-((2 * Real.pi * ((n : ℝ) + 1)) * t))‖) := by
    have hfun : (fun n : ℕ => ∫ t in Ioi (0:ℝ),
        ‖t * Real.exp (-((2 * Real.pi * ((n : ℝ) + 1)) * t))‖)
        = (fun n : ℕ => (1 : ℝ) / (2 * Real.pi * ((n : ℝ) + 1)) ^ 2) := by
      funext n
      exact integral_single_norm n
    rw [hfun]
    exact sum_planck_hasSum.summable
  have hHS := hasSum_integral_of_summable_integral_norm (μ := volume.restrict (Ioi (0:ℝ)))
    (F := fun (n : ℕ) (t : ℝ) => t * Real.exp (-((2 * Real.pi * ((n : ℝ) + 1)) * t)))
    (fun n => integrable_single n) hsumm
  rw [← hHS.tsum_eq]
  have hfun2 : (fun n : ℕ => ∫ t in Ioi (0:ℝ),
      t * Real.exp (-((2 * Real.pi * ((n : ℝ) + 1)) * t)))
      = (fun n : ℕ => (1 : ℝ) / (2 * Real.pi * ((n : ℝ) + 1)) ^ 2) := by
    funext n
    exact integral_single n
  rw [hfun2, sum_planck_hasSum.tsum_eq]


/-! ### `|t² + z²| ≥ 9/4` for `re z = 3/2` -/

private lemma norm_I_mul_add_ge (z : ℂ) (hz : z.re = 3 / 2) (t : ℝ) :
    (3 / 2 : ℝ) ≤ ‖(t : ℂ) + Complex.I * z‖ := by
  have h := Complex.abs_im_le_norm ((t : ℂ) + Complex.I * z)
  have him : ((t : ℂ) + Complex.I * z).im = z.re := by
    simp
  rw [him, hz] at h
  simp only [abs_of_pos (by norm_num : (0:ℝ) < 3 / 2)] at h
  exact h

private lemma norm_I_mul_sub_ge (z : ℂ) (hz : z.re = 3 / 2) (t : ℝ) :
    (3 / 2 : ℝ) ≤ ‖(t : ℂ) - Complex.I * z‖ := by
  have h := Complex.abs_im_le_norm ((t : ℂ) - Complex.I * z)
  have him : ((t : ℂ) - Complex.I * z).im = -z.re := by
    simp
  rw [him, hz] at h
  simp at h
  linarith

private lemma norm_sq_add_sq_ge (z : ℂ) (hz : z.re = 3 / 2) (t : ℝ) :
    (9 / 4 : ℝ) ≤ ‖(t : ℂ) ^ 2 + z ^ 2‖ := by
  have hfac : ((t : ℂ) + Complex.I * z) * ((t : ℂ) - Complex.I * z) =
      (t : ℂ) ^ 2 + z ^ 2 := by
    have hIsq : (Complex.I : ℂ) ^ 2 = -1 := by
      rw [pow_two]
      exact Complex.I_mul_I
    have hmul : (Complex.I * z) ^ 2 = -(z ^ 2) := by
      rw [mul_pow, hIsq]
      ring
    calc ((t : ℂ) + Complex.I * z) * ((t : ℂ) - Complex.I * z)
        = (t : ℂ) ^ 2 - (Complex.I * z) ^ 2 := by ring
      _ = (t : ℂ) ^ 2 + z ^ 2 := by rw [hmul]; ring
  rw [← hfac, norm_mul]
  have h1 := norm_I_mul_add_ge z hz t
  have h2 := norm_I_mul_sub_ge z hz t
  nlinarith [norm_nonneg ((t : ℂ) + Complex.I * z), norm_nonneg ((t : ℂ) - Complex.I * z)]

private lemma exp_sub_one_pos (t : ℝ) (ht : 0 < t) :
    0 < Real.exp (2 * Real.pi * t) - 1 := by
  have h : 1 < Real.exp (2 * Real.pi * t) := Real.one_lt_exp_iff.mpr (by positivity)
  linarith

private lemma integrand_bound (z : ℂ) (hz : z.re = 3 / 2) (t : ℝ) (ht : 0 < t) :
    ‖(t : ℂ) / (((t : ℂ) ^ 2 + z ^ 2) * ((Real.exp (2 * Real.pi * t) : ℂ) - 1))‖
      ≤ (4 / 9) * (t / (Real.exp (2 * Real.pi * t) - 1)) := by
  have hE := exp_sub_one_pos t ht
  have h1 : ‖(t : ℂ)‖ = t := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht]
  have h2 : ‖((Real.exp (2 * Real.pi * t) : ℂ) - 1)‖ = Real.exp (2 * Real.pi * t) - 1 := by
    rw [← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos hE]
  have hge := norm_sq_add_sq_ge z hz t
  rw [norm_div, norm_mul, h1, h2]
  have heq : (4 / 9) * (t / (Real.exp (2 * Real.pi * t) - 1))
      = t / ((9 / 4) * (Real.exp (2 * Real.pi * t) - 1)) := by
    have hE' : Real.exp (2 * Real.pi * t) - 1 ≠ 0 := ne_of_gt hE
    field_simp
  rw [heq]
  refine div_le_div_of_nonneg_left ht.le (by nlinarith [hE]) ?_
  nlinarith


/-- LEAF: display 4.10 of Helfgott 1305.2897, page 34, intermediate line: for `ℜ z = 3/2`,
`ψ(z) = log z - 1/(2z) + O*(1/27)`, from Binet's second formula `OLBC10 (5.9.15)`,
`|t² + z²| ≥ 9/4`, and `∫₀^∞ t dt / (e^{2πt} - 1) = Γ(2) ζ(2) / (2π)² = 1/24`.
Class MEDIUM: needs Binet's integral for `digamma`, not in Mathlib. -/
theorem digamma_binet_three_halves_le (z : ℂ) (hz : z.re = 3 / 2) :
    ‖digamma z - (Complex.log z - 1 / (2 * z))‖ ≤ 1 / 27 := by
  have hzpos : 0 < z.re := by rw [hz]; norm_num
  have hB := LeanLab.HelfgottMajor.Prep1122BinetSplit.binet_formula z hzpos
  have hbound_ae : ∀ᵐ t : ℝ ∂(volume.restrict (Ioi (0:ℝ))),
      ‖(t : ℂ) / (((t : ℂ) ^ 2 + z ^ 2) * ((Real.exp (2 * Real.pi * t) : ℂ) - 1))‖
        ≤ (4 / 9) * (t / (Real.exp (2 * Real.pi * t) - 1)) := by
    rw [MeasureTheory.ae_restrict_iff' measurableSet_Ioi]
    exact Filter.Eventually.of_forall (fun t ht => integrand_bound z hz t ht)
  have hgint : Integrable (fun t : ℝ => (4 / 9) * (t / (Real.exp (2 * Real.pi * t) - 1)))
      (volume.restrict (Ioi (0:ℝ))) := by
    have hf : Integrable (fun t : ℝ => t / (Real.exp (2 * Real.pi * t) - 1))
        (volume.restrict (Ioi (0:ℝ))) :=
      Integrable.of_integral_ne_zero (by rw [integral_planck]; norm_num)
    exact hf.const_mul (4 / 9)
  have hfint : Integrable (fun t : ℝ =>
      (t : ℂ) / (((t : ℂ) ^ 2 + z ^ 2) * ((Real.exp (2 * Real.pi * t) : ℂ) - 1)))
      (volume.restrict (Ioi (0:ℝ))) := by
    refine Integrable.mono' hgint ?_ hbound_ae
    have hcont : ContinuousOn (fun t : ℝ =>
        (t : ℂ) / (((t : ℂ) ^ 2 + z ^ 2) * ((Real.exp (2 * Real.pi * t) : ℂ) - 1)))
        (Ioi (0:ℝ)) := by
      apply ContinuousOn.div
      · fun_prop
      · fun_prop
      · intro t ht
        have hE := exp_sub_one_pos t ht
        have hP : (t : ℂ) ^ 2 + z ^ 2 ≠ 0 := by
          intro h0
          have hge := norm_sq_add_sq_ge z hz t
          rw [h0, norm_zero] at hge
          norm_num at hge
        have hE' : ((Real.exp (2 * Real.pi * t) : ℂ) - 1) ≠ 0 := by
          rw [← Complex.ofReal_one, ← Complex.ofReal_sub]
          intro h0
          have h1 : Real.exp (2 * Real.pi * t) - 1 = 0 := by exact_mod_cast h0
          linarith
        exact mul_ne_zero hP hE'
    exact hcont.aestronglyMeasurable measurableSet_Ioi
  have hmono : ∫ t in Ioi (0:ℝ),
      ‖(t : ℂ) / (((t : ℂ) ^ 2 + z ^ 2) * ((Real.exp (2 * Real.pi * t) : ℂ) - 1))‖
        ≤ ∫ t in Ioi (0:ℝ), (4 / 9) * (t / (Real.exp (2 * Real.pi * t) - 1)) :=
    integral_mono_ae hfint.norm hgint hbound_ae
  have hval : ∫ t in Ioi (0:ℝ), (4 / 9) * (t / (Real.exp (2 * Real.pi * t) - 1))
      = (4 / 9) * (1 / 24) := by
    rw [integral_const_mul, integral_planck]
  have hnk := norm_integral_le_integral_norm
    (fun t : ℝ => (t : ℂ) / (((t : ℂ) ^ 2 + z ^ 2) * ((Real.exp (2 * Real.pi * t) : ℂ) - 1)))
    (μ := volume.restrict (Ioi (0:ℝ)))
  have hkey : Complex.digamma z - (Complex.log z - 1 / (2 * z)) =
      (-2 : ℂ) * ∫ t in Ioi (0:ℝ),
        (t : ℂ) / (((t : ℂ) ^ 2 + z ^ 2) * ((Real.exp (2 * Real.pi * t) : ℂ) - 1)) := by
    rw [hB]
    ring
  rw [hkey, norm_mul]
  have h2 : ‖(-2 : ℂ)‖ = 2 := by norm_num
  rw [h2]
  nlinarith [hnk, hmono, hval]

end

/-- LEAF: the numerical core of display 4.12 of Helfgott 1305.2897, page 34, for `q = 1` on
the short range, sharpened by keeping signs: for `z = 3/2 - it` with `|t| ≤ 2`, the von
Mangoldt Dirichlet series 4.11 at `z` plus `log 2π - log z + 1/(2z) + (π/2) tan(π z / 2)`,
the elementary part of 4.8, 4.9 and 4.10, has norm at most `1.78 - 1/27`. The numerical
maximum is about `1.70018` at `t = 0`. Class HARD, rigorous numerics. -/
theorem logDeriv_zeta_left_short_main_le (t : ℝ) (ht : |t| ≤ 2) :
    ‖LSeries (fun n : ℕ => ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ))
        ((3 / 2 : ℂ) - t * I) + Complex.log (2 * (π : ℂ)) - Complex.log ((3 / 2 : ℂ) - t * I)
        + 1 / (2 * ((3 / 2 : ℂ) - t * I))
        + (π : ℂ) / 2 * Complex.tan ((π : ℂ) * ((3 / 2 : ℂ) - t * I) / 2)‖ ≤ 1.78 - 1 / 27 := by
  sorry

/-- Displays 4.8, 4.9 and 4.11 of Helfgott 1305.2897 for `q = 1`, proved from Mathlib:
`ζ'/ζ(-1/2 + it) = L(Λ, 3/2 - it) + log 2π - ψ(3/2 - it) + (π/2) tan(π (3/2 - it) / 2)`. -/
theorem logDeriv_zeta_left_eq (t : ℝ) :
    logDeriv riemannZeta ((-1 / 2 : ℂ) + t * I) =
      LSeries (fun n : ℕ => ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ))
          ((3 / 2 : ℂ) - t * I) + Complex.log (2 * (π : ℂ)) - digamma ((3 / 2 : ℂ) - t * I)
        + (π : ℂ) / 2 * Complex.tan ((π : ℂ) * ((3 / 2 : ℂ) - t * I) / 2) := by
  set z : ℂ := (3 / 2 : ℂ) - t * I with hzdef
  have hzre : z.re = 3 / 2 := by simp [hzdef]
  have hz1 : (1 : ℝ) < z.re := by rw [hzre]; norm_num
  have hint : ∀ n : ℤ, z ≠ n := by
    intro n h
    have h2 := congrArg Complex.re h
    rw [hzre] at h2
    simp at h2
    have h3 : (2 : ℝ) * n = 3 := by linarith
    have h4 : (2 : ℤ) * n = 3 := by exact_mod_cast h3
    omega
  have hzeta : riemannZeta z ≠ 0 := riemannZeta_ne_zero_of_one_lt_re hz1
  have hFE := logDeriv_riemannZeta_one_sub hint hzeta
  have hs : (1 : ℂ) - z = (-1 / 2 : ℂ) + t * I := by rw [hzdef]; ring
  rw [hs] at hFE
  have hL := ArithmeticFunction.LSeries_vonMangoldt_eq_deriv_riemannZeta_div hz1
  have hLD : logDeriv riemannZeta z = -LSeries (fun n : ℕ =>
      ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ)) z := by
    rw [logDeriv_apply]
    rw [show (fun n : ℕ => ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ)) =
      (fun n : ℕ => ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ)) from rfl]
    have : LSeries (fun n : ℕ => ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ)) z
        = -deriv riemannZeta z / riemannZeta z := hL
    rw [this, neg_div, neg_neg]
  rw [hLD] at hFE
  linear_combination hFE

/-- `logDeriv_zeta_left_short_le` from the two leaves. -/
theorem logDeriv_zeta_left_short_le_of_leaves (t : ℝ) (ht : |t| ≤ 2) :
    ‖logDeriv riemannZeta ((-1 / 2 : ℂ) + t * I)‖ ≤ 1.78 := by
  set z : ℂ := (3 / 2 : ℂ) - t * I with hzdef
  have hzre : z.re = 3 / 2 := by simp [hzdef]
  have hB := digamma_binet_three_halves_le z hzre
  have hM := logDeriv_zeta_left_short_main_le t ht
  rw [logDeriv_zeta_left_eq t]
  have hsplit : LSeries (fun n : ℕ => ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ)) z
        + Complex.log (2 * (π : ℂ)) - digamma z + (π : ℂ) / 2 * Complex.tan ((π : ℂ) * z / 2)
      = (LSeries (fun n : ℕ => ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ)) z
          + Complex.log (2 * (π : ℂ)) - Complex.log z + 1 / (2 * z) + (π : ℂ) / 2 * Complex.tan ((π : ℂ) * z / 2))
        - (digamma z - (Complex.log z - 1 / (2 * z))) := by ring
  rw [hsplit]
  calc _ ≤ _ := norm_sub_le _ _
    _ ≤ (1.78 - 1 / 27) + 1 / 27 := add_le_add hM hB
    _ = 1.78 := by norm_num

end SqShortLeftLeaves
end LeanLab.HelfgottMajor.Decomp457b

#print axioms LeanLab.HelfgottMajor.Decomp457b.SqShortLeftLeaves.digamma_binet_three_halves_le
#print axioms LeanLab.HelfgottMajor.Decomp457b.SqShortLeftLeaves.logDeriv_zeta_left_eq
#print axioms LeanLab.HelfgottMajor.Decomp457b.SqShortLeftLeaves.logDeriv_zeta_left_short_le_of_leaves
