import Mathlib
import LeanLab.HelfgottMajor.Prep1122BinetSplit
import LeanLab.PNTPort.StrongPNT.ZetaBounds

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

private lemma cpow_nat_conj_F6104 (n : ℕ) (hn : n ≠ 0) (z : ℂ) : starRingEnd ℂ ((n : ℂ) ^ z) = (n : ℂ) ^ (starRingEnd ℂ z) := by
  have hre : 0 < ((n : ℂ)).re := by
    simp [Nat.pos_of_ne_zero hn]
  have harg : ((n : ℂ)).arg ≠ Real.pi := by
    have := Complex.arg_ofReal_of_nonneg (show (0 : ℝ) ≤ (n : ℝ) by positivity)
    rw [show ((n : ℂ)) = ((n : ℝ) : ℂ) by norm_cast, this]
    exact Real.pi_pos.ne
  rw [Complex.cpow_conj _ _ harg, Complex.conj_natCast]
private lemma lseries_vonMangoldt_conj_F6104 (z : ℂ) : starRingEnd ℂ (LSeries (fun n : ℕ => ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ)) z) = LSeries (fun n : ℕ => ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ)) (starRingEnd ℂ z) := by
  unfold LSeries
  rw [Complex.conj_tsum]
  congr 1
  ext n
  unfold LSeries.term
  split_ifs with hn
  · simp
  · rw [map_div₀, Complex.conj_ofReal, cpow_nat_conj_F6104 n hn z]
private lemma tan_conj_F6104 (w : ℂ) : starRingEnd ℂ (Complex.tan w) = Complex.tan (starRingEnd ℂ w) := by
  rw [Complex.tan_eq_sin_div_cos, Complex.tan_eq_sin_div_cos, map_div₀, Complex.sin_conj, Complex.cos_conj]
private theorem logDeriv_zeta_left_short_main_neg_F6104 (t : ℝ) : ‖LSeries (fun n : ℕ => ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ)) ((3 / 2 : ℂ) - (-t : ℝ) * I) + Complex.log (2 * (π : ℂ)) - Complex.log ((3 / 2 : ℂ) - (-t : ℝ) * I) + 1 / (2 * ((3 / 2 : ℂ) - (-t : ℝ) * I)) + (π : ℂ) / 2 * Complex.tan ((π : ℂ) * ((3 / 2 : ℂ) - (-t : ℝ) * I) / 2)‖ = ‖LSeries (fun n : ℕ => ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ)) ((3 / 2 : ℂ) - t * I) + Complex.log (2 * (π : ℂ)) - Complex.log ((3 / 2 : ℂ) - t * I) + 1 / (2 * ((3 / 2 : ℂ) - t * I)) + (π : ℂ) / 2 * Complex.tan ((π : ℂ) * ((3 / 2 : ℂ) - t * I) / 2)‖ := by
  set z : ℂ := (3 / 2 : ℂ) - t * I with hz_def
  have hz_conj : starRingEnd ℂ z = (3 / 2 : ℂ) - (-t : ℝ) * I := by
    rw [hz_def, map_sub, map_div₀, map_ofNat, map_ofNat, map_mul, Complex.conj_ofReal, Complex.conj_I]
    push_cast
    ring
  have harg_z : z.arg ≠ Real.pi := by
    have hre : 0 < z.re := by rw [hz_def]; simp
    intro h
    have hlt := Complex.arg_lt_pi_iff.mpr (Or.inl hre.le)
    linarith
  have harg_2pi : (2 * (π : ℂ)).arg ≠ Real.pi := by
    have hre : 0 < (2 * (π : ℂ)).re := by simp [Real.pi_pos]
    intro h
    have hlt := Complex.arg_lt_pi_iff.mpr (Or.inl hre.le)
    linarith
  have hconj_eq : starRingEnd ℂ
        (LSeries (fun n : ℕ => ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ)) z + Complex.log (2 * (π : ℂ)) - Complex.log z + 1 / (2 * z) + (π : ℂ) / 2 * Complex.tan ((π : ℂ) * z / 2)) = LSeries (fun n : ℕ => ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ)) ((3 / 2 : ℂ) - (-t : ℝ) * I)
        + Complex.log (2 * (π : ℂ)) - Complex.log ((3 / 2 : ℂ) - (-t : ℝ) * I)
        + 1 / (2 * ((3 / 2 : ℂ) - (-t : ℝ) * I))
        + (π : ℂ) / 2 * Complex.tan ((π : ℂ) * ((3 / 2 : ℂ) - (-t : ℝ) * I) / 2) := by
    rw [map_add, map_add, map_sub, map_add, lseries_vonMangoldt_conj_F6104, ← Complex.log_conj _ harg_2pi, ← Complex.log_conj _ harg_z]
    simp only [map_div₀, map_one, map_mul, map_ofNat, Complex.conj_ofReal, tan_conj_F6104, hz_conj]
  rw [← hconj_eq, Complex.norm_conj]
private lemma vonMangoldt_abscissa_le_one_F6104 : LSeries.abscissaOfAbsConv (fun n : ℕ => ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ)) ≤ (1 : ℝ) := by
  apply LSeries.abscissaOfAbsConv_le_of_forall_lt_LSeriesSummable
  intro y hy
  exact ArithmeticFunction.LSeriesSummable_vonMangoldt (by simpa using hy)
private lemma vonMangoldt_vertical_hasDerivAt_F6104 (t : ℝ) : HasDerivAt (fun u : ℝ => LSeries (fun n : ℕ => ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ)) ((3 / 2 : ℂ) - u * I)) (I * LSeries (LSeries.logMul (fun n : ℕ => ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ))) ((3 / 2 : ℂ) - t * I)) t := by
  have hconv : LSeries.abscissaOfAbsConv
      (fun n : ℕ => ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ))
      < ((3 / 2 : ℂ) - t * I).re := by
    apply lt_of_le_of_lt vonMangoldt_abscissa_le_one_F6104
    exact_mod_cast (show (1 : ℝ) < ((3 / 2 : ℂ) - t * I).re by norm_num)
  have hz : HasDerivAt (fun u : ℝ => (3 / 2 : ℂ) - u * I) (-I) t := by
    have hreal : HasDerivAt (fun u : ℝ => (u : ℂ)) 1 t := Complex.ofRealCLM.hasDerivAt
    convert (hreal.mul_const I).const_sub (3 / 2 : ℂ) using 1
    simp
  have h := (LSeries_hasDerivAt hconv).scomp t hz
  simpa only [Function.comp_def, smul_eq_mul, neg_mul_neg] using h
private lemma vonMangoldt_log_term_norm_F6104 (n : ℕ) (t : ℝ) : ‖LSeries.term (LSeries.logMul (fun n : ℕ => ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ))) ((3 / 2 : ℂ) - t * I) n‖ = ArithmeticFunction.vonMangoldt n * Real.log n / (n : ℝ) ^ (3 / 2 : ℝ) := by
  rw [LSeries.norm_term_eq]
  by_cases hn : n = 0
  · subst n
    simp
  · simp only [hn, ↓reduceIte, LSeries.logMul, norm_mul, ← Complex.natCast_log, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.log_natCast_nonneg n), abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
    congr 1
    · ring
    · simp
private lemma vonMangoldt_log_summable_F6104 : Summable (fun n : ℕ => ArithmeticFunction.vonMangoldt n * Real.log n / (n : ℝ) ^ (3 / 2 : ℝ)) := by
  have hconv : LSeries.abscissaOfAbsConv
      (fun n : ℕ => ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ))
      < ((3 / 2 : ℂ) - (0 : ℝ) * I).re := by
    apply lt_of_le_of_lt vonMangoldt_abscissa_le_one_F6104
    exact_mod_cast (show (1 : ℝ) < ((3 / 2 : ℂ) - (0 : ℝ) * I).re by norm_num)
  have hs := (LSeriesSummable_logMul_of_lt_re hconv).norm
  simpa only [vonMangoldt_log_term_norm_F6104] using hs
private lemma vonMangoldt_vertical_deriv_norm_le_F6104 (t : ℝ) : ‖I * LSeries (LSeries.logMul (fun n : ℕ => ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ))) ((3 / 2 : ℂ) - t * I)‖ ≤ ∑' n : ℕ, ArithmeticFunction.vonMangoldt n * Real.log n / (n : ℝ) ^ (3 / 2 : ℝ) := by
  rw [norm_mul, Complex.norm_I, one_mul]
  have hs : Summable (fun n : ℕ => ‖LSeries.term (LSeries.logMul (fun n : ℕ => ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ))) ((3 / 2 : ℂ) - t * I) n‖) := by
    simpa only [vonMangoldt_log_term_norm_F6104] using vonMangoldt_log_summable_F6104
  simpa only [LSeries, vonMangoldt_log_term_norm_F6104] using norm_tsum_le_tsum_norm hs
private lemma LSeries_ofReal_eq_ofReal_tsum (f : ℕ → ℝ) {r : ℝ} (hr : r ≠ 0) : LSeries (fun n : ℕ => (f n : ℂ)) (r : ℂ) = Complex.ofReal (∑' n : ℕ, f n / (n : ℝ) ^ r) := by
  rw [Complex.ofReal_tsum]
  unfold LSeries
  congr 1
  ext n
  by_cases hn : n = 0
  · subst n
    simp [Real.zero_rpow hr]
  · simp only [LSeries.term_of_ne_zero hn, Complex.ofReal_div]
    rw [Complex.ofReal_cpow (by positivity : (0 : ℝ) ≤ (n : ℝ))]
    norm_cast
private lemma sum_ge_partial_add_integral (f : ℝ → ℝ) (m : ℕ) (anti : AntitoneOn f (Set.Ici (m : ℝ))) (integrable : MeasureTheory.IntegrableOn f (Set.Ioi (m : ℝ))) (nonneg : ∀ t ∈ Set.Ioi (m : ℝ), 0 ≤ f t) : (∑ n ∈ Finset.range m, f n) + (∫ x in Set.Ioi (m : ℝ), f x) ≤ ∑' n : ℕ, f n := by
  have hsumm : Summable (fun n : ℕ => f n) := anti.summable_of_integrableOn_Ioi integrable nonneg
  have h := anti.integral_le_tsum_comp_add m hsumm nonneg
  have hsplit := hsumm.sum_add_tsum_nat_add m
  linarith
private lemma sum_le_partial_add_integral (f : ℝ → ℝ) (m : ℕ) (anti : AntitoneOn f (Set.Ici (m : ℝ))) (integrable : MeasureTheory.IntegrableOn f (Set.Ioi (m : ℝ))) (nonneg : ∀ t ∈ Set.Ioi (m : ℝ), 0 ≤ f t) : (∑' n : ℕ, f n) ≤ (∑ n ∈ Finset.range (m + 1), f n) + (∫ x in Set.Ioi (m : ℝ), f x) := by
  have hsumm : Summable (fun n : ℕ => f n) := anti.summable_of_integrableOn_Ioi integrable nonneg
  have h := anti.tsum_comp_add_le_integral m integrable nonneg
  have hsplit := hsumm.sum_add_tsum_nat_add (m + 1)
  have h' : (∑' n : ℕ, f (n + (m + 1 : ℕ) : ℕ)) ≤ ∫ x in Set.Ioi (m : ℝ), f x := by
    simpa [Nat.add_assoc] using h
  linarith
private lemma hasDerivAt_F0 (x : ℝ) (hx : (4 : ℝ) ≤ x) : HasDerivAt (fun x : ℝ => (-2 : ℝ) * x ^ (-(1 / 2 : ℝ))) (x ^ (-(3 / 2 : ℝ))) x := by
  have hx0 : x ≠ 0 := by linarith
  have hrw : (-2 : ℝ) * (-(1 / 2 : ℝ) * x ^ (-(1 / 2 : ℝ) - 1)) = x ^ (-(3 / 2 : ℝ)) := by
    have h1 : x ^ (-(1 / 2 : ℝ) - 1) = x ^ (-(3 / 2 : ℝ)) := by
      congr 1
      norm_num
    rw [h1]
    ring
  have h := (Real.hasDerivAt_rpow_const (x := x) (p := -(1 / 2 : ℝ)) (Or.inl hx0)).const_mul (-2 : ℝ)
  have h2 : HasDerivAt (fun y : ℝ => (-2 : ℝ) * y ^ (-(1 / 2 : ℝ)))
      ((-2 : ℝ) * (-(1 / 2 : ℝ) * x ^ (-(1 / 2 : ℝ) - 1))) x := by
    simpa using h
  rwa [hrw] at h2
private lemma antitoneOn_f0 : AntitoneOn (fun x : ℝ => x ^ (-(3 / 2 : ℝ))) (Set.Ici (4 : ℝ)) := by
  have h := Real.antitoneOn_rpow_Ioi_of_exponent_nonpos (r := -(3 / 2 : ℝ)) (by norm_num : (-(3 / 2 : ℝ)) ≤ 0)
  refine h.mono ?_
  intro x hx
  exact lt_of_lt_of_le (by norm_num : (0 : ℝ) < 4) hx
private lemma tendsto_F0 : Filter.Tendsto (fun x : ℝ => (-2 : ℝ) * x ^ (-(1 / 2 : ℝ))) Filter.atTop (nhds (0 : ℝ)) := by
  have h : Filter.Tendsto (fun x : ℝ => x ^ (-(1 / 2 : ℝ))) Filter.atTop (nhds (0 : ℝ)) := by
    have h0 := tendsto_rpow_neg_atTop (y := (1 / 2 : ℝ)) (by norm_num)
    simpa using h0
  have h1 := h.const_mul (-2 : ℝ)
  simpa [mul_comm] using h1
private lemma integral_f0 : ∫ x in Set.Ioi (4 : ℝ), x ^ (-(3 / 2 : ℝ)) = 1 := by
  have h := MeasureTheory.integral_Ioi_of_hasDerivAt_of_nonneg'
    (g := fun x : ℝ => (-2 : ℝ) * x ^ (-(1 / 2 : ℝ)))
    (g' := fun x : ℝ => x ^ (-(3 / 2 : ℝ)))
    (a := 4) (l := 0)
    (fun x hx => hasDerivAt_F0 x hx)
    (fun x hx => by
      have hxpos : 0 < x := by
        have := Set.mem_Ioi.mp hx
        linarith
      exact Real.rpow_nonneg hxpos.le _)
    tendsto_F0
  rw [h]
  have h4 : (4 : ℝ) ^ (-(1 / 2 : ℝ)) = 1 / 2 := by
    rw [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 4), ← Real.sqrt_eq_rpow]
    norm_num
  rw [h4]
  norm_num
private lemma integrable_f0 : MeasureTheory.IntegrableOn (fun x : ℝ => x ^ (-(3 / 2 : ℝ))) (Set.Ioi (4 : ℝ)) := by
  exact integrableOn_Ioi_rpow_of_lt (by norm_num : (-(3 / 2 : ℝ)) < -1) (by norm_num : (0 : ℝ) < 4)
private lemma nonneg_f0 : ∀ t ∈ Set.Ioi (4 : ℝ), 0 ≤ t ^ (-(3 / 2 : ℝ)) := by
  intro t ht
  have ht0 : 0 ≤ t := by
    have := Set.mem_Ioi.mp ht
    linarith
  exact Real.rpow_nonneg ht0 _
private lemma sqrt2_bounds : (1.41 : ℝ) ≤ Real.sqrt 2 ∧ Real.sqrt 2 ≤ 1.42 := by
  constructor
  · rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1.41)]
    exact Real.sqrt_le_sqrt (by norm_num)
  · rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1.42)]
    exact Real.sqrt_le_sqrt (by norm_num)
private lemma sqrt3_bounds : (1.73 : ℝ) ≤ Real.sqrt 3 ∧ Real.sqrt 3 ≤ 1.74 := by
  constructor
  · rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1.73)]
    exact Real.sqrt_le_sqrt (by norm_num)
  · rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1.74)]
    exact Real.sqrt_le_sqrt (by norm_num)
private lemma f0_two_bounds : (0.35 : ℝ) ≤ (2 : ℝ) ^ (-(3 / 2 : ℝ)) ∧ (2 : ℝ) ^ (-(3 / 2 : ℝ)) ≤ 0.36 := by
  have hs := sqrt2_bounds
  have hs0 : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have heq : (2 : ℝ) ^ (-(3 / 2 : ℝ)) = 1 / (2 * Real.sqrt 2) := by
    rw [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)]
    have h : (2 : ℝ) ^ (3 / 2 : ℝ) = 2 * Real.sqrt 2 := by
      rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add (by norm_num : (0 : ℝ) < 2), Real.rpow_one, Real.sqrt_eq_rpow]
    rw [h]
    rw [one_div]
  rw [heq]
  constructor
  · rw [le_div_iff₀ (by positivity)]
    nlinarith [hs.2, hs0]
  · rw [div_le_iff₀ (by positivity)]
    nlinarith [hs.1, hs0]
private lemma f0_three_bounds : (0.19 : ℝ) ≤ (3 : ℝ) ^ (-(3 / 2 : ℝ)) ∧ (3 : ℝ) ^ (-(3 / 2 : ℝ)) ≤ 0.20 := by
  have hs := sqrt3_bounds
  have hs0 : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have heq : (3 : ℝ) ^ (-(3 / 2 : ℝ)) = 1 / (3 * Real.sqrt 3) := by
    rw [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 3)]
    have h : (3 : ℝ) ^ (3 / 2 : ℝ) = 3 * Real.sqrt 3 := by
      rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add (by norm_num : (0 : ℝ) < 3), Real.rpow_one, Real.sqrt_eq_rpow]
    rw [h]
    rw [one_div]
  rw [heq]
  constructor
  · rw [le_div_iff₀ (by positivity)]
    nlinarith [hs.2, hs0]
  · rw [div_le_iff₀ (by positivity)]
    nlinarith [hs.1, hs0]
private lemma Z0_lower : (2.54 : ℝ) ≤ ∑' n : ℕ, (1 : ℝ) / (n : ℝ) ^ (3 / 2 : ℝ) := by
  have h := sum_ge_partial_add_integral (fun x : ℝ => x ^ (-(3 / 2 : ℝ))) 4
    antitoneOn_f0 integrable_f0 nonneg_f0
  rw [show ((4 : ℕ) : ℝ) = (4 : ℝ) by norm_num] at h
  rw [integral_f0] at h
  have htsum : (∑' n : ℕ, (n : ℝ) ^ (-(3 / 2 : ℝ))) = ∑' n : ℕ, (1 : ℝ) / (n : ℝ) ^ (3 / 2 : ℝ) := by
    apply tsum_congr
    intro n
    by_cases hn : n = 0
    · subst n
      simp [Real.zero_rpow]
    · have hnpos : (0 : ℝ) < n := by positivity
      rw [Real.rpow_neg hnpos.le, one_div]
  rw [htsum] at h
  have hpart : (∑ n ∈ Finset.range 4, (n : ℝ) ^ (-(3 / 2 : ℝ))) = 1 + (2 : ℝ) ^ (-(3 / 2 : ℝ)) + (3 : ℝ) ^ (-(3 / 2 : ℝ)) := by
    simp [Finset.sum_range_succ]
  rw [hpart] at h
  have h2 := f0_two_bounds.1
  have h3 := f0_three_bounds.1
  linarith
private lemma Z0_upper : (∑' n : ℕ, (1 : ℝ) / (n : ℝ) ^ (3 / 2 : ℝ)) ≤ 2.7 := by
  have h := sum_le_partial_add_integral (fun x : ℝ => x ^ (-(3 / 2 : ℝ))) 4
    antitoneOn_f0 integrable_f0 nonneg_f0
  rw [show ((4 : ℕ) : ℝ) = (4 : ℝ) by norm_num] at h
  rw [integral_f0] at h
  have htsum : (∑' n : ℕ, (n : ℝ) ^ (-(3 / 2 : ℝ))) = ∑' n : ℕ, (1 : ℝ) / (n : ℝ) ^ (3 / 2 : ℝ) := by
    apply tsum_congr
    intro n
    by_cases hn : n = 0
    · subst n
      simp [Real.zero_rpow]
    · have hnpos : (0 : ℝ) < n := by positivity
      rw [Real.rpow_neg hnpos.le, one_div]
  rw [htsum] at h
  have hpart : (∑ n ∈ Finset.range 5, (n : ℝ) ^ (-(3 / 2 : ℝ))) = 1 + (2 : ℝ) ^ (-(3 / 2 : ℝ)) + (3 : ℝ) ^ (-(3 / 2 : ℝ)) + (4 : ℝ) ^ (-(3 / 2 : ℝ)) := by
    simp [Finset.sum_range_succ]
  rw [hpart] at h
  have h2 := f0_two_bounds.2
  have h3 := f0_three_bounds.2
  have h4 : (4 : ℝ) ^ (-(3 / 2 : ℝ)) = 1 / 8 := by
    rw [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 4)]
    have hsq : (4 : ℝ) ^ (1 / 2 : ℝ) = 2 := by
      rw [← Real.sqrt_eq_rpow]
      norm_num
    have h : (4 : ℝ) ^ (3 / 2 : ℝ) = 8 := by
      rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add (by norm_num : (0 : ℝ) < 4), Real.rpow_one, hsq]
      norm_num
    rw [h]
    norm_num
  rw [h4] at h
  linarith
private lemma hasDerivAt_f1 (x : ℝ) (hx : 0 < x) : HasDerivAt (fun y : ℝ => Real.log y * y ^ (-(3 / 2 : ℝ))) (x ^ (-(5 / 2 : ℝ)) * (1 - (3 / 2 : ℝ) * Real.log x)) x := by
  have hx0 : x ≠ 0 := ne_of_gt hx
  have hlog := Real.hasDerivAt_log hx0
  have hrpow := Real.hasDerivAt_rpow_const (x := x) (p := -(3 / 2 : ℝ)) (Or.inl hx0)
  have hmul : HasDerivAt (fun y : ℝ => Real.log y * y ^ (-(3 / 2 : ℝ)))
      (x⁻¹ * x ^ (-(3 / 2 : ℝ)) + Real.log x * (-(3 / 2 : ℝ) * x ^ (-(3 / 2 : ℝ) - 1))) x := hlog.mul hrpow
  have hpow1 : x ^ (-(5 / 2 : ℝ)) = x⁻¹ * x ^ (-(3 / 2 : ℝ)) := by
    rw [show (-(5 / 2 : ℝ)) = (-1) + (-(3 / 2 : ℝ)) by norm_num, Real.rpow_add hx, Real.rpow_neg_one]
  have hpow2 : x ^ (-(3 / 2 : ℝ) - 1) = x ^ (-(5 / 2 : ℝ)) := by
    congr 1
    norm_num
  have hd : x ^ (-(5 / 2 : ℝ)) * (1 - (3 / 2 : ℝ) * Real.log x) = x⁻¹ * x ^ (-(3 / 2 : ℝ)) + Real.log x * (-(3 / 2 : ℝ) * x ^ (-(3 / 2 : ℝ) - 1)) := by
    rw [hpow1, hpow2, hpow1]
    ring
  rw [hd]
  exact hmul
private lemma antitoneOn_f1 : AntitoneOn (fun x : ℝ => Real.log x * x ^ (-(3 / 2 : ℝ))) (Set.Ici (4 : ℝ)) := by
  refine antitoneOn_of_hasDerivWithinAt_nonpos
    (f := fun x : ℝ => Real.log x * x ^ (-(3 / 2 : ℝ)))
    (f' := fun x : ℝ => x ^ (-(5 / 2 : ℝ)) * (1 - (3 / 2 : ℝ) * Real.log x))
    (convex_Ici (4 : ℝ)) ?_ ?_ ?_
  · refine ContinuousOn.mul ?_ ?_
    · refine Real.continuousOn_log.mono ?_
      intro x hx
      have hx4 : (4 : ℝ) ≤ x := Set.mem_Ici.mp hx
      simp only [Set.mem_compl_iff, Set.mem_singleton_iff]
      linarith
    · refine ContinuousOn.rpow_const continuousOn_id (fun x hx => Or.inl ?_)
      have hx4 : (4 : ℝ) ≤ x := Set.mem_Ici.mp hx
      exact ne_of_gt (by linarith)
  · intro x hx
    rw [interior_Ici] at hx
    have hxlt : (4 : ℝ) < x := hx
    exact (hasDerivAt_f1 x (by linarith)).hasDerivWithinAt
  · intro x hx
    rw [interior_Ici] at hx
    have hxlt : (4 : ℝ) < x := hx
    have hx4 : (4 : ℝ) ≤ x := le_of_lt hxlt
    have hlogx : Real.log 4 ≤ Real.log x := Real.log_le_log (by norm_num) hx4
    have hlog4 : Real.log 4 = 2 * Real.log 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
      norm_num
    have hlog2 : (0.69 : ℝ) ≤ Real.log 2 := by
      linarith [Real.log_two_gt_d9]
    have hxnonneg : 0 ≤ x ^ (-(5 / 2 : ℝ)) := Real.rpow_nonneg (by linarith) _
    have hfac : 1 - (3 / 2 : ℝ) * Real.log x ≤ 0 := by
      rw [hlog4] at hlogx
      linarith
    exact mul_nonpos_of_nonneg_of_nonpos hxnonneg hfac
private lemma hasDerivAt_F1 (x : ℝ) (hx : 0 < x) : HasDerivAt (fun y : ℝ => (-2 : ℝ) * y ^ (-(1 / 2 : ℝ)) * (Real.log y + 2)) (Real.log x * x ^ (-(3 / 2 : ℝ))) x := by
  have hx0 : x ≠ 0 := ne_of_gt hx
  have hrpow := Real.hasDerivAt_rpow_const (x := x) (p := -(1 / 2 : ℝ)) (Or.inl hx0)
  have hlog := Real.hasDerivAt_log hx0
  have hsum := hlog.add_const (2 : ℝ)
  have hmul : HasDerivAt (fun y : ℝ => (-2 : ℝ) * y ^ (-(1 / 2 : ℝ)) * (Real.log y + 2))
      ((-2 : ℝ) * (-(1 / 2 : ℝ) * x ^ (-(1 / 2 : ℝ) - 1)) * (Real.log x + 2) + (-2 : ℝ) * x ^ (-(1 / 2 : ℝ)) * x⁻¹) x := (hrpow.const_mul (-2 : ℝ)).mul hsum
  have hunit : (-2 : ℝ) * (-(1 / 2 : ℝ) * x ^ (-(1 / 2 : ℝ) - 1)) = x ^ (-(3 / 2 : ℝ)) := by
    have h1 : x ^ (-(1 / 2 : ℝ) - 1) = x ^ (-(3 / 2 : ℝ)) := by
      congr 1
      norm_num
    rw [h1]
    ring
  have hsec : (-2 : ℝ) * x ^ (-(1 / 2 : ℝ)) * x⁻¹ = -2 * x ^ (-(3 / 2 : ℝ)) := by
    have h1 : x ^ (-(1 / 2 : ℝ)) * x⁻¹ = x ^ (-(3 / 2 : ℝ)) := by
      rw [← Real.rpow_neg_one, ← Real.rpow_add hx]
      congr 1
      norm_num
    calc (-2 : ℝ) * x ^ (-(1 / 2 : ℝ)) * x⁻¹ = -2 * (x ^ (-(1 / 2 : ℝ)) * x⁻¹) := by ring
      _ = -2 * x ^ (-(3 / 2 : ℝ)) := by rw [h1]
  have hd : Real.log x * x ^ (-(3 / 2 : ℝ)) = (-2 : ℝ) * (-(1 / 2 : ℝ) * x ^ (-(1 / 2 : ℝ) - 1)) * (Real.log x + 2) + (-2 : ℝ) * x ^ (-(1 / 2 : ℝ)) * x⁻¹ := by
    rw [hunit, hsec]
    ring
  rw [hd]
  exact hmul
private lemma tendsto_F1 : Filter.Tendsto (fun x : ℝ => (-2 : ℝ) * x ^ (-(1 / 2 : ℝ)) * (Real.log x + 2)) Filter.atTop (nhds (0 : ℝ)) := by
  have hlog_div : Filter.Tendsto (fun x : ℝ => Real.log x / x ^ (1 / 2 : ℝ))
      Filter.atTop (nhds (0 : ℝ)) := (isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).tendsto_div_nhds_zero
  have hq : Filter.Tendsto (fun x : ℝ => x ^ (-(1 / 2 : ℝ))) Filter.atTop (nhds (0 : ℝ)) := by
    have h := tendsto_rpow_neg_atTop (y := (1 / 2 : ℝ)) (by norm_num)
    simpa using h
  have hcomb : Filter.Tendsto
      (fun x : ℝ => (-2 : ℝ) * (Real.log x / x ^ (1 / 2 : ℝ)) + (-4 : ℝ) * x ^ (-(1 / 2 : ℝ)))
      Filter.atTop (nhds (0 : ℝ)) := by
    have h := (hlog_div.const_mul (-2 : ℝ)).add (hq.const_mul (-4 : ℝ))
    simpa using h
  refine hcomb.congr' ?_
  filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with x hx
  rw [Real.rpow_neg hx.le (1 / 2)]
  field_simp
  ring
private lemma integral_f1 : ∫ x in Set.Ioi (4 : ℝ), Real.log x * x ^ (-(3 / 2 : ℝ)) = Real.log 4 + 2 := by
  have h := MeasureTheory.integral_Ioi_of_hasDerivAt_of_nonneg'
    (g := fun x : ℝ => (-2 : ℝ) * x ^ (-(1 / 2 : ℝ)) * (Real.log x + 2))
    (g' := fun x : ℝ => Real.log x * x ^ (-(3 / 2 : ℝ)))
    (a := 4) (l := 0)
    (fun x hx => by
      have hx4 : (4 : ℝ) ≤ x := hx
      exact hasDerivAt_F1 x (by linarith))
    (fun x hx => by
      have hx4 : (4 : ℝ) < x := Set.mem_Ioi.mp hx
      exact mul_nonneg (Real.log_nonneg (by linarith)) (Real.rpow_nonneg (by linarith) _))
    tendsto_F1
  rw [h]
  have h4 : (4 : ℝ) ^ (-(1 / 2 : ℝ)) = 1 / 2 := by
    rw [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 4), ← Real.sqrt_eq_rpow]
    norm_num
  rw [h4]
  have hlog4 : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
    norm_num
  rw [hlog4]
  ring
private lemma integrable_f1 : MeasureTheory.IntegrableOn (fun x : ℝ => Real.log x * x ^ (-(3 / 2 : ℝ))) (Set.Ioi (4 : ℝ)) := by
  have hderiv : ∀ x ∈ Set.Ici (4 : ℝ), HasDerivAt (fun y : ℝ => (-2 : ℝ) * y ^ (-(1 / 2 : ℝ)) * (Real.log y + 2))
        (Real.log x * x ^ (-(3 / 2 : ℝ))) x := by
    intro x hx
    have hx4 : (4 : ℝ) ≤ x := hx
    exact hasDerivAt_F1 x (by linarith)
  exact MeasureTheory.integrableOn_Ioi_deriv_of_nonneg' hderiv
    (fun x hx => by
      have hx4 : (4 : ℝ) < x := Set.mem_Ioi.mp hx
      exact mul_nonneg (Real.log_nonneg (by linarith)) (Real.rpow_nonneg (by linarith) _))
    tendsto_F1
private lemma nonneg_f1 : ∀ t ∈ Set.Ioi (4 : ℝ), 0 ≤ Real.log t * t ^ (-(3 / 2 : ℝ)) := by
  intro t ht
  have ht4 : (4 : ℝ) < t := Set.mem_Ioi.mp ht
  exact mul_nonneg (Real.log_nonneg (by linarith)) (Real.rpow_nonneg (by linarith) _)
private lemma log_two_bounds : (0.69 : ℝ) ≤ Real.log 2 ∧ Real.log 2 ≤ 0.70 := by
  constructor
  · linarith [Real.log_two_gt_d9]
  · linarith [Real.log_two_lt_d9]
private lemma log_three_bounds : (1.02 : ℝ) ≤ Real.log 3 ∧ Real.log 3 ≤ 1.20 := by
  have hlog3 : Real.log 3 = Real.log 2 + Real.log (3 / 2) := by
    calc Real.log 3 = Real.log (2 * (3 / 2)) := by
          rw [show (2 : ℝ) * (3 / 2) = 3 by norm_num]
      _ = Real.log 2 + Real.log (3 / 2) := Real.log_mul (by norm_num) (by norm_num)
  have hlo : (1 : ℝ) - (3 / 2)⁻¹ ≤ Real.log (3 / 2) := Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 3 / 2)
  have hhi : Real.log (3 / 2) ≤ (3 / 2 : ℝ) - 1 := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 3 / 2)
  have hl2 := log_two_bounds
  rw [hlog3]
  constructor <;> linarith
private lemma Z1_partial : (1.02 : ℝ) * 0.19 ≤ Real.log 3 * (3 : ℝ) ^ (-(3 / 2 : ℝ)) := by
  have hl := log_three_bounds.1
  have hf := f0_three_bounds.1
  exact mul_le_mul hl hf (by norm_num) (by linarith)
private lemma Z1_lower : (3.81 : ℝ) ≤ ∑' n : ℕ, Real.log n / (n : ℝ) ^ (3 / 2 : ℝ) := by
  have h := sum_ge_partial_add_integral (fun x : ℝ => Real.log x * x ^ (-(3 / 2 : ℝ))) 4
    antitoneOn_f1 integrable_f1 nonneg_f1
  rw [show ((4 : ℕ) : ℝ) = (4 : ℝ) by norm_num] at h
  rw [integral_f1] at h
  have htsum : (∑' n : ℕ, Real.log (n : ℝ) * (n : ℝ) ^ (-(3 / 2 : ℝ))) = ∑' n : ℕ, Real.log (n : ℝ) / (n : ℝ) ^ (3 / 2 : ℝ) := by
    apply tsum_congr
    intro n
    by_cases hn : n = 0
    · subst n
      simp
    · have hnpos : (0 : ℝ) < n := by positivity
      rw [Real.rpow_neg hnpos.le]
      conv_rhs => rw [div_eq_mul_inv]
  rw [htsum] at h
  have hpart : (∑ n ∈ Finset.range 4, Real.log (n : ℝ) * (n : ℝ) ^ (-(3 / 2 : ℝ))) = Real.log 2 * (2 : ℝ) ^ (-(3 / 2 : ℝ)) + Real.log 3 * (3 : ℝ) ^ (-(3 / 2 : ℝ)) := by
    simp [Finset.sum_range_succ]
  rw [hpart] at h
  have hlog2 := log_two_bounds.1
  have hf2 := f0_two_bounds.1
  have ht2 : (0.69 : ℝ) * 0.35 ≤ Real.log 2 * (2 : ℝ) ^ (-(3 / 2 : ℝ)) := mul_le_mul hlog2 hf2 (by norm_num) (by linarith)
  have ht3 := Z1_partial
  have hlog4 : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
    norm_num
  rw [hlog4] at h
  linarith
private lemma f0_four : (4 : ℝ) ^ (-(3 / 2 : ℝ)) = 1 / 8 := by
  have hsq : (4 : ℝ) ^ (1 / 2 : ℝ) = 2 := by
    rw [← Real.sqrt_eq_rpow]
    norm_num
  rw [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 4)]
  have h : (4 : ℝ) ^ (3 / 2 : ℝ) = 8 := by
    rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add (by norm_num : (0 : ℝ) < 4), Real.rpow_one, hsq]
    norm_num
  rw [h]
  norm_num
private lemma log_four_eq : Real.log 4 = 2 * Real.log 2 := by
  rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
  norm_num
private lemma hasDerivAt_f2 (x : ℝ) (hx : 0 < x) : HasDerivAt (fun y : ℝ => (Real.log y) ^ 2 * y ^ (-(3 / 2 : ℝ))) (x ^ (-(5 / 2 : ℝ)) * (Real.log x * (2 - (3 / 2 : ℝ) * Real.log x))) x := by
  have hx0 : x ≠ 0 := ne_of_gt hx
  have hlog := Real.hasDerivAt_log hx0
  have hlog2 : HasDerivAt (fun y : ℝ => (Real.log y) ^ 2) (2 * Real.log x * x⁻¹) x := by
    have h := hlog.pow 2
    convert h using 1
    ring
  have hrpow := Real.hasDerivAt_rpow_const (x := x) (p := -(3 / 2 : ℝ)) (Or.inl hx0)
  have hmul : HasDerivAt (fun y : ℝ => (Real.log y) ^ 2 * y ^ (-(3 / 2 : ℝ)))
      (2 * Real.log x * x⁻¹ * x ^ (-(3 / 2 : ℝ)) + (Real.log x) ^ 2 * (-(3 / 2 : ℝ) * x ^ (-(3 / 2 : ℝ) - 1))) x := hlog2.mul hrpow
  have hpow1 : x ^ (-(5 / 2 : ℝ)) = x⁻¹ * x ^ (-(3 / 2 : ℝ)) := by
    rw [show (-(5 / 2 : ℝ)) = (-1) + (-(3 / 2 : ℝ)) by norm_num, Real.rpow_add hx, Real.rpow_neg_one]
  have hpow2 : x ^ (-(3 / 2 : ℝ) - 1) = x ^ (-(5 / 2 : ℝ)) := by
    congr 1
    norm_num
  have hd : x ^ (-(5 / 2 : ℝ)) * (Real.log x * (2 - (3 / 2 : ℝ) * Real.log x)) = 2 * Real.log x * x⁻¹ * x ^ (-(3 / 2 : ℝ)) + (Real.log x) ^ 2 * (-(3 / 2 : ℝ) * x ^ (-(3 / 2 : ℝ) - 1)) := by
    rw [hpow1, hpow2, hpow1]
    ring
  rw [hd]
  exact hmul
private lemma antitoneOn_f2 : AntitoneOn (fun x : ℝ => (Real.log x) ^ 2 * x ^ (-(3 / 2 : ℝ))) (Set.Ici (4 : ℝ)) := by
  refine antitoneOn_of_hasDerivWithinAt_nonpos
    (f := fun x : ℝ => (Real.log x) ^ 2 * x ^ (-(3 / 2 : ℝ)))
    (f' := fun x : ℝ => x ^ (-(5 / 2 : ℝ)) * (Real.log x * (2 - (3 / 2 : ℝ) * Real.log x)))
    (convex_Ici (4 : ℝ)) ?_ ?_ ?_
  · refine ContinuousOn.mul ?_ ?_
    · refine ContinuousOn.pow ?_ 2
      refine Real.continuousOn_log.mono ?_
      intro x hx
      have hx4 : (4 : ℝ) ≤ x := Set.mem_Ici.mp hx
      simp only [Set.mem_compl_iff, Set.mem_singleton_iff]
      linarith
    · refine ContinuousOn.rpow_const continuousOn_id (fun x hx => Or.inl ?_)
      have hx4 : (4 : ℝ) ≤ x := Set.mem_Ici.mp hx
      exact ne_of_gt (by linarith)
  · intro x hx
    rw [interior_Ici] at hx
    have hxlt : (4 : ℝ) < x := hx
    exact (hasDerivAt_f2 x (by linarith)).hasDerivWithinAt
  · intro x hx
    rw [interior_Ici] at hx
    have hxlt : (4 : ℝ) < x := hx
    have hx4 : (4 : ℝ) ≤ x := le_of_lt hxlt
    have hlogx : Real.log 4 ≤ Real.log x := Real.log_le_log (by norm_num) hx4
    have hlog4 : Real.log 4 = 2 * Real.log 2 := log_four_eq
    have hlog2 : (0.69 : ℝ) ≤ Real.log 2 := by
      linarith [Real.log_two_gt_d9]
    have hxnonneg : 0 ≤ x ^ (-(5 / 2 : ℝ)) := Real.rpow_nonneg (by linarith) _
    have hlogx_nonneg : 0 ≤ Real.log x := by
      rw [hlog4] at hlogx
      linarith
    have hfac : 2 - (3 / 2 : ℝ) * Real.log x ≤ 0 := by
      rw [hlog4] at hlogx
      linarith
    exact mul_nonpos_of_nonneg_of_nonpos hxnonneg (mul_nonpos_of_nonneg_of_nonpos hlogx_nonneg hfac)
private lemma hasDerivAt_F2 (x : ℝ) (hx : 0 < x) : HasDerivAt (fun y : ℝ => (-2 : ℝ) * y ^ (-(1 / 2 : ℝ)) * ((Real.log y) ^ 2 + 4 * Real.log y + 8)) ((Real.log x) ^ 2 * x ^ (-(3 / 2 : ℝ))) x := by
  have hx0 : x ≠ 0 := ne_of_gt hx
  have hrpow := Real.hasDerivAt_rpow_const (x := x) (p := -(1 / 2 : ℝ)) (Or.inl hx0)
  have hlog := Real.hasDerivAt_log hx0
  have hQ : HasDerivAt (fun y : ℝ => (Real.log y) ^ 2 + 4 * Real.log y + 8)
      (2 * Real.log x * x⁻¹ + 4 * x⁻¹) x := by
    have h1 : HasDerivAt (fun y : ℝ => (Real.log y) ^ 2) (2 * Real.log x * x⁻¹) x := by
      have h := hlog.pow 2
      convert h using 1
      ring
    have h2 : HasDerivAt (fun y : ℝ => 4 * Real.log y) (4 * x⁻¹) x := hlog.const_mul 4
    have h3 := (h1.add h2).add_const (8 : ℝ)
    convert h3 using 1
  have hmul : HasDerivAt (fun y : ℝ => (-2 : ℝ) * y ^ (-(1 / 2 : ℝ)) * ((Real.log y) ^ 2 + 4 * Real.log y + 8))
      ((-2 : ℝ) * (-(1 / 2 : ℝ) * x ^ (-(1 / 2 : ℝ) - 1)) * ((Real.log x) ^ 2 + 4 * Real.log x + 8) + (-2 : ℝ) * x ^ (-(1 / 2 : ℝ)) * (2 * Real.log x * x⁻¹ + 4 * x⁻¹)) x := (hrpow.const_mul (-2 : ℝ)).mul hQ
  have hunit : (-2 : ℝ) * (-(1 / 2 : ℝ) * x ^ (-(1 / 2 : ℝ) - 1)) = x ^ (-(3 / 2 : ℝ)) := by
    have h1 : x ^ (-(1 / 2 : ℝ) - 1) = x ^ (-(3 / 2 : ℝ)) := by
      congr 1
      norm_num
    rw [h1]
    ring
  have hpow : x ^ (-(1 / 2 : ℝ)) * x⁻¹ = x ^ (-(3 / 2 : ℝ)) := by
    rw [← Real.rpow_neg_one, ← Real.rpow_add hx]
    congr 1
    norm_num
  have hd : (Real.log x) ^ 2 * x ^ (-(3 / 2 : ℝ)) = (-2 : ℝ) * (-(1 / 2 : ℝ) * x ^ (-(1 / 2 : ℝ) - 1)) * ((Real.log x) ^ 2 + 4 * Real.log x + 8) + (-2 : ℝ) * x ^ (-(1 / 2 : ℝ)) * (2 * Real.log x * x⁻¹ + 4 * x⁻¹) := by
    rw [hunit]
    have hsec : x ^ (-(1 / 2 : ℝ)) * (2 * Real.log x * x⁻¹ + 4 * x⁻¹) = x ^ (-(3 / 2 : ℝ)) * (2 * Real.log x + 4) := by
      have hsplit : x ^ (-(1 / 2 : ℝ)) * (2 * Real.log x * x⁻¹ + 4 * x⁻¹) = (x ^ (-(1 / 2 : ℝ)) * x⁻¹) * (2 * Real.log x + 4) := by ring
      rw [hsplit, hpow]
    rw [show (-2 : ℝ) * x ^ (-(1 / 2 : ℝ)) * (2 * Real.log x * x⁻¹ + 4 * x⁻¹) = -2 * (x ^ (-(1 / 2 : ℝ)) * (2 * Real.log x * x⁻¹ + 4 * x⁻¹)) by ring]
    rw [hsec]
    ring
  rw [hd]
  exact hmul
private lemma tendsto_F2 : Filter.Tendsto (fun x : ℝ => (-2 : ℝ) * x ^ (-(1 / 2 : ℝ)) * ((Real.log x) ^ 2 + 4 * Real.log x + 8)) Filter.atTop (nhds (0 : ℝ)) := by
  have h1 : Filter.Tendsto (fun x : ℝ => Real.log x / x ^ (1 / 4 : ℝ)) Filter.atTop (nhds (0 : ℝ)) := (isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 4)).tendsto_div_nhds_zero
  have h2 : Filter.Tendsto (fun x : ℝ => (Real.log x / x ^ (1 / 4 : ℝ)) ^ 2) Filter.atTop (nhds (0 : ℝ)) := by
    simpa using h1.pow 2
  have h3 : Filter.Tendsto (fun x : ℝ => Real.log x / x ^ (1 / 2 : ℝ)) Filter.atTop (nhds (0 : ℝ)) := (isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).tendsto_div_nhds_zero
  have h4 : Filter.Tendsto (fun x : ℝ => x ^ (-(1 / 2 : ℝ))) Filter.atTop (nhds (0 : ℝ)) := by
    have h := tendsto_rpow_neg_atTop (y := (1 / 2 : ℝ)) (by norm_num)
    simpa using h
  have hsum : Filter.Tendsto
      (fun x : ℝ => (-2 : ℝ) * (Real.log x / x ^ (1 / 4 : ℝ)) ^ 2 + (-8 : ℝ) * (Real.log x / x ^ (1 / 2 : ℝ)) + (-16 : ℝ) * x ^ (-(1 / 2 : ℝ)))
      Filter.atTop (nhds (0 : ℝ)) := by
    have h := ((h2.const_mul (-2 : ℝ)).add (h3.const_mul (-8 : ℝ))).add (h4.const_mul (-16 : ℝ))
    simpa using h
  refine hsum.congr' ?_
  filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with x hx
  have hx4 : 0 < x ^ (1 / 4 : ℝ) := Real.rpow_pos_of_pos hx _
  have hx4sq : (x ^ (1 / 4 : ℝ)) ^ 2 = x ^ (1 / 2 : ℝ) := by
    rw [← Real.rpow_two, ← Real.rpow_mul hx.le]
    norm_num
  have hinv : x ^ (-(1 / 2 : ℝ)) = (x ^ (1 / 2 : ℝ))⁻¹ := Real.rpow_neg hx.le (1 / 2)
  rw [hinv]
  field_simp [hx4.ne', (Real.rpow_pos_of_pos hx (1 / 2 : ℝ)).ne']
  rw [← hx4sq]
  ring
private lemma integral_f2 : ∫ x in Set.Ioi (4 : ℝ), (Real.log x) ^ 2 * x ^ (-(3 / 2 : ℝ)) = (Real.log 4) ^ 2 + 4 * Real.log 4 + 8 := by
  have h := MeasureTheory.integral_Ioi_of_hasDerivAt_of_nonneg'
    (g := fun x : ℝ => (-2 : ℝ) * x ^ (-(1 / 2 : ℝ)) * ((Real.log x) ^ 2 + 4 * Real.log x + 8))
    (g' := fun x : ℝ => (Real.log x) ^ 2 * x ^ (-(3 / 2 : ℝ)))
    (a := 4) (l := 0)
    (fun x hx => by
      have hx4 : (4 : ℝ) ≤ x := hx
      exact hasDerivAt_F2 x (by linarith))
    (fun x hx => by
      have hx4 : (4 : ℝ) < x := Set.mem_Ioi.mp hx
      have hlogx : 0 ≤ Real.log x := Real.log_nonneg (by linarith)
      exact mul_nonneg (pow_nonneg hlogx 2) (Real.rpow_nonneg (by linarith) _))
    tendsto_F2
  rw [h]
  have h4 : (4 : ℝ) ^ (-(1 / 2 : ℝ)) = 1 / 2 := by
    rw [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 4), ← Real.sqrt_eq_rpow]
    norm_num
  rw [h4]
  ring
private lemma integrable_f2 : MeasureTheory.IntegrableOn (fun x : ℝ => (Real.log x) ^ 2 * x ^ (-(3 / 2 : ℝ))) (Set.Ioi (4 : ℝ)) := by
  have hderiv : ∀ x ∈ Set.Ici (4 : ℝ), HasDerivAt (fun y : ℝ => (-2 : ℝ) * y ^ (-(1 / 2 : ℝ)) * ((Real.log y) ^ 2 + 4 * Real.log y + 8))
        ((Real.log x) ^ 2 * x ^ (-(3 / 2 : ℝ))) x := by
    intro x hx
    have hx4 : (4 : ℝ) ≤ x := hx
    exact hasDerivAt_F2 x (by linarith)
  exact MeasureTheory.integrableOn_Ioi_deriv_of_nonneg' hderiv
    (fun x hx => by
      have hx4 : (4 : ℝ) < x := Set.mem_Ioi.mp hx
      have hlogx : 0 ≤ Real.log x := Real.log_nonneg (by linarith)
      exact mul_nonneg (pow_nonneg hlogx 2) (Real.rpow_nonneg (by linarith) _))
    tendsto_F2
private lemma nonneg_f2 : ∀ t ∈ Set.Ioi (4 : ℝ), 0 ≤ (Real.log t) ^ 2 * t ^ (-(3 / 2 : ℝ)) := by
  intro t ht
  have ht4 : (4 : ℝ) < t := Set.mem_Ioi.mp ht
  have hlogt : 0 ≤ Real.log t := Real.log_nonneg (by linarith)
  exact mul_nonneg (pow_nonneg hlogt 2) (Real.rpow_nonneg (by linarith) _)
private lemma Z2_upper : (∑' n : ℕ, (Real.log n) ^ 2 / (n : ℝ) ^ (3 / 2 : ℝ)) ≤ 16.3 := by
  have h := sum_le_partial_add_integral (fun x : ℝ => (Real.log x) ^ 2 * x ^ (-(3 / 2 : ℝ))) 4
    antitoneOn_f2 integrable_f2 nonneg_f2
  rw [show ((4 : ℕ) : ℝ) = (4 : ℝ) by norm_num] at h
  rw [integral_f2] at h
  have htsum : (∑' n : ℕ, (Real.log (n : ℝ)) ^ 2 * (n : ℝ) ^ (-(3 / 2 : ℝ))) = ∑' n : ℕ, (Real.log (n : ℝ)) ^ 2 / (n : ℝ) ^ (3 / 2 : ℝ) := by
    apply tsum_congr
    intro n
    by_cases hn : n = 0
    · subst n
      simp
    · have hnpos : (0 : ℝ) < n := by positivity
      rw [Real.rpow_neg hnpos.le]
      conv_rhs => rw [div_eq_mul_inv]
  rw [htsum] at h
  have hpart : (∑ n ∈ Finset.range 5, (Real.log (n : ℝ)) ^ 2 * (n : ℝ) ^ (-(3 / 2 : ℝ))) = (Real.log 2) ^ 2 * (2 : ℝ) ^ (-(3 / 2 : ℝ)) + (Real.log 3) ^ 2 * (3 : ℝ) ^ (-(3 / 2 : ℝ)) + (Real.log 4) ^ 2 * (4 : ℝ) ^ (-(3 / 2 : ℝ)) := by
    simp [Finset.sum_range_succ]
  rw [hpart] at h
  have hl2 := log_two_bounds
  have hl3 := log_three_bounds
  have hf2 := f0_two_bounds.2
  have hf3 := f0_three_bounds.2
  have hf4 := f0_four
  have hl4 : Real.log 4 ≤ 1.40 := by
    rw [log_four_eq]
    linarith [hl2.2]
  have hl4_nonneg : 0 ≤ Real.log 4 := by
    have := hl2.1
    rw [log_four_eq]
    linarith
  have hl2_nonneg : 0 ≤ Real.log 2 := by linarith [hl2.1]
  have hl3_nonneg : 0 ≤ Real.log 3 := by linarith [hl3.1]
  have hsq2 : (Real.log 2) ^ 2 ≤ 0.49 := by nlinarith [hl2.1, hl2.2]
  have hsq3 : (Real.log 3) ^ 2 ≤ 1.44 := by nlinarith [hl3.1, hl3.2]
  have hsq4 : (Real.log 4) ^ 2 ≤ 1.96 := by nlinarith [hl4_nonneg, hl4]
  have ht2 : (Real.log 2) ^ 2 * (2 : ℝ) ^ (-(3 / 2 : ℝ)) ≤ 0.49 * 0.36 := mul_le_mul hsq2 hf2 (Real.rpow_nonneg (by norm_num) _) (by norm_num)
  have ht3 : (Real.log 3) ^ 2 * (3 : ℝ) ^ (-(3 / 2 : ℝ)) ≤ 1.44 * 0.20 := mul_le_mul hsq3 hf3 (Real.rpow_nonneg (by norm_num) _) (by norm_num)
  have ht4 : (Real.log 4) ^ 2 * (4 : ℝ) ^ (-(3 / 2 : ℝ)) ≤ 1.96 * (1 / 8) := by
    rw [hf4]
    exact mul_le_mul hsq4 (le_refl (1 / 8)) (by norm_num) (by norm_num)
  have hint : (Real.log 4) ^ 2 + 4 * Real.log 4 + 8 ≤ 1.96 + 4 * 1.40 + 8 := by
    nlinarith [hsq4, hl4]
  linarith
private lemma LSeries_one_eq_Z0_F6104 : LSeries (1 : ℕ → ℂ) ((3 / 2 : ℝ) : ℂ) = Complex.ofReal (∑' n : ℕ, (1 : ℝ) / (n : ℝ) ^ (3 / 2 : ℝ)) := by
  have h := LSeries_ofReal_eq_ofReal_tsum (f := fun _ : ℕ => (1 : ℝ)) (r := (3 / 2 : ℝ)) (by norm_num)
  have h' : LSeries (fun n : ℕ => ((1 : ℝ) : ℂ)) ((3 / 2 : ℝ) : ℂ) = LSeries (1 : ℕ → ℂ) ((3 / 2 : ℝ) : ℂ) := by
    apply LSeries_congr
    intro n hn
    simp
  rw [← h']
  exact h
private lemma LSeries_logMul_one_eq_Z1_F6104 : LSeries (LSeries.logMul (1 : ℕ → ℂ)) ((3 / 2 : ℝ) : ℂ) = Complex.ofReal (∑' n : ℕ, Real.log n / (n : ℝ) ^ (3 / 2 : ℝ)) := by
  have hcongr : LSeries (LSeries.logMul (1 : ℕ → ℂ)) ((3 / 2 : ℝ) : ℂ) = LSeries (fun n : ℕ => ((Real.log n : ℝ) : ℂ)) ((3 / 2 : ℝ) : ℂ) := by
    apply LSeries_congr
    intro n hn
    simp only [LSeries.logMul, Pi.one_apply, mul_one]
    exact (Complex.natCast_log (n := n)).symm
  rw [hcongr]
  exact LSeries_ofReal_eq_ofReal_tsum (f := fun n : ℕ => Real.log n) (r := (3 / 2 : ℝ)) (by norm_num)
private lemma LSeries_logMul_logMul_one_eq_Z2_F6104 : LSeries (LSeries.logMul (LSeries.logMul (1 : ℕ → ℂ))) ((3 / 2 : ℝ) : ℂ) = Complex.ofReal (∑' n : ℕ, (Real.log n) ^ 2 / (n : ℝ) ^ (3 / 2 : ℝ)) := by
  have hcongr : LSeries (LSeries.logMul (LSeries.logMul (1 : ℕ → ℂ))) ((3 / 2 : ℝ) : ℂ) = LSeries (fun n : ℕ => (((Real.log n) ^ 2 : ℝ) : ℂ)) ((3 / 2 : ℝ) : ℂ) := by
    apply LSeries_congr
    intro n hn
    simp only [LSeries.logMul, Pi.one_apply, mul_one]
    rw [← Complex.natCast_log (n := n)]
    push_cast
    ring
  rw [hcongr]
  exact LSeries_ofReal_eq_ofReal_tsum (f := fun n : ℕ => (Real.log n) ^ 2) (r := (3 / 2 : ℝ)) (by norm_num)
private lemma LSeries_logMul_vonMangoldt_eq_T_F6104 : LSeries (LSeries.logMul (fun n : ℕ => ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ))) ((3 / 2 : ℝ) : ℂ) = Complex.ofReal (∑' n : ℕ, ArithmeticFunction.vonMangoldt n * Real.log n / (n : ℝ) ^ (3 / 2 : ℝ)) := by
  have hcongr : LSeries (LSeries.logMul (fun n : ℕ => ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ))) ((3 / 2 : ℝ) : ℂ) = LSeries (fun n : ℕ => ((ArithmeticFunction.vonMangoldt n * Real.log n : ℝ) : ℂ)) ((3 / 2 : ℝ) : ℂ) := by
    apply LSeries_congr
    intro n hn
    simp only [LSeries.logMul]
    rw [← Complex.natCast_log (n := n)]
    push_cast
    ring
  rw [hcongr]
  exact LSeries_ofReal_eq_ofReal_tsum (f := fun n : ℕ => ArithmeticFunction.vonMangoldt n * Real.log n)
    (r := (3 / 2 : ℝ)) (by norm_num)
private lemma lipschitz_T_formula_F6104 : (∑' n : ℕ, ArithmeticFunction.vonMangoldt n * Real.log n / (n : ℝ) ^ (3 / 2 : ℝ)) = (((∑' n : ℕ, (Real.log n) ^ 2 / (n : ℝ) ^ (3 / 2 : ℝ)) * (∑' n : ℕ, (1 : ℝ) / (n : ℝ) ^ (3 / 2 : ℝ)) - (∑' n : ℕ, Real.log n / (n : ℝ) ^ (3 / 2 : ℝ)) ^ 2) / (∑' n : ℕ, (1 : ℝ) / (n : ℝ) ^ (3 / 2 : ℝ)) ^ 2) := by
  set Z0 : ℝ := ∑' n : ℕ, (1 : ℝ) / (n : ℝ) ^ (3 / 2 : ℝ) with hZ0_def
  set Z1 : ℝ := ∑' n : ℕ, Real.log n / (n : ℝ) ^ (3 / 2 : ℝ) with hZ1_def
  set Z2 : ℝ := ∑' n : ℕ, (Real.log n) ^ 2 / (n : ℝ) ^ (3 / 2 : ℝ) with hZ2_def
  set T : ℝ := ∑' n : ℕ, ArithmeticFunction.vonMangoldt n * Real.log n / (n : ℝ) ^ (3 / 2 : ℝ) with hT_def
  set s : ℂ := ((3 / 2 : ℝ) : ℂ) with hs_def
  have hs_re : s.re = 3 / 2 := by simp [s]
  have h1 : (1 : ℝ) < s.re := by rw [hs_re]; norm_num
  let u : ℕ → ℂ := 1
  let lam : ℕ → ℂ := fun n : ℕ => ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ)
  have hZ0c : LSeries u s = (Z0 : ℂ) := by
    simpa [u, s, hZ0_def] using LSeries_one_eq_Z0_F6104
  have hZ1c : LSeries (LSeries.logMul u) s = (Z1 : ℂ) := by
    simpa [u, s, hZ1_def] using LSeries_logMul_one_eq_Z1_F6104
  have hZ2c : LSeries (LSeries.logMul (LSeries.logMul u)) s = (Z2 : ℂ) := by
    simpa [u, s, hZ2_def] using LSeries_logMul_logMul_one_eq_Z2_F6104
  have hTc : LSeries (LSeries.logMul lam) s = (T : ℂ) := by
    simpa [lam, s, hT_def] using LSeries_logMul_vonMangoldt_eq_T_F6104
  have hU_open : IsOpen {z : ℂ | (1 : ℝ) < z.re} := isOpen_lt continuous_const continuous_re
  have hsU : s ∈ {z : ℂ | (1 : ℝ) < z.re} := h1
  have hζ_eq : riemannZeta =ᶠ[nhds s] LSeries u := by
    refine Filter.eventually_of_mem (hU_open.mem_nhds hsU) ?_
    intro z hz
    exact (LSeries_one_eq_riemannZeta hz).symm
  have hconv_u : LSeries.abscissaOfAbsConv u < s.re := by
    rw [show u = 1 from rfl, LSeries.abscissaOfAbsConv_one]
    exact_mod_cast h1
  have hζ_hasDeriv : HasDerivAt riemannZeta (- LSeries (LSeries.logMul u) s) s := (LSeries_hasDerivAt hconv_u).congr_of_eventuallyEq hζ_eq
  have hζ_hasDeriv_Z : HasDerivAt riemannZeta (-(Z1 : ℂ)) s := by
    simpa [hZ1c] using hζ_hasDeriv
  have hζderiv : deriv riemannZeta s = -(Z1 : ℂ) := hζ_hasDeriv_Z.deriv
  have hζ_val : riemannZeta s = (Z0 : ℂ) := by
    rw [← LSeries_one_eq_riemannZeta h1]
    exact hZ0c
  have hconv_lu : LSeries.abscissaOfAbsConv (LSeries.logMul u) < s.re := by
    rw [LSeries.abscissaOfAbsConv_logMul, show u = 1 from rfl, LSeries.abscissaOfAbsConv_one]
    exact_mod_cast h1
  have hLlogu_deriv : HasDerivAt (LSeries (LSeries.logMul u))
      (- LSeries (LSeries.logMul (LSeries.logMul u)) s) s := LSeries_hasDerivAt hconv_lu
  have hneg_deriv : HasDerivAt (fun z : ℂ => - LSeries (LSeries.logMul u) z)
      (LSeries (LSeries.logMul (LSeries.logMul u)) s) s := by
    have h : HasDerivAt (fun z : ℂ => - LSeries (LSeries.logMul u) z)
        (-(- LSeries (LSeries.logMul (LSeries.logMul u)) s)) s := hLlogu_deriv.neg
    simpa using h
  have hderivζ_eq : deriv riemannZeta =ᶠ[nhds s] fun z : ℂ => - LSeries (LSeries.logMul u) z := by
    refine Filter.eventually_of_mem (hU_open.mem_nhds hsU) ?_
    intro z hz
    have hzf : riemannZeta =ᶠ[nhds z] LSeries u := by
      refine Filter.eventually_of_mem (hU_open.mem_nhds hz) ?_
      intro w hw
      exact (LSeries_one_eq_riemannZeta hw).symm
    rw [hzf.deriv_eq]
    have hconv_z : LSeries.abscissaOfAbsConv u < z.re := by
      rw [show u = 1 from rfl, LSeries.abscissaOfAbsConv_one]
      exact_mod_cast hz
    exact LSeries_deriv hconv_z
  have hderivζ_hasDeriv : HasDerivAt (deriv riemannZeta)
      (LSeries (LSeries.logMul (LSeries.logMul u)) s) s := hneg_deriv.congr_of_eventuallyEq hderivζ_eq
  have hderivζ_hasDeriv_Z : HasDerivAt (deriv riemannZeta) (Z2 : ℂ) s := by
    simpa [hZ2c] using hderivζ_hasDeriv
  have hζne : riemannZeta s ≠ 0 := riemannZeta_ne_zero_of_one_lt_re h1
  have hqdiv := (hderivζ_hasDeriv_Z.neg).div hζ_hasDeriv_Z hζne
  have hq_hasDeriv : HasDerivAt (fun z : ℂ => - deriv riemannZeta z / riemannZeta z)
      ((-(Z2 : ℂ) * (Z0 : ℂ) - (Z1 : ℂ) * (-(Z1 : ℂ))) / (Z0 : ℂ) ^ 2) s := by
    convert hqdiv using 1
    simp only [Pi.neg_apply]
    rw [hζ_val, hζderiv]
    ring
  have hlam_eq : LSeries lam =ᶠ[nhds s] fun z : ℂ => - deriv riemannZeta z / riemannZeta z := by
    refine Filter.eventually_of_mem (hU_open.mem_nhds hsU) ?_
    intro z hz
    exact ArithmeticFunction.LSeries_vonMangoldt_eq_deriv_riemannZeta_div hz
  have hconv_lam : LSeries.abscissaOfAbsConv lam < s.re := by
    change LSeries.abscissaOfAbsConv (fun n : ℕ => ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ)) < s.re
    apply lt_of_le_of_lt vonMangoldt_abscissa_le_one_F6104
    exact_mod_cast (show (1 : ℝ) < s.re by rw [hs_re]; norm_num)
  have hLlam_deriv : deriv (LSeries lam) s = - LSeries (LSeries.logMul lam) s := LSeries_deriv hconv_lam
  have hTcomplex : LSeries (LSeries.logMul lam) s = ((Z2 : ℂ) * (Z0 : ℂ) - (Z1 : ℂ) ^ 2) / (Z0 : ℂ) ^ 2 := by
    have hlin : - LSeries (LSeries.logMul lam) s = ((-(Z2 : ℂ) * (Z0 : ℂ) - (Z1 : ℂ) * (-(Z1 : ℂ))) / (Z0 : ℂ) ^ 2) := by
      rw [← hLlam_deriv, hlam_eq.deriv_eq, hq_hasDeriv.deriv]
    have h2 : (-(Z2 : ℂ) * (Z0 : ℂ) - (Z1 : ℂ) * (-(Z1 : ℂ))) = -(Z2 * Z0 - Z1 ^ 2 : ℝ) := by
      push_cast
      ring
    rw [h2] at hlin
    have h3 : - LSeries (LSeries.logMul lam) s = -(((Z2 * Z0 - Z1 ^ 2 : ℝ) : ℂ) / (Z0 : ℂ) ^ 2) := by
      rw [hlin, neg_div]
    rw [← neg_neg (LSeries (LSeries.logMul lam) s)]
    rw [h3]
    push_cast
    ring
  have hZ0pos : 0 < Z0 := lt_of_lt_of_le (by norm_num) Z0_lower
  have hZ0ne : Z0 ≠ 0 := ne_of_gt hZ0pos
  have hTreal : T = (Z2 * Z0 - Z1 ^ 2) / Z0 ^ 2 := by
    have h := hTc.symm.trans hTcomplex
    have hRHS : ((Z2 : ℂ) * (Z0 : ℂ) - (Z1 : ℂ) ^ 2) / (Z0 : ℂ) ^ 2 = (((Z2 * Z0 - Z1 ^ 2) / Z0 ^ 2 : ℝ) : ℂ) := by
      push_cast
      field_simp [hZ0ne]
    rw [hRHS] at h
    exact Complex.ofReal_inj.mp h
  exact hTreal
private lemma Z2_nonneg_F6104 : 0 ≤ ∑' n : ℕ, (Real.log n) ^ 2 / (n : ℝ) ^ (3 / 2 : ℝ) := by
  apply tsum_nonneg
  intro n
  exact div_nonneg (sq_nonneg _) (Real.rpow_nonneg (Nat.cast_nonneg n) _)
private lemma T_le_five_F6104 : (∑' n : ℕ, ArithmeticFunction.vonMangoldt n * Real.log n / (n : ℝ) ^ (3 / 2 : ℝ)) ≤ 5 := by
  rw [lipschitz_T_formula_F6104]
  set Z0 : ℝ := ∑' n : ℕ, (1 : ℝ) / (n : ℝ) ^ (3 / 2 : ℝ) with hZ0_def
  set Z1 : ℝ := ∑' n : ℕ, Real.log n / (n : ℝ) ^ (3 / 2 : ℝ) with hZ1_def
  set Z2 : ℝ := ∑' n : ℕ, (Real.log n) ^ 2 / (n : ℝ) ^ (3 / 2 : ℝ) with hZ2_def
  have h0l : (2.54 : ℝ) ≤ Z0 := by simpa [hZ0_def] using Z0_lower
  have h0u : Z0 ≤ 2.7 := by simpa [hZ0_def] using Z0_upper
  have h1l : (3.81 : ℝ) ≤ Z1 := by simpa [hZ1_def] using Z1_lower
  have h2u : Z2 ≤ 16.3 := by simpa [hZ2_def] using Z2_upper
  have h2nn : 0 ≤ Z2 := by simpa [hZ2_def] using Z2_nonneg_F6104
  have hZ0pos : 0 < Z0 := by linarith
  have hZ0ne : Z0 ≠ 0 := ne_of_gt hZ0pos
  have h2div : Z2 / Z0 ≤ 16.3 / 2.54 := div_le_div₀ (by norm_num) h2u (by norm_num) h0l
  have h1div : (3.81 / 2.7 : ℝ) ≤ Z1 / Z0 := div_le_div₀ (by linarith) h1l hZ0pos h0u
  have h1nonneg : (0 : ℝ) ≤ 3.81 / 2.7 := by norm_num
  have hsq : (3.81 / 2.7 : ℝ) ^ 2 ≤ (Z1 / Z0) ^ 2 := pow_le_pow_left₀ h1nonneg h1div 2
  have hrewrite : (Z2 * Z0 - Z1 ^ 2) / Z0 ^ 2 = Z2 / Z0 - (Z1 / Z0) ^ 2 := by
    field_simp [hZ0ne]
  rw [hrewrite]
  have hnum : (16.3 / 2.54 : ℝ) - (3.81 / 2.7) ^ 2 ≤ 5 := by norm_num
  linarith
private theorem logDeriv_zeta_left_short_L_lipschitz_F6104 (t₁ t₂ : ℝ) : ‖LSeries (fun n : ℕ => ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ)) ((3 / 2 : ℂ) - t₁ * I) - LSeries (fun n : ℕ => ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ)) ((3 / 2 : ℂ) - t₂ * I)‖ ≤ 5 * |t₁ - t₂| := by
  let f : ℕ → ℂ := fun n => ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ)
  have hb : (∑' n : ℕ, ArithmeticFunction.vonMangoldt n * Real.log n / (n : ℝ) ^ (3 / 2 : ℝ)) ≤ 5 := by
    exact T_le_five_F6104
  have hnorm : ∀ t : ℝ, ‖I * LSeries (LSeries.logMul f) ((3 / 2 : ℂ) - t * I)‖ ≤ 5 := by
    intro t
    exact (vonMangoldt_vertical_deriv_norm_le_F6104 t).trans hb
  have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := fun t : ℝ => LSeries f ((3 / 2 : ℂ) - t * I))
    (f' := fun t => I * LSeries (LSeries.logMul f) ((3 / 2 : ℂ) - t * I))
    (s := Set.univ) (C := 5)
    (fun t _ => (vonMangoldt_vertical_hasDerivAt_F6104 t).hasDerivWithinAt)
    (fun t _ => hnorm t)
    convex_univ (Set.mem_univ t₂) (Set.mem_univ t₁)
  simpa [f, Real.norm_eq_abs] using h
private lemma norm_z_ge_F6104 (t : ℝ) : (3 / 2 : ℝ) ≤ ‖(3 / 2 : ℂ) - t * I‖ := by
  have h := Complex.abs_re_le_norm ((3 / 2 : ℂ) - t * I)
  have hre : ((3 / 2 : ℂ) - t * I).re = 3 / 2 := by simp
  rw [hre, abs_of_pos (by norm_num : (0 : ℝ) < 3 / 2)] at h
  exact h
private lemma norm_cos_sq_ge_half_F6104 (t : ℝ) : (1 / 2 : ℝ) ≤ ‖Complex.cos ((π : ℂ) * ((3 / 2 : ℂ) - t * I) / 2)‖ ^ 2 := by
  have harg : (π : ℂ) * ((3 / 2 : ℂ) - t * I) / 2 = ((3 * π / 4 : ℝ) : ℂ) + ((- (π * t / 2) : ℝ) : ℂ) * I := by
    push_cast
    ring
  rw [harg]
  have hre : (Complex.cos (((3 * π / 4 : ℝ) : ℂ) + ((-(π * t / 2) : ℝ) : ℂ) * I)).re = Real.cos (3 * π / 4) * Real.cosh (-(π * t / 2)) := by
    rw [Complex.cos_add, Complex.cos_mul_I, Complex.sin_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, ← Complex.ofReal_cosh, ← Complex.ofReal_sinh]
    simp only [Complex.sub_re, Complex.mul_re, Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im, mul_zero, mul_one, sub_zero, zero_mul, sub_self]
  have hcos : Real.cos (3 * π / 4) = -(Real.sqrt 2 / 2) := by
    have h1 : (3 * π / 4 : ℝ) = π - π / 4 := by ring
    rw [h1, Real.cos_pi_sub, Real.cos_pi_div_four]
  have hcosh : 1 ≤ Real.cosh (-(π * t / 2)) := Real.one_le_cosh _
  have habs : Real.sqrt 2 / 2 ≤ ‖Complex.cos (((3 * π / 4 : ℝ) : ℂ) + ((-(π * t / 2) : ℝ) : ℂ) * I)‖ := by
    calc Real.sqrt 2 / 2
        = (Real.sqrt 2 / 2) * 1 := (mul_one _).symm
      _ ≤ (Real.sqrt 2 / 2) * Real.cosh (-(π * t / 2)) := by
          gcongr
      _ = |Real.cos (3 * π / 4) * Real.cosh (-(π * t / 2))| := by
          rw [hcos, abs_mul, abs_neg, abs_of_nonneg (by positivity), abs_of_nonneg (by linarith)]
      _ = |(Complex.cos (((3 * π / 4 : ℝ) : ℂ) + ((-(π * t / 2) : ℝ) : ℂ) * I)).re| := by
          rw [hre]
      _ ≤ ‖Complex.cos (((3 * π / 4 : ℝ) : ℂ) + ((-(π * t / 2) : ℝ) : ℂ) * I)‖ := Complex.abs_re_le_norm _
  have hsq : (Real.sqrt 2 / 2) ^ 2 = 1 / 2 := by
    rw [div_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  nlinarith [Real.sqrt_nonneg 2, norm_nonneg (Complex.cos (((3 * π / 4 : ℝ) : ℂ) + ((-(π * t / 2) : ℝ) : ℂ) * I))]
private theorem logDeriv_zeta_left_short_elem_lipschitz_F6104 (t₁ t₂ : ℝ) : ‖(Complex.log (2 * (π : ℂ)) - Complex.log ((3 / 2 : ℂ) - t₁ * I) + 1 / (2 * ((3 / 2 : ℂ) - t₁ * I)) + (π : ℂ) / 2 * Complex.tan ((π : ℂ) * ((3 / 2 : ℂ) - t₁ * I) / 2)) - (Complex.log (2 * (π : ℂ)) - Complex.log ((3 / 2 : ℂ) - t₂ * I) + 1 / (2 * ((3 / 2 : ℂ) - t₂ * I)) + (π : ℂ) / 2 * Complex.tan ((π : ℂ) * ((3 / 2 : ℂ) - t₂ * I) / 2))‖ ≤ 6 * |t₁ - t₂| := by
  let g : ℝ → ℂ := fun t =>
    Complex.log (2 * (π : ℂ)) - Complex.log ((3 / 2 : ℂ) - t * I)
      + 1 / (2 * ((3 / 2 : ℂ) - t * I))
      + (π : ℂ) / 2 * Complex.tan ((π : ℂ) * ((3 / 2 : ℂ) - t * I) / 2)
  have hderiv : ∀ t : ℝ, HasDerivAt g
      (I / ((3 / 2 : ℂ) - t * I) + I / (2 * ((3 / 2 : ℂ) - t * I) ^ 2) - (π : ℂ) ^ 2 / 4 * I / Complex.cos ((π : ℂ) * ((3 / 2 : ℂ) - t * I) / 2) ^ 2) t := by
    intro t
    set z : ℂ := (3 / 2 : ℂ) - t * I with hz_def
    have hz_ne : z ≠ 0 := by
      intro h0
      have hge := norm_z_ge_F6104 t
      rw [← hz_def, h0, norm_zero] at hge
      norm_num at hge
    have hz_slit : z ∈ Complex.slitPlane := by
      left
      rw [hz_def]
      simp
    have hcos_ne : Complex.cos ((π : ℂ) * z / 2) ≠ 0 := by
      intro h0
      have hge := norm_cos_sq_ge_half_F6104 t
      rw [← hz_def, h0, norm_zero] at hge
      norm_num at hge
    have hz_d : HasDerivAt (fun s : ℝ => (3 / 2 : ℂ) - (s : ℂ) * I) (-I) t := by
      have h1 : HasDerivAt (fun s : ℝ => (s : ℂ)) 1 t := Complex.ofRealCLM.hasDerivAt
      have h2 : HasDerivAt (fun s : ℝ => (s : ℂ) * I) (1 * I) t := h1.mul_const I
      have h3 : HasDerivAt (fun s : ℝ => (3 / 2 : ℂ) - (s : ℂ) * I) (0 - 1 * I) t := (hasDerivAt_const t (3 / 2 : ℂ)).sub h2
      convert h3 using 1
      ring
    have hlog_d : HasDerivAt (fun s : ℝ => Complex.log ((3 / 2 : ℂ) - (s : ℂ) * I))
        ((-I) / z) t := by
      have h : HasDerivAt (fun s : ℝ => Complex.log ((3 / 2 : ℂ) - (s : ℂ) * I))
          ((-I) • z⁻¹) t := by
        simpa [Function.comp_def] using (Complex.hasDerivAt_log hz_slit).scomp t hz_d
      convert h using 1
      rw [smul_eq_mul]
      ring
    have hinv_d : HasDerivAt (fun s : ℝ => (1 : ℂ) / (2 * ((3 / 2 : ℂ) - (s : ℂ) * I)))
        (I / (2 * z ^ 2)) t := by
      have h2z : HasDerivAt (fun s : ℝ => 2 * ((3 / 2 : ℂ) - (s : ℂ) * I)) (2 * (-I)) t := hz_d.const_mul 2
      have h2z_ne : 2 * z ≠ 0 := mul_ne_zero (by norm_num) hz_ne
      have h := h2z.inv h2z_ne
      have heq : (fun s : ℝ => (1 : ℂ) / (2 * ((3 / 2 : ℂ) - (s : ℂ) * I))) = (fun s : ℝ => (2 * ((3 / 2 : ℂ) - (s : ℂ) * I))⁻¹) := by
        ext s; simp [one_div]
      rw [heq]
      convert h using 1
      rw [← hz_def]
      field_simp [hz_ne]
    have htan_d : HasDerivAt (fun s : ℝ => (π : ℂ) / 2 * Complex.tan ((π : ℂ) * ((3 / 2 : ℂ) - (s : ℂ) * I) / 2))
        (-((π : ℂ) ^ 2 / 4 * I / Complex.cos ((π : ℂ) * z / 2) ^ 2)) t := by
      have harg_d : HasDerivAt (fun s : ℝ => (π : ℂ) * ((3 / 2 : ℂ) - (s : ℂ) * I) / 2)
          ((π : ℂ) * (-I) / 2) t := (hz_d.const_mul (π : ℂ)).div_const 2
      have hsin_d : HasDerivAt (fun s : ℝ => Complex.sin ((π : ℂ) * ((3 / 2 : ℂ) - (s : ℂ) * I) / 2))
          (((π : ℂ) * (-I) / 2) • Complex.cos ((π : ℂ) * z / 2)) t := by
        simpa [Function.comp_def] using (Complex.hasDerivAt_sin ((π : ℂ) * z / 2)).scomp t harg_d
      have hcos_d : HasDerivAt (fun s : ℝ => Complex.cos ((π : ℂ) * ((3 / 2 : ℂ) - (s : ℂ) * I) / 2))
          (((π : ℂ) * (-I) / 2) • -Complex.sin ((π : ℂ) * z / 2)) t := by
        simpa [Function.comp_def] using (Complex.hasDerivAt_cos ((π : ℂ) * z / 2)).scomp t harg_d
      have hdiv_d := hsin_d.div hcos_d hcos_ne
      have hmul_d := hdiv_d.const_mul ((π : ℂ) / 2)
      have heq : (fun s : ℝ => (π : ℂ) / 2 * Complex.tan ((π : ℂ) * ((3 / 2 : ℂ) - (s : ℂ) * I) / 2)) = (fun s : ℝ => (π : ℂ) / 2 * (Complex.sin ((π : ℂ) * ((3 / 2 : ℂ) - (s : ℂ) * I) / 2) / Complex.cos ((π : ℂ) * ((3 / 2 : ℂ) - (s : ℂ) * I) / 2))) := by
        ext s; rw [Complex.tan_eq_sin_div_cos]
      rw [heq]
      convert hmul_d using 1
      rw [← hz_def]
      simp only [smul_eq_mul]
      have hsc := Complex.cos_sq_add_sin_sq ((π : ℂ) * z / 2)
      field_simp [hcos_ne]
      linear_combination (4 : ℂ) * hsc
    have hcomb := (((hasDerivAt_const t (Complex.log (2 * (π : ℂ)))).sub hlog_d).add hinv_d).add htan_d
    convert hcomb using 1
    ring
  have hnorm_deriv : ∀ t : ℝ, ‖I / ((3 / 2 : ℂ) - t * I)
        + I / (2 * ((3 / 2 : ℂ) - t * I) ^ 2)
        - (π : ℂ) ^ 2 / 4 * I / Complex.cos ((π : ℂ) * ((3 / 2 : ℂ) - t * I) / 2) ^ 2‖ ≤ 6 := by
    intro t
    have hz := norm_z_ge_F6104 t
    have hcos := norm_cos_sq_ge_half_F6104 t
    have h1 : ‖I / ((3 / 2 : ℂ) - t * I)‖ ≤ 2 / 3 := by
      rw [norm_div, Complex.norm_I]
      rw [div_le_div_iff₀ (by linarith) (by norm_num)]
      linarith
    have h2 : ‖I / (2 * ((3 / 2 : ℂ) - t * I) ^ 2)‖ ≤ 2 / 9 := by
      rw [norm_div, Complex.norm_I, norm_mul, norm_pow, show ‖(2 : ℂ)‖ = 2 by norm_num]
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      nlinarith
    have h3 : ‖(π : ℂ) ^ 2 / 4 * I / Complex.cos ((π : ℂ) * ((3 / 2 : ℂ) - t * I) / 2) ^ 2‖ ≤ 5 := by
      rw [norm_div, norm_mul, norm_div, norm_pow, Complex.norm_I, Complex.norm_real, Real.norm_eq_abs, abs_of_pos Real.pi_pos, show ‖(4 : ℂ)‖ = 4 by norm_num, mul_one, norm_pow]
      have hpi : Real.pi < 3.15 := Real.pi_lt_d2
      rw [div_le_iff₀ (by linarith)]
      nlinarith [Real.pi_pos]
    have htri1 := norm_sub_le
      (I / ((3 / 2 : ℂ) - t * I) + I / (2 * ((3 / 2 : ℂ) - t * I) ^ 2))
      ((π : ℂ) ^ 2 / 4 * I / Complex.cos ((π : ℂ) * ((3 / 2 : ℂ) - t * I) / 2) ^ 2)
    have htri2 := norm_add_le
      (I / ((3 / 2 : ℂ) - t * I))
      (I / (2 * ((3 / 2 : ℂ) - t * I) ^ 2))
    linarith
  have hlip := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f := g)
    (f' := fun t => I / ((3 / 2 : ℂ) - t * I) + I / (2 * ((3 / 2 : ℂ) - t * I) ^ 2) - (π : ℂ) ^ 2 / 4 * I / Complex.cos ((π : ℂ) * ((3 / 2 : ℂ) - t * I) / 2) ^ 2)
    (s := Set.univ) (C := 6)
    (fun t _ => (hderiv t).hasDerivWithinAt)
    (fun t _ => hnorm_deriv t)
    convex_univ (Set.mem_univ t₂) (Set.mem_univ t₁)
  simpa [g, Real.norm_eq_abs] using hlip
private lemma tan_three_halves_F6104 (t : ℝ) : Complex.tan ((π : ℂ) * ((3 / 2 : ℂ) - t * I) / 2) = (-1 - (Real.sinh (π * t) : ℂ) * I) / (Real.cosh (π * t) : ℂ) := by
  let v : ℝ := π * t / 2
  let a : ℂ := (Real.sqrt 2 / 2 : ℝ)
  let c : ℂ := Real.cosh v
  let s : ℂ := Real.sinh v
  have harg : (π : ℂ) * ((3 / 2 : ℂ) - t * I) / 2 = ((3 * π / 4 : ℝ) : ℂ) - (v : ℂ) * I := by
    dsimp [v]
    push_cast
    ring
  have hcosx : Real.cos (3 * π / 4) = -(Real.sqrt 2 / 2) := by
    rw [show (3 * π / 4 : ℝ) = π - π / 4 by ring, Real.cos_pi_sub, Real.cos_pi_div_four]
  have hsinx : Real.sin (3 * π / 4) = Real.sqrt 2 / 2 := by
    rw [show (3 * π / 4 : ℝ) = π - π / 4 by ring, Real.sin_pi_sub, Real.sin_pi_div_four]
  have hsin : Complex.sin ((π : ℂ) * ((3 / 2 : ℂ) - t * I) / 2) = a * c + a * s * I := by
    rw [harg, Complex.sin_sub, Complex.cos_mul_I, Complex.sin_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, ← Complex.ofReal_cosh, ← Complex.ofReal_sinh, hcosx, hsinx]
    dsimp [a, c, s]
    push_cast
    ring
  have hcos : Complex.cos ((π : ℂ) * ((3 / 2 : ℂ) - t * I) / 2) = -a * c + a * s * I := by
    rw [harg, Complex.cos_sub, Complex.cos_mul_I, Complex.sin_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, ← Complex.ofReal_cosh, ← Complex.ofReal_sinh, hcosx, hsinx]
    dsimp [a, c, s]
    push_cast
    ring
  have hcne : -a * c + a * s * I ≠ 0 := by
    rw [← hcos]
    intro hzero
    have h := norm_cos_sq_ge_half_F6104 t
    rw [hzero, norm_zero] at h
    norm_num at h
  have htwo : π * t = 2 * v := by dsimp [v]; ring
  have hc : (Real.cosh (π * t) : ℂ) = c ^ 2 + s ^ 2 := by
    rw [htwo, Real.cosh_two_mul]
    simp [c, s]
  have hs : (Real.sinh (π * t) : ℂ) = 2 * s * c := by
    rw [htwo, Real.sinh_two_mul]
    simp [c, s]
  have hunit : c ^ 2 - s ^ 2 = 1 := by
    dsimp [c, s]
    exact_mod_cast Real.cosh_sq_sub_sinh_sq v
  have hden : c ^ 2 + s ^ 2 ≠ 0 := by
    rw [← hc]
    exact_mod_cast (Real.cosh_pos (π * t)).ne'
  rw [Complex.tan_eq_sin_div_cos, hsin, hcos, hc, hs]
  apply (div_eq_div_iff hcne hden).2
  linear_combination (a * c - a * s * I) * hunit + (2 * a * c * s ^ 2) * Complex.I_sq
section
open MeasureTheory Set Filter Topology
private lemma fract_deriv_6104 (x : ℝ) : HasDerivWithinAt Int.fract 1 (Ioi x) x := by
  have hlt : x < ⌊x⌋ + 1 := Int.lt_floor_add_one x
  have hev : Int.fract =ᶠ[𝓝[>] x] fun y => y - ⌊x⌋ := by
    filter_upwards [Ico_mem_nhdsGT hlt] with y hy
    have : ⌊y⌋ = ⌊x⌋ := by
      rw [Int.floor_eq_iff]
      exact ⟨(Int.floor_le x).trans hy.1, hy.2⟩
    rw [Int.fract, this]
  have h1 : HasDerivWithinAt (fun y : ℝ => y - ⌊x⌋) 1 (Ioi x) x := ((hasDerivAt_id x).sub_const _).hasDerivWithinAt
  exact h1.congr_of_eventuallyEq hev (by rw [Int.fract])
private lemma continuous_B2fract_6104 : Continuous fun x : ℝ => (Int.fract x) ^ 2 - Int.fract x + 1 / 6 := by
  have := ContinuousOn.comp_fract'' (f := fun y : ℝ => y ^ 2 - y + 1 / 6)
    (by fun_prop) (by norm_num)
  exact this
private lemma integrableOn_weight_cpow_6104 {g : ℝ → ℝ} (hg : Measurable g) {C : ℝ} (hC : ∀ x, |g x| ≤ C) {a : ℂ} (ha : a.re < -1) : IntegrableOn (fun x : ℝ => ((g x : ℝ) : ℂ) * (x : ℂ) ^ a) (Ioi 1) := by
  have hint : IntegrableOn (fun x : ℝ => C * x ^ a.re) (Ioi 1) := (integrableOn_Ioi_rpow_of_lt ha zero_lt_one).const_mul C
  refine hint.mono' ?_ ?_
  · exact ((Complex.measurable_ofReal.comp hg).mul (Complex.measurable_ofReal.pow_const _)).aestronglyMeasurable
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    rw [mem_Ioi] at hx
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_cpow_eq_rpow_re_of_pos (by linarith)]
    exact mul_le_mul_of_nonneg_right (hC x) (Real.rpow_nonneg (by linarith) _)
private lemma abs_half_sub_fract_le_6104 (x : ℝ) : |1 / 2 - Int.fract x| ≤ 1 / 2 := by
  have h0 := Int.fract_nonneg x
  have h1 := Int.fract_lt_one x
  rw [abs_le]; constructor <;> linarith
private lemma abs_B2_le_6104 (x : ℝ) : |(Int.fract x) ^ 2 - Int.fract x + 1 / 6| ≤ 1 / 6 := by
  have h0 := Int.fract_nonneg x
  have h1 := Int.fract_lt_one x
  rw [abs_le]; constructor <;> nlinarith
private lemma abs_B3_le_6104 (x : ℝ) : |((Int.fract x) ^ 3 - 3 / 2 * (Int.fract x) ^ 2 + 1 / 2 * Int.fract x) / 3| ≤ 1 := by
  have h0 := Int.fract_nonneg x
  have h1 := Int.fract_lt_one x
  rw [abs_le]; constructor <;> nlinarith [mul_nonneg h0 h0, mul_nonneg (mul_nonneg h0 h0) h0]
private lemma abs_B4_le_6104 (x : ℝ) : |((Int.fract x) ^ 4 - 2 * (Int.fract x) ^ 3 + (Int.fract x) ^ 2 - 1 / 30) / 12| ≤ 1 / 360 := by
  have h0 := Int.fract_nonneg x
  have h1 := Int.fract_lt_one x
  have e : (Int.fract x) ^ 4 - 2 * (Int.fract x) ^ 3 + (Int.fract x) ^ 2 = (Int.fract x * (1 - Int.fract x)) ^ 2 := by ring
  have hy : 0 ≤ Int.fract x * (1 - Int.fract x) := mul_nonneg h0 (by linarith)
  have hy' : Int.fract x * (1 - Int.fract x) ≤ 1 / 4 := by nlinarith [sq_nonneg (Int.fract x - 1 / 2)]
  rw [abs_le]; constructor <;> nlinarith
private lemma abs_B5_le_6104 (x : ℝ) : |((Int.fract x) ^ 5 - 5 / 2 * (Int.fract x) ^ 4 + 5 / 3 * (Int.fract x) ^ 3 - 1 / 6 * Int.fract x) / 60| ≤ 1 := by
  have h0 := Int.fract_nonneg x
  have h1 := (Int.fract_lt_one x).le
  have a3 : (Int.fract x) ^ 3 ≤ 1 := pow_le_one₀ h0 h1
  have a4 : (Int.fract x) ^ 4 ≤ 1 := pow_le_one₀ h0 h1
  have a5 : (Int.fract x) ^ 5 ≤ 1 := pow_le_one₀ h0 h1
  have b3 : 0 ≤ (Int.fract x) ^ 3 := pow_nonneg h0 3
  have b4 : 0 ≤ (Int.fract x) ^ 4 := pow_nonneg h0 4
  have b5 : 0 ≤ (Int.fract x) ^ 5 := pow_nonneg h0 5
  rw [abs_le]; constructor <;> linarith
private lemma abs_B6_le_6104 (x : ℝ) : |((Int.fract x) ^ 6 - 3 * (Int.fract x) ^ 5 + 5 / 2 * (Int.fract x) ^ 4 - 1 / 2 * (Int.fract x) ^ 2 + 1 / 42) / 360| ≤ 1 / 15120 := by
  have h0 := Int.fract_nonneg x
  have h1 := Int.fract_lt_one x
  set y := Int.fract x
  have e : y ^ 6 - 3 * y ^ 5 + 5 / 2 * y ^ 4 - 1 / 2 * y ^ 2 + 1 / 42 = 1 / 42 - (y * (1 - y)) ^ 2 * (y * (1 - y) + 1 / 2) := by ring
  have hw : 0 ≤ y * (1 - y) := mul_nonneg h0 (by linarith)
  have hw' : y * (1 - y) ≤ 1 / 4 := by nlinarith [sq_nonneg (y - 1 / 2)]
  have hw2 : (y * (1 - y)) ^ 2 ≤ 1 / 16 := by nlinarith
  have hp : 0 ≤ (y * (1 - y)) ^ 2 * (y * (1 - y) + 1 / 2) := by positivity
  have hq : (y * (1 - y)) ^ 2 * (y * (1 - y) + 1 / 2) ≤ 3 / 64 := by
    have := mul_le_mul hw2 (by linarith : y * (1 - y) + 1 / 2 ≤ 3 / 4) (by linarith)
      (by norm_num)
    linarith
  rw [e, abs_le]; constructor <;> linarith
private lemma integrableOn_weight_cpow_N_6104 {N : ℕ} (hN : 1 ≤ N) {g : ℝ → ℝ} (hg : Measurable g) {C : ℝ} (hC : ∀ x, |g x| ≤ C) {a : ℂ} (ha : a.re < -1) : IntegrableOn (fun x : ℝ => ((g x : ℝ) : ℂ) * (x : ℂ) ^ a) (Ioi (N : ℝ)) := (integrableOn_weight_cpow_6104 hg hC ha).mono_set (Ioi_subset_Ioi (by exact_mod_cast hN))
private lemma ibp_genN_6104 {N : ℕ} (hN : 1 ≤ N) {P p : ℝ → ℝ} (hPc : Continuous P) (hPd : ∀ x, HasDerivWithinAt P (p x) (Ioi x) x) (hPm : Measurable P) (hpm : Measurable p) {C C' : ℝ} (hPb : ∀ x, |P x| ≤ C) (hpb : ∀ x, |p x| ≤ C') {P0 : ℝ} (hP0 : ∀ n : ℕ, P n = P0) {a : ℂ} (ha : a.re < -1) : (∫ x in Ioi (N : ℝ), ((p x : ℝ) : ℂ) * (x : ℂ) ^ a) + a * ∫ x in Ioi (N : ℝ), ((P x : ℝ) : ℂ) * (x : ℂ) ^ (a - 1) = -(P0 : ℂ) * (N : ℂ) ^ a := by
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  set f1 : ℝ → ℂ := fun x => ((p x : ℝ) : ℂ) * (x : ℂ) ^ a with hf1
  set f2 : ℝ → ℂ := fun x => ((P x : ℝ) : ℂ) * (x : ℂ) ^ (a - 1) with hf2
  set G : ℝ → ℂ := fun x => ((P x : ℝ) : ℂ) * (x : ℂ) ^ a with hG
  have i1 : IntegrableOn f1 (Ioi (N : ℝ)) := integrableOn_weight_cpow_N_6104 hN hpm hpb ha
  have i2 : IntegrableOn f2 (Ioi (N : ℝ)) := integrableOn_weight_cpow_N_6104 hN hPm hPb (by simp; linarith)
  have i12 : IntegrableOn (fun x => f1 x + a * f2 x) (Ioi (N : ℝ)) := i1.add (i2.const_mul _)
  have hr : a ≠ 0 := by
    intro h; rw [h] at ha; simp at ha; linarith
  have hderiv : ∀ x ∈ Ioi (N : ℝ), HasDerivWithinAt G (f1 x + a * f2 x) (Ioi x) x := by
    intro x hx
    rw [mem_Ioi] at hx
    have hp : HasDerivAt (fun y : ℝ => (y : ℂ) ^ a) (a * x ^ (a - 1)) x := hasDerivAt_ofReal_cpow_const (by linarith) hr
    have := (hPd x).ofReal_comp.mul hp.hasDerivWithinAt
    convert this using 1
    simp only [hf1, hf2]
    ring
  have hGcont : ∀ b : ℝ, ContinuousOn G (Icc (N : ℝ) b) := by
    intro b
    refine ContinuousOn.mul (Complex.continuous_ofReal.comp hPc).continuousOn ?_
    intro x hx
    have hx0 : 0 < x := lt_of_lt_of_le (by linarith) hx.1
    exact (hasDerivAt_ofReal_cpow_const hx0.ne' hr).continuousAt.continuousWithinAt
  have hfin : ∀ n : ℕ, N ≤ n → ∫ x in (N : ℝ)..n, (f1 x + a * f2 x) = G n - G N := by
    intro n hn
    have hn' : (N : ℝ) ≤ n := by exact_mod_cast hn
    apply intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le hn' (hGcont n)
    · intro x hx
      exact hderiv x hx.1
    · exact (intervalIntegrable_iff_integrableOn_Ioc_of_le hn').mpr
        (i12.mono_set Ioc_subset_Ioi_self)
  have hGn : ∀ n : ℕ, G n = (P0 : ℂ) * (n : ℂ) ^ a := by
    intro n
    simp only [hG, hP0]
    rfl
  have hlim1 : Tendsto (fun n : ℕ => ∫ x in (N : ℝ)..n, (f1 x + a * f2 x)) atTop
      (𝓝 (∫ x in Ioi (N : ℝ), (f1 x + a * f2 x))) := intervalIntegral_tendsto_integral_Ioi (N : ℝ) i12 tendsto_natCast_atTop_atTop
  have hpow : Tendsto (fun n : ℕ => (n : ℂ) ^ a) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have h2 : Tendsto (fun n : ℕ => (n : ℝ) ^ a.re) atTop (𝓝 0) := by
      have := (tendsto_rpow_neg_atTop (y := -a.re) (by linarith)).comp
        tendsto_natCast_atTop_atTop
      refine this.congr' ?_
      filter_upwards with n
      simp only [Function.comp_apply, neg_neg]
    refine h2.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    rw [show ((n : ℂ)) = ((n : ℝ) : ℂ) by push_cast; rfl, Complex.norm_cpow_eq_rpow_re_of_pos (by exact_mod_cast hn)]
  have hlim2 : Tendsto (fun n : ℕ => ∫ x in (N : ℝ)..n, (f1 x + a * f2 x)) atTop
      (𝓝 (-(P0 : ℂ) * (N : ℂ) ^ a)) := by
    have : Tendsto (fun n : ℕ => G n - G N) atTop
        (𝓝 ((P0 : ℂ) * 0 - (P0 : ℂ) * (N : ℂ) ^ a)) := by
      simp_rw [hGn]
      exact ((hpow.const_mul _).sub_const _)
    rw [show ((P0 : ℂ) * 0 - (P0 : ℂ) * (N : ℂ) ^ a) = -(P0 : ℂ) * (N : ℂ) ^ a by ring] at this
    refine this.congr' ?_
    filter_upwards [eventually_ge_atTop N] with n hn
    exact (hfin n hn).symm
  have hval := tendsto_nhds_unique hlim1 hlim2
  rw [integral_add i1 (i2.const_mul _), integral_const_mul] at hval
  exact hval
private theorem riemannZeta_eq_EM4N_6104 {N : ℕ} (hN : 1 ≤ N) {s : ℂ} (hs : 0 < s.re) (h1 : s ≠ 1) : riemannZeta s = (∑ n ∈ Finset.range (N + 1), 1 / (n : ℂ) ^ s) + (N : ℂ) ^ (1 - s) / (s - 1) - (N : ℂ) ^ (-s) / 2 + s * (N : ℂ) ^ (-s - 1) / 12 - s * (s + 1) * (s + 2) / 720 * (N : ℂ) ^ (-s - 3) - s * (s + 1) * (s + 2) * (s + 3) / 2 * ∫ x in Ioi (N : ℝ), ((((Int.fract x) ^ 4 - 2 * (Int.fract x) ^ 3 + (Int.fract x) ^ 2 - 1 / 30) / 12 : ℝ) : ℂ) * (x : ℂ) ^ (-s - 4) := by
  have hmf : Measurable (Int.fract : ℝ → ℝ) := measurable_fract
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hc2 : Continuous fun x : ℝ => -((Int.fract x) ^ 2 - Int.fract x + 1 / 6) / 2 := (continuous_B2fract_6104.neg).div_const 2
  have hd2 : ∀ x : ℝ, HasDerivWithinAt
      (fun x : ℝ => -((Int.fract x) ^ 2 - Int.fract x + 1 / 6) / 2)
      (1 / 2 - Int.fract x) (Ioi x) x := by
    intro x
    have hf := fract_deriv_6104 x
    have := ((((hf.pow 2).sub hf).add_const (1 / 6 : ℝ)).neg).div_const 2
    convert this using 1
    simp
    ring
  have hb2 : ∀ x : ℝ, |-((Int.fract x) ^ 2 - Int.fract x + 1 / 6) / 2| ≤ 1 / 12 := by
    intro x
    have := abs_B2_le_6104 x
    rw [abs_div, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    linarith
  have h2 := ibp_genN_6104 hN hc2 hd2 (by fun_prop) (measurable_const.sub hmf)
    hb2 abs_half_sub_fract_le_6104 (P0 := -1 / 12) (by intro n; simp; norm_num) (a := -s - 1)
    (by simp; linarith)
  have hc3 : Continuous fun x : ℝ =>
      ((Int.fract x) ^ 3 - 3 / 2 * (Int.fract x) ^ 2 + 1 / 2 * Int.fract x) / 3 := by
    have := ContinuousOn.comp_fract'' (f := fun y : ℝ => (y ^ 3 - 3 / 2 * y ^ 2 + 1 / 2 * y) / 3)
      (by fun_prop) (by norm_num)
    exact this
  have hd3 : ∀ x : ℝ, HasDerivWithinAt (fun x : ℝ =>
      ((Int.fract x) ^ 3 - 3 / 2 * (Int.fract x) ^ 2 + 1 / 2 * Int.fract x) / 3)
      ((Int.fract x) ^ 2 - Int.fract x + 1 / 6) (Ioi x) x := by
    intro x
    have hf := fract_deriv_6104 x
    have := ((((hf.pow 3).sub ((hf.pow 2).const_mul (3 / 2))).add (hf.const_mul (1 / 2)))).div_const 3
    convert this using 1
    simp
    ring
  have h3 := ibp_genN_6104 hN hc3 hd3 (by fun_prop) (((hmf.pow_const 2).sub hmf).add_const _)
    abs_B3_le_6104 abs_B2_le_6104 (P0 := 0) (by intro n; simp) (a := -s - 2) (by simp; linarith)
  have hc4 : Continuous fun x : ℝ =>
      ((Int.fract x) ^ 4 - 2 * (Int.fract x) ^ 3 + (Int.fract x) ^ 2 - 1 / 30) / 12 := by
    have := ContinuousOn.comp_fract''
      (f := fun y : ℝ => (y ^ 4 - 2 * y ^ 3 + y ^ 2 - 1 / 30) / 12) (by fun_prop) (by norm_num)
    exact this
  have hd4 : ∀ x : ℝ, HasDerivWithinAt (fun x : ℝ =>
      ((Int.fract x) ^ 4 - 2 * (Int.fract x) ^ 3 + (Int.fract x) ^ 2 - 1 / 30) / 12)
      (((Int.fract x) ^ 3 - 3 / 2 * (Int.fract x) ^ 2 + 1 / 2 * Int.fract x) / 3) (Ioi x) x := by
    intro x
    have hf := fract_deriv_6104 x
    have := ((((hf.pow 4).sub ((hf.pow 3).const_mul 2)).add (hf.pow 2)).sub_const (1 / 30 : ℝ)).div_const 12
    convert this using 1
    simp
    ring
  have h4 := ibp_genN_6104 hN hc4 hd4 (by fun_prop) (by fun_prop) abs_B4_le_6104 abs_B3_le_6104
    (P0 := -1 / 360) (by intro n; simp; norm_num) (a := -s - 3) (by simp; linarith)
  have e2 : (-s - 1 - 1) = -s - 2 := by ring
  have e3 : (-s - 2 - 1) = -s - 3 := by ring
  have e4 : (-s - 3 - 1) = -s - 4 := by ring
  rw [e2] at h2
  rw [e3] at h3
  rw [e4] at h4
  have h0 := Zeta0EqZeta hN hs h1
  rw [riemannZeta0] at h0
  have hcongr : ∫ x in Ioi (N : ℝ), ((⌊x⌋ : ℂ) + 1 / 2 - (x : ℂ)) / (x : ℂ) ^ (s + 1) = ∫ x in Ioi (N : ℝ), (((1 / 2 - Int.fract x : ℝ)) : ℂ) * (x : ℂ) ^ (-s - 1) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun x _ => ?_
    rw [show (-s - 1) = -(s + 1) by ring, Complex.cpow_neg, div_eq_mul_inv, Int.fract]
    push_cast
    ring
  rw [hcongr] at h0
  have hpw : (N : ℂ) ^ (1 - s) / (s - 1) = -(N : ℂ) ^ (1 - s) / (1 - s) := by
    have ha : s - 1 ≠ 0 := sub_ne_zero.mpr h1
    have hb : 1 - s ≠ 0 := sub_ne_zero.mpr (Ne.symm h1)
    field_simp
    ring
  rw [hpw]
  push_cast at h0 h2 h3 h4 ⊢
  have hneg : ∫ x in Ioi (N : ℝ), -(((Int.fract x : ℝ) : ℂ) ^ 2 - ((Int.fract x : ℝ) : ℂ) + 1 / 6) / 2 * (x : ℂ) ^ (-s - 2) = -1 / 2 * ∫ x in Ioi (N : ℝ), (((Int.fract x : ℝ) : ℂ) ^ 2 - ((Int.fract x : ℝ) : ℂ) + 1 / 6) * (x : ℂ) ^ (-s - 2) := by
    rw [← integral_const_mul]
    congr 1
    ext x
    ring
  rw [hneg] at h2
  linear_combination (-1 : ℂ) * h0 + s * h2 - s * (s + 1) / 2 * h3 - s * (s + 1) * (s + 2) / 2 * h4
private lemma norm_weight_int_le_N_6104 {N : ℕ} (hN : 1 ≤ N) {g : ℝ → ℝ} (hg : Measurable g) {C : ℝ} (hC : ∀ x, |g x| ≤ C) {a : ℂ} (ha : a.re < -1) : ‖∫ x in Ioi (N : ℝ), ((g x : ℝ) : ℂ) * (x : ℂ) ^ a‖ ≤ C * (N : ℝ) ^ (a.re + 1) / (-a.re - 1) := by
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  have hint : IntegrableOn (fun x : ℝ => C * x ^ a.re) (Ioi (N : ℝ)) := (integrableOn_Ioi_rpow_of_lt ha hN0).const_mul C
  refine (norm_integral_le_integral_norm _).trans ?_
  have hI := integral_Ioi_rpow_of_lt ha hN0
  have hval : ∫ x in Ioi (N : ℝ), C * x ^ a.re = C * (N : ℝ) ^ (a.re + 1) / (-a.re - 1) := by
    rw [integral_const_mul, hI, mul_div_assoc]
    congr 1
    rw [neg_div, ← div_neg]
    congr 1
    ring
  rw [← hval]
  refine integral_mono_ae ?_ hint ?_
  · exact (integrableOn_weight_cpow_N_6104 hN hg hC ha).norm
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    rw [mem_Ioi] at hx
    have hx0 : 0 < x := lt_trans hN0 hx
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_cpow_eq_rpow_re_of_pos hx0]
    exact mul_le_mul_of_nonneg_right (hC x) (Real.rpow_nonneg hx0.le _)
private lemma ibp5N_6104 {N : ℕ} (hN : 1 ≤ N) {s : ℂ} (hs : 0 < s.re) : (∫ x in Ioi (N : ℝ), ((((Int.fract x) ^ 4 - 2 * (Int.fract x) ^ 3 + (Int.fract x) ^ 2 - 1 / 30) / 12 : ℝ) : ℂ) * (x : ℂ) ^ (-s - 4)) = (s + 4) * ∫ x in Ioi (N : ℝ), ((((Int.fract x) ^ 5 - 5 / 2 * (Int.fract x) ^ 4 + 5 / 3 * (Int.fract x) ^ 3 - 1 / 6 * Int.fract x) / 60 : ℝ) : ℂ) * (x : ℂ) ^ (-s - 5) := by
  have hc : Continuous fun x : ℝ => ((Int.fract x) ^ 5 - 5 / 2 * (Int.fract x) ^ 4 + 5 / 3 * (Int.fract x) ^ 3 - 1 / 6 * Int.fract x) / 60 := by
    have := ContinuousOn.comp_fract''
      (f := fun y : ℝ => (y ^ 5 - 5 / 2 * y ^ 4 + 5 / 3 * y ^ 3 - 1 / 6 * y) / 60)
      (by fun_prop) (by norm_num)
    exact this
  have hd : ∀ x : ℝ, HasDerivWithinAt (fun x : ℝ => ((Int.fract x) ^ 5 - 5 / 2 * (Int.fract x) ^ 4 + 5 / 3 * (Int.fract x) ^ 3 - 1 / 6 * Int.fract x) / 60)
      (((Int.fract x) ^ 4 - 2 * (Int.fract x) ^ 3 + (Int.fract x) ^ 2 - 1 / 30) / 12)
      (Ioi x) x := by
    intro x
    have hf := fract_deriv_6104 x
    have := (((((hf.pow 5).sub ((hf.pow 4).const_mul (5 / 2))).add ((hf.pow 3).const_mul (5 / 3))).sub (hf.const_mul (1 / 6)))).div_const 60
    convert this using 1
    simp
    ring
  have h := ibp_genN_6104 hN hc hd (by fun_prop) (by fun_prop) abs_B5_le_6104 abs_B4_le_6104
    (P0 := 0) (by intro n; simp) (a := -s - 4) (by simp; linarith)
  have e : (-s - 4 - 1) = -s - 5 := by ring
  rw [e] at h
  push_cast at h ⊢
  linear_combination h
private lemma ibp6N_6104 {N : ℕ} (hN : 1 ≤ N) {s : ℂ} (hs : 0 < s.re) : (∫ x in Ioi (N : ℝ), ((((Int.fract x) ^ 5 - 5 / 2 * (Int.fract x) ^ 4 + 5 / 3 * (Int.fract x) ^ 3 - 1 / 6 * Int.fract x) / 60 : ℝ) : ℂ) * (x : ℂ) ^ (-s - 5)) = -1 / 15120 * (N : ℂ) ^ (-s - 5) + (s + 5) * ∫ x in Ioi (N : ℝ), ((((Int.fract x) ^ 6 - 3 * (Int.fract x) ^ 5 + 5 / 2 * (Int.fract x) ^ 4 - 1 / 2 * (Int.fract x) ^ 2 + 1 / 42) / 360 : ℝ) : ℂ) * (x : ℂ) ^ (-s - 6) := by
  have hc : Continuous fun x : ℝ => ((Int.fract x) ^ 6 - 3 * (Int.fract x) ^ 5 + 5 / 2 * (Int.fract x) ^ 4 - 1 / 2 * (Int.fract x) ^ 2 + 1 / 42) / 360 := by
    have := ContinuousOn.comp_fract''
      (f := fun y : ℝ => (y ^ 6 - 3 * y ^ 5 + 5 / 2 * y ^ 4 - 1 / 2 * y ^ 2 + 1 / 42) / 360)
      (by fun_prop) (by norm_num)
    exact this
  have hd : ∀ x : ℝ, HasDerivWithinAt (fun x : ℝ => ((Int.fract x) ^ 6 - 3 * (Int.fract x) ^ 5 + 5 / 2 * (Int.fract x) ^ 4 - 1 / 2 * (Int.fract x) ^ 2 + 1 / 42) / 360)
      (((Int.fract x) ^ 5 - 5 / 2 * (Int.fract x) ^ 4 + 5 / 3 * (Int.fract x) ^ 3 - 1 / 6 * Int.fract x) / 60) (Ioi x) x := by
    intro x
    have hf := fract_deriv_6104 x
    have := ((((((hf.pow 6).sub ((hf.pow 5).const_mul 3)).add ((hf.pow 4).const_mul (5 / 2))).sub ((hf.pow 2).const_mul (1 / 2))).add_const (1 / 42 : ℝ))).div_const 360
    convert this using 1
    simp
    ring
  have h := ibp_genN_6104 hN hc hd (by fun_prop) (by fun_prop) abs_B6_le_6104 abs_B5_le_6104
    (P0 := 1 / 15120) (by intro n; simp; norm_num) (a := -s - 5) (by simp; linarith)
  have e : (-s - 5 - 1) = -s - 6 := by ring
  rw [e] at h
  push_cast at h ⊢
  linear_combination h
private theorem riemannZeta_eq_EM6N_6104 {N : ℕ} (hN : 1 ≤ N) {s : ℂ} (hs : 0 < s.re) (h1 : s ≠ 1) : riemannZeta s = (∑ n ∈ Finset.range (N + 1), 1 / (n : ℂ) ^ s) + (N : ℂ) ^ (1 - s) / (s - 1) - (N : ℂ) ^ (-s) / 2 + s * (N : ℂ) ^ (-s - 1) / 12 - s * (s + 1) * (s + 2) / 720 * (N : ℂ) ^ (-s - 3) + s * (s + 1) * (s + 2) * (s + 3) * (s + 4) / 30240 * (N : ℂ) ^ (-s - 5) - s * (s + 1) * (s + 2) * (s + 3) * (s + 4) * (s + 5) / 2 * ∫ x in Ioi (N : ℝ), ((((Int.fract x) ^ 6 - 3 * (Int.fract x) ^ 5 + 5 / 2 * (Int.fract x) ^ 4 - 1 / 2 * (Int.fract x) ^ 2 + 1 / 42) / 360 : ℝ) : ℂ) * (x : ℂ) ^ (-s - 6) := by
  rw [riemannZeta_eq_EM4N_6104 hN hs h1, ibp5N_6104 hN hs, ibp6N_6104 hN hs]
  ring
end
open MeasureTheory Set Filter Topology
private lemma M5_EM_eq (s : ℂ) (hs : 0 < s.re) (h1 : s ≠ 1) : (1 + (2:ℂ)^(-s) + (3:ℂ)^(-s) + (4:ℂ)^(-s) + (5:ℂ)^(-s) * ((1/2:ℂ) + 5/(s-1) + s/60 - s*(s+1)*(s+2)/90000 + s*(s+1)*(s+2)*(s+3)*(s+4)/94500000)) = (∑ n ∈ Finset.range 6, 1 / (n : ℂ) ^ s) + (5 : ℂ) ^ (1 - s) / (s - 1) - (5 : ℂ) ^ (-s) / 2 + s * (5 : ℂ) ^ (-s - 1) / 12 - s * (s + 1) * (s + 2) / 720 * (5 : ℂ) ^ (-s - 3) + s * (s + 1) * (s + 2) * (s + 3) * (s + 4) / 30240 * (5 : ℂ) ^ (-s - 5) := by
  have hs0 : s ≠ 0 := (by intro h; rw [h] at hs; simp at hs)
  have hsum : (∑ n ∈ Finset.range 6, 1 / (n : ℂ) ^ s) = 1 + (2:ℂ)^(-s) + (3:ℂ)^(-s) + (4:ℂ)^(-s) + (5:ℂ)^(-s) := by
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, one_div, Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one]
    have h0 : (((0:ℂ))^s)⁻¹ = 0 := by
      rw [Complex.zero_cpow hs0]; simp
    have h1' : (((1:ℂ))^s)⁻¹ = 1 := (by simp) <;> have h2' : (((2:ℂ))^s)⁻¹ = (2:ℂ)^(-s) := (by rw [Complex.cpow_neg]) <;> have h3' : (((3:ℂ))^s)⁻¹ = (3:ℂ)^(-s) := (by rw [Complex.cpow_neg]) <;> have h4' : (((4:ℂ))^s)⁻¹ = (4:ℂ)^(-s) := (by rw [Complex.cpow_neg]) <;> have h5' : (((5:ℂ))^s)⁻¹ = (5:ℂ)^(-s) := (by rw [Complex.cpow_neg]) <;> rw [h0, h1', h2', h3', h4', h5']; ring
  have h5a : (5:ℂ)^(1 - s) = 5 * (5:ℂ)^(-s) := by
    have e : (1:ℂ) - s = 1 + (-s) := (by ring) <;> rw [e, Complex.cpow_add _ _ (by norm_num : (5:ℂ) ≠ 0), Complex.cpow_one]
  have h5b : ∀ k : ℕ, (5:ℂ)^(-s - (k:ℂ)) = (5:ℂ)^(-s) / (5:ℂ)^k := by
    intro k <;> have e : -s - (k:ℂ) = -s + (-(k:ℂ)) := (by ring)
    have hk : (5:ℂ)^(-(k:ℂ)) = ((5:ℂ)^k)⁻¹ := by
      rw [Complex.cpow_neg, Complex.cpow_natCast]
    rw [e, Complex.cpow_add _ _ (by norm_num : (5:ℂ) ≠ 0), hk] <;> ring
  have h51 : (5:ℂ)^(-s - 1) = (5:ℂ)^(-s) / 5 := (by simpa using h5b 1)
  have h53 : (5:ℂ)^(-s - 3) = (5:ℂ)^(-s) / 125 := by
    simpa [show (5:ℂ)^3 = 125 by norm_num] using h5b 3
  have h55 : (5:ℂ)^(-s - 5) = (5:ℂ)^(-s) / 3125 := by
    simpa [show (5:ℂ)^5 = 3125 by norm_num] using h5b 5
  have h4 : (4:ℂ)^(-s) = ((2:ℂ)^(-s))^2 := by
    have h4a : (2:ℂ)^(2 * (-s)) = ((2:ℂ)^2)^(-s) := Complex.natCast_cpow_natCast_mul 2 2 (-s)
    have h4b : (2:ℂ)^(2 * (-s)) = ((2:ℂ)^(-s))^2 := by
      simpa [mul_comm] using Complex.cpow_nat_mul (2:ℂ) 2 (-s)
    have h4c : (4:ℂ) = (2:ℂ)^2 := (by norm_num) <;> rw [h4c, ← h4a, h4b]
  rw [hsum, h5a, h51, h53, h55, h4] <;> have hs1 : s - 1 ≠ 0 := sub_ne_zero.mpr h1 <;> field_simp [hs1] <;> ring
private lemma em6_remainder_eq (z : ℂ) (hz : 0 < z.re) (h1 : z ≠ 1) : riemannZeta z - (1 + (2:ℂ)^(-z) + (3:ℂ)^(-z) + (4:ℂ)^(-z) + (5:ℂ)^(-z) * ((1/2 : ℂ) + 5/(z-1) + z/60 - z*(z+1)*(z+2)/90000 + z*(z+1)*(z+2)*(z+3)*(z+4)/94500000)) = -(z*(z+1)*(z+2)*(z+3)*(z+4)*(z+5)/2) * ∫ x in Ioi (5:ℝ), ((((Int.fract x) ^ 6 - 3 * (Int.fract x) ^ 5 + 5 / 2 * (Int.fract x) ^ 4 - 1 / 2 * (Int.fract x) ^ 2 + 1 / 42) / 360 : ℝ) : ℂ) * (x : ℂ) ^ (-z - 6) := by
  have h := riemannZeta_eq_EM6N_6104 (N := 5) (by norm_num) hz h1 <;> have hg := M5_EM_eq z hz h1 <;> rw [show (5:ℕ) + 1 = 6 by norm_num] at h <;> simp only [Nat.cast_ofNat] at h <;> rw [← hg] at h <;> rw [h] <;> ring
private lemma em6_remainder_bound_box {z : ℂ} (hzre : 5/4 ≤ z.re) (hzre2 : z.re ≤ 7/4) (hzim : |z.im| ≤ 9/4) : ‖riemannZeta z - (1 + (2:ℂ)^(-z) + (3:ℂ)^(-z) + (4:ℂ)^(-z) + (5:ℂ)^(-z) * ((1/2 : ℂ) + 5/(z-1) + z/60 - z*(z+1)*(z+2)/90000 + z*(z+1)*(z+2)*(z+3)*(z+4)/94500000))‖ ≤ 1/100000 := by
  have hz0 : 0 < z.re := (by linarith)
  have h1 : z ≠ 1 := by
    intro h; rw [h] at hzre; norm_num at hzre
  rw [em6_remainder_eq z hz0 h1, norm_mul, norm_neg] <;> have hint := norm_weight_int_le_N_6104 (N := 5) (g := fun x : ℝ => ((Int.fract x) ^ 6 - 3 * (Int.fract x) ^ 5 + 5 / 2 * (Int.fract x) ^ 4 - 1 / 2 * (Int.fract x) ^ 2 + 1 / 42) / 360) (by norm_num) (by fun_prop) (fun x => abs_B6_le_6104 x) (a := -z - 6) (by simp; linarith) <;> have hre1 : (-z - 6).re + 1 = -z.re - 5 := (by simp; ring) <;> have hre2 : -(-z - 6).re - 1 = z.re + 5 := (by simp; ring) <;> rw [hre1, hre2] at hint
  have hpow5 : (5:ℝ) ^ (-z.re - 5) ≤ (5:ℝ) ^ (-6:ℝ) := by
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 5) <;> linarith
  have hpow5' : (5:ℝ) ^ (-6:ℝ) ≤ 1/15625 := (by norm_num) <;> have hpos5 : (0:ℝ) ≤ (5:ℝ) ^ (-z.re - 5) := Real.rpow_nonneg (by norm_num) _ <;> have hden : (0:ℝ) < z.re + 5 := (by linarith)
  have hint2 : ‖∫ x in Ioi (5:ℝ), ((((Int.fract x) ^ 6 - 3 * (Int.fract x) ^ 5 + 5 / 2 * (Int.fract x) ^ 4 - 1 / 2 * (Int.fract x) ^ 2 + 1 / 42) / 360 : ℝ) : ℂ) * (x : ℂ) ^ (-z - 6)‖ ≤ (1/15120) * (1/15625) * (1/6) := by
    refine le_trans hint ?_ <;> have hA : (5:ℝ)^(-z.re - 5) ≤ 1/15625 := le_trans hpow5 hpow5'
    have hnum : (1/15120 : ℝ) * (5:ℝ) ^ (-z.re - 5) ≤ (1/15120) * (1/15625) := by
      exact mul_le_mul_of_nonneg_left hA (by norm_num)
    have hnum0 : (0:ℝ) ≤ (1/15120) * (1/15625) := (by norm_num) <;> have hz6 : (6:ℝ) ≤ z.re + 5 := (by linarith)
    have hmul : (1/15120 : ℝ) * (5:ℝ) ^ (-z.re - 5) / (z.re + 5) ≤ (1/15120) * (1/15625) / 6 := by
      rw [div_le_div_iff₀ hden (by norm_num)] <;> nlinarith [hnum, hnum0, hz6]
    have hrhs : (1/15120 : ℝ) * (1/15625) / 6 = (1/15120) * (1/15625) * (1/6) := (by ring) <;> rw [← hrhs] <;> simpa only [Nat.cast_ofNat, div_eq_mul_inv, mul_assoc, mul_comm, mul_left_comm] using hmul
  have hz3 : ‖z‖ ≤ 3 := by
    have hsq : ‖z‖^2 ≤ 9 := by
      rw [Complex.sq_norm, Complex.normSq_apply]
      have him2 : z.im^2 ≤ (9/4)^2 := by
        have h := pow_le_pow_left₀ (abs_nonneg z.im) hzim 2 <;> rw [sq_abs] at h <;> exact le_trans h (by norm_num)
      have hre2 : z.re^2 ≤ (7/4)^2 := (by nlinarith) <;> nlinarith
    nlinarith [norm_nonneg z]
  have hprod : ‖z*(z+1)*(z+2)*(z+3)*(z+4)*(z+5)‖ ≤ 3*4*5*6*7*8 := by
    have h1 : ‖z + 1‖ ≤ 4 := by
      have := norm_add_le z (1:ℂ) <;> have hn : ‖(1:ℂ)‖ = 1 := (by norm_num) <;> linarith
    have h2 : ‖z + 2‖ ≤ 5 := by
      have := norm_add_le z (2:ℂ) <;> have hn : ‖(2:ℂ)‖ = 2 := (by norm_num) <;> linarith
    have h3 : ‖z + 3‖ ≤ 6 := by
      have := norm_add_le z (3:ℂ) <;> have hn : ‖(3:ℂ)‖ = 3 := (by norm_num) <;> linarith
    have h4 : ‖z + 4‖ ≤ 7 := by
      have := norm_add_le z (4:ℂ) <;> have hn : ‖(4:ℂ)‖ = 4 := (by norm_num) <;> linarith
    have h5 : ‖z + 5‖ ≤ 8 := by
      have := norm_add_le z (5:ℂ) <;> have hn : ‖(5:ℂ)‖ = 5 := (by norm_num) <;> linarith
    calc ‖z*(z+1)*(z+2)*(z+3)*(z+4)*(z+5)‖ = ‖z‖ * ‖z+1‖ * ‖z+2‖ * ‖z+3‖ * ‖z+4‖ * ‖z+5‖ := by simp [norm_mul]
      _ ≤ 3 * 4 * 5 * 6 * 7 * 8 := by gcongr
  have hcoeff : ‖z*(z+1)*(z+2)*(z+3)*(z+4)*(z+5)/2‖ ≤ 10080 := by
    rw [norm_div, show ‖(2:ℂ)‖ = 2 by norm_num] <;> have : (3*4*5*6*7*8 : ℝ) = 20160 := (by norm_num) <;> linarith [hprod]
  calc ‖z*(z+1)*(z+2)*(z+3)*(z+4)*(z+5)/2‖ * ‖∫ x in Ioi (5:ℝ), ((((Int.fract x) ^ 6 - 3 * (Int.fract x) ^ 5 + 5 / 2 * (Int.fract x) ^ 4 - 1 / 2 * (Int.fract x) ^ 2 + 1 / 42) / 360 : ℝ) : ℂ) * (x : ℂ) ^ (-z - 6)‖ ≤ 10080 * ((1/15120) * (1/15625) * (1/6)) := by gcongr
    _ ≤ 1/100000 := by norm_num
private lemma hasDerivAt_const_cpow_neg (c : ℂ) (hc : c ≠ 0) (z : ℂ) : HasDerivAt (fun w : ℂ => c ^ (-w)) (-(c ^ (-z) * Complex.log c)) z := by
  have h := (Complex.hasStrictDerivAt_const_cpow (x := c) (y := -z) (Or.inl hc)).hasDerivAt <;> have hc1 : HasDerivAt (fun w : ℂ => -w) (-1) z := (hasDerivAt_id z).neg <;> have hcomp := h.comp z hc1 <;> convert hcomp using 1
  · ext w; rfl
  · ring
private lemma hasDerivAt_Q5 (z : ℂ) (hz : z ≠ 1) : HasDerivAt (fun w : ℂ => (1/2 : ℂ) + 5/(w-1) + w/60 - w*(w+1)*(w+2)/90000 + w*(w+1)*(w+2)*(w+3)*(w+4)/94500000) (-5/(z-1)^2 + 1/60 - (3*z^2+6*z+2)/90000 + (5*z^4+40*z^3+105*z^2+100*z+24)/94500000) z := by
  have hbase : HasDerivAt (fun w : ℂ => w - 1) 1 z := (hasDerivAt_id z).sub_const 1 <;> have hinv0 := hbase.inv (sub_ne_zero.mpr hz)
  have hinv : HasDerivAt (fun w : ℂ => 5/(w-1)) (-5/(z-1)^2) z := by
    have h := hinv0.const_mul 5
    have heq : (fun w : ℂ => 5/(w-1)) = (fun w : ℂ => (5:ℂ) * (w-1)⁻¹) := by
      ext w; rw [div_eq_mul_inv]
    rw [heq] <;> convert h using 1 <;> field_simp
  have hlin : HasDerivAt (fun w : ℂ => w/60) (1/60) z := by
    have h := (hasDerivAt_id z).div_const 60 <;> convert h using 1 <;> ext w; simp only [Pi.mul_apply, Pi.add_apply, id_eq]
  have hp3 : HasDerivAt (fun w : ℂ => w*(w+1)*(w+2)) (3*z^2+6*z+2) z := by
    have h := (((hasDerivAt_id z).mul ((hasDerivAt_id z).add_const 1)).mul ((hasDerivAt_id z).add_const 2)) <;> convert h using 1
    · ext w; simp only [Pi.mul_apply, Pi.add_apply, id_eq]
    · simp only [Pi.mul_apply, Pi.add_apply, id_eq]; ring
  have hp5 : HasDerivAt (fun w : ℂ => w*(w+1)*(w+2)*(w+3)*(w+4)) (5*z^4+40*z^3+105*z^2+100*z+24) z := by
    have h := (((((hasDerivAt_id z).mul ((hasDerivAt_id z).add_const 1)).mul ((hasDerivAt_id z).add_const 2)).mul ((hasDerivAt_id z).add_const 3)).mul ((hasDerivAt_id z).add_const 4)) <;> convert h using 1
    · ext w; simp only [Pi.mul_apply, Pi.add_apply, id_eq]
    · simp only [Pi.mul_apply, Pi.add_apply, id_eq]; ring
  have h3 := hp3.div_const 90000 <;> have h5 := hp5.div_const 94500000 <;> have h := ((((hasDerivAt_const z (1/2 : ℂ)).add hinv).add hlin).sub h3).add h5 <;> convert h using 1 <;> ring
private lemma hasDerivAt_M6 (z : ℂ) (hz : z ≠ 1) : HasDerivAt (fun w : ℂ => 1 + (2:ℂ)^(-w) + (3:ℂ)^(-w) + (4:ℂ)^(-w) + (5:ℂ)^(-w) * ((1/2 : ℂ) + 5/(w-1) + w/60 - w*(w+1)*(w+2)/90000 + w*(w+1)*(w+2)*(w+3)*(w+4)/94500000)) (-Complex.log 2 * (2:ℂ)^(-z) - Complex.log 3 * (3:ℂ)^(-z) - Complex.log 4 * (4:ℂ)^(-z) + (5:ℂ)^(-z) * ((-5/(z-1)^2 + 1/60 - (3*z^2+6*z+2)/90000 + (5*z^4+40*z^3+105*z^2+100*z+24)/94500000) - Complex.log 5 * ((1/2 : ℂ) + 5/(z-1) + z/60 - z*(z+1)*(z+2)/90000 + z*(z+1)*(z+2)*(z+3)*(z+4)/94500000))) z := by
  have h2 := hasDerivAt_const_cpow_neg (2:ℂ) (by norm_num) z <;> have h3 := hasDerivAt_const_cpow_neg (3:ℂ) (by norm_num) z <;> have h4 := hasDerivAt_const_cpow_neg (4:ℂ) (by norm_num) z <;> have h5 := hasDerivAt_const_cpow_neg (5:ℂ) (by norm_num) z <;> have hQ := hasDerivAt_Q5 z hz <;> have h5Q := h5.mul hQ <;> have h := ((((hasDerivAt_const z (1:ℂ)).add h2).add h3).add h4).add h5Q <;> convert h using 1 <;> ring
private lemma deriv_riemannZeta_sub_M6_bound {s : ℂ} (hsre : s.re = 3/2) (hsim : |s.im| ≤ 2) : ‖deriv (fun z : ℂ => riemannZeta z - (1 + (2:ℂ)^(-z) + (3:ℂ)^(-z) + (4:ℂ)^(-z) + (5:ℂ)^(-z) * ((1/2 : ℂ) + 5/(z-1) + z/60 - z*(z+1)*(z+2)/90000 + z*(z+1)*(z+2)*(z+3)*(z+4)/94500000))) s‖ ≤ 1/25000 := by
  let f : ℂ → ℂ := fun z => riemannZeta z - (1 + (2:ℂ)^(-z) + (3:ℂ)^(-z) + (4:ℂ)^(-z) + (5:ℂ)^(-z) * ((1/2 : ℂ) + 5/(z-1) + z/60 - z*(z+1)*(z+2)/90000 + z*(z+1)*(z+2)*(z+3)*(z+4)/94500000))
  have hdiff_closed : DifferentiableOn ℂ f (Metric.closedBall s (1/4)) := by
    intro z hz
    have hdist : ‖z - s‖ ≤ 1/4 := by
      rw [Metric.mem_closedBall, Complex.dist_eq] at hz; exact hz
    have hre_abs : |z.re - s.re| ≤ 1/4 := by
      have h1 := Complex.abs_re_le_norm (z - s) <;> simp only [Complex.sub_re] at h1 <;> linarith [le_trans h1 hdist]
    have him_abs : |z.im - s.im| ≤ 1/4 := by
      have h1 := Complex.abs_im_le_norm (z - s) <;> simp only [Complex.sub_im] at h1 <;> linarith [le_trans h1 hdist]
    have hz_re : z.re ≠ 1 := by
      have hlow : 5/4 ≤ z.re := (by rw [hsre] at hre_abs; linarith [abs_le.mp hre_abs]) <;> intro h; rw [h] at hlow; norm_num at hlow
    have hz1 : z ≠ 1 := by
      intro h; apply hz_re; rw [h]; norm_num
    have hd : DifferentiableAt ℂ f z := by
      dsimp [f] <;> exact (differentiableAt_riemannZeta hz1).sub (hasDerivAt_M6 z hz1).differentiableAt
    exact hd.differentiableWithinAt
  have hdc : DiffContOnCl ℂ f (Metric.ball s (1/4)) := DiffContOnCl.mk_ball (hdiff_closed.mono Metric.ball_subset_closedBall) hdiff_closed.continuousOn
  have hC : ∀ z ∈ Metric.sphere s (1/4), ‖f z‖ ≤ 1/100000 := by
    intro z hz <;> rw [Metric.mem_sphere, Complex.dist_eq] at hz <;> have hdist : ‖z - s‖ = 1/4 := (by simpa [Complex.dist_eq] using hz)
    have hre_abs : |z.re - s.re| ≤ 1/4 := by
      have h1 := Complex.abs_re_le_norm (z - s) <;> simp only [Complex.sub_re] at h1 <;> linarith [le_trans h1 (le_of_eq hdist)]
    have him_abs : |z.im - s.im| ≤ 1/4 := by
      have h1 := Complex.abs_im_le_norm (z - s) <;> simp only [Complex.sub_im] at h1 <;> linarith [le_trans h1 (le_of_eq hdist)]
    have hre_b := abs_le.mp hre_abs <;> have him_b := abs_le.mp him_abs <;> have hzre : 5/4 ≤ z.re := (by rw [hsre] at hre_b; linarith [hre_b.1]) <;> have hzre2 : z.re ≤ 7/4 := (by rw [hsre] at hre_b; linarith [hre_b.2])
    have hzim : |z.im| ≤ 9/4 := by
      have hsi := abs_le.mp hsim <;> rw [abs_le] <;> constructor <;> linarith [him_b.1, him_b.2, hsi.1, hsi.2]
    exact em6_remainder_bound_box hzre hzre2 hzim
  have h := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le (c := s) (R := 1/4) (C := 1/100000) (f := f) (by norm_num) hdc hC <;> have heq : (1/100000 : ℝ) / (1/4) = 1/25000 := (by norm_num) <;> rw [heq] at h <;> simpa [f] using h
private lemma complex_exp_bound24 (x : ℝ) (hx : |x| ≤ 12) : ‖Complex.exp ((x : ℂ) * I) - ∑ m ∈ Finset.range 24, ((x : ℂ) * I)^m / ((m.factorial : ℕ) : ℂ)‖ ≤ 2 * |x|^24 / ((Nat.factorial 24 : ℕ) : ℝ) := by
  have hnorm : ‖(x : ℂ) * I‖ = |x| := by
    rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]
  have hx' : ‖(x : ℂ) * I‖ / (25 : ℝ) ≤ 1 / 2 := by
    rw [hnorm] <;> have h1 : |x| / (25 : ℝ) ≤ 12 / 25 := (by gcongr) <;> norm_num at h1 ⊢ <;> linarith
  have h := Complex.exp_bound' (x := (x : ℂ) * I) (n := 24) hx' <;> rw [hnorm] at h
  calc ‖Complex.exp ((x : ℂ) * I) - ∑ m ∈ Finset.range 24, ((x : ℂ) * I)^m / ((m.factorial : ℕ) : ℂ)‖ ≤ |x| ^ 24 / ((Nat.factorial 24 : ℕ) : ℝ) * 2 := h
    _ = 2 * |x|^24 / ((Nat.factorial 24 : ℕ) : ℝ) := by ring
private lemma exp_taylor_split (x : ℝ) (N : ℕ) : (∑ m ∈ Finset.range (2*N), ((x:ℂ)*I)^m / ((m.factorial : ℕ) : ℂ)) = ((∑ k ∈ Finset.range N, (-1)^k * x^(2*k) / ((2*k).factorial : ℝ)) : ℂ) + ((∑ k ∈ Finset.range N, (-1)^k * x^(2*k+1) / ((2*k+1).factorial : ℝ)) : ℂ) * I := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [show 2 * (N + 1) = 2 * N + 1 + 1 by ring] <;> rw [Finset.sum_range_succ, Finset.sum_range_succ, ih]
    have hIeven : ∀ k : ℕ, ((I : ℂ)^(2*k)) = ((-1:ℝ)^k : ℂ) := by
      intro k <;> rw [pow_mul, Complex.I_sq] <;> push_cast <;> ring
    have hIodd : ∀ k : ℕ, ((I : ℂ)^(2*k+1)) = ((-1:ℝ)^k : ℂ) * I := by
      intro k <;> rw [pow_add, pow_mul, Complex.I_sq, pow_one] <;> push_cast <;> ring
    have h1 : ((x:ℂ)*I)^(2*N) / ((2*N).factorial : ℂ) = (((-1)^N * x^(2*N) / ((2*N).factorial : ℝ)) : ℂ) := by
      rw [mul_pow, hIeven N] <;> push_cast <;> ring
    have h2 : ((x:ℂ)*I)^(2*N+1) / ((2*N+1).factorial : ℂ) = (((-1)^N * x^(2*N+1) / ((2*N+1).factorial : ℝ)) : ℂ) * I := by
      rw [mul_pow, hIodd N] <;> push_cast <;> ring
    rw [h1, h2] <;> rw [Finset.sum_range_succ, Finset.sum_range_succ] <;> push_cast <;> ring
private lemma cos_taylor24 (x : ℝ) (hx : |x| ≤ 12) : |Real.cos x - ∑ k ∈ Finset.range 12, (-1)^k * x^(2*k) / ((2*k).factorial : ℝ)| ≤ 2 * |x|^24 / ((Nat.factorial 24 : ℕ) : ℝ) := by
  have h := complex_exp_bound24 x hx <;> have hsplit := exp_taylor_split x 12
  have hsplit' : (∑ m ∈ Finset.range 24, ((x:ℂ)*I)^m / ((m.factorial : ℕ) : ℂ)) = ((∑ k ∈ Finset.range 12, (-1)^k * x^(2*k) / ((2*k).factorial : ℝ)) : ℂ) + ((∑ k ∈ Finset.range 12, (-1)^k * x^(2*k+1) / ((2*k+1).factorial : ℝ)) : ℂ) * I := by
    simpa using hsplit
  rw [hsplit'] at h
  have hdiff : Complex.exp ((x:ℂ)*I) - (((∑ k ∈ Finset.range 12, (-1)^k * x^(2*k) / ((2*k).factorial : ℝ)) : ℂ) + ((∑ k ∈ Finset.range 12, (-1)^k * x^(2*k+1) / ((2*k+1).factorial : ℝ)) : ℂ) * I) = (((Real.cos x - ∑ k ∈ Finset.range 12, (-1)^k * x^(2*k) / ((2*k).factorial : ℝ)) : ℝ) : ℂ) + (((Real.sin x - ∑ k ∈ Finset.range 12, (-1)^k * x^(2*k+1) / ((2*k+1).factorial : ℝ)) : ℝ) : ℂ) * I := by
    rw [Complex.exp_ofReal_mul_I] <;> push_cast <;> ring
  rw [hdiff] at h <;> have hre := Complex.abs_re_le_norm ((((Real.cos x - ∑ k ∈ Finset.range 12, (-1)^k * x^(2*k) / ((2*k).factorial : ℝ)) : ℝ) : ℂ) + (((Real.sin x - ∑ k ∈ Finset.range 12, (-1)^k * x^(2*k+1) / ((2*k+1).factorial : ℝ)) : ℝ) : ℂ) * I)
  have hre' : (((((Real.cos x - ∑ k ∈ Finset.range 12, (-1)^k * x^(2*k) / ((2*k).factorial : ℝ)) : ℝ) : ℂ) + (((Real.sin x - ∑ k ∈ Finset.range 12, (-1)^k * x^(2*k+1) / ((2*k+1).factorial : ℝ)) : ℝ) : ℂ) * I).re) = Real.cos x - ∑ k ∈ Finset.range 12, (-1)^k * x^(2*k) / ((2*k).factorial : ℝ) := by
    simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero, sub_zero, add_zero] <;> ring
  rw [hre'] at hre <;> exact hre.trans h
private lemma sin_taylor24 (x : ℝ) (hx : |x| ≤ 12) : |Real.sin x - ∑ k ∈ Finset.range 12, (-1)^k * x^(2*k+1) / ((2*k+1).factorial : ℝ)| ≤ 2 * |x|^24 / ((Nat.factorial 24 : ℕ) : ℝ) := by
  have h := complex_exp_bound24 x hx <;> have hsplit := exp_taylor_split x 12
  have hsplit' : (∑ m ∈ Finset.range 24, ((x:ℂ)*I)^m / ((m.factorial : ℕ) : ℂ)) = ((∑ k ∈ Finset.range 12, (-1)^k * x^(2*k) / ((2*k).factorial : ℝ)) : ℂ) + ((∑ k ∈ Finset.range 12, (-1)^k * x^(2*k+1) / ((2*k+1).factorial : ℝ)) : ℂ) * I := by
    simpa using hsplit
  rw [hsplit'] at h
  have hdiff : Complex.exp ((x:ℂ)*I) - (((∑ k ∈ Finset.range 12, (-1)^k * x^(2*k) / ((2*k).factorial : ℝ)) : ℂ) + ((∑ k ∈ Finset.range 12, (-1)^k * x^(2*k+1) / ((2*k+1).factorial : ℝ)) : ℂ) * I) = (((Real.cos x - ∑ k ∈ Finset.range 12, (-1)^k * x^(2*k) / ((2*k).factorial : ℝ)) : ℝ) : ℂ) + (((Real.sin x - ∑ k ∈ Finset.range 12, (-1)^k * x^(2*k+1) / ((2*k+1).factorial : ℝ)) : ℝ) : ℂ) * I := by
    rw [Complex.exp_ofReal_mul_I] <;> push_cast <;> ring
  rw [hdiff] at h <;> have him := Complex.abs_im_le_norm ((((Real.cos x - ∑ k ∈ Finset.range 12, (-1)^k * x^(2*k) / ((2*k).factorial : ℝ)) : ℝ) : ℂ) + (((Real.sin x - ∑ k ∈ Finset.range 12, (-1)^k * x^(2*k+1) / ((2*k+1).factorial : ℝ)) : ℝ) : ℂ) * I)
  have him' : (((((Real.cos x - ∑ k ∈ Finset.range 12, (-1)^k * x^(2*k) / ((2*k).factorial : ℝ)) : ℝ) : ℂ) + (((Real.sin x - ∑ k ∈ Finset.range 12, (-1)^k * x^(2*k+1) / ((2*k+1).factorial : ℝ)) : ℝ) : ℂ) * I).im) = Real.sin x - ∑ k ∈ Finset.range 12, (-1)^k * x^(2*k+1) / ((2*k+1).factorial : ℝ) := by
    simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re, Complex.I_re, Complex.I_im, mul_zero, zero_mul, add_zero, sub_zero, zero_add] <;> ring
  rw [him'] at him <;> exact him.trans h
private lemma arctan_taylor_bound (y : ℝ) (hy : |y| ≤ 1/2) (n : ℕ) : |Real.arctan y - ∑ i ∈ Finset.range n, (-1)^i * y^(2*i+1) / ((2*i+1 : ℕ) : ℝ)| ≤ |y|^(2*n+1) := by
  let F : ℝ → ℝ := fun z => Real.arctan z - ∑ i ∈ Finset.range n, (-1)^i * z^(2*i+1) / ((2*i+1 : ℕ) : ℝ) <;> have hF0 : F 0 = 0 := (by simp [F])
  have hodd : ∀ z : ℝ, F (-z) = -F z := by
    intro z <;> dsimp [F] <;> rw [Real.arctan_neg]
    have hs : (∑ i ∈ Finset.range n, (-1)^i * (-z)^(2*i+1) / ((2*i+1 : ℕ) : ℝ)) = - ∑ i ∈ Finset.range n, (-1)^i * z^(2*i+1) / ((2*i+1 : ℕ) : ℝ) := by
      rw [← Finset.sum_neg_distrib] <;> apply Finset.sum_congr rfl <;> intro i hi
      have hneg : (-z)^(2*i+1) = -(z^(2*i+1)) := by
        calc (-z)^(2*i+1) = ((-z)^2)^i * (-z) := by
              rw [show 2*i+1 = 2*i + 1 by ring, pow_add, pow_mul, pow_one]
          _ = (z^2)^i * (-z) := by ring_nf
          _ = -(z^(2*i+1)) := by
              rw [← pow_mul, show 2*i+1 = 2*i + 1 by ring, pow_succ] <;> ring
      rw [hneg] <;> ring
    rw [hs] <;> ring
  have hderiv : ∀ z ∈ Set.Icc (0:ℝ) |y|, HasDerivWithinAt F (((-1)^n * z^(2*n)) / (1 + z^2)) (Set.Icc (0:ℝ) |y|) z := by
    intro z hz <;> have h1 : HasDerivAt (fun z : ℝ => Real.arctan z) (1 / (1 + z^2)) z := Real.hasDerivAt_arctan z
    have hsum : HasDerivAt (fun z : ℝ => ∑ i ∈ Finset.range n, (-1)^i * z^(2*i+1) / ((2*i+1 : ℕ) : ℝ)) (∑ i ∈ Finset.range n, (-1)^i * z^(2*i)) z := by
      apply HasDerivAt.fun_sum <;> intro i hi <;> have hp : HasDerivAt (fun z : ℝ => z^(2*i+1)) ((2*i+1 : ℕ) * z^(2*i)) z := hasDerivAt_pow _ z <;> have hm := (hp.const_mul ((-1)^i)).div_const (((2*i+1 : ℕ) : ℝ)) <;> convert hm using 1 <;> field_simp
    have hgeom : (∑ i ∈ Finset.range n, (-1)^i * z^(2*i)) = (1 - (-1)^n * z^(2*n)) / (1 + z^2) := by
      have hterm : (fun i : ℕ => (-1)^i * z^(2*i)) = (fun i : ℕ => (-(z^2))^i) := by
        funext i <;> rw [show (-(z^2) : ℝ) = (-1) * z^2 by ring, mul_pow, ← pow_mul]
      rw [hterm] <;> have hr : (-(z^2) : ℝ) ≠ 1 := (by nlinarith [sq_nonneg z]) <;> rw [geom_sum_eq hr n] <;> field_simp [show (1:ℝ) + z^2 ≠ 0 by positivity] <;> ring_nf
    have hd' : HasDerivAt F ((1 / (1 + z^2)) - (∑ i ∈ Finset.range n, (-1)^i * z^(2*i))) z := by
      exact h1.sub hsum
    have heq : (1 / (1 + z^2)) - (∑ i ∈ Finset.range n, (-1)^i * z^(2*i)) = ((-1)^n * z^(2*n)) / (1 + z^2) := by
      rw [hgeom]; field_simp [show (1:ℝ) + z^2 ≠ 0 by positivity]; ring
    rw [heq] at hd' <;> exact hd'.hasDerivWithinAt
  have hbound : ∀ z ∈ Set.Icc (0:ℝ) |y|, ‖(((-1)^n * z^(2*n)) / (1 + z^2))‖ ≤ |y|^(2*n) := by
    intro z hz
    have hzabs : |z| ≤ |y| := by
      rw [abs_of_nonneg hz.1]; exact hz.2
    have hnum : |z|^(2*n) ≤ |y|^(2*n) := pow_le_pow_left₀ (abs_nonneg z) hzabs _ <;> have hden : (1:ℝ) ≤ 1 + z^2 := (by nlinarith [sq_nonneg z]) <;> rw [Real.norm_eq_abs, abs_div]
    rw [show |((-1)^n * z^(2*n))| = |z|^(2*n) by
      rw [abs_mul, abs_pow, abs_pow, abs_neg, abs_one, one_pow, one_mul]]
    rw [abs_of_pos (by linarith : 0 < 1 + z^2), div_le_iff₀ (by linarith)] <;> have hpow : 0 ≤ |y|^(2*n) := pow_nonneg (abs_nonneg y) _ <;> nlinarith
  have hmain : ‖F (|y|) - F 0‖ ≤ |y|^(2*n) * ‖(|y| : ℝ) - 0‖ := (convex_Icc (0:ℝ) |y|).norm_image_sub_le_of_norm_hasDerivWithin_le (f := F) (f' := fun z => ((-1)^n * z^(2*n)) / (1 + z^2)) (fun z hz => hderiv z hz) (fun z hz => hbound z hz) ⟨le_rfl, abs_nonneg y⟩ ⟨abs_nonneg y, le_rfl⟩
  have hmain' : |F (|y|)| ≤ |y|^(2*n+1) := by
    rw [hF0, sub_zero] at hmain <;> have hnorm : ‖(|y| : ℝ) - 0‖ = |y| := (by simp [Real.norm_eq_abs, abs_abs]) <;> rw [hnorm] at hmain
    calc |F (|y|)| = ‖F (|y|)‖ := by rw [Real.norm_eq_abs]
      _ ≤ |y|^(2*n) * |y| := hmain
      _ = |y|^(2*n+1) := by rw [pow_succ]
  by_cases hy0 : 0 ≤ y
  · have h' := hmain'
    rw [abs_of_nonneg hy0] at h' ⊢ <;> simpa [F] using h'
  · have hyneg : y < 0 := lt_of_not_ge hy0
    have h' := hmain' <;> rw [abs_of_neg hyneg, hodd y, abs_neg] at h' <;> rw [abs_of_neg hyneg] <;> simpa [F] using h'
private lemma exp12_bound (z : ℝ) (hz : |z| ≤ 1) : |Real.exp z - ∑ m ∈ Finset.range 12, z^m / ((Nat.factorial m : ℕ) : ℝ)| ≤ 23/10000000000 := by
  have h := Real.exp_bound (x := z) hz (n := 12) (by norm_num) <;> have h1 : |z|^12 ≤ 1 := pow_le_one₀ (abs_nonneg z) hz
  have h2 : ((Nat.succ 12 : ℕ) : ℝ) / (((Nat.factorial 12 : ℕ) : ℝ) * (12 : ℝ)) ≤ 23/10000000000 := by
    norm_num [Nat.factorial]
  calc |Real.exp z - ∑ m ∈ Finset.range 12, z^m / ((m.factorial : ℕ) : ℝ)| ≤ |z|^12 * (((Nat.succ 12 : ℕ) : ℝ) / (((Nat.factorial 12 : ℕ) : ℝ) * (12 : ℝ))) := h
    _ ≤ 1 * (23/10000000000) := mul_le_mul h1 h2 (by positivity) (by positivity)
    _ = 23/10000000000 := by norm_num
private lemma exp_pow8_approx (z : ℝ) (hz : |z| ≤ 1) : |Real.exp (8*z) - (∑ m ∈ Finset.range 12, z^m / ((Nat.factorial m : ℕ) : ℝ))^8| ≤ 41/1000000 := by
  let P : ℝ := ∑ m ∈ Finset.range 12, z^m / ((Nat.factorial m : ℕ) : ℝ) <;> have hδ : |Real.exp z - P| ≤ 23/10000000000 := exp12_bound z hz
  have hzexp_le : Real.exp z ≤ 2.72 := by
    have h1 : Real.exp z ≤ Real.exp 1 := Real.exp_le_exp.mpr (le_trans (le_abs_self z) hz) <;> have h2 : Real.exp 1 < 2.72 := (by linarith [Real.exp_one_lt_d9]) <;> linarith
  have hzexp_le3 : Real.exp z ≤ 3 := (by linarith) <;> have hzexp_nonneg : 0 ≤ Real.exp z := (Real.exp_pos z).le
  have hP_le : |P| ≤ 3 := by
    have h1 : P ≤ Real.exp z + 1/100000000 := by
      have := (abs_le.mp hδ).1 <;> linarith
    have h2 : -3 ≤ P := by
      have := (abs_le.mp hδ).2 <;> linarith
    rw [abs_le]; constructor
    · linarith [h2]
    · linarith [h1, hzexp_le]
  have hmax : max |Real.exp z| |P| ≤ 3 := by
    rw [max_le_iff]; exact ⟨by rw [abs_of_nonneg hzexp_nonneg]; exact hzexp_le3, hP_le⟩
  have hpow : |(Real.exp z)^8 - P^8| ≤ 41/1000000 := by
    have h := abs_pow_sub_pow_le (a := Real.exp z) (b := P) (n := 8)
    have h3 : max |Real.exp z| |P| ^ (8-1) ≤ 3^7 := by
      have hbase : 0 ≤ max |Real.exp z| |P| := le_trans (abs_nonneg _) (le_max_left _ _) <;> exact pow_le_pow_left₀ hbase hmax 7
    calc |(Real.exp z)^8 - P^8| ≤ |Real.exp z - P| * (8:ℝ) * max |Real.exp z| |P| ^ (8-1) := h
      _ ≤ (23/10000000000) * 8 * 3^7 := by
          have h8 : (0:ℝ) ≤ 8 := (by norm_num) <;> gcongr
      _ ≤ 41/1000000 := by norm_num
  have heq : Real.exp (8*z) = (Real.exp z)^8 := by
    have h := Real.exp_nat_mul z 8 <;> simpa using h
  rw [heq] <;> exact hpow
private lemma exp_diff_bound (a b : ℝ) (ha : |a| ≤ 7) (hb : |b| ≤ 7) (hab : |a - b| ≤ 1) : |Real.exp a - Real.exp b| ≤ 3^7 * 2 * |a - b| := by
  have hfac : Real.exp a - Real.exp b = Real.exp b * (Real.exp (a - b) - 1) := by
    have hsum : b + (a - b) = a := (by ring) <;> rw [← hsum, Real.exp_add]; ring
  rw [hfac, abs_mul]
  have hb_le : |Real.exp b| ≤ 3^7 := by
    rw [abs_of_pos (Real.exp_pos b)] <;> have h1 : Real.exp b ≤ Real.exp 7 := Real.exp_le_exp.mpr (le_trans (le_abs_self b) hb) <;> have h_e : Real.exp 7 = (Real.exp 1)^7 := (by rw [← Real.exp_nat_mul]; norm_num)
    have h3 : Real.exp 7 < 3^7 := by
      rw [h_e] <;> have h1' : Real.exp 1 < 3 := (by linarith [Real.exp_one_lt_d9]) <;> exact pow_lt_pow_left₀ h1' (Real.exp_pos 1).le (by norm_num : (7:ℕ) ≠ 0)
    linarith
  have hsmall : |Real.exp (a - b) - 1| ≤ 2 * |a - b| := Real.abs_exp_sub_one_le hab
  calc |Real.exp b| * |Real.exp (a - b) - 1| ≤ 3^7 * (2 * |a - b|) := by gcongr
    _ = 3^7 * 2 * |a - b| := by ring
private lemma exp_pi_approx (qpi : ℝ) (hqpi : |qpi - Real.pi| ≤ 1/1000000000) (t : ℝ) (ht0 : 0 ≤ t) (ht2 : t ≤ 2) : |Real.exp (Real.pi * t) - (∑ m ∈ Finset.range 12, ((qpi*t/8)^m / ((Nat.factorial m : ℕ) : ℝ)))^8| ≤ 1/20000 ∧ |Real.exp (-(Real.pi * t)) - (∑ m ∈ Finset.range 12, ((-(qpi*t/8))^m / ((Nat.factorial m : ℕ) : ℝ)))^8| ≤ 1/20000 := by
  set z : ℝ := qpi * t / 8 with hzdef
  have hpi_bounds : Real.pi - 1/1000000000 ≤ qpi ∧ qpi ≤ Real.pi + 1/1000000000 := by
    rw [abs_le] at hqpi; constructor <;> linarith
  have hpi_le : Real.pi ≤ 3.15 := (by linarith [Real.pi_lt_d2])
  have hqpi_abs : |qpi| ≤ 3.16 := by
    rw [abs_le]; constructor <;> linarith [Real.pi_gt_d2, hpi_bounds.1, hpi_bounds.2]
  have htabs : |t| ≤ 2 := (by rw [abs_of_nonneg ht0]; exact ht2)
  have hz : |z| ≤ 1 := by
    rw [hzdef, abs_div, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 8)] <;> have h1 : |qpi| * |t| ≤ 3.16 * 2 := mul_le_mul hqpi_abs htabs (abs_nonneg t) (by norm_num) <;> linarith
  have hzneg : |-z| ≤ 1 := (by simpa using hz) <;> have hpos := exp_pow8_approx z hz <;> have hneg := exp_pow8_approx (-z) hzneg <;> have h8z : 8 * z = qpi * t := (by rw [hzdef]; ring) <;> have h8zneg : 8 * (-z) = -(qpi * t) := (by rw [hzdef]; ring)
  have habs : |Real.pi * t - qpi * t| ≤ 1 := by
    have heq : Real.pi * t - qpi * t = (Real.pi - qpi) * t := (by ring) <;> rw [heq, abs_mul]
    have h1 : |Real.pi - qpi| ≤ 1/1000000000 := by
      rw [abs_sub_comm]; exact hqpi
    have h2 : |Real.pi - qpi| * |t| ≤ (1/1000000000) * 2 := mul_le_mul h1 htabs (abs_nonneg t) (by norm_num) <;> linarith
  have hπt_abs : |Real.pi * t| ≤ 7 := by
    rw [abs_of_nonneg (by positivity)] <;> have hpi_le_pi : Real.pi ≤ 3.15 := hpi_le <;> nlinarith [Real.pi_pos, ht0, ht2]
  have hqpit_abs : |qpi * t| ≤ 7 := by
    have h1 : |qpi * t| = |qpi| * |t| := (by rw [abs_mul]) <;> have h2 : |qpi| * |t| ≤ 3.16 * 2 := mul_le_mul hqpi_abs htabs (abs_nonneg t) (by norm_num) <;> rw [h1]; linarith
  have hdiff1 := exp_diff_bound (Real.pi * t) (qpi * t) hπt_abs hqpit_abs habs
  have habs2 : |(-(Real.pi * t)) - (-(qpi * t))| ≤ 1 := by
    rw [show (-(Real.pi * t)) - (-(qpi * t)) = -(Real.pi * t - qpi * t) by ring, abs_neg] <;> exact habs
  have hdiff2 := exp_diff_bound (-(Real.pi * t)) (-(qpi * t)) (by simpa using hπt_abs) (by simpa using hqpit_abs) habs2 <;> constructor
  · have hbound : 3^7 * 2 * |Real.pi * t - qpi * t| ≤ 9/1000000 := by
      have : |Real.pi * t - qpi * t| ≤ 1/500000000 := by
        have heq : Real.pi * t - qpi * t = (Real.pi - qpi) * t := (by ring) <;> rw [heq, abs_mul] <;> have h1 : |Real.pi - qpi| ≤ 1/1000000000 := (by rw [abs_sub_comm]; exact hqpi) <;> have h2 : |Real.pi - qpi| * |t| ≤ (1/1000000000) * 2 := mul_le_mul h1 htabs (abs_nonneg t) (by norm_num) <;> linarith
      have h3 : (3^7 : ℝ) * 2 * (1/500000000) ≤ 9/1000000 := (by norm_num) <;> have h4 : (3^7 : ℝ) * 2 * |Real.pi * t - qpi * t| ≤ (3^7 : ℝ) * 2 * (1/500000000) := (by gcongr) <;> linarith
    calc |Real.exp (Real.pi * t) - (∑ m ∈ Finset.range 12, ((qpi*t/8)^m / ((Nat.factorial m : ℕ) : ℝ)))^8| = |(Real.exp (Real.pi * t) - Real.exp (qpi * t)) + (Real.exp (qpi * t) - (∑ m ∈ Finset.range 12, ((qpi*t/8)^m / ((Nat.factorial m : ℕ) : ℝ)))^8)| := by ring_nf
      _ ≤ |Real.exp (Real.pi * t) - Real.exp (qpi * t)| + |Real.exp (qpi * t) - (∑ m ∈ Finset.range 12, ((qpi*t/8)^m / ((Nat.factorial m : ℕ) : ℝ)))^8| := abs_add_le _ _
      _ ≤ 9/1000000 + 41/1000000 := by
          have hpos' : |Real.exp (qpi * t) - (∑ m ∈ Finset.range 12, ((qpi*t/8)^m / ((Nat.factorial m : ℕ) : ℝ)))^8| ≤ 41/1000000 := by
            have hh := hpos <;> rw [hzdef] at hh <;> rw [show 8 * (qpi * t / 8) = qpi * t by ring] at hh <;> exact hh
          linarith
      _ ≤ 1/20000 := by norm_num
  · have hbound : 3^7 * 2 * |-(Real.pi * t) - -(qpi * t)| ≤ 9/1000000 := by
      have habs2 : |-(Real.pi * t) - -(qpi * t)| = |Real.pi * t - qpi * t| := by
        rw [show (-(Real.pi * t)) - (-(qpi * t)) = -(Real.pi * t - qpi * t) by ring, abs_neg]
      rw [habs2]
      have : |Real.pi * t - qpi * t| ≤ 1/500000000 := by
        have heq : Real.pi * t - qpi * t = (Real.pi - qpi) * t := (by ring) <;> rw [heq, abs_mul] <;> have h1 : |Real.pi - qpi| ≤ 1/1000000000 := (by rw [abs_sub_comm]; exact hqpi) <;> have h2 : |Real.pi - qpi| * |t| ≤ (1/1000000000) * 2 := mul_le_mul h1 htabs (abs_nonneg t) (by norm_num) <;> linarith
      have h3 : (3^7 : ℝ) * 2 * (1/500000000) ≤ 9/1000000 := (by norm_num) <;> have h4 : (3^7 : ℝ) * 2 * |Real.pi * t - qpi * t| ≤ (3^7 : ℝ) * 2 * (1/500000000) := (by gcongr) <;> linarith
    calc |Real.exp (-(Real.pi * t)) - (∑ m ∈ Finset.range 12, ((-(qpi*t/8))^m / ((Nat.factorial m : ℕ) : ℝ)))^8| = |(Real.exp (-(Real.pi * t)) - Real.exp (-(qpi * t))) + (Real.exp (-(qpi * t)) - (∑ m ∈ Finset.range 12, ((-(qpi*t/8))^m / ((Nat.factorial m : ℕ) : ℝ)))^8)| := by ring_nf
      _ ≤ |Real.exp (-(Real.pi * t)) - Real.exp (-(qpi * t))| + |Real.exp (-(qpi * t)) - (∑ m ∈ Finset.range 12, ((-(qpi*t/8))^m / ((Nat.factorial m : ℕ) : ℝ)))^8| := abs_add_le _ _
      _ ≤ 9/1000000 + 41/1000000 := by
          have hneg' : |Real.exp (-(qpi * t)) - (∑ m ∈ Finset.range 12, ((-(qpi*t/8))^m / ((Nat.factorial m : ℕ) : ℝ)))^8| ≤ 41/1000000 := by
            have hh := hneg <;> rw [hzdef] at hh <;> rw [show 8 * (-(qpi * t / 8)) = -(qpi * t) by ring] at hh <;> exact hh
          linarith
      _ ≤ 1/20000 := by norm_num
private lemma log_abs_s_eq (t : ℝ) : Real.log ‖((3/2:ℂ) - (t:ℂ)*I)‖ = Real.log 2 + 1/2 * Real.log ((1 + (4*t^2-7)/(4*t^2+25)) / (1 - (4*t^2-7)/(4*t^2+25))) := by
  have hnorm : ‖((3/2:ℂ) - (t:ℂ)*I)‖ = Real.sqrt (9/4 + t^2) := by
    rw [Complex.norm_def, Complex.normSq_apply] <;> congr 1 <;> simp <;> ring
  rw [hnorm, Real.log_sqrt (by positivity)]
  have hratio : (1 + (4*t^2-7)/(4*t^2+25)) / (1 - (4*t^2-7)/(4*t^2+25)) = (4*t^2+9)/16 := by
    have h1 : (4*t^2+25) ≠ 0 := (by positivity) <;> field_simp <;> ring
  rw [hratio] <;> have hpos : (0:ℝ) < (4*t^2+9)/16 := (by positivity) <;> have hmul : (9/4 + t^2) = 4 * ((4*t^2+9)/16) := (by ring) <;> rw [hmul, Real.log_mul (by norm_num) (by positivity)]
  have h4 : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4:ℝ) = 2^2 by norm_num, Real.log_pow]; norm_num
  rw [h4]; ring
private lemma arg_s_eq (t : ℝ) : Complex.arg ((3/2:ℂ) - (t:ℂ)*I) = -Real.arctan (2*t/3) := by
  set z : ℂ := (3/2:ℂ) - (t:ℂ)*I with hzdef <;> have hre : z.re = 3/2 := (by simp [z]) <;> have him : z.im = -t := (by simp [z]) <;> have hlt : |Complex.arg z| < Real.pi / 2 := Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl (by rw [hre]; norm_num)) <;> have htan := Complex.tan_arg z <;> have hratio : z.im / z.re = -(2*t/3) := (by rw [him, hre]; field_simp) <;> rw [hratio] at htan <;> have hlow : -(Real.pi/2) < Complex.arg z := (abs_lt.mp hlt).1 <;> have hhigh : Complex.arg z < Real.pi/2 := (abs_lt.mp hlt).2 <;> have harg : Real.arctan (Real.tan (Complex.arg z)) = Complex.arg z := Real.arctan_tan hlow hhigh <;> rw [← harg, htan, Real.arctan_neg]
private lemma log_abs_approx (q2 : ℝ) (hq2 : |q2 - Real.log 2| ≤ 1/100000000) (t : ℝ) (ht0 : 0 ≤ t) (ht2 : t ≤ 2) : |Real.log ‖((3/2:ℂ) - (t:ℂ)*I)‖ - (q2 + ∑ i ∈ Finset.range 12, ((4*t^2-7)/(4*t^2+25))^(2*i+1) / ((2*i+1 : ℕ) : ℝ))| ≤ 1/1000000 := by
  set x : ℝ := (4*t^2-7)/(4*t^2+25) with hxdef
  have hxabs : |x| ≤ 1/2 := by
    rw [hxdef, abs_div, abs_of_pos (by positivity : (0:ℝ) < 4*t^2+25)] <;> rw [div_le_iff₀ (by positivity)] <;> have hsq : t^2 ≤ 4 := (by nlinarith) <;> have hsq0 : 0 ≤ t^2 := sq_nonneg t <;> rw [abs_le]; constructor <;> nlinarith
  have hxlt : |x| < 1 := (by linarith) <;> have h := Real.sum_range_sub_log_div_le (x := x) hxlt 12
  have hbound : |x|^(2*12+1) / (1 - x^2) ≤ 1/10000000 := by
    have hx2 : x^2 ≤ 1/4 := by
      have h := pow_le_pow_left₀ (abs_nonneg x) hxabs 2 <;> rw [sq_abs] at h <;> norm_num at h ⊢ <;> exact h
    have hpos : 0 < 1 - x^2 := (by linarith) <;> rw [div_le_iff₀ hpos] <;> have hx25 : |x|^25 ≤ (1/2)^25 := pow_le_pow_left₀ (abs_nonneg x) hxabs 25 <;> have h3 : (1/2 : ℝ)^25 ≤ 1/10000000 := (by norm_num) <;> have h4 : (1/2 : ℝ)^25 ≤ (1/10000000) * (3/4) := (by norm_num) <;> have h5 : (1/10000000 : ℝ) * (3/4) ≤ (1/10000000) * (1 - x^2) := (by nlinarith) <;> linarith
  have hsumabs : |1/2 * Real.log ((1 + x)/(1 - x)) - ∑ i ∈ Finset.range 12, x^(2*i+1)/((2*i+1:ℕ):ℝ)| ≤ 1/10000000 := by
    refine le_trans ?_ hbound <;> simpa only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one] using h
  let S : ℝ := ∑ i ∈ Finset.range 12, x^(2*i+1)/((2*i+1:ℕ):ℝ) <;> let A : ℝ := 1/2 * Real.log ((1 + x)/(1 - x))
  have hgap : |(q2 + S) - (Real.log 2 + A)| ≤ 1/1000000 := by
    have he : (q2 + S) - (Real.log 2 + A) = (q2 - Real.log 2) + (S - A) := (by ring) <;> rw [he]
    have hsub : |S - A| ≤ 1/10000000 := by
      dsimp [S, A]; rwa [abs_sub_comm]
    calc |(q2 - Real.log 2) + (S - A)| ≤ |q2 - Real.log 2| + |S - A| := abs_add_le _ _
      _ ≤ 1/100000000 + 1/10000000 := by linarith
      _ ≤ 1/1000000 := by norm_num
  change |Real.log ‖((3/2:ℂ) - (t:ℂ)*I)‖ - (q2 + S)| ≤ 1/1000000 <;> rw [log_abs_s_eq t]
  have hgap' : |(Real.log 2 + A) - (q2 + S)| ≤ 1/1000000 := by
    rwa [abs_sub_comm]
  exact hgap'
private lemma log2_const_bound : |((69314718055:ℝ)/100000000000) - Real.log 2| ≤ 1/3000000000 := by
  have h1 := Real.log_two_gt_d9 <;> have h2 := Real.log_two_lt_d9 <;> rw [abs_le]; constructor <;> linarith
private lemma denom_sum_congr (f : ℕ → ℝ) (n : ℕ) : (∑ i ∈ Finset.range n, f i / (2 * (i:ℝ) + 1)) = ∑ i ∈ Finset.range n, f i / ((2*i+1:ℕ):ℝ) := by
  apply Finset.sum_congr rfl <;> intro i hi <;> congr 2 <;> push_cast <;> ring
private lemma log3_const_bound : |((1098612288668:ℝ)/1000000000000) - Real.log 3| ≤ 1/1000000000 := by
  have hsum := Real.sum_range_sub_log_div_le (x := (1/5:ℝ)) (by norm_num) 8
  have hval : (∑ i ∈ Finset.range 8, ((1/5:ℝ))^(2*i+1) / ((2*i+1:ℕ):ℝ)) = (278689205852128:ℝ)/1374664306640625 := by
    norm_num [Finset.sum_range_succ]
  have hcongr := denom_sum_congr (fun i => ((1/5:ℝ))^(2*i+1)) 8 <;> rw [hcongr, hval] at hsum
  have hlog3 : Real.log 3 = Real.log 2 + 2 * (1/2 * Real.log ((1 + (1/5:ℝ))/(1 - (1/5:ℝ)))) := by
    have h32 : (1 + (1/5:ℝ))/(1 - (1/5:ℝ)) = (3:ℝ)/2 := (by norm_num) <;> rw [h32, Real.log_div (by norm_num) (by norm_num)] <;> ring
  have herr : |(1/5:ℝ)^(2*8+1)/(1 - (1/5:ℝ)^2)| ≤ 1/100000000000 := (by norm_num) <;> have hA := abs_le.mp hsum <;> have hq2 := abs_le.mp log2_const_bound <;> have he := abs_le.mp herr <;> have hD : |((69314718055:ℝ)/100000000000 + 2 * ((278689205852128:ℝ)/1374664306640625)) - (1098612288668:ℝ)/1000000000000| ≤ 1/100000000000 := (by norm_num) <;> have hδ := abs_le.mp hD <;> rw [hlog3, abs_le] <;> constructor <;> linarith
private lemma log5_const_bound : |((1609437912434:ℝ)/1000000000000) - Real.log 5| ≤ 1/1000000000 := by
  have hsum := Real.sum_range_sub_log_div_le (x := (1/9:ℝ)) (by norm_num) 6
  have hval : (∑ i ∈ Finset.range 6, ((1/9:ℝ))^(2*i+1) / ((2*i+1:ℕ):ℝ)) = (1347977608892:ℝ)/12081707949465 := by
    norm_num [Finset.sum_range_succ]
  have hcongr := denom_sum_congr (fun i => ((1/9:ℝ))^(2*i+1)) 6 <;> rw [hcongr, hval] at hsum
  have hlog5 : Real.log 5 = 2 * Real.log 2 + 2 * (1/2 * Real.log ((1 + (1/9:ℝ))/(1 - (1/9:ℝ)))) := by
    have h54 : (1 + (1/9:ℝ))/(1 - (1/9:ℝ)) = (5:ℝ)/4 := (by norm_num) <;> rw [h54, Real.log_div (by norm_num) (by norm_num)]
    have h4 : Real.log 4 = 2 * Real.log 2 := by
      rw [show (4:ℝ) = 2^2 by norm_num, Real.log_pow]; norm_num
    rw [h4]; ring
  have herr : |(1/9:ℝ)^(2*6+1)/(1 - (1/9:ℝ)^2)| ≤ 1/100000000000 := (by norm_num) <;> have hA := abs_le.mp hsum <;> have hq2s := log2_const_bound <;> have hq2 := abs_le.mp (show |((69314718055:ℝ)/100000000000) - Real.log 2| ≤ 1/3000000000 from hq2s) <;> have he := abs_le.mp herr <;> have habs9 : |(1/9:ℝ)| = 1/9 := (by norm_num) <;> have hD : |(2*((69314718055:ℝ)/100000000000) + 2 * ((1347977608892:ℝ)/12081707949465)) - (1609437912434:ℝ)/1000000000000| ≤ 1/10000000000 := (by norm_num) <;> have hδ := abs_le.mp hD <;> rw [hlog5, abs_le] <;> constructor <;> linarith
private lemma atanhalf_const_bound : |((463647609001:ℝ)/1000000000000) - Real.arctan (1/2)| ≤ 1/5000000 := by
  have h := arctan_taylor_bound (y := (1/2:ℝ)) (by norm_num) 12
  have hval : (∑ i ∈ Finset.range 12, (-1:ℝ)^i * (1/2:ℝ)^(2*i+1) / ((2*i+1:ℕ):ℝ)) = (1301532069368197:ℝ)/2807157951037440 := by
    norm_num [Finset.sum_range_succ]
  rw [hval] at h <;> have herr : |(1/2:ℝ)|^(2*12+1) ≤ 1/10000000 := (by norm_num) <;> have hmain : |Real.arctan (1/2) - (1301532069368197:ℝ)/2807157951037440| ≤ 1/10000000 := le_trans h herr
  have hD : |((463647609001:ℝ)/1000000000000) - (1301532069368197:ℝ)/2807157951037440| ≤ 1/1000000000 := by
    norm_num
  have hA := abs_le.mp hmain <;> have hδ := abs_le.mp hD <;> rw [abs_le] <;> constructor <;> linarith
private lemma pi_const_bound : |((3141592653589793238465:ℝ)/1000000000000000000000) - Real.pi| ≤ 1/100000000000000000000 := by
  have h1 := Real.pi_gt_d20 <;> have h2 := Real.pi_lt_d20 <;> rw [abs_le]; constructor <;> linarith
private lemma sqrt2_bounds_fine : (1414213562373:ℝ)/1000000000000 ≤ Real.sqrt 2 ∧ Real.sqrt 2 ≤ (1414213562374:ℝ)/1000000000000 := by
  constructor
  · rw [← Real.sqrt_sq (by norm_num : (0:ℝ) ≤ (1414213562373:ℝ)/1000000000000)]
    exact Real.sqrt_le_sqrt (by norm_num)
  · rw [← Real.sqrt_sq (by norm_num : (0:ℝ) ≤ (1414213562374:ℝ)/1000000000000)]
    exact Real.sqrt_le_sqrt (by norm_num)
private lemma sqrt3_bounds_fine : (1732050807568:ℝ)/1000000000000 ≤ Real.sqrt 3 ∧ Real.sqrt 3 ≤ (1732050807569:ℝ)/1000000000000 := by
  constructor
  · rw [← Real.sqrt_sq (by norm_num : (0:ℝ) ≤ (1732050807568:ℝ)/1000000000000)]
    exact Real.sqrt_le_sqrt (by norm_num)
  · rw [← Real.sqrt_sq (by norm_num : (0:ℝ) ≤ (1732050807569:ℝ)/1000000000000)]
    exact Real.sqrt_le_sqrt (by norm_num)
private lemma sqrt5_bounds_fine : (2236067977499:ℝ)/1000000000000 ≤ Real.sqrt 5 ∧ Real.sqrt 5 ≤ (2236067977500:ℝ)/1000000000000 := by
  constructor
  · rw [← Real.sqrt_sq (by norm_num : (0:ℝ) ≤ (2236067977499:ℝ)/1000000000000)]
    exact Real.sqrt_le_sqrt (by norm_num)
  · rw [← Real.sqrt_sq (by norm_num : (0:ℝ) ≤ (2236067977500:ℝ)/1000000000000)]
    exact Real.sqrt_le_sqrt (by norm_num)
private lemma rpow_neg_three_halves_eq (x : ℝ) (hx : 0 < x) : x ^ (-(3/2 : ℝ)) = 1 / (x * Real.sqrt x) := by
  rw [Real.rpow_neg hx.le, show (3/2 : ℝ) = 1 + 1/2 by norm_num, Real.rpow_add hx, Real.rpow_one, ← Real.sqrt_eq_rpow, one_div]
private lemma inv_two_bound (s slo shi q : ℝ) (hslo : 0 < slo) (hs : 0 < s) (hlo : slo ≤ s) (hhi : s ≤ shi) (hqL : 1/(2*slo) - 1/1000000000 ≤ q) (hqU : q ≤ 1/(2*shi) + 1/1000000000) : |q - 1/(2*s)| ≤ 1/1000000000 := by
  rw [abs_le]; constructor
  · have h1 : 1/(2*s) ≤ 1/(2*slo) := by
      apply one_div_le_one_div_of_le (by positivity) (by linarith)
    linarith
  · have h2 : 1/(2*shi) ≤ 1/(2*s) := by
      apply one_div_le_one_div_of_le (by positivity) (by linarith)
    linarith
private lemma r2_const_bound : |((353553390593:ℝ)/1000000000000) - (2:ℝ)^(-(3/2:ℝ))| ≤ 1/1000000000 := by
  have hs := sqrt2_bounds_fine <;> have hs0 : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num) <;> rw [rpow_neg_three_halves_eq 2 (by norm_num)] <;> exact inv_two_bound (Real.sqrt 2) ((1414213562373:ℝ)/1000000000000) ((1414213562374:ℝ)/1000000000000) ((353553390593:ℝ)/1000000000000) (by norm_num) hs0 hs.1 hs.2 (by norm_num) (by norm_num)
private lemma r3_const_bound : |((192450089729:ℝ)/1000000000000) - (3:ℝ)^(-(3/2:ℝ))| ≤ 1/1000000000 := by
  have hs := sqrt3_bounds_fine
  have hs' : (5196152422704:ℝ)/2000000000000 ≤ (3:ℝ)*Real.sqrt 3/2 ∧ (3:ℝ)*Real.sqrt 3/2 ≤ (5196152422707:ℝ)/2000000000000 := by
    constructor <;> nlinarith [hs.1, hs.2]
  rw [rpow_neg_three_halves_eq 3 (by norm_num)] <;> have h := inv_two_bound ((3:ℝ)*Real.sqrt 3/2) ((5196152422704:ℝ)/2000000000000) ((5196152422707:ℝ)/2000000000000) ((192450089729:ℝ)/1000000000000) (by norm_num) (by positivity) hs'.1 hs'.2 (by norm_num) (by norm_num) <;> convert h using 2 <;> field_simp <;> ring
private lemma r5_const_bound : |((89442719099:ℝ)/1000000000000) - (5:ℝ)^(-(3/2:ℝ))| ≤ 1/1000000000 := by
  have hs := sqrt5_bounds_fine
  have hs' : (11180339887495:ℝ)/2000000000000 ≤ (5:ℝ)*Real.sqrt 5/2 ∧ (5:ℝ)*Real.sqrt 5/2 ≤ (11180339887500:ℝ)/2000000000000 := by
    constructor <;> nlinarith [hs.1, hs.2]
  rw [rpow_neg_three_halves_eq 5 (by norm_num)] <;> have h := inv_two_bound ((5:ℝ)*Real.sqrt 5/2) ((11180339887495:ℝ)/2000000000000) ((11180339887500:ℝ)/2000000000000) ((89442719099:ℝ)/1000000000000) (by norm_num) (by positivity) hs'.1 hs'.2 (by norm_num) (by norm_num) <;> convert h using 2 <;> field_simp <;> ring
private lemma atanh_mono {a b : ℝ} (ha0 : 0 ≤ a) (ha1 : a < 1) (hb1 : b < 1) (hab : a ≤ b) : (1 + a)/(1 - a) ≤ (1 + b)/(1 - b) := by
  rw [div_le_div_iff₀ (by linarith) (by linarith)] <;> nlinarith
private lemma log2pi_const_bound : |((1837877066409:ℝ)/1000000000000) - Real.log (2*Real.pi)| ≤ 1/100000000 := by
  have hq2 := abs_le.mp (show |((69314718055:ℝ)/100000000000) - Real.log 2| ≤ 1/3000000000 from log2_const_bound) <;> have hq3 := abs_le.mp (show |((1098612288668:ℝ)/1000000000000) - Real.log 3| ≤ 1/1000000000 from log3_const_bound)
  have hpiL : (314159265358979323846:ℝ)/100000000000000000000 ≤ Real.pi := by
    linarith [Real.pi_gt_d20]
  have hpiU : Real.pi ≤ (314159265358979323847:ℝ)/100000000000000000000 := by
    linarith [Real.pi_lt_d20]
  have hpi3 : 3 < Real.pi := (by norm_num at hpiL ⊢; linarith) <;> let xlo : ℝ := (720459769:ℝ)/31250000000 <;> let xhi : ℝ := (23054712609:ℝ)/1000000000000 <;> let x : ℝ := (Real.pi - 3)/(Real.pi + 3) <;> have hxlo0 : 0 ≤ xlo := (by dsimp [xlo]; norm_num) <;> have hxhi0 : 0 ≤ xhi := (by dsimp [xhi]; norm_num) <;> have hx1 : xlo < 1 := (by dsimp [xlo]; norm_num) <;> have hx2 : xhi < 1 := (by dsimp [xhi]; norm_num)
  have hxle : xlo ≤ x := by
    dsimp [x]; rw [le_div_iff₀ (by linarith : 0 < Real.pi + 3)] <;> dsimp [xlo]; linarith [hpiL]
  have hxge : x ≤ xhi := by
    dsimp [x]; rw [div_le_iff₀ (by linarith : 0 < Real.pi + 3)] <;> dsimp [xhi]; linarith [hpiU]
  have hx0 : 0 ≤ x := le_trans hxlo0 hxle
  have hxlt1 : x < 1 := by
    dsimp [x]; rw [div_lt_iff₀ (by linarith : 0 < Real.pi + 3)]; linarith
  have hxabslo : |xlo| = xlo := abs_of_nonneg hxlo0 <;> have hxabshi : |xhi| = xhi := abs_of_nonneg hxhi0 <;> have hsumlo := Real.sum_range_sub_log_div_le (x := xlo) (by rw [hxabslo]; exact hx1) 4 <;> have hsumhi := Real.sum_range_sub_log_div_le (x := xhi) (by rw [hxabshi]; exact hx2) 4 <;> let Slo : ℝ := ∑ i ∈ Finset.range 4, xlo^(2*i+1)/((2*i+1:ℕ):ℝ) <;> let Shi : ℝ := ∑ i ∈ Finset.range 4, xhi^(2*i+1)/((2*i+1:ℕ):ℝ)
  have hSlo : |1/2 * Real.log ((1 + xlo)/(1 - xlo)) - Slo| ≤ 1/100000000000 := by
    have hb : |xlo|^(2*4+1)/(1 - xlo^2) ≤ 1/100000000000 := by
      rw [hxabslo]; dsimp [xlo]; norm_num
    have h' : |1/2 * Real.log ((1 + xlo)/(1 - xlo)) - Slo| ≤ |xlo|^(2*4+1)/(1 - xlo^2) := by
      simpa only [Slo, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one] using hsumlo
    exact le_trans h' hb
  have hShi : |1/2 * Real.log ((1 + xhi)/(1 - xhi)) - Shi| ≤ 1/100000000000 := by
    have hb : |xhi|^(2*4+1)/(1 - xhi^2) ≤ 1/100000000000 := by
      rw [hxabshi]; dsimp [xhi]; norm_num
    have h' : |1/2 * Real.log ((1 + xhi)/(1 - xhi)) - Shi| ≤ |xhi|^(2*4+1)/(1 - xhi^2) := by
      simpa only [Shi, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one] using hsumhi
    exact le_trans h' hb
  have hmono_lo : (1 + xlo)/(1 - xlo) ≤ (1 + x)/(1 - x) := atanh_mono hxlo0 hx1 hxlt1 hxle <;> have hmono_hi : (1 + x)/(1 - x) ≤ (1 + xhi)/(1 - xhi) := atanh_mono hx0 hxlt1 hx2 hxge <;> have hlog_lo := Real.log_le_log (by positivity) hmono_lo <;> have hlog_hi := Real.log_le_log (by positivity) hmono_hi
  have hratio : (1 + x)/(1 - x) = Real.pi/3 := by
    dsimp [x] <;> have hne : Real.pi + 3 ≠ 0 := (by linarith) <;> field_simp [hne]; ring
  have hlog_x : Real.log (Real.pi/3) = Real.log ((1 + x)/(1 - x)) := (by rw [hratio])
  have hlog6 : Real.log (2*Real.pi) = Real.log 2 + Real.log 3 + Real.log (Real.pi/3) := by
    have h6 : 2*Real.pi = 2 * 3 * (Real.pi/3) := (by ring) <;> rw [h6, Real.log_mul (by norm_num) (by positivity), Real.log_mul (by norm_num) (by positivity)]
  have hDlo : |((1837877066409:ℝ)/1000000000000) - ((69314718055:ℝ)/100000000000) - ((1098612288668:ℝ)/1000000000000) - 2*Slo| ≤ 1/1000000000 := by
    dsimp [Slo, xlo]; norm_num [Finset.sum_range_succ]
  have hDhi : |((1837877066409:ℝ)/1000000000000) - ((69314718055:ℝ)/100000000000) - ((1098612288668:ℝ)/1000000000000) - 2*Shi| ≤ 1/1000000000 := by
    dsimp [Shi, xhi]; norm_num [Finset.sum_range_succ]
  have hSdiff : |2*Shi - 2*Slo| ≤ 1/1000000000 := by
    dsimp [Shi, Slo, xlo, xhi]; norm_num [Finset.sum_range_succ]
  have hA := abs_le.mp hSlo <;> have hB := abs_le.mp hShi <;> have hC := abs_le.mp hDlo <;> have hD := abs_le.mp hDhi <;> have hE := abs_le.mp hSdiff <;> have hAlo : Real.log ((1 + xlo)/(1 - xlo)) ≤ 2*Slo + 1/50000000000 := (by linarith [hA.2]) <;> have hBlo : 2*Shi - 1/50000000000 ≤ Real.log ((1 + xhi)/(1 - xhi)) := (by linarith [hB.1]) <;> have hAhi : 2*Slo ≤ Real.log ((1 + xlo)/(1 - xlo)) + 1/50000000000 := (by linarith [hA.1]) <;> have hBhi : Real.log ((1 + xhi)/(1 - xhi)) ≤ 2*Shi + 1/50000000000 := (by linarith [hB.2]) <;> rw [hlog6, hlog_x, abs_le] <;> constructor <;> linarith
private lemma foldl_range_eq_sum_add {α : Type*} [AddCommMonoid α] (g : ℕ → α) (n : ℕ) : (List.range n).foldl (fun acc k => acc + g k) (0 : α) = ∑ k ∈ Finset.range n, g k := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.foldl_append, ih, Finset.sum_range_succ] <;> simp
private lemma complex_norm_le_abs_re_add_abs_im (z : ℂ) : ‖z‖ ≤ |z.re| + |z.im| := by
  rw [Complex.norm_def, Complex.normSq_apply] <;> rw [Real.sqrt_le_iff] <;> constructor
  · positivity
  · have h1 : 0 ≤ |z.re| * |z.im| := mul_nonneg (abs_nonneg _) (abs_nonneg _)
    nlinarith [sq_abs z.re, sq_abs z.im]
private lemma complex_pair_norm_le (a b : ℝ) : ‖(((a : ℝ) : ℂ) + ((b : ℝ) : ℂ) * I)‖ ≤ |a| + |b| := by
  have h := complex_norm_le_abs_re_add_abs_im (((a : ℝ) : ℂ) + ((b : ℝ) : ℂ) * I) <;> simpa [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im] using h
private lemma rat_cos_sum_eq (t q : ℚ) : (((List.range 12).foldl (fun acc k => acc + ((-1:ℚ)^k * (t*q)^(2*k) / (((2*k).factorial : ℕ) : ℚ))) 0 : ℚ) : ℝ) = ∑ k ∈ Finset.range 12, (-1:ℝ)^k * ((t:ℝ)*(q:ℝ))^(2*k) / (((2*k).factorial : ℕ) : ℝ) := by
  rw [foldl_range_eq_sum_add] <;> push_cast <;> apply Finset.sum_congr rfl <;> intro k hk; ring
private lemma rat_sin_sum_eq (t q : ℚ) : (((List.range 12).foldl (fun acc k => acc + ((-1:ℚ)^k * (t*q)^(2*k+1) / (((2*k+1).factorial : ℕ) : ℚ))) 0 : ℚ) : ℝ) = ∑ k ∈ Finset.range 12, (-1:ℝ)^k * ((t:ℝ)*(q:ℝ))^(2*k+1) / (((2*k+1).factorial : ℕ) : ℝ) := by
  rw [foldl_range_eq_sum_add] <;> push_cast <;> apply Finset.sum_congr rfl <;> intro k hk; ring
private lemma rat_exp_sum_eq (x : ℚ) : (((List.range 12).foldl (fun acc m => acc + (x^m / (((m.factorial : ℕ) : ℚ)))) 0 : ℚ) : ℝ) = ∑ m ∈ Finset.range 12, (x:ℝ)^m / (((m.factorial : ℕ) : ℝ)) := by
  rw [foldl_range_eq_sum_add] <;> push_cast <;> apply Finset.sum_congr rfl <;> intro k hk; ring
private lemma rat_atanh_sum_eq (x : ℚ) : (((List.range 12).foldl (fun acc i => acc + (x^(2*i+1) / ((2*i+1 : ℕ) : ℚ))) 0 : ℚ) : ℝ) = ∑ i ∈ Finset.range 12, (x:ℝ)^(2*i+1) / ((2*i+1 : ℕ) : ℝ) := by
  rw [foldl_range_eq_sum_add] <;> push_cast <;> apply Finset.sum_congr rfl <;> intro k hk; ring
private lemma rat_atan_sum_eq (x : ℚ) : (((List.range 12).foldl (fun acc i => acc + ((-1:ℚ)^i * x^(2*i+1) / ((2*i+1 : ℕ) : ℚ))) 0 : ℚ) : ℝ) = ∑ i ∈ Finset.range 12, (-1:ℝ)^i * (x:ℝ)^(2*i+1) / ((2*i+1 : ℕ) : ℝ) := by
  rw [foldl_range_eq_sum_add] <;> push_cast <;> apply Finset.sum_congr rfl <;> intro k hk; ring
private lemma cpow_nat_neg_s_eq (n : ℕ) (hn : 0 < n) (t : ℝ) : (n : ℂ) ^ (-((3/2 : ℂ) - (t : ℂ) * I)) = ((((n : ℝ) ^ (-(3/2 : ℝ))) : ℝ) : ℂ) * ((Real.cos (t * Real.log n) : ℂ) + (Real.sin (t * Real.log n) : ℂ) * I) := by
  have hnC : (n : ℂ) ≠ 0 := (by exact_mod_cast (Nat.pos_iff_ne_zero.mp hn)) <;> rw [Complex.cpow_def_of_ne_zero hnC]
  have hlog : Complex.log (n : ℂ) = (Real.log n : ℂ) := by
    rw [← Complex.ofReal_natCast n, Complex.ofReal_log (Nat.cast_nonneg n)]
  rw [hlog]
  have hsplit : (Real.log n : ℂ) * (-((3/2 : ℂ) - (t : ℂ) * I)) = ((-(3/2 : ℝ) * Real.log n : ℝ) : ℂ) + ((t * Real.log n : ℝ) : ℂ) * I := by
    push_cast; ring
  rw [hsplit, Complex.exp_add]
  have hexp1 : Complex.exp ((-(3/2 : ℝ) * Real.log n : ℝ) : ℂ) = ((((n : ℝ) ^ (-(3/2 : ℝ))) : ℝ) : ℂ) := by
    rw [← Complex.ofReal_exp] <;> congr 1 <;> rw [Real.rpow_def_of_pos (Nat.cast_pos.mpr hn), mul_comm]
  rw [hexp1, Complex.exp_ofReal_mul_I]
private lemma cpow_nat_approx_sum (n : ℕ) (hn : 0 < n) (t qn rn : ℝ) (ht0 : 0 ≤ t) (ht2 : t ≤ 2) (hqn_abs : |qn| ≤ 2) (hqn : |qn - Real.log n| ≤ 1/100000000) (hrn : |rn - (n:ℝ)^(-(3/2:ℝ))| ≤ 1/100000000) : ‖(n:ℂ)^(-((3/2:ℂ)-(t:ℂ)*I)) - (((rn * (∑ k ∈ Finset.range 12, (-1:ℝ)^k * (t*qn)^(2*k) / (((2*k).factorial : ℕ) : ℝ)) : ℝ) : ℂ) + (((rn * (∑ k ∈ Finset.range 12, (-1:ℝ)^k * (t*qn)^(2*k+1) / (((2*k+1).factorial : ℕ) : ℝ)) : ℝ) : ℂ) * I))‖ ≤ 1/1000000 := by
  rw [cpow_nat_neg_s_eq n hn t] <;> set x : ℝ := t * Real.log n <;> set y : ℝ := t * qn <;> set Cq : ℝ := ∑ k ∈ Finset.range 12, (-1:ℝ)^k * y^(2*k) / (((2*k).factorial : ℕ) : ℝ) <;> set Sq : ℝ := ∑ k ∈ Finset.range 12, (-1:ℝ)^k * y^(2*k+1) / (((2*k+1).factorial : ℕ) : ℝ) <;> have htabs : |t| ≤ 2 := (by rw [abs_of_nonneg ht0]; exact ht2)
  have hy4 : |y| ≤ 4 := by
    rw [abs_mul]; have := mul_le_mul htabs hqn_abs (abs_nonneg qn) (by norm_num); linarith
  have htrigC : |Real.cos x - Cq| ≤ 1/10000000 := by
    have h1 := Real.abs_cos_sub_cos_le x y <;> have h2 := cos_taylor24 y (by linarith)
    have hrem : 2 * |y|^24 / ((Nat.factorial 24 : ℕ) : ℝ) ≤ 1/100000000 := by
      have h24 : |y|^24 ≤ 4^24 := pow_le_pow_left₀ (abs_nonneg y) hy4 24 <;> have hfacpos : (0:ℝ) < ((Nat.factorial 24 : ℕ) : ℝ) := (by positivity)
      have hb : 2 * (4:ℝ)^24 / ((Nat.factorial 24 : ℕ) : ℝ) ≤ 1/100000000 := by
        norm_num [Nat.factorial]
      calc 2 * |y|^24 / ((Nat.factorial 24 : ℕ) : ℝ) ≤ 2 * (4:ℝ)^24 / ((Nat.factorial 24 : ℕ) : ℝ) := by gcongr
        _ ≤ 1/100000000 := hb
    have hcosT : |Real.cos y - Cq| ≤ 1/100000000 := le_trans h2 hrem
    have hlip : |x - y| ≤ 2/100000000 := by
      have he : x - y = t * (Real.log n - qn) := (by dsimp [x, y]; ring) <;> rw [he, abs_mul, abs_of_nonneg ht0] <;> have hq := abs_sub_comm qn (Real.log n) ▸ hqn <;> have := mul_le_mul ht2 hq (abs_nonneg _) (by norm_num) <;> linarith
    calc |Real.cos x - Cq| ≤ |Real.cos x - Real.cos y| + |Real.cos y - Cq| := abs_sub_le _ _ _
      _ ≤ |x - y| + 1/100000000 := add_le_add h1 hcosT
      _ ≤ 1/10000000 := by norm_num; linarith
  have htrigS : |Real.sin x - Sq| ≤ 1/10000000 := by
    have h1 := Real.abs_sin_sub_sin_le x y <;> have h2 := sin_taylor24 y (by linarith)
    have hrem : 2 * |y|^24 / ((Nat.factorial 24 : ℕ) : ℝ) ≤ 1/100000000 := by
      have h24 : |y|^24 ≤ 4^24 := pow_le_pow_left₀ (abs_nonneg y) hy4 24 <;> have hfacpos : (0:ℝ) < ((Nat.factorial 24 : ℕ) : ℝ) := (by positivity)
      have hb : 2 * (4:ℝ)^24 / ((Nat.factorial 24 : ℕ) : ℝ) ≤ 1/100000000 := by
        norm_num [Nat.factorial]
      calc 2 * |y|^24 / ((Nat.factorial 24 : ℕ) : ℝ) ≤ 2 * (4:ℝ)^24 / ((Nat.factorial 24 : ℕ) : ℝ) := by gcongr
        _ ≤ 1/100000000 := hb
    have hsinT : |Real.sin y - Sq| ≤ 1/100000000 := le_trans h2 hrem
    have hlip : |x - y| ≤ 2/100000000 := by
      have he : x - y = t * (Real.log n - qn) := (by dsimp [x, y]; ring) <;> rw [he, abs_mul, abs_of_nonneg ht0] <;> have hq := abs_sub_comm qn (Real.log n) ▸ hqn <;> have := mul_le_mul ht2 hq (abs_nonneg _) (by norm_num) <;> linarith
    calc |Real.sin x - Sq| ≤ |Real.sin x - Real.sin y| + |Real.sin y - Sq| := abs_sub_le _ _ _
      _ ≤ |x - y| + 1/100000000 := add_le_add h1 hsinT
      _ ≤ 1/10000000 := by norm_num; linarith
  set r : ℝ := n ^ (-(3/2:ℝ))
  have hr_le1 : r ≤ 1 := by
    dsimp [r] <;> exact Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast hn) (by norm_num)
  have hr0 : 0 ≤ r := Real.rpow_nonneg (by positivity) _
  have hCq_le : |Cq| ≤ 2 := by
    have := htrigC <;> have hcos := Real.abs_cos_le_one x <;> rw [abs_le] at this ⊢ <;> constructor <;> linarith [abs_le.mp hcos]
  have hSq_le : |Sq| ≤ 2 := by
    have := htrigS <;> have hsin := Real.abs_sin_le_one x <;> rw [abs_le] at this ⊢ <;> constructor <;> linarith [abs_le.mp hsin]
  have hre : |r * Real.cos x - rn * Cq| ≤ 3/10000000 := by
    have h1 : |r - rn| ≤ 1/100000000 := (by rw [abs_sub_comm]; exact hrn)
    have hrn2 : |rn| ≤ 2 := by
      have h2 : |rn| ≤ |rn - r| + |r| := by
        have := abs_add_le (rn - r) r <;> simpa [sub_add_cancel] using this
      have hrabs : |r| = r := abs_of_nonneg hr0 <;> linarith [hrn, h2, hr_le1, hr0]
    have hcos := Real.abs_cos_le_one x
    calc |r * Real.cos x - rn * Cq| = |(r - rn) * Real.cos x + rn * (Real.cos x - Cq)| := by ring_nf
      _ ≤ |(r - rn) * Real.cos x| + |rn * (Real.cos x - Cq)| := abs_add_le _ _
      _ = |r - rn| * |Real.cos x| + |rn| * |Real.cos x - Cq| := by rw [abs_mul, abs_mul]
      _ ≤ (1/100000000) * 1 + 2 * (1/10000000) := by gcongr
      _ ≤ 3/10000000 := by norm_num
  have him : |r * Real.sin x - rn * Sq| ≤ 3/10000000 := by
    have h1 : |r - rn| ≤ 1/100000000 := (by rw [abs_sub_comm]; exact hrn)
    have hrn2 : |rn| ≤ 2 := by
      have h2 : |rn| ≤ |rn - r| + |r| := by
        have := abs_add_le (rn - r) r <;> simpa [sub_add_cancel] using this
      have hrabs : |r| = r := abs_of_nonneg hr0 <;> linarith [hrn, h2, hr_le1, hr0]
    have hsin := Real.abs_sin_le_one x
    calc |r * Real.sin x - rn * Sq| = |(r - rn) * Real.sin x + rn * (Real.sin x - Sq)| := by ring_nf
      _ ≤ |(r - rn) * Real.sin x| + |rn * (Real.sin x - Sq)| := abs_add_le _ _
      _ = |r - rn| * |Real.sin x| + |rn| * |Real.sin x - Sq| := by rw [abs_mul, abs_mul]
      _ ≤ (1/100000000) * 1 + 2 * (1/10000000) := by gcongr
      _ ≤ 3/10000000 := by norm_num
  have htarget : (r : ℂ) * ((Real.cos x : ℂ) + (Real.sin x : ℂ) * I) - (((rn * Cq : ℝ) : ℂ) + (((rn * Sq : ℝ) : ℂ) * I)) = ((r * Real.cos x - rn * Cq : ℝ) : ℂ) + ((r * Real.sin x - rn * Sq : ℝ) : ℂ) * I := by
    push_cast; ring
  rw [htarget]
  calc ‖((r * Real.cos x - rn * Cq : ℝ) : ℂ) + ((r * Real.sin x - rn * Sq : ℝ) : ℂ) * I‖ ≤ |(r * Real.cos x - rn * Cq : ℝ)| + |(r * Real.sin x - rn * Sq : ℝ)| := by
        exact complex_pair_norm_le (r * Real.cos x - rn * Cq) (r * Real.sin x - rn * Sq)
    _ ≤ 3/10000000 + 3/10000000 := add_le_add hre him
    _ ≤ 1/1000000 := by norm_num
private lemma arctan_split (t : ℝ) (ht0 : 0 ≤ t) (ht2 : t ≤ 2) : Real.arctan (2*t/3) = Real.arctan (1/2) + Real.arctan ((4*t-3)/(6+2*t)) := by
  have hden : 0 < 6 + 2*t := (by linarith)
  have hyabs : |(4*t-3)/(6+2*t)| ≤ 1/2 := by
    rw [abs_le] <;> constructor
    · rw [show (-(1/2:ℝ)) = (-1)/2 by norm_num, le_div_iff₀ hden]
      nlinarith
    · rw [div_le_iff₀ hden]
      nlinarith
  have hprod : (1/2) * ((4*t-3)/(6+2*t)) < 1 := by
    have h := abs_le.mp hyabs <;> nlinarith
  rw [Real.arctan_add hprod] <;> congr 1 <;> field_simp [hden.ne'] <;> ring
private lemma tan_term_approx (t qpi ch sh : ℝ) (ht0 : 0 ≤ t) (ht2 : t ≤ 2) (hqpi : |qpi - Real.pi| ≤ 1/1000000000) (hch : |ch - Real.cosh (Real.pi * t)| ≤ 1/20000) (hsh : |sh - Real.sinh (Real.pi * t)| ≤ 1/20000) : |(-(Real.pi / 2) / Real.cosh (Real.pi * t)) - (-(qpi / 2) / ch)| ≤ 1/5000 ∧ |(-(Real.pi / 2) * (Real.sinh (Real.pi * t) / Real.cosh (Real.pi * t))) - (-(qpi / 2) * (sh / ch))| ≤ 1/5000 := by
  set C : ℝ := Real.cosh (Real.pi * t) <;> set S : ℝ := Real.sinh (Real.pi * t) <;> have hCpos : 0 < C := Real.cosh_pos _ <;> have hCge1 : 1 ≤ C := Real.one_le_cosh _ <;> have hchb := abs_le.mp hch <;> have hshb := abs_le.mp hsh <;> have hhpos : 0 < ch := (by linarith) <;> have hhge : (19999/20000 : ℝ) ≤ ch := (by linarith [hchb.1, hCge1]) <;> have hqpi_b := abs_le.mp hqpi <;> have hpi_le : Real.pi ≤ 3.15 := le_of_lt Real.pi_lt_d2
  have hqpi_abs : |qpi| ≤ 3.16 := by
    rw [abs_le]; constructor <;> linarith [Real.pi_gt_d2]
  have hSabs : |S| ≤ C := by
    have hsq := Real.cosh_sq_sub_sinh_sq (Real.pi * t) <;> have hC2 : C^2 = S^2 + 1 := (by dsimp [C, S]; linarith) <;> rw [abs_le] <;> constructor <;> nlinarith [sq_nonneg (S - C), sq_nonneg (S + C), hCpos]
  constructor
  · have hnum : |qpi * C - Real.pi * ch| ≤ (1/1000000000) * C + Real.pi * (1/20000) := by
      have he : qpi * C - Real.pi * ch = (qpi - Real.pi) * C + Real.pi * (C - ch) := (by ring) <;> rw [he]
      calc |(qpi - Real.pi) * C + Real.pi * (C - ch)| ≤ |(qpi - Real.pi) * C| + |Real.pi * (C - ch)| := abs_add_le _ _
        _ = |qpi - Real.pi| * |C| + |Real.pi| * |C - ch| := by rw [abs_mul, abs_mul]
        _ ≤ (1/1000000000) * C + Real.pi * (1/20000) := by
            rw [abs_of_pos hCpos, abs_of_pos Real.pi_pos] <;> have h1 : |C - ch| ≤ 1/20000 := (by rw [abs_sub_comm]; exact hch)
            have h2 : |qpi - Real.pi| * C ≤ (1/1000000000) * C := by
              exact mul_le_mul_of_nonneg_right (by simpa [abs_sub_comm] using hqpi) hCpos.le
            have h3 : Real.pi * |C - ch| ≤ Real.pi * (1/20000) := mul_le_mul_of_nonneg_left h1 Real.pi_pos.le <;> linarith
    have heq : (-(Real.pi / 2) / C) - (-(qpi / 2) / ch) = (qpi * C - Real.pi * ch) / (2 * C * ch) := by
      field_simp [hCpos.ne', hhpos.ne'] <;> ring
    rw [heq, abs_div, abs_of_pos (by positivity : 0 < 2 * C * ch)] <;> have hden : C ≤ 2 * C * ch := (by nlinarith [hCpos, hhge])
    have hbound : |qpi * C - Real.pi * ch| / (2 * C * ch) ≤ ((1/1000000000) * C + Real.pi * (1/20000)) / C := by
      apply div_le_div₀ (by positivity) hnum (by positivity) hden
    refine le_trans hbound ?_ <;> rw [add_div]
    have h2 : Real.pi * (1/20000) / C ≤ Real.pi * (1/20000) := by
      rw [div_le_iff₀ hCpos] <;> nlinarith [Real.pi_pos, hCge1]
    have h1 : (1/1000000000) * C / C = 1/1000000000 := by
      field_simp [hCpos.ne']
    rw [h1] <;> linarith [hpi_le]
  · have hdiff : |sh * C - S * ch| ≤ C / 10000 := by
      have he : sh * C - S * ch = (sh - S) * C + S * (C - ch) := (by ring) <;> rw [he]
      calc |(sh - S) * C + S * (C - ch)| ≤ |(sh - S) * C| + |S * (C - ch)| := abs_add_le _ _
        _ = |sh - S| * |C| + |S| * |C - ch| := by rw [abs_mul, abs_mul]
        _ ≤ (1/20000) * C + C * (1/20000) := by
            rw [abs_of_pos hCpos] <;> have h1 : |sh - S| ≤ 1/20000 := hsh <;> have h2 : |C - ch| ≤ 1/20000 := (by rw [abs_sub_comm]; exact hch) <;> exact add_le_add (mul_le_mul_of_nonneg_right h1 hCpos.le) (mul_le_mul hSabs h2 (abs_nonneg _) (le_trans (abs_nonneg _) hSabs))
        _ = C / 10000 := by ring
    have hnum : |qpi * sh * C - Real.pi * S * ch| ≤ |qpi| * (C / 10000) + (1/1000000000) * C * ch := by
      have he : qpi * sh * C - Real.pi * S * ch = qpi * (sh * C - S * ch) + (qpi - Real.pi) * S * ch := (by ring) <;> rw [he]
      calc |qpi * (sh * C - S * ch) + (qpi - Real.pi) * S * ch| ≤ |qpi * (sh * C - S * ch)| + |(qpi - Real.pi) * S * ch| := abs_add_le _ _
        _ = |qpi| * |sh * C - S * ch| + |qpi - Real.pi| * |S| * |ch| := by
            simp only [abs_mul]
        _ ≤ |qpi| * (C / 10000) + (1/1000000000) * C * ch := by
            have h1 : |qpi| * |sh * C - S * ch| ≤ |qpi| * (C / 10000) := mul_le_mul_of_nonneg_left hdiff (abs_nonneg _)
            have h2 : |qpi - Real.pi| * |S| * |ch| ≤ (1/1000000000) * C * ch := by
              rw [abs_of_pos hhpos] <;> have hq := hqpi <;> have hle1 : |qpi - Real.pi| * |S| ≤ (1/1000000000) * C := mul_le_mul hq hSabs (abs_nonneg S) (by positivity) <;> have hle2 := mul_le_mul_of_nonneg_right hle1 hhpos.le <;> linarith
            linarith
    have heq : (-(Real.pi / 2) * (S / C)) - (-(qpi / 2) * (sh / ch)) = (qpi * sh * C - Real.pi * S * ch) / (2 * C * ch) := by
      field_simp [hCpos.ne', hhpos.ne'] <;> ring
    rw [heq, abs_div, abs_of_pos (by positivity : 0 < 2 * C * ch)]
    have hbound : |qpi * sh * C - Real.pi * S * ch| / (2 * C * ch) ≤ (|qpi| * (C / 10000) + (1/1000000000) * C * ch) / (2 * C * ch) := by
      gcongr
    refine le_trans hbound ?_
    have hsplit : (|qpi| * (C / 10000) + (1/1000000000) * C * ch) / (2 * C * ch) = |qpi| / (20000 * ch) + 1/2000000000 := by
      field_simp [hCpos.ne', hhpos.ne']; ring
    rw [hsplit]
    have hq : |qpi| / (20000 * ch) ≤ 3.16 / (20000 * (19999/20000)) := by
      apply div_le_div₀ (by positivity) hqpi_abs (by positivity) (by nlinarith [hhge])
    have hnumq : (3.16 : ℝ) / (20000 * (19999/20000)) ≤ 16/100000 := (by norm_num) <;> have hsmall : (1/2000000000 : ℝ) ≤ 1/100000000 := (by norm_num) <;> linarith
private lemma pair_inv_eq2 (x y : ℝ) (h : x^2 + y^2 ≠ 0) : ((x / (x^2 + y^2) : ℝ) : ℂ) + (((-y / (x^2 + y^2) : ℝ) : ℂ)) * I = ((x : ℂ) + (y : ℂ) * I)⁻¹ := by
  have hC : ((x : ℂ) + (y : ℂ) * I) ≠ 0 := by
    intro hz; apply h <;> have hre := congrArg Complex.re hz <;> have him := congrArg Complex.im hz <;> simp [Complex.add_re, Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im] at hre him <;> nlinarith
  have hLre : (((x / (x^2 + y^2) : ℝ) : ℂ) + (((-y / (x^2 + y^2) : ℝ) : ℂ)) * I).re = x / (x^2 + y^2) := by
    simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero, mul_one, sub_zero, add_zero, Complex.neg_re]
  have hLim : (((x / (x^2 + y^2) : ℝ) : ℂ) + (((-y / (x^2 + y^2) : ℝ) : ℂ)) * I).im = -y / (x^2 + y^2) := by
    simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero, mul_one, zero_add, add_zero, Complex.neg_im]
  have hRre : ((x : ℂ) + (y : ℂ) * I).re = x := by
    simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero, mul_one, sub_zero, add_zero]
  have hRim : ((x : ℂ) + (y : ℂ) * I).im = y := by
    simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero, mul_one, zero_add, add_zero]
  have hns : Complex.normSq ((x : ℂ) + (y : ℂ) * I) = x^2 + y^2 := by
    rw [Complex.normSq_apply, hRre, hRim]; ring
  apply Complex.ext
  · rw [hLre, Complex.inv_re, hns, hRre]
  · rw [hLim, Complex.inv_im, hns, hRim]
private lemma cpow_four_eq_sq (z : ℂ) : (4:ℂ)^(-z) = ((2:ℂ)^(-z))^2 := by
  have h4a : (2:ℂ)^(2 * (-z)) = ((2:ℂ)^2)^(-z) := Complex.natCast_cpow_natCast_mul 2 2 (-z)
  have h4b : (2:ℂ)^(2 * (-z)) = ((2:ℂ)^(-z))^2 := by
    simpa [mul_comm] using Complex.cpow_nat_mul (2:ℂ) 2 (-z)
  have h4c : (4:ℂ) = (2:ℂ)^2 := (by norm_num) <;> rw [h4c, ← h4a, h4b]
private lemma M6_deriv_val_eq (z : ℂ) (hz : z ≠ 1) : deriv (fun w : ℂ => 1 + (2:ℂ)^(-w) + (3:ℂ)^(-w) + (4:ℂ)^(-w) + (5:ℂ)^(-w) * ((1/2 : ℂ) + 5/(w-1) + w/60 - w*(w+1)*(w+2)/90000 + w*(w+1)*(w+2)*(w+3)*(w+4)/94500000)) z = -Complex.log 2 * (2:ℂ)^(-z) - Complex.log 3 * (3:ℂ)^(-z) - (2 * Complex.log 2) * ((2:ℂ)^(-z))^2 + (5:ℂ)^(-z) * ((-5/(z-1)^2 + 1/60 - (3*z^2+6*z+2)/90000 + (5*z^4+40*z^3+105*z^2+100*z+24)/94500000) - Complex.log 5 * ((1/2 : ℂ) + 5/(z-1) + z/60 - z*(z+1)*(z+2)/90000 + z*(z+1)*(z+2)*(z+3)*(z+4)/94500000)) := by
  have h := (hasDerivAt_M6 z hz).deriv <;> rw [h] <;> have h4 : (4:ℂ)^(-z) = ((2:ℂ)^(-z))^2 := cpow_four_eq_sq z
  have hlog4 : Complex.log (4:ℂ) = 2 * Complex.log (2:ℂ) := by
    have hh : Complex.log (4:ℂ) = (Real.log 4 : ℂ) := (Complex.ofReal_log (x := 4) (by norm_num)).symm <;> have hh2 : Complex.log (2:ℂ) = (Real.log 2 : ℂ) := (Complex.ofReal_log (x := 2) (by norm_num)).symm <;> rw [hh, hh2]
    have h24 : Real.log 4 = 2 * Real.log 2 := by
      rw [show (4:ℝ) = 2^2 by norm_num, Real.log_pow]; norm_num
    rw [h24]; push_cast; ring
  simpa [h4, hlog4]
private lemma Q5_norm_bound (t : ℝ) (ht0 : 0 ≤ t) (ht2 : t ≤ 2) : ‖(1/2 : ℂ) + 5/(((3/2:ℂ) - (t:ℂ)*I) - 1) + ((3/2:ℂ) - (t:ℂ)*I)/60 - ((3/2:ℂ) - (t:ℂ)*I)*(((3/2:ℂ) - (t:ℂ)*I)+1)*(((3/2:ℂ) - (t:ℂ)*I)+2)/90000 + ((3/2:ℂ) - (t:ℂ)*I)*(((3/2:ℂ) - (t:ℂ)*I)+1)*(((3/2:ℂ) - (t:ℂ)*I)+2)* (((3/2:ℂ) - (t:ℂ)*I)+3)*(((3/2:ℂ) - (t:ℂ)*I)+4)/94500000‖ ≤ 12 := by
  let s : ℂ := (3/2:ℂ) - (t:ℂ)*I
  have hs3 : ‖s‖ ≤ 3 := by
    have hre : s.re = 3/2 := (by change ((3/2:ℂ) - (t:ℂ)*I).re = 3/2; simp) <;> have him : s.im = -t := (by change ((3/2:ℂ) - (t:ℂ)*I).im = -t; simp)
    have hsq : ‖s‖^2 = (3/2)^2 + t^2 := by
      rw [Complex.sq_norm, Complex.normSq_apply, hre, him]; ring
    have ht2sq : t^2 ≤ 4 := (by nlinarith [ht0, ht2]) <;> nlinarith [hsq, ht2sq, norm_nonneg s]
  have hs1 : (1/2:ℝ) ≤ ‖s - 1‖ := by
    have hre : (s - 1).re = 1/2 := (by change ((3/2:ℂ) - (t:ℂ)*I - 1).re = 1/2; simp; norm_num) <;> have h := Complex.abs_re_le_norm (s - 1) <;> rw [hre] at h <;> simpa [abs_of_pos (by norm_num : (0:ℝ) < 1/2)] using h
  have hnorm_s1 : ‖5/(s-1)‖ ≤ 10 := by
    have hpos : 0 < ‖s - 1‖ := (by linarith) <;> rw [norm_div, show ‖(5:ℂ)‖ = 5 by norm_num, div_le_iff₀ hpos] <;> linarith [hs1]
  have hterm1 : ‖s/60‖ ≤ 1/20 := by
    rw [norm_div, show ‖(60:ℂ)‖ = 60 by norm_num, div_le_iff₀ (by norm_num : (0:ℝ) < 60)] <;> linarith [hs3]
  have h1s : ‖s + 1‖ ≤ 4 := by
    have := norm_add_le s (1:ℂ) <;> have hn : ‖(1:ℂ)‖ = 1 := (by norm_num) <;> linarith
  have h2s : ‖s + 2‖ ≤ 5 := by
    have := norm_add_le s (2:ℂ) <;> have hn : ‖(2:ℂ)‖ = 2 := (by norm_num) <;> linarith
  have h3s : ‖s + 3‖ ≤ 6 := by
    have := norm_add_le s (3:ℂ) <;> have hn : ‖(3:ℂ)‖ = 3 := (by norm_num) <;> linarith
  have h4s : ‖s + 4‖ ≤ 7 := by
    have := norm_add_le s (4:ℂ) <;> have hn : ‖(4:ℂ)‖ = 4 := (by norm_num) <;> linarith
  have hp3 : ‖s*(s+1)*(s+2)‖ ≤ 60 := by
    calc ‖s*(s+1)*(s+2)‖ = ‖s‖ * ‖s+1‖ * ‖s+2‖ := by simp [norm_mul]
      _ ≤ 3*4*5 := by gcongr
      _ = 60 := by norm_num
  have hp5 : ‖s*(s+1)*(s+2)*(s+3)*(s+4)‖ ≤ 2520 := by
    calc ‖s*(s+1)*(s+2)*(s+3)*(s+4)‖ = ‖s‖*‖s+1‖*‖s+2‖*‖s+3‖*‖s+4‖ := by simp [norm_mul]
      _ ≤ 3*4*5*6*7 := by gcongr
      _ = 2520 := by norm_num
  have ht3 : ‖s*(s+1)*(s+2)/90000‖ ≤ 1/1000 := by
    rw [norm_div, show ‖(90000:ℂ)‖ = 90000 by norm_num, div_le_iff₀ (by norm_num : (0:ℝ) < 90000)] <;> exact le_trans hp3 (by norm_num)
  have ht5 : ‖s*(s+1)*(s+2)*(s+3)*(s+4)/94500000‖ ≤ 1/30000 := by
    rw [norm_div, show ‖(94500000:ℂ)‖ = 94500000 by norm_num, div_le_iff₀ (by norm_num : (0:ℝ) < 94500000)] <;> exact le_trans hp5 (by norm_num)
  have hsum : ‖(1/2 : ℂ) + 5/(s-1) + s/60 - s*(s+1)*(s+2)/90000 + s*(s+1)*(s+2)*(s+3)*(s+4)/94500000‖ ≤ 12 := by
    have h1 := norm_add_le ((1/2 : ℂ) + 5/(s-1) + s/60 - s*(s+1)*(s+2)/90000) (s*(s+1)*(s+2)*(s+3)*(s+4)/94500000) <;> have h2 := norm_sub_le ((1/2 : ℂ) + 5/(s-1) + s/60) (s*(s+1)*(s+2)/90000) <;> have h3 := norm_add_le ((1/2 : ℂ) + 5/(s-1)) (s/60) <;> have h4 := norm_add_le (1/2 : ℂ) (5/(s-1)) <;> have hc : ‖(1/2 : ℂ)‖ = 1/2 := (by norm_num) <;> linarith [h1, h2, h3, h4, hc, hnorm_s1, hterm1, ht3, ht5]
  simpa [s] using hsum
private lemma Q5p_norm_bound (t : ℝ) (ht0 : 0 ≤ t) (ht2 : t ≤ 2) : ‖-5/(((3/2:ℂ) - (t:ℂ)*I) - 1)^2 + 1/60 - (3*((3/2:ℂ) - (t:ℂ)*I)^2 + 6*((3/2:ℂ) - (t:ℂ)*I) + 2)/90000 + (5*((3/2:ℂ) - (t:ℂ)*I)^4 + 40*((3/2:ℂ) - (t:ℂ)*I)^3 + 105*((3/2:ℂ) - (t:ℂ)*I)^2 + 100*((3/2:ℂ) - (t:ℂ)*I) + 24)/94500000‖ ≤ 21 := by
  let s : ℂ := (3/2:ℂ) - (t:ℂ)*I
  have hs3 : ‖s‖ ≤ 3 := by
    have hre : s.re = 3/2 := (by change ((3/2:ℂ) - (t:ℂ)*I).re = 3/2; simp) <;> have him : s.im = -t := (by change ((3/2:ℂ) - (t:ℂ)*I).im = -t; simp)
    have hsq : ‖s‖^2 = (3/2)^2 + t^2 := by
      rw [Complex.sq_norm, Complex.normSq_apply, hre, him]; ring
    have ht2sq : t^2 ≤ 4 := (by nlinarith [ht0, ht2]) <;> nlinarith [hsq, ht2sq, norm_nonneg s]
  have hs1 : (1/2:ℝ) ≤ ‖s - 1‖ := by
    have hre : (s - 1).re = 1/2 := (by change ((3/2:ℂ) - (t:ℂ)*I - 1).re = 1/2; simp; norm_num) <;> have h := Complex.abs_re_le_norm (s - 1) <;> rw [hre] at h <;> simpa [abs_of_pos (by norm_num : (0:ℝ) < 1/2)] using h
  have hterm_inv : ‖-5/(s-1)^2‖ ≤ 20 := by
    rw [norm_div, norm_neg, show ‖(5:ℂ)‖ = 5 by norm_num, norm_pow] <;> have hpos : 0 < ‖s-1‖^2 := (by nlinarith [hs1]) <;> rw [div_le_iff₀ hpos] <;> nlinarith [hs1]
  have hterm_lin : ‖(1/60:ℂ)‖ ≤ 1/60 := (by norm_num)
  have hpoly2 : ‖3*s^2 + 6*s + 2‖ ≤ 47 := by
    have h := norm_add_le (3*s^2 + 6*s) (2:ℂ) <;> have h2 := norm_add_le (3*s^2) (6*s) <;> have hn2 : ‖(2:ℂ)‖ = 2 := (by norm_num) <;> have hs0 : 0 ≤ ‖s‖ := norm_nonneg s
    have hn3 : ‖3*s^2‖ ≤ 27 := by
      rw [norm_mul, norm_pow]; norm_num <;> nlinarith [hs3, hs0]
    have hn6 : ‖6*s‖ ≤ 18 := by
      rw [norm_mul]; norm_num; linarith
    linarith [h, h2, hn2, hn3, hn6]
  have hpoly4 : ‖5*s^4 + 40*s^3 + 105*s^2 + 100*s + 24‖ ≤ 2800 := by
    have h1 := norm_add_le (5*s^4 + 40*s^3 + 105*s^2 + 100*s) (24:ℂ) <;> have h2 := norm_add_le (5*s^4 + 40*s^3 + 105*s^2) (100*s) <;> have h3 := norm_add_le (5*s^4 + 40*s^3) (105*s^2) <;> have h4 := norm_add_le (5*s^4) (40*s^3) <;> have hs0 : 0 ≤ ‖s‖ := norm_nonneg s
    have hs2 : ‖s^2‖ ≤ 9 := by
      rw [norm_pow]; calc ‖s‖^2 ≤ 3^2 := pow_le_pow_left₀ hs0 hs3 2
        _ = 9 := by norm_num
    have hs3p : ‖s^3‖ ≤ 27 := by
      rw [norm_pow]; calc ‖s‖^3 ≤ 3^3 := pow_le_pow_left₀ hs0 hs3 3
        _ = 27 := by norm_num
    have hs4 : ‖s^4‖ ≤ 81 := by
      rw [norm_pow]; calc ‖s‖^4 ≤ 3^4 := pow_le_pow_left₀ hs0 hs3 4
        _ = 81 := by norm_num
    have hn5 : ‖5*s^4‖ ≤ 405 := by
      rw [norm_mul, show ‖(5:ℂ)‖ = 5 by norm_num]; linarith
    have hn40 : ‖40*s^3‖ ≤ 1080 := by
      rw [norm_mul, show ‖(40:ℂ)‖ = 40 by norm_num]; linarith
    have hn105 : ‖105*s^2‖ ≤ 945 := by
      rw [norm_mul, show ‖(105:ℂ)‖ = 105 by norm_num]; linarith
    have hn100 : ‖100*s‖ ≤ 300 := by
      rw [norm_mul, show ‖(100:ℂ)‖ = 100 by norm_num]; linarith
    have hn24 : ‖(24:ℂ)‖ = 24 := (by norm_num) <;> linarith [h1, h2, h3, h4, hn5, hn40, hn105, hn100, hn24]
  have ht2b : ‖(3*s^2 + 6*s + 2)/90000‖ ≤ 1/1000 := by
    rw [norm_div, show ‖(90000:ℂ)‖ = 90000 by norm_num, div_le_iff₀ (by norm_num : (0:ℝ) < 90000)] <;> exact le_trans hpoly2 (by norm_num)
  have ht4b : ‖(5*s^4 + 40*s^3 + 105*s^2 + 100*s + 24)/94500000‖ ≤ 1/10000 := by
    rw [norm_div, show ‖(94500000:ℂ)‖ = 94500000 by norm_num, div_le_iff₀ (by norm_num : (0:ℝ) < 94500000)] <;> exact le_trans hpoly4 (by norm_num)
  have hsum : ‖-5/(s-1)^2 + 1/60 - (3*s^2+6*s+2)/90000 + (5*s^4+40*s^3+105*s^2+100*s+24)/94500000‖ ≤ 21 := by
    have h1 := norm_add_le (-5/(s-1)^2 + 1/60 - (3*s^2+6*s+2)/90000) ((5*s^4+40*s^3+105*s^2+100*s+24)/94500000) <;> have h2 := norm_sub_le (-5/(s-1)^2 + 1/60) ((3*s^2+6*s+2)/90000) <;> have h3 := norm_add_le (-5/(s-1)^2) (1/60 : ℂ) <;> linarith [h1, h2, h3, hterm_inv, hterm_lin, ht2b, ht4b]
  simpa [s] using hsum
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem grid_cert : ∀ k : Fin 275, let qlog2 : ℚ := (69314718055 : ℚ) / 100000000000; let qlog3 : ℚ := (1098612288668 : ℚ) / 1000000000000; let qlog5 : ℚ := (1609437912434 : ℚ) / 1000000000000; let qlog2pi : ℚ := (1837877066409 : ℚ) / 1000000000000; let qatanhalf : ℚ := (463647609001 : ℚ) / 1000000000000; let qpi : ℚ := (3141592653589793238465 : ℚ) / 1000000000000000000000; let qr2 : ℚ := (353553390593 : ℚ) / 1000000000000; let qr3 : ℚ := (192450089729 : ℚ) / 1000000000000; let qr5 : ℚ := (89442719099 : ℚ) / 1000000000000; let cpAdd : ℚ × ℚ → ℚ × ℚ → ℚ × ℚ := fun z w => (z.1 + w.1, z.2 + w.2); let cpSub : ℚ × ℚ → ℚ × ℚ → ℚ × ℚ := fun z w => (z.1 - w.1, z.2 - w.2); let cpMul : ℚ × ℚ → ℚ × ℚ → ℚ × ℚ := fun z w => (z.1 * w.1 - z.2 * w.2, z.1 * w.2 + z.2 * w.1); let cpInv : ℚ × ℚ → ℚ × ℚ := fun z => (z.1 / (z.1^2 + z.2^2), -z.2 / (z.1^2 + z.2^2)); let cpDiv : ℚ × ℚ → ℚ × ℚ → ℚ × ℚ := fun z w => cpMul z (cpInv w); let cpScale : ℚ → ℚ × ℚ → ℚ × ℚ := fun a z => (a * z.1, a * z.2); let cpC : ℚ → ℚ × ℚ := fun a => (a, (0:ℚ)); let cosP : ℚ → ℚ → ℚ := fun t q => (List.range 12).foldl (fun acc k => acc + ((-1:ℚ)^k * (t*q)^(2*k) / (((2*k).factorial : ℕ) : ℚ))) 0; let sinP : ℚ → ℚ → ℚ := fun t q => (List.range 12).foldl (fun acc k => acc + ((-1:ℚ)^k * (t*q)^(2*k+1) / (((2*k+1).factorial : ℕ) : ℚ))) 0; let expP : ℚ → ℚ := fun x => (List.range 12).foldl (fun acc m => acc + (x^m / (((m.factorial : ℕ) : ℚ)))) 0; let atanhP : ℚ → ℚ := fun x => (List.range 12).foldl (fun acc i => acc + (x^(2*i+1) / ((2*i+1 : ℕ) : ℚ))) 0; let atanP : ℚ → ℚ := fun x => (List.range 12).foldl (fun acc i => acc + ((-1:ℚ)^i * x^(2*i+1) / ((2*i+1 : ℕ) : ℚ))) 0; let t : ℚ := (2 * (k : ℚ) + 1) / 275; let s : ℚ × ℚ := ((3:ℚ)/2, -t); let one : ℚ × ℚ := (1, 0); let sm1 : ℚ × ℚ := cpSub s one; let s2 : ℚ × ℚ := cpMul s s; let s3 : ℚ × ℚ := cpMul s2 s; let s4 : ℚ × ℚ := cpMul s2 s2; let prod3 : ℚ × ℚ := cpMul (cpMul s (cpAdd s one)) (cpAdd s (cpC 2)); let prod5 : ℚ × ℚ := cpMul prod3 (cpMul (cpAdd s (cpC 3)) (cpAdd s (cpC 4))); let Q5 : ℚ × ℚ := cpAdd (cpC (1/2)) (cpAdd (cpScale 5 (cpInv sm1)) (cpScale (1/60) s)); let Q5 : ℚ × ℚ := cpSub Q5 (cpScale (1/90000) prod3); let Q5 : ℚ × ℚ := cpAdd Q5 (cpScale (1/94500000) prod5); let poly2 : ℚ × ℚ := cpAdd (cpScale 3 s2) (cpAdd (cpScale 6 s) (cpC 2)); let poly4 : ℚ × ℚ := cpAdd (cpScale 5 s4) (cpAdd (cpScale 40 s3) (cpAdd (cpScale 105 s2) (cpAdd (cpScale 100 s) (cpC 24)))); let Q5p : ℚ × ℚ := cpAdd (cpScale (-5) (cpInv (cpMul sm1 sm1))) (cpC (1/60)); let Q5p : ℚ × ℚ := cpSub Q5p (cpScale (1/90000) poly2); let Q5p : ℚ × ℚ := cpAdd Q5p (cpScale (1/94500000) poly4); let c2 : ℚ × ℚ := (qr2 * cosP t qlog2, qr2 * sinP t qlog2); let c3 : ℚ × ℚ := (qr3 * cosP t qlog3, qr3 * sinP t qlog3); let c5 : ℚ × ℚ := (qr5 * cosP t qlog5, qr5 * sinP t qlog5); let c2sq : ℚ × ℚ := cpMul c2 c2; let Mq : ℚ × ℚ := cpAdd one (cpAdd c2 (cpAdd c3 (cpAdd c2sq (cpMul c5 Q5)))); let Mqp : ℚ × ℚ := cpAdd (cpScale (-qlog2) c2) (cpAdd (cpScale (-qlog3) c3) (cpAdd (cpScale (-2*qlog2) c2sq) (cpMul c5 (cpSub Q5p (cpScale qlog5 Q5))))); let xlog : ℚ := (4*t^2 - 7) / (4*t^2 + 25); let logabs : ℚ := qlog2 + atanhP xlog; let y : ℚ := (4*t - 3) / (6 + 2*t); let argq : ℚ := qatanhalf + atanP y; let inv2s_re : ℚ := ((3:ℚ)/2) / ((9:ℚ)/2 + 2*t^2); let inv2s_im : ℚ := t / ((9:ℚ)/2 + 2*t^2); let yy : ℚ := qpi * t / 8; let ep : ℚ := (expP yy)^8; let em : ℚ := (expP (-yy))^8; let chq : ℚ := (ep + em)/2; let shq : ℚ := (ep - em)/2; let tan_re : ℚ := -(qpi/2)/chq; let tan_im : ℚ := -(qpi/2)*(shq/chq); let Eq_re : ℚ := qlog2pi - logabs + inv2s_re + tan_re; let Eq_im : ℚ := argq + inv2s_im + tan_im; let Hq : ℚ × ℚ := cpAdd (cpScale (-1) (cpDiv Mqp Mq)) (Eq_re, Eq_im); (Hq.1^2 + Hq.2^2 ≤ ((17005:ℚ)/10000)^2) ∧ (Mq.1^2 + Mq.2^2 ≥ ((822:ℚ)/1000)^2) := by
  let P : Fin 275 → Prop := fun k => let qlog2 : ℚ := (69314718055 : ℚ) / 100000000000; let qlog3 : ℚ := (1098612288668 : ℚ) / 1000000000000; let qlog5 : ℚ := (1609437912434 : ℚ) / 1000000000000; let qlog2pi : ℚ := (1837877066409 : ℚ) / 1000000000000; let qatanhalf : ℚ := (463647609001 : ℚ) / 1000000000000; let qpi : ℚ := (3141592653589793238465 : ℚ) / 1000000000000000000000; let qr2 : ℚ := (353553390593 : ℚ) / 1000000000000; let qr3 : ℚ := (192450089729 : ℚ) / 1000000000000; let qr5 : ℚ := (89442719099 : ℚ) / 1000000000000; let cpAdd : ℚ × ℚ → ℚ × ℚ → ℚ × ℚ := fun z w => (z.1 + w.1, z.2 + w.2); let cpSub : ℚ × ℚ → ℚ × ℚ → ℚ × ℚ := fun z w => (z.1 - w.1, z.2 - w.2); let cpMul : ℚ × ℚ → ℚ × ℚ → ℚ × ℚ := fun z w => (z.1 * w.1 - z.2 * w.2, z.1 * w.2 + z.2 * w.1); let cpInv : ℚ × ℚ → ℚ × ℚ := fun z => (z.1 / (z.1^2 + z.2^2), -z.2 / (z.1^2 + z.2^2)); let cpDiv : ℚ × ℚ → ℚ × ℚ → ℚ × ℚ := fun z w => cpMul z (cpInv w); let cpScale : ℚ → ℚ × ℚ → ℚ × ℚ := fun a z => (a * z.1, a * z.2); let cpC : ℚ → ℚ × ℚ := fun a => (a, (0:ℚ)); let cosP : ℚ → ℚ → ℚ := fun t q => (List.range 12).foldl (fun acc k => acc + ((-1:ℚ)^k * (t*q)^(2*k) / (((2*k).factorial : ℕ) : ℚ))) 0; let sinP : ℚ → ℚ → ℚ := fun t q => (List.range 12).foldl (fun acc k => acc + ((-1:ℚ)^k * (t*q)^(2*k+1) / (((2*k+1).factorial : ℕ) : ℚ))) 0; let expP : ℚ → ℚ := fun x => (List.range 12).foldl (fun acc m => acc + (x^m / (((m.factorial : ℕ) : ℚ)))) 0; let atanhP : ℚ → ℚ := fun x => (List.range 12).foldl (fun acc i => acc + (x^(2*i+1) / ((2*i+1 : ℕ) : ℚ))) 0; let atanP : ℚ → ℚ := fun x => (List.range 12).foldl (fun acc i => acc + ((-1:ℚ)^i * x^(2*i+1) / ((2*i+1 : ℕ) : ℚ))) 0; let t : ℚ := (2 * (k : ℚ) + 1) / 275; let s : ℚ × ℚ := ((3:ℚ)/2, -t); let one : ℚ × ℚ := (1, 0); let sm1 : ℚ × ℚ := cpSub s one; let s2 : ℚ × ℚ := cpMul s s; let s3 : ℚ × ℚ := cpMul s2 s; let s4 : ℚ × ℚ := cpMul s2 s2; let prod3 : ℚ × ℚ := cpMul (cpMul s (cpAdd s one)) (cpAdd s (cpC 2)); let prod5 : ℚ × ℚ := cpMul prod3 (cpMul (cpAdd s (cpC 3)) (cpAdd s (cpC 4))); let Q5 : ℚ × ℚ := cpAdd (cpC (1/2)) (cpAdd (cpScale 5 (cpInv sm1)) (cpScale (1/60) s)); let Q5 : ℚ × ℚ := cpSub Q5 (cpScale (1/90000) prod3); let Q5 : ℚ × ℚ := cpAdd Q5 (cpScale (1/94500000) prod5); let poly2 : ℚ × ℚ := cpAdd (cpScale 3 s2) (cpAdd (cpScale 6 s) (cpC 2)); let poly4 : ℚ × ℚ := cpAdd (cpScale 5 s4) (cpAdd (cpScale 40 s3) (cpAdd (cpScale 105 s2) (cpAdd (cpScale 100 s) (cpC 24)))); let Q5p : ℚ × ℚ := cpAdd (cpScale (-5) (cpInv (cpMul sm1 sm1))) (cpC (1/60)); let Q5p : ℚ × ℚ := cpSub Q5p (cpScale (1/90000) poly2); let Q5p : ℚ × ℚ := cpAdd Q5p (cpScale (1/94500000) poly4); let c2 : ℚ × ℚ := (qr2 * cosP t qlog2, qr2 * sinP t qlog2); let c3 : ℚ × ℚ := (qr3 * cosP t qlog3, qr3 * sinP t qlog3); let c5 : ℚ × ℚ := (qr5 * cosP t qlog5, qr5 * sinP t qlog5); let c2sq : ℚ × ℚ := cpMul c2 c2; let Mq : ℚ × ℚ := cpAdd one (cpAdd c2 (cpAdd c3 (cpAdd c2sq (cpMul c5 Q5)))); let Mqp : ℚ × ℚ := cpAdd (cpScale (-qlog2) c2) (cpAdd (cpScale (-qlog3) c3) (cpAdd (cpScale (-2*qlog2) c2sq) (cpMul c5 (cpSub Q5p (cpScale qlog5 Q5))))); let xlog : ℚ := (4*t^2 - 7) / (4*t^2 + 25); let logabs : ℚ := qlog2 + atanhP xlog; let y : ℚ := (4*t - 3) / (6 + 2*t); let argq : ℚ := qatanhalf + atanP y; let inv2s_re : ℚ := ((3:ℚ)/2) / ((9:ℚ)/2 + 2*t^2); let inv2s_im : ℚ := t / ((9:ℚ)/2 + 2*t^2); let yy : ℚ := qpi * t / 8; let ep : ℚ := (expP yy)^8; let em : ℚ := (expP (-yy))^8; let chq : ℚ := (ep + em)/2; let shq : ℚ := (ep - em)/2; let tan_re : ℚ := -(qpi/2)/chq; let tan_im : ℚ := -(qpi/2)*(shq/chq); let Eq_re : ℚ := qlog2pi - logabs + inv2s_re + tan_re; let Eq_im : ℚ := argq + inv2s_im + tan_im; let Hq : ℚ × ℚ := cpAdd (cpScale (-1) (cpDiv Mqp Mq)) (Eq_re, Eq_im); (Hq.1^2 + Hq.2^2 ≤ ((17005:ℚ)/10000)^2) ∧ (Mq.1^2 + Mq.2^2 ≥ ((822:ℚ)/1000)^2)
  change ∀ k : Fin 275, P k
  have h0 : ∀ k : Fin 275, (k : ℕ) < 25 → P k := by decide +kernel
  have h1 : ∀ k : Fin 275, 25 ≤ (k : ℕ) ∧ (k : ℕ) < 50 → P k := by decide +kernel
  have h2 : ∀ k : Fin 275, 50 ≤ (k : ℕ) ∧ (k : ℕ) < 75 → P k := by decide +kernel
  have h3 : ∀ k : Fin 275, 75 ≤ (k : ℕ) ∧ (k : ℕ) < 100 → P k := by decide +kernel
  have h4 : ∀ k : Fin 275, 100 ≤ (k : ℕ) ∧ (k : ℕ) < 125 → P k := by decide +kernel
  have h5 : ∀ k : Fin 275, 125 ≤ (k : ℕ) ∧ (k : ℕ) < 150 → P k := by decide +kernel
  have h6 : ∀ k : Fin 275, 150 ≤ (k : ℕ) ∧ (k : ℕ) < 175 → P k := by decide +kernel
  have h7 : ∀ k : Fin 275, 175 ≤ (k : ℕ) ∧ (k : ℕ) < 200 → P k := by decide +kernel
  have h8 : ∀ k : Fin 275, 200 ≤ (k : ℕ) ∧ (k : ℕ) < 225 → P k := by decide +kernel
  have h9 : ∀ k : Fin 275, 225 ≤ (k : ℕ) ∧ (k : ℕ) < 250 → P k := by decide +kernel
  have h10 : ∀ k : Fin 275, 250 ≤ (k : ℕ) → P k := by decide +kernel
  intro k
  have hklt : (k : ℕ) < 275 := k.2
  by_cases c0 : (k : ℕ) < 25
  · exact h0 k c0
  by_cases c1 : (k : ℕ) < 50
  · exact h1 k ⟨by omega, c1⟩
  by_cases c2 : (k : ℕ) < 75
  · exact h2 k ⟨by omega, c2⟩
  by_cases c3 : (k : ℕ) < 100
  · exact h3 k ⟨by omega, c3⟩
  by_cases c4 : (k : ℕ) < 125
  · exact h4 k ⟨by omega, c4⟩
  by_cases c5 : (k : ℕ) < 150
  · exact h5 k ⟨by omega, c5⟩
  by_cases c6 : (k : ℕ) < 175
  · exact h6 k ⟨by omega, c6⟩
  by_cases c7 : (k : ℕ) < 200
  · exact h7 k ⟨by omega, c7⟩
  by_cases c8 : (k : ℕ) < 225
  · exact h8 k ⟨by omega, c8⟩
  by_cases c9 : (k : ℕ) < 250
  · exact h9 k ⟨by omega, c9⟩
  exact h10 k (by omega)
private lemma toC_cos_pair (r q t : ℚ) : ((((r * ((List.range 12).foldl (fun acc k => acc + ((-1:ℚ)^k * (t*q)^(2*k) / (((2*k).factorial : ℕ) : ℚ))) 0) : ℚ) : ℂ)) + (((r * ((List.range 12).foldl (fun acc k => acc + ((-1:ℚ)^k * (t*q)^(2*k+1) / (((2*k+1).factorial : ℕ) : ℚ))) 0) : ℚ) : ℂ)) * I) = ((((r : ℝ) * (∑ k ∈ Finset.range 12, (-1:ℝ)^k * ((t:ℝ)*(q:ℝ))^(2*k) / (((2*k).factorial : ℕ) : ℝ)) : ℝ) : ℂ) + (((r : ℝ) * (∑ k ∈ Finset.range 12, (-1:ℝ)^k * ((t:ℝ)*(q:ℝ))^(2*k+1) / (((2*k+1).factorial : ℕ) : ℝ)) : ℝ) : ℂ) * I) := by
  have hc : ((((List.range 12).foldl (fun acc k => acc + ((-1:ℚ)^k * (t*q)^(2*k) / (((2*k).factorial : ℕ) : ℚ))) 0 : ℚ) : ℂ)) = (((∑ k ∈ Finset.range 12, (-1:ℝ)^k * ((t:ℝ)*(q:ℝ))^(2*k) / (((2*k).factorial : ℕ) : ℝ)) : ℝ) : ℂ) := by
    exact_mod_cast rat_cos_sum_eq (t := t) (q := q)
  have hs : ((((List.range 12).foldl (fun acc k => acc + ((-1:ℚ)^k * (t*q)^(2*k+1) / (((2*k+1).factorial : ℕ) : ℚ))) 0 : ℚ) : ℂ)) = (((∑ k ∈ Finset.range 12, (-1:ℝ)^k * ((t:ℝ)*(q:ℝ))^(2*k+1) / (((2*k+1).factorial : ℕ) : ℝ)) : ℝ) : ℂ) := by
    exact_mod_cast rat_sin_sum_eq (t := t) (q := q)
  push_cast <;> rw [hc, hs] <;> push_cast <;> ring
private lemma toC_norm_sq_eq (z : ℚ × ℚ) : ‖((z.1 : ℂ) + (z.2 : ℂ) * I)‖^2 = ((z.1^2 + z.2^2 : ℚ) : ℝ) := by
  rw [Complex.sq_norm, Complex.normSq_apply] <;> simp [Complex.mul_re, Complex.mul_im] <;> ring
set_option maxHeartbeats 8000000 in
private theorem analytic_grid_bound (k : Fin 275) : ‖-(deriv riemannZeta ((3/2:ℂ) - (((2 * (k : ℝ) + 1) / 275 : ℝ) : ℂ) * I)) / riemannZeta ((3/2:ℂ) - (((2 * (k : ℝ) + 1) / 275 : ℝ) : ℂ) * I) + Complex.log (2 * (Real.pi : ℂ)) - Complex.log ((3/2:ℂ) - (((2 * (k : ℝ) + 1) / 275 : ℝ) : ℂ) * I) + 1 / (2 * ((3/2:ℂ) - (((2 * (k : ℝ) + 1) / 275 : ℝ) : ℂ) * I)) + (Real.pi : ℂ) / 2 * Complex.tan ((Real.pi : ℂ) * ((3/2:ℂ) - (((2 * (k : ℝ) + 1) / 275 : ℝ) : ℂ) * I) / 2)‖ ≤ 1.702 := by
  let t : ℝ := (2 * (k : ℝ) + 1) / 275 <;> let s : ℂ := (3/2 : ℂ) - (t : ℂ) * I <;> change ‖-(deriv riemannZeta s) / riemannZeta s + Complex.log (2 * (Real.pi : ℂ)) - Complex.log s + 1 / (2 * s) + (Real.pi : ℂ) / 2 * Complex.tan ((Real.pi : ℂ) * s / 2)‖ ≤ 1.702 <;> have ht0 : 0 ≤ t := (by dsimp [t]; positivity)
  have ht2 : t ≤ 2 := by
    dsimp [t] <;> have hk : (k : ℕ) ≤ 274 := (by have := k.2; omega) <;> have hkr : (k : ℝ) ≤ 274 := (by exact_mod_cast hk) <;> nlinarith
  have hsre : s.re = 3/2 := (by change ((3/2:ℂ) - (t:ℂ)*I).re = 3/2; simp)
  have hsim : |s.im| ≤ 2 := by
    have him : s.im = -t := (by change ((3/2:ℂ) - (t:ℂ)*I).im = -t; simp) <;> rw [him, abs_neg, abs_of_nonneg ht0]; exact ht2
  have hs1 : s ≠ 1 := by
    intro h; have := congrArg Complex.re h; rw [hsre] at this; norm_num at this
  let tQ : ℚ := (2 * (k : ℚ) + 1) / 275 <;> have htcastQ : (tQ : ℝ) = t := (by dsimp [tQ, t]; push_cast; ring) <;> let qlog2 : ℚ := (69314718055 : ℚ) / 100000000000 <;> let qlog3 : ℚ := (1098612288668 : ℚ) / 1000000000000 <;> let qlog5 : ℚ := (1609437912434 : ℚ) / 1000000000000 <;> let qlog2pi : ℚ := (1837877066409 : ℚ) / 1000000000000 <;> let qatanhalf : ℚ := (463647609001 : ℚ) / 1000000000000 <;> let qpi : ℚ := (3141592653589793238465 : ℚ) / 1000000000000000000000 <;> let qr2 : ℚ := (353553390593 : ℚ) / 1000000000000 <;> let qr3 : ℚ := (192450089729 : ℚ) / 1000000000000 <;> let qr5 : ℚ := (89442719099 : ℚ) / 1000000000000 <;> let cpAdd : ℚ × ℚ → ℚ × ℚ → ℚ × ℚ := fun z w => (z.1 + w.1, z.2 + w.2) <;> let cpSub : ℚ × ℚ → ℚ × ℚ → ℚ × ℚ := fun z w => (z.1 - w.1, z.2 - w.2) <;> let cpMul : ℚ × ℚ → ℚ × ℚ → ℚ × ℚ := fun z w => (z.1 * w.1 - z.2 * w.2, z.1 * w.2 + z.2 * w.1) <;> let cpInv : ℚ × ℚ → ℚ × ℚ := fun z => (z.1 / (z.1^2 + z.2^2), -z.2 / (z.1^2 + z.2^2)) <;> let cpDiv : ℚ × ℚ → ℚ × ℚ → ℚ × ℚ := fun z w => cpMul z (cpInv w) <;> let cpScale : ℚ → ℚ × ℚ → ℚ × ℚ := fun a z => (a * z.1, a * z.2) <;> let cpC : ℚ → ℚ × ℚ := fun a => (a, (0:ℚ)) <;> let cosP : ℚ → ℚ → ℚ := fun t q => (List.range 12).foldl (fun acc k => acc + ((-1:ℚ)^k * (t*q)^(2*k) / (((2*k).factorial : ℕ) : ℚ))) 0 <;> let sinP : ℚ → ℚ → ℚ := fun t q => (List.range 12).foldl (fun acc k => acc + ((-1:ℚ)^k * (t*q)^(2*k+1) / (((2*k+1).factorial : ℕ) : ℚ))) 0 <;> let expP : ℚ → ℚ := fun x => (List.range 12).foldl (fun acc m => acc + (x^m / (((m.factorial : ℕ) : ℚ)))) 0 <;> let atanhP : ℚ → ℚ := fun x => (List.range 12).foldl (fun acc i => acc + (x^(2*i+1) / ((2*i+1 : ℕ) : ℚ))) 0 <;> let atanP : ℚ → ℚ := fun x => (List.range 12).foldl (fun acc i => acc + ((-1:ℚ)^i * x^(2*i+1) / ((2*i+1 : ℕ) : ℚ))) 0 <;> let tC : ℚ := (2 * (k : ℚ) + 1) / 275 <;> let sQ : ℚ × ℚ := ((3:ℚ)/2, -tC) <;> let oneQ : ℚ × ℚ := (1, 0) <;> let sm1Q : ℚ × ℚ := cpSub sQ oneQ <;> let s2Q : ℚ × ℚ := cpMul sQ sQ <;> let s3Q : ℚ × ℚ := cpMul s2Q sQ <;> let s4Q : ℚ × ℚ := cpMul s2Q s2Q <;> let prod3Q : ℚ × ℚ := cpMul (cpMul sQ (cpAdd sQ oneQ)) (cpAdd sQ (cpC 2)) <;> let prod5Q : ℚ × ℚ := cpMul prod3Q (cpMul (cpAdd sQ (cpC 3)) (cpAdd sQ (cpC 4))) <;> let Q5Q0 : ℚ × ℚ := cpAdd (cpC (1/2)) (cpAdd (cpScale 5 (cpInv sm1Q)) (cpScale (1/60) sQ)) <;> let Q5Q1 : ℚ × ℚ := cpSub Q5Q0 (cpScale (1/90000) prod3Q) <;> let Q5Q : ℚ × ℚ := cpAdd Q5Q1 (cpScale (1/94500000) prod5Q) <;> let poly2Q : ℚ × ℚ := cpAdd (cpScale 3 s2Q) (cpAdd (cpScale 6 sQ) (cpC 2)) <;> let poly4Q : ℚ × ℚ := cpAdd (cpScale 5 s4Q) (cpAdd (cpScale 40 s3Q) (cpAdd (cpScale 105 s2Q) (cpAdd (cpScale 100 sQ) (cpC 24)))) <;> let Q5pQ0 : ℚ × ℚ := cpAdd (cpScale (-5) (cpInv (cpMul sm1Q sm1Q))) (cpC (1/60)) <;> let Q5pQ1 : ℚ × ℚ := cpSub Q5pQ0 (cpScale (1/90000) poly2Q) <;> let Q5pQ : ℚ × ℚ := cpAdd Q5pQ1 (cpScale (1/94500000) poly4Q) <;> let c2Q : ℚ × ℚ := (qr2 * cosP tC qlog2, qr2 * sinP tC qlog2) <;> let c3Q : ℚ × ℚ := (qr3 * cosP tC qlog3, qr3 * sinP tC qlog3) <;> let c5Q : ℚ × ℚ := (qr5 * cosP tC qlog5, qr5 * sinP tC qlog5) <;> let c2sqQ : ℚ × ℚ := cpMul c2Q c2Q <;> let Mq : ℚ × ℚ := cpAdd oneQ (cpAdd c2Q (cpAdd c3Q (cpAdd c2sqQ (cpMul c5Q Q5Q)))) <;> let Mqp : ℚ × ℚ := cpAdd (cpScale (-qlog2) c2Q) (cpAdd (cpScale (-qlog3) c3Q) (cpAdd (cpScale (-2*qlog2) c2sqQ) (cpMul c5Q (cpSub Q5pQ (cpScale qlog5 Q5Q))))) <;> let xlogQ : ℚ := (4*tC^2 - 7) / (4*tC^2 + 25) <;> let logabsQ : ℚ := qlog2 + atanhP xlogQ <;> let yQ : ℚ := (4*tC - 3) / (6 + 2*tC) <;> let argqQ : ℚ := qatanhalf + atanP yQ <;> let inv2s_reQ : ℚ := ((3:ℚ)/2) / ((9:ℚ)/2 + 2*tC^2) <;> let inv2s_imQ : ℚ := tC / ((9:ℚ)/2 + 2*tC^2) <;> let yyQ : ℚ := qpi * tC / 8 <;> let epQ : ℚ := (expP yyQ)^8 <;> let emQ : ℚ := (expP (-yyQ))^8 <;> let chqQ : ℚ := (epQ + emQ)/2 <;> let shqQ : ℚ := (epQ - emQ)/2 <;> let tan_reQ : ℚ := -(qpi/2)/chqQ <;> let tan_imQ : ℚ := -(qpi/2)*(shqQ/chqQ) <;> let Eq_reQ : ℚ := qlog2pi - logabsQ + inv2s_reQ + tan_reQ <;> let Eq_imQ : ℚ := argqQ + inv2s_imQ + tan_imQ <;> let Hq : ℚ × ℚ := cpAdd (cpScale (-1) (cpDiv Mqp Mq)) (Eq_reQ, Eq_imQ) <;> have hcert := grid_cert k <;> change (Hq.1^2 + Hq.2^2 ≤ ((17005:ℚ)/10000)^2) ∧ (Mq.1^2 + Mq.2^2 ≥ ((822:ℚ)/1000)^2) at hcert <;> let toC : ℚ × ℚ → ℂ := fun z => (z.1 : ℂ) + (z.2 : ℂ) * I
  have hAdd : ∀ z w : ℚ × ℚ, toC (cpAdd z w) = toC z + toC w := by
    intro z w; dsimp [toC, cpAdd]; push_cast; ring
  have hSub : ∀ z w : ℚ × ℚ, toC (cpSub z w) = toC z - toC w := by
    intro z w; dsimp [toC, cpSub]; push_cast; ring
  have hMul : ∀ z w : ℚ × ℚ, toC (cpMul z w) = toC z * toC w := by
    intro z w; dsimp [toC, cpMul]; push_cast; ring_nf; rw [Complex.I_sq]; ring
  have hScale : ∀ (a : ℚ) (z : ℚ × ℚ), toC (cpScale a z) = (a : ℂ) * toC z := by
    intro a z; dsimp [toC, cpScale]; push_cast; ring
  have hC : ∀ a : ℚ, toC (cpC a) = (a : ℂ) := by
    intro a; dsimp [toC, cpC]; push_cast; ring
  have hOne : toC oneQ = 1 := (by dsimp [toC, oneQ]; push_cast; ring) <;> have htQc : ((tQ : ℚ) : ℂ) = (t : ℂ) := (by exact_mod_cast htcastQ)
  have hsQ : toC sQ = s := by
    dsimp [toC, sQ, s]; push_cast; rw [htQc]; ring
  have hsm1_val : toC sm1Q = s - 1 := by
    dsimp [sm1Q, cpSub]; rw [hSub, hsQ, hOne]
  have hsm1_ne : toC sm1Q ≠ 0 := by
    rw [hsm1_val]; intro h <;> have := congrArg Complex.re h <;> simp [Complex.sub_re, hsre] at this; norm_num at this
  have hInv_gen : ∀ z : ℚ × ℚ, toC z ≠ 0 → toC (cpInv z) = (toC z)⁻¹ := by
    intro z hz
    have hreal : ((z.1:ℝ)^2 + (z.2:ℝ)^2) ≠ 0 := by
      intro h0 <;> apply hz
      have hns : Complex.normSq (toC z) = ((z.1:ℝ)^2 + (z.2:ℝ)^2) := by
        dsimp [toC]; rw [Complex.normSq_apply]; simp [Complex.mul_re, Complex.mul_im]; ring
      have hz0 : Complex.normSq (toC z) = 0 := (by rw [hns]; exact_mod_cast h0) <;> exact Complex.normSq_eq_zero.mp hz0
    have h := pair_inv_eq2 (z.1:ℝ) (z.2:ℝ) hreal <;> dsimp [toC, cpInv] <;> push_cast <;> norm_num at h ⊢ <;> exact h
  have hInv_sm1 : toC (cpInv sm1Q) = (toC sm1Q)⁻¹ := hInv_gen sm1Q hsm1_ne
  have hsm1sq_val : toC (cpMul sm1Q sm1Q) = (s - 1)^2 := by
    rw [hMul, hsm1_val]; ring
  have hsm1sq_ne : toC (cpMul sm1Q sm1Q) ≠ 0 := by
    rw [hsm1sq_val]; exact pow_ne_zero 2 (sub_ne_zero.mpr hs1)
  have hInv_sm1sq : toC (cpInv (cpMul sm1Q sm1Q)) = (toC (cpMul sm1Q sm1Q))⁻¹ := hInv_gen _ hsm1sq_ne <;> have hcert := grid_cert k <;> change (Hq.1^2 + Hq.2^2 ≤ ((17005:ℚ)/10000)^2) ∧ (Mq.1^2 + Mq.2^2 ≥ ((822:ℚ)/1000)^2) at hcert <;> have hnorm_sq := fun z : ℚ × ℚ => toC_norm_sq_eq z
  have hHq_le : ‖toC Hq‖ ≤ 17005/10000 := by
    have hsq : ‖toC Hq‖^2 ≤ ((17005:ℝ)/10000)^2 := by
      rw [toC_norm_sq_eq] <;> have h1 : ((Hq.1^2 + Hq.2^2 : ℚ) : ℝ) ≤ (((17005:ℚ)/10000)^2 : ℝ) := (by exact_mod_cast hcert.1) <;> norm_num at h1 ⊢ <;> exact h1
    nlinarith [norm_nonneg (toC Hq)]
  have hMq_ge : (822/1000 : ℝ) ≤ ‖toC Mq‖ := by
    have hsq : ((822:ℝ)/1000)^2 ≤ ‖toC Mq‖^2 := by
      rw [toC_norm_sq_eq] <;> have h2 : (((822:ℚ)/1000)^2 : ℝ) ≤ ((Mq.1^2 + Mq.2^2 : ℚ) : ℝ) := (by exact_mod_cast hcert.2) <;> norm_num at h2 ⊢ <;> exact h2
    nlinarith [norm_nonneg (toC Mq)]
  have hMq_ne : toC Mq ≠ 0 := by
    intro h; rw [h, norm_zero] at hMq_ge; norm_num at hMq_ge
  set Q5s : ℂ := (1/2 : ℂ) + 5/(s-1) + s/60 - s*(s+1)*(s+2)/90000 + s*(s+1)*(s+2)*(s+3)*(s+4)/94500000 with hQ5s_def <;> set Q5ps : ℂ := -5/(s-1)^2 + 1/60 - (3*s^2+6*s+2)/90000 + (5*s^4+40*s^3+105*s^2+100*s+24)/94500000 with hQ5ps_def
  have hQ5q : toC Q5Q = Q5s := by
    rw [hQ5s_def] <;> dsimp [Q5Q, Q5Q1, Q5Q0, prod3Q, prod5Q] <;> simp only [hAdd, hSub, hMul, hScale, hC, hInv_sm1, hsm1_val, hsQ, hOne] <;> have hden : s - 1 ≠ 0 := sub_ne_zero.mpr hs1 <;> field_simp [hden] <;> ring
  have hQ5pq : toC Q5pQ = Q5ps := by
    rw [hQ5ps_def] <;> dsimp [Q5pQ, Q5pQ1, Q5pQ0, poly2Q, poly4Q, s2Q, s3Q, s4Q] <;> simp only [hAdd, hSub, hMul, hScale, hC, hInv_sm1sq, hsm1sq_val, hsm1_val, hsQ, hOne] <;> have hden : (s - 1)^2 ≠ 0 := pow_ne_zero 2 (sub_ne_zero.mpr hs1) <;> field_simp [hden] <;> ring
  have hMq_eq : toC Mq = 1 + toC c2Q + toC c3Q + toC c2sqQ + toC c5Q * Q5s := by
    dsimp [Mq] <;> simp only [hAdd, hMul, hC, hOne, hQ5q] <;> ring
  have hMqp_eq : toC Mqp = -(qlog2:ℂ) * toC c2Q - (qlog3:ℂ) * toC c3Q - (2 * (qlog2:ℂ)) * toC c2sqQ + toC c5Q * (Q5ps - (qlog5:ℂ) * Q5s) := by
    dsimp [Mqp] <;> simp only [hAdd, hSub, hMul, hScale, hC, hQ5pq, hQ5q] <;> ring
  have hQ5_bound : ‖Q5s‖ ≤ 12 := by
    rw [hQ5s_def]; simpa [s] using Q5_norm_bound t ht0 ht2
  have hQ5p_bound : ‖Q5ps‖ ≤ 21 := by
    rw [hQ5ps_def]; simpa [s] using Q5p_norm_bound t ht0 ht2
  have hlog2b : |(qlog2:ℝ) - Real.log 2| ≤ 1/100000000 := by
    convert le_trans log2_const_bound (by norm_num : (1/3000000000:ℝ) ≤ 1/100000000) using 2 <;> dsimp [qlog2]; norm_num
  have hlog3b : |(qlog3:ℝ) - Real.log 3| ≤ 1/100000000 := by
    convert le_trans log3_const_bound (by norm_num : (1/1000000000:ℝ) ≤ 1/100000000) using 2 <;> dsimp [qlog3]; norm_num
  have hlog5b : |(qlog5:ℝ) - Real.log 5| ≤ 1/100000000 := by
    convert le_trans log5_const_bound (by norm_num : (1/1000000000:ℝ) ≤ 1/100000000) using 2 <;> dsimp [qlog5]; norm_num
  have hqlog2abs : |(qlog2:ℝ)| ≤ 2 := (by dsimp [qlog2]; norm_num) <;> have hqlog3abs : |(qlog3:ℝ)| ≤ 2 := (by dsimp [qlog3]; norm_num) <;> have hqlog5abs : |(qlog5:ℝ)| ≤ 2 := (by dsimp [qlog5]; norm_num)
  have hr2b : |(qr2:ℝ) - (2:ℝ)^(-(3/2:ℝ))| ≤ 1/100000000 := by
    convert le_trans r2_const_bound (by norm_num : (1/1000000000:ℝ) ≤ 1/100000000) using 2 <;> dsimp [qr2]; norm_num
  have hr3b : |(qr3:ℝ) - (3:ℝ)^(-(3/2:ℝ))| ≤ 1/100000000 := by
    convert le_trans r3_const_bound (by norm_num : (1/1000000000:ℝ) ≤ 1/100000000) using 2 <;> dsimp [qr3]; norm_num
  have hr5b : |(qr5:ℝ) - (5:ℝ)^(-(3/2:ℝ))| ≤ 1/100000000 := by
    convert le_trans r5_const_bound (by norm_num : (1/1000000000:ℝ) ≤ 1/100000000) using 2 <;> dsimp [qr5]; norm_num
  have hToC_c2 : toC c2Q = ((((qr2:ℝ) * (∑ k ∈ Finset.range 12, (-1:ℝ)^k * ((tC:ℝ)*(qlog2:ℝ))^(2*k) / (((2*k).factorial : ℕ) : ℝ)) : ℝ) : ℂ) + (((qr2:ℝ) * (∑ k ∈ Finset.range 12, (-1:ℝ)^k * ((tC:ℝ)*(qlog2:ℝ))^(2*k+1) / (((2*k+1).factorial : ℕ) : ℝ)) : ℝ) : ℂ) * I) := by
    dsimp [toC, c2Q, cosP, sinP] <;> exact toC_cos_pair qr2 qlog2 tC
  have hToC_c3 : toC c3Q = ((((qr3:ℝ) * (∑ k ∈ Finset.range 12, (-1:ℝ)^k * ((tC:ℝ)*(qlog3:ℝ))^(2*k) / (((2*k).factorial : ℕ) : ℝ)) : ℝ) : ℂ) + (((qr3:ℝ) * (∑ k ∈ Finset.range 12, (-1:ℝ)^k * ((tC:ℝ)*(qlog3:ℝ))^(2*k+1) / (((2*k+1).factorial : ℕ) : ℝ)) : ℝ) : ℂ) * I) := by
    dsimp [toC, c3Q, cosP, sinP] <;> exact toC_cos_pair qr3 qlog3 tC
  have hToC_c5 : toC c5Q = ((((qr5:ℝ) * (∑ k ∈ Finset.range 12, (-1:ℝ)^k * ((tC:ℝ)*(qlog5:ℝ))^(2*k) / (((2*k).factorial : ℕ) : ℝ)) : ℝ) : ℂ) + (((qr5:ℝ) * (∑ k ∈ Finset.range 12, (-1:ℝ)^k * ((tC:ℝ)*(qlog5:ℝ))^(2*k+1) / (((2*k+1).factorial : ℕ) : ℝ)) : ℝ) : ℂ) * I) := by
    dsimp [toC, c5Q, cosP, sinP] <;> exact toC_cos_pair qr5 qlog5 tC
  have htCc : (tC:ℝ) = t := (by dsimp [tC, tQ] at htcastQ ⊢; exact htcastQ)
  have hc2_approx : ‖(2:ℂ)^(-s) - toC c2Q‖ ≤ 1/1000000 := by
    rw [hToC_c2] <;> have h := cpow_nat_approx_sum 2 (by norm_num) t (qlog2:ℝ) (qr2:ℝ) ht0 ht2 hqlog2abs hlog2b hr2b <;> simpa [s, htCc] using h
  have hc3_approx : ‖(3:ℂ)^(-s) - toC c3Q‖ ≤ 1/1000000 := by
    rw [hToC_c3] <;> have h := cpow_nat_approx_sum 3 (by norm_num) t (qlog3:ℝ) (qr3:ℝ) ht0 ht2 hqlog3abs hlog3b hr3b <;> simpa [s, htCc] using h
  have hc5_approx : ‖(5:ℂ)^(-s) - toC c5Q‖ ≤ 1/1000000 := by
    rw [hToC_c5] <;> have h := cpow_nat_approx_sum 5 (by norm_num) t (qlog5:ℝ) (qr5:ℝ) ht0 ht2 hqlog5abs hlog5b hr5b <;> simpa [s, htCc] using h
  have hc2sq_eq : toC c2sqQ = toC c2Q * toC c2Q := (by dsimp [c2sqQ]; exact hMul c2Q c2Q)
  have hpow2_le : ‖(2:ℂ)^(-s)‖ ≤ 1/2 := by
    rw [show (2:ℂ) = ((2:ℝ):ℂ) by norm_num, Complex.norm_cpow_eq_rpow_re_of_pos (by norm_num : (0:ℝ)<2)] <;> have hre : (-s).re = -(3/2:ℝ) := (by dsimp [s]; simp) <;> rw [hre]
    calc (2:ℝ)^(-(3/2)) ≤ (2:ℝ)^(-1) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
      _ = 1/2 := by norm_num
  have hpow3_le : ‖(3:ℂ)^(-s)‖ ≤ 1/3 := by
    rw [show (3:ℂ) = ((3:ℝ):ℂ) by norm_num, Complex.norm_cpow_eq_rpow_re_of_pos (by norm_num : (0:ℝ)<3)] <;> have hre : (-s).re = -(3/2:ℝ) := (by dsimp [s]; simp) <;> rw [hre]
    calc (3:ℝ)^(-(3/2)) ≤ (3:ℝ)^(-1) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
      _ = 1/3 := by norm_num
  have hpow5_le : ‖(5:ℂ)^(-s)‖ ≤ 1/5 := by
    rw [show (5:ℂ) = ((5:ℝ):ℂ) by norm_num, Complex.norm_cpow_eq_rpow_re_of_pos (by norm_num : (0:ℝ)<5)] <;> have hre : (-s).re = -(3/2:ℝ) := (by dsimp [s]; simp) <;> rw [hre]
    calc (5:ℝ)^(-(3/2)) ≤ (5:ℝ)^(-1) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
      _ = 1/5 := by norm_num
  have hc2q_le : ‖toC c2Q‖ ≤ 51/100 := by
    have := norm_add_le (toC c2Q - (2:ℂ)^(-s)) ((2:ℂ)^(-s)) <;> rw [sub_add_cancel] at this <;> have h1 : ‖toC c2Q - (2:ℂ)^(-s)‖ ≤ 1/1000000 := (by rw [norm_sub_rev]; exact hc2_approx) <;> linarith [this, h1, hpow2_le]
  have hc3q_le : ‖toC c3Q‖ ≤ 51/100 := by
    have := norm_add_le (toC c3Q - (3:ℂ)^(-s)) ((3:ℂ)^(-s)) <;> rw [sub_add_cancel] at this <;> have h1 : ‖toC c3Q - (3:ℂ)^(-s)‖ ≤ 1/1000000 := (by rw [norm_sub_rev]; exact hc3_approx) <;> linarith [this, h1, hpow3_le]
  have hc5q_le : ‖toC c5Q‖ ≤ 21/100 := by
    have := norm_add_le (toC c5Q - (5:ℂ)^(-s)) ((5:ℂ)^(-s)) <;> rw [sub_add_cancel] at this <;> have h1 : ‖toC c5Q - (5:ℂ)^(-s)‖ ≤ 1/1000000 := (by rw [norm_sub_rev]; exact hc5_approx) <;> linarith [this, h1, hpow5_le]
  have hc4_approx : ‖(4:ℂ)^(-s) - toC c2sqQ‖ ≤ 1/300000 := by
    rw [cpow_four_eq_sq, hc2sq_eq] <;> rw [show toC c2Q * toC c2Q = (toC c2Q)^2 by ring] <;> have hdiff : ((2:ℂ)^(-s))^2 - (toC c2Q)^2 = ((2:ℂ)^(-s) - toC c2Q) * ((2:ℂ)^(-s) + toC c2Q) := (by ring) <;> rw [hdiff, norm_mul]
    have hplus : ‖(2:ℂ)^(-s) + toC c2Q‖ ≤ 3 := by
      have := norm_add_le ((2:ℂ)^(-s)) (toC c2Q); linarith
    calc ‖(2:ℂ)^(-s) - toC c2Q‖ * ‖(2:ℂ)^(-s) + toC c2Q‖ ≤ (1/1000000) * 3 := by gcongr
      _ ≤ 1/300000 := by norm_num
  have hc4q_le : ‖toC c2sqQ‖ ≤ 13/50 := by
    have := norm_add_le (toC c2sqQ - (4:ℂ)^(-s)) ((4:ℂ)^(-s)) <;> rw [sub_add_cancel] at this <;> have h1 : ‖toC c2sqQ - (4:ℂ)^(-s)‖ ≤ 1/300000 := (by rw [norm_sub_rev]; exact hc4_approx)
    have h4 : ‖(4:ℂ)^(-s)‖ ≤ 1/4 := by
      rw [cpow_four_eq_sq, norm_pow]
      calc ‖(2:ℂ)^(-s)‖^2 ≤ (1/2:ℝ)^2 := pow_le_pow_left₀ (norm_nonneg _) hpow2_le 2
        _ = 1/4 := by norm_num
    linarith [this, h1, h4]
  let M6s : ℂ := 1 + (2:ℂ)^(-s) + (3:ℂ)^(-s) + (4:ℂ)^(-s) + (5:ℂ)^(-s) * Q5s <;> let M6ps : ℂ := -Complex.log 2 * (2:ℂ)^(-s) - Complex.log 3 * (3:ℂ)^(-s) - (2 * Complex.log 2) * ((2:ℂ)^(-s))^2 + (5:ℂ)^(-s) * (Q5ps - Complex.log 5 * Q5s)
  have hM_err : ‖M6s - toC Mq‖ ≤ 1/50000 := by
    rw [hMq_eq]
    have hsplit : M6s - (1 + toC c2Q + toC c3Q + toC c2sqQ + toC c5Q * Q5s) = ((2:ℂ)^(-s) - toC c2Q) + ((3:ℂ)^(-s) - toC c3Q) + ((4:ℂ)^(-s) - toC c2sqQ) + (((5:ℂ)^(-s) - toC c5Q) * Q5s) := by
      dsimp [M6s]; ring
    rw [hsplit] <;> let A := (2:ℂ)^(-s) - toC c2Q <;> let B := (3:ℂ)^(-s) - toC c3Q <;> let C := (4:ℂ)^(-s) - toC c2sqQ <;> let D := ((5:ℂ)^(-s) - toC c5Q) * Q5s <;> have h1 := norm_add_le (A + B + C) D <;> have h2 := norm_add_le (A + B) C <;> have h3 := norm_add_le A B
    have h4 : ‖D‖ ≤ 12/1000000 := by
      dsimp [D]; rw [norm_mul] <;> exact le_trans (mul_le_mul hc5_approx hQ5_bound (norm_nonneg _) (by norm_num)) (by norm_num)
    have hA : ‖A‖ ≤ 1/1000000 := (by simpa [A] using hc2_approx) <;> have hB : ‖B‖ ≤ 1/1000000 := (by simpa [B] using hc3_approx) <;> have hC : ‖C‖ ≤ 1/300000 := (by simpa [C] using hc4_approx)
    have hsum : ‖A + B + C + D‖ ≤ 1/1000000 + 1/1000000 + 1/300000 + 12/1000000 := by
      calc ‖A + B + C + D‖ ≤ ‖A + B + C‖ + ‖D‖ := h1
        _ ≤ (‖A + B‖ + ‖C‖) + ‖D‖ := add_le_add h2 (le_refl ‖D‖)
        _ ≤ ((‖A‖ + ‖B‖) + ‖C‖) + ‖D‖ := add_le_add (add_le_add h3 (le_refl ‖C‖)) (le_refl ‖D‖)
        _ ≤ ((1/1000000 + 1/1000000) + 1/300000) + 12/1000000 := add_le_add (add_le_add (add_le_add hA hB) hC) h4
    have hsum' : ‖A + B + C + D‖ ≤ 1/50000 := by
      refine le_trans hsum (by norm_num)
    simpa [A, B, C, D] using hsum'
  have hMp_err : ‖M6ps - toC Mqp‖ ≤ 1/10000 := by
    rw [hMqp_eq] <;> have hlog2C : Complex.log (2:ℂ) = ((Real.log 2 : ℝ) : ℂ) := (Complex.ofReal_log (x := 2) (by norm_num)).symm <;> have hlog3C : Complex.log (3:ℂ) = ((Real.log 3 : ℝ) : ℂ) := (Complex.ofReal_log (x := 3) (by norm_num)).symm <;> have hlog5C : Complex.log (5:ℂ) = ((Real.log 5 : ℝ) : ℂ) := (Complex.ofReal_log (x := 5) (by norm_num)).symm
    have hsplit : M6ps - (-(qlog2:ℂ) * toC c2Q - (qlog3:ℂ) * toC c3Q - (2 * (qlog2:ℂ)) * toC c2sqQ + toC c5Q * (Q5ps - (qlog5:ℂ) * Q5s)) = (-Complex.log 2) * ((2:ℂ)^(-s) - toC c2Q) + ((qlog2:ℂ) - Complex.log 2) * toC c2Q + (-Complex.log 3) * ((3:ℂ)^(-s) - toC c3Q) + ((qlog3:ℂ) - Complex.log 3) * toC c3Q + (-(2 * Complex.log 2)) * ((4:ℂ)^(-s) - toC c2sqQ) + (2 * (qlog2:ℂ) - 2 * Complex.log 2) * toC c2sqQ + ((5:ℂ)^(-s) - toC c5Q) * (Q5ps - Complex.log 5 * Q5s) + toC c5Q * ((qlog5:ℂ) - Complex.log 5) * Q5s := by
      dsimp [M6ps]; rw [cpow_four_eq_sq]; ring
    rw [hsplit]
    have hlog2_le : ‖Complex.log (2:ℂ)‖ ≤ 1 := by
      rw [hlog2C, Complex.norm_real, Real.norm_eq_abs]
      have h : |Real.log 2| ≤ 1 := by
        rw [abs_le]; constructor <;> linarith [Real.log_two_gt_d9, Real.log_two_lt_d9]
      exact h
    have hlog3_le : ‖Complex.log (3:ℂ)‖ ≤ 2 := by
      rw [hlog3C, Complex.norm_real, Real.norm_eq_abs] <;> have hq : |(qlog3:ℝ)| ≤ 3/2 := (by dsimp [qlog3]; push_cast; norm_num) <;> have hqA := abs_le.mp hq <;> have hb := abs_le.mp hlog3b <;> rw [abs_le]; constructor <;> linarith [hqA.1, hqA.2, hb.1, hb.2]
    have hlog5_le : ‖Complex.log (5:ℂ)‖ ≤ 2 := by
      rw [hlog5C, Complex.norm_real, Real.norm_eq_abs] <;> have hq : |(qlog5:ℝ)| ≤ 199/100 := (by dsimp [qlog5]; push_cast; norm_num) <;> have hqA := abs_le.mp hq <;> have hb := abs_le.mp hlog5b <;> rw [abs_le]; constructor <;> linarith [hqA.1, hqA.2, hb.1, hb.2]
    have hlogq2_le : ‖(qlog2:ℂ) - Complex.log 2‖ ≤ 1/100000000 := by
      have hcast : (qlog2:ℂ) - Complex.log 2 = (((qlog2:ℝ) - Real.log 2 : ℝ) : ℂ) := by
        rw [hlog2C]; push_cast; ring
      rw [hcast, Complex.norm_real, Real.norm_eq_abs]; exact hlog2b
    have hlogq3_le : ‖(qlog3:ℂ) - Complex.log 3‖ ≤ 1/100000000 := by
      have hcast : (qlog3:ℂ) - Complex.log 3 = (((qlog3:ℝ) - Real.log 3 : ℝ) : ℂ) := by
        rw [hlog3C]; push_cast; ring
      rw [hcast, Complex.norm_real, Real.norm_eq_abs]; exact hlog3b
    have hlogq5_le : ‖(qlog5:ℂ) - Complex.log 5‖ ≤ 1/100000000 := by
      have hcast : (qlog5:ℂ) - Complex.log 5 = (((qlog5:ℝ) - Real.log 5 : ℝ) : ℂ) := by
        rw [hlog5C]; push_cast; ring
      rw [hcast, Complex.norm_real, Real.norm_eq_abs]; exact hlog5b
    have ht1 : ‖(-Complex.log 2) * ((2:ℂ)^(-s) - toC c2Q)‖ ≤ 1/1000000 := by
      calc ‖(-Complex.log 2) * ((2:ℂ)^(-s) - toC c2Q)‖ = ‖Complex.log 2‖ * ‖(2:ℂ)^(-s) - toC c2Q‖ := by rw [norm_mul, norm_neg]
        _ ≤ 1 * (1/1000000) := mul_le_mul hlog2_le hc2_approx (norm_nonneg _) (by norm_num)
        _ ≤ 1/1000000 := by norm_num
    have ht2 : ‖((qlog2:ℂ) - Complex.log 2) * toC c2Q‖ ≤ 1/1000000 := by
      rw [norm_mul] <;> exact le_trans (mul_le_mul hlogq2_le hc2q_le (norm_nonneg _) (by norm_num)) (by norm_num)
    have ht3 : ‖(-Complex.log 3) * ((3:ℂ)^(-s) - toC c3Q)‖ ≤ 2/1000000 := by
      calc ‖(-Complex.log 3) * ((3:ℂ)^(-s) - toC c3Q)‖ = ‖Complex.log 3‖ * ‖(3:ℂ)^(-s) - toC c3Q‖ := by rw [norm_mul, norm_neg]
        _ ≤ 2 * (1/1000000) := mul_le_mul hlog3_le hc3_approx (norm_nonneg _) (by norm_num)
        _ ≤ 2/1000000 := by norm_num
    have ht4 : ‖((qlog3:ℂ) - Complex.log 3) * toC c3Q‖ ≤ 1/1000000 := by
      rw [norm_mul] <;> exact le_trans (mul_le_mul hlogq3_le hc3q_le (norm_nonneg _) (by norm_num)) (by norm_num)
    have ht5 : ‖(-(2 * Complex.log 2)) * ((4:ℂ)^(-s) - toC c2sqQ)‖ ≤ 1/100000 := by
      have htwo : ‖(2:ℂ)‖ = 2 := (by norm_num)
      have hlogprod : ‖(2:ℂ)‖ * ‖Complex.log 2‖ ≤ 2 := by
        calc ‖(2:ℂ)‖ * ‖Complex.log 2‖ = 2 * ‖Complex.log 2‖ := by rw [htwo]
          _ ≤ 2 * 1 := mul_le_mul_of_nonneg_left hlog2_le (by norm_num)
          _ = 2 := by norm_num
      calc ‖(-(2 * Complex.log 2)) * ((4:ℂ)^(-s) - toC c2sqQ)‖ = (‖(2:ℂ)‖ * ‖Complex.log 2‖) * ‖(4:ℂ)^(-s) - toC c2sqQ‖ := by
              rw [show -(2 * Complex.log 2) = -((2:ℂ) * Complex.log 2) by ring, norm_mul, norm_neg, norm_mul]
        _ ≤ 2 * (1/300000) := mul_le_mul hlogprod hc4_approx (norm_nonneg _) (by norm_num)
        _ ≤ 1/100000 := by norm_num
    have ht6 : ‖(2 * (qlog2:ℂ) - 2 * Complex.log 2) * toC c2sqQ‖ ≤ 1/1000000 := by
      have h1 : ‖(qlog2:ℂ) - Complex.log 2‖ * ‖toC c2sqQ‖ ≤ (1/100000000)*(13/50) := mul_le_mul hlogq2_le hc4q_le (norm_nonneg _) (by norm_num)
      calc ‖(2 * (qlog2:ℂ) - 2 * Complex.log 2) * toC c2sqQ‖ = (‖(2:ℂ)‖ * ‖(qlog2:ℂ) - Complex.log 2‖) * ‖toC c2sqQ‖ := by
              rw [show 2 * (qlog2:ℂ) - 2 * Complex.log 2 = (2:ℂ) * ((qlog2:ℂ) - Complex.log 2) by ring, norm_mul, norm_mul]
        _ = 2 * (‖(qlog2:ℂ) - Complex.log 2‖ * ‖toC c2sqQ‖) := by rw [show ‖(2:ℂ)‖ = 2 by norm_num]; ring
        _ ≤ 2 * ((1/100000000)*(13/50)) := mul_le_mul_of_nonneg_left h1 (by norm_num)
        _ ≤ 1/1000000 := by norm_num
    have hQterm_bound : ‖Q5ps - Complex.log 5 * Q5s‖ ≤ 60 := by
      have hmul : ‖Complex.log 5 * Q5s‖ ≤ 2 * 12 := by
        rw [norm_mul]; exact mul_le_mul hlog5_le hQ5_bound (norm_nonneg _) (by norm_num)
      calc ‖Q5ps - Complex.log 5 * Q5s‖ ≤ ‖Q5ps‖ + ‖Complex.log 5 * Q5s‖ := norm_sub_le _ _
        _ ≤ 21 + 2 * 12 := add_le_add hQ5p_bound hmul
        _ ≤ 60 := by norm_num
    have ht7 : ‖((5:ℂ)^(-s) - toC c5Q) * (Q5ps - Complex.log 5 * Q5s)‖ ≤ 60/1000000 := by
      rw [norm_mul]; exact le_trans (mul_le_mul hc5_approx hQterm_bound (norm_nonneg _) (by norm_num)) (by norm_num)
    have ht8 : ‖toC c5Q * ((qlog5:ℂ) - Complex.log 5) * Q5s‖ ≤ 1/1000000 := by
      rw [norm_mul, norm_mul] <;> have h1 : ‖toC c5Q‖ * ‖(qlog5:ℂ) - Complex.log 5‖ ≤ ((21:ℝ)/100) * (1/100000000) := mul_le_mul hc5q_le hlogq5_le (norm_nonneg _) (by norm_num) <;> have h2 : ‖toC c5Q‖ * ‖(qlog5:ℂ) - Complex.log 5‖ * ‖Q5s‖ ≤ (((21:ℝ)/100)*(1/100000000))*12 := mul_le_mul h1 hQ5_bound (norm_nonneg _) (by positivity) <;> exact le_trans h2 (by norm_num : (((21:ℝ)/100)*(1/100000000))*12 ≤ 1/1000000)
    have htri := norm_add_le (((-Complex.log 2) * ((2:ℂ)^(-s) - toC c2Q) + ((qlog2:ℂ) - Complex.log 2) * toC c2Q + (-Complex.log 3) * ((3:ℂ)^(-s) - toC c3Q) + ((qlog3:ℂ) - Complex.log 3) * toC c3Q + (-(2 * Complex.log 2)) * ((4:ℂ)^(-s) - toC c2sqQ) + (2 * (qlog2:ℂ) - 2 * Complex.log 2) * toC c2sqQ + ((5:ℂ)^(-s) - toC c5Q) * (Q5ps - Complex.log 5 * Q5s))) (toC c5Q * ((qlog5:ℂ) - Complex.log 5) * Q5s) <;> let t1 := (-Complex.log 2) * ((2:ℂ)^(-s) - toC c2Q) <;> let t2 := ((qlog2:ℂ) - Complex.log 2) * toC c2Q <;> let t3 := (-Complex.log 3) * ((3:ℂ)^(-s) - toC c3Q) <;> let t4 := ((qlog3:ℂ) - Complex.log 3) * toC c3Q <;> let t5 := (-(2 * Complex.log 2)) * ((4:ℂ)^(-s) - toC c2sqQ) <;> let t6 := (2 * (qlog2:ℂ) - 2 * Complex.log 2) * toC c2sqQ <;> let t7 := ((5:ℂ)^(-s) - toC c5Q) * (Q5ps - Complex.log 5 * Q5s) <;> let t8 := toC c5Q * ((qlog5:ℂ) - Complex.log 5) * Q5s
    have hsum : ‖t1+t2+t3+t4+t5+t6+t7+t8‖ ≤ ‖t1‖+‖t2‖+‖t3‖+‖t4‖+‖t5‖+‖t6‖+‖t7‖+‖t8‖ := by
      have h12 := norm_add_le (t1+t2+t3+t4+t5+t6+t7) t8 <;> have h11 := norm_add_le (t1+t2+t3+t4+t5+t6) t7 <;> have h10 := norm_add_le (t1+t2+t3+t4+t5) t6 <;> have h9 := norm_add_le (t1+t2+t3+t4) t5 <;> have h8 := norm_add_le (t1+t2+t3) t4 <;> have h7 := norm_add_le (t1+t2) t3 <;> have h6 := norm_add_le t1 t2
      calc ‖t1+t2+t3+t4+t5+t6+t7+t8‖ ≤ ‖t1+t2+t3+t4+t5+t6+t7‖ + ‖t8‖ := h12
        _ ≤ (‖t1+t2+t3+t4+t5+t6‖ + ‖t7‖) + ‖t8‖ := add_le_add h11 (le_refl _)
        _ ≤ ((‖t1+t2+t3+t4+t5‖ + ‖t6‖) + ‖t7‖) + ‖t8‖ := add_le_add (add_le_add h10 (le_refl _)) (le_refl _)
        _ ≤ (((‖t1+t2+t3+t4‖ + ‖t5‖) + ‖t6‖) + ‖t7‖) + ‖t8‖ := add_le_add (add_le_add (add_le_add h9 (le_refl _)) (le_refl _)) (le_refl _)
        _ ≤ ((((‖t1+t2+t3‖ + ‖t4‖) + ‖t5‖) + ‖t6‖) + ‖t7‖) + ‖t8‖ := add_le_add (add_le_add (add_le_add (add_le_add h8 (le_refl _)) (le_refl _)) (le_refl _)) (le_refl _)
        _ ≤ (((((‖t1+t2‖ + ‖t3‖) + ‖t4‖) + ‖t5‖) + ‖t6‖) + ‖t7‖) + ‖t8‖ := add_le_add (add_le_add (add_le_add (add_le_add (add_le_add h7 (le_refl _)) (le_refl _)) (le_refl _)) (le_refl _)) (le_refl _)
        _ ≤ ((((((‖t1‖ + ‖t2‖) + ‖t3‖) + ‖t4‖) + ‖t5‖) + ‖t6‖) + ‖t7‖) + ‖t8‖ := add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add h6 (le_refl _)) (le_refl _)) (le_refl _)) (le_refl _)) (le_refl _)) (le_refl _)
        _ = ‖t1‖+‖t2‖+‖t3‖+‖t4‖+‖t5‖+‖t6‖+‖t7‖+‖t8‖ := by ring
    have hsum' : ‖t1+t2+t3+t4+t5+t6+t7+t8‖ ≤ 1/10000 := by
      have htot : ‖t1‖+‖t2‖+‖t3‖+‖t4‖+‖t5‖+‖t6‖+‖t7‖+‖t8‖ ≤ 1/1000000 + 1/1000000 + 2/1000000 + 1/1000000 + 1/100000 + 1/1000000 + 60/1000000 + 1/1000000 := add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add ht1 ht2) ht3) ht4) ht5) ht6) ht7) ht8 <;> have := le_trans hsum htot <;> have hnum : (1/1000000 + 1/1000000 + 2/1000000 + 1/1000000 + 1/100000 + 1/1000000 + 60/1000000 + 1/1000000 : ℝ) ≤ 1/10000 := (by norm_num) <;> exact le_trans this hnum
    convert hsum' using 2 <;> simp [t1,t2,t3,t4,t5,t6,t7,t8] <;> ring
  have hqpi_b : |(qpi:ℝ) - Real.pi| ≤ 1/1000000000 := by
    have h := le_trans pi_const_bound (by norm_num : (1/100000000000000000000:ℝ) ≤ 1/1000000000) <;> convert h using 2 <;> norm_num [qpi]
  have hexp_b := exp_pi_approx (qpi:ℝ) hqpi_b t ht0 ht2 <;> let qpiR : ℝ := (qpi:ℝ) <;> let chqR : ℝ := ((chqQ:ℚ):ℝ) <;> let shqR : ℝ := ((shqQ:ℚ):ℝ)
  have hepQ_val : ((epQ:ℚ):ℝ) = (∑ m ∈ Finset.range 12, ((qpiR * t / 8)^m / ((Nat.factorial m : ℕ):ℝ)))^8 := by
    dsimp [epQ, yyQ, expP, qpiR] <;> push_cast <;> rw [rat_exp_sum_eq (qpi * tC / 8)] <;> have hc : (((qpi * tC / 8 : ℚ) : ℝ)) = ((qpi:ℝ) * t / 8) := (by push_cast; rw [htCc]) <;> simp only [hc]
  have hemQ_val : ((emQ:ℚ):ℝ) = (∑ m ∈ Finset.range 12, ((-(qpiR * t / 8))^m / ((Nat.factorial m : ℕ):ℝ)))^8 := by
    dsimp [emQ, yyQ, expP, qpiR] <;> push_cast <;> rw [rat_exp_sum_eq (-(qpi * tC / 8))] <;> have hc : ((-(qpi * tC / 8) : ℚ) : ℝ) = (-( (qpi:ℝ) * t / 8)) := (by push_cast; rw [htCc]) <;> simp only [hc]
  have hch_bound : |chqR - Real.cosh (Real.pi * t)| ≤ 1/20000 := by
    have hcast : chqR = (((epQ:ℚ):ℝ) + ((emQ:ℚ):ℝ))/2 := (by dsimp [chqR, chqQ]; push_cast; ring) <;> rw [hcast, Real.cosh_eq]
    have e1 : |((epQ:ℚ):ℝ) - Real.exp (Real.pi * t)| ≤ 1/20000 := by
      rw [hepQ_val, abs_sub_comm] <;> simpa [qpiR, htCc] using hexp_b.1
    have e2 : |((emQ:ℚ):ℝ) - Real.exp (-(Real.pi * t))| ≤ 1/20000 := by
      rw [hemQ_val, abs_sub_comm] <;> simpa [qpiR, htCc] using hexp_b.2
    have hcomb : |(((epQ : ℚ) : ℝ) + ((emQ : ℚ) : ℝ))/2 - (Real.exp (Real.pi*t)+Real.exp (-(Real.pi*t)))/2| ≤ 1/20000 := by
      have := abs_add_le (((epQ:ℚ):ℝ) - Real.exp (Real.pi*t)) (((emQ:ℚ):ℝ) - Real.exp (-(Real.pi*t))) <;> have heq : (((epQ:ℚ):ℝ) + ((emQ:ℚ):ℝ))/2 - (Real.exp (Real.pi*t)+Real.exp (-(Real.pi*t)))/2 = ((((epQ:ℚ):ℝ) - Real.exp (Real.pi*t)) + (((emQ:ℚ):ℝ) - Real.exp (-(Real.pi*t))))/2 := (by ring) <;> rw [heq, abs_div, abs_two] <;> linarith [this, e1, e2]
    linarith [hcomb]
  have hsh_bound : |shqR - Real.sinh (Real.pi * t)| ≤ 1/20000 := by
    have hcast : shqR = (((epQ:ℚ):ℝ) - ((emQ:ℚ):ℝ))/2 := (by dsimp [shqR, shqQ]; push_cast; ring) <;> rw [hcast, Real.sinh_eq]
    have e1 : |((epQ:ℚ):ℝ) - Real.exp (Real.pi * t)| ≤ 1/20000 := by
      rw [hepQ_val, abs_sub_comm] <;> simpa [qpiR, htCc] using hexp_b.1
    have e2 : |((emQ:ℚ):ℝ) - Real.exp (-(Real.pi * t))| ≤ 1/20000 := by
      rw [hemQ_val, abs_sub_comm] <;> simpa [qpiR, htCc] using hexp_b.2
    have hcomb : |(((epQ : ℚ) : ℝ) - ((emQ : ℚ) : ℝ))/2 - (Real.exp (Real.pi*t)-Real.exp (-(Real.pi*t)))/2| ≤ 1/20000 := by
      have := abs_add_le (((epQ:ℚ):ℝ) - Real.exp (Real.pi*t)) (-(((emQ:ℚ):ℝ) - Real.exp (-(Real.pi*t)))) <;> have heq : (((epQ:ℚ):ℝ) - ((emQ:ℚ):ℝ))/2 - (Real.exp (Real.pi*t)-Real.exp (-(Real.pi*t)))/2 = ((((epQ:ℚ):ℝ) - Real.exp (Real.pi*t)) + -(((emQ:ℚ):ℝ) - Real.exp (-(Real.pi*t))))/2 := (by ring) <;> rw [heq, abs_div, abs_two] <;> rw [abs_neg] at this <;> linarith [this, e1, e2]
    linarith [hcomb]
  have htan_b := tan_term_approx t qpiR chqR shqR ht0 ht2 hqpi_b hch_bound hsh_bound
  have hinv2s_val : 1 / (2 * s) = ((inv2s_reQ:ℚ):ℂ) + ((inv2s_imQ:ℚ):ℂ) * I := by
    have htcC : ((tC:ℚ):ℂ) = (t:ℂ) := (by exact_mod_cast htCc)
    have hre : ((inv2s_reQ:ℚ):ℂ) = (3/2:ℂ) / ((9:ℂ)/2 + 2*(t:ℂ)^2) := by
      dsimp [inv2s_reQ] <;> push_cast <;> rw [htcC] <;> ring
    have him : ((inv2s_imQ:ℚ):ℂ) = (t:ℂ) / ((9:ℂ)/2 + 2*(t:ℂ)^2) := by
      dsimp [inv2s_imQ] <;> push_cast <;> rw [htcC] <;> ring
    rw [hre, him] <;> have ht2C : (t:ℂ)^2 = ((t^2:ℝ):ℂ) := (by push_cast; ring) <;> rw [ht2C] <;> have hdenR : (9/2 : ℝ) + 2 * t^2 ≠ 0 := (by positivity) <;> apply Complex.ext
    · simp [Complex.add_re, Complex.mul_re, Complex.div_re, Complex.inv_re, Complex.normSq_apply, Complex.add_im, Complex.mul_im, Complex.div_im, Complex.inv_im, s, pow_two]
      field_simp [hdenR]; ring
    · simp [Complex.add_im, Complex.mul_im, Complex.div_im, Complex.inv_im, Complex.normSq_apply, Complex.add_re, Complex.mul_re, Complex.div_re, Complex.inv_re, s, pow_two]
      field_simp [hdenR]; ring
  have hlog2pi_b : |((qlog2pi:ℚ):ℝ) - Real.log (2*Real.pi)| ≤ 1/100000000 := by
    have h := log2pi_const_bound <;> convert h using 2 <;> norm_num [qlog2pi]
  have hlogabs_b : |Real.log ‖s‖ - ((qlog2:ℝ) + ((atanhP xlogQ:ℚ):ℝ))| ≤ 1/1000000 := by
    have h := log_abs_approx (qlog2:ℝ) hlog2b t ht0 ht2
    have hcast : ((atanhP xlogQ:ℚ):ℝ) = ∑ i ∈ Finset.range 12, (((4*t^2-7)/(4*t^2+25))^(2*i+1) / ((2*i+1:ℕ):ℝ)) := by
      dsimp [atanhP, xlogQ] <;> rw [rat_atanh_sum_eq] <;> apply Finset.sum_congr rfl <;> intro i hi <;> push_cast <;> simp [htCc]
    rw [hcast] <;> simpa [s] using h
  have hatan_b : |Real.arctan (1/2) - ((qatanhalf:ℚ):ℝ)| ≤ 1/5000000 := by
    have h := atanhalf_const_bound <;> rw [abs_sub_comm] <;> convert h using 2 <;> norm_num [qatanhalf]
  have harg_split : Complex.arg s = -(Real.arctan (1/2) + Real.arctan ((4*t-3)/(6+2*t))) := by
    have harg := arg_s_eq t
    have hsarg : Complex.arg s = -Real.arctan (2*t/3) := by
      dsimp [s]; exact harg
    rw [hsarg, arctan_split t ht0 ht2]
  have harg_bound : |-Complex.arg s - (((qatanhalf:ℚ):ℝ) + ((atanP yQ:ℚ):ℝ))| ≤ 1/1000000 := by
    have hyabs : |((4*t-3)/(6+2*t))| ≤ 1/2 := by
      have hden : 0 < 6 + 2*t := (by linarith) <;> rw [abs_le]; constructor
      · rw [show (-(1/2:ℝ)) = (-1)/2 by norm_num, le_div_iff₀ hden]; nlinarith
      · rw [div_le_iff₀ hden]; nlinarith
    have hatan_sum : |Real.arctan ((4*t-3)/(6+2*t)) - ((atanP yQ:ℚ):ℝ)| ≤ 1/10000000 := by
      have hval : ((atanP yQ:ℚ):ℝ) = ∑ i ∈ Finset.range 12, (-1:ℝ)^i * (((4*t-3)/(6+2*t)))^(2*i+1) / ((2*i+1:ℕ):ℝ) := by
        dsimp [atanP, yQ] <;> rw [rat_atan_sum_eq] <;> apply Finset.sum_congr rfl <;> intro i hi <;> push_cast <;> simp [htCc]
      rw [hval] <;> have h := arctan_taylor_bound ((4*t-3)/(6+2*t)) hyabs 12
      have hpow : |((4*t-3)/(6+2*t))|^(2*12+1) ≤ 1/10000000 := by
        have := pow_le_pow_left₀ (abs_nonneg ((4*t-3)/(6+2*t))) hyabs 25 <;> norm_num at this ⊢ <;> exact le_trans this (by norm_num)
      exact le_trans h hpow
    have harg_eq : -Complex.arg s = Real.arctan (1/2) + Real.arctan ((4*t-3)/(6+2*t)) := by
      rw [harg_split]; ring
    rw [harg_eq]
    have h1 : |(((qatanhalf:ℚ):ℝ) - Real.arctan (1/2))| ≤ 1/5000000 := by
      rw [abs_sub_comm]; exact hatan_b
    have h2 := hatan_sum <;> have hsplit : (Real.arctan (1/2) + Real.arctan ((4*t-3)/(6+2*t))) - (((qatanhalf:ℚ):ℝ) + ((atanP yQ:ℚ):ℝ)) = (Real.arctan (1/2) - ((qatanhalf:ℚ):ℝ)) + (Real.arctan ((4*t-3)/(6+2*t)) - ((atanP yQ:ℚ):ℝ)) := (by ring) <;> rw [hsplit] <;> have := abs_add_le (Real.arctan (1/2) - ((qatanhalf:ℚ):ℝ)) (Real.arctan ((4*t-3)/(6+2*t)) - ((atanP yQ:ℚ):ℝ)) <;> linarith [this, h1, h2]
  have hchq_cast : ((chqQ:ℚ):ℝ) = chqR := rfl <;> have hshq_cast : ((shqQ:ℚ):ℝ) = shqR := rfl
  have htan_req : ((tan_reQ:ℚ):ℝ) = -(qpiR / 2) / chqR := by
    dsimp [tan_reQ, qpiR, chqR]; push_cast; ring
  have htan_imq : ((tan_imQ:ℚ):ℝ) = -(qpiR / 2) * (shqR / chqR) := by
    dsimp [tan_imQ, qpiR, chqR, shqR]; push_cast; ring
  have hEre_bound : |((Eq_reQ:ℚ):ℝ) - (Real.log (2*Real.pi) - Real.log ‖s‖ + (((inv2s_reQ:ℚ):ℝ)) + (-(Real.pi / 2) / Real.cosh (Real.pi*t)))| ≤ 1/4000 := by
    dsimp [Eq_reQ, logabsQ, qpiR] <;> push_cast <;> rw [htan_req] <;> have hlogpi := hlog2pi_b <;> have hlogabs := hlogabs_b <;> have hinv : ((inv2s_reQ:ℚ):ℝ) = ((inv2s_reQ:ℚ):ℝ) := rfl <;> have htan := htan_b.1 <;> have hsplit : (((qlog2pi:ℚ):ℝ) - ((qlog2:ℝ) + ((atanhP xlogQ:ℚ):ℝ)) + ((inv2s_reQ:ℚ):ℝ) + (-(qpiR/2)/chqR)) - (Real.log (2*Real.pi) - Real.log ‖s‖ + ((inv2s_reQ:ℚ):ℝ) + (-(Real.pi/2)/Real.cosh (Real.pi*t))) = ((((qlog2pi:ℚ):ℝ) - Real.log (2*Real.pi)) + (Real.log ‖s‖ - ((qlog2:ℝ) + ((atanhP xlogQ:ℚ):ℝ))) + (-(qpiR/2)/chqR - (-(Real.pi/2)/Real.cosh (Real.pi*t)))) := (by ring) <;> rw [hsplit] <;> have h1 := abs_add_le ((((qlog2pi:ℚ):ℝ) - Real.log (2*Real.pi)) + (Real.log ‖s‖ - ((qlog2:ℝ) + ((atanhP xlogQ:ℚ):ℝ)))) (-(qpiR/2)/chqR - (-(Real.pi/2)/Real.cosh (Real.pi*t))) <;> have h2 := abs_add_le (((qlog2pi:ℚ):ℝ) - Real.log (2*Real.pi)) (Real.log ‖s‖ - ((qlog2:ℝ) + ((atanhP xlogQ:ℚ):ℝ)))
    have h3 : |-(qpiR/2)/chqR - (-(Real.pi/2)/Real.cosh (Real.pi*t))| ≤ 1/5000 := by
      rw [abs_sub_comm]; exact htan
    have hsum : |((((qlog2pi:ℚ):ℝ) - Real.log (2*Real.pi)) + (Real.log ‖s‖ - ((qlog2:ℝ) + ((atanhP xlogQ:ℚ):ℝ))) + (-(qpiR/2)/chqR - (-(Real.pi/2)/Real.cosh (Real.pi*t))))| ≤ (1/100000000 + 1/1000000) + 1/5000 := by
      have hAB : |(((qlog2pi:ℚ):ℝ) - Real.log (2*Real.pi)) + (Real.log ‖s‖ - ((qlog2:ℝ) + ((atanhP xlogQ:ℚ):ℝ)))| ≤ 1/100000000 + 1/1000000 := le_trans h2 (add_le_add hlogpi hlogabs) <;> have hABC := le_trans h1 (add_le_add hAB h3) <;> simpa [add_assoc] using hABC
    have hnum : ((1:ℝ)/100000000 + 1/1000000) + 1/5000 ≤ 1/4000 := (by norm_num) <;> exact le_trans hsum hnum
  have hEim_bound : |((Eq_imQ:ℚ):ℝ) - (-Complex.arg s + ((inv2s_imQ:ℚ):ℝ) + (-(Real.pi / 2) * (Real.sinh (Real.pi*t) / Real.cosh (Real.pi*t))))| ≤ 1/4000 := by
    dsimp [Eq_imQ, argqQ, qpiR] <;> push_cast <;> rw [htan_imq] <;> have hsplit : (((qatanhalf:ℝ) + ((atanP yQ:ℚ):ℝ)) + ((inv2s_imQ:ℚ):ℝ) + (-(qpiR/2)*(shqR/chqR))) - (-Complex.arg s + ((inv2s_imQ:ℚ):ℝ) + (-(Real.pi/2)*(Real.sinh (Real.pi*t)/Real.cosh (Real.pi*t)))) = (Complex.arg s + (((qatanhalf:ℝ) + ((atanP yQ:ℚ):ℝ)))) + (-(qpiR/2)*(shqR/chqR) - (-(Real.pi/2)*(Real.sinh (Real.pi*t)/Real.cosh (Real.pi*t)))) := (by ring) <;> rw [hsplit] <;> have h1 := abs_add_le (Complex.arg s + (((qatanhalf:ℝ) + ((atanP yQ:ℚ):ℝ)))) (-(qpiR/2)*(shqR/chqR) - (-(Real.pi/2)*(Real.sinh (Real.pi*t)/Real.cosh (Real.pi*t))))
    have h3 : |-(qpiR/2)*(shqR/chqR) - (-(Real.pi/2)*(Real.sinh (Real.pi*t)/Real.cosh (Real.pi*t)))| ≤ 1/5000 := by
      rw [abs_sub_comm]; simpa using htan_b.2
    have harg2 : |Complex.arg s + (((qatanhalf:ℝ) + ((atanP yQ:ℚ):ℝ)))| ≤ 1/1000000 := by
      have h := harg_bound <;> rw [show -Complex.arg s - (((qatanhalf:ℝ) + ((atanP yQ:ℚ):ℝ))) = -(Complex.arg s + (((qatanhalf:ℝ) + ((atanP yQ:ℚ):ℝ)))) by ring, abs_neg] at h <;> exact h
    have hsum : |Complex.arg s + (((qatanhalf:ℝ) + ((atanP yQ:ℚ):ℝ))) + (-(qpiR/2)*(shqR/chqR) - (-(Real.pi/2)*(Real.sinh (Real.pi*t)/Real.cosh (Real.pi*t))))| ≤ 1/1000000 + 1/5000 := le_trans h1 (add_le_add harg2 h3) <;> have hnum : (1/1000000 + 1/5000 : ℝ) ≤ 1/4000 := (by norm_num) <;> exact le_trans (by simpa [add_assoc] using hsum) hnum
  have htan_val : Complex.tan ((Real.pi : ℂ) * s / 2) = (-1 - (Real.sinh (Real.pi * t) : ℂ) * I) / (Real.cosh (Real.pi * t) : ℂ) := by
    simpa [s] using tan_three_halves_F6104 t
  have hlog_s : Complex.log s = (Real.log ‖s‖ : ℂ) + (Complex.arg s : ℂ) * I := by
    apply Complex.ext
    · simp [Complex.log_re]
    · simp [Complex.log_im]
  let E_real : ℂ := Complex.log (2 * (Real.pi : ℂ)) - Complex.log s + 1/(2*s) + (Real.pi : ℂ)/2 * Complex.tan ((Real.pi : ℂ)*s/2) <;> let Eq_complex : ℂ := ((Eq_reQ:ℚ):ℂ) + ((Eq_imQ:ℚ):ℂ) * I
  have hE_diff : ‖E_real - Eq_complex‖ ≤ 1/2000 := by
    dsimp [Eq_complex] <;> have hEq_re : ((Eq_reQ:ℚ):ℂ) + ((Eq_imQ:ℚ):ℂ)*I = (((Eq_reQ:ℚ):ℝ):ℂ) + ((((Eq_imQ:ℚ):ℝ):ℂ))*I := (by push_cast; ring) <;> rw [hEq_re]
    have hE_eq : E_real = ((Real.log (2*Real.pi) - Real.log ‖s‖ + ((inv2s_reQ:ℚ):ℝ) + (-(Real.pi/2)/Real.cosh (Real.pi*t)) : ℝ) : ℂ) + (((-Complex.arg s + ((inv2s_imQ:ℚ):ℝ) + (-(Real.pi/2)*(Real.sinh (Real.pi*t)/Real.cosh (Real.pi*t))) : ℝ) : ℂ) * I) := by
      have hlog2piC : Complex.log (2 * (Real.pi : ℂ)) = ((Real.log (2*Real.pi) : ℝ) : ℂ) := by
        rw [show 2 * (Real.pi : ℂ) = ((2*Real.pi : ℝ) : ℂ) by push_cast; ring] <;> exact (Complex.ofReal_log (by positivity)).symm
      dsimp [E_real] <;> rw [hlog2piC, hlog_s, hinv2s_val, htan_val]
      have htan_split : (Real.pi : ℂ)/2 * ((-1 - (Real.sinh (Real.pi*t):ℂ)*I)/(Real.cosh (Real.pi*t):ℂ)) = ((-(Real.pi/2)/Real.cosh (Real.pi*t) : ℝ) : ℂ) + (((-(Real.pi/2)*(Real.sinh (Real.pi*t)/Real.cosh (Real.pi*t)) : ℝ) : ℂ) * I) := by
        have hCne : (Real.cosh (Real.pi*t) : ℂ) ≠ 0 := (by exact_mod_cast (Real.cosh_pos _).ne')
        have h1 : (Real.pi : ℂ)/2 * ((-1 - (Real.sinh (Real.pi*t):ℂ)*I)/(Real.cosh (Real.pi*t):ℂ)) = (-((Real.pi : ℂ)/2) / (Real.cosh (Real.pi*t):ℂ)) + (-((Real.pi : ℂ)/2) * ((Real.sinh (Real.pi*t):ℂ)/(Real.cosh (Real.pi*t):ℂ))) * I := by
          field_simp [hCne]; ring
        rw [h1] <;> push_cast; ring
      rw [htan_split] <;> push_cast; ring
    rw [hE_eq] <;> have hdiff : (((Real.log (2*Real.pi) - Real.log ‖s‖ + ((inv2s_reQ:ℚ):ℝ) + (-(Real.pi/2)/Real.cosh (Real.pi*t)) : ℝ) : ℂ) + (((-Complex.arg s + ((inv2s_imQ:ℚ):ℝ) + (-(Real.pi/2)*(Real.sinh (Real.pi*t)/Real.cosh (Real.pi*t))) : ℝ) : ℂ) * I)) - ((((Eq_reQ:ℚ):ℝ):ℂ) + ((((Eq_imQ:ℚ):ℝ):ℂ))*I) = (((Real.log (2*Real.pi) - Real.log ‖s‖ + ((inv2s_reQ:ℚ):ℝ) + (-(Real.pi/2)/Real.cosh (Real.pi*t)) - ((Eq_reQ:ℚ):ℝ) : ℝ) : ℂ)) + ((((-Complex.arg s + ((inv2s_imQ:ℚ):ℝ) + (-(Real.pi/2)*(Real.sinh (Real.pi*t)/Real.cosh (Real.pi*t))) - ((Eq_imQ:ℚ):ℝ) : ℝ) : ℂ)) * I) := (by push_cast; ring) <;> rw [hdiff] <;> have hnorm := complex_pair_norm_le ((Real.log (2*Real.pi) - Real.log ‖s‖ + ((inv2s_reQ:ℚ):ℝ) + (-(Real.pi/2)/Real.cosh (Real.pi*t)) - ((Eq_reQ:ℚ):ℝ))) ((-Complex.arg s + ((inv2s_imQ:ℚ):ℝ) + (-(Real.pi/2)*(Real.sinh (Real.pi*t)/Real.cosh (Real.pi*t))) - ((Eq_imQ:ℚ):ℝ)))
    have hre : |(Real.log (2*Real.pi) - Real.log ‖s‖ + ((inv2s_reQ:ℚ):ℝ) + (-(Real.pi/2)/Real.cosh (Real.pi*t)) - ((Eq_reQ:ℚ):ℝ))| ≤ 1/4000 := by
      rw [abs_sub_comm]; exact hEre_bound
    have him : |(-Complex.arg s + ((inv2s_imQ:ℚ):ℝ) + (-(Real.pi/2)*(Real.sinh (Real.pi*t)/Real.cosh (Real.pi*t))) - ((Eq_imQ:ℚ):ℝ))| ≤ 1/4000 := by
      rw [abs_sub_comm]; exact hEim_bound
    linarith [hnorm, hre, him]
  have htoCHq : toC Hq = -(toC Mqp)/(toC Mq) + Eq_complex := by
    have hdiv : toC (cpDiv Mqp Mq) = toC Mqp / toC Mq := by
      dsimp [cpDiv]; rw [hMul, hInv_gen Mq hMq_ne]; ring
    dsimp [Hq, Eq_complex] <;> simp only [hAdd, hScale, hC, hdiv] <;> ring
  have hζ_close : ‖riemannZeta s - M6s‖ ≤ 1/100000 := by
    have hbox := em6_remainder_bound_box (z := s) (by rw [hsre]; norm_num) (by rw [hsre]; norm_num) (by exact le_trans hsim (by norm_num)) <;> simpa [M6s, Q5s] using hbox
  have hζ_lower : (3/4:ℝ) ≤ ‖riemannZeta s‖ := by
    have hM6_lower : (8/10:ℝ) ≤ ‖M6s‖ := by
      have h := norm_sub_le M6s (M6s - toC Mq) <;> have heq : M6s - (M6s - toC Mq) = toC Mq := (by ring) <;> rw [heq] at h <;> have h1 : ‖M6s - toC Mq‖ ≤ 1/50000 := hM_err <;> have hb : (822/1000:ℝ) ≤ ‖M6s‖ + ‖M6s - toC Mq‖ := le_trans hMq_ge h <;> have hc : ‖M6s‖ + ‖M6s - toC Mq‖ ≤ ‖M6s‖ + 1/50000 := add_le_add (le_refl _) h1 <;> have hd := le_trans hb hc <;> linarith only [hd]
    have h := norm_add_le (M6s - riemannZeta s) (riemannZeta s) <;> have hlhs : M6s - riemannZeta s + riemannZeta s = M6s := sub_add_cancel _ _ <;> rw [hlhs] at h
    have hse : ‖M6s - riemannZeta s‖ ≤ 1/100000 := by
      rw [norm_sub_rev]; exact hζ_close
    have hcomb : (8/10:ℝ) - 1/100000 ≤ ‖riemannZeta s‖ := by
      have := le_trans hM6_lower h <;> linarith only [this, hse]
    exact le_trans (by norm_num) hcomb
  have hζ_ne : riemannZeta s ≠ 0 := by
    intro h; rw [h, norm_zero] at hζ_lower; norm_num at hζ_lower
  have hM6_lower : (8/10:ℝ) ≤ ‖M6s‖ := by
    have h := norm_sub_le M6s (M6s - toC Mq) <;> have heq : M6s - (M6s - toC Mq) = toC Mq := (by ring) <;> rw [heq] at h <;> have h1 : ‖M6s - toC Mq‖ ≤ 1/50000 := hM_err <;> have hb : (822/1000:ℝ) ≤ ‖M6s‖ + ‖M6s - toC Mq‖ := le_trans hMq_ge h <;> have hc : ‖M6s‖ + ‖M6s - toC Mq‖ ≤ ‖M6s‖ + 1/50000 := add_le_add (le_refl _) h1 <;> have hd := le_trans hb hc <;> linarith only [hd]
  have hM6_ne : M6s ≠ 0 := by
    intro h; rw [h, norm_zero] at hM6_lower; norm_num at hM6_lower
  have hderiv_close : ‖deriv riemannZeta s - M6ps‖ ≤ 1/25000 := by
    let F : ℂ → ℂ := fun w => 1 + (2:ℂ)^(-w) + (3:ℂ)^(-w) + (4:ℂ)^(-w) + (5:ℂ)^(-w) * ((1/2 : ℂ) + 5/(w-1) + w/60 - w*(w+1)*(w+2)/90000 + w*(w+1)*(w+2)*(w+3)*(w+4)/94500000)
    have hF_deriv : deriv F s = M6ps := by
      dsimp [F] <;> rw [M6_deriv_val_eq s hs1]
    have hdF : deriv (fun z : ℂ => riemannZeta z - F z) s = deriv riemannZeta s - M6ps := by
      have hsub := deriv_sub (f := riemannZeta) (g := F) (x := s) (differentiableAt_riemannZeta hs1) (hasDerivAt_M6 s hs1).differentiableAt <;> rw [hF_deriv] at hsub <;> change deriv (riemannZeta - F) s = deriv riemannZeta s - M6ps <;> exact hsub
    have hdif : deriv (fun z : ℂ => riemannZeta z - (1 + (2:ℂ)^(-z) + (3:ℂ)^(-z) + (4:ℂ)^(-z) + (5:ℂ)^(-z) * ((1/2 : ℂ) + 5/(z-1) + z/60 - z*(z+1)*(z+2)/90000 + z*(z+1)*(z+2)*(z+3)*(z+4)/94500000))) s = deriv riemannZeta s - M6ps := by
      simpa [F] using hdF
    have hb := deriv_riemannZeta_sub_M6_bound hsre hsim <;> rw [hdif] at hb <;> exact hb
  have hMp_bound : ‖M6ps‖ ≤ 13 := by
    dsimp [M6ps]
    have hlog2_le : ‖Complex.log 2‖ ≤ 1 := by
      have hC : Complex.log (2:ℂ) = ((Real.log 2:ℝ):ℂ) := (Complex.ofReal_log (x := 2) (by norm_num)).symm <;> rw [hC, Complex.norm_real, Real.norm_eq_abs, abs_le] <;> constructor <;> linarith only [Real.log_two_gt_d9, Real.log_two_lt_d9]
    have hlog3_le : ‖Complex.log 3‖ ≤ 2 := by
      have hC : Complex.log (3:ℂ) = ((Real.log 3:ℝ):ℂ) := (Complex.ofReal_log (x := 3) (by norm_num)).symm <;> rw [hC, Complex.norm_real, Real.norm_eq_abs, abs_le] <;> have hb := abs_le.mp log3_const_bound <;> constructor <;> linarith only [hb.1, hb.2]
    have hlog5_le : ‖Complex.log 5‖ ≤ 2 := by
      have hC : Complex.log (5:ℂ) = ((Real.log 5:ℝ):ℂ) := (Complex.ofReal_log (x := 5) (by norm_num)).symm <;> rw [hC, Complex.norm_real, Real.norm_eq_abs, abs_le] <;> have hb := abs_le.mp log5_const_bound <;> constructor <;> linarith only [hb.1, hb.2]
    have hQ5b : ‖Q5s‖ ≤ 12 := hQ5_bound <;> have hQ5pb : ‖Q5ps‖ ≤ 21 := hQ5p_bound
    have h4norm : ‖(4:ℂ)^(-s)‖ ≤ 1/4 := by
      rw [cpow_four_eq_sq, norm_pow]
      calc ‖(2:ℂ)^(-s)‖^2 ≤ (1/2:ℝ)^2 := pow_le_pow_left₀ (norm_nonneg _) hpow2_le 2
        _ = 1/4 := by norm_num
    have hterm1 : ‖-Complex.log 2 * (2:ℂ)^(-s)‖ ≤ 1/2 := by
      rw [norm_mul, norm_neg]; exact le_trans (mul_le_mul hlog2_le hpow2_le (norm_nonneg _) (by norm_num : (0:ℝ) ≤ 1)) (by norm_num)
    have hterm2 : ‖Complex.log 3 * (3:ℂ)^(-s)‖ ≤ 2/3 := by
      rw [norm_mul]; exact le_trans (mul_le_mul hlog3_le hpow3_le (norm_nonneg _) (by norm_num : (0:ℝ) ≤ 2)) (by norm_num)
    have hterm3 : ‖-(2 * Complex.log 2) * ((2:ℂ)^(-s))^2‖ ≤ 1/2 := by
      rw [norm_mul, norm_neg, norm_mul, norm_pow]
      have h2l : ‖(2:ℂ)‖ * ‖Complex.log 2‖ ≤ 2 := by
        rw [show ‖(2:ℂ)‖ = 2 by norm_num]; linarith only [hlog2_le]
      have hsq : ‖(2:ℂ)^(-s)‖^2 ≤ 1/4 := by
        calc ‖(2:ℂ)^(-s)‖^2 ≤ (1/2:ℝ)^2 := pow_le_pow_left₀ (norm_nonneg _) hpow2_le 2
          _ = 1/4 := by norm_num
      have hh := mul_le_mul h2l hsq (by positivity) (by norm_num : (0:ℝ) ≤ 2) <;> linarith only [hh]
    have hterm4 : ‖(5:ℂ)^(-s) * (Q5ps - Complex.log 5 * Q5s)‖ ≤ 9 := by
      rw [norm_mul]
      have hinside : ‖Q5ps - Complex.log 5 * Q5s‖ ≤ 45 := by
        have h1 := norm_sub_le Q5ps (Complex.log 5 * Q5s)
        have h2 : ‖Complex.log 5 * Q5s‖ ≤ 2 * 12 := by
          rw [norm_mul]; exact mul_le_mul hlog5_le hQ5b (norm_nonneg _) (by norm_num)
        linarith only [h1, h2, hQ5pb]
      have hh := mul_le_mul hpow5_le hinside (norm_nonneg _) (by norm_num : (0:ℝ) ≤ 1/5) <;> linarith only [hh]
    have h1 := norm_add_le (-Complex.log 2 * (2:ℂ)^(-s) - Complex.log 3 * (3:ℂ)^(-s) - (2 * Complex.log 2) * ((2:ℂ)^(-s))^2) ((5:ℂ)^(-s) * (Q5ps - Complex.log 5 * Q5s)) <;> have h2 := norm_sub_le (-Complex.log 2 * (2:ℂ)^(-s) - Complex.log 3 * (3:ℂ)^(-s)) ((2 * Complex.log 2) * ((2:ℂ)^(-s))^2) <;> have h3 := norm_sub_le (-Complex.log 2 * (2:ℂ)^(-s)) (Complex.log 3 * (3:ℂ)^(-s)) <;> have h4 : ‖-Complex.log 2 * (2:ℂ)^(-s)‖ ≤ 1/2 := hterm1 <;> have h5 : ‖Complex.log 3 * (3:ℂ)^(-s)‖ ≤ 2/3 := hterm2 <;> have h6 : ‖(2 * Complex.log 2) * ((2:ℂ)^(-s))^2‖ ≤ 1/2 := (by simpa [neg_mul] using hterm3)
    calc ‖-Complex.log 2 * (2:ℂ)^(-s) - Complex.log 3 * (3:ℂ)^(-s) - (2 * Complex.log 2) * ((2:ℂ)^(-s))^2 + (5:ℂ)^(-s) * (Q5ps - Complex.log 5 * Q5s)‖ ≤ ‖-Complex.log 2 * (2:ℂ)^(-s) - Complex.log 3 * (3:ℂ)^(-s) - (2 * Complex.log 2) * ((2:ℂ)^(-s))^2‖ + ‖(5:ℂ)^(-s) * (Q5ps - Complex.log 5 * Q5s)‖ := h1
      _ ≤ (‖-Complex.log 2 * (2:ℂ)^(-s) - Complex.log 3 * (3:ℂ)^(-s)‖ + ‖(2 * Complex.log 2) * ((2:ℂ)^(-s))^2‖) + ‖(5:ℂ)^(-s) * (Q5ps - Complex.log 5 * Q5s)‖ := add_le_add h2 (le_refl _)
      _ ≤ ((‖-Complex.log 2 * (2:ℂ)^(-s)‖ + ‖Complex.log 3 * (3:ℂ)^(-s)‖) + ‖(2 * Complex.log 2) * ((2:ℂ)^(-s))^2‖) + ‖(5:ℂ)^(-s) * (Q5ps - Complex.log 5 * Q5s)‖ := add_le_add (add_le_add h3 (le_refl _)) (le_refl _)
      _ ≤ ((1/2 + 2/3) + 1/2) + 9 := add_le_add (add_le_add (add_le_add h4 h5) h6) hterm4
      _ ≤ 13 := by norm_num
  have hratio_err : ‖(-(deriv riemannZeta s)/(riemannZeta s)) - (-(toC Mqp)/(toC Mq))‖ ≤ 1/1000 := by
    have hsplit : (-(deriv riemannZeta s)/(riemannZeta s)) - (-(toC Mqp)/(toC Mq)) = (-(deriv riemannZeta s - M6ps)/(riemannZeta s) + M6ps * (riemannZeta s - M6s)/(riemannZeta s * M6s)) + ( -M6ps/M6s + toC Mqp/toC Mq ) := by
      field_simp [hζ_ne, hM6_ne, hMq_ne] <;> ring
    rw [hsplit]
    have hA : ‖-(deriv riemannZeta s - M6ps)/(riemannZeta s) + M6ps * (riemannZeta s - M6s)/(riemannZeta s * M6s)‖ ≤ 3/10000 := by
      have h1 : ‖-(deriv riemannZeta s - M6ps)/(riemannZeta s)‖ ≤ (1/25000)/(3/4) := by
        rw [norm_div, norm_neg]; apply div_le_div₀ (by positivity) hderiv_close (by positivity) hζ_lower
      have h2 : ‖M6ps * (riemannZeta s - M6s)/(riemannZeta s * M6s)‖ ≤ 13*(1/100000)/((3/4)*(8/10)) := by
        rw [norm_div, norm_mul, norm_mul] <;> apply div_le_div₀ (by positivity)
        · exact mul_le_mul hMp_bound hζ_close (norm_nonneg _) (by norm_num)
        · positivity
        · exact mul_le_mul hζ_lower hM6_lower (by positivity) (by positivity)
      have htri := norm_add_le (-(deriv riemannZeta s - M6ps)/(riemannZeta s)) (M6ps * (riemannZeta s - M6s)/(riemannZeta s * M6s)) <;> have h1' : (1/25000)/(3/4) = 1/18750 := (by norm_num) <;> have h2' : 13*(1/100000)/((3/4)*(8/10)) = 13/60000 := (by norm_num) <;> linarith only [htri, h1, h2]
    have hB : ‖-M6ps/M6s + toC Mqp/(toC Mq)‖ ≤ 7/10000 := by
      have hsplit2 : -M6ps/M6s + toC Mqp/(toC Mq) = (-(M6ps - toC Mqp)/M6s + toC Mqp*(M6s - toC Mq)/(M6s * toC Mq)) := by
        field_simp [hM6_ne, hMq_ne]; ring
      rw [hsplit2]
      have h1 : ‖-(M6ps - toC Mqp)/M6s‖ ≤ (1/10000)/(8/10) := by
        rw [norm_div, norm_neg]; apply div_le_div₀ (by positivity) hMp_err (by positivity) hM6_lower
      have hMqp_bound : ‖toC Mqp‖ ≤ 13 := by
        rw [hMqp_eq]
        have hq2 : ‖(qlog2:ℂ)‖ ≤ 2 := by
          rw [show (qlog2:ℂ) = ((qlog2:ℝ):ℂ) by push_cast; ring, Complex.norm_real, Real.norm_eq_abs]; exact hqlog2abs
        have hq3 : ‖(qlog3:ℂ)‖ ≤ 2 := by
          rw [show (qlog3:ℂ) = ((qlog3:ℝ):ℂ) by push_cast; ring, Complex.norm_real, Real.norm_eq_abs]; exact hqlog3abs
        have hq5 : ‖(qlog5:ℂ)‖ ≤ 2 := by
          rw [show (qlog5:ℂ) = ((qlog5:ℝ):ℂ) by push_cast; ring, Complex.norm_real, Real.norm_eq_abs]; exact hqlog5abs
        have hc2q' : ‖toC c2Q‖ ≤ 51/100 := hc2q_le <;> have hc3q' : ‖toC c3Q‖ ≤ 51/100 := hc3q_le <;> have hc4q' : ‖toC c2sqQ‖ ≤ 13/50 := hc4q_le <;> have hc5q' : ‖toC c5Q‖ ≤ 21/100 := hc5q_le
        have hinside : ‖Q5ps - (qlog5:ℂ)*Q5s‖ ≤ 45 := by
          have h1 := norm_sub_le Q5ps ((qlog5:ℂ)*Q5s) <;> have h2 : ‖(qlog5:ℂ)*Q5s‖ ≤ 2*12 := (by rw [norm_mul]; exact mul_le_mul hq5 hQ5_bound (norm_nonneg _) (by norm_num)) <;> linarith only [h1, h2, hQ5p_bound]
        have ht1 : ‖-(qlog2:ℂ)*toC c2Q‖ ≤ 2*(51/100) := (by rw [norm_mul, norm_neg]; exact mul_le_mul hq2 hc2q' (norm_nonneg _) (by norm_num)) <;> have ht2 : ‖(qlog3:ℂ)*toC c3Q‖ ≤ 2*(51/100) := (by rw [norm_mul]; exact mul_le_mul hq3 hc3q' (norm_nonneg _) (by norm_num))
        have ht3 : ‖(2*(qlog2:ℂ))*toC c2sqQ‖ ≤ 4*(13/50) := by
          rw [norm_mul, norm_mul] <;> have h2q : ‖(2:ℂ)‖ * ‖(qlog2:ℂ)‖ ≤ 4 := (by rw [show ‖(2:ℂ)‖=2 by norm_num]; linarith only [hq2]) <;> exact le_trans (mul_le_mul h2q hc4q' (norm_nonneg _) (by norm_num)) (by norm_num)
        have ht4 : ‖toC c5Q * (Q5ps - (qlog5:ℂ)*Q5s)‖ ≤ (21/100)*45 := by
          rw [norm_mul]; exact mul_le_mul hc5q' hinside (norm_nonneg _) (by norm_num)
        have h1 := norm_add_le (-(qlog2:ℂ)*toC c2Q - (qlog3:ℂ)*toC c3Q - (2*(qlog2:ℂ))*toC c2sqQ) (toC c5Q * (Q5ps - (qlog5:ℂ)*Q5s)) <;> have h2 := norm_sub_le (-(qlog2:ℂ)*toC c2Q - (qlog3:ℂ)*toC c3Q) ((2*(qlog2:ℂ))*toC c2sqQ) <;> have h3 := norm_sub_le (-(qlog2:ℂ)*toC c2Q) ((qlog3:ℂ)*toC c3Q)
        calc ‖-(qlog2:ℂ)*toC c2Q - (qlog3:ℂ)*toC c3Q - (2*(qlog2:ℂ))*toC c2sqQ + toC c5Q * (Q5ps - (qlog5:ℂ)*Q5s)‖ ≤ ‖-(qlog2:ℂ)*toC c2Q - (qlog3:ℂ)*toC c3Q - (2*(qlog2:ℂ))*toC c2sqQ‖ + ‖toC c5Q * (Q5ps - (qlog5:ℂ)*Q5s)‖ := h1
          _ ≤ (‖-(qlog2:ℂ)*toC c2Q - (qlog3:ℂ)*toC c3Q‖ + ‖(2*(qlog2:ℂ))*toC c2sqQ‖) + ‖toC c5Q * (Q5ps - (qlog5:ℂ)*Q5s)‖ := add_le_add h2 (le_refl _)
          _ ≤ ((‖-(qlog2:ℂ)*toC c2Q‖ + ‖(qlog3:ℂ)*toC c3Q‖) + ‖(2*(qlog2:ℂ))*toC c2sqQ‖) + ‖toC c5Q * (Q5ps - (qlog5:ℂ)*Q5s)‖ := add_le_add (add_le_add h3 (le_refl _)) (le_refl _)
          _ ≤ ((2*(51/100) + 2*(51/100)) + 4*(13/50)) + 21/100*45 := add_le_add (add_le_add (add_le_add ht1 ht2) ht3) ht4
          _ ≤ 13 := by norm_num
      have h2 : ‖toC Mqp*(M6s - toC Mq)/(M6s * toC Mq)‖ ≤ 13*(1/50000)/((8/10)*(822/1000)) := by
        rw [norm_div, norm_mul, norm_mul] <;> have hsub : ‖M6s - toC Mq‖ ≤ 1/50000 := hM_err <;> have hnum := mul_le_mul hMqp_bound hsub (norm_nonneg _) (by norm_num) <;> have hden : (8/10)*(822/1000) ≤ ‖M6s‖ * ‖toC Mq‖ := mul_le_mul hM6_lower hMq_ge (by positivity) (by positivity) <;> apply div_le_div₀ (by positivity) hnum (by positivity) hden
      have htri := norm_add_le (-(M6ps - toC Mqp)/M6s) (toC Mqp*(M6s - toC Mq)/(M6s * toC Mq)) <;> have h1' : (1/10000)/(8/10) = 1/8000 := (by norm_num) <;> have h2' : 13*(1/50000)/((8/10)*(822/1000)) = 325/822000 := (by norm_num) <;> linarith only [htri, h1, h2]
    have htri := norm_add_le (-(deriv riemannZeta s - M6ps)/(riemannZeta s) + M6ps * (riemannZeta s - M6s)/(riemannZeta s * M6s)) (-M6ps/M6s + toC Mqp/toC Mq) <;> linarith only [htri, hA, hB]
  have hA_rewrite : -(deriv riemannZeta s) / riemannZeta s + Complex.log (2 * (Real.pi : ℂ)) - Complex.log s + 1 / (2 * s) + (Real.pi : ℂ) / 2 * Complex.tan ((Real.pi : ℂ) * s / 2) = (-(deriv riemannZeta s) / riemannZeta s - (-(toC Mqp)/(toC Mq))) + (E_real - Eq_complex) + toC Hq := by
    dsimp [E_real, Eq_complex] <;> rw [htoCHq] <;> ring
  rw [hA_rewrite] <;> have htri1 := norm_add_le (((-(deriv riemannZeta s) / riemannZeta s - (-(toC Mqp)/(toC Mq))) + (E_real - Eq_complex))) (toC Hq) <;> have htri2 := norm_add_le (-(deriv riemannZeta s) / riemannZeta s - (-(toC Mqp)/(toC Mq))) (E_real - Eq_complex)
  have hratio_err' : ‖-(deriv riemannZeta s) / riemannZeta s - (-(toC Mqp)/(toC Mq))‖ ≤ 1/1000 := by
    simpa [sub_eq_add_neg] using hratio_err
  linarith only [htri1, htri2, hratio_err', hE_diff, hHq_le]
private theorem logDeriv_zeta_left_short_grid_F6104 (k : Fin 275) : ‖LSeries (fun n : ℕ => ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ)) ((3 / 2 : ℂ) - (((2 * (k : ℝ) + 1) / 275 : ℝ) : ℂ) * I) + Complex.log (2 * (π : ℂ)) - Complex.log ((3 / 2 : ℂ) - (((2 * (k : ℝ) + 1) / 275 : ℝ) : ℂ) * I) + 1 / (2 * ((3 / 2 : ℂ) - (((2 * (k : ℝ) + 1) / 275 : ℝ) : ℂ) * I)) + (π : ℂ) / 2 * Complex.tan ((π : ℂ) * ((3 / 2 : ℂ) - (((2 * (k : ℝ) + 1) / 275 : ℝ) : ℂ) * I) / 2)‖ ≤ 1.702 := by
  have hs : 1 < ((3 / 2 : ℂ) - (((2 * (k : ℝ) + 1) / 275 : ℝ) : ℂ) * I).re := by
    norm_num
  rw [ArithmeticFunction.LSeries_vonMangoldt_eq_deriv_riemannZeta_div hs]
  simpa using analytic_grid_bound k
private lemma exists_grid_point_F6104 (t : ℝ) (ht0 : 0 ≤ t) (ht2 : t ≤ 2) : ∃ k : Fin 275, |t - (2 * (k : ℝ) + 1) / 275| ≤ 1 / 275 := by
  by_cases htop : t = 2
  · refine ⟨⟨274, by norm_num⟩, ?_⟩
    rw [htop]
    norm_num
  · have hlt : t < 2 := lt_of_le_of_ne ht2 htop
    have hnn : 0 ≤ (275 / 2 : ℝ) * t := by linarith
    have hlt275 : (275 / 2 : ℝ) * t < 275 := by linarith
    set m : ℕ := Nat.floor ((275 / 2 : ℝ) * t)
    have hm_lt : m < 275 := by
      exact (Nat.floor_lt hnn).mpr (by exact_mod_cast hlt275)
    have hm_le : (m : ℝ) ≤ (275 / 2 : ℝ) * t := Nat.floor_le hnn
    have hm_gt : (275 / 2 : ℝ) * t < (m : ℝ) + 1 := Nat.lt_floor_add_one ((275 / 2 : ℝ) * t)
    refine ⟨⟨m, hm_lt⟩, ?_⟩
    rw [abs_le]
    constructor <;> dsimp <;> linarith
private theorem logDeriv_zeta_left_short_main_le_F6104 (t : ℝ) (ht : |t| ≤ 2) : ‖LSeries (fun n : ℕ => ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ)) ((3 / 2 : ℂ) - t * I) + Complex.log (2 * (π : ℂ)) - Complex.log ((3 / 2 : ℂ) - t * I) + 1 / (2 * ((3 / 2 : ℂ) - t * I)) + (π : ℂ) / 2 * Complex.tan ((π : ℂ) * ((3 / 2 : ℂ) - t * I) / 2)‖ ≤ 1.78 - 1 / 27 := by
  suffices hnonneg : ∀ s : ℝ, 0 ≤ s → s ≤ 2 → ‖LSeries (fun n : ℕ => ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ)) ((3 / 2 : ℂ) - s * I)
        + Complex.log (2 * (π : ℂ)) - Complex.log ((3 / 2 : ℂ) - s * I)
        + 1 / (2 * ((3 / 2 : ℂ) - s * I))
        + (π : ℂ) / 2 * Complex.tan ((π : ℂ) * ((3 / 2 : ℂ) - s * I) / 2)‖ ≤ 1.78 - 1 / 27 by
    by_cases ht0 : 0 ≤ t
    · exact hnonneg t ht0 (le_trans (le_abs_self t) ht)
    · have hneg0 : 0 ≤ -t := by linarith
      have hneg2 : -t ≤ 2 := le_trans (neg_le_abs t) ht
      have hsym := logDeriv_zeta_left_short_main_neg_F6104 t
      rw [← hsym]
      exact hnonneg (-t) hneg0 hneg2
  intro s hs0 hs2
  obtain ⟨k, hk⟩ := exists_grid_point_F6104 s hs0 hs2
  set tk : ℝ := (2 * (k : ℝ) + 1) / 275 with htk_def
  have hL := logDeriv_zeta_left_short_L_lipschitz_F6104 s tk
  have hE := logDeriv_zeta_left_short_elem_lipschitz_F6104 s tk
  have hG := logDeriv_zeta_left_short_grid_F6104 k
  have hsplit : (LSeries (fun n : ℕ => ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ)) ((3 / 2 : ℂ) - s * I) + Complex.log (2 * (π : ℂ)) - Complex.log ((3 / 2 : ℂ) - s * I) + 1 / (2 * ((3 / 2 : ℂ) - s * I)) + (π : ℂ) / 2 * Complex.tan ((π : ℂ) * ((3 / 2 : ℂ) - s * I) / 2)) = (LSeries (fun n : ℕ => ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ)) ((3 / 2 : ℂ) - tk * I) + Complex.log (2 * (π : ℂ)) - Complex.log ((3 / 2 : ℂ) - tk * I) + 1 / (2 * ((3 / 2 : ℂ) - tk * I)) + (π : ℂ) / 2 * Complex.tan ((π : ℂ) * ((3 / 2 : ℂ) - tk * I) / 2))
      + (LSeries (fun n : ℕ => ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ)) ((3 / 2 : ℂ) - s * I) - LSeries (fun n : ℕ => ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ)) ((3 / 2 : ℂ) - tk * I))
      + ((Complex.log (2 * (π : ℂ)) - Complex.log ((3 / 2 : ℂ) - s * I) + 1 / (2 * ((3 / 2 : ℂ) - s * I)) + (π : ℂ) / 2 * Complex.tan ((π : ℂ) * ((3 / 2 : ℂ) - s * I) / 2)) - (Complex.log (2 * (π : ℂ)) - Complex.log ((3 / 2 : ℂ) - tk * I) + 1 / (2 * ((3 / 2 : ℂ) - tk * I)) + (π : ℂ) / 2 * Complex.tan ((π : ℂ) * ((3 / 2 : ℂ) - tk * I) / 2))) := by
    ring
  rw [hsplit]
  have htri1 := norm_add_le
    ((LSeries (fun n : ℕ => ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ)) ((3 / 2 : ℂ) - tk * I) + Complex.log (2 * (π : ℂ)) - Complex.log ((3 / 2 : ℂ) - tk * I) + 1 / (2 * ((3 / 2 : ℂ) - tk * I)) + (π : ℂ) / 2 * Complex.tan ((π : ℂ) * ((3 / 2 : ℂ) - tk * I) / 2)) + (LSeries (fun n : ℕ => ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ)) ((3 / 2 : ℂ) - s * I) - LSeries (fun n : ℕ => ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ)) ((3 / 2 : ℂ) - tk * I)))
    ((Complex.log (2 * (π : ℂ)) - Complex.log ((3 / 2 : ℂ) - s * I) + 1 / (2 * ((3 / 2 : ℂ) - s * I)) + (π : ℂ) / 2 * Complex.tan ((π : ℂ) * ((3 / 2 : ℂ) - s * I) / 2)) - (Complex.log (2 * (π : ℂ)) - Complex.log ((3 / 2 : ℂ) - tk * I) + 1 / (2 * ((3 / 2 : ℂ) - tk * I)) + (π : ℂ) / 2 * Complex.tan ((π : ℂ) * ((3 / 2 : ℂ) - tk * I) / 2)))
  have htri2 := norm_add_le
    (LSeries (fun n : ℕ => ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ)) ((3 / 2 : ℂ) - tk * I) + Complex.log (2 * (π : ℂ)) - Complex.log ((3 / 2 : ℂ) - tk * I) + 1 / (2 * ((3 / 2 : ℂ) - tk * I)) + (π : ℂ) / 2 * Complex.tan ((π : ℂ) * ((3 / 2 : ℂ) - tk * I) / 2))
    (LSeries (fun n : ℕ => ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ)) ((3 / 2 : ℂ) - s * I) - LSeries (fun n : ℕ => ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ)) ((3 / 2 : ℂ) - tk * I))
  have hG' : ‖LSeries (fun n : ℕ => ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ)) ((3 / 2 : ℂ) - tk * I)
      + Complex.log (2 * (π : ℂ)) - Complex.log ((3 / 2 : ℂ) - tk * I)
      + 1 / (2 * ((3 / 2 : ℂ) - tk * I))
      + (π : ℂ) / 2 * Complex.tan ((π : ℂ) * ((3 / 2 : ℂ) - tk * I) / 2)‖ ≤ 1.702 := by
    simpa [htk_def] using hG
  linarith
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
  exact logDeriv_zeta_left_short_main_le_F6104 t ht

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

#print axioms LeanLab.HelfgottMajor.Decomp457b.SqShortLeftLeaves.logDeriv_zeta_left_short_main_le
