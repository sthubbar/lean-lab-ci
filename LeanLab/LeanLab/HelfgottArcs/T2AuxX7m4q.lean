import LeanLab.HelfgottMajor.Decomp526a
import LeanLab.HelfgottMajor.Sec48
import LeanLab.HelfgottMajor.Moment389
import LeanLab.HelfgottMajor.Gamma431
import LeanLab.HelfgottMajor.LogMoment431
import LeanLab.HelfgottMajor.ZeroCount1623
import LeanLab.HelfgottMajor.Gaussian269
import LeanLab.HelfgottMajor.Continuation457
import LeanLab.HelfgottMajor.Decomp511b

/-!
Private helpers for the t^2 weight leaves of
`HelfgottArcs/DecompJ521LeavesProp48S124Prop48`, chat tag x7m4q.
-/

namespace LeanLab.HelfgottArcs.DecompJ521LeavesProp48S124Prop48

open Real MeasureTheory Set Filter
open scoped Topology Interval FourierTransform ENNReal
open LeanLab.HelfgottArcs LeanLab.HelfgottMajor

/-! ### Critical-line norm of the shifted Mellin transform -/

private theorem t2_critical_norm_le_x7m4q (δ : ℝ) (s : ℂ) (hs : s.re = 1 / 2) :
    ‖SplitGaussian123.gaussianMellin δ (s + 2)‖ ≤ 1.07791 := by
  have h := SplitGaussian123.mellin_norm_le δ (s + 2)
  have hre : (s + 2).re - 1 = (3 / 2 : ℝ) := by
    simp [Complex.add_re, hs]
    norm_num
  have hi : (∫ t in Set.Ioi (0 : ℝ), t ^ ((s + 2).re - 1) * exp (-t ^ 2 / 2))
      = ∫ t in Set.Ioi (0 : ℝ), t ^ (3 / 2 : ℝ) * exp (-t ^ 2 / 2) := by
    apply setIntegral_congr_fun measurableSet_Ioi
    intro t ht
    rw [hre]
  rw [hi] at h
  exact h.trans Moment389.three_halves_moment_bound

/-! ### Fourier representation of the shifted Mellin transform on the line 5/2 -/

private lemma t2_mellin_eq_fourier_x7m4q (δ : ℝ) (t : ℝ) :
    SplitGaussian123.gaussianMellin δ ((5 / 2 : ℂ) + (t : ℝ) * Complex.I)
      = 𝓕 (fun u : ℝ => (Real.exp ((5 / 2 : ℝ) * u) : ℂ) *
          ((Real.exp (-(Real.exp u) ^ 2 / 2) : ℂ) * e (δ * Real.exp u)))
          (-(t / (2 * π))) := by
  rw [show SplitGaussian123.gaussianMellin δ =
      mellin (fun x : ℝ => (Real.exp (-x ^ 2 / 2) : ℂ) * e (δ * x)) from rfl,
    mellin, fourier_eq']
  rw [← Real.range_exp, ← Set.image_univ]
  rw [integral_image_eq_integral_abs_deriv_smul MeasurableSet.univ
    (fun x _ => (hasDerivAt_exp x).hasDerivWithinAt)
    (fun x _ y _ hxy => Real.exp_injective hxy)]
  rw [setIntegral_univ]
  apply integral_congr_ae
  filter_upwards with u
  rw [smul_eq_mul, RCLike.real_smul_eq_coe_mul, smul_eq_mul, Complex.ofReal_exp,
    Complex.cpow_def_of_ne_zero (Complex.exp_ne_zero _),
    Complex.log_exp (by rw [Complex.ofReal_im]; linarith [Real.pi_pos])
      (by rw [Complex.ofReal_im]; linarith [Real.pi_pos]), Complex.ofReal_exp]
  simp only [inner_apply, Complex.ofReal_mul, Complex.ofReal_neg, Complex.ofReal_ofNat,
    abs_of_pos (exp_pos u)]
  have hL : ((exp u : ℝ) : ℂ) *
      (Complex.exp ((u : ℂ) * ((5 / 2 : ℂ) + ((t : ℝ) * Complex.I) - 1)) *
        ((Real.exp (-(Real.exp u) ^ 2 / 2) : ℂ) * e (δ * Real.exp u)))
      = Complex.exp ((u : ℂ) * ((5 / 2 : ℂ) + ((t : ℝ) * Complex.I))) *
        ((Real.exp (-(Real.exp u) ^ 2 / 2) : ℂ) * e (δ * Real.exp u)) := by
    rw [Complex.ofReal_exp, ← mul_assoc, ← Complex.exp_add]
    congr 2
    ring_nf
  have hR : Complex.exp ((-2 : ℂ) * (π : ℂ) * ((u : ℂ) * -((t : ℝ) / (2 * π) : ℝ)) * Complex.I) *
      (((Real.exp ((5 / 2 : ℝ) * u) : ℝ) : ℂ) *
        ((Real.exp (-(Real.exp u) ^ 2 / 2) : ℂ) * e (δ * Real.exp u)))
      = Complex.exp ((u : ℂ) * ((5 / 2 : ℂ) + ((t : ℝ) * Complex.I))) *
        ((Real.exp (-(Real.exp u) ^ 2 / 2) : ℂ) * e (δ * Real.exp u)) := by
    rw [← mul_assoc, Complex.ofReal_exp, ← Complex.exp_add]
    congr 2
    push_cast
    field_simp
    ring_nf
  simp only [← Complex.ofReal_exp]
  exact hL.trans hR.symm

private lemma t2_log_mellin_eq_fourier_x7m4q (δ t : ℝ) :
    mellin (fun x : ℝ => (Real.log x : ℂ) *
        ((Real.exp (-x ^ 2 / 2) : ℂ) * e (δ * x)))
        ((5 / 2 : ℂ) + (t : ℝ) * Complex.I)
      = 𝓕 (fun u : ℝ => (u : ℂ) * ((Real.exp ((5 / 2 : ℝ) * u) : ℂ) *
          ((Real.exp (-(Real.exp u) ^ 2 / 2) : ℂ) * e (δ * Real.exp u))))
          (-(t / (2 * π))) := by
  rw [mellin, fourier_eq']
  rw [← Real.range_exp, ← Set.image_univ]
  rw [integral_image_eq_integral_abs_deriv_smul MeasurableSet.univ
    (fun x _ => (hasDerivAt_exp x).hasDerivWithinAt)
    (fun x _ y _ hxy => Real.exp_injective hxy)]
  rw [setIntegral_univ]
  apply integral_congr_ae
  filter_upwards with u
  rw [smul_eq_mul, RCLike.real_smul_eq_coe_mul, smul_eq_mul, Complex.ofReal_exp,
    Complex.cpow_def_of_ne_zero (Complex.exp_ne_zero _),
    Complex.log_exp (by rw [Complex.ofReal_im]; linarith [Real.pi_pos])
      (by rw [Complex.ofReal_im]; linarith [Real.pi_pos]), Complex.ofReal_exp, Real.log_exp]
  simp only [inner_apply, Complex.ofReal_mul, Complex.ofReal_neg, Complex.ofReal_ofNat,
    abs_of_pos (exp_pos u)]
  set G : ℂ := (Real.exp (-(Real.exp u) ^ 2 / 2) : ℂ) * e (δ * Real.exp u) with hGdef
  set s : ℂ := (5 / 2 : ℂ) + (t : ℝ) * Complex.I with hsdef
  have hL : ((Real.exp u : ℝ) : ℂ) * (Complex.exp ((u : ℂ) * (s - 1)) * G)
      = Complex.exp ((u : ℂ) * s) * G := by
    rw [Complex.ofReal_exp, ← mul_assoc, ← Complex.exp_add]
    congr 2
    rw [hsdef]
    ring_nf
  have hR : Complex.exp ((-2 : ℂ) * (π : ℂ) * ((u : ℂ) * -((t : ℝ) / (2 * π) : ℝ)) * Complex.I) *
      (((Real.exp ((5 / 2 : ℝ) * u) : ℝ) : ℂ) * G)
      = Complex.exp ((u : ℂ) * s) * G := by
    rw [← mul_assoc, Complex.ofReal_exp, ← Complex.exp_add]
    congr 2
    rw [hsdef]
    push_cast
    field_simp
    ring_nf
  simp only [← Complex.ofReal_exp]
  calc ((Real.exp u : ℝ) : ℂ) * (Complex.exp ((u : ℂ) * (s - 1)) * ((u : ℂ) * G))
      = (u : ℂ) * (((Real.exp u : ℝ) : ℂ) * (Complex.exp ((u : ℂ) * (s - 1)) * G)) := by ring
    _ = (u : ℂ) * (Complex.exp ((u : ℂ) * s) * G) := by rw [hL]
    _ = (u : ℂ) * (Complex.exp ((-2 : ℂ) * (π : ℂ) *
          ((u : ℂ) * -((t : ℝ) / (2 * π) : ℝ)) * Complex.I) *
          (((Real.exp ((5 / 2 : ℝ) * u) : ℝ) : ℂ) * G)) := by
        rw [hR]
    _ = Complex.exp ((-2 : ℂ) * (π : ℂ) * ((u : ℂ) * -((t : ℝ) / (2 * π) : ℝ)) * Complex.I) *
          ((u : ℂ) * (((Real.exp ((5 / 2 : ℝ) * u) : ℝ) : ℂ) * G)) := by ring

/-! ### Decay and integrability of the profiles in log coordinates -/

private lemma t2_gauss_isBigO_top_x7m4q (δ : ℝ) :
    (fun x : ℝ => (Real.exp (-x ^ 2 / 2) : ℂ) * e (δ * x)) =O[Filter.atTop]
      (fun x : ℝ => x ^ (-(3 : ℝ))) := by
  have h1 : (fun x : ℝ => Real.exp (-x ^ 2 / 2)) =o[Filter.atTop]
      (fun x : ℝ => Real.exp (-x)) := by
    refine (exp_neg_mul_sq_isLittleO_exp_neg (b := 1 / 2) (by norm_num)).congr' ?_ ?_
    · filter_upwards with x
      congr 1
      ring
    · filter_upwards with x
      rfl
  have h2 : (fun x : ℝ => Real.exp (-x)) =o[Filter.atTop] (fun x : ℝ => x ^ (-(3 : ℝ))) := by
    simpa only [one_mul, neg_mul] using
      isLittleO_exp_neg_mul_rpow_atTop (by norm_num : (0 : ℝ) < 1) (-3)
  have h3 := (h1.trans h2).isBigO
  rw [← Asymptotics.isBigO_norm_left]
  refine h3.congr' (Filter.Eventually.of_forall fun x => ?_)
    (Filter.Eventually.of_forall fun x => rfl)
  exact (Decomp389b.gauss_norm δ x).symm

private lemma t2_gauss_isBigO_bot_x7m4q (δ : ℝ) :
    (fun x : ℝ => (Real.exp (-x ^ 2 / 2) : ℂ) * e (δ * x)) =O[𝓝[>] (0 : ℝ)]
      (fun x : ℝ => x ^ (-(0 : ℝ))) := by
  refine Asymptotics.IsBigO.of_bound 1 ?_
  filter_upwards [self_mem_nhdsWithin] with x hx
  have hxpos : 0 < x := hx
  have hg : ‖x ^ (-(0 : ℝ))‖ = 1 := by
    rw [Real.norm_eq_abs,
      show x ^ (-(0 : ℝ)) = 1 by rw [show -(0 : ℝ) = 0 by norm_num, Real.rpow_zero],
      abs_one]
  rw [Decomp389b.gauss_norm δ x, hg, mul_one]
  have hle : -x ^ 2 / 2 ≤ 0 := by
    have : 0 ≤ x ^ 2 := sq_nonneg x
    linarith
  calc Real.exp (-x ^ 2 / 2) ≤ Real.exp 0 := Real.exp_le_exp.mpr hle
    _ = 1 := Real.exp_zero

private lemma t2_gauss_deriv_eq_mellin_log_x7m4q (δ : ℝ) (t : ℝ) :
    deriv (SplitGaussian123.gaussianMellin δ) ((5 / 2 : ℂ) + (t : ℝ) * Complex.I) =
      mellin (fun x : ℝ => (Real.log x : ℂ) *
        ((Real.exp (-x ^ 2 / 2) : ℂ) * e (δ * x))) ((5 / 2 : ℂ) + (t : ℝ) * Complex.I) := by
  have hc : Continuous (fun x : ℝ => (Real.exp (-x ^ 2 / 2) : ℂ) * e (δ * x)) := by
    unfold e
    fun_prop
  have hsre : ((5 / 2 : ℂ) + (t : ℝ) * Complex.I).re = 5 / 2 := by simp
  have h := (mellin_hasDerivAt_of_isBigO_rpow (f := fun x : ℝ =>
      (Real.exp (-x ^ 2 / 2) : ℂ) * e (δ * x))
      (hc.locallyIntegrable.locallyIntegrableOn _) (t2_gauss_isBigO_top_x7m4q δ)
      (by rw [hsre]; norm_num)
      (t2_gauss_isBigO_bot_x7m4q δ)
      (by rw [hsre]; norm_num)).2
  rw [show SplitGaussian123.gaussianMellin δ =
      mellin (fun x : ℝ => (Real.exp (-x ^ 2 / 2) : ℂ) * e (δ * x)) from rfl]
  rw [h.deriv]
  congr 1

private lemma t2_gauss_deriv_eq_fourier_x7m4q (δ t : ℝ) :
    deriv (SplitGaussian123.gaussianMellin δ) ((5 / 2 : ℂ) + (t : ℝ) * Complex.I) =
      𝓕 (fun u : ℝ => (u : ℂ) * ((Real.exp ((5 / 2 : ℝ) * u) : ℂ) *
        ((Real.exp (-(Real.exp u) ^ 2 / 2) : ℂ) * e (δ * Real.exp u))))
        (-(t / (2 * π))) := by
  rw [t2_gauss_deriv_eq_mellin_log_x7m4q]
  exact t2_log_mellin_eq_fourier_x7m4q δ t

private lemma t2_profile_norm_x7m4q (δ u : ℝ) :
    ‖(Real.exp ((5 / 2 : ℝ) * u) : ℂ) *
      ((Real.exp (-(Real.exp u) ^ 2 / 2) : ℂ) * e (δ * Real.exp u))‖ =
      Real.exp ((5 / 2 : ℝ) * u) * Real.exp (-(Real.exp u) ^ 2 / 2) := by
  rw [norm_mul, norm_mul, Decomp389b.norm_e, mul_one, Complex.norm_real,
    Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Complex.norm_real,
    Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]

private lemma t2_profile_norm_sq_x7m4q (δ u : ℝ) :
    ‖(Real.exp ((5 / 2 : ℝ) * u) : ℂ) *
      ((Real.exp (-(Real.exp u) ^ 2 / 2) : ℂ) * e (δ * Real.exp u))‖ ^ 2 =
      Real.exp (5 * u) * Real.exp (-(Real.exp u) ^ 2) := by
  rw [t2_profile_norm_x7m4q, mul_pow]
  have h1 : Real.exp ((5 / 2 : ℝ) * u) ^ 2 = Real.exp (5 * u) := by
    rw [sq, ← Real.exp_add]
    congr 1
    ring
  have h2 : Real.exp (-(Real.exp u) ^ 2 / 2) ^ 2 = Real.exp (-(Real.exp u) ^ 2) := by
    rw [sq, ← Real.exp_add]
    congr 1
    ring
  rw [h1, h2]

private lemma t2_profile_le_x7m4q (δ u : ℝ) :
    ‖(Real.exp ((5 / 2 : ℝ) * u) : ℂ) *
      ((Real.exp (-(Real.exp u) ^ 2 / 2) : ℂ) * e (δ * Real.exp u))‖ ≤
      4 * Real.exp (-(1 / 4 : ℝ) * |u|) := by
  rw [t2_profile_norm_x7m4q]
  rcases le_total u 0 with hu | hu
  · have habs : |u| = -u := abs_of_nonpos hu
    have h1 : Real.exp ((5 / 2 : ℝ) * u) ≤ Real.exp (u / 4) :=
      Real.exp_le_exp.mpr (by nlinarith)
    have h2 : Real.exp (-(Real.exp u) ^ 2 / 2) ≤ 1 := by
      rw [← Real.exp_zero]
      exact Real.exp_le_exp.mpr (by nlinarith [sq_nonneg (Real.exp u)])
    have hpos : 0 < Real.exp (u / 4) := Real.exp_pos _
    have heq : Real.exp (-(1 / 4 : ℝ) * |u|) = Real.exp (u / 4) := by
      rw [habs]; congr 1; ring
    rw [heq]
    calc Real.exp ((5 / 2 : ℝ) * u) * Real.exp (-(Real.exp u) ^ 2 / 2)
        ≤ Real.exp (u / 4) * 1 := mul_le_mul h1 h2 (Real.exp_pos _).le hpos.le
      _ ≤ 4 * Real.exp (u / 4) := by linarith [hpos]
  · have habs : |u| = u := abs_of_nonneg hu
    have hprod : Real.exp ((5 / 2 : ℝ) * u) * Real.exp (-(Real.exp u) ^ 2 / 2) =
        Real.exp ((5 / 2 : ℝ) * u - (Real.exp u) ^ 2 / 2) := by
      rw [← Real.exp_add]
      congr 1
      ring
    have hs : (Real.exp u) ^ 2 = Real.exp (2 * u) := by
      rw [sq, ← Real.exp_add]
      congr 1
      ring
    have hq := quadratic_le_exp_of_nonneg (show (0 : ℝ) ≤ 2 * u by linarith)
    have hq2 : 1 + 2 * u + 2 * u ^ 2 ≤ (Real.exp u) ^ 2 := by
      rw [hs]
      nlinarith
    have hbnd : (5 / 2 : ℝ) * u - (Real.exp u) ^ 2 / 2 ≤ 1 - (1 / 4) * u := by
      nlinarith [sq_nonneg (u - 7 / 8)]
    have hexp : Real.exp ((5 / 2 : ℝ) * u - (Real.exp u) ^ 2 / 2) ≤
        Real.exp (1 - (1 / 4) * u) :=
      Real.exp_le_exp.mpr hbnd
    have hrew : Real.exp (1 - (1 / 4) * u) =
        Real.exp 1 * Real.exp (-(1 / 4 : ℝ) * |u|) := by
      rw [habs, ← Real.exp_add]
      congr 1
      ring
    rw [hprod]
    calc Real.exp ((5 / 2 : ℝ) * u - (Real.exp u) ^ 2 / 2)
        ≤ Real.exp (1 - (1 / 4) * u) := hexp
      _ = Real.exp 1 * Real.exp (-(1 / 4 : ℝ) * |u|) := hrew
      _ ≤ 4 * Real.exp (-(1 / 4 : ℝ) * |u|) := by
          apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
          linarith [Real.exp_one_lt_d9]

private lemma t2_weighted_le_x7m4q (δ u : ℝ) :
    ‖(u : ℂ) * ((Real.exp ((5 / 2 : ℝ) * u) : ℂ) *
      ((Real.exp (-(Real.exp u) ^ 2 / 2) : ℂ) * e (δ * Real.exp u)))‖ ≤
      32 * Real.exp (-(1 / 8 : ℝ) * |u|) := by
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
  have h1 := t2_profile_le_x7m4q δ u
  have h2 : |u| ≤ 8 * Real.exp (|u| / 8) := by
    have h := Real.add_one_le_exp (|u| / 8)
    nlinarith [abs_nonneg u]
  have hmul := mul_le_mul h2 h1 (norm_nonneg _) (by positivity)
  have heq : 8 * Real.exp (|u| / 8) * (4 * Real.exp (-(1 / 4 : ℝ) * |u|)) =
      32 * Real.exp (-(1 / 8 : ℝ) * |u|) := by
    rw [show 8 * Real.exp (|u| / 8) * (4 * Real.exp (-(1 / 4 : ℝ) * |u|)) =
      32 * (Real.exp (|u| / 8) * Real.exp (-(1 / 4 : ℝ) * |u|)) by ring]
    rw [← Real.exp_add]
    congr 2
    ring
  calc |u| * ‖(Real.exp ((5 / 2 : ℝ) * u) : ℂ) *
        ((Real.exp (-(Real.exp u) ^ 2 / 2) : ℂ) * e (δ * Real.exp u))‖
      ≤ (8 * Real.exp (|u| / 8)) * (4 * Real.exp (-(1 / 4 : ℝ) * |u|)) := hmul
    _ = _ := heq

private lemma t2_uprofile_continuous_x7m4q (δ : ℝ) :
    Continuous (fun u : ℝ => (Real.exp ((5 / 2 : ℝ) * u) : ℂ) *
      ((Real.exp (-(Real.exp u) ^ 2 / 2) : ℂ) * e (δ * Real.exp u))) := by
  unfold e
  fun_prop

private lemma t2_weighted_continuous_x7m4q (δ : ℝ) :
    Continuous (fun u : ℝ => (u : ℂ) * ((Real.exp ((5 / 2 : ℝ) * u) : ℂ) *
      ((Real.exp (-(Real.exp u) ^ 2 / 2) : ℂ) * e (δ * Real.exp u)))) := by
  unfold e
  fun_prop

private lemma t2_profile_integrable_x7m4q (δ : ℝ) :
    Integrable (fun u : ℝ => (Real.exp ((5 / 2 : ℝ) * u) : ℂ) *
      ((Real.exp (-(Real.exp u) ^ 2 / 2) : ℂ) * e (δ * Real.exp u))) := by
  refine Integrable.mono' ((Decomp389b.integrable_exp_neg_abs_mul (c := 1 / 4)
    (by norm_num)).const_mul 4)
    (t2_uprofile_continuous_x7m4q δ).aestronglyMeasurable ?_
  filter_upwards with u
  have h := t2_profile_le_x7m4q δ u
  simpa [show -(1 / 4 : ℝ) * |u| = -|u| / 4 by ring] using h

private lemma t2_profile_memLp_x7m4q (δ : ℝ) :
    MemLp (fun u : ℝ => (Real.exp ((5 / 2 : ℝ) * u) : ℂ) *
      ((Real.exp (-(Real.exp u) ^ 2 / 2) : ℂ) * e (δ * Real.exp u))) 2 := by
  have hg : MemLp (fun u : ℝ => Real.exp (-(1 / 4 : ℝ) * |u|)) 2 := by
    rw [memLp_two_iff_integrable_sq_norm
      (by fun_prop : Continuous (fun u : ℝ => Real.exp (-(1 / 4 : ℝ) * |u|))).aestronglyMeasurable]
    refine (Decomp389b.integrable_exp_neg_abs_mul (c := 1 / 2) (by norm_num)).congr ?_
    filter_upwards with u
    have hp : 0 < Real.exp (-(1 / 4 : ℝ) * |u|) := Real.exp_pos _
    rw [Real.norm_eq_abs, abs_of_pos hp, sq, ← Real.exp_add]
    congr 1
    rw [show -(1 / 2 : ℝ) * |u| = -|u| / 2 by ring]
    ring
  refine MemLp.mono' (hg.const_mul 4)
    (t2_uprofile_continuous_x7m4q δ).aestronglyMeasurable ?_
  filter_upwards with u
  exact t2_profile_le_x7m4q δ u

private lemma t2_weighted_integrable_x7m4q (δ : ℝ) :
    Integrable (fun u : ℝ => (u : ℂ) * ((Real.exp ((5 / 2 : ℝ) * u) : ℂ) *
      ((Real.exp (-(Real.exp u) ^ 2 / 2) : ℂ) * e (δ * Real.exp u)))) := by
  refine Integrable.mono' ((Decomp389b.integrable_exp_neg_abs_mul (c := 1 / 8)
    (by norm_num)).const_mul 32)
    (t2_weighted_continuous_x7m4q δ).aestronglyMeasurable ?_
  filter_upwards with u
  have h := t2_weighted_le_x7m4q δ u
  simpa [show -(1 / 8 : ℝ) * |u| = -|u| / 8 by ring] using h

private lemma t2_weighted_memLp_x7m4q (δ : ℝ) :
    MemLp (fun u : ℝ => (u : ℂ) * ((Real.exp ((5 / 2 : ℝ) * u) : ℂ) *
      ((Real.exp (-(Real.exp u) ^ 2 / 2) : ℂ) * e (δ * Real.exp u)))) 2 := by
  have hg : MemLp (fun u : ℝ => Real.exp (-(1 / 8 : ℝ) * |u|)) 2 := by
    rw [memLp_two_iff_integrable_sq_norm
      (by fun_prop : Continuous (fun u : ℝ => Real.exp (-(1 / 8 : ℝ) * |u|))).aestronglyMeasurable]
    refine (Decomp389b.integrable_exp_neg_abs_mul (c := 1 / 4) (by norm_num)).congr ?_
    filter_upwards with u
    have hp : 0 < Real.exp (-(1 / 8 : ℝ) * |u|) := Real.exp_pos _
    rw [Real.norm_eq_abs, abs_of_pos hp, sq, ← Real.exp_add]
    congr 1
    rw [show -(1 / 4 : ℝ) * |u| = -|u| / 4 by ring]
    ring
  refine MemLp.mono' (hg.const_mul 32)
    (t2_weighted_continuous_x7m4q δ).aestronglyMeasurable ?_
  filter_upwards with u
  exact t2_weighted_le_x7m4q δ u

/-! ### Gamma second derivative at 5/2 and the log squared moment -/

private lemma gamma_five_halves_x7m4q : Real.Gamma (5 / 2 : ℝ) = 3 * Real.sqrt Real.pi / 4 := by
  have h1 : Real.Gamma (5 / 2 : ℝ) = (3 / 2 : ℝ) * Real.Gamma (3 / 2 : ℝ) := by
    convert Real.Gamma_add_one (show (3 / 2 : ℝ) ≠ 0 by norm_num) using 1
    norm_num
  have h2 : Real.Gamma (3 / 2 : ℝ) = (1 / 2 : ℝ) * Real.Gamma (1 / 2 : ℝ) := by
    convert Real.Gamma_add_one (show (1 / 2 : ℝ) ≠ 0 by norm_num) using 1
    norm_num
  rw [h1, h2, Real.Gamma_one_half_eq]
  ring

private lemma gamma_deriv2_add_one_x7m4q {s : ℂ} (hs : 0 < s.re) :
    deriv (deriv Complex.Gamma) (s + 1) =
      2 * deriv Complex.Gamma s + s * deriv (deriv Complex.Gamma) s := by
  have han : AnalyticAt ℂ Complex.Gamma s := Gamma431.analyticAt_Gamma_of_re_pos s hs
  have han1 : AnalyticAt ℂ Complex.Gamma (s + 1) :=
    Gamma431.analyticAt_Gamma_of_re_pos (s + 1) (by simp; linarith)
  have han' : AnalyticAt ℂ (deriv Complex.Gamma) s := han.deriv
  have han1' : AnalyticAt ℂ (deriv Complex.Gamma) (s + 1) := han1.deriv
  have hF : HasDerivAt (fun z : ℂ => deriv Complex.Gamma (z + 1))
      (deriv (deriv Complex.Gamma) (s + 1)) s := by
    have h := (han1'.differentiableAt.hasDerivAt).comp s
      (show HasDerivAt (fun z : ℂ => z + 1) 1 s by
        simpa using (hasDerivAt_id s).add_const 1)
    simpa only [Function.comp_def, mul_one] using h
  have hH : HasDerivAt (fun z : ℂ => Complex.Gamma z + z * deriv Complex.Gamma z)
      (2 * deriv Complex.Gamma s + s * deriv (deriv Complex.Gamma) s) s := by
    have hG := han.differentiableAt.hasDerivAt
    have hD := han'.differentiableAt.hasDerivAt
    have h := hG.add ((hasDerivAt_id s).mul hD)
    convert h using 1
    · funext z
      simp
    · simp
      ring
  have hev : (fun z : ℂ => deriv Complex.Gamma (z + 1)) =ᶠ[𝓝 s]
      (fun z : ℂ => Complex.Gamma z + z * deriv Complex.Gamma z) := by
    filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds hs] with z hz
    have hzne : z ≠ 0 := by
      intro h0
      have := congrArg Complex.re h0
      simp at this
      linarith
    exact Complex.deriv_Gamma_add_one z hzne
  exact (hF.congr_of_eventuallyEq hev.symm).unique hH

private lemma gamma_deriv2_five_halves_x7m4q :
    deriv (deriv Complex.Gamma) (5 / 2 : ℂ) = 8 * (Sec48.mLog : ℂ) := by
  set g : ℂ := (Real.eulerMascheroniConstant : ℂ) with hg
  set L : ℂ := (Real.log 2 : ℂ) with hL
  set p : ℂ := (Real.pi : ℂ) with hp
  set r : ℂ := (Real.sqrt Real.pi : ℂ) with hr
  have hsqrt : ((Real.sqrt Real.pi : ℝ) : ℂ) = (Real.pi : ℂ) ^ (1 / 2 : ℂ) := by
    have h := (Complex.ofReal_cpow Real.pi_pos.le (1 / 2 : ℝ)).symm
    rw [← Real.sqrt_eq_rpow] at h
    norm_num only [Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_ofNat] at h
    exact h.symm
  have hGhalf : Complex.Gamma (1 / 2 : ℂ) = r := by
    rw [Complex.Gamma_one_half_eq, hr]
    exact hsqrt.symm
  have hDhalf : deriv Complex.Gamma (1 / 2 : ℂ) = -(r * (g + 2 * L)) := by
    have := Complex.hasDerivAt_Gamma_one_half.deriv
    simpa [hg, hL, hr, mul_assoc] using this
  have hD2half : deriv (deriv Complex.Gamma) (1 / 2 : ℂ) =
      r * ((g + 2 * L) ^ 2 + p ^ 2 / 2) := by
    have := Gamma431.deriv2_Gamma_one_half
    simpa [hg, hL, hp, hr] using this
  have hG3 : Complex.Gamma (3 / 2 : ℂ) = (1 / 2 : ℂ) * r := by
    have h3 := Complex.Gamma_add_one (1 / 2 : ℂ) (by norm_num)
    have harg : (1 / 2 : ℂ) + 1 = 3 / 2 := by norm_num
    rw [harg, hGhalf] at h3
    exact h3
  have hG5 : Complex.Gamma (5 / 2 : ℂ) = (3 / 4 : ℂ) * r := by
    have h3 := Complex.Gamma_add_one (3 / 2 : ℂ) (by norm_num)
    have harg : (3 / 2 : ℂ) + 1 = 5 / 2 := by norm_num
    rw [harg, hG3] at h3
    rw [h3]
    ring
  have hD3 : deriv Complex.Gamma (3 / 2 : ℂ) =
      Complex.Gamma (1 / 2 : ℂ) + (1 / 2 : ℂ) * deriv Complex.Gamma (1 / 2 : ℂ) := by
    have h := Complex.deriv_Gamma_add_one (1 / 2 : ℂ) (by norm_num)
    have harg : (1 / 2 : ℂ) + 1 = 3 / 2 := by norm_num
    rwa [harg] at h
  have hD2three : deriv (deriv Complex.Gamma) (3 / 2 : ℂ) =
      2 * deriv Complex.Gamma (1 / 2 : ℂ) +
        (1 / 2 : ℂ) * deriv (deriv Complex.Gamma) (1 / 2 : ℂ) := by
    have h := gamma_deriv2_add_one_x7m4q (s := (1 / 2 : ℂ)) (by norm_num)
    have harg : (1 / 2 : ℂ) + 1 = 3 / 2 := by norm_num
    rwa [harg] at h
  have hD2five : deriv (deriv Complex.Gamma) (5 / 2 : ℂ) =
      2 * deriv Complex.Gamma (3 / 2 : ℂ) +
        (3 / 2 : ℂ) * deriv (deriv Complex.Gamma) (3 / 2 : ℂ) := by
    have h := gamma_deriv2_add_one_x7m4q (s := (3 / 2 : ℂ)) (by norm_num)
    have harg : (3 / 2 : ℂ) + 1 = 5 / 2 := by norm_num
    rwa [harg] at h
  rw [hD2five, hD2three, hD3, hDhalf, hD2half, hGhalf]
  unfold Sec48.mLog
  push_cast
  rw [hg, hL, hp, hr]
  ring

private lemma gamma_second_log_integral_five_halves_x7m4q :
    (∫ t in Ioi (0 : ℝ), (t : ℂ) ^ (((5 / 2 : ℝ) - 1) : ℂ) *
      ((Real.log t ^ 2 * Real.exp (-t) : ℝ) : ℂ)) =
      deriv (deriv Complex.Gamma) (5 / 2 : ℂ) := by
  let f : ℝ → ℂ := fun t => ((Real.log t * Real.exp (-t) : ℝ) : ℂ)
  have hc : ContinuousOn f (Ioi (0 : ℝ)) := by
    intro t ht
    unfold f
    exact (Complex.continuous_ofReal.continuousAt.comp
      ((Real.continuousAt_log (ne_of_gt ht)).mul
        (Real.continuous_exp.comp continuous_neg).continuousAt)).continuousWithinAt
  have htop : f =O[atTop] (fun t : ℝ => t ^ (-(3 : ℝ))) := by
    have hl := (isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1)).isBigO
    have he : (fun t : ℝ => Real.exp (-t)) =O[atTop] (fun t : ℝ => t ^ (-4 : ℝ)) := by
      simpa only [one_mul, neg_mul] using
        (isLittleO_exp_neg_mul_rpow_atTop (by norm_num : (0 : ℝ) < 1) (-4)).isBigO
    have hh := hl.mul he
    have hh' : (fun t : ℝ => Real.log t * Real.exp (-t)) =O[atTop]
        (fun t : ℝ => t ^ (-(3 : ℝ))) := by
      apply hh.congr' (Filter.Eventually.of_forall fun _ => rfl)
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
      rw [← Real.rpow_add ht]
      norm_num
    rw [← Asymptotics.isBigO_norm_left]
    simpa only [f, Complex.norm_real, Asymptotics.isBigO_norm_left] using hh'
  have hbot : f =O[𝓝[>] 0] (fun t : ℝ => t ^ (-(1 / 4 : ℝ))) := by
    have hl := (isLittleO_log_rpow_nhdsGT_zero (by norm_num : (-(1 / 4 : ℝ)) < 0)).isBigO
    have hexp : ContinuousWithinAt (fun t : ℝ => Real.exp (-t)) (Ioi 0) 0 :=
      (Real.continuous_exp.comp continuous_neg).continuousWithinAt
    have he : (fun t : ℝ => Real.exp (-t)) =O[𝓝[>] 0] (fun _ : ℝ => (1 : ℝ)) :=
      Asymptotics.isBigO_const_of_tendsto (by simpa using! hexp) one_ne_zero
    have hh := hl.mul he
    rw [← Asymptotics.isBigO_norm_left]
    simpa only [f, Complex.norm_real, Asymptotics.isBigO_norm_left, mul_one] using hh
  have hd := (mellin_hasDerivAt_of_isBigO_rpow (f := f) (s := (5 / 2 : ℂ))
    (hc.locallyIntegrableOn measurableSet_Ioi) htop
    (by norm_num : ((5 / 2 : ℂ)).re < 3) hbot
    (by norm_num : (1 / 4 : ℝ) < ((5 / 2 : ℂ)).re)).2
  have hfirst (s : ℂ) (hs : 0 < s.re) : deriv Complex.Gamma s = mellin f s := by
    simpa only [mellin, f, smul_eq_mul, Complex.ofReal_mul] using
      (Complex.hasDerivAt_Gamma_of_re_pos hs).deriv
  have heq : deriv Complex.Gamma =ᶠ[𝓝 (5 / 2 : ℂ)] mellin f := by
    filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds
      (show (0 : ℝ) < (5 / 2 : ℂ).re by norm_num)] with z hz
    exact hfirst z hz
  have hres := (hd.congr_of_eventuallyEq heq).deriv
  rw [hres]
  unfold mellin
  apply setIntegral_congr_fun measurableSet_Ioi
  intro t ht
  simp only [f, smul_eq_mul, RCLike.real_smul_eq_coe_mul, Complex.ofReal_mul, Complex.ofReal_pow]
  rw [show (5 / 2 : ℂ) - 1 = (((5 / 2 : ℝ) - 1) : ℂ) by norm_num]
  change (t : ℂ) ^ (((5 / 2 : ℝ) - 1) : ℂ) *
      ((Real.log t : ℂ) ^ 2 * (Real.exp (-t) : ℂ)) =
    (t : ℂ) ^ (((5 / 2 : ℝ) - 1) : ℂ) *
      ((Real.log t : ℂ) * ((Real.log t : ℂ) * (Real.exp (-t) : ℂ)))
  ring

private lemma gamma_log_square_five_halves_x7m4q :
    (∫ t in Ioi (0 : ℝ),
      t ^ (((5 / 2 : ℝ) - 1)) * Real.exp (-t) * Real.log t ^ 2) =
      8 * Sec48.mLog := by
  apply Complex.ofRealLI.injective
  have hh := gamma_second_log_integral_five_halves_x7m4q
  calc
    _ = ∫ t in Ioi (0 : ℝ), (t : ℂ) ^ (((5 / 2 : ℝ) - 1) : ℂ) *
        ((Real.log t ^ 2 * Real.exp (-t) : ℝ) : ℂ) := by
      rw [← LinearIsometry.integral_comp_comm]
      apply setIntegral_congr_fun measurableSet_Ioi
      intro t ht
      dsimp only
      simp only [Complex.ofRealLI_apply, Complex.ofReal_mul, Complex.ofReal_pow]
      have e1 : ((5 / 2 : ℝ) - 1) = (3 / 2 : ℝ) := by norm_num
      have e2 : (((5 / 2 : ℝ) : ℂ) - 1) = ((3 / 2 : ℝ) : ℂ) := by
        push_cast; ring
      have e3 : (((5 / 2 : ℝ) - 1) : ℂ) = ((3 / 2 : ℝ) : ℂ) := by
        push_cast; ring
      try rw [e2]
      try rw [e3]
      rw [e1]
      have hpow := Complex.ofReal_cpow ht.le (3 / 2 : ℝ)
      rw [← hpow]
      ring
    _ = deriv (deriv Complex.Gamma) (5 / 2 : ℂ) := hh
    _ = _ := by
      rw [gamma_deriv2_five_halves_x7m4q]
      simp only [Complex.ofRealLI_apply]
      push_cast
      ring

private lemma quartic_gaussian_moment_x7m4q :
    (∫ x in Ioi (0 : ℝ), x ^ 4 * Real.exp (-x ^ 2)) = Sec48.mTwo := by
  have hg := Gaussian269.gaussian_moment 5 1 (by norm_num) (by norm_num)
  have hrew : (∫ x in Ioi (0 : ℝ), x ^ 4 * Real.exp (-x ^ 2)) =
      ∫ t in Ioi (0 : ℝ), t ^ ((5 : ℝ) - 1) * Real.exp (-(1 * t ^ 2)) := by
    apply setIntegral_congr_fun measurableSet_Ioi
    intro x hx
    dsimp only
    rw [show (5 : ℝ) - 1 = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    ring_nf
  rw [hrew, hg, gamma_five_halves_x7m4q]
  unfold Sec48.mTwo
  norm_num
  ring

private lemma quartic_log_sq_moment_x7m4q :
    (∫ x in Ioi (0 : ℝ), x ^ 4 * Real.exp (-x ^ 2) * Real.log x ^ 2) =
      Sec48.mLog := by
  have hg := gamma_log_square_five_halves_x7m4q
  have hsub := integral_comp_rpow_Ioi_of_pos
    (g := fun t : ℝ => t ^ (((5 / 2 : ℝ) - 1)) * Real.exp (-t) * Real.log t ^ 2)
    (p := (2 : ℝ)) (by norm_num)
  have hleft : (∫ x in Ioi (0 : ℝ), (2 * x ^ ((2 : ℝ) - 1)) •
      (((x ^ (2 : ℝ)) ^ (((5 / 2 : ℝ) - 1))) * Real.exp (-(x ^ (2 : ℝ))) *
        Real.log (x ^ (2 : ℝ)) ^ 2))
      = 8 * ∫ x in Ioi (0 : ℝ), x ^ 4 * Real.exp (-x ^ 2) * Real.log x ^ 2 := by
    rw [← integral_const_mul]
    apply setIntegral_congr_fun measurableSet_Ioi
    intro x hx
    dsimp only
    have hx0 : 0 < x := hx
    have hx2 : x ^ (2 : ℝ) = x ^ 2 := Real.rpow_two x
    have hpow : (x ^ 2 : ℝ) ^ (((5 / 2 : ℝ) - 1)) = x ^ 3 := by
      rw [show ((5 / 2 : ℝ) - 1) = (3 / 2 : ℝ) by norm_num,
        ← Real.rpow_natCast (x := x) (n := 2), ← Real.rpow_mul hx0.le]
      norm_num
    simp only [smul_eq_mul]
    rw [show (2 : ℝ) - 1 = ((1 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, pow_one,
      hx2, hpow]
    rw [Real.log_pow]
    norm_num
    ring
  have heq : 8 * ∫ x in Ioi (0 : ℝ), x ^ 4 * Real.exp (-x ^ 2) * Real.log x ^ 2
      = 8 * Sec48.mLog := by
    rw [← hleft, hsub, hg]
  exact mul_left_cancel₀ (by norm_num : (8 : ℝ) ≠ 0) heq

private lemma exp_five_mul_x7m4q (u : ℝ) :
    Real.exp (5 * u) = Real.exp u * (Real.exp u) ^ 4 := by
  rw [show 5 * u = u + 4 * u by ring, Real.exp_add]
  congr 1
  have h4 : Real.exp (4 * u) = (Real.exp u) ^ 4 := by
    simpa only [Nat.cast_ofNat] using Real.exp_nat_mul u 4
  exact h4

private lemma t2_profile_norm_sq_formula_x7m4q (δ u : ℝ) :
    ‖(Real.exp ((5 / 2 : ℝ) * u) : ℂ) *
      ((Real.exp (-(Real.exp u) ^ 2 / 2) : ℂ) * e (δ * Real.exp u))‖ ^ 2 =
      Real.exp u * ((Real.exp u) ^ 4 * Real.exp (-(Real.exp u) ^ 2)) := by
  rw [t2_profile_norm_sq_x7m4q, exp_five_mul_x7m4q u]
  ring

private lemma t2_weighted_norm_sq_formula_x7m4q (δ u : ℝ) :
    ‖(u : ℂ) * ((Real.exp ((5 / 2 : ℝ) * u) : ℂ) *
      ((Real.exp (-(Real.exp u) ^ 2 / 2) : ℂ) * e (δ * Real.exp u)))‖ ^ 2 =
      Real.exp u * ((Real.exp u) ^ 4 * Real.exp (-(Real.exp u) ^ 2) *
        u ^ 2) := by
  rw [norm_mul, mul_pow, t2_profile_norm_sq_x7m4q, Complex.norm_real, Real.norm_eq_abs,
    sq_abs, exp_five_mul_x7m4q u]
  ring

private lemma t2_profile_sq_integral_x7m4q (δ : ℝ) :
    ∫ u : ℝ, ‖(Real.exp ((5 / 2 : ℝ) * u) : ℂ) *
      ((Real.exp (-(Real.exp u) ^ 2 / 2) : ℂ) * e (δ * Real.exp u))‖ ^ 2 =
      Sec48.mTwo := by
  have himg : (∫ x in Ioi (0 : ℝ), x ^ 4 * Real.exp (-x ^ 2)) =
      ∫ u : ℝ, Real.exp u • ((Real.exp u) ^ 4 * Real.exp (-(Real.exp u) ^ 2)) := by
    rw [← Real.range_exp, ← Set.image_univ]
    rw [integral_image_eq_integral_abs_deriv_smul MeasurableSet.univ
      (fun x _ => (hasDerivAt_exp x).hasDerivWithinAt)
      (fun x _ y _ hxy => Real.exp_injective hxy)]
    simp only [abs_of_pos (exp_pos _), setIntegral_univ]
  have hkey : (∫ u : ℝ, ‖(Real.exp ((5 / 2 : ℝ) * u) : ℂ) *
      ((Real.exp (-(Real.exp u) ^ 2 / 2) : ℂ) * e (δ * Real.exp u))‖ ^ 2) =
      ∫ u : ℝ, Real.exp u • ((Real.exp u) ^ 4 * Real.exp (-(Real.exp u) ^ 2)) := by
    apply integral_congr_ae
    filter_upwards with u
    rw [t2_profile_norm_sq_formula_x7m4q, smul_eq_mul]
  rw [hkey, ← himg]
  exact quartic_gaussian_moment_x7m4q

private lemma t2_weighted_sq_integral_x7m4q (δ : ℝ) :
    ∫ u : ℝ, ‖(u : ℂ) * ((Real.exp ((5 / 2 : ℝ) * u) : ℂ) *
      ((Real.exp (-(Real.exp u) ^ 2 / 2) : ℂ) * e (δ * Real.exp u)))‖ ^ 2 =
      Sec48.mLog := by
  have himg : (∫ x in Ioi (0 : ℝ), x ^ 4 * Real.exp (-x ^ 2) * Real.log x ^ 2) =
      ∫ u : ℝ, Real.exp u • ((Real.exp u) ^ 4 * Real.exp (-(Real.exp u) ^ 2) *
        (Real.log (Real.exp u)) ^ 2) := by
    rw [← Real.range_exp, ← Set.image_univ]
    rw [integral_image_eq_integral_abs_deriv_smul MeasurableSet.univ
      (fun x _ => (hasDerivAt_exp x).hasDerivWithinAt)
      (fun x _ y _ hxy => Real.exp_injective hxy)]
    simp only [abs_of_pos (exp_pos _), setIntegral_univ]
  have hkey : (∫ u : ℝ, ‖(u : ℂ) * ((Real.exp ((5 / 2 : ℝ) * u) : ℂ) *
      ((Real.exp (-(Real.exp u) ^ 2 / 2) : ℂ) * e (δ * Real.exp u)))‖ ^ 2) =
      ∫ u : ℝ, Real.exp u • ((Real.exp u) ^ 4 * Real.exp (-(Real.exp u) ^ 2) *
        (Real.log (Real.exp u)) ^ 2) := by
    apply integral_congr_ae
    filter_upwards with u
    rw [t2_weighted_norm_sq_formula_x7m4q, Real.log_exp, smul_eq_mul]
  rw [hkey, ← himg]
  exact quartic_log_sq_moment_x7m4q

/-! ### Plancherel energies for the shifted transform -/

private lemma t2_fourier_sq_integral_x7m4q (δ : ℝ) :
    ∫ y : ℝ, ‖𝓕 (fun u : ℝ => (Real.exp ((5 / 2 : ℝ) * u) : ℂ) *
      ((Real.exp (-(Real.exp u) ^ 2 / 2) : ℂ) * e (δ * Real.exp u))) y‖ ^ 2 =
      Sec48.mTwo := by
  rw [Decomp389b.wip_integral_norm_sq_fourier _
    (t2_profile_integrable_x7m4q δ) (t2_profile_memLp_x7m4q δ)]
  exact t2_profile_sq_integral_x7m4q δ

private lemma t2_weighted_fourier_sq_integral_x7m4q (δ : ℝ) :
    ∫ y : ℝ, ‖𝓕 (fun u : ℝ => (u : ℂ) * ((Real.exp ((5 / 2 : ℝ) * u) : ℂ) *
      ((Real.exp (-(Real.exp u) ^ 2 / 2) : ℂ) * e (δ * Real.exp u)))) y‖ ^ 2 =
      Sec48.mLog := by
  rw [Decomp389b.wip_integral_norm_sq_fourier _
    (t2_weighted_integrable_x7m4q δ) (t2_weighted_memLp_x7m4q δ)]
  exact t2_weighted_sq_integral_x7m4q δ

private lemma t2_profile_fourier_sq_integrable_x7m4q (δ : ℝ) :
    Integrable (fun y : ℝ => ‖𝓕 (fun u : ℝ => (Real.exp ((5 / 2 : ℝ) * u) : ℂ) *
      ((Real.exp (-(Real.exp u) ^ 2 / 2) : ℂ) * e (δ * Real.exp u))) y‖ ^ 2) := by
  have h2 := t2_profile_memLp_x7m4q δ
  have hmem : MemLp ((𝓕 (h2.toLp (fun u : ℝ => (Real.exp ((5 / 2 : ℝ) * u) : ℂ) *
      ((Real.exp (-(Real.exp u) ^ 2 / 2) : ℂ) * e (δ * Real.exp u)))) : Lp ℂ 2 volume) :
        ℝ → ℂ) 2 := Lp.memLp _
  have hint : Integrable (fun y : ℝ => ‖(𝓕 (h2.toLp (fun u : ℝ =>
      (Real.exp ((5 / 2 : ℝ) * u) : ℂ) *
        ((Real.exp (-(Real.exp u) ^ 2 / 2) : ℂ) * e (δ * Real.exp u)))) : Lp ℂ 2 volume) y‖ ^ 2) :=
    (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable _)).mp hmem
  refine hint.congr ?_
  filter_upwards [Decomp389b.wip_fourierIntegral_ae_eq (fun u : ℝ =>
      (Real.exp ((5 / 2 : ℝ) * u) : ℂ) *
        ((Real.exp (-(Real.exp u) ^ 2 / 2) : ℂ) * e (δ * Real.exp u)))
      (t2_profile_integrable_x7m4q δ) (t2_profile_memLp_x7m4q δ)] with y hy
  rw [hy]

private lemma t2_weighted_fourier_sq_integrable_x7m4q (δ : ℝ) :
    Integrable (fun y : ℝ => ‖𝓕 (fun u : ℝ => (u : ℂ) *
      ((Real.exp ((5 / 2 : ℝ) * u) : ℂ) *
        ((Real.exp (-(Real.exp u) ^ 2 / 2) : ℂ) * e (δ * Real.exp u)))) y‖ ^ 2) := by
  have h2 := t2_weighted_memLp_x7m4q δ
  have hmem : MemLp ((𝓕 (h2.toLp (fun u : ℝ => (u : ℂ) *
      ((Real.exp ((5 / 2 : ℝ) * u) : ℂ) *
        ((Real.exp (-(Real.exp u) ^ 2 / 2) : ℂ) * e (δ * Real.exp u))))) : Lp ℂ 2 volume) :
        ℝ → ℂ) 2 := Lp.memLp _
  have hint : Integrable (fun y : ℝ => ‖(𝓕 (h2.toLp (fun u : ℝ => (u : ℂ) *
      ((Real.exp ((5 / 2 : ℝ) * u) : ℂ) *
        ((Real.exp (-(Real.exp u) ^ 2 / 2) : ℂ) * e (δ * Real.exp u))))) : Lp ℂ 2 volume) y‖ ^ 2) :=
    (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable _)).mp hmem
  refine hint.congr ?_
  filter_upwards [Decomp389b.wip_fourierIntegral_ae_eq (fun u : ℝ => (u : ℂ) *
      ((Real.exp ((5 / 2 : ℝ) * u) : ℂ) *
        ((Real.exp (-(Real.exp u) ^ 2 / 2) : ℂ) * e (δ * Real.exp u))))
      (t2_weighted_integrable_x7m4q δ) (t2_weighted_memLp_x7m4q δ)] with y hy
  rw [hy]

private lemma t2_line_sq_integrable_x7m4q (δ : ℝ) :
    Integrable (fun t : ℝ =>
      ‖SplitGaussian123.gaussianMellin δ ((5 / 2 : ℂ) + (t : ℝ) * Complex.I)‖ ^ 2) := by
  have hR : (-(1 / (2 * π)) : ℝ) ≠ 0 := by
    have : (0 : ℝ) < 1 / (2 * π) := by positivity
    intro h
    linarith [neg_eq_zero.mp h]
  have hF := t2_profile_fourier_sq_integrable_x7m4q δ
  have h : Integrable (fun t : ℝ => ‖𝓕 (fun u : ℝ => (Real.exp ((5 / 2 : ℝ) * u) : ℂ) *
      ((Real.exp (-(Real.exp u) ^ 2 / 2) : ℂ) * e (δ * Real.exp u)))
      (-(1 / (2 * π)) * t)‖ ^ 2) :=
    (integrable_comp_mul_left_iff (fun y : ℝ => ‖𝓕 (fun u : ℝ =>
      (Real.exp ((5 / 2 : ℝ) * u) : ℂ) *
        ((Real.exp (-(Real.exp u) ^ 2 / 2) : ℂ) * e (δ * Real.exp u))) y‖ ^ 2) hR).mpr hF
  refine h.congr ?_
  filter_upwards with t
  rw [t2_mellin_eq_fourier_x7m4q δ t]
  have harg : -(t / (2 * π)) = -(1 / (2 * π)) * t := by field_simp
  rw [harg]

private lemma t2_deriv_sq_integrable_x7m4q (δ : ℝ) :
    Integrable (fun t : ℝ =>
      ‖deriv (SplitGaussian123.gaussianMellin δ) ((5 / 2 : ℂ) + (t : ℝ) * Complex.I)‖ ^ 2) := by
  have hR : (-(1 / (2 * π)) : ℝ) ≠ 0 := by
    have : (0 : ℝ) < 1 / (2 * π) := by positivity
    intro h
    linarith [neg_eq_zero.mp h]
  have hF := t2_weighted_fourier_sq_integrable_x7m4q δ
  have h : Integrable (fun t : ℝ => ‖𝓕 (fun u : ℝ => (u : ℂ) *
      ((Real.exp ((5 / 2 : ℝ) * u) : ℂ) *
        ((Real.exp (-(Real.exp u) ^ 2 / 2) : ℂ) * e (δ * Real.exp u))))
      (-(1 / (2 * π)) * t)‖ ^ 2) :=
    (integrable_comp_mul_left_iff (fun y : ℝ => ‖𝓕 (fun u : ℝ => (u : ℂ) *
      ((Real.exp ((5 / 2 : ℝ) * u) : ℂ) *
        ((Real.exp (-(Real.exp u) ^ 2 / 2) : ℂ) * e (δ * Real.exp u)))) y‖ ^ 2) hR).mpr hF
  refine h.congr ?_
  filter_upwards with t
  rw [t2_gauss_deriv_eq_fourier_x7m4q δ t]
  have harg : -(t / (2 * π)) = -(1 / (2 * π)) * t := by field_simp
  rw [harg]

private lemma t2_integral_line_sq_x7m4q (δ : ℝ) :
    ∫ t : ℝ, ‖SplitGaussian123.gaussianMellin δ ((5 / 2 : ℂ) + (t : ℝ) * Complex.I)‖ ^ 2 =
      2 * π * Sec48.mTwo := by
  have hpt : ∀ t : ℝ, ‖SplitGaussian123.gaussianMellin δ ((5 / 2 : ℂ) + (t : ℝ) * Complex.I)‖ ^ 2
      = ‖𝓕 (fun u : ℝ => (Real.exp ((5 / 2 : ℝ) * u) : ℂ) *
          ((Real.exp (-(Real.exp u) ^ 2 / 2) : ℂ) * e (δ * Real.exp u)))
          (-(1 / (2 * π)) * t)‖ ^ 2 := by
    intro t
    rw [t2_mellin_eq_fourier_x7m4q δ t]
    have harg : -(t / (2 * π)) = -(1 / (2 * π)) * t := by field_simp
    rw [harg]
  rw [show (∫ t : ℝ, ‖SplitGaussian123.gaussianMellin δ ((5 / 2 : ℂ) + (t : ℝ) * Complex.I)‖ ^ 2)
      = ∫ t : ℝ, ‖𝓕 (fun u : ℝ => (Real.exp ((5 / 2 : ℝ) * u) : ℂ) *
          ((Real.exp (-(Real.exp u) ^ 2 / 2) : ℂ) * e (δ * Real.exp u)))
          (-(1 / (2 * π)) * t)‖ ^ 2 from by
    apply integral_congr_ae
    filter_upwards with t
    exact hpt t]
  rw [Measure.integral_comp_mul_left (fun y : ℝ => ‖𝓕 (fun u : ℝ =>
    (Real.exp ((5 / 2 : ℝ) * u) : ℂ) *
      ((Real.exp (-(Real.exp u) ^ 2 / 2) : ℂ) * e (δ * Real.exp u))) y‖ ^ 2)]
  rw [t2_fourier_sq_integral_x7m4q δ]
  have hcoef : |(-(1 / (2 * π)) : ℝ)⁻¹| = 2 * π := by
    rw [inv_neg, inv_div, div_one, abs_neg, abs_of_pos (by positivity : (0 : ℝ) < 2 * π)]
  rw [hcoef, smul_eq_mul]

private lemma t2_integral_deriv_sq_x7m4q (δ : ℝ) :
    ∫ t : ℝ, ‖deriv (SplitGaussian123.gaussianMellin δ)
        ((5 / 2 : ℂ) + (t : ℝ) * Complex.I)‖ ^ 2 =
      2 * π * Sec48.mLog := by
  have hpt : ∀ t : ℝ, ‖deriv (SplitGaussian123.gaussianMellin δ)
        ((5 / 2 : ℂ) + (t : ℝ) * Complex.I)‖ ^ 2
      = ‖𝓕 (fun u : ℝ => (u : ℂ) * ((Real.exp ((5 / 2 : ℝ) * u) : ℂ) *
          ((Real.exp (-(Real.exp u) ^ 2 / 2) : ℂ) * e (δ * Real.exp u))))
          (-(1 / (2 * π)) * t)‖ ^ 2 := by
    intro t
    rw [t2_gauss_deriv_eq_fourier_x7m4q δ t]
    have harg : -(t / (2 * π)) = -(1 / (2 * π)) * t := by field_simp
    rw [harg]
  rw [show (∫ t : ℝ, ‖deriv (SplitGaussian123.gaussianMellin δ)
        ((5 / 2 : ℂ) + (t : ℝ) * Complex.I)‖ ^ 2)
      = ∫ t : ℝ, ‖𝓕 (fun u : ℝ => (u : ℂ) * ((Real.exp ((5 / 2 : ℝ) * u) : ℂ) *
          ((Real.exp (-(Real.exp u) ^ 2 / 2) : ℂ) * e (δ * Real.exp u))))
          (-(1 / (2 * π)) * t)‖ ^ 2 from by
    apply integral_congr_ae
    filter_upwards with t
    exact hpt t]
  rw [Measure.integral_comp_mul_left (fun y : ℝ => ‖𝓕 (fun u : ℝ => (u : ℂ) *
    ((Real.exp ((5 / 2 : ℝ) * u) : ℂ) *
      ((Real.exp (-(Real.exp u) ^ 2 / 2) : ℂ) * e (δ * Real.exp u)))) y‖ ^ 2)]
  rw [t2_weighted_fourier_sq_integral_x7m4q δ]
  have hcoef : |(-(1 / (2 * π)) : ℝ)⁻¹| = 2 * π := by
    rw [inv_neg, inv_div, div_one, abs_neg, abs_of_pos (by positivity : (0 : ℝ) < 2 * π)]
  rw [hcoef, smul_eq_mul]

private lemma sqrt_add_sqrt_le_of_sum_le_x7m4q {A B C : ℝ}
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hC : 0 ≤ C) (h : A + B ≤ 2 * π * C) :
    sqrt A + sqrt B ≤ 2 * sqrt π * sqrt C := by
  have hsA : sqrt A ^ 2 = A := sq_sqrt hA
  have hsB : sqrt B ^ 2 = B := sq_sqrt hB
  have hsC : sqrt C ^ 2 = C := sq_sqrt hC
  have hsπ : sqrt π ^ 2 = π := sq_sqrt pi_pos.le
  have hsq : (sqrt A + sqrt B) ^ 2 = A + B + 2 * (sqrt A * sqrt B) := by
    rw [sq]; linarith
  have hprod : 2 * (sqrt A * sqrt B) ≤ A + B := by
    nlinarith [sq_nonneg (sqrt A - sqrt B)]
  have hR : (2 * sqrt π * sqrt C) ^ 2 = 4 * π * C := by
    nlinarith [hsπ, hsC]
  have hkey : (sqrt A + sqrt B) ^ 2 ≤ (2 * sqrt π * sqrt C) ^ 2 := by
    rw [hsq, hR]; linarith
  have h0 : 0 ≤ sqrt A + sqrt B := by positivity
  have h2 : 0 ≤ 2 * sqrt π * sqrt C := by positivity
  nlinarith [hkey, h0, h2, sq_nonneg (sqrt A + sqrt B - 2 * sqrt π * sqrt C),
    mul_nonneg h0 h2]

private lemma t2_line_energy_bound_x7m4q (δ : ℝ) :
    sqrt (∫ t in Ioi (0 : ℝ),
        ‖SplitGaussian123.gaussianMellin δ ((5 / 2 : ℂ) + ((1 * t : ℝ)) * Complex.I)‖ ^ 2) +
      sqrt (∫ t in Ioi (0 : ℝ),
        ‖SplitGaussian123.gaussianMellin δ ((5 / 2 : ℂ) + (((-1) * t : ℝ)) * Complex.I)‖ ^ 2) ≤
      2 * sqrt π * sqrt Sec48.mTwo := by
  set F : ℝ → ℝ := fun t =>
    ‖SplitGaussian123.gaussianMellin δ ((5 / 2 : ℂ) + (t : ℝ) * Complex.I)‖ ^ 2 with hF
  have h1 : (∫ t in Ioi (0 : ℝ),
        ‖SplitGaussian123.gaussianMellin δ ((5 / 2 : ℂ) + ((1 * t : ℝ)) * Complex.I)‖ ^ 2)
      = ∫ t in Ioi (0 : ℝ), F t := by
    apply setIntegral_congr_fun measurableSet_Ioi
    intro t _
    simp only [one_mul]
    rw [hF]
  have himg : Neg.neg '' (Ioi (0 : ℝ)) = Iio (0 : ℝ) := by
    ext x
    simp only [Set.mem_image, Set.mem_Ioi, Set.mem_Iio]
    constructor
    · rintro ⟨y, hy, rfl⟩; linarith
    · intro hx; exact ⟨-x, by linarith, by ring⟩
  have hsub : ∫ t in Ioi (0 : ℝ), F (-t) = ∫ t in Iio (0 : ℝ), F t := by
    rw [← himg]
    rw [integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi
      (fun x _ => (hasDerivAt_neg x).hasDerivWithinAt)
      (fun x _ y _ hxy => neg_injective hxy)]
    simp
  have h2 : (∫ t in Ioi (0 : ℝ),
        ‖SplitGaussian123.gaussianMellin δ ((5 / 2 : ℂ) + (((-1) * t : ℝ)) * Complex.I)‖ ^ 2)
      = ∫ t in Iic (0 : ℝ), F t := by
    have h2' : (∫ t in Ioi (0 : ℝ),
        ‖SplitGaussian123.gaussianMellin δ ((5 / 2 : ℂ) + (((-1) * t : ℝ)) * Complex.I)‖ ^ 2)
        = ∫ t in Ioi (0 : ℝ), F (-t) := by
      apply setIntegral_congr_fun measurableSet_Ioi
      intro t _
      simp only [neg_one_mul]
      rw [hF]
    rw [h2', hsub, integral_Iic_eq_integral_Iio]
  have hInt : Integrable F := t2_line_sq_integrable_x7m4q δ
  have hsum : (∫ t in Ioi (0 : ℝ), F t) + (∫ t in Iic (0 : ℝ), F t) =
      2 * π * Sec48.mTwo := by
    rw [← Set.compl_Ioi (a := (0 : ℝ)), integral_add_compl measurableSet_Ioi hInt]
    exact t2_integral_line_sq_x7m4q δ
  have hA0 : 0 ≤ ∫ t in Ioi (0 : ℝ), F t :=
    setIntegral_nonneg measurableSet_Ioi (fun _ _ => sq_nonneg _)
  have hB0 : 0 ≤ ∫ t in Iic (0 : ℝ), F t :=
    setIntegral_nonneg measurableSet_Iic (fun _ _ => sq_nonneg _)
  have hTwo_nonneg : 0 ≤ Sec48.mTwo := by
    unfold Sec48.mTwo
    positivity
  rw [h1, h2]
  exact sqrt_add_sqrt_le_of_sum_le_x7m4q hA0 hB0 hTwo_nonneg (le_of_eq hsum)

private lemma t2_deriv_energy_bound_x7m4q (δ : ℝ) :
    sqrt (∫ t in Ioi (1 : ℝ),
        ‖deriv (SplitGaussian123.gaussianMellin δ) ((5 / 2 : ℂ) + ((1 * t : ℝ)) * Complex.I)‖ ^ 2) +
      sqrt (∫ t in Ioi (1 : ℝ),
        ‖deriv (SplitGaussian123.gaussianMellin δ) ((5 / 2 : ℂ) + (((-1) * t : ℝ)) * Complex.I)‖ ^ 2) ≤
      2 * sqrt π * sqrt Sec48.mLog := by
  set F : ℝ → ℝ := fun t =>
    ‖deriv (SplitGaussian123.gaussianMellin δ) ((5 / 2 : ℂ) + (t : ℝ) * Complex.I)‖ ^ 2 with hF
  have h1 : (∫ t in Ioi (1 : ℝ),
        ‖deriv (SplitGaussian123.gaussianMellin δ) ((5 / 2 : ℂ) + ((1 * t : ℝ)) * Complex.I)‖ ^ 2)
      = ∫ t in Ioi (1 : ℝ), F t := by
    apply setIntegral_congr_fun measurableSet_Ioi
    intro t _
    simp only [one_mul]
    rw [hF]
  have himg : Neg.neg '' (Ioi (1 : ℝ)) = Iio (-1 : ℝ) := by
    ext x
    simp only [Set.mem_image, Set.mem_Ioi, Set.mem_Iio]
    constructor
    · rintro ⟨y, hy, rfl⟩; linarith
    · intro hx; exact ⟨-x, by linarith, by ring⟩
  have hsub : ∫ t in Ioi (1 : ℝ), F (-t) = ∫ t in Iio (-1 : ℝ), F t := by
    rw [← himg]
    rw [integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi
      (fun x _ => (hasDerivAt_neg x).hasDerivWithinAt)
      (fun x _ y _ hxy => neg_injective hxy)]
    simp
  have h2 : (∫ t in Ioi (1 : ℝ),
        ‖deriv (SplitGaussian123.gaussianMellin δ) ((5 / 2 : ℂ) + (((-1) * t : ℝ)) * Complex.I)‖ ^ 2)
      = ∫ t in Iio (-1 : ℝ), F t := by
    have h2' : (∫ t in Ioi (1 : ℝ),
        ‖deriv (SplitGaussian123.gaussianMellin δ) ((5 / 2 : ℂ) + (((-1) * t : ℝ)) * Complex.I)‖ ^ 2)
        = ∫ t in Ioi (1 : ℝ), F (-t) := by
      apply setIntegral_congr_fun measurableSet_Ioi
      intro t _
      simp only [neg_one_mul]
      rw [hF]
    rw [h2', hsub]
  have hInt : Integrable F := t2_deriv_sq_integrable_x7m4q δ
  have hsplit : (∫ t in Ioi (1 : ℝ), F t) + (∫ t in (Ioi (1 : ℝ))ᶜ, F t) =
      ∫ t : ℝ, F t := integral_add_compl measurableSet_Ioi hInt
  rw [Set.compl_Ioi] at hsplit
  have hmono : ∫ t in Iio (-1 : ℝ), F t ≤ ∫ t in Iic (1 : ℝ), F t := by
    refine setIntegral_mono_set hInt.integrableOn
      (Filter.Eventually.of_forall (fun _ => sq_nonneg _)) ?_
    filter_upwards with t ht
    simp only [Set.mem_Iio, Set.mem_Iic] at ht ⊢
    linarith
  have htot : ∫ t : ℝ, F t = 2 * π * Sec48.mLog := t2_integral_deriv_sq_x7m4q δ
  have hsum : (∫ t in Ioi (1 : ℝ), F t) + (∫ t in Iio (-1 : ℝ), F t) ≤
      2 * π * Sec48.mLog := by
    have hstep := add_le_add_left hmono (∫ t in Ioi (1 : ℝ), F t)
    linarith [hsplit, htot, hstep]
  have hA0 : 0 ≤ ∫ t in Ioi (1 : ℝ), F t :=
    setIntegral_nonneg measurableSet_Ioi (fun _ _ => sq_nonneg _)
  have hD0 : 0 ≤ ∫ t in Iio (-1 : ℝ), F t :=
    setIntegral_nonneg measurableSet_Iio (fun _ _ => sq_nonneg _)
  have hmlog_nonneg : 0 ≤ Sec48.mLog := by
    have := (Sec48.mLog_bounds).1
    linarith
  rw [h1, h2]
  exact sqrt_add_sqrt_le_of_sum_le_x7m4q hA0 hD0 hmlog_nonneg hsum

/-! ### Analyticity and norm regularity on the shifted critical line -/

private lemma gaussianMellin_analyticAt_re_pos_x7m4q (δ : ℝ) {s : ℂ} (hs : 0 < s.re) :
    AnalyticAt ℂ (SplitGaussian123.gaussianMellin δ) s := by
  have hd : DifferentiableOn ℂ (SplitGaussian123.gaussianMellin δ) {z : ℂ | 0 < z.re} := by
    intro z hz
    have h := Continuation457.gaussian_mellin_differentiable δ z hz
    have hfun : SplitGaussian123.gaussianMellin δ = Decomp269a.gaussianMellin δ := by
      funext s
      simp only [SplitGaussian123.gaussianMellin, Decomp269a.gaussianMellin]
    have h2 : DifferentiableAt ℂ (SplitGaussian123.gaussianMellin δ) z := by
      rw [hfun]
      exact h
    exact h2.differentiableWithinAt
  exact (hd.analyticOnNhd (isOpen_lt continuous_const Complex.continuous_re)) s hs

private lemma t2_mellin_analyticAt_five_x7m4q (δ : ℝ) (ε t : ℝ) :
    AnalyticAt ℂ (SplitGaussian123.gaussianMellin δ)
      ((5 / 2 : ℂ) + (ε * t : ℝ) * Complex.I) := by
  apply gaussianMellin_analyticAt_re_pos_x7m4q
  simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im,
    Complex.I_re, Complex.I_im, Complex.ofReal_mul]
  norm_num

private lemma t2_profile_continuous_x7m4q (δ ε : ℝ) :
    Continuous (fun t : ℝ =>
      SplitGaussian123.gaussianMellin δ ((5 / 2 : ℂ) + (ε * t : ℝ) * Complex.I)) := by
  apply continuous_iff_continuousAt.mpr
  intro t
  exact ContinuousAt.comp (f := fun u : ℝ => (5 / 2 : ℂ) + (ε * u : ℝ) * Complex.I)
    (g := SplitGaussian123.gaussianMellin δ) (t2_mellin_analyticAt_five_x7m4q δ ε t).continuousAt
    (by fun_prop)

private lemma t2_derivative_profile_continuous_x7m4q (δ ε : ℝ) :
    Continuous (fun t : ℝ =>
      deriv (SplitGaussian123.gaussianMellin δ)
        ((5 / 2 : ℂ) + (ε * t : ℝ) * Complex.I)) := by
  apply continuous_iff_continuousAt.mpr
  intro t
  exact ContinuousAt.comp (f := fun u : ℝ => (5 / 2 : ℂ) + (ε * u : ℝ) * Complex.I)
    (g := deriv (SplitGaussian123.gaussianMellin δ))
    (t2_mellin_analyticAt_five_x7m4q δ ε t).deriv.continuousAt (by fun_prop)

private lemma t2_profile_hasDerivAt_x7m4q (δ ε t : ℝ) :
    HasDerivAt (fun u : ℝ =>
      SplitGaussian123.gaussianMellin δ ((5 / 2 : ℂ) + (ε * u : ℝ) * Complex.I))
      (deriv (SplitGaussian123.gaussianMellin δ)
        ((5 / 2 : ℂ) + (ε * t : ℝ) * Complex.I) * ((ε : ℂ) * Complex.I)) t := by
  have hg : HasDerivAt (fun z : ℂ => (5 / 2 : ℂ) + (ε : ℂ) * z * Complex.I)
      ((ε : ℂ) * Complex.I) (t : ℂ) := by
    convert (((hasDerivAt_id (t : ℂ)).const_mul (ε : ℂ)).mul_const Complex.I).const_add
      (5 / 2 : ℂ) using 1 <;> simp
  have ha : AnalyticAt ℂ (SplitGaussian123.gaussianMellin δ)
      ((5 / 2 : ℂ) + (ε * t : ℝ) * Complex.I) := t2_mellin_analyticAt_five_x7m4q δ ε t
  have hh' : HasDerivAt (SplitGaussian123.gaussianMellin δ)
      (deriv (SplitGaussian123.gaussianMellin δ) ((5 / 2 : ℂ) + (ε : ℂ) * (t : ℂ) * Complex.I))
      ((5 / 2 : ℂ) + (ε : ℂ) * (t : ℂ) * Complex.I) := by
    simpa only [Complex.ofReal_mul] using ha.differentiableAt.hasDerivAt
  simpa only [Function.comp_apply, Complex.ofReal_mul] using (hh'.comp (t : ℂ) hg).comp_ofReal

private lemma t2_norm_absolutelyContinuous_x7m4q (δ ε a b : ℝ) :
    AbsolutelyContinuousOnInterval
      (fun t : ℝ => ‖SplitGaussian123.gaussianMellin δ
        ((5 / 2 : ℂ) + (ε * t : ℝ) * Complex.I)‖) a b := by
  have hc : ContDiffOn ℝ 1
      (fun t : ℝ => SplitGaussian123.gaussianMellin δ
        ((5 / 2 : ℂ) + (ε * t : ℝ) * Complex.I)) (uIcc a b) := by
    intro t ht
    have ha : AnalyticAt ℂ (SplitGaussian123.gaussianMellin δ)
        ((5 / 2 : ℂ) + (ε * t : ℝ) * Complex.I) := t2_mellin_analyticAt_five_x7m4q δ ε t
    have ho : ContDiffAt ℝ 1 (SplitGaussian123.gaussianMellin δ)
        ((5 / 2 : ℂ) + (ε * t : ℝ) * Complex.I) := ha.contDiffAt.restrict_scalars ℝ
    have hco : ContDiffAt ℝ 1 ((↑) : ℝ → ℂ) (ε * t) :=
      Complex.ofRealCLM.contDiff.contDiffAt
    have hx : ContDiffAt ℝ 1 (fun u : ℝ => ε * u) t := contDiffAt_const.mul contDiffAt_id
    have hi : ContDiffAt ℝ 1 (fun u : ℝ => (ε * u : ℝ) * Complex.I) t :=
      (hco.comp t hx).mul contDiffAt_const
    have hp : ContDiffAt ℝ 1 (fun u : ℝ => (5 / 2 : ℂ) + (ε * u : ℝ) * Complex.I) t :=
      contDiffAt_const.add hi
    exact (ho.comp t hp).contDiffWithinAt
  exact lipschitzWith_one_norm.comp_absolutelyContinuousOnInterval hc.absolutelyContinuousOnInterval

private lemma t2_norm_derivative_bound_x7m4q (δ ε t : ℝ) (hε : ε = 1 ∨ ε = -1) :
    ‖deriv (fun u : ℝ => ‖SplitGaussian123.gaussianMellin δ
        ((5 / 2 : ℂ) + (ε * u : ℝ) * Complex.I)‖) t‖ ≤
      ‖deriv (SplitGaussian123.gaussianMellin δ)
        ((5 / 2 : ℂ) + (ε * t : ℝ) * Complex.I)‖ := by
  have h := Decomp526a.norm_deriv_norm_le (t2_profile_hasDerivAt_x7m4q δ ε t)
  have hc : ‖(ε : ℂ) * Complex.I‖ = 1 := by
    rcases hε with rfl | rfl <;> norm_num
  simpa only [norm_mul, hc, mul_one] using h

private lemma t2_profile_sq_integrable_x7m4q (δ ε : ℝ) (hε : ε = 1 ∨ ε = -1) :
    Integrable (fun t : ℝ =>
      ‖SplitGaussian123.gaussianMellin δ ((5 / 2 : ℂ) + (ε * t : ℝ) * Complex.I)‖ ^ 2) := by
  have h := t2_line_sq_integrable_x7m4q δ
  rcases hε with rfl | rfl
  · simpa only [one_mul] using h
  · simpa only [neg_one_mul] using h.comp_neg

private lemma t2_deriv_sq_integrable_profile_x7m4q (δ ε : ℝ) (hε : ε = 1 ∨ ε = -1) :
    Integrable (fun t : ℝ =>
      ‖deriv (SplitGaussian123.gaussianMellin δ)
        ((5 / 2 : ℂ) + (ε * t : ℝ) * Complex.I)‖ ^ 2) := by
  have h := t2_deriv_sq_integrable_x7m4q δ
  rcases hε with rfl | rfl
  · simpa only [one_mul] using h
  · simpa only [neg_one_mul] using h.comp_neg

private lemma t2_endpoint_trace_x7m4q (δ T ε : ℝ) (hT : 2 ≤ T) (hε : ε = 1 ∨ ε = -1) :
    ‖SplitGaussian123.gaussianMellin δ ((5 / 2 : ℂ) + (ε * T : ℝ) * Complex.I)‖ ≤
      sqrt (∫ t in Set.Ioi (0 : ℝ),
        ‖SplitGaussian123.gaussianMellin δ ((5 / 2 : ℂ) + (ε * t : ℝ) * Complex.I)‖ ^ 2) +
      sqrt (∫ t in Set.Ioi (1 : ℝ),
        ‖deriv (SplitGaussian123.gaussianMellin δ)
          ((5 / 2 : ℂ) + (ε * t : ℝ) * Complex.I)‖ ^ 2) := by
  let F : ℝ → ℂ := fun t =>
    SplitGaussian123.gaussianMellin δ ((5 / 2 : ℂ) + (ε * t : ℝ) * Complex.I)
  let D : ℝ → ℂ := fun t =>
    deriv (SplitGaussian123.gaussianMellin δ)
      ((5 / 2 : ℂ) + (ε * t : ℝ) * Complex.I) * ((ε : ℂ) * Complex.I)
  have hnorm : ‖(ε : ℂ) * Complex.I‖ = 1 := by
    rcases hε with rfl | rfl <;> norm_num
  have hpath : Continuous (fun t : ℝ => (5 / 2 : ℂ) + (ε * t : ℝ) * Complex.I) := by fun_prop
  have han (t : ℝ) : AnalyticAt ℂ (SplitGaussian123.gaussianMellin δ)
      ((5 / 2 : ℂ) + (ε * t : ℝ) * Complex.I) := t2_mellin_analyticAt_five_x7m4q δ ε t
  have hF : Continuous F := by
    apply continuous_iff_continuousAt.mpr
    intro t
    exact ContinuousAt.comp (f := fun u : ℝ => (5 / 2 : ℂ) + (ε * u : ℝ) * Complex.I)
      (g := SplitGaussian123.gaussianMellin δ) (han t).continuousAt hpath.continuousAt
  have hD : Continuous D := by
    apply continuous_iff_continuousAt.mpr
    intro t
    have hc := ContinuousAt.comp (f := fun u : ℝ => (5 / 2 : ℂ) + (ε * u : ℝ) * Complex.I)
      (g := deriv (SplitGaussian123.gaussianMellin δ)) (han t).deriv.continuousAt hpath.continuousAt
    exact hc.mul continuousAt_const
  have hd (t : ℝ) : HasDerivAt F (D t) t := by
    have h := t2_profile_hasDerivAt_x7m4q δ ε t
    simpa only [F, D] using h
  have hFi : Integrable (fun t : ℝ => ‖F t‖ ^ 2) :=
    t2_profile_sq_integrable_x7m4q δ ε hε
  have hDi : Integrable (fun t : ℝ => ‖D t‖ ^ 2) := by
    have he : (fun t : ℝ => ‖D t‖ ^ 2) =
        fun t => ‖deriv (SplitGaussian123.gaussianMellin δ)
          ((5 / 2 : ℂ) + (ε * t : ℝ) * Complex.I)‖ ^ 2 := by
      funext t
      simp only [D, norm_mul, hnorm, mul_one]
    rw [he]
    exact t2_deriv_sq_integrable_profile_x7m4q δ ε hε
  have ha : (∫ t in (T - 1)..T, ‖F t‖ ^ 2) ≤
      ∫ t in Set.Ioi (0 : ℝ),
        ‖SplitGaussian123.gaussianMellin δ ((5 / 2 : ℂ) + (ε * t : ℝ) * Complex.I)‖ ^ 2 := by
    rw [intervalIntegral.integral_of_le (by linarith : T - 1 ≤ T)]
    apply setIntegral_mono_set hFi.integrableOn
      (Filter.Eventually.of_forall (fun _ => sq_nonneg _))
    filter_upwards with t ht
    have htpos : 0 < T - 1 := by linarith
    exact lt_of_lt_of_le htpos ht.1.le
  have hb : (∫ t in (T - 1)..T, ‖D t‖ ^ 2) ≤
      ∫ t in Set.Ioi (1 : ℝ),
        ‖deriv (SplitGaussian123.gaussianMellin δ)
          ((5 / 2 : ℂ) + (ε * t : ℝ) * Complex.I)‖ ^ 2 := by
    rw [intervalIntegral.integral_of_le (by linarith : T - 1 ≤ T)]
    have he : (fun t : ℝ => ‖D t‖ ^ 2) =
        fun t => ‖deriv (SplitGaussian123.gaussianMellin δ)
          ((5 / 2 : ℂ) + (ε * t : ℝ) * Complex.I)‖ ^ 2 := by
      funext t
      simp only [D, norm_mul, hnorm, mul_one]
    rw [he] at hDi ⊢
    apply setIntegral_mono_set hDi.integrableOn
      (Filter.Eventually.of_forall (fun _ => sq_nonneg _))
    filter_upwards with t ht
    exact lt_of_le_of_lt (by linarith : 1 ≤ T - 1) ht.1
  exact (Decomp526a.unit_interval_trace F D T hF.continuousOn hD.continuousOn
      (fun t _ => hd t)).trans (add_le_add (sqrt_le_sqrt ha) (sqrt_le_sqrt hb))

/-! ### The weighted zero sums and their sign splitting -/

private theorem t2_zero_term_norm_x7m4q {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (δ x : ℝ) (hx : 0 < x) (ρ : ℂ) (hρ : ρ.re = 1 / 2) :
    ‖analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ •
        (SplitGaussian123.gaussianMellin δ (ρ + 2) * (x : ℂ) ^ ρ)‖ =
      (analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ : ℝ) *
        ‖SplitGaussian123.gaussianMellin δ (ρ + 2)‖ * sqrt x := by
  rw [RCLike.norm_nsmul (K := ℂ), nsmul_eq_mul, norm_mul,
    Complex.norm_cpow_eq_rpow_re_of_pos hx, hρ, ← sqrt_eq_rpow]
  ring

private theorem t2_low_zero_bound_of_mass_x7m4q {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (δ x T B : ℝ) (hx : 0 < x)
    (hzeros : ∀ s : ℂ, DirichletCharacter.LFunction χ s = 0 → 0 < s.re → s.re < 1 →
      |s.im| ≤ T → s.re = 1 / 2)
    (hbudget : (∑' ρ : ZeroCount1623.ZeroIdx χ T,
      (analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ.val : ℝ) *
        ‖SplitGaussian123.gaussianMellin δ (ρ.val + 2)‖) ≤ B) :
    ‖∑' ρ : {ρ : ℂ // DirichletCharacter.LFunction χ ρ = 0 ∧
        0 < ρ.re ∧ ρ.re < 1 ∧ |ρ.im| ≤ T},
      analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ.val •
        (SplitGaussian123.gaussianMellin δ (ρ.val + 2) * (x : ℂ) ^ ρ.val)‖ ≤
      B * sqrt x := by
  haveI := ZeroCount1623.zeroIdx_finite χ T
  calc
    _ ≤ ∑' ρ : {ρ : ℂ // DirichletCharacter.LFunction χ ρ = 0 ∧
        0 < ρ.re ∧ ρ.re < 1 ∧ |ρ.im| ≤ T},
        ‖analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ.val •
          (SplitGaussian123.gaussianMellin δ (ρ.val + 2) * (x : ℂ) ^ ρ.val)‖ :=
      norm_tsum_le_tsum_norm (Summable.of_finite)
    _ = ∑' ρ : {ρ : ℂ // DirichletCharacter.LFunction χ ρ = 0 ∧
        0 < ρ.re ∧ ρ.re < 1 ∧ |ρ.im| ≤ T},
          (analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ.val : ℝ) *
            ‖SplitGaussian123.gaussianMellin δ (ρ.val + 2)‖ * sqrt x := by
      apply tsum_congr
      intro ρ
      exact t2_zero_term_norm_x7m4q χ δ x hx ρ.val
        (hzeros ρ.val ρ.property.1 ρ.property.2.1 ρ.property.2.2.1 ρ.property.2.2.2)
    _ = (∑' ρ : {ρ : ℂ // DirichletCharacter.LFunction χ ρ = 0 ∧
        0 < ρ.re ∧ ρ.re < 1 ∧ |ρ.im| ≤ T},
          (analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ.val : ℝ) *
            ‖SplitGaussian123.gaussianMellin δ (ρ.val + 2)‖) * sqrt x :=
      tsum_mul_right
    _ ≤ _ := mul_le_mul_of_nonneg_right hbudget (sqrt_nonneg x)

private theorem t2_very_low_mass_bound_x7m4q (q : ℕ) [NeZero q]
    (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive) (δ T : ℝ) (hT : 1 ≤ T)
    (hzeros : ∀ s : ℂ, DirichletCharacter.LFunction χ s = 0 → 0 < s.re → s.re < 1 →
      |s.im| ≤ T → s.re = 1 / 2) :
    (∑' ρ : ZeroCount1623.ZeroIdx χ T,
      Set.indicator {ρ : ZeroCount1623.ZeroIdx χ T | |ρ.val.im| ≤ 1}
        (fun ρ => (ZeroCount1623.mult χ ρ.val : ℝ) *
          ‖SplitGaussian123.gaussianMellin δ (ρ.val + 2)‖) ρ) ≤
      1.07791 * (0.819 * log q + 16.8) := by
  classical
  haveI := ZeroCount1623.zeroIdx_finite χ T
  have hc := ZeroCount1623.very_low_count χ hχ T hT
  calc
    _ ≤ ∑' ρ : ZeroCount1623.ZeroIdx χ T, 1.07791 *
          Set.indicator {ρ : ZeroCount1623.ZeroIdx χ T | |ρ.val.im| ≤ 1}
            (fun ρ => (ZeroCount1623.mult χ ρ.val : ℝ)) ρ := by
      apply Summable.tsum_le_tsum _ Summable.of_finite Summable.of_finite
      intro ρ
      by_cases h : |ρ.val.im| ≤ 1
      · simp only [Set.indicator, Set.mem_setOf_eq, h, if_true]
        have hre := hzeros ρ.val ρ.property.1 ρ.property.2.1 ρ.property.2.2.1
          ρ.property.2.2.2
        have hn := t2_critical_norm_le_x7m4q δ ρ.val hre
        rw [show ρ.val + 2 = ρ.val + 2 from rfl] at hn
        rw [mul_comm (1.07791 : ℝ)]
        exact mul_le_mul_of_nonneg_left hn (Nat.cast_nonneg _)
      · simp [Set.indicator, h]
    _ = 1.07791 * ∑' ρ : ZeroCount1623.ZeroIdx χ T,
          Set.indicator {ρ : ZeroCount1623.ZeroIdx χ T | |ρ.val.im| ≤ 1}
            (fun ρ => (ZeroCount1623.mult χ ρ.val : ℝ)) ρ := tsum_mul_left
    _ ≤ _ := mul_le_mul_of_nonneg_left hc (by norm_num)

private theorem t2_mass_split_x7m4q {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (δ T : ℝ) :
    (∑' ρ : ZeroCount1623.ZeroIdx χ T, (ZeroCount1623.mult χ ρ.val : ℝ) *
      ‖SplitGaussian123.gaussianMellin δ (ρ.val + 2)‖) =
      (∑' ρ : ZeroCount1623.ZeroIdx χ T,
        Set.indicator {ρ : ZeroCount1623.ZeroIdx χ T | |ρ.val.im| ≤ 1}
          (fun ρ => (ZeroCount1623.mult χ ρ.val : ℝ) *
            ‖SplitGaussian123.gaussianMellin δ (ρ.val + 2)‖) ρ) +
      (∑' ρ : ZeroCount1623.ZeroIdx χ T,
        Set.indicator {ρ : ZeroCount1623.ZeroIdx χ T | |ρ.val.im| ≤ 1}ᶜ
          (fun ρ => (ZeroCount1623.mult χ ρ.val : ℝ) *
            ‖SplitGaussian123.gaussianMellin δ (ρ.val + 2)‖) ρ) := by
  classical
  haveI := ZeroCount1623.zeroIdx_finite χ T
  let F : ZeroCount1623.ZeroIdx χ T → ℝ := fun ρ =>
    (ZeroCount1623.mult χ ρ.val : ℝ) *
      ‖SplitGaussian123.gaussianMellin δ (ρ.val + 2)‖
  have hm : Summable F := Summable.of_finite
  change (∑' ρ, F ρ) = (∑' ρ, Set.indicator {ρ : ZeroCount1623.ZeroIdx χ T | |ρ.val.im| ≤ 1} F ρ) +
    (∑' ρ, Set.indicator {ρ : ZeroCount1623.ZeroIdx χ T | |ρ.val.im| ≤ 1}ᶜ F ρ)
  rw [← (hm.indicator _).tsum_add (hm.indicator _)]
  apply tsum_congr
  intro ρ
  by_cases h : |ρ.val.im| ≤ 1 <;> simp [Set.indicator, h]

private theorem t2_middle_mass_signed_split_x7m4q {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (δ T : ℝ) :
    (∑' ρ : ZeroCount1623.ZeroIdx χ T,
      Set.indicator {ρ : ZeroCount1623.ZeroIdx χ T | |ρ.val.im| ≤ 1}ᶜ
        (fun ρ => (ZeroCount1623.mult χ ρ.val : ℝ) *
          ‖SplitGaussian123.gaussianMellin δ (ρ.val + 2)‖) ρ) =
      (∑' ρ : ZeroCount1623.ZeroIdx χ T,
        Set.indicator {ρ | 1 < ρ.val.im}
          (fun ρ => (ZeroCount1623.mult χ ρ.val : ℝ) *
            ‖SplitGaussian123.gaussianMellin δ (ρ.val + 2)‖) ρ) +
      (∑' ρ : ZeroCount1623.ZeroIdx χ T,
        Set.indicator {ρ | 1 < (-1 : ℝ) * ρ.val.im}
          (fun ρ => (ZeroCount1623.mult χ ρ.val : ℝ) *
            ‖SplitGaussian123.gaussianMellin δ (ρ.val + 2)‖) ρ) := by
  classical
  haveI := ZeroCount1623.zeroIdx_finite χ T
  rw [← (Summable.of_finite.tsum_add Summable.of_finite)]
  apply tsum_congr
  intro ρ
  by_cases hp : 1 < ρ.val.im
  · have hn : ¬(1 < -ρ.val.im) := by linarith
    have ha : ¬|ρ.val.im| ≤ 1 := by
      intro h; have := (abs_le.mp h).2; linarith
    simp [Set.indicator, hp, hn, ha]
  · by_cases hn : 1 < -ρ.val.im
    · have ha : ¬|ρ.val.im| ≤ 1 := by
        intro h; have := (abs_le.mp h).1; linarith
      simp [Set.indicator, hp, hn, ha]
    · have ha : |ρ.val.im| ≤ 1 := by
        rw [abs_le]
        constructor <;> linarith
      simp [Set.indicator, hp, hn, ha]

private theorem t2_signed_mass_on_line_x7m4q {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (δ T ε : ℝ)
    (hzeros : ∀ s : ℂ, DirichletCharacter.LFunction χ s = 0 → 0 < s.re → s.re < 1 →
      |s.im| ≤ T → s.re = 1 / 2) :
    (∑' ρ : ZeroCount1623.ZeroIdx χ T,
      Set.indicator {ρ | 1 < ε * ρ.val.im}
        (fun ρ => (ZeroCount1623.mult χ ρ.val : ℝ) *
          ‖SplitGaussian123.gaussianMellin δ (ρ.val + 2)‖) ρ) =
      ∑' ρ : ZeroCount1623.ZeroIdx χ T,
        Set.indicator {ρ | 1 < ε * ρ.val.im}
          (fun ρ => (ZeroCount1623.mult χ ρ.val : ℝ) *
            ‖SplitGaussian123.gaussianMellin δ ((5 / 2 : ℂ) + (ρ.val.im : ℝ) * Complex.I)‖) ρ := by
  classical
  apply tsum_congr
  intro ρ
  have hz := hzeros ρ.val ρ.property.1 ρ.property.2.1 ρ.property.2.2.1 ρ.property.2.2.2
  have he : ρ.val = (1 / 2 : ℂ) + (ρ.val.im : ℝ) * Complex.I := by
    apply Complex.ext <;> simp [hz]
  have he2 : ρ.val + 2 = (5 / 2 : ℂ) + (ρ.val.im : ℝ) * Complex.I := by
    apply Complex.ext <;> simp [hz] <;> norm_num
  by_cases h : 1 < ε * ρ.val.im
  · simp only [Set.indicator_apply, Set.mem_setOf_eq, h, if_true]
    rw [he2]
  · simp [Set.indicator, h]

private theorem t2_signed_mass_as_atoms_x7m4q {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (δ T ε : ℝ) (hε : ε = 1 ∨ ε = -1)
    (hzeros : ∀ s : ℂ, DirichletCharacter.LFunction χ s = 0 → 0 < s.re → s.re < 1 →
      |s.im| ≤ T → s.re = 1 / 2) :
    (∑' ρ : ZeroCount1623.ZeroIdx χ T,
      Set.indicator {ρ | 1 < ε * ρ.val.im}
        (fun ρ => (ZeroCount1623.mult χ ρ.val : ℝ) *
          ‖SplitGaussian123.gaussianMellin δ (ρ.val + 2)‖) ρ) =
      ∑ ρ ∈ (ZeroCount1623.stripZeros_finite χ T).toFinset.filter
          (fun ρ => 0 ≤ ε * ρ.im),
        if 1 < ε * ρ.im then
          (if ε * ρ.im = 0 then (ZeroCount1623.mult χ ρ : ℝ) / 2 else
            (ZeroCount1623.mult χ ρ : ℝ)) *
            ‖SplitGaussian123.gaussianMellin δ ((5 / 2 : ℂ) +
              (ε * (ε * ρ.im) : ℝ) * Complex.I)‖ else 0 := by
  classical
  rw [t2_signed_mass_on_line_x7m4q χ δ T ε hzeros]
  let F : ℂ → ℝ := fun ρ => if 1 < ε * ρ.im then
    (ZeroCount1623.mult χ ρ : ℝ) *
      ‖SplitGaussian123.gaussianMellin δ ((5 / 2 : ℂ) + (ρ.im : ℝ) * Complex.I)‖ else 0
  have heq : (∑' ρ : ZeroCount1623.ZeroIdx χ T,
      Set.indicator {ρ | 1 < ε * ρ.val.im}
        (fun ρ => (ZeroCount1623.mult χ ρ.val : ℝ) *
          ‖SplitGaussian123.gaussianMellin δ ((5 / 2 : ℂ) +
            (ρ.val.im : ℝ) * Complex.I)‖) ρ) =
      ∑' ρ : ZeroCount1623.ZeroIdx χ T, F ρ.val := by
    apply tsum_congr
    intro ρ
    rfl
  rw [heq, ZeroCount1623.tsum_zeroIdx χ T F, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro ρ hρ
  by_cases h : 1 < ε * ρ.im
  · have hp : 0 ≤ ε * ρ.im := by linarith
    have hne : ε * ρ.im ≠ 0 := by linarith
    have he : ε * (ε * ρ.im) = ρ.im := by rcases hε with rfl | rfl <;> ring
    simp [F, h, hp, hne, he]
  · simp [F, h]

private theorem t2_signed_mass_nonneg_x7m4q {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (δ T ε : ℝ) :
    0 ≤ (∑' ρ : ZeroCount1623.ZeroIdx χ T,
      Set.indicator {ρ | 1 < ε * ρ.val.im}
        (fun ρ => (ZeroCount1623.mult χ ρ.val : ℝ) *
          ‖SplitGaussian123.gaussianMellin δ (ρ.val + 2)‖) ρ) := by
  apply tsum_nonneg
  intro ρ
  apply Set.indicator_nonneg
  intro _ _
  exact mul_nonneg (Nat.cast_nonneg _) (norm_nonneg _)

private theorem t2_middle_mass_at_one_x7m4q {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (δ : ℝ) :
    (∑' ρ : ZeroCount1623.ZeroIdx χ 1,
      Set.indicator {ρ : ZeroCount1623.ZeroIdx χ 1 | |ρ.val.im| ≤ 1}ᶜ
        (fun ρ => (ZeroCount1623.mult χ ρ.val : ℝ) *
          ‖SplitGaussian123.gaussianMellin δ (ρ.val + 2)‖) ρ) = 0 := by
  classical
  convert tsum_zero (β := ZeroCount1623.ZeroIdx χ 1) (α := ℝ) using 1
  congr 1
  funext ρ
  exact Set.indicator_of_notMem (by simpa using ρ.property.2.2.2) _

private theorem t2_signed_mass_at_one_x7m4q {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (δ ε : ℝ) (hε : ε = 1 ∨ ε = -1) :
    (∑' ρ : ZeroCount1623.ZeroIdx χ 1,
      Set.indicator {ρ | 1 < ε * ρ.val.im}
        (fun ρ => (ZeroCount1623.mult χ ρ.val : ℝ) *
          ‖SplitGaussian123.gaussianMellin δ (ρ.val + 2)‖) ρ) = 0 := by
  have hs := t2_middle_mass_signed_split_x7m4q χ δ 1
  rw [t2_middle_mass_at_one_x7m4q χ δ] at hs
  have hp := t2_signed_mass_nonneg_x7m4q χ δ 1 1
  have hn := t2_signed_mass_nonneg_x7m4q χ δ 1 (-1)
  simp only [one_mul] at hp
  rcases hε with rfl | rfl
  · simp only [one_mul]
    linarith
  · linarith

/-! ### One sign partial summation and finite sampling for the t^2 weight -/

private theorem t2_one_sign_partial_summation_x7m4q (q : ℕ) [NeZero q]
    (χ : DirichletCharacter ℂ q) (δ T ε : ℝ) (hT : 1 ≤ T) (hε : ε = 1 ∨ ε = -1)
    (hzeros : ∀ s : ℂ, DirichletCharacter.LFunction χ s = 0 → 0 < s.re → s.re < 1 →
      |s.im| ≤ T → s.re = 1 / 2)
    (hcount : ∀ t : ℝ, 1 ≤ t →
      |ZeroCount1623.bookCount (if ε = 1 then χ else χ⁻¹) t -
        ZeroCount1623.bookMain q t| ≤ ZeroCount1623.bookError q t) :
    (∑' ρ : ZeroCount1623.ZeroIdx χ T,
      Set.indicator {ρ | 1 < ε * ρ.val.im}
        (fun ρ => (ZeroCount1623.mult χ ρ.val : ℝ) *
          ‖SplitGaussian123.gaussianMellin δ (ρ.val + 2)‖) ρ) ≤
      (∫ t in (1 : ℝ)..T,
        ‖SplitGaussian123.gaussianMellin δ ((5 / 2 : ℂ) + (ε * t : ℝ) * Complex.I)‖ *
          |log ((q : ℝ) * t / (2 * π))|) / (2 * π) +
      (∫ t in (1 : ℝ)..T,
        ‖deriv (SplitGaussian123.gaussianMellin δ)
          ((5 / 2 : ℂ) + (ε * t : ℝ) * Complex.I)‖ *
          (0.15 * log ((q : ℝ) * t) + 3.389)) +
      ‖SplitGaussian123.gaussianMellin δ
          ((5 / 2 : ℂ) + (ε * 1 : ℝ) * Complex.I)‖ *
        (0.15 * log (q : ℝ) + 3.389) +
      ‖SplitGaussian123.gaussianMellin δ
          ((5 / 2 : ℂ) + (ε * T : ℝ) * Complex.I)‖ *
        (0.15 * log ((q : ℝ) * T) + 3.389) := by
  classical
  have hq : (1 : ℝ) ≤ q := by exact_mod_cast NeZero.pos q
  have hq0 : (0 : ℝ) < q := by linarith
  have habs : |ε| = 1 := by rcases hε with rfl | rfl <;> norm_num
  let s := (ZeroCount1623.stripZeros_finite χ T).toFinset.filter (fun ρ => 0 ≤ ε * ρ.im)
  let γ : ℂ → ℝ := fun ρ => ε * ρ.im
  let w : ℂ → ℝ := fun ρ => if ε * ρ.im = 0 then (ZeroCount1623.mult χ ρ : ℝ) / 2 else
    (ZeroCount1623.mult χ ρ : ℝ)
  let f : ℝ → ℝ := fun t =>
    ‖SplitGaussian123.gaussianMellin δ ((5 / 2 : ℂ) + (ε * t : ℝ) * Complex.I)‖
  have hAll : ∀ ρ ∈ s, γ ρ ≤ T := by
    intro ρ hρ
    have hρs : ρ ∈ ZeroCount1623.stripZeros χ T := by
      simpa [s] using (Finset.mem_filter.mp hρ).1
    calc
      γ ρ ≤ |ε * ρ.im| := le_abs_self _
      _ = |ρ.im| := by rw [abs_mul, habs, one_mul]
      _ ≤ _ := hρs.2.2.2
  have hclosed (t : ℝ) (ht : t ∈ Icc 1 T) :
      |(∑ ρ ∈ s, if γ ρ ≤ t then w ρ else 0) - ZeroCount1623.bookMain q t| ≤
        ZeroCount1623.bookError q t := by
    change |(∑ ρ ∈ (ZeroCount1623.stripZeros_finite χ T).toFinset.filter
      (fun ρ => 0 ≤ ε * ρ.im), if ε * ρ.im ≤ t then w ρ else 0) -
      ZeroCount1623.bookMain q t| ≤ ZeroCount1623.bookError q t
    rw [Decomp526a.signed_strip_cutoff_sum χ w T t ε ht.2 hε]
    exact Decomp526a.signed_finite_count_bound χ t ε ht.1 hε hcount
  have hupper : |(∑ ρ ∈ s, w ρ) - ZeroCount1623.bookMain q T| ≤
      ZeroCount1623.bookError q T :=
    Decomp526a.signed_finite_count_bound χ T ε hT hε hcount
  have hlower := hclosed 1 ⟨le_rfl, hT⟩
  have hAE : ∀ᵐ t ∂volume.restrict (Icc 1 T),
      |(∑ ρ ∈ s, if γ ρ < t then w ρ else 0) - ZeroCount1623.bookMain q t| ≤
        ZeroCount1623.bookError q t := by
    filter_upwards [ae_restrict_of_ae (Decomp526a.finite_cumulative_lt_eq_le_ae s γ w),
      ae_restrict_mem measurableSet_Icc] with t he ht
    rw [he]
    exact hclosed t ht
  have hfac : AbsolutelyContinuousOnInterval f 1 T :=
    t2_norm_absolutelyContinuous_x7m4q δ ε 1 T
  have hg : ContinuousOn (ZeroCount1623.bookError q) (uIcc 1 T) := by
    intro t ht
    rw [uIcc_of_le hT] at ht
    have ht0 : 0 < t := lt_of_lt_of_le zero_lt_one ht.1
    unfold ZeroCount1623.bookError
    fun_prop (disch := positivity)
  have hAbel := Decomp526a.finite_atom_count_error_bound s γ w f
    (ZeroCount1623.bookMain q) (ZeroCount1623.bookError q) 1 T hT
    hAll hfac (Decomp526a.bookMain_absolutelyContinuous q T hT) hg hAE hupper hlower
  have hmass : (∑' ρ : ZeroCount1623.ZeroIdx χ T,
      Set.indicator {ρ | 1 < ε * ρ.val.im}
        (fun ρ => (ZeroCount1623.mult χ ρ.val : ℝ) *
          ‖SplitGaussian123.gaussianMellin δ (ρ.val + 2)‖) ρ) =
      ∑ ρ ∈ s, if 1 < γ ρ then w ρ * f (γ ρ) else 0 := by
    exact t2_signed_mass_as_atoms_x7m4q χ δ T ε hε hzeros
  rw [← hmass] at hAbel
  have hfc : ContinuousOn f (uIcc 1 T) := (t2_profile_continuous_x7m4q δ ε).norm.continuousOn
  have hlogc : ContinuousOn (fun t : ℝ => log ((q : ℝ) * t / (2 * π))) (uIcc 1 T) := by
    intro t ht
    rw [uIcc_of_le hT] at ht
    have ht0 : 0 < t := lt_of_lt_of_le zero_lt_one ht.1
    fun_prop (disch := positivity)
  have hmainEq : (∫ t in (1 : ℝ)..T, f t * deriv (ZeroCount1623.bookMain q) t) =
      (∫ t in (1 : ℝ)..T, f t * log ((q : ℝ) * t / (2 * π))) / (2 * π) := by
    calc
      _ = ∫ t in (1 : ℝ)..T, (1 / (2 * π)) *
          (f t * log ((q : ℝ) * t / (2 * π))) := by
        apply intervalIntegral.integral_congr
        intro t ht
        rw [uIcc_of_le hT] at ht
        dsimp only
        rw [(Decomp526a.bookMain_hasDerivAt q t (lt_of_lt_of_le zero_lt_one ht.1)).deriv]
        ring
      _ = _ := by rw [intervalIntegral.integral_const_mul]; ring
  have hmainLe : (∫ t in (1 : ℝ)..T, f t * deriv (ZeroCount1623.bookMain q) t) ≤
      (∫ t in (1 : ℝ)..T, f t * |log ((q : ℝ) * t / (2 * π))|) / (2 * π) := by
    rw [hmainEq]
    apply div_le_div_of_nonneg_right _ (show 0 ≤ 2 * π by positivity)
    apply intervalIntegral.integral_mono_on hT
      (hfc.mul hlogc).intervalIntegrable (hfc.mul hlogc.abs).intervalIntegrable
    intro t ht
    exact mul_le_mul_of_nonneg_left (le_abs_self _) (norm_nonneg _)
  have hdi : IntervalIntegrable (fun t => |deriv f t| * ZeroCount1623.bookError q t) volume 1 T := by
    simpa only [Real.norm_eq_abs] using
      hfac.intervalIntegrable_deriv.norm.mul_continuousOn hg
  have hdc : ContinuousOn (fun t : ℝ =>
      ‖deriv (SplitGaussian123.gaussianMellin δ)
        ((5 / 2 : ℂ) + (ε * t : ℝ) * Complex.I)‖) (uIcc 1 T) :=
    (t2_derivative_profile_continuous_x7m4q δ ε).norm.continuousOn
  have herrLe : (∫ t in (1 : ℝ)..T, |deriv f t| * ZeroCount1623.bookError q t) ≤
      ∫ t in (1 : ℝ)..T,
        ‖deriv (SplitGaussian123.gaussianMellin δ)
          ((5 / 2 : ℂ) + (ε * t : ℝ) * Complex.I)‖ *
          ZeroCount1623.bookError q t := by
    apply intervalIntegral.integral_mono_on hT hdi (hdc.mul hg).intervalIntegrable
    intro t ht
    have ht1 : 1 ≤ (q : ℝ) * t := by nlinarith [ht.1]
    have hg0 : 0 ≤ ZeroCount1623.bookError q t := by
      unfold ZeroCount1623.bookError
      have := log_nonneg ht1
      linarith
    have hn : |deriv f t| ≤
        ‖deriv (SplitGaussian123.gaussianMellin δ)
          ((5 / 2 : ℂ) + (ε * t : ℝ) * Complex.I)‖ := by
      simpa only [f, Real.norm_eq_abs] using t2_norm_derivative_bound_x7m4q δ ε t hε
    exact mul_le_mul_of_nonneg_right hn hg0
  dsimp only [f, ZeroCount1623.bookError] at hAbel hmainLe herrLe
  simp only [abs_norm, mul_one] at hAbel
  have hmul1 : (ε * 1 : ℝ) = ε := mul_one ε
  simp only [hmul1] at hAbel ⊢
  linarith [hAbel, hmainLe, herrLe]

private theorem t2_one_sign_finite_sampling_x7m4q (q : ℕ) [NeZero q]
    (χ : DirichletCharacter ℂ q) (δ T ε : ℝ) (hT : 1 ≤ T) (hε : ε = 1 ∨ ε = -1)
    (hzeros : ∀ s : ℂ, DirichletCharacter.LFunction χ s = 0 → 0 < s.re → s.re < 1 →
      |s.im| ≤ T → s.re = 1 / 2)
    (hcount : ∀ t : ℝ, 1 ≤ t →
      |ZeroCount1623.bookCount (if ε = 1 then χ else χ⁻¹) t -
        ZeroCount1623.bookMain q t| ≤ ZeroCount1623.bookError q t) :
    (∑' ρ : ZeroCount1623.ZeroIdx χ T,
      Set.indicator {ρ | 1 < ε * ρ.val.im}
        (fun ρ => (ZeroCount1623.mult χ ρ.val : ℝ) *
          ‖SplitGaussian123.gaussianMellin δ (ρ.val + 2)‖) ρ) ≤
      sqrt (∫ t in Set.Ioi (0 : ℝ),
        ‖SplitGaussian123.gaussianMellin δ ((5 / 2 : ℂ) + (ε * t : ℝ) * Complex.I)‖ ^ 2) /
          (2 * π) *
        sqrt (∫ t in (1 : ℝ)..T, log ((q : ℝ) * t / (2 * π)) ^ 2) +
      sqrt (∫ t in Set.Ioi (1 : ℝ),
        ‖deriv (SplitGaussian123.gaussianMellin δ)
          ((5 / 2 : ℂ) + (ε * t : ℝ) * Complex.I)‖ ^ 2) *
        sqrt (∫ t in (1 : ℝ)..T, (0.15 * log ((q : ℝ) * t) + 3.389) ^ 2) +
      ‖SplitGaussian123.gaussianMellin δ
          ((5 / 2 : ℂ) + (ε * 1 : ℝ) * Complex.I)‖ *
        (0.15 * log (q : ℝ) + 3.389) +
      ‖SplitGaussian123.gaussianMellin δ
          ((5 / 2 : ℂ) + (ε * T : ℝ) * Complex.I)‖ *
        (0.15 * log ((q : ℝ) * T) + 3.389) := by
  have hq : (1 : ℝ) ≤ q := by exact_mod_cast NeZero.pos q
  have hq0 : (0 : ℝ) < q := by linarith
  have hfc : ContinuousOn (fun t : ℝ =>
      ‖SplitGaussian123.gaussianMellin δ ((5 / 2 : ℂ) + (ε * t : ℝ) * Complex.I)‖)
      (Icc 1 T) := (t2_profile_continuous_x7m4q δ ε).norm.continuousOn
  have hdc : ContinuousOn (fun t : ℝ =>
      ‖deriv (SplitGaussian123.gaussianMellin δ)
        ((5 / 2 : ℂ) + (ε * t : ℝ) * Complex.I)‖) (Icc 1 T) :=
    (t2_derivative_profile_continuous_x7m4q δ ε).norm.continuousOn
  have hmc : ContinuousOn (fun t : ℝ => |log ((q : ℝ) * t / (2 * π))|) (Icc 1 T) := by
    intro t ht
    have ht0 : 0 < t := lt_of_lt_of_le zero_lt_one ht.1
    fun_prop (disch := positivity)
  have hec : ContinuousOn (fun t : ℝ => 0.15 * log ((q : ℝ) * t) + 3.389) (Icc 1 T) := by
    intro t ht
    have ht0 : 0 < t := lt_of_lt_of_le zero_lt_one ht.1
    fun_prop (disch := positivity)
  have hM := Decomp526a.interval_cauchy_schwarz _ _ T hT hfc hmc
    (fun _ _ => norm_nonneg _) (fun _ _ => abs_nonneg _)
  simp_rw [sq_abs] at hM
  have hD := Decomp526a.interval_cauchy_schwarz _ _ T hT hdc hec
    (fun _ _ => norm_nonneg _) (by
      intro t ht
      have ht1 : (1 : ℝ) ≤ (q : ℝ) * t := by nlinarith [ht.1]
      have := log_nonneg ht1
      linarith)
  have hFE : (∫ t in (1 : ℝ)..T,
      ‖SplitGaussian123.gaussianMellin δ ((5 / 2 : ℂ) + (ε * t : ℝ) * Complex.I)‖ ^ 2) ≤
      ∫ t in Set.Ioi (0 : ℝ),
        ‖SplitGaussian123.gaussianMellin δ ((5 / 2 : ℂ) + (ε * t : ℝ) * Complex.I)‖ ^ 2 := by
    rw [intervalIntegral.integral_of_le hT]
    apply setIntegral_mono_set (t2_profile_sq_integrable_x7m4q δ ε hε).integrableOn
      (Filter.Eventually.of_forall (fun _ => sq_nonneg _))
    filter_upwards with t ht
    exact lt_trans zero_lt_one ht.1
  have hDE : (∫ t in (1 : ℝ)..T,
      ‖deriv (SplitGaussian123.gaussianMellin δ)
        ((5 / 2 : ℂ) + (ε * t : ℝ) * Complex.I)‖ ^ 2) ≤
      ∫ t in Set.Ioi (1 : ℝ),
        ‖deriv (SplitGaussian123.gaussianMellin δ)
          ((5 / 2 : ℂ) + (ε * t : ℝ) * Complex.I)‖ ^ 2 := by
    rw [intervalIntegral.integral_of_le hT]
    apply setIntegral_mono_set (t2_deriv_sq_integrable_profile_x7m4q δ ε hε).integrableOn
      (Filter.Eventually.of_forall (fun _ => sq_nonneg _))
    filter_upwards with t ht
    exact ht.1
  have hM' := hM.trans (mul_le_mul_of_nonneg_right (sqrt_le_sqrt hFE) (sqrt_nonneg _))
  have hD' := hD.trans (mul_le_mul_of_nonneg_right (sqrt_le_sqrt hDE) (sqrt_nonneg _))
  have hm := div_le_div_of_nonneg_right hM' (show 0 ≤ 2 * π by positivity)
  have hraw := t2_one_sign_partial_summation_x7m4q q χ δ T ε hT hε hzeros hcount
  apply hraw.trans
  convert add_le_add (add_le_add (add_le_add hm hD') le_rfl) le_rfl using 1 <;> ring

private lemma t2_endpoint_one_norm_le_x7m4q (δ ε : ℝ) :
    ‖SplitGaussian123.gaussianMellin δ ((5 / 2 : ℂ) + (ε * 1 : ℝ) * Complex.I)‖ ≤ 1.07791 := by
  have hsre : ((1 / 2 : ℂ) + (ε : ℂ) * Complex.I).re = 1 / 2 := by simp
  have h := t2_critical_norm_le_x7m4q δ ((1 / 2 : ℂ) + (ε : ℂ) * Complex.I) hsre
  have harg : ((1 / 2 : ℂ) + (ε : ℂ) * Complex.I) + 2 =
      (5 / 2 : ℂ) + (ε * 1 : ℝ) * Complex.I := by push_cast; ring
  rwa [harg] at h

set_option maxHeartbeats 800000 in
private theorem t2_middle_mass_bound_x7m4q (q : ℕ) [NeZero q]
    (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive) (δ T : ℝ) (hT : 100 ≤ T)
    (hzeros : ∀ s : ℂ, DirichletCharacter.LFunction χ s = 0 → 0 < s.re → s.re < 1 →
      |s.im| ≤ T → s.re = 1 / 2) :
    (∑' ρ : ZeroCount1623.ZeroIdx χ T,
      Set.indicator {ρ : ZeroCount1623.ZeroIdx χ T | |ρ.val.im| ≤ 1}ᶜ
        (fun ρ => (ZeroCount1623.mult χ ρ.val : ℝ) *
          ‖SplitGaussian123.gaussianMellin δ (ρ.val + 2)‖) ρ) ≤
      (2 * sqrt π * sqrt Sec48.mTwo) / (2 * π) * sqrt T *
          log ((q : ℝ) * T / (2 * π * sqrt (exp 1))) +
        (2 * sqrt π * sqrt Sec48.mLog) * sqrt T *
          (0.15 * log ((q : ℝ) * T) + 3.242) +
        (2 * 1.07791) * (0.15 * log (q : ℝ) + 3.389) +
        (2 * sqrt π * (sqrt Sec48.mTwo + sqrt Sec48.mLog)) *
          (0.15 * log ((q : ℝ) * T) + 3.389) := by
  have hq : (1 : ℝ) ≤ q := by exact_mod_cast NeZero.pos q
  have hq0 : (0 : ℝ) < q := by linarith
  have hT1 : (1 : ℝ) ≤ T := by linarith
  have hT2 : (2 : ℝ) ≤ T := by linarith
  have hlarge : 2 * π * exp 2 ≤ (q : ℝ) * T := by
    have he2 : Real.exp 2 < (8 : ℝ) := by
      rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]
      nlinarith [Real.exp_one_lt_d9, Real.exp_pos 1]
    have hcap : 2 * π * exp 2 ≤ (64 : ℝ) := by
      have hh := mul_le_mul Real.pi_lt_four.le he2.le (Real.exp_pos 2).le
        (by norm_num : (0 : ℝ) ≤ 4)
      linarith
    have hqT : (64 : ℝ) ≤ (q : ℝ) * T := by
      have := mul_le_mul hq (show (64 : ℝ) ≤ T by linarith)
        (by norm_num : (0 : ℝ) ≤ 64) (by linarith)
      simpa using this
    linarith
  have hpos := t2_one_sign_finite_sampling_x7m4q q χ δ T 1 hT1 (Or.inl rfl) hzeros
    (fun t ht => Decomp526a.signed_count_bound χ hχ 1 t ht)
  have hneg := t2_one_sign_finite_sampling_x7m4q q χ δ T (-1) hT1 (Or.inr rfl) hzeros
    (fun t ht => Decomp526a.signed_count_bound χ hχ (-1) t ht)
  have hset_pos : {ρ : ZeroCount1623.ZeroIdx χ T | 1 < 1 * ρ.val.im} =
      {ρ : ZeroCount1623.ZeroIdx χ T | 1 < ρ.val.im} := by
    ext ρ
    simp
  rw [hset_pos] at hpos
  set LE1 : ℝ := ∫ t in Set.Ioi (0 : ℝ),
    ‖SplitGaussian123.gaussianMellin δ ((5 / 2 : ℂ) + (1 * t : ℝ) * Complex.I)‖ ^ 2 with hLE1
  set LEm1 : ℝ := ∫ t in Set.Ioi (0 : ℝ),
    ‖SplitGaussian123.gaussianMellin δ ((5 / 2 : ℂ) + ((-1) * t : ℝ) * Complex.I)‖ ^ 2 with hLEm1
  set DE1 : ℝ := ∫ t in Set.Ioi (1 : ℝ),
    ‖deriv (SplitGaussian123.gaussianMellin δ)
      ((5 / 2 : ℂ) + (1 * t : ℝ) * Complex.I)‖ ^ 2 with hDE1
  set DEm1 : ℝ := ∫ t in Set.Ioi (1 : ℝ),
    ‖deriv (SplitGaussian123.gaussianMellin δ)
      ((5 / 2 : ℂ) + ((-1) * t : ℝ) * Complex.I)‖ ^ 2 with hDEm1
  set logInt : ℝ := ∫ t in (1 : ℝ)..T,
    log ((q : ℝ) * t / (2 * π)) ^ 2 with hlogInt
  set errInt : ℝ := ∫ t in (1 : ℝ)..T,
    (0.15 * log ((q : ℝ) * t) + 3.389) ^ 2 with herrInt
  set e1 : ℝ := ‖SplitGaussian123.gaussianMellin δ
    ((5 / 2 : ℂ) + (1 * 1 : ℝ) * Complex.I)‖ with he1
  set em1 : ℝ := ‖SplitGaussian123.gaussianMellin δ
    ((5 / 2 : ℂ) + ((-1) * 1 : ℝ) * Complex.I)‖ with hem1
  set eT : ℝ := ‖SplitGaussian123.gaussianMellin δ
    ((5 / 2 : ℂ) + (1 * T : ℝ) * Complex.I)‖ with heT
  set eTm : ℝ := ‖SplitGaussian123.gaussianMellin δ
    ((5 / 2 : ℂ) + ((-1) * T : ℝ) * Complex.I)‖ with heTm
  have hsample : (∑' ρ : ZeroCount1623.ZeroIdx χ T,
      Set.indicator {ρ : ZeroCount1623.ZeroIdx χ T | |ρ.val.im| ≤ 1}ᶜ
        (fun ρ => (ZeroCount1623.mult χ ρ.val : ℝ) *
          ‖SplitGaussian123.gaussianMellin δ (ρ.val + 2)‖) ρ) ≤
      ((sqrt LE1 + sqrt LEm1) / (2 * π)) * sqrt logInt +
        (sqrt DE1 + sqrt DEm1) * sqrt errInt +
        (e1 + em1) * (0.15 * log (q : ℝ) + 3.389) +
        (eT + eTm) * (0.15 * log ((q : ℝ) * T) + 3.389) := by
    rw [t2_middle_mass_signed_split_x7m4q χ δ T]
    refine (add_le_add hpos hneg).trans ?_
    have heq : ((sqrt LE1 / (2 * π)) * sqrt logInt + sqrt DE1 * sqrt errInt +
          e1 * (0.15 * log (q : ℝ) + 3.389) +
          eT * (0.15 * log ((q : ℝ) * T) + 3.389)) +
        ((sqrt LEm1 / (2 * π)) * sqrt logInt + sqrt DEm1 * sqrt errInt +
          em1 * (0.15 * log (q : ℝ) + 3.389) +
          eTm * (0.15 * log ((q : ℝ) * T) + 3.389)) =
        ((sqrt LE1 + sqrt LEm1) / (2 * π)) * sqrt logInt +
          (sqrt DE1 + sqrt DEm1) * sqrt errInt +
          (e1 + em1) * (0.15 * log (q : ℝ) + 3.389) +
          (eT + eTm) * (0.15 * log ((q : ℝ) * T) + 3.389) := by ring
    rw [heq]
  have hLE := t2_line_energy_bound_x7m4q δ
  have hDE := t2_deriv_energy_bound_x7m4q δ
  have hW := Sampling431.main_weight_root_bound (q : ℝ) T hq0 hT1 hlarge
  have hV := Sampling431.error_weight_root_bound (q : ℝ) T hq0 hT1 hlarge
  have hLE' : sqrt LE1 + sqrt LEm1 ≤ 2 * sqrt π * sqrt Sec48.mTwo := by
    simpa only [hLE1, hLEm1] using hLE
  have hDE' : sqrt DE1 + sqrt DEm1 ≤ 2 * sqrt π * sqrt Sec48.mLog := by
    simpa only [hDE1, hDEm1] using hDE
  have hW' : sqrt logInt ≤ sqrt T *
      log ((q : ℝ) * T / (2 * π * sqrt (exp 1))) := by
    simpa only [hlogInt] using hW
  have hV' : sqrt errInt ≤ (0.15 * log ((q : ℝ) * T) + 3.242) * sqrt T := by
    simpa only [herrInt] using hV
  have hlow1 : e1 ≤ 1.07791 := by
    rw [he1]
    exact t2_endpoint_one_norm_le_x7m4q δ 1
  have hlowm1 : em1 ≤ 1.07791 := by
    rw [hem1]
    exact t2_endpoint_one_norm_le_x7m4q δ (-1)
  have htr1 := t2_endpoint_trace_x7m4q δ T 1 hT2 (Or.inl rfl)
  have htr2 := t2_endpoint_trace_x7m4q δ T (-1) hT2 (Or.inr rfl)
  have htr_sum : eT + eTm ≤
      2 * sqrt π * sqrt Sec48.mTwo + 2 * sqrt π * sqrt Sec48.mLog := by
    rw [heT, heTm]
    calc
      _ ≤ (sqrt LE1 + sqrt DE1) + (sqrt LEm1 + sqrt DEm1) := add_le_add htr1 htr2
      _ = (sqrt LE1 + sqrt LEm1) + (sqrt DE1 + sqrt DEm1) := by ring
      _ ≤ 2 * sqrt π * sqrt Sec48.mTwo + 2 * sqrt π * sqrt Sec48.mLog :=
        add_le_add hLE' hDE'
  have hs0 : 0 ≤ sqrt T := sqrt_nonneg T
  have hlog_nonneg : 0 ≤ log ((q : ℝ) * T) := by
    apply Real.log_nonneg
    have := mul_le_mul hq hT1 (by norm_num : (0 : ℝ) ≤ 1) (by linarith : (0 : ℝ) ≤ q)
    simpa using this
  have hlogq : 0 ≤ log (q : ℝ) := Real.log_nonneg hq
  have herr_nonneg : 0 ≤ 0.15 * log ((q : ℝ) * T) + 3.242 := by
    nlinarith
  have herr_nonneg2 : 0 ≤ 0.15 * log ((q : ℝ) * T) + 3.389 := by
    nlinarith
  have hstep1 : ((sqrt LE1 + sqrt LEm1) / (2 * π)) * sqrt logInt ≤
      ((2 * sqrt π * sqrt Sec48.mTwo) / (2 * π)) *
        (sqrt T * log ((q : ℝ) * T / (2 * π * sqrt (exp 1)))) := by
    apply mul_le_mul
    · exact div_le_div_of_nonneg_right hLE' (by positivity)
    · exact hW'
    · exact sqrt_nonneg logInt
    · positivity
  have hstep2 : (sqrt DE1 + sqrt DEm1) * sqrt errInt ≤
      (2 * sqrt π * sqrt Sec48.mLog) *
        ((0.15 * log ((q : ℝ) * T) + 3.242) * sqrt T) := by
    apply mul_le_mul hDE' hV' (sqrt_nonneg errInt) (by positivity)
  have hstep3 : (e1 + em1) * (0.15 * log (q : ℝ) + 3.389) ≤
      (2 * 1.07791) * (0.15 * log (q : ℝ) + 3.389) :=
    mul_le_mul_of_nonneg_right (by linarith) (by nlinarith)
  have hstep4 : (eT + eTm) * (0.15 * log ((q : ℝ) * T) + 3.389) ≤
      (2 * sqrt π * sqrt Sec48.mTwo + 2 * sqrt π * sqrt Sec48.mLog) *
        (0.15 * log ((q : ℝ) * T) + 3.389) :=
    mul_le_mul_of_nonneg_right htr_sum (by nlinarith)
  have hsum := add_le_add (add_le_add (add_le_add hstep1 hstep2) hstep3) hstep4
  have hfin := hsample.trans hsum
  refine hfin.trans_eq ?_
  ring

set_option maxHeartbeats 800000 in
private lemma t2_middle_arithmetic_x7m4q {q T : ℝ} (hq1 : 1 ≤ q) (hT100 : 100 ≤ T) :
    (1.07791 * (0.819 * log q + 16.8)) +
      ((2 * sqrt π * sqrt Sec48.mTwo) / (2 * π) * sqrt T *
          log (q * T / (2 * π * sqrt (exp 1))) +
        (2 * sqrt π * sqrt Sec48.mLog) * sqrt T *
          (0.15 * log (q * T) + 3.242) +
        (2 * 1.07791) * (0.15 * log q + 3.389) +
        (2 * sqrt π * (sqrt Sec48.mTwo + sqrt Sec48.mLog)) *
          (0.15 * log (q * T) + 3.389)) ≤
      1.22 * sqrt T * log (q * T) + 5.056 * sqrt T + 1.423 * log q + 37.19 := by
  have hq0 : 0 < q := by linarith
  have hT0 : 0 < T := by linarith
  have hs0 : 0 ≤ sqrt T := sqrt_nonneg T
  have hsqT : sqrt T ^ 2 = T := sq_sqrt hT0.le
  have hs10 : 10 ≤ sqrt T := (le_sqrt (by norm_num) hT0.le).mpr (by linarith)
  have hqT : (100 : ℝ) ≤ q * T := by
    have := mul_le_mul hq1 hT100 (by norm_num : (0 : ℝ) ≤ 100) (by linarith)
    simpa using this
  have hden_le : 2 * π * sqrt (exp 1) ≤ 16 := by
    have hsqrt2 : sqrt (exp 1) ≤ 2 := by
      rw [sqrt_le_iff]
      constructor <;> norm_num
      linarith [Real.exp_one_lt_d9]
    have hpi := Real.pi_lt_four
    have h2pi : 2 * π ≤ 8 := by linarith
    have hmul := mul_le_mul h2pi hsqrt2 (sqrt_nonneg _) (by norm_num : (0 : ℝ) ≤ 8)
    linarith
  have hden_ge1 : (1 : ℝ) ≤ 2 * π * sqrt (exp 1) := by
    have hsqrt1 : (1 : ℝ) ≤ sqrt (exp 1) := by
      have h := sqrt_le_sqrt (show (1 : ℝ) ≤ Real.exp 1 by
        have := Real.add_one_le_exp (1 : ℝ); linarith)
      simpa using h
    have hpi : (3 : ℝ) ≤ π := Real.pi_gt_three.le
    have hmul := mul_le_mul (show (6 : ℝ) ≤ 2 * π by linarith) hsqrt1
      (by norm_num) (by positivity : (0 : ℝ) ≤ 2 * π)
    linarith
  have hL0 : 0 ≤ log (q * T) := Real.log_nonneg (by nlinarith)
  have hLq0 : 0 ≤ log q := Real.log_nonneg hq1
  have hlog4 : 4 ≤ log (q * T) := by
    have he4 : exp 4 ≤ 100 := by
      have h4 : exp (4 : ℝ) = (exp 1) ^ 4 := by
        simpa using (Real.exp_nat_mul (1 : ℝ) 4)
      rw [h4]
      have he1 : exp 1 < 3 := by linarith [Real.exp_one_lt_d9]
      have h2 : (exp 1) ^ 2 < 9 := by
        nlinarith [he1, exp_pos 1, sq_nonneg (exp 1)]
      have h9y : 0 < 9 - (exp 1) ^ 2 := by linarith
      have h9py : 0 < 9 + (exp 1) ^ 2 := by nlinarith [sq_nonneg (exp 1)]
      have hprod := mul_pos h9y h9py
      have hsq : ((exp 1) ^ 2) ^ 2 < 81 := by nlinarith
      nlinarith
    have h1 : (4 : ℝ) ≤ log 100 :=
      (Real.le_log_iff_exp_le (by norm_num : (0 : ℝ) < 100)).mpr he4
    exact h1.trans (Real.log_le_log (by norm_num) hqT)
  have hlog_div_le : log (q * T / (2 * π * sqrt (exp 1))) ≤ log (q * T) := by
    apply Real.log_le_log (by positivity)
    rw [div_le_iff₀ (by positivity : (0 : ℝ) < 2 * π * sqrt (exp 1))]
    have hmul := mul_le_mul_of_nonneg_left hden_ge1 (by linarith : (0 : ℝ) ≤ q * T)
    nlinarith [hqT, hmul]
  have hlog_div_nonneg : 0 ≤ log (q * T / (2 * π * sqrt (exp 1))) := by
    apply Real.log_nonneg
    rw [le_div_iff₀ (by positivity : (0 : ℝ) < 2 * π * sqrt (exp 1))]
    nlinarith [hqT, hden_le]
  have hA : (2 * sqrt π * sqrt Sec48.mTwo) / (2 * π) ≤ 0.461 := by
    rw [div_le_iff₀ (by positivity : (0 : ℝ) < 2 * π)]
    have hm := Sec48.sqrt_mTwo.2
    have hp := Sec45.sqrt_pi_lt
    have hsq : sqrt π ^ 2 = π := sq_sqrt Real.pi_pos.le
    have hsp : 0 < sqrt π := sqrt_pos.mpr Real.pi_pos
    have hprod : sqrt π * sqrt Sec48.mTwo ≤ 1.7724539 * 0.8152732 :=
      mul_le_mul hp.le hm.le (sqrt_nonneg _) (by norm_num)
    have hprod2 : (1.7724539 : ℝ) * 0.8152732 ≤ 0.461 * π := by
      nlinarith [Real.pi_gt_d20]
    nlinarith
  have hB : 2 * sqrt π * sqrt Sec48.mLog ≤ 1.435 := by
    have hm := Sec48.sqrt_mLog.2
    have hp := Sec45.sqrt_pi_lt
    have hprod : sqrt π * sqrt Sec48.mLog ≤ 1.7724539 * 0.4045256 :=
      mul_le_mul hp.le hm.le (sqrt_nonneg _) (by norm_num)
    nlinarith
  have hC : (2 : ℝ) * 1.07791 = 2.15582 := by norm_num
  have hD : 2 * sqrt π * (sqrt Sec48.mTwo + sqrt Sec48.mLog) ≤ 4.33 := by
    have hs := Sec48.coef_sqrtT0_log
    have hp := Sec45.sqrt_pi_lt
    have hprod : sqrt π * (sqrt Sec48.mTwo + sqrt Sec48.mLog) ≤
        1.7724539 * 1.22 :=
      mul_le_mul hp.le hs (by positivity) (by norm_num)
    nlinarith
  have herr_nonneg : 0 ≤ 0.15 * log (q * T) + 3.242 := by nlinarith
  have herr_nonneg2 : 0 ≤ 0.15 * log (q * T) + 3.389 := by nlinarith
  have hmain : (2 * sqrt π * sqrt Sec48.mTwo) / (2 * π) * sqrt T *
        log (q * T / (2 * π * sqrt (exp 1))) ≤ 0.461 * sqrt T * log (q * T) := by
    have h3 : sqrt T * log (q * T / (2 * π * sqrt (exp 1))) ≤
        sqrt T * log (q * T) := mul_le_mul_of_nonneg_left hlog_div_le hs0
    have h4 : (2 * sqrt π * sqrt Sec48.mTwo) / (2 * π) *
        (sqrt T * log (q * T / (2 * π * sqrt (exp 1)))) ≤
        0.461 * (sqrt T * log (q * T / (2 * π * sqrt (exp 1)))) :=
      mul_le_mul_of_nonneg_right hA
        (mul_nonneg hs0 hlog_div_nonneg)
    calc
      _ = (2 * sqrt π * sqrt Sec48.mTwo) / (2 * π) *
          (sqrt T * log (q * T / (2 * π * sqrt (exp 1)))) := by ring
      _ ≤ 0.461 * (sqrt T * log (q * T / (2 * π * sqrt (exp 1)))) := h4
      _ ≤ 0.461 * (sqrt T * log (q * T)) :=
        mul_le_mul_of_nonneg_left h3 (by norm_num)
      _ = _ := by ring
  have herr : (2 * sqrt π * sqrt Sec48.mLog) * sqrt T *
        (0.15 * log (q * T) + 3.242) ≤
      1.435 * sqrt T * (0.15 * log (q * T) + 3.242) := by
    calc
      _ = (2 * sqrt π * sqrt Sec48.mLog) *
          (sqrt T * (0.15 * log (q * T) + 3.242)) := by ring
      _ ≤ 1.435 * (sqrt T * (0.15 * log (q * T) + 3.242)) :=
        mul_le_mul_of_nonneg_right hB (mul_nonneg hs0 herr_nonneg)
      _ = _ := by ring
  have hlowend : (2 * 1.07791) * (0.15 * log q + 3.389) =
      2.15582 * (0.15 * log q + 3.389) := by rw [hC]
  have hupend : (2 * sqrt π * (sqrt Sec48.mTwo + sqrt Sec48.mLog)) *
        (0.15 * log (q * T) + 3.389) ≤
      4.33 * (0.15 * log (q * T) + 3.389) :=
    mul_le_mul_of_nonneg_right hD herr_nonneg2
  have hcombo :
      (1.07791 * (0.819 * log q + 16.8)) +
        ((2 * sqrt π * sqrt Sec48.mTwo) / (2 * π) * sqrt T *
            log (q * T / (2 * π * sqrt (exp 1))) +
          (2 * sqrt π * sqrt Sec48.mLog) * sqrt T *
            (0.15 * log (q * T) + 3.242) +
          (2 * 1.07791) * (0.15 * log q + 3.389) +
          (2 * sqrt π * (sqrt Sec48.mTwo + sqrt Sec48.mLog)) *
            (0.15 * log (q * T) + 3.389)) ≤
      1.07791 * (0.819 * log q + 16.8) +
        0.461 * sqrt T * log (q * T) +
        1.435 * sqrt T * (0.15 * log (q * T) + 3.242) +
        2.15582 * (0.15 * log q + 3.389) +
        4.33 * (0.15 * log (q * T) + 3.389) := by
    rw [← hlowend]
    linarith [hmain, herr, hupend]
  refine hcombo.trans ?_
  have hprod_nonneg : 0 ≤ (sqrt T - 10) * (log (q * T) - 4) :=
    mul_nonneg (by linarith) (by linarith)
  have hprod2 : 0 ≤ (sqrt T - 10) * (0.15 * log (q * T) + 3.242) :=
    mul_nonneg (by linarith) (by linarith)
  have hsL : 40 ≤ sqrt T * log (q * T) := by nlinarith
  nlinarith [hprod_nonneg, hprod2, hsL, hs10, hlog4, hL0, hLq0]

theorem t2_low_zeros_sum_bound_x7m4q (x : ℝ) (hx : 1 ≤ x) (q : ℕ) [NeZero q]
    (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive) (δ T : ℝ)
    (hT : max (4 * π ^ 2 * |δ|) 100 ≤ T)
    (hzeros : ∀ s : ℂ, DirichletCharacter.LFunction χ s = 0 → 0 < s.re → s.re < 1 →
      |s.im| ≤ T → s.re = 1 / 2) :
    ‖∑' ρ : {ρ : ℂ // DirichletCharacter.LFunction χ ρ = 0 ∧
      0 < ρ.re ∧ ρ.re < 1 ∧ |ρ.im| ≤ T},
      analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ.val •
        (SplitGaussian123.gaussianMellin δ (ρ.val + 2) * (x : ℂ) ^ ρ.val)‖ ≤
      (1.22 * √T * log (q * T) + 5.056 * √T + 1.423 * log q + 37.19) * √x := by
  have hT100 : 100 ≤ T := (le_max_right _ _).trans hT
  have hT1 : 1 ≤ T := by linarith
  have hx0 : 0 < x := by linarith
  have hq1 : 1 ≤ (q : ℝ) := by exact_mod_cast NeZero.pos q
  have hmasslow := t2_very_low_mass_bound_x7m4q q χ hχ δ T hT1 hzeros
  have hmassmid := t2_middle_mass_bound_x7m4q q χ hχ δ T hT100 hzeros
  have htotal := t2_mass_split_x7m4q χ δ T
  have hmid_split := t2_middle_mass_signed_split_x7m4q χ δ T
  have hbudget : (∑' ρ : ZeroCount1623.ZeroIdx χ T,
      (ZeroCount1623.mult χ ρ.val : ℝ) *
        ‖SplitGaussian123.gaussianMellin δ (ρ.val + 2)‖) ≤
      1.22 * √T * log (q * T) + 5.056 * √T + 1.423 * log q + 37.19 := by
    rw [htotal, hmid_split]
    have harith := t2_middle_arithmetic_x7m4q (q := (q : ℝ)) (T := T) hq1 hT100
    linarith [hmasslow, hmassmid, harith]
  exact t2_low_zero_bound_of_mass_x7m4q χ δ x T
    (1.22 * √T * log (q * T) + 5.056 * √T + 1.423 * log q + 37.19)
    hx0 hzeros hbudget

end LeanLab.HelfgottArcs.DecompJ521LeavesProp48S124Prop48
