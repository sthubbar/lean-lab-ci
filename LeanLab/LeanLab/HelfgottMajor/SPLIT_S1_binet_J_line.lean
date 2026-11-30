import LeanLab.HelfgottMajor.SPLIT_S1_theta_limit
import Mathlib

/-!
# Split of `SPLIT_S1_theta_limit.binet_J_line_limit`, burst-20261129, S1, step theta-limit-split-p2

Source: Whittaker and Watson, A course of modern analysis, 12.32, Binet's second formula
mu z = 2 times the integral over tau > 0 of arctan(tau/z) / (e^{2 pi tau} - 1), for Binet's
function mu z = log Gamma z - (z - 1/2) log z + z - 1/2 log 2 pi, and 12.33, mu z tends to 0
for large z in re z > 0; used in Helfgott, book draft Part I, page 73, through Stirling 3.41.
Here arctan is Mathlib's `Complex.arctan`, which is the principal branch on re w > 0, where
(1 + wi)/(1 - wi) lies in the upper half plane.

No LEAF remains. `binet_J_line_arctan`, formerly a HARD LEAF, is PROVED in burst-20261129 S1
step theta-limit-split-p3: the integral from 0 to T of the real part of J along
z of t = 1/4 + it/2 is minus Im of mu z_T, by Fubini, `binet_J_line_fubini`, with the
denominator bound |tau^2 + z of t^2| at least 3/64, and the FTC for t maps to arctan(tau/z of t),
`binet_J_line_inner`, d/dt arctan(tau/z of t) = -(i/2) tau/(tau^2 + z^2), with arctan(4 tau)
real at t = 0, and `binet_mu_line_integrable`.
`arctan_line_bound`, |arctan(tau / z_T)| at most 3 tau for T at least 1, is PROVED by the mean
value bound, and `binet_mu_line_limit`, mu z_T over 2 tends to 0, is PROVED from it by dominated
convergence.

`binet_J_line_limit_of`, the twin of `SPLIT_S1_theta_limit.binet_J_line_limit`, is PROVED
from `binet_J_line_arctan` and `binet_mu_line_limit`. mpmath at 20 digits: both sides of `binet_J_line_arctan` agree to all digits at
T = 5, 0.0331785, and at T = 20, 0.0083309.

AI wrote this Lean code. Binary Goldbach is open.
-/

namespace LeanLab.HelfgottMajor.SPLIT_S1_binet_J_line
open Complex Filter Topology MeasureTheory Set

/-- Whittaker and Watson 12.33, the bound behind mu z tends to 0, on the path of book Part I
page 73: for T at least 1 and tau positive, |arctan(tau / z_T)| is at most 3 tau,
z_T = 1/4 + iT/2. PROVED by the mean value bound for s maps to arctan(s w), w = tau / z_T, on
0..1: its derivative is w / (1 + s^2 w^2), the quotient (1 + swi)/(1 - swi) lying in the upper
half plane; |w / (1 + s^2 w^2)| = tau |z_T| / |z_T^2 + s^2 tau^2| is at most 4 tau |z_T| / T since
Im z_T^2 = T/4, and |z_T| is at most 3T/4. mpmath: the ratio is at most 1.95 on a grid. -/
theorem arctan_line_bound {T τ : ℝ} (hT : 1 ≤ T) (hτ : 0 < τ) :
    ‖Complex.arctan ((τ : ℂ) / (1 / 4 + ((T / 2 : ℝ) : ℂ) * I))‖ ≤ 3 * τ := by
  have hzre := LeanLab.HelfgottMajor.SPLIT_S1_theta_limit.path_re T
  have hzim := LeanLab.HelfgottMajor.SPLIT_S1_theta_limit.path_im T
  have hz0 := LeanLab.HelfgottMajor.SPLIT_S1_theta_limit.path_ne_zero T
  set z : ℂ := 1 / 4 + ((T / 2 : ℝ) : ℂ) * I with hz
  have hT0 : 0 < T := by linarith
  set w : ℂ := (τ : ℂ) / z with hw
  have hnz : ‖z‖ ≤ 3 * T / 4 := by
    have h2 : ‖z‖ ^ 2 = 1 / 16 + T ^ 2 / 4 := by
      rw [Complex.sq_norm, Complex.normSq_apply, hzre, hzim]; ring
    have : 0 ≤ ‖z‖ := norm_nonneg _
    nlinarith
  have hden : ∀ s : ℝ, T / 4 ≤ ‖z ^ 2 + ((s : ℂ) * (τ : ℂ)) ^ 2‖ := by
    intro s
    have h := Complex.abs_im_le_norm (z ^ 2 + ((s : ℂ) * (τ : ℂ)) ^ 2)
    have e : ((s : ℂ) * (τ : ℂ)) ^ 2 = (((s * τ) ^ 2 : ℝ) : ℂ) := by push_cast; ring
    have him : (z ^ 2 + ((s : ℂ) * (τ : ℂ)) ^ 2).im = T / 4 := by
      rw [e, Complex.add_im, Complex.ofReal_im, sq, Complex.mul_im, hzre, hzim]; ring
    rw [him, abs_of_pos (by positivity)] at h
    exact h
  have hden0 : ∀ s : ℝ, z ^ 2 + ((s : ℂ) * (τ : ℂ)) ^ 2 ≠ 0 := by
    intro s h
    have := hden s
    rw [h, norm_zero] at this
    linarith
  have hv_re : ∀ s : ℝ, 0 < s → 0 < ((s : ℂ) * w).re := by
    intro s hs
    have hN : 0 < Complex.normSq z := Complex.normSq_pos.mpr hz0
    have e : ((s : ℂ) * w).re = s * (τ * (1 / 4) / Complex.normSq z) := by
      rw [hw, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.div_re,
        Complex.ofReal_re, Complex.ofReal_im, hzre]
      ring
    rw [e]
    exact mul_pos hs (div_pos (by positivity) hN)
  have hq : ∀ s : ℝ, 0 ≤ s → (1 + (s : ℂ) * w * I) / (1 - (s : ℂ) * w * I) ∈ slitPlane := by
    intro s hs
    rcases hs.eq_or_lt with h | h
    · rw [← h]; simp
    · refine Complex.mem_slitPlane_iff.mpr (Or.inr ?_)
      have hu : 0 < ((s : ℂ) * w * I).im := by
        rw [Complex.mul_im, Complex.I_re, Complex.I_im]
        have := hv_re s h
        linarith
      have hb : 1 - (s : ℂ) * w * I ≠ 0 := by
        intro hb
        have := congrArg Complex.im hb
        rw [Complex.sub_im, Complex.one_im, Complex.zero_im] at this
        linarith
      have hN : 0 < Complex.normSq (1 - (s : ℂ) * w * I) := Complex.normSq_pos.mpr hb
      rw [Complex.div_im]
      simp only [Complex.add_im, Complex.sub_im, Complex.one_im, Complex.add_re,
        Complex.sub_re, Complex.one_re]
      have e : (0 + ((s : ℂ) * w * I).im) * (1 - ((s : ℂ) * w * I).re) /
            Complex.normSq (1 - (s : ℂ) * w * I) -
          (1 + ((s : ℂ) * w * I).re) * (0 - ((s : ℂ) * w * I).im) /
            Complex.normSq (1 - (s : ℂ) * w * I) =
          2 * ((s : ℂ) * w * I).im / Complex.normSq (1 - (s : ℂ) * w * I) := by ring
      rw [e]
      exact (div_pos (by linarith) hN).ne'
  have hderiv : ∀ s : ℝ, 0 ≤ s → HasDerivAt (fun r : ℝ => Complex.arctan ((r : ℂ) * w))
      (w / (1 + ((s : ℂ) * w) ^ 2)) s := by
    intro s hs
    have hv : HasDerivAt (fun r : ℝ => (r : ℂ) * w) w s := by
      have := ((hasDerivAt_id s).ofReal_comp).mul_const w
      simpa using this
    have hA : HasDerivAt (fun r : ℝ => 1 + (r : ℂ) * w * I) (w * I) s :=
      (hv.mul_const I).const_add 1
    have hB : HasDerivAt (fun r : ℝ => 1 - (r : ℂ) * w * I) (-(w * I)) s :=
      (hv.mul_const I).const_sub 1
    have hqs := hq s hs
    have hBne : (1 - (s : ℂ) * w * I) ≠ 0 := by
      intro h
      rw [h, div_zero] at hqs
      exact Complex.zero_notMem_slitPlane hqs
    have hAne : (1 + (s : ℂ) * w * I) ≠ 0 := by
      intro h
      rw [h, zero_div] at hqs
      exact Complex.zero_notMem_slitPlane hqs
    have hL := ((hA.div hB hBne).clog_real hqs).const_mul (-I / 2)
    have e1 : 1 + ((s : ℂ) * w) ^ 2 = (1 + (s : ℂ) * w * I) * (1 - (s : ℂ) * w * I) := by
      ring_nf; rw [Complex.I_sq]; ring
    simp only [Pi.div_apply] at hL
    refine hL.congr_deriv ?_
    have num : w * I * (1 - (s : ℂ) * w * I) - (1 + (s : ℂ) * w * I) * -(w * I) =
        2 * w * I := by ring
    rw [num, e1]
    field_simp
    ring_nf
    simp only [Complex.I_sq]
    ring
  have hbd : ∀ s ∈ Set.Icc (0 : ℝ) 1, ‖w / (1 + ((s : ℂ) * w) ^ 2)‖ ≤ 3 * τ := by
    intro s hs
    have e1 : 1 + ((s : ℂ) * w) ^ 2 = (z ^ 2 + ((s : ℂ) * (τ : ℂ)) ^ 2) / z ^ 2 := by
      rw [hw]; field_simp
    have e : w / (1 + ((s : ℂ) * w) ^ 2) = (τ : ℂ) * z / (z ^ 2 + ((s : ℂ) * (τ : ℂ)) ^ 2) := by
      rw [e1, hw]
      have := hden0 s
      field_simp
    have hD := hden s
    rw [e, norm_div, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hτ,
      div_le_iff₀ (by linarith)]
    calc τ * ‖z‖ ≤ τ * (3 * T / 4) := mul_le_mul_of_nonneg_left hnz hτ.le
      _ = 3 * τ * (T / 4) := by ring
      _ ≤ 3 * τ * ‖z ^ 2 + ((s : ℂ) * (τ : ℂ)) ^ 2‖ :=
          mul_le_mul_of_nonneg_left hD (by positivity)
  have hmvt := (convex_Icc (0 : ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := fun r : ℝ => Complex.arctan ((r : ℂ) * w))
    (f' := fun s : ℝ => w / (1 + ((s : ℂ) * w) ^ 2))
    (fun s hs => (hderiv s hs.1).hasDerivWithinAt) hbd
    (Set.left_mem_Icc.mpr zero_le_one) (Set.right_mem_Icc.mpr zero_le_one)
  have e0 : Complex.arctan 0 = 0 := by simp [Complex.arctan]
  simp only [Complex.ofReal_one, one_mul, Complex.ofReal_zero, zero_mul, e0, sub_zero,
    norm_one, mul_one] at hmvt
  exact hmvt

/-- The Planck bound tau / (e^{2 pi tau} - 1) at most e^{-pi tau} / (2 pi), a copy of the private
`Prep1122BinetSplit.planck_le`, from sinh y at least y. -/
lemma planck_le' (τ : ℝ) (hτ : 0 < τ) :
    τ / (Real.exp (2 * Real.pi * τ) - 1) ≤ Real.exp (-(Real.pi * τ)) / (2 * Real.pi) := by
  have hy : 0 ≤ Real.pi * τ := by positivity
  have hs := (Real.self_le_sinh_iff (x := Real.pi * τ)).mpr hy
  rw [Real.sinh_eq] at hs
  have hE : 0 < Real.exp (2 * Real.pi * τ) - 1 := by
    have : 1 < Real.exp (2 * Real.pi * τ) := Real.one_lt_exp_iff.mpr (by positivity)
    linarith
  have hsplit : Real.exp (2 * Real.pi * τ) = Real.exp (Real.pi * τ) * Real.exp (Real.pi * τ) := by
    rw [← Real.exp_add]; ring_nf
  have hprod : Real.exp (Real.pi * τ) * Real.exp (-(Real.pi * τ)) = 1 := by
    rw [← Real.exp_add]; simp
  have hp := Real.pi_pos
  have hepos := Real.exp_pos (Real.pi * τ)
  have hnpos := Real.exp_pos (-(Real.pi * τ))
  rw [div_le_div_iff₀ hE (by positivity)]
  have key : Real.exp (-(Real.pi * τ)) * (Real.exp (2 * Real.pi * τ) - 1) =
      Real.exp (Real.pi * τ) - Real.exp (-(Real.pi * τ)) := by
    rw [hsplit]
    have : Real.exp (-(Real.pi * τ)) * (Real.exp (Real.pi * τ) * Real.exp (Real.pi * τ)) =
        Real.exp (Real.pi * τ) := by
      rw [← mul_assoc, mul_comm (Real.exp (-(Real.pi * τ))), hprod, one_mul]
    linarith [this]
  rw [key]
  nlinarith

/-- e^{2 pi tau} - 1 is positive for tau positive. -/
lemma exp_sub_one_pos' {τ : ℝ} (hτ : 0 < τ) : 0 < Real.exp (2 * Real.pi * τ) - 1 := by
  have : 1 < Real.exp (2 * Real.pi * τ) := Real.one_lt_exp_iff.mpr (by positivity)
  linarith

/-- The majorant 3 tau / (e^{2 pi tau} - 1) is integrable on the half line. -/
lemma planck_integrable : Integrable (fun τ : ℝ => 3 * τ / (Real.exp (2 * Real.pi * τ) - 1))
    (volume.restrict (Ioi (0 : ℝ))) := by
  have hg2 : Integrable (fun τ : ℝ => 3 * (Real.exp (-(Real.pi * τ)) / (2 * Real.pi)))
      (volume.restrict (Ioi (0 : ℝ))) := by
    refine Integrable.const_mul (Integrable.div_const ?_ _) 3
    have := integrableOn_exp_mul_Ioi (a := -Real.pi) (by linarith [Real.pi_pos]) 0
    refine this.congr_fun (fun τ _ => ?_) measurableSet_Ioi
    simp only [neg_mul]
  have hmeas : Measurable (fun τ : ℝ => 3 * τ / (Real.exp (2 * Real.pi * τ) - 1)) := by
    fun_prop
  refine hg2.mono' hmeas.aestronglyMeasurable ?_
  rw [ae_restrict_iff' measurableSet_Ioi]
  refine Eventually.of_forall (fun τ hτ => ?_)
  have hτ0 : (0 : ℝ) < τ := hτ
  have hE := exp_sub_one_pos' hτ0
  rw [Real.norm_eq_abs, abs_of_pos (div_pos (by positivity) hE)]
  have := planck_le' τ hτ0
  calc 3 * τ / (Real.exp (2 * Real.pi * τ) - 1) =
      3 * (τ / (Real.exp (2 * Real.pi * τ) - 1)) := by ring
    _ ≤ 3 * (Real.exp (-(Real.pi * τ)) / (2 * Real.pi)) := by linarith

/-- `Complex.arctan` is continuous at 0. -/
lemma arctan_continuousAt_zero : ContinuousAt Complex.arctan 0 := by
  have h1 : ContinuousAt (fun z : ℂ => (1 + z * I) / (1 - z * I)) 0 :=
    ContinuousAt.div (by fun_prop) (by fun_prop) (by simp)
  have h2 : ContinuousAt (fun z : ℂ => Complex.log ((1 + z * I) / (1 - z * I))) 0 :=
    h1.clog (by simp)
  exact continuousAt_const.mul h2

/-- Whittaker and Watson 12.33 on the path of book Part I page 73: mu z_T over 2, the integral
over tau > 0 of arctan(tau / z_T) / (e^{2 pi tau} - 1), z_T = 1/4 + iT/2, tends to 0. PROVED from
`arctan_line_bound` by dominated convergence with the majorant 3 tau / (e^{2 pi tau} - 1). -/
theorem binet_mu_line_limit : Tendsto (fun T : ℝ => ∫ τ in Ioi (0 : ℝ),
    Complex.arctan ((τ : ℂ) / (1 / 4 + ((T / 2 : ℝ) : ℂ) * I)) /
      ((Real.exp (2 * Real.pi * τ) : ℂ) - 1)) atTop (𝓝 0) := by
  have hmeas : ∀ᶠ T : ℝ in atTop, AEStronglyMeasurable (fun τ : ℝ =>
      Complex.arctan ((τ : ℂ) / (1 / 4 + ((T / 2 : ℝ) : ℂ) * I)) /
        ((Real.exp (2 * Real.pi * τ) : ℂ) - 1)) (volume.restrict (Ioi (0 : ℝ))) := by
    refine Eventually.of_forall (fun T => ?_)
    have hm : Measurable (fun τ : ℝ =>
        Complex.arctan ((τ : ℂ) / (1 / 4 + ((T / 2 : ℝ) : ℂ) * I)) /
          ((Real.exp (2 * Real.pi * τ) : ℂ) - 1)) := by
      unfold Complex.arctan
      have := Complex.measurable_log
      fun_prop
    exact hm.aestronglyMeasurable
  have hbound : ∀ᶠ T : ℝ in atTop, ∀ᵐ (τ : ℝ) ∂(volume.restrict (Ioi (0 : ℝ))),
      ‖Complex.arctan ((τ : ℂ) / (1 / 4 + ((T / 2 : ℝ) : ℂ) * I)) /
        ((Real.exp (2 * Real.pi * τ) : ℂ) - 1)‖ ≤
        3 * τ / (Real.exp (2 * Real.pi * τ) - 1) := by
    filter_upwards [eventually_ge_atTop 1] with T hT
    rw [ae_restrict_iff' measurableSet_Ioi]
    refine Eventually.of_forall (fun τ hτ => ?_)
    have hτ0 : (0 : ℝ) < τ := hτ
    have hE := exp_sub_one_pos' hτ0
    have hEc : ((Real.exp (2 * Real.pi * τ) : ℂ) - 1) =
        ((Real.exp (2 * Real.pi * τ) - 1 : ℝ) : ℂ) := by push_cast; ring
    rw [hEc, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hE]
    exact div_le_div_of_nonneg_right (arctan_line_bound hT hτ0) hE.le
  have hlim : ∀ᵐ (τ : ℝ) ∂(volume.restrict (Ioi (0 : ℝ))), Tendsto (fun T : ℝ =>
      Complex.arctan ((τ : ℂ) / (1 / 4 + ((T / 2 : ℝ) : ℂ) * I)) /
        ((Real.exp (2 * Real.pi * τ) : ℂ) - 1)) atTop (𝓝 0) := by
    refine Eventually.of_forall (fun τ => ?_)
    have hw : Tendsto (fun T : ℝ => (τ : ℂ) / (1 / 4 + ((T / 2 : ℝ) : ℂ) * I)) atTop (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      refine squeeze_zero' (Eventually.of_forall fun T => norm_nonneg _) ?_
        ((tendsto_const_nhds (x := 2 * |τ|)).div_atTop tendsto_id)
      filter_upwards [eventually_gt_atTop 0] with T hT
      have hl : T / 2 ≤ ‖(1 / 4 + ((T / 2 : ℝ) : ℂ) * I)‖ := by
        have := Complex.abs_im_le_norm (1 / 4 + ((T / 2 : ℝ) : ℂ) * I)
        rwa [LeanLab.HelfgottMajor.SPLIT_S1_theta_limit.path_im,
          abs_of_nonneg (by linarith)] at this
      rw [norm_div, Complex.norm_real, Real.norm_eq_abs]
      show _ ≤ 2 * |τ| / T
      calc |τ| / ‖(1 / 4 + ((T / 2 : ℝ) : ℂ) * I)‖ ≤ |τ| / (T / 2) :=
            div_le_div_of_nonneg_left (abs_nonneg τ) (by positivity) hl
        _ = 2 * |τ| / T := by field_simp
    have h0 : Complex.arctan 0 = 0 := by simp [Complex.arctan]
    have h := (arctan_continuousAt_zero.tendsto.comp hw).div_const
      ((Real.exp (2 * Real.pi * τ) : ℂ) - 1)
    rw [h0, zero_div] at h
    exact h
  have key := tendsto_integral_filter_of_dominated_convergence
    (μ := volume.restrict (Ioi (0 : ℝ))) (l := atTop) (f := fun _ => (0 : ℂ))
    (F := fun (T : ℝ) (τ : ℝ) => Complex.arctan ((τ : ℂ) / (1 / 4 + ((T / 2 : ℝ) : ℂ) * I)) /
      ((Real.exp (2 * Real.pi * τ) : ℂ) - 1))
    (fun τ : ℝ => 3 * τ / (Real.exp (2 * Real.pi * τ) - 1)) hmeas hbound planck_integrable hlim
  simpa using key

open LeanLab.HelfgottMajor.SPLIT_S1_theta_limit in
/-- The path z of t = 1/4 + it/2 has t derivative i/2. -/
lemma path_hasDerivAt (t : ℝ) :
    HasDerivAt (fun t : ℝ => (1 / 4 + ((t / 2 : ℝ) : ℂ) * I)) (I / 2) t := by
  have h := ((((hasDerivAt_id' t).div_const (2 : ℝ)).ofReal_comp).mul_const I).const_add
    (1 / 4 : ℂ)
  convert h using 1
  push_cast
  ring

open LeanLab.HelfgottMajor.SPLIT_S1_theta_limit in
/-- On the path, (1 + wi)/(1 - wi) with w = tau / z equals (z + tau i)/(z - tau i). -/
lemma arctan_path_eq (τ t : ℝ) :
    Complex.arctan ((τ : ℂ) / (1 / 4 + ((t / 2 : ℝ) : ℂ) * I)) =
      -I / 2 * Complex.log ((1 / 4 + ((t / 2 : ℝ) : ℂ) * I + (τ : ℂ) * I) /
        (1 / 4 + ((t / 2 : ℝ) : ℂ) * I - (τ : ℂ) * I)) := by
  unfold Complex.arctan
  have hz := path_ne_zero t
  set z : ℂ := 1 / 4 + ((t / 2 : ℝ) : ℂ) * I
  have e1 : 1 + (τ : ℂ) / z * I = (z + (τ : ℂ) * I) / z := by field_simp
  have e2 : 1 - (τ : ℂ) / z * I = (z - (τ : ℂ) * I) / z := by field_simp
  rw [e1, e2, div_div_div_cancel_right₀ hz]

open LeanLab.HelfgottMajor.SPLIT_S1_theta_limit in
/-- The t derivative of -2 arctan(tau / z of t) / E is i tau / ((tau^2 + z of t^2) E), for
tau > 0 and E nonzero, Whittaker and Watson 12.32 on the path. -/
lemma arctan_path_hasDerivAt {τ : ℝ} (hτ : 0 < τ) {E : ℂ} (hE : E ≠ 0) (t : ℝ) :
    HasDerivAt (fun t : ℝ => -2 * (Complex.arctan ((τ : ℂ) / (1 / 4 + ((t / 2 : ℝ) : ℂ) * I)) / E))
      (I * ((τ : ℂ) / (((τ : ℂ) ^ 2 + (1 / 4 + ((t / 2 : ℝ) : ℂ) * I) ^ 2) * E))) t := by
  have hre := path_re t
  have him := path_im t
  set z : ℂ := 1 / 4 + ((t / 2 : ℝ) : ℂ) * I with hzdef
  have hA : HasDerivAt (fun t : ℝ => (1 / 4 + ((t / 2 : ℝ) : ℂ) * I) + (τ : ℂ) * I) (I / 2) t :=
    (path_hasDerivAt t).add_const _
  have hB : HasDerivAt (fun t : ℝ => (1 / 4 + ((t / 2 : ℝ) : ℂ) * I) - (τ : ℂ) * I) (I / 2) t :=
    (path_hasDerivAt t).sub_const _
  have hBre : (z - (τ : ℂ) * I).re = 1 / 4 := by
    rw [Complex.sub_re, hre, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im]; ring
  have hAre : (z + (τ : ℂ) * I).re = 1 / 4 := by
    rw [Complex.add_re, hre, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im]; ring
  have hBim : (z - (τ : ℂ) * I).im = t / 2 - τ := by
    rw [Complex.sub_im, him, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im]; ring
  have hAim : (z + (τ : ℂ) * I).im = t / 2 + τ := by
    rw [Complex.add_im, him, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im]; ring
  have hBne : z - (τ : ℂ) * I ≠ 0 := by
    intro h; rw [h, Complex.zero_re] at hBre; norm_num at hBre
  have hAne : z + (τ : ℂ) * I ≠ 0 := by
    intro h; rw [h, Complex.zero_re] at hAre; norm_num at hAre
  have hq : (z + (τ : ℂ) * I) / (z - (τ : ℂ) * I) ∈ slitPlane := by
    refine Complex.mem_slitPlane_iff.mpr (Or.inr ?_)
    have hN : 0 < Complex.normSq (z - (τ : ℂ) * I) := Complex.normSq_pos.mpr hBne
    rw [Complex.div_im, hAre, hBre, hAim, hBim]
    have e : (t / 2 + τ) * (1 / 4) / Complex.normSq (z - (τ : ℂ) * I) -
        1 / 4 * (t / 2 - τ) / Complex.normSq (z - (τ : ℂ) * I) =
        τ / 2 / Complex.normSq (z - (τ : ℂ) * I) := by ring
    rw [e]
    exact (div_pos (by linarith) hN).ne'
  have hL := (((hA.div hB hBne).clog_real hq).const_mul (-I / 2)).div_const E |>.const_mul (-2)
  have hfun : (fun t : ℝ => -2 * (Complex.arctan ((τ : ℂ) / (1 / 4 + ((t / 2 : ℝ) : ℂ) * I)) / E)) =
      (fun t : ℝ => -2 * (-I / 2 * Complex.log ((1 / 4 + ((t / 2 : ℝ) : ℂ) * I + (τ : ℂ) * I) /
        (1 / 4 + ((t / 2 : ℝ) : ℂ) * I - (τ : ℂ) * I)) / E)) := by
    funext s
    rw [arctan_path_eq]
  rw [hfun]
  simp only [Pi.div_apply] at hL
  refine hL.congr_deriv ?_
  rw [← hzdef]
  have num : I / 2 * (z - (τ : ℂ) * I) - (z + (τ : ℂ) * I) * (I / 2) = (τ : ℂ) := by
    ring_nf; rw [Complex.I_sq]; ring
  have eAB : (τ : ℂ) ^ 2 + z ^ 2 = (z + (τ : ℂ) * I) * (z - (τ : ℂ) * I) := by
    ring_nf; rw [Complex.I_sq]; ring
  rw [num, eAB]
  field_simp

/-- The denominator bound |tau^2 + z of t^2| at least 3/64 for all real t and tau, z of t =
1/4 + it/2: its real part tau^2 + 1/16 - t^2/4 is at least 3/64 for |t| at most 1/4, and its
imaginary part t/4 is at least 1/16 in absolute value otherwise. -/
lemma path_den_bound (t τ : ℝ) :
    3 / 64 ≤ ‖(τ : ℂ) ^ 2 + (1 / 4 + ((t / 2 : ℝ) : ℂ) * I) ^ 2‖ := by
  have hzre := LeanLab.HelfgottMajor.SPLIT_S1_theta_limit.path_re t
  have hzim := LeanLab.HelfgottMajor.SPLIT_S1_theta_limit.path_im t
  set z : ℂ := 1 / 4 + ((t / 2 : ℝ) : ℂ) * I
  have e : (τ : ℂ) ^ 2 = ((τ ^ 2 : ℝ) : ℂ) := by push_cast; ring
  have hre' : ((τ : ℂ) ^ 2 + z ^ 2).re = τ ^ 2 + 1 / 16 - t ^ 2 / 4 := by
    rw [e, Complex.add_re, Complex.ofReal_re, sq z, Complex.mul_re, hzre, hzim]; ring
  have him' : ((τ : ℂ) ^ 2 + z ^ 2).im = t / 4 := by
    rw [e, Complex.add_im, Complex.ofReal_im, sq z, Complex.mul_im, hzre, hzim]; ring
  rcases le_or_gt |t| (1 / 4) with h | h
  · have h1 := Complex.abs_re_le_norm ((τ : ℂ) ^ 2 + z ^ 2)
    rw [hre'] at h1
    have hT2 : t ^ 2 ≤ 1 / 16 := by nlinarith [abs_nonneg t, sq_abs t]
    have h2 := le_abs_self (τ ^ 2 + 1 / 16 - t ^ 2 / 4)
    nlinarith [sq_nonneg τ]
  · have h1 := Complex.abs_im_le_norm ((τ : ℂ) ^ 2 + z ^ 2)
    rw [him', abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 4)] at h1
    linarith

/-- The integrand of J along the path is at most (64/9) |3 tau / (e^{2 pi tau} - 1)| in norm,
for all real t and tau, from `path_den_bound`. -/
lemma path_integrand_le (t τ : ℝ) :
    ‖(τ : ℂ) / (((τ : ℂ) ^ 2 + (1 / 4 + ((t / 2 : ℝ) : ℂ) * I) ^ 2) *
        ((Real.exp (2 * Real.pi * τ) : ℂ) - 1))‖ ≤
      64 / 9 * ‖3 * τ / (Real.exp (2 * Real.pi * τ) - 1)‖ := by
  have hD := path_den_bound t τ
  have hEc : ((Real.exp (2 * Real.pi * τ) : ℂ) - 1) =
      ((Real.exp (2 * Real.pi * τ) - 1 : ℝ) : ℂ) := by push_cast; ring
  rw [hEc, norm_div, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
    Real.norm_eq_abs, Real.norm_eq_abs, abs_div, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3)]
  rcases (abs_nonneg (Real.exp (2 * Real.pi * τ) - 1)).eq_or_lt with h0 | hpos
  · rw [← h0]; simp
  · calc |τ| / (‖(τ : ℂ) ^ 2 + (1 / 4 + ((t / 2 : ℝ) : ℂ) * I) ^ 2‖ *
          |Real.exp (2 * Real.pi * τ) - 1|) ≤ |τ| / (3 / 64 * |Real.exp (2 * Real.pi * τ) - 1|) :=
          div_le_div_of_nonneg_left (abs_nonneg τ) (by positivity)
            (mul_le_mul_of_nonneg_right hD hpos.le)
      _ = 64 / 9 * (3 * |τ| / |Real.exp (2 * Real.pi * τ) - 1|) := by
          field_simp
          ring

/-- Measurability of the integrand of J along the path, jointly in t and tau. -/
lemma path_integrand_measurable : Measurable (fun p : ℝ × ℝ =>
    ((p.2 : ℂ) / (((p.2 : ℂ) ^ 2 + (1 / 4 + ((p.1 / 2 : ℝ) : ℂ) * I) ^ 2) *
        ((Real.exp (2 * Real.pi * p.2) : ℂ) - 1))).re) := by
  fun_prop

/-- Whittaker and Watson 12.32, the interchange of the two integrals, on the path
z of t = 1/4 + it/2 of book Part I page 73: Fubini on [0, T] x Ioi 0 for
tau / ((tau^2 + z of t^2)(e^{2 pi tau} - 1)), first taking the real part inside the tau integral.
PROVED: the integrand is continuous and bounded on the strip, as tau^2 + z of t^2 has
imaginary part t/4 and real part tau^2 + 1/16 at t = 0, and it is dominated for large tau by a
constant times tau / (e^{2 pi tau} - 1). -/
theorem binet_J_line_fubini (T : ℝ) :
    ∫ t in (0 : ℝ)..T,
      (∫ τ in Ioi (0 : ℝ), (τ : ℂ) / (((τ : ℂ) ^ 2 + (1 / 4 + ((t / 2 : ℝ) : ℂ) * I) ^ 2) *
        ((Real.exp (2 * Real.pi * τ) : ℂ) - 1))).re =
    ∫ τ in Ioi (0 : ℝ), ∫ t in (0 : ℝ)..T,
      ((τ : ℂ) / (((τ : ℂ) ^ 2 + (1 / 4 + ((t / 2 : ℝ) : ℂ) * I) ^ 2) *
        ((Real.exp (2 * Real.pi * τ) : ℂ) - 1))).re := by
  have hg := LeanLab.HelfgottMajor.SPLIT_S1_binet_J_line.planck_integrable.norm.const_mul
    (64 / 9 : ℝ)
  have hInt : ∀ t : ℝ, Integrable (fun τ : ℝ => (τ : ℂ) / (((τ : ℂ) ^ 2 +
      (1 / 4 + ((t / 2 : ℝ) : ℂ) * I) ^ 2) * ((Real.exp (2 * Real.pi * τ) : ℂ) - 1)))
      (volume.restrict (Ioi (0 : ℝ))) := by
    intro t
    have hm : Measurable (fun τ : ℝ => (τ : ℂ) / (((τ : ℂ) ^ 2 +
        (1 / 4 + ((t / 2 : ℝ) : ℂ) * I) ^ 2) * ((Real.exp (2 * Real.pi * τ) : ℂ) - 1))) := by
      fun_prop
    exact hg.mono' hm.aestronglyMeasurable
      (Eventually.of_forall (fun τ => path_integrand_le t τ))
  have hre : ∀ t : ℝ, (∫ τ in Ioi (0 : ℝ), (τ : ℂ) / (((τ : ℂ) ^ 2 +
      (1 / 4 + ((t / 2 : ℝ) : ℂ) * I) ^ 2) * ((Real.exp (2 * Real.pi * τ) : ℂ) - 1))).re =
      ∫ τ in Ioi (0 : ℝ), ((τ : ℂ) / (((τ : ℂ) ^ 2 +
      (1 / 4 + ((t / 2 : ℝ) : ℂ) * I) ^ 2) * ((Real.exp (2 * Real.pi * τ) : ℂ) - 1))).re := by
    intro t
    have h := Complex.reCLM.integral_comp_comm (hInt t)
    simp only [Complex.reCLM_apply] at h
    exact h.symm
  simp_rw [hre]
  have hprod : ∀ a b : ℝ, Integrable (Function.uncurry fun (t τ : ℝ) =>
      ((τ : ℂ) / (((τ : ℂ) ^ 2 + (1 / 4 + ((t / 2 : ℝ) : ℂ) * I) ^ 2) *
        ((Real.exp (2 * Real.pi * τ) : ℂ) - 1))).re)
      ((volume.restrict (Ioc a b)).prod (volume.restrict (Ioi (0 : ℝ)))) := by
    intro a b
    have hg2 := hg.comp_snd (volume.restrict (Ioc a b))
    refine hg2.mono' path_integrand_measurable.aestronglyMeasurable
      (Eventually.of_forall (fun p => ?_))
    rw [Real.norm_eq_abs]
    exact (Complex.abs_re_le_norm _).trans (path_integrand_le p.1 p.2)
  have swap : ∀ a b : ℝ, ∫ t in Ioc a b, ∫ τ in Ioi (0 : ℝ),
      ((τ : ℂ) / (((τ : ℂ) ^ 2 + (1 / 4 + ((t / 2 : ℝ) : ℂ) * I) ^ 2) *
        ((Real.exp (2 * Real.pi * τ) : ℂ) - 1))).re =
      ∫ τ in Ioi (0 : ℝ), ∫ t in Ioc a b,
      ((τ : ℂ) / (((τ : ℂ) ^ 2 + (1 / 4 + ((t / 2 : ℝ) : ℂ) * I) ^ 2) *
        ((Real.exp (2 * Real.pi * τ) : ℂ) - 1))).re :=
    fun a b => integral_integral_swap (hprod a b)
  rcases le_or_gt 0 T with h | h
  · simp_rw [intervalIntegral.integral_of_le h]
    exact swap 0 T
  · simp_rw [intervalIntegral.integral_symm T 0, intervalIntegral.integral_of_le h.le]
    rw [integral_neg, swap T 0]

/-- Whittaker and Watson 12.32, the inner integral, on the path z of t = 1/4 + it/2 of
book Part I page 73: for fixed tau > 0 the t integral from 0 to T of the real part of
tau / ((tau^2 + z of t^2)(e^{2 pi tau} - 1)) is -2 Im of arctan(tau / z_T) / (e^{2 pi tau} - 1).
PROVED: the FTC for t maps to arctan(tau / z of t), with t derivative
-(i/2) tau / (tau^2 + z of t^2), from the derivative of `Complex.arctan` as in
`SPLIT_S1_binet_J_line.arctan_line_bound`, the quotient (1 + wi)/(1 - wi) lying in the upper half
plane for re w > 0; the value at t = 0, arctan(4 tau), is real.
mpmath: at tau, T = 2.5, 5 both sides without the weight are 2.9969807136532845929. -/
theorem binet_J_line_inner (T τ : ℝ) (hτ : 0 < τ) :
    ∫ t in (0 : ℝ)..T,
      ((τ : ℂ) / (((τ : ℂ) ^ 2 + (1 / 4 + ((t / 2 : ℝ) : ℂ) * I) ^ 2) *
        ((Real.exp (2 * Real.pi * τ) : ℂ) - 1))).re =
    -2 * (Complex.arctan ((τ : ℂ) / (1 / 4 + ((T / 2 : ℝ) : ℂ) * I)) /
        ((Real.exp (2 * Real.pi * τ) : ℂ) - 1)).im := by
  have hEpos := LeanLab.HelfgottMajor.SPLIT_S1_binet_J_line.exp_sub_one_pos' hτ
  have hEc : ((Real.exp (2 * Real.pi * τ) : ℂ) - 1) =
      ((Real.exp (2 * Real.pi * τ) - 1 : ℝ) : ℂ) := by push_cast; ring
  have hE0 : ((Real.exp (2 * Real.pi * τ) : ℂ) - 1) ≠ 0 := by
    rw [hEc]; exact Complex.ofReal_ne_zero.mpr hEpos.ne'
  have hderiv : ∀ t ∈ uIcc (0 : ℝ) T, HasDerivAt
      (fun t : ℝ => (-2 * (Complex.arctan ((τ : ℂ) / (1 / 4 + ((t / 2 : ℝ) : ℂ) * I)) /
        ((Real.exp (2 * Real.pi * τ) : ℂ) - 1))).im)
      (((τ : ℂ) / (((τ : ℂ) ^ 2 + (1 / 4 + ((t / 2 : ℝ) : ℂ) * I) ^ 2) *
        ((Real.exp (2 * Real.pi * τ) : ℂ) - 1))).re) t := by
    intro t _
    have h := Complex.imCLM.hasFDerivAt.comp_hasDerivAt t (arctan_path_hasDerivAt hτ hE0 t)
    refine h.congr_deriv ?_
    simp only [Complex.imCLM_apply, Complex.mul_im, Complex.I_re, Complex.I_im, zero_mul,
      one_mul, zero_add]
  have hden : ∀ t : ℝ, ((τ : ℂ) ^ 2 + (1 / 4 + ((t / 2 : ℝ) : ℂ) * I) ^ 2) *
      ((Real.exp (2 * Real.pi * τ) : ℂ) - 1) ≠ 0 := by
    intro t
    refine mul_ne_zero ?_ hE0
    intro h
    have him := congrArg Complex.im h
    have hre := congrArg Complex.re h
    have e : ((τ : ℂ) ^ 2 + (1 / 4 + ((t / 2 : ℝ) : ℂ) * I) ^ 2) =
        (((τ ^ 2 + 1 / 16 - t ^ 2 / 4 : ℝ) : ℂ) + ((t / 4 : ℝ) : ℂ) * I) := by
      push_cast; ring_nf; rw [Complex.I_sq]; ring
    rw [e] at him hre
    simp only [Complex.add_im, Complex.add_re, Complex.ofReal_im, Complex.ofReal_re,
      Complex.mul_im, Complex.mul_re, Complex.I_re, Complex.I_im, Complex.zero_im,
      Complex.zero_re, mul_zero, sub_zero, add_zero, mul_one, zero_add] at him hre
    have ht : t = 0 := by linarith
    rw [ht] at hre
    nlinarith [sq_nonneg τ]
  have hcont : Continuous (fun t : ℝ => ((τ : ℂ) / (((τ : ℂ) ^ 2 +
      (1 / 4 + ((t / 2 : ℝ) : ℂ) * I) ^ 2) * ((Real.exp (2 * Real.pi * τ) : ℂ) - 1))).re) :=
    Complex.continuous_re.comp (continuous_const.div (by fun_prop) hden)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable _ _)]
  have h0 : Complex.arctan ((τ : ℂ) / (1 / 4 + (((0 : ℝ) / 2 : ℝ) : ℂ) * I)) /
      ((Real.exp (2 * Real.pi * τ) : ℂ) - 1) =
      ((Real.arctan (4 * τ) / (Real.exp (2 * Real.pi * τ) - 1) : ℝ) : ℂ) := by
    have e : (τ : ℂ) / (1 / 4 + (((0 : ℝ) / 2 : ℝ) : ℂ) * I) = ((4 * τ : ℝ) : ℂ) := by
      push_cast; simp; field_simp
    rw [e, ← Complex.ofReal_arctan, hEc, ← Complex.ofReal_div]
  have hm2re : ((-2 : ℂ)).re = -2 := by norm_num
  have hm2im : ((-2 : ℂ)).im = 0 := by norm_num
  have h0' : (-2 * (Complex.arctan ((τ : ℂ) / (1 / 4 + (((0 : ℝ) / 2 : ℝ) : ℂ) * I)) /
      ((Real.exp (2 * Real.pi * τ) : ℂ) - 1))).im = 0 := by
    rw [h0, Complex.mul_im, hm2im, Complex.ofReal_im, Complex.ofReal_re]; ring
  rw [h0', sub_zero, Complex.mul_im, hm2re, hm2im]
  ring

/-- Whittaker and Watson 12.32, the bound behind the convergence of the integral for mu z, at
z_T = 1/4 + iT/2 for every real T: |arctan(tau / z_T)| is at most (64/3) |z_T| tau for tau > 0.
PROVED by the mean value bound for s maps to arctan(s w), w = tau / z_T, on 0..1, as in
`SPLIT_S1_binet_J_line.arctan_line_bound`, now with |z_T^2 + s^2 tau^2| at least 3/64: its real
part is at least 3/64 for |T| at most 1/4, its imaginary part T/4 is at least 1/16 otherwise. -/
lemma arctan_path_bound (T : ℝ) {τ : ℝ} (hτ : 0 < τ) :
    ‖Complex.arctan ((τ : ℂ) / (1 / 4 + ((T / 2 : ℝ) : ℂ) * I))‖ ≤
      64 / 3 * ‖(1 / 4 + ((T / 2 : ℝ) : ℂ) * I)‖ * τ := by
  have hzre := LeanLab.HelfgottMajor.SPLIT_S1_theta_limit.path_re T
  have hzim := LeanLab.HelfgottMajor.SPLIT_S1_theta_limit.path_im T
  have hz0 := LeanLab.HelfgottMajor.SPLIT_S1_theta_limit.path_ne_zero T
  set z : ℂ := 1 / 4 + ((T / 2 : ℝ) : ℂ) * I with hz
  set w : ℂ := (τ : ℂ) / z with hw
  have hden : ∀ s : ℝ, 3 / 64 ≤ ‖z ^ 2 + ((s : ℂ) * (τ : ℂ)) ^ 2‖ := by
    intro s
    have e : ((s : ℂ) * (τ : ℂ)) ^ 2 = (((s * τ) ^ 2 : ℝ) : ℂ) := by push_cast; ring
    have hre' : (z ^ 2 + ((s : ℂ) * (τ : ℂ)) ^ 2).re = 1 / 16 - T ^ 2 / 4 + (s * τ) ^ 2 := by
      rw [e, Complex.add_re, Complex.ofReal_re, sq, Complex.mul_re, hzre, hzim]; ring
    have him' : (z ^ 2 + ((s : ℂ) * (τ : ℂ)) ^ 2).im = T / 4 := by
      rw [e, Complex.add_im, Complex.ofReal_im, sq, Complex.mul_im, hzre, hzim]; ring
    rcases le_or_gt |T| (1 / 4) with h | h
    · have h1 := Complex.abs_re_le_norm (z ^ 2 + ((s : ℂ) * (τ : ℂ)) ^ 2)
      rw [hre'] at h1
      have hT2 : T ^ 2 ≤ 1 / 16 := by nlinarith [abs_nonneg T, sq_abs T]
      have h2 := le_abs_self (1 / 16 - T ^ 2 / 4 + (s * τ) ^ 2)
      nlinarith [sq_nonneg (s * τ)]
    · have h1 := Complex.abs_im_le_norm (z ^ 2 + ((s : ℂ) * (τ : ℂ)) ^ 2)
      rw [him', abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 4)] at h1
      linarith
  have hden0 : ∀ s : ℝ, z ^ 2 + ((s : ℂ) * (τ : ℂ)) ^ 2 ≠ 0 := by
    intro s h
    have := hden s
    rw [h, norm_zero] at this
    linarith
  have hv_re : ∀ s : ℝ, 0 < s → 0 < ((s : ℂ) * w).re := by
    intro s hs
    have hN : 0 < Complex.normSq z := Complex.normSq_pos.mpr hz0
    have e : ((s : ℂ) * w).re = s * (τ * (1 / 4) / Complex.normSq z) := by
      rw [hw, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.div_re,
        Complex.ofReal_re, Complex.ofReal_im, hzre]
      ring
    rw [e]
    exact mul_pos hs (div_pos (by positivity) hN)
  have hq : ∀ s : ℝ, 0 ≤ s → (1 + (s : ℂ) * w * I) / (1 - (s : ℂ) * w * I) ∈ slitPlane := by
    intro s hs
    rcases hs.eq_or_lt with h | h
    · rw [← h]; simp
    · refine Complex.mem_slitPlane_iff.mpr (Or.inr ?_)
      have hu : 0 < ((s : ℂ) * w * I).im := by
        rw [Complex.mul_im, Complex.I_re, Complex.I_im]
        have := hv_re s h
        linarith
      have hb : 1 - (s : ℂ) * w * I ≠ 0 := by
        intro hb
        have := congrArg Complex.im hb
        rw [Complex.sub_im, Complex.one_im, Complex.zero_im] at this
        linarith
      have hN : 0 < Complex.normSq (1 - (s : ℂ) * w * I) := Complex.normSq_pos.mpr hb
      rw [Complex.div_im]
      simp only [Complex.add_im, Complex.sub_im, Complex.one_im, Complex.add_re,
        Complex.sub_re, Complex.one_re]
      have e : (0 + ((s : ℂ) * w * I).im) * (1 - ((s : ℂ) * w * I).re) /
            Complex.normSq (1 - (s : ℂ) * w * I) -
          (1 + ((s : ℂ) * w * I).re) * (0 - ((s : ℂ) * w * I).im) /
            Complex.normSq (1 - (s : ℂ) * w * I) =
          2 * ((s : ℂ) * w * I).im / Complex.normSq (1 - (s : ℂ) * w * I) := by ring
      rw [e]
      exact (div_pos (by linarith) hN).ne'
  have hderiv : ∀ s : ℝ, 0 ≤ s → HasDerivAt (fun r : ℝ => Complex.arctan ((r : ℂ) * w))
      (w / (1 + ((s : ℂ) * w) ^ 2)) s := by
    intro s hs
    have hv : HasDerivAt (fun r : ℝ => (r : ℂ) * w) w s := by
      have := ((hasDerivAt_id s).ofReal_comp).mul_const w
      simpa using this
    have hA : HasDerivAt (fun r : ℝ => 1 + (r : ℂ) * w * I) (w * I) s :=
      (hv.mul_const I).const_add 1
    have hB : HasDerivAt (fun r : ℝ => 1 - (r : ℂ) * w * I) (-(w * I)) s :=
      (hv.mul_const I).const_sub 1
    have hqs := hq s hs
    have hBne : (1 - (s : ℂ) * w * I) ≠ 0 := by
      intro h
      rw [h, div_zero] at hqs
      exact Complex.zero_notMem_slitPlane hqs
    have hAne : (1 + (s : ℂ) * w * I) ≠ 0 := by
      intro h
      rw [h, zero_div] at hqs
      exact Complex.zero_notMem_slitPlane hqs
    have hL := ((hA.div hB hBne).clog_real hqs).const_mul (-I / 2)
    have e1 : 1 + ((s : ℂ) * w) ^ 2 = (1 + (s : ℂ) * w * I) * (1 - (s : ℂ) * w * I) := by
      ring_nf; rw [Complex.I_sq]; ring
    simp only [Pi.div_apply] at hL
    refine hL.congr_deriv ?_
    have num : w * I * (1 - (s : ℂ) * w * I) - (1 + (s : ℂ) * w * I) * -(w * I) =
        2 * w * I := by ring
    rw [num, e1]
    field_simp
    ring_nf
    simp only [Complex.I_sq]
    ring
  have hbd : ∀ s ∈ Set.Icc (0 : ℝ) 1, ‖w / (1 + ((s : ℂ) * w) ^ 2)‖ ≤ 64 / 3 * ‖z‖ * τ := by
    intro s hs
    have e1 : 1 + ((s : ℂ) * w) ^ 2 = (z ^ 2 + ((s : ℂ) * (τ : ℂ)) ^ 2) / z ^ 2 := by
      rw [hw]; field_simp
    have e : w / (1 + ((s : ℂ) * w) ^ 2) = (τ : ℂ) * z / (z ^ 2 + ((s : ℂ) * (τ : ℂ)) ^ 2) := by
      rw [e1, hw]
      have := hden0 s
      field_simp
    have hD := hden s
    rw [e, norm_div, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hτ,
      div_le_iff₀ (by linarith)]
    calc τ * ‖z‖ = 64 / 3 * ‖z‖ * τ * (3 / 64) := by ring
      _ ≤ 64 / 3 * ‖z‖ * τ * ‖z ^ 2 + ((s : ℂ) * (τ : ℂ)) ^ 2‖ :=
          mul_le_mul_of_nonneg_left hD (by positivity)
  have hmvt := (convex_Icc (0 : ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := fun r : ℝ => Complex.arctan ((r : ℂ) * w))
    (f' := fun s : ℝ => w / (1 + ((s : ℂ) * w) ^ 2))
    (fun s hs => (hderiv s hs.1).hasDerivWithinAt) hbd
    (Set.left_mem_Icc.mpr zero_le_one) (Set.right_mem_Icc.mpr zero_le_one)
  have e0 : Complex.arctan 0 = 0 := by simp [Complex.arctan]
  simp only [Complex.ofReal_one, one_mul, Complex.ofReal_zero, zero_mul, e0, sub_zero,
    norm_one, mul_one] at hmvt
  exact hmvt

/-- Whittaker and Watson 12.32, the absolute convergence of the integral for mu z at
z_T = 1/4 + iT/2 of book Part I page 73: arctan(tau / z_T) / (e^{2 pi tau} - 1) is integrable
on tau > 0. PROVED: |arctan(tau / z_T)| is at most a constant times tau, by the mean value
bound as in `SPLIT_S1_binet_J_line.arctan_line_bound`, which gives the constant 3 for T at
least 1, and tau / (e^{2 pi tau} - 1) is integrable. -/
theorem binet_mu_line_integrable (T : ℝ) :
    Integrable (fun τ : ℝ => Complex.arctan ((τ : ℂ) / (1 / 4 + ((T / 2 : ℝ) : ℂ) * I)) /
        ((Real.exp (2 * Real.pi * τ) : ℂ) - 1)) (volume.restrict (Ioi (0 : ℝ))) := by
  have hm : Measurable (fun τ : ℝ =>
      Complex.arctan ((τ : ℂ) / (1 / 4 + ((T / 2 : ℝ) : ℂ) * I)) /
        ((Real.exp (2 * Real.pi * τ) : ℂ) - 1)) := by
    unfold Complex.arctan
    have := Complex.measurable_log
    fun_prop
  set C : ℝ := 64 / 3 * ‖(1 / 4 + ((T / 2 : ℝ) : ℂ) * I)‖ with hC
  have hC0 : 0 ≤ C := by positivity
  refine (LeanLab.HelfgottMajor.SPLIT_S1_binet_J_line.planck_integrable.const_mul (C / 3)).mono'
    hm.aestronglyMeasurable ?_
  rw [ae_restrict_iff' measurableSet_Ioi]
  refine Eventually.of_forall (fun τ hτ => ?_)
  have hτ0 : (0 : ℝ) < τ := hτ
  have hE := LeanLab.HelfgottMajor.SPLIT_S1_binet_J_line.exp_sub_one_pos' hτ0
  have hEc : ((Real.exp (2 * Real.pi * τ) : ℂ) - 1) =
      ((Real.exp (2 * Real.pi * τ) - 1 : ℝ) : ℂ) := by push_cast; ring
  rw [hEc, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hE]
  have hb := arctan_path_bound T hτ0
  calc ‖Complex.arctan ((τ : ℂ) / (1 / 4 + ((T / 2 : ℝ) : ℂ) * I))‖ /
        (Real.exp (2 * Real.pi * τ) - 1) ≤ C * τ / (Real.exp (2 * Real.pi * τ) - 1) :=
        div_le_div_of_nonneg_right hb hE.le
    _ = C / 3 * (3 * τ / (Real.exp (2 * Real.pi * τ) - 1)) := by ring

/-- Whittaker and Watson 12.32, Binet's second formula for mu, along z of t = 1/4 + it/2
of book Part I page 73: the integral from 0 to T of Re J z of t, J z the integral over tau > 0
of tau / ((tau^2 + z^2)(e^{2 pi tau} - 1)), equals minus Im of
mu z_T = 2 times the integral over tau > 0 of arctan(tau / z_T) / (e^{2 pi tau} - 1).
PROVED, burst-20261129 S1 step theta-limit-split-p3, formerly a HARD LEAF: Fubini,
`binet_J_line_fubini`, then the FTC for t maps to arctan(tau / z of t), `binet_J_line_inner`,
with t derivative -(i/2) tau / (tau^2 + z^2) and the value arctan(4 tau) at t = 0 real, and
`binet_mu_line_integrable`. mpmath: both sides are 0.0083309035521873411217 at T = 20. -/
theorem binet_J_line_arctan (T : ℝ) :
    ∫ t in (0 : ℝ)..T,
      (∫ τ in Ioi (0 : ℝ), (τ : ℂ) / (((τ : ℂ) ^ 2 + (1 / 4 + ((t / 2 : ℝ) : ℂ) * I) ^ 2) *
        ((Real.exp (2 * Real.pi * τ) : ℂ) - 1))).re =
    -(2 * ∫ τ in Ioi (0 : ℝ), Complex.arctan ((τ : ℂ) / (1 / 4 + ((T / 2 : ℝ) : ℂ) * I)) /
        ((Real.exp (2 * Real.pi * τ) : ℂ) - 1)).im := by
  rw [binet_J_line_fubini T,
    setIntegral_congr_fun measurableSet_Ioi (fun τ hτ => binet_J_line_inner T τ hτ),
    integral_const_mul]
  have him := Complex.imCLM.integral_comp_comm (binet_mu_line_integrable T)
  simp only [Complex.imCLM_apply] at him
  rw [him, Complex.mul_im]
  simp


/-- Twin of `SPLIT_S1_theta_limit.binet_J_line_limit`, PROVED from `binet_J_line_arctan` and
`binet_mu_line_limit`. -/
theorem binet_J_line_limit_of : Tendsto (fun T : ℝ => ∫ t in (0 : ℝ)..T,
    (∫ τ in Ioi (0 : ℝ), (τ : ℂ) / (((τ : ℂ) ^ 2 + (1 / 4 + ((t / 2 : ℝ) : ℂ) * I) ^ 2) *
      ((Real.exp (2 * Real.pi * τ) : ℂ) - 1))).re) atTop (𝓝 0) := by
  have h := ((Complex.continuous_im.tendsto _).comp (binet_mu_line_limit.const_mul 2)).neg
  simp only [mul_zero, Complex.zero_im, neg_zero] at h
  refine h.congr (fun T => ?_)
  exact (binet_J_line_arctan T).symm

example : type_of% @binet_J_line_limit_of =
    type_of% @LeanLab.HelfgottMajor.SPLIT_S1_theta_limit.binet_J_line_limit := rfl

end LeanLab.HelfgottMajor.SPLIT_S1_binet_J_line
