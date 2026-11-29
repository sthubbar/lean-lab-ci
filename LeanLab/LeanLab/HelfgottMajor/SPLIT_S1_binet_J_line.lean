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

One LEAF:
* `binet_J_line_arctan`, HARD: the integral from 0 to T of the real part of J along
  z of t = 1/4 + it/2 is minus Im of mu z_T, by Fubini and d/dt arctan(tau/z of t) =
  -(i/2) tau/(tau^2 + z^2), with arctan(4 tau) real at t = 0.
`arctan_line_bound`, |arctan(tau / z_T)| at most 3 tau for T at least 1, is PROVED by the mean
value bound, and `binet_mu_line_limit`, mu z_T over 2 tends to 0, is PROVED from it by dominated
convergence.

`binet_J_line_limit_of`, the twin of `SPLIT_S1_theta_limit.binet_J_line_limit`, is PROVED
from the LEAF and `binet_mu_line_limit`. mpmath at 20 digits: both sides of `binet_J_line_arctan` agree to all digits at
T = 5, 0.0331785, and at T = 20, 0.0083309.

AI wrote this Lean code. Binary Goldbach is open.
-/

namespace LeanLab.HelfgottMajor.SPLIT_S1_binet_J_line
open Complex Filter Topology MeasureTheory Set

/-- LEAF: Whittaker and Watson 12.32, Binet's second formula for mu, along z of t = 1/4 + it/2
of book Part I page 73: the integral from 0 to T of Re J z of t, J z the integral over tau > 0
of tau / ((tau^2 + z^2)(e^{2 pi tau} - 1)), equals minus Im of
mu z_T = 2 times the integral over tau > 0 of arctan(tau / z_T) / (e^{2 pi tau} - 1).
Class HARD: Fubini, then the FTC for t maps to arctan(tau / z of t), with t derivative
-(i/2) tau / (tau^2 + z^2); the value at t = 0, arctan(4 tau), is real.
mpmath: both sides are 0.0083309035521873411217 at T = 20. -/
theorem binet_J_line_arctan (T : ℝ) :
    ∫ t in (0 : ℝ)..T,
      (∫ τ in Ioi (0 : ℝ), (τ : ℂ) / (((τ : ℂ) ^ 2 + (1 / 4 + ((t / 2 : ℝ) : ℂ) * I) ^ 2) *
        ((Real.exp (2 * Real.pi * τ) : ℂ) - 1))).re =
    -(2 * ∫ τ in Ioi (0 : ℝ), Complex.arctan ((τ : ℂ) / (1 / 4 + ((T / 2 : ℝ) : ℂ) * I)) /
        ((Real.exp (2 * Real.pi * τ) : ℂ) - 1)).im := by
  sorry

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
