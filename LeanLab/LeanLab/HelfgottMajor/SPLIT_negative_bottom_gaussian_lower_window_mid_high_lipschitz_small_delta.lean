import LeanLab.HelfgottMajor.SPLIT_negative_bottom_gaussian_lower_window_mid_high_main_term_norm_lipschitz
import LeanLab.HelfgottMajor.GaussianMellinLogDeriv

/-!
Split of `negative_bottom_gaussian_lower_window_mid_high_lipschitz_small_delta` in
`LeanLab.HelfgottMajor.SPLIT_negative_bottom_gaussian_lower_window_mid_high_lipschitz`, by the mean
value theorem on the window.

Source: P0014 Helfgott, Major arcs for Goldbach's problem, arXiv 1305.2897v4, page 43, proof of
display 4.43. The derivative of the Mellin transform in `s` is the Mellin transform of the logarithm
times the twisted Gaussian, the standard differentiation under the integral, in Mathlib as
`mellin_hasDerivAt_of_isBigO_rpow`. On the critical line the ordinate derivative is `i` times it.

The differentiation step is proved in `GaussianMellinLogDeriv`. One leaf: the bound of the log weighted
transform by 24 times the reference norm on the window for `|δ| ≤ 100`. Numerically, mpmath with
the parabolic cylinder closed form, the bound holds with 6.16 in place of 24. The assembly is the
mean value theorem `Convex.norm_image_sub_le_of_norm_hasDerivWithin_le`.

The leaf is OPEN. AI wrote this Lean code. Binary Goldbach is open.
-/

namespace LeanLab.HelfgottMajor.Decomp431a
open Real LeanLab.HelfgottArcs Decomp269a Decomp269b Decomp389b

open MeasureTheory Set Filter Topology in
set_option maxHeartbeats 1000000 in
private theorem nbglw_mellin_gamma_m4v9 {δ : ℝ} (hδ : 1 ≤ |δ|) (t : ℝ) : let σ : ℝ := if 0 ≤ δ then 1 else -1; let W : ℝ := 2 * Real.pi * |δ|; let s : ℂ := (1 / 2 : ℂ) + (t : ℝ) * Complex.I; mellin (fun u : ℝ => (Real.exp (-u ^ 2 / 2) : ℂ) * Complex.exp (2 * Real.pi * Complex.I * (((δ * u : ℝ)) : ℂ))) s = W⁻¹ • (((1 + (((1 : ℝ) * σ : ℝ) : ℂ) * Complex.I) ^ s * (W : ℂ) ^ (1 - s)) * (∫ v : ℝ in Set.Ioi (0 : ℝ), (v : ℂ) ^ (s - 1) * Complex.exp (-((1 - (σ : ℂ) * Complex.I) * (v : ℂ))) * Complex.exp (-Complex.I * ↑(σ * (v / W) ^ 2)))) ∧
    (∫ v : ℝ in Set.Ioi (0 : ℝ), (v : ℂ) ^ (s - 1) * Complex.exp (-((1 - (σ : ℂ) * Complex.I) * (v : ℂ))) =
      (1 + (((1 : ℝ) * σ : ℝ) : ℂ) * Complex.I) ^ s * ((1 / 2 : ℂ) ^ s * Complex.Gamma s)) := by
  intro σ W s
  let rayWeight (σ τ : ℝ) : ℂ := 1 + ((τ * σ : ℝ) : ℂ) * Complex.I
  let rayExp (z₀ : ℂ) (α σ τ r : ℝ) : ℂ := -((α : ℂ) * rayWeight σ τ ^ 2 * (r : ℂ) ^ 2) - z₀ * rayWeight σ τ * (r : ℂ)
  let rayIntegrand (s z₀ : ℂ) (α σ τ r : ℝ) : ℂ := rayWeight σ τ ^ s * (r : ℂ) ^ (s - 1) * Complex.exp (rayExp z₀ α σ τ r)
  let rayPrim (s z₀ : ℂ) (α σ τ r : ℝ) : ℂ := rayWeight σ τ ^ s * (r : ℂ) ^ s * Complex.exp (rayExp z₀ α σ τ r)
  let J_int (σ W : ℝ) (s : ℂ) : ℂ := ∫ v : ℝ in Ioi 0, (v : ℂ) ^ (s - 1) * Complex.exp (-((1 - (σ : ℂ) * Complex.I) * (v : ℂ))) * Complex.exp (-Complex.I * ↑(σ * (v / W) ^ 2))
  let J_inf (σ : ℝ) (s : ℂ) : ℂ := ∫ v : ℝ in Ioi 0, (v : ℂ) ^ (s - 1) * Complex.exp (-((1 - (σ : ℂ) * Complex.I) * (v : ℂ)))
  have integrableOn_rpow_mul_exp_neg_mul_Ioi {a c : ℝ} (ha : 0 < a) (hc : 0 < c) : IntegrableOn (fun r : ℝ => r ^ (a - 1) * Real.exp (-(c * r))) (Ioi 0) := by
    have h0 := Real.GammaIntegral_convergent ha
    have h1 : IntegrableOn (fun r : ℝ => Real.exp (-(c * r)) * (c * r) ^ (a - 1)) (Ioi 0) := by
      have := (integrableOn_Ioi_comp_mul_left_iff (fun u : ℝ => Real.exp (-u) * u ^ (a - 1)) 0 hc).mpr
        (by simpa [mul_zero] using h0)
      simpa [Function.comp] using this
    have h2 : IntegrableOn (fun r : ℝ => c ^ (1 - a) * (Real.exp (-(c * r)) * (c * r) ^ (a - 1))) (Ioi 0) :=
      h1.const_mul _
    refine IntegrableOn.congr_fun h2 (fun r hr => ?_) measurableSet_Ioi
    have hr0 : 0 < r := hr
    rw [Real.mul_rpow hc.le hr0.le]
    have hc_pow : c ^ (1 - a) * c ^ (a - 1) = 1 := by
      rw [← Real.rpow_add hc]
      norm_num
    calc
      c ^ (1 - a) * (Real.exp (-(c * r)) * (c ^ (a - 1) * r ^ (a - 1)))
          = (c ^ (1 - a) * c ^ (a - 1)) * (r ^ (a - 1) * Real.exp (-(c * r))) := by ring
      _ = r ^ (a - 1) * Real.exp (-(c * r)) := by rw [hc_pow, one_mul]
  have exp_neg_mul_sq_le (α r : ℝ) (_hα : 0 ≤ α) : Real.exp (-(α * r ^ 2)) ≤ Real.exp (α / 4) * Real.exp (-(α * r)) := by
    rw [← Real.exp_add]
    apply Real.exp_le_exp.mpr
    have hsq : 0 ≤ (r - 1 / 2) ^ 2 := sq_nonneg (r - 1 / 2)
    nlinarith
  have rayWeight_mem_slitPlane (σ τ : ℝ) : rayWeight σ τ ∈ Complex.slitPlane := by
    rw [Complex.mem_slitPlane_iff]
    left
    simp [rayWeight]
  have rayWeight_ne_zero (σ τ : ℝ) : rayWeight σ τ ≠ 0 :=
    Complex.slitPlane_ne_zero (rayWeight_mem_slitPlane σ τ)
  have norm_rayWeight_sq (σ τ : ℝ) (hσ : σ ^ 2 = 1) : ‖rayWeight σ τ‖ ^ 2 = 1 + τ ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp [rayWeight]
    linear_combination τ ^ 2 * hσ
  have norm_rayWeight_le_two (σ τ : ℝ) (hσ : σ ^ 2 = 1) (hτ0 : -1 ≤ τ) (hτ1 : τ ≤ 1) : ‖rayWeight σ τ‖ ≤ 2 := by
    have hnorm_sq := norm_rayWeight_sq σ τ hσ
    nlinarith [norm_nonneg (rayWeight σ τ), hnorm_sq, sq_nonneg τ, hτ0, hτ1]
  have norm_rayWeight_ge_one (σ τ : ℝ) : 1 ≤ ‖rayWeight σ τ‖ := by
    have hre : (rayWeight σ τ).re = 1 := by simp [rayWeight]
    linarith [Complex.re_le_norm (rayWeight σ τ)]
  have norm_rayWeight_cpow_le {s : ℂ} (hre : s.re = 1 / 2) (σ τ : ℝ) (hσ : σ ^ 2 = 1) (hτ0 : -1 ≤ τ) (hτ1 : τ ≤ 1) : ‖rayWeight σ τ ^ s‖ ≤ 2 * Real.exp (|s.im| * Real.pi) := by
    rw [Complex.norm_cpow_of_ne_zero (rayWeight_ne_zero σ τ) s, hre]
    have hnorm_le := norm_rayWeight_le_two σ τ hσ hτ0 hτ1
    have hrpow_le : ‖rayWeight σ τ‖ ^ (1 / 2 : ℝ) ≤ 2 := by
      have h1 : ‖rayWeight σ τ‖ ^ (1 / 2 : ℝ) ≤ (4 : ℝ) ^ (1 / 2 : ℝ) :=
        Real.rpow_le_rpow (norm_nonneg _) (by linarith) (by norm_num)
      have h4 : (4 : ℝ) ^ (1 / 2 : ℝ) = 2 := by
        rw [show (4 : ℝ) = 2 ^ (2 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]
        norm_num
      linarith
    have harg : -((rayWeight σ τ).arg * s.im) ≤ |s.im| * Real.pi := by
      have harg_abs : |(rayWeight σ τ).arg| ≤ Real.pi := Complex.abs_arg_le_pi _
      have hmul : |(rayWeight σ τ).arg * s.im| ≤ |s.im| * Real.pi := by
        rw [abs_mul, mul_comm]
        exact mul_le_mul_of_nonneg_left harg_abs (abs_nonneg _)
      exact le_trans (neg_le_abs _) hmul
    rw [div_eq_mul_inv, ← Real.exp_neg]
    exact mul_le_mul hrpow_le (Real.exp_le_exp.mpr harg) (Real.exp_nonneg _) (by norm_num)
  have rayExp_re (z₀ : ℂ) (α σ τ r : ℝ) (hσ : σ ^ 2 = 1) : (rayExp z₀ α σ τ r).re = -(α * (1 - τ ^ 2) * r ^ 2) - (z₀.re - τ * σ * z₀.im) * r := by
    simp only [rayExp, rayWeight, sq]
    simp
    linear_combination α * r ^ 2 * τ ^ 2 * hσ
  have norm_rayIntegrand_eq {s z₀ : ℂ} (hre : s.re = 1 / 2) (α σ τ : ℝ) (hσ : σ ^ 2 = 1) {r : ℝ} (hr : 0 < r) : ‖rayIntegrand s z₀ α σ τ r‖ = ‖rayWeight σ τ ^ s‖ * r ^ (-(1 / 2 : ℝ)) * Real.exp (-(α * (1 - τ ^ 2) * r ^ 2) - (z₀.re - τ * σ * z₀.im) * r) := by
    simp only [rayIntegrand, norm_mul, Complex.norm_exp, rayExp_re z₀ α σ τ r hσ]
    rw [Complex.norm_cpow_eq_rpow_re_of_pos hr]
    have hs1 : (s - 1).re = -(1 / 2 : ℝ) := by simp [hre]; norm_num
    rw [hs1]
  have norm_rayPrim_eq {s z₀ : ℂ} (hre : s.re = 1 / 2) (α σ τ : ℝ) (hσ : σ ^ 2 = 1) {r : ℝ} (hr : 0 < r) : ‖rayPrim s z₀ α σ τ r‖ = ‖rayWeight σ τ ^ s‖ * r ^ (1 / 2 : ℝ) * Real.exp (-(α * (1 - τ ^ 2) * r ^ 2) - (z₀.re - τ * σ * z₀.im) * r) := by
    simp only [rayPrim, norm_mul, Complex.norm_exp, rayExp_re z₀ α σ τ r hσ]
    rw [Complex.norm_cpow_eq_rpow_re_of_pos hr, hre]
  have hasDerivAt_rayWeight (σ τ : ℝ) : HasDerivAt (fun u : ℝ => rayWeight σ u) ((σ : ℂ) * Complex.I) τ := by
    unfold rayWeight
    have h1 : HasDerivAt (fun u : ℝ => ((u * σ : ℝ) : ℂ)) (σ : ℂ) τ := by
      have := (hasDerivAt_id τ).mul_const σ
      simpa using this.ofReal_comp
    simpa using (h1.mul_const Complex.I).const_add (1 : ℂ)
  have hasDerivAt_rayIntegrand_tau (s z₀ : ℂ) (α σ τ : ℝ) {r : ℝ} (_hr : 0 < r) : HasDerivAt (fun u : ℝ => rayIntegrand s z₀ α σ u r) (((σ : ℂ) * Complex.I / rayWeight σ τ) * ((s - 2 * (α : ℂ) * rayWeight σ τ ^ 2 * (r : ℂ) ^ 2 - z₀ * rayWeight σ τ * (r : ℂ)) * rayIntegrand s z₀ α σ τ r)) τ := by
    have hw := hasDerivAt_rayWeight σ τ
    have hws : HasDerivAt (fun u : ℝ => rayWeight σ u ^ s) (s * rayWeight σ τ ^ (s - 1) * ((σ : ℂ) * Complex.I)) τ :=
      (Complex.hasStrictDerivAt_cpow_const (rayWeight_mem_slitPlane σ τ)).hasDerivAt.comp τ hw
    have hw2 : HasDerivAt (fun u : ℝ => rayWeight σ u ^ 2) (2 * rayWeight σ τ * ((σ : ℂ) * Complex.I)) τ := by
      simpa [sq] using (hw.fun_mul hw).congr_deriv (by ring)
    have hexp_arg : HasDerivAt (fun u : ℝ => rayExp z₀ α σ u r) (-((α : ℂ) * (2 * rayWeight σ τ * ((σ : ℂ) * Complex.I)) * (r : ℂ) ^ 2) - z₀ * ((σ : ℂ) * Complex.I) * (r : ℂ)) τ := by
      unfold rayExp
      exact ((hw2.const_mul (α : ℂ)).mul_const ((r : ℂ) ^ 2)).neg.sub
        ((hw.const_mul z₀).mul_const (r : ℂ))
    have hexp := hexp_arg.cexp
    have hprod := (hws.mul_const ((r : ℂ) ^ (s - 1))).mul hexp
    refine hprod.congr_deriv ?_
    have hw_ne := rayWeight_ne_zero σ τ
    have hws_split : rayWeight σ τ ^ s = rayWeight σ τ ^ (s - 1) * rayWeight σ τ := by
      symm
      calc
        rayWeight σ τ ^ (s - 1) * rayWeight σ τ
            = rayWeight σ τ ^ (s - 1) * rayWeight σ τ ^ (1 : ℂ) := by rw [Complex.cpow_one]
        _ = rayWeight σ τ ^ s := by
            rw [← Complex.cpow_add _ _ hw_ne]
            congr 1; ring
    unfold rayIntegrand
    rw [div_eq_mul_inv]
    calc
      s * rayWeight σ τ ^ (s - 1) * (↑σ * Complex.I) * ↑r ^ (s - 1) * Complex.exp (rayExp z₀ α σ τ r) +
          rayWeight σ τ ^ s * ↑r ^ (s - 1) *
            (Complex.exp (rayExp z₀ α σ τ r) *
              (-(↑α * (2 * rayWeight σ τ * (↑σ * Complex.I)) * ↑r ^ 2) - z₀ * (↑σ * Complex.I) * ↑r))
        = (↑σ * Complex.I * (rayWeight σ τ)⁻¹) *
            ((s * (rayWeight σ τ ^ (s - 1) * rayWeight σ τ) -
              (2 * ↑α * rayWeight σ τ ^ 2 * ↑r ^ 2 + z₀ * rayWeight σ τ * ↑r) * rayWeight σ τ ^ s) *
              ↑r ^ (s - 1) * Complex.exp (rayExp z₀ α σ τ r)) := by
          field_simp [hw_ne]
          ring
      _ = ↑σ * Complex.I * (rayWeight σ τ)⁻¹ *
            ((s - 2 * ↑α * rayWeight σ τ ^ 2 * ↑r ^ 2 - z₀ * rayWeight σ τ * ↑r) *
              (rayWeight σ τ ^ s * ↑r ^ (s - 1) * Complex.exp (rayExp z₀ α σ τ r))) := by
          rw [← hws_split]
          ring
  have hasDerivAt_rayPrim_r (s z₀ : ℂ) (hs : s ≠ 0) (α σ τ : ℝ) {r : ℝ} (hr : 0 < r) : HasDerivAt (fun u : ℝ => rayPrim s z₀ α σ τ u) ((s - 2 * (α : ℂ) * rayWeight σ τ ^ 2 * (r : ℂ) ^ 2 - z₀ * rayWeight σ τ * (r : ℂ)) * rayIntegrand s z₀ α σ τ r) r := by
    have hrs : HasDerivAt (fun u : ℝ => (u : ℂ) ^ s) (s * (r : ℂ) ^ (s - 1)) r :=
      hasDerivAt_ofReal_cpow_const hr.ne' hs
    have hr1 : HasDerivAt (fun u : ℝ => (u : ℂ)) 1 r := by
      simpa using (hasDerivAt_id r).ofReal_comp
    have hr2 : HasDerivAt (fun u : ℝ => (u : ℂ) ^ 2) (2 * (r : ℂ)) r := by
      simpa [sq] using (hr1.fun_mul hr1).congr_deriv (by ring)
    have hexp_arg : HasDerivAt (fun u : ℝ => rayExp z₀ α σ τ u) (-((α : ℂ) * rayWeight σ τ ^ 2 * (2 * (r : ℂ))) - z₀ * rayWeight σ τ * 1) r := by
      unfold rayExp
      exact (hr2.const_mul ((α : ℂ) * rayWeight σ τ ^ 2)).neg.sub
        (hr1.const_mul (z₀ * rayWeight σ τ))
    have hexp := hexp_arg.cexp
    have hprod := (hrs.const_mul (rayWeight σ τ ^ s)).mul hexp
    refine hprod.congr_deriv ?_
    have hr_ne : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
    have hrs_split : (r : ℂ) ^ s = (r : ℂ) ^ (s - 1) * (r : ℂ) := by
      symm
      calc
        (r : ℂ) ^ (s - 1) * (r : ℂ) = (r : ℂ) ^ (s - 1) * (r : ℂ) ^ (1 : ℂ) := by rw [Complex.cpow_one]
        _ = (r : ℂ) ^ s := by
            rw [← Complex.cpow_add _ _ hr_ne]
            congr 1; ring
    unfold rayIntegrand
    rw [hrs_split]
    ring
  have ray_rotation_eq {s z₀ : ℂ} (hre : s.re = 1 / 2) {α σ : ℝ} (hα : 0 ≤ α) (hσ : σ ^ 2 = 1) (hz_re : 0 ≤ z₀.re) (hW : 0 < -σ * z₀.im) (h0_decay : 0 < α ∨ 0 < z₀.re) : ∫ r : ℝ in Ioi 0, rayIntegrand s z₀ α σ 0 r = ∫ r : ℝ in Ioi 0, rayIntegrand s z₀ α σ 1 r := by
    let W := -σ * z₀.im
    let H : ℝ → ℂ := fun τ => ∫ r : ℝ in Ioi 0, rayIntegrand s z₀ α σ τ r
    let Cw : ℝ := 2 * Real.exp (|s.im| * Real.pi)
    have hCw_pos : 0 < Cw := by dsimp [Cw]; positivity
    have hs_ne : s ≠ 0 := by
      intro h; rw [h] at hre; norm_num at hre
    have hlin : ∀ τ : ℝ, z₀.re - τ * σ * z₀.im = z₀.re + τ * W := by
      intro τ; dsimp [W]; ring
    have hmeas : ∀ τ : ℝ, AEStronglyMeasurable (fun r : ℝ => rayIntegrand s z₀ α σ τ r) (volume.restrict (Ioi 0)) := by
      intro τ
      refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi
      refine ContinuousOn.mul (ContinuousOn.mul continuousOn_const ?_) ?_
      · intro r hr
        exact (Complex.continuousAt_ofReal_cpow_const _ _ (Or.inr (ne_of_gt hr))).continuousWithinAt
      · refine Continuous.continuousOn ?_
        unfold rayExp
        fun_prop
    have hderiv_zero : ∀ τ₀ ∈ Ioo (0 : ℝ) 1, HasDerivAt H 0 τ₀ := by
      intro τ₀ hτ₀
      let ε := τ₀ / 2
      have hε : 0 < ε := by dsimp [ε]; linarith [hτ₀.1]
      have hnhds : Ioo ε 1 ∈ 𝓝 τ₀ := Ioo_mem_nhds (by dsimp [ε]; linarith [hτ₀.1]) hτ₀.2
      let c := ε * W
      have hc : 0 < c := mul_pos hε hW
      let F' : ℝ → ℝ → ℂ := fun τ r => ((σ : ℂ) * Complex.I / rayWeight σ τ) * ((s - 2 * (α : ℂ) * rayWeight σ τ ^ 2 * (r : ℂ) ^ 2 - z₀ * rayWeight σ τ * (r : ℂ)) * rayIntegrand s z₀ α σ τ r)
      let bound : ℝ → ℝ := fun r => 2 * Cw * (‖s‖ * r ^ (1 / 2 - 1 : ℝ) + 8 * α * r ^ (5 / 2 - 1 : ℝ) + 2 * ‖z₀‖ * r ^ (3 / 2 - 1 : ℝ)) * Real.exp (-(c * r))
      have hbound_int : IntegrableOn bound (Ioi 0) := by
        have i1 : IntegrableOn (fun x => 2 * Cw * ‖s‖ * (x ^ (1 / 2 - 1 : ℝ) * Real.exp (-(c * x)))) (Ioi 0) :=
          (integrableOn_rpow_mul_exp_neg_mul_Ioi (by norm_num : (0 : ℝ) < 1 / 2) hc).const_mul _
        have i2 : IntegrableOn (fun x => 2 * Cw * (8 * α) * (x ^ (5 / 2 - 1 : ℝ) * Real.exp (-(c * x)))) (Ioi 0) :=
          (integrableOn_rpow_mul_exp_neg_mul_Ioi (by norm_num : (0 : ℝ) < 5 / 2) hc).const_mul _
        have i3 : IntegrableOn (fun x => 2 * Cw * (2 * ‖z₀‖) * (x ^ (3 / 2 - 1 : ℝ) * Real.exp (-(c * x)))) (Ioi 0) :=
          (integrableOn_rpow_mul_exp_neg_mul_Ioi (by norm_num : (0 : ℝ) < 3 / 2) hc).const_mul _
        refine IntegrableOn.congr_fun ((i1.add i2).add i3) (fun r _ => ?_) measurableSet_Ioi
        dsimp [bound]; ring
      have hF_int : IntegrableOn (fun r : ℝ => rayIntegrand s z₀ α σ τ₀ r) (Ioi 0) := by
        refine (integrableOn_rpow_mul_exp_neg_mul_Ioi (by norm_num : (0 : ℝ) < 1 / 2) hc |>.const_mul Cw).mono'
          (hmeas τ₀) ?_
        rw [ae_restrict_iff' measurableSet_Ioi]
        filter_upwards with r hr
        have hr0 : 0 < r := hr
        rw [norm_rayIntegrand_eq hre α σ τ₀ hσ hr0, hlin τ₀]
        have hw_le : ‖rayWeight σ τ₀ ^ s‖ ≤ Cw :=
          norm_rayWeight_cpow_le hre σ τ₀ hσ (by linarith [hτ₀.1]) hτ₀.2.le
        have hexp_le : Real.exp (-(α * (1 - τ₀ ^ 2) * r ^ 2) - (z₀.re + τ₀ * W) * r) ≤ Real.exp (-(c * r)) := by
          apply Real.exp_le_exp.mpr
          have h1mt : 0 ≤ 1 - τ₀ ^ 2 := by nlinarith [hτ₀.1, hτ₀.2]
          have h1 : 0 ≤ α * (1 - τ₀ ^ 2) * r ^ 2 := by positivity
          have h2 : c ≤ z₀.re + τ₀ * W := by dsimp [c, ε]; nlinarith [hτ₀.1, hW, hz_re]
          have h3 : c * r ≤ (z₀.re + τ₀ * W) * r := mul_le_mul_of_nonneg_right h2 hr0.le
          linarith
        have hr_eq : r ^ (-(1 / 2 : ℝ)) = r ^ (1 / 2 - 1 : ℝ) := by norm_num
        rw [hr_eq]
        have hrp_nn : 0 ≤ r ^ (1 / 2 - 1 : ℝ) := Real.rpow_nonneg hr0.le _
        have h_step1 : ‖rayWeight σ τ₀ ^ s‖ * r ^ (1 / 2 - 1 : ℝ) ≤ Cw * r ^ (1 / 2 - 1 : ℝ) :=
          mul_le_mul_of_nonneg_right hw_le hrp_nn
        calc
          ‖rayWeight σ τ₀ ^ s‖ * r ^ (1 / 2 - 1 : ℝ) *
              Real.exp (-(α * (1 - τ₀ ^ 2) * r ^ 2) - (z₀.re + τ₀ * W) * r)
            ≤ (Cw * r ^ (1 / 2 - 1 : ℝ)) * Real.exp (-(c * r)) :=
              mul_le_mul h_step1 hexp_le (Real.exp_nonneg _) (mul_nonneg hCw_pos.le hrp_nn)
          _ = Cw * (r ^ (1 / 2 - 1 : ℝ) * Real.exp (-(c * r))) := by ring
      have hF'_meas : AEStronglyMeasurable (F' τ₀) (volume.restrict (Ioi 0)) := by
        refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi
        dsimp [F']
        refine ContinuousOn.mul continuousOn_const (ContinuousOn.mul ?_ ?_)
        · refine Continuous.continuousOn ?_; fun_prop
        · refine ContinuousOn.mul (ContinuousOn.mul continuousOn_const ?_) ?_
          · intro r hr
            exact (Complex.continuousAt_ofReal_cpow_const _ _ (Or.inr (ne_of_gt hr))).continuousWithinAt
          · refine Continuous.continuousOn ?_; unfold rayExp; fun_prop
      have hdom : ∀ᵐ r ∂volume.restrict (Ioi 0), ∀ τ ∈ Ioo ε 1, ‖F' τ r‖ ≤ bound r := by
        rw [ae_restrict_iff' measurableSet_Ioi]
        filter_upwards with r hr τ hτ
        have hr0 : 0 < r := hr
        have hτ0 : 0 < τ := lt_trans hε hτ.1
        dsimp only [F']
        rw [norm_mul, norm_mul, norm_div]
        have h_pref : ‖(σ : ℂ) * Complex.I‖ / ‖rayWeight σ τ‖ ≤ 2 := by
          have hσ_norm : ‖(σ : ℂ) * Complex.I‖ = 1 := by
            rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]
            exact sq_eq_one_iff.mp hσ |>.elim (fun h => by simp [h]) (fun h => by simp [h])
          have hw_ge := norm_rayWeight_ge_one σ τ
          rw [hσ_norm]
          exact le_trans (div_le_one_of_le₀ hw_ge (by positivity)) (by norm_num)
        have hw_le2 : ‖rayWeight σ τ‖ ≤ 2 := norm_rayWeight_le_two σ τ hσ (by linarith) hτ.2.le
        have h_poly : ‖s - 2 * (α : ℂ) * rayWeight σ τ ^ 2 * (r : ℂ) ^ 2 - z₀ * rayWeight σ τ * (r : ℂ)‖ ≤ ‖s‖ + 8 * α * r ^ 2 + 2 * ‖z₀‖ * r := by
          have hw_sq4 : ‖rayWeight σ τ‖ ^ 2 ≤ 4 := by nlinarith [hw_le2, norm_nonneg (rayWeight σ τ)]
          have hp1 : 2 * α * ‖rayWeight σ τ‖ ^ 2 * r ^ 2 ≤ 8 * α * r ^ 2 := by
            have : 2 * α * ‖rayWeight σ τ‖ ^ 2 ≤ 8 * α := by nlinarith [hα, hw_sq4]
            exact mul_le_mul_of_nonneg_right this (sq_nonneg r)
          have hp2 : ‖z₀‖ * ‖rayWeight σ τ‖ * r ≤ 2 * ‖z₀‖ * r := by
            have : ‖z₀‖ * ‖rayWeight σ τ‖ ≤ 2 * ‖z₀‖ := by nlinarith [hw_le2, norm_nonneg z₀]
            exact mul_le_mul_of_nonneg_right this hr0.le
          calc
            ‖s - 2 * (α : ℂ) * rayWeight σ τ ^ 2 * (r : ℂ) ^ 2 - z₀ * rayWeight σ τ * (r : ℂ)‖
              ≤ ‖s - 2 * (α : ℂ) * rayWeight σ τ ^ 2 * (r : ℂ) ^ 2‖ + ‖z₀ * rayWeight σ τ * (r : ℂ)‖ := norm_sub_le _ _
            _ ≤ ‖s‖ + ‖2 * (α : ℂ) * rayWeight σ τ ^ 2 * (r : ℂ) ^ 2‖ + ‖z₀ * rayWeight σ τ * (r : ℂ)‖ := by
                gcongr; exact norm_sub_le _ _
            _ = ‖s‖ + 2 * α * ‖rayWeight σ τ‖ ^ 2 * r ^ 2 + ‖z₀‖ * ‖rayWeight σ τ‖ * r := by
                simp only [norm_mul, norm_pow, Complex.norm_ofNat, Complex.norm_real, Real.norm_eq_abs,
                  abs_of_nonneg hα, abs_of_pos hr0]
            _ ≤ ‖s‖ + 8 * α * r ^ 2 + 2 * ‖z₀‖ * r := by linarith
        rw [norm_rayIntegrand_eq hre α σ τ hσ hr0, hlin τ]
        have hws_le : ‖rayWeight σ τ ^ s‖ ≤ Cw := norm_rayWeight_cpow_le hre σ τ hσ (by linarith) hτ.2.le
        have hexp_le : Real.exp (-(α * (1 - τ ^ 2) * r ^ 2) - (z₀.re + τ * W) * r) ≤ Real.exp (-(c * r)) := by
          apply Real.exp_le_exp.mpr
          have h1mt : 0 ≤ 1 - τ ^ 2 := by nlinarith [hτ0, hτ.2]
          have h1 : 0 ≤ α * (1 - τ ^ 2) * r ^ 2 := by positivity
          have h2 : c ≤ z₀.re + τ * W := by dsimp [c]; nlinarith [hτ.1, hW, hz_re]
          have h3 : c * r ≤ (z₀.re + τ * W) * r := mul_le_mul_of_nonneg_right h2 hr0.le
          linarith
        have hr2 : r ^ 2 * r ^ (-(1 / 2 : ℝ)) = r ^ (5 / 2 - 1 : ℝ) := by
          rw [← Real.rpow_natCast r 2, ← Real.rpow_add hr0]; norm_num
        have hr1 : r * r ^ (-(1 / 2 : ℝ)) = r ^ (3 / 2 - 1 : ℝ) := by
          calc
            r * r ^ (-(1 / 2 : ℝ)) = r ^ (1 : ℝ) * r ^ (-(1 / 2 : ℝ)) := by rw [Real.rpow_one]
            _ = r ^ (3 / 2 - 1 : ℝ) := by rw [← Real.rpow_add hr0]; norm_num
        have hr0' : r ^ (-(1 / 2 : ℝ)) = r ^ (1 / 2 - 1 : ℝ) := by norm_num
        have h_in1 : ‖rayWeight σ τ ^ s‖ * r ^ (-(1 / 2 : ℝ)) * Real.exp (-(α * (1 - τ ^ 2) * r ^ 2) - (z₀.re + τ * W) * r) ≤ Cw * r ^ (-(1 / 2 : ℝ)) * Real.exp (-(c * r)) := by
          have hrn : 0 ≤ r ^ (-(1 / 2 : ℝ)) := Real.rpow_nonneg hr0.le _
          exact mul_le_mul (mul_le_mul_of_nonneg_right hws_le hrn) hexp_le (Real.exp_nonneg _)
            (mul_nonneg hCw_pos.le hrn)
        have h_in2 : ‖s - 2 * ↑α * rayWeight σ τ ^ 2 * ↑r ^ 2 - z₀ * rayWeight σ τ * ↑r‖ * (‖rayWeight σ τ ^ s‖ * r ^ (-(1 / 2 : ℝ)) * Real.exp (-(α * (1 - τ ^ 2) * r ^ 2) - (z₀.re + τ * W) * r)) ≤ (‖s‖ + 8 * α * r ^ 2 + 2 * ‖z₀‖ * r) * (Cw * r ^ (-(1 / 2 : ℝ)) * Real.exp (-(c * r))) :=
          mul_le_mul h_poly h_in1 (by positivity) (by positivity)
        calc
          ‖(σ : ℂ) * Complex.I‖ / ‖rayWeight σ τ‖ *
              (‖s - 2 * ↑α * rayWeight σ τ ^ 2 * ↑r ^ 2 - z₀ * rayWeight σ τ * ↑r‖ *
                (‖rayWeight σ τ ^ s‖ * r ^ (-(1 / 2 : ℝ)) *
                  Real.exp (-(α * (1 - τ ^ 2) * r ^ 2) - (z₀.re + τ * W) * r)))
            ≤ 2 * ((‖s‖ + 8 * α * r ^ 2 + 2 * ‖z₀‖ * r) * (Cw * r ^ (-(1 / 2 : ℝ)) * Real.exp (-(c * r)))) :=
              mul_le_mul h_pref h_in2 (by positivity) (by norm_num)
          _ = 2 * Cw * (‖s‖ * r ^ (-(1 / 2 : ℝ)) + 8 * α * (r ^ 2 * r ^ (-(1 / 2 : ℝ))) +
                2 * ‖z₀‖ * (r * r ^ (-(1 / 2 : ℝ)))) * Real.exp (-(c * r)) := by ring
          _ = bound r := by rw [hr2, hr1, hr0']
      have hdiff : ∀ᵐ r ∂volume.restrict (Ioi 0), ∀ τ ∈ Ioo ε 1, HasDerivAt (fun u => rayIntegrand s z₀ α σ u r) (F' τ r) τ := by
        rw [ae_restrict_iff' measurableSet_Ioi]
        filter_upwards with r hr τ _
        exact hasDerivAt_rayIntegrand_tau s z₀ α σ τ hr
      obtain ⟨hF'_int, hH_deriv⟩ := hasDerivAt_integral_of_dominated_loc_of_deriv_le
        hnhds (Eventually.of_forall hmeas) hF_int hF'_meas hdom hbound_int hdiff
      let G' : ℝ → ℂ := fun r => (s - 2 * (α : ℂ) * rayWeight σ τ₀ ^ 2 * (r : ℂ) ^ 2 - z₀ * rayWeight σ τ₀ * (r : ℂ)) * rayIntegrand s z₀ α σ τ₀ r
      have hF'_eq : ∫ r in Ioi 0, F' τ₀ r = ((σ : ℂ) * Complex.I / rayWeight σ τ₀) * ∫ r in Ioi 0, G' r := by
        dsimp [F', G']
        exact integral_const_mul _ _
      have hG'_int : IntegrableOn G' (Ioi 0) := by
        let c_pref : ℂ := (σ : ℂ) * Complex.I / rayWeight σ τ₀
        have hmul_inv : c_pref ≠ 0 := by
          refine div_ne_zero (mul_ne_zero ?_ Complex.I_ne_zero) (rayWeight_ne_zero σ τ₀)
          exact Complex.ofReal_ne_zero.mpr (by intro h0; rw [h0] at hσ; norm_num at hσ)
        have htmp : IntegrableOn (fun x => c_pref⁻¹ * F' τ₀ x) (Ioi 0) := hF'_int.const_mul _
        refine IntegrableOn.congr_fun htmp (fun r _ => ?_) measurableSet_Ioi
        change c_pref⁻¹ * (c_pref * G' r) = G' r
        exact inv_mul_cancel_left₀ hmul_inv (G' r)
      have hprim0 : rayPrim s z₀ α σ τ₀ 0 = 0 := by
        simp [rayPrim, Complex.zero_cpow hs_ne]
      have hcont0 : ContinuousWithinAt (rayPrim s z₀ α σ τ₀) (Ici 0) 0 := by
        rw [ContinuousWithinAt, hprim0]
        refine squeeze_zero_norm' (a := fun r : ℝ => Cw * r ^ (1 / 2 : ℝ)) ?_ ?_
        · filter_upwards [self_mem_nhdsWithin] with r hr
          rcases eq_or_lt_of_le (mem_Ici.mp hr) with rfl | hr0
          · simp [hprim0]
          · rw [norm_rayPrim_eq hre α σ τ₀ hσ hr0, hlin τ₀]
            have hw_le : ‖rayWeight σ τ₀ ^ s‖ ≤ Cw :=
              norm_rayWeight_cpow_le hre σ τ₀ hσ (by linarith [hτ₀.1]) hτ₀.2.le
            have hexp_le1 : Real.exp (-(α * (1 - τ₀ ^ 2) * r ^ 2) - (z₀.re + τ₀ * W) * r) ≤ 1 := by
              apply Real.exp_le_one_iff.mpr
              have h1mt : 0 ≤ 1 - τ₀ ^ 2 := by nlinarith [hτ₀.1, hτ₀.2]
              have h1 : 0 ≤ α * (1 - τ₀ ^ 2) * r ^ 2 := by positivity
              have h2 : 0 ≤ (z₀.re + τ₀ * W) * r := mul_nonneg (by nlinarith [hz_re, hτ₀.1, hW]) hr0.le
              linarith
            have hrp_nn : 0 ≤ r ^ (1 / 2 : ℝ) := Real.rpow_nonneg hr0.le _
            calc
              ‖rayWeight σ τ₀ ^ s‖ * r ^ (1 / 2 : ℝ) *
                  Real.exp (-(α * (1 - τ₀ ^ 2) * r ^ 2) - (z₀.re + τ₀ * W) * r)
                ≤ (Cw * r ^ (1 / 2 : ℝ)) * 1 :=
                  mul_le_mul (mul_le_mul_of_nonneg_right hw_le hrp_nn) hexp_le1 (Real.exp_nonneg _)
                    (mul_nonneg hCw_pos.le hrp_nn)
              _ = Cw * r ^ (1 / 2 : ℝ) := mul_one _
        · have h_rpow : Tendsto (fun r : ℝ => Cw * r ^ (1 / 2 : ℝ)) (𝓝 0) (𝓝 0) := by
            simpa using (Real.continuousAt_rpow_const 0 (1 / 2) (Or.inr (by norm_num))).tendsto.const_mul Cw
          exact h_rpow.mono_left nhdsWithin_le_nhds
      have htend_top : Tendsto (rayPrim s z₀ α σ τ₀) atTop (𝓝 0) := by
        refine squeeze_zero_norm' (a := fun r : ℝ => Cw * (r ^ (1 / 2 : ℝ) * Real.exp (-(c * r)))) ?_ ?_
        · filter_upwards [Ioi_mem_atTop (0 : ℝ)] with r hr0
          rw [norm_rayPrim_eq hre α σ τ₀ hσ hr0, hlin τ₀]
          have hw_le : ‖rayWeight σ τ₀ ^ s‖ ≤ Cw :=
            norm_rayWeight_cpow_le hre σ τ₀ hσ (by linarith [hτ₀.1]) hτ₀.2.le
          have hexp_le : Real.exp (-(α * (1 - τ₀ ^ 2) * r ^ 2) - (z₀.re + τ₀ * W) * r) ≤ Real.exp (-(c * r)) := by
            apply Real.exp_le_exp.mpr
            have h1mt : 0 ≤ 1 - τ₀ ^ 2 := by nlinarith [hτ₀.1, hτ₀.2]
            have h1 : 0 ≤ α * (1 - τ₀ ^ 2) * r ^ 2 := by positivity
            have h2 : c ≤ z₀.re + τ₀ * W := by dsimp [c, ε]; nlinarith [hτ₀.1, hW, hz_re]
            have h3 : c * r ≤ (z₀.re + τ₀ * W) * r := mul_le_mul_of_nonneg_right h2 (le_of_lt hr0)
            linarith
          have hrp_nn : 0 ≤ r ^ (1 / 2 : ℝ) := Real.rpow_nonneg (le_of_lt hr0) _
          calc
            ‖rayWeight σ τ₀ ^ s‖ * r ^ (1 / 2 : ℝ) *
                Real.exp (-(α * (1 - τ₀ ^ 2) * r ^ 2) - (z₀.re + τ₀ * W) * r)
              ≤ (Cw * r ^ (1 / 2 : ℝ)) * Real.exp (-(c * r)) :=
                mul_le_mul (mul_le_mul_of_nonneg_right hw_le hrp_nn) hexp_le (Real.exp_nonneg _)
                  (mul_nonneg hCw_pos.le hrp_nn)
            _ = Cw * (r ^ (1 / 2 : ℝ) * Real.exp (-(c * r))) := by ring
        · simpa using (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (1 / 2) c hc).const_mul Cw
      have hftc := integral_Ioi_of_hasDerivAt_of_tendsto hcont0
        (fun r hr => hasDerivAt_rayPrim_r s z₀ hs_ne α σ τ₀ hr) hG'_int htend_top
      rw [hprim0, sub_zero] at hftc
      rw [hF'_eq, hftc, mul_zero] at hH_deriv
      exact hH_deriv
    have hconst_Ioo : ∀ τ ∈ Ioo (0 : ℝ) 1, H τ = H (1 / 2) := by
      intro τ hτ
      refine IsOpen.is_const_of_deriv_eq_zero isOpen_Ioo (convex_Ioo 0 1).isPreconnected
        (fun u hu => (hderiv_zero u hu).differentiableAt.differentiableWithinAt)
        (fun u hu => (hderiv_zero u hu).deriv) hτ ⟨by norm_num, by norm_num⟩
    have htend0 : Tendsto H (𝓝[>] 0) (𝓝 (H 0)) := by
      let c₀ : ℝ := if 0 < α then (3 / 8) * α else z₀.re
      have hc₀ : 0 < c₀ := by
        dsimp [c₀]
        split_ifs with hα_pos
        · positivity
        · rcases h0_decay with h1 | h2
          · exact absurd h1 hα_pos
          · exact h2
      let C₀ : ℝ := Cw * Real.exp (α / 4)
      have hdom0 : IntegrableOn (fun r : ℝ => C₀ * (r ^ (1 / 2 - 1 : ℝ) * Real.exp (-(c₀ * r)))) (Ioi 0) :=
        (integrableOn_rpow_mul_exp_neg_mul_Ioi (by norm_num : (0 : ℝ) < 1 / 2) hc₀).const_mul C₀
      refine tendsto_integral_filter_of_dominated_convergence _
        (Eventually.of_forall hmeas) ?_ hdom0 ?_
      · filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2)] with τ hτ
        rw [ae_restrict_iff' measurableSet_Ioi]
        filter_upwards with r hr
        have hr0 : 0 < r := hr
        rw [norm_rayIntegrand_eq hre α σ τ hσ hr0, hlin τ]
        have hw_le : ‖rayWeight σ τ ^ s‖ ≤ Cw :=
          norm_rayWeight_cpow_le hre σ τ hσ (by linarith [hτ.1]) (by linarith [hτ.2])
        have hexp_le : Real.exp (-(α * (1 - τ ^ 2) * r ^ 2) - (z₀.re + τ * W) * r) ≤ Real.exp (α / 4) * Real.exp (-(c₀ * r)) := by
          dsimp [c₀]
          split_ifs with hα_pos
          · have h1 : (3 / 8) * α * r ^ 2 ≤ α * (1 - τ ^ 2) * r ^ 2 := by
              have h1t : (3 / 8 : ℝ) ≤ 1 - τ ^ 2 := by nlinarith [hτ.1, hτ.2]
              have h1a : 3 / 8 * α ≤ α * (1 - τ ^ 2) := by
                simpa [mul_comm] using mul_le_mul_of_nonneg_left h1t hα_pos.le
              exact mul_le_mul_of_nonneg_right h1a (sq_nonneg r)
            have h2 : 0 ≤ (z₀.re + τ * W) * r := mul_nonneg (by nlinarith [hz_re, hτ.1, hW]) hr0.le
            calc
              Real.exp (-(α * (1 - τ ^ 2) * r ^ 2) - (z₀.re + τ * W) * r)
                ≤ Real.exp (-((3 / 8 * α) * r ^ 2)) := Real.exp_le_exp.mpr (by linarith)
              _ ≤ Real.exp ((3 / 8 * α) / 4) * Real.exp (-((3 / 8 * α) * r)) :=
                  exp_neg_mul_sq_le (3 / 8 * α) r (by positivity)
              _ ≤ Real.exp (α / 4) * Real.exp (-((3 / 8 * α) * r)) := by
                  gcongr; linarith
          · have hα0 : α = 0 := le_antisymm (not_lt.mp hα_pos) hα
            subst hα0
            simp only [zero_mul, neg_zero, zero_sub, zero_div, Real.exp_zero, one_mul]
            apply Real.exp_le_exp.mpr
            have htr : 0 ≤ τ * W * r := mul_nonneg (mul_nonneg hτ.1.le hW.le) hr0.le
            linarith
        have hr0' : r ^ (-(1 / 2 : ℝ)) = r ^ (1 / 2 - 1 : ℝ) := by norm_num
        rw [hr0']
        have hrp_nn : 0 ≤ r ^ (1 / 2 - 1 : ℝ) := Real.rpow_nonneg hr0.le _
        calc
          ‖rayWeight σ τ ^ s‖ * r ^ (1 / 2 - 1 : ℝ) *
              Real.exp (-(α * (1 - τ ^ 2) * r ^ 2) - (z₀.re + τ * W) * r)
            ≤ (Cw * r ^ (1 / 2 - 1 : ℝ)) * (Real.exp (α / 4) * Real.exp (-(c₀ * r))) :=
              mul_le_mul (mul_le_mul_of_nonneg_right hw_le hrp_nn) hexp_le (by positivity)
                (mul_nonneg hCw_pos.le hrp_nn)
          _ = C₀ * (r ^ (1 / 2 - 1 : ℝ) * Real.exp (-(c₀ * r))) := by dsimp [C₀]; ring
      · rw [ae_restrict_iff' measurableSet_Ioi]
        filter_upwards with r hr
        exact (hasDerivAt_rayIntegrand_tau s z₀ α σ 0 hr).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    have htend1 : Tendsto H (𝓝[<] 1) (𝓝 (H 1)) := by
      let c₁ : ℝ := (1 / 2) * W
      have hc₁ : 0 < c₁ := by dsimp [c₁]; positivity
      have hdom1 : IntegrableOn (fun r : ℝ => Cw * (r ^ (1 / 2 - 1 : ℝ) * Real.exp (-(c₁ * r)))) (Ioi 0) :=
        (integrableOn_rpow_mul_exp_neg_mul_Ioi (by norm_num : (0 : ℝ) < 1 / 2) hc₁).const_mul Cw
      refine tendsto_integral_filter_of_dominated_convergence _
        (Eventually.of_forall hmeas) ?_ hdom1 ?_
      · filter_upwards [Ioo_mem_nhdsLT (by norm_num : (1 / 2 : ℝ) < 1)] with τ hτ
        rw [ae_restrict_iff' measurableSet_Ioi]
        filter_upwards with r hr
        have hr0 : 0 < r := hr
        rw [norm_rayIntegrand_eq hre α σ τ hσ hr0, hlin τ]
        have hw_le : ‖rayWeight σ τ ^ s‖ ≤ Cw :=
          norm_rayWeight_cpow_le hre σ τ hσ (by linarith [hτ.1]) hτ.2.le
        have hexp_le : Real.exp (-(α * (1 - τ ^ 2) * r ^ 2) - (z₀.re + τ * W) * r) ≤ Real.exp (-(c₁ * r)) := by
          apply Real.exp_le_exp.mpr
          have h1mt : 0 ≤ 1 - τ ^ 2 := by nlinarith [hτ.1, hτ.2]
          have h1 : 0 ≤ α * (1 - τ ^ 2) * r ^ 2 := by positivity
          have h2 : c₁ ≤ z₀.re + τ * W := by dsimp [c₁]; nlinarith [hz_re, hτ.1, hW]
          have h3 : c₁ * r ≤ (z₀.re + τ * W) * r := mul_le_mul_of_nonneg_right h2 hr0.le
          linarith
        have hr0' : r ^ (-(1 / 2 : ℝ)) = r ^ (1 / 2 - 1 : ℝ) := by norm_num
        rw [hr0']
        have hrp_nn : 0 ≤ r ^ (1 / 2 - 1 : ℝ) := Real.rpow_nonneg hr0.le _
        calc
          ‖rayWeight σ τ ^ s‖ * r ^ (1 / 2 - 1 : ℝ) *
              Real.exp (-(α * (1 - τ ^ 2) * r ^ 2) - (z₀.re + τ * W) * r)
            ≤ (Cw * r ^ (1 / 2 - 1 : ℝ)) * Real.exp (-(c₁ * r)) :=
              mul_le_mul (mul_le_mul_of_nonneg_right hw_le hrp_nn) hexp_le (Real.exp_nonneg _)
                (mul_nonneg hCw_pos.le hrp_nn)
          _ = Cw * (r ^ (1 / 2 - 1 : ℝ) * Real.exp (-(c₁ * r))) := by ring
      · rw [ae_restrict_iff' measurableSet_Ioi]
        filter_upwards with r hr
        exact (hasDerivAt_rayIntegrand_tau s z₀ α σ 1 hr).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    have h0_eq : H 0 = H (1 / 2) := by
      have h_ev : H =ᶠ[𝓝[>] 0] fun _ => H (1 / 2) := by
        filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with τ hτ
        exact hconst_Ioo τ hτ
      exact tendsto_nhds_unique htend0 (tendsto_const_nhds.congr' h_ev.symm)
    have h1_eq : H 1 = H (1 / 2) := by
      have h_ev : H =ᶠ[𝓝[<] 1] fun _ => H (1 / 2) := by
        filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with τ hτ
        exact hconst_Ioo τ hτ
      exact tendsto_nhds_unique htend1 (tendsto_const_nhds.congr' h_ev.symm)
    exact h0_eq.trans h1_eq.symm
  have mellin_gauss_eq {δ : ℝ} (_hδ : 1 ≤ |δ|) (t : ℝ) (_hpos : 0 < |δ|) : let σ : ℝ := if 0 ≤ δ then 1 else -1; let W : ℝ := 2 * Real.pi * |δ|; let s : ℂ := (1 / 2 : ℂ) + (t : ℝ) * Complex.I; mellin (fun u : ℝ => (Real.exp (-u ^ 2 / 2) : ℂ) * Complex.exp (2 * Real.pi * Complex.I * ((δ * u : ℝ) : ℂ))) s = W⁻¹ • ((rayWeight σ 1 ^ s * (W : ℂ) ^ (1 - s)) * J_int σ W s) := by
    intro σ W s
    have hσ_cases : σ = 1 ∨ σ = -1 := by
      dsimp [σ]; split_ifs <;> [exact Or.inl rfl; exact Or.inr rfl]
    have hσ2 : σ ^ 2 = 1 := by rcases hσ_cases with h | h <;> simp [h]
    have hσc : (σ : ℂ) ^ 2 = 1 := by exact_mod_cast hσ2
    have hσ_abs : σ * |δ| = δ := by
      dsimp [σ]
      split_ifs with h
      · simp [abs_of_nonneg h]
      · simp [abs_of_neg (lt_of_not_ge h)]
    have hσW : σ * W = 2 * Real.pi * δ := by
      dsimp [W]; linear_combination 2 * Real.pi * hσ_abs
    have hW_pos : 0 < W := by dsimp [W]; positivity
    have hs_re : s.re = 1 / 2 := by simp [s]
    let z₀ : ℂ := -Complex.I * ↑(σ * W)
    have hz_re : 0 ≤ z₀.re := by simp [z₀]
    have hz_W : 0 < -σ * z₀.im := by
      have : -σ * z₀.im = σ ^ 2 * W := by simp [z₀]; ring
      rw [this, hσ2, one_mul]; exact hW_pos
    have hrot := ray_rotation_eq (s := s) (z₀ := z₀) (α := 1 / 2) (σ := σ)
      hs_re (by norm_num) hσ2 hz_re hz_W (Or.inl (by norm_num))
    have hmellin : mellin (fun u : ℝ => (Real.exp (-u ^ 2 / 2) : ℂ) * Complex.exp (2 * Real.pi * Complex.I * ((δ * u : ℝ) : ℂ))) s = ∫ r : ℝ in Ioi 0, rayIntegrand s z₀ (1 / 2) σ 0 r := by
      unfold mellin
      refine setIntegral_congr_fun measurableSet_Ioi fun r _ => ?_
      dsimp only [smul_eq_mul, rayIntegrand, rayExp, rayWeight, z₀]
      rw [hσW, zero_mul, Complex.ofReal_zero, zero_mul, add_zero, Complex.one_cpow, one_pow,
        mul_one, one_mul, mul_one, Complex.ofReal_exp, ← Complex.exp_add]
      congr 2
      push_cast
      ring
    rw [hmellin, hrot]
    let g : ℝ → ℂ := fun v => (rayWeight σ 1 ^ s * (W : ℂ) ^ (1 - s)) * ((v : ℂ) ^ (s - 1) * Complex.exp (-((1 - (σ : ℂ) * Complex.I) * (v : ℂ))) * Complex.exp (-Complex.I * ↑(σ * (v / W) ^ 2)))
    have h_integrand_eq : EqOn (fun r : ℝ => rayIntegrand s z₀ (1 / 2) σ 1 r) (fun r : ℝ => g (W * r)) (Ioi 0) := by
      intro r hr
      have hr0 : 0 < r := hr
      dsimp only [g, rayIntegrand, rayExp]
      have hWr_cpow : ((W * r : ℝ) : ℂ) ^ (s - 1) = (W : ℂ) ^ (s - 1) * (r : ℂ) ^ (s - 1) := by
        rw [Complex.ofReal_mul, Complex.mul_cpow_ofReal_nonneg hW_pos.le hr0.le]
      have hW_cancel : (W : ℂ) ^ (1 - s) * (W : ℂ) ^ (s - 1) = 1 := by
        rw [← Complex.cpow_add _ _ (Complex.ofReal_ne_zero.mpr hW_pos.ne')]
        have : (1 - s) + (s - 1) = 0 := by ring
        rw [this, Complex.cpow_zero]
      have hvW : W * r / W = r := mul_div_cancel_left₀ r hW_pos.ne'
      have hexp_eq : -((1 - (σ : ℂ) * Complex.I) * ↑(W * r)) + (-Complex.I * ↑(σ * (W * r / W) ^ 2)) = -(((1 / 2 : ℝ) : ℂ) * rayWeight σ 1 ^ 2 * (r : ℂ) ^ 2) - z₀ * rayWeight σ 1 * (r : ℂ) := by
        rw [hvW]
        have hw1_sq : rayWeight σ 1 ^ 2 = 2 * (σ : ℂ) * Complex.I := by
          simp only [rayWeight, one_mul]
          calc
            (1 + (σ : ℂ) * Complex.I) ^ 2 = 1 + 2 * (σ : ℂ) * Complex.I + (σ : ℂ) ^ 2 * Complex.I ^ 2 := by ring
            _ = 2 * (σ : ℂ) * Complex.I := by rw [Complex.I_sq, hσc]; ring
        have hz_w1 : z₀ * rayWeight σ 1 = (1 - (σ : ℂ) * Complex.I) * (W : ℂ) := by
          simp only [z₀, rayWeight, one_mul]
          push_cast
          calc
            -Complex.I * ((σ : ℂ) * (W : ℂ)) * (1 + (σ : ℂ) * Complex.I)
                = (-(σ : ℂ) ^ 2 * Complex.I ^ 2 - (σ : ℂ) * Complex.I) * (W : ℂ) := by ring
            _ = (1 - (σ : ℂ) * Complex.I) * (W : ℂ) := by rw [Complex.I_sq, hσc]; ring
        rw [hw1_sq, hz_w1]
        push_cast
        ring
      rw [hWr_cpow, mul_assoc ((W : ℂ) ^ (s - 1) * (r : ℂ) ^ (s - 1)), ← Complex.exp_add, hexp_eq]
      calc
        rayWeight σ 1 ^ s * ↑r ^ (s - 1) *
            Complex.exp (-(↑(1 / 2 : ℝ) * rayWeight σ 1 ^ 2 * ↑r ^ 2) - z₀ * rayWeight σ 1 * ↑r)
          = (rayWeight σ 1 ^ s * ((W : ℂ) ^ (1 - s) * (W : ℂ) ^ (s - 1))) *
              (↑r ^ (s - 1) *
                Complex.exp (-(↑(1 / 2 : ℝ) * rayWeight σ 1 ^ 2 * ↑r ^ 2) - z₀ * rayWeight σ 1 * ↑r)) := by
            rw [hW_cancel, mul_one, mul_assoc]
        _ = rayWeight σ 1 ^ s * (W : ℂ) ^ (1 - s) *
              ((W : ℂ) ^ (s - 1) * ↑r ^ (s - 1) *
                Complex.exp (-(↑(1 / 2 : ℝ) * rayWeight σ 1 ^ 2 * ↑r ^ 2) - z₀ * rayWeight σ 1 * ↑r)) := by
            ring
    rw [setIntegral_congr_fun measurableSet_Ioi h_integrand_eq]
    rw [integral_comp_mul_left_Ioi g 0 hW_pos, mul_zero]
    have hg_pull : ∫ x : ℝ in Ioi 0, g x = (rayWeight σ 1 ^ s * (W : ℂ) ^ (1 - s)) * J_int σ W s := by
      dsimp [g, J_int]
      exact integral_const_mul _ _
    rw [hg_pull]
  constructor
  · simpa only [J_int, rayWeight] using mellin_gauss_eq hδ t (lt_of_lt_of_le zero_lt_one hδ)
  · have hσ2 : σ ^ 2 = 1 := by
      dsimp [σ]; split_ifs <;> norm_num
    have hre : s.re = 1 / 2 := by simp [s]
    let z₀ : ℂ := 1 - (σ : ℂ) * Complex.I
    have hz_re : 0 ≤ z₀.re := by simp [z₀]
    have hWg : 0 < -σ * z₀.im := by
      have : -σ * z₀.im = σ ^ 2 := by simp [z₀]; ring
      rw [this, hσ2]; norm_num
    have hrot := ray_rotation_eq (s := s) (z₀ := z₀) (α := 0) (σ := σ)
      hre (by norm_num) hσ2 hz_re hWg (Or.inr (by simp [z₀]))
    have h0 : (∫ v : ℝ in Ioi 0, rayIntegrand s z₀ 0 σ 0 v) =
        ∫ v : ℝ in Ioi 0, (v : ℂ) ^ (s - 1) * Complex.exp (-((1 - (σ : ℂ) * Complex.I) * (v : ℂ))) := by
      refine setIntegral_congr_fun measurableSet_Ioi fun v _ => ?_
      simp [rayIntegrand, rayExp, rayWeight, z₀]
    have h1 : (∫ v : ℝ in Ioi 0, rayIntegrand s z₀ 0 σ 1 v) =
        rayWeight σ 1 ^ s * ∫ v : ℝ in Ioi 0, (v : ℂ) ^ (s - 1) * Complex.exp (-(2 * (v : ℂ))) := by
      rw [← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioi fun v _ => ?_
      have hσc : (σ : ℂ) ^ 2 = 1 := by exact_mod_cast hσ2
      have hz_prod : z₀ * rayWeight σ 1 = 2 := by
        simp only [z₀, rayWeight, one_mul]
        calc
          (1 - (σ : ℂ) * Complex.I) * (1 + (σ : ℂ) * Complex.I) = 1 - (σ : ℂ) ^ 2 * Complex.I ^ 2 := by ring
          _ = 2 := by rw [Complex.I_sq, hσc]; ring
      dsimp only [rayIntegrand, rayExp]
      rw [Complex.ofReal_zero, zero_mul, zero_mul, neg_zero, zero_sub, hz_prod]
      ring
    have hgam := Complex.integral_cpow_mul_exp_neg_mul_Ioi (a := s) (r := 2)
      (by linarith : 0 < s.re) (by norm_num : (0 : ℝ) < 2)
    rw [h0, h1] at hrot
    rw [hrot]
    have hc := congrArg (rayWeight σ 1 ^ s * ·) hgam
    rw [show ((1 : ℂ) / ((2 : ℝ) : ℂ)) = (1 / 2 : ℂ) by norm_num,
      show ((2 : ℝ) : ℂ) = (2 : ℂ) by norm_num] at hc
    simpa only [rayWeight, one_mul] using hc


private theorem nbglw_rayWeight_data_m4v9 {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) :
    let r : ℂ := 1 + (((1 : ℝ) * σ : ℝ) : ℂ) * Complex.I
    ‖r‖ = Real.sqrt 2 ∧ r.arg = σ * (Real.pi / 4) := by
  intro r
  have hσ2 : σ ^ 2 = 1 := by rcases hσ with rfl | rfl <;> norm_num
  have hsq : ‖r‖ ^ 2 = 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp [r]
    linear_combination hσ2
  have hnorm : ‖r‖ = Real.sqrt 2 := by
    rw [← Real.sqrt_sq (norm_nonneg _), hsq]
  refine ⟨hnorm, ?_⟩
  have hpi4_pos : -(Real.pi) < Real.pi / 4 ∧ Real.pi / 4 ≤ Real.pi :=
    ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  have hpi4_neg : -(Real.pi) < -(Real.pi / 4) ∧ -(Real.pi / 4) ≤ Real.pi :=
    ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  rcases hσ with rfl | rfl
  · have heq : r = (Real.sqrt 2 : ℂ) *
        (Complex.cos ↑(Real.pi / 4) + Complex.sin ↑(Real.pi / 4) * Complex.I) := by
      rw [← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_pi_div_four, Real.sin_pi_div_four]
      simp only [r, mul_one, Complex.ofReal_one]
      apply Complex.ext <;> simp <;>
        nlinarith [Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    rw [heq, Complex.arg_mul_cos_add_sin_mul_I (Real.sqrt_pos.mpr (by norm_num)) hpi4_pos]
    ring
  · have heq : r = (Real.sqrt 2 : ℂ) *
        (Complex.cos ↑(-(Real.pi / 4)) + Complex.sin ↑(-(Real.pi / 4)) * Complex.I) := by
      rw [← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_neg, Real.sin_neg,
        Real.cos_pi_div_four, Real.sin_pi_div_four]
      simp only [r, mul_one, Complex.ofReal_neg, Complex.ofReal_one]
      apply Complex.ext <;> simp <;>
        nlinarith [Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    rw [heq, Complex.arg_mul_cos_add_sin_mul_I (Real.sqrt_pos.mpr (by norm_num)) hpi4_neg]
    ring

private theorem nbglw_log_le_647_100_m4v9 {W : ℝ} (hWpos : 0 < W)
    (hW : W ≤ 200 * Real.pi) : Real.log W ≤ 647 / 100 := by
  have he₁ : (2718 / 1000 : ℝ) < Real.exp 1 :=
    lt_trans (by norm_num) Real.exp_one_gt_d9
  have he47 : (79 / 50 : ℝ) < Real.exp (47 / 100) := by
    have h := Real.quadratic_le_exp_of_nonneg (x := (47 / 100 : ℝ)) (by norm_num)
    norm_num at h ⊢
    linarith
  have hpow : (2718 / 1000 : ℝ) ^ 6 ≤ (Real.exp 1) ^ 6 :=
    pow_le_pow_left₀ (by norm_num) he₁.le 6
  have hexp : (630 : ℝ) < Real.exp (647 / 100) := by
    have heq : Real.exp (647 / 100) = (Real.exp 1) ^ 6 * Real.exp (47 / 100) := by
      rw [← Real.exp_nat_mul, ← Real.exp_add]
      congr 1
      norm_num
    rw [heq]
    have hnum : (630 : ℝ) < (2718 / 1000 : ℝ) ^ 6 * (79 / 50) := by
      norm_num
    have hmul := mul_le_mul hpow he47.le (by norm_num) (by positivity)
    linarith
  apply (Real.log_le_iff_le_exp hWpos).2
  have hπ := Real.pi_lt_d2
  norm_num at hπ
  linarith

private theorem nbglw_norm_log_rayWeight_sub_m4v9 {σ W : ℝ}
    (hσ : σ = 1 ∨ σ = -1) (hWpos : 0 < W) (hWlo : 2 * Real.pi ≤ W)
    (hWhi : W ≤ 200 * Real.pi) :
    let r : ℂ := 1 + (((1 : ℝ) * σ : ℝ) : ℂ) * Complex.I
    ‖Complex.log r - Complex.log (W : ℂ)‖ ≤ 31 / 5 := by
  intro r
  have hdata := nbglw_rayWeight_data_m4v9 (σ := σ) hσ
  have hnorm : ‖r‖ = Real.sqrt 2 := hdata.1
  have harg : r.arg = σ * (Real.pi / 4) := hdata.2
  have hWone : 1 ≤ W := by nlinarith [Real.pi_gt_three]
  have hlogW := nbglw_log_le_647_100_m4v9 hWpos hWhi
  have hrW : ‖r‖ ≤ W := by
    rw [hnorm]
    have hs : Real.sqrt 2 ≤ 2 := by
      rw [show (2 : ℝ) = Real.sqrt 4 by norm_num]
      exact Real.sqrt_le_sqrt (by norm_num)
    nlinarith [Real.pi_gt_three]
  have hbW : Real.log ‖r‖ ≤ Real.log W := by
    apply Real.log_le_log (by rw [hnorm]; positivity) hrW
  have hb : (17 / 50 : ℝ) ≤ Real.log ‖r‖ := by
    rw [hnorm, Real.log_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    have hlog2 := Real.log_two_gt_d9
    norm_num at hlog2 ⊢
    linarith
  have hre_eq : (Complex.log r - Complex.log (W : ℂ)).re =
      Real.log ‖r‖ - Real.log W := by
    rw [Complex.sub_re, Complex.log_re, Complex.log_re, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos hWpos]
  have him_eq : (Complex.log r - Complex.log (W : ℂ)).im = σ * (Real.pi / 4) := by
    rw [Complex.sub_im, Complex.log_im, Complex.log_im, harg,
      Complex.arg_ofReal_of_nonneg hWpos.le, sub_zero]
  have hσabs : |σ| = 1 := by rcases hσ with rfl | rfl <;> norm_num
  have hre_le : (Complex.log r - Complex.log (W : ℂ)).re ≤ 0 := by
    rw [hre_eq]
    exact sub_nonpos.mpr hbW
  have hre_ge : -(613 / 100 : ℝ) ≤ (Complex.log r - Complex.log (W : ℂ)).re := by
    rw [hre_eq]
    linarith
  have himabs : |(Complex.log r - Complex.log (W : ℂ)).im| ≤ 79 / 100 := by
    rw [him_eq, abs_mul, hσabs, one_mul,
      abs_of_pos (by positivity : (0 : ℝ) < Real.pi / 4)]
    nlinarith [Real.pi_lt_d2]
  have hreabs : |(Complex.log r - Complex.log (W : ℂ)).re| ≤ 613 / 100 := by
    rw [abs_of_nonpos hre_le]
    linarith
  have hr2abs : |(Complex.log r - Complex.log (W : ℂ)).re| ^ 2 ≤ (613 / 100 : ℝ) ^ 2 :=
    pow_le_pow_left₀ (abs_nonneg _) hreabs 2
  rw [sq_abs] at hr2abs
  have hi2abs : |(Complex.log r - Complex.log (W : ℂ)).im| ^ 2 ≤ (79 / 100 : ℝ) ^ 2 :=
    pow_le_pow_left₀ (abs_nonneg _) himabs 2
  rw [sq_abs] at hi2abs
  have hsq : ‖Complex.log r - Complex.log (W : ℂ)‖ ^ 2 ≤ (31 / 5 : ℝ) ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    nlinarith
  nlinarith [norm_nonneg (Complex.log r - Complex.log (W : ℂ))]

private theorem nbglw_Jinf_pos_gap_m4v9 :
    (4 / 5 : ℝ) ≤ Real.sqrt Real.pi *
      ((2 : ℝ) ^ (-(1 / 4 : ℝ)) *
        Real.exp (-((1 : ℝ) * (Real.pi / 4) * (-1))) /
          Real.sqrt (Real.cosh (Real.pi * (-1)))) -
      3 * Real.sqrt Real.pi / (16 * Real.pi ^ 2) := by
  have hX := d431_X_pos_ref_ge
  have hXnon : 0 ≤ (2 : ℝ) ^ (-(1 / 4 : ℝ)) *
      Real.exp (-((1 : ℝ) * (Real.pi / 4) * (-1))) /
        Real.sqrt (Real.cosh (Real.pi * (-1))) := by positivity
  have h₁ := mul_le_mul d431_sqrt_pi_gt hX (by norm_num) (Real.sqrt_nonneg _)
  have hEeq : 3 * Real.sqrt Real.pi / (16 * Real.pi ^ 2) =
      Real.sqrt Real.pi * (3 / (16 * Real.pi ^ 2)) := by ring
  have hE : 3 * Real.sqrt Real.pi / (16 * Real.pi ^ 2) ≤
      (9 / 5 : ℝ) * (19 / 1000) := by
    rw [hEeq]
    exact mul_le_mul d431_sqrt_pi_lt d431_eps_le (by positivity) (by norm_num)
  nlinarith

private theorem nbglw_norm_exp_sub_one_le_m4v9 {x : ℂ} (hx : ‖x‖ ≤ 1 / 24) :
    ‖Complex.exp x - 1‖ ≤ (25 / 24 : ℝ) * ‖x‖ := by
  have hx₁ : ‖x‖ ≤ 1 := by linarith [norm_nonneg x]
  have h := Complex.norm_exp_sub_one_sub_id_le hx₁
  calc
    ‖Complex.exp x - 1‖ = ‖(Complex.exp x - 1 - x) + x‖ := by congr 1 <;> ring
    _ ≤ ‖Complex.exp x - 1 - x‖ + ‖x‖ := norm_add_le _ _
    _ ≤ ‖x‖ ^ 2 + ‖x‖ := add_le_add_left h _
    _ ≤ (25 / 24 : ℝ) * ‖x‖ := by nlinarith [norm_nonneg x]

open MeasureTheory Set Filter Topology in
set_option maxHeartbeats 1000000 in
private theorem nbglw_large_delta_lipschitz_m4v9 {δ : ℝ} (hδ : 1 ≤ |δ|) (hδ100 : |δ| ≤ 100) {t₁ t₂ : ℝ} (h₁lo : -(67 / 48) ≤ t₁) (h₁hi : t₁ ≤ -(11 / 8)) (h₂lo : -(67 / 48) ≤ t₂) (h₂hi : t₂ ≤ -(11 / 8)) (hdist : |t₁ - t₂| ≤ 1 / 192) : ‖mellin (fun u : ℝ => (Real.exp (-u ^ 2 / 2) : ℂ) * Complex.exp (2 * Real.pi * Complex.I * (((δ * u : ℝ)) : ℂ))) ((1 / 2 : ℂ) + (t₁ : ℝ) * Complex.I) - mellin (fun u : ℝ => (Real.exp (-u ^ 2 / 2) : ℂ) * Complex.exp (2 * Real.pi * Complex.I * (((δ * u : ℝ)) : ℂ))) ((1 / 2 : ℂ) + (t₂ : ℝ) * Complex.I)‖ ≤ 24 * |t₁ - t₂| * ‖mellin (fun u : ℝ => (Real.exp (-u ^ 2 / 2) : ℂ) * Complex.exp (2 * Real.pi * Complex.I * (((δ * u : ℝ)) : ℂ))) ((1 / 2 : ℂ) - Complex.I)‖ := by
  let σ : ℝ := if 0 ≤ δ then 1 else -1
  let W : ℝ := 2 * Real.pi * |δ|
  let s : ℝ → ℂ := fun t => (1 / 2 : ℂ) + (t : ℝ) * Complex.I
  let r : ℂ := 1 + (((1 : ℝ) * σ : ℝ) : ℂ) * Complex.I
  let A : ℝ → ℂ := fun t => r ^ (s t) * (W : ℂ) ^ (1 - s t)
  let J : ℝ → ℂ := fun t => ∫ v : ℝ in Set.Ioi (0 : ℝ), (v : ℂ) ^ (s t - 1) * Complex.exp (-((1 - (σ : ℂ) * Complex.I) * (v : ℂ))) * Complex.exp (-Complex.I * ((σ * (v / W) ^ 2 : ℝ) : ℂ))
  let Jinf : ℝ → ℂ := fun t => ∫ v : ℝ in Set.Ioi (0 : ℝ), (v : ℂ) ^ (s t - 1) * Complex.exp (-((1 - (σ : ℂ) * Complex.I) * (v : ℂ)))
  have hσ : σ = 1 ∨ σ = -1 := by
    dsimp [σ]; split_ifs <;> [exact Or.inl rfl; exact Or.inr rfl]
  have hW : 2 * Real.pi ≤ W := by
    dsimp [W]; nlinarith [Real.pi_pos]
  have hWhi : W ≤ 200 * Real.pi := by
    dsimp [W]
    calc
      2 * Real.pi * |δ| ≤ 2 * Real.pi * 100 :=
        mul_le_mul_of_nonneg_left hδ100 (by positivity)
      _ = 200 * Real.pi := by ring
  have hWpos : 0 < W := lt_of_lt_of_le (by positivity) hW
  have hrep (t : ℝ) : mellin (fun u : ℝ => (Real.exp (-u ^ 2 / 2) : ℂ) * Complex.exp (2 * Real.pi * Complex.I * (((δ * u : ℝ)) : ℂ))) (s t) = W⁻¹ • (A t * J t) := by
    have h := (nbglw_mellin_gamma_m4v9 hδ t).1
    dsimp only [σ, W, s, A, J, r] at h ⊢
    simpa only using h
  have hrepNorm (t : ℝ) : ‖mellin (fun u : ℝ => (Real.exp (-u ^ 2 / 2) : ℂ) * Complex.exp (2 * Real.pi * Complex.I * (((δ * u : ℝ)) : ℂ))) (s t)‖ = W ^ (-(1 / 2 : ℝ)) * ‖r ^ (s t)‖ * ‖J t‖ := by
    have h := wrap_mellin_norm_eq hδ t
    dsimp only [σ, W, s, J, r] at h ⊢
    simpa only using h
  have hJdiff : ‖J t₁ - J t₂‖ ≤ (43 / 10 : ℝ) * |t₁ - t₂| := by
    have h := d431_J_int_diff_le σ W t₁ t₂
    dsimp only [J, s] at h ⊢
    exact h
  have hErr₁ : ‖J t₁ - Jinf t₁‖ ≤ 3 * Real.sqrt Real.pi / (16 * Real.pi ^ 2) := by
    have h := wrap_norm_J_sub_J_inf_le hσ hW (s := s t₁) (by simp [s])
    simpa only [J, Jinf, s] using h
  have hErr₀ : ‖J (-1) - Jinf (-1)‖ ≤ 3 * Real.sqrt Real.pi / (16 * Real.pi ^ 2) := by
    have h := wrap_norm_J_sub_J_inf_le hσ hW (s := s (-1)) (by simp [s])
    simpa only [J, Jinf, s] using h
  have hJinf₁ : ‖Jinf t₁‖ = Real.sqrt Real.pi * ((2 : ℝ) ^ (-(1 / 4 : ℝ)) * Real.exp (-(σ * (Real.pi / 4) * t₁)) / Real.sqrt (Real.cosh (Real.pi * t₁))) := by
    have h := wrap_norm_J_inf_eq hσ t₁
    simpa only [Jinf, s] using h
  have hJinf₀ : ‖Jinf (-1)‖ = Real.sqrt Real.pi * ((2 : ℝ) ^ (-(1 / 4 : ℝ)) * Real.exp (-(σ * (Real.pi / 4) * (-1))) / Real.sqrt (Real.cosh (Real.pi * (-1)))) := by
    have h := wrap_norm_J_inf_eq hσ (-1)
    simpa only [Jinf, s] using h
  have hR (t : ℝ) : ‖r ^ (s t)‖ = 2 ^ (1 / 4 : ℝ) * Real.exp (-(σ * (Real.pi / 4) * t)) := by
    have h := wrap_rayWeight_norm t hσ
    simpa only [r, s] using h
  have hP (t : ℝ) : ‖r ^ (s t)‖ = ‖r ^ (s (-1))‖ * Real.exp (-(σ * (Real.pi / 4) * (t + 1))) := by
    rw [hR, hR]
    have hsum : Real.exp (-(σ * (Real.pi / 4) * (-1))) * Real.exp (-(σ * (Real.pi / 4) * (t + 1))) = Real.exp (-(σ * (Real.pi / 4) * t)) := by
      rw [← Real.exp_add]; congr 1; ring
    conv_rhs => rw [mul_assoc, hsum]
  have hQle : ‖J t₁‖ ≤ ‖Jinf t₁‖ + 3 * Real.sqrt Real.pi / (16 * Real.pi ^ 2) := by
    have h := norm_sub_norm_le (J t₁) (Jinf t₁)
    linarith
  have hQge : ‖Jinf (-1)‖ - 3 * Real.sqrt Real.pi / (16 * Real.pi ^ 2) ≤ ‖J (-1)‖ := by
    have h := norm_sub_norm_le (Jinf (-1)) (J (-1))
    rw [norm_sub_rev] at h
    linarith
  have hAnorm (t : ℝ) : ‖A t‖ = W ^ (1 / 2 : ℝ) * ‖r ^ (s t)‖ := by
    dsimp only [A]
    rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hWpos]
    have hre : (1 - s t).re = 1 / 2 := by norm_num [s]
    rw [hre] <;> ring
  have hr0 : r ≠ 0 := by
    have hre : r.re = 1 := by simp [r]
    intro hz
    rw [hz] at hre
    norm_num at hre
  have hWc : (W : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hWpos.ne'
  have hAsplit : A t₁ = A t₂ * Complex.exp (((t₁ - t₂ : ℝ) : ℂ) * Complex.I * (Complex.log r - Complex.log (W : ℂ))) := by
    dsimp only [A, s]
    rw [Complex.cpow_def_of_ne_zero hr0, Complex.cpow_def_of_ne_zero hr0,
      Complex.cpow_def_of_ne_zero hWc, Complex.cpow_def_of_ne_zero hWc]
    simp only [← Complex.exp_add]
    congr 1
    push_cast
    ring
  have hz_norm : ‖((t₁ - t₂ : ℝ) : ℂ) * Complex.I * (Complex.log r - Complex.log (W : ℂ))‖ = |t₁ - t₂| * ‖Complex.log r - Complex.log (W : ℂ)‖ := by
    rw [norm_mul, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]
  have hL : ‖Complex.log r - Complex.log (W : ℂ)‖ ≤ 31 / 5 := by
    simpa only [r] using nbglw_norm_log_rayWeight_sub_m4v9 hσ hWpos hW hWhi
  have hzsmall : ‖((t₁ - t₂ : ℝ) : ℂ) * Complex.I * (Complex.log r - Complex.log (W : ℂ))‖ ≤ 1 / 24 := by
    rw [hz_norm]
    have hmul := mul_le_mul_of_nonneg_left hL (abs_nonneg (t₁ - t₂))
    nlinarith [abs_nonneg (t₁ - t₂), hdist]
  have hExp := nbglw_norm_exp_sub_one_le_m4v9 hzsmall
  have hAdiff : ‖A t₁ - A t₂‖ ≤ (25 / 24 : ℝ) * |t₁ - t₂| * (31 / 5) * ‖A t₂‖ := by
    have hfactor : A t₁ - A t₂ = A t₂ * (Complex.exp (((t₁ - t₂ : ℝ) : ℂ) * Complex.I * (Complex.log r - Complex.log (W : ℂ))) - 1) := by
      rw [hAsplit]
      ring
    rw [hfactor, norm_mul]
    have hzle : (25 / 24 : ℝ) * ‖((t₁ - t₂ : ℝ) : ℂ) * Complex.I * (Complex.log r - Complex.log (W : ℂ))‖ ≤ (25 / 24 : ℝ) * |t₁ - t₂| * (31 / 5) := by
      rw [hz_norm]
      have hmul := mul_le_mul_of_nonneg_left hL (abs_nonneg (t₁ - t₂))
      nlinarith [hmul]
    have hExp' := hExp.trans hzle
    calc
      ‖A t₂‖ * ‖Complex.exp (((t₁ - t₂ : ℝ) : ℂ) * Complex.I *
          (Complex.log r - Complex.log (W : ℂ))) - 1‖
        ≤ ‖A t₂‖ * ((25 / 24 : ℝ) * |t₁ - t₂| * (31 / 5)) :=
          mul_le_mul_of_nonneg_left hExp' (norm_nonneg _)
      _ = (25 / 24 : ℝ) * |t₁ - t₂| * (31 / 5) * ‖A t₂‖ := by ring
  have hmain : ‖mellin (fun u : ℝ => (Real.exp (-u ^ 2 / 2) : ℂ) * Complex.exp (2 * Real.pi * Complex.I * (((δ * u : ℝ)) : ℂ))) (s t₁) - mellin (fun u : ℝ => (Real.exp (-u ^ 2 / 2) : ℂ) * Complex.exp (2 * Real.pi * Complex.I * (((δ * u : ℝ)) : ℂ))) (s t₂)‖ ≤ W ^ (-(1 / 2 : ℝ)) * |t₁ - t₂| * (‖r ^ (s t₂)‖ * ((25 / 24 : ℝ) * (31 / 5) * (‖Jinf t₁‖ + 3 * Real.sqrt Real.pi / (16 * Real.pi ^ 2)) + (43 / 10 : ℝ))) := by
    rw [hrep t₁, hrep t₂]
    have hsplit : W⁻¹ • (A t₁ * J t₁) - W⁻¹ • (A t₂ * J t₂) = W⁻¹ • ((A t₁ - A t₂) * J t₁ + A t₂ * (J t₁ - J t₂)) := by
      simp only [smul_sub, smul_add, RCLike.real_smul_eq_coe_mul]
      ring
    rw [hsplit, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hWpos)]
    have hW_rpow : W⁻¹ * W ^ (1 / 2 : ℝ) = W ^ (-(1 / 2 : ℝ)) := by
      calc
        W⁻¹ * W ^ (1 / 2 : ℝ) = W ^ (-1 : ℝ) * W ^ (1 / 2 : ℝ) := by rw [Real.rpow_neg_one]
        _ = W ^ (-(1 / 2 : ℝ)) := by rw [← Real.rpow_add hWpos]; norm_num
    calc
      W⁻¹ * ‖(A t₁ - A t₂) * J t₁ + A t₂ * (J t₁ - J t₂)‖
        ≤ W⁻¹ * (‖A t₁ - A t₂‖ * ‖J t₁‖ + ‖A t₂‖ * ‖J t₁ - J t₂‖) := by
          apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr hWpos.le)
          simpa only [norm_mul] using
            (norm_add_le ((A t₁ - A t₂) * J t₁) (A t₂ * (J t₁ - J t₂)))
      _ ≤ W⁻¹ * (((25 / 24 : ℝ) * |t₁ - t₂| * (31 / 5) * ‖A t₂‖) *
            (‖Jinf t₁‖ + 3 * Real.sqrt Real.pi / (16 * Real.pi ^ 2)) +
          ‖A t₂‖ * ((43 / 10 : ℝ) * |t₁ - t₂|)) := by
          apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr hWpos.le)
          apply add_le_add
          · exact mul_le_mul hAdiff hQle (norm_nonneg _) (by positivity)
          · exact mul_le_mul_of_nonneg_left hJdiff (norm_nonneg _)
      _ = W ^ (-(1 / 2 : ℝ)) * |t₁ - t₂| *
          (‖r ^ (s t₂)‖ * ((25 / 24 : ℝ) * (31 / 5) *
            (‖Jinf t₁‖ + 3 * Real.sqrt Real.pi / (16 * Real.pi ^ 2)) + (43 / 10 : ℝ))) := by
          rw [hAnorm]
          calc
            W⁻¹ * (((25 / 24 : ℝ) * |t₁ - t₂| * (31 / 5) * (W ^ (1 / 2 : ℝ) * ‖r ^ (s t₂)‖)) *
                (‖Jinf t₁‖ + 3 * Real.sqrt Real.pi / (16 * Real.pi ^ 2)) +
              (W ^ (1 / 2 : ℝ) * ‖r ^ (s t₂)‖) * ((43 / 10 : ℝ) * |t₁ - t₂|))
              = (W⁻¹ * W ^ (1 / 2 : ℝ)) * |t₁ - t₂| *
                (‖r ^ (s t₂)‖ * ((25 / 24 : ℝ) * (31 / 5) *
                  (‖Jinf t₁‖ + 3 * Real.sqrt Real.pi / (16 * Real.pi ^ 2)) + (43 / 10 : ℝ))) := by ring
            _ = _ := by rw [hW_rpow]
  have hbound : ‖r ^ (s t₂)‖ * ((25 / 24 : ℝ) * (31 / 5) * (‖Jinf t₁‖ + 3 * Real.sqrt Real.pi / (16 * Real.pi ^ 2)) + (43 / 10 : ℝ)) ≤ 24 * ‖r ^ (s (-1))‖ * (‖Jinf (-1)‖ - 3 * Real.sqrt Real.pi / (16 * Real.pi ^ 2)) := by
    rcases hσ with hσ1 | hσm1
    · have hσ1eq : σ = 1 := hσ1
      rw [hσ1eq] at hJinf₁ hJinf₀
      have hJb := d431_Jinf_plus_E_pos_le h₁lo h₁hi
      have hgap := nbglw_Jinf_pos_gap_m4v9
      have hPle : Real.exp (-(1 * (Real.pi / 4) * (t₂ + 1))) ≤ 7 / 5 := by
        have harg : -(1 * (Real.pi / 4) * (t₂ + 1)) ≤ 19 * Real.pi / 192 := by
          calc
            -(1 * (Real.pi / 4) * (t₂ + 1)) = (Real.pi / 4) * (-(t₂ + 1)) := by ring
            _ ≤ (Real.pi / 4) * (19 / 48) := by gcongr; linarith
            _ = 19 * Real.pi / 192 := by ring
        exact (Real.exp_le_exp.mpr harg).trans d431_exp_19pi_192_le_7_5
      have hR2 : ‖r ^ (s t₂)‖ = ‖r ^ (s (-1))‖ * Real.exp (-(1 * (Real.pi / 4) * (t₂ + 1))) := by
        simpa only [hσ1eq] using hP t₂
      have hR2le : ‖r ^ (s t₂)‖ ≤ ‖r ^ (s (-1))‖ * (7 / 5) := by
        rw [hR2]
        exact mul_le_mul_of_nonneg_left hPle (norm_nonneg _)
      have hJinf_t1_eq : ‖Jinf t₁‖ = Real.sqrt Real.pi * ((2 : ℝ) ^ (-(1 / 4 : ℝ)) * Real.exp (-((1 : ℝ) * (Real.pi / 4) * t₁)) / Real.sqrt (Real.cosh (Real.pi * t₁))) := by
        simpa only [hσ1eq] using hJinf₁
      have hJinf0_eq : ‖Jinf (-1)‖ = Real.sqrt Real.pi * ((2 : ℝ) ^ (-(1 / 4 : ℝ)) * Real.exp (-((1 : ℝ) * (Real.pi / 4) * (-1))) / Real.sqrt (Real.cosh (Real.pi * (-1)))) := by
        simpa only [hσ1eq] using hJinf₀
      have hcoef : (25 / 24 : ℝ) * (31 / 5) * (‖Jinf t₁‖ + 3 * Real.sqrt Real.pi / (16 * Real.pi ^ 2)) + (43 / 10 : ℝ) ≤ (120 / 7 : ℝ) * (‖Jinf (-1)‖ - 3 * Real.sqrt Real.pi / (16 * Real.pi ^ 2)) := by
        rw [hJinf_t1_eq, hJinf0_eq]
        nlinarith [hJb, hgap]
      calc
        ‖r ^ (s t₂)‖ * ((25 / 24 : ℝ) * (31 / 5) *
            (‖Jinf t₁‖ + 3 * Real.sqrt Real.pi / (16 * Real.pi ^ 2)) + (43 / 10 : ℝ))
          ≤ (‖r ^ (s (-1))‖ * (7 / 5)) *
            ((120 / 7 : ℝ) * (‖Jinf (-1)‖ - 3 * Real.sqrt Real.pi / (16 * Real.pi ^ 2))) := by
            exact mul_le_mul hR2le hcoef (by positivity) (by positivity)
        _ = 24 * ‖r ^ (s (-1))‖ *
            (‖Jinf (-1)‖ - 3 * Real.sqrt Real.pi / (16 * Real.pi ^ 2)) := by ring
    · have hσm1eq : σ = -1 := hσm1
      rw [hσm1eq] at hJinf₁ hJinf₀
      have hJb := d431_Jinf_plus_E_neg_le h₁lo h₁hi
      have hgap := d431_Jinf_neg_gap
      have hPle : Real.exp (-((-1) * (Real.pi / 4) * (t₂ + 1))) ≤ 3 / 4 := by
        have harg : -((-1) * (Real.pi / 4) * (t₂ + 1)) ≤ -(3 * Real.pi / 32) := by
          calc
            -((-1) * (Real.pi / 4) * (t₂ + 1)) = (Real.pi / 4) * (t₂ + 1) := by ring
            _ ≤ (Real.pi / 4) * (-(3 / 8)) := by gcongr; linarith
            _ = -(3 * Real.pi / 32) := by ring
        exact (Real.exp_le_exp.mpr harg).trans d431_exp_neg_3pi_32_le_3_4
      have hR2 : ‖r ^ (s t₂)‖ = ‖r ^ (s (-1))‖ * Real.exp (-((-1) * (Real.pi / 4) * (t₂ + 1))) := by
        simpa only [hσm1eq] using hP t₂
      have hR2le : ‖r ^ (s t₂)‖ ≤ ‖r ^ (s (-1))‖ * (3 / 4) := by
        rw [hR2]
        exact mul_le_mul_of_nonneg_left hPle (norm_nonneg _)
      have hJinf_t1_eq : ‖Jinf t₁‖ = Real.sqrt Real.pi * ((2 : ℝ) ^ (-(1 / 4 : ℝ)) * Real.exp (-((-1 : ℝ) * (Real.pi / 4) * t₁)) / Real.sqrt (Real.cosh (Real.pi * t₁))) := by
        simpa only [hσm1eq] using hJinf₁
      have hJinf0_eq : ‖Jinf (-1)‖ = Real.sqrt Real.pi * ((2 : ℝ) ^ (-(1 / 4 : ℝ)) * Real.exp (-((-1 : ℝ) * (Real.pi / 4) * (-1))) / Real.sqrt (Real.cosh (Real.pi * (-1)))) := by
        simpa only [hσm1eq] using hJinf₀
      have hcoef : (25 / 24 : ℝ) * (31 / 5) * (‖Jinf t₁‖ + 3 * Real.sqrt Real.pi / (16 * Real.pi ^ 2)) + (43 / 10 : ℝ) ≤ (32 : ℝ) * (‖Jinf (-1)‖ - 3 * Real.sqrt Real.pi / (16 * Real.pi ^ 2)) := by
        rw [hJinf_t1_eq, hJinf0_eq]
        nlinarith [hJb, hgap]
      calc
        ‖r ^ (s t₂)‖ * ((25 / 24 : ℝ) * (31 / 5) *
            (‖Jinf t₁‖ + 3 * Real.sqrt Real.pi / (16 * Real.pi ^ 2)) + (43 / 10 : ℝ))
          ≤ (‖r ^ (s (-1))‖ * (3 / 4)) *
            ((32 : ℝ) * (‖Jinf (-1)‖ - 3 * Real.sqrt Real.pi / (16 * Real.pi ^ 2))) := by
            exact mul_le_mul hR2le hcoef (by positivity) (by positivity)
        _ = 24 * ‖r ^ (s (-1))‖ *
            (‖Jinf (-1)‖ - 3 * Real.sqrt Real.pi / (16 * Real.pi ^ 2)) := by ring
  have hs0 : (1 / 2 : ℂ) - Complex.I = s (-1) := by
    dsimp [s]
    push_cast
    ring
  rw [hs0]
  have hQ0_eq : ‖mellin (fun u : ℝ => (Real.exp (-u ^ 2 / 2) : ℂ) * Complex.exp (2 * Real.pi * Complex.I * (((δ * u : ℝ)) : ℂ))) (s (-1))‖ = W ^ (-(1 / 2 : ℝ)) * ‖r ^ (s (-1))‖ * ‖J (-1)‖ := hrepNorm (-1)
  calc
    _ ≤ W ^ (-(1 / 2 : ℝ)) * |t₁ - t₂| *
        (‖r ^ (s t₂)‖ * ((25 / 24 : ℝ) * (31 / 5) *
          (‖Jinf t₁‖ + 3 * Real.sqrt Real.pi / (16 * Real.pi ^ 2)) + (43 / 10 : ℝ))) := hmain
    _ ≤ W ^ (-(1 / 2 : ℝ)) * |t₁ - t₂| *
        (24 * ‖r ^ (s (-1))‖ *
          (‖Jinf (-1)‖ - 3 * Real.sqrt Real.pi / (16 * Real.pi ^ 2))) := by gcongr
    _ ≤ W ^ (-(1 / 2 : ℝ)) * |t₁ - t₂| *
        (24 * ‖r ^ (s (-1))‖ * ‖J (-1)‖) := by gcongr
    _ = 24 * |t₁ - t₂| * ‖mellin (fun u : ℝ => (Real.exp (-u ^ 2 / 2) : ℂ) *
        Complex.exp (2 * Real.pi * Complex.I * (((δ * u : ℝ)) : ℂ))) (s (-1))‖ := by
      rw [hQ0_eq]
      ring

open MeasureTheory Set Filter Topology in
private theorem nbglw_norm_deriv_le_of_lipschitzOn_Icc_m4v9 {f : ℝ → ℂ} {f' : ℂ} {a b x C : ℝ} (hf : HasDerivAt f f' x) (hab : a < b) (hx : x ∈ Set.Icc a b) (hlip : ∀ y ∈ Set.Icc a b, ‖f y - f x‖ ≤ C * |y - x|) : ‖f'‖ ≤ C := by
  refine le_of_forall_pos_le_add fun ε hε => ?_
  have hrem0 := Asymptotics.isLittleO_iff.1 (hasDerivAt_iff_isLittleO_nhds_zero.1 hf) hε
  by_cases hxb : x < b
  · have hgeo : ∀ᶠ y in 𝓝[>] (0 : ℝ), y ∈ Set.Ioo 0 (b - x) :=
      Ioo_mem_nhdsGT (by linarith)
    have hrem : ∀ᶠ y in 𝓝[>] (0 : ℝ), ‖f (x + y) - f x - y • f'‖ ≤ ε * ‖y‖ :=
      hrem0.filter_mono nhdsWithin_le_nhds
    have hl : ∀ᶠ y in 𝓝[>] (0 : ℝ), ‖f (x + y) - f x‖ ≤ C * |y| := by
      filter_upwards [hgeo] with y hy
      have hb := hlip (x + y) ⟨by linarith [hx.1, hy.1], by linarith [hx.2, hy.2]⟩
      simpa only [add_sub_cancel_left] using hb
    rcases (hgeo.and (hrem.and hl)).exists with ⟨y, hy, hry, hly⟩
    have htri : ‖y • f'‖ ≤ (C + ε) * ‖y‖ := by
      calc
        ‖y • f'‖ ≤ ‖f (x + y) - f x‖ + ‖f (x + y) - f x - y • f'‖ :=
          norm_le_insert _ _
        _ ≤ C * |y| + ε * ‖y‖ := add_le_add hly hry
        _ = (C + ε) * ‖y‖ := by rw [Real.norm_eq_abs]; ring
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hy.1] at htri
    apply (mul_le_mul_iff_of_pos_right hy.1).mp
    nlinarith
  · have hax : a < x := by
      have hxb' : x = b := le_antisymm hx.2 (le_of_not_gt hxb)
      linarith
    have hgeo : ∀ᶠ y in 𝓝[<] (0 : ℝ), y ∈ Set.Ioo (a - x) 0 :=
      Ioo_mem_nhdsLT (by linarith)
    have hrem : ∀ᶠ y in 𝓝[<] (0 : ℝ), ‖f (x + y) - f x - y • f'‖ ≤ ε * ‖y‖ :=
      hrem0.filter_mono nhdsWithin_le_nhds
    have hl : ∀ᶠ y in 𝓝[<] (0 : ℝ), ‖f (x + y) - f x‖ ≤ C * |y| := by
      filter_upwards [hgeo] with y hy
      have hb := hlip (x + y) ⟨by linarith [hx.1, hy.1], by linarith [hx.2, hy.2]⟩
      simpa only [add_sub_cancel_left] using hb
    rcases (hgeo.and (hrem.and hl)).exists with ⟨y, hy, hry, hly⟩
    have htri : ‖y • f'‖ ≤ (C + ε) * ‖y‖ := by
      calc
        ‖y • f'‖ ≤ ‖f (x + y) - f x‖ + ‖f (x + y) - f x - y • f'‖ :=
          norm_le_insert _ _
        _ ≤ C * |y| + ε * ‖y‖ := add_le_add hly hry
        _ = (C + ε) * ‖y‖ := by rw [Real.norm_eq_abs]; ring
    rw [norm_smul, Real.norm_eq_abs, abs_of_neg hy.2] at htri
    apply (mul_le_mul_iff_of_pos_right (neg_pos.mpr hy.2)).mp
    nlinarith


private theorem nbglw_exists_local_Icc_high_m4v9 {t : ℝ}
    (hlo : -(67 / 48) ≤ t) (hhi : t ≤ -(11 / 8)) :
    ∃ a b : ℝ, a < b ∧ t ∈ Set.Icc a b ∧
      Set.Icc a b ⊆ Set.Icc (-(67 / 48)) (-(11 / 8)) ∧
      ∀ y ∈ Set.Icc a b, |y - t| ≤ 1 / 192 := by
  by_cases h₁ : t ≤ -(89 / 64)
  · refine ⟨-(67 / 48), -(89 / 64), by norm_num, ⟨hlo, h₁⟩, ?_, ?_⟩
    · intro y hy
      exact ⟨by linarith [hy.1], by linarith [hy.2]⟩
    · intro y hy
      rw [abs_le]
      constructor <;> norm_num at * <;> linarith [hy.1, hy.2, hlo, h₁]
  · by_cases h₂ : t ≤ -(133 / 96)
    · refine ⟨-(89 / 64), -(133 / 96), by norm_num, ⟨by linarith, h₂⟩, ?_, ?_⟩
      · intro y hy
        exact ⟨by linarith [hy.1], by linarith [hy.2]⟩
      · intro y hy
        rw [abs_le]
        constructor <;> norm_num at * <;> linarith [hy.1, hy.2, h₁, h₂]
    · by_cases h₃ : t ≤ -(265 / 192)
      · refine ⟨-(133 / 96), -(265 / 192), by norm_num, ⟨by linarith, h₃⟩, ?_, ?_⟩
        · intro y hy
          exact ⟨by linarith [hy.1], by linarith [hy.2]⟩
        · intro y hy
          rw [abs_le]
          constructor <;> norm_num at * <;> linarith [hy.1, hy.2, h₂, h₃]
      · refine ⟨-(265 / 192), -(11 / 8), by norm_num, ⟨by linarith, hhi⟩, ?_, ?_⟩
        · intro y hy
          exact ⟨by linarith [hy.1], by linarith [hy.2]⟩
        · intro y hy
          rw [abs_le]
          constructor <;> norm_num at * <;> linarith [hy.1, hy.2, h₃, hhi]

private theorem nbglw_gaussianMellin_hasDerivAt_m4v9 (δ t : ℝ) : HasDerivAt (fun u : ℝ => gaussianMellin δ ((1 / 2 : ℂ) + (u : ℝ) * Complex.I)) (mellin (fun x : ℝ => Real.log x • ((exp (-x ^ 2 / 2) : ℂ) * e (δ * x))) ((1 / 2 : ℂ) + (t : ℝ) * Complex.I) * Complex.I) t := by
  have h₁ : HasDerivAt (fun u : ℝ => (1 / 2 : ℂ) + (u : ℂ) * Complex.I) (1 * Complex.I) t :=
    ((hasDerivAt_id t).ofReal_comp.mul_const Complex.I).const_add (1 / 2 : ℂ)
  have h₂ := gaussianMellin_hasDerivAt_log δ
    (s := (1 / 2 : ℂ) + (t : ℝ) * Complex.I) (by simp)
  have h := h₂.comp t h₁
  rw [one_mul] at h
  simpa only [Function.comp_def] using h

/-- LEAF: size of the log weighted transform on the window, P0014 page 43, proof of display 4.43:
for `|δ| ≤ 100` and ordinates from minus sixty seven forty eighths to minus eleven eighths, the
Mellin transform of `log x` times the twisted Gaussian at `1/2 + i t` has norm at most 24 times the
norm of F_delta at `1/2 - i`. HARD: uniform in the parameter; numerically at most 6.16 times. -/
theorem negative_bottom_gaussian_lower_window_mid_high_log_mellin_le (δ : ℝ) (hδ : |δ| ≤ 100)
    {t : ℝ} (hlo : -(67 / 48) ≤ t) (hhi : t ≤ -(11 / 8)) :
    ‖mellin (fun x : ℝ => Real.log x • ((exp (-x ^ 2 / 2) : ℂ) * e (δ * x)))
        ((1 / 2 : ℂ) + (t : ℝ) * Complex.I)‖ ≤
      24 * ‖gaussianMellin δ ((1 / 2 : ℂ) - Complex.I)‖ := by
  obtain ⟨a, b, hab, ht, hsub, hdist⟩ := nbglw_exists_local_Icc_high_m4v9 hlo hhi
  have hder := nbglw_gaussianMellin_hasDerivAt_m4v9 δ t
  have hbound := nbglw_norm_deriv_le_of_lipschitzOn_Icc_m4v9
    (C := 24 * ‖gaussianMellin δ ((1 / 2 : ℂ) - Complex.I)‖) hder hab ht (by
    intro y hy
    have hyG := hsub hy
    rcases le_total |δ| 1 with hsmall | hlarge
    · have h := TestSD.small_delta_vals_p1 δ hsmall hyG.1 hyG.2 hlo hhi
      simpa only [p1_mellinVal_eq_gaussianMellin, mul_assoc, mul_comm, mul_left_comm] using h
    · have h := nbglw_large_delta_lipschitz_m4v9 hlarge hδ hyG.1 hyG.2 hlo hhi (hdist y hy)
      simpa only [gaussianMellin, e, mul_assoc, mul_comm, mul_left_comm] using h)
  rwa [norm_mul, Complex.norm_I, mul_one] at hbound

/-- The statement of `negative_bottom_gaussian_lower_window_mid_high_lipschitz_small_delta`, by the
mean value theorem on the window from the two leaves. -/
theorem negative_bottom_gaussian_lower_window_mid_high_lipschitz_small_delta_split (δ : ℝ)
    (hδ : |δ| ≤ 100) {t₁ t₂ : ℝ}
    (h₁lo : -(67 / 48) ≤ t₁) (h₁hi : t₁ ≤ -(11 / 8))
    (h₂lo : -(67 / 48) ≤ t₂) (h₂hi : t₂ ≤ -(11 / 8)) :
    ‖gaussianMellin δ ((1 / 2 : ℂ) + (t₁ : ℝ) * Complex.I) -
        gaussianMellin δ ((1 / 2 : ℂ) + (t₂ : ℝ) * Complex.I)‖ ≤
      24 * |t₁ - t₂| * ‖gaussianMellin δ ((1 / 2 : ℂ) - Complex.I)‖ := by
  set D : ℂ → ℂ := fun s =>
    mellin (fun x : ℝ => Real.log x • ((exp (-x ^ 2 / 2) : ℂ) * e (δ * x))) s with hD
  have hder : ∀ t : ℝ, HasDerivAt (fun u : ℝ => gaussianMellin δ ((1 / 2 : ℂ) + (u : ℝ) * Complex.I))
      (D ((1 / 2 : ℂ) + (t : ℝ) * Complex.I) * Complex.I) t := by
    intro t
    have h1 : HasDerivAt (fun u : ℝ => (1 / 2 : ℂ) + (u : ℂ) * Complex.I) (1 * Complex.I) t :=
      ((hasDerivAt_id t).ofReal_comp.mul_const Complex.I).const_add (1 / 2 : ℂ)
    have h2 := gaussianMellin_hasDerivAt_log δ (s := (1 / 2 : ℂ) + (t : ℝ) * Complex.I) (by simp)
    have := h2.comp t h1
    rw [one_mul] at this
    exact this
  have hconv : Convex ℝ (Set.Icc (-(67 / 48) : ℝ) (-(11 / 8))) := convex_Icc _ _
  have key := hconv.norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := fun u : ℝ => gaussianMellin δ ((1 / 2 : ℂ) + (u : ℝ) * Complex.I))
    (f' := fun t => D ((1 / 2 : ℂ) + (t : ℝ) * Complex.I) * Complex.I)
    (C := 24 * ‖gaussianMellin δ ((1 / 2 : ℂ) - Complex.I)‖)
    (fun x _ => (hder x).hasDerivWithinAt)
    (fun x hx => by
      rw [norm_mul, Complex.norm_I, mul_one]
      exact negative_bottom_gaussian_lower_window_mid_high_log_mellin_le δ hδ hx.1 hx.2)
    (x := t₂) (y := t₁) ⟨h₂lo, h₂hi⟩ ⟨h₁lo, h₁hi⟩
  rw [Real.norm_eq_abs] at key
  linarith [key]

end LeanLab.HelfgottMajor.Decomp431a
