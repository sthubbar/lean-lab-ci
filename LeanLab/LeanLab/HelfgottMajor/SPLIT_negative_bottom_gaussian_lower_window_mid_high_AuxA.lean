import LeanLab.HelfgottMajor.SPLIT_negative_bottom_gaussian_lower_window_mid

namespace LeanLab.HelfgottMajor.Decomp431a

open Real Complex MeasureTheory Filter Set
open scoped Topology

set_option maxHeartbeats 1000000 in
theorem wrap_norm_J_inf_eq {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) (t : ℝ) :
    ‖(∫ v : ℝ in Set.Ioi (0 : ℝ),
        (v : ℂ) ^ (((1 / 2 : ℂ) + (t : ℝ) * Complex.I) - 1) *
          Complex.exp (-((1 - (σ : ℂ) * Complex.I) * (v : ℂ))))‖ =
      Real.sqrt Real.pi *
        ((2 : ℝ) ^ (-(1 / 4 : ℝ)) * Real.exp (-(σ * (Real.pi / 4) * t)) /
          Real.sqrt (Real.cosh (Real.pi * t))) := by
  let rayWeight (σ τ : ℝ) : ℂ :=
    1 + ((τ * σ : ℝ) : ℂ) * Complex.I
  let rayExp (z₀ : ℂ) (α σ τ r : ℝ) : ℂ :=
    -((α : ℂ) * rayWeight σ τ ^ 2 * (r : ℂ) ^ 2) - z₀ * rayWeight σ τ * (r : ℂ)
  let rayIntegrand (s z₀ : ℂ) (α σ τ r : ℝ) : ℂ :=
    rayWeight σ τ ^ s * (r : ℂ) ^ (s - 1) * Complex.exp (rayExp z₀ α σ τ r)
  let rayPrim (s z₀ : ℂ) (α σ τ r : ℝ) : ℂ :=
    rayWeight σ τ ^ s * (r : ℂ) ^ s * Complex.exp (rayExp z₀ α σ τ r)
  let J_int (σ W : ℝ) (s : ℂ) : ℂ :=
    ∫ v : ℝ in Ioi 0,
      (v : ℂ) ^ (s - 1) * Complex.exp (-((1 - (σ : ℂ) * Complex.I) * (v : ℂ))) *
        Complex.exp (-Complex.I * ↑(σ * (v / W) ^ 2))
  let J_inf (σ : ℝ) (s : ℂ) : ℂ :=
    ∫ v : ℝ in Ioi 0, (v : ℂ) ^ (s - 1) * Complex.exp (-((1 - (σ : ℂ) * Complex.I) * (v : ℂ)))
  have integrableOn_rpow_mul_exp_neg_mul_Ioi {a c : ℝ} (ha : 0 < a) (hc : 0 < c) :
      IntegrableOn (fun r : ℝ => r ^ (a - 1) * Real.exp (-(c * r))) (Ioi 0) := by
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
  have exp_neg_mul_sq_le (α r : ℝ) (_hα : 0 ≤ α) :
      Real.exp (-(α * r ^ 2)) ≤ Real.exp (α / 4) * Real.exp (-(α * r)) := by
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
  have norm_rayWeight_sq (σ τ : ℝ) (hσ : σ ^ 2 = 1) :
      ‖rayWeight σ τ‖ ^ 2 = 1 + τ ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp [rayWeight]
    linear_combination τ ^ 2 * hσ
  have norm_rayWeight_le_two (σ τ : ℝ) (hσ : σ ^ 2 = 1) (hτ0 : -1 ≤ τ) (hτ1 : τ ≤ 1) :
      ‖rayWeight σ τ‖ ≤ 2 := by
    have hnorm_sq := norm_rayWeight_sq σ τ hσ
    nlinarith [norm_nonneg (rayWeight σ τ), hnorm_sq, sq_nonneg τ, hτ0, hτ1]
  have norm_rayWeight_ge_one (σ τ : ℝ) :
      1 ≤ ‖rayWeight σ τ‖ := by
    have hre : (rayWeight σ τ).re = 1 := by simp [rayWeight]
    linarith [Complex.re_le_norm (rayWeight σ τ)]
  have norm_rayWeight_cpow_le {s : ℂ} (hre : s.re = 1 / 2) (σ τ : ℝ)
      (hσ : σ ^ 2 = 1) (hτ0 : -1 ≤ τ) (hτ1 : τ ≤ 1) :
      ‖rayWeight σ τ ^ s‖ ≤ 2 * Real.exp (|s.im| * Real.pi) := by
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
  have rayExp_re (z₀ : ℂ) (α σ τ r : ℝ) (hσ : σ ^ 2 = 1) :
      (rayExp z₀ α σ τ r).re = -(α * (1 - τ ^ 2) * r ^ 2) - (z₀.re - τ * σ * z₀.im) * r := by
    simp only [rayExp, rayWeight, sq]
    simp
    linear_combination α * r ^ 2 * τ ^ 2 * hσ
  have norm_rayIntegrand_eq {s z₀ : ℂ} (hre : s.re = 1 / 2) (α σ τ : ℝ) (hσ : σ ^ 2 = 1)
      {r : ℝ} (hr : 0 < r) :
      ‖rayIntegrand s z₀ α σ τ r‖ =
        ‖rayWeight σ τ ^ s‖ * r ^ (-(1 / 2 : ℝ)) *
          Real.exp (-(α * (1 - τ ^ 2) * r ^ 2) - (z₀.re - τ * σ * z₀.im) * r) := by
    simp only [rayIntegrand, norm_mul, Complex.norm_exp, rayExp_re z₀ α σ τ r hσ]
    rw [Complex.norm_cpow_eq_rpow_re_of_pos hr]
    have hs1 : (s - 1).re = -(1 / 2 : ℝ) := by simp [hre]; norm_num
    rw [hs1]
  have norm_rayPrim_eq {s z₀ : ℂ} (hre : s.re = 1 / 2) (α σ τ : ℝ) (hσ : σ ^ 2 = 1)
      {r : ℝ} (hr : 0 < r) :
      ‖rayPrim s z₀ α σ τ r‖ =
        ‖rayWeight σ τ ^ s‖ * r ^ (1 / 2 : ℝ) *
          Real.exp (-(α * (1 - τ ^ 2) * r ^ 2) - (z₀.re - τ * σ * z₀.im) * r) := by
    simp only [rayPrim, norm_mul, Complex.norm_exp, rayExp_re z₀ α σ τ r hσ]
    rw [Complex.norm_cpow_eq_rpow_re_of_pos hr, hre]
  have hasDerivAt_rayWeight (σ τ : ℝ) :
      HasDerivAt (fun u : ℝ => rayWeight σ u) ((σ : ℂ) * Complex.I) τ := by
    unfold rayWeight
    have h1 : HasDerivAt (fun u : ℝ => ((u * σ : ℝ) : ℂ)) (σ : ℂ) τ := by
      have := (hasDerivAt_id τ).mul_const σ
      simpa using this.ofReal_comp
    simpa using (h1.mul_const Complex.I).const_add (1 : ℂ)
  have hasDerivAt_rayIntegrand_tau (s z₀ : ℂ) (α σ τ : ℝ) {r : ℝ} (_hr : 0 < r) :
      HasDerivAt (fun u : ℝ => rayIntegrand s z₀ α σ u r)
        (((σ : ℂ) * Complex.I / rayWeight σ τ) *
          ((s - 2 * (α : ℂ) * rayWeight σ τ ^ 2 * (r : ℂ) ^ 2 - z₀ * rayWeight σ τ * (r : ℂ)) *
            rayIntegrand s z₀ α σ τ r)) τ := by
    have hw := hasDerivAt_rayWeight σ τ
    have hws : HasDerivAt (fun u : ℝ => rayWeight σ u ^ s)
        (s * rayWeight σ τ ^ (s - 1) * ((σ : ℂ) * Complex.I)) τ :=
      (Complex.hasStrictDerivAt_cpow_const (rayWeight_mem_slitPlane σ τ)).hasDerivAt.comp τ hw
    have hw2 : HasDerivAt (fun u : ℝ => rayWeight σ u ^ 2)
        (2 * rayWeight σ τ * ((σ : ℂ) * Complex.I)) τ := by
      simpa [sq] using (hw.fun_mul hw).congr_deriv (by ring)
    have hexp_arg : HasDerivAt (fun u : ℝ => rayExp z₀ α σ u r)
        (-((α : ℂ) * (2 * rayWeight σ τ * ((σ : ℂ) * Complex.I)) * (r : ℂ) ^ 2) -
          z₀ * ((σ : ℂ) * Complex.I) * (r : ℂ)) τ := by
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
      s * rayWeight σ τ ^ (s - 1) * (↑σ * I) * ↑r ^ (s - 1) * cexp (rayExp z₀ α σ τ r) +
          rayWeight σ τ ^ s * ↑r ^ (s - 1) *
            (cexp (rayExp z₀ α σ τ r) *
              (-(↑α * (2 * rayWeight σ τ * (↑σ * I)) * ↑r ^ 2) - z₀ * (↑σ * I) * ↑r))
        = (↑σ * I * (rayWeight σ τ)⁻¹) *
            ((s * (rayWeight σ τ ^ (s - 1) * rayWeight σ τ) -
              (2 * ↑α * rayWeight σ τ ^ 2 * ↑r ^ 2 + z₀ * rayWeight σ τ * ↑r) * rayWeight σ τ ^ s) *
              ↑r ^ (s - 1) * cexp (rayExp z₀ α σ τ r)) := by
          field_simp [hw_ne]
          ring
      _ = ↑σ * I * (rayWeight σ τ)⁻¹ *
            ((s - 2 * ↑α * rayWeight σ τ ^ 2 * ↑r ^ 2 - z₀ * rayWeight σ τ * ↑r) *
              (rayWeight σ τ ^ s * ↑r ^ (s - 1) * cexp (rayExp z₀ α σ τ r))) := by
          rw [← hws_split]
          ring
  have hasDerivAt_rayPrim_r (s z₀ : ℂ) (hs : s ≠ 0) (α σ τ : ℝ) {r : ℝ} (hr : 0 < r) :
      HasDerivAt (fun u : ℝ => rayPrim s z₀ α σ τ u)
        ((s - 2 * (α : ℂ) * rayWeight σ τ ^ 2 * (r : ℂ) ^ 2 - z₀ * rayWeight σ τ * (r : ℂ)) *
          rayIntegrand s z₀ α σ τ r) r := by
    have hrs : HasDerivAt (fun u : ℝ => (u : ℂ) ^ s) (s * (r : ℂ) ^ (s - 1)) r :=
      hasDerivAt_ofReal_cpow_const hr.ne' hs
    have hr1 : HasDerivAt (fun u : ℝ => (u : ℂ)) 1 r := by
      simpa using (hasDerivAt_id r).ofReal_comp
    have hr2 : HasDerivAt (fun u : ℝ => (u : ℂ) ^ 2) (2 * (r : ℂ)) r := by
      simpa [sq] using (hr1.fun_mul hr1).congr_deriv (by ring)
    have hexp_arg : HasDerivAt (fun u : ℝ => rayExp z₀ α σ τ u)
        (-((α : ℂ) * rayWeight σ τ ^ 2 * (2 * (r : ℂ))) - z₀ * rayWeight σ τ * 1) r := by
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
  have ray_rotation_eq {s z₀ : ℂ} (hre : s.re = 1 / 2) {α σ : ℝ}
      (hα : 0 ≤ α) (hσ : σ ^ 2 = 1) (hz_re : 0 ≤ z₀.re)
      (hW : 0 < -σ * z₀.im) (h0_decay : 0 < α ∨ 0 < z₀.re) :
      ∫ r : ℝ in Ioi 0, rayIntegrand s z₀ α σ 0 r =
        ∫ r : ℝ in Ioi 0, rayIntegrand s z₀ α σ 1 r := by
    let W := -σ * z₀.im
    let H : ℝ → ℂ := fun τ => ∫ r : ℝ in Ioi 0, rayIntegrand s z₀ α σ τ r
    let Cw : ℝ := 2 * Real.exp (|s.im| * Real.pi)
    have hCw_pos : 0 < Cw := by dsimp [Cw]; positivity
    have hs_ne : s ≠ 0 := by
      intro h; rw [h, zero_re] at hre; norm_num at hre
    have hlin : ∀ τ : ℝ, z₀.re - τ * σ * z₀.im = z₀.re + τ * W := by
      intro τ; dsimp [W]; ring
    have hmeas : ∀ τ : ℝ, AEStronglyMeasurable (fun r : ℝ => rayIntegrand s z₀ α σ τ r)
        (volume.restrict (Ioi 0)) := by
      intro τ
      refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi
      refine ContinuousOn.mul (ContinuousOn.mul continuousOn_const ?_) ?_
      · intro r hr
        exact (continuousAt_ofReal_cpow_const _ _ (Or.inr (ne_of_gt hr))).continuousWithinAt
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
      let F' : ℝ → ℝ → ℂ := fun τ r =>
        ((σ : ℂ) * Complex.I / rayWeight σ τ) *
          ((s - 2 * (α : ℂ) * rayWeight σ τ ^ 2 * (r : ℂ) ^ 2 - z₀ * rayWeight σ τ * (r : ℂ)) *
            rayIntegrand s z₀ α σ τ r)
      let bound : ℝ → ℝ := fun r =>
        2 * Cw * (‖s‖ * r ^ (1 / 2 - 1 : ℝ) + 8 * α * r ^ (5 / 2 - 1 : ℝ) + 2 * ‖z₀‖ * r ^ (3 / 2 - 1 : ℝ)) *
          Real.exp (-(c * r))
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
            exact (continuousAt_ofReal_cpow_const _ _ (Or.inr (ne_of_gt hr))).continuousWithinAt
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
        have h_poly : ‖s - 2 * (α : ℂ) * rayWeight σ τ ^ 2 * (r : ℂ) ^ 2 - z₀ * rayWeight σ τ * (r : ℂ)‖ ≤
            ‖s‖ + 8 * α * r ^ 2 + 2 * ‖z₀‖ * r := by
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
        have h_in1 : ‖rayWeight σ τ ^ s‖ * r ^ (-(1 / 2 : ℝ)) *
            Real.exp (-(α * (1 - τ ^ 2) * r ^ 2) - (z₀.re + τ * W) * r) ≤
              Cw * r ^ (-(1 / 2 : ℝ)) * Real.exp (-(c * r)) := by
          have hrn : 0 ≤ r ^ (-(1 / 2 : ℝ)) := Real.rpow_nonneg hr0.le _
          exact mul_le_mul (mul_le_mul_of_nonneg_right hws_le hrn) hexp_le (Real.exp_nonneg _)
            (mul_nonneg hCw_pos.le hrn)
        have h_in2 : ‖s - 2 * ↑α * rayWeight σ τ ^ 2 * ↑r ^ 2 - z₀ * rayWeight σ τ * ↑r‖ *
            (‖rayWeight σ τ ^ s‖ * r ^ (-(1 / 2 : ℝ)) *
              Real.exp (-(α * (1 - τ ^ 2) * r ^ 2) - (z₀.re + τ * W) * r)) ≤
            (‖s‖ + 8 * α * r ^ 2 + 2 * ‖z₀‖ * r) * (Cw * r ^ (-(1 / 2 : ℝ)) * Real.exp (-(c * r))) :=
          mul_le_mul h_poly h_in1 (by positivity) (by positivity)
        calc
          ‖(σ : ℂ) * I‖ / ‖rayWeight σ τ‖ *
              (‖s - 2 * ↑α * rayWeight σ τ ^ 2 * ↑r ^ 2 - z₀ * rayWeight σ τ * ↑r‖ *
                (‖rayWeight σ τ ^ s‖ * r ^ (-(1 / 2 : ℝ)) *
                  Real.exp (-(α * (1 - τ ^ 2) * r ^ 2) - (z₀.re + τ * W) * r)))
            ≤ 2 * ((‖s‖ + 8 * α * r ^ 2 + 2 * ‖z₀‖ * r) * (Cw * r ^ (-(1 / 2 : ℝ)) * Real.exp (-(c * r)))) :=
              mul_le_mul h_pref h_in2 (by positivity) (by norm_num)
          _ = 2 * Cw * (‖s‖ * r ^ (-(1 / 2 : ℝ)) + 8 * α * (r ^ 2 * r ^ (-(1 / 2 : ℝ))) +
                2 * ‖z₀‖ * (r * r ^ (-(1 / 2 : ℝ)))) * Real.exp (-(c * r)) := by ring
          _ = bound r := by rw [hr2, hr1, hr0']
      have hdiff : ∀ᵐ r ∂volume.restrict (Ioi 0), ∀ τ ∈ Ioo ε 1,
          HasDerivAt (fun u => rayIntegrand s z₀ α σ u r) (F' τ r) τ := by
        rw [ae_restrict_iff' measurableSet_Ioi]
        filter_upwards with r hr τ _
        exact hasDerivAt_rayIntegrand_tau s z₀ α σ τ hr
      obtain ⟨hF'_int, hH_deriv⟩ := hasDerivAt_integral_of_dominated_loc_of_deriv_le
        hnhds (Eventually.of_forall hmeas) hF_int hF'_meas hdom hbound_int hdiff
      let G' : ℝ → ℂ := fun r =>
        (s - 2 * (α : ℂ) * rayWeight σ τ₀ ^ 2 * (r : ℂ) ^ 2 - z₀ * rayWeight σ τ₀ * (r : ℂ)) *
          rayIntegrand s z₀ α σ τ₀ r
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
        have hexp_le : Real.exp (-(α * (1 - τ ^ 2) * r ^ 2) - (z₀.re + τ * W) * r) ≤
            Real.exp (α / 4) * Real.exp (-(c₀ * r)) := by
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
  have gamma_ray_eq {s : ℂ} (hre : s.re = 1 / 2) {σ : ℝ} (hσ : σ ^ 2 = 1) :
      ∫ v : ℝ in Ioi 0, (v : ℂ) ^ (s - 1) * Complex.exp (-((1 - (σ : ℂ) * Complex.I) * (v : ℂ))) =
        rayWeight σ 1 ^ s * ((1 / 2 : ℂ) ^ s * Complex.Gamma s) := by
    let z₀ : ℂ := 1 - (σ : ℂ) * Complex.I
    have hz_re : 0 ≤ z₀.re := by simp [z₀]
    have hW : 0 < -σ * z₀.im := by
      have : -σ * z₀.im = σ ^ 2 := by simp [z₀]; ring
      rw [this, hσ]; norm_num
    have hrot := ray_rotation_eq (s := s) (z₀ := z₀) (α := 0) (σ := σ)
      hre (by norm_num) hσ hz_re hW (Or.inr (by simp [z₀]))
    have h0 : (∫ v : ℝ in Ioi 0, rayIntegrand s z₀ 0 σ 0 v) =
        ∫ v : ℝ in Ioi 0, (v : ℂ) ^ (s - 1) * Complex.exp (-((1 - (σ : ℂ) * Complex.I) * (v : ℂ))) := by
      refine setIntegral_congr_fun measurableSet_Ioi fun v _ => ?_
      simp [rayIntegrand, rayExp, rayWeight, z₀]
    have h1 : (∫ v : ℝ in Ioi 0, rayIntegrand s z₀ 0 σ 1 v) =
        rayWeight σ 1 ^ s * ∫ v : ℝ in Ioi 0, (v : ℂ) ^ (s - 1) * (Real.exp (-(2 * v)) : ℂ) := by
      rw [← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioi fun v _ => ?_
      have hσc : (σ : ℂ) ^ 2 = 1 := by exact_mod_cast hσ
      have hz_prod : z₀ * rayWeight σ 1 = 2 := by
        simp only [z₀, rayWeight, one_mul]
        calc
          (1 - (σ : ℂ) * I) * (1 + (σ : ℂ) * I) = 1 - (σ : ℂ) ^ 2 * I ^ 2 := by ring
          _ = 2 := by rw [Complex.I_sq, hσc]; ring
      dsimp only [rayIntegrand, rayExp]
      rw [Complex.ofReal_zero, zero_mul, zero_mul, neg_zero, zero_sub, hz_prod]
      rw [Complex.ofReal_exp]
      push_cast
      ring_nf
    have hgam := Complex.integral_cpow_mul_exp_neg_mul_Ioi (a := s) (r := 2)
      (by linarith : 0 < s.re) (by norm_num : (0 : ℝ) < 2)
    rw [h0, h1] at hrot
    rw [hrot]
    simpa using congrArg (rayWeight σ 1 ^ s * ·) hgam
  have norm_gamma_half_add_it (t : ℝ) :
      ‖Complex.Gamma ((1 / 2 : ℂ) + (t : ℝ) * Complex.I)‖ =
        Real.sqrt (Real.pi / Real.cosh (Real.pi * t)) := by
    let s : ℂ := (1 / 2 : ℂ) + (t : ℝ) * Complex.I
    have hconj : 1 - s = starRingEnd ℂ s := by
      simp [s, Complex.ext_iff]
      norm_num
    have href := Complex.Gamma_mul_Gamma_one_sub s
    rw [hconj, Complex.Gamma_conj] at href
    have hsin : Complex.sin (↑Real.pi * s) = (Real.cosh (Real.pi * t) : ℂ) := by
      have hpis : (↑Real.pi : ℂ) * s = ↑(Real.pi / 2) + (↑(Real.pi * t) : ℂ) * Complex.I := by
        simp [s]; ring
      rw [hpis, Complex.sin_add]
      have hs1 : Complex.sin ↑(Real.pi / 2) = 1 := by rw [← Complex.ofReal_sin, Real.sin_pi_div_two, Complex.ofReal_one]
      have hc1 : Complex.cos ↑(Real.pi / 2) = 0 := by rw [← Complex.ofReal_cos, Real.cos_pi_div_two, Complex.ofReal_zero]
      rw [hs1, hc1, one_mul, zero_mul, add_zero, Complex.cos_mul_I]
      simp [Real.cosh_eq, Complex.cosh]
    rw [hsin] at href
    have hnorm_prod : ‖Complex.Gamma s * (starRingEnd ℂ) (Complex.Gamma s)‖ =
        Real.pi / Real.cosh (Real.pi * t) := by
      have hpos : 0 < Real.pi / Real.cosh (Real.pi * t) :=
        div_pos Real.pi_pos (Real.cosh_pos _)
      have href' : Complex.Gamma s * (starRingEnd ℂ) (Complex.Gamma s) =
          ((Real.pi / Real.cosh (Real.pi * t) : ℝ) : ℂ) := by
        simpa [Complex.ofReal_div] using href
      rw [href', Complex.norm_real, Real.norm_of_nonneg hpos.le]
    rw [norm_mul, RCLike.norm_conj, ← sq] at hnorm_prod
    calc
      ‖Complex.Gamma s‖ = Real.sqrt (‖Complex.Gamma s‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
      _ = Real.sqrt (Real.pi / Real.cosh (Real.pi * t)) := by rw [hnorm_prod]
  have arg_rayWeight_one {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) :
      (rayWeight σ 1).arg = σ * (Real.pi / 4) := by
    have hpi4_pos : -(Real.pi) < Real.pi / 4 ∧ Real.pi / 4 ≤ Real.pi :=
      ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
    have hpi4_neg : -(Real.pi) < -(Real.pi / 4) ∧ -(Real.pi / 4) ≤ Real.pi :=
      ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
    rcases hσ with rfl | rfl
    · have heq : rayWeight 1 1 = (Real.sqrt 2 : ℂ) *
          (Complex.cos ↑(Real.pi / 4) + Complex.sin ↑(Real.pi / 4) * Complex.I) := by
        rw [← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_pi_div_four, Real.sin_pi_div_four]
        simp only [rayWeight, mul_one, Complex.ofReal_one]
        apply Complex.ext <;> simp <;>
          nlinarith [Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
      rw [heq, Complex.arg_mul_cos_add_sin_mul_I (Real.sqrt_pos.mpr (by norm_num)) hpi4_pos]
      ring
    · have heq : rayWeight (-1) 1 = (Real.sqrt 2 : ℂ) *
          (Complex.cos ↑(-(Real.pi / 4)) + Complex.sin ↑(-(Real.pi / 4)) * Complex.I) := by
        rw [← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_neg, Real.sin_neg,
          Real.cos_pi_div_four, Real.sin_pi_div_four]
        simp only [rayWeight, one_mul, Complex.ofReal_neg, Complex.ofReal_one]
        apply Complex.ext <;> simp <;>
          nlinarith [Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
      rw [heq, Complex.arg_mul_cos_add_sin_mul_I (Real.sqrt_pos.mpr (by norm_num)) hpi4_neg]
      ring
  have norm_rayWeight_one_cpow (t : ℝ) {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) :
      ‖rayWeight σ 1 ^ ((1 / 2 : ℂ) + (t : ℝ) * Complex.I)‖ =
        (2 : ℝ) ^ (1 / 4 : ℝ) * Real.exp (-(σ * (Real.pi / 4) * t)) := by
    let s : ℂ := (1 / 2 : ℂ) + (t : ℝ) * Complex.I
    have hσ2 : σ ^ 2 = 1 := by rcases hσ with rfl | rfl <;> norm_num
    rw [Complex.norm_cpow_of_ne_zero (rayWeight_ne_zero σ 1) s]
    have hs_re : s.re = 1 / 2 := by simp [s]
    have hs_im : s.im = t := by simp [s]
    rw [hs_re, hs_im, arg_rayWeight_one hσ]
    have hnorm : ‖rayWeight σ 1‖ = Real.sqrt 2 := by
      have hsq := norm_rayWeight_sq σ 1 hσ2
      rw [← Real.sqrt_sq (norm_nonneg _), hsq]
      norm_num
    have hrpow : (Real.sqrt 2) ^ (1 / 2 : ℝ) = (2 : ℝ) ^ (1 / 4 : ℝ) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (by norm_num)]
      norm_num
    rw [hnorm, hrpow, div_eq_mul_inv, ← Real.exp_neg]
  have norm_J_inf_eq {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) (t : ℝ) :
      ‖J_inf σ ((1 / 2 : ℂ) + (t : ℝ) * Complex.I)‖ =
        Real.sqrt Real.pi *
          ((2 : ℝ) ^ (-(1 / 4 : ℝ)) * Real.exp (-(σ * (Real.pi / 4) * t)) /
            Real.sqrt (Real.cosh (Real.pi * t))) := by
    let s : ℂ := (1 / 2 : ℂ) + (t : ℝ) * Complex.I
    have hσ2 : σ ^ 2 = 1 := by rcases hσ with rfl | rfl <;> norm_num
    have hs_re : s.re = 1 / 2 := by simp [s]
    unfold J_inf
    rw [gamma_ray_eq hs_re hσ2, norm_mul, norm_mul]
    rw [norm_rayWeight_one_cpow t hσ, norm_gamma_half_add_it t]
    have hhalf_cpow : ‖(1 / 2 : ℂ) ^ s‖ = (2 : ℝ) ^ (-(1 / 2 : ℝ)) := by
      have heq : (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) := by norm_num
      rw [heq, Complex.norm_cpow_eq_rpow_re_of_pos (by norm_num), hs_re]
      rw [show (1 / 2 : ℝ) = 2 ^ (-1 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]
      norm_num
    rw [hhalf_cpow, Real.sqrt_div Real.pi_pos.le]
    have h2_comb : (2 : ℝ) ^ (1 / 4 : ℝ) * (2 : ℝ) ^ (-(1 / 2 : ℝ)) = (2 : ℝ) ^ (-(1 / 4 : ℝ)) := by
      rw [← Real.rpow_add (by norm_num)]
      norm_num
    calc
      (2 : ℝ) ^ (1 / 4 : ℝ) * Real.exp (-(σ * (Real.pi / 4) * t)) *
          ((2 : ℝ) ^ (-(1 / 2 : ℝ)) * (Real.sqrt Real.pi / Real.sqrt (Real.cosh (Real.pi * t))))
        = Real.sqrt Real.pi *
            (((2 : ℝ) ^ (1 / 4 : ℝ) * (2 : ℝ) ^ (-(1 / 2 : ℝ))) *
              Real.exp (-(σ * (Real.pi / 4) * t)) / Real.sqrt (Real.cosh (Real.pi * t))) := by ring
      _ = Real.sqrt Real.pi *
            ((2 : ℝ) ^ (-(1 / 4 : ℝ)) * Real.exp (-(σ * (Real.pi / 4) * t)) /
              Real.sqrt (Real.cosh (Real.pi * t))) := by rw [h2_comb]
  simpa only [J_inf] using norm_J_inf_eq hσ t

set_option maxHeartbeats 1000000 in
theorem wrap_norm_J_sub_J_inf_le {σ W : ℝ} (hσ : σ = 1 ∨ σ = -1) (hW : 2 * Real.pi ≤ W)
    {s : ℂ} (hre : s.re = 1 / 2) :
    ‖(∫ v : ℝ in Set.Ioi (0 : ℝ),
        (v : ℂ) ^ (s - 1) * Complex.exp (-((1 - (σ : ℂ) * Complex.I) * (v : ℂ))) *
          Complex.exp (-Complex.I * ↑(σ * (v / W) ^ 2))) -
      (∫ v : ℝ in Set.Ioi (0 : ℝ),
        (v : ℂ) ^ (s - 1) * Complex.exp (-((1 - (σ : ℂ) * Complex.I) * (v : ℂ))))‖ ≤
      3 * Real.sqrt Real.pi / (16 * Real.pi ^ 2) := by
  let rayWeight (σ τ : ℝ) : ℂ :=
    1 + ((τ * σ : ℝ) : ℂ) * Complex.I
  let rayExp (z₀ : ℂ) (α σ τ r : ℝ) : ℂ :=
    -((α : ℂ) * rayWeight σ τ ^ 2 * (r : ℂ) ^ 2) - z₀ * rayWeight σ τ * (r : ℂ)
  let rayIntegrand (s z₀ : ℂ) (α σ τ r : ℝ) : ℂ :=
    rayWeight σ τ ^ s * (r : ℂ) ^ (s - 1) * Complex.exp (rayExp z₀ α σ τ r)
  let rayPrim (s z₀ : ℂ) (α σ τ r : ℝ) : ℂ :=
    rayWeight σ τ ^ s * (r : ℂ) ^ s * Complex.exp (rayExp z₀ α σ τ r)
  let J_int (σ W : ℝ) (s : ℂ) : ℂ :=
    ∫ v : ℝ in Ioi 0,
      (v : ℂ) ^ (s - 1) * Complex.exp (-((1 - (σ : ℂ) * Complex.I) * (v : ℂ))) *
        Complex.exp (-Complex.I * ↑(σ * (v / W) ^ 2))
  let J_inf (σ : ℝ) (s : ℂ) : ℂ :=
    ∫ v : ℝ in Ioi 0, (v : ℂ) ^ (s - 1) * Complex.exp (-((1 - (σ : ℂ) * Complex.I) * (v : ℂ)))
  have norm_J_sub_J_inf_le {σ W : ℝ} (hσ : σ = 1 ∨ σ = -1) (hW : 2 * Real.pi ≤ W)
      {s : ℂ} (hre : s.re = 1 / 2) :
      ‖J_int σ W s - J_inf σ s‖ ≤ 3 * Real.sqrt Real.pi / (16 * Real.pi ^ 2) := by
    have hW_pos : 0 < W := lt_of_lt_of_le (by positivity) hW
    have hσ_abs : |σ| = 1 := by rcases hσ with rfl | rfl <;> norm_num
    let f1 : ℝ → ℂ := fun v =>
      (v : ℂ) ^ (s - 1) * Complex.exp (-((1 - (σ : ℂ) * Complex.I) * (v : ℂ))) *
        Complex.exp (-Complex.I * ↑(σ * (v / W) ^ 2))
    let f2 : ℝ → ℂ := fun v =>
      (v : ℂ) ^ (s - 1) * Complex.exp (-((1 - (σ : ℂ) * Complex.I) * (v : ℂ)))
    have hf2_meas : AEStronglyMeasurable f2 (volume.restrict (Ioi 0)) := by
      refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi
      refine ContinuousOn.mul ?_ (Continuous.continuousOn (by fun_prop))
      intro v hv
      exact (continuousAt_ofReal_cpow_const _ _ (Or.inr (ne_of_gt hv))).continuousWithinAt
    have hf1_meas : AEStronglyMeasurable f1 (volume.restrict (Ioi 0)) :=
      hf2_meas.mul (Continuous.continuousOn (by fun_prop) |>.aestronglyMeasurable measurableSet_Ioi)
    have hdom_base : IntegrableOn (fun v : ℝ => Real.exp (-v) * v ^ (1 / 2 - 1 : ℝ)) (Ioi 0) :=
      Real.GammaIntegral_convergent (by norm_num : (0 : ℝ) < 1 / 2)
    have hf2_norm : ∀ v > (0 : ℝ), ‖f2 v‖ = Real.exp (-v) * v ^ (1 / 2 - 1 : ℝ) := by
      intro v hv
      dsimp [f2]
      rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hv, Complex.norm_exp]
      have hs1 : (s - 1).re = 1 / 2 - 1 := by simp [hre]
      have hexp_re : (-((1 - (σ : ℂ) * Complex.I) * (v : ℂ))).re = -v := by simp
      rw [hs1, hexp_re, mul_comm]
    have hf2_int : IntegrableOn f2 (Ioi 0) := by
      refine hdom_base.mono' hf2_meas ?_
      rw [ae_restrict_iff' measurableSet_Ioi]
      filter_upwards with v hv
      rw [hf2_norm v hv]
    have hf1_int : IntegrableOn f1 (Ioi 0) := by
      refine hdom_base.mono' hf1_meas ?_
      rw [ae_restrict_iff' measurableSet_Ioi]
      filter_upwards with v hv
      dsimp [f1]
      rw [norm_mul, hf2_norm v hv]
      have hexp1 : ‖Complex.exp (-Complex.I * ↑(σ * (v / W) ^ 2))‖ = 1 := by
        have : -Complex.I * ↑(σ * (v / W) ^ 2) = ↑(-(σ * (v / W) ^ 2)) * Complex.I := by
          push_cast; ring
        rw [this, Complex.norm_exp_ofReal_mul_I]
      rw [hexp1, mul_one]
    have hsub_eq : J_int σ W s - J_inf σ s = ∫ v : ℝ in Ioi 0, (f1 v - f2 v) := by
      dsimp [J_int, J_inf, f1, f2]
      exact (integral_sub hf1_int hf2_int).symm
    let g_bound : ℝ → ℝ := fun v => (1 / W ^ 2) * (Real.exp (-v) * v ^ (5 / 2 - 1 : ℝ))
    have hg_int : IntegrableOn g_bound (Ioi 0) :=
      (Real.GammaIntegral_convergent (by norm_num : (0 : ℝ) < 5 / 2)).const_mul (1 / W ^ 2)
    have hpt : ∀ᵐ v ∂volume.restrict (Ioi 0), ‖f1 v - f2 v‖ ≤ g_bound v := by
      rw [ae_restrict_iff' measurableSet_Ioi]
      filter_upwards with v hv
      have hv0 : 0 < v := hv
      have hfac : f1 v - f2 v = f2 v * (Complex.exp (Complex.I * ↑(-(σ * (v / W) ^ 2))) - 1) := by
        dsimp [f1, f2]
        have : -Complex.I * ↑(σ * (v / W) ^ 2) = Complex.I * ↑(-(σ * (v / W) ^ 2)) := by
          push_cast; ring
        rw [this]; ring
      rw [hfac, norm_mul, hf2_norm v hv0]
      have hexp_sub : ‖Complex.exp (Complex.I * ↑(-(σ * (v / W) ^ 2))) - 1‖ ≤ v ^ 2 / W ^ 2 := by
        calc
          ‖Complex.exp (Complex.I * ↑(-(σ * (v / W) ^ 2))) - 1‖
            ≤ ‖-(σ * (v / W) ^ 2)‖ := norm_exp_I_mul_ofReal_sub_one_le
          _ = |σ| * (|v| / |W|) ^ 2 := by rw [Real.norm_eq_abs, abs_neg, abs_mul, abs_pow, abs_div]
          _ = v ^ 2 / W ^ 2 := by rw [hσ_abs, one_mul, abs_of_pos hv0, abs_of_pos hW_pos, div_pow]
      have hv_rpow : v ^ (1 / 2 - 1 : ℝ) * v ^ 2 = v ^ (5 / 2 - 1 : ℝ) := by
        rw [← Real.rpow_natCast v 2, ← Real.rpow_add hv0]; norm_num
      calc
        Real.exp (-v) * v ^ (1 / 2 - 1 : ℝ) * ‖Complex.exp (Complex.I * ↑(-(σ * (v / W) ^ 2))) - 1‖
          ≤ Real.exp (-v) * v ^ (1 / 2 - 1 : ℝ) * (v ^ 2 / W ^ 2) := by
            exact mul_le_mul_of_nonneg_left hexp_sub (by positivity)
        _ = (1 / W ^ 2) * (Real.exp (-v) * (v ^ (1 / 2 - 1 : ℝ) * v ^ 2)) := by ring
        _ = g_bound v := by dsimp [g_bound]; rw [hv_rpow]
    have hnorm_int : ‖J_int σ W s - J_inf σ s‖ ≤ ∫ v : ℝ in Ioi 0, g_bound v := by
      rw [hsub_eq]
      exact le_trans (norm_integral_le_integral_norm _)
        (integral_mono_ae (hf1_int.sub hf2_int).norm hg_int hpt)
    have hgam52 : ∫ v : ℝ in Ioi 0, g_bound v = (1 / W ^ 2) * ((3 / 4) * Real.sqrt Real.pi) := by
      dsimp [g_bound]
      rw [integral_const_mul, ← Real.Gamma_eq_integral (by norm_num : (0 : ℝ) < 5 / 2)]
      have hg1 : Real.Gamma (5 / 2) = (3 / 2) * Real.Gamma (3 / 2) := by
        rw [show (5 / 2 : ℝ) = 3 / 2 + 1 by norm_num, Real.Gamma_add_one (by norm_num)]
      have hg2 : Real.Gamma (3 / 2) = (1 / 2) * Real.Gamma (1 / 2) := by
        rw [show (3 / 2 : ℝ) = 1 / 2 + 1 by norm_num, Real.Gamma_add_one (by norm_num)]
      rw [hg1, hg2, Real.Gamma_one_half_eq]
      ring
    rw [hgam52] at hnorm_int
    have hW_sq : 1 / W ^ 2 ≤ 1 / (4 * Real.pi ^ 2) := by
      have h4 : 4 * Real.pi ^ 2 ≤ W ^ 2 := by
        have : (2 * Real.pi) ^ 2 ≤ W ^ 2 := pow_le_pow_left₀ (by positivity) hW 2
        linarith
      exact one_div_le_one_div_of_le (by positivity) h4
    calc
      ‖J_int σ W s - J_inf σ s‖ ≤ (1 / W ^ 2) * ((3 / 4) * Real.sqrt Real.pi) := hnorm_int
      _ ≤ (1 / (4 * Real.pi ^ 2)) * ((3 / 4) * Real.sqrt Real.pi) :=
          mul_le_mul_of_nonneg_right hW_sq (by positivity)
      _ = 3 * Real.sqrt Real.pi / (16 * Real.pi ^ 2) := by ring
  simpa only [J_int, J_inf] using norm_J_sub_J_inf_le hσ hW hre

set_option maxHeartbeats 1000000 in
theorem wrap_rayWeight_norm (t : ℝ) {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) :
    ‖(1 + (((1 : ℝ) * σ : ℝ) : ℂ) * Complex.I) ^
        ((1 / 2 : ℂ) + (t : ℝ) * Complex.I)‖ =
      2 ^ (1 / 4 : ℝ) * Real.exp (-(σ * (Real.pi / 4) * t)) := by
  let rayWeight (σ τ : ℝ) : ℂ :=
    1 + ((τ * σ : ℝ) : ℂ) * Complex.I
  let rayExp (z₀ : ℂ) (α σ τ r : ℝ) : ℂ :=
    -((α : ℂ) * rayWeight σ τ ^ 2 * (r : ℂ) ^ 2) - z₀ * rayWeight σ τ * (r : ℂ)
  let rayIntegrand (s z₀ : ℂ) (α σ τ r : ℝ) : ℂ :=
    rayWeight σ τ ^ s * (r : ℂ) ^ (s - 1) * Complex.exp (rayExp z₀ α σ τ r)
  let rayPrim (s z₀ : ℂ) (α σ τ r : ℝ) : ℂ :=
    rayWeight σ τ ^ s * (r : ℂ) ^ s * Complex.exp (rayExp z₀ α σ τ r)
  let J_int (σ W : ℝ) (s : ℂ) : ℂ :=
    ∫ v : ℝ in Ioi 0,
      (v : ℂ) ^ (s - 1) * Complex.exp (-((1 - (σ : ℂ) * Complex.I) * (v : ℂ))) *
        Complex.exp (-Complex.I * ↑(σ * (v / W) ^ 2))
  let J_inf (σ : ℝ) (s : ℂ) : ℂ :=
    ∫ v : ℝ in Ioi 0, (v : ℂ) ^ (s - 1) * Complex.exp (-((1 - (σ : ℂ) * Complex.I) * (v : ℂ)))
  have rayWeight_mem_slitPlane (σ τ : ℝ) : rayWeight σ τ ∈ Complex.slitPlane := by
    rw [Complex.mem_slitPlane_iff]
    left
    simp [rayWeight]
  have rayWeight_ne_zero (σ τ : ℝ) : rayWeight σ τ ≠ 0 :=
    Complex.slitPlane_ne_zero (rayWeight_mem_slitPlane σ τ)
  have norm_rayWeight_sq (σ τ : ℝ) (hσ : σ ^ 2 = 1) :
      ‖rayWeight σ τ‖ ^ 2 = 1 + τ ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp [rayWeight]
    linear_combination τ ^ 2 * hσ
  have arg_rayWeight_one {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) :
      (rayWeight σ 1).arg = σ * (Real.pi / 4) := by
    have hpi4_pos : -(Real.pi) < Real.pi / 4 ∧ Real.pi / 4 ≤ Real.pi :=
      ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
    have hpi4_neg : -(Real.pi) < -(Real.pi / 4) ∧ -(Real.pi / 4) ≤ Real.pi :=
      ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
    rcases hσ with rfl | rfl
    · have heq : rayWeight 1 1 = (Real.sqrt 2 : ℂ) *
          (Complex.cos ↑(Real.pi / 4) + Complex.sin ↑(Real.pi / 4) * Complex.I) := by
        rw [← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_pi_div_four, Real.sin_pi_div_four]
        simp only [rayWeight, mul_one, Complex.ofReal_one]
        apply Complex.ext <;> simp <;>
          nlinarith [Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
      rw [heq, Complex.arg_mul_cos_add_sin_mul_I (Real.sqrt_pos.mpr (by norm_num)) hpi4_pos]
      ring
    · have heq : rayWeight (-1) 1 = (Real.sqrt 2 : ℂ) *
          (Complex.cos ↑(-(Real.pi / 4)) + Complex.sin ↑(-(Real.pi / 4)) * Complex.I) := by
        rw [← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_neg, Real.sin_neg,
          Real.cos_pi_div_four, Real.sin_pi_div_four]
        simp only [rayWeight, one_mul, Complex.ofReal_neg, Complex.ofReal_one]
        apply Complex.ext <;> simp <;>
          nlinarith [Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
      rw [heq, Complex.arg_mul_cos_add_sin_mul_I (Real.sqrt_pos.mpr (by norm_num)) hpi4_neg]
      ring
  have norm_rayWeight_one_cpow (t : ℝ) {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) :
      ‖rayWeight σ 1 ^ ((1 / 2 : ℂ) + (t : ℝ) * Complex.I)‖ =
        (2 : ℝ) ^ (1 / 4 : ℝ) * Real.exp (-(σ * (Real.pi / 4) * t)) := by
    let s : ℂ := (1 / 2 : ℂ) + (t : ℝ) * Complex.I
    have hσ2 : σ ^ 2 = 1 := by rcases hσ with rfl | rfl <;> norm_num
    rw [Complex.norm_cpow_of_ne_zero (rayWeight_ne_zero σ 1) s]
    have hs_re : s.re = 1 / 2 := by simp [s]
    have hs_im : s.im = t := by simp [s]
    rw [hs_re, hs_im, arg_rayWeight_one hσ]
    have hnorm : ‖rayWeight σ 1‖ = Real.sqrt 2 := by
      have hsq := norm_rayWeight_sq σ 1 hσ2
      rw [← Real.sqrt_sq (norm_nonneg _), hsq]
      norm_num
    have hrpow : (Real.sqrt 2) ^ (1 / 2 : ℝ) = (2 : ℝ) ^ (1 / 4 : ℝ) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (by norm_num)]
      norm_num
    rw [hnorm, hrpow, div_eq_mul_inv, ← Real.exp_neg]
  simpa only [rayWeight] using norm_rayWeight_one_cpow t hσ

set_option maxHeartbeats 1000000 in
theorem wrap_mellin_norm_eq {δ : ℝ} (hδ : 1 ≤ |δ|) (t : ℝ) :
    ‖mellin (fun u : ℝ => (Real.exp (-u ^ 2 / 2) : ℂ) *
        Complex.exp (2 * Real.pi * Complex.I * (((δ * u : ℝ)) : ℂ)))
      ((1 / 2 : ℂ) + (t : ℝ) * Complex.I)‖ =
      let σ : ℝ := if 0 ≤ δ then 1 else -1
      let W : ℝ := 2 * Real.pi * |δ|
      let s : ℂ := (1 / 2 : ℂ) + (t : ℝ) * Complex.I
      W ^ (-(1 / 2 : ℝ)) * ‖(1 + (((1 : ℝ) * σ : ℝ) : ℂ) * Complex.I) ^ s‖ *
        ‖(∫ v : ℝ in Set.Ioi (0 : ℝ),
          (v : ℂ) ^ (s - 1) *
            Complex.exp (-((1 - (σ : ℂ) * Complex.I) * (v : ℂ))) *
            Complex.exp (-Complex.I * ↑(σ * (v / W) ^ 2)))‖ := by
  let rayWeight (σ τ : ℝ) : ℂ :=
    1 + ((τ * σ : ℝ) : ℂ) * Complex.I
  let rayExp (z₀ : ℂ) (α σ τ r : ℝ) : ℂ :=
    -((α : ℂ) * rayWeight σ τ ^ 2 * (r : ℂ) ^ 2) - z₀ * rayWeight σ τ * (r : ℂ)
  let rayIntegrand (s z₀ : ℂ) (α σ τ r : ℝ) : ℂ :=
    rayWeight σ τ ^ s * (r : ℂ) ^ (s - 1) * Complex.exp (rayExp z₀ α σ τ r)
  let rayPrim (s z₀ : ℂ) (α σ τ r : ℝ) : ℂ :=
    rayWeight σ τ ^ s * (r : ℂ) ^ s * Complex.exp (rayExp z₀ α σ τ r)
  let J_int (σ W : ℝ) (s : ℂ) : ℂ :=
    ∫ v : ℝ in Ioi 0,
      (v : ℂ) ^ (s - 1) * Complex.exp (-((1 - (σ : ℂ) * Complex.I) * (v : ℂ))) *
        Complex.exp (-Complex.I * ↑(σ * (v / W) ^ 2))
  let J_inf (σ : ℝ) (s : ℂ) : ℂ :=
    ∫ v : ℝ in Ioi 0, (v : ℂ) ^ (s - 1) * Complex.exp (-((1 - (σ : ℂ) * Complex.I) * (v : ℂ)))
  have integrableOn_rpow_mul_exp_neg_mul_Ioi {a c : ℝ} (ha : 0 < a) (hc : 0 < c) :
      IntegrableOn (fun r : ℝ => r ^ (a - 1) * Real.exp (-(c * r))) (Ioi 0) := by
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
  have exp_neg_mul_sq_le (α r : ℝ) (_hα : 0 ≤ α) :
      Real.exp (-(α * r ^ 2)) ≤ Real.exp (α / 4) * Real.exp (-(α * r)) := by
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
  have norm_rayWeight_sq (σ τ : ℝ) (hσ : σ ^ 2 = 1) :
      ‖rayWeight σ τ‖ ^ 2 = 1 + τ ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp [rayWeight]
    linear_combination τ ^ 2 * hσ
  have norm_rayWeight_le_two (σ τ : ℝ) (hσ : σ ^ 2 = 1) (hτ0 : -1 ≤ τ) (hτ1 : τ ≤ 1) :
      ‖rayWeight σ τ‖ ≤ 2 := by
    have hnorm_sq := norm_rayWeight_sq σ τ hσ
    nlinarith [norm_nonneg (rayWeight σ τ), hnorm_sq, sq_nonneg τ, hτ0, hτ1]
  have norm_rayWeight_ge_one (σ τ : ℝ) :
      1 ≤ ‖rayWeight σ τ‖ := by
    have hre : (rayWeight σ τ).re = 1 := by simp [rayWeight]
    linarith [Complex.re_le_norm (rayWeight σ τ)]
  have norm_rayWeight_cpow_le {s : ℂ} (hre : s.re = 1 / 2) (σ τ : ℝ)
      (hσ : σ ^ 2 = 1) (hτ0 : -1 ≤ τ) (hτ1 : τ ≤ 1) :
      ‖rayWeight σ τ ^ s‖ ≤ 2 * Real.exp (|s.im| * Real.pi) := by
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
  have rayExp_re (z₀ : ℂ) (α σ τ r : ℝ) (hσ : σ ^ 2 = 1) :
      (rayExp z₀ α σ τ r).re = -(α * (1 - τ ^ 2) * r ^ 2) - (z₀.re - τ * σ * z₀.im) * r := by
    simp only [rayExp, rayWeight, sq]
    simp
    linear_combination α * r ^ 2 * τ ^ 2 * hσ
  have norm_rayIntegrand_eq {s z₀ : ℂ} (hre : s.re = 1 / 2) (α σ τ : ℝ) (hσ : σ ^ 2 = 1)
      {r : ℝ} (hr : 0 < r) :
      ‖rayIntegrand s z₀ α σ τ r‖ =
        ‖rayWeight σ τ ^ s‖ * r ^ (-(1 / 2 : ℝ)) *
          Real.exp (-(α * (1 - τ ^ 2) * r ^ 2) - (z₀.re - τ * σ * z₀.im) * r) := by
    simp only [rayIntegrand, norm_mul, Complex.norm_exp, rayExp_re z₀ α σ τ r hσ]
    rw [Complex.norm_cpow_eq_rpow_re_of_pos hr]
    have hs1 : (s - 1).re = -(1 / 2 : ℝ) := by simp [hre]; norm_num
    rw [hs1]
  have norm_rayPrim_eq {s z₀ : ℂ} (hre : s.re = 1 / 2) (α σ τ : ℝ) (hσ : σ ^ 2 = 1)
      {r : ℝ} (hr : 0 < r) :
      ‖rayPrim s z₀ α σ τ r‖ =
        ‖rayWeight σ τ ^ s‖ * r ^ (1 / 2 : ℝ) *
          Real.exp (-(α * (1 - τ ^ 2) * r ^ 2) - (z₀.re - τ * σ * z₀.im) * r) := by
    simp only [rayPrim, norm_mul, Complex.norm_exp, rayExp_re z₀ α σ τ r hσ]
    rw [Complex.norm_cpow_eq_rpow_re_of_pos hr, hre]
  have hasDerivAt_rayWeight (σ τ : ℝ) :
      HasDerivAt (fun u : ℝ => rayWeight σ u) ((σ : ℂ) * Complex.I) τ := by
    unfold rayWeight
    have h1 : HasDerivAt (fun u : ℝ => ((u * σ : ℝ) : ℂ)) (σ : ℂ) τ := by
      have := (hasDerivAt_id τ).mul_const σ
      simpa using this.ofReal_comp
    simpa using (h1.mul_const Complex.I).const_add (1 : ℂ)
  have hasDerivAt_rayIntegrand_tau (s z₀ : ℂ) (α σ τ : ℝ) {r : ℝ} (_hr : 0 < r) :
      HasDerivAt (fun u : ℝ => rayIntegrand s z₀ α σ u r)
        (((σ : ℂ) * Complex.I / rayWeight σ τ) *
          ((s - 2 * (α : ℂ) * rayWeight σ τ ^ 2 * (r : ℂ) ^ 2 - z₀ * rayWeight σ τ * (r : ℂ)) *
            rayIntegrand s z₀ α σ τ r)) τ := by
    have hw := hasDerivAt_rayWeight σ τ
    have hws : HasDerivAt (fun u : ℝ => rayWeight σ u ^ s)
        (s * rayWeight σ τ ^ (s - 1) * ((σ : ℂ) * Complex.I)) τ :=
      (Complex.hasStrictDerivAt_cpow_const (rayWeight_mem_slitPlane σ τ)).hasDerivAt.comp τ hw
    have hw2 : HasDerivAt (fun u : ℝ => rayWeight σ u ^ 2)
        (2 * rayWeight σ τ * ((σ : ℂ) * Complex.I)) τ := by
      simpa [sq] using (hw.fun_mul hw).congr_deriv (by ring)
    have hexp_arg : HasDerivAt (fun u : ℝ => rayExp z₀ α σ u r)
        (-((α : ℂ) * (2 * rayWeight σ τ * ((σ : ℂ) * Complex.I)) * (r : ℂ) ^ 2) -
          z₀ * ((σ : ℂ) * Complex.I) * (r : ℂ)) τ := by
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
      s * rayWeight σ τ ^ (s - 1) * (↑σ * I) * ↑r ^ (s - 1) * cexp (rayExp z₀ α σ τ r) +
          rayWeight σ τ ^ s * ↑r ^ (s - 1) *
            (cexp (rayExp z₀ α σ τ r) *
              (-(↑α * (2 * rayWeight σ τ * (↑σ * I)) * ↑r ^ 2) - z₀ * (↑σ * I) * ↑r))
        = (↑σ * I * (rayWeight σ τ)⁻¹) *
            ((s * (rayWeight σ τ ^ (s - 1) * rayWeight σ τ) -
              (2 * ↑α * rayWeight σ τ ^ 2 * ↑r ^ 2 + z₀ * rayWeight σ τ * ↑r) * rayWeight σ τ ^ s) *
              ↑r ^ (s - 1) * cexp (rayExp z₀ α σ τ r)) := by
          field_simp [hw_ne]
          ring
      _ = ↑σ * I * (rayWeight σ τ)⁻¹ *
            ((s - 2 * ↑α * rayWeight σ τ ^ 2 * ↑r ^ 2 - z₀ * rayWeight σ τ * ↑r) *
              (rayWeight σ τ ^ s * ↑r ^ (s - 1) * cexp (rayExp z₀ α σ τ r))) := by
          rw [← hws_split]
          ring
  have hasDerivAt_rayPrim_r (s z₀ : ℂ) (hs : s ≠ 0) (α σ τ : ℝ) {r : ℝ} (hr : 0 < r) :
      HasDerivAt (fun u : ℝ => rayPrim s z₀ α σ τ u)
        ((s - 2 * (α : ℂ) * rayWeight σ τ ^ 2 * (r : ℂ) ^ 2 - z₀ * rayWeight σ τ * (r : ℂ)) *
          rayIntegrand s z₀ α σ τ r) r := by
    have hrs : HasDerivAt (fun u : ℝ => (u : ℂ) ^ s) (s * (r : ℂ) ^ (s - 1)) r :=
      hasDerivAt_ofReal_cpow_const hr.ne' hs
    have hr1 : HasDerivAt (fun u : ℝ => (u : ℂ)) 1 r := by
      simpa using (hasDerivAt_id r).ofReal_comp
    have hr2 : HasDerivAt (fun u : ℝ => (u : ℂ) ^ 2) (2 * (r : ℂ)) r := by
      simpa [sq] using (hr1.fun_mul hr1).congr_deriv (by ring)
    have hexp_arg : HasDerivAt (fun u : ℝ => rayExp z₀ α σ τ u)
        (-((α : ℂ) * rayWeight σ τ ^ 2 * (2 * (r : ℂ))) - z₀ * rayWeight σ τ * 1) r := by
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
  have ray_rotation_eq {s z₀ : ℂ} (hre : s.re = 1 / 2) {α σ : ℝ}
      (hα : 0 ≤ α) (hσ : σ ^ 2 = 1) (hz_re : 0 ≤ z₀.re)
      (hW : 0 < -σ * z₀.im) (h0_decay : 0 < α ∨ 0 < z₀.re) :
      ∫ r : ℝ in Ioi 0, rayIntegrand s z₀ α σ 0 r =
        ∫ r : ℝ in Ioi 0, rayIntegrand s z₀ α σ 1 r := by
    let W := -σ * z₀.im
    let H : ℝ → ℂ := fun τ => ∫ r : ℝ in Ioi 0, rayIntegrand s z₀ α σ τ r
    let Cw : ℝ := 2 * Real.exp (|s.im| * Real.pi)
    have hCw_pos : 0 < Cw := by dsimp [Cw]; positivity
    have hs_ne : s ≠ 0 := by
      intro h; rw [h, zero_re] at hre; norm_num at hre
    have hlin : ∀ τ : ℝ, z₀.re - τ * σ * z₀.im = z₀.re + τ * W := by
      intro τ; dsimp [W]; ring
    have hmeas : ∀ τ : ℝ, AEStronglyMeasurable (fun r : ℝ => rayIntegrand s z₀ α σ τ r)
        (volume.restrict (Ioi 0)) := by
      intro τ
      refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi
      refine ContinuousOn.mul (ContinuousOn.mul continuousOn_const ?_) ?_
      · intro r hr
        exact (continuousAt_ofReal_cpow_const _ _ (Or.inr (ne_of_gt hr))).continuousWithinAt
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
      let F' : ℝ → ℝ → ℂ := fun τ r =>
        ((σ : ℂ) * Complex.I / rayWeight σ τ) *
          ((s - 2 * (α : ℂ) * rayWeight σ τ ^ 2 * (r : ℂ) ^ 2 - z₀ * rayWeight σ τ * (r : ℂ)) *
            rayIntegrand s z₀ α σ τ r)
      let bound : ℝ → ℝ := fun r =>
        2 * Cw * (‖s‖ * r ^ (1 / 2 - 1 : ℝ) + 8 * α * r ^ (5 / 2 - 1 : ℝ) + 2 * ‖z₀‖ * r ^ (3 / 2 - 1 : ℝ)) *
          Real.exp (-(c * r))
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
            exact (continuousAt_ofReal_cpow_const _ _ (Or.inr (ne_of_gt hr))).continuousWithinAt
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
        have h_poly : ‖s - 2 * (α : ℂ) * rayWeight σ τ ^ 2 * (r : ℂ) ^ 2 - z₀ * rayWeight σ τ * (r : ℂ)‖ ≤
            ‖s‖ + 8 * α * r ^ 2 + 2 * ‖z₀‖ * r := by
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
        have h_in1 : ‖rayWeight σ τ ^ s‖ * r ^ (-(1 / 2 : ℝ)) *
            Real.exp (-(α * (1 - τ ^ 2) * r ^ 2) - (z₀.re + τ * W) * r) ≤
              Cw * r ^ (-(1 / 2 : ℝ)) * Real.exp (-(c * r)) := by
          have hrn : 0 ≤ r ^ (-(1 / 2 : ℝ)) := Real.rpow_nonneg hr0.le _
          exact mul_le_mul (mul_le_mul_of_nonneg_right hws_le hrn) hexp_le (Real.exp_nonneg _)
            (mul_nonneg hCw_pos.le hrn)
        have h_in2 : ‖s - 2 * ↑α * rayWeight σ τ ^ 2 * ↑r ^ 2 - z₀ * rayWeight σ τ * ↑r‖ *
            (‖rayWeight σ τ ^ s‖ * r ^ (-(1 / 2 : ℝ)) *
              Real.exp (-(α * (1 - τ ^ 2) * r ^ 2) - (z₀.re + τ * W) * r)) ≤
            (‖s‖ + 8 * α * r ^ 2 + 2 * ‖z₀‖ * r) * (Cw * r ^ (-(1 / 2 : ℝ)) * Real.exp (-(c * r))) :=
          mul_le_mul h_poly h_in1 (by positivity) (by positivity)
        calc
          ‖(σ : ℂ) * I‖ / ‖rayWeight σ τ‖ *
              (‖s - 2 * ↑α * rayWeight σ τ ^ 2 * ↑r ^ 2 - z₀ * rayWeight σ τ * ↑r‖ *
                (‖rayWeight σ τ ^ s‖ * r ^ (-(1 / 2 : ℝ)) *
                  Real.exp (-(α * (1 - τ ^ 2) * r ^ 2) - (z₀.re + τ * W) * r)))
            ≤ 2 * ((‖s‖ + 8 * α * r ^ 2 + 2 * ‖z₀‖ * r) * (Cw * r ^ (-(1 / 2 : ℝ)) * Real.exp (-(c * r)))) :=
              mul_le_mul h_pref h_in2 (by positivity) (by norm_num)
          _ = 2 * Cw * (‖s‖ * r ^ (-(1 / 2 : ℝ)) + 8 * α * (r ^ 2 * r ^ (-(1 / 2 : ℝ))) +
                2 * ‖z₀‖ * (r * r ^ (-(1 / 2 : ℝ)))) * Real.exp (-(c * r)) := by ring
          _ = bound r := by rw [hr2, hr1, hr0']
      have hdiff : ∀ᵐ r ∂volume.restrict (Ioi 0), ∀ τ ∈ Ioo ε 1,
          HasDerivAt (fun u => rayIntegrand s z₀ α σ u r) (F' τ r) τ := by
        rw [ae_restrict_iff' measurableSet_Ioi]
        filter_upwards with r hr τ _
        exact hasDerivAt_rayIntegrand_tau s z₀ α σ τ hr
      obtain ⟨hF'_int, hH_deriv⟩ := hasDerivAt_integral_of_dominated_loc_of_deriv_le
        hnhds (Eventually.of_forall hmeas) hF_int hF'_meas hdom hbound_int hdiff
      let G' : ℝ → ℂ := fun r =>
        (s - 2 * (α : ℂ) * rayWeight σ τ₀ ^ 2 * (r : ℂ) ^ 2 - z₀ * rayWeight σ τ₀ * (r : ℂ)) *
          rayIntegrand s z₀ α σ τ₀ r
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
        have hexp_le : Real.exp (-(α * (1 - τ ^ 2) * r ^ 2) - (z₀.re + τ * W) * r) ≤
            Real.exp (α / 4) * Real.exp (-(c₀ * r)) := by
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
  have norm_mellin_gauss_eq {δ : ℝ} (_hδ : 1 ≤ |δ|) (t : ℝ) (_hpos : 0 < |δ|) :
      let σ : ℝ := if 0 ≤ δ then 1 else -1
      let W : ℝ := 2 * Real.pi * |δ|
      let s : ℂ := (1 / 2 : ℂ) + (t : ℝ) * Complex.I
      ‖mellin (fun u : ℝ => (Real.exp (-u ^ 2 / 2) : ℂ) *
          Complex.exp (2 * Real.pi * Complex.I * ((δ * u : ℝ) : ℂ))) s‖ =
        W ^ (-(1 / 2 : ℝ)) * ‖rayWeight σ 1 ^ s‖ * ‖J_int σ W s‖ := by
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
    have hmellin : mellin (fun u : ℝ => (Real.exp (-u ^ 2 / 2) : ℂ) *
          Complex.exp (2 * Real.pi * Complex.I * ((δ * u : ℝ) : ℂ))) s =
        ∫ r : ℝ in Ioi 0, rayIntegrand s z₀ (1 / 2) σ 0 r := by
      unfold mellin
      refine setIntegral_congr_fun measurableSet_Ioi fun r _ => ?_
      dsimp only [smul_eq_mul, rayIntegrand, rayExp, rayWeight, z₀]
      rw [hσW, zero_mul, Complex.ofReal_zero, zero_mul, add_zero, Complex.one_cpow, one_pow,
        mul_one, one_mul, mul_one, Complex.ofReal_exp, ← Complex.exp_add]
      congr 2
      push_cast
      ring
    rw [hmellin, hrot]
    let g : ℝ → ℂ := fun v =>
      (rayWeight σ 1 ^ s * (W : ℂ) ^ (1 - s)) *
        ((v : ℂ) ^ (s - 1) * Complex.exp (-((1 - (σ : ℂ) * Complex.I) * (v : ℂ))) *
          Complex.exp (-Complex.I * ↑(σ * (v / W) ^ 2)))
    have h_integrand_eq : EqOn (fun r : ℝ => rayIntegrand s z₀ (1 / 2) σ 1 r)
        (fun r : ℝ => g (W * r)) (Ioi 0) := by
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
      have hexp_eq : -((1 - (σ : ℂ) * I) * ↑(W * r)) + (-I * ↑(σ * (W * r / W) ^ 2)) =
          -(((1 / 2 : ℝ) : ℂ) * rayWeight σ 1 ^ 2 * (r : ℂ) ^ 2) - z₀ * rayWeight σ 1 * (r : ℂ) := by
        rw [hvW]
        have hw1_sq : rayWeight σ 1 ^ 2 = 2 * (σ : ℂ) * I := by
          simp only [rayWeight, one_mul]
          calc
            (1 + (σ : ℂ) * I) ^ 2 = 1 + 2 * (σ : ℂ) * I + (σ : ℂ) ^ 2 * I ^ 2 := by ring
            _ = 2 * (σ : ℂ) * I := by rw [Complex.I_sq, hσc]; ring
        have hz_w1 : z₀ * rayWeight σ 1 = (1 - (σ : ℂ) * I) * (W : ℂ) := by
          simp only [z₀, rayWeight, one_mul]
          push_cast
          calc
            -I * ((σ : ℂ) * (W : ℂ)) * (1 + (σ : ℂ) * I)
                = (-(σ : ℂ) ^ 2 * I ^ 2 - (σ : ℂ) * I) * (W : ℂ) := by ring
            _ = (1 - (σ : ℂ) * I) * (W : ℂ) := by rw [Complex.I_sq, hσc]; ring
        rw [hw1_sq, hz_w1]
        push_cast
        ring
      rw [hWr_cpow, mul_assoc ((W : ℂ) ^ (s - 1) * (r : ℂ) ^ (s - 1)), ← Complex.exp_add, hexp_eq]
      calc
        rayWeight σ 1 ^ s * ↑r ^ (s - 1) *
            cexp (-(↑(1 / 2 : ℝ) * rayWeight σ 1 ^ 2 * ↑r ^ 2) - z₀ * rayWeight σ 1 * ↑r)
          = (rayWeight σ 1 ^ s * ((W : ℂ) ^ (1 - s) * (W : ℂ) ^ (s - 1))) *
              (↑r ^ (s - 1) *
                cexp (-(↑(1 / 2 : ℝ) * rayWeight σ 1 ^ 2 * ↑r ^ 2) - z₀ * rayWeight σ 1 * ↑r)) := by
            rw [hW_cancel, mul_one, mul_assoc]
        _ = rayWeight σ 1 ^ s * (W : ℂ) ^ (1 - s) *
              ((W : ℂ) ^ (s - 1) * ↑r ^ (s - 1) *
                cexp (-(↑(1 / 2 : ℝ) * rayWeight σ 1 ^ 2 * ↑r ^ 2) - z₀ * rayWeight σ 1 * ↑r)) := by
            ring
    rw [setIntegral_congr_fun measurableSet_Ioi h_integrand_eq]
    rw [integral_comp_mul_left_Ioi g 0 hW_pos, mul_zero]
    have hg_pull : ∫ x : ℝ in Ioi 0, g x = (rayWeight σ 1 ^ s * (W : ℂ) ^ (1 - s)) * J_int σ W s := by
      dsimp [g, J_int]
      exact integral_const_mul _ _
    rw [hg_pull, norm_smul, norm_mul, norm_mul]
    rw [Real.norm_of_nonneg (inv_nonneg.mpr hW_pos.le)]
    rw [Complex.norm_cpow_eq_rpow_re_of_pos hW_pos]
    have h1ms : (1 - s).re = 1 / 2 := by simp [s]; norm_num
    rw [h1ms]
    have hW_rpow : W⁻¹ * W ^ (1 / 2 : ℝ) = W ^ (-(1 / 2 : ℝ)) := by
      calc
        W⁻¹ * W ^ (1 / 2 : ℝ) = W ^ (-1 : ℝ) * W ^ (1 / 2 : ℝ) := by rw [Real.rpow_neg_one]
        _ = W ^ (-(1 / 2 : ℝ)) := by rw [← Real.rpow_add hW_pos]; norm_num
    calc
      W⁻¹ * (‖rayWeight σ 1 ^ s‖ * W ^ (1 / 2 : ℝ) * ‖J_int σ W s‖)
          = (W⁻¹ * W ^ (1 / 2 : ℝ)) * ‖rayWeight σ 1 ^ s‖ * ‖J_int σ W s‖ := by ring
      _ = W ^ (-(1 / 2 : ℝ)) * ‖rayWeight σ 1 ^ s‖ * ‖J_int σ W s‖ := by rw [hW_rpow]
  simpa only [J_int, rayWeight] using norm_mellin_gauss_eq hδ t (lt_of_lt_of_le zero_lt_one hδ)

lemma d431_sqrt_pi_gt : (177 / 100 : ℝ) ≤ Real.sqrt Real.pi := by
  apply Real.le_sqrt_of_sq_le
  have hpi : (3.1415 : ℝ) < Real.pi := Real.pi_gt_d4
  norm_num at hpi ⊢
  linarith

lemma d431_sqrt_pi_lt : Real.sqrt Real.pi ≤ 9 / 5 := by
  rw [Real.sqrt_le_iff]
  constructor <;> norm_num
  have hpi : Real.pi < (3.1416 : ℝ) := Real.pi_lt_d4
  norm_num
  linarith

lemma d431_exp3_eq : Real.exp 3 = (Real.exp 1) ^ 3 := by
  rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) * 1 by norm_num, Real.exp_nat_mul]

lemma d431_exp_pi_lt_234 : Real.exp Real.pi < (234 / 10 : ℝ) := by
  have hpi : Real.pi ≤ (315 / 100 : ℝ) := by
    have := Real.pi_lt_d2
    norm_num at this ⊢; linarith
  have he1 : Real.exp 1 < 2719 / 1000 := lt_trans Real.exp_one_lt_d9 (by norm_num)
  have hcube : (2719 / 1000 : ℝ) ^ 3 < 202 / 10 := by norm_num
  have h15 : Real.exp (15 / 100 : ℝ) ≤ 1162 / 1000 := by
    have hb := Real.exp_bound' (x := (15 / 100 : ℝ)) (by norm_num) (by norm_num) (n := 4) (by norm_num)
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add] at hb
    norm_num [Nat.factorial] at hb
    linarith
  calc Real.exp Real.pi ≤ Real.exp (315 / 100 : ℝ) := Real.exp_le_exp.mpr hpi
    _ = Real.exp 3 * Real.exp (15 / 100 : ℝ) := by
        rw [show (315 / 100 : ℝ) = 3 + 15 / 100 by norm_num, Real.exp_add]
    _ = (Real.exp 1) ^ 3 * Real.exp (15 / 100 : ℝ) := by rw [d431_exp3_eq]
    _ ≤ (2719 / 1000 : ℝ) ^ 3 * Real.exp (15 / 100 : ℝ) := by
        exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Real.exp_nonneg _) (le_of_lt he1) 3)
          (Real.exp_pos _).le
    _ ≤ (2719 / 1000 : ℝ) ^ 3 * (1162 / 1000) :=
        mul_le_mul_of_nonneg_left h15 (by positivity)
    _ < (234 / 10 : ℝ) := by
        linarith

lemma d431_exp_neg_pi_div_four_ge : (9 / 20 : ℝ) ≤ Real.exp (-Real.pi / 4) := by
  have hpi : Real.pi / 4 < (63 / 80 : ℝ) := by
    have := Real.pi_lt_d2; norm_num at this ⊢; linarith
  have h1 : Real.exp (-Real.pi / 4) = (Real.exp (Real.pi / 4))⁻¹ := by
    rw [show -Real.pi / 4 = -(Real.pi / 4) by ring, ← Real.exp_neg]
  rw [h1]
  have hupper : Real.exp (Real.pi / 4) ≤ 20 / 9 := by
    calc Real.exp (Real.pi / 4) ≤ Real.exp (63 / 80 : ℝ) := Real.exp_le_exp.mpr hpi.le
      _ ≤ 20 / 9 := by
        have hb := Real.exp_bound' (x := (63 / 80 : ℝ)) (by norm_num) (by norm_num) (n := 5) (by norm_num)
        simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add] at hb
        norm_num [Nat.factorial] at hb
        linarith
  have hpos2 : 0 < Real.exp (Real.pi / 4) := Real.exp_pos _
  rw [inv_eq_one_div]
  rw [le_div_iff₀ hpos2]
  nlinarith

lemma d431_exp_neg_3pi_32_le_3_4 : Real.exp (-(3 * Real.pi / 32)) ≤ (3 / 4 : ℝ) := by
  have hpi : (314 / 100 : ℝ) < Real.pi := by
    have := Real.pi_gt_d2; norm_num at this ⊢; linarith
  have hxpos : 0 ≤ 3 * Real.pi / 32 := by positivity
  have hlow : 1 + (3 * Real.pi / 32) + (3 * Real.pi / 32)^2 / 2 ≥ 4 / 3 := by
    nlinarith
  have hexp : (4 / 3 : ℝ) ≤ Real.exp (3 * Real.pi / 32) := by
    have hq := Real.quadratic_le_exp_of_nonneg hxpos
    linarith
  have hinv : Real.exp (-(3 * Real.pi / 32)) = (Real.exp (3 * Real.pi / 32))⁻¹ := by
    rw [← Real.exp_neg]
  rw [hinv]
  rw [inv_le_comm₀ (Real.exp_pos _) (by norm_num)]
  norm_num
  linarith

lemma d431_exp_3pi_32_le_7_5 : Real.exp (3 * Real.pi / 32) ≤ (7 / 5 : ℝ) := by
  have hx0 : 0 ≤ 3 * Real.pi / 32 := by positivity
  have hx1 : 3 * Real.pi / 32 ≤ (3 / 10 : ℝ) := by
    have := Real.pi_lt_d2; norm_num at this ⊢; linarith
  have hb := Real.exp_bound' (x := 3 * Real.pi / 32) hx0 (by linarith) (n := 3) (by norm_num)
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add] at hb
  norm_num [Nat.factorial] at hb
  have hsq : (3 * Real.pi / 32) ^ 2 ≤ (3 / 10 : ℝ) ^ 2 := pow_le_pow_left₀ hx0 hx1 2
  have hcu : (3 * Real.pi / 32) ^ 3 ≤ (3 / 10 : ℝ) ^ 3 := pow_le_pow_left₀ hx0 hx1 3
  nlinarith

lemma d431_exp_19pi_192_le_7_5 : Real.exp (19 * Real.pi / 192) ≤ (7 / 5 : ℝ) := by
  have hx1 : 19 * Real.pi / 192 ≤ (8 / 25 : ℝ) := by
    have := Real.pi_lt_d2; norm_num at this ⊢; linarith
  have hb := Real.exp_bound' (x := (8 / 25 : ℝ)) (by norm_num) (by norm_num) (n := 3) (by norm_num)
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add] at hb
  norm_num [Nat.factorial] at hb
  calc Real.exp (19 * Real.pi / 192) ≤ Real.exp (8 / 25 : ℝ) := Real.exp_le_exp.mpr hx1
    _ ≤ (7 / 5 : ℝ) := by linarith

lemma d431_exp_neg_33pi_32_le : Real.exp (-(33 * Real.pi / 32)) ≤ (1 / 25 : ℝ) := by
  have hpi : (3.1415 : ℝ) < Real.pi := Real.pi_gt_d4
  have he1 : (2718 / 1000 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
  have he3 : (2007 / 100 : ℝ) ≤ Real.exp 3 := by
    have hpow : (2007 / 100 : ℝ) ≤ (2718 / 1000 : ℝ) ^ 3 := by norm_num
    calc (2007 / 100 : ℝ) ≤ (2718 / 1000 : ℝ) ^ 3 := hpow
      _ ≤ (Real.exp 1) ^ 3 := pow_le_pow_left₀ (by positivity) (le_of_lt he1) 3
      _ = Real.exp 3 := d431_exp3_eq.symm
  have he02 : (6 / 5 : ℝ) ≤ Real.exp (1 / 5 : ℝ) := by
    have := Real.add_one_le_exp (1 / 5 : ℝ); norm_num at this ⊢; linarith
  have he039 : (1039 / 1000 : ℝ) ≤ Real.exp (39 / 1000 : ℝ) := by
    have := Real.add_one_le_exp (39 / 1000 : ℝ); norm_num at this ⊢; linarith
  have hprod : (2007 / 100 : ℝ) * (6 / 5) * (1039 / 1000) ≥ 25 := by norm_num
  have hprod_le : (2007 / 100 : ℝ) * (6 / 5) * (1039 / 1000) ≤
      Real.exp 3 * Real.exp (1 / 5 : ℝ) * Real.exp (39 / 1000 : ℝ) := by
    have h1 : (2007 / 100 : ℝ) * (6 / 5) ≤ Real.exp 3 * Real.exp (1 / 5 : ℝ) :=
      mul_le_mul he3 he02 (by norm_num) (Real.exp_pos _).le
    have h2 := mul_le_mul h1 he039 (by norm_num) (mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le)
    simpa [mul_assoc] using h2
  have hsplit : Real.exp 3 * Real.exp (1 / 5 : ℝ) * Real.exp (39 / 1000 : ℝ) =
      Real.exp (3 + (1 / 5 : ℝ) + (39 / 1000 : ℝ)) := by
    rw [Real.exp_add, Real.exp_add]
  have hx : (33 * Real.pi / 32 : ℝ) ≥ 3 + (1 / 5 : ℝ) + (39 / 1000 : ℝ) := by
    nlinarith
  have hexplow : 25 ≤ Real.exp (33 * Real.pi / 32) := by
    calc (25 : ℝ) ≤ (2007 / 100 : ℝ) * (6 / 5) * (1039 / 1000) := hprod
      _ ≤ Real.exp 3 * Real.exp (1 / 5 : ℝ) * Real.exp (39 / 1000 : ℝ) := hprod_le
      _ = Real.exp (3 + (1 / 5 : ℝ) + (39 / 1000 : ℝ)) := hsplit
      _ ≤ Real.exp (33 * Real.pi / 32) := Real.exp_le_exp.mpr hx
  have hpos : 0 < Real.exp (33 * Real.pi / 32) := Real.exp_pos _
  have hinv : Real.exp (-(33 * Real.pi / 32)) = (Real.exp (33 * Real.pi / 32))⁻¹ := by
    rw [← Real.exp_neg]
  rw [hinv]
  rw [inv_le_comm₀ hpos (by norm_num)]
  norm_num
  linarith

lemma d431_two_rpow_neg_quarter_ge : (21 / 25 : ℝ) ≤ (2 : ℝ) ^ (-(1 / 4 : ℝ)) := by
  have hxpos : (0 : ℝ) ≤ 21 / 25 := by norm_num
  have hai : (4 : ℝ) * (1 / 4) = 1 := by norm_num
  have hsq : ((21 / 25 : ℝ) ^ (4 : ℝ)) ≤ (2 : ℝ) ^ ((-1 : ℝ)) := by
    have h2 : (2 : ℝ) ^ ((-1 : ℝ)) = 1 / 2 := by
      rw [Real.rpow_neg_one]; norm_num
    rw [h2]
    have h4 : ((21 / 25 : ℝ) ^ (4 : ℝ)) = (21 / 25 : ℝ) ^ 4 := Real.rpow_natCast _ _
    rw [h4]; norm_num
  have h := Real.rpow_le_rpow (Real.rpow_nonneg hxpos _) hsq (by norm_num : (0 : ℝ) ≤ 1 / 4)
  have hL : ((21 / 25 : ℝ) ^ (4 : ℝ)) ^ (1 / 4 : ℝ) = 21 / 25 := by
    rw [← Real.rpow_mul hxpos]; norm_num
  have hR : ((2 : ℝ) ^ (-1 : ℝ)) ^ (1 / 4 : ℝ) = (2 : ℝ) ^ (-(1 / 4 : ℝ)) := by
    rw [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]; norm_num
  rwa [hL, hR] at h

lemma d431_two_rpow_quarter_le : (2 : ℝ) ^ (1 / 4 : ℝ) ≤ 6 / 5 := by
  have hsq : (2 : ℝ) ≤ (6 / 5 : ℝ) ^ (4 : ℝ) := by
    have h4 : ((6 / 5 : ℝ) ^ (4 : ℝ)) = (6 / 5 : ℝ) ^ 4 := Real.rpow_natCast _ _
    rw [h4]; norm_num
  have hxpos : (0 : ℝ) ≤ 6 / 5 := by norm_num
  have h := Real.rpow_le_rpow (by norm_num : (0 : ℝ) ≤ 2) hsq (by norm_num : (0 : ℝ) ≤ 1 / 4)
  have hR : ((6 / 5 : ℝ) ^ (4 : ℝ)) ^ (1 / 4 : ℝ) = 6 / 5 := by
    rw [← Real.rpow_mul hxpos]; norm_num
  rwa [hR] at h

lemma d431_exp_pi_lt_232 : Real.exp Real.pi < (232 / 10 : ℝ) := by
  have hpi : Real.pi ≤ (31416 / 10000 : ℝ) := by
    have := Real.pi_lt_d4
    norm_num at this ⊢; linarith
  have he1 : Real.exp 1 < 2719 / 1000 := lt_trans Real.exp_one_lt_d9 (by norm_num)
  have h15 : Real.exp (177 / 1250 : ℝ) ≤ 11522 / 10000 := by
    have hb := Real.exp_bound' (x := (177 / 1250 : ℝ)) (by norm_num) (by norm_num) (n := 5) (by norm_num)
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add] at hb
    norm_num [Nat.factorial] at hb
    linarith
  calc Real.exp Real.pi ≤ Real.exp (31416 / 10000 : ℝ) := Real.exp_le_exp.mpr hpi
    _ = Real.exp 3 * Real.exp (177 / 1250 : ℝ) := by
        rw [show (31416 / 10000 : ℝ) = 3 + 177 / 1250 by norm_num, Real.exp_add]
    _ = (Real.exp 1) ^ 3 * Real.exp (177 / 1250 : ℝ) := by rw [d431_exp3_eq]
    _ ≤ (2719 / 1000 : ℝ) ^ 3 * Real.exp (177 / 1250 : ℝ) :=
        mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Real.exp_nonneg _) (le_of_lt he1) 3)
          (Real.exp_pos _).le
    _ ≤ (2719 / 1000 : ℝ) ^ 3 * (11522 / 10000) :=
        mul_le_mul_of_nonneg_left h15 (by positivity)
    _ < (232 / 10 : ℝ) := by norm_num

lemma d431_exp_neg_11pi_32_le_3_8 : Real.exp (-(11 * Real.pi / 32)) ≤ (3 / 8 : ℝ) := by
  have hpi : (3.1415 : ℝ) < Real.pi := Real.pi_gt_d4
  have hx : (1079 / 1000 : ℝ) ≤ 11 * Real.pi / 32 := by
    nlinarith
  have hx0 : 0 ≤ (1079 / 1000 : ℝ) := by norm_num
  have hlow : (8 / 3 : ℝ) ≤ Real.exp (1079 / 1000 : ℝ) := by
    have hb := Real.sum_le_exp_of_nonneg hx0 4
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add] at hb
    norm_num [Nat.factorial] at hb
    linarith
  have hlow2 : (8 / 3 : ℝ) ≤ Real.exp (11 * Real.pi / 32) :=
    le_trans hlow (Real.exp_le_exp.mpr hx)
  have hinv : Real.exp (-(11 * Real.pi / 32)) = (Real.exp (11 * Real.pi / 32))⁻¹ := by
    rw [← Real.exp_neg]
  rw [hinv]
  rw [inv_le_comm₀ (by positivity) (by norm_num)]
  norm_num
  linarith

lemma d431_pi_bounds : (3.1415 : ℝ) < Real.pi ∧ Real.pi < (3.1416 : ℝ) :=
  ⟨Real.pi_gt_d4, Real.pi_lt_d4⟩

lemma d431_log_le_half {v : ℝ} (hv : 1 ≤ v) : Real.log v ≤ v / 2 := by
  rw [Real.log_le_iff_le_exp (by linarith : 0 < v)]
  have hq := Real.quadratic_le_exp_of_nonneg (by nlinarith : 0 ≤ v / 2)
  nlinarith

lemma d431_norm_J_integrand (σ W : ℝ) (t v : ℝ) (hv : 0 < v) :
    ‖(v : ℂ) ^ (((1 / 2 : ℂ) + (t : ℝ) * Complex.I) - 1) *
        Complex.exp (-((1 - (σ : ℂ) * Complex.I) * (v : ℂ))) *
        Complex.exp (-Complex.I * ((σ * (v / W) ^ 2 : ℝ) : ℂ))‖ =
      v ^ (-(1 / 2 : ℝ)) * Real.exp (-v) := by
  rw [norm_mul, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hv,
    Complex.norm_exp, Complex.norm_exp]
  have hre1 : ((((1 / 2 : ℂ) + (t : ℝ) * Complex.I) - 1)).re = (1 / 2 : ℝ) - 1 := by simp
  have hre2 : (-((1 - (σ : ℂ) * Complex.I) * (v : ℂ))).re = -v := by
    simp [Complex.mul_re, Complex.mul_im]
  have hre3 : (-Complex.I * ((σ * (v / W) ^ 2 : ℝ) : ℂ)).re = 0 := by
    simp only [Complex.mul_re, Complex.neg_re, Complex.neg_im, Complex.I_re, Complex.I_im,
      Complex.ofReal_re, Complex.ofReal_im]
    ring
  rw [hre1, hre2, hre3, Real.exp_zero, mul_one]
  ring

lemma d431_integrableOn_J_integrand (σ W : ℝ) (t : ℝ) :
    IntegrableOn (fun v : ℝ =>
      (v : ℂ) ^ (((1 / 2 : ℂ) + (t : ℝ) * Complex.I) - 1) *
        Complex.exp (-((1 - (σ : ℂ) * Complex.I) * (v : ℂ))) *
        Complex.exp (-Complex.I * ((σ * (v / W) ^ 2 : ℝ) : ℂ))) (Ioi (0 : ℝ)) := by
  have hdom : IntegrableOn (fun v : ℝ => Real.exp (-v) * v ^ ((1 / 2 : ℝ) - 1)) (Ioi (0 : ℝ)) := by
    simpa [mul_comm] using Real.GammaIntegral_convergent (by norm_num : (0 : ℝ) < 1 / 2)
  have hm : AEStronglyMeasurable (fun v : ℝ =>
      (v : ℂ) ^ (((1 / 2 : ℂ) + (t : ℝ) * Complex.I) - 1) *
        Complex.exp (-((1 - (σ : ℂ) * Complex.I) * (v : ℂ))) *
        Complex.exp (-Complex.I * ((σ * (v / W) ^ 2 : ℝ) : ℂ))) (volume.restrict (Ioi (0 : ℝ))) := by
    refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi
    have h1 : ContinuousOn (fun v : ℝ => (v : ℂ) ^ (((1 / 2 : ℂ) + (t : ℝ) * Complex.I) - 1)) (Ioi (0 : ℝ)) := by
      intro x hx
      exact (continuousAt_ofReal_cpow_const x _ (Or.inr hx.ne')).continuousWithinAt
    have h2 : ContinuousOn (fun v : ℝ => Complex.exp (-((1 - (σ : ℂ) * Complex.I) * (v : ℂ)))) (Ioi (0 : ℝ)) := by
      exact Continuous.continuousOn (by fun_prop)
    have h3 : ContinuousOn (fun v : ℝ => Complex.exp (-Complex.I * ((σ * (v / W) ^ 2 : ℝ) : ℂ))) (Ioi (0 : ℝ)) := by
      exact Continuous.continuousOn (by fun_prop)
    exact (h1.mul h2).mul h3
  refine hdom.mono' hm ?_
  rw [ae_restrict_iff' measurableSet_Ioi]
  filter_upwards with v hv
  have hv0 : 0 < v := hv
  rw [d431_norm_J_integrand σ W t v hv0]
  have hpow : (1 / 2 : ℝ) - 1 = -(1 / 2 : ℝ) := by norm_num
  rw [hpow]
  exact le_of_eq (mul_comm _ _)

lemma d431_integrableOn_abs_log_exp_Ioc :
    IntegrableOn (fun v : ℝ => v ^ (-(1 / 2 : ℝ)) * |Real.log v| * Real.exp (-v)) (Ioc (0 : ℝ) 1) := by
  obtain ⟨⟨_, _⟩, ⟨hI1, _⟩, ⟨_, _⟩, ⟨_, _⟩⟩ :=
    P2MP1.GaussSmallBridge.real_integral_rpow_neg_log_pow_Ioc
      (a := (1 / 2 : ℝ)) (by norm_num)
  have h01 : IntegrableOn (fun v : ℝ => v ^ (-(1 / 2 : ℝ)) * (-Real.log v)) (Ioc (0 : ℝ) 1) := by
    have hexp : (2⁻¹ : ℝ) - 1 = -(2⁻¹) := by norm_num
    have hexp2 : (1 / 2 : ℝ) = 2⁻¹ := by norm_num
    simpa [hexp, hexp2] using hI1
  refine h01.mono' ?_ ?_
  · refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioc
    intro x hx
    have hx0 : 0 < x := hx.1
    have ha : ContinuousAt (fun v : ℝ => v ^ (-(1 / 2 : ℝ))) x :=
      Real.continuousAt_rpow_const _ _ (Or.inl hx0.ne')
    have hb : ContinuousAt (fun v : ℝ => |Real.log v|) x := (Real.continuousAt_log hx0.ne').abs
    have hc : ContinuousAt (fun v : ℝ => Real.exp (-v)) x := by fun_prop
    exact ((ha.mul hb).mul hc).continuousWithinAt
  · rw [ae_restrict_iff' measurableSet_Ioc]
    filter_upwards with v hv
    have hv0 : 0 < v := hv.1
    have hv1 : v ≤ 1 := hv.2
    have hlog : |Real.log v| = -Real.log v := abs_of_nonpos (Real.log_nonpos hv0.le hv1)
    have hexp : Real.exp (-v) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (Real.rpow_nonneg hv0.le _),
      abs_of_nonneg (abs_nonneg _), abs_of_pos (Real.exp_pos _), hlog]
    have hA : 0 ≤ v ^ (-(1 / 2 : ℝ)) * (-Real.log v) :=
      mul_nonneg (Real.rpow_nonneg hv0.le _) (neg_nonneg.mpr (Real.log_nonpos hv0.le hv1))
    calc v ^ (-(1 / 2 : ℝ)) * (-Real.log v) * Real.exp (-v)
        ≤ v ^ (-(1 / 2 : ℝ)) * (-Real.log v) * 1 := mul_le_mul_of_nonneg_left hexp hA
      _ = v ^ (-(1 / 2 : ℝ)) * (-Real.log v) := by ring

lemma d431_integrableOn_abs_log_exp_Ioi :
    IntegrableOn (fun v : ℝ => v ^ (-(1 / 2 : ℝ)) * |Real.log v| * Real.exp (-v)) (Ioi (1 : ℝ)) := by
  have hgam := Real.GammaIntegral_convergent (by norm_num : (0 : ℝ) < 3 / 2)
  have hdom : IntegrableOn (fun v : ℝ => (1 / 2 : ℝ) * (Real.exp (-v) * v ^ ((3 / 2 : ℝ) - 1))) (Ioi (1 : ℝ)) := by
    have hsub : IntegrableOn (fun v : ℝ => Real.exp (-v) * v ^ ((3 / 2 : ℝ) - 1)) (Ioi (1 : ℝ)) :=
      hgam.mono_set (Ioi_subset_Ioi (by norm_num : (0 : ℝ) ≤ 1))
    simpa only [IntegrableOn, smul_eq_mul] using hsub.const_mul (1 / 2 : ℝ)
  refine hdom.mono' ?_ ?_
  · refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi
    intro x hx
    have hx0 : 0 < x := by have hx' : (1 : ℝ) < x := hx; linarith
    have ha : ContinuousAt (fun v : ℝ => v ^ (-(1 / 2 : ℝ))) x :=
      Real.continuousAt_rpow_const _ _ (Or.inl hx0.ne')
    have hb : ContinuousAt (fun v : ℝ => |Real.log v|) x := (Real.continuousAt_log hx0.ne').abs
    have hc : ContinuousAt (fun v : ℝ => Real.exp (-v)) x := by fun_prop
    exact ((ha.mul hb).mul hc).continuousWithinAt
  · rw [ae_restrict_iff' measurableSet_Ioi]
    filter_upwards with v hv
    have hv1 : 1 ≤ v := le_of_lt hv
    have hv0 : 0 < v := by have hv' : (1 : ℝ) < v := hv; linarith
    have hlogpos : 0 ≤ Real.log v := Real.log_nonneg hv1
    have hlog : |Real.log v| = Real.log v := abs_of_nonneg hlogpos
    have hlog_le := d431_log_le_half hv1
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (Real.rpow_nonneg hv0.le _),
      abs_of_nonneg (abs_nonneg _), abs_of_pos (Real.exp_pos _), hlog]
    have hbound : v ^ (-(1 / 2 : ℝ)) * Real.log v ≤ (1 / 2 : ℝ) * v ^ ((3 / 2 : ℝ) - 1) := by
      have hpow : v ^ (-(1 / 2 : ℝ)) * v = v ^ ((3 / 2 : ℝ) - 1) := by
        rw [show (3 / 2 : ℝ) - 1 = (-(1 / 2 : ℝ)) + 1 by norm_num,
          Real.rpow_add hv0, Real.rpow_one]
      have hvpow : 0 ≤ v ^ (-(1 / 2 : ℝ)) := Real.rpow_nonneg hv0.le _
      calc v ^ (-(1 / 2 : ℝ)) * Real.log v ≤ v ^ (-(1 / 2 : ℝ)) * (v / 2) :=
            mul_le_mul_of_nonneg_left hlog_le hvpow
        _ = (1 / 2 : ℝ) * (v ^ (-(1 / 2 : ℝ)) * v) := by ring
        _ = (1 / 2 : ℝ) * v ^ ((3 / 2 : ℝ) - 1) := by rw [hpow]
    calc v ^ (-(1 / 2 : ℝ)) * Real.log v * Real.exp (-v)
        ≤ ((1 / 2 : ℝ) * v ^ ((3 / 2 : ℝ) - 1)) * Real.exp (-v) :=
          mul_le_mul_of_nonneg_right hbound (Real.exp_pos _).le
      _ = (1 / 2 : ℝ) * (Real.exp (-v) * v ^ ((3 / 2 : ℝ) - 1)) := by ring

lemma d431_integrableOn_abs_log_exp :
    IntegrableOn (fun v : ℝ => v ^ (-(1 / 2 : ℝ)) * |Real.log v| * Real.exp (-v)) (Ioi (0 : ℝ)) := by
  have hIoc := d431_integrableOn_abs_log_exp_Ioc
  have hIoi := d431_integrableOn_abs_log_exp_Ioi
  have hIoi_eq : Ioc (0 : ℝ) 1 ∪ Ioi (1 : ℝ) = Ioi (0 : ℝ) :=
    Ioc_union_Ioi_eq_Ioi (by norm_num : (0 : ℝ) ≤ 1)
  rw [← hIoi_eq]
  exact hIoc.union hIoi

lemma d431_integral_abs_log_exp_le :
    ∫ v : ℝ in Ioi (0 : ℝ), v ^ (-(1 / 2 : ℝ)) * |Real.log v| * Real.exp (-v) ≤ (43 / 10 : ℝ) := by
  have hIoc := d431_integrableOn_abs_log_exp_Ioc
  have hIoi := d431_integrableOn_abs_log_exp_Ioi
  have hIoi_eq : Ioc (0 : ℝ) 1 ∪ Ioi (1 : ℝ) = Ioi (0 : ℝ) :=
    Ioc_union_Ioi_eq_Ioi (by norm_num : (0 : ℝ) ≤ 1)
  have hsplit : ∫ v : ℝ in Ioi (0 : ℝ), v ^ (-(1 / 2 : ℝ)) * |Real.log v| * Real.exp (-v) =
      (∫ v : ℝ in Ioc (0 : ℝ) 1, v ^ (-(1 / 2 : ℝ)) * |Real.log v| * Real.exp (-v)) +
      (∫ v : ℝ in Ioi (1 : ℝ), v ^ (-(1 / 2 : ℝ)) * |Real.log v| * Real.exp (-v)) := by
    rw [← hIoi_eq]
    exact setIntegral_union (Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi hIoc hIoi
  obtain ⟨⟨_, _⟩, ⟨hI1a, hV1a⟩, ⟨_, _⟩, ⟨_, _⟩⟩ :=
    P2MP1.GaussSmallBridge.real_integral_rpow_neg_log_pow_Ioc
      (a := (1 / 2 : ℝ)) (by norm_num)
  obtain ⟨⟨_, _⟩, ⟨hI1b, hV1b⟩, ⟨_, _⟩, ⟨_, _⟩⟩ :=
    P2MP1.GaussSmallBridge.real_integral_rpow_neg_log_pow_Ioc
      (a := (3 / 2 : ℝ)) (by norm_num)
  have hexp_a : (2⁻¹ : ℝ) - 1 = -(2⁻¹) := by norm_num
  have hexp_a2 : (1 / 2 : ℝ) = 2⁻¹ := by norm_num
  have hexp_b : (3 / 2 : ℝ) - 1 = (2⁻¹ : ℝ) := by norm_num
  have h01 : IntegrableOn (fun v : ℝ => v ^ (-(1 / 2 : ℝ)) * (-Real.log v)) (Ioc (0 : ℝ) 1) := by
    simpa [hexp_a, hexp_a2] using hI1a
  have h3 : IntegrableOn (fun v : ℝ => v ^ ((1 / 2 : ℝ)) * (-Real.log v)) (Ioc (0 : ℝ) 1) := by
    simpa [hexp_b, hexp_a2] using hI1b
  have hval1 : ∫ v : ℝ in Ioc (0 : ℝ) 1, v ^ (-(1 / 2 : ℝ)) * (-Real.log v) = 4 := by
    have h1 : (1 : ℝ) / (2⁻¹ : ℝ) ^ 2 = 4 := by norm_num
    have h2 : (2 : ℝ) ^ 2 = 4 := by norm_num
    simpa [hexp_a, hexp_a2, h1, h2] using hV1a
  have hval3 : ∫ v : ℝ in Ioc (0 : ℝ) 1, v ^ ((1 / 2 : ℝ)) * (-Real.log v) = 4 / 9 := by
    have h1 : (1 : ℝ) / (3 / 2 : ℝ) ^ 2 = 4 / 9 := by norm_num
    simpa [hexp_b, hexp_a2, h1] using hV1b
  have h3c : IntegrableOn (fun v : ℝ => (1 / 2 : ℝ) * (v ^ ((1 / 2 : ℝ)) * (-Real.log v))) (Ioc (0 : ℝ) 1) :=
    h3.const_mul (1 / 2 : ℝ)
  have hg1_int : IntegrableOn (fun v : ℝ => v ^ (-(1 / 2 : ℝ)) * (-Real.log v) * (1 - v / 2)) (Ioc (0 : ℝ) 1) := by
    have hsub := h01.sub h3c
    refine hsub.congr_fun ?_ measurableSet_Ioc
    intro v hv
    have hpow : v ^ (-(1 / 2 : ℝ)) * v = v ^ ((1 / 2 : ℝ)) := by
      calc v ^ (-(1 / 2 : ℝ)) * v = v ^ (-(1 / 2 : ℝ)) * v ^ (1 : ℝ) := by rw [Real.rpow_one]
        _ = v ^ (-(1 / 2 : ℝ) + 1) := by rw [← Real.rpow_add hv.1]
        _ = v ^ ((1 / 2 : ℝ)) := by norm_num
    simp only [Pi.sub_apply]
    rw [← hpow]
    ring
  have hleft : ∫ v : ℝ in Ioc (0 : ℝ) 1, v ^ (-(1 / 2 : ℝ)) * |Real.log v| * Real.exp (-v) ≤ 34 / 9 := by
    have hmono : ∫ v : ℝ in Ioc (0 : ℝ) 1, v ^ (-(1 / 2 : ℝ)) * |Real.log v| * Real.exp (-v) ≤
        ∫ v : ℝ in Ioc (0 : ℝ) 1, v ^ (-(1 / 2 : ℝ)) * (-Real.log v) * (1 - v / 2) := by
      apply integral_mono_ae hIoc hg1_int
      filter_upwards [self_mem_ae_restrict measurableSet_Ioc] with v hv
      have hv0 : 0 < v := hv.1
      have hv1 : v ≤ 1 := hv.2
      have hlog : |Real.log v| = -Real.log v := abs_of_nonpos (Real.log_nonpos hv0.le hv1)
      rw [hlog]
      have hexp_le : Real.exp (-v) ≤ 1 - v / 2 := by
        have hposv : 0 < Real.exp v := Real.exp_pos v
        have hge : 1 + v ≤ Real.exp v := by linarith [Real.add_one_le_exp v]
        have h1 : Real.exp (-v) = (Real.exp v)⁻¹ := by
          rw [show -v = -(v) by ring, ← Real.exp_neg]
        rw [h1, inv_eq_one_div]
        have hle1 : 1 / Real.exp v ≤ 1 / (1 + v) := by
          exact one_div_le_one_div_of_le (by positivity) hge
        have hle2 : 1 / (1 + v) ≤ 1 - v / 2 := by
          rw [div_le_iff₀ (by positivity : (0 : ℝ) < 1 + v)]
          nlinarith [hv0, hv1]
        linarith
      have hA : 0 ≤ v ^ (-(1 / 2 : ℝ)) * (-Real.log v) :=
        mul_nonneg (Real.rpow_nonneg hv0.le _) (neg_nonneg.mpr (Real.log_nonpos hv0.le hv1))
      exact mul_le_mul_of_nonneg_left hexp_le hA
    have hval : ∫ v : ℝ in Ioc (0 : ℝ) 1, v ^ (-(1 / 2 : ℝ)) * (-Real.log v) * (1 - v / 2) = 34 / 9 := by
      have heq : ∫ v : ℝ in Ioc (0 : ℝ) 1, v ^ (-(1 / 2 : ℝ)) * (-Real.log v) * (1 - v / 2) =
          ∫ v : ℝ in Ioc (0 : ℝ) 1, (v ^ (-(1 / 2 : ℝ)) * (-Real.log v) -
            (1 / 2 : ℝ) * (v ^ ((1 / 2 : ℝ)) * (-Real.log v))) := by
        apply setIntegral_congr_fun measurableSet_Ioc
        intro v hv
        have hpow : v ^ (-(1 / 2 : ℝ)) * v = v ^ ((1 / 2 : ℝ)) := by
          calc v ^ (-(1 / 2 : ℝ)) * v = v ^ (-(1 / 2 : ℝ)) * v ^ (1 : ℝ) := by rw [Real.rpow_one]
            _ = v ^ (-(1 / 2 : ℝ) + 1) := by rw [← Real.rpow_add hv.1]
            _ = v ^ ((1 / 2 : ℝ)) := by norm_num
        simp only [Pi.sub_apply]
        rw [← hpow]
        ring
      rw [heq, integral_sub h01 h3c, integral_const_mul, hval1, hval3]
      norm_num
    linarith
  have hright : ∫ v : ℝ in Ioi (1 : ℝ), v ^ (-(1 / 2 : ℝ)) * |Real.log v| * Real.exp (-v) ≤ 1 / 2 := by
    have hgam := Real.GammaIntegral_convergent (by norm_num : (0 : ℝ) < 3 / 2)
    have hg0 : IntegrableOn (fun v : ℝ => (1 / 2 : ℝ) * (Real.exp (-v) * v ^ ((3 / 2 : ℝ) - 1))) (Ioi (0 : ℝ)) :=
      hgam.const_mul (1 / 2 : ℝ)
    have hg1 : IntegrableOn (fun v : ℝ => (1 / 2 : ℝ) * (Real.exp (-v) * v ^ ((3 / 2 : ℝ) - 1))) (Ioi (1 : ℝ)) :=
      hg0.mono_set (Ioi_subset_Ioi (by norm_num : (0 : ℝ) ≤ 1))
    have hmono : ∫ v : ℝ in Ioi (1 : ℝ), v ^ (-(1 / 2 : ℝ)) * |Real.log v| * Real.exp (-v) ≤
        ∫ v : ℝ in Ioi (1 : ℝ), (1 / 2 : ℝ) * (Real.exp (-v) * v ^ ((3 / 2 : ℝ) - 1)) := by
      apply integral_mono_ae hIoi hg1
      filter_upwards [self_mem_ae_restrict measurableSet_Ioi] with v hv
      have hv1 : 1 ≤ v := le_of_lt hv
      have hv0 : 0 < v := by have hv' : (1 : ℝ) < v := hv; linarith
      have hlogpos : 0 ≤ Real.log v := Real.log_nonneg hv1
      have hlog : |Real.log v| = Real.log v := abs_of_nonneg hlogpos
      have hlog_le := d431_log_le_half hv1
      rw [hlog]
      have hbound : v ^ (-(1 / 2 : ℝ)) * Real.log v ≤ (1 / 2 : ℝ) * v ^ ((3 / 2 : ℝ) - 1) := by
        have hpow : v ^ (-(1 / 2 : ℝ)) * v = v ^ ((3 / 2 : ℝ) - 1) := by
          calc v ^ (-(1 / 2 : ℝ)) * v = v ^ (-(1 / 2 : ℝ)) * v ^ (1 : ℝ) := by rw [Real.rpow_one]
            _ = v ^ (-(1 / 2 : ℝ) + 1) := by rw [← Real.rpow_add hv0]
            _ = v ^ ((3 / 2 : ℝ) - 1) := by norm_num
        have hvpow : 0 ≤ v ^ (-(1 / 2 : ℝ)) := Real.rpow_nonneg hv0.le _
        calc v ^ (-(1 / 2 : ℝ)) * Real.log v ≤ v ^ (-(1 / 2 : ℝ)) * (v / 2) :=
              mul_le_mul_of_nonneg_left hlog_le hvpow
          _ = (1 / 2 : ℝ) * (v ^ (-(1 / 2 : ℝ)) * v) := by ring
          _ = (1 / 2 : ℝ) * v ^ ((3 / 2 : ℝ) - 1) := by rw [hpow]
      calc v ^ (-(1 / 2 : ℝ)) * Real.log v * Real.exp (-v)
          ≤ ((1 / 2 : ℝ) * v ^ ((3 / 2 : ℝ) - 1)) * Real.exp (-v) :=
            mul_le_mul_of_nonneg_right hbound (Real.exp_pos _).le
        _ = (1 / 2 : ℝ) * (Real.exp (-v) * v ^ ((3 / 2 : ℝ) - 1)) := by ring
    have hsubset : ∫ v : ℝ in Ioi (1 : ℝ), (1 / 2 : ℝ) * (Real.exp (-v) * v ^ ((3 / 2 : ℝ) - 1)) ≤
        ∫ v : ℝ in Ioi (0 : ℝ), (1 / 2 : ℝ) * (Real.exp (-v) * v ^ ((3 / 2 : ℝ) - 1)) := by
      apply setIntegral_mono_set hg0 ?_ (Filter.Eventually.of_forall fun v hv => by
        simp only [mem_Ioi] at hv ⊢; linarith)
      filter_upwards [self_mem_ae_restrict measurableSet_Ioi] with v hv
      exact mul_nonneg (by norm_num) (mul_nonneg (Real.exp_pos _).le (Real.rpow_nonneg hv.le _))
    have htotal : ∫ v : ℝ in Ioi (0 : ℝ), (1 / 2 : ℝ) * (Real.exp (-v) * v ^ ((3 / 2 : ℝ) - 1)) ≤ 1 / 2 := by
      rw [integral_const_mul]
      have hgamma := Real.integral_rpow_mul_exp_neg_mul_Ioi (a := (3 / 2 : ℝ)) (r := 1) (by norm_num) (by norm_num)
      have hgamma' : ∫ v : ℝ in Ioi (0 : ℝ), Real.exp (-v) * v ^ ((3 / 2 : ℝ) - 1) = Real.Gamma (3 / 2 : ℝ) := by
        simpa [mul_comm] using hgamma
      rw [hgamma']
      have hgamma_le : Real.Gamma (3 / 2 : ℝ) ≤ 1 := by
        rw [show (3 / 2 : ℝ) = 1 / 2 + 1 by norm_num, Real.Gamma_add_one (by norm_num),
          Real.Gamma_one_half_eq]
        have hpi := d431_sqrt_pi_lt
        nlinarith
      nlinarith
    linarith
  rw [hsplit]
  linarith

lemma d431_cpow_split (σ W : ℝ) {v : ℝ} (hv : 0 < v) (t1 t2 : ℝ) :
    (v : ℂ) ^ (((1 / 2 : ℂ) + (t1 : ℝ) * Complex.I) - 1) =
      (v : ℂ) ^ (((1 / 2 : ℂ) + (t2 : ℝ) * Complex.I) - 1) *
        Complex.exp (Complex.I * (((t1 - t2) * Real.log v : ℝ) : ℂ)) := by
  have hvC : (v : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hv.ne'
  rw [Complex.cpow_def_of_ne_zero hvC, Complex.cpow_def_of_ne_zero hvC,
    ← Complex.exp_add]
  congr 1
  have hlog : Complex.log (v : ℂ) = ((Real.log v : ℝ) : ℂ) := (Complex.ofReal_log hv.le).symm
  rw [hlog]
  push_cast
  ring

lemma d431_J_integrand_diff_le (σ W : ℝ) {t1 t2 v : ℝ} (hv : 0 < v) :
    ‖((v : ℂ) ^ (((1 / 2 : ℂ) + (t1 : ℝ) * Complex.I) - 1) *
          Complex.exp (-((1 - (σ : ℂ) * Complex.I) * (v : ℂ))) *
          Complex.exp (-Complex.I * ((σ * (v / W) ^ 2 : ℝ) : ℂ))) -
        ((v : ℂ) ^ (((1 / 2 : ℂ) + (t2 : ℝ) * Complex.I) - 1) *
          Complex.exp (-((1 - (σ : ℂ) * Complex.I) * (v : ℂ))) *
          Complex.exp (-Complex.I * ((σ * (v / W) ^ 2 : ℝ) : ℂ)))‖ ≤
      |t1 - t2| * (v ^ (-(1 / 2 : ℝ)) * |Real.log v| * Real.exp (-v)) := by
  let E1 : ℂ := Complex.exp (-((1 - (σ : ℂ) * Complex.I) * (v : ℂ))) *
    Complex.exp (-Complex.I * ((σ * (v / W) ^ 2 : ℝ) : ℂ))
  have hfac : ((v : ℂ) ^ (((1 / 2 : ℂ) + (t1 : ℝ) * Complex.I) - 1) * E1) -
      ((v : ℂ) ^ (((1 / 2 : ℂ) + (t2 : ℝ) * Complex.I) - 1) * E1) =
      ((v : ℂ) ^ (((1 / 2 : ℂ) + (t2 : ℝ) * Complex.I) - 1) * E1) *
        (Complex.exp (Complex.I * (((t1 - t2) * Real.log v : ℝ) : ℂ)) - 1) := by
    rw [d431_cpow_split σ W hv t1 t2]
    ring
  have hEq : ((v : ℂ) ^ (((1 / 2 : ℂ) + (t1 : ℝ) * Complex.I) - 1) *
          Complex.exp (-((1 - (σ : ℂ) * Complex.I) * (v : ℂ))) *
          Complex.exp (-Complex.I * ((σ * (v / W) ^ 2 : ℝ) : ℂ))) -
        ((v : ℂ) ^ (((1 / 2 : ℂ) + (t2 : ℝ) * Complex.I) - 1) *
          Complex.exp (-((1 - (σ : ℂ) * Complex.I) * (v : ℂ))) *
          Complex.exp (-Complex.I * ((σ * (v / W) ^ 2 : ℝ) : ℂ))) =
      ((v : ℂ) ^ (((1 / 2 : ℂ) + (t2 : ℝ) * Complex.I) - 1) * E1) *
        (Complex.exp (Complex.I * (((t1 - t2) * Real.log v : ℝ) : ℂ)) - 1) := by
    simpa [E1, mul_assoc] using hfac
  rw [hEq, norm_mul]
  have hn2 : ‖(v : ℂ) ^ (((1 / 2 : ℂ) + (t2 : ℝ) * Complex.I) - 1) * E1‖ =
      v ^ (-(1 / 2 : ℝ)) * Real.exp (-v) := by
    have := d431_norm_J_integrand σ W t2 v hv
    simpa [E1, mul_assoc] using this
  rw [hn2]
  have hexp_le : ‖Complex.exp (Complex.I * (((t1 - t2) * Real.log v : ℝ) : ℂ)) - 1‖ ≤
      |t1 - t2| * |Real.log v| := by
    have h := Real.norm_exp_I_mul_ofReal_sub_one_le (x := (t1 - t2) * Real.log v)
    have habs : ‖((t1 - t2) * Real.log v : ℝ)‖ = |t1 - t2| * |Real.log v| := by
      rw [Real.norm_eq_abs, abs_mul]
    simpa [habs] using h
  calc (v ^ (-(1 / 2 : ℝ)) * Real.exp (-v)) *
        ‖Complex.exp (Complex.I * (((t1 - t2) * Real.log v : ℝ) : ℂ)) - 1‖
      ≤ (v ^ (-(1 / 2 : ℝ)) * Real.exp (-v)) * (|t1 - t2| * |Real.log v|) := by
        exact mul_le_mul_of_nonneg_left hexp_le (by positivity)
    _ = |t1 - t2| * (v ^ (-(1 / 2 : ℝ)) * |Real.log v| * Real.exp (-v)) := by ring

lemma d431_J_int_diff_le (σ W : ℝ) (t1 t2 : ℝ) :
    ‖(∫ v : ℝ in Ioi (0 : ℝ),
        (v : ℂ) ^ (((1 / 2 : ℂ) + (t1 : ℝ) * Complex.I) - 1) *
          Complex.exp (-((1 - (σ : ℂ) * Complex.I) * (v : ℂ))) *
          Complex.exp (-Complex.I * ((σ * (v / W) ^ 2 : ℝ) : ℂ))) -
      (∫ v : ℝ in Ioi (0 : ℝ),
        (v : ℂ) ^ (((1 / 2 : ℂ) + (t2 : ℝ) * Complex.I) - 1) *
          Complex.exp (-((1 - (σ : ℂ) * Complex.I) * (v : ℂ))) *
          Complex.exp (-Complex.I * ((σ * (v / W) ^ 2 : ℝ) : ℂ)))‖ ≤
      (43 / 10 : ℝ) * |t1 - t2| := by
  let f1 : ℝ → ℂ := fun v =>
    (v : ℂ) ^ (((1 / 2 : ℂ) + (t1 : ℝ) * Complex.I) - 1) *
      Complex.exp (-((1 - (σ : ℂ) * Complex.I) * (v : ℂ))) *
      Complex.exp (-Complex.I * ((σ * (v / W) ^ 2 : ℝ) : ℂ))
  let f2 : ℝ → ℂ := fun v =>
    (v : ℂ) ^ (((1 / 2 : ℂ) + (t2 : ℝ) * Complex.I) - 1) *
      Complex.exp (-((1 - (σ : ℂ) * Complex.I) * (v : ℂ))) *
      Complex.exp (-Complex.I * ((σ * (v / W) ^ 2 : ℝ) : ℂ))
  have hf1 : IntegrableOn f1 (Ioi (0 : ℝ)) := d431_integrableOn_J_integrand σ W t1
  have hf2 : IntegrableOn f2 (Ioi (0 : ℝ)) := d431_integrableOn_J_integrand σ W t2
  have hsub : (∫ v : ℝ in Ioi (0 : ℝ), f1 v) - (∫ v : ℝ in Ioi (0 : ℝ), f2 v) =
      ∫ v : ℝ in Ioi (0 : ℝ), (f1 v - f2 v) := (integral_sub hf1 hf2).symm
  show ‖(∫ v : ℝ in Ioi (0 : ℝ), f1 v) - (∫ v : ℝ in Ioi (0 : ℝ), f2 v)‖ ≤ _
  rw [hsub]
  have hdiff : IntegrableOn (fun v : ℝ => f1 v - f2 v) (Ioi (0 : ℝ)) := hf1.sub hf2
  have hmaj : IntegrableOn (fun v : ℝ => |t1 - t2| * (v ^ (-(1 / 2 : ℝ)) * |Real.log v| * Real.exp (-v))) (Ioi (0 : ℝ)) :=
    d431_integrableOn_abs_log_exp.const_mul |t1 - t2|
  calc ‖∫ v : ℝ in Ioi (0 : ℝ), (f1 v - f2 v)‖
      ≤ ∫ v : ℝ in Ioi (0 : ℝ), ‖f1 v - f2 v‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ v : ℝ in Ioi (0 : ℝ), |t1 - t2| * (v ^ (-(1 / 2 : ℝ)) * |Real.log v| * Real.exp (-v)) := by
        apply integral_mono_ae hdiff.norm hmaj
        filter_upwards [self_mem_ae_restrict measurableSet_Ioi] with v hv
        exact d431_J_integrand_diff_le σ W hv
    _ = |t1 - t2| * ∫ v : ℝ in Ioi (0 : ℝ), v ^ (-(1 / 2 : ℝ)) * |Real.log v| * Real.exp (-v) := by
        rw [integral_const_mul]
    _ ≤ |t1 - t2| * (43 / 10 : ℝ) :=
        mul_le_mul_of_nonneg_left d431_integral_abs_log_exp_le (abs_nonneg _)
    _ = (43 / 10 : ℝ) * |t1 - t2| := by ring
lemma d431_X_neg_le {t : ℝ} (hlo : -(67 / 48) ≤ t) (hhi : t ≤ -(11 / 8)) :
    (2 : ℝ) ^ (-(1 / 4 : ℝ)) * Real.exp (-((-1 : ℝ) * (Real.pi / 4) * t)) /
        Real.sqrt (Real.cosh (Real.pi * t)) ≤ (1 / 20 : ℝ) := by
  have htn : t ≤ 0 := by linarith
  let u : ℝ := -t
  have hu : (11 / 8 : ℝ) ≤ u := by dsimp [u]; linarith
  have hden : Real.exp (Real.pi * u / 2) / Real.sqrt 2 ≤ Real.sqrt (Real.cosh (Real.pi * t)) := by
    apply Real.le_sqrt_of_sq_le
    have hsq : (Real.exp (Real.pi * u / 2) / Real.sqrt 2) ^ 2 = Real.exp (Real.pi * u) / 2 := by
      rw [div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), ← Real.exp_nat_mul]
      norm_num
      ring
    rw [hsq]
    have hcosh : Real.cosh (Real.pi * t) = (Real.exp (Real.pi * t) + Real.exp (-(Real.pi * t))) / 2 :=
      Real.cosh_eq _
    rw [hcosh]
    have hexp_eq : Real.exp (-(Real.pi * t)) = Real.exp (Real.pi * u) := by dsimp [u]; congr 1; ring
    rw [hexp_eq]
    have hpos := Real.exp_pos (Real.pi * t)
    nlinarith
  have hdenpos : 0 < Real.sqrt (Real.cosh (Real.pi * t)) := Real.sqrt_pos.mpr (Real.cosh_pos _)
  have hinv : 1 / Real.sqrt (Real.cosh (Real.pi * t)) ≤
      Real.sqrt 2 * Real.exp (-(Real.pi * u / 2)) := by
    have h := one_div_le_one_div_of_le (by positivity : 0 < Real.exp (Real.pi * u / 2) / Real.sqrt 2) hden
    have h' : 1 / (Real.exp (Real.pi * u / 2) / Real.sqrt 2) =
        Real.sqrt 2 * Real.exp (-(Real.pi * u / 2)) := by
      rw [one_div_div, div_eq_mul_inv, ← Real.exp_neg]
    simpa [h'] using h
  have hnum : Real.exp (-((-1 : ℝ) * (Real.pi / 4) * t)) = Real.exp (-(Real.pi * u / 4)) := by
    dsimp [u]; congr 1; ring
  have hXeq : (2 : ℝ) ^ (-(1 / 4 : ℝ)) * Real.exp (-((-1 : ℝ) * (Real.pi / 4) * t)) /
      Real.sqrt (Real.cosh (Real.pi * t)) =
      2 ^ (-(1 / 4 : ℝ)) * Real.exp (-(Real.pi * u / 4)) *
        (1 / Real.sqrt (Real.cosh (Real.pi * t))) := by
    rw [hnum]; ring
  rw [hXeq]
  calc 2 ^ (-(1 / 4 : ℝ)) * Real.exp (-(Real.pi * u / 4)) *
        (1 / Real.sqrt (Real.cosh (Real.pi * t)))
      ≤ 2 ^ (-(1 / 4 : ℝ)) * Real.exp (-(Real.pi * u / 4)) *
          (Real.sqrt 2 * Real.exp (-(Real.pi * u / 2))) := by
        gcongr
    _ = 2 ^ (1 / 4 : ℝ) * Real.exp (-(3 * Real.pi * u / 4)) := by
        have h2 : (2 : ℝ) ^ (-(1 / 4 : ℝ)) * Real.sqrt 2 = 2 ^ (1 / 4 : ℝ) := by
          rw [Real.sqrt_eq_rpow, ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
          norm_num
        have hexp : Real.exp (-(Real.pi * u / 4)) * Real.exp (-(Real.pi * u / 2)) =
            Real.exp (-(3 * Real.pi * u / 4)) := by
          rw [← Real.exp_add]; congr 1; ring
        rw [← h2, ← hexp]
        ring
    _ ≤ (6 / 5 : ℝ) * (1 / 25 : ℝ) := by
        have h2q := d431_two_rpow_quarter_le
        have hexp_le : Real.exp (-(3 * Real.pi * u / 4)) ≤ Real.exp (-(33 * Real.pi / 32)) := by
          apply Real.exp_le_exp.mpr
          have : 3 * Real.pi * u / 4 ≥ 33 * Real.pi / 32 := by nlinarith [Real.pi_pos]
          nlinarith
        have hexp_le2 := le_trans hexp_le d431_exp_neg_33pi_32_le
        exact mul_le_mul h2q hexp_le2 (Real.exp_nonneg _) (by norm_num)
    _ ≤ 1 / 20 := by norm_num

lemma d431_X_pos_le {t : ℝ} (hlo : -(67 / 48) ≤ t) (hhi : t ≤ -(11 / 8)) :
    (2 : ℝ) ^ (-(1 / 4 : ℝ)) * Real.exp (-((1 : ℝ) * (Real.pi / 4) * t)) /
        Real.sqrt (Real.cosh (Real.pi * t)) ≤ (9 / 20 : ℝ) := by
  have htn : t ≤ 0 := by linarith
  let u : ℝ := -t
  have hu : (11 / 8 : ℝ) ≤ u := by dsimp [u]; linarith
  have hden : Real.exp (Real.pi * u / 2) / Real.sqrt 2 ≤ Real.sqrt (Real.cosh (Real.pi * t)) := by
    apply Real.le_sqrt_of_sq_le
    have hsq : (Real.exp (Real.pi * u / 2) / Real.sqrt 2) ^ 2 = Real.exp (Real.pi * u) / 2 := by
      rw [div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), ← Real.exp_nat_mul]
      norm_num
      ring
    rw [hsq]
    have hcosh : Real.cosh (Real.pi * t) = (Real.exp (Real.pi * t) + Real.exp (-(Real.pi * t))) / 2 :=
      Real.cosh_eq _
    rw [hcosh]
    have hexp_eq : Real.exp (-(Real.pi * t)) = Real.exp (Real.pi * u) := by dsimp [u]; congr 1; ring
    rw [hexp_eq]
    have hpos := Real.exp_pos (Real.pi * t)
    nlinarith
  have hdenpos : 0 < Real.sqrt (Real.cosh (Real.pi * t)) := Real.sqrt_pos.mpr (Real.cosh_pos _)
  have hinv : 1 / Real.sqrt (Real.cosh (Real.pi * t)) ≤
      Real.sqrt 2 * Real.exp (-(Real.pi * u / 2)) := by
    have h := one_div_le_one_div_of_le (by positivity : 0 < Real.exp (Real.pi * u / 2) / Real.sqrt 2) hden
    have h' : 1 / (Real.exp (Real.pi * u / 2) / Real.sqrt 2) =
        Real.sqrt 2 * Real.exp (-(Real.pi * u / 2)) := by
      rw [one_div_div, div_eq_mul_inv, ← Real.exp_neg]
    simpa [h'] using h
  have hnum : Real.exp (-((1 : ℝ) * (Real.pi / 4) * t)) = Real.exp (Real.pi * u / 4) := by
    dsimp [u]; congr 1; ring
  have hXeq : (2 : ℝ) ^ (-(1 / 4 : ℝ)) * Real.exp (-((1 : ℝ) * (Real.pi / 4) * t)) /
      Real.sqrt (Real.cosh (Real.pi * t)) =
      2 ^ (-(1 / 4 : ℝ)) * Real.exp (Real.pi * u / 4) *
        (1 / Real.sqrt (Real.cosh (Real.pi * t))) := by
    rw [hnum]; ring
  rw [hXeq]
  calc 2 ^ (-(1 / 4 : ℝ)) * Real.exp (Real.pi * u / 4) *
        (1 / Real.sqrt (Real.cosh (Real.pi * t)))
      ≤ 2 ^ (-(1 / 4 : ℝ)) * Real.exp (Real.pi * u / 4) *
          (Real.sqrt 2 * Real.exp (-(Real.pi * u / 2))) := by gcongr
    _ = 2 ^ (1 / 4 : ℝ) * Real.exp (-(Real.pi * u / 4)) := by
        have h2 : (2 : ℝ) ^ (-(1 / 4 : ℝ)) * Real.sqrt 2 = 2 ^ (1 / 4 : ℝ) := by
          rw [Real.sqrt_eq_rpow, ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
          norm_num
        have hexp : Real.exp (Real.pi * u / 4) * Real.exp (-(Real.pi * u / 2)) =
            Real.exp (-(Real.pi * u / 4)) := by
          rw [← Real.exp_add]; congr 1; ring
        rw [← h2, ← hexp]
        ring
    _ ≤ (6 / 5 : ℝ) * (3 / 8 : ℝ) := by
        have h2q := d431_two_rpow_quarter_le
        have hexp_le : Real.exp (-(Real.pi * u / 4)) ≤ Real.exp (-(11 * Real.pi / 32)) := by
          apply Real.exp_le_exp.mpr
          have : Real.pi * u / 4 ≥ 11 * Real.pi / 32 := by nlinarith [Real.pi_pos]
          nlinarith
        exact mul_le_mul h2q (le_trans hexp_le d431_exp_neg_11pi_32_le_3_8) (Real.exp_nonneg _) (by norm_num)
    _ ≤ 9 / 20 := by norm_num

lemma d431_sqrt_cosh_pi_le : Real.sqrt (Real.cosh Real.pi) ≤ 341 / 100 := by
  rw [Real.sqrt_le_iff]
  constructor <;> norm_num
  have hpi := d431_exp_pi_lt_232
  have hpi_gt : (20 : ℝ) < Real.exp Real.pi := by
    have he1 : (2718 / 1000 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
    have h3 : (20 : ℝ) < Real.exp 3 := by
      have hcube : (2718 / 1000 : ℝ) ^ 3 ≤ (Real.exp 1) ^ 3 :=
        pow_le_pow_left₀ (by positivity) (le_of_lt he1) 3
      calc (20 : ℝ) < (2718 / 1000 : ℝ) ^ 3 := by norm_num
        _ ≤ (Real.exp 1) ^ 3 := hcube
        _ = Real.exp 3 := d431_exp3_eq.symm
    calc (20 : ℝ) < Real.exp 3 := h3
      _ < Real.exp Real.pi := Real.exp_lt_exp.mpr Real.pi_gt_three
  have hneg : Real.exp (-Real.pi) ≤ 1 / 20 := by
    rw [show -Real.pi = -(Real.pi) by ring, Real.exp_neg, inv_eq_one_div]
    exact one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 20) (le_of_lt hpi_gt)
  have hcosh : Real.cosh Real.pi = (Real.exp Real.pi + Real.exp (-Real.pi)) / 2 := Real.cosh_eq _
  rw [hcosh]
  have hsq : (341 / 100 : ℝ) ^ 2 = 116281 / 10000 := by norm_num
  rw [← hsq]
  nlinarith [hpi, hneg]

lemma d431_X_neg_ref_ge :
    (11 / 100 : ℝ) ≤ (2 : ℝ) ^ (-(1 / 4 : ℝ)) * Real.exp (-((-1 : ℝ) * (Real.pi / 4) * (-1))) /
        Real.sqrt (Real.cosh (Real.pi * (-1))) := by
  have hcosh_eq : Real.cosh (Real.pi * (-1)) = Real.cosh Real.pi := by
    rw [mul_neg, mul_one, Real.cosh_neg]
  have hexp_eq : Real.exp (-((-1 : ℝ) * (Real.pi / 4) * (-1))) = Real.exp (-Real.pi / 4) := by
    congr 1; ring
  rw [hcosh_eq, hexp_eq]
  have hden := d431_sqrt_cosh_pi_le
  have hdenpos : 0 < Real.sqrt (Real.cosh Real.pi) := Real.sqrt_pos.mpr (Real.cosh_pos _)
  have hnum : (21 / 25 : ℝ) * (9 / 20) ≤
      2 ^ (-(1 / 4 : ℝ)) * Real.exp (-Real.pi / 4) := by
    exact mul_le_mul d431_two_rpow_neg_quarter_ge d431_exp_neg_pi_div_four_ge
      (by positivity) (Real.rpow_nonneg (by norm_num) _)
  have hfrac : (11 / 100 : ℝ) ≤ (21 / 25 : ℝ) * (9 / 20) / (341 / 100) := by norm_num
  have hdiv : (21 / 25 : ℝ) * (9 / 20) / (341 / 100) ≤
      2 ^ (-(1 / 4 : ℝ)) * Real.exp (-Real.pi / 4) / Real.sqrt (Real.cosh Real.pi) := by
    exact div_le_div₀ (by positivity) hnum hdenpos hden
  exact le_trans hfrac hdiv

lemma d431_X_pos_ref_ge :
    (49 / 100 : ℝ) ≤ (2 : ℝ) ^ (-(1 / 4 : ℝ)) * Real.exp (-((1 : ℝ) * (Real.pi / 4) * (-1))) /
        Real.sqrt (Real.cosh (Real.pi * (-1))) := by
  have hcosh_eq : Real.cosh (Real.pi * (-1)) = Real.cosh Real.pi := by
    rw [mul_neg, mul_one, Real.cosh_neg]
  have hexp_eq : Real.exp (-((1 : ℝ) * (Real.pi / 4) * (-1))) = Real.exp (Real.pi / 4) := by
    congr 1; ring
  rw [hcosh_eq, hexp_eq]
  have hden := d431_sqrt_cosh_pi_le
  have hdenpos : 0 < Real.sqrt (Real.cosh Real.pi) := Real.sqrt_pos.mpr (Real.cosh_pos _)
  have hexpge : (2 : ℝ) ≤ Real.exp (Real.pi / 4) := by
    have hpi : (3.1415 : ℝ) < Real.pi := Real.pi_gt_d4
    have hq := Real.quadratic_le_exp_of_nonneg (by positivity : 0 ≤ Real.pi / 4)
    nlinarith
  have hnum : (42 / 25 : ℝ) ≤ 2 ^ (-(1 / 4 : ℝ)) * Real.exp (Real.pi / 4) := by
    have h1 := d431_two_rpow_neg_quarter_ge
    have hmul : (21 / 25 : ℝ) * 2 ≤ 2 ^ (-(1 / 4 : ℝ)) * Real.exp (Real.pi / 4) :=
      mul_le_mul h1 hexpge (by norm_num) (Real.rpow_nonneg (by norm_num) _)
    norm_num at hmul ⊢
    exact hmul
  have hfrac : (49 / 100 : ℝ) ≤ (42 / 25 : ℝ) / (341 / 100) := by norm_num
  have hdiv : (42 / 25 : ℝ) / (341 / 100) ≤
      2 ^ (-(1 / 4 : ℝ)) * Real.exp (Real.pi / 4) / Real.sqrt (Real.cosh Real.pi) := by
    exact div_le_div₀ (by positivity) hnum hdenpos hden
  exact le_trans hfrac hdiv

lemma d431_eps_le : 3 / (16 * Real.pi ^ 2) ≤ (19 / 1000 : ℝ) := by
  have hpi : (3.1415 : ℝ) < Real.pi := Real.pi_gt_d4
  have hsq : (3.1415 : ℝ) ^ 2 ≤ Real.pi ^ 2 := by nlinarith
  rw [div_le_iff₀ (by positivity : (0 : ℝ) < 16 * Real.pi ^ 2)]
  rw [div_mul_eq_mul_div] at *
  nlinarith

lemma d431_Jinf_plus_E_neg_le {t : ℝ} (hlo : -(67 / 48) ≤ t) (hhi : t ≤ -(11 / 8)) :
    Real.sqrt Real.pi *
        ((2 : ℝ) ^ (-(1 / 4 : ℝ)) * Real.exp (-((-1 : ℝ) * (Real.pi / 4) * t)) /
          Real.sqrt (Real.cosh (Real.pi * t))) + 3 * Real.sqrt Real.pi / (16 * Real.pi ^ 2) ≤
      (1 / 8 : ℝ) := by
  have hX := d431_X_neg_le hlo hhi
  have hXnon : 0 ≤ (2 : ℝ) ^ (-(1 / 4 : ℝ)) * Real.exp (-((-1 : ℝ) * (Real.pi / 4) * t)) /
      Real.sqrt (Real.cosh (Real.pi * t)) := by positivity
  have hpi_lt := d431_sqrt_pi_lt
  have hpi_non : 0 ≤ Real.sqrt Real.pi := Real.sqrt_nonneg _
  have h1 : Real.sqrt Real.pi * ((2 : ℝ) ^ (-(1 / 4 : ℝ)) * Real.exp (-((-1 : ℝ) * (Real.pi / 4) * t)) /
      Real.sqrt (Real.cosh (Real.pi * t))) ≤ (9 / 5 : ℝ) * (1 / 20) :=
    mul_le_mul hpi_lt hX hXnon (by norm_num)
  have hEeq : 3 * Real.sqrt Real.pi / (16 * Real.pi ^ 2) =
      Real.sqrt Real.pi * (3 / (16 * Real.pi ^ 2)) := by ring
  have hE : 3 * Real.sqrt Real.pi / (16 * Real.pi ^ 2) ≤ (9 / 5 : ℝ) * (19 / 1000) := by
    rw [hEeq]
    exact mul_le_mul hpi_lt d431_eps_le (by positivity) (by norm_num)
  linarith

lemma d431_Jinf_plus_E_pos_le {t : ℝ} (hlo : -(67 / 48) ≤ t) (hhi : t ≤ -(11 / 8)) :
    Real.sqrt Real.pi *
        ((2 : ℝ) ^ (-(1 / 4 : ℝ)) * Real.exp (-((1 : ℝ) * (Real.pi / 4) * t)) /
          Real.sqrt (Real.cosh (Real.pi * t))) + 3 * Real.sqrt Real.pi / (16 * Real.pi ^ 2) ≤
      (17 / 20 : ℝ) := by
  have hX := d431_X_pos_le hlo hhi
  have hXnon : 0 ≤ (2 : ℝ) ^ (-(1 / 4 : ℝ)) * Real.exp (-((1 : ℝ) * (Real.pi / 4) * t)) /
      Real.sqrt (Real.cosh (Real.pi * t)) := by positivity
  have hpi_lt := d431_sqrt_pi_lt
  have h1 : Real.sqrt Real.pi * ((2 : ℝ) ^ (-(1 / 4 : ℝ)) * Real.exp (-((1 : ℝ) * (Real.pi / 4) * t)) /
      Real.sqrt (Real.cosh (Real.pi * t))) ≤ (9 / 5 : ℝ) * (9 / 20) :=
    mul_le_mul hpi_lt hX hXnon (by norm_num)
  have hEeq : 3 * Real.sqrt Real.pi / (16 * Real.pi ^ 2) =
      Real.sqrt Real.pi * (3 / (16 * Real.pi ^ 2)) := by ring
  have hE : 3 * Real.sqrt Real.pi / (16 * Real.pi ^ 2) ≤ (9 / 5 : ℝ) * (19 / 1000) := by
    rw [hEeq]
    exact mul_le_mul hpi_lt d431_eps_le (by positivity) (by norm_num)
  linarith

lemma d431_Jinf_neg_gap :
    (4 / 25 : ℝ) ≤ Real.sqrt Real.pi *
        ((2 : ℝ) ^ (-(1 / 4 : ℝ)) * Real.exp (-((-1 : ℝ) * (Real.pi / 4) * (-1))) /
          Real.sqrt (Real.cosh (Real.pi * (-1)))) - 3 * Real.sqrt Real.pi / (16 * Real.pi ^ 2) := by
  have hX := d431_X_neg_ref_ge
  have hXnon : 0 ≤ (2 : ℝ) ^ (-(1 / 4 : ℝ)) * Real.exp (-((-1 : ℝ) * (Real.pi / 4) * (-1))) /
      Real.sqrt (Real.cosh (Real.pi * (-1))) := by positivity
  have hpi_gt := d431_sqrt_pi_gt
  have h1 : (177 / 100 : ℝ) * (11 / 100) ≤
      Real.sqrt Real.pi * ((2 : ℝ) ^ (-(1 / 4 : ℝ)) * Real.exp (-((-1 : ℝ) * (Real.pi / 4) * (-1))) /
        Real.sqrt (Real.cosh (Real.pi * (-1)))) :=
    mul_le_mul hpi_gt hX (by norm_num) (Real.sqrt_nonneg _)
  have hEeq : 3 * Real.sqrt Real.pi / (16 * Real.pi ^ 2) =
      Real.sqrt Real.pi * (3 / (16 * Real.pi ^ 2)) := by ring
  have hE : 3 * Real.sqrt Real.pi / (16 * Real.pi ^ 2) ≤ (9 / 5 : ℝ) * (19 / 1000) := by
    rw [hEeq]
    exact mul_le_mul d431_sqrt_pi_lt d431_eps_le (by positivity) (by norm_num)
  linarith

lemma d431_Jinf_pos_gap :
    (39 / 100 : ℝ) ≤ Real.sqrt Real.pi *
        ((2 : ℝ) ^ (-(1 / 4 : ℝ)) * Real.exp (-((1 : ℝ) * (Real.pi / 4) * (-1))) /
          Real.sqrt (Real.cosh (Real.pi * (-1)))) - 3 * Real.sqrt Real.pi / (16 * Real.pi ^ 2) := by
  have hX := d431_X_pos_ref_ge
  have hXnon : 0 ≤ (2 : ℝ) ^ (-(1 / 4 : ℝ)) * Real.exp (-((1 : ℝ) * (Real.pi / 4) * (-1))) /
      Real.sqrt (Real.cosh (Real.pi * (-1))) := by positivity
  have hpi_gt := d431_sqrt_pi_gt
  have h1 : (177 / 100 : ℝ) * (49 / 100) ≤
      Real.sqrt Real.pi * ((2 : ℝ) ^ (-(1 / 4 : ℝ)) * Real.exp (-((1 : ℝ) * (Real.pi / 4) * (-1))) /
        Real.sqrt (Real.cosh (Real.pi * (-1)))) :=
    mul_le_mul hpi_gt hX (by norm_num) (Real.sqrt_nonneg _)
  have hEeq : 3 * Real.sqrt Real.pi / (16 * Real.pi ^ 2) =
      Real.sqrt Real.pi * (3 / (16 * Real.pi ^ 2)) := by ring
  have hE : 3 * Real.sqrt Real.pi / (16 * Real.pi ^ 2) ≤ (9 / 5 : ℝ) * (19 / 1000) := by
    rw [hEeq]
    exact mul_le_mul d431_sqrt_pi_lt d431_eps_le (by positivity) (by norm_num)
  linarith

lemma d431_exp_diff_le {x y : ℝ} (h : |x - y| ≤ 1 / 48) :
    |Real.exp x - Real.exp y| ≤ 2 * Real.exp y * |x - y| := by
  have hle1 : |x - y| ≤ 1 := by linarith [abs_nonneg (x - y)]
  have hsq := Real.abs_exp_sub_one_sub_id_le (x := x - y) hle1
  have habs_small : |Real.exp (x - y) - 1| ≤ (49 / 48 : ℝ) * |x - y| := by
    have h1 : |Real.exp (x - y) - 1| ≤ |x - y| + |x - y| ^ 2 := by
      have hsq_abs : |Real.exp (x - y) - 1 - (x - y)| ≤ |x - y| ^ 2 := by
        simpa [sq_abs] using hsq
      have htri : |Real.exp (x - y) - 1| ≤ |Real.exp (x - y) - 1 - (x - y)| + |x - y| := by
        have heq : (Real.exp (x - y) - 1 - (x - y)) + (x - y) = Real.exp (x - y) - 1 := by ring
        have h := abs_add_le (Real.exp (x - y) - 1 - (x - y)) (x - y)
        rwa [heq] at h
      linarith [htri, hsq_abs]
    have h2 : |x - y| + |x - y| ^ 2 ≤ (49 / 48 : ℝ) * |x - y| := by
      have : |x - y| ^ 2 ≤ (1 / 48 : ℝ) * |x - y| := by
        have := mul_le_mul_of_nonneg_left h (abs_nonneg (x - y))
        nlinarith [abs_nonneg (x - y)]
      nlinarith [abs_nonneg (x - y)]
    linarith
  have hrewrite : Real.exp x - Real.exp y = Real.exp y * (Real.exp (x - y) - 1) := by
    rw [mul_sub, mul_one, ← Real.exp_add]; congr 2; ring
  rw [hrewrite, abs_mul, abs_of_pos (Real.exp_pos y)]
  calc Real.exp y * |Real.exp (x - y) - 1|
      ≤ Real.exp y * ((49 / 48 : ℝ) * |x - y|) := mul_le_mul_of_nonneg_left habs_small (Real.exp_pos y).le
    _ ≤ 2 * Real.exp y * |x - y| := by
        have hpos := Real.exp_pos y
        nlinarith [abs_nonneg (x - y)]

theorem d431_large_delta_step {δ : ℝ} (hδ : 1 ≤ |δ|) {t1 t2 : ℝ}
    (h1lo : -(67 / 48) ≤ t1) (h1hi : t1 ≤ -(11 / 8))
    (h2lo : -(67 / 48) ≤ t2) (h2hi : t2 ≤ -(11 / 8)) :
    |‖mellin (fun u : ℝ => (Real.exp (-u ^ 2 / 2) : ℂ) *
        Complex.exp (2 * Real.pi * Complex.I * (((δ * u : ℝ)) : ℂ)))
        ((1 / 2 : ℂ) + (t1 : ℝ) * Complex.I)‖ -
      ‖mellin (fun u : ℝ => (Real.exp (-u ^ 2 / 2) : ℂ) *
        Complex.exp (2 * Real.pi * Complex.I * (((δ * u : ℝ)) : ℂ)))
        ((1 / 2 : ℂ) + (t2 : ℝ) * Complex.I)‖| ≤
      24 * |t1 - t2| *
        ‖mellin (fun u : ℝ => (Real.exp (-u ^ 2 / 2) : ℂ) *
          Complex.exp (2 * Real.pi * Complex.I * (((δ * u : ℝ)) : ℂ)))
          ((1 / 2 : ℂ) + ((-1 : ℝ) : ℂ) * Complex.I)‖ := by
  let σ : ℝ := if 0 ≤ δ then 1 else -1
  let W : ℝ := 2 * Real.pi * |δ|
  let s : ℝ → ℂ := fun t => (1 / 2 : ℂ) + (t : ℝ) * Complex.I
  let r : ℂ := 1 + (((1 : ℝ) * σ : ℝ) : ℂ) * Complex.I
  let J : ℝ → ℂ := fun t => ∫ v : ℝ in Ioi (0 : ℝ),
    (v : ℂ) ^ (s t - 1) * Complex.exp (-((1 - (σ : ℂ) * Complex.I) * (v : ℂ))) *
      Complex.exp (-Complex.I * ((σ * (v / W) ^ 2 : ℝ) : ℂ))
  let Jinf : ℝ → ℂ := fun t => ∫ v : ℝ in Ioi (0 : ℝ),
    (v : ℂ) ^ (s t - 1) * Complex.exp (-((1 - (σ : ℂ) * Complex.I) * (v : ℂ)))
  have hσ : σ = 1 ∨ σ = -1 := by
    dsimp [σ]; split_ifs <;> [exact Or.inl rfl; exact Or.inr rfl]
  have hW : 2 * Real.pi ≤ W := by
    dsimp [W]; nlinarith [Real.pi_pos]
  have hWpos : 0 < W := lt_of_lt_of_le (by positivity) hW
  have hrep : ∀ t : ℝ,
      ‖mellin (fun u : ℝ => (Real.exp (-u ^ 2 / 2) : ℂ) *
          Complex.exp (2 * Real.pi * Complex.I * (((δ * u : ℝ)) : ℂ))) (s t)‖ =
        W ^ (-(1 / 2 : ℝ)) * ‖r ^ (s t)‖ * ‖J t‖ := by
    intro t
    have h := wrap_mellin_norm_eq hδ t
    dsimp [σ, W, s, J, r] at h ⊢
    simpa [r] using h
  have hJdiff : ‖J t1 - J t2‖ ≤ (43 / 10 : ℝ) * |t1 - t2| := by
    have h := d431_J_int_diff_le σ W t1 t2
    dsimp only [J, s] at h ⊢
    exact h
  have hErr1 : ‖J t1 - Jinf t1‖ ≤ 3 * Real.sqrt Real.pi / (16 * Real.pi ^ 2) := by
    have h := wrap_norm_J_sub_J_inf_le hσ hW (s := s t1) (by simp [s])
    simpa [J, Jinf, s, r] using h
  have hErr0 : ‖J (-1) - Jinf (-1)‖ ≤ 3 * Real.sqrt Real.pi / (16 * Real.pi ^ 2) := by
    have h := wrap_norm_J_sub_J_inf_le hσ hW (s := s (-1)) (by simp [s])
    simpa [J, Jinf, s, r] using h
  have hJinf1 : ‖Jinf t1‖ = Real.sqrt Real.pi *
      ((2 : ℝ) ^ (-(1 / 4 : ℝ)) * Real.exp (-(σ * (Real.pi / 4) * t1)) /
        Real.sqrt (Real.cosh (Real.pi * t1))) := by
    have h := wrap_norm_J_inf_eq hσ t1
    simpa [Jinf, s] using h
  have hJinf0 : ‖Jinf (-1)‖ = Real.sqrt Real.pi *
      ((2 : ℝ) ^ (-(1 / 4 : ℝ)) * Real.exp (-(σ * (Real.pi / 4) * (-1))) /
        Real.sqrt (Real.cosh (Real.pi * (-1)))) := by
    have h := wrap_norm_J_inf_eq hσ (-1)
    simpa [Jinf, s] using h
  have hR (t : ℝ) : ‖r ^ (s t)‖ = 2 ^ (1 / 4 : ℝ) * Real.exp (-(σ * (Real.pi / 4) * t)) := by
    have h := wrap_rayWeight_norm t hσ
    simpa [r, s] using h
  have hP (t : ℝ) : ‖r ^ (s t)‖ =
      ‖r ^ (s (-1))‖ * Real.exp (-(σ * (Real.pi / 4) * (t + 1))) := by
    rw [hR, hR]
    have hsum : Real.exp (-(σ * (Real.pi / 4) * (-1))) *
        Real.exp (-(σ * (Real.pi / 4) * (t + 1))) =
        Real.exp (-(σ * (Real.pi / 4) * t)) := by
      rw [← Real.exp_add]; congr 1; ring
    conv_rhs => rw [mul_assoc, hsum]
  have hdt_le : |t1 - t2| ≤ 1 / 48 := by
    rw [abs_le]; constructor <;> linarith
  have hQle : ‖J t1‖ ≤ ‖Jinf t1‖ + 3 * Real.sqrt Real.pi / (16 * Real.pi ^ 2) := by
    have := norm_sub_norm_le (J t1) (Jinf t1)
    linarith
  have hQge : ‖Jinf (-1)‖ - 3 * Real.sqrt Real.pi / (16 * Real.pi ^ 2) ≤ ‖J (-1)‖ := by
    have := norm_sub_norm_le (Jinf (-1)) (J (-1))
    rw [norm_sub_rev] at this
    linarith
  have hRdiff : |‖r ^ (s t1)‖ - ‖r ^ (s t2)‖| ≤ 2 * |t1 - t2| * ‖r ^ (s t2)‖ := by
    rw [hR, hR]
    have hx : |(-(σ * (Real.pi / 4) * t1)) - (-(σ * (Real.pi / 4) * t2))| ≤ 1 / 48 := by
      have : (-(σ * (Real.pi / 4) * t1)) - (-(σ * (Real.pi / 4) * t2)) =
          -(σ * (Real.pi / 4)) * (t1 - t2) := by ring
      rw [this, abs_mul, abs_neg, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < Real.pi / 4)]
      have hpi4 : Real.pi / 4 ≤ 1 := by nlinarith [Real.pi_lt_four]
      have hσabs : |σ| = 1 := by rcases hσ with h | h <;> simp [h]
      rw [hσabs, one_mul]
      nlinarith [abs_nonneg (t1 - t2), hdt_le, hpi4]
    have hE := d431_exp_diff_le (x := -(σ * (Real.pi / 4) * t1))
      (y := -(σ * (Real.pi / 4) * t2)) hx
    have h2 : |2 ^ (1 / 4 : ℝ) * Real.exp (-(σ * (Real.pi / 4) * t1)) -
        2 ^ (1 / 4 : ℝ) * Real.exp (-(σ * (Real.pi / 4) * t2))| =
        2 ^ (1 / 4 : ℝ) * |Real.exp (-(σ * (Real.pi / 4) * t1)) -
          Real.exp (-(σ * (Real.pi / 4) * t2))| := by
      rw [← mul_sub, abs_mul, abs_of_pos (Real.rpow_pos_of_pos (by norm_num) _)]
    rw [h2]
    have hdist : |(-(σ * (Real.pi / 4) * t1)) - (-(σ * (Real.pi / 4) * t2))| ≤
        |t1 - t2| := by
      have : (-(σ * (Real.pi / 4) * t1)) - (-(σ * (Real.pi / 4) * t2)) =
          -(σ * (Real.pi / 4)) * (t1 - t2) := by ring
      rw [this, abs_mul, abs_neg, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < Real.pi / 4)]
      have hσabs : |σ| = 1 := by rcases hσ with h | h <;> simp [h]
      rw [hσabs, one_mul]
      nlinarith [abs_nonneg (t1 - t2), Real.pi_lt_four]
    have h2q_pos : 0 < (2 : ℝ) ^ (1 / 4 : ℝ) := Real.rpow_pos_of_pos (by norm_num) _
    calc 2 ^ (1 / 4 : ℝ) * |Real.exp (-(σ * (Real.pi / 4) * t1)) -
          Real.exp (-(σ * (Real.pi / 4) * t2))|
        ≤ 2 ^ (1 / 4 : ℝ) * (2 * Real.exp (-(σ * (Real.pi / 4) * t2)) *
            |(-(σ * (Real.pi / 4) * t1)) - (-(σ * (Real.pi / 4) * t2))|) :=
          mul_le_mul_of_nonneg_left hE h2q_pos.le
      _ ≤ 2 ^ (1 / 4 : ℝ) * (2 * Real.exp (-(σ * (Real.pi / 4) * t2)) * |t1 - t2|) := by
          gcongr
      _ = 2 * |t1 - t2| * (2 ^ (1 / 4 : ℝ) * Real.exp (-(σ * (Real.pi / 4) * t2))) := by ring
  have hQdiff : |‖J t1‖ - ‖J t2‖| ≤ (43 / 10 : ℝ) * |t1 - t2| :=
    (abs_norm_sub_norm_le _ _).trans hJdiff
  have hmain : |‖mellin (fun u : ℝ => (Real.exp (-u ^ 2 / 2) : ℂ) *
        Complex.exp (2 * Real.pi * Complex.I * (((δ * u : ℝ)) : ℂ))) (s t1)‖ -
      ‖mellin (fun u : ℝ => (Real.exp (-u ^ 2 / 2) : ℂ) *
        Complex.exp (2 * Real.pi * Complex.I * (((δ * u : ℝ)) : ℂ))) (s t2)‖| ≤
      W ^ (-(1 / 2 : ℝ)) * |t1 - t2| *
        (‖r ^ (s t2)‖ * (2 * (‖Jinf t1‖ + 3 * Real.sqrt Real.pi / (16 * Real.pi ^ 2)) +
          (43 / 10 : ℝ))) := by
    rw [hrep t1, hrep t2]
    have hsplit : |W ^ (-(1 / 2 : ℝ)) * ‖r ^ (s t1)‖ * ‖J t1‖ -
        W ^ (-(1 / 2 : ℝ)) * ‖r ^ (s t2)‖ * ‖J t2‖| ≤
        W ^ (-(1 / 2 : ℝ)) *
          (|‖r ^ (s t1)‖ - ‖r ^ (s t2)‖| * ‖J t1‖ +
            ‖r ^ (s t2)‖ * |‖J t1‖ - ‖J t2‖|) := by
      have hfac : W ^ (-(1 / 2 : ℝ)) * ‖r ^ (s t1)‖ * ‖J t1‖ -
          W ^ (-(1 / 2 : ℝ)) * ‖r ^ (s t2)‖ * ‖J t2‖ =
          W ^ (-(1 / 2 : ℝ)) * ((‖r ^ (s t1)‖ - ‖r ^ (s t2)‖) * ‖J t1‖ +
            ‖r ^ (s t2)‖ * (‖J t1‖ - ‖J t2‖)) := by ring
      rw [hfac, abs_mul, abs_of_nonneg (Real.rpow_nonneg hWpos.le _)]
      have htri : |(‖r ^ (s t1)‖ - ‖r ^ (s t2)‖) * ‖J t1‖ +
            ‖r ^ (s t2)‖ * (‖J t1‖ - ‖J t2‖)| ≤
          |‖r ^ (s t1)‖ - ‖r ^ (s t2)‖| * ‖J t1‖ +
            ‖r ^ (s t2)‖ * |‖J t1‖ - ‖J t2‖| := by
        have h1 := abs_add_le ((‖r ^ (s t1)‖ - ‖r ^ (s t2)‖) * ‖J t1‖)
          (‖r ^ (s t2)‖ * (‖J t1‖ - ‖J t2‖))
        have h2 := abs_mul (‖r ^ (s t1)‖ - ‖r ^ (s t2)‖) ‖J t1‖
        have h3 := abs_mul ‖r ^ (s t2)‖ (‖J t1‖ - ‖J t2‖)
        rw [abs_of_nonneg (norm_nonneg _)] at h2 h3
        rw [h2, h3] at h1
        exact h1
      exact mul_le_mul_of_nonneg_left htri (Real.rpow_nonneg hWpos.le _)
    refine hsplit.trans ?_
    have hWfac : 0 ≤ W ^ (-(1 / 2 : ℝ)) := Real.rpow_nonneg hWpos.le _
    rw [mul_assoc]
    apply mul_le_mul_of_nonneg_left ?_ hWfac
    calc |‖r ^ (s t1)‖ - ‖r ^ (s t2)‖| * ‖J t1‖ +
          ‖r ^ (s t2)‖ * |‖J t1‖ - ‖J t2‖|
        ≤ (2 * |t1 - t2| * ‖r ^ (s t2)‖) * (‖Jinf t1‖ + 3 * Real.sqrt Real.pi / (16 * Real.pi ^ 2)) +
          ‖r ^ (s t2)‖ * ((43 / 10 : ℝ) * |t1 - t2|) := by
          apply add_le_add
          · exact mul_le_mul hRdiff hQle (norm_nonneg _) (by positivity)
          · exact mul_le_mul_of_nonneg_left hQdiff (norm_nonneg _)
      _ = |t1 - t2| * (‖r ^ (s t2)‖ * (2 * (‖Jinf t1‖ + 3 * Real.sqrt Real.pi / (16 * Real.pi ^ 2)) +
            (43 / 10 : ℝ))) := by ring
  have hbound : ‖r ^ (s t2)‖ * (2 * (‖Jinf t1‖ + 3 * Real.sqrt Real.pi / (16 * Real.pi ^ 2)) +
        (43 / 10 : ℝ)) ≤ 24 * ‖r ^ (s (-1))‖ *
        (‖Jinf (-1)‖ - 3 * Real.sqrt Real.pi / (16 * Real.pi ^ 2)) := by
    rcases hσ with hσ1 | hσm1
    · have hσ1eq : σ = 1 := hσ1
      rw [hσ1eq] at hJinf1 hJinf0
      have hJb := d431_Jinf_plus_E_pos_le h1lo h1hi
      have hgap := d431_Jinf_pos_gap
      have hPle : Real.exp (-(1 * (Real.pi / 4) * (t2 + 1))) ≤ 7 / 5 := by
        have harg : -(1 * (Real.pi / 4) * (t2 + 1)) ≤ 19 * Real.pi / 192 := by
          calc -(1 * (Real.pi / 4) * (t2 + 1)) = (Real.pi / 4) * (-(t2 + 1)) := by ring
            _ ≤ (Real.pi / 4) * (19 / 48) := by
                gcongr; linarith
            _ = 19 * Real.pi / 192 := by ring
        calc Real.exp (-(1 * (Real.pi / 4) * (t2 + 1)))
            ≤ Real.exp (19 * Real.pi / 192) := Real.exp_le_exp.mpr harg
          _ ≤ 7 / 5 := d431_exp_19pi_192_le_7_5
      have hR2 : ‖r ^ (s t2)‖ = ‖r ^ (s (-1))‖ * Real.exp (-(1 * (Real.pi / 4) * (t2 + 1))) := by
        simpa [hσ1eq] using hP t2
      have hR2le : ‖r ^ (s t2)‖ ≤ ‖r ^ (s (-1))‖ * (7 / 5) := by
        rw [hR2]; exact mul_le_mul_of_nonneg_left hPle (norm_nonneg _)
      have hJinf_t1_eq : ‖Jinf t1‖ = Real.sqrt Real.pi *
          ((2 : ℝ) ^ (-(1 / 4 : ℝ)) * Real.exp (-((1 : ℝ) * (Real.pi / 4) * t1)) /
            Real.sqrt (Real.cosh (Real.pi * t1))) := by
        simpa [hσ1] using hJinf1
      have hJinf0_eq : ‖Jinf (-1)‖ = Real.sqrt Real.pi *
          ((2 : ℝ) ^ (-(1 / 4 : ℝ)) * Real.exp (-((1 : ℝ) * (Real.pi / 4) * (-1))) /
            Real.sqrt (Real.cosh (Real.pi * (-1)))) := by
        simpa [hσ1] using hJinf0
      have hcoef : 2 * (‖Jinf t1‖ + 3 * Real.sqrt Real.pi / (16 * Real.pi ^ 2)) + (43 / 10 : ℝ) ≤
          (120 / 7 : ℝ) * (‖Jinf (-1)‖ - 3 * Real.sqrt Real.pi / (16 * Real.pi ^ 2)) := by
        rw [hJinf_t1_eq, hJinf0_eq]
        nlinarith [hJb, hgap]
      calc ‖r ^ (s t2)‖ * (2 * (‖Jinf t1‖ + 3 * Real.sqrt Real.pi / (16 * Real.pi ^ 2)) + (43 / 10 : ℝ))
          ≤ (‖r ^ (s (-1))‖ * (7 / 5)) *
              ((120 / 7 : ℝ) * (‖Jinf (-1)‖ - 3 * Real.sqrt Real.pi / (16 * Real.pi ^ 2))) := by
            exact mul_le_mul hR2le hcoef (by have := norm_nonneg (Jinf t1); positivity) (by positivity)
        _ = 24 * ‖r ^ (s (-1))‖ * (‖Jinf (-1)‖ - 3 * Real.sqrt Real.pi / (16 * Real.pi ^ 2)) := by ring
    · have hσm1eq : σ = -1 := hσm1
      rw [hσm1eq] at hJinf1 hJinf0
      have hJb := d431_Jinf_plus_E_neg_le h1lo h1hi
      have hgap := d431_Jinf_neg_gap
      have hPle : Real.exp (-((-1) * (Real.pi / 4) * (t2 + 1))) ≤ 3 / 4 := by
        have harg : -((-1) * (Real.pi / 4) * (t2 + 1)) ≤ -(3 * Real.pi / 32) := by
          calc -((-1) * (Real.pi / 4) * (t2 + 1)) = (Real.pi / 4) * (t2 + 1) := by ring
            _ ≤ (Real.pi / 4) * (-(3 / 8)) := by
                gcongr; linarith
            _ = -(3 * Real.pi / 32) := by ring
        calc Real.exp (-((-1) * (Real.pi / 4) * (t2 + 1)))
            ≤ Real.exp (-(3 * Real.pi / 32)) := Real.exp_le_exp.mpr harg
          _ ≤ 3 / 4 := d431_exp_neg_3pi_32_le_3_4
      have hR2 : ‖r ^ (s t2)‖ = ‖r ^ (s (-1))‖ * Real.exp (-((-1) * (Real.pi / 4) * (t2 + 1))) := by
        simpa [hσm1eq] using hP t2
      have hR2le : ‖r ^ (s t2)‖ ≤ ‖r ^ (s (-1))‖ * (3 / 4) := by
        rw [hR2]; exact mul_le_mul_of_nonneg_left hPle (norm_nonneg _)
      have hJinf_t1_eq : ‖Jinf t1‖ = Real.sqrt Real.pi *
          ((2 : ℝ) ^ (-(1 / 4 : ℝ)) * Real.exp (-((-1 : ℝ) * (Real.pi / 4) * t1)) /
            Real.sqrt (Real.cosh (Real.pi * t1))) := by
        simpa [hσm1] using hJinf1
      have hJinf0_eq : ‖Jinf (-1)‖ = Real.sqrt Real.pi *
          ((2 : ℝ) ^ (-(1 / 4 : ℝ)) * Real.exp (-((-1 : ℝ) * (Real.pi / 4) * (-1))) /
            Real.sqrt (Real.cosh (Real.pi * (-1)))) := by
        simpa [hσm1] using hJinf0
      have hcoef : 2 * (‖Jinf t1‖ + 3 * Real.sqrt Real.pi / (16 * Real.pi ^ 2)) + (43 / 10 : ℝ) ≤
          (32 : ℝ) * (‖Jinf (-1)‖ - 3 * Real.sqrt Real.pi / (16 * Real.pi ^ 2)) := by
        rw [hJinf_t1_eq, hJinf0_eq]
        nlinarith [hJb, hgap]
      calc ‖r ^ (s t2)‖ * (2 * (‖Jinf t1‖ + 3 * Real.sqrt Real.pi / (16 * Real.pi ^ 2)) + (43 / 10 : ℝ))
          ≤ (‖r ^ (s (-1))‖ * (3 / 4)) *
              ((32 : ℝ) * (‖Jinf (-1)‖ - 3 * Real.sqrt Real.pi / (16 * Real.pi ^ 2))) := by
            exact mul_le_mul hR2le hcoef (by have := norm_nonneg (Jinf t1); positivity) (by positivity)
        _ = 24 * ‖r ^ (s (-1))‖ * (‖Jinf (-1)‖ - 3 * Real.sqrt Real.pi / (16 * Real.pi ^ 2)) := by ring
  have hfinal : |‖mellin (fun u : ℝ => (Real.exp (-u ^ 2 / 2) : ℂ) *
        Complex.exp (2 * Real.pi * Complex.I * (((δ * u : ℝ)) : ℂ))) (s t1)‖ -
      ‖mellin (fun u : ℝ => (Real.exp (-u ^ 2 / 2) : ℂ) *
        Complex.exp (2 * Real.pi * Complex.I * (((δ * u : ℝ)) : ℂ))) (s t2)‖| ≤
      24 * |t1 - t2| * (W ^ (-(1 / 2 : ℝ)) * ‖r ^ (s (-1))‖ *
        (‖Jinf (-1)‖ - 3 * Real.sqrt Real.pi / (16 * Real.pi ^ 2))) := by
    calc _ ≤ W ^ (-(1 / 2 : ℝ)) * |t1 - t2| *
          (‖r ^ (s t2)‖ * (2 * (‖Jinf t1‖ + 3 * Real.sqrt Real.pi / (16 * Real.pi ^ 2)) +
            (43 / 10 : ℝ))) := hmain
      _ ≤ W ^ (-(1 / 2 : ℝ)) * |t1 - t2| *
          (24 * ‖r ^ (s (-1))‖ *
            (‖Jinf (-1)‖ - 3 * Real.sqrt Real.pi / (16 * Real.pi ^ 2))) := by
          gcongr
      _ = 24 * |t1 - t2| * (W ^ (-(1 / 2 : ℝ)) * ‖r ^ (s (-1))‖ *
            (‖Jinf (-1)‖ - 3 * Real.sqrt Real.pi / (16 * Real.pi ^ 2))) := by ring
  have hQ0_eq : ‖mellin (fun u : ℝ => (Real.exp (-u ^ 2 / 2) : ℂ) *
        Complex.exp (2 * Real.pi * Complex.I * (((δ * u : ℝ)) : ℂ))) (s (-1))‖ =
      W ^ (-(1 / 2 : ℝ)) * ‖r ^ (s (-1))‖ * ‖J (-1)‖ := hrep (-1)
  have hQ0_ge : ‖J (-1)‖ ≥ ‖Jinf (-1)‖ - 3 * Real.sqrt Real.pi / (16 * Real.pi ^ 2) := hQge
  calc _ ≤ 24 * |t1 - t2| * (W ^ (-(1 / 2 : ℝ)) * ‖r ^ (s (-1))‖ *
        (‖Jinf (-1)‖ - 3 * Real.sqrt Real.pi / (16 * Real.pi ^ 2))) := hfinal
    _ ≤ 24 * |t1 - t2| * (W ^ (-(1 / 2 : ℝ)) * ‖r ^ (s (-1))‖ * ‖J (-1)‖) := by
        gcongr
    _ = 24 * |t1 - t2| * ‖mellin (fun u : ℝ => (Real.exp (-u ^ 2 / 2) : ℂ) *
        Complex.exp (2 * Real.pi * Complex.I * (((δ * u : ℝ)) : ℂ))) (s (-1))‖ := by
        rw [hQ0_eq]


end LeanLab.HelfgottMajor.Decomp431a
