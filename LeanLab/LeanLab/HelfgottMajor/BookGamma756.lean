import LeanLab.DERZ1997.Decomp370a
import LeanLab.HelfgottMajor.SPLIT_S1_digamma_stirling6

/-!
The Gamma phase contribution to Helfgott Part I page 73.
The checked Stirling estimate in DERZ1997.Decomp370a fixes the constant at infinity.
The quarter line digamma bound then controls the integral by monotonicity.
AI wrote this Lean code. Binary Goldbach is open.
-/

namespace LeanLab.HelfgottMajor.BookGamma756
open Complex Filter Topology LeanLab.DERZ1997.Decomp370a

/-- A first-order bound for the real digamma value on the quarter line.
It uses the checked reciprocal-power expansion behind Helfgott Part I, page 73. -/
private theorem digamma_log_bound {s : ℝ} (hs : 7 ≤ s)
    (hexpansion :
      ‖Complex.log (1 / 4 + (s : ℂ) * I) - 1 / (2 * (1 / 4 + (s : ℂ) * I)) -
        1 / (12 * (1 / 4 + (s : ℂ) * I) ^ 2) + 1 / (120 * (1 / 4 + (s : ℂ) * I) ^ 4) -
        1 / (252 * (1 / 4 + (s : ℂ) * I) ^ 6) -
        logDeriv Complex.Gamma (1 / 4 + (s : ℂ) * I)‖ ≤ 0.005 / s ^ 8) :
    |(logDeriv Complex.Gamma (1 / 4 + (s : ℂ) * I)).re - Real.log s| ≤ 1 / (20 * s ^ 2) := by
  set z : ℂ := 1 / 4 + (s : ℂ) * I with hz
  set D : ℝ := s ^ 2 + 1 / 16 with hD
  have hs0 : 0 < s := by linarith
  have hs2 : 49 ≤ s ^ 2 := by nlinarith
  have hDs : s ^ 2 ≤ D := by rw [hD]; linarith
  have hD0 : 0 < D := lt_of_lt_of_le (by positivity) hDs
  have hzre : z.re = 1 / 4 := by simp [hz]
  have hzim : z.im = s := by simp [hz]
  have hz2 : ‖z‖ ^ 2 = D := by rw [Complex.sq_norm, Complex.normSq_apply, hzre, hzim, hD]; ring
  have hnorm : s ≤ ‖z‖ := by
    simpa [hzim, abs_of_pos hs0] using Complex.abs_im_le_norm z
  have hlog : (Complex.log z).re - Real.log s = Real.log (1 + 1 / (16 * s ^ 2)) / 2 := by
    have hratio : (‖z‖ / s) ^ 2 = 1 + 1 / (16 * s ^ 2) := by
      rw [div_pow, hz2, hD]
      field_simp
    rw [Complex.log_re, ← Real.log_div (hs0.trans_le hnorm).ne' hs0.ne',
      ← hratio, Real.log_pow]
    ring
  have hlog_bounds : 0 ≤ (Complex.log z).re - Real.log s ∧
      (Complex.log z).re - Real.log s ≤ 1 / (32 * s ^ 2) := by
    rw [hlog]
    have hsmall : 0 ≤ 1 / (16 * s ^ 2) := by positivity
    have hL := Real.log_nonneg (show 1 ≤ 1 + 1 / (16 * s ^ 2) by linarith)
    have hU := Real.log_le_sub_one_of_pos (show 0 < 1 + 1 / (16 * s ^ 2) by linarith)
    constructor
    · positivity
    · calc
        _ ≤ (1 / (16 * s ^ 2)) / 2 := by linarith
        _ = _ := by ring
  have hden : Complex.normSq z = D := (Complex.sq_norm z).symm.trans hz2
  have hinv : z⁻¹ = ((1 / (4 * D) : ℝ) : ℂ) + ((-s / D : ℝ) : ℂ) * I := by
    apply Complex.ext
    · simp only [Complex.inv_re, hzre, hden, Complex.add_re, Complex.ofReal_re,
        Complex.mul_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero]
      ring
    · simp only [Complex.inv_im, hzim, hden, Complex.add_im, Complex.ofReal_im,
        Complex.mul_im, Complex.ofReal_re, Complex.I_im, Complex.I_re, mul_one,
        zero_mul, add_zero, zero_add]
  have hfirst : (1 / (2 * z) + 1 / (12 * z ^ 2)).re = 1 / (24 * D) + 1 / (96 * D ^ 2) := by
    rw [one_div, one_div, mul_inv_rev, mul_inv_rev, ← inv_pow, hinv]
    simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, pow_two]
    rw [show (2 : ℂ)⁻¹ = ((1 / 2 : ℝ) : ℂ) by norm_num,
      show (12 : ℂ)⁻¹ = ((1 / 12 : ℝ) : ℂ) by norm_num]
    simp only [Complex.ofReal_re, Complex.ofReal_im]
    field_simp [hD0.ne']
    rw [hD]
    ring
  have hfirst_upper : 1 / (24 * D) + 1 / (96 * D ^ 2) ≤
      (1 / 24 + 1 / (96 * 49)) / s ^ 2 := by
    calc
      _ ≤ 1 / (24 * s ^ 2) + 1 / (96 * (49 * s ^ 2)) := by
        apply add_le_add <;> apply one_div_le_one_div_of_le (by positivity)
        · gcongr
        · have hD49 : 49 ≤ D := hs2.trans hDs
          have hmul := mul_le_mul hD49 hDs (sq_nonneg s) hD0.le
          nlinarith
      _ = _ := by ring
  let R : ℂ := 1 / (120 * z ^ 4) - 1 / (252 * z ^ 6)
  have hR : ‖R‖ ≤ 1 / (1000 * s ^ 2) - 0.005 / s ^ 8 := by
    have hpow (n : ℕ) (hn : 2 ≤ n) : s ^ 2 * 7 ^ (n - 2) ≤ ‖z‖ ^ n := by
      have ht : s ^ 2 * 7 ^ (n - 2) ≤ s ^ 2 * s ^ (n - 2) := by gcongr
      rw [← pow_add, Nat.add_sub_of_le hn] at ht
      exact ht.trans (pow_le_pow_left₀ hs0.le hnorm _)
    have h4 : 1 / (120 * ‖z‖ ^ 4) ≤ 1 / (120 * (s ^ 2 * 49)) := by
      apply one_div_le_one_div_of_le (by positivity)
      gcongr
      exact_mod_cast hpow 4 (by norm_num)
    have h6 : 1 / (252 * ‖z‖ ^ 6) ≤ 1 / (252 * (s ^ 2 * 2401)) := by
      apply one_div_le_one_div_of_le (by positivity)
      gcongr
      exact_mod_cast hpow 6 (by norm_num)
    have h8 : 0.005 / s ^ 8 ≤ 0.005 / (s ^ 2 * 117649) := by
      apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
      calc
        _ ≤ s ^ 2 * s ^ 6 := by
          apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
          have h := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 7) hs 6
          norm_num at h
          exact h
        _ = _ := by ring
    have htriangle := norm_sub_le (1 / (120 * z ^ 4)) (1 / (252 * z ^ 6))
    simp only [norm_div, norm_one, norm_mul, Complex.norm_ofNat, norm_pow] at htriangle
    apply le_sub_iff_add_le.mpr
    calc
      _ ≤ 1 / (120 * (s ^ 2 * 49)) + 1 / (252 * (s ^ 2 * 2401)) + 0.005 / (s ^ 2 * 117649) :=
        add_le_add ((show ‖R‖ ≤ _ from htriangle).trans (add_le_add h4 h6)) h8
      _ ≤ _ := by
        field_simp [hs0.ne']
        norm_num
  have herr : |(logDeriv Gamma z).re - (Complex.log z).re +
      (1 / (2 * z) + 1 / (12 * z ^ 2)).re| ≤ 1 / (1000 * s ^ 2) := by
    have he := (Complex.abs_re_le_norm _).trans hexpansion
    have hr := (Complex.abs_re_le_norm R).trans hR
    simp only [Complex.sub_re, Complex.add_re] at he hr ⊢
    rw [abs_le] at he hr ⊢
    simp only [R, Complex.sub_re] at hr
    constructor <;> linarith [he.1, he.2, hr.1, hr.2]
  rw [hfirst, abs_le] at herr
  have hpos : 0 ≤ 1 / (24 * D) + 1 / (96 * D ^ 2) := by positivity
  have hlo : 1 / (1000 * s ^ 2) + (1 / 24 + 1 / (96 * 49)) / s ^ 2 ≤ 1 / (20 * s ^ 2) := by
    field_simp [hs0.ne']; norm_num
  have hhi : 1 / (1000 * s ^ 2) + 1 / (32 * s ^ 2) ≤ 1 / (20 * s ^ 2) := by
    field_simp [hs0.ne']; norm_num
  rw [abs_le]
  constructor <;> linarith [hlog_bounds.1, hlog_bounds.2, herr.1, herr.2]

private theorem gamma_error_limit {G : ℝ → ℝ}
    (happrox : ∀ t : ℝ, 1 ≤ t →
      |G t - t / 2 * Real.log (t / (2 * Real.exp 1)) -
        (t / 4 * Real.log (1 + 1 / (4 * t ^ 2)) - Real.arctan (2 * t) / 4)| ≤ 1 / (3 * t)) :
    Tendsto (fun t : ℝ => G t - (t / 2 * Real.log (t / 2) - t / 2 - Real.pi / 8)) atTop (𝓝 0) := by
  have hrecip (c : ℝ) : Tendsto (fun t : ℝ => c / t) atTop (𝓝 0) := by
    simpa only [div_eq_mul_inv, mul_zero] using
      (tendsto_const_nhds (x := c)).mul tendsto_inv_atTop_zero
  have hlog : Tendsto (fun t : ℝ => t / 4 * Real.log (1 + 1 / (4 * t ^ 2))) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (hrecip (1 / 16)) ?_ ?_
    · filter_upwards [eventually_ge_atTop (1 : ℝ)] with t ht
      have hl : 0 ≤ Real.log (1 + 1 / (4 * t ^ 2)) := Real.log_nonneg (by
        have : 0 ≤ 1 / (4 * t ^ 2) := by positivity
        linarith)
      exact mul_nonneg (by positivity) hl
    · filter_upwards [eventually_ge_atTop (1 : ℝ)] with t ht
      have ht0 : 0 < t := by linarith
      have hh := Real.log_le_sub_one_of_pos (show 0 < 1 + 1 / (4 * t ^ 2) by positivity)
      calc
        _ ≤ t / 4 * (1 / (4 * t ^ 2)) := by gcongr; linarith
        _ = _ := by field_simp; ring
  have htwice : Tendsto (fun t : ℝ => 2 * t) atTop atTop :=
    (tendsto_const_mul_atTop_of_pos (by norm_num : 0 < (2 : ℝ))).2 tendsto_id
  have ha : Tendsto (fun t : ℝ => Real.arctan (2 * t) / 4) atTop (𝓝 ((Real.pi / 2) / 4)) :=
    (Real.tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds).comp
      htwice |>.div_const 4
  let E (t : ℝ) :=
    G t - t / 2 * Real.log (t / (2 * Real.exp 1)) -
      (t / 4 * Real.log (1 + 1 / (4 * t ^ 2)) - Real.arctan (2 * t) / 4)
  have hE : Tendsto E atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (hrecip (1 / 3)) ?_ ?_
    · exact Eventually.of_forall fun t => norm_nonneg (E t)
    · filter_upwards [eventually_ge_atTop (1 : ℝ)] with t ht
      simpa only [E, Real.norm_eq_abs, div_div, one_mul] using happrox t ht
  have hc := ((hE.add hlog).sub ha).add_const (Real.pi / 8)
  have hzero : 0 + 0 - Real.pi / 2 / 4 + Real.pi / 8 = 0 := by ring
  rw [hzero] at hc
  apply hc.congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
  have hl : Real.log (t / (2 * Real.exp 1)) = Real.log (t / 2) - 1 := by
    rw [← div_div, Real.log_div (by positivity) (Real.exp_pos _).ne', Real.log_exp]
  dsimp [E]
  rw [hl]
  ring

private theorem bound_by_derivative {F : ℝ → ℝ} {c : ℝ}
    (hlim : Tendsto F atTop (𝓝 0))
    (hd : ∀ t : ℝ, 14 ≤ t → ∃ d : ℝ, HasDerivAt F d t ∧ |d| ≤ c / t ^ 2)
    {T : ℝ} (hT : 14 ≤ T) : |F T| ≤ c / T := by
  have hrecip : Tendsto (fun t : ℝ => c / t) atTop (𝓝 0) := by
    simpa only [div_eq_mul_inv, mul_zero] using
      (tendsto_const_nhds (x := c)).mul tendsto_inv_atTop_zero
  have upper (a : ℝ) (ha : |a| ≤ 1) : a * F T ≤ c / T := by
    let g (t : ℝ) := a * F t - c / t
    have hg : Tendsto g atTop (𝓝 0) := by simpa [g] using (hlim.const_mul a).sub hrecip
    have hdg (t : ℝ) (ht : 14 ≤ t) :
        ∃ d ≥ 0, HasDerivAt g d t := by
      obtain ⟨d, hderiv, hdabs⟩ := hd t ht
      have ht0 : 0 < t := by linarith
      have hinv : HasDerivAt (fun t : ℝ => c / t) (- (c / t ^ 2)) t := by
        convert (hasDerivAt_inv ht0.ne').const_mul c using 1 <;> simp [div_eq_mul_inv]
      have h' : |a * d| ≤ c / t ^ 2 := by
        rw [abs_mul]
        exact (mul_le_mul_of_nonneg_right ha (abs_nonneg _)).trans (by simpa using hdabs)
      exact ⟨a * d - -(c / t ^ 2), by linarith [(abs_le.mp h').1], (hderiv.const_mul a).sub hinv⟩
    have hmono : MonotoneOn g (Set.Ici 14) := by
      apply monotoneOn_of_deriv_nonneg (convex_Ici 14)
      · intro t ht
        obtain ⟨d, _, h⟩ := hdg t ht
        exact h.continuousAt.continuousWithinAt
      · intro t ht
        rw [interior_Ici] at ht
        obtain ⟨d, _, h⟩ := hdg t (le_of_lt ht)
        exact h.differentiableAt.differentiableWithinAt
      · intro t ht
        rw [interior_Ici] at ht
        obtain ⟨d, hd0, h⟩ := hdg t (le_of_lt ht)
        simpa [h.deriv] using hd0
    have hbound : g T ≤ 0 := by
      refine ge_of_tendsto hg ?_
      filter_upwards [eventually_ge_atTop T] with t ht
      exact hmono hT (hT.trans ht) ht
    exact sub_nonpos.mp hbound
  rw [abs_le]
  constructor
  · linarith [upper (-1) (by norm_num)]
  · simpa using upper 1 (by norm_num)


/-- The continuous Gamma phase has error at most 1 over 10T after its leading
Stirling terms. This is the weaker error needed in Helfgott Part I page 73. -/
theorem gamma_phase_error {T : ℝ} (hT : 14 ≤ T) :
    |(∫ t in (0 : ℝ)..T, (logDeriv Complex.Gamma (1 / 4 + (t / 2 : ℝ) * I)).re / 2) -
      (T / 2 * Real.log (T / 2) - T / 2 - Real.pi / 8)| ≤ 1 / (10 * T) := by
  let G (t : ℝ) := Real.pi / 2 * gammaPhase370 0 t
  let M (t : ℝ) := t / 2 * Real.log (t / 2) - t / 2 - Real.pi / 8
  have hp : Real.pi ≠ 0 := Real.pi_ne_zero
  have happrox (t : ℝ) (ht : 1 ≤ t) :
      |G t - t / 2 * Real.log (t / (2 * Real.exp 1)) -
        (t / 4 * Real.log (1 + 1 / (4 * t ^ 2)) - Real.arctan (2 * t) / 4)| ≤ 1 / (3 * t) := by
    have ht0 : 0 < t := by linarith
    have h := gamma_stirling_remainder370 (a := 0) (Or.inl rfl) ht
    have he : G t - t / 2 * Real.log (t / (2 * Real.exp 1)) -
        (t / 4 * Real.log (1 + 1 / (4 * t ^ 2)) - Real.arctan (2 * t) / 4) =
        Real.pi / 2 * (gammaPhase370 0 t - t / Real.pi * Real.log (t / (2 * Real.exp 1)) -
          2 / Real.pi * gammaCorrection370 0 t) := by
      norm_num [G, gammaCorrection370]
      field_simp
      ring
    rw [he, abs_mul, abs_of_nonneg (by positivity : 0 ≤ Real.pi / 2)]
    calc
      _ ≤ Real.pi / 2 * (2 / (3 * Real.pi * t)) := by gcongr
      _ = _ := by field_simp
  have hD (t : ℝ) (ht : 14 ≤ t) :
      ∃ d : ℝ, HasDerivAt (fun t => G t - M t) d t ∧ |d| ≤ (1 / 10) / t ^ 2 := by
    have hs : 7 ≤ t / 2 := by linarith
    have ht0 : 0 < t := by linarith
    have hDig := digamma_log_bound hs (SPLIT_S1_digamma_stirling6.digamma_stirling6_of hs)
    have hG : HasDerivAt G ((logDeriv Complex.Gamma
        (1 / 4 + ((t / 2 : ℝ) : ℂ) * I)).re / 2) t := by
      convert (gamma_phase_deriv370 (a := 0) le_rfl t).const_mul (Real.pi / 2) using 1
      simp only [zero_div, add_zero]
      rw [Complex.digamma_def]
      push_cast
      field_simp
    have hhalf : HasDerivAt (fun t : ℝ => t / 2) (1 / 2) t := (hasDerivAt_id t).div_const 2
    have hM : HasDerivAt M (Real.log (t / 2) / 2) t := by
      convert ((hhalf.mul (hhalf.log (by positivity))).sub hhalf).sub_const (Real.pi / 8) using 1
      field_simp
      ring
    refine ⟨_, hG.sub hM, ?_⟩
    rw [← sub_div, abs_div, abs_two]
    calc
      _ ≤ (1 / (20 * (t / 2) ^ 2)) / 2 := by gcongr
      _ = _ := by ring
  have hbound := bound_by_derivative (gamma_error_limit happrox) hD hT
  have hG :
      (∫ t in (0 : ℝ)..T, (logDeriv Complex.Gamma (1 / 4 + (t / 2 : ℝ) * I)).re / 2) = G T := by
    let f (t : ℝ) := (logDeriv Complex.Gamma (1 / 4 + (t : ℂ) * I)).re
    change (∫ t in (0 : ℝ)..T, f (t / 2) / 2) = _
    rw [intervalIntegral.integral_div, intervalIntegral.integral_comp_div f (by norm_num : (2 : ℝ) ≠ 0)]
    have hphase : gammaPhase370 0 T = 2 / Real.pi * ∫ t in (0 : ℝ)..T / 2, f t := by
      unfold gammaPhase370
      congr 1
      apply intervalIntegral.integral_congr
      intro t _
      dsimp only [f]
      rw [Complex.digamma_def]
      norm_num
    dsimp only [G]
    rw [zero_div, smul_eq_mul, hphase]
    field_simp
  rw [hG, ← div_div]
  exact hbound

end LeanLab.HelfgottMajor.BookGamma756
