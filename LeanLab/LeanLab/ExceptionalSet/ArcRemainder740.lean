import LeanLab.ExceptionalSet.PintzAlthofer2026Beta

/-!
Pintz and Althöfer page 8, the exterior beta integrals in display 4.16.
AI wrote the Lean code. Goldbach is open.
-/
namespace LeanLab.ExceptionalSet.BG2026
open Real Set MeasureTheory Filter
open LeanLab.ExceptionalSet.PintzAlthofer2026Beta

/-- Each exterior half line of the quadratic arc profile gains the reciprocal
of the frequency times the inverse square of the cut width. -/
theorem oscillatory_ray_bound {X B n s : ℝ} (hX : 0 < X) (hB : 0 < B) (hn : n ≠ 0)
    (hs : s = 1 ∨ s = -1) :
    ‖∫ t in Ioi B, mInt X n (s*t)‖ ≤ (2+4*π)/(2*π*|n| *B^2) := by
  let d : ℂ := -((2*π*s : ℝ) : ℂ)*Complex.I
  let w : ℂ := (n:ℂ)*d
  let z (t : ℝ) : ℂ := ((1/X:ℝ):ℂ) + d*(t:ℂ)
  let f (t : ℝ) := (z t ^ 2)⁻¹
  let v (t : ℝ) := Complex.exp (w * (t:ℂ))
  let g (t : ℝ) := -(2*d) / z t ^ 3
  have hs1 : |s| = 1 := by rcases hs with rfl|rfl <;> norm_num
  have hzre (t : ℝ) : (z t).re = 1/X := by simp [z, d, Complex.mul_re, Complex.mul_im]
  have hzim (t : ℝ) : (z t).im = -(2*π*s*t) := by simp [z, d, Complex.mul_re, Complex.mul_im]
  have hz (t : ℝ) : z t ≠ 0 := by
    intro h
    have he := hzre t
    rw [h, Complex.zero_re] at he
    linarith [one_div_pos.mpr hX]
  have hd : ‖d‖ = 2*π := by simp [d, abs_mul, hs1, abs_of_pos pi_pos]
  have hw : ‖w‖ = 2*π*|n| := by simp [w, hd, mul_comm]
  have hvn (t : ℝ) : ‖v t‖ = 1 := by
    dsimp only [v]
    rw [Complex.norm_exp]
    simp [w, d, Complex.mul_re, Complex.mul_im]
  have hz' (t : ℝ) : HasDerivAt z d t := by
    simpa [z] using (Complex.ofRealCLM.hasDerivAt (x := t)).const_mul d |>.const_add ((1/X:ℝ):ℂ)
  have hf' (t : ℝ) : HasDerivAt f (g t) t := by
    convert ((hz' t).pow 2).inv (pow_ne_zero 2 (hz t)) using 1
    dsimp [g]
    field_simp
  have hv' (t : ℝ) : HasDerivAt v (w * v t) t := by
    convert ((Complex.ofRealCLM.hasDerivAt (x := t)).const_mul w).cexp using 1 <;> simp [v, mul_comm]
  have hzc : Continuous z := continuous_iff_continuousAt.mpr fun t => (hz' t).continuousAt
  have hgc : Continuous g := continuous_const.div (hzc.pow 3) (fun t => pow_ne_zero 3 (hz t))
  have hvc : Continuous v := continuous_iff_continuousAt.mpr fun t => (hv' t).continuousAt
  have hzp (t : ℝ) (ht : B ≤ t) : t ≤ ‖z t‖ := by
    have h := Complex.abs_im_le_norm (z t)
    rw [hzim, abs_neg, abs_mul, abs_mul, abs_mul, hs1, abs_of_pos (hB.trans_le ht),
      abs_of_pos pi_pos, abs_of_pos (by norm_num : (0:ℝ)<2), mul_one] at h
    nlinarith [mul_le_mul_of_nonneg_right (show 1 ≤ 2*π by linarith [pi_gt_three]) (hB.trans_le ht).le]
  have hbd (t : ℝ) (ht : B ≤ t) : ‖f t * v t‖ ≤ 1/B^2 := by
    simp only [norm_mul, hvn, mul_one, f, norm_inv, norm_pow]
    rw [← one_div]
    exact one_div_le_one_div_of_le (sq_pos_of_pos hB) (pow_le_pow_left₀ hB.le (ht.trans (hzp t ht)) 2)
  have hgn (t : ℝ) (ht : B ≤ t) : ‖g t * v t‖ ≤ 4*π/B * t^(-(2:ℝ)) := by
    have ht0 := hB.trans_le ht
    rw [norm_mul, hvn, mul_one]
    dsimp only [g]
    rw [norm_div, norm_neg, norm_mul, hd, Complex.norm_two, norm_pow,
      Real.rpow_neg ht0.le, Real.rpow_two, ← div_eq_mul_inv, div_div,
      div_le_div_iff₀ (pow_pos (ht0.trans_le (hzp t ht)) 3) (by positivity)]
    have hh := mul_le_mul (ht.trans (hzp t ht)) (pow_le_pow_left₀ ht0.le (hzp t ht) 2)
      (sq_nonneg t) (norm_nonneg (z t))
    nlinarith only [mul_le_mul_of_nonneg_left hh (show 0 ≤ 4*π by positivity)]
  have hid (t : ℝ) : mInt X n (s*t) = v t * f t := by
    dsimp [mInt, v, f, z, w, d]
    push_cast
    congr 2 <;> ring
  have hin : IntegrableOn (fun t => mInt X n (s*t)) (Ioi B) := by
    rcases hs with rfl|rfl
    · simpa using (integrable_mInt hX n).integrableOn (s := Ioi B)
    · simpa using (integrable_mInt hX n).comp_neg.integrableOn (s := Ioi B)
  have hlim := (intervalIntegral_tendsto_integral_Ioi B hin tendsto_id).norm
  apply le_of_tendsto hlim
  filter_upwards [eventually_ge_atTop B] with L hL
  have hgint : ‖∫ t in B..L, g t * v t‖ ≤ 4*π/B^2 := by
    refine (intervalIntegral.norm_integral_le_integral_norm hL).trans ?_
    have hpow : IntegrableOn (fun t : ℝ => (4*π/B)*t^(-(2:ℝ))) (Ioi B) := (integrableOn_Ioi_rpow_of_lt (by norm_num : -(2:ℝ)< -1) hB).const_mul (4*π/B)
    rw [intervalIntegral.integral_of_le hL]
    calc _ ≤ ∫ t in Ioc B L, (4*π/B)*t^(-(2:ℝ)) := by
              apply setIntegral_mono_on ((hgc.mul hvc).norm.integrableOn_Icc.mono_set Ioc_subset_Icc_self)
                (hpow.mono_set Ioc_subset_Ioi_self) measurableSet_Ioc
              intro t ht
              exact hgn t ht.1.le
      _ ≤ ∫ t in Ioi B, (4*π/B)*t^(-(2:ℝ)) :=
            setIntegral_mono_set hpow ((ae_restrict_mem measurableSet_Ioi).mono fun t ht => mul_nonneg (by positivity) (Real.rpow_nonneg (hB.trans ht).le _))
              (Filter.Eventually.of_forall fun t ht => ht.1)
      _ = _ := by
            rw [integral_const_mul, integral_Ioi_rpow_of_lt (by norm_num) hB]
            norm_num [Real.rpow_neg_one]
            ring
  have hparts := intervalIntegral.integral_mul_deriv_eq_deriv_mul (a := B) (b := L)
    (fun t _ => hf' t) (fun t _ => hv' t) (hgc.intervalIntegrable _ _) ((continuous_const.mul hvc).intervalIntegrable _ _)
  have halg : w * (∫ t in B..L, mInt X n (s*t)) =
      f L * v L - f B * v B - ∫ t in B..L, g t * v t := by
    rw [← hparts, ← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro t ht
    change w*mInt X n (s*t) = f t*(w*v t)
    rw [hid]
    ring
  have hm := congrArg norm halg
  rw [norm_mul, hw] at hm
  have hh := (norm_sub_le _ _).trans ((add_le_add ((norm_sub_le _ _).trans
    (add_le_add (hbd L hL) (hbd B le_rfl))) hgint))
  rw [← hm] at hh
  have hn0 := abs_pos.mpr hn
  change ‖∫ t in B..L, mInt X n (s*t)‖ ≤ _
  rw [le_div_iff₀ (by positivity)]
  have hh' := mul_le_mul_of_nonneg_right hh (sq_nonneg B)
  field_simp at hh'
  nlinarith only [hh']

end LeanLab.ExceptionalSet.BG2026
