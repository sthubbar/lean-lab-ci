/-
Pintz and Althöfer, page 8, display 4.14. Decay of a truncated model integral.
AI wrote this Lean code. Binary Goldbach is open.
-/
import LeanLab.ExceptionalSet.PintzAlthofer2026Sup

namespace LeanLab.ExceptionalSet.ArcDecay741

open Real MeasureTheory Set PintzAlthofer2026Beta PintzAlthofer2026Model PintzAlthofer2026Sup

/-- A single integration by parts bounds the cut arc integral uniformly in its width. -/
theorem arc_integral_decay {X n δ : ℝ} (hX : 0 < X) (hn : 0 < n) (hδ : 0 ≤ δ) :
    ‖∫ t in Ioc (-δ) δ, mInt X n t‖ ≤ (2 + 4 * π ^ 2) * X ^ 2 / n := by
  let c : ℂ := ((2 * π : ℝ) : ℂ) * Complex.I
  let z (t : ℝ) : ℂ := ((1 / X : ℝ) : ℂ) - c * t
  let a : ℂ := -(n : ℂ) * c
  let e (t : ℝ) := Complex.exp (a * t)
  let f (t : ℝ) := 1 / z t ^ 2
  let df (t : ℝ) := 2 * c / z t ^ 3
  have hc : ‖c‖ = 2 * π := by simp [c, norm_mul, abs_of_pos Real.pi_pos]
  have ha : ‖a‖ = n * (2 * π) := by simp [a, norm_mul, hc, abs_of_pos hn]
  have he (t : ℝ) : ‖e t‖ = 1 := by
    simp [e, Complex.norm_exp, a, c, Complex.mul_re, Complex.mul_im]
  have hz (t : ℝ) : 1 / X ≤ ‖z t‖ := by
    simpa [z, c, Complex.mul_re, Complex.mul_im, abs_of_pos hX]
      using (Complex.abs_re_le_norm (z t))
  have hzn (t : ℝ) : z t ≠ 0 := norm_ne_zero_iff.mp (lt_of_lt_of_le (by positivity) (hz t)).ne'
  have hinv (t : ℝ) : 1 / ‖z t‖ ≤ X := (div_le_iff₀ (norm_pos_iff.mpr (hzn t))).mpr
    (by simpa [hX.ne'] using mul_le_mul_of_nonneg_left (hz t) hX.le)
  have hf (t : ℝ) : f t = prof X t := by simp [f, z, c, prof]; ring_nf
  have hb (t : ℝ) : ‖f t‖ ≤ X ^ 2 := by
    simpa [f, norm_div, norm_pow, div_pow] using pow_le_pow_left₀ (by positivity) (hinv t) 2
  have hdf (t : ℝ) : ‖df t‖ ≤ (4 * π * X) * ‖f t‖ := by
    calc ‖df t‖ = (4 * π) * (1 / ‖z t‖) * ‖f t‖ := by
            simp [df, f, norm_div, norm_mul, norm_pow, hc]; ring
      _ ≤ _ := by gcongr; exact hinv t
  have hid (t : ℝ) : HasDerivAt (fun u : ℝ => (u : ℂ)) 1 t := Complex.ofRealCLM.hasDerivAt
  have hdz (t : ℝ) : HasDerivAt z (-c) t := by
    simpa [z] using ((hid t).const_mul c).const_sub ((1 / X : ℝ) : ℂ)
  have hde (t : ℝ) : HasDerivAt e (a * e t) t := by
    simpa [e, mul_comm] using ((hid t).const_mul a).cexp
  have hdu (t : ℝ) : HasDerivAt f (df t) t := by
    have hh := ((hdz t).pow 2).inv (pow_ne_zero 2 (hzn t))
    convert hh using 1
    · funext u; simp [f, one_div]
    · dsimp [df]; field_simp <;> ring
  have hcf := continuous_iff_continuousAt.mpr (fun t => (hdu t).continuousAt)
  have hce := continuous_iff_continuousAt.mpr (fun t => (hde t).continuousAt)
  have hcz := continuous_iff_continuousAt.mpr (fun t => (hdz t).continuousAt)
  have hcd : Continuous df := continuous_const.div (hcz.pow 3) (fun t => pow_ne_zero 3 (hzn t))
  have hi := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
    (a := -δ) (b := δ) hcf.continuousOn hce.continuousOn (fun t _ => hdu t) (fun t _ => hde t)
    (hcd.intervalIntegrable _ _) ((continuous_const.mul hce).intervalIntegrable _ _)
  have hδ' : -δ ≤ δ := by linarith
  have hdI : ‖∫ t in (-δ)..δ, df t * e t‖ ≤ (4 * π * X) * (π * X) := by
    apply (intervalIntegral.norm_integral_le_integral_norm hδ').trans
    calc _ ≤ ∫ t in (-δ)..δ, (4 * π * X) * ‖f t‖ :=
            intervalIntegral.integral_mono_on hδ' ((hcd.mul hce).norm.intervalIntegrable _ _)
              ((continuous_const.mul hcf.norm).intervalIntegrable _ _) (fun t _ => by
                change ‖df t * e t‖ ≤ _
                rw [norm_mul, he, mul_one]; exact hdf t)
      _ ≤ _ := by
        rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_of_le hδ']
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        simpa only [hf] using int_norm_prof_le hX hδ
  have hidentity (t : ℝ) : mInt X n t = e t * f t := by
    rw [hf]; unfold mInt e a c prof
    congr 2 <;> push_cast <;> ring
  rw [show (fun t => f t * (a * e t)) = (fun t => a * (e t * f t)) by funext t; ring,
    intervalIntegral.integral_const_mul] at hi
  have hbdy (t : ℝ) : ‖f t * e t‖ ≤ X ^ 2 := by simpa [norm_mul, he] using hb t
  have hm := norm_sub_le (f δ * e δ - f (-δ) * e (-δ)) (∫ t in (-δ)..δ, df t * e t)
  rw [← hi, norm_mul, ha] at hm
  rw [← intervalIntegral.integral_of_le hδ', le_div_iff₀ hn]
  simp_rw [hidentity]
  have hnon := norm_nonneg (∫ t in (-δ)..δ, e t * f t)
  nlinarith [norm_sub_le (f δ * e δ) (f (-δ) * e (-δ)), hbdy δ, hbdy (-δ),
    mul_nonneg (mul_nonneg hn.le (by linarith [Real.pi_gt_three] : 0 ≤ 2 * π - 1)) hnon]

#print axioms arc_integral_decay

end LeanLab.ExceptionalSet.ArcDecay741
