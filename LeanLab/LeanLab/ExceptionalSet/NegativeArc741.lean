/-
Pintz and Althöfer page 8, display 4.14. The omitted tails at negative frequency.
AI wrote this Lean code. Binary Goldbach is open.
-/
import LeanLab.ExceptionalSet.PintzAlthofer2026Beta

namespace LeanLab.ExceptionalSet.NegativeArc741

open Real MeasureTheory Set Filter PintzAlthofer2026Beta
open scoped Topology

/-- The negative coefficient of the central arc is bounded by the smaller of the absolute tail
bound and the integration by parts bound. Both estimates are uniform in X. -/
theorem negative_arc_decay {X B n : ℝ} (hX : 0 < X) (hB : 0 < B) (hn : n < 0) :
    ‖∫ t in Ioc (-B) B, mInt X n t‖ ≤
      min (1 / (2 * π ^ 2 * B)) (2 * (2 + 4 * π) / (|n| * B ^ 2)) := by
  have hzfull : (∫ t, mInt X n t) = 0 := beta_integral_nonpos hX hn.le
  have hfull := integrable_mInt hX n
  have hside (σ : ℝ) (hs : σ = 1 ∨ σ = -1) :
      ‖∫ t in Ioi B, mInt X n (σ * t)‖ ≤ (2 + 4 * π) / (|n| * B ^ 2) := by
    let c : ℂ := ((2 * π * σ : ℝ) : ℂ) * Complex.I
    let z (t : ℝ) : ℂ := ((1 / X : ℝ) : ℂ) - c * t
    let a := -(n : ℂ) * c
    let e (t : ℝ) := Complex.exp (a * t)
    let f (t : ℝ) := 1 / z t ^ 2
    let df (t : ℝ) := 2 * c / z t ^ 3
    have hc : ‖c‖ = 2 * π := by rcases hs with rfl | rfl <;> simp [c, norm_mul, abs_of_pos pi_pos]
    have ha : ‖a‖ = |n| * (2 * π) := by simp [a, norm_mul, hc]
    have he (t : ℝ) : ‖e t‖ = 1 := by simp [e, Complex.norm_exp, a, c, Complex.mul_re, Complex.mul_im]
    have hzn (t : ℝ) : z t ≠ 0 := by
      intro hz
      have h := congrArg Complex.re hz
      simp [z, c, Complex.mul_re, Complex.mul_im, hX.ne'] at h
    have hz (t : ℝ) (ht : B ≤ t) : B ≤ ‖z t‖ := by
      apply le_trans _ (Complex.abs_im_le_norm (z t))
      have ht0 : 0 ≤ t := hB.le.trans ht
      rcases hs with rfl | rfl <;>
        simp [z, c, Complex.mul_im, Complex.mul_re, abs_mul, abs_of_nonneg ht0, abs_of_pos pi_pos] <;>
        nlinarith [mul_nonneg (show 0 ≤ 2 * π - 1 by linarith [pi_gt_three]) ht0]
    have hinv (t : ℝ) (ht : B ≤ t) : 1 / ‖z t‖ ≤ 1 / B := one_div_le_one_div_of_le hB (hz t ht)
    have hf (t : ℝ) : mInt X n (σ * t) = e t * f t := by
      unfold mInt e a f z c
      congr 2 <;> push_cast <;> ring
    have hnorm (t : ℝ) : ‖f t‖ = ‖mInt X n (σ * t)‖ := by rw [hf, norm_mul, he, one_mul]
    have hb (t : ℝ) (ht : B ≤ t) : ‖f t * e t‖ ≤ 1 / B ^ 2 := by
      simpa [f, norm_mul, he, norm_div, norm_pow, div_pow] using
        pow_le_pow_left₀ (by positivity) (hinv t ht) 2
    have hdf (t : ℝ) (ht : B ≤ t) : ‖df t * e t‖ ≤ (4 * π / B) * ‖mInt X n (σ * t)‖ := by
      rw [norm_mul, he, mul_one, ← hnorm]
      calc ‖df t‖ = 4 * π * (1 / ‖z t‖) * ‖f t‖ := by
              simp [df, f, norm_div, norm_mul, norm_pow, hc]; ring
        _ ≤ 4 * π * (1 / B) * ‖f t‖ := by gcongr; exact hz t ht
        _ = _ := by ring
    have hid (t : ℝ) : HasDerivAt (fun u : ℝ => (u : ℂ)) 1 t := Complex.ofRealCLM.hasDerivAt
    have hdz (t : ℝ) : HasDerivAt z (-c) t := by
      simpa [z] using ((hid t).const_mul c).const_sub ((1 / X : ℝ) : ℂ)
    have hde (t : ℝ) : HasDerivAt e (a * e t) t := by simpa [e, mul_comm] using ((hid t).const_mul a).cexp
    have hdu (t : ℝ) : HasDerivAt f (df t) t := by
      have hh := ((hdz t).pow 2).inv (pow_ne_zero 2 (hzn t))
      convert hh using 1
      · funext u; simp [f, one_div]
      · dsimp [df]; field_simp <;> ring
    have hcf := continuous_iff_continuousAt.mpr (fun t => (hdu t).continuousAt)
    have hce := continuous_iff_continuousAt.mpr (fun t => (hde t).continuousAt)
    have hcz := continuous_iff_continuousAt.mpr (fun t => (hdz t).continuousAt)
    have hcd : Continuous df := continuous_const.div (hcz.pow 3) (fun t => pow_ne_zero 3 (hzn t))
    have hint : Integrable (fun t => mInt X n (σ * t)) := by
      rcases hs with rfl | rfl
      · simpa using hfull
      · simpa using hfull.comp_neg
    have htail : (∫ t in Ioi B, ‖mInt X n (σ * t)‖) ≤ 1 / B := by
      refine (tail_Ioi hX hB n σ hs).trans ?_
      have hπ : 1 ≤ 4 * π ^ 2 := by nlinarith [pi_gt_three]
      simpa [one_div] using mul_le_mul_of_nonneg_right (inv_le_one_of_one_le₀ hπ) (inv_nonneg.mpr hB.le)
    have hseg (R : ℝ) (hR : B ≤ R) :
        ‖∫ t in B..R, mInt X n (σ * t)‖ ≤ (2 + 4 * π) / (|n| * B ^ 2) := by
      have hi := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
        (a := B) (b := R) hcf.continuousOn hce.continuousOn (fun t _ => hdu t) (fun t _ => hde t)
        (hcd.intervalIntegrable _ _) ((continuous_const.mul hce).intervalIntegrable _ _)
      have hdI : ‖∫ t in B..R, df t * e t‖ ≤ (4 * π / B) * (1 / B) := by
        apply (intervalIntegral.norm_integral_le_integral_norm hR).trans
        calc _ ≤ ∫ t in B..R, (4 * π / B) * ‖mInt X n (σ * t)‖ :=
                intervalIntegral.integral_mono_on hR ((hcd.mul hce).norm.intervalIntegrable _ _)
                  ((hint.norm.const_mul _).intervalIntegrable) (fun t ht => hdf t ht.1)
          _ ≤ _ := by
            rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_of_le hR]
            apply mul_le_mul_of_nonneg_left _ (by positivity)
            exact (setIntegral_mono_set hint.norm.integrableOn (Eventually.of_forall fun _ => norm_nonneg _)
              (Filter.Eventually.of_forall fun t ht => ht.1)).trans htail
      rw [show (fun t => f t * (a * e t)) = (fun t => a * (e t * f t)) by funext t; ring,
        intervalIntegral.integral_const_mul] at hi
      have hm := norm_sub_le (f R * e R - f B * e B) (∫ t in B..R, df t * e t)
      rw [← hi, norm_mul, ha] at hm
      simp_rw [hf]
      have hpi : 1 ≤ 2 * π := by linarith [pi_gt_three]
      let L := ‖∫ t in B..R, e t * f t‖
      have hL : 0 ≤ L := norm_nonneg _
      have h' : L * |n| ≤ 1 / B ^ 2 + 1 / B ^ 2 + (4 * π / B) * (1 / B) := by
        calc _ ≤ (|n| * (2 * π)) * L := by nlinarith [mul_nonneg (mul_nonneg (abs_nonneg n) hL) (sub_nonneg.mpr hpi)]
          _ ≤ _ := hm.trans (add_le_add ((norm_sub_le _ _).trans (add_le_add (hb R hR) (hb B le_rfl))) hdI)
      rw [le_div_iff₀ (mul_pos (abs_pos.mpr hn.ne) (sq_pos_of_pos hB))]
      have h'' := mul_le_mul_of_nonneg_right h' (sq_nonneg B)
      dsimp [L] at h''
      field_simp [hB.ne'] at h'' ⊢
      nlinarith only [h'']
    exact le_of_tendsto (intervalIntegral_tendsto_integral_Ioi B hint.integrableOn tendsto_id).norm
      (eventually_atTop.mpr ⟨B, hseg⟩)
  apply le_min
  · simpa only [hzfull, zero_sub, norm_neg] using tail_bound hX hB n
  · have hdis : Disjoint (Iic (-B)) (Ioi B) := Set.disjoint_left.mpr (fun x hx hy => by
      have := mem_Iic.mp hx; have := mem_Ioi.mp hy; linarith)
    have hc := integral_add_compl (μ := volume) (s := Ioc (-B) B) measurableSet_Ioc hfull
    rw [compl_Ioc, setIntegral_union hdis measurableSet_Ioi hfull.integrableOn hfull.integrableOn, hzfull] at hc
    have hneg := hside (-1) (Or.inr rfl)
    simp only [neg_one_mul] at hneg
    rw [integral_comp_neg_Ioi] at hneg
    have hpos := hside 1 (Or.inl rfl)
    simp only [one_mul] at hpos
    have he : (∫ t in Ioc (-B) B, mInt X n t) = -((∫ t in Iic (-B), mInt X n t) + ∫ t in Ioi B, mInt X n t) :=
      eq_neg_of_add_eq_zero_left hc
    rw [he, norm_neg]
    exact (norm_add_le _ _).trans ((add_le_add hneg hpos).trans_eq (by ring))

#print axioms negative_arc_decay

end LeanLab.ExceptionalSet.NegativeArc741
