/- P0069 pages 22 and 43 to 49. Lemma 30 estimates used in Lemma 34.
AI wrote the Lean code. Goldbach is open. -/
import LeanLab.BHP1997.Lemma30Height988
import LeanLab.Linnik.U1394Fejer

namespace LeanLab.BHP1997.Lemma30

open Complex FourierTransform MeasureTheory Set
open LeanLab.Linnik.U1394Fejer

/-- The logarithmic frequency multiplier translates the height of a
Dirichlet polynomial. This separates the interval cut in the page 45
product estimate once it is represented as a frequency average. -/
theorem dirichlet_polynomial_frequency_average
    (S : Finset ℕ) (hS : ∀ n ∈ S, n ≠ 0) (c : ℕ → ℂ)
    {w : ℝ → ℂ} (hw : Continuous w) (a b t rate : ℝ) :
    (∑ n ∈ S, (c n / (n : ℂ) ^ Thm4.half t) *
      ∫ v in a..b, w v * Complex.exp (((Real.log n * (rate * v) : ℝ) : ℂ) * I)) =
    ∫ v in a..b, w v * ∑ n ∈ S, c n / (n : ℂ) ^ Thm4.half (t - rate * v) := by
  have hphase (n : ℕ) (hn : n ≠ 0) (v : ℝ) :
      c n / (n : ℂ) ^ Thm4.half t * Complex.exp (((Real.log n * (rate * v) : ℝ) : ℂ) * I) =
        c n / (n : ℂ) ^ Thm4.half (t - rate * v) := by
    have hnC : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn
    have hlog : Complex.log (n : ℂ) = (Real.log n : ℂ) := by
      rw [← Complex.ofReal_natCast, Complex.ofReal_log (Nat.cast_nonneg n)]
    rw [Complex.cpow_def_of_ne_zero hnC, Complex.cpow_def_of_ne_zero hnC, hlog]
    rw [div_eq_mul_inv, ← Complex.exp_neg, mul_assoc, ← Complex.exp_add,
      div_eq_mul_inv, ← Complex.exp_neg]
    congr 2
    unfold Thm4.half
    push_cast
    ring
  have hcont (n : ℕ) :
      Continuous (fun v : ℝ => (c n / (n : ℂ) ^ Thm4.half t) *
        (w v * Complex.exp (((Real.log n * (rate * v) : ℝ) : ℂ) * I))) := by
    apply continuous_const.mul (hw.mul ?_)
    fun_prop
  calc (∑ n ∈ S, (c n / (n : ℂ) ^ Thm4.half t) *
      ∫ v in a..b, w v * Complex.exp (((Real.log n * (rate * v) : ℝ) : ℂ) * I)) =
      ∑ n ∈ S, ∫ v in a..b, (c n / (n : ℂ) ^ Thm4.half t) *
        (w v * Complex.exp (((Real.log n * (rate * v) : ℝ) : ℂ) * I)) := by
          simp_rw [intervalIntegral.integral_const_mul]
    _ = ∫ v in a..b, ∑ n ∈ S, (c n / (n : ℂ) ^ Thm4.half t) *
        (w v * Complex.exp (((Real.log n * (rate * v) : ℝ) : ℂ) * I)) :=
          (intervalIntegral.integral_finsetSum fun n _ => (hcont n).intervalIntegrable _ _).symm
    _ = _ := by
      apply intervalIntegral.integral_congr
      intro v hv
      dsimp only
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro n hn
      rw [show (c n / (n : ℂ) ^ Thm4.half t) *
        (w v * Complex.exp (((Real.log n * (rate * v) : ℝ) : ℂ) * I)) =
        w v * ((c n / (n : ℂ) ^ Thm4.half t) *
          Complex.exp (((Real.log n * (rate * v) : ℝ) : ℂ) * I)) by ring,
        hphase n (hS n hn)]

/-- Weighted Cauchy-Schwarz for averaging height translations in the
nonprincipal block from page 45, display 5.6. -/
theorem weighted_integral_square_le {a b : ℝ} (hab : a ≤ b) {w f : ℝ → ℂ}
    (hw : Continuous w) (hf : Continuous f) :
    ‖∫ v in a..b, w v * f v‖ ^ 2 ≤
      (∫ v in a..b, ‖w v‖) * (∫ v in a..b, ‖w v‖ * ‖f v‖ ^ 2) := by
  let μ : Measure ℝ := volume.restrict (Set.Ioc a b)
  let g (v : ℝ) := Real.sqrt ‖w v‖
  let h (v : ℝ) := g v * ‖f v‖
  have hg : Continuous g := Real.continuous_sqrt.comp hw.norm
  have hh : Continuous h := hg.mul hf.norm
  have hgs : ∀ v, g v ^ 2 = ‖w v‖ := fun v => Real.sq_sqrt (norm_nonneg (w v))
  have hhs : ∀ v, h v ^ 2 = ‖w v‖ * ‖f v‖ ^ 2 := fun v => by
    dsimp [h]
    rw [mul_pow, hgs]
  have hgh : ∀ v, g v * h v = ‖w v‖ * ‖f v‖ := fun v => by
    calc g v * h v = g v ^ 2 * ‖f v‖ := by dsimp [h]; ring
      _ = _ := by rw [hgs]
  have hgLp : MemLp g 2 μ := (memLp_two_iff_integrable_sq hg.aestronglyMeasurable).mpr
    ((hg.pow 2).intervalIntegrable a b).1
  have hhLp : MemLp h 2 μ := (memLp_two_iff_integrable_sq hh.aestronglyMeasurable).mpr
    ((hh.pow 2).intervalIntegrable a b).1
  have hholder := integral_mul_le_Lp_mul_Lq_of_nonneg Real.HolderConjugate.two_two (f := g) (g := h)
    (Filter.Eventually.of_forall (fun v => Real.sqrt_nonneg ‖w v‖))
    (Filter.Eventually.of_forall (fun v => mul_nonneg (Real.sqrt_nonneg ‖w v‖) (norm_nonneg (f v))))
    (by simpa using hgLp) (by simpa using hhLp)
  simp only [Real.rpow_two, ← Real.sqrt_eq_rpow, hgs, hhs, hgh] at hholder
  have hint : ‖∫ v in a..b, w v * f v‖ ≤
      Real.sqrt (∫ v in a..b, ‖w v‖) * Real.sqrt (∫ v in a..b, ‖w v‖ * ‖f v‖ ^ 2) := by
    apply (intervalIntegral.norm_integral_le_integral_norm hab).trans
    simp only [norm_mul, intervalIntegral.integral_of_le hab]
    exact hholder
  have h1 : 0 ≤ ∫ v in a..b, ‖w v‖ :=
    intervalIntegral.integral_nonneg hab (fun _ _ => norm_nonneg _)
  have h2 : 0 ≤ ∫ v in a..b, ‖w v‖ * ‖f v‖ ^ 2 :=
    intervalIntegral.integral_nonneg hab (fun _ _ => by positivity)
  calc ‖∫ v in a..b, w v * f v‖ ^ 2 ≤
        (Real.sqrt (∫ v in a..b, ‖w v‖) * Real.sqrt (∫ v in a..b, ‖w v‖ * ‖f v‖ ^ 2)) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hint 2
    _ = _ := by rw [mul_pow, Real.sq_sqrt h1, Real.sq_sqrt h2]

/-- The page 45 weighted mean-square bound passes to a frequency average
with the square of the integral of the absolute frequency weight. -/
theorem window_integral_frequency_average_le {ι : Type*} (S : Finset ι)
    {a b T U H : ℝ} (hab : a ≤ b) (hT : 0 ≤ T) (hU : 0 < U)
    {w : ℝ → ℂ} (hw : Continuous w) (F : ι → ℝ → ℝ → ℂ)
    (hF : ∀ i, Continuous (Function.uncurry (F i)))
    (hmean : ∀ v ∈ Set.Icc a b,
      (∑ i ∈ S, ∫ t in (-T)..T, ‖F i t v‖ ^ 2 / (U ^ 2 + t ^ 2)) ≤ H) :
    (∑ i ∈ S, ∫ t in (-T)..T, ‖∫ v in a..b, w v * F i t v‖ ^ 2 / (U ^ 2 + t ^ 2)) ≤
      (∫ v in a..b, ‖w v‖) ^ 2 * H := by
  let M := ∫ v in a..b, ‖w v‖
  let d (t : ℝ) := U ^ 2 + t ^ 2
  let G (i : ι) (t v : ℝ) := ‖w v‖ * (‖F i t v‖ ^ 2 / d t)
  have hd (t : ℝ) : 0 < d t := add_pos_of_pos_of_nonneg (pow_pos hU _) (sq_nonneg _)
  have hM : 0 ≤ M := intervalIntegral.integral_nonneg hab fun v _ => norm_nonneg (w v)
  have hdcont : Continuous d := by unfold d; fun_prop
  have hG (i : ι) : Continuous (Function.uncurry (G i)) := by
    exact (hw.norm.comp continuous_snd).mul
      (((hF i).norm.pow 2).div (hdcont.comp continuous_fst) (fun p => (hd p.1).ne'))
  have hcont1 (i : ι) : Continuous (fun t => ∫ v in a..b, w v * F i t v) := by
    apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (μ := volume)
    exact (hw.comp continuous_snd).mul (hF i)
  have hcont2 (i : ι) : Continuous (fun t => ∫ v in a..b, G i t v) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (hG i) a b
  have hcont3 (i : ι) : Continuous (fun v => ∫ t in (-T)..T, G i t v) := by
    apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (μ := volume)
    exact (hG i).comp (continuous_snd.prodMk continuous_fst)
  have hpoint (i : ι) (t : ℝ) :
      ‖∫ v in a..b, w v * F i t v‖ ^ 2 / d t ≤ M * ∫ v in a..b, G i t v := by
    have hc : Continuous (F i t) := (hF i).comp (continuous_const.prodMk continuous_id)
    have h := div_le_div_of_nonneg_right (weighted_integral_square_le hab hw hc) (hd t).le
    convert h using 1
    rw [mul_div_assoc, ← intervalIntegral.integral_div]
    congr 1
    apply intervalIntegral.integral_congr
    intro v hv
    dsimp [G]
    ring

  have hintegral (i : ι) :
      (∫ t in (-T)..T, ‖∫ v in a..b, w v * F i t v‖ ^ 2 / d t) ≤
        M * ∫ v in a..b, ∫ t in (-T)..T, G i t v := by
    calc _ ≤ ∫ t in (-T)..T, M * ∫ v in a..b, G i t v :=
          intervalIntegral.integral_mono_on (by linarith)
            ((((hcont1 i).norm.pow 2).div hdcont (fun t => (hd t).ne')).intervalIntegrable _ _)
            (((hcont2 i).const_mul M).intervalIntegrable _ _) (fun t _ => hpoint i t)
      _ = _ := by
        rw [intervalIntegral.integral_const_mul, intervalIntegral_intervalIntegral_swap]
        exact ((hG i).continuousOn.integrableOn_compact
          (isCompact_uIcc.prod isCompact_uIcc)).mono_set
          (Set.prod_mono Set.uIoc_subset_uIcc Set.uIoc_subset_uIcc)
  have hcoeff (v : ℝ) :
      (∑ i ∈ S, ∫ t in (-T)..T, G i t v) =
        ‖w v‖ * ∑ i ∈ S, ∫ t in (-T)..T, ‖F i t v‖ ^ 2 / d t := by
    simp only [G, intervalIntegral.integral_const_mul, Finset.mul_sum]
  calc _ ≤ ∑ i ∈ S, M * ∫ v in a..b, ∫ t in (-T)..T, G i t v :=
        Finset.sum_le_sum (fun i _ => hintegral i)
    _ = M * ∫ v in a..b, ∑ i ∈ S, ∫ t in (-T)..T, G i t v := by
        rw [intervalIntegral.integral_finsetSum, Finset.mul_sum]
        exact fun i _ => (hcont3 i).intervalIntegrable _ _
    _ ≤ M * ∫ v in a..b, ‖w v‖ * H := by
        apply mul_le_mul_of_nonneg_left _ hM
        refine intervalIntegral.integral_mono_on hab
          ((continuous_finsetSum _ fun i _ => hcont3 i).intervalIntegrable _ _)
          ((hw.norm.mul continuous_const).intervalIntegrable _ _) ?_
        intro v hv
        rw [hcoeff]
        exact mul_le_mul_of_nonneg_left (hmean v hv) (norm_nonneg (w v))
    _ = _ := by rw [intervalIntegral.integral_mul_const]; dsimp [M]; ring

/-- A Fejér-smoothed interval has a compact frequency representation.
This supplies the product-cut separation in the page 45 calculation for
display 5.6. -/
theorem fejer_interval_frequency_average (a b K x : ℝ) :
    (∫ y in a..b, ((K * fej (K * (x - y)) : ℝ) : ℂ)) =
      ∫ v in (-1 : ℝ)..1, (K : ℂ) * (tri v : ℂ) *
        (∫ y in a..b, exp (((-(2 * Real.pi * K) * v * y : ℝ) : ℂ) * I)) *
        exp ((((2 * Real.pi * K) * v * x : ℝ) : ℂ) * I) := by
  have hfej (z : ℝ) :
      (fej z : ℂ) = ∫ v in (-1 : ℝ)..1, exp (((2 * Real.pi * z * v : ℝ) : ℂ) * I) * (tri v : ℂ) := by
    have hfour := fourier_tri (-z)
    rw [← fej_eq_G, fej_neg, Real.fourier_real_eq_integral_exp_smul] at hfour
    simp only [smul_eq_mul] at hfour
    have he (v : ℝ) : -2 * Real.pi * v * -z = 2 * Real.pi * z * v := by ring
    simp_rw [he] at hfour
    rw [intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1), ← hfour]
    apply (setIntegral_eq_integral_of_forall_compl_eq_zero ?_).symm
    intro v hv
    rw [Set.mem_Ioc, not_and_or] at hv
    have hv' : 1 ≤ |v| := by
      rcases hv with hv | hv
      · exact (by linarith [le_of_not_gt hv] : 1 ≤ -v).trans (neg_le_abs v)
      · exact (le_of_not_ge hv).trans (le_abs_self v)
    simp [tri_eq_zero hv']
  let G (y v : ℝ) : ℂ :=
    (K : ℂ) * (tri v : ℂ) *
      exp (((2 * Real.pi * K * (x - y) * v : ℝ) : ℂ) * I)
  have hG : Continuous (Function.uncurry G) := by
    unfold G Function.uncurry
    exact (continuous_const.mul (Complex.continuous_ofReal.comp
      (continuous_tri.comp continuous_snd))).mul (by fun_prop)
  calc
    _ = ∫ y in a..b, ∫ v in (-1 : ℝ)..1, G y v := by
      apply intervalIntegral.integral_congr
      intro y hy
      dsimp only
      rw [Complex.ofReal_mul, hfej, ← intervalIntegral.integral_const_mul]
      apply intervalIntegral.integral_congr
      intro v hv
      dsimp only [G]
      rw [show 2 * Real.pi * (K * (x - y)) * v = 2 * Real.pi * K * (x - y) * v by ring]
      ring
    _ = ∫ v in (-1 : ℝ)..1, ∫ y in a..b, G y v := by
      apply intervalIntegral_intervalIntegral_swap
      exact (hG.continuousOn.integrableOn_compact (isCompact_uIcc.prod isCompact_uIcc)).mono_set
        (Set.prod_mono Set.uIoc_subset_uIcc Set.uIoc_subset_uIcc)
    _ = _ := by
      apply intervalIntegral.integral_congr
      intro v hv
      dsimp only
      rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_mul_const]
      apply intervalIntegral.integral_congr
      intro y hy
      dsimp only [G]
      rw [mul_assoc ((K : ℂ) * (tri v : ℂ)), ← exp_add]
      congr 2
      push_cast
      ring

/-- Auxiliary estimate for the sharp product cut in the page 45 calculation
of display 5.6. The Fourier coefficient of an interval is controlled by
its length and by the reciprocal of the frequency. -/
theorem interval_exponential_norm_bound {a b : ℝ} (hab : a ≤ b) (v : ℝ) :
    (1 + |v|) * ‖∫ u in a..b, exp (((v * u : ℝ) : ℂ) * I)‖ ≤ 2 * max (b - a) 2 := by
  let s : ℂ := (v : ℂ) * I
  let f (u : ℝ) := exp (s * (u : ℂ))
  have hphase (u : ℝ) : s * (u : ℂ) = ((v * u : ℝ) : ℂ) * I := by
    simp only [s, ofReal_mul]
    ring
  have hnorm (u : ℝ) : ‖f u‖ = 1 := by
    dsimp only [f]
    rw [hphase, Complex.norm_exp]
    simp
  have hlength : ‖∫ u in a..b, f u‖ ≤ b - a := by
    simpa [abs_of_nonneg (sub_nonneg.mpr hab)] using intervalIntegral.norm_integral_le_of_norm_le_const
      (a := a) (b := b) (C := 1) (fun u _ => (hnorm u).le)
  simp_rw [← hphase]
  change (1 + |v|) * ‖∫ u in a..b, f u‖ ≤ 2 * max (b - a) 2
  by_cases hv : |v| ≤ 1
  · calc _ ≤ 2 * ‖∫ u in a..b, f u‖ :=
          mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
      _ ≤ 2 * max (b - a) 2 := mul_le_mul_of_nonneg_left
        (hlength.trans (le_max_left _ _)) (by norm_num)
  · have hv1 : 1 < |v| := lt_of_not_ge hv
    have hv0 : 0 < |v| := zero_lt_one.trans hv1
    have hs : s ≠ 0 := by
      refine mul_ne_zero (ofReal_ne_zero.mpr ?_) I_ne_zero
      exact abs_pos.mp hv0
    have hsNorm : ‖s‖ = |v| := by simp [s, Real.norm_eq_abs]
    have hfreq : |v| * ‖∫ u in a..b, f u‖ ≤ 2 := by
      have hint : (∫ u in a..b, f u) = (f b - f a) / s :=
        integral_exp_mul_complex hs
      have hsub : ‖f b - f a‖ ≤ 2 := by
        have h := norm_sub_le (f b) (f a)
        rw [hnorm, hnorm] at h
        exact h.trans_eq (by norm_num)
      rw [hint, norm_div, hsNorm, mul_div_cancel₀ _ hv0.ne']
      exact hsub
    calc _ ≤ (2 * |v|) * ‖∫ u in a..b, f u‖ :=
          mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
      _ = 2 * (|v| * ‖∫ u in a..b, f u‖) := by ring
      _ ≤ 2 * max (b - a) 2 := mul_le_mul_of_nonneg_left
        (hfreq.trans (le_max_right _ _)) (by norm_num)

/-- The frequency weight for the Fejér-smoothed cut used with display 5.6,
page 45, has logarithmic integral norm. -/
theorem fejer_interval_frequency_L1 {a b K : ℝ} (hab : a ≤ b) (hK : 0 < K) :
    (∫ v in (-1 : ℝ)..1,
      ‖(K : ℂ) * (tri v : ℂ) *
        ∫ y in a..b, exp (((-(2 * Real.pi * K) * v * y : ℝ) : ℂ) * I)‖) ≤
    (2 * max (b - a) 2) / Real.pi * Real.log (1 + 2 * Real.pi * K) := by
  let R := 2 * Real.pi * K
  let C := 2 * max (b - a) 2
  let g (v : ℝ) := (1 + R * |v|)⁻¹
  let W (v : ℝ) := (K : ℂ) * (tri v : ℂ) *
    ∫ y in a..b, exp (((-R * v * y : ℝ) : ℂ) * I)
  have hR : 0 < R := by dsimp [R]; positivity
  have hden (v : ℝ) : 0 < 1 + R * |v| := by positivity
  have hg : Continuous g := by
    unfold g
    exact (continuous_const.add (continuous_const.mul continuous_abs)).inv₀
      (fun v => (hden v).ne')
  have hW : Continuous W := by
    unfold W
    apply (continuous_const.mul (Complex.continuous_ofReal.comp continuous_tri)).mul
    apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (μ := volume)
    unfold Function.uncurry
    fun_prop
  have hgint : (∫ v in (-1 : ℝ)..1, g v) = (2 * R⁻¹) * Real.log (1 + R) := by
    have hsym : (∫ v in (-1 : ℝ)..0, g v) = ∫ v in (0 : ℝ)..1, g v := by
      have h := intervalIntegral.integral_comp_neg (a := (0 : ℝ)) (b := 1) g
      simpa only [neg_zero, g, abs_neg] using h.symm
    have hhalf : (∫ v in (0 : ℝ)..1, g v) = R⁻¹ * Real.log (1 + R) := by
      have h := intervalIntegral.integral_comp_mul_add (a := 0) (b := 1) (fun v : ℝ => v⁻¹) hR.ne' 1
      simp only [mul_zero, zero_add, mul_one, smul_eq_mul] at h
      rw [integral_inv_of_pos (by norm_num) (by positivity), div_one] at h
      calc _ = ∫ v in (0 : ℝ)..1, (R * v + 1)⁻¹ := by
                apply intervalIntegral.integral_congr
                intro v hv
                have hv0 := (Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1) ▸ hv).1
                simp [g, abs_of_nonneg hv0, add_comm]
        _ = _ := by simpa only [add_comm R 1] using h
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (hg.intervalIntegrable (-1) 0) (hg.intervalIntegrable 0 1), hsym, hhalf]
    ring
  have hpoint (v : ℝ) :
      ‖W v‖ ≤ (K * C) * g v := by
    have htri0 : 0 ≤ tri v := le_max_left _ _
    have htri1 : tri v ≤ 1 := max_le (by norm_num) (by linarith [abs_nonneg v])
    have h := interval_exponential_norm_bound hab (-R * v)
    have habs : |-R * v| = R * |v| := by rw [abs_mul, abs_neg, abs_of_pos hR]
    rw [habs] at h
    have hC :
        ‖∫ y in a..b, exp (((-R * v * y : ℝ) : ℂ) * I)‖ ≤ C * g v := by
      dsimp [C, g]
      rw [← div_eq_mul_inv, le_div_iff₀ (hden v), mul_comm]
      exact h
    simp only [W, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hK,
      abs_of_nonneg htri0]
    calc _ ≤ K * ‖∫ y in a..b, exp (((-R * v * y : ℝ) : ℂ) * I)‖ := by
            apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
            simpa using mul_le_mul_of_nonneg_left htri1 hK.le
      _ ≤ K * (C * g v) := mul_le_mul_of_nonneg_left hC hK.le
      _ = _ := by ring
  calc _ = ∫ v in (-1 : ℝ)..1, ‖W v‖ := rfl
    _ ≤ ∫ v in (-1 : ℝ)..1, (K * C) * g v :=
        intervalIntegral.integral_mono_on (by norm_num) (hW.norm.intervalIntegrable _ _)
          ((hg.const_mul _).intervalIntegrable _ _) (fun v _ => hpoint v)
    _ = _ := by
        rw [intervalIntegral.integral_const_mul, hgint]
        dsimp [R, C]
        field_simp

/-- The frequency representation passes the shifted mean-square bound to
the Fejér-smoothed product cut. This handles the smoothed contribution to
display 5.1 in the page 45 calculation. -/
theorem smoothed_dirichlet_polynomial_window {ι : Type*} (X : Finset ι)
    (S : Finset ℕ) (hS : ∀ n ∈ S, n ≠ 0) (c : ι → ℕ → ℂ)
    {a b K T U H : ℝ} (hab : a ≤ b) (hK : 0 < K) (hT : 0 ≤ T)
    (hU : 0 < U) (hH : 0 ≤ H)
    (hmean : ∀ v ∈ Set.Icc (-1 : ℝ) 1,
      (∑ i ∈ X, ∫ t in (-T)..T,
        ‖∑ n ∈ S, c i n / (n : ℂ) ^ Thm4.half (t - (2 * Real.pi * K) * v)‖ ^ 2 /
          (U ^ 2 + t ^ 2)) ≤ H) :
    (∑ i ∈ X, ∫ t in (-T)..T,
      ‖∑ n ∈ S, (c i n / (n : ℂ) ^ Thm4.half t) *
        ((∫ y in a..b, K * fej (K * (Real.log n - y)) : ℝ) : ℂ)‖ ^ 2 /
        (U ^ 2 + t ^ 2)) ≤
      ((2 * max (b - a) 2) / Real.pi * Real.log (1 + 2 * Real.pi * K)) ^ 2 * H := by
  let R := 2 * Real.pi * K
  let w (v : ℝ) := (K : ℂ) * (tri v : ℂ) *
    ∫ y in a..b, exp (((-R * v * y : ℝ) : ℂ) * I)
  let F (i : ι) (t v : ℝ) := ∑ n ∈ S, c i n / (n : ℂ) ^ Thm4.half (t - R * v)
  have hw : Continuous w := by
    unfold w
    apply (continuous_const.mul (Complex.continuous_ofReal.comp continuous_tri)).mul
    apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (μ := volume)
    unfold Function.uncurry
    fun_prop
  have hF (i : ι) : Continuous (Function.uncurry (F i)) := by
    unfold F Function.uncurry
    apply continuous_finsetSum
    intro n hn
    have hn0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (hS n hn)
    have hh : Continuous (fun p : ℝ × ℝ => Thm4.half (p.1 - R * p.2)) := by
      unfold Thm4.half
      fun_prop
    refine continuous_const.div (hh.const_cpow (Or.inl hn0)) (fun p => ?_)
    rw [Ne, Complex.cpow_eq_zero_iff]
    tauto
  have hrep (i : ι) (t : ℝ) :
      (∑ n ∈ S, (c i n / (n : ℂ) ^ Thm4.half t) *
        ((∫ y in a..b, K * fej (K * (Real.log n - y)) : ℝ) : ℂ)) =
      ∫ v in (-1 : ℝ)..1, w v * F i t v := by
    rw [← dirichlet_polynomial_frequency_average S hS (c i) hw (-1) 1 t R]
    apply Finset.sum_congr rfl
    intro n hn
    congr 1
    rw [← intervalIntegral.integral_ofReal, fejer_interval_frequency_average]
    apply intervalIntegral.integral_congr
    intro v hv
    dsimp only [w, R]
    rw [show (2 * Real.pi * K) * v * Real.log n = Real.log n * (2 * Real.pi * K * v) by ring]
  simp_rw [hrep]
  have hW := window_integral_frequency_average_le X (by norm_num : (-1 : ℝ) ≤ 1)
    hT hU hw F hF hmean
  have hL := fejer_interval_frequency_L1 hab hK
  have hM : 0 ≤ ∫ v in (-1 : ℝ)..1, ‖w v‖ :=
    intervalIntegral.integral_nonneg (by norm_num) (fun _ _ => norm_nonneg _)
  exact hW.trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hM hL 2) hH)

/-- A Fejér-average cutoff is between zero and one and approaches the
interval indicator away from the two endpoints. This controls the
smoothing error for the product restriction in display 5.6 on page 45. -/
theorem fejer_interval_cutoff_bounds {a b K δ : ℝ} (hab : a ≤ b) (hK : 0 < K)
    (hδ : 0 < δ) (x : ℝ) :
    let W := ∫ y in a..b, K * fej (K * (x - y))
    0 ≤ W ∧ W ≤ 1 ∧
      (a + δ ≤ x → x + δ ≤ b → 1 - W ≤ 2 / (Real.pi ^ 2 * (K * δ))) ∧
      ((x ≤ a - δ ∨ b + δ ≤ x) → W ≤ 1 / (Real.pi ^ 2 * (K * δ))) := by
  let lo := K * (x - b)
  let hi := K * (x - a)
  have hlohi : lo ≤ hi := mul_le_mul_of_nonneg_left (sub_le_sub_left hab x) hK.le
  have hW : (∫ y in a..b, K * fej (K * (x - y))) = ∫ v in lo..hi, fej v := by
    simp_rw [show ∀ y : ℝ, K * (x - y) = K * x - K * y from fun _ => by ring]
    rw [intervalIntegral.integral_const_mul, ← smul_eq_mul,
      intervalIntegral.smul_integral_comp_sub_mul]
    congr 1 <;> dsimp [lo, hi] <;> ring
  rw [hW, intervalIntegral.integral_of_le hlohi]
  have hτ : 0 < K * δ := mul_pos hK hδ
  have hn : 0 ≤ᵐ[volume] fej := Filter.Eventually.of_forall fej_nonneg
  have hJ : IntegrableOn fej (Ioc lo hi) := integrable_fej.integrableOn
  refine ⟨setIntegral_nonneg measurableSet_Ioc (fun v _ => fej_nonneg v), ?_, ?_, ?_⟩
  · rw [← integral_fej]
    exact setIntegral_le_integral integrable_fej hn
  · intro ha hb
    have hsub : Ioc (-(K * δ)) (K * δ) ⊆ Ioc lo hi := by
      have h1 : lo ≤ -(K * δ) := by
        dsimp [lo]
        nlinarith [mul_le_mul_of_nonneg_left hb hK.le]
      have h2 : K * δ ≤ hi := by
        dsimp [hi]
        nlinarith [mul_le_mul_of_nonneg_left ha hK.le]
      exact Ioc_subset_Ioc h1 h2
    have hinside : LeanLab.Linnik.LiLiuDisplay37.I (K * δ) ≤ ∫ v in Ioc lo hi, fej v := by
      rw [I_eq, intervalIntegral.integral_of_le (by linarith)]
      exact setIntegral_mono_set hJ (Filter.Eventually.of_forall fej_nonneg) (Filter.Eventually.of_forall hsub)
    linarith [(one_sub_I_le hτ).2]
  · intro hout
    have htail := tail_le hτ
    have he : (Real.pi ^ 2)⁻¹ * (K * δ)⁻¹ = 1 / (Real.pi ^ 2 * (K * δ)) := by
      rw [mul_inv_rev]
      ring
    rw [he] at htail
    rcases hout with hl | hr
    · have hhi : hi ≤ -(K * δ) := by
        dsimp [hi]
        nlinarith [mul_le_mul_of_nonneg_left hl hK.le]
      calc (∫ v in Ioc lo hi, fej v) ≤ ∫ v in Iic (-(K * δ)), fej v :=
            setIntegral_mono_set integrable_fej.integrableOn (Filter.Eventually.of_forall fej_nonneg)
              (Filter.Eventually.of_forall fun v hv => hv.2.trans hhi)
        _ = ∫ v in Ioi (K * δ), fej v := tail_eq _
        _ ≤ _ := htail
    · have hlo : K * δ ≤ lo := by
        dsimp [lo]
        nlinarith [mul_le_mul_of_nonneg_left hr hK.le]
      exact (setIntegral_mono_set integrable_fej.integrableOn (Filter.Eventually.of_forall fej_nonneg)
        (Filter.Eventually.of_forall fun v hv => hlo.trans_lt hv.1)).trans htail

/-- Page 45, the smoothing error for the sharp cut. Its absolute value is
at most one everywhere and at most the reciprocal tail bound off the
two endpoint strips. -/
theorem fejer_interval_indicator_error {a b K δ : ℝ} (hab : a ≤ b) (hK : 0 < K)
    (hδ : 0 < δ) (x : ℝ) :
    let e := (if a < x ∧ x ≤ b then (1 : ℝ) else 0) -
      ∫ y in a..b, K * fej (K * (x - y))
    |e| ≤ 1 ∧
      (δ ≤ |x - a| → δ ≤ |x - b| → |e| ≤ 2 / (Real.pi ^ 2 * (K * δ))) := by
  classical
  obtain ⟨hW0, hW1, hin, hout⟩ := fejer_interval_cutoff_bounds hab hK hδ x
  dsimp only at hW0 hW1 hin hout ⊢
  by_cases h : a < x ∧ x ≤ b
  · rw [ite_eq_left h, abs_of_nonneg (sub_nonneg.mpr hW1)]
    refine ⟨by linarith, fun ha hb => hin ?_ ?_⟩
    · rw [abs_of_pos (sub_pos.mpr h.1)] at ha
      linarith
    · rw [abs_of_nonpos (sub_nonpos.mpr h.2)] at hb
      linarith
  · rw [ite_eq_right h, zero_sub, abs_neg, abs_of_nonneg hW0]
    refine ⟨hW1, fun ha hb => (hout ?_).trans ?_⟩
    · push Not at h
      rcases le_or_gt x a with hxa | hax
      · left
        rw [abs_of_nonpos (sub_nonpos.mpr hxa)] at ha
        linarith
      · right
        have hbx : b < x := h hax
        rw [abs_of_pos (sub_pos.mpr hbx)] at hb
        linarith
    · exact div_le_div_of_nonneg_right (by norm_num) (by positivity)

/-- Page 45, the boundary of the product cut. A point whose logarithm is close
to a positive endpoint lies in a linear interval of controlled width. -/
theorem log_strip_linear {n y δ : ℝ} (hn : 0 < n) (hy : 0 < y)
    (hδ : δ ≤ 1) (h : |Real.log n - Real.log y| ≤ δ) :
    |n - y| ≤ 2 * y * δ := by
  have hlog : Real.log n - Real.log y = Real.log (n / y) := by
    rw [Real.log_div hn.ne' hy.ne']
  have hd : 0 < n / y := div_pos hn hy
  have he := Real.abs_exp_sub_one_le (h.trans hδ)
  rw [hlog, Real.exp_log hd, div_sub_one hy.ne', abs_div, abs_of_pos hy] at he
  calc |n - y| ≤ 2 * |Real.log (n / y)| * y := (div_le_iff₀ hy).mp he
    _ ≤ (2 * δ) * y := by
      rw [← hlog]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h (by norm_num)) hy.le
    _ = _ := by ring

/-- Page 45, the product cut. A finite set of natural numbers lying in a
nonnegative real interval has at most its length plus one points. -/
theorem card_nat_cast_interval (S : Finset ℕ) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b)
    (hS : ∀ n ∈ S, a ≤ (n : ℝ) ∧ (n : ℝ) ≤ b) :
    (S.card : ℝ) ≤ b - a + 1 := by
  have hb := ha.trans hab
  have hsub : S ⊆ Finset.Icc ⌈a⌉₊ ⌊b⌋₊ := by
    intro n hn
    exact Finset.mem_Icc.mpr ⟨Nat.ceil_le.mpr (hS n hn).1, Nat.le_floor (hS n hn).2⟩
  have hcard := Finset.card_le_card hsub
  rw [Nat.card_Icc] at hcard
  by_cases h : ⌈a⌉₊ ≤ ⌊b⌋₊ + 1
  · have hc : (S.card : ℝ) ≤ (↑(⌊b⌋₊ + 1 - ⌈a⌉₊ : ℕ) : ℝ) := by exact_mod_cast hcard
    rw [Nat.cast_sub h, Nat.cast_add, Nat.cast_one] at hc
    linarith [Nat.floor_le hb, Nat.le_ceil a]
  · have hz : ⌊b⌋₊ + 1 - ⌈a⌉₊ = 0 := Nat.sub_eq_zero_of_le (le_of_not_ge h)
    rw [hz] at hcard
    have : S.card = 0 := Nat.eq_zero_of_le_zero hcard
    rw [this, Nat.cast_zero]
    linarith

/-- Page 45, the two boundaries of the product cut. A narrow log strip
around a positive endpoint contains at most four times the scaled width
plus one natural numbers. -/
theorem card_log_strip (S : Finset ℕ) {y δ : ℝ} (hy : 0 < y)
    (hδ : 0 ≤ δ) (hδ2 : δ ≤ 1 / 4)
    (hS : ∀ n ∈ S, 0 < n ∧ |Real.log (n : ℝ) - Real.log y| ≤ δ) :
    (S.card : ℝ) ≤ 4 * y * δ + 1 := by
  have hh : 0 ≤ y - 2 * y * δ := by
    nlinarith [mul_le_mul_of_nonneg_left hδ2 hy.le]
  have hdiv : y - 2 * y * δ ≤ y + 2 * y * δ := by
    nlinarith [mul_nonneg hy.le hδ]
  refine (card_nat_cast_interval S hh hdiv (fun n hn => ?_)).trans_eq (by ring)
  have h := abs_le.mp (log_strip_linear (by exact_mod_cast (hS n hn).1) hy
    (by linarith) (hS n hn).2)
  exact ⟨by linarith [h.1], by linarith [h.2]⟩

end LeanLab.BHP1997.Lemma30
