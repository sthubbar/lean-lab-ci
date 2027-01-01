/-
P0069 page 52 display 5.22. Fourier energy bound for the linearized Perron integral.
AI wrote the Lean code. Goldbach is open.
-/
import LeanLab.BHP1997.P04PrincipalPlancherel

namespace LeanLab.BHP1997.DecompC165d
open Complex MeasureTheory FourierTransform RealInnerProductSpace
open scoped ENNReal

/-- The truncated linear Perron integral is an inverse Fourier integral in
logarithmic coordinates. P0069 page 44 and page 52 display 5.21. -/
theorem p04_linear_perron_fourier (g : ℝ → ℂ) {T y : ℝ} (hT : 0 ≤ T) (hy : 0 < y) :
    let B := 2 * Real.pi
    let W := Set.Icc (-T / B) (T / B)
    let f := W.indicator (fun u => g (B * u))
    ((B : ℂ)⁻¹ * ∫ t in (-T)..T, g t * (y : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)) =
      exp (((Real.log y / 2 : ℝ) : ℂ)) * 𝓕⁻ f (Real.log y) := by
  intro B W f
  have hB : 0 < B := by dsimp [B]; positivity
  have hW : MeasurableSet W := measurableSet_Icc
  have hOrd : -T / B ≤ T / B := div_le_div_of_nonneg_right (by linarith) hB.le
  have hInverse (u : ℝ) : 𝓕⁻ f u = (B : ℂ)⁻¹ * ∫ t in (-T)..T,
      g t * exp ((t : ℂ) * (u : ℂ) * I) := by
    rw [Real.fourierInv_eq']
    simp only [smul_eq_mul]
    have he : (fun t => exp (↑(2 * Real.pi * inner ℝ t u) * I) * f t) =
        W.indicator (fun t => g (B * t) * exp (((B * t : ℝ) : ℂ) * (u : ℂ) * I)) := by
      funext t
      by_cases ht : t ∈ W
      · simp only [f, Set.indicator_of_mem ht, Real.inner_apply]
        rw [mul_comm]
        congr 2
        dsimp [B]
        push_cast
        ring
      · simp only [f, Set.indicator_of_notMem ht, mul_zero]
    rw [he, integral_indicator hW]
    change (∫ t in Set.Icc (-T / B) (T / B), g (B * t) * exp (((B * t : ℝ) : ℂ) * (u : ℂ) * I)) = _
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hOrd,
      intervalIntegral.integral_comp_mul_left (f := fun t : ℝ => g t * exp ((t : ℂ) * (u : ℂ) * I)) hB.ne',
      mul_div_cancel₀ _ hB.ne', mul_div_cancel₀ _ hB.ne']
    simp
  rw [hInverse, mul_left_comm, ← intervalIntegral.integral_const_mul
    (r := exp (((Real.log y / 2 : ℝ) : ℂ)))]
  refine congrArg ((B : ℂ)⁻¹ * ·) (intervalIntegral.integral_congr (fun t _ => ?_))
  have hpow : (y : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I) =
      exp (((Real.log y / 2 : ℝ) : ℂ)) * exp ((t : ℂ) * (Real.log y : ℂ) * I) := by
    rw [cpow_def_of_ne_zero (by exact_mod_cast hy.ne'), ← ofReal_log hy.le, ← exp_add]
    congr 1
    push_cast
    ring
  rw [hpow]
  ring

/-- The square integral of the linearized Perron contour on a positive window
is bounded by the frequency energy on the contour. P0069 page 44 and page 52. -/
theorem p04_linear_perron_energy (g : ℝ → ℂ) (hg : Continuous g) {T Y : ℝ}
    (hT : 0 ≤ T) (hY : 0 < Y) :
    (∫ y in (Y / 2)..(3 * Y),
        ‖((2 * Real.pi : ℝ) : ℂ)⁻¹ * ∫ t in (-T)..T,
          g t * (y : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 2) ≤
      (9 * Y ^ 2 / (2 * Real.pi)) * ∫ t in (-T)..T, ‖g t‖ ^ 2 := by
  let B := 2 * Real.pi
  have hB : 0 < B := by dsimp [B]; positivity
  let W := Set.Icc (-T / B) (T / B)
  let f := W.indicator (fun u => g (B * u))
  have hgB : Continuous (fun u => g (B * u)) := hg.comp (continuous_const.mul continuous_id)
  have hW : MeasurableSet W := measurableSet_Icc
  have hf : Integrable f := hgB.integrableOn_Icc.integrable_indicator hW
  have hsq : (fun u => ‖f u‖ ^ 2) = W.indicator (fun u => ‖g (B * u)‖ ^ 2) := by
    funext u
    by_cases hu : u ∈ W <;> simp [f, hu]
  have hf₂ : MemLp f 2 := by
    apply (memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable).mpr
    rw [hsq]
    exact (hgB.norm.pow 2).integrableOn_Icc.integrable_indicator hW
  have hFour := LeanLab.ExceptionalSet.WindowParseval264.fourierIntegral_memLp f hf hf₂
  have hInt : Integrable (fun u => ‖𝓕⁻ f u‖ ^ 2) := by
    simpa only [Real.fourierInv_eq_fourier_neg] using
      ((memLp_two_iff_integrable_sq_norm hFour.aestronglyMeasurable).mp hFour).comp_neg
  have hOrd : -T / B ≤ T / B := div_le_div_of_nonneg_right (by linarith) hB.le
  have hFreq : (∫ u, ‖𝓕⁻ f u‖ ^ 2) = B⁻¹ * ∫ t in (-T)..T, ‖g t‖ ^ 2 := by
    have hRef : (∫ u, ‖𝓕 f (-u)‖ ^ 2) = ∫ u, ‖𝓕 f u‖ ^ 2 := by
      simpa only [neg_one_mul, inv_neg, inv_one, abs_neg, abs_one, one_smul] using
        Measure.integral_comp_mul_left (fun u => ‖𝓕 f u‖ ^ 2) (-1)
    rw [show (fun u => ‖𝓕⁻ f u‖ ^ 2) = (fun u => ‖𝓕 f (-u)‖ ^ 2) from
      funext (fun u => by rw [Real.fourierInv_eq_fourier_neg]), hRef,
      LeanLab.ExceptionalSet.WindowParseval264.integral_norm_sq_fourier f hf hf₂,
      hsq, integral_indicator hW]
    change (∫ u in Set.Icc (-T / B) (T / B), ‖g (B * u)‖ ^ 2) = _
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hOrd,
      intervalIntegral.integral_comp_mul_left (f := fun t => ‖g t‖ ^ 2) hB.ne',
      mul_div_cancel₀ _ hB.ne', mul_div_cancel₀ _ hB.ne', smul_eq_mul]
  have hLin (y : ℝ) (hy : 0 < y) :
      ((B : ℂ)⁻¹ * ∫ t in (-T)..T, g t * (y : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)) =
        exp (((Real.log y / 2 : ℝ) : ℂ)) * 𝓕⁻ f (Real.log y) :=
    p04_linear_perron_fourier g hT hy
  calc
    _ = ∫ y in (Y / 2)..(3 * Y), ‖exp (((Real.log y / 2 : ℝ) : ℂ)) * 𝓕⁻ f (Real.log y)‖ ^ 2 := by
      refine intervalIntegral.integral_congr (fun y hy => ?_)
      rw [Set.uIcc_of_le (by linarith)] at hy
      rw [hLin y (by linarith [hy.1])]
    _ ≤ (3 * Y) ^ 2 * ∫ u, ‖𝓕⁻ f u‖ ^ 2 := p04_518_log_window_energy_task976 (𝓕⁻ f) hInt hY
    _ = _ := by rw [hFreq]; dsimp [B]; ring

/-- Integration over the compact contour gives a continuous function of positive y.
P0069 page 52 display 5.21. -/
theorem p04_linear_perron_continuousOn (g : ℝ → ℂ) (hg : Continuous g) {T a b : ℝ}
    (ha : 0 < a) : ContinuousOn (fun y : ℝ => ((2 * Real.pi : ℝ) : ℂ)⁻¹ *
      ∫ t in (-T)..T, g t * (y : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)) (Set.Icc a b) := by
  let F : ℝ → ℝ → ℂ := fun y t => g t * ((max y a : ℝ) : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)
  have hF : Continuous F.uncurry := by
    exact (hg.comp continuous_snd).mul (Continuous.cpow (by fun_prop) (by fun_prop)
      (fun p => Complex.ofReal_mem_slitPlane.mpr (ha.trans_le (le_max_right p.1 a))))
  have h := intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (μ := volume) hF (-T) T
  have h' : Continuous (fun y : ℝ => ((2 * Real.pi : ℝ) : ℂ)⁻¹ *
      ∫ t in (-T)..T, F y t) := continuous_const.mul h
  refine h'.continuousOn.congr (fun y hy => ?_)
  simp only [F, max_eq_left hy.1]

end LeanLab.BHP1997.DecompC165d
