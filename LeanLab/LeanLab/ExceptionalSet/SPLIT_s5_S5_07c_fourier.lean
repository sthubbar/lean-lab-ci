/-
Split of the LEAF `leaf_s5_07b_fourier_hasSum` of
`LeanLab.ExceptionalSet.SPLIT_s5_S5_07b_squarewave`, KEEP GOING unit S5-07c, CLOUD S5
burst-20261127. P0082 Bruedern and Perelli 1998, §7, p. 370, display (40).

The averaged square wave `s5AvgWave Δ` is a continuous function of period `2`.  Its Fourier
coefficients at the frequencies `h/2` are `s5SqCoeff Δ h`, and these are absolutely summable,
so by `hasSum_fourier_series_of_summable` of Mathlib its Fourier series converges to it at
every point.  The split:

* `leaf_s5_07c_coeff`, MEDIUM, the only open piece:
  `(1/2) ∫_0^2 e(-h y/2) s5AvgWave Δ y dy = s5SqCoeff Δ h`, the coefficient computation of
  display (40), by Fubini and the coefficient `2/(π i h)` of the wave.

Proved here: `s5_07c_continuous`, an integral of a bounded measurable function between moving
limits; `s5_07c_periodic`, since `(-1)^{⌊t + 2⌋} = (-1)^{⌊t⌋}`; `s5_07c_coeff_le_sq`, `‖s5SqCoeff Δ h‖ ≤ (2/(9Δ)) / h²`, and hence the summability;
and the assembly `leaf_s5_07b_fourier_hasSum_of_leaves`, the exact statement of the leaf being
split, through Mathlib's `hasSum_fourier_series_of_summable` on `AddCircle 2`.

AI wrote the Lean code.  Binary Goldbach is open.
-/
import LeanLab.ExceptionalSet.SPLIT_s5_S5_07b_squarewave

namespace LeanLab.ExceptionalSet.U1539

/-- Display (40), p. 370, continuity of the smoothed square wave, proved. The map
`y ↦ (1/(2Δ)) ∫_{y-Δ}^{y+Δ} (-1)^{⌊t⌋} dt` is continuous: it is a difference of two values of a
primitive of a bounded measurable function. -/
theorem s5_07c_continuous (Δ : ℝ) (hΔ₀ : 0 < Δ) : Continuous (s5AvgWave Δ) := by
  set g : ℝ → ℂ := fun t => (-1 : ℂ) ^ ⌊t⌋ with hgdef
  have hmeas : Measurable g := by
    have h1 : Measurable (fun k : ℤ => (-1 : ℂ) ^ k) := measurable_of_countable _
    exact h1.comp Int.measurable_floor
  have hint : ∀ a b : ℝ, IntervalIntegrable g MeasureTheory.volume a b := by
    intro a b
    refine (intervalIntegrable_const (c := (1 : ℝ))).mono_fun' hmeas.aestronglyMeasurable
      (Filter.Eventually.of_forall (fun t => ?_))
    simp only [hgdef, norm_zpow, norm_neg, norm_one, one_zpow, le_refl]
  have hG := intervalIntegral.continuous_primitive hint 0
  have heq : s5AvgWave Δ = fun y => ((1 / (2 * Δ) : ℝ) : ℂ) *
      ((∫ t in (0 : ℝ)..(y + Δ), g t) - ∫ t in (0 : ℝ)..(y - Δ), g t) := by
    funext y
    unfold s5AvgWave
    rw [intervalIntegral.integral_interval_sub_left (hint _ _) (hint _ _)]
  rw [heq]
  exact continuous_const.mul ((hG.comp (continuous_id.add continuous_const)).sub
    (hG.comp (continuous_id.sub continuous_const)))

/-- Display (40), p. 370, the smoothed square wave has period `2`, proved:
`(-1)^{⌊t + 2⌋} = (-1)^{⌊t⌋}`, and the window moves with `y`. -/
theorem s5_07c_periodic (Δ : ℝ) (hΔ₀ : 0 < Δ) : Function.Periodic (s5AvgWave Δ) 2 := by
  intro y
  unfold s5AvgWave
  congr 1
  have hg : ∀ x : ℝ, (-1 : ℂ) ^ ⌊x + 2⌋ = (-1 : ℂ) ^ ⌊x⌋ := by
    intro x
    have : ⌊x + 2⌋ = ⌊x⌋ + 2 := by
      have := Int.floor_add_intCast x 2
      simpa using this
    rw [this, zpow_add₀ (by norm_num : (-1 : ℂ) ≠ 0)]
    norm_num
  rw [show y + 2 - Δ = (y - Δ) + 2 by ring, show y + 2 + Δ = (y + Δ) + 2 by ring,
    ← intervalIntegral.integral_comp_add_right (fun t => (-1 : ℂ) ^ ⌊t⌋) 2]
  simp only [hg]

/-! Helpers for the coefficient leaf below, AI written: `eC` of a sum and of an integer, the
two elementary substitutions `∫_0^2 = 2 ∫_0^1` and `t ↦ t + 1/2`, and the shift
`∫_{-1/2}^{1/2} = ∫_0^1` for a `1`-periodic integrand. -/
private theorem eC_add07c (a b : ℝ) : eC (a + b) = eC a * eC b := by
  unfold eC
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

private theorem eC_intCast07c (k : ℤ) : eC (k : ℝ) = 1 := by
  unfold eC
  have h : 2 * (Real.pi : ℂ) * Complex.I * (k : ℝ) = (k : ℂ) * (2 * Real.pi * Complex.I) := by
    push_cast; ring
  rw [h, Complex.exp_int_mul, Complex.exp_two_pi_mul_I, one_zpow]

private theorem eC_negIntCast07c (k : ℤ) : eC (-(k : ℝ)) = 1 := by
  rw [show -(k : ℝ) = ((-k : ℤ) : ℝ) from by push_cast; ring]
  exact eC_intCast07c (-k)

private theorem integral_two07c (g : ℝ → ℂ) :
    ∫ y in (0:ℝ)..2, g y = 2 * ∫ t in (0:ℝ)..1, g (2 * t) := by
  have h := intervalIntegral.smul_integral_comp_mul_left (f := g) (a := (0:ℝ)) (b := 1) (c := (2:ℝ))
  simp only [mul_zero, mul_one] at h
  rw [← h, Complex.real_smul]
  norm_num

private theorem integral_periodic_shift07c (P : ℝ → ℂ) (hP : Function.Periodic P 1) :
    ∫ s in (-1/2:ℝ)..(1/2), P s = ∫ s in (0:ℝ)..1, P s := by
  have h := hP.intervalIntegral_add_eq (-1/2) 0
  rw [show (-1/2:ℝ) + 1 = 1/2 by norm_num, show (0:ℝ) + 1 = 1 by norm_num] at h
  exact h

/-- LEAF: display (40), p. 370, the Fourier coefficients of the smoothed square wave, MEDIUM.
`(1/2) ∫_0^2 e(-h y/2) s5AvgWave Δ y dy = s5SqCoeff Δ h`: by Fubini the coefficient of the
average is the coefficient `2/(π i h)` of the wave, `h` odd, `0` for `h` even, times the
average `sin(π h Δ)/(π h Δ)` of `e(h u/2)` over `|u| ≤ Δ`. -/
theorem leaf_s5_07c_coeff (Δ : ℝ) (hΔ₀ : 0 < Δ) (hΔ₁ : Δ ≤ 1 / 4) (h : ℤ) :
    (1 / 2 : ℂ) * ∫ y in (0 : ℝ)..2, eC (-(h / 2 * y)) * s5AvgWave Δ y = s5SqCoeff Δ h := by
  have hΔ2 : (0:ℝ) < 2 * Δ := by positivity
  have hΔlt : 2 * Δ < 1 := by linarith
  have hTc : Continuous (LeanLab.ExceptionalSet.DQLemma9.trapL9 (2 * Δ)) :=
    Prep1121Trapezoid.leaf_trap_continuous (2 * Δ) hΔ2 hΔlt
  set T : ℝ → ℂ := fun t => (LeanLab.ExceptionalSet.DQLemma9.trapL9 (2 * Δ) t : ℂ) with hT
  have hTc' : Continuous T := Complex.continuous_ofReal.comp hTc
  set f1 : ℝ → ℂ := fun y => eC (-(h / 2 * y)) * T (y / 2) with hf1
  set f2 : ℝ → ℂ := fun y => eC (-(h / 2 * y)) * T ((y - 1) / 2) with hf2
  have heCc : Continuous (fun y : ℝ => eC (-(h / 2 * y))) := by unfold eC; fun_prop
  have hf1c : Continuous f1 := heCc.mul (hTc'.comp (by fun_prop))
  have hf2c : Continuous f2 := heCc.mul (hTc'.comp (by fun_prop))
  have hwave : ∀ y : ℝ, eC (-(h / 2 * y)) * s5AvgWave Δ y = f1 y - f2 y := by
    intro y
    have hw := Task722.wave_average_eq_trapezoids Δ hΔ₀ hΔ₁ y
    simp only [s5AvgWave, hf1, hf2, hT]
    rw [hw]
    ring
  have step1 : (1 / 2 : ℂ) * ∫ y in (0 : ℝ)..2, eC (-(h / 2 * y)) * s5AvgWave Δ y
      = (1 / 2 : ℂ) * ((∫ y in (0 : ℝ)..2, f1 y) - ∫ y in (0 : ℝ)..2, f2 y) := by
    rw [intervalIntegral.integral_congr (fun y _ => hwave y),
      intervalIntegral.integral_sub (hf1c.intervalIntegrable _ _) (hf2c.intervalIntegrable _ _)]
  have hP : Function.Periodic (fun t : ℝ => eC (-(h * t)) * T t) 1 := by
    intro t
    show eC (-(h * (t + 1))) * T (t + 1) = eC (-(h * t)) * T t
    have hTp : T (t + 1) = T t := by
      simp only [hT]
      rw [Prep1121Trapezoid.trap_periodic (2 * Δ) t]
    have he : eC (-(h * (t + 1))) = eC (-(h * t)) * eC (-(h : ℝ)) := by
      rw [show -(h * (t + 1)) = -(h * t) + -(h : ℝ) from by push_cast; ring, eC_add07c]
    rw [he, hTp, eC_negIntCast07c h, mul_one]
  set K : ℂ := ∫ t in (0 : ℝ)..1, eC (-(h * t)) * T t with hKdef
  have hA1 : ∫ y in (0 : ℝ)..2, f1 y = 2 * K := by
    rw [integral_two07c f1, hKdef]
    have hpt : ∫ t in (0 : ℝ)..1, f1 (2 * t) = ∫ t in (0 : ℝ)..1, eC (-(h * t)) * T t := by
      apply intervalIntegral.integral_congr
      intro t _
      simp only [hf1]
      have h1 : -(h / 2 * (2 * t)) = -(h * t) := by push_cast; ring
      have h2 : 2 * t / 2 = t := by ring
      rw [h1, h2]
    rw [hpt]
  have hA2 : ∫ y in (0 : ℝ)..2, f2 y = 2 * (eC (-(h / 2)) * K) := by
    rw [integral_two07c f2, hKdef]
    have hpt : ∫ t in (0 : ℝ)..1, f2 (2 * t) = ∫ t in (0 : ℝ)..1, eC (-(h * t)) * T (t - 1 / 2) := by
      apply intervalIntegral.integral_congr
      intro t _
      simp only [hf2]
      have h1 : -(h / 2 * (2 * t)) = -(h * t) := by push_cast; ring
      have h2 : (2 * t - 1) / 2 = t - 1 / 2 := by ring
      rw [h1, h2]
    rw [hpt]
    have hshift : ∫ t in (0 : ℝ)..1, eC (-(h * t)) * T (t - 1 / 2)
        = ∫ s in (-1/2 : ℝ)..(1/2), eC (-(h * (s + 1 / 2))) * T s := by
      have hh := intervalIntegral.integral_comp_add_right
        (f := fun s : ℝ => eC (-(h * (s + 1 / 2))) * T s) (a := (0:ℝ)) (b := 1) (d := (-1/2:ℝ))
      simp only [zero_add, show (1:ℝ) + -1/2 = 1/2 by norm_num] at hh
      rw [← hh]
      apply intervalIntegral.integral_congr
      intro t _
      show eC (-(h * t)) * T (t - 1 / 2) = eC (-(h * (t + -1/2 + 1 / 2))) * T (t + -1/2)
      rw [show t + -1/2 + 1 / 2 = t by ring]
      have : t + -1/2 = t - 1/2 := by ring
      rw [this]
    rw [hshift]
    have hsplit : ∀ s : ℝ, eC (-(h * (s + 1 / 2))) * T s = eC (-(h / 2)) * (eC (-(h * s)) * T s) := by
      intro s
      rw [show -(h * (s + 1 / 2)) = -(h * s) + -(h / 2) from by push_cast; ring, eC_add07c]
      ring
    rw [intervalIntegral.integral_congr (fun s _ => hsplit s),
      intervalIntegral.integral_const_mul]
    exact congrArg (fun z => 2 * (eC (-(h / 2)) * z))
      (integral_periodic_shift07c (fun t : ℝ => eC (-(h * t)) * T t) hP)
  have hK : K = hcheck (fun t => (LeanLab.ExceptionalSet.DQLemma9.trapL9 (2 * Δ) t : ℂ)) h := by
    rw [hKdef]
    unfold hcheck
    apply intervalIntegral.integral_congr
    intro t _
    simp only [hT]
    rw [mul_comm (eC (-(h * t)))]
    congr 1
    push_cast
    ring
  have hfinal : (1 - eC (-(h / 2))) * K = s5SqCoeff Δ h := by
    rw [hK, mul_comm (1 - eC (-(h / 2)))]
    unfold s5SqCoeff
    have hc := Task722.averaged_wave_coeff Δ hΔ₀ hΔ₁ h
    rw [show -(h : ℝ) / 2 = -(h / 2) from by push_cast; ring] at hc
    exact hc
  calc (1 / 2 : ℂ) * ∫ y in (0 : ℝ)..2, eC (-(h / 2 * y)) * s5AvgWave Δ y
      = (1 / 2 : ℂ) * ((∫ y in (0 : ℝ)..2, f1 y) - ∫ y in (0 : ℝ)..2, f2 y) := step1
    _ = (1 / 2 : ℂ) * (2 * K - 2 * (eC (-(h / 2)) * K)) := by rw [hA1, hA2]
    _ = (1 - eC (-(h / 2))) * K := by ring
    _ = s5SqCoeff Δ h := hfinal


/-- `‖s5SqCoeff Δ h‖ ≤ (2/(9Δ)) / h²`; for `h = 0` both sides vanish. -/
theorem s5_07c_coeff_le_sq (Δ : ℝ) (hΔ₀ : 0 < Δ) (h : ℤ) :
    ‖s5SqCoeff Δ h‖ ≤ 2 / (9 * Δ) * (1 / (h : ℝ) ^ 2) := by
  have hpi := Real.pi_gt_three
  unfold s5SqCoeff
  split_ifs with ho
  · have hh0 : (h : ℝ) ≠ 0 := by
      intro hz
      have : h = 0 := by exact_mod_cast hz
      rw [this] at ho
      exact (by simp : ¬ Odd (0 : ℤ)) ho
    rw [norm_mul, norm_neg, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]
    have hx0 : Real.pi * h * Δ ≠ 0 := by positivity
    have hval : 2 / (Real.pi * h) * (Real.sin (Real.pi * h * Δ) / (Real.pi * h * Δ))
        = Real.sin (Real.pi * h * Δ) * (2 / (Real.pi ^ 2 * Δ * (h : ℝ) ^ 2)) := by
      field_simp
    rw [hval, abs_mul]
    have hs1 : |Real.sin (Real.pi * h * Δ)| ≤ 1 := Real.abs_sin_le_one _
    rw [abs_of_pos (by positivity : (0 : ℝ) < 2 / (Real.pi ^ 2 * Δ * (h : ℝ) ^ 2))]
    have hpi2 : 9 < Real.pi ^ 2 := by nlinarith
    have hle : 2 / (Real.pi ^ 2 * Δ * (h : ℝ) ^ 2) ≤ 2 / (9 * Δ) * (1 / (h : ℝ) ^ 2) := by
      rw [mul_one_div, div_div]
      apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
      have : 0 < Δ * (h : ℝ) ^ 2 := by positivity
      nlinarith
    calc |Real.sin (Real.pi * h * Δ)| * (2 / (Real.pi ^ 2 * Δ * (h : ℝ) ^ 2))
        ≤ 1 * (2 / (Real.pi ^ 2 * Δ * (h : ℝ) ^ 2)) :=
          mul_le_mul_of_nonneg_right hs1 (by positivity)
      _ ≤ _ := by rw [one_mul]; exact hle
  · rw [norm_zero]; positivity

/-- The coefficients `s5SqCoeff Δ` are absolutely summable. -/
theorem s5_07c_summable (Δ : ℝ) (hΔ₀ : 0 < Δ) : Summable (s5SqCoeff Δ) := by
  apply Summable.of_norm_bounded _ (s5_07c_coeff_le_sq Δ hΔ₀)
  exact (Real.summable_one_div_int_pow.mpr (by norm_num)).mul_left _

/-- `leaf_s5_07b_fourier_hasSum`, exact statement, from the coefficient leaf, the proved pieces and Mathlib's
`hasSum_fourier_series_of_summable`. -/
theorem leaf_s5_07b_fourier_hasSum_of_leaves (Δ : ℝ) (hΔ₀ : 0 < Δ) (hΔ₁ : Δ ≤ 1 / 4) (y : ℝ) :
    HasSum (fun h : ℤ => s5SqCoeff Δ h * eC (h / 2 * y)) (s5AvgWave Δ y) := by
  have : Fact ((0 : ℝ) < 2) := ⟨by norm_num⟩
  have hp := s5_07c_periodic Δ hΔ₀
  set f : C(AddCircle (2 : ℝ), ℂ) :=
    ⟨hp.lift, continuous_coinduced_dom.mpr (s5_07c_continuous Δ hΔ₀)⟩ with hfdef
  have hfour : ∀ (n : ℤ) (x : ℝ), fourier n (x : AddCircle (2 : ℝ)) = eC (n / 2 * x) := by
    intro n x
    rw [fourier_coe_apply]
    unfold eC
    congr 1
    push_cast
    ring
  have hfc : ∀ n : ℤ, fourierCoeff f n = s5SqCoeff Δ n := by
    intro n
    rw [fourierCoeff_eq_intervalIntegral f n 0, zero_add, ← leaf_s5_07c_coeff Δ hΔ₀ hΔ₁ n,
      Complex.real_smul]
    congr 1
    · norm_num
    · apply intervalIntegral.integral_congr
      intro x _
      simp only [hfdef, ContinuousMap.coe_mk, Function.Periodic.lift_coe, smul_eq_mul]
      rw [hfour]
      congr 2
      push_cast
      ring
  have hsum : Summable (fourierCoeff f) := by
    have : fourierCoeff f = s5SqCoeff Δ := funext hfc
    rw [this]; exact s5_07c_summable Δ hΔ₀
  have H := (hasSum_fourier_series_of_summable hsum).mapL
    (ContinuousMap.evalCLM ℂ ((y : ℝ) : AddCircle (2 : ℝ)))
  simp only [ContinuousMap.evalCLM_apply, ContinuousMap.smul_apply, hfc, smul_eq_mul] at H
  have hval : f ((y : ℝ) : AddCircle (2 : ℝ)) = s5AvgWave Δ y := by
    simp only [hfdef, ContinuousMap.coe_mk, Function.Periodic.lift_coe]
  rw [hval] at H
  convert H using 2 with n
  rw [hfour]

/-- Twin check: the assembly has the type of the leaf being split. -/
example : type_of% @leaf_s5_07b_fourier_hasSum := @leaf_s5_07b_fourier_hasSum_of_leaves

end LeanLab.ExceptionalSet.U1539
