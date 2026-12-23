import LeanLab.ExceptionalSet.State1539

/-!
Square wave data and elementary regularity proofs from branch omos/fix-codex-task725.
P0082 page 370 display 40. The declarations carry the suffix _dup because main already
declares the same names in SquareWaveData722.lean and SPLIT_s5_S5_07c_fourier.lean;
their statements and proofs are otherwise unchanged.
AI wrote the Lean code. Goldbach is open.
-/

namespace LeanLab.ExceptionalSet.U1539

open Filter Topology

/-- P0082 p. 370 display (40): the Fourier coefficient at frequency `h/2` of the square wave
`(-1)^{⌊y⌋}` averaged over a window of half width `Δ`, namely `2/(π i h)` times
`sin(π h Δ)/(π h Δ)` for odd `h`, and `0` for even `h`. -/
noncomputable def s5SqCoeff_dup (Δ : ℝ) (h : ℤ) : ℂ :=
  if Odd h then
    ((2 / (Real.pi * h) * (Real.sin (Real.pi * h * Δ) / (Real.pi * h * Δ)) : ℝ) : ℂ) *
      (-Complex.I)
  else 0

/-- P0082 p. 370 display (40): the smoothed square wave, the average of `(-1)^{⌊t⌋}` over
`y - Δ ≤ t ≤ y + Δ`. -/
noncomputable def s5AvgWave_dup (Δ y : ℝ) : ℂ :=
  ((1 / (2 * Δ) : ℝ) : ℂ) * ∫ t in (y - Δ)..(y + Δ), (-1 : ℂ) ^ ⌊t⌋

/-- Display (40), p. 370, continuity of the smoothed square wave, proved. The map
`y ↦ (1/(2Δ)) ∫_{y-Δ}^{y+Δ} (-1)^{⌊t⌋} dt` is continuous: it is a difference of two values of a
primitive of a bounded measurable function. -/
theorem s5_07c_continuous_dup (Δ : ℝ) (hΔ₀ : 0 < Δ) : Continuous (s5AvgWave_dup Δ) := by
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
  have heq : s5AvgWave_dup Δ = fun y => ((1 / (2 * Δ) : ℝ) : ℂ) *
      ((∫ t in (0 : ℝ)..(y + Δ), g t) - ∫ t in (0 : ℝ)..(y - Δ), g t) := by
    funext y
    unfold s5AvgWave_dup
    rw [intervalIntegral.integral_interval_sub_left (hint _ _) (hint _ _)]
  rw [heq]
  exact continuous_const.mul ((hG.comp (continuous_id.add continuous_const)).sub
    (hG.comp (continuous_id.sub continuous_const)))

/-- Display (40), p. 370, the smoothed square wave has period `2`, proved:
`(-1)^{⌊t + 2⌋} = (-1)^{⌊t⌋}`, and the window moves with `y`. -/
theorem s5_07c_periodic_dup (Δ : ℝ) (hΔ₀ : 0 < Δ) : Function.Periodic (s5AvgWave_dup Δ) 2 := by
  intro y
  unfold s5AvgWave_dup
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

/-- `‖s5SqCoeff_dup Δ h‖ ≤ (2/(9Δ)) / h²`; for `h = 0` both sides vanish. -/
theorem s5_07c_coeff_le_sq_dup (Δ : ℝ) (hΔ₀ : 0 < Δ) (h : ℤ) :
    ‖s5SqCoeff_dup Δ h‖ ≤ 2 / (9 * Δ) * (1 / (h : ℝ) ^ 2) := by
  have hpi := Real.pi_gt_three
  unfold s5SqCoeff_dup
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

/-- The coefficients `s5SqCoeff_dup Δ` are absolutely summable. -/
theorem s5_07c_summable_dup (Δ : ℝ) (hΔ₀ : 0 < Δ) : Summable (s5SqCoeff_dup Δ) := by
  apply Summable.of_norm_bounded _ (s5_07c_coeff_le_sq_dup Δ hΔ₀)
  exact (Real.summable_one_div_int_pow.mpr (by norm_num)).mul_left _


end LeanLab.ExceptionalSet.U1539
