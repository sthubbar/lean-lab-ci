import LeanLab.ExceptionalSet.SPLIT_s5_S5_07c_fourier
import LeanLab.ExceptionalSet.SPLIT_s5_S5_17c_smoothed_series

/-!
Brudern and Perelli 1998, page 370, display 40.
The smoothed square wave, its coefficients and its finite truncation.
https://doi.org/10.5802/aif.1621
AI wrote the Lean code. Goldbach is open.
-/

namespace LeanLab.ExceptionalSet.Task736

open Filter Topology
open LeanLab.ExceptionalSet.U1539

/-- The original smoothed wave has the Fourier coefficients computed in S5-17c. -/
theorem s5_07c_coeff_exact : type_of% @leaf_s5_07c_coeff :=
  w2_07c_coeff

/-- The original smoothed wave equals its absolutely convergent Fourier series. -/
theorem s5_07b_fourier_hasSum_exact (Δ : ℝ) (hΔ₀ : 0 < Δ) (hΔ₁ : Δ ≤ 1 / 4) (y : ℝ) :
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
    rw [fourierCoeff_eq_intervalIntegral f n 0, zero_add, ← s5_07c_coeff_exact Δ hΔ₀ hΔ₁ n,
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

/-- The signed floor indicator has the stated finite Fourier approximation. -/
theorem s5_07_square_wave_truncation_exact (Δ : ℝ) (hΔ₀ : 0 < Δ) (hΔ₁ : Δ ≤ 1 / 4)
    (H : ℤ) (hH : 1 ≤ H) :
    ∃ b : ℤ → ℂ, (∀ h : ℤ, ‖b h‖ ≤ 2 / (|(h : ℝ)| + 1)) ∧ ∀ y : ℝ,
      ‖(-1 : ℂ) ^ ⌊y⌋ - ∑ h ∈ Finset.Icc (-H) H, b h * eC (h / 2 * y)‖
          ≤ 2 + 1 / (H * Δ) ∧
        (Δ ≤ Int.fract y → Int.fract y ≤ 1 - Δ →
          ‖(-1 : ℂ) ^ ⌊y⌋ - ∑ h ∈ Finset.Icc (-H) H, b h * eC (h / 2 * y)‖
            ≤ 1 / (H * Δ)) := by
  refine ⟨s5SqCoeff Δ, s5_07b_coeff_le Δ hΔ₀, fun y => ?_⟩
  set I := Finset.Icc (-H) H with hI
  set f : ℤ → ℂ := fun h => s5SqCoeff Δ h * eC (h / 2 * y) with hf
  have hsum := s5_07b_fourier_hasSum_exact Δ hΔ₀ hΔ₁ y
  have htail : ‖s5AvgWave Δ y - ∑ h ∈ I, f h‖ ≤ 1 / (H * Δ) := by
    have ht : Tendsto (fun t : Finset ℤ => ∑ h ∈ t, f h) atTop (𝓝 (s5AvgWave Δ y)) := hsum
    have ht2 : Tendsto (fun t : Finset ℤ => ‖∑ h ∈ t, f h - ∑ h ∈ I, f h‖) atTop
        (𝓝 ‖s5AvgWave Δ y - ∑ h ∈ I, f h‖) := (ht.sub_const _).norm
    apply le_of_tendsto ht2
    filter_upwards [eventually_ge_atTop I] with t hIt
    rw [← Finset.sum_sdiff hIt, add_sub_cancel_right]
    refine (norm_sum_le _ _).trans ?_
    have hle : ∀ h ∈ t \ I, ‖f h‖ ≤ ‖s5SqCoeff Δ h‖ := by
      intro h _
      rw [hf]; simp only
      rw [norm_mul, norm_eC, mul_one]
    refine (Finset.sum_le_sum hle).trans ?_
    apply s5_07b_tail Δ hΔ₀ H hH
    intro h hh
    rw [Finset.mem_sdiff, hI, Finset.mem_Icc, not_and_or, not_le, not_le] at hh
    rcases hh.2 with h1 | h1
    · exact lt_abs.mpr (Or.inr (by omega))
    · exact lt_abs.mpr (Or.inl h1)
  have hpos : 0 ≤ 1 / (H * Δ) := by
    have : (0 : ℝ) < H := by exact_mod_cast hH
    positivity
  have hsplit : (-1 : ℂ) ^ ⌊y⌋ - ∑ h ∈ I, f h
      = ((-1 : ℂ) ^ ⌊y⌋ - s5AvgWave Δ y) + (s5AvgWave Δ y - ∑ h ∈ I, f h) := by ring
  have hw : ‖(-1 : ℂ) ^ ⌊y⌋‖ = 1 := by rw [norm_zpow, norm_neg, norm_one, one_zpow]
  refine ⟨?_, fun h1 h2 => ?_⟩
  · rw [hsplit]
    refine (norm_add_le _ _).trans ?_
    have := norm_sub_le ((-1 : ℂ) ^ ⌊y⌋) (s5AvgWave Δ y)
    have := s5_07b_avg_norm_le Δ y hΔ₀
    linarith
  · rw [← s5_07b_avg_eq_wave Δ y hΔ₀ h1 h2]
    exact htail

end LeanLab.ExceptionalSet.Task736
