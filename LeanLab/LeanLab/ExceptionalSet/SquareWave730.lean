import LeanLab.ExceptionalSet.SPLIT_leaf_square_wave_trig_approx
import LeanLab.ExceptionalSet.SPLIT_s5_S5_07e_chain
import LeanLab.ExceptionalSet.SPLIT_feed1122_parity_removal_core

/-!
The signed square wave estimates used in P0082 page 370 display 40.
The same averaged wave gives both the convergent series and its finite truncation.
AI wrote the Lean code. Binary Goldbach is open.
-/

namespace LeanLab.ExceptionalSet.U1539

open Finset

private lemma square_wave_coeff_le (Δ : ℝ) (hΔ : 0 < Δ) (h : ℤ) :
    ‖s5SqCoeff Δ h‖ ≤ 2 * sqW Δ h := by
  by_cases hh : h = 0
  · norm_num [hh, sqW, s5SqCoeff]
  have hcast : (h : ℝ) ≠ 0 := by exact_mod_cast hh
  rw [sqW, ite_eq_right hh, mul_min_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 2)]
  apply le_min
  · rw [mul_one_div]
    exact (s5_07b_coeff_le Δ hΔ h).trans
      (div_le_div_of_nonneg_left (by norm_num) (abs_pos.mpr hcast) (by linarith))
  · rw [mul_one_div]
    refine (s5_07c_coeff_le_sq Δ hΔ h).trans ?_
    rw [mul_one_div, div_div]
    exact div_le_div_of_nonneg_left (by norm_num) (by positivity)
      (by nlinarith [mul_nonneg hΔ.le (sq_nonneg (h : ℝ))])

/-- The averaged signed wave has the Fourier weights and exact off ramp values
used in P0082 page 370 display 40. -/
theorem smoothed_square_wave_series :
    ∃ C : ℝ, 0 < C ∧ ∀ Δ : ℝ, 0 < Δ → Δ ≤ 1 / 4 →
      ∃ c : ℤ → ℂ, (∀ h : ℤ, ‖c h‖ ≤ C * sqW Δ h) ∧
        ∀ x : ℝ, ∃ T : ℂ,
          (Δ ≤ Int.fract x → Int.fract x ≤ 1 - Δ → T = (-1 : ℂ) ^ ⌊x⌋) ∧
          HasSum (fun h : ℤ => c h * eC ((h : ℝ) / 2 * x)) T := by
  refine ⟨2, by norm_num, fun Δ hΔ hΔ4 => ⟨s5SqCoeff Δ, square_wave_coeff_le Δ hΔ, fun x => ?_⟩⟩
  exact ⟨s5AvgWave Δ x, s5_07b_avg_eq_wave Δ x hΔ, s5_07e_fourier_hasSum Δ hΔ hΔ4 x⟩

/-- The finite signed square wave polynomial in P0082 page 370 display 40
has logarithmic coefficient mass and an inverse frequency off ramp error. -/
theorem square_wave_trig_approx :
    ∃ A : ℝ, 0 < A ∧ ∀ Δ : ℝ, 0 < Δ → Δ ≤ 1 / 4 → ∀ H : ℕ, 1 ≤ H →
      ∃ c : ℤ → ℂ, (∑ h ∈ Finset.Icc (-(H : ℤ)) H, ‖c h‖) ≤ A * (1 + Real.log (1 / Δ)) ∧
        ∀ x : ℝ, Δ ≤ Int.fract x → Int.fract x ≤ 1 - Δ →
          ‖(-1 : ℂ) ^ ⌊x⌋ - ∑ h ∈ Finset.Icc (-(H : ℤ)) H, c h * eC ((h : ℝ) / 2 * x)‖
            ≤ A / (Δ * H) := by
  obtain ⟨C, hC, hCsum⟩ := leaf_square_wave_weight_sums
  refine ⟨2 * C, by positivity, fun Δ hΔ hΔ4 H hH => ?_⟩
  obtain ⟨hfinite, htail⟩ := hCsum Δ hΔ hΔ4 H hH
  refine ⟨s5SqCoeff Δ, ?_, fun x hx₁ hx₂ => ?_⟩
  · calc
      _ ≤ ∑ h ∈ Icc (-(H : ℤ)) H, 2 * sqW Δ h := sum_le_sum fun h _ => square_wave_coeff_le Δ hΔ h
      _ = 2 * ∑ h ∈ Icc (-(H : ℤ)) H, sqW Δ h := (mul_sum ..).symm
      _ ≤ 2 * (C * (1 + Real.log (1 / Δ))) := mul_le_mul_of_nonneg_left hfinite (by norm_num)
      _ = _ := (mul_assoc ..).symm
  rw [← s5_07b_avg_eq_wave Δ x hΔ hx₁ hx₂]
  refine norm_sub_partial_le_of_hasSum_sw (s5_07e_fourier_hasSum Δ hΔ hΔ4 x) _ _ fun S hS => ?_
  simp only [norm_mul, Feed1122ParityCore.eC_norm, mul_one]
  calc
    _ ≤ ∑ h ∈ S, 2 * sqW Δ h := sum_le_sum fun h _ => square_wave_coeff_le Δ hΔ h
    _ = 2 * ∑ h ∈ S, sqW Δ h := (mul_sum ..).symm
    _ ≤ 2 * (C / (Δ * H)) := mul_le_mul_of_nonneg_left (htail S hS) (by norm_num)
    _ = _ := (mul_div_assoc ..).symm

end LeanLab.ExceptionalSet.U1539

#print axioms LeanLab.ExceptionalSet.U1539.smoothed_square_wave_series
#print axioms LeanLab.ExceptionalSet.U1539.square_wave_trig_approx
