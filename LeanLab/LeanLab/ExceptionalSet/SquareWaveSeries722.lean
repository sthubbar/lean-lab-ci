import LeanLab.ExceptionalSet.TrapezoidSeries722

/-!
P0082 page 370 display 40. Subtract adjacent rescaled trapezoids to obtain
an absolutely convergent Fourier series for a smoothed parity square wave.
The coefficients satisfy both inverse frequency and inverse square bounds.
AI wrote this Lean code. Binary Goldbach is open.
-/

namespace LeanLab.ExceptionalSet.Task722

open LeanLab.ExceptionalSet.U1539 (eC hcheck norm_eC)
open LeanLab.ExceptionalSet.DQLemma9 (trapL9)
open LeanLab.ExceptionalSet.Prep1121Trapezoid

/-- P0082 page 370 display 40. The smoothed parity square wave has an
absolutely convergent Fourier series with the required two coefficient bounds. -/
theorem square_wave_series :
    ∃ C : ℝ, 0 < C ∧ ∀ Δ : ℝ, 0 < Δ → Δ ≤ 1 / 4 →
      ∃ c : ℤ → ℂ,
        (∀ h : ℤ, ‖c h‖ ≤ C * (if h = 0 then 1 else
          min (1 / |(h : ℝ)|) (1 / (Δ * (h : ℝ) ^ 2)))) ∧
        ∀ x : ℝ, ∃ T : ℂ,
          (Δ ≤ Int.fract x → Int.fract x ≤ 1 - Δ → T = (-1 : ℂ) ^ ⌊x⌋) ∧
          HasSum (fun h : ℤ => c h * eC ((h : ℝ) / 2 * x)) T := by
  refine ⟨2, by norm_num, fun Δ hΔ hΔ4 => ?_⟩
  have hΔ2 : 0 < 2 * Δ := by positivity
  have hΔ21 : 2 * Δ < 1 := by linarith
  let a : ℤ → ℂ := fun h => hcheck (fun t => (trapL9 (2 * Δ) t : ℂ)) h
  refine ⟨fun h => a h * (1 - eC (-(h : ℝ) / 2)), ?_, fun x => ?_⟩
  · intro h
    have hfactor : ‖(1 : ℂ) - eC (-(h : ℝ) / 2)‖ ≤ 2 := by
      calc _ ≤ ‖(1 : ℂ)‖ + ‖eC (-(h : ℝ) / 2)‖ := norm_sub_le _ _
        _ = 2 := by rw [norm_eC]; norm_num
    rw [norm_mul]
    split_ifs with hh
    · subst h
      simp [eC]
    · have hh0 : (h : ℝ) ≠ 0 := by exact_mod_cast hh
      have habs : 0 < |(h : ℝ)| := abs_pos.mpr hh0
      have hd : 0 < Δ * (h : ℝ) ^ 2 := by positivity
      have hinv := trapezoid_coeff_inv (2 * Δ) hΔ2 hΔ21 h hh
      have hsq := (trapezoid_coeff_split (2 * Δ) hΔ2 hΔ21 h).2 hh
      change ‖a h‖ ≤ _ at hinv hsq
      rw [mul_min_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 2)]
      apply le_min
      · calc ‖a h‖ * ‖(1 : ℂ) - eC (-(h : ℝ) / 2)‖
            ≤ 1 / (Real.pi * |(h : ℝ)|) * 2 :=
              mul_le_mul hinv hfactor (norm_nonneg _) (by positivity)
          _ ≤ 2 * (1 / |(h : ℝ)|) := by
            have hpi : (1 : ℝ) ≤ Real.pi := le_trans (by norm_num) Real.pi_gt_three.le
            have hle : 1 / (Real.pi * |(h : ℝ)|) ≤ 1 / |(h : ℝ)| := by
              apply one_div_le_one_div_of_le habs
              nlinarith
            linarith
      · calc ‖a h‖ * ‖(1 : ℂ) - eC (-(h : ℝ) / 2)‖
            ≤ (41 / 100 / (2 * Δ * (h : ℝ) ^ 2)) * 2 :=
              mul_le_mul hsq hfactor (norm_nonneg _) (by positivity)
          _ ≤ 2 * (1 / (Δ * (h : ℝ) ^ 2)) := by
            have hle : (41 / 100 : ℝ) / (2 * Δ * (h : ℝ) ^ 2) ≤
                1 / (Δ * (h : ℝ) ^ 2) := by
              rw [div_le_div_iff₀ (by positivity) hd]
              nlinarith
            linarith
  · refine ⟨(trapL9 (2 * Δ) (x / 2) : ℂ) - (trapL9 (2 * Δ) ((x - 1) / 2) : ℂ), ?_, ?_⟩
    · intro hx0 hx1
      rw [trapezoid_parity_profile Δ hΔ hΔ4 x hx0 hx1,
        trapezoid_parity_profile Δ hΔ hΔ4 (x - 1) (by simpa using hx0) (by simpa using hx1),
        neg_one_zpow_eq_ite]
      simp only [Int.floor_sub_one, Int.even_sub_one]
      split_ifs <;> norm_num
    · have hsum := (trapezoid_series_split (2 * Δ) hΔ2 hΔ21 (x / 2)).sub
        (trapezoid_series_split (2 * Δ) hΔ2 hΔ21 ((x - 1) / 2))
      apply hsum.congr_fun
      intro h
      symm
      change a h * eC (h * (x / 2)) - a h * eC (h * ((x - 1) / 2)) = _
      rw [show (h : ℝ) * (x / 2) = (h : ℝ) / 2 * x by ring,
        show (h : ℝ) * ((x - 1) / 2) = (h : ℝ) / 2 * x + (-(h : ℝ) / 2) by ring,
        DQLemma9.eC_add_l9]
      ring

end LeanLab.ExceptionalSet.Task722

#print axioms LeanLab.ExceptionalSet.Task722.square_wave_series
