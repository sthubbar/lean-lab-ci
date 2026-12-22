import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real

namespace LeanLab.BhowmikGrimmelt2026

/-- The final inequality in the proof split of the sharp Abel estimate fails
at length sixteen, exponent one half and frequency one quarter. This concerns the triangle
bound used in the split near P0029 display 4.6, page 15. -/
theorem not_leaf_final_inequality_F6238_897 :
    ¬ (∀ {Θ : ℝ}, 1 / 2 ≤ Θ → ∀ {X : ℕ}, 1 ≤ X →
      ∀ {ρ : ℂ}, 0 < ρ.re → ρ.re ≤ Θ → ∀ {β : ℝ}, 1 ≤ |β| * (X : ℝ) →
        (X : ℝ) ^ ρ.re / ‖ρ‖ + (X : ℝ) * ((X : ℝ) ^ ρ.re / ‖ρ‖ * (2 * Real.pi * |β|)) ≤
          8 * (X : ℝ) ^ Θ / ‖ρ‖ * Real.sqrt (|β| * (X : ℝ))) := by
  intro h
  have htest := h (Θ := 1 / 2) (by norm_num) (X := 16) (by norm_num)
    (ρ := ((1 / 2 : ℝ) : ℂ)) (by norm_num) (by norm_num)
    (β := 1 / 4) (by norm_num)
  have h₁₆ : (16 : ℝ) ^ (1 / 2 : ℝ) = 4 := by
    rw [← Real.sqrt_eq_rpow, show (16 : ℝ) = 4 ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 4)]
  have h₄ : Real.sqrt 4 = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
  norm_num [Complex.norm_real, h₁₆, h₄] at htest
  linarith [Real.pi_gt_three]

end LeanLab.BhowmikGrimmelt2026
