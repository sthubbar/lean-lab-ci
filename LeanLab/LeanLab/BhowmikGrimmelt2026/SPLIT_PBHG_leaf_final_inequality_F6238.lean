/-
Counterexample file for `leaf_final_inequality_F6238` of `DecompF6238.lean`, job PBHG, W11000.
The leaf statement is false: with `X = 1`, `Θ = 1/2`, `ρ = 1/2`, `β = 100` the left side is
`2 * (1 + 200 π)` and the right side is `160`. So the leaf cannot be proved as stated.
AI wrote the Lean code. Goldbach is open.
-/
import Mathlib

namespace LeanLab.BhowmikGrimmelt2026

theorem not_leaf_final_inequality_F6238 :
    ¬ (∀ {Θ : ℝ}, 1 / 2 ≤ Θ → ∀ {X : ℕ}, 1 ≤ X → ∀ {ρ : ℂ}, 0 < ρ.re → ρ.re ≤ Θ →
      ∀ {β : ℝ}, 1 ≤ |β| * (X : ℝ) →
      (X : ℝ) ^ ρ.re / ‖ρ‖ + (X : ℝ) * ((X : ℝ) ^ ρ.re / ‖ρ‖ * (2 * Real.pi * |β|)) ≤
        8 * (X : ℝ) ^ Θ / ‖ρ‖ * Real.sqrt (|β| * (X : ℝ))) := by
  intro h
  have key := @h (1 / 2) le_rfl 1 le_rfl ((1 / 2 : ℝ) : ℂ) (by simp) (by simp) 100
    (by norm_num)
  have hn : ‖(((1 / 2 : ℝ)) : ℂ)‖ = 1 / 2 := by
    rw [Complex.norm_real]; norm_num
  simp only [Nat.cast_one, Real.one_rpow, one_mul, mul_one, hn, Complex.ofReal_re] at key
  have hs : Real.sqrt (|(100 : ℝ)|) = 10 := by
    rw [abs_of_pos (by norm_num : (0:ℝ) < 100)]
    rw [show (100 : ℝ) = 10 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  rw [hs, abs_of_pos (by norm_num : (0:ℝ) < 100)] at key
  have hpi := Real.pi_gt_three
  nlinarith

end LeanLab.BhowmikGrimmelt2026
