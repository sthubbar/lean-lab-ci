/-
Pintz 2018 page 24, display 8.7.
AI wrote the Lean code. Goldbach is open.
-/
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace LeanLab.LPZ2007

open Finset Filter Real

/-- The squared endpoint errors from a square-root-height explicit formula
have total size at most the square of the major arc parameter times
the fourth power of the logarithm. -/
theorem eq25_far_endpoint_remainder839 :
    ∃ X₀ : ℝ, ∀ X : ℝ, X₀ ≤ X → ∀ P : ℝ, 0 < P → P ≤ X ^ (0.41 : ℝ) →
      let Q := X / P
      (∑ r ∈ Icc 1 ⌊P⌋₊, (r : ℝ) * (r * Q) *
        (Real.log X ^ 2 * √X / (r * Q)) ^ 2) ≤ X ^ (0.9 : ℝ) := by
  have hlim := (isLittleO_log_rpow_rpow_atTop 4
    (by norm_num : (0 : ℝ) < 0.08)).bound (by norm_num : 0 < (1 : ℝ))
  obtain ⟨Z, hZ⟩ := eventually_atTop.mp hlim
  refine ⟨max Z 2, ?_⟩
  intro X hXZ P hP hXP Q
  have hX2 : 2 ≤ X := (le_max_right _ _).trans hXZ
  have hX : 0 < X := by linarith
  have hQ : 0 < Q := div_pos hX hP
  have hlog : Real.log X ^ (4 : ℕ) ≤ X ^ (0.08 : ℝ) := by
    have h := hZ X ((le_max_left _ _).trans hXZ)
    have hlog0 := Real.log_nonneg (by linarith : 1 ≤ X)
    have hreal : Real.log X ^ (4 : ℝ) ≤ X ^ (0.08 : ℝ) := by
      simpa only [Real.norm_eq_abs, abs_of_nonneg (by positivity : 0 ≤ X ^ (0.08 : ℝ)),
        abs_of_nonneg (Real.rpow_nonneg hlog0 (4 : ℝ)), one_mul] using h
    rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast] at hreal
    exact hreal
  have heq (r : ℕ) (hr : r ∈ Icc 1 ⌊P⌋₊) :
      (r : ℝ) * (r * Q) * (Real.log X ^ 2 * √X / (r * Q)) ^ 2 =
        Real.log X ^ 4 * X / Q := by
    have hr0 : (r : ℝ) ≠ 0 := by exact_mod_cast (show r ≠ 0 by have := (mem_Icc.mp hr).1; omega)
    field_simp [hr0, hQ.ne']
    rw [Real.sq_sqrt hX.le]
  calc
    _ = (⌊P⌋₊ : ℝ) * P * Real.log X ^ 4 := by
      rw [sum_congr rfl heq, sum_const, nsmul_eq_mul, Nat.card_Icc]
      simp only [add_tsub_cancel_right]
      dsimp [Q]
      field_simp [hX.ne']
    _ ≤ P ^ 2 * Real.log X ^ 4 := by
      rw [pow_two]
      gcongr
      exact Nat.floor_le hP.le
    _ ≤ (X ^ (0.41 : ℝ)) ^ (2 : ℕ) * X ^ (0.08 : ℝ) :=
      mul_le_mul (pow_le_pow_left₀ hP.le hXP _) hlog (by positivity) (by positivity)
    _ = _ := by
      rw [← Real.rpow_mul_natCast hX.le, ← Real.rpow_add hX]
      norm_num

end LeanLab.LPZ2007
