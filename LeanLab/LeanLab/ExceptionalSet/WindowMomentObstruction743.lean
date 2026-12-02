import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic

/-!
P0029 page 13 display 3.8 controls the squared errors. The window moment
leaves ask for separate bounds on the expansion of that square.
This finite example tests the inference from the squared error alone.
AI wrote this Lean code. Binary Goldbach is open.
-/

namespace LeanLab.ExceptionalSet.BG2026

open Finset

/-- At the admissible exponent eleven fourths the squared errors of two constant
arrays have exactly the permitted size. For any C their separate square and
correlation terms exceed C times that size at some arbitrarily large scale. -/
theorem window_cross_moment_obstruction (C : ℝ) (k₀ : ℕ) :
    ∃ k : ℕ, k₀ ≤ k ∧ 0 < k ∧
      let X := k ^ 8
      let m := (k : ℝ) ^ 8
      let d := (k : ℝ) ^ 7
      let B := (X : ℝ) ^ (11 / 4 : ℝ)
      0 ≤ m - d ∧
      (∑ _i ∈ range X, ((m + d) - m) ^ 2) = B ∧
      (∑ _i ∈ range X, ((m - d) - m) ^ 2) = B ∧
      C * B < ∑ _i ∈ range X, ((m + d) ^ 2 - m ^ 2) ∧
      C * B < ∑ _i ∈ range X, (m ^ 2 - m * (m - d)) := by
  obtain ⟨k, hk⟩ := exists_nat_gt (max C (k₀ : ℝ))
  have hC : C < k := (le_max_left _ _).trans_lt hk
  have hk₀ : (k₀ : ℝ) < k := (le_max_right _ _).trans_lt hk
  have hpos : (0 : ℝ) < k := (Nat.cast_nonneg k₀).trans_lt hk₀
  refine ⟨k, by exact_mod_cast hk₀.le, by exact_mod_cast hpos, ?_⟩
  dsimp only
  push_cast
  have hpow : ((k : ℝ) ^ 8) ^ (11 / 4 : ℝ) = (k : ℝ) ^ 22 := by
    rw [← Real.rpow_natCast_mul (Nat.cast_nonneg k) 8]
    norm_num
  rw [hpow]
  simp only [sum_const, card_range, nsmul_eq_mul, Nat.cast_pow]
  have hk1 : (1 : ℝ) ≤ k := by
    have : 0 < k := by exact_mod_cast hpos
    exact_mod_cast this
  have hlarge := mul_lt_mul_of_pos_right hC (pow_pos hpos 22)
  constructor
  · apply sub_nonneg.mpr
    calc (k : ℝ) ^ 7 = (k : ℝ) ^ 7 * 1 := by ring
         _ ≤ (k : ℝ) ^ 7 * k := mul_le_mul_of_nonneg_left hk1 (pow_nonneg hpos.le 7)
         _ = _ := by ring
  constructor
  · ring
  constructor
  · ring
  constructor
  · nlinarith only [hlarge, pow_nonneg hpos.le 23, pow_nonneg hpos.le 22]
  · nlinarith only [hlarge]

end LeanLab.ExceptionalSet.BG2026
