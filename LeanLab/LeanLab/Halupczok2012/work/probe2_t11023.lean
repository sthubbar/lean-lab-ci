import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Log.Basic

open Real

example (x : ℝ) (hx : 1 ≤ x) : x ^ (0.971:ℝ) ≤ x := by
  have h := Real.rpow_le_rpow_of_exponent_le (x := x) (y := 1) (z := (0.971:ℝ)) hx (by norm_num)
  simpa using h

example (x : ℝ) (hx : 1 ≤ x) (hy : x ≤ 2 * x) : x ^ (0.971:ℝ) ≤ (2 * x) ^ (0.971:ℝ) :=
  Real.rpow_le_rpow (by positivity) hy (by positivity)

example (x : ℝ) (hx : 0 ≤ x) : (2 * x) ^ (0.971:ℝ) = 2 ^ (0.971:ℝ) * x ^ (0.971:ℝ) := by
  rw [Real.mul_rpow (by norm_num) hx]

example (x y : ℝ) (hx : 0 < x) (h : x ≤ y) : Real.log x ≤ Real.log y := Real.log_le_log hx h

example (x : ℝ) (hx : 2 ≤ x) : (0:ℝ) < Real.log x := Real.log_pos (by linarith)

example (k : ℕ) (u h : ℝ) (hkh : (k:ℝ) ≤ u + h) : k ≤ ⌈u + h⌉₊ := by
  exact Nat.le_ceil.trans (by exact_mod_cast hkh)

example (x : ℝ) (hx : 1 ≤ x) : (2:ℝ) ^ (0.971:ℝ) ≤ 2 := by
  have h := Real.rpow_le_rpow_of_exponent_le (x := 2) (y := (0.971:ℝ)) (z := 1) (by norm_num : (1:ℝ) ≤ 2) (by norm_num)
  simpa using h
