import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Log.Basic

open Real

-- sanity: norm_num must NOT prove False
-- example : False := by norm_num

example (x : ℝ) (hx : 1 ≤ x) : x ^ (0.971:ℝ) ≤ x :=
  Real.rpow_le_rpow_of_exponent_le (x := x) (y := (0.971:ℝ)) (z := (1:ℝ)) hx (by norm_num)

example : (2:ℝ) ^ (0.971:ℝ) ≤ 2 :=
  Real.rpow_le_rpow_of_exponent_le (x := 2) (y := (0.971:ℝ)) (z := (1:ℝ)) (by norm_num) (by norm_num)
