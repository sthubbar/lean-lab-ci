import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Log.Basic

open Real

#check @Real.rpow_le_rpow_of_exponent_le
#check @Real.rpow_le_rpow
#check @Real.mul_rpow
#check @Real.log_le_log
#check @Real.log_pos
#check @Real.rpow_pos_of_pos
#check @Nat.le_ceil
#check @Finset.card_le_card
#check @Real.rpow_lt_rpow_of_exponent_lt
example (x : ℝ) (hx : 1 ≤ x) : x ^ (0.971:ℝ) ≤ x ^ (1:ℝ) := by
  exact Real.rpow_le_rpow_of_exponent_le hx (by norm_num)
example (x : ℝ) (hx : 1 ≤ x) : x ^ (0.971:ℝ) ≤ x := by
  have := Real.rpow_le_rpow_of_exponent_le (a := x) (b := (0.971:ℝ)) (c := 1) hx (by norm_num)
  simpa using this
