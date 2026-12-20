import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Log.Basic

open Real

set_option pp.numericTypes true in
example (x : ℝ) (hx : 1 ≤ x) : True := by
  have h1 := Real.rpow_le_rpow_of_exponent_le (x := x) (y := (0.971:ℝ)) (z := 1) hx (by norm_num)
  have h2 := Real.rpow_le_rpow_of_exponent_le (x := x) (y := 1) (z := (0.971:ℝ)) hx (by norm_num)
  trace_state
  trivial

#check (Real.rpow_le_rpow_of_exponent_le : ∀ {x y z : ℝ}, 1 ≤ x → y ≥ z → x ^ y ≤ x ^ z)
