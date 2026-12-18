import Mathlib

open Real

#check @Real.rpow_pos_of_pos
#check @Real.log_exp
#check @Real.log_lt_log
example (q : ℕ) (χ : DirichletCharacter ℂ q) : χ.conductor ∣ q := by
  exact?
example (q : ℕ) (χ : DirichletCharacter ℂ q) : χ.conductor ≤ q := by
  exact?
example (x : ℝ) (hx : (3:ℝ) ≤ x) : (1:ℝ) ≤ log x := by
  sorry
example (x : ℝ) (hx : (1:ℝ) ≤ x) (u v : ℝ) (h : u ≤ v) : x ^ u ≤ x ^ v := by
  exact Real.rpow_le_rpow_left_iff (by omega) |>.mpr h
example (a b : ℝ) (ha : 0 < a) (hc : 1 ≤ c) (h : a ≤ b) : a / c ≤ b := by
  sorry
