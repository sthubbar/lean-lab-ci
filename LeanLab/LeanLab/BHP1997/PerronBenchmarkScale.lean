/-
P0069 page 52, the reference window in displays 5.19 and 5.20.
AI wrote the Lean code. Goldbach is open.
-/
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace LeanLab.BHP1997

open Filter

/-- P0069 page 52. At the reference window z0, every constant multiple of
the relative width is eventually smaller than every fixed logarithmic saving.
This compares the error scales from a long prefix and from the reference window. -/
theorem perron_benchmark_smaller_than_log_powers (A C : ℝ) (hC : 0 < C) :
    ∀ᶠ L : ℝ in atTop, C * (1 / Real.exp (L ^ (1 / 3 : ℝ)) ^ 2) < L ^ (-A) := by
  have hh := (isLittleO_rpow_exp_pos_mul_atTop (3 * A) (by norm_num : (0 : ℝ) < 2)).def
    (show 0 < (2 * C)⁻¹ by positivity)
  have ht : Tendsto (fun L : ℝ => L ^ (1 / 3 : ℝ)) atTop atTop :=
    tendsto_rpow_atTop (by norm_num)
  filter_upwards [ht.eventually hh, eventually_ge_atTop (1 : ℝ)] with L hsmall hL
  have hL0 : 0 < L := zero_lt_one.trans_le hL
  have hpow : (L ^ (1 / 3 : ℝ)) ^ (3 * A) = L ^ A := by
    rw [← Real.rpow_mul hL0.le]
    congr 1
    ring
  have hLA : 0 < L ^ A := Real.rpow_pos_of_pos hL0 _
  have hexp : Real.exp (2 * L ^ (1 / 3 : ℝ)) = Real.exp (L ^ (1 / 3 : ℝ)) ^ 2 := by
    rw [two_mul, Real.exp_add, pow_two]
  have hb : L ^ A ≤ (2 * C)⁻¹ * Real.exp (L ^ (1 / 3 : ℝ)) ^ 2 := by
    change ‖(L ^ (1 / 3 : ℝ)) ^ (3 * A)‖ ≤
      (2 * C)⁻¹ * ‖Real.exp (2 * L ^ (1 / 3 : ℝ))‖ at hsmall
    rwa [Real.norm_eq_abs, Real.norm_eq_abs, hpow, abs_of_pos hLA,
      abs_of_pos (Real.exp_pos _), hexp] at hsmall
  have hc : C * L ^ A < Real.exp (L ^ (1 / 3 : ℝ)) ^ 2 := by
    calc
      _ < (2 * C) * L ^ A := mul_lt_mul_of_pos_right (by linarith) hLA
      _ ≤ (2 * C) * ((2 * C)⁻¹ * Real.exp (L ^ (1 / 3 : ℝ)) ^ 2) :=
        mul_le_mul_of_nonneg_left hb (by positivity)
      _ = _ := by field_simp
  rw [Real.rpow_neg hL0.le, ← one_div, mul_one_div]
  exact (div_lt_div_iff₀ (by positivity) hLA).mpr (by simpa only [one_mul] using hc)

end LeanLab.BHP1997
