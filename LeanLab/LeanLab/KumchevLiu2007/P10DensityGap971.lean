import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
Montgomery, Topics in Multiplicative Number Theory, page 98, displays 12.9
and 12.10. At four fifths the two exponents agree. Huxley, Inventiones
Mathematicae 15, page 164, display 1.5 gives the twelve-fifths target.
AI wrote the Lean code. Goldbach is open.
-/

namespace LeanLab.KumchevLiu2007.BlockSplit628.P10.Port971

open Filter

/-- At threshold four fifths, the fixed-modulus Montgomery power alone
eventually exceeds the P10 density envelope with any fixed log power. -/
theorem montgomery_power_exceeds_density_budget (C d : ℝ) :
    ∀ᶠ U : ℝ in atTop,
      C * Real.log U ^ d * U ^ ((12 / 5 : ℝ) * (1 - 4 / 5)) <
        U ^ (2 * (1 - 4 / 5) / (4 / 5) : ℝ) := by
  have hsmall := ((isLittleO_log_rpow_rpow_atTop (s := (1 / 50 : ℝ)) d
    (by norm_num)).const_mul_left C).bound (show (0 : ℝ) < 1 / 2 by norm_num)
  filter_upwards [hsmall, eventually_ge_atTop (1 : ℝ)] with U hsmall hU
  have hU0 : 0 < U := zero_lt_one.trans_le hU
  rw [Real.norm_of_nonneg (Real.rpow_nonneg hU0.le _)] at hsmall
  let σ : ℝ := 4 / 5
  change C * Real.log U ^ d * U ^ ((12 / 5 : ℝ) * (1 - σ)) <
    U ^ (2 * (1 - σ) / σ)
  have hdiff : (1 / 50 : ℝ) + (12 / 5) * (1 - σ) = 2 * (1 - σ) / σ := by
    norm_num [σ]
  calc
    _ ≤ ‖C * Real.log U ^ d‖ * U ^ ((12 / 5 : ℝ) * (1 - σ)) :=
      mul_le_mul_of_nonneg_right (by rw [Real.norm_eq_abs]; exact le_abs_self _)
        (Real.rpow_nonneg hU0.le _)
    _ ≤ (1 / 2 * U ^ (1 / 50 : ℝ)) * U ^ ((12 / 5 : ℝ) * (1 - σ)) :=
      mul_le_mul_of_nonneg_right hsmall (Real.rpow_nonneg hU0.le _)
    _ = 1 / 2 * U ^ (2 * (1 - σ) / σ) := by
      rw [mul_assoc, ← Real.rpow_add hU0, hdiff]
    _ < _ := by
      exact mul_lt_of_lt_one_left (Real.rpow_pos_of_pos hU0 _) (by norm_num)

end LeanLab.KumchevLiu2007.BlockSplit628.P10.Port971
