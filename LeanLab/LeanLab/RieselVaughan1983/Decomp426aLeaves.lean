import Mathlib.NumberTheory.Chebyshev
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
Row-level leaves split out from Decomp426a.schoenfeld_relative_rows.
Each theorem records one row of Schoenfeld 1976 page 358, Table 1, epsilon column,
preserving the four-way split and Chebyshev.psi_le attempts from task10831.
AI wrote the Lean code. Binary Goldbach is OPEN.
-/

open Real Chebyshev

namespace LeanLab.RieselVaughan1983.Task426

/-- LEAF: Schoenfeld 1976 page 358, Table 1, epsilon column, row 1 at b = 18.42, u = 20. -/
theorem schoenfeld_relative_row_1 (t : ℝ) (ht : 0 < t)
    (hb : (921 / 50 : ℝ) ≤ log t) (hu : log t ≤ 20) :
    |psi t - t| < (11976 / 10000000 : ℝ) * t := by
  -- Row 1: 921/50 <= log t <= 20, need |psi t - t| < 11976/10000000 * t.
  -- Mathlib's strongest upper bound Chebyshev.psi_le gives
  --   psi t <= log 4 * t + 2 * sqrt t * log t
  -- which at t >= exp(921/50) is roughly psi t <= 1.387 t. The lower side is
  -- the blocker: no Mathlib lemma bounds psi t from below at all (Mathlib
  -- NumberTheory/Chebyshev.lean contains no lower estimate for psi or theta),
  -- so the two-sided goal |psi t - t| < 0.0012 t cannot even be started.
  -- exact? on this exact goal reports no solution.
  have h1 : (1 : ℝ) ≤ t := by
    have hexp : exp (921 / 50 : ℝ) ≤ t := (le_log_iff_exp_le ht).mp hb
    have hge : (1 : ℝ) ≤ exp (921 / 50 : ℝ) := one_le_exp (by norm_num)
    linarith
  have hub := psi_le h1
  sorry

/-- LEAF: Schoenfeld 1976 page 358, Table 1, epsilon column, row 2 at b = 20, u = 35. -/
theorem schoenfeld_relative_row_2 (t : ℝ) (ht : 0 < t)
    (hb : (20 : ℝ) ≤ log t) (hu : log t ≤ 35) :
    |psi t - t| < (65759 / 100000000 : ℝ) * t := by
  -- Row 2: 20 <= log t <= 35, need |psi t - t| < 65759/100000000 * t.
  -- Same shape: psi_le gives only a one-sided bound of relative size 1.386;
  -- no lower bound and no explicit-formula error term exists in Mathlib.
  have h1 : (1 : ℝ) ≤ t := by
    have hexp : exp (20 : ℝ) ≤ t := (le_log_iff_exp_le ht).mp hb
    have hge : (1 : ℝ) ≤ exp (20 : ℝ) := one_le_exp (by norm_num)
    linarith
  have hub := psi_le h1
  sorry

/-- LEAF: Schoenfeld 1976 page 358, Table 1, epsilon column, row 3 at b = 35, u = 1000. -/
theorem schoenfeld_relative_row_3 (t : ℝ) (ht : 0 < t)
    (hb : (35 : ℝ) ≤ log t) (hu : log t ≤ 1000) :
    |psi t - t| < (18314 / 1000000000 : ℝ) * t := by
  -- Row 3: 35 <= log t <= 1000, need |psi t - t| < 18314/1000000000 * t.
  have h1 : (1 : ℝ) ≤ t := by
    have hexp : exp (35 : ℝ) ≤ t := (le_log_iff_exp_le ht).mp hb
    have hge : (1 : ℝ) ≤ exp (35 : ℝ) := one_le_exp (by norm_num)
    linarith
  have hub := psi_le h1
  sorry

/-- LEAF: Schoenfeld 1976 page 358, Table 1, epsilon column, row 4 at b = 1000, u = 1950. -/
theorem schoenfeld_relative_row_4 (t : ℝ) (ht : 0 < t)
    (hb : (1000 : ℝ) ≤ log t) (hu : log t ≤ 1950) :
    |psi t - t| < (70481 / 10000000000 : ℝ) * t := by
  -- Row 4: 1000 <= log t <= 1950, need |psi t - t| < 70481/10000000000 * t.
  have h1 : (1 : ℝ) ≤ t := by
    have hexp : exp (1000 : ℝ) ≤ t := (le_log_iff_exp_le ht).mp hb
    have hge : (1 : ℝ) ≤ exp (1000 : ℝ) := one_le_exp (by norm_num)
    linarith
  have hub := psi_le h1
  sorry

end LeanLab.RieselVaughan1983.Task426
