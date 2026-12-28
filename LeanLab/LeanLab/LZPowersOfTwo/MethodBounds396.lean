/-
P0079 page 6, a negative coefficient check for the available sieve route.
AI wrote this Lean code. Goldbach is open.
-/
import LeanLab.LZPowersOfTwo.Statements

open Real Filter
namespace LeanLab.LZPowersOfTwo

/-- P0079 page 6, the calibration C equals twice B times one plus A.
The coefficient 16 is already too large to recover the printed C by this
calibration. PNTPort MontgomeryTwin gives the still larger asymptotic
Bombieri Davenport coefficient 16 divided by the twin-prime constant.
This theorem is the exact rational coefficient comparison alone. -/
theorem montgomery_constant_gap396 :
    bigC < 2 * (16 : ℝ) * (1 + 0.2792521041) := by
  norm_num [bigC]

/-- P0079 page 11, displays 38 and 39. Even omitting the logarithms, the
exceptional measure bound times the trivial fourth power has too large an exponent. -/
theorem algebraic_minor_pointwise_loss {δ : ℝ} (hδ : δ < 2 / 3 - 1 / 10 ^ 20) :
    Tendsto (fun X : ℝ => X ^ (10 / 3 - 1 / 10 ^ 20 : ℝ) / X ^ (8 / 3 + δ))
      atTop atTop := by
  have hg : 0 < (10 / 3 - 1 / 10 ^ 20 : ℝ) - (8 / 3 + δ) := by linarith
  apply (tendsto_rpow_atTop hg).congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with X hX
  rw [Real.rpow_sub hX]

end LeanLab.LZPowersOfTwo
