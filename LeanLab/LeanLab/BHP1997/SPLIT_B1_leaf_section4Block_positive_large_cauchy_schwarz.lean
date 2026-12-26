/- Job B1 unit 10: proof of leaf_section4Block_positive_large_cauchy_schwarz. AI wrote the Lean code. -/
import LeanLab.BHP1997.SPLIT_leaf_section4Block_mean_value

import LeanLab.BHP1997.Decomp312aSupplyAdd

import LeanLab.BHP1997.SPLIT_LEAF_section4Block_mean_value_positive_large_n_high

namespace LeanLab.BHP1997.Decomp528a
open Classical Filter DecompC165b Decomp312c
open scoped BigOperators
open MeasureTheory

/-- The leaf as stated is false. Counterexample: f t = (max t 0)^(-1/2) on [0, 1].
Its integral is 2, while its square agrees with t⁻¹ on (0, 1], which is not interval
integrable, so the Bochner integral of the square is 0, and 2^2 ≤ 1 * 0 fails. The
missing hypothesis is integrability of f and its square, as in
`CauchySchwarzAudit561.cauchy_schwarz_of_intervalIntegrable`. -/
theorem leaf_section4Block_positive_large_cauchy_schwarz_b1_false :
    ¬ (∀ (f : ℝ → ℝ) (a b : ℝ), a ≤ b → (∀ t, 0 ≤ f t) →
      (∫ t in a..b, f t) ^ 2 ≤ (b - a) * ∫ t in a..b, f t ^ 2) := by
  intro H
  let f : ℝ → ℝ := fun t => (max t 0) ^ (-1 / 2 : ℝ)
  have hf : ∀ t, 0 ≤ f t := fun t => Real.rpow_nonneg (le_max_right _ _) _
  have hI : ∫ t in (0 : ℝ)..1, f t = 2 := by
    calc
      _ = ∫ t in (0 : ℝ)..1, t ^ (-1 / 2 : ℝ) := by
        apply intervalIntegral.integral_congr
        intro t ht
        rw [Set.uIcc_of_le (by norm_num)] at ht
        simp only [f, max_eq_left ht.1]
      _ = 2 := by
        rw [integral_rpow (Or.inl (by norm_num : (-1 : ℝ) < -1 / 2))]
        norm_num [Real.zero_rpow]
  have hI2 : ∫ t in (0 : ℝ)..1, f t ^ 2 = 0 := by
    calc
      _ = ∫ t in (0 : ℝ)..1, t⁻¹ := by
        apply intervalIntegral.integral_congr
        intro t ht
        rw [Set.uIcc_of_le (by norm_num)] at ht
        dsimp [f]
        rw [max_eq_left ht.1, ← Real.rpow_natCast, ← Real.rpow_mul ht.1]
        norm_num [Real.rpow_neg_one]
      _ = 0 := intervalIntegral.integral_undef (by
        rw [intervalIntegrable_inv_iff]
        norm_num)
  have hbad := H f 0 1 (by norm_num) hf
  rw [hI, hI2] at hbad
  norm_num at hbad

end LeanLab.BHP1997.Decomp528a
