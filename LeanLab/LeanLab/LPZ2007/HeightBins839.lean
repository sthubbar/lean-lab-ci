/-
Pintz 2018 pages 30 and 31, displays 9.10 to 9.12.
AI wrote the Lean code. Binary Goldbach is open.
-/
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecificLimits.Basic

namespace LeanLab.LPZ2007

/-- The geometric height bins have uniformly bounded total weight whenever
the exponent stays below a fixed negative number. -/
theorem eq25_height_bin_weights839 (J : Finset ℕ) {a b : ℝ} (ha : a ≤ b) (hb : b < 0) :
    (∑ j ∈ J, ((2 : ℝ) ^ (j + 1) - 1) ^ a) ≤ (1 - (2 : ℝ) ^ b)⁻¹ := by
  let q := (2 : ℝ) ^ b
  have hq0 : 0 ≤ q := Real.rpow_nonneg (by norm_num) _
  have hq1 : q < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) hb
  have hterm (j : ℕ) : ((2 : ℝ) ^ (j + 1) - 1) ^ a ≤ q ^ j := by
    have hpow : 1 ≤ (2 : ℝ) ^ j := one_le_pow₀ (by norm_num)
    have hbase : (2 : ℝ) ^ j ≤ (2 : ℝ) ^ (j + 1) - 1 := by
      rw [pow_succ]
      linarith
    calc
      _ ≤ ((2 : ℝ) ^ (j + 1) - 1) ^ b := Real.rpow_le_rpow_of_exponent_le (hpow.trans hbase) ha
      _ ≤ ((2 : ℝ) ^ j) ^ b := Real.rpow_le_rpow_of_nonpos (by positivity) hbase hb.le
      _ = q ^ j := by
        rw [← Real.rpow_natCast_mul (by norm_num), mul_comm, Real.rpow_mul (by norm_num)]
        exact Real.rpow_natCast _ _
  calc
    _ ≤ ∑ j ∈ J, q ^ j := Finset.sum_le_sum fun j _ => hterm j
    _ ≤ ∑' j : ℕ, q ^ j := (summable_geometric_of_lt_one hq0 hq1).sum_le_tsum J (fun j _ => pow_nonneg hq0 j)
    _ = _ := tsum_geometric_of_lt_one hq0 hq1

end LeanLab.LPZ2007
