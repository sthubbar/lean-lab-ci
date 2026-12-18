import LeanLab.Cai2002.SPLIT_leaf_split118_wu_R2_nonprincipal

open Filter Finset Real
open scoped ComplexConjugate
noncomputable section
namespace LeanLab.Cai2002

/-- LEAF: factor the constant weight M out of the finite sum over q = 1, ..., Q. -/
theorem leaf_r2_weighted_sum_factor (Q : ℕ) (M : ℝ) :
    ∑ q ∈ Icc 1 Q, M * (1 / (q : ℝ) ^ 2) =
      M * ∑ q ∈ Icc 1 Q, (1 / (q : ℝ) ^ 2) := by
  rw [Finset.mul_sum]

/-- LEAF: for every positive integer q, the reciprocal square 1/q^2 is at most twice
the telescoping difference 1/q - 1/(q+1). -/
theorem leaf_r2_inv_sq_le_telescope (q : ℕ) (hq : 1 ≤ q) :
    1 / (q : ℝ) ^ 2 ≤ 2 * (1 / (q : ℝ) - 1 / ((q : ℝ) + 1)) := by
  have hqR : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  have hqpos : (0 : ℝ) < (q : ℝ) := by linarith
  have hq1pos : (0 : ℝ) < (q : ℝ) + 1 := by linarith
  field_simp [ne_of_gt hqpos, ne_of_gt hq1pos]
  nlinarith

/-- LEAF: the sum over q = 1, ..., Q of the telescoping difference 1/q - 1/(q+1)
equals 1 - 1/(Q+1). -/
theorem leaf_r2_telescope_sum (Q : ℕ) :
    ∑ q ∈ Icc 1 Q, (1 / (q : ℝ) - 1 / ((q : ℝ) + 1)) = 1 - 1 / ((Q : ℝ) + 1) := by
  induction Q with
  | zero => simp
  | succ Q ih =>
    rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ Q + 1), ih]
    push_cast
    have hQ : (Q : ℝ) + 1 > 0 := by positivity
    field_simp
    ring

/-- LEAF: the remainder 1/(Q+1) is nonnegative, so 1 - 1/(Q+1) is at most 1. -/
theorem leaf_r2_telescope_le_one (Q : ℕ) :
    1 - 1 / ((Q : ℝ) + 1) ≤ 1 := by
  have hnonneg : (0 : ℝ) ≤ 1 / ((Q : ℝ) + 1) := by positivity
  linarith

/-- The target estimate assembled from the four leaves: factor M out of the sum, bound
each reciprocal square by twice a telescoping difference, evaluate the telescoping sum,
and use that the remainder is at most one. -/
theorem leaf_r2_weighted_inv_sq_sum_split (Q : ℕ) (M : ℝ) (hM : 0 ≤ M) :
    ∑ q ∈ Icc 1 Q, M * (1 / (q : ℝ) ^ 2) ≤ 2 * M := by
  rw [leaf_r2_weighted_sum_factor Q M]
  have hsum : ∑ q ∈ Icc 1 Q, (1 / (q : ℝ) ^ 2) ≤ 2 := by
    calc ∑ q ∈ Icc 1 Q, (1 / (q : ℝ) ^ 2)
        ≤ ∑ q ∈ Icc 1 Q, 2 * (1 / (q : ℝ) - 1 / ((q : ℝ) + 1)) := by
          refine Finset.sum_le_sum ?_
          intro q hq
          exact leaf_r2_inv_sq_le_telescope q (Finset.mem_Icc.mp hq).1
      _ = 2 * ∑ q ∈ Icc 1 Q, (1 / (q : ℝ) - 1 / ((q : ℝ) + 1)) := by
          rw [Finset.mul_sum]
      _ = 2 * (1 - 1 / ((Q : ℝ) + 1)) := by
          rw [leaf_r2_telescope_sum Q]
      _ ≤ 2 * 1 := by
          exact mul_le_mul_of_nonneg_left (leaf_r2_telescope_le_one Q) (by norm_num)
      _ = 2 := by norm_num
  calc M * ∑ q ∈ Icc 1 Q, (1 / (q : ℝ) ^ 2) ≤ M * 2 :=
        mul_le_mul_of_nonneg_left hsum hM
    _ = 2 * M := by ring

end LeanLab.Cai2002
