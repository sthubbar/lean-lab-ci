/-
Split of the sealed OPEN leaf `LEAF_log_sum_prefix_identity` in
`LeanLab.KumchevLiu2007.SPLIT_LEAF_siegel_walfisz_subinterval`.  The statement
is kept verbatim in `LEAF_log_sum_prefix_identity_split`, proved from the
leaves below with no sorry of its own.  The leaves isolate monotonicity of the
natural ceiling, the conversion between the closed integer interval and the
half-open interval, the prefix-difference identity for finite sums over the
natural numbers, the vanishing endpoint case, and the value of the summand at
zero.  No existing declaration is changed and no new definition is added.
-/
import LeanLab.KumchevLiu2007.SPLIT_LEAF_siegel_walfisz_subinterval

namespace LeanLab.KumchevLiu2007.Task768e

open Real Complex MeasureTheory LeanLab.KumchevLiu2007 Task556a Task556d BlockSplit628
open scoped BigOperators Topology
attribute [local instance] Classical.propDecidable

/-- LEAF: Step 1, monotonicity of the natural ceiling.  If u ≤ v then
⌈u⌉₊ ≤ ⌈v⌉₊, so the lower endpoint of the integer interval never exceeds
the upper prefix bound. -/
theorem LEAF_ceil_mono (u v : ℝ) (huv : u ≤ v) : ⌈u⌉₊ ≤ ⌈v⌉₊ := by
  exact Nat.ceil_mono huv

/-- LEAF: Step 2, conversion of the closed integer interval with upper
endpoint N - 1 into a half-open interval.  For naturals m ≤ N with 1 ≤ N,
Finset.Icc m (N - 1) equals Finset.Ico m N. -/
theorem LEAF_interval_Icc_eq_Ico (m N : ℕ) (hm : m ≤ N) (hN : 1 ≤ N) :
    Finset.Icc m (N - 1) = Finset.Ico m N := by
  have h := (Finset.Ico_succ_right_eq_Icc m (N - 1)).symm
  change Finset.Icc m (N - 1) = Finset.Ico m (N - 1 + 1) at h
  rwa [Nat.sub_add_cancel hN] at h

/-- LEAF: Step 3, the prefix-difference identity for finite sums over the
natural numbers.  For every function f : ℕ → ℝ and naturals m ≤ N, the sum
over Finset.Ico m N equals the prefix sum over Finset.range N minus the
prefix sum over Finset.range m. -/
theorem LEAF_nat_prefix_identity (f : ℕ → ℝ) (m N : ℕ) (hm : m ≤ N) :
    (∑ n ∈ Finset.Ico m N, f n)
      = (∑ n ∈ Finset.range N, f n) - (∑ n ∈ Finset.range m, f n) :=
  Finset.sum_Ico_eq_sub f hm

/-- LEAF: Step 4, the vanishing endpoint case.  If u ≤ v and ⌈v⌉₊ = 0,
then ⌈u⌉₊ = 0 as well, because the natural ceiling is nonnegative and
monotone. -/
theorem LEAF_ceil_zero_of_ceil_le_zero (u v : ℝ) (huv : u ≤ v) (hv : ⌈v⌉₊ = 0) :
    ⌈u⌉₊ = 0 := by
  have h := Nat.ceil_mono huv
  omega

/-- LEAF: Step 5, the value of the summand at zero.  In Lean's real
division and logarithm conventions, 1 / Real.log (0 : ℕ) = 0, so the
remaining singleton term of the empty-endpoint interval vanishes. -/
theorem LEAF_log_sum_zero_term : (1 : ℝ) / Real.log ((0 : ℕ) : ℝ) = 0 := by
  have h₁ : ((0 : ℕ) : ℝ) = 0 := by norm_cast
  have h₂ : Real.log ((0 : ℕ) : ℝ) = 0 := by
    rw [h₁]
    rw [Real.log_zero]
  rw [h₂]
  norm_num

/-- Exact sealed statement, assembled from the leaves above with no sorry of
its own and without using the target theorem. -/
theorem LEAF_log_sum_prefix_identity_split (u v : ℝ) (huv : u ≤ v) :
    (∑ n ∈ Finset.Icc ⌈u⌉₊ (⌈v⌉₊ - 1), 1 / Real.log (n : ℝ))
      = (∑ n ∈ Finset.range ⌈v⌉₊, 1 / Real.log (n : ℝ))
        - (∑ n ∈ Finset.range ⌈u⌉₊, 1 / Real.log (n : ℝ)) := by
  classical
  have hm : ⌈u⌉₊ ≤ ⌈v⌉₊ := LEAF_ceil_mono u v huv
  by_cases hv : ⌈v⌉₊ = 0
  · have hm0 : ⌈u⌉₊ = 0 := LEAF_ceil_zero_of_ceil_le_zero u v huv hv
    rw [hv, hm0]
    simp [LEAF_log_sum_zero_term]
  · have hN : 1 ≤ ⌈v⌉₊ := by omega
    rw [LEAF_interval_Icc_eq_Ico ⌈u⌉₊ ⌈v⌉₊ hm hN]
    exact LEAF_nat_prefix_identity (fun n : ℕ => 1 / Real.log (n : ℝ)) ⌈u⌉₊ ⌈v⌉₊ hm

end LeanLab.KumchevLiu2007.Task768e

#print axioms LeanLab.KumchevLiu2007.Task768e.LEAF_log_sum_prefix_identity_split
