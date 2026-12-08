/-
A dyadic decomposition of the mean-square estimate for the double zero sum.

The target sums over every integer `N` from `1` to `X`.  The leaves first isolate one dyadic
block at a time, then record the finite partition of the full interval into those blocks, and
finally control the geometric sum of the block sizes.  The assembly combines the three
steps.

AI wrote the Lean code.  Binary Goldbach is open.
-/
import LeanLab.BhowmikGrimmelt2026.SPLIT_prop75

namespace LeanLab.BhowmikGrimmelt2026

open Real Filter Topology MeasureTheory ArithmeticFunction
open LeanLab.ExceptionalSet (E PowerBound PowerSaving LogPowerSaving EventuallyBelow DensityZero)

attribute [local instance] Classical.propDecidable

/-- LEAF 1. The double zero sum is bounded on one dyadic block.  For every `X ≥ 2` and every
dyadic exponent `k` not exceeding the binary logarithm of `X`, the sum over
`2^k ≤ N ≤ min X (2^(k+1)-1)` of the squared norm of the double zero sum is at most a constant
times the two powers of `2^k` and the fifth power of `log X`.  This is the analytic estimate
for a single block. -/
theorem leaf_zero_pair_dyadic_block_F7159
    (ϕ G : ℝ → ℝ) (hϕ : IsPhi ϕ) (hG : IsMajorWeight G)
    (ϑ : ℝ) (hϑ0 : 0 < ϑ) (hϑ : ϑ < 4 / 9) :
    ∃ C : ℝ, ∀ X : ℕ, 2 ≤ X → ∀ k ∈ Finset.range (Nat.log 2 X + 1),
      ∑ N ∈ Finset.Icc (2 ^ k) (min X (2 ^ (k + 1) - 1)),
        ‖Zterm ϕ G N ((X : ℝ) ^ ϑ)
          (fun q => ((X : ℝ) ^ ϑ) ^ (-(1 / 4) : ℝ) * X * q / (X : ℝ) ^ ϑ)‖ ^ 2 ≤
        C * (((2 ^ k : ℕ) : ℝ) ^ (3 - ϑ) + ((2 ^ k : ℕ) : ℝ) ^ (13 / 5 : ℝ)) *
          Real.log X ^ 5 := by
  sorry

/-- LEAF 2. The dyadic blocks partition the integer interval from `1` to `X`.  For every real
function `f`, the sum over `1 ≤ N ≤ X` equals the sum over all binary blocks whose lower
endpoint is a power of two not exceeding `X`.  This is a finite combinatorial identity. -/
theorem leaf_dyadic_partition_F7159 (X : ℕ) (f : ℕ → ℝ) :
    ∑ N ∈ Finset.Icc 1 X, f N =
      ∑ k ∈ Finset.range (Nat.log 2 X + 1),
        ∑ N ∈ Finset.Icc (2 ^ k) (min X (2 ^ (k + 1) - 1)), f N := by
  sorry

/-- LEAF 3. The dyadic powers have a geometric sum.  If `a,b ≥ 1` and `X ≥ 2`, then the sum
of `a` and `b` powers of `2` over the binary levels of `X` is at most twice the corresponding
powers of `X`.  This is an elementary geometric-series estimate. -/
theorem leaf_dyadic_power_sum_F7159 (X : ℕ) (hX : 2 ≤ X) (a b : ℝ) (ha : 1 ≤ a) (hb : 1 ≤ b) :
    ∑ k ∈ Finset.range (Nat.log 2 X + 1),
        (((2 ^ k : ℕ) : ℝ) ^ a + ((2 ^ k : ℕ) : ℝ) ^ b) ≤
      2 * ((X : ℝ) ^ a + (X : ℝ) ^ b) := by
  sorry

/-- The mean-square estimate for the double zero sum, assembled from the dyadic block
estimate, the finite dyadic partition, and the geometric sum of the block sizes. -/
theorem leaf_zero_pair_F7159 (ϕ G : ℝ → ℝ) (hϕ : IsPhi ϕ) (hG : IsMajorWeight G)
    (ϑ : ℝ) (hϑ0 : 0 < ϑ) (hϑ : ϑ < 4 / 9) :
    ∃ C : ℝ, ∀ X : ℕ, 2 ≤ X →
      ∑ N ∈ Finset.Icc 1 X,
        ‖Zterm ϕ G N ((X : ℝ) ^ ϑ)
            (fun q => ((X : ℝ) ^ ϑ) ^ (-(1 / 4) : ℝ) * X * q / (X : ℝ) ^ ϑ)‖ ^ 2 ≤
        C * ((X : ℝ) ^ (3 - ϑ) + (X : ℝ) ^ (13 / 5 : ℝ)) * Real.log X ^ 5 := by
  obtain ⟨C₁, h₁⟩ := leaf_zero_pair_dyadic_block_F7159 ϕ G hϕ hG ϑ hϑ0 hϑ
  refine ⟨2 * C₁, ?_⟩
  intro X hX
  have hpartition := leaf_dyadic_partition_F7159 X (fun N =>
    ‖Zterm ϕ G N ((X : ℝ) ^ ϑ)
      (fun q => ((X : ℝ) ^ ϑ) ^ (-(1 / 4) : ℝ) * X * q / (X : ℝ) ^ ϑ)‖ ^ 2)
  rw [hpartition]
  have hsum := Finset.sum_le_sum fun k hk => h₁ X hX k hk
  have hpowers := leaf_dyadic_power_sum_F7159 X hX (3 - ϑ) (13 / 5 : ℝ) (by linarith) (by norm_num)
  have hlog0 : 0 ≤ Real.log X ^ 5 := by positivity
  calc
    ∑ k ∈ Finset.range (Nat.log 2 X + 1),
        ∑ N ∈ Finset.Icc (2 ^ k) (min X (2 ^ (k + 1) - 1)),
          ‖Zterm ϕ G N ((X : ℝ) ^ ϑ)
            (fun q => ((X : ℝ) ^ ϑ) ^ (-(1 / 4) : ℝ) * X * q / (X : ℝ) ^ ϑ)‖ ^ 2
      ≤ ∑ k ∈ Finset.range (Nat.log 2 X + 1),
          C₁ * (((2 ^ k : ℕ) : ℝ) ^ (3 - ϑ) + ((2 ^ k : ℕ) : ℝ) ^ (13 / 5 : ℝ)) *
            Real.log X ^ 5 := hsum
    _ = C₁ * (∑ k ∈ Finset.range (Nat.log 2 X + 1),
          (((2 ^ k : ℕ) : ℝ) ^ (3 - ϑ) + ((2 ^ k : ℕ) : ℝ) ^ (13 / 5 : ℝ))) *
          Real.log X ^ 5 := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro k hk
        ring
    _ ≤ C₁ * (2 * ((X : ℝ) ^ (3 - ϑ) + (X : ℝ) ^ (13 / 5 : ℝ))) *
          Real.log X ^ 5 := by
        exact mul_le_mul_of_nonneg_left hpowers (mul_nonneg (le_of_lt hlog0) (by positivity))
    _ = 2 * C₁ * ((X : ℝ) ^ (3 - ϑ) + (X : ℝ) ^ (13 / 5 : ℝ)) *
          Real.log X ^ 5 := by ring

end LeanLab.BhowmikGrimmelt2026
