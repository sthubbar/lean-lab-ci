import LeanLab.HelfgottMajor.NegHalfPrimS1

/-!
SPLIT of `NegHalfPrimS1.inv_pos_half_le_primitive` (FREE-nv-9 task6518). No existing file is
edited. The target compares the positive-half envelope sums of `L(·, ψ⁻¹)` and `L(·, ψ)` for a
primitive complex character `ψ` with `ψ⁻¹ ≠ ψ`. The split: conjugation rewrites the `ψ⁻¹` sum
above `T` as a `ψ` sum below `-T` with the same multiplicities, and the remaining comparison of
the lower-half `ψ` sum with the upper-half `ψ` sum is the explicit zero-count estimate carrying
the constant 3.226. AI wrote this Lean code. Binary Goldbach is open.
-/

namespace LeanLab.HelfgottMajor.DecompF6518
open Real

/-- LEAF. Step 1 of the split: the envelope weight
`exp (-0.1598 * t) + (if δ = 0 then 0 else exp (-0.1065 * (t / (π * |δ|)) ^ 2))` is
nonnegative for every real height `t` and every real offset `δ`, because each summand is an
exponential or zero. -/
theorem leaf_F6518_weight_nonneg (t δ : ℝ) :
    0 ≤ Real.exp (-0.1598 * t) +
      (if δ = 0 then 0 else Real.exp (-0.1065 * (t / (π * |δ|)) ^ 2)) := by
  by_cases h : δ = 0
  · rw [if_pos h]; positivity
  · rw [if_neg h]; positivity

/-- LEAF. Step 2 of the split: the positive-half envelope sum for `ψ` is nonnegative, because
every summand is the product of a natural-number multiplicity cast to `ℝ` and the nonnegative
envelope weight of Step 1. -/
theorem leaf_F6518_rhs_nonneg (r : ℕ) [NeZero r] (ψ : DirichletCharacter ℂ r)
    (δ T : ℝ) :
    0 ≤ ∑' ρ : {ρ : ℂ // DirichletCharacter.LFunction ψ ρ = 0 ∧
        0 < ρ.re ∧ ρ.re < 1 ∧ 0 < ρ.im ∧ T < ρ.im},
      (ZeroCount1623.mult ψ ρ.val : ℝ) *
        (Real.exp (-0.1598 * ρ.val.im) +
          if δ = 0 then 0 else Real.exp (-0.1065 * (ρ.val.im / (π * |δ|)) ^ 2)) := by
  refine tsum_nonneg fun ρ => ?_
  exact mul_nonneg (Nat.cast_nonneg _) (leaf_F6518_weight_nonneg _ _)

/-- LEAF. Step 3 of the split: complex conjugation sends zeros of `L(·, ψ⁻¹)` to zeros of
`L(·, ψ)` and preserves multiplicity, so the `ψ⁻¹` envelope sum over zeros above `T` equals the
`ψ` envelope sum over zeros below `-T`, with the height of the weight reflected. -/
theorem leaf_F6518_conj_zero_sum (r : ℕ) [NeZero r] (ψ : DirichletCharacter ℂ r)
    (hψ : ψ.IsPrimitive) (hc : ψ⁻¹ ≠ ψ) (δ T : ℝ)
    (hT : max (4 * π ^ 2 * |δ|) 100 ≤ T) :
    (∑' ρ : {ρ : ℂ // DirichletCharacter.LFunction ψ⁻¹ ρ = 0 ∧
        0 < ρ.re ∧ ρ.re < 1 ∧ 0 < ρ.im ∧ T < ρ.im},
      (ZeroCount1623.mult ψ⁻¹ ρ.val : ℝ) *
        (Real.exp (-0.1598 * ρ.val.im) +
          if δ = 0 then 0 else Real.exp (-0.1065 * (ρ.val.im / (π * |δ|)) ^ 2))) =
    ∑' ρ : {ρ : ℂ // DirichletCharacter.LFunction ψ ρ = 0 ∧
        0 < ρ.re ∧ ρ.re < 1 ∧ ρ.im < -T},
      (ZeroCount1623.mult ψ ρ.val : ℝ) *
        (Real.exp (0.1598 * ρ.val.im) +
          if δ = 0 then 0 else Real.exp (-0.1065 * (ρ.val.im / (π * |δ|)) ^ 2)) := by
  sorry

/-- LEAF. Step 4 of the split: the lower-half `ψ` envelope sum (zeros with imaginary part below
`-T`, reflected weight) is at most 3.226 times the positive-half `ψ` envelope sum above `T`.
This is the explicit zero-count comparison for a primitive complex character. -/
theorem leaf_F6518_lower_le_3226 (r : ℕ) [NeZero r] (ψ : DirichletCharacter ℂ r)
    (hψ : ψ.IsPrimitive) (hc : ψ⁻¹ ≠ ψ) (δ T : ℝ)
    (hT : max (4 * π ^ 2 * |δ|) 100 ≤ T) :
    (∑' ρ : {ρ : ℂ // DirichletCharacter.LFunction ψ ρ = 0 ∧
        0 < ρ.re ∧ ρ.re < 1 ∧ ρ.im < -T},
      (ZeroCount1623.mult ψ ρ.val : ℝ) *
        (Real.exp (0.1598 * ρ.val.im) +
          if δ = 0 then 0 else Real.exp (-0.1065 * (ρ.val.im / (π * |δ|)) ^ 2))) ≤
    3.226 * (∑' ρ : {ρ : ℂ // DirichletCharacter.LFunction ψ ρ = 0 ∧
        0 < ρ.re ∧ ρ.re < 1 ∧ 0 < ρ.im ∧ T < ρ.im},
      (ZeroCount1623.mult ψ ρ.val : ℝ) *
        (Real.exp (-0.1598 * ρ.val.im) +
          if δ = 0 then 0 else Real.exp (-0.1065 * (ρ.val.im / (π * |δ|)) ^ 2))) := by
  sorry

/-- Assembly. Exact statement of `NegHalfPrimS1.inv_pos_half_le_primitive`, proved from the
conjugation rewrite (Step 3) and the lower-half zero-count estimate (Step 4), with no sorry. -/
theorem inv_pos_half_le_primitive_F6518 (r : ℕ) [NeZero r] (ψ : DirichletCharacter ℂ r)
    (hψ : ψ.IsPrimitive) (hc : ψ⁻¹ ≠ ψ) (δ T : ℝ) (hT : max (4 * π ^ 2 * |δ|) 100 ≤ T) :
    (∑' ρ : {ρ : ℂ // DirichletCharacter.LFunction ψ⁻¹ ρ = 0 ∧
        0 < ρ.re ∧ ρ.re < 1 ∧ 0 < ρ.im ∧ T < ρ.im},
      (ZeroCount1623.mult ψ⁻¹ ρ.val : ℝ) *
        (Real.exp (-0.1598 * ρ.val.im) +
          if δ = 0 then 0 else Real.exp (-0.1065 * (ρ.val.im / (π * |δ|)) ^ 2))) ≤
    3.226 * (∑' ρ : {ρ : ℂ // DirichletCharacter.LFunction ψ ρ = 0 ∧
        0 < ρ.re ∧ ρ.re < 1 ∧ 0 < ρ.im ∧ T < ρ.im},
      (ZeroCount1623.mult ψ ρ.val : ℝ) *
        (Real.exp (-0.1598 * ρ.val.im) +
          if δ = 0 then 0 else Real.exp (-0.1065 * (ρ.val.im / (π * |δ|)) ^ 2))) := by
  rw [leaf_F6518_conj_zero_sum r ψ hψ hc δ T hT]
  exact leaf_F6518_lower_le_3226 r ψ hψ hc δ T hT

end LeanLab.HelfgottMajor.DecompF6518
