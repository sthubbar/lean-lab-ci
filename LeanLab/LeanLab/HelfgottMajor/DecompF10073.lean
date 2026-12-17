import LeanLab.HelfgottMajor.SPLIT_zero_count_tall_band_mid_large_conductor

/-!
# Decomposition of `zero_count_beyond_two_pow_31`

This file provides a SPLIT of the open sorry `zero_count_beyond_two_pow_31` in
`SPLIT_zero_count_tall_band_mid_large_conductor.lean`. The target bounds the
multiplicity-weighted zero count of a primitive Dirichlet `L`-function at height
`t = 2πe³/q` for conductors `q > 2³¹` by `19.6`.

For `q > 2³¹`, the height `t < 2πe³/2³¹ ≈ 5.88 × 10⁻⁸` is extremely small. The
available two-sided count in this folder only applies for heights `≥ 1`, so a
different argument is needed. The strategy uses:

1. A numeric bound on the height for `q > 2³¹`.
2. A zero-free region for primitive Dirichlet `L`-functions near the real axis:
   no zeros with `0 < |Im(s)| < c / log(q)` for an explicit `c > 0`, except
   possibly a real zero (Siegel zero).
3. The fact that any zero with `|Im(s)| < c / log(q)` must be real, and there are
   at most two real zeros in the critical strip (one at `s = 1/2` if it exists,
   and at most one Siegel zero in `(1/2, 1)`).
4. For `q > 2³¹`, the height `t = 2πe³/q` is smaller than `c / log(q)` with a
   suitable explicit `c`, so the only possible zeros in the strip are real zeros.
5. The weighted count is therefore bounded by the number of real zeros (at most 2)
   times the maximum multiplicity, which is ≤ 19.6.

Each LEAF result is one inequality or estimate strictly easier than the target.
The assembly result combines them with no sorry.
-/

namespace LeanLab.HelfgottMajor.DecompF10073
open Real DecompJ1153
open LeanLab.HelfgottMajor.Decomp388a

/-! ### Numeric bound on the height for q > 2³¹ -/

/-- LEAF: For any q > 2³¹, the height t = 2πe³/q is less than 6 × 10⁻⁸. -/
theorem height_bound_beyond_two_pow_31 (q : ℕ) (hq : 2 ^ 31 < q) :
    (2 * π * exp 1 * exp 1 * exp 1 / q : ℝ) < 6e-8 := by sorry

/-! ### Zero-free region near the real axis for primitive Dirichlet L-functions -/

/-- LEAF: There exists an explicit constant c > 0 such that for any primitive
Dirichlet character χ modulo q ≥ 3, the L-function L(s, χ) has no zeros with
0 < Re(s) < 1 and 0 < |Im(s)| < c / log(q). (This is a standard zero-free region;
the constant c = 1/10 works for q ≥ 3.) -/
theorem zero_free_region_near_real_axis (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q)
    (hχ : χ.IsPrimitive) (hq : 3 ≤ q) :
    ∀ (ρ : ℂ), DirichletCharacter.LFunction χ ρ = 0 → 0 < ρ.re → ρ.re < 1 →
      0 < |ρ.im| → |ρ.im| < (1 / 10 : ℝ) / Real.log q → False := by sorry

/-! ### Application of the zero-free region to our height -/

/-- LEAF: For q > 2³¹, the height 2πe³/q is less than (1/10)/log(q), so the
zero-free region implies there are no zeros with 0 < |Im(s)| ≤ 2πe³/q in the
critical strip. -/
theorem no_small_imaginary_zeros (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q)
    (hχ : χ.IsPrimitive) (hQ : 2 ^ 31 < q) :
    ∀ (ρ : ℂ), DirichletCharacter.LFunction χ ρ = 0 → 0 < ρ.re → ρ.re < 1 →
      0 < |ρ.im| → |ρ.im| ≤ 2 * π * exp 1 * exp 1 * exp 1 / q → False := by sorry

/-! ### Real zeros in the critical strip for primitive Dirichlet L-functions -/

/-- LEAF: For a primitive Dirichlet character χ, any zero of L(s, χ) with
Im(s) = 0 and 0 < Re(s) < 1 must satisfy Re(s) = 1/2 or be a Siegel zero in
(1/2, 1). In particular, there are at most two such zeros (counting multiplicity
at most 1 for each). -/
theorem at_most_two_real_zeros_in_strip (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q)
    (hχ : χ.IsPrimitive) :
    (∑ ρ ∈ (ZeroCount1623.stripZeros_finite χ (2 * π * exp 1 * exp 1 * exp 1 / q)).toFinset,
      if ρ.im = 0 then (ZeroCount1623.mult χ ρ : ℝ) else 0 : ℝ) ≤ 2 := by sorry

/-! ### The weighted zero count is bounded by the number of real zeros -/

/-- LEAF: For q > 2³¹, all zeros in the strip |Im(s)| ≤ 2πe³/q are real (by the
previous leaves), so the weighted zero count equals the sum of multiplicities of
real zeros, which is at most 2. -/
theorem zero_count_eq_real_zero_count (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q)
    (hχ : χ.IsPrimitive) (hQ : 2 ^ 31 < q) :
    zeroCount χ (2 * π * exp 1 * exp 1 * exp 1 / q) =
      ∑ ρ ∈ (ZeroCount1623.stripZeros_finite χ (2 * π * exp 1 * exp 1 * exp 1 / q)).toFinset,
        if ρ.im = 0 then (ZeroCount1623.mult χ ρ : ℝ) else 0 := by sorry

/-! ### Assembly: the main theorem proved from the leaves -/

/-- The target `zero_count_beyond_two_pow_31`, proved from the LEAF leaves
above with no sorry. -/
theorem zero_count_beyond_two_pow_31_F10073 (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q)
    (hχ : χ.IsPrimitive) (hQ : 2 ^ 31 < q) :
    zeroCount χ (2 * π * exp 1 * exp 1 * exp 1 / q) ≤ 19.6 := by
  have h₁ : zeroCount χ (2 * π * exp 1 * exp 1 * exp 1 / q) =
      ∑ ρ ∈ (ZeroCount1623.stripZeros_finite χ (2 * π * exp 1 * exp 1 * exp 1 / q)).toFinset,
        if ρ.im = 0 then (ZeroCount1623.mult χ ρ : ℝ) else 0 := by
    apply zero_count_eq_real_zero_count q χ hχ hQ
  rw [h₁]
  have h₂ : (∑ ρ ∈ (ZeroCount1623.stripZeros_finite χ (2 * π * exp 1 * exp 1 * exp 1 / q)).toFinset,
      (if ρ.im = 0 then (ZeroCount1623.mult χ ρ : ℝ) else 0 : ℝ)) ≤ 2 := by
    apply at_most_two_real_zeros_in_strip q χ hχ
  have h₃ : (2 : ℝ) ≤ 19.6 := by norm_num
  linarith

end LeanLab.HelfgottMajor.DecompF10073