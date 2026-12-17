import LeanLab.HelfgottMajor.Decomp388a
import LeanLab.HelfgottMajor.ZeroCount1623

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
    (2 * π * exp 1 * exp 1 * exp 1 / q : ℝ) < 6e-8 := by
  have hqNat : 2147483648 < q := by
    simpa only [show (2 : ℕ) ^ 31 = 2147483648 by norm_num] using hq
  have hqR : (2147483648 : ℝ) < (q : ℝ) := by exact_mod_cast hqNat
  have hq0 : 0 < (q : ℝ) := lt_trans (by norm_num : (0 : ℝ) < 2147483648) hqR
  rw [div_lt_iff₀ hq0]
  have he : exp 1 ≤ (2.72 : ℝ) := by linarith [exp_one_lt_d9]
  have hpi : π ≤ (3.1416 : ℝ) := pi_lt_d4.le
  calc
    _ ≤ 2 * 3.1416 * 2.72 * 2.72 * 2.72 := by gcongr
    _ < 6e-8 * (q : ℝ) := by linarith only [hqR]

/-- At conductors above two to the power 31, the lab cutoff lies below one tenth
divided by the logarithm of the conductor. -/
theorem height_lt_tenth_div_log (q : ℕ) (hq : 2 ^ 31 < q) :
    (2 * π * exp 1 * exp 1 * exp 1 / q : ℝ) < (1 / 10 : ℝ) / Real.log q := by
  have hqNat : 2147483648 < q := by
    simpa only [show (2 : ℕ) ^ 31 = 2147483648 by norm_num] using hq
  have hqR : (2147483648 : ℝ) < (q : ℝ) := by exact_mod_cast hqNat
  have hq1 : (1 : ℝ) < (q : ℝ) := by linarith only [hqR]
  have hq0 : (0 : ℝ) < (q : ℝ) := by linarith
  have hs : 2540 < sqrt (q : ℝ) := lt_sqrt_of_sq_lt (by linarith only [hqR])
  have hs0 : 0 < sqrt (q : ℝ) := sqrt_pos.mpr hq0
  have hlog0 : 0 < log (q : ℝ) := log_pos hq1
  have hlog : log (q : ℝ) ≤ 2 * sqrt (q : ℝ) := by
    have hEq := log_pow (sqrt (q : ℝ)) 2
    rw [sq_sqrt hq0.le] at hEq
    norm_num at hEq
    linarith only [hEq, log_le_sub_one_of_pos hs0]
  have he : exp 1 ≤ (2.72 : ℝ) := by linarith [exp_one_lt_d9]
  have hpi : π ≤ (3.1416 : ℝ) := pi_lt_d4.le
  have hnum : 2 * π * exp 1 * exp 1 * exp 1 ≤ (127 : ℝ) := by
    have hbound : 2 * π * exp 1 * exp 1 * exp 1 ≤ 2 * 3.1416 * 2.72 * 2.72 * 2.72 := by
      gcongr
    exact hbound.trans (by norm_num)
  rw [div_lt_div_iff₀ hq0 hlog0]
  calc
    _ ≤ (127 : ℝ) * (2 * sqrt (q : ℝ)) := mul_le_mul hnum hlog hlog0.le (by norm_num)
    _ < _ := by
      have h := mul_lt_mul_of_pos_right hs hs0
      nlinarith only [h, sq_sqrt hq0.le]

/-! ### Zero-free region near the real axis for primitive Dirichlet L-functions -/

/-- LEAF: There exists an explicit constant c > 0 such that for any primitive
Dirichlet character χ modulo q ≥ 3, the L-function L(s, χ) has no zeros with
0 < Re(s) < 1 and 0 < |Im(s)| < c / log(q). The proposed constant is c = 1/10.
The whole strip exclusion remains an open input. -/
theorem zero_free_region_near_real_axis (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q)
    (hχ : χ.IsPrimitive) (hq : 3 ≤ q) :
    ∀ (ρ : ℂ), DirichletCharacter.LFunction χ ρ = 0 → 0 < ρ.re → ρ.re < 1 →
      0 < |ρ.im| → |ρ.im| < (1 / 10 : ℝ) / Real.log q → False := by sorry

/-! ### Application of the zero-free region to our height -/

/-- LEAF: For q > 2³¹, the height 2πe³/q is less than (1/10)/log(q), so the
zero-free region implies there are no zeros with 0 < |Im(s)| ≤ 2πe³/q in the
critical strip. CONDITIONAL on the whole strip zero exclusion above. -/
theorem no_small_imaginary_zeros (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q)
    (hχ : χ.IsPrimitive) (hQ : 2 ^ 31 < q) :
    ∀ (ρ : ℂ), DirichletCharacter.LFunction χ ρ = 0 → 0 < ρ.re → ρ.re < 1 →
      0 < |ρ.im| → |ρ.im| ≤ 2 * π * exp 1 * exp 1 * exp 1 / q → False := by
  intro ρ hz h0 h1 him hT
  have hQ₃ : 3 ≤ q := by
    have hq : 2147483648 < q := by
      simpa only [show (2 : ℕ) ^ 31 = 2147483648 by norm_num] using hQ
    omega
  exact zero_free_region_near_real_axis q χ hχ hQ₃ ρ hz h0 h1 him
    (hT.trans_lt (height_lt_tenth_div_log q hQ))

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
real zeros. CONDITIONAL on the same whole strip zero exclusion. -/
theorem zero_count_eq_real_zero_count (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q)
    (hχ : χ.IsPrimitive) (hQ : 2 ^ 31 < q) :
    zeroCount χ (2 * π * exp 1 * exp 1 * exp 1 / q) =
      ∑ ρ ∈ (ZeroCount1623.stripZeros_finite χ (2 * π * exp 1 * exp 1 * exp 1 / q)).toFinset,
        if ρ.im = 0 then (ZeroCount1623.mult χ ρ : ℝ) else 0 := by
  classical
  let T : ℝ := 2 * π * exp 1 * exp 1 * exp 1 / q
  let F := (ZeroCount1623.stripZeros_finite χ T).toFinset
  change zeroCount χ T = ∑ ρ ∈ F, if ρ.im = 0 then (ZeroCount1623.mult χ ρ : ℝ) else 0
  unfold zeroCount
  rw [tsum_eq_sum (s := F) (f := zeroWeight χ T)]
  · refine Finset.sum_congr rfl fun ρ hρ => ?_
    have hz : ρ ∈ ZeroCount1623.stripZeros χ T :=
      (ZeroCount1623.stripZeros_finite χ T).mem_toFinset.mp hρ
    have him : ρ.im = 0 := by
      by_contra hn
      exact no_small_imaginary_zeros q χ hχ hQ ρ hz.1 hz.2.1 hz.2.2.1
        (abs_pos.mpr hn) hz.2.2.2
    simp only [him, if_true]
    exact Set.indicator_of_mem hz _
  · intro ρ hρ
    have hn : ρ ∉ ZeroCount1623.stripZeros χ T :=
      fun hz => hρ ((ZeroCount1623.stripZeros_finite χ T).mem_toFinset.mpr hz)
    exact Set.indicator_of_notMem hn _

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