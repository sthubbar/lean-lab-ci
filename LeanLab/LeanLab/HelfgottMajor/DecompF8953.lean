import LeanLab.HelfgottMajor.SPLIT_endpoint_strip_sum_le
import LeanLab.HelfgottMajor.SPLIT_endpoint_real_zero_sum_le

/-!
Split of `endpoint_real_zero_sum_le`.

A real zero in the critical strip is paired with its reflection in the central point.  The count
therefore reduces to two separate assertions: every real zero in the open critical strip is the
central point, and the central zero has multiplicity at most one.  Once these are available, the
finite real-zero set is contained in the singleton `1 / 2`, whose weight is at most one.

The finite-set comparison is already proved as
`SplitEndpointRealZero.real_zero_sum_le_of_leaves`.  The assembly below only instantiates its two
hypotheses with the new leaves.

AI wrote this Lean code.  Binary Goldbach is open.
-/

namespace LeanLab.HelfgottMajor.DecompF8953

open Real DecompJ1153
open scoped Classical
open scoped ComplexConjugate

/-- LEAF. Location of a real zero.  For a primitive character whose modulus is at least `2 * π`,
every zero of its Dirichlet `L`-function at a real point strictly between zero and one equals
`1 / 2`.  This isolates the location assertion and says nothing about its order of vanishing. -/
theorem real_strip_zero_eq_half_F8953 {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (hχ : χ.IsPrimitive) (hq : 2 * π ≤ (q : ℝ)) {β : ℝ} (h0 : 0 < β) (h1 : β < 1)
    (hz : DirichletCharacter.LFunction χ β = 0) : β = 1 / 2 := by
  exact SplitEndpointRealZero.real_strip_zero_eq_half χ hχ hq h0 h1 hz

/-- LEAF. Multiplicity at the central point.  For a primitive character whose modulus is at least
`2 * π`, the Dirichlet `L`-function vanishes to order at most one at `1 / 2`.  This isolates the
multiplicity assertion and says nothing about zeros at any other point. -/
theorem half_zero_mult_le_one_F8953 {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (hχ : χ.IsPrimitive) (hq : 2 * π ≤ (q : ℝ)) :
    ZeroCount1623.mult χ (1 / 2) ≤ 1 := by
  exact SplitEndpointRealZero.half_zero_mult_le_one χ hχ hq

/-- The endpoint real-zero sum, assembled from the location and central multiplicity leaves. -/
theorem endpoint_real_zero_sum_le_F8953 (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive) (hq : 2 * π ≤ (q : ℝ)) : (∑ ρ ∈ (ZeroCount1623.stripZeros_finite χ (2 * π / q)).toFinset.filter (fun ρ => ρ.im = 0), (ZeroCount1623.mult χ ρ : ℝ)) ≤ 1 := by
  exact SplitEndpointRealZero.real_zero_sum_le_of_leaves χ _
    (fun _ h0 h1 hz => real_strip_zero_eq_half_F8953 χ hχ hq h0 h1 hz)
    (half_zero_mult_le_one_F8953 χ hχ hq)

end LeanLab.HelfgottMajor.DecompF8953
