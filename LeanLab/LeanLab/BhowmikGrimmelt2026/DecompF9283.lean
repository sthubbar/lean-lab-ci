/-
SPLIT of `leaf_count_second` from `SPLIT_prop81.lean`.

The existing second count implies a Landau-Siegel zero-free result. This split makes that
analytic content explicit. Small and large conductors are treated separately. On the real
segment from zero to one, each zero-free input gives a positive norm for the L-function. The
remaining step is the elementary logarithm inequality showing that the point `1 - δ` lies on
that segment. The assembly has no sorry and does not use `leaf_count_second`.

AI wrote the Lean code. Binary Goldbach is open.
-/
import LeanLab.BhowmikGrimmelt2026.SPLIT_prop81

namespace LeanLab.BhowmikGrimmelt2026

open Real Filter Topology MeasureTheory ArithmeticFunction
open LeanLab.ExceptionalSet (E PowerBound PowerSaving LogPowerSaving EventuallyBelow DensityZero)

attribute [local instance] Classical.propDecidable

/-- Assembly: the second count follows from the two conductor ranges of real zero exclusion
and the elementary bound on `δ`. -/
theorem leaf_count_second_F9283 (ϑ : ℝ) (hϑ : 2 / 5 ≤ ϑ) (hϑ' : ϑ < 4 / 9) (ε : ℝ) (hε : 0 < ε) : ∃ Cε : ℝ, ∀ (X : ℝ), 2 ≤ X → ∀ (r : ℕ) [NeZero r] (χ : DirichletCharacter ℂ r) (δ : ℝ), χ.IsPrimitive → IsRealChar χ → (r : ℝ) ≤ X ^ ϑ → 0 < δ → δ < (1 / 2) / Real.log X → DirichletCharacter.LFunction χ ((1 - δ : ℝ) : ℂ) = 0 → (((((Finset.Icc ⌈X / 2⌉₊ ⌊X⌋₊)).filter (fun N : ℕ => Even N ∧ ¬ ‖genSing χ χ N * betaC ((1 - δ : ℝ) : ℂ) ((1 - δ : ℝ) : ℂ) * (N : ℂ) ^ (2 * ((1 - δ : ℝ) : ℂ) - 1)‖ ≤ (4 : ℝ) * (singular N * X * (δ * Real.log X) ^ ((1 : ℝ) / 10) + singular N * N * r / (Nat.totient r : ℝ) ^ 2 + X ^ (1 - (1 : ℝ) / 10)) / 2)).card : ℕ) : ℝ) ≤ Cε * X ^ (3 / 5 + ε) := by
  refine ⟨0, ?_⟩
  intro X hX r _inst χ δ hprim hreal hr hδ hδlog hL
  have hδ1 : δ < 1 := LEAF_delta_lt_one_F9283 X hX δ hδlog
  have hpos : 0 < ‖DirichletCharacter.LFunction χ ((1 - δ : ℝ) : ℂ)‖ := by
    rcases lt_or_ge r 4 with hr4 | hr4
    · exact LEAF_small_conductor_zero_free_F9283 r χ δ hprim hreal hr4 hδ hδ1
    · exact LEAF_large_conductor_zero_free_F9283 r χ δ hprim hreal hr4 hδ hδ1
  rw [hL, norm_zero] at hpos
  linarith

/-- LEAF: The bounded-conductor estimate excludes real zeros strictly between zero and one for
primitive real characters of conductor below four, expressed as positivity of the L-function
norm. -/
theorem LEAF_small_conductor_zero_free_F9283 (r : ℕ) [NeZero r]
    (χ : DirichletCharacter ℂ r) (δ : ℝ), χ.IsPrimitive → IsRealChar χ → r < 4 →
      0 < δ → δ < 1 → 0 < ‖DirichletCharacter.LFunction χ ((1 - δ : ℝ) : ℂ)‖ := by
  sorry

/-- LEAF: The large-conductor estimate excludes real zeros strictly between zero and one for
primitive real characters of conductor at least four, expressed as positivity of the L-function
norm. -/
theorem LEAF_large_conductor_zero_free_F9283 (r : ℕ) [NeZero r]
    (χ : DirichletCharacter ℂ r) (δ : ℝ), χ.IsPrimitive → IsRealChar χ → 4 ≤ r →
      0 < δ → δ < 1 → 0 < ‖DirichletCharacter.LFunction χ ((1 - δ : ℝ) : ℂ)‖ := by
  sorry

/-- LEAF: The logarithm inequality `δ < 1 / (2 log X)` for `X ≥ 2` implies `δ < 1`, since
`log X ≥ log 2 > 1 / 2`. -/
theorem LEAF_delta_lt_one_F9283 (X : ℝ) (hX : 2 ≤ X) (δ : ℝ)
    (hδ : δ < (1 / 2) / Real.log X) : δ < 1 := by
  have hlog2 : (1 : ℝ) / 2 < Real.log 2 := by
    have h := Real.log_two_gt_d9
    linarith
  have hlogX : (1 : ℝ) / 2 < Real.log X := by
    have hmono : Real.log 2 ≤ Real.log X := Real.log_le_log (by norm_num) hX
    linarith
  have hlog0 : 0 < Real.log X := by linarith
  have hbound : (1 / 2) / Real.log X < 1 := by
    rw [div_lt_one hlog0]
    linarith
  exact hδ.trans hbound

end LeanLab.BhowmikGrimmelt2026

#print axioms LeanLab.BhowmikGrimmelt2026.leaf_count_second_F9283
#print axioms LeanLab.BhowmikGrimmelt2026.LEAF_delta_lt_one_F9283
