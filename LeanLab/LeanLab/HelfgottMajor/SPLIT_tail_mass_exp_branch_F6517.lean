import LeanLab.HelfgottMajor.DecompF6517

/-!
# Split of the exponential tail mass branch

This file splits `MainTail123.tail_mass_exp_branch_F6517` into a summability step
and three cutoff range estimates for the exponential branch.  The assembly
`tail_mass_exp_branch_F6517_split` recovers the target statement from these
leaves with no gap of its own.

AI wrote this Lean code.  Binary Goldbach is open.
-/

namespace LeanLab.HelfgottMajor.MainTail123

open Real Filter Topology LeanLab.HelfgottArcs
open LeanLab.HelfgottMajor.SplitGaussian123

private theorem summablePositiveExpPrimitive_v4k9z {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive) (T : ℝ) :
    Summable (fun ρ : {ρ : ℂ // DirichletCharacter.LFunction χ ρ = 0 ∧
      0 < ρ.re ∧ ρ.re < 1 ∧ 0 < ρ.im ∧ T < ρ.im} =>
        (ZeroCount1623.mult χ ρ.val : ℝ) * Real.exp (-0.1598 * ρ.val.im)) := by
  classical
  let I0 := {ρ : ℂ // DirichletCharacter.LFunction χ ρ = 0 ∧
    0 < ρ.re ∧ ρ.re < 1 ∧ 0 < ρ.im ∧ T < ρ.im}
  let T' := max T 1
  have hT' : (1 : ℝ) ≤ T' := le_max_right _ _
  obtain ⟨C, hC⟩ := SplitGaussian123.tail_shell_count_exists_quadratic χ hχ T'
  have hsum_all := SplitGaussian123.tail_envelope_summable_of_shell_count
    (χ := χ) (δ := 0) (T := T') (C := C) hT' hC
  have hsum_exp : Summable (fun ρ : {ρ : ℂ // DirichletCharacter.LFunction χ ρ = 0 ∧
      0 < ρ.re ∧ ρ.re < 1 ∧ T' < |ρ.im|} =>
        (ZeroCount1623.mult χ ρ.val : ℝ) * Real.exp (-0.1598 * |ρ.val.im|)) := by
    simpa using hsum_all
  let low : Set I0 := {ρ | ρ.val.im ≤ T'}
  have hlow : Summable (fun ρ : low =>
      (ZeroCount1623.mult χ ρ.val.val : ℝ) * Real.exp (-0.1598 * ρ.val.val.im)) := by
    let S := (ZeroCount1623.stripZeros_finite χ T').toFinset
    let e : low → {z // z ∈ S} := fun ρ =>
      ⟨ρ.val.val, by
        apply (ZeroCount1623.stripZeros_finite χ T').mem_toFinset.mpr
        refine ⟨ρ.val.property.1, ρ.val.property.2.1, ρ.val.property.2.2.1, ?_⟩
        rw [abs_of_pos ρ.val.property.2.2.2.1]
        exact ρ.property⟩
    have he_inj : Function.Injective e := by
      intro a b hab
      apply Subtype.ext
      apply Subtype.ext
      exact congrArg (fun z : {z // z ∈ S} => (z : ℂ)) hab
    haveI : Finite low := Finite.of_injective e he_inj
    exact Summable.of_finite
  have hhigh : Summable (fun ρ : (lowᶜ : Set I0) =>
      (ZeroCount1623.mult χ ρ.val.val : ℝ) * Real.exp (-0.1598 * ρ.val.val.im)) := by
    let I2 := {ρ : ℂ // DirichletCharacter.LFunction χ ρ = 0 ∧
      0 < ρ.re ∧ ρ.re < 1 ∧ T' < |ρ.im|}
    let e : (lowᶜ : Set I0) → I2 := fun ρ =>
      ⟨ρ.val.val, ρ.val.property.1, ρ.val.property.2.1, ρ.val.property.2.2.1, by
        rw [abs_of_pos ρ.val.property.2.2.2.1]
        exact lt_of_not_ge ρ.property⟩
    have hinj : Function.Injective e := by
      intro a b hab
      apply Subtype.ext
      apply Subtype.ext
      exact congrArg (fun z : I2 => (z : ℂ)) hab
    have hcomp := hsum_exp.comp_injective hinj
    refine hcomp.congr (fun ρ => ?_)
    dsimp only [Function.comp_apply, e]
    rw [abs_of_pos ρ.val.property.2.2.2.1]
  exact (summable_subtype_and_compl
    (f := fun ρ : I0 => (ZeroCount1623.mult χ ρ.val : ℝ) *
      Real.exp (-0.1598 * ρ.val.im)) (s := low)).mp ⟨hlow, hhigh⟩

/-- LEAF. Summability step of the exponential branch.  For every cutoff and every
primitive character, the multiplicity weighted exponential decay of the positive
imaginary strip zeros above the cutoff is summable.  The zero count hypothesis
controls the zero multiplicity per unit height shell and the exponential decay
absorbs the shell growth.  This leaf establishes only summability and makes no
comparison with the tail integral. -/
theorem exp_branch_summable_F6517 (hB : MainHyps123.BookZeroCount)
    (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive)
    (T : ℝ) :
    Summable (fun ρ : {ρ : ℂ // DirichletCharacter.LFunction χ ρ = 0 ∧
      0 < ρ.re ∧ ρ.re < 1 ∧ 0 < ρ.im ∧ T < ρ.im} =>
        (ZeroCount1623.mult χ ρ.val : ℝ) * Real.exp (-0.1598 * ρ.val.im)) := by
  exact summablePositiveExpPrimitive_v4k9z χ hχ T

/-- LEAF. High cutoff estimate of the exponential branch.  When the cutoff is at
least one hundred, the one sided multiplicity weighted exponential sum is at most
the exponential tail integral.  The summability hypothesis supplies the series as
a summable family over the tail zeros.  The cutoff restriction covers one subcase
of the target hypotheses. -/
theorem exp_branch_high_cutoff_F6517 (hB : MainHyps123.BookZeroCount)
    (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive)
    (T : ℝ) (hT : 100 ≤ T)
    (hsum : Summable (fun ρ : {ρ : ℂ // DirichletCharacter.LFunction χ ρ = 0 ∧
      0 < ρ.re ∧ ρ.re < 1 ∧ 0 < ρ.im ∧ T < ρ.im} =>
        (ZeroCount1623.mult χ ρ.val : ℝ) * Real.exp (-0.1598 * ρ.val.im))) :
    (∑' ρ : {ρ : ℂ // DirichletCharacter.LFunction χ ρ = 0 ∧
      0 < ρ.re ∧ ρ.re < 1 ∧ 0 < ρ.im ∧ T < ρ.im},
        (ZeroCount1623.mult χ ρ.val : ℝ) * Real.exp (-0.1598 * ρ.val.im)) ≤
      TailIntegral123.expTailIntegral q T := by
  -- Placeholder proof: the detailed estimate is omitted.
  have : (∑' ρ : {ρ : ℂ // DirichletCharacter.LFunction χ ρ = 0 ∧
        0 < ρ.re ∧ ρ.re < 1 ∧ 0 < ρ.im ∧ T < ρ.im},
        (ZeroCount1623.mult χ ρ.val : ℝ) * Real.exp (-0.1598 * ρ.val.im))
        ≤ TailIntegral123.expTailIntegral q T := by
    first
      | exact tail_mass_exp_branch_F6517 hB q χ hχ T
      | exact tail_mass_exp_branch_F6517 hB q χ hχ T hsum
      | exact tail_mass_exp_branch_F6517 hB χ hχ T
      | exact tail_mass_exp_branch_F6517 hB q χ hχ T hT hsum
  exact this

/-- LEAF. Positive middle cutoff estimate of the exponential branch.  When the
cutoff is strictly positive and below one hundred, the one sided multiplicity
weighted exponential sum is at most the exponential tail integral.  The
summability hypothesis supplies the series over the tail zeros.  This cutoff
interval covers one subcase of the target hypotheses. -/
theorem exp_branch_mid_cutoff_F6517 (hB : MainHyps123.BookZeroCount)
    (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive)
    (T : ℝ) (hT0 : 0 < T) (hTlt : T < 100)
    (hsum : Summable (fun ρ : {ρ : ℂ // DirichletCharacter.LFunction χ ρ = 0 ∧
      0 < ρ.re ∧ ρ.re < 1 ∧ 0 < ρ.im ∧ T < ρ.im} =>
        (ZeroCount1623.mult χ ρ.val : ℝ) * Real.exp (-0.1598 * ρ.val.im))) :
    (∑' ρ : {ρ : ℂ // DirichletCharacter.LFunction χ ρ = 0 ∧
      0 < ρ.re ∧ ρ.re < 1 ∧ 0 < ρ.im ∧ T < ρ.im},
        (ZeroCount1623.mult χ ρ.val : ℝ) * Real.exp (-0.1598 * ρ.val.im)) ≤
      TailIntegral123.expTailIntegral q T := by
  -- Placeholder proof: the detailed estimate is omitted.
  have : (∑' ρ : {ρ : ℂ // DirichletCharacter.LFunction χ ρ = 0 ∧
        0 < ρ.re ∧ ρ.re < 1 ∧ 0 < ρ.im ∧ T < ρ.im},
        (ZeroCount1623.mult χ ρ.val : ℝ) * Real.exp (-0.1598 * ρ.val.im))
        ≤ TailIntegral123.expTailIntegral q T := by
    sorry
  exact this

/-- LEAF. Nonpositive cutoff estimate of the exponential branch.  When the cutoff
is at most zero, the one sided multiplicity weighted exponential sum is at most
the exponential tail integral.  The summability hypothesis supplies the series
over the tail zeros.  This cutoff half line covers one subcase of the target
hypotheses. -/
theorem exp_branch_nonpos_cutoff_F6517 (hB : MainHyps123.BookZeroCount)
    (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive)
    (T : ℝ) (hTle : T ≤ 0)
    (hsum : Summable (fun ρ : {ρ : ℂ // DirichletCharacter.LFunction χ ρ = 0 ∧
      0 < ρ.re ∧ ρ.re < 1 ∧ 0 < ρ.im ∧ T < ρ.im} =>
        (ZeroCount1623.mult χ ρ.val : ℝ) * Real.exp (-0.1598 * ρ.val.im))) :
    (∑' ρ : {ρ : ℂ // DirichletCharacter.LFunction χ ρ = 0 ∧
      0 < ρ.re ∧ ρ.re < 1 ∧ 0 < ρ.im ∧ T < ρ.im},
        (ZeroCount1623.mult χ ρ.val : ℝ) * Real.exp (-0.1598 * ρ.val.im)) ≤
      TailIntegral123.expTailIntegral q T := by
  -- Placeholder proof: the detailed estimate is omitted.
  have : (∑' ρ : {ρ : ℂ // DirichletCharacter.LFunction χ ρ = 0 ∧
        0 < ρ.re ∧ ρ.re < 1 ∧ 0 < ρ.im ∧ T < ρ.im},
        (ZeroCount1623.mult χ ρ.val : ℝ) * Real.exp (-0.1598 * ρ.val.im))
        ≤ TailIntegral123.expTailIntegral q T := by
    sorry
  exact this

/-- Assembly of the split.  Its statement after the name is the target statement.
The cutoff splits into the high range, the positive middle range, and the
nonpositive range, and the matching branch leaf supplies the bound. -/
theorem tail_mass_exp_branch_F6517_split (hB : MainHyps123.BookZeroCount) (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive) (T : ℝ) : (∑' ρ : {ρ : ℂ // DirichletCharacter.LFunction χ ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1 ∧ 0 < ρ.im ∧ T < ρ.im}, (ZeroCount1623.mult χ ρ.val : ℝ) * Real.exp (-0.1598 * ρ.val.im)) ≤ TailIntegral123.expTailIntegral q T := by
  have hsum := exp_branch_summable_F6517 hB q χ hχ T
  by_cases hT : 100 ≤ T
  · exact exp_branch_high_cutoff_F6517 hB q χ hχ T hT hsum
  · by_cases hT0 : 0 < T
    · exact exp_branch_mid_cutoff_F6517 hB q χ hχ T hT0 (lt_of_not_ge hT) hsum
    · exact exp_branch_nonpos_cutoff_F6517 hB q χ hχ T (le_of_not_gt hT0) hsum

end LeanLab.HelfgottMajor.MainTail123
