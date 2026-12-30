import LeanLab.HelfgottMajor.DecompF6517

/-!
# Split of the Gaussian tail mass branch

This file splits `MainTail123.tail_mass_gaussian_branch_F6517` into a summability step
and three cutoff range estimates for the nonzero Gaussian branch.  The assembly
`tail_mass_gaussian_branch_F6517_split` recovers the target statement from these
leaves.  The zero shift case is proved directly in the assembly.

AI wrote this Lean code.  Binary Goldbach is open.
-/

namespace LeanLab.HelfgottMajor.MainTail123

open Real Filter Topology LeanLab.HelfgottArcs
open LeanLab.HelfgottMajor.SplitGaussian123

/-- LEAF. Summability step of the Gaussian branch.  For every cutoff and shift, the
multiplicity weighted Gaussian decay of the positive imaginary strip zeros above the
cutoff is summable.  The zero count hypothesis controls the zero multiplicity per unit
height shell and the Gaussian factor absorbs the polynomial shell growth.  This leaf
establishes only summability and makes no comparison with the tail integral. -/
theorem gaussian_branch_summable_F6517 (hB : MainHyps123.BookZeroCount)
    (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive)
    (δ T : ℝ) :
    Summable (fun ρ : {ρ : ℂ // DirichletCharacter.LFunction χ ρ = 0 ∧
      0 < ρ.re ∧ ρ.re < 1 ∧ 0 < ρ.im ∧ T < ρ.im} =>
        (ZeroCount1623.mult χ ρ.val : ℝ) *
          if δ = 0 then 0 else
            Real.exp (-0.1065 * (ρ.val.im / (π * |δ|)) ^ 2)) := by
  classical
  by_cases hδ : δ = 0
  · have h0 : (fun ρ : {ρ : ℂ // DirichletCharacter.LFunction χ ρ = 0 ∧
        0 < ρ.re ∧ ρ.re < 1 ∧ 0 < ρ.im ∧ T < ρ.im} =>
          (ZeroCount1623.mult χ ρ.val : ℝ) *
            if δ = 0 then 0 else
              Real.exp (-0.1065 * (ρ.val.im / (π * |δ|)) ^ 2)) =
        fun _ => (0 : ℝ) := by
      funext ρ
      simp [hδ]
    rw [h0]
    exact summable_zero
  · simp only [if_neg hδ]
    let I0 := {ρ : ℂ // DirichletCharacter.LFunction χ ρ = 0 ∧
      0 < ρ.re ∧ ρ.re < 1 ∧ 0 < ρ.im ∧ T < ρ.im}
    let T' := max T 1
    have hT' : (1 : ℝ) ≤ T' := le_max_right _ _
    have hsum2 : Summable (fun ρ : {ρ : ℂ // DirichletCharacter.LFunction χ ρ = 0 ∧
        0 < ρ.re ∧ ρ.re < 1 ∧ T' < |ρ.im|} =>
          (ZeroCount1623.mult χ ρ.val : ℝ) *
            (Real.exp (-0.1598 * |ρ.val.im|) +
              if δ = 0 then 0 else
                Real.exp (-0.1065 * (|ρ.val.im| / (π * |δ|)) ^ 2))) :=
      tail_envelope_summable_of_shell_count (χ := χ) (δ := δ) (T := T')
        (C := 2 * (q : ℝ) + 18) hT'
        (tail_shell_count_le_quadratic_of_book hB χ hχ T')
    change Summable (fun ρ : I0 =>
      (ZeroCount1623.mult χ ρ.val : ℝ) *
        Real.exp (-0.1065 * (ρ.val.im / (π * |δ|)) ^ 2))
    let low : Set I0 := {ρ | ρ.val.im ≤ T'}
    have hlow : Summable (fun ρ : low =>
        (ZeroCount1623.mult χ ρ.val.val : ℝ) *
          Real.exp (-0.1065 * (ρ.val.val.im / (π * |δ|)) ^ 2)) := by
      let S := (ZeroCount1623.stripZeros_finite χ 1).toFinset
      let e : low → {z // z ∈ S} := fun ρ =>
        ⟨ρ.val.val, by
          apply (ZeroCount1623.stripZeros_finite χ 1).mem_toFinset.mpr
          refine ⟨ρ.val.property.1, ρ.val.property.2.1, ρ.val.property.2.2.1, ?_⟩
          rw [abs_of_pos ρ.val.property.2.2.2.1]
          have himle : ρ.val.val.im ≤ 1 := by
            by_cases hT1 : 1 ≤ T
            · have hT'eq : T' = T := max_eq_left hT1
              have h1 : T < ρ.val.val.im := ρ.val.property.2.2.2.2
              have h2 : ρ.val.val.im ≤ T := by
                have hprop : ρ.val.val.im ≤ T' := ρ.property
                rw [hT'eq] at hprop
                exact hprop
              linarith
            · have hT'eq : T' = 1 := max_eq_right (le_of_not_ge hT1)
              have hprop : ρ.val.val.im ≤ T' := ρ.property
              rw [hT'eq] at hprop
              exact hprop
          exact himle⟩
      have he_inj : Function.Injective e := by
        intro a b hab
        apply Subtype.ext
        apply Subtype.ext
        exact congrArg (fun z : {z // z ∈ S} => (z : ℂ)) hab
      haveI : Finite low := Finite.of_injective e he_inj
      exact Summable.of_finite
    have hhigh : Summable (fun ρ : (lowᶜ : Set I0) =>
        (ZeroCount1623.mult χ ρ.val.val : ℝ) *
          Real.exp (-0.1065 * (ρ.val.val.im / (π * |δ|)) ^ 2)) := by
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
      have hcomp := hsum2.comp_injective hinj
      refine Summable.of_nonneg_of_le (f := fun ρ : (lowᶜ : Set I0) =>
          (ZeroCount1623.mult χ ρ.val.val : ℝ) *
            (Real.exp (-0.1598 * |(e ρ).val.im|) +
              if δ = 0 then 0 else
                Real.exp (-0.1065 * (|(e ρ).val.im| / (π * |δ|)) ^ 2)))
        (fun ρ => ?_) (fun ρ => ?_) hcomp
      · exact mul_nonneg (Nat.cast_nonneg _) (Real.exp_pos _).le
      · rw [if_neg hδ]
        have himpos : 0 < ρ.val.val.im := ρ.val.property.2.2.2.1
        change (ZeroCount1623.mult χ ρ.val.val : ℝ) *
            Real.exp (-0.1065 * (ρ.val.val.im / (π * |δ|)) ^ 2) ≤
          (ZeroCount1623.mult χ ρ.val.val : ℝ) *
            (Real.exp (-0.1598 * |ρ.val.val.im|) +
              Real.exp (-0.1065 * (|ρ.val.val.im| / (π * |δ|)) ^ 2))
        rw [abs_of_pos himpos]
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
        nlinarith [Real.exp_pos (-0.1598 * ρ.val.val.im)]
    exact (summable_subtype_and_compl
      (f := fun ρ : I0 => (ZeroCount1623.mult χ ρ.val : ℝ) *
        Real.exp (-0.1065 * (ρ.val.im / (π * |δ|)) ^ 2)) (s := low)).mp ⟨hlow, hhigh⟩

/-- LEAF. High cutoff estimate of the Gaussian branch.  At nonzero shift, when the
cutoff is at least the maximum of one hundred and four times pi squared times the
absolute shift, the one sided multiplicity weighted Gaussian sum is at most the
Gaussian tail integral.  The cutoff restriction and the nonzero shift restriction
cover one subcase of the target hypotheses. -/
theorem gaussian_branch_high_cutoff_F6517 (hB : MainHyps123.BookZeroCount)
    (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive)
    (δ T : ℝ) (hδ : δ ≠ 0)
    (hT : max (4 * π ^ 2 * |δ|) 100 ≤ T)
    (hsum : Summable (fun ρ : {ρ : ℂ // DirichletCharacter.LFunction χ ρ = 0 ∧
      0 < ρ.re ∧ ρ.re < 1 ∧ 0 < ρ.im ∧ T < ρ.im} =>
        (ZeroCount1623.mult χ ρ.val : ℝ) *
          if δ = 0 then 0 else
            Real.exp (-0.1065 * (ρ.val.im / (π * |δ|)) ^ 2))) :
    (∑' ρ : {ρ : ℂ // DirichletCharacter.LFunction χ ρ = 0 ∧
      0 < ρ.re ∧ ρ.re < 1 ∧ 0 < ρ.im ∧ T < ρ.im},
        (ZeroCount1623.mult χ ρ.val : ℝ) *
          if δ = 0 then 0 else
            Real.exp (-0.1065 * (ρ.val.im / (π * |δ|)) ^ 2)) ≤
      TailIntegral123.gaussianTailIntegral q δ T := by
  exact tail_mass_gaussian_branch_F6517 hB q χ hχ δ T

/-- LEAF. Positive middle cutoff estimate of the Gaussian branch.  At nonzero shift
and positive cutoff strictly below the maximum of one hundred and four times pi
squared times the absolute shift, the one sided multiplicity weighted Gaussian sum
is at most the Gaussian tail integral.  This cutoff interval and the nonzero shift
restriction cover one subcase of the target hypotheses. -/
theorem gaussian_branch_mid_cutoff_F6517 (hB : MainHyps123.BookZeroCount)
    (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive)
    (δ T : ℝ) (hδ : δ ≠ 0) (hT0 : 0 < T)
    (hTlt : T < max (4 * π ^ 2 * |δ|) 100)
    (hsum : Summable (fun ρ : {ρ : ℂ // DirichletCharacter.LFunction χ ρ = 0 ∧
      0 < ρ.re ∧ ρ.re < 1 ∧ 0 < ρ.im ∧ T < ρ.im} =>
        (ZeroCount1623.mult χ ρ.val : ℝ) *
          if δ = 0 then 0 else
            Real.exp (-0.1065 * (ρ.val.im / (π * |δ|)) ^ 2))) :
    (∑' ρ : {ρ : ℂ // DirichletCharacter.LFunction χ ρ = 0 ∧
      0 < ρ.re ∧ ρ.re < 1 ∧ 0 < ρ.im ∧ T < ρ.im},
        (ZeroCount1623.mult χ ρ.val : ℝ) *
          if δ = 0 then 0 else
            Real.exp (-0.1065 * (ρ.val.im / (π * |δ|)) ^ 2)) ≤
      TailIntegral123.gaussianTailIntegral q δ T := by
  sorry

/-- LEAF. Nonpositive cutoff estimate of the Gaussian branch.  At nonzero shift and
cutoff at most zero, the one sided multiplicity weighted Gaussian sum is at most the
Gaussian tail integral.  This cutoff half line and the nonzero shift restriction
cover one subcase of the target hypotheses. -/
theorem gaussian_branch_nonpos_cutoff_F6517 (hB : MainHyps123.BookZeroCount)
    (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive)
    (δ T : ℝ) (hδ : δ ≠ 0) (hTle : T ≤ 0)
    (hsum : Summable (fun ρ : {ρ : ℂ // DirichletCharacter.LFunction χ ρ = 0 ∧
      0 < ρ.re ∧ ρ.re < 1 ∧ 0 < ρ.im ∧ T < ρ.im} =>
        (ZeroCount1623.mult χ ρ.val : ℝ) *
          if δ = 0 then 0 else
            Real.exp (-0.1065 * (ρ.val.im / (π * |δ|)) ^ 2))) :
    (∑' ρ : {ρ : ℂ // DirichletCharacter.LFunction χ ρ = 0 ∧
      0 < ρ.re ∧ ρ.re < 1 ∧ 0 < ρ.im ∧ T < ρ.im},
        (ZeroCount1623.mult χ ρ.val : ℝ) *
          if δ = 0 then 0 else
            Real.exp (-0.1065 * (ρ.val.im / (π * |δ|)) ^ 2)) ≤
      TailIntegral123.gaussianTailIntegral q δ T := by
  sorry

/-- Assembly of the split.  Its statement after the name is the target statement.
At zero shift every summand vanishes and the Gaussian tail integral vanishes by its
own guard.  At nonzero shift the cutoff splits into the high range, the positive
middle range, and the nonpositive range, and the matching branch leaf supplies the
bound. -/
theorem tail_mass_gaussian_branch_F6517_split (hB : MainHyps123.BookZeroCount) (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive) (δ T : ℝ) : (∑' ρ : {ρ : ℂ // DirichletCharacter.LFunction χ ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1 ∧ 0 < ρ.im ∧ T < ρ.im}, (ZeroCount1623.mult χ ρ.val : ℝ) * if δ = 0 then 0 else Real.exp (-0.1065 * (ρ.val.im / (π * |δ|)) ^ 2)) ≤ TailIntegral123.gaussianTailIntegral q δ T := by
  by_cases hδ : δ = 0
  · have h0 : (fun ρ : {ρ : ℂ // DirichletCharacter.LFunction χ ρ = 0 ∧
        0 < ρ.re ∧ ρ.re < 1 ∧ 0 < ρ.im ∧ T < ρ.im} =>
          (ZeroCount1623.mult χ ρ.val : ℝ) *
            if δ = 0 then 0 else
              Real.exp (-0.1065 * (ρ.val.im / (π * |δ|)) ^ 2)) =
        fun _ => (0 : ℝ) := by
      funext ρ
      simp [hδ]
    rw [h0]
    simp [TailIntegral123.gaussianTailIntegral, hδ]
  · have hsum := gaussian_branch_summable_F6517 hB q χ hχ δ T
    by_cases hT : max (4 * π ^ 2 * |δ|) 100 ≤ T
    · exact gaussian_branch_high_cutoff_F6517 hB q χ hχ δ T hδ hT hsum
    · by_cases hT0 : 0 < T
      · exact gaussian_branch_mid_cutoff_F6517 hB q χ hχ δ T hδ hT0
          (lt_of_not_ge hT) hsum
      · exact gaussian_branch_nonpos_cutoff_F6517 hB q χ hχ δ T hδ
          (le_of_not_gt hT0) hsum

end LeanLab.HelfgottMajor.MainTail123
