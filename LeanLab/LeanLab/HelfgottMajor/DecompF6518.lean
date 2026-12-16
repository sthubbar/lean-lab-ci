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
  let I1 := {ρ : ℂ // DirichletCharacter.LFunction ψ⁻¹ ρ = 0 ∧
        0 < ρ.re ∧ ρ.re < 1 ∧ 0 < ρ.im ∧ T < ρ.im}
  let I2 := {ρ : ℂ // DirichletCharacter.LFunction ψ ρ = 0 ∧
        0 < ρ.re ∧ ρ.re < 1 ∧ ρ.im < -T}
  have hTpos : 0 < T := by
    have h100 : (100 : ℝ) ≤ T := (le_max_right _ _).trans hT
    linarith
  have hne1 (ρ : I1) : ρ.val ≠ 1 := by
    intro h
    have hβ := ρ.property.2.2.1
    simp [h] at hβ
  have hne2 (ρ : I2) : ρ.val ≠ 1 := by
    intro h
    have hβ := ρ.property.2.2.1
    simp [h] at hβ
  let reflect (ρ : I1) : I2 :=
    ⟨starRingEnd ℂ ρ.val, by
      refine ⟨?_, ?_, ?_, ?_⟩
      · have hne' : starRingEnd ℂ ρ.val ≠ 1 := by
          intro h
          apply hne1 ρ
          simpa using congrArg (starRingEnd ℂ) h
        have h := ZeroCount1623.LFunction_inv_conj ψ (s := starRingEnd ℂ ρ.val) hne'
        rw [Complex.conj_conj, ρ.property.1] at h
        simpa using h.symm
      · simpa using ρ.property.2.1
      · simpa using ρ.property.2.2.1
      · simpa using neg_lt_neg ρ.property.2.2.2.2⟩
  let reflect' (ρ : I2) : I1 :=
    ⟨starRingEnd ℂ ρ.val, by
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · have h := ZeroCount1623.LFunction_inv_conj ψ (s := ρ.val) (hne2 ρ)
        rw [ρ.property.1] at h
        simpa using h
      · simpa using ρ.property.2.1
      · simpa using ρ.property.2.2.1
      · have hlt : ρ.val.im < -T := ρ.property.2.2.2
        have hpos : 0 < -ρ.val.im := by linarith
        simpa using hpos
      · have hlt : ρ.val.im < -T := ρ.property.2.2.2
        have hpos : T < -ρ.val.im := by linarith
        simpa using hpos⟩
  let e : I1 ≃ I2 :=
    { toFun := reflect
      invFun := reflect'
      left_inv := fun ρ => Subtype.ext (by simp [reflect, reflect'])
      right_inv := fun ρ => Subtype.ext (by simp [reflect, reflect']) }
  have hf : (fun ρ : I1 =>
      (ZeroCount1623.mult ψ⁻¹ ρ.val : ℝ) *
        (Real.exp (-0.1598 * ρ.val.im) +
          if δ = 0 then 0 else Real.exp (-0.1065 * (ρ.val.im / (π * |δ|)) ^ 2))) =
    (fun ρ : I1 =>
      (ZeroCount1623.mult ψ (e ρ).val : ℝ) *
        (Real.exp (0.1598 * (e ρ).val.im) +
          if δ = 0 then 0 else Real.exp (-0.1065 * ((e ρ).val.im / (π * |δ|)) ^ 2))) := by
    funext ρ
    have hm : ZeroCount1623.mult ψ (starRingEnd ℂ ρ.val) = ZeroCount1623.mult ψ⁻¹ ρ.val := by
      have h := ZeroCount1623.mult_inv_conj ψ⁻¹ (ρ := ρ.val) (hne1 ρ)
      simpa using h
    have him : (starRingEnd ℂ ρ.val).im = -ρ.val.im := by simp
    have he : (e ρ).val = starRingEnd ℂ ρ.val := rfl
    rw [he, hm, him]
    congr 1
    by_cases hδ : δ = 0
    · simp [hδ]
    · simp only [hδ, if_false]
      congr 1
      · congr 1
        ring
      · congr 1
        congr 1
        ring
  change (∑' ρ : I1,
      (ZeroCount1623.mult ψ⁻¹ ρ.val : ℝ) *
        (Real.exp (-0.1598 * ρ.val.im) +
          if δ = 0 then 0 else Real.exp (-0.1065 * (ρ.val.im / (π * |δ|)) ^ 2))) =
    ∑' ρ : I2,
      (ZeroCount1623.mult ψ ρ.val : ℝ) *
        (Real.exp (0.1598 * ρ.val.im) +
          if δ = 0 then 0 else Real.exp (-0.1065 * (ρ.val.im / (π * |δ|)) ^ 2))
  rw [hf]
  exact e.tsum_eq (fun ρ : I2 =>
      (ZeroCount1623.mult ψ ρ.val : ℝ) *
        (Real.exp (0.1598 * ρ.val.im) +
          if δ = 0 then 0 else Real.exp (-0.1065 * (ρ.val.im / (π * |δ|)) ^ 2)))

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
  have hTpos : 0 < T := by
    have h100 : (100 : ℝ) ≤ T := (le_max_right _ _).trans hT
    linarith
  have hparent :=
    LeanLab.HelfgottMajor.Feed1122Pairing1604.leaf_negative_half_envelope_le
      r ψ δ T hT
  let A := {ρ : ℂ // DirichletCharacter.LFunction ψ ρ = 0 ∧
        0 < ρ.re ∧ ρ.re < 1 ∧ ρ.im < -T}
  let B := {ρ : ℂ // DirichletCharacter.LFunction ψ ρ = 0 ∧
        0 < ρ.re ∧ ρ.re < 1 ∧ ρ.im < 0 ∧ T < |ρ.im|}
  let e : A ≃ B :=
    { toFun := fun x => ⟨x.1, x.2.1, x.2.2.1, x.2.2.2.1, by linarith [x.2.2.2.2],
        by
          have hx : x.1.im < 0 := by linarith [x.2.2.2.2]
          rw [abs_of_neg hx]
          linarith [x.2.2.2.2]⟩
      invFun := fun y => ⟨y.1, y.2.1, y.2.2.1, y.2.2.2.1, by
        have h := y.2.2.2.2.2
        rw [abs_of_neg y.2.2.2.2.1] at h
        linarith⟩
      left_inv := fun x => rfl
      right_inv := fun y => rfl }
  have hsum :
      (∑' ρ : A,
        (ZeroCount1623.mult ψ ρ.val : ℝ) *
          (Real.exp (0.1598 * ρ.val.im) +
            if δ = 0 then 0 else Real.exp (-0.1065 * (ρ.val.im / (π * |δ|)) ^ 2))) =
      (∑' ρ : B,
        (ZeroCount1623.mult ψ ρ.val : ℝ) *
          (Real.exp (-0.1598 * |ρ.val.im|) +
            if δ = 0 then 0 else Real.exp (-0.1065 * (ρ.val.im / (π * |δ|)) ^ 2))) := by
    rw [← e.tsum_eq (fun ρ : B =>
      (ZeroCount1623.mult ψ ρ.val : ℝ) *
        (Real.exp (-0.1598 * |ρ.val.im|) +
          if δ = 0 then 0 else Real.exp (-0.1065 * (ρ.val.im / (π * |δ|)) ^ 2)))]
    refine tsum_congr fun x => ?_
    have hxneg : x.1.im < 0 := by linarith [x.2.2.2.2]
    have h1 : -0.1598 * |x.1.im| = 0.1598 * x.1.im := by
      rw [abs_of_neg hxneg]; ring
    show (ZeroCount1623.mult ψ x.1 : ℝ) *
        (Real.exp (0.1598 * x.1.im) +
          if δ = 0 then 0 else Real.exp (-0.1065 * (x.1.im / (π * |δ|)) ^ 2)) =
      (ZeroCount1623.mult ψ x.1 : ℝ) *
        (Real.exp (-0.1598 * |x.1.im|) +
          if δ = 0 then 0 else Real.exp (-0.1065 * (x.1.im / (π * |δ|)) ^ 2))
    rw [h1]
  exact hsum.le.trans hparent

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
