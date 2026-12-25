import LeanLab.HelfgottMajor.DecompF6517

/-!
# Split of the two-sided to one-sided tail mass reduction

This file splits `MainTail123.tail_mass_two_sided_to_branches_F6517` into six
smaller steps: summability of the two-sided mass, summability of the positive
mass, the two-sided to positive mass pairing bound, summability of each
positive branch, and the halved positive mass envelope bound.  The assembly
`tail_mass_two_sided_to_branches_F6517_split` recovers the target statement
from these leaves with no gap of its own.

AI wrote this Lean code.  Binary Goldbach is open.
-/

namespace LeanLab.HelfgottMajor.MainTail123

open Real Filter Topology LeanLab.HelfgottArcs
open LeanLab.HelfgottMajor.SplitGaussian123

/-! Private helpers for reducing an imprimitive character to its primitive character. -/

private theorem eulerFactorNeZero_x8f3v {r : ℕ} (χ : DirichletCharacter ℂ r)
    {p : ℕ} (hp : p.Prime) {s : ℂ} (hs : 0 < s.re) :
    1 - χ (p : ZMod r) * (p : ℂ) ^ (-s) ≠ 0 := by
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.pos
  have hp1 : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
  have hn : ‖χ (p : ZMod r) * (p : ℂ) ^ (-s)‖ < 1 := by
    rw [norm_mul, ← Complex.ofReal_natCast,
      Complex.norm_cpow_eq_rpow_re_of_pos hp0, Complex.neg_re]
    calc
      _ ≤ 1 * (p : ℝ) ^ (-s.re) := mul_le_mul_of_nonneg_right
        (DirichletCharacter.norm_le_one χ _) (by positivity)
      _ < 1 := by
        rw [one_mul]
        exact Real.rpow_lt_one_of_one_lt_of_neg hp1 (by linarith)
  intro hz
  have hh : χ (p : ZMod r) * (p : ℂ) ^ (-s) = 1 := (sub_eq_zero.mp hz).symm
  rw [hh, norm_one] at hn
  exact (lt_irrefl 1) hn

private theorem eulerProductNeZero_x8f3v {r : ℕ} (χ : DirichletCharacter ℂ r)
    (q : ℕ) {s : ℂ} (hs : 0 < s.re) :
    (∏ p ∈ q.primeFactors, (1 - χ (p : ZMod r) * (p : ℂ) ^ (-s))) ≠ 0 := by
  apply Finset.prod_ne_zero_iff.mpr
  intro p hp
  exact eulerFactorNeZero_x8f3v χ (Nat.prime_of_mem_primeFactors hp) hs

private theorem lfunctionChangeLevelZero_x8f3v {r q : ℕ} [NeZero r] [NeZero q]
    (hd : r ∣ q) (χ : DirichletCharacter ℂ r) {s : ℂ}
    (hs0 : 0 < s.re) (hs1 : s.re < 1) :
    DirichletCharacter.LFunction (DirichletCharacter.changeLevel hd χ) s = 0 ↔
      DirichletCharacter.LFunction χ s = 0 := by
  have hs : s ≠ 1 := by intro h; simp [h] at hs1
  rw [DirichletCharacter.LFunction_changeLevel hd χ (Or.inr hs),
    mul_eq_zero, or_iff_left (eulerProductNeZero_x8f3v χ q hs0)]

private theorem lfunctionChangeLevelMult_x8f3v {r q : ℕ} [NeZero r] [NeZero q]
    (hd : r ∣ q) (χ : DirichletCharacter ℂ r) {s : ℂ}
    (hs0 : 0 < s.re) (hs1 : s.re < 1) :
    ZeroCount1623.mult (DirichletCharacter.changeLevel hd χ) s = ZeroCount1623.mult χ s := by
  let P : ℂ → ℂ := fun z => ∏ p ∈ q.primeFactors,
    (1 - χ (p : ZMod r) * (p : ℂ) ^ (-z))
  have hs : s ≠ 1 := by intro h; simp [h] at hs1
  have hP : AnalyticAt ℂ P s := by
    apply Finset.analyticAt_fun_prod
    intro p hp
    have hp0 : (p : ℂ) ≠ 0 := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).ne_zero
    have hps : (p : ℂ) ∈ Complex.slitPlane := Complex.natCast_mem_slitPlane.mpr
      (Nat.prime_of_mem_primeFactors hp).ne_zero
    fun_prop
  have hL : AnalyticAt ℂ (DirichletCharacter.LFunction χ) s := by
    apply DifferentiableOn.analyticAt (s := {1}ᶜ) _
      (isOpen_compl_singleton.mem_nhds hs)
    intro z hz
    exact (DirichletCharacter.differentiableAt_LFunction χ z (Or.inl hz)).differentiableWithinAt
  have he : DirichletCharacter.LFunction (DirichletCharacter.changeLevel hd χ) =ᶠ[nhds s]
      (fun z => DirichletCharacter.LFunction χ z * P z) := by
    filter_upwards [eventually_ne_nhds hs] with z hz
    exact DirichletCharacter.LFunction_changeLevel hd χ (Or.inr hz)
  unfold ZeroCount1623.mult analyticOrderNatAt
  congr 1
  rw [analyticOrderAt_congr he]
  change analyticOrderAt (DirichletCharacter.LFunction χ * P) s = _
  have hP0 : P s ≠ 0 := eulerProductNeZero_x8f3v χ q hs0
  have hPo : analyticOrderAt P s = 0 := analyticOrderAt_eq_zero.mpr (Or.inr hP0)
  rw [analyticOrderAt_mul hL hP, hPo, add_zero]

private theorem summablePositivePrimitiveIff_x8f3v {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) [NeZero χ.conductor] (T : ℝ) (w : ℂ → ℝ) :
    Summable (fun ρ : {ρ : ℂ // DirichletCharacter.LFunction χ ρ = 0 ∧
      0 < ρ.re ∧ ρ.re < 1 ∧ 0 < ρ.im ∧ T < ρ.im} =>
        (ZeroCount1623.mult χ ρ.val : ℝ) * w ρ.val) ↔
    Summable (fun ρ : {ρ : ℂ // DirichletCharacter.LFunction χ.primitiveCharacter ρ = 0 ∧
      0 < ρ.re ∧ ρ.re < 1 ∧ 0 < ρ.im ∧ T < ρ.im} =>
        (ZeroCount1623.mult χ.primitiveCharacter ρ.val : ℝ) * w ρ.val) := by
  let ψ := χ.primitiveCharacter
  have hd : χ.conductor ∣ q := DirichletCharacter.conductor_dvd_level χ
  have hχeq : DirichletCharacter.changeLevel hd ψ = χ :=
    DirichletCharacter.changeLevel_primitiveCharacter χ
  let Iψ := {ρ : ℂ // DirichletCharacter.LFunction ψ ρ = 0 ∧
      0 < ρ.re ∧ ρ.re < 1 ∧ 0 < ρ.im ∧ T < ρ.im}
  let Iχ := {ρ : ℂ // DirichletCharacter.LFunction χ ρ = 0 ∧
      0 < ρ.re ∧ ρ.re < 1 ∧ 0 < ρ.im ∧ T < ρ.im}
  let e : Iχ ≃ Iψ := {
    toFun := fun ρ => ⟨ρ.val, by
      refine ⟨?_, ρ.property.2.1, ρ.property.2.2.1, ρ.property.2.2.2.1,
        ρ.property.2.2.2.2⟩
      have h0 : DirichletCharacter.LFunction (DirichletCharacter.changeLevel hd ψ) ρ.val = 0 := by
        rw [hχeq]
        exact ρ.property.1
      exact (lfunctionChangeLevelZero_x8f3v hd ψ ρ.property.2.1
        ρ.property.2.2.1).mp h0⟩
    invFun := fun ρ => ⟨ρ.val, by
      refine ⟨?_, ρ.property.2.1, ρ.property.2.2.1, ρ.property.2.2.2.1,
        ρ.property.2.2.2.2⟩
      have h0 : DirichletCharacter.LFunction (DirichletCharacter.changeLevel hd ψ) ρ.val = 0 :=
        (lfunctionChangeLevelZero_x8f3v hd ψ ρ.property.2.1
          ρ.property.2.2.1).mpr ρ.property.1
      rwa [hχeq] at h0⟩
    left_inv := fun ρ => Subtype.ext rfl
    right_inv := fun ρ => Subtype.ext rfl }
  have hf : (fun ρ : Iχ => (ZeroCount1623.mult χ ρ.val : ℝ) * w ρ.val) =
      fun ρ : Iχ => (ZeroCount1623.mult ψ (e ρ).val : ℝ) * w (e ρ).val := by
    funext ρ
    change (ZeroCount1623.mult χ ρ.val : ℝ) * w ρ.val =
      (ZeroCount1623.mult ψ ρ.val : ℝ) * w ρ.val
    have hm := lfunctionChangeLevelMult_x8f3v hd ψ ρ.property.2.1 ρ.property.2.2.1
    rw [hχeq] at hm
    rw [hm]
  change Summable (fun ρ : Iχ => (ZeroCount1623.mult χ ρ.val : ℝ) * w ρ.val) ↔
    Summable (fun ρ : Iψ => (ZeroCount1623.mult ψ ρ.val : ℝ) * w ρ.val)
  rw [hf]
  exact e.summable_iff (f := fun ρ : Iψ => (ZeroCount1623.mult ψ ρ.val : ℝ) * w ρ.val)

private theorem summablePositiveExpPrimitive_x8f3v {q : ℕ} [NeZero q]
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

private theorem summablePositiveGaussianPrimitive_x8f3v {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive) (δ T : ℝ) :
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
              Real.exp (-0.1065 * (ρ.val.im / (π * |δ|)) ^ 2)) = fun _ => (0 : ℝ) := by
      funext ρ
      simp [hδ]
    rw [h0]
    exact summable_zero
  · simp only [if_neg hδ]
    let I0 := {ρ : ℂ // DirichletCharacter.LFunction χ ρ = 0 ∧
      0 < ρ.re ∧ ρ.re < 1 ∧ 0 < ρ.im ∧ T < ρ.im}
    let T' := max T 1
    have hT' : (1 : ℝ) ≤ T' := le_max_right _ _
    obtain ⟨C, hC⟩ := SplitGaussian123.tail_shell_count_exists_quadratic χ hχ T'
    have hsum_all := SplitGaussian123.tail_envelope_summable_of_shell_count
      (χ := χ) (δ := δ) (T := T') (C := C) hT' hC
    have hsum_env : Summable (fun ρ : {ρ : ℂ // DirichletCharacter.LFunction χ ρ = 0 ∧
        0 < ρ.re ∧ ρ.re < 1 ∧ T' < |ρ.im|} =>
          (ZeroCount1623.mult χ ρ.val : ℝ) *
            (Real.exp (-0.1598 * |ρ.val.im|) +
              if δ = 0 then 0 else
                Real.exp (-0.1065 * (|ρ.val.im| / (π * |δ|)) ^ 2))) := by
      simpa using hsum_all
    let low : Set I0 := {ρ | ρ.val.im ≤ T'}
    have hlow : Summable (fun ρ : low =>
        (ZeroCount1623.mult χ ρ.val.val : ℝ) *
          Real.exp (-0.1065 * (ρ.val.val.im / (π * |δ|)) ^ 2)) := by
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
      have hcomp := hsum_env.comp_injective hinj
      refine Summable.of_nonneg_of_le (f := fun ρ : (lowᶜ : Set I0) =>
          (ZeroCount1623.mult χ ρ.val.val : ℝ) *
            (Real.exp (-0.1598 * |(e ρ).val.im|) +
              if δ = 0 then 0 else
                Real.exp (-0.1065 * (|(e ρ).val.im| / (π * |δ|)) ^ 2)))
        (fun ρ => ?_) (fun ρ => ?_) hcomp
      · exact mul_nonneg (Nat.cast_nonneg _) (Real.exp_pos _).le
      · dsimp only [Function.comp_apply, e]
        rw [if_neg hδ, abs_of_pos ρ.val.property.2.2.2.1]
        have h1 : Real.exp (-0.1065 * (ρ.val.val.im / (π * |δ|)) ^ 2) ≤
            Real.exp (-0.1598 * ρ.val.val.im) +
              Real.exp (-0.1065 * (ρ.val.val.im / (π * |δ|)) ^ 2) := by
          linarith [Real.exp_pos (-0.1598 * ρ.val.val.im)]
        exact mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg _)
    exact (summable_subtype_and_compl
      (f := fun ρ : I0 => (ZeroCount1623.mult χ ρ.val : ℝ) *
        Real.exp (-0.1065 * (ρ.val.im / (π * |δ|)) ^ 2)) (s := low)).mp ⟨hlow, hhigh⟩

/-- LEAF. Summability of the two-sided mass.  The multiplicity weighted Mellin
mass of strip zeros whose imaginary part has absolute value above the cutoff T
is summable.  This is the summability step for the left side of the target and
makes no inequality and no pairing claim. -/
theorem summable_two_sided_mass_F6517 {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (δ T : ℝ) :
    Summable (fun ρ : {ρ : ℂ // DirichletCharacter.LFunction χ ρ = 0 ∧
      0 < ρ.re ∧ ρ.re < 1 ∧ T < |ρ.im|} => mellinMassTerm χ δ ρ.val) := by
  haveI : NeZero χ.conductor := ⟨DirichletCharacter.conductor_ne_zero χ⟩
  let ψ := χ.primitiveCharacter
  have hd : χ.conductor ∣ q := DirichletCharacter.conductor_dvd_level χ
  have hχeq : DirichletCharacter.changeLevel hd ψ = χ :=
    DirichletCharacter.changeLevel_primitiveCharacter χ
  have hψ : ψ.IsPrimitive := DirichletCharacter.primitiveCharacter_isPrimitive χ
  let Iψ := {ρ : ℂ // DirichletCharacter.LFunction ψ ρ = 0 ∧
      0 < ρ.re ∧ ρ.re < 1 ∧ T < |ρ.im|}
  let Iχ := {ρ : ℂ // DirichletCharacter.LFunction χ ρ = 0 ∧
      0 < ρ.re ∧ ρ.re < 1 ∧ T < |ρ.im|}
  let e : Iχ ≃ Iψ := {
    toFun := fun ρ => ⟨ρ.val, by
      refine ⟨?_, ρ.property.2.1, ρ.property.2.2.1, ρ.property.2.2.2⟩
      have h0 : DirichletCharacter.LFunction (DirichletCharacter.changeLevel hd ψ) ρ.val = 0 := by
        rw [hχeq]
        exact ρ.property.1
      exact (lfunctionChangeLevelZero_x8f3v hd ψ ρ.property.2.1
        ρ.property.2.2.1).mp h0⟩
    invFun := fun ρ => ⟨ρ.val, by
      refine ⟨?_, ρ.property.2.1, ρ.property.2.2.1, ρ.property.2.2.2⟩
      have h0 : DirichletCharacter.LFunction (DirichletCharacter.changeLevel hd ψ) ρ.val = 0 :=
        (lfunctionChangeLevelZero_x8f3v hd ψ ρ.property.2.1
          ρ.property.2.2.1).mpr ρ.property.1
      rwa [hχeq] at h0⟩
    left_inv := fun ρ => Subtype.ext rfl
    right_inv := fun ρ => Subtype.ext rfl }
  have hf : (fun ρ : Iχ => mellinMassTerm χ δ ρ.val) =
      fun ρ : Iχ => mellinMassTerm ψ δ (e ρ).val := by
    funext ρ
    change mellinMassTerm χ δ ρ.val = mellinMassTerm ψ δ ρ.val
    unfold mellinMassTerm
    have hm := lfunctionChangeLevelMult_x8f3v hd ψ ρ.property.2.1 ρ.property.2.2.1
    rw [hχeq] at hm
    change (ZeroCount1623.mult χ ρ.val : ℝ) * ‖gaussianMellin δ ρ.val‖ =
      (ZeroCount1623.mult ψ ρ.val : ℝ) * ‖gaussianMellin δ ρ.val‖
    rw [hm]
  change Summable (fun ρ : Iχ => mellinMassTerm χ δ ρ.val)
  rw [hf]
  exact (e.summable_iff (f := fun ρ : Iψ => mellinMassTerm ψ δ ρ.val)).mpr
    (SplitGaussian123.tail_mass_summable_all_shifts ψ hψ δ T)

/-- LEAF. Summability of the positive-side mass.  The multiplicity weighted
Mellin mass of strip zeros with positive imaginary part above the cutoff T is
summable.  This is the summability step for the one-sided mass used in the
pairing step. -/
theorem summable_positive_mass_F6517 {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (δ T : ℝ) :
    Summable (fun ρ : {ρ : ℂ // DirichletCharacter.LFunction χ ρ = 0 ∧
      0 < ρ.re ∧ ρ.re < 1 ∧ 0 < ρ.im ∧ T < ρ.im} => mellinMassTerm χ δ ρ.val) := by
  let Ipos := {ρ : ℂ // DirichletCharacter.LFunction χ ρ = 0 ∧
      0 < ρ.re ∧ ρ.re < 1 ∧ 0 < ρ.im ∧ T < ρ.im}
  let Iall := {ρ : ℂ // DirichletCharacter.LFunction χ ρ = 0 ∧
      0 < ρ.re ∧ ρ.re < 1 ∧ T < |ρ.im|}
  let e : Ipos → Iall := fun ρ =>
    ⟨ρ.val, ρ.property.1, ρ.property.2.1, ρ.property.2.2.1, by
      rw [abs_of_pos ρ.property.2.2.2.1]
      exact ρ.property.2.2.2.2⟩
  have hinj : Function.Injective e := by
    intro a b h
    exact Subtype.ext (congrArg (fun z : Iall => z.val) h)
  let f : Iall → ℝ := fun ρ => mellinMassTerm χ δ ρ.val
  let g : Ipos → ℝ := fun ρ => mellinMassTerm χ δ ρ.val
  have hf : Summable f := summable_two_sided_mass_F6517 χ δ T
  have hcomp : Summable (f ∘ e) := hf.comp_injective hinj
  change Summable g
  refine hcomp.congr (fun ρ => ?_)
  simp only [Function.comp_apply, e, f, g]

/-- LEAF. Two-sided mass pairing bound.  The multiplicity weighted Mellin mass
over strip zeros above the cutoff in absolute value is at most twice the mass
over strip zeros with positive imaginary part above the cutoff.  This is the
two-sided to one-sided pairing step and contains no branch envelope. -/
theorem two_sided_mass_pairing_le_F6517 {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (δ T : ℝ) :
    (∑' ρ : {ρ : ℂ // DirichletCharacter.LFunction χ ρ = 0 ∧
      0 < ρ.re ∧ ρ.re < 1 ∧ T < |ρ.im|}, mellinMassTerm χ δ ρ.val) ≤
      2 * (∑' ρ : {ρ : ℂ // DirichletCharacter.LFunction χ ρ = 0 ∧
        0 < ρ.re ∧ ρ.re < 1 ∧ 0 < ρ.im ∧ T < ρ.im}, mellinMassTerm χ δ ρ.val) := by
  sorry

/-- LEAF. Summability of the positive exponential branch.  The multiplicity
weighted exponential decay of the positive imaginary part of strip zeros above
T is summable.  This is the convergence step for the first branch on the right
side of the target. -/
theorem summable_positive_exp_branch_F6517 {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (T : ℝ) :
    Summable (fun ρ : {ρ : ℂ // DirichletCharacter.LFunction χ ρ = 0 ∧
      0 < ρ.re ∧ ρ.re < 1 ∧ 0 < ρ.im ∧ T < ρ.im} =>
        (ZeroCount1623.mult χ ρ.val : ℝ) * Real.exp (-0.1598 * ρ.val.im)) := by
  haveI : NeZero χ.conductor := ⟨DirichletCharacter.conductor_ne_zero χ⟩
  let w : ℂ → ℝ := fun z => Real.exp (-0.1598 * z.im)
  change Summable (fun ρ : {ρ : ℂ // DirichletCharacter.LFunction χ ρ = 0 ∧
      0 < ρ.re ∧ ρ.re < 1 ∧ 0 < ρ.im ∧ T < ρ.im} =>
        (ZeroCount1623.mult χ ρ.val : ℝ) * w ρ.val)
  rw [summablePositivePrimitiveIff_x8f3v χ T w]
  exact summablePositiveExpPrimitive_x8f3v χ.primitiveCharacter
    χ.primitiveCharacter_isPrimitive T

/-- LEAF. Summability of the positive Gaussian branch.  The multiplicity
weighted Gaussian decay of the positive imaginary part of strip zeros above T
is summable; at zero shift the summand is identically zero.  This is the
convergence step for the second branch on the right side of the target. -/
theorem summable_positive_gaussian_branch_F6517 {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (δ T : ℝ) :
    Summable (fun ρ : {ρ : ℂ // DirichletCharacter.LFunction χ ρ = 0 ∧
      0 < ρ.re ∧ ρ.re < 1 ∧ 0 < ρ.im ∧ T < ρ.im} =>
        (ZeroCount1623.mult χ ρ.val : ℝ) *
          if δ = 0 then 0 else
            Real.exp (-0.1065 * (ρ.val.im / (π * |δ|)) ^ 2)) := by
  haveI : NeZero χ.conductor := ⟨DirichletCharacter.conductor_ne_zero χ⟩
  let w : ℂ → ℝ := fun z =>
    if δ = 0 then 0 else Real.exp (-0.1065 * (z.im / (π * |δ|)) ^ 2)
  change Summable (fun ρ : {ρ : ℂ // DirichletCharacter.LFunction χ ρ = 0 ∧
      0 < ρ.re ∧ ρ.re < 1 ∧ 0 < ρ.im ∧ T < ρ.im} =>
        (ZeroCount1623.mult χ ρ.val : ℝ) * w ρ.val)
  rw [summablePositivePrimitiveIff_x8f3v χ T w]
  exact summablePositiveGaussianPrimitive_x8f3v χ.primitiveCharacter
    χ.primitiveCharacter_isPrimitive δ T

/-- LEAF. Halved positive mass envelope bound.  The positive-side Mellin mass
above the cutoff T is at most 2.113 times the sum of the two multiplicity
weighted branch sums over positive-imaginary strip zeros above T.  This is the
halved counting step: the factor two from the pairing leaf together with the
factor 2.113 here gives the constant 4.226 of the target. -/
theorem positive_mass_half_branches_le_F6517 {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (δ T : ℝ) :
    (∑' ρ : {ρ : ℂ // DirichletCharacter.LFunction χ ρ = 0 ∧
      0 < ρ.re ∧ ρ.re < 1 ∧ 0 < ρ.im ∧ T < ρ.im}, mellinMassTerm χ δ ρ.val) ≤
      2.113 * ((∑' ρ : {ρ : ℂ // DirichletCharacter.LFunction χ ρ = 0 ∧
        0 < ρ.re ∧ ρ.re < 1 ∧ 0 < ρ.im ∧ T < ρ.im},
          (ZeroCount1623.mult χ ρ.val : ℝ) * Real.exp (-0.1598 * ρ.val.im)) +
        (∑' ρ : {ρ : ℂ // DirichletCharacter.LFunction χ ρ = 0 ∧
          0 < ρ.re ∧ ρ.re < 1 ∧ 0 < ρ.im ∧ T < ρ.im},
          (ZeroCount1623.mult χ ρ.val : ℝ) *
            if δ = 0 then 0 else
              Real.exp (-0.1065 * (ρ.val.im / (π * |δ|)) ^ 2))) := by
  sorry

/-- Assembly of the split.  Its statement after the name is the target
statement exactly.  The two-sided mass is bounded by twice the positive-side
mass, and the positive-side mass is bounded by 2.113 times the two positive
branch sums, so the constants combine to 4.226. -/
theorem tail_mass_two_sided_to_branches_F6517_split {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (δ T : ℝ) : (∑' ρ : {ρ : ℂ // DirichletCharacter.LFunction χ ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1 ∧ T < |ρ.im|}, mellinMassTerm χ δ ρ.val) ≤ 4.226 * ((∑' ρ : {ρ : ℂ // DirichletCharacter.LFunction χ ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1 ∧ 0 < ρ.im ∧ T < ρ.im}, (ZeroCount1623.mult χ ρ.val : ℝ) * Real.exp (-0.1598 * ρ.val.im)) + (∑' ρ : {ρ : ℂ // DirichletCharacter.LFunction χ ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1 ∧ 0 < ρ.im ∧ T < ρ.im}, (ZeroCount1623.mult χ ρ.val : ℝ) * if δ = 0 then 0 else Real.exp (-0.1065 * (ρ.val.im / (π * |δ|)) ^ 2))) := by
  have hpair := two_sided_mass_pairing_le_F6517 χ δ T
  have hhalf := positive_mass_half_branches_le_F6517 χ δ T
  calc
    (∑' ρ : {ρ : ℂ // DirichletCharacter.LFunction χ ρ = 0 ∧
      0 < ρ.re ∧ ρ.re < 1 ∧ T < |ρ.im|}, mellinMassTerm χ δ ρ.val) ≤
      2 * (∑' ρ : {ρ : ℂ // DirichletCharacter.LFunction χ ρ = 0 ∧
        0 < ρ.re ∧ ρ.re < 1 ∧ 0 < ρ.im ∧ T < ρ.im}, mellinMassTerm χ δ ρ.val) := hpair
    _ ≤ 2 * (2.113 * ((∑' ρ : {ρ : ℂ // DirichletCharacter.LFunction χ ρ = 0 ∧
        0 < ρ.re ∧ ρ.re < 1 ∧ 0 < ρ.im ∧ T < ρ.im},
          (ZeroCount1623.mult χ ρ.val : ℝ) * Real.exp (-0.1598 * ρ.val.im)) +
        (∑' ρ : {ρ : ℂ // DirichletCharacter.LFunction χ ρ = 0 ∧
          0 < ρ.re ∧ ρ.re < 1 ∧ 0 < ρ.im ∧ T < ρ.im},
          (ZeroCount1623.mult χ ρ.val : ℝ) *
            if δ = 0 then 0 else
              Real.exp (-0.1065 * (ρ.val.im / (π * |δ|)) ^ 2)))) :=
      mul_le_mul_of_nonneg_left hhalf (by norm_num)
    _ = ((2 : ℝ) * 2.113) * ((∑' ρ : {ρ : ℂ // DirichletCharacter.LFunction χ ρ = 0 ∧
        0 < ρ.re ∧ ρ.re < 1 ∧ 0 < ρ.im ∧ T < ρ.im},
          (ZeroCount1623.mult χ ρ.val : ℝ) * Real.exp (-0.1598 * ρ.val.im)) +
        (∑' ρ : {ρ : ℂ // DirichletCharacter.LFunction χ ρ = 0 ∧
          0 < ρ.re ∧ ρ.re < 1 ∧ 0 < ρ.im ∧ T < ρ.im},
          (ZeroCount1623.mult χ ρ.val : ℝ) *
            if δ = 0 then 0 else
              Real.exp (-0.1065 * (ρ.val.im / (π * |δ|)) ^ 2))) := by ring
    _ = 4.226 * ((∑' ρ : {ρ : ℂ // DirichletCharacter.LFunction χ ρ = 0 ∧
        0 < ρ.re ∧ ρ.re < 1 ∧ 0 < ρ.im ∧ T < ρ.im},
          (ZeroCount1623.mult χ ρ.val : ℝ) * Real.exp (-0.1598 * ρ.val.im)) +
        (∑' ρ : {ρ : ℂ // DirichletCharacter.LFunction χ ρ = 0 ∧
          0 < ρ.re ∧ ρ.re < 1 ∧ 0 < ρ.im ∧ T < ρ.im},
          (ZeroCount1623.mult χ ρ.val : ℝ) *
            if δ = 0 then 0 else
              Real.exp (-0.1065 * (ρ.val.im / (π * |δ|)) ^ 2))) := by
      have hcoef : (2 : ℝ) * 2.113 = 4.226 := by norm_num
      rw [hcoef]

end LeanLab.HelfgottMajor.MainTail123
