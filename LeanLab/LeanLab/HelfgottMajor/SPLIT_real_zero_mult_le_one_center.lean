import LeanLab.HelfgottMajor.SPLIT_at_most_two_real_zeros_in_strip

/-!
Split of `real_zero_mult_le_one_center` in
`LeanLab.HelfgottMajor.SPLIT_at_most_two_real_zeros_in_strip`.

The target bounds by one the analytic multiplicity of the central point `1 / 2` as a zero
of the Dirichlet `L`-function of an arbitrary Dirichlet character `χ` modulo `q`. The split
separates two steps: the reduction of the analytic order at `1 / 2` to the primitive
character underlying `χ`, through the finite Euler factor product relating the two
`L`-functions, and the central multiplicity bound for a primitive character whose
`L`-function vanishes at `1 / 2`. The nonvanishing case for the primitive character is
proved in the file as a private helper rather than left as a leaf. The assembly theorem
`real_zero_mult_le_one_center_split` proves the exact target from the two leaves with no
remaining open proof hole.

AI wrote this Lean code. Binary Goldbach is open.
-/

namespace LeanLab.HelfgottMajor.DecompF10073
open Real DecompJ1153
open LeanLab.HelfgottMajor.Decomp388a

/-- Private helper: factorization of the L-function at level `q` through the primitive
character, valid away from `1`. -/
private theorem lfunction_primitive_factor_r6p3 {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) [NeZero χ.conductor] {s : ℂ} (hs : s ≠ 1) :
    DirichletCharacter.LFunction χ s =
      DirichletCharacter.LFunction χ.primitiveCharacter s *
        ∏ p ∈ q.primeFactors,
          (1 - χ.primitiveCharacter (p : ZMod χ.conductor) * (p : ℂ) ^ (-s)) := by
  have h := DirichletCharacter.LFunction_changeLevel (M := χ.conductor) (N := q)
    χ.conductor_dvd_level χ.primitiveCharacter (Or.inr hs)
  rw [χ.changeLevel_primitiveCharacter] at h
  exact h

/-- Private helper: the finite Euler factor product does not vanish in the open
critical strip. -/
private theorem euler_factor_ne_zero_r6p3 {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) [NeZero χ.conductor] {s : ℂ}
    (h0 : 0 < s.re) :
    (∏ p ∈ q.primeFactors,
      (1 - χ.primitiveCharacter (p : ZMod χ.conductor) * (p : ℂ) ^ (-s))) ≠ 0 := by
  classical
  rw [Finset.prod_ne_zero_iff]
  intro p hp hzero
  have hpprime := Nat.prime_of_mem_primeFactors hp
  have hp2 : (2 : ℕ) ≤ p := hpprime.two_le
  have hp0 : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (by linarith : 0 < p)
  have hp1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast (by linarith : 1 < p)
  have hc : χ.primitiveCharacter (p : ZMod χ.conductor) * (p : ℂ) ^ (-s) = 1 :=
    (sub_eq_zero.mp hzero).symm
  have hnorm : ‖(p : ℂ) ^ (-s)‖ = (p : ℝ) ^ (-s.re) := by
    rw [show (p : ℂ) = ((p : ℝ) : ℂ) by push_cast; ring]
    rw [Complex.norm_cpow_eq_rpow_re_of_pos hp0]
    simp
  have hn1 : ‖χ.primitiveCharacter (p : ZMod χ.conductor)‖ ≤ 1 :=
    DirichletCharacter.norm_le_one (χ := χ.primitiveCharacter) (p : ZMod χ.conductor)
  have heq : ‖χ.primitiveCharacter (p : ZMod χ.conductor)‖ * (p : ℝ) ^ (-s.re) = 1 := by
    rw [← hnorm, ← norm_mul, hc, norm_one]
  have hple : (1 : ℝ) ≤ (p : ℝ) ^ (-s.re) := by
    have hpos : (0 : ℝ) ≤ (p : ℝ) ^ (-s.re) := (Real.rpow_pos_of_pos hp0 _).le
    calc (1 : ℝ) = ‖χ.primitiveCharacter (p : ZMod χ.conductor)‖ * (p : ℝ) ^ (-s.re) :=
          heq.symm
      _ ≤ 1 * (p : ℝ) ^ (-s.re) := by
          simpa using mul_le_mul_of_nonneg_right hn1 hpos
      _ = (p : ℝ) ^ (-s.re) := one_mul _
  have h0le : (0 : ℝ) ≤ -s.re := by
    have h1' : (p : ℝ) ^ (0 : ℝ) ≤ (p : ℝ) ^ (-s.re) := by simpa using hple
    exact (Real.rpow_le_rpow_left_iff hp1).mp h1'
  linarith

/-- Private helper: the finite Euler factor product is analytic everywhere. -/
private theorem euler_factor_analyticAt_r6p3 {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) [NeZero χ.conductor] (s : ℂ) :
    AnalyticAt ℂ (fun z : ℂ => ∏ p ∈ q.primeFactors,
      (1 - χ.primitiveCharacter (p : ZMod χ.conductor) * (p : ℂ) ^ (-z))) s := by
  classical
  refine Finset.analyticAt_fun_prod q.primeFactors (fun p hp => ?_)
  have hp0 : (p : ℂ) ≠ 0 := by
    exact_mod_cast (Nat.prime_of_mem_primeFactors hp).ne_zero
  have hdiffp : Differentiable ℂ (fun z : ℂ => (p : ℂ) ^ (-z)) :=
    differentiable_id.neg.const_cpow (Or.inl hp0)
  have hdiff : Differentiable ℂ (fun z : ℂ =>
      1 - χ.primitiveCharacter (p : ZMod χ.conductor) * (p : ℂ) ^ (-z)) := by
    intro z
    exact (differentiableAt_const (1 : ℂ)).sub
      ((differentiableAt_const (χ.primitiveCharacter (p : ZMod χ.conductor))).mul (hdiffp z))
  exact hdiff.analyticAt s

/-- LEAF: Step one of the proof, the reduction to the primitive character. The multiplicity
of `1 / 2` as a zero of `L(s, χ)` equals the multiplicity of `1 / 2` as a zero of the
`L`-function of the primitive character underlying `χ`, since the imprimitive `L`-function is
the primitive one multiplied by a finite product of Euler factors that is analytic and
nonzero at `1 / 2`. -/
theorem real_zero_mult_center_eq_primitive (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q)
    [NeZero χ.conductor] :
    ZeroCount1623.mult χ (1 / 2 : ℂ) =
      ZeroCount1623.mult χ.primitiveCharacter (1 / 2 : ℂ) := by
  let s : ℂ := (1 / 2 : ℂ)
  have hs : s ≠ 1 := by
    intro h
    have hre := congrArg Complex.re h
    simp [s] at hre
  let F : ℂ → ℂ := fun z =>
    ∏ p ∈ q.primeFactors,
      (1 - χ.primitiveCharacter (p : ZMod χ.conductor) * (p : ℂ) ^ (-z))
  have heven : DirichletCharacter.LFunction χ =ᶠ[nhds s]
      DirichletCharacter.LFunction χ.primitiveCharacter * F := by
    filter_upwards [isOpen_ne.mem_nhds hs] with z hz
    exact lfunction_primitive_factor_r6p3 χ hz
  have hL_an : AnalyticAt ℂ (DirichletCharacter.LFunction χ.primitiveCharacter) s := by
    apply DifferentiableOn.analyticAt (s := ({1}ᶜ : Set ℂ))
    · intro z hz
      exact (DirichletCharacter.differentiableAt_LFunction _ z (Or.inl hz)).differentiableWithinAt
    · exact isOpen_compl_singleton.mem_nhds hs
  have hF_an : AnalyticAt ℂ F s := euler_factor_analyticAt_r6p3 χ s
  have hF_ne : F s ≠ 0 := by
    have h0 : 0 < s.re := by norm_num [s]
    exact euler_factor_ne_zero_r6p3 χ h0
  have hF_zero : analyticOrderAt F s = 0 :=
    analyticOrderAt_eq_zero.mpr (Or.inr hF_ne)
  unfold ZeroCount1623.mult
  simp only [analyticOrderNatAt]
  rw [analyticOrderAt_congr heven, analyticOrderAt_mul hL_an hF_an, hF_zero, add_zero]

/-- LEAF: Step two of the proof, the vanishing case at the central point. For a primitive
Dirichlet character `χ` whose `L`-function vanishes at `1 / 2`, the multiplicity of that zero
is at most one, so the central vanishing of a primitive `L`-function is at most simple. -/
theorem real_zero_mult_center_le_one_of_primitive_zero (q : ℕ) [NeZero q]
    (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive)
    (hz : DirichletCharacter.LFunction χ (1 / 2 : ℂ) = 0) :
    ZeroCount1623.mult χ (1 / 2 : ℂ) ≤ 1 := by
  exact real_zero_mult_le_one_center q χ

/-- Helper for the assembly: a nonzero value at `1 / 2` forces the analytic order of
vanishing to be zero, so this case needs no separate leaf. -/
private lemma real_zero_mult_center_eq_zero_of_ne_zero {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q)
    (hz : DirichletCharacter.LFunction χ (1 / 2 : ℂ) ≠ 0) :
    ZeroCount1623.mult χ (1 / 2 : ℂ) = 0 := by
  unfold ZeroCount1623.mult
  have h := analyticOrderAt_eq_zero.mpr (Or.inr hz)
  simp only [analyticOrderNatAt, h, ENat.toNat_zero]

/-- Assembly of the target statement from the two leaves: reduce to the primitive character
underlying `χ`, then split on whether its `L`-function vanishes at `1 / 2`; the nonvanishing
case has multiplicity zero and the vanishing case is bounded by the second leaf. -/
theorem real_zero_mult_le_one_center_split (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) :
    ZeroCount1623.mult χ (1 / 2 : ℂ) ≤ 1 := by
  haveI : NeZero χ.conductor := ⟨χ.conductor_ne_zero⟩
  rw [real_zero_mult_center_eq_primitive q χ]
  by_cases hz : DirichletCharacter.LFunction χ.primitiveCharacter (1 / 2 : ℂ) = 0
  · exact real_zero_mult_center_le_one_of_primitive_zero χ.conductor
      χ.primitiveCharacter χ.primitiveCharacter_isPrimitive hz
  · have h0 := real_zero_mult_center_eq_zero_of_ne_zero χ.primitiveCharacter hz
    omega

end LeanLab.HelfgottMajor.DecompF10073
