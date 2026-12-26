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

/-- LEAF: Step one of the proof, the reduction to the primitive character. The multiplicity
of `1 / 2` as a zero of `L(s, χ)` equals the multiplicity of `1 / 2` as a zero of the
`L`-function of the primitive character underlying `χ`, since the imprimitive `L`-function is
the primitive one multiplied by a finite product of Euler factors that is analytic and
nonzero at `1 / 2`. -/
theorem real_zero_mult_center_eq_primitive (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q)
    [NeZero χ.conductor] :
    ZeroCount1623.mult χ (1 / 2 : ℂ) =
      ZeroCount1623.mult χ.primitiveCharacter (1 / 2 : ℂ) := by
  sorry

/-- LEAF: Step two of the proof, the vanishing case at the central point. For a primitive
Dirichlet character `χ` whose `L`-function vanishes at `1 / 2`, the multiplicity of that zero
is at most one, so the central vanishing of a primitive `L`-function is at most simple. -/
theorem real_zero_mult_center_le_one_of_primitive_zero (q : ℕ) [NeZero q]
    (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive)
    (hz : DirichletCharacter.LFunction χ (1 / 2 : ℂ) = 0) :
    ZeroCount1623.mult χ (1 / 2 : ℂ) ≤ 1 := by
  sorry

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
