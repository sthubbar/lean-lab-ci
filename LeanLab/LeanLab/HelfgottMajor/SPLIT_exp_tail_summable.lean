import LeanLab.HelfgottMajor.DecompF1602
import LeanLab.HelfgottMajor.FALSE_feed1122_exp_branch_tsum_le

/-!
Convergence supplies for the exponential tail in P0014 displays 4.34 and 4.35, page 41.
The two signs use the character and its inverse.
AI wrote this Lean code. Binary Goldbach is open.
-/

namespace LeanLab.HelfgottMajor.Decomp269c

open Real
open scoped ComplexConjugate

/-- LEAF. Class MEDIUM. The exponential branch of P0014 display 4.34 on page 41
is summable with multiplicities over both signs of the ordinate. Apply the one-sided
Jensen bound to each sign, using conjugation for the negative ordinates. -/
theorem exp_tail_weighted_summable (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q)
    (T : ℝ) (hT : 0 ≤ T) :
    Summable (fun ρ : {ρ : ℂ // DirichletCharacter.LFunction χ ρ = 0 ∧
        0 < ρ.re ∧ ρ.re < 1 ∧ T < |ρ.im|} =>
          (ZeroCount1623.mult χ ρ.val : ℝ) * exp (-0.1598 * |ρ.val.im|)) := by
  let I := {ρ : ℂ // DirichletCharacter.LFunction χ ρ = 0 ∧
    0 < ρ.re ∧ ρ.re < 1 ∧ T < |ρ.im|}
  let J (ψ : DirichletCharacter ℂ q) := {ρ : ℂ //
    DirichletCharacter.LFunction ψ ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1 ∧ 0 < ρ.im ∧ T < ρ.im}
  let P : Set I := {ρ | 0 < ρ.val.im}
  let w (ρ : I) := (ZeroCount1623.mult χ ρ.val : ℝ) * exp (-0.1598 * |ρ.val.im|)
  change Summable w
  have posHeight (ρ : P) : T < ρ.val.val.im := by
    have him : 0 < ρ.val.val.im := ρ.property
    simpa only [abs_of_pos him] using ρ.val.property.2.2.2
  let p (ρ : P) : J χ :=
    ⟨ρ.val.val, ρ.val.property.1, ρ.val.property.2.1, ρ.val.property.2.2.1,
      ρ.property, posHeight ρ⟩
  have hp : Function.Injective p := by
    intro x y h
    apply Subtype.ext
    apply Subtype.ext
    exact congrArg (fun z : J χ => z.val) h
  have hplus : Summable (fun ρ : P => w ρ.val) := by
    refine ((SplitGaussian123.exp_branch_summable q χ T).comp_injective hp).congr ?_
    intro ρ
    have him : 0 < ρ.val.val.im := ρ.property
    simp only [Function.comp_apply, p, w, abs_of_pos him]
  have negIm (ρ : (Pᶜ : Set I)) : ρ.val.val.im ≤ 0 := le_of_not_gt ρ.property
  have negHeight (ρ : (Pᶜ : Set I)) : T < -ρ.val.val.im := by
    simpa only [abs_of_nonpos (negIm ρ)] using ρ.val.property.2.2.2
  have neOne (ρ : I) : ρ.val ≠ 1 := by
    intro h
    have hre := ρ.property.2.2.1
    simp [h] at hre
  let n (ρ : (Pᶜ : Set I)) : J χ⁻¹ :=
    ⟨conj ρ.val.val, by rw [ZeroCount1623.LFunction_inv_conj χ (neOne ρ.val),
          ρ.val.property.1, map_zero],
      by simpa using ρ.val.property.2.1, by simpa using ρ.val.property.2.2.1,
      by simpa using hT.trans_lt (negHeight ρ), by simpa using negHeight ρ⟩
  have hn : Function.Injective n := by
    intro x y h
    apply Subtype.ext
    apply Subtype.ext
    exact (starRingEnd ℂ).injective (congrArg Subtype.val h)
  have hminus : Summable (fun ρ : (Pᶜ : Set I) => w ρ.val) := by
    refine ((SplitGaussian123.exp_branch_summable q χ⁻¹ T).comp_injective hn).congr ?_
    intro ρ
    simp only [Function.comp_apply, n, w, ZeroCount1623.mult_inv_conj χ (neOne ρ.val),
      Complex.conj_im, abs_of_nonpos (negIm ρ)]
  exact Summable.add_compl hplus hminus

/-- LEAF. Class EASY. The unweighted convergence half of the exponential counting
split of P0014 display 4.35 on page 41. Each zero has analytic order at least one. -/
theorem exp_tail_unweighted_summable (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q)
    (T : ℝ) (hT : 100 ≤ T) :
    Summable (fun ρ : {ρ : ℂ // DirichletCharacter.LFunction χ ρ = 0 ∧
        0 < ρ.re ∧ ρ.re < 1 ∧ T < |ρ.im|} => exp (-0.1598 * |ρ.val.im|)) := by
  refine Summable.of_nonneg_of_le (fun ρ => (exp_pos _).le) (fun ρ => ?_)
    (exp_tail_weighted_summable q χ T (by linarith))
  have h : (1 : ℝ) ≤ ZeroCount1623.mult χ ρ.val := by
    exact_mod_cast Feed1122ExpBranch.one_le_mult_feed χ ρ.property.1 ρ.property.2.2.1
  simpa only [one_mul] using mul_le_mul_of_nonneg_right h (exp_pos _).le

end LeanLab.HelfgottMajor.Decomp269c
