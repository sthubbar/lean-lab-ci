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

/-- LEAF. Summability of the two-sided mass.  The multiplicity weighted Mellin
mass of strip zeros whose imaginary part has absolute value above the cutoff T
is summable.  This is the summability step for the left side of the target and
makes no inequality and no pairing claim. -/
theorem summable_two_sided_mass_F6517 {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (δ T : ℝ) :
    Summable (fun ρ : {ρ : ℂ // DirichletCharacter.LFunction χ ρ = 0 ∧
      0 < ρ.re ∧ ρ.re < 1 ∧ T < |ρ.im|} => mellinMassTerm χ δ ρ.val) := by
  sorry

/-- LEAF. Summability of the positive-side mass.  The multiplicity weighted
Mellin mass of strip zeros with positive imaginary part above the cutoff T is
summable.  This is the summability step for the one-sided mass used in the
pairing step. -/
theorem summable_positive_mass_F6517 {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (δ T : ℝ) :
    Summable (fun ρ : {ρ : ℂ // DirichletCharacter.LFunction χ ρ = 0 ∧
      0 < ρ.re ∧ ρ.re < 1 ∧ 0 < ρ.im ∧ T < ρ.im} => mellinMassTerm χ δ ρ.val) := by
  sorry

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
  sorry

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
  sorry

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
