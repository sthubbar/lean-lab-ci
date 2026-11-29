import LeanLab.HelfgottMajor.SPLIT_negative_bulk_mass_lower_window_le

/-!
Single zero obstructions for the lower window budgets on book Part IV pages 433 and 434.
The two numerical witnesses are recorded in build/task720-numerical-witnesses.json.
The zero and numerical separation hypotheses below are explicit inputs.
This file does not certify those inputs and does not prove an unconditional refutation.
No existing statement or proof is changed.
AI wrote this Lean code. Binary Goldbach is open.
-/

namespace LeanLab.HelfgottMajor.LowerWindowWitness720
open Real MeasureTheory Set
open LeanLab.HelfgottArcs LeanLab.HelfgottMajor.Decomp269a
open LeanLab.HelfgottMajor.Decomp269b

/-- A retained nonnegative atom above the budget refutes a finite indicator sum bound.
This is the finite sum step behind the single zero tests of the source sampling estimates.
-/
theorem not_indicator_bound_of_atom {ι : Type*} [Finite ι] (S : Set ι) (f : ι → ℝ)
    (hf : ∀ i, 0 ≤ f i) (i : ι) (hi : i ∈ S) (B : ℝ) (hB : B < f i) :
    ¬ (∑' j, S.indicator f j) ≤ B := by
  classical
  letI := Fintype.ofFinite ι
  rw [tsum_fintype]
  have h := Finset.single_le_sum (s := Finset.univ) (a := i)
    (f := S.indicator f)
    (fun j _ => Set.indicator_nonneg (fun k _ => hf k) j) (Finset.mem_univ i)
  rw [Set.indicator_of_mem hi] at h
  exact not_le_of_gt (hB.trans_le h)

/-- CONDITIONAL ON an actual strip zero in the far window and its explicit mass separation.
The reported instance has q equal to 17, chi of 3 equal to i, delta equal to 3/10,
T equal to 19/10 and ordinate about minus 1.8945628888364.
Source comparison: book Part IV pages 433 and 434. This is a derived obstruction.
-/
theorem not_far_bound_of_zero (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q)
    (δ T : ℝ)
    (ρ : {ρ : ℂ // DirichletCharacter.LFunction χ ρ = 0 ∧
      0 < ρ.re ∧ ρ.re < 1 ∧ |ρ.im| ≤ T})
    (hρ : ρ.val.im ≤ -(15 / 8) ∧ |ρ.val.im| ≤ 2)
    (hsep : (3 / 16) * (∫ t in (1 : ℝ)..T,
        ‖deriv (gaussianMellin δ) ((1 / 2 : ℂ) - (t : ℝ) * Complex.I)‖ *
          (0.15 * log ((q : ℝ) * t) + 3.389)) < mellinMassTerm χ δ ρ.val) :
    ¬ (∑' z : {ρ : ℂ // DirichletCharacter.LFunction χ ρ = 0 ∧
        0 < ρ.re ∧ ρ.re < 1 ∧ |ρ.im| ≤ T},
        Set.indicator {ρ | ρ.val.im ≤ -(15 / 8) ∧ |ρ.val.im| ≤ 2}
          (fun ρ => mellinMassTerm χ δ ρ.val) z) ≤
      (3 / 16) * (∫ t in (1 : ℝ)..T,
        ‖deriv (gaussianMellin δ) ((1 / 2 : ℂ) - (t : ℝ) * Complex.I)‖ *
          (0.15 * log ((q : ℝ) * t) + 3.389)) := by
  haveI : Finite {ρ : ℂ // DirichletCharacter.LFunction χ ρ = 0 ∧
      0 < ρ.re ∧ ρ.re < 1 ∧ |ρ.im| ≤ T} :=
    (ZeroCount1623.stripZeros_finite χ T).to_subtype
  exact not_indicator_bound_of_atom _ _
    (fun z => mul_nonneg (Nat.cast_nonneg _) (norm_nonneg _)) ρ hρ _ hsep

/-- CONDITIONAL ON an actual strip zero in the near window and its explicit mass separation.
The reported instance has q equal to 19, chi of 2 equal to exp of pi i over 3,
delta equal to 7/20, T equal to 37/20 and ordinate about minus 1.844820282535.
Source comparison: book Part IV pages 433 and 434. This is a derived obstruction.
-/
theorem not_near_bound_of_zero (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q)
    (δ T : ℝ)
    (ρ : {ρ : ℂ // DirichletCharacter.LFunction χ ρ = 0 ∧
      0 < ρ.re ∧ ρ.re < 1 ∧ |ρ.im| ≤ T})
    (hρ : -(15 / 8) < ρ.val.im ∧ ρ.val.im ≤ -(7 / 4) ∧ |ρ.val.im| ≤ 2)
    (hsep : (1 / 2) * ((1 / (2 * π)) * (∫ t in (1 : ℝ)..T,
        ‖gaussianMellin δ ((1 / 2 : ℂ) - (t : ℝ) * Complex.I)‖ *
          log ((q : ℝ) * t / (2 * π)))) +
      (3 / 16) * (∫ t in (1 : ℝ)..T,
        ‖deriv (gaussianMellin δ) ((1 / 2 : ℂ) - (t : ℝ) * Complex.I)‖ *
          (0.15 * log ((q : ℝ) * t) + 3.389)) < mellinMassTerm χ δ ρ.val) :
    ¬ (∑' z : {ρ : ℂ // DirichletCharacter.LFunction χ ρ = 0 ∧
        0 < ρ.re ∧ ρ.re < 1 ∧ |ρ.im| ≤ T},
        Set.indicator {ρ | -(15 / 8) < ρ.val.im ∧ ρ.val.im ≤ -(7 / 4) ∧ |ρ.val.im| ≤ 2}
          (fun ρ => mellinMassTerm χ δ ρ.val) z) ≤
      (1 / 2) * ((1 / (2 * π)) * (∫ t in (1 : ℝ)..T,
        ‖gaussianMellin δ ((1 / 2 : ℂ) - (t : ℝ) * Complex.I)‖ *
          log ((q : ℝ) * t / (2 * π)))) +
      (3 / 16) * (∫ t in (1 : ℝ)..T,
        ‖deriv (gaussianMellin δ) ((1 / 2 : ℂ) - (t : ℝ) * Complex.I)‖ *
          (0.15 * log ((q : ℝ) * t) + 3.389)) := by
  haveI : Finite {ρ : ℂ // DirichletCharacter.LFunction χ ρ = 0 ∧
      0 < ρ.re ∧ ρ.re < 1 ∧ |ρ.im| ≤ T} :=
    (ZeroCount1623.stripZeros_finite χ T).to_subtype
  exact not_indicator_bound_of_atom _ _
    (fun z => mul_nonneg (Nat.cast_nonneg _) (norm_nonneg _)) ρ hρ _ hsep

end LeanLab.HelfgottMajor.LowerWindowWitness720
