import LeanLab.HelfgottMajor.SPLIT_exp_tail_summable
import LeanLab.HelfgottMajor.Prep1122A33Uncond

/-!
Convergence of the Mellin mass in P0014 Lemma 4.5, page 41.
AI wrote this Lean code. Binary Goldbach is open.
-/

namespace LeanLab.HelfgottMajor.Decomp269c

open Real LeanLab.HelfgottArcs SplitGaussian123

/-- LEAF. Class EASY. For each nonzero shift, the Gaussian of P0014 display 4.34 on
page 41 is bounded by a constant times the exponential of the same display. -/
theorem gaussian_branch_le_const_mul_exp (δ : ℝ) (hδ : δ ≠ 0) :
    ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ,
      exp (-0.1065 * (t / (π * |δ|)) ^ 2) ≤ C * exp (-0.1598 * t) := by
  let b := 0.1065 / (π * |δ|) ^ 2
  let a : ℝ := 0.1598
  have hb : 0 < b := by
    have h := abs_pos.mpr hδ
    dsimp [b]
    positivity
  refine ⟨exp (a ^ 2 / (4 * b)), exp_pos _, fun t => ?_⟩
  rw [← exp_add, exp_le_exp, div_pow]
  change -0.1065 * (t ^ 2 / (π * |δ|) ^ 2) ≤ a ^ 2 / (4 * b) + -a * t
  have he : -0.1065 * (t ^ 2 / (π * |δ|) ^ 2) = -b * t ^ 2 := by
    dsimp [b]
    ring
  rw [he]
  have hs : b * (t - a / (2 * b)) ^ 2 = b * t ^ 2 - a * t + a ^ 2 / (4 * b) := by
    field_simp [hb.ne']
    ring
  linarith only [hs, mul_nonneg hb.le (sq_nonneg (t - a / (2 * b)))]

/-- The multiplicity-weighted Gaussian branch in the tail sum converges, using
the exponential comparison of the two weights from P0014 display 4.34, page 41. -/
theorem gaussian_tail_weighted_summable (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q)
    (δ T : ℝ) (hT : 0 ≤ T) :
    Summable (fun ρ : {ρ : ℂ // DirichletCharacter.LFunction χ ρ = 0 ∧
        0 < ρ.re ∧ ρ.re < 1 ∧ T < |ρ.im|} =>
          (ZeroCount1623.mult χ ρ.val : ℝ) *
            if δ = 0 then 0 else exp (-0.1065 * (|ρ.val.im| / (π * |δ|)) ^ 2)) := by
  by_cases hδ : δ = 0
  · simp [hδ, summable_zero]
  · obtain ⟨C, _, hC⟩ := gaussian_branch_le_const_mul_exp δ hδ
    refine Summable.of_nonneg_of_le (fun ρ => ?_) (fun ρ => ?_)
      ((exp_tail_weighted_summable q χ T hT).mul_left C)
    · simp only [hδ, ite_false]
      positivity
    · simp only [hδ, ite_false]
      calc
        _ ≤ (ZeroCount1623.mult χ ρ.val : ℝ) * (C * exp (-0.1598 * |ρ.val.im|)) :=
          mul_le_mul_of_nonneg_left (hC _) (Nat.cast_nonneg _)
        _ = _ := by ring

/-- The Mellin mass in the sealed tail statement is summable at the paper cutoff.
P0014 pages 10 and 41, Corollary 3.2 and display 4.33. The summability follows
from the pointwise corollary and the two convergent weighted envelopes. -/
theorem tail_mellin_mass_summable (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q)
    (δ T : ℝ) (hT : max (4 * π ^ 2 * |δ|) 100 ≤ T) :
    Summable (fun ρ : {ρ : ℂ // DirichletCharacter.LFunction χ ρ = 0 ∧
        0 < ρ.re ∧ ρ.re < 1 ∧ T < |ρ.im|} => mellinMassTerm χ δ ρ.val) := by
  have hT0 : 0 ≤ T := (by norm_num : (0 : ℝ) ≤ 100).trans
    ((le_max_right (4 * π ^ 2 * |δ|) 100).trans hT)
  have hs := (exp_tail_weighted_summable q χ T hT0).add
    (gaussian_tail_weighted_summable q χ δ T hT0)
  simp only [← mul_add, ZeroCount1623.mult] at hs
  exact (tail_mass_le_two_sided_envelope χ δ T hT
    (Prep1122A33Uncond.corollary_3_2_k0 δ) hs).1

end LeanLab.HelfgottMajor.Decomp269c
