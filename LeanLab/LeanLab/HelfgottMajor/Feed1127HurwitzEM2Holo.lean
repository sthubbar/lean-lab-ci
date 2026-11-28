import Mathlib.NumberTheory.LSeries.DirichletContinuation
import Mathlib.Analysis.Calculus.Deriv.Pow

/-!
# Holomorphy split of `differentiableOn_EM2_rhs`, burst 20261127 S1 p5

`Feed1127HurwitzEM2Split.differentiableOn_EM2_rhs` says the right side of the two term Euler
Maclaurin formula for `ζ(s, α)` is holomorphic on `Re s > 0` away from `1`.

* LEAF MEDIUM `differentiableOn_EM2_integral`: the remainder integral is holomorphic on
  `Re s > -1`. Route: Mathlib `hasDerivAt_integral_of_dominated_loc_of_deriv_le` on a ball,
  dominating function a constant times `(u + α)^(-σ₀-2) log(u + α)`.
* PROVED `differentiableOn_EM2_rhs_of_integral`: the exact statement of
  `differentiableOn_EM2_rhs`, the remaining terms being elementary.

AI wrote this Lean code. Binary Goldbach is open.
-/

namespace LeanLab.HelfgottMajor.Feed1127HurwitzEM2Holo
open Complex Set Filter Topology MeasureTheory

/-- LEAF: the Euler Maclaurin remainder integral `∫_N^∞ B₂({u}) (u+α)^(-s-2) du` is holomorphic on
`Re s > -1`, where it converges absolutely and locally uniformly since `|B₂| ≤ 1/6`, Titchmarsh
Section 2.1. Class MEDIUM. -/
theorem differentiableOn_EM2_integral {α : ℝ} (hα0 : 0 < α) (N : ℕ) :
    DifferentiableOn ℂ (fun s : ℂ => ∫ u in Ioi (N : ℝ), (((Int.fract u) ^ 2 - Int.fract u + 1 / 6 : ℝ) : ℂ) *
        ((u + α : ℝ) : ℂ) ^ (-s - 2)) {s : ℂ | -1 < s.re} := by
  sorry

/-- The statement of `Feed1127HurwitzEM2Split.differentiableOn_EM2_rhs` from the integral leaf: the
other terms are finite sums of powers `c^(-s)` with `c ≠ 0` and one quotient by `s - 1`. -/
theorem differentiableOn_EM2_rhs_of_integral {α : ℝ} (hα0 : 0 < α) (N : ℕ) :
    DifferentiableOn ℂ (fun s : ℂ => (∑ n ∈ Finset.range N, ((n : ℂ) + α) ^ (-s)) +
      ((N : ℂ) + α) ^ (1 - s) / (s - 1) + ((N : ℂ) + α) ^ (-s) / 2 +
      s * ((N : ℂ) + α) ^ (-s - 1) / 12 - s * (s + 1) / 2 *
      ∫ u in Ioi (N : ℝ), (((Int.fract u) ^ 2 - Int.fract u + 1 / 6 : ℝ) : ℂ) *
        ((u + α : ℝ) : ℂ) ^ (-s - 2)) ({s : ℂ | 0 < s.re} \ {1}) := by
  have hI := (differentiableOn_EM2_integral hα0 N).mono (fun z (hz : z ∈ ({s : ℂ | 0 < s.re} \ {1})) =>
    show -1 < z.re by have := hz.1; simp only [Set.mem_ofPred_eq] at this; linarith)
  have hpow : ∀ c : ℂ, c ≠ 0 → ∀ f : ℂ → ℂ, Differentiable ℂ f →
      Differentiable ℂ (fun s => c ^ f s) := fun c hc f hf => fun s =>
    (hf s).const_cpow (Or.inl hc)
  have hNα : ((N : ℂ) + α) ≠ 0 := by
    intro h; have := congrArg Complex.re h; simp at this; linarith
  have hnα : ∀ n : ℕ, ((n : ℂ) + α) ≠ 0 := by
    intro n h; have := congrArg Complex.re h; simp at this; linarith
  intro z hz
  have hz1 : z - 1 ≠ 0 := sub_ne_zero.mpr hz.2
  refine DifferentiableAt.differentiableWithinAt ?_ |>.sub ?_
  · refine (((?_ : DifferentiableAt ℂ _ z).add ?_).add ?_).add ?_
    · exact DifferentiableAt.fun_sum fun n _ => (hpow _ (hnα n) _ (differentiable_id.neg)) z
    · exact ((hpow _ hNα _ ((differentiable_const _).sub differentiable_id)) z).div
        (differentiableAt_id.sub_const _) hz1
    · exact ((hpow _ hNα _ differentiable_id.neg) z).div_const _
    · exact (differentiableAt_id.mul ((hpow _ hNα _ (differentiable_id.neg.sub_const _)) z)).div_const _
  · exact ((differentiableWithinAt_id.mul (differentiableWithinAt_id.add_const _)).div_const _).mul
      (hI z hz)

end LeanLab.HelfgottMajor.Feed1127HurwitzEM2Holo
