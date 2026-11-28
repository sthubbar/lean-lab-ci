import Mathlib.NumberTheory.LSeries.DirichletContinuation
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.MellinTransform
import Mathlib.MeasureTheory.Function.Floor

/-!
# Holomorphy split of `differentiableOn_EM2_rhs`, burst 20261127 S1 p5

`Feed1127HurwitzEM2Split.differentiableOn_EM2_rhs` says the right side of the two term Euler
Maclaurin formula for `ζ(s, α)` is holomorphic on `Re s > 0` away from `1`.

* PROVED `differentiableOn_EM2_integral`, was LEAF MEDIUM: the remainder integral is holomorphic
  on `Re s > -1`, as a Mellin transform after the shift `t = u + α`.
* PROVED `differentiableOn_EM2_rhs_of_integral`: the exact statement of
  `differentiableOn_EM2_rhs`, the remaining terms being elementary.

AI wrote this Lean code. Binary Goldbach is open.
-/

namespace LeanLab.HelfgottMajor.Feed1127HurwitzEM2Holo
open Complex Set Filter Topology MeasureTheory Asymptotics

/-- PROVED burst-20261127 S1 p6, was LEAF MEDIUM: the Euler Maclaurin remainder integral `∫_N^∞ B₂({u}) (u+α)^(-s-2) du` is holomorphic on
`Re s > -1`, where it converges absolutely and locally uniformly since `|B₂| ≤ 1/6`, Titchmarsh
Section 2.1. Proof: after the shift `t = u + α` it is the Mellin transform at `-s-1` of a bounded
function vanishing on `(0, N + α]`, holomorphic by Mathlib `mellin_differentiableAt_of_isBigO_rpow`. -/
theorem differentiableOn_EM2_integral {α : ℝ} (hα0 : 0 < α) (N : ℕ) :
    DifferentiableOn ℂ (fun s : ℂ => ∫ u in Ioi (N : ℝ), (((Int.fract u) ^ 2 - Int.fract u + 1 / 6 : ℝ) : ℂ) *
        ((u + α : ℝ) : ℂ) ^ (-s - 2)) {s : ℂ | -1 < s.re} := by
  set c : ℝ := N + α with hc
  have hc0 : 0 < c := by positivity
  set B : ℝ → ℂ := fun t => (((Int.fract (t - α)) ^ 2 - Int.fract (t - α) + 1 / 6 : ℝ) : ℂ)
  set f : ℝ → ℂ := (Ioi c).indicator B with hf
  have hBmeas : Measurable B := by
    refine Complex.measurable_ofReal.comp ?_
    have h1 : Measurable fun t : ℝ => Int.fract (t - α) := measurable_fract.comp (measurable_id.sub_const α)
    exact ((h1.pow_const 2).sub h1).add_const _
  have hfmeas : Measurable f := hBmeas.indicator measurableSet_Ioi
  have hBbd : ∀ t, ‖B t‖ ≤ 1 := by
    intro t
    have h0 := Int.fract_nonneg (t - α)
    have h1 := Int.fract_lt_one (t - α)
    simp only [B, Complex.norm_real, Real.norm_eq_abs]
    rw [abs_le]; constructor <;> nlinarith
  have hfbd : ∀ t, ‖f t‖ ≤ 1 := by
    intro t
    simp only [hf, Set.indicator]
    split_ifs
    · exact hBbd t
    · simp
  -- the integral as a Mellin transform
  have hmellin : ∀ s : ℂ, (∫ u in Ioi (N : ℝ), (((Int.fract u) ^ 2 - Int.fract u + 1 / 6 : ℝ) : ℂ) *
        ((u + α : ℝ) : ℂ) ^ (-s - 2)) = mellin f (-s - 1) := by
    intro s
    set H : ℝ → ℂ := (Ioi c).indicator (fun t => B t * (t : ℂ) ^ (-s - 2)) with hH
    calc (∫ u in Ioi (N : ℝ), (((Int.fract u) ^ 2 - Int.fract u + 1 / 6 : ℝ) : ℂ) *
          ((u + α : ℝ) : ℂ) ^ (-s - 2))
        = ∫ u, H (u + α) := by
          rw [← integral_indicator measurableSet_Ioi]
          congr 1
          ext u
          simp only [hH, Set.indicator, mem_Ioi, hc, B, add_sub_cancel_right]
          by_cases hu : (N : ℝ) < u
          · rw [if_pos hu, if_pos (by linarith)]
          · rw [if_neg hu, if_neg (by linarith)]
      _ = ∫ t, H t := integral_add_right_eq_self H α
      _ = ∫ t in Ioi 0, H t := by
          rw [hH, integral_indicator measurableSet_Ioi, setIntegral_indicator measurableSet_Ioi,
            Set.Ioi_inter_Ioi, max_eq_right hc0.le]
      _ = mellin f (-s - 1) := by
          rw [mellin]
          refine setIntegral_congr_fun measurableSet_Ioi fun t _ => ?_
          simp only [hH, hf, Set.indicator, smul_eq_mul]
          split_ifs
          · rw [show -s - 1 - 1 = -s - 2 by ring]; ring
          · simp
  have hloc : LocallyIntegrableOn f (Ioi 0) := by
    refine (LocallyIntegrable.locallyIntegrableOn ?_ _)
    exact (locallyIntegrable_const (1 : ℂ)).mono hfmeas.aestronglyMeasurable
      (Eventually.of_forall fun t => by simpa using hfbd t)
  have htop : f =O[atTop] (fun t : ℝ => t ^ (-(0 : ℝ))) := by
    refine Asymptotics.IsBigO.of_bound 1 (Eventually.of_forall fun t => ?_)
    simp only [neg_zero, Real.rpow_zero, norm_one, mul_one]
    exact hfbd t
  intro s hs
  have hbot : f =O[𝓝[>] 0] (fun t : ℝ => t ^ (-(-s - 1 - 1).re)) := by
    refine Asymptotics.IsBigO.of_bound 0 ?_
    filter_upwards [Ioo_mem_nhdsGT hc0] with t ht
    have : f t = 0 := by
      simp only [hf, Set.indicator, mem_Ioi]
      rw [if_neg (by linarith [ht.2])]
    simp [this]
  have hd : DifferentiableAt ℂ (mellin f) (-s - 1) :=
    mellin_differentiableAt_of_isBigO_rpow hloc htop (by simp; linarith [show -1 < s.re from hs]) hbot
      (by simp)
  have : DifferentiableAt ℂ (fun s : ℂ => mellin f (-s - 1)) s :=
    DifferentiableAt.comp (g := mellin f) (f := fun z : ℂ => -z - 1) s hd
      ((differentiableAt_id.neg).sub_const 1)
  refine (this.congr_of_eventuallyEq ?_).differentiableWithinAt
  exact Eventually.of_forall fun z => hmellin z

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
