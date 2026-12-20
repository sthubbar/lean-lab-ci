import Mathlib.NumberTheory.LSeries.DirichletContinuation
import Mathlib.Analysis.Complex.Convex
import Mathlib.Analysis.Complex.CauchyIntegral
import LeanLab.HelfgottMajor.Feed1127HurwitzEM2Holo

/-!
# Analytic continuation split of `hurwitzZeta_EM2`, burst 20261127 S1 p4

`Feed1127HurwitzEM2.hurwitzZeta_EM2` is the two term Euler Maclaurin formula for `ζ(s, α)` on
`Re s > 0`, `s ≠ 1`. This file proves it from two smaller leaves by the identity theorem.

* LEAF MEDIUM `hurwitzZeta_EM2_re_gt_one`: the formula on `Re s > 1`, where
  `ζ(s, α) = Σ_{n ≥ 0} (n + α)^(-s)` converges, by Euler Maclaurin summation, two integrations
  by parts on each `[n, n+1]`; Edwards Chapter 6, Titchmarsh display 2.1.5 shifted.
* `differentiableOn_EM2_rhs`, was LEAF MEDIUM, now from the integral leaf of
  `Feed1127HurwitzEM2Holo`: the right side is holomorphic on `Re s > 0` away from
  `1`; the finite part is elementary, the remainder integral converges locally uniformly for
  `Re s > -1`.
* PROVED `eq_of_eq_on_re_gt_one`: two functions holomorphic on `Re s > 0` away from `1` that agree
  on `Re s > 1` agree there; the region is covered by three convex open pieces.
* PROVED `hurwitzZeta_EM2_of_leaves`: the exact statement of `hurwitzZeta_EM2`.

AI wrote this Lean code. Binary Goldbach is open.
-/

namespace LeanLab.HelfgottMajor.Feed1127HurwitzEM2Split
open Complex Set Filter Topology MeasureTheory HurwitzZeta

/-- Identity theorem on one convex open piece meeting `Re s > 1`. -/
lemma eqOn_of_convex_piece {f g : ℂ → ℂ} {V : Set ℂ} (hV : IsOpen V) (hVc : Convex ℝ V)
    (hf : DifferentiableOn ℂ f V) (hg : DifferentiableOn ℂ g V) {z₀ : ℂ} (hz₀ : z₀ ∈ V)
    (hz₁ : 1 < z₀.re) (h : ∀ s : ℂ, 1 < s.re → f s = g s) : EqOn f g V := by
  have hopen : IsOpen {s : ℂ | 1 < s.re} := isOpen_lt continuous_const continuous_re
  have hev : f =ᶠ[𝓝 z₀] g := by
    filter_upwards [hopen.mem_nhds hz₁] with z hz
    exact h z hz
  exact (hf.analyticOnNhd hV).eqOn_of_preconnected_of_eventuallyEq (hg.analyticOnNhd hV)
    hVc.isPreconnected hz₀ hev

/-- Two functions holomorphic on `Re s > 0` away from `1` that agree on `Re s > 1` agree on
`Re s > 0` away from `1`. -/
theorem eq_of_eq_on_re_gt_one {f g : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f ({s : ℂ | 0 < s.re} \ {1}))
    (hg : DifferentiableOn ℂ g ({s : ℂ | 0 < s.re} \ {1}))
    (h : ∀ s : ℂ, 1 < s.re → f s = g s) {s : ℂ} (hs : 0 < s.re) (h1 : s ≠ 1) : f s = g s := by
  have hre : IsOpen {s : ℂ | 0 < s.re} := isOpen_lt continuous_const continuous_re
  rcases lt_trichotomy s.im 0 with him | him | him
  · -- lower quarter plane
    set V := {s : ℂ | 0 < s.re} ∩ {s : ℂ | s.im < 0}
    have hVo : IsOpen V := hre.inter (isOpen_lt continuous_im continuous_const)
    have hVc : Convex ℝ V := (convex_halfSpace_re_gt 0).inter (convex_halfSpace_im_lt 0)
    have hsub : V ⊆ {s : ℂ | 0 < s.re} \ {1} := by
      intro z hz
      refine ⟨hz.1, fun h1 => ?_⟩
      have := hz.2
      rw [Set.mem_singleton_iff.mp h1] at this
      simp at this
    have hz0 : (2 - I : ℂ) ∈ V := by constructor <;> simp
    exact eqOn_of_convex_piece hVo hVc (hf.mono hsub) (hg.mono hsub) hz0 (by simp)
      h ⟨hs, him⟩
  · rcases lt_or_gt_of_ne (show s.re ≠ 1 from fun hr => h1 (Complex.ext hr (by simpa using him)))
      with hr | hr
    · -- strip piece containing a point with Im > 0, joined through upper quarter plane
      set W := {s : ℂ | 0 < s.re} ∩ {s : ℂ | 0 < s.im}
      have hWo : IsOpen W := hre.inter (isOpen_lt continuous_const continuous_im)
      have hWc : Convex ℝ W := (convex_halfSpace_re_gt 0).inter (convex_halfSpace_im_gt 0)
      have hWsub : W ⊆ {s : ℂ | 0 < s.re} \ {1} := by
        intro z hz
        refine ⟨hz.1, fun h1 => ?_⟩
        have := hz.2
        rw [Set.mem_singleton_iff.mp h1] at this
        simp at this
      have hz0 : (2 + I : ℂ) ∈ W := by constructor <;> simp
      have hW := eqOn_of_convex_piece hWo hWc (hf.mono hWsub) (hg.mono hWsub) hz0 (by simp) h
      set V := {s : ℂ | 0 < s.re} ∩ {s : ℂ | s.re < 1}
      have hVo : IsOpen V := hre.inter (isOpen_lt continuous_re continuous_const)
      have hVc : Convex ℝ V := (convex_halfSpace_re_gt 0).inter (convex_halfSpace_re_lt 1)
      have hsub : V ⊆ {s : ℂ | 0 < s.re} \ {1} := by
        intro z hz
        refine ⟨hz.1, fun h1 => ?_⟩
        have := hz.2
        rw [Set.mem_singleton_iff.mp h1] at this
        simp at this
      have hz1 : ((1 / 2 : ℂ) + I) ∈ V := by
        constructor <;> simp <;> norm_num
      have hz1W : ((1 / 2 : ℂ) + I) ∈ W := by
        constructor <;> simp <;> norm_num
      have hev : f =ᶠ[𝓝 ((1 / 2 : ℂ) + I)] g := by
        filter_upwards [(hVo.inter hWo).mem_nhds ⟨hz1, hz1W⟩] with z hz
        exact hW hz.2
      exact ((hf.mono hsub).analyticOnNhd hVo).eqOn_of_preconnected_of_eventuallyEq
        ((hg.mono hsub).analyticOnNhd hVo) hVc.isPreconnected hz1 hev ⟨hs, hr⟩
    · exact h s hr
  · set V := {s : ℂ | 0 < s.re} ∩ {s : ℂ | 0 < s.im}
    have hVo : IsOpen V := hre.inter (isOpen_lt continuous_const continuous_im)
    have hVc : Convex ℝ V := (convex_halfSpace_re_gt 0).inter (convex_halfSpace_im_gt 0)
    have hsub : V ⊆ {s : ℂ | 0 < s.re} \ {1} := by
      intro z hz
      refine ⟨hz.1, fun h1 => ?_⟩
      have := hz.2
      rw [Set.mem_singleton_iff.mp h1] at this
      simp at this
    have hz0 : (2 + I : ℂ) ∈ V := by constructor <;> simp
    exact eqOn_of_convex_piece hVo hVc (hf.mono hsub) (hg.mono hsub) hz0 (by simp)
      h ⟨hs, him⟩

/-- LEAF: Euler Maclaurin with two Bernoulli terms for `ζ(s, α) = Σ_{n ≥ 0} (n + α)^(-s)` on
`Re s > 1`, Edwards, Riemann's Zeta Function, Chapter 6, and Titchmarsh Section 2.1 display 2.1.5
with `n` replaced by `n + α`. Class MEDIUM. -/
theorem hurwitzZeta_EM2_re_gt_one {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) {s : ℂ} (hs : 1 < s.re)
    (N : ℕ) :
    hurwitzZeta (α : UnitAddCircle) s = (∑ n ∈ Finset.range N, ((n : ℂ) + α) ^ (-s)) +
      ((N : ℂ) + α) ^ (1 - s) / (s - 1) + ((N : ℂ) + α) ^ (-s) / 2 +
      s * ((N : ℂ) + α) ^ (-s - 1) / 12 - s * (s + 1) / 2 *
      ∫ u in Ioi (N : ℝ), (((Int.fract u) ^ 2 - Int.fract u + 1 / 6 : ℝ) : ℂ) *
        ((u + α : ℝ) : ℂ) ^ (-s - 2) := by
  sorry

/-- Reduced burst-20261127 S1 p5 to the integral leaf `Feed1127HurwitzEM2Holo.differentiableOn_EM2_integral`
by `Feed1127HurwitzEM2Holo.differentiableOn_EM2_rhs_of_integral`; was a LEAF MEDIUM.
The right side of the two term Euler Maclaurin formula for `ζ(s, α)` is holomorphic on
`Re s > 0` away from `1`: the powers and `1/(s-1)` are elementary, and the remainder integral
`∫_N^∞ B₂({u}) (u+α)^(-s-2) du` is holomorphic on `Re s > -1` by locally uniform convergence,
Titchmarsh Section 2.1. Class MEDIUM. -/
theorem differentiableOn_EM2_rhs {α : ℝ} (hα0 : 0 < α) (N : ℕ) :
    DifferentiableOn ℂ (fun s : ℂ => (∑ n ∈ Finset.range N, ((n : ℂ) + α) ^ (-s)) +
      ((N : ℂ) + α) ^ (1 - s) / (s - 1) + ((N : ℂ) + α) ^ (-s) / 2 +
      s * ((N : ℂ) + α) ^ (-s - 1) / 12 - s * (s + 1) / 2 *
      ∫ u in Ioi (N : ℝ), (((Int.fract u) ^ 2 - Int.fract u + 1 / 6 : ℝ) : ℂ) *
        ((u + α : ℝ) : ℂ) ^ (-s - 2)) ({s : ℂ | 0 < s.re} \ {1}) := by
  exact LeanLab.HelfgottMajor.Feed1127HurwitzEM2Holo.differentiableOn_EM2_rhs_of_integral hα0 N

/-- The statement of `Feed1127HurwitzEM2.hurwitzZeta_EM2` from the two leaves and the identity
theorem `eq_of_eq_on_re_gt_one`; `ζ(s, α)` is holomorphic away from `1` by Mathlib
`differentiableAt_hurwitzZeta`. -/
theorem hurwitzZeta_EM2_of_leaves {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) {s : ℂ} (hs : 0 < s.re)
    (h1 : s ≠ 1) (N : ℕ) :
    hurwitzZeta (α : UnitAddCircle) s = (∑ n ∈ Finset.range N, ((n : ℂ) + α) ^ (-s)) +
      ((N : ℂ) + α) ^ (1 - s) / (s - 1) + ((N : ℂ) + α) ^ (-s) / 2 +
      s * ((N : ℂ) + α) ^ (-s - 1) / 12 - s * (s + 1) / 2 *
      ∫ u in Ioi (N : ℝ), (((Int.fract u) ^ 2 - Int.fract u + 1 / 6 : ℝ) : ℂ) *
        ((u + α : ℝ) : ℂ) ^ (-s - 2) := by
  refine eq_of_eq_on_re_gt_one (f := fun s : ℂ => hurwitzZeta (α : UnitAddCircle) s)
    (g := fun s : ℂ => (∑ n ∈ Finset.range N, ((n : ℂ) + α) ^ (-s)) +
        ((N : ℂ) + α) ^ (1 - s) / (s - 1) + ((N : ℂ) + α) ^ (-s) / 2 +
        s * ((N : ℂ) + α) ^ (-s - 1) / 12 - s * (s + 1) / 2 *
        ∫ u in Ioi (N : ℝ), (((Int.fract u) ^ 2 - Int.fract u + 1 / 6 : ℝ) : ℂ) *
          ((u + α : ℝ) : ℂ) ^ (-s - 2))
    ?_ (differentiableOn_EM2_rhs hα0 N) (fun s hs => hurwitzZeta_EM2_re_gt_one hα0 hα1 hs N) hs h1
  intro z hz
  exact (differentiableAt_hurwitzZeta _ hz.2).differentiableWithinAt

end LeanLab.HelfgottMajor.Feed1127HurwitzEM2Split
