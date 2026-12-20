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

private lemma em2_unit {x : ℝ} (hx : 0 < x) {s : ℂ} (hs0 : s ≠ 0) (hs1 : s ≠ 1) (hsm : -s - 1 ≠ 0)
    (hs2 : -s - 2 ≠ 0) :
    (x : ℂ) ^ (-s) = ((x : ℂ) ^ (1 - s) / (s - 1) + (x : ℂ) ^ (-s) / 2 + s * (x : ℂ) ^ (-s - 1) / 12) -
      (((x + 1 : ℝ) : ℂ) ^ (1 - s) / (s - 1) + ((x + 1 : ℝ) : ℂ) ^ (-s) / 2 +
        s * ((x + 1 : ℝ) : ℂ) ^ (-s - 1) / 12) -
      s * (s + 1) / 2 * ∫ u in x..x + 1,
        (((u : ℂ) - x) ^ 2 - ((u : ℂ) - x) + 1 / 6) * (u : ℂ) ^ (-s - 2) := by
  have hs1' : s - 1 ≠ 0 := sub_ne_zero.mpr hs1
  have h1s : (1 - s) ≠ 0 := by intro h; apply hs1'; linear_combination -h
  have hns : -s ≠ 0 := neg_ne_zero.mpr hs0
  set H : ℝ → ℂ := fun y => ((y : ℂ) ^ (1 - s) / (s - 1) + (y : ℂ) ^ (-s) / 2 +
      s * (y : ℂ) ^ (-s - 1) / 12) + ((y : ℂ) - ((x : ℂ) + 1)) * (y : ℂ) ^ (-s) +
      s * (((y : ℂ) - x) ^ 2 - ((y : ℂ) - x)) / 2 * (y : ℂ) ^ (-s - 1) with hH
  have hle : x ≤ x + 1 := by linarith
  have hderiv : ∀ u ∈ uIcc x (x + 1), HasDerivAt H
      (-s * (s + 1) / 2 * ((((u : ℂ) - x) ^ 2 - ((u : ℂ) - x) + 1 / 6) * (u : ℂ) ^ (-s - 2))) u := by
    intro u hu
    rw [uIcc_of_le hle] at hu
    have hu0 : (u : ℝ) ≠ 0 := by have := hu.1; intro h; linarith
    have hu0' : (u : ℂ) ≠ 0 := by exact_mod_cast hu0
    have p1 := hasDerivAt_ofReal_cpow_const hu0 h1s
    have p2 := hasDerivAt_ofReal_cpow_const hu0 hns
    have p3 := hasDerivAt_ofReal_cpow_const hu0 hsm
    have lin : HasDerivAt (fun y : ℝ => (y : ℂ)) 1 u := by
      simpa using (hasDerivAt_id u).ofReal_comp
    have := ((((p1.div_const (s - 1)).add (p2.div_const 2)).add
      ((p3.const_mul s).div_const 12)).add ((lin.sub_const ((x : ℂ) + 1)).mul p2)).add
      (((((lin.sub_const (x : ℂ)).pow 2).sub (lin.sub_const (x : ℂ))).const_mul s).div_const 2
        |>.mul p3)
    convert this using 1
    have e1 : (u : ℂ) ^ (1 - s - 1) = (u : ℂ) ^ (-s - 2) * (u : ℂ) ^ 2 := by
      rw [show (1 - s - 1) = -s - 2 + 2 by ring, cpow_add _ _ hu0', cpow_two]
    have e2 : (u : ℂ) ^ (-s) = (u : ℂ) ^ (-s - 2) * (u : ℂ) ^ 2 := by
      rw [← cpow_two, ← cpow_add _ _ hu0']
      congr 1
      ring
    have e3 : (u : ℂ) ^ (-s - 1) = (u : ℂ) ^ (-s - 2) * (u : ℂ) := by
      rw [show (-s - 1) = -s - 2 + 1 by ring, cpow_add _ _ hu0', cpow_one]
    have e4 : (u : ℂ) ^ (-s - 1 - 1) = (u : ℂ) ^ (-s - 2) := by
      rw [show (-s - 1 - 1) = -s - 2 by ring]
    simp only [Pi.sub_apply, Pi.pow_apply, show (2 : ℕ) - 1 = 1 from rfl, pow_one,
      Nat.cast_ofNat, mul_one]
    rw [e1, e4, e3, e2]
    field_simp
    ring
  have hint : IntervalIntegrable (fun u : ℝ =>
      -s * (s + 1) / 2 * ((((u : ℂ) - x) ^ 2 - ((u : ℂ) - x) + 1 / 6) * (u : ℂ) ^ (-s - 2)))
      volume x (x + 1) := by
    apply ContinuousOn.intervalIntegrable
    intro u hu
    rw [uIcc_of_le hle] at hu
    have hu0 : (u : ℝ) ≠ 0 := by have := hu.1; intro h; linarith
    apply ContinuousAt.continuousWithinAt
    apply ContinuousAt.mul continuousAt_const
    apply ContinuousAt.mul (by fun_prop)
    exact (hasDerivAt_ofReal_cpow_const hu0 hs2).continuousAt
  have hF := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
  rw [intervalIntegral.integral_const_mul] at hF
  simp only [hH] at hF
  push_cast at hF ⊢
  linear_combination -hF

/-- PROVED burst 20261129 S1 EM2-split-p3, planned as LEAF MEDIUM: the two term Euler Maclaurin
identity for `ζ(s, α)` in the half plane of absolute convergence `Re s > 1`, `0 < α ≤ 1`:
`ζ(s, α) = Σ_{n<N} (n+α)^(-s) + (N+α)^(1-s)/(s-1) + (N+α)^(-s)/2 + s (N+α)^(-s-1)/12
- s(s+1)/2 ∫_{N+α}^∞ B₂({u-α}) u^(-s-2) du`. Edwards, Riemann's Zeta Function, Chapter 6,
and Titchmarsh Section 2.1 display 2.1.5 shifted by `α`: `em2_unit` on each `[n+α, n+α+1]`,
`n ≥ N`, where `B₂({u-α}) = P(u)` on the closed interval, summed by induction, then `k → ∞`
against `hasSum_hurwitzZeta_of_one_lt_re`, using `(N+k+α)^r → 0` for `Re r < 0`. -/
private theorem hurwitzZeta_EM2_eq_of_one_lt_re_shifted {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) {s : ℂ}
    (hs : 1 < s.re) (N : ℕ) :
    hurwitzZeta (α : UnitAddCircle) s =
      ((∑ n ∈ Finset.range N, ((n : ℂ) + (α : ℂ)) ^ (-s)) +
        ((N : ℂ) + (α : ℂ)) ^ (1 - s) / (s - 1) + ((N : ℂ) + (α : ℂ)) ^ (-s) / 2 +
        s * ((N : ℂ) + (α : ℂ)) ^ (-s - 1) / 12) -
      s * (s + 1) / 2 * ∫ u in Ioi ((N : ℝ) + α),
        (((Int.fract (u - α)) ^ 2 - Int.fract (u - α) + 1 / 6 : ℝ) : ℂ) * (u : ℂ) ^ (-s - 2) := by
  have hs0 : s ≠ 0 := by intro h; rw [h] at hs; simp at hs; linarith
  have hs1 : s ≠ 1 := by intro h; rw [h] at hs; simp at hs
  have hsm : -s - 1 ≠ 0 := by
    intro h; have := congrArg Complex.re h; simp at this; linarith
  have hs2 : -s - 2 ≠ 0 := by
    intro h; have := congrArg Complex.re h; simp at this; linarith
  set c : ℝ := (N : ℝ) + α with hcdef
  have hc : 0 < c := by positivity
  set y : ℕ → ℝ := fun k => ((k + N : ℕ) : ℝ) + α with hydef
  have hypos : ∀ k, 0 < y k := fun k => by simp only [hydef]; positivity
  have hy0 : y 0 = c := by simp [hydef, hcdef]
  have hysucc : ∀ k, y (k + 1) = y k + 1 := by
    intro k; simp only [hydef]; push_cast; ring
  set Qf : ℝ → ℂ := fun x => (x : ℂ) ^ (1 - s) / (s - 1) + (x : ℂ) ^ (-s) / 2 +
    s * (x : ℂ) ^ (-s - 1) / 12 with hQdef
  set Bf : ℝ → ℂ := fun u => (((Int.fract (u - α)) ^ 2 - Int.fract (u - α) + 1 / 6 : ℝ) : ℂ) *
    (u : ℂ) ^ (-s - 2) with hBfdef
  have hBr : Continuous fun x : ℝ => (Int.fract x) ^ 2 - Int.fract x + 1 / 6 :=
    ContinuousOn.comp_fract'' (f := fun y : ℝ => y ^ 2 - y + 1 / 6) (by fun_prop) (by norm_num)
  have hBc : Continuous fun u : ℝ =>
      (((Int.fract (u - α)) ^ 2 - Int.fract (u - α) + 1 / 6 : ℝ) : ℂ) :=
    Complex.continuous_ofReal.comp (hBr.comp (continuous_id.sub continuous_const))
  have hBfi : ∀ a b : ℝ, 0 < a → 0 < b → IntervalIntegrable Bf volume a b := by
    intro a b ha hb
    apply ContinuousOn.intervalIntegrable
    intro u hu
    have hu0 : 0 < u := lt_of_lt_of_le (lt_inf_iff.mpr ⟨ha, hb⟩) hu.1
    apply ContinuousAt.continuousWithinAt
    exact hBc.continuousAt.mul (hasDerivAt_ofReal_cpow_const hu0.ne' hs2).continuousAt
  have hcongr : ∀ k, (∫ u in y k..y k + 1,
      (((u : ℂ) - (y k : ℂ)) ^ 2 - ((u : ℂ) - (y k : ℂ)) + 1 / 6) * (u : ℂ) ^ (-s - 2)) =
      ∫ u in y k..y k + 1, Bf u := by
    intro k
    apply intervalIntegral.integral_congr
    intro u hu
    rw [uIcc_of_le (by linarith)] at hu
    have hfr : Int.fract (u - α) = if u < y k + 1 then u - y k else 0 := by
      have e : u - α = (u - y k) + ((k + N : ℕ) : ℝ) := by simp only [hydef]; ring
      split_ifs with h
      · rw [e, Int.fract_add_natCast, Int.fract_eq_self]
        constructor <;> linarith [hu.1]
      · have hu1 : u = y k + 1 := le_antisymm hu.2 (not_lt.mp h)
        have e2 : u - α = ((k + N + 1 : ℕ) : ℝ) := by
          rw [hu1]; simp only [hydef]; push_cast; ring
        rw [e2, Int.fract_natCast]
    simp only [hBfdef]
    rw [hfr]
    split_ifs with h
    · push_cast; ring
    · have hu1 : u = y k + 1 := le_antisymm hu.2 (not_lt.mp h)
      rw [hu1]; push_cast; ring
  have stepB : ∀ k : ℕ, ∑ m ∈ Finset.range k, ((y m : ℝ) : ℂ) ^ (-s) =
      Qf c - Qf (y k) - s * (s + 1) / 2 * ∫ u in c..y k, Bf u := by
    intro k
    induction k with
    | zero => simp [hy0]
    | succ k ih =>
      rw [Finset.sum_range_succ, ih, hysucc]
      have hu := em2_unit (hypos k) hs0 hs1 hsm hs2
      rw [hcongr k] at hu
      rw [← intervalIntegral.integral_add_adjacent_intervals
        (hBfi c (y k) hc (hypos k)) (hBfi (y k) (y k + 1) (hypos k) (by linarith [hypos k]))]
      simp only [hQdef] at hu ⊢
      linear_combination hu
  -- the limit `k → ∞`
  have hy : Tendsto y atTop atTop := by
    have h0 : Tendsto (fun k : ℕ => (k : ℝ) + ((N : ℝ) + α)) atTop atTop :=
      tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
    refine h0.congr' (Eventually.of_forall fun k => ?_)
    simp only [hydef]; push_cast; ring
  have hcpow0 : ∀ r : ℂ, r.re < 0 → Tendsto (fun k => ((y k : ℝ) : ℂ) ^ r) atTop (𝓝 0) := by
    intro r hr
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have h2 := (tendsto_rpow_neg_atTop (y := -r.re) (by linarith)).comp hy
    refine h2.congr' (Eventually.of_forall fun k => ?_)
    simp only [Function.comp_apply, neg_neg]
    rw [Complex.norm_cpow_eq_rpow_re_of_pos (hypos k)]
  have hQ0 : Tendsto (fun k => Qf (y k)) atTop (𝓝 0) := by
    have h1 := (hcpow0 (1 - s) (by simp; linarith)).div_const (s - 1)
    have h2 := (hcpow0 (-s) (by simp; linarith)).div_const 2
    have h3 := ((hcpow0 (-s - 1) (by simp; linarith)).const_mul s).div_const 12
    have := (h1.add h2).add h3
    simp only [zero_div, mul_zero, add_zero] at this
    exact this
  have hBint : IntegrableOn Bf (Ioi c) := by
    have hm : Measurable (fun x : ℝ => (Int.fract (x - α)) ^ 2 - Int.fract (x - α) + 1 / 6) := by
      have hf : Measurable (fun x : ℝ => Int.fract (x - α)) :=
        measurable_fract.comp (measurable_id.sub_const α)
      exact ((hf.pow_const 2).sub hf).add_const _
    refine (integrableOn_Ioi_rpow_of_lt (show -s.re - 2 < -1 by linarith) hc).mono' ?_ ?_
    · exact ((Complex.measurable_ofReal.comp hm).mul
        (Complex.measurable_ofReal.pow_const _)).aestronglyMeasurable
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
      rw [mem_Ioi] at hx
      have h0 := Int.fract_nonneg (x - α)
      have h1 := Int.fract_lt_one (x - α)
      have hB1 : |(Int.fract (x - α)) ^ 2 - Int.fract (x - α) + 1 / 6| ≤ 1 := by
        rw [abs_le]; constructor <;> nlinarith
      simp only [hBfdef]
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
        Complex.norm_cpow_eq_rpow_re_of_pos (by linarith)]
      simp only [sub_re, neg_re, re_ofNat]
      exact mul_le_of_le_one_left (Real.rpow_nonneg (by linarith) _) hB1
  have hIoi := intervalIntegral_tendsto_integral_Ioi c hBint hy
  have hlim2 : Tendsto (fun k => ∑ m ∈ Finset.range k, ((y m : ℝ) : ℂ) ^ (-s)) atTop
      (𝓝 (Qf c - 0 - s * (s + 1) / 2 * ∫ u in Ioi c, Bf u)) := by
    refine ((tendsto_const_nhds.sub hQ0).sub (hIoi.const_mul _)).congr'
      (Eventually.of_forall fun k => ?_)
    exact (stepB k).symm
  have hz := hasSum_hurwitzZeta_of_one_lt_re (a := α) ⟨hα0.le, hα1⟩ hs
  have hz' : HasSum (fun n : ℕ => ((n : ℂ) + (α : ℂ)) ^ (-s)) (hurwitzZeta (α : UnitAddCircle) s) := by
    convert hz using 1
    funext n
    rw [cpow_neg, one_div]
  have hz'' := (hasSum_nat_add_iff' N).mpr hz'
  have hz3 : HasSum (fun m => ((y m : ℝ) : ℂ) ^ (-s))
      (hurwitzZeta (α : UnitAddCircle) s - ∑ i ∈ Finset.range N, ((i : ℂ) + (α : ℂ)) ^ (-s)) := by
    convert hz'' using 1
    funext m
    simp only [hydef]
    push_cast
    ring_nf
  have hval := tendsto_nhds_unique hz3.tendsto_sum_nat hlim2
  simp only [hQdef, hcdef] at hval
  push_cast at hval ⊢
  linear_combination hval
/-- Translation of the Euler Maclaurin remainder integral by `α`: the integral over
`(N, ∞)` of `B₂({u}) (u + α)^(-s-2)` equals the integral over `(N + α, ∞)` of
`B₂({u - α}) u^(-s-2)`. -/
private lemma EM2_integral_shift (α : ℝ) (N : ℕ) (s : ℂ) :
    ∫ u in Ioi (N : ℝ), (((Int.fract u) ^ 2 - Int.fract u + 1 / 6 : ℝ) : ℂ) *
        ((u + α : ℝ) : ℂ) ^ (-s - 2) =
      ∫ u in Ioi ((N : ℝ) + α),
        (((Int.fract (u - α)) ^ 2 - Int.fract (u - α) + 1 / 6 : ℝ) : ℂ) *
          (u : ℂ) ^ (-s - 2) := by
  set F : ℝ → ℂ := fun u => (((Int.fract u) ^ 2 - Int.fract u + 1 / 6 : ℝ) : ℂ) *
    ((u + α : ℝ) : ℂ) ^ (-s - 2) with hF
  have hR : (∫ u in Ioi ((N : ℝ) + α),
      (((Int.fract (u - α)) ^ 2 - Int.fract (u - α) + 1 / 6 : ℝ) : ℂ) *
        (u : ℂ) ^ (-s - 2)) = ∫ u in Ioi ((N : ℝ) + α), F (u - α) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun u _ => ?_
    simp only [hF]
    have hc : u - α + α = u := by ring
    rw [hc]
  rw [hR, ← integral_indicator measurableSet_Ioi, ← integral_indicator measurableSet_Ioi]
  have heq : (Ioi ((N : ℝ) + α)).indicator (fun u => F (u - α)) =
      fun x : ℝ => (Ioi (N : ℝ)).indicator F (x + (-α)) := by
    funext x
    by_cases hx : x ∈ Ioi ((N : ℝ) + α)
    · have hx' : x + (-α) ∈ Ioi (N : ℝ) := by
        simp only [mem_Ioi] at hx ⊢
        linarith
      simp only [Set.indicator_of_mem hx, Set.indicator_of_mem hx', sub_eq_add_neg]
    · have hx' : x + (-α) ∉ Ioi (N : ℝ) := by
        simp only [mem_Ioi] at hx ⊢
        linarith
      simp only [Set.indicator_of_notMem hx, Set.indicator_of_notMem hx']
  rw [heq]
  exact (integral_add_right_eq_self (fun x : ℝ => (Ioi (N : ℝ)).indicator F x) (-α)).symm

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
  have h := hurwitzZeta_EM2_eq_of_one_lt_re_shifted hα0 hα1 hs N
  have hI := EM2_integral_shift α N s
  rw [h, hI]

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
