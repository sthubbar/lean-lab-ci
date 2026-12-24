import LeanLab.HelfgottMajor.SPLIT_critical_zero_height_grid

/-!
# Finite approximation split for the conductor thirteen lower grid

Each residue class is truncated after one hundred terms. Its tail is replaced by
the integral and half of the first omitted term. A scalar trapezoidal error bound
and a finite numerical lower bound then give the grid estimate.

AI wrote the Lean code. Binary Goldbach is open.
-/

namespace LeanLab.HelfgottMajor.B1129S3_czh
open Complex Set
open MeasureTheory Filter Topology HurwitzZeta

/-! ## Euler-Maclaurin helpers for the conductor thirteen progression

The two term Euler Maclaurin identity for `hurwitzZeta` on `Re s > 0`, transplanted
verbatim from the in-tree development `SPLIT_S1_hurwitzZeta_EM2_eq` (proved there with no
open leaf) so that this file depends on Mathlib alone.  Renamed with the suffix `_F5996`.
Nothing here is new mathematics. -/
section Em2F5996

open MeasureTheory Filter Topology HurwitzZeta

private lemma em2_unit_F5996 {x : ℝ} (hx : 0 < x) {s : ℂ} (hs0 : s ≠ 0) (hs1 : s ≠ 1) (hsm : -s - 1 ≠ 0)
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
and Titchmarsh Section 2.1 display 2.1.5 shifted by `α`: `em2_unit_F5996` on each `[n+α, n+α+1]`,
`n ≥ N`, where `B₂({u-α}) = P(u)` on the closed interval, summed by induction, then `k → ∞`
against `hasSum_hurwitzZeta_of_one_lt_re`, using `(N+k+α)^r → 0` for `Re r < 0`. -/
private theorem hurwitzZeta_EM2_eq_of_one_lt_re_F5996 {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) {s : ℂ}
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
  have hc : 0 < c := by
    rw [hcdef]; positivity
  set y : ℕ → ℝ := fun k => ((k + N : ℕ) : ℝ) + α with hydef
  have hypos : ∀ k, 0 < y k := fun k => by
    simp only [hydef]; positivity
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
      have hu := em2_unit_F5996 (hypos k) hs0 hs1 hsm hs2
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

/-- PROVED burst 20261129 S1 EM2-split-p3, planned as LEAF MEDIUM: for `c > 0` the remainder
integral `s ↦ ∫_c^∞ B₂({u-α}) u^(-s-2) du` is analytic on `Re s > -1`. Titchmarsh Section 2.1,
after display 2.1.5: the integral converges absolutely and locally uniformly there since
`|B₂| ≤ 1/6`. In Lean the integral is the Mellin transform at `-s-1` of the bounded weight
`1_{u>c} B₂({u-α})`, which vanishes near `0`, so `mellin_differentiableAt_of_isBigO_rpow` gives
differentiability and `DifferentiableOn.analyticOnNhd` analyticity on the open half plane. -/
private theorem EM2_shift_int_analyticOnNhd_F5996 {α c : ℝ} (hc : 0 < c) :
    AnalyticOnNhd ℂ (fun s : ℂ => ∫ u in Ioi c,
      (((Int.fract (u - α)) ^ 2 - Int.fract (u - α) + 1 / 6 : ℝ) : ℂ) * (u : ℂ) ^ (-s - 2))
      {s : ℂ | -1 < s.re} := by
  set B : ℝ → ℂ := fun u => (((Int.fract (u - α)) ^ 2 - Int.fract (u - α) + 1 / 6 : ℝ) : ℂ)
    with hBdef
  set g : ℝ → ℂ := (Ioi c).indicator B with hgdef
  have hBr : Continuous fun x : ℝ => (Int.fract x) ^ 2 - Int.fract x + 1 / 6 :=
    ContinuousOn.comp_fract'' (f := fun y : ℝ => y ^ 2 - y + 1 / 6) (by fun_prop) (by norm_num)
  have hBc : Continuous B :=
    Complex.continuous_ofReal.comp (hBr.comp (continuous_id.sub continuous_const))
  have hBb : ∀ x, ‖B x‖ ≤ 1 := by
    intro x
    have h0 := Int.fract_nonneg (x - α)
    have h1 := Int.fract_lt_one (x - α)
    simp only [hBdef, Complex.norm_real, Real.norm_eq_abs]
    rw [abs_le]; constructor <;> nlinarith
  have hgb : ∀ x, ‖g x‖ ≤ 1 := by
    intro x
    simp only [hgdef, indicator]
    split_ifs
    · exact hBb x
    · simp
  have key : ∀ s : ℂ, (∫ u in Ioi c,
      (((Int.fract (u - α)) ^ 2 - Int.fract (u - α) + 1 / 6 : ℝ) : ℂ) * (u : ℂ) ^ (-s - 2)) =
      mellin g (-s - 1) := by
    intro s
    calc (∫ u in Ioi c,
          (((Int.fract (u - α)) ^ 2 - Int.fract (u - α) + 1 / 6 : ℝ) : ℂ) * (u : ℂ) ^ (-s - 2))
        = ∫ t in Ioi 0 ∩ Ioi c, (t : ℂ) ^ (-s - 1 - 1) • B t := by
          rw [Ioi_inter_Ioi, sup_eq_right.mpr hc.le]
          refine setIntegral_congr_fun measurableSet_Ioi (fun t _ => ?_)
          simp only [smul_eq_mul, hBdef]
          rw [show -s - 1 - 1 = -s - 2 by ring]
          ring
      _ = ∫ t in Ioi 0, (Ioi c).indicator (fun t => (t : ℂ) ^ (-s - 1 - 1) • B t) t :=
          (setIntegral_indicator measurableSet_Ioi).symm
      _ = mellin g (-s - 1) := by
          unfold mellin
          congr 1
          ext t
          simp only [hgdef, indicator]
          split_ifs <;> simp
  have hfun : (fun s : ℂ => ∫ u in Ioi c,
      (((Int.fract (u - α)) ^ 2 - Int.fract (u - α) + 1 / 6 : ℝ) : ℂ) * (u : ℂ) ^ (-s - 2)) =
      fun s => mellin g (-s - 1) := funext key
  rw [hfun]
  have hfc : LocallyIntegrableOn g (Ioi 0) :=
    ((hBc.locallyIntegrable).indicator measurableSet_Ioi).locallyIntegrableOn _
  have hf_top : g =O[atTop] (· ^ (-(0 : ℝ))) := by
    refine Asymptotics.IsBigO.of_bound 1 (Eventually.of_forall fun x => ?_)
    simp only [neg_zero, Real.rpow_zero, norm_one, mul_one]
    exact hgb x
  have hd : DifferentiableOn ℂ (fun s => mellin g (-s - 1)) {s : ℂ | -1 < s.re} := by
    intro z hz
    have hz' : -1 < z.re := hz
    have hf_bot : g =O[𝓝[>] 0] (· ^ (-((-z - 1).re - 1))) := by
      refine (Asymptotics.isBigO_zero _ _).congr' ?_ EventuallyEq.rfl
      filter_upwards [Ioo_mem_nhdsGT hc] with t ht
      have hn : t ∉ Ioi c := by rw [mem_Ioi, not_lt]; exact ht.2.le
      simp only [hgdef]
      exact (Set.indicator_of_notMem hn _).symm
    have hm : DifferentiableAt ℂ (mellin g) (-z - 1) :=
      mellin_differentiableAt_of_isBigO_rpow hfc hf_top
        (by simp only [sub_re, neg_re, one_re]; linarith) hf_bot (by linarith)
    exact (hm.comp z ((differentiableAt_id.neg).sub_const 1)).differentiableWithinAt
  exact hd.analyticOnNhd (isOpen_lt continuous_const Complex.continuous_re)

/-- The set `{Re s > 0} \ {1}` is covered by four convex open pieces, upper and lower quadrant
strips, the half plane `Re s > 1` and the strip `0 < Re s < 1`, and their union is
preconnected through the points `2 + i`, `2 - i` and `1/2 + i`. -/
private lemma isPreconnected_EM2_pieces_F5996 :
    IsPreconnected ((({z : ℂ | 0 < z.re} ∩ {z : ℂ | 0 < z.im} ∪ {z : ℂ | 1 < z.re}) ∪
      ({z : ℂ | 0 < z.re} ∩ {z : ℂ | z.im < 0})) ∪ ({z : ℂ | 0 < z.re} ∩ {z : ℂ | z.re < 1})) := by
  have hHp : IsPreconnected ({z : ℂ | 0 < z.re} ∩ {z : ℂ | 0 < z.im}) :=
    ((convex_halfSpace_re_gt 0).inter (convex_halfSpace_im_gt 0)).isPreconnected
  have hR : IsPreconnected {z : ℂ | 1 < z.re} := (convex_halfSpace_re_gt 1).isPreconnected
  have hHm : IsPreconnected ({z : ℂ | 0 < z.re} ∩ {z : ℂ | z.im < 0}) :=
    ((convex_halfSpace_re_gt 0).inter (convex_halfSpace_im_lt 0)).isPreconnected
  have hS : IsPreconnected ({z : ℂ | 0 < z.re} ∩ {z : ℂ | z.re < 1}) :=
    ((convex_halfSpace_re_gt 0).inter (convex_halfSpace_re_lt 1)).isPreconnected
  have m1 : (2 + I : ℂ) ∈ {z : ℂ | 0 < z.re} ∩ {z : ℂ | 0 < z.im} := by
    constructor <;> simp
  have m2 : (2 + I : ℂ) ∈ {z : ℂ | 1 < z.re} := by
    show (1 : ℝ) < (2 + I).re
    norm_num
  have U1 := IsPreconnected.union (2 + I) m1 m2 hHp hR
  have m3 : (2 - I : ℂ) ∈ {z : ℂ | 0 < z.re} ∩ {z : ℂ | 0 < z.im} ∪ {z : ℂ | 1 < z.re} := by
    right
    show (1 : ℝ) < (2 - I).re
    norm_num
  have m4 : (2 - I : ℂ) ∈ {z : ℂ | 0 < z.re} ∩ {z : ℂ | z.im < 0} := by
    constructor <;> simp
  have U2 := IsPreconnected.union (2 - I) m3 m4 U1 hHm
  have m5 : ((1 / 2 : ℂ) + I) ∈ ({z : ℂ | 0 < z.re} ∩ {z : ℂ | 0 < z.im} ∪ {z : ℂ | 1 < z.re}) ∪
      ({z : ℂ | 0 < z.re} ∩ {z : ℂ | z.im < 0}) := by
    left; left
    constructor
    · show (0 : ℝ) < ((1 / 2 : ℂ) + I).re
      norm_num
    · show (0 : ℝ) < ((1 / 2 : ℂ) + I).im
      norm_num
  have m6 : ((1 / 2 : ℂ) + I) ∈ {z : ℂ | 0 < z.re} ∩ {z : ℂ | z.re < 1} := by
    constructor
    · show (0 : ℝ) < ((1 / 2 : ℂ) + I).re
      norm_num
    · show ((1 / 2 : ℂ) + I).re < 1
      norm_num
  exact IsPreconnected.union ((1 / 2 : ℂ) + I) m5 m6 U2 hS

/-- Assembly, burst 20261129 S1 EM2-split-p3: the statement of `LEAF_hurwitzZeta_EM2_eq`
character for character. Both sides are analytic on `{Re s > 0} \ {1}`, the left by
`differentiableAt_hurwitzZeta`, the right by `EM2_shift_int_analyticOnNhd_F5996` at `c = N + α`,
they agree near `s = 2` by `hurwitzZeta_EM2_eq_of_one_lt_re_F5996`, and the identity theorem
carries the equality over the preconnected set `isPreconnected_EM2_pieces_F5996`. -/
private theorem hurwitzZeta_EM2_eq_of_F5996 {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) {s : ℂ}
    (hs : 0 < s.re) (h1 : s ≠ 1) (N : ℕ) :
    hurwitzZeta (α : UnitAddCircle) s =
      ((∑ n ∈ Finset.range N, ((n : ℂ) + (α : ℂ)) ^ (-s)) +
        ((N : ℂ) + (α : ℂ)) ^ (1 - s) / (s - 1) + ((N : ℂ) + (α : ℂ)) ^ (-s) / 2 +
        s * ((N : ℂ) + (α : ℂ)) ^ (-s - 1) / 12) -
      s * (s + 1) / 2 * ∫ u in Ioi ((N : ℝ) + α),
        (((Int.fract (u - α)) ^ 2 - Int.fract (u - α) + 1 / 6 : ℝ) : ℂ) * (u : ℂ) ^ (-s - 2) := by
  set U : Set ℂ := (({z : ℂ | 0 < z.re} ∩ {z : ℂ | 0 < z.im} ∪ {z : ℂ | 1 < z.re}) ∪
      ({z : ℂ | 0 < z.re} ∩ {z : ℂ | z.im < 0})) ∪ ({z : ℂ | 0 < z.re} ∩ {z : ℂ | z.re < 1})
    with hUdef
  set V : Set ℂ := {z : ℂ | 0 < z.re} ∩ {1}ᶜ with hVdef
  have hVo : IsOpen V := (isOpen_lt continuous_const Complex.continuous_re).inter
    isOpen_compl_singleton
  have hUV : U ⊆ V := by
    intro z hz
    rcases hz with ((⟨h0, him⟩ | h1') | ⟨h0, him⟩) | ⟨h0, hre⟩
    · refine ⟨h0, ?_⟩
      intro h
      rw [mem_singleton_iff] at h
      rw [h] at him
      simp at him
    · have h1'' : (1 : ℝ) < z.re := h1'
      refine ⟨(lt_trans zero_lt_one h1'' : (0 : ℝ) < z.re), ?_⟩
      intro h
      rw [mem_singleton_iff] at h
      rw [h] at h1''
      simp at h1''
    · refine ⟨h0, ?_⟩
      intro h
      rw [mem_singleton_iff] at h
      rw [h] at him
      simp at him
    · refine ⟨h0, ?_⟩
      have hre' : z.re < 1 := hre
      intro h
      rw [mem_singleton_iff] at h
      rw [h] at hre'
      simp at hre'
  have hsU : s ∈ U := by
    rcases lt_trichotomy 0 s.im with him | him | him
    · exact Or.inl (Or.inl (Or.inl ⟨hs, him⟩))
    · rcases lt_trichotomy 1 s.re with hre | hre | hre
      · exact Or.inl (Or.inl (Or.inr hre))
      · exfalso
        apply h1
        apply Complex.ext
        · simp [hre]
        · simp [him]
      · exact Or.inr ⟨hs, hre⟩
    · exact Or.inl (Or.inr ⟨hs, him⟩)
  have h2U : (2 : ℂ) ∈ U := by
    refine Or.inl (Or.inl (Or.inr ?_))
    show (1 : ℝ) < (2 : ℂ).re
    norm_num
  have hc : (0 : ℝ) < (N : ℝ) + α := by positivity
  have hb : ∀ m : ℕ, ((m : ℂ) + (α : ℂ)) ≠ 0 := by
    intro m h
    have := congrArg Complex.re h
    simp only [add_re, natCast_re, ofReal_re, zero_re] at this
    have hm : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg (α := ℝ) m
    linarith
  have hInt := EM2_shift_int_analyticOnNhd_F5996 (α := α) hc
  -- the left side is analytic on `U`
  have hF : AnalyticOnNhd ℂ (fun z : ℂ => hurwitzZeta (α : UnitAddCircle) z) U := by
    intro z hz
    have hd : DifferentiableOn ℂ (fun z : ℂ => hurwitzZeta (α : UnitAddCircle) z) ({1}ᶜ) :=
      fun w hw => (differentiableAt_hurwitzZeta _ hw).differentiableWithinAt
    exact hd.analyticAt (isOpen_compl_singleton.mem_nhds (hUV hz).2)
  -- the right side is differentiable on `V`, hence analytic on `U`
  have hG : AnalyticOnNhd ℂ (fun z : ℂ =>
      ((∑ n ∈ Finset.range N, ((n : ℂ) + (α : ℂ)) ^ (-z)) +
        ((N : ℂ) + (α : ℂ)) ^ (1 - z) / (z - 1) + ((N : ℂ) + (α : ℂ)) ^ (-z) / 2 +
        z * ((N : ℂ) + (α : ℂ)) ^ (-z - 1) / 12) -
      z * (z + 1) / 2 * ∫ u in Ioi ((N : ℝ) + α),
        (((Int.fract (u - α)) ^ 2 - Int.fract (u - α) + 1 / 6 : ℝ) : ℂ) * (u : ℂ) ^ (-z - 2)) U := by
    have hd : DifferentiableOn ℂ (fun z : ℂ =>
        ((∑ n ∈ Finset.range N, ((n : ℂ) + (α : ℂ)) ^ (-z)) +
          ((N : ℂ) + (α : ℂ)) ^ (1 - z) / (z - 1) + ((N : ℂ) + (α : ℂ)) ^ (-z) / 2 +
          z * ((N : ℂ) + (α : ℂ)) ^ (-z - 1) / 12) -
        z * (z + 1) / 2 * ∫ u in Ioi ((N : ℝ) + α),
          (((Int.fract (u - α)) ^ 2 - Int.fract (u - α) + 1 / 6 : ℝ) : ℂ) *
            (u : ℂ) ^ (-z - 2)) V := by
      intro z hz
      have hz0 : 0 < z.re := hz.1
      have hz1 : z - 1 ≠ 0 := sub_ne_zero.mpr hz.2
      have hI : DifferentiableAt ℂ (fun s : ℂ => ∫ u in Ioi ((N : ℝ) + α),
          (((Int.fract (u - α)) ^ 2 - Int.fract (u - α) + 1 / 6 : ℝ) : ℂ) *
            (u : ℂ) ^ (-s - 2)) z :=
        (hInt z (show -1 < z.re by linarith)).differentiableAt
      have hneg : DifferentiableAt ℂ (fun s : ℂ => -s) z := differentiableAt_id.neg
      have hsum : DifferentiableAt ℂ
          (fun s : ℂ => ∑ n ∈ Finset.range N, ((n : ℂ) + (α : ℂ)) ^ (-s)) z :=
        DifferentiableAt.fun_sum (fun n _ => hneg.const_cpow (Or.inl (hb n)))
      have h1s : DifferentiableAt ℂ (fun s : ℂ => ((N : ℂ) + (α : ℂ)) ^ (1 - s) / (s - 1)) z :=
        ((differentiableAt_const (1 : ℂ)).sub differentiableAt_id |>.const_cpow
          (Or.inl (hb N))).div (differentiableAt_id.sub_const 1) hz1
      have h2s : DifferentiableAt ℂ (fun s : ℂ => ((N : ℂ) + (α : ℂ)) ^ (-s) / 2) z :=
        (hneg.const_cpow (Or.inl (hb N))).div_const 2
      have h3s : DifferentiableAt ℂ (fun s : ℂ => s * ((N : ℂ) + (α : ℂ)) ^ (-s - 1) / 12) z :=
        (differentiableAt_id.mul ((hneg.sub_const 1).const_cpow (Or.inl (hb N)))).div_const 12
      have h4s : DifferentiableAt ℂ (fun s : ℂ => s * (s + 1) / 2) z :=
        (differentiableAt_id.mul (differentiableAt_id.add_const 1)).div_const 2
      exact ((((hsum.add h1s).add h2s).add h3s).sub (h4s.mul hI)).differentiableWithinAt
    intro z hz
    exact hd.analyticAt (hVo.mem_nhds (hUV hz))
  have hev : (fun z : ℂ => hurwitzZeta (α : UnitAddCircle) z) =ᶠ[𝓝 (2 : ℂ)] (fun z : ℂ =>
      ((∑ n ∈ Finset.range N, ((n : ℂ) + (α : ℂ)) ^ (-z)) +
        ((N : ℂ) + (α : ℂ)) ^ (1 - z) / (z - 1) + ((N : ℂ) + (α : ℂ)) ^ (-z) / 2 +
        z * ((N : ℂ) + (α : ℂ)) ^ (-z - 1) / 12) -
      z * (z + 1) / 2 * ∫ u in Ioi ((N : ℝ) + α),
        (((Int.fract (u - α)) ^ 2 - Int.fract (u - α) + 1 / 6 : ℝ) : ℂ) * (u : ℂ) ^ (-z - 2)) := by
    have hmem : {z : ℂ | 1 < z.re} ∈ 𝓝 (2 : ℂ) :=
      (isOpen_lt continuous_const Complex.continuous_re).mem_nhds
        (show (1 : ℝ) < (2 : ℂ).re by norm_num)
    filter_upwards [hmem] with z hz
    exact hurwitzZeta_EM2_eq_of_one_lt_re_F5996 hα0 hα1 hz N
  exact AnalyticOnNhd.eqOn_of_preconnected_of_eventuallyEq hF hG isPreconnected_EM2_pieces_F5996 h2U
    hev hsU

end Em2F5996

/-! ## The sharpened Euler-Maclaurin tail estimate

The two term formula of the previous section has a remainder bounded by `|B₂| ≤ 1/6`, much too
crude for the leaf.  One integration by parts against the periodic antiderivative
`Φ(v) = v³/3 - v²/2 + v/6` of `B₂` (vanishing at the integers, bounded by `1/6`) buys a factor
`x⁻¹`, turning the `O(c^(-3/2))` remainder into `O(c^(-5/2))`.

The ingredients `hasDerivWithinAt_fract_F5996`, `continuous_B2fract_F5996`,
`integrableOn_weight_cpow_F5996` and `ibp_gen_F5996` are the lab lemmas of `Feed1122ZetaEM4`,
with `Ioi 1` generalised to `Ioi c` and the boundary term kept. -/

section TailF5996

open MeasureTheory Filter Topology HurwitzZeta

/-- The fractional part has right derivative `1` everywhere. -/
private lemma hasDerivWithinAt_fract_F5996 (x : ℝ) : HasDerivWithinAt Int.fract 1 (Ioi x) x := by
  have hlt : x < ⌊x⌋ + 1 := Int.lt_floor_add_one x
  have hev : Int.fract =ᶠ[𝓝[>] x] fun y => y - ⌊x⌋ := by
    filter_upwards [Ico_mem_nhdsGT hlt] with y hy
    have : ⌊y⌋ = ⌊x⌋ := by
      rw [Int.floor_eq_iff]
      exact ⟨(Int.floor_le x).trans hy.1, hy.2⟩
    rw [Int.fract, this]
  have h1 : HasDerivWithinAt (fun y : ℝ => y - ⌊x⌋) 1 (Ioi x) x :=
    ((hasDerivAt_id x).sub_const _).hasDerivWithinAt
  exact h1.congr_of_eventuallyEq hev (by rw [Int.fract])

/-- `B₂({x})` is continuous, since `B₂(0) = B₂(1)`. -/
private lemma continuous_B2fract_F5996 :
    Continuous fun x : ℝ => (Int.fract x) ^ 2 - Int.fract x + 1 / 6 :=
  ContinuousOn.comp_fract'' (f := fun y : ℝ => y ^ 2 - y + 1 / 6) (by fun_prop) (by norm_num)

/-- A bounded measurable real weight times `x^a`, `Re a < -1`, is integrable on `(c, ∞)`. -/
private lemma integrableOn_weight_cpow_F5996 {g : ℝ → ℝ} (hg : Measurable g) {C : ℝ}
    (hC : ∀ x, |g x| ≤ C) {c : ℝ} (hc : 0 < c) {a : ℂ} (ha : a.re < -1) :
    IntegrableOn (fun x : ℝ => ((g x : ℝ) : ℂ) * (x : ℂ) ^ a) (Ioi c) := by
  have hint : IntegrableOn (fun x : ℝ => C * x ^ a.re) (Ioi c) :=
    (integrableOn_Ioi_rpow_of_lt ha hc).const_mul C
  refine hint.mono' ?_ ?_
  · exact ((Complex.measurable_ofReal.comp hg).mul
      (Complex.measurable_ofReal.pow_const _)).aestronglyMeasurable
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    rw [mem_Ioi] at hx
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
      Complex.norm_cpow_eq_rpow_re_of_pos (by linarith)]
    exact mul_le_mul_of_nonneg_right (hC x) (Real.rpow_nonneg (by linarith) _)

/-- Integration by parts on `(c, ∞)`: for `P` continuous with right derivative `p`, both bounded,
and `Re a < -1`, `∫ p x x^a + a ∫ P x x^(a-1) = -P(c) c^a`. -/
private lemma ibp_gen_F5996 {P p : ℝ → ℝ} (hPc : Continuous P)
    (hPd : ∀ x, HasDerivWithinAt P (p x) (Ioi x) x) (hPm : Measurable P) (hpm : Measurable p)
    {C C' : ℝ} (hPb : ∀ x, |P x| ≤ C) (hpb : ∀ x, |p x| ≤ C')
    {c : ℝ} (hc : 0 < c) {a : ℂ} (ha : a.re < -1) :
    (∫ x in Ioi c, ((p x : ℝ) : ℂ) * (x : ℂ) ^ a) +
      a * ∫ x in Ioi c, ((P x : ℝ) : ℂ) * (x : ℂ) ^ (a - 1) =
      -((P c : ℝ) : ℂ) * (c : ℂ) ^ a := by
  set f1 : ℝ → ℂ := fun x => ((p x : ℝ) : ℂ) * (x : ℂ) ^ a with hf1
  set f2 : ℝ → ℂ := fun x => ((P x : ℝ) : ℂ) * (x : ℂ) ^ (a - 1) with hf2
  set G : ℝ → ℂ := fun x => ((P x : ℝ) : ℂ) * (x : ℂ) ^ a with hG
  have i1 : IntegrableOn f1 (Ioi c) := integrableOn_weight_cpow_F5996 hpm hpb hc ha
  have i2 : IntegrableOn f2 (Ioi c) :=
    integrableOn_weight_cpow_F5996 hPm hPb hc (by simp only [sub_re, one_re]; linarith)
  have i12 : IntegrableOn (fun x => f1 x + a * f2 x) (Ioi c) := i1.add (i2.const_mul _)
  have hr : a ≠ 0 := by intro h; rw [h] at ha; simp at ha; linarith
  have hderiv : ∀ x ∈ Ioi c, HasDerivWithinAt G (f1 x + a * f2 x) (Ioi x) x := by
    intro x hx
    rw [mem_Ioi] at hx
    have hp : HasDerivAt (fun y : ℝ => (y : ℂ) ^ a) (a * (x : ℂ) ^ (a - 1)) x :=
      hasDerivAt_ofReal_cpow_const (by linarith) hr
    have := (hPd x).ofReal_comp.mul hp.hasDerivWithinAt
    convert this using 1
    simp only [hf1, hf2]
    ring
  have hGcont : ∀ b : ℝ, ContinuousOn G (Icc c b) := by
    intro b
    refine ContinuousOn.mul (Complex.continuous_ofReal.comp hPc).continuousOn ?_
    intro x hx
    have hx0 : 0 < x := lt_of_lt_of_le hc hx.1
    exact (hasDerivAt_ofReal_cpow_const hx0.ne' hr).continuousAt.continuousWithinAt
  have hfin : ∀ n : ℕ, ∫ x in c..(c + n), (f1 x + a * f2 x) = G (c + n) - G c := by
    intro n
    have hn' : c ≤ c + (n : ℝ) := by
      linarith [Nat.cast_nonneg (α := ℝ) n]
    apply intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le hn' (hGcont (c + n))
    · intro x hx
      exact hderiv x (by rw [mem_Ioi]; exact hx.1)
    · exact (intervalIntegrable_iff_integrableOn_Ioc_of_le hn').mpr
        (i12.mono_set Ioc_subset_Ioi_self)
  have his : Tendsto (fun n : ℕ => c + (n : ℝ)) atTop atTop := by
    simpa only [add_comm] using
      (tendsto_atTop_add_const_right atTop c tendsto_natCast_atTop_atTop)
  have hlim1 : Tendsto (fun n : ℕ => ∫ x in c..(c + n), (f1 x + a * f2 x)) atTop
      (𝓝 (∫ x in Ioi c, (f1 x + a * f2 x))) :=
    intervalIntegral_tendsto_integral_Ioi c i12 his
  have hbase : Tendsto (fun n : ℕ => (c + (n : ℝ)) ^ a.re) atTop (𝓝 0) := by
    have h := (tendsto_rpow_neg_atTop (y := -a.re) (by linarith)).comp his
    refine h.congr' (Eventually.of_forall fun n => ?_)
    simp only [Function.comp_apply, neg_neg]
  have hlim2 : Tendsto (fun n : ℕ => ∫ x in c..(c + n), (f1 x + a * f2 x)) atTop
      (𝓝 (0 - ((P c : ℝ) : ℂ) * (c : ℂ) ^ a)) := by
    have h0 : Tendsto (fun n : ℕ => G (c + n)) atTop (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      have hb : Tendsto (fun n : ℕ => C * (c + (n : ℝ)) ^ a.re) atTop (𝓝 0) := by
        simpa using hbase.const_mul C
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hb
        (fun n => norm_nonneg _) (fun n => ?_)
      rw [hG, norm_mul, Complex.norm_real, Real.norm_eq_abs]
      rw [Complex.norm_cpow_eq_rpow_re_of_pos (by positivity)]
      exact mul_le_mul_of_nonneg_right (hPb _) (Real.rpow_nonneg (by positivity) _)
    have hGt : Tendsto (fun n : ℕ => G (c + n) - G c) atTop
        (𝓝 (0 - ((P c : ℝ) : ℂ) * (c : ℂ) ^ a)) := by
      simpa only [hG] using h0.sub_const (G c)
    refine hGt.congr' (Eventually.of_forall fun n => ?_)
    exact (hfin n).symm
  have hval := tendsto_nhds_unique hlim1 hlim2
  rw [integral_add i1 (i2.const_mul _), integral_const_mul] at hval
  simpa only [zero_sub, neg_mul] using hval

/-- `|B₂({y})| ≤ 1/6`. -/
private lemma abs_B2_le_F5996 (y : ℝ) : |(Int.fract y) ^ 2 - Int.fract y + 1 / 6| ≤ 1 / 6 := by
  have h0 := Int.fract_nonneg y
  have h1 := Int.fract_lt_one y
  rw [abs_le]; constructor <;> nlinarith

/-- `Φ(v) = v³/3 - v²/2 + v/6`, the periodic antiderivative of `B₂` that vanishes at integers. -/
private lemma continuous_Phi_F5996 (α : ℝ) :
    Continuous fun u : ℝ => ((Int.fract (u - α)) ^ 3 / 3 - (Int.fract (u - α)) ^ 2 / 2 +
      (Int.fract (u - α)) / 6) := by
  have hbase : Continuous fun x : ℝ => (Int.fract x) ^ 3 / 3 - (Int.fract x) ^ 2 / 2 +
      (Int.fract x) / 6 :=
    ContinuousOn.comp_fract'' (f := fun y : ℝ => y ^ 3 / 3 - y ^ 2 / 2 + y / 6)
      (by fun_prop) (by norm_num)
  exact hbase.comp (continuous_id.sub continuous_const)

/-- `Φ({· - α})` has right derivative `B₂({x - α})` everywhere. -/
private lemma hasDerivWithinAt_Phi_F5996 (α x : ℝ) :
    HasDerivWithinAt (fun u : ℝ => ((Int.fract (u - α)) ^ 3 / 3 - (Int.fract (u - α)) ^ 2 / 2 +
      (Int.fract (u - α)) / 6))
      ((Int.fract (x - α)) ^ 2 - Int.fract (x - α) + 1 / 6) (Ioi x) x := by
  have hsub : HasDerivWithinAt (fun u : ℝ => u - α) (1 : ℝ) (Ioi x) x :=
    ((hasDerivAt_id x).sub_const α).hasDerivWithinAt
  have hψ : HasDerivWithinAt (fun u : ℝ => Int.fract (u - α)) (1 : ℝ) (Ioi x) x := by
    have h2 : HasDerivWithinAt Int.fract (1 : ℝ) (Ioi (x - α)) (x - α) :=
      hasDerivWithinAt_fract_F5996 (x - α)
    have hc := h2.comp x hsub (by
      intro y hy
      simp only [Set.mem_Ioi] at hy ⊢
      linarith)
    simpa only [Function.comp_def, mul_one] using hc
  have hg : HasDerivAt (fun y : ℝ => y ^ 3 / 3 - y ^ 2 / 2 + y / 6)
      ((Int.fract (x - α)) ^ 2 - Int.fract (x - α) + 1 / 6) (Int.fract (x - α)) := by
    have a1 : HasDerivAt (fun y : ℝ => y ^ 3 / 3) ((Int.fract (x - α)) ^ 2)
        (Int.fract (x - α)) := by
      have h := (hasDerivAt_pow 3 (Int.fract (x - α))).div_const 3
      convert h using 1
      ring
    have a2 : HasDerivAt (fun y : ℝ => y ^ 2 / 2) (Int.fract (x - α))
        (Int.fract (x - α)) := by
      have h := (hasDerivAt_pow 2 (Int.fract (x - α))).div_const 2
      convert h using 1
      ring
    have a3 : HasDerivAt (fun y : ℝ => y / 6) (1 / 6) (Int.fract (x - α)) := by
      simpa using (hasDerivAt_id (Int.fract (x - α))).div_const 6
    have h := (a1.sub a2).add a3
    have hfun : ((fun y : ℝ => y ^ 3 / 3) - (fun y : ℝ => y ^ 2 / 2) + (fun y : ℝ => y / 6))
        = fun y : ℝ => y ^ 3 / 3 - y ^ 2 / 2 + y / 6 := by
      funext y
      simp only [Pi.sub_apply, Pi.add_apply]
    rw [hfun] at h
    convert h using 1
  have hc := hg.comp_hasDerivWithinAt x hψ
  simpa only [Function.comp_def, mul_one] using hc

/-- `|Φ(v)| ≤ 1/6` on `[0,1]`, through `Φ(v) = v (2v - 1) (v - 1) / 6`. -/
private lemma abs_Phi_le_F5996 (y : ℝ) :
    |((Int.fract y) ^ 3 / 3 - (Int.fract y) ^ 2 / 2 + (Int.fract y) / 6)| ≤ 1 / 6 := by
  have hfac : ∀ v : ℝ, v ^ 3 / 3 - v ^ 2 / 2 + v / 6 = v * (2 * v - 1) * (v - 1) / 6 := by
    intro v; ring
  have h0 := Int.fract_nonneg y
  have h1 := Int.fract_lt_one y
  rw [hfac, abs_div, abs_mul, abs_mul]
  have e1 : |(Int.fract y : ℝ)| ≤ 1 := by rw [abs_of_nonneg h0]; linarith
  have e2 : |2 * (Int.fract y : ℝ) - 1| ≤ 1 := by rw [abs_le]; constructor <;> linarith
  have e3 : |(Int.fract y : ℝ) - 1| ≤ 1 := by rw [abs_of_nonpos (by linarith)]; linarith
  have hb1 : |(Int.fract y : ℝ)| * |2 * (Int.fract y : ℝ) - 1| ≤ 1 := by
    simpa using mul_le_mul e1 e2 (abs_nonneg _) (by norm_num : (0:ℝ) ≤ 1)
  have hb2 : |(Int.fract y : ℝ)| * |2 * (Int.fract y : ℝ) - 1| * |(Int.fract y : ℝ) - 1| ≤ 1 := by
    simpa using mul_le_mul hb1 e3 (abs_nonneg _) (by norm_num : (0:ℝ) ≤ 1)
  rw [abs_of_pos (by norm_num : (0:ℝ) < 6)]
  linarith

end TailF5996

/-- The `B₂` remainder integral against the periodic cubic antiderivative: one integration by
parts buys a factor `x⁻¹`, so the remainder is `O(c^(-5/2))` rather than `O(c^(-3/2))`. -/
private lemma shift_int_le_F5996 {α c : ℝ} (hc : 0 < c) {s : ℂ} (hs : s.re = 1 / 2) :
    ‖∫ u in Ioi c, (((Int.fract (u - α)) ^ 2 - Int.fract (u - α) + 1 / 6 : ℝ) : ℂ) *
        (u : ℂ) ^ (-s - 2)‖ ≤
      (1 / 6) * (2 / 5) * ‖s + 2‖ * c ^ (-(5 / 2) : ℝ) + (1 / 6) * c ^ (-(5 / 2) : ℝ) := by
  have hre : ((-s - 2 : ℂ)).re = -(5 / 2 : ℝ) := by
    have e : (-s - 2 : ℂ) = -(s + 2) := by ring
    rw [e, Complex.neg_re, Complex.add_re, hs]
    norm_num
  have hre2 : ((-s - 2 : ℂ)).re - 1 < -1 := by rw [hre]; norm_num
  have ha : (-s - 2 : ℂ).re < -1 := by rw [hre]; norm_num
  set P : ℝ → ℝ := fun u => (Int.fract (u - α)) ^ 3 / 3 - (Int.fract (u - α)) ^ 2 / 2 +
    (Int.fract (u - α)) / 6 with hP
  set p : ℝ → ℝ := fun u => (Int.fract (u - α)) ^ 2 - Int.fract (u - α) + 1 / 6 with hp
  have hPc : Continuous P := continuous_Phi_F5996 α
  have hPd : ∀ x, HasDerivWithinAt P (p x) (Ioi x) x := fun x => hasDerivWithinAt_Phi_F5996 α x
  have hpm : Measurable p :=
    (continuous_B2fract_F5996.comp (continuous_id.sub continuous_const)).measurable
  have hPm : Measurable P := hPc.measurable
  have hpb : ∀ x, |p x| ≤ 1 / 6 := fun x => abs_B2_le_F5996 (x - α)
  have hPb : ∀ x, |P x| ≤ 1 / 6 := fun x => abs_Phi_le_F5996 (x - α)
  have hkey := ibp_gen_F5996 hPc hPd hPm hpm hPb hpb hc ha
  have hI2 : ‖∫ x in Ioi c, ((P x : ℝ) : ℂ) * (x : ℂ) ^ ((-s - 2) - 1)‖ ≤
      (1 / 6) * (2 / 5) * c ^ (-(5 / 2) : ℝ) := by
    have hintP : IntegrableOn (fun x : ℝ => ((P x : ℝ) : ℂ) * (x : ℂ) ^ ((-s - 2) - 1))
        (Ioi c) := integrableOn_weight_cpow_F5996 hPm hPb hc hre2
    have hdom : IntegrableOn (fun x : ℝ => (1 / 6 : ℝ) * x ^ (((-s - 2 : ℂ)).re - 1))
        (Ioi c) := (integrableOn_Ioi_rpow_of_lt hre2 hc).const_mul _
    have hmono : (∫ x in Ioi c, ‖((P x : ℝ) : ℂ) * (x : ℂ) ^ ((-s - 2) - 1)‖) ≤
        ∫ x in Ioi c, (1 / 6 : ℝ) * x ^ (((-s - 2 : ℂ)).re - 1) := by
      refine integral_mono_ae hintP.norm hdom ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
      rw [mem_Ioi] at hx
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
        Complex.norm_cpow_eq_rpow_re_of_pos (by linarith)]
      exact mul_le_mul_of_nonneg_right (hPb x) (Real.rpow_nonneg (by linarith) _)
    have hval : (∫ x in Ioi c, (1 / 6 : ℝ) * x ^ (((-s - 2 : ℂ)).re - 1)) =
        (1 / 6) * (2 / 5) * c ^ (-(5 / 2) : ℝ) := by
      rw [integral_const_mul, hre]
      rw [show (-(5 / 2 : ℝ) - 1) = -(7 / 2 : ℝ) by norm_num]
      rw [integral_Ioi_rpow_of_lt (by norm_num : (-(7 / 2) : ℝ) < -1) hc]
      rw [show (-(7 / 2 : ℝ) + 1) = -(5 / 2 : ℝ) by norm_num]
      field_simp
    calc ‖∫ x in Ioi c, ((P x : ℝ) : ℂ) * (x : ℂ) ^ ((-s - 2) - 1)‖
        ≤ ∫ x in Ioi c, ‖((P x : ℝ) : ℂ) * (x : ℂ) ^ ((-s - 2) - 1)‖ :=
          norm_integral_le_integral_norm _
      _ ≤ _ := hmono
      _ = _ := hval
  have hnormc : ‖(c : ℂ) ^ (-s - 2)‖ = c ^ (-(5 / 2) : ℝ) := by
    rw [Complex.norm_cpow_eq_rpow_re_of_pos hc, hre]
  have hPcb : ‖((P c : ℝ) : ℂ)‖ ≤ 1 / 6 := by
    rw [Complex.norm_real, Real.norm_eq_abs]; exact hPb c
  have hPceq : ‖((P c : ℝ) : ℂ)‖ = |P c| := by
    rw [Complex.norm_real, Real.norm_eq_abs]
  have hae : ‖(-s - 2 : ℂ)‖ = ‖s + 2‖ := by
    rw [show (-s - 2 : ℂ) = -(s + 2) by ring, norm_neg]
  have e1 : (∫ x in Ioi c, ((p x : ℝ) : ℂ) * (x : ℂ) ^ (-s - 2)) =
      -((-s - 2) * ∫ x in Ioi c, ((P x : ℝ) : ℂ) * (x : ℂ) ^ ((-s - 2) - 1)) -
        ((P c : ℝ) : ℂ) * (c : ℂ) ^ (-s - 2) := by
    linear_combination hkey
  have hstep : ‖∫ x in Ioi c, ((p x : ℝ) : ℂ) * (x : ℂ) ^ (-s - 2)‖ ≤
      ‖s + 2‖ * ((1 / 6) * (2 / 5) * c ^ (-(5 / 2) : ℝ)) + (1 / 6) * c ^ (-(5 / 2) : ℝ) := by
    rw [e1]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_neg, norm_mul, norm_mul, hae, hnormc, hPceq]
    have hn : (0:ℝ) ≤ ‖s + 2‖ := norm_nonneg _
    have hc5 : (0:ℝ) ≤ c ^ (-(5 / 2) : ℝ) := Real.rpow_nonneg hc.le _
    have hp6 : |P c| ≤ 1 / 6 := hPb c
    nlinarith [mul_le_mul hn hI2 (norm_nonneg _) hn,
      mul_le_mul_of_nonneg_right hp6 hc5]
  calc ‖∫ u in Ioi c, (((Int.fract (u - α)) ^ 2 - Int.fract (u - α) + 1 / 6 : ℝ) : ℂ) *
        (u : ℂ) ^ (-s - 2)‖
      = ‖∫ u in Ioi c, ((p u : ℝ) : ℂ) * (u : ℂ) ^ (-s - 2)‖ := by rw [hp]
    _ ≤ ‖s + 2‖ * ((1 / 6) * (2 / 5) * c ^ (-(5 / 2) : ℝ)) + (1 / 6) * c ^ (-(5 / 2) : ℝ) := hstep
    _ = (1 / 6) * (2 / 5) * ‖s + 2‖ * c ^ (-(5 / 2) : ℝ) + (1 / 6) * c ^ (-(5 / 2) : ℝ) := by ring

variable {q : ℕ} [NeZero q]

/-- The first one hundred terms in one residue class, with its integral and endpoint tail. -/
noncomputable def thirteenEulerBlock_F5996 (a : ℕ) (s : ℂ) : ℂ :=
  (∑ m ∈ Finset.range 100, ((13 * m + a : ℕ) : ℂ) ^ (-s)) +
    ((1300 + a : ℕ) : ℂ) ^ (1 - s) / (13 * (s - 1)) +
    ((1300 + a : ℕ) : ℂ) ^ (-s) / 2

/-- The finite conductor thirteen approximation, weighted by the character values. -/
noncomputable def thirteenApprox_F5996 (χ : DirichletCharacter ℂ 13) (s : ℂ) : ℂ :=
  ∑ a : ZMod 13, χ a * thirteenEulerBlock_F5996 a.val s

/-! ## Scaling the Euler-Maclaurin formula to base `13 (N + α)`

The block `thirteenEulerBlock_F5996` is the progression sum based at `13 (N + α)`; the identity
of the previous section is based at `N + α`.  The four lemmas below pull the factor `13^(-s)`
through, using `(13 x)^r = 13^r x^r` at real bases. -/

section ScaleF5996

/-- Pull a factor `13^(-s)` into the exponent. -/
private lemma cpow_scale13_F5996 {x : ℝ} (hx : 0 ≤ x) (s r : ℂ) :
    (13 : ℂ) ^ (-s) * ((x : ℝ) : ℂ) ^ r =
      (13 : ℂ) ^ (-s - r) * ((((13 : ℝ) * x : ℝ)) : ℂ) ^ r := by
  have h13 : (0 : ℝ) ≤ 13 := by norm_num
  have h13C : (13 : ℂ) ≠ 0 := by norm_num
  have hcast : ((((13 : ℝ) * x : ℝ)) : ℂ) = (13 : ℂ) * ((x : ℝ) : ℂ) := by
    push_cast; ring
  have hpat : ((13 : ℂ) * ((x : ℝ) : ℂ)) ^ r = (13 : ℂ) ^ r * ((x : ℝ) : ℂ) ^ r := by
    simpa using Complex.mul_cpow_ofReal_nonneg h13 hx r
  rw [hcast, hpat, ← mul_assoc, ← cpow_add _ _ h13C, show -s - r + r = -s by ring]

/-- The residue class sum, scaled. -/
private lemma scaled_sum_gen_F5996 (N : ℕ) {α : ℝ} (hα : 0 ≤ α) {s : ℂ} :
    (13 : ℂ) ^ (-s) * (∑ n ∈ Finset.range N, ((n : ℂ) + (α : ℂ)) ^ (-s)) =
      ∑ n ∈ Finset.range N, ((((13 : ℝ) * ((n : ℝ) + α) : ℝ)) : ℂ) ^ (-s) := by
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun n _ => ?_
  have hx : (0 : ℝ) ≤ (n : ℝ) + α := by positivity
  have hcast : ((n : ℂ) + (α : ℂ)) = ((((n : ℝ) + α : ℝ)) : ℂ) := by push_cast; ring
  rw [hcast, cpow_scale13_F5996 hx s (-s), show -s - (-s) = 0 by ring, cpow_zero, one_mul]

/-- The `y^(1-s)/(s-1)` term, scaled. -/
private lemma scaled_A_gen_F5996 (N : ℕ) {α : ℝ} (hα : 0 ≤ α) {s : ℂ} (h1 : s ≠ 1) :
    (13 : ℂ) ^ (-s) * (((N : ℂ) + (α : ℂ)) ^ (1 - s) / (s - 1)) =
      ((((13 : ℝ) * ((N : ℝ) + α) : ℝ)) : ℂ) ^ (1 - s) / (13 * (s - 1)) := by
  have hx : (0 : ℝ) ≤ (N : ℝ) + α := by positivity
  have hcast : ((N : ℂ) + (α : ℂ)) = ((((N : ℝ) + α : ℝ)) : ℂ) := by push_cast; ring
  rw [hcast, ← mul_div_assoc, cpow_scale13_F5996 hx s (1 - s),
    show -s - (1 - s) = -1 by ring, Complex.cpow_neg_one]
  have h13 : (13 : ℂ) ≠ 0 := by norm_num
  have hs1 : s - 1 ≠ 0 := sub_ne_zero.mpr h1
  field_simp

/-- The `y^(-s)/2` term, scaled. -/
private lemma scaled_B_gen_F5996 (N : ℕ) {α : ℝ} (hα : 0 ≤ α) {s : ℂ} :
    (13 : ℂ) ^ (-s) * (((N : ℂ) + (α : ℂ)) ^ (-s) / 2) =
      ((((13 : ℝ) * ((N : ℝ) + α) : ℝ)) : ℂ) ^ (-s) / 2 := by
  have hx : (0 : ℝ) ≤ (N : ℝ) + α := by positivity
  have hcast : ((N : ℂ) + (α : ℂ)) = ((((N : ℝ) + α : ℝ)) : ℂ) := by push_cast; ring
  rw [hcast, ← mul_div_assoc, cpow_scale13_F5996 hx s (-s), show -s - (-s) = 0 by ring,
    cpow_zero, one_mul]

/-- The `s y^(-s-1)/12` term, scaled. -/
private lemma scaled_C_gen_F5996 (N : ℕ) {α : ℝ} (hα : 0 ≤ α) {s : ℂ} :
    (13 : ℂ) ^ (-s) * (s * ((N : ℂ) + (α : ℂ)) ^ (-s - 1) / 12) =
      13 * s * ((((13 : ℝ) * ((N : ℝ) + α) : ℝ)) : ℂ) ^ (-s - 1) / 12 := by
  have hx : (0 : ℝ) ≤ (N : ℝ) + α := by positivity
  have hcast : ((N : ℂ) + (α : ℂ)) = ((((N : ℝ) + α : ℝ)) : ℂ) := by push_cast; ring
  have hstep : (13 : ℂ) ^ (-s) * (s * (((((N : ℝ) + α : ℝ)) : ℂ) ^ (-s - 1)) / 12)
      = ((13 : ℂ) ^ (-s) * (((((N : ℝ) + α : ℝ)) : ℂ) ^ (-s - 1))) * s / 12 := by ring
  rw [hcast, hstep, cpow_scale13_F5996 hx s (-s - 1), show -s - (-s - 1) = 1 by ring,
    cpow_one]
  ring

/-- The block's first three terms. -/
private lemma block_eq_F5996 (a : ℕ) (s : ℂ) :
    thirteenEulerBlock_F5996 a s =
      (∑ n ∈ Finset.range 100, (((13 * n + a : ℕ) : ℂ)) ^ (-s)) +
        (((1300 + a : ℕ) : ℂ)) ^ (1 - s) / (13 * (s - 1)) +
        (((1300 + a : ℕ) : ℂ)) ^ (-s) / 2 := by
  unfold thirteenEulerBlock_F5996
  rw [div_eq_mul_inv, div_eq_mul_inv]

end ScaleF5996

/-! ## The leaf

The block's error is the single explicit Taylor term `13 s y^(-s-1)/12` plus the remainder
integral, which the sharpened estimate bounds by `O(y^(-5/2))`.  The first term is `1/|s+1|` of
the leaf's allowance, and the second is a factor `X^{-1}` smaller still. -/

/-- The composite estimate on the remainder integral: `13^(-1/2) c^(-5/2) = 169 X^(-5/2)`,
`c = X/13`, and `X^(-5/2) ≤ X^(-3/2)/1300`. -/
private lemma Jcarrier_F5996 {c X : ℝ} (hcX : c = X / 13) (hXpos : 0 < X) (hXge : (1300 : ℝ) ≤ X) :
    (13 : ℝ) ^ (-(1 / 2) : ℝ) * c ^ (-(5 / 2) : ℝ) ≤
      169 * (X ^ (-(3 / 2) : ℝ) * (1 / 1300)) := by
  have hc5 : c ^ (-(5 / 2) : ℝ) = 13 ^ (5 / 2 : ℝ) * X ^ (-(5 / 2) : ℝ) := by
    have hneg : (13 : ℝ) ^ (-(5 / 2) : ℝ) = ((13 : ℝ) ^ (5 / 2 : ℝ))⁻¹ :=
      Real.rpow_neg (by norm_num) (5 / 2)
    rw [hcX, Real.div_rpow hXpos.le (by norm_num : (0:ℝ) ≤ 13), div_eq_mul_inv, hneg, inv_inv]
    ring
  have h13half : (13 : ℝ) ^ (-(1 / 2) : ℝ) * 13 ^ (5 / 2 : ℝ) = 169 := by
    rw [← Real.rpow_add (by norm_num : (0:ℝ) < 13), show (-(1/2) + 5/2 : ℝ) = 2 by norm_num]
    norm_num [Real.rpow_two]
  have hX5 : X ^ (-(5 / 2) : ℝ) = X ^ (-(3 / 2) : ℝ) * X ^ (-1 : ℝ) := by
    rw [← Real.rpow_add hXpos, show (-(3/2) + -1 : ℝ) = -(5/2) by norm_num]
  have hXinv : X ^ (-1 : ℝ) ≤ 1 / 1300 := by
    rw [Real.rpow_neg_one]
    simpa [one_div] using one_div_le_one_div_of_le (by norm_num : (0:ℝ) < 1300) hXge
  have hEq : (13 : ℝ) ^ (-(1 / 2) : ℝ) * c ^ (-(5 / 2) : ℝ) = 169 * X ^ (-(5 / 2) : ℝ) := by
    rw [hc5, show (13 : ℝ) ^ (-(1/2) : ℝ) * (13 ^ (5/2 : ℝ) * X ^ (-(5/2) : ℝ)) =
      ((13 : ℝ) ^ (-(1/2) : ℝ) * 13 ^ (5/2 : ℝ)) * X ^ (-(5/2) : ℝ) by ring, h13half]
  rw [hEq, hX5]
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left hXinv (Real.rpow_nonneg hXpos.le _)) (by norm_num)

/-- The leaf, for a base parameter `α` and a truncation `N` matching the block. -/
private lemma core_F5996 (a : ZMod 13) (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (α : ℝ) (N : ℕ) (hα0 : 0 < α) (hα1 : α ≤ 1)
    (hpt : ((α : ℝ) : UnitAddCircle) = ZMod.toAddCircle a)
    (hbase : (13 : ℝ) * ((N : ℝ) + α) = ((1300 + a.val : ℕ) : ℝ))
    (hsum : ∀ s : ℂ, s ≠ 0 →
      (13 : ℂ) ^ (-s) * (∑ n ∈ Finset.range N, ((n : ℂ) + (α : ℂ)) ^ (-s)) =
        ∑ m ∈ Finset.range 100, (((13 * m + a.val : ℕ) : ℂ)) ^ (-s)) :
    ‖(13 : ℂ) ^ (-(⟨1 / 2, t⟩ : ℂ)) *
        HurwitzZeta.hurwitzZeta (ZMod.toAddCircle a) ⟨1 / 2, t⟩ -
      thirteenEulerBlock_F5996 a.val ⟨1 / 2, t⟩‖ ≤
      13 * ‖(⟨1 / 2, t⟩ : ℂ) * (⟨1 / 2, t⟩ + 1)‖ /
        (12 * ((1300 + a.val : ℕ) : ℝ) * Real.sqrt ((1300 + a.val : ℕ) : ℝ)) := by
  set s : ℂ := ⟨1 / 2, t⟩ with hsdef
  set X : ℝ := ((1300 + a.val : ℕ) : ℝ) with hXdef
  set c : ℝ := (N : ℝ) + α with hcdef
  have hsre : s.re = 1 / 2 := by rw [hsdef]
  have hs1 : s ≠ 1 := by
    intro h
    have h2 := congrArg Complex.re h
    rw [hsre] at h2
    norm_num at h2
  have hs0 : s ≠ 0 := by
    intro h
    rw [h] at hsre
    norm_num at hsre
  have hpos : 0 < s.re := by rw [hsre]; norm_num
  have hXcast : ((((13 : ℝ) * ((N : ℝ) + α) : ℝ)) : ℂ) = ((X : ℂ)) := by
    rw [← hcdef, hbase]
  have hE := hurwitzZeta_EM2_eq_of_F5996 hα0 hα1 hpos hs1 N
  have h2s := scaled_A_gen_F5996 N hα0.le (s := s) hs1
  have h3s := scaled_B_gen_F5996 N hα0.le (s := s)
  have h4s := scaled_C_gen_F5996 N hα0.le (s := s)
  have hζ : (13 : ℂ) ^ (-s) * HurwitzZeta.hurwitzZeta (ZMod.toAddCircle a) s =
      (∑ m ∈ Finset.range 100, (((13 * m + a.val : ℕ) : ℂ)) ^ (-s)) +
        ((X : ℂ)) ^ (1 - s) / (13 * (s - 1)) +
        ((X : ℂ)) ^ (-s) / 2 +
        13 * s * ((X : ℂ)) ^ (-s - 1) / 12 -
        (13 : ℂ) ^ (-s) * (s * (s + 1) / 2 *
          ∫ u in Ioi c,
            (((Int.fract (u - α)) ^ 2 - Int.fract (u - α) + 1 / 6 : ℝ) : ℂ) * (u : ℂ) ^ (-s - 2)) := by
    rw [← hpt, hE, mul_sub, mul_add, mul_add, mul_add, hsum s hs0, h2s, h3s, h4s,
      hXcast, ← hcdef]
  have herr : (13 : ℂ) ^ (-s) * HurwitzZeta.hurwitzZeta (ZMod.toAddCircle a) s -
      thirteenEulerBlock_F5996 a.val s =
      13 * s * ((X : ℂ)) ^ (-s - 1) / 12 -
        (13 : ℂ) ^ (-s) * (s * (s + 1) / 2 *
          ∫ u in Ioi c,
            (((Int.fract (u - α)) ^ 2 - Int.fract (u - α) + 1 / 6 : ℝ) : ℂ) * (u : ℂ) ^ (-s - 2)) := by
    have hb := block_eq_F5996 a.val s
    linear_combination hζ - hb
  have hcpos : 0 < c := by rw [hcdef]; positivity
  have hXpos : 0 < X := by rw [hXdef]; positivity
  have hXge : (1300 : ℝ) ≤ X := by
    rw [hXdef]; push_cast
    have h0 : (0:ℝ) ≤ (a.val : ℝ) := by positivity
    linarith
  have hcX : c = X / 13 := by
    rw [hcdef, hXdef]
    have h := hbase
    rw [hXdef] at h
    field_simp at h ⊢
    linarith
  have hsq1 : ‖s + 1‖ ^ 2 = (3 / 2) ^ 2 + t ^ 2 := by
    have hsp : s + 1 = ⟨3 / 2, t⟩ := by
      apply Complex.ext <;> simp [hsdef] <;> norm_num
    rw [hsp, Complex.sq_norm, Complex.normSq_apply]
    simp
    ring
  have hsq2 : ‖s + 2‖ ^ 2 = (5 / 2) ^ 2 + t ^ 2 := by
    have hsp : s + 2 = ⟨5 / 2, t⟩ := by
      apply Complex.ext <;> simp [hsdef] <;> norm_num
    rw [hsp, Complex.sq_norm, Complex.normSq_apply]
    simp
    ring
  have hsqq : ‖s‖ ^ 2 = (1 / 2) ^ 2 + t ^ 2 := by
    rw [hsdef, Complex.sq_norm, Complex.normSq_apply]
    simp
    norm_num
    ring
  have hA2ge : (3 / 2 : ℝ) ≤ ‖s + 1‖ := by nlinarith [norm_nonneg (s + 1), sq_nonneg t]
  have hA2le : ‖s + 1‖ ≤ 1.81 := by nlinarith [norm_nonneg (s + 1), sq_nonneg t, ht0, ht1]
  have hA3le : ‖s + 2‖ ≤ 2.7 := by nlinarith [norm_nonneg (s + 2), sq_nonneg t, ht0, ht1]
  have hAge : (1 / 2 : ℝ) ≤ ‖s‖ := by nlinarith [norm_nonneg s, sq_nonneg t]
  have hJb := shift_int_le_F5996 (α := α) (c := c) hcpos (s := s) hsre
  have hT1 : ‖13 * s * ((X : ℂ)) ^ (-s - 1) / 12‖ = 13 * ‖s‖ * X ^ (-(3 / 2) : ℝ) / 12 := by
    rw [norm_div, norm_mul, norm_mul]
    have h13 : ‖(13 : ℂ)‖ = 13 := by norm_num
    have hX : ‖((X : ℂ)) ^ (-s - 1)‖ = X ^ (-(3 / 2) : ℝ) := by
      rw [Complex.norm_cpow_eq_rpow_re_of_pos hXpos]
      congr 1
      have e : (-s - 1 : ℂ) = -(s + 1) := by ring
      rw [e, Complex.neg_re, Complex.add_re, hsre]
      norm_num
    have h12 : ‖(12 : ℂ)‖ = 12 := by norm_num
    rw [h13, hX, h12]
  have hT2 : ‖(13 : ℂ) ^ (-s) * (s * (s + 1) / 2 *
        ∫ u in Ioi c,
          (((Int.fract (u - α)) ^ 2 - Int.fract (u - α) + 1 / 6 : ℝ) : ℂ) * (u : ℂ) ^ (-s - 2))‖ ≤
      169 * (‖s‖ * ‖s + 1‖ / 2) * ((1 / 6) * (1 + (2 / 5) * ‖s + 2‖)) *
        (X ^ (-(3 / 2) : ℝ) * (1 / 1300)) := by
    have h13n : ‖(13 : ℂ) ^ (-s)‖ = 13 ^ (-(1 / 2) : ℝ) := by
      have hc : ((13 : ℝ) : ℂ) = (13 : ℂ) := by norm_num
      rw [← hc, Complex.norm_cpow_eq_rpow_re_of_pos (by norm_num : (0:ℝ) < 13),
        show ((-s : ℂ)).re = -(1 / 2) from by rw [Complex.neg_re, hsre]]
    have hss : ‖s * (s + 1) / 2‖ = ‖s‖ * ‖s + 1‖ / 2 := by
      rw [norm_div, norm_mul]; norm_num
    have hJ2 : ‖∫ u in Ioi c, (((Int.fract (u - α)) ^ 2 -
        Int.fract (u - α) + 1 / 6 : ℝ) : ℂ) * (u : ℂ) ^ (-s - 2)‖ ≤
        (1 / 6) * (1 + (2 / 5) * ‖s + 2‖) * c ^ (-(5 / 2) : ℝ) := by
      refine hJb.trans ?_
      have hn : (0:ℝ) ≤ ‖s + 2‖ := norm_nonneg _
      have hcp : (0:ℝ) ≤ c ^ (-(5 / 2) : ℝ) := Real.rpow_nonneg hcpos.le _
      have hp : (0:ℝ) ≤ ‖s + 2‖ * c ^ (-(5 / 2) : ℝ) := mul_nonneg hn hcp
      nlinarith [hp]
    rw [norm_mul, norm_mul, h13n, hss, ← mul_assoc]
    have hcoef : (0:ℝ) ≤ 13 ^ (-(1 / 2) : ℝ) * (‖s‖ * ‖s + 1‖ / 2) := by positivity
    refine (mul_le_mul_of_nonneg_left hJ2 hcoef).trans ?_
    have hcarrier := Jcarrier_F5996 hcX hXpos hXge
    calc 13 ^ (-(1 / 2) : ℝ) * (‖s‖ * ‖s + 1‖ / 2) *
          ((1 / 6) * (1 + (2 / 5) * ‖s + 2‖) * c ^ (-(5 / 2) : ℝ))
        = ((‖s‖ * ‖s + 1‖ / 2) * ((1 / 6) * (1 + (2 / 5) * ‖s + 2‖))) *
            ((13 : ℝ) ^ (-(1 / 2) : ℝ) * c ^ (-(5 / 2) : ℝ)) := by ring
      _ ≤ ((‖s‖ * ‖s + 1‖ / 2) * ((1 / 6) * (1 + (2 / 5) * ‖s + 2‖))) *
            (169 * (X ^ (-(3 / 2) : ℝ) * (1 / 1300))) := by
          refine mul_le_mul_of_nonneg_left hcarrier ?_
          have h3 : (0:ℝ) ≤ ‖s + 2‖ := norm_nonneg _
          have hA : (0:ℝ) ≤ ‖s‖ * ‖s + 1‖ / 2 := by
            have h1 : (0:ℝ) ≤ ‖s‖ := norm_nonneg s
            have h2 : (0:ℝ) ≤ ‖s + 1‖ := norm_nonneg (s + 1)
            positivity
          have hB : (0:ℝ) ≤ (1 / 6) * (1 + (2 / 5) * ‖s + 2‖) := by positivity
          exact mul_nonneg hA hB
      _ = 169 * (‖s‖ * ‖s + 1‖ / 2) * ((1 / 6) * (1 + (2 / 5) * ‖s + 2‖)) *
            (X ^ (-(3 / 2) : ℝ) * (1 / 1300)) := by ring
  have hmain : ‖13 * s * ((X : ℂ)) ^ (-s - 1) / 12 -
      (13 : ℂ) ^ (-s) * (s * (s + 1) / 2 *
        ∫ u in Ioi c,
          (((Int.fract (u - α)) ^ 2 - Int.fract (u - α) + 1 / 6 : ℝ) : ℂ) * (u : ℂ) ^ (-s - 2))‖ ≤
      13 * (‖s‖ * ‖s + 1‖) / ((12 * X) * Real.sqrt X) := by
    refine (norm_sub_le _ _).trans ?_
    have hsum' : 13 * ‖s‖ * X ^ (-(3 / 2) : ℝ) / 12 +
        169 * (‖s‖ * ‖s + 1‖ / 2) * ((1 / 6) * (1 + (2 / 5) * ‖s + 2‖)) *
          (X ^ (-(3 / 2) : ℝ) * (1 / 1300)) ≤
        13 * (‖s‖ * ‖s + 1‖) / ((12 * X) * Real.sqrt X) := by
      have hsT : X ^ (-(3 / 2) : ℝ) = 1 / (X * Real.sqrt X) := by
        have h1 : X ^ (3 / 2 : ℝ) = X * Real.sqrt X := by
          rw [show (3/2 : ℝ) = 1 + 1/2 by norm_num, Real.rpow_add hXpos, Real.rpow_one,
            ← Real.sqrt_eq_rpow]
        rw [Real.rpow_neg (le_of_lt hXpos) (3 / 2), h1, inv_eq_one_div]
      rw [hsT]
      have hXp : (0:ℝ) < X * Real.sqrt X := by
        have := Real.sqrt_pos.mpr hXpos
        positivity
      have hXne : X * Real.sqrt X ≠ 0 := ne_of_gt hXp
      field_simp
      nlinarith [hAge, hA2ge, hA2le, hA3le, hXge, norm_nonneg s, norm_nonneg (s + 1),
        norm_nonneg (s + 2), Real.sqrt_nonneg X, Real.sq_sqrt hXpos.le]
    rw [hT1]
    exact (add_le_add le_rfl hT2).trans hsum'
  rw [herr]
  exact hmain.trans (le_of_eq (by rw [norm_mul]))

/-- LEAF Trapezoidal remainder step. For one residue class, compare the Hurwitz
continuation with the first one hundred terms and the integral and endpoint tail.
The kernel on an interval of length thirteen is bounded by thirteen squared
divided by eight. Integrating the norm of the second derivative gives this bound.
No character enumeration or finite lower-bound computation is involved. -/
theorem thirteen_progression_trapezoid_F5996 (a : ZMod 13) (t : ℝ)
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    ‖(13 : ℂ) ^ (-(⟨1 / 2, t⟩ : ℂ)) *
        HurwitzZeta.hurwitzZeta (ZMod.toAddCircle a) ⟨1 / 2, t⟩ -
      thirteenEulerBlock_F5996 a.val ⟨1 / 2, t⟩‖ ≤
      13 * ‖(⟨1 / 2, t⟩ : ℂ) * (⟨1 / 2, t⟩ + 1)‖ /
        (12 * ((1300 + a.val : ℕ) : ℝ) * Real.sqrt ((1300 + a.val : ℕ) : ℝ)) := by
  by_cases h0 : a.val = 0
  · refine core_F5996 a t ht0 ht1 1 99 (by norm_num) (by norm_num) ?_ ?_ ?_
    · rw [ZMod.toAddCircle_apply, h0]
      simp [AddCircle.coe_period]
    · push_cast
      rw [h0]
      norm_num
    · intro s hs
      rw [scaled_sum_gen_F5996 99 (α := 1) (by norm_num)]
      conv_rhs => rw [Finset.sum_range_succ']
      have hf0 : (((13 * 0 + a.val : ℕ) : ℂ)) ^ (-s) = 0 := by
        rw [h0]
        simp only [Nat.mul_zero, Nat.zero_add]
        simpa using Complex.zero_cpow (neg_ne_zero.mpr hs)
      simp only [hf0, add_zero, zero_add]
      refine Finset.sum_congr rfl fun n _ => ?_
      congr 1
      rw [h0]
      push_cast
      ring
  · have hpos : 0 < a.val := Nat.pos_of_ne_zero h0
    have hα0 : (0:ℝ) < (a.val : ℝ) / 13 := by positivity
    refine core_F5996 a t ht0 ht1 ((a.val : ℝ) / 13) 100 hα0 ?_ ?_ ?_ ?_
    · have hlt : (a.val : ℝ) < 13 := by exact_mod_cast ZMod.val_lt a
      linarith
    · simpa [div_eq_mul_inv] using (ZMod.toAddCircle_apply a).symm
    · push_cast
      field_simp
      norm_num
    · intro s hs
      rw [scaled_sum_gen_F5996 100 (α := (a.val : ℝ) / 13) (by positivity)]
      refine Finset.sum_congr rfl fun n _ => ?_
      congr 1
      push_cast
      have h13 : (13:ℝ) ≠ 0 := by norm_num
      field_simp

/-- LEAF Scalar tail step. The integral and endpoint correction to one residue
class has error at most one twenty-thousandth on the critical segment.
The trapezoidal kernel gives the sharper majorant
`13 * ‖s * (s + 1)‖ / (12 * (1300 + a.val) ^ (3 / 2 : ℝ))`.
The zero residue uses the zeta convention that omits its zero term. -/
theorem thirteen_progression_error_F5996 (a : ZMod 13) (t : ℝ)
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    ‖(13 : ℂ) ^ (-(⟨1 / 2, t⟩ : ℂ)) *
        HurwitzZeta.hurwitzZeta (ZMod.toAddCircle a) ⟨1 / 2, t⟩ -
      thirteenEulerBlock_F5996 a.val ⟨1 / 2, t⟩‖ ≤ 1 / 20000 := by
  have hnorm : ‖(⟨1 / 2, t⟩ : ℂ) * (⟨1 / 2, t⟩ + 1)‖ ≤ 17 / 8 := by
    have ht2 : t ^ 2 ≤ 1 := by nlinarith
    have ht4 : (t ^ 2) ^ 2 ≤ 1 := by nlinarith [sq_nonneg t]
    have hsq : ‖(⟨1 / 2, t⟩ : ℂ) * (⟨1 / 2, t⟩ + 1)‖ ^ 2 =
        (1 / 4 + t ^ 2) * (9 / 4 + t ^ 2) := by
      rw [Complex.sq_norm, Complex.normSq_mul]
      simp [Complex.normSq_apply]
      ring
    nlinarith [norm_nonneg ((⟨1 / 2, t⟩ : ℂ) * (⟨1 / 2, t⟩ + 1))]
  refine (thirteen_progression_trapezoid_F5996 a t ht0 ht1).trans ?_
  have hx : (1300 : ℝ) ≤ ((1300 + a.val : ℕ) : ℝ) := by
    push_cast
    linarith [Nat.cast_nonneg (α := ℝ) a.val]
  have hsqrt : (36 : ℝ) ≤ Real.sqrt ((1300 + a.val : ℕ) : ℝ) :=
    Real.le_sqrt_of_sq_le (by linarith)
  have hden : 0 < 12 * ((1300 + a.val : ℕ) : ℝ) *
      Real.sqrt ((1300 + a.val : ℕ) : ℝ) := by positivity
  apply (div_le_iff₀ hden).mpr
  nlinarith

/-! The character reduction uses only multiplication modulo thirteen and roots of unity.
It does not use the imported lower grid theorem. -/

lemma thirteen_units_powers_t12181 (a : ZMod 13) (ha : a ≠ 0) :
    ∃ j : Fin 12, a = (2 : ZMod 13) ^ (j : ℕ) := by
  have h : ∀ a : ZMod 13, a ≠ 0 →
      ∃ j : Fin 12, a = (2 : ZMod 13) ^ (j : ℕ) := by decide
  exact h a ha

lemma thirteen_character_root_t12181 (χ : DirichletCharacter ℂ 13) :
    χ 2 ^ 12 = 1 := by
  have h := map_pow χ (2 : ZMod 13) 12
  rw [show (2 : ZMod 13) ^ 12 = 1 by decide, map_one] at h
  exact h.symm

lemma thirteen_primitive_ne_one_t12181 (χ : DirichletCharacter ℂ 13)
    (hχ : χ.IsPrimitive) : χ ≠ 1 := by
  intro h
  have hc : χ.conductor = 1 := by rw [h, DirichletCharacter.conductor_one]
  have hp : χ.conductor = 13 := hχ
  omega

lemma thirteen_primitive_generator_ne_one_t12181 (χ : DirichletCharacter ℂ 13)
    (hχ : χ.IsPrimitive) : χ 2 ≠ 1 := by
  have : Nontrivial (ZMod 13) := ⟨⟨0, 1, by decide⟩⟩
  intro h
  apply thirteen_primitive_ne_one_t12181 χ hχ
  ext a
  obtain ⟨j, hj⟩ := thirteen_units_powers_t12181 (a : ZMod 13) (Units.ne_zero a)
  rw [hj, map_pow, map_pow, h,
    MulChar.one_apply (show IsUnit (2 : ZMod 13) from
      ⟨⟨2, 7, by decide, by decide⟩, rfl⟩)]

lemma thirteen_primitive_generator_exp_t12181 (χ : DirichletCharacter ℂ 13)
    (hχ : χ.IsPrimitive) :
    ∃ j : Fin 12, 0 < (j : ℕ) ∧
      χ 2 = Complex.exp (2 * Real.pi * Complex.I / 12) ^ (j : ℕ) := by
  obtain ⟨j, hj, he⟩ := (Complex.isPrimitiveRoot_exp 12 (by decide)).eq_pow_of_pow_eq_one
    (thirteen_character_root_t12181 χ)
  have hj0 : j ≠ 0 := by
    intro hz
    rw [hz, pow_zero] at he
    exact thirteen_primitive_generator_ne_one_t12181 χ hχ he.symm
  exact ⟨⟨j, hj⟩, Nat.pos_of_ne_zero hj0, he.symm⟩

lemma thirteen_generator_radical_t12181 :
    Complex.exp (2 * Real.pi * Complex.I / 12) =
      (Real.sqrt 3 : ℂ) / 2 + Complex.I / 2 := by
  have he : (2 * Real.pi * Complex.I / 12 : ℂ) =
      ((Real.pi / 6 : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  rw [he, Complex.exp_ofReal_mul_I, Real.cos_pi_div_six, Real.sin_pi_div_six]
  push_cast
  ring

lemma thirteenApprox_reindex_t12181 (χ : DirichletCharacter ℂ 13) (s : ℂ) :
    thirteenApprox_F5996 χ s =
      ∑ j : Fin 12, χ 2 ^ (j : ℕ) *
        thirteenEulerBlock_F5996 ((2 : ZMod 13) ^ (j : ℕ)).val s := by
  classical
  unfold thirteenApprox_F5996
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ (0 : ZMod 13))]
  rw [χ.map_zero' (by decide), zero_mul, add_zero]
  symm
  refine Finset.sum_bij (fun j _ => (2 : ZMod 13) ^ (j : ℕ)) ?_ ?_ ?_ ?_
  · intro j _
    have hn : ∀ j : Fin 12, (2 : ZMod 13) ^ (j : ℕ) ≠ 0 := by decide
    exact Finset.mem_erase.mpr ⟨hn j, Finset.mem_univ _⟩
  · intro i _ j _ hij
    have hinj : ∀ i j : Fin 12,
        (2 : ZMod 13) ^ (i : ℕ) = (2 : ZMod 13) ^ (j : ℕ) → i = j := by decide
    exact hinj i j hij
  · intro a ha
    obtain ⟨j, hj⟩ := thirteen_units_powers_t12181 a (Finset.mem_erase.mp ha).1
    exact ⟨j, Finset.mem_univ _, hj.symm⟩
  · intro j _
    rw [map_pow]

/-- LEAF Finite evaluation step. The explicitly corrected finite sum has norm
at least three two-hundred-fiftieths at all ninety-two grid points for every
primitive character modulo thirteen. This involves only finite sums,
character values, and complex powers with positive bases after discarding
the zero residue. -/
theorem thirteen_finite_lower_F5996 (χ : DirichletCharacter ℂ 13) (hχ : χ.IsPrimitive)
    (k : ℕ) (hk : k < 92) :
    3 / 250 ≤ ‖thirteenApprox_F5996 χ ⟨1 / 2, (2 * k + 1) * (19 / 4000)⟩‖ := by
  classical
  obtain ⟨j, hj, hgen⟩ := thirteen_primitive_generator_exp_t12181 χ hχ
  rw [thirteenApprox_reindex_t12181, hgen, thirteen_generator_radical_t12181]
  simp_rw [← pow_mul]
  sorry

/-- LEAF Grid location step. Every lower grid point lies on the unit height segment. -/
theorem thirteen_grid_range_F5996 (k : ℕ) (hk : k < 92) :
    0 ≤ (2 * (k : ℝ) + 1) * (19 / 4000) ∧
      (2 * (k : ℝ) + 1) * (19 / 4000) ≤ 1 := by
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hk91 : (k : ℝ) ≤ 91 := by exact_mod_cast (show k ≤ 91 by omega)
  constructor <;> linarith

/-- Summing the scalar errors against character values of norm at most one. -/
theorem thirteen_truncation_error_F5996 (χ : DirichletCharacter ℂ 13) (t : ℝ)
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    ‖DirichletCharacter.LFunction χ ⟨1 / 2, t⟩ -
      thirteenApprox_F5996 χ ⟨1 / 2, t⟩‖ ≤ 13 / 20000 := by
  unfold DirichletCharacter.LFunction ZMod.LFunction thirteenApprox_F5996
  norm_num only [Nat.cast_ofNat]
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
  have hfactor :
      (∑ a : ZMod 13, ((13 : ℂ) ^ (-(⟨1 / 2, t⟩ : ℂ)) *
          (χ a * HurwitzZeta.hurwitzZeta (ZMod.toAddCircle a) ⟨1 / 2, t⟩) -
        χ a * thirteenEulerBlock_F5996 a.val ⟨1 / 2, t⟩)) =
      ∑ a : ZMod 13, χ a *
        ((13 : ℂ) ^ (-(⟨1 / 2, t⟩ : ℂ)) *
            HurwitzZeta.hurwitzZeta (ZMod.toAddCircle a) ⟨1 / 2, t⟩ -
          thirteenEulerBlock_F5996 a.val ⟨1 / 2, t⟩) := by
    apply Finset.sum_congr rfl
    intro a _
    ring
  rw [hfactor]
  calc
    _ ≤ ∑ a : ZMod 13, ‖χ a *
        ((13 : ℂ) ^ (-(⟨1 / 2, t⟩ : ℂ)) *
            HurwitzZeta.hurwitzZeta (ZMod.toAddCircle a) ⟨1 / 2, t⟩ -
          thirteenEulerBlock_F5996 a.val ⟨1 / 2, t⟩)‖ := norm_sum_le _ _
    _ ≤ ∑ _a : ZMod 13, (1 / 20000 : ℝ) := by
      apply Finset.sum_le_sum
      intro a _
      rw [norm_mul]
      calc
        _ ≤ 1 * ‖(13 : ℂ) ^ (-(⟨1 / 2, t⟩ : ℂ)) *
              HurwitzZeta.hurwitzZeta (ZMod.toAddCircle a) ⟨1 / 2, t⟩ -
            thirteenEulerBlock_F5996 a.val ⟨1 / 2, t⟩‖ :=
          mul_le_mul_of_nonneg_right (χ.norm_le_one a) (norm_nonneg _)
        _ ≤ 1 / 20000 := by simpa using thirteen_progression_error_F5996 a t ht0 ht1
    _ = 13 / 20000 := by norm_num

/-- Assembly of the scalar tail estimate and the finite numerical lower bound. -/
theorem thirteen_grid_lower_F5996 (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive) (hq : q = 13) (k : ℕ) (hk : k < 92) : 1 / 100 ≤ ‖DirichletCharacter.LFunction χ ⟨1 / 2, (2 * k + 1) * (19 / 4000)⟩‖ := by
  subst q
  obtain ⟨ht0, ht1⟩ := thirteen_grid_range_F5996 k hk
  have herr := thirteen_truncation_error_F5996 χ _ ht0 ht1
  have hfinite := thirteen_finite_lower_F5996 χ hχ k hk
  have htriangle := norm_sub_norm_le
    (thirteenApprox_F5996 χ ⟨1 / 2, (2 * k + 1) * (19 / 4000)⟩)
    (DirichletCharacter.LFunction χ ⟨1 / 2, (2 * k + 1) * (19 / 4000)⟩)
  rw [norm_sub_rev] at htriangle
  linarith

example : type_of% @thirteen_grid_lower_F5996 = type_of% @thirteen_grid_lower := rfl

end LeanLab.HelfgottMajor.B1129S3_czh

#print axioms LeanLab.HelfgottMajor.B1129S3_czh.thirteen_units_powers_t12181
#print axioms LeanLab.HelfgottMajor.B1129S3_czh.thirteen_character_root_t12181
#print axioms LeanLab.HelfgottMajor.B1129S3_czh.thirteen_primitive_ne_one_t12181
#print axioms LeanLab.HelfgottMajor.B1129S3_czh.thirteen_primitive_generator_ne_one_t12181
#print axioms LeanLab.HelfgottMajor.B1129S3_czh.thirteen_primitive_generator_exp_t12181
#print axioms LeanLab.HelfgottMajor.B1129S3_czh.thirteen_generator_radical_t12181
#print axioms LeanLab.HelfgottMajor.B1129S3_czh.thirteenApprox_reindex_t12181
#print axioms LeanLab.HelfgottMajor.B1129S3_czh.thirteen_grid_range_F5996
#print axioms LeanLab.HelfgottMajor.B1129S3_czh.thirteen_progression_error_F5996
#print axioms LeanLab.HelfgottMajor.B1129S3_czh.thirteen_truncation_error_F5996
#print axioms LeanLab.HelfgottMajor.B1129S3_czh.thirteen_grid_lower_F5996
