import Mathlib.NumberTheory.LSeries.DirichletContinuation
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.MellinTransform
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Certified disk bound for conductor 13 (`thirteen_L_norm_disk_le`), AGY task334

Proves `thirteen_L_norm_disk_le_t334`: for `χ` primitive modulo `13` with a zero `ρ₀` of
`L(s, χ)` within `1/100` of `c = 1/2 + 0.88396 i`, `‖L(w, χ)‖ ≤ 5` on `‖w - c‖ ≤ 101/100 + 1/2`.

AI wrote this Lean code. Binary Goldbach is open.
-/

namespace LeanLab.HelfgottMajor.ThirteenLDisk_t334

open Complex Metric Real Set MeasureTheory Filter Topology HurwitzZeta

/-! ## Part 1: Hurwitz decomposition and Euler-Maclaurin order 4 (`Re s > -3`) -/

lemma LFunction_eq_sum_Icc_hurwitzZeta_t334 {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (s : ℂ) :
    DirichletCharacter.LFunction χ s = (q : ℂ) ^ (-s) * ∑ a ∈ Finset.Icc 1 q,
      χ a * hurwitzZeta (((a : ℝ) / q : ℝ) : UnitAddCircle) s := by
  have hq : 0 < q := Nat.pos_of_ne_zero (NeZero.ne q)
  rw [DirichletCharacter.LFunction, ZMod.LFunction]
  congr 1
  symm
  refine Finset.sum_bij' (fun a _ => (a : ZMod q))
    (fun j _ => if j.val = 0 then q else j.val) (fun _ _ => Finset.mem_univ _) ?_ ?_ ?_ ?_
  · intro j _
    have hlt := ZMod.val_lt j
    split_ifs with h <;> simp [Finset.mem_Icc] <;> omega
  · intro a ha
    rw [Finset.mem_Icc] at ha
    by_cases haq : a = q
    · subst haq; simp
    · have hlt : a < q := lt_of_le_of_ne ha.2 haq
      have hv : (a : ZMod q).val = a := ZMod.val_cast_of_lt hlt
      rw [hv]
      split_ifs with h0 <;> omega
  · intro j _
    split_ifs with h
    · rw [ZMod.natCast_self]
      exact ((ZMod.val_eq_zero j).mp h).symm
    · exact ZMod.natCast_zmod_val j
  · intro a _
    rw [ZMod.toAddCircle_natCast]

lemma LFunction_mod13_eq_sum_Icc12_t334 (χ : DirichletCharacter ℂ 13) (s : ℂ) :
    DirichletCharacter.LFunction χ s = (13 : ℂ) ^ (-s) * ∑ a ∈ Finset.Icc 1 12,
      χ a * hurwitzZeta (((a : ℝ) / 13 : ℝ) : UnitAddCircle) s := by
  rw [LFunction_eq_sum_Icc_hurwitzZeta_t334]
  congr 1
  rw [show (Finset.Icc 1 13 : Finset ℕ) = insert 13 (Finset.Icc 1 12) by decide,
    Finset.sum_insert (by decide)]
  have h0 : χ (13 : ℕ) = 0 := by
    rw [show ((13 : ℕ) : ZMod 13) = 0 by decide]
    exact χ.map_zero' (by decide)
  simp [h0]

lemma abs_B4_le_t334 {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    |t ^ 4 - 2 * t ^ 3 + t ^ 2 - 1 / 30| ≤ 1 / 30 := by
  have h1 : t ^ 4 - 2 * t ^ 3 + t ^ 2 = (t * (1 - t)) ^ 2 := by ring
  have h2 : 0 ≤ t * (1 - t) := mul_nonneg ht0 (by linarith)
  have h3 : t * (1 - t) ≤ 1 / 4 := by nlinarith
  rw [abs_le]
  constructor <;> nlinarith

lemma em4_unit_t334 {x : ℝ} (hx : 0 < x) {s : ℂ} (hs0 : s ≠ 0) (hs1 : s ≠ 1)
    (hsm1 : -s - 1 ≠ 0) (hsm2 : -s - 2 ≠ 0) (hsm3 : -s - 3 ≠ 0) (hsm4 : -s - 4 ≠ 0) :
    (x : ℂ) ^ (-s) =
      ((x : ℂ) ^ (1 - s) / (s - 1) + (x : ℂ) ^ (-s) / 2 + s * (x : ℂ) ^ (-s - 1) / 12 -
        s * (s + 1) * (s + 2) * (x : ℂ) ^ (-s - 3) / 720) -
      (((x + 1 : ℝ) : ℂ) ^ (1 - s) / (s - 1) + ((x + 1 : ℝ) : ℂ) ^ (-s) / 2 +
        s * ((x + 1 : ℝ) : ℂ) ^ (-s - 1) / 12 -
        s * (s + 1) * (s + 2) * ((x + 1 : ℝ) : ℂ) ^ (-s - 3) / 720) -
      s * (s + 1) * (s + 2) * (s + 3) / 24 * ∫ u in x..x + 1,
        ((((u : ℂ) - x) ^ 4 - 2 * ((u : ℂ) - x) ^ 3 + ((u : ℂ) - x) ^ 2 - 1 / 30) *
          (u : ℂ) ^ (-s - 4)) := by
  have hs1' : s - 1 ≠ 0 := sub_ne_zero.mpr hs1
  have h1s : (1 - s) ≠ 0 := by intro h; apply hs1'; linear_combination -h
  have hns : -s ≠ 0 := neg_ne_zero.mpr hs0
  set H : ℝ → ℂ := fun y =>
    ((y : ℂ) ^ (1 - s) / (s - 1) + (y : ℂ) ^ (-s) / 2 + s * (y : ℂ) ^ (-s - 1) / 12 -
      s * (s + 1) * (s + 2) * (y : ℂ) ^ (-s - 3) / 720) +
    ((y : ℂ) - ((x : ℂ) + 1)) * (y : ℂ) ^ (-s) +
    s * (((y : ℂ) - x) ^ 2 - ((y : ℂ) - x)) / 2 * (y : ℂ) ^ (-s - 1) +
    s * (s + 1) * (2 * ((y : ℂ) - x) ^ 3 - 3 * ((y : ℂ) - x) ^ 2 + ((y : ℂ) - x)) / 12 *
      (y : ℂ) ^ (-s - 2) +
    s * (s + 1) * (s + 2) *
      (((y : ℂ) - x) ^ 4 - 2 * ((y : ℂ) - x) ^ 3 + ((y : ℂ) - x) ^ 2) / 24 *
      (y : ℂ) ^ (-s - 3) with hH
  have hle : x ≤ x + 1 := by linarith
  have hderiv : ∀ u ∈ uIcc x (x + 1), HasDerivAt H
      (-s * (s + 1) * (s + 2) * (s + 3) / 24 *
        ((((u : ℂ) - x) ^ 4 - 2 * ((u : ℂ) - x) ^ 3 + ((u : ℂ) - x) ^ 2 - 1 / 30) *
          (u : ℂ) ^ (-s - 4))) u := by
    intro u hu
    rw [uIcc_of_le hle] at hu
    have hu0 : (u : ℝ) ≠ 0 := by have := hu.1; intro h; linarith
    have hu0' : (u : ℂ) ≠ 0 := by exact_mod_cast hu0
    have p1 := hasDerivAt_ofReal_cpow_const hu0 h1s
    have p2 := hasDerivAt_ofReal_cpow_const hu0 hns
    have p3 := hasDerivAt_ofReal_cpow_const hu0 hsm1
    have p4 := hasDerivAt_ofReal_cpow_const hu0 hsm2
    have p5 := hasDerivAt_ofReal_cpow_const hu0 hsm3
    have lin : HasDerivAt (fun y : ℝ => (y : ℂ)) 1 u := by
      simpa using (hasDerivAt_id u).ofReal_comp
    have lt1 := lin.sub_const (x : ℂ)
    have hpoly3 : HasDerivAt (fun y : ℝ =>
        2 * ((y : ℂ) - x) ^ 3 - 3 * ((y : ℂ) - x) ^ 2 + ((y : ℂ) - x))
        (2 * (3 * ((u : ℂ) - x) ^ 2 * 1) - 3 * (2 * ((u : ℂ) - x) ^ 1 * 1) + 1) u :=
      (((lt1.pow 3).const_mul 2).sub ((lt1.pow 2).const_mul 3)).add lt1
    have hpoly4 : HasDerivAt (fun y : ℝ =>
        ((y : ℂ) - x) ^ 4 - 2 * ((y : ℂ) - x) ^ 3 + ((y : ℂ) - x) ^ 2)
        (4 * ((u : ℂ) - x) ^ 3 * 1 - 2 * (3 * ((u : ℂ) - x) ^ 2 * 1) +
          2 * ((u : ℂ) - x) ^ 1 * 1) u :=
      ((lt1.pow 4).sub ((lt1.pow 3).const_mul 2)).add (lt1.pow 2)
    have hterm5 := ((hpoly4.const_mul (s * (s + 1) * (s + 2))).div_const 24).mul p5
    have hterm4 := ((hpoly3.const_mul (s * (s + 1))).div_const 12).mul p4
    have hterm3 := (((((lt1.pow 2).sub lt1).const_mul s).div_const 2)).mul p3
    have hterm2 := (lin.sub_const ((x : ℂ) + 1)).mul p2
    have hterm1 := (((p1.div_const (s - 1)).add (p2.div_const 2)).add
      ((p3.const_mul s).div_const 12)).sub
      ((p5.const_mul (s * (s + 1) * (s + 2))).div_const 720)
    have htot := (((hterm1.add hterm2).add hterm3).add hterm4).add hterm5
    convert htot using 1
    have e1 : (u : ℂ) ^ (1 - s - 1) = (u : ℂ) ^ (-s - 4) * (u : ℂ) ^ 4 := by
      rw [show (1 - s - 1) = -s - 4 + (4 : ℕ) by push_cast; ring, cpow_add _ _ hu0', cpow_natCast]
    have e2 : (u : ℂ) ^ (-s) = (u : ℂ) ^ (-s - 4) * (u : ℂ) ^ 4 := by
      rw [show (-s) = -s - 4 + (4 : ℕ) by push_cast; ring, cpow_add _ _ hu0', cpow_natCast]
    have e3 : (u : ℂ) ^ (-s - 1) = (u : ℂ) ^ (-s - 4) * (u : ℂ) ^ 3 := by
      rw [show (-s - 1) = -s - 4 + 3 by ring, cpow_add _ _ hu0', cpow_three]
    have e4 : (u : ℂ) ^ (-s - 2) = (u : ℂ) ^ (-s - 4) * (u : ℂ) ^ 2 := by
      rw [show (-s - 2) = -s - 4 + 2 by ring, cpow_add _ _ hu0', cpow_two]
    have e5 : (u : ℂ) ^ (-s - 3) = (u : ℂ) ^ (-s - 4) * (u : ℂ) := by
      rw [show (-s - 3) = -s - 4 + 1 by ring, cpow_add _ _ hu0', cpow_one]
    have e6 : (u : ℂ) ^ (-s - 1 - 1) = (u : ℂ) ^ (-s - 4) * (u : ℂ) ^ 2 := by
      rw [show (-s - 1 - 1) = -s - 2 by ring]; exact e4
    have e7 : (u : ℂ) ^ (-s - 2 - 1) = (u : ℂ) ^ (-s - 4) * (u : ℂ) := by
      rw [show (-s - 2 - 1) = -s - 3 by ring]; exact e5
    have e8 : (u : ℂ) ^ (-s - 3 - 1) = (u : ℂ) ^ (-s - 4) := by
      rw [show (-s - 3 - 1) = -s - 4 by ring]
    simp only [Pi.sub_apply, Pi.pow_apply, show (2 : ℕ) - 1 = 1 from rfl, pow_one,
      Nat.cast_ofNat, mul_one]
    rw [e1, e8, e7, e6, e5, e4, e3, e2]
    set w : ℂ := (u : ℂ) ^ (-s - 4)
    have e0 : (1 - s) * (w * (u : ℂ) ^ 4) / (s - 1) = -(w * (u : ℂ) ^ 4) := by
      rw [show (1 - s) = -(s - 1) by ring, neg_mul, mul_div_cancel_left₀ _ hs1']
    rw [show (u : ℂ) ^ 4 * (1 - s) * w / (s - 1) = (1 - s) * (w * (u : ℂ) ^ 4) / (s - 1) by ring,
      e0]
    ring
  have hint : IntervalIntegrable (fun u : ℝ =>
      -s * (s + 1) * (s + 2) * (s + 3) / 24 *
        ((((u : ℂ) - x) ^ 4 - 2 * ((u : ℂ) - x) ^ 3 + ((u : ℂ) - x) ^ 2 - 1 / 30) *
          (u : ℂ) ^ (-s - 4))) volume x (x + 1) := by
    apply ContinuousOn.intervalIntegrable
    intro u hu
    rw [uIcc_of_le hle] at hu
    have hu0 : (u : ℝ) ≠ 0 := by have := hu.1; intro h; linarith
    apply ContinuousAt.continuousWithinAt
    apply ContinuousAt.mul continuousAt_const
    apply ContinuousAt.mul (by fun_prop)
    exact (hasDerivAt_ofReal_cpow_const hu0 hsm4).continuousAt
  have hF := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
  rw [intervalIntegral.integral_const_mul] at hF
  simp only [hH] at hF
  push_cast at hF ⊢
  linear_combination -hF

lemma hurwitzZeta_EM4_eq_of_one_lt_re_t334 {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) {s : ℂ}
    (hs : 1 < s.re) (N : ℕ) :
    hurwitzZeta (α : UnitAddCircle) s =
      ((∑ n ∈ Finset.range N, ((n : ℂ) + (α : ℂ)) ^ (-s)) +
        ((N : ℂ) + (α : ℂ)) ^ (1 - s) / (s - 1) + ((N : ℂ) + (α : ℂ)) ^ (-s) / 2 +
        s * ((N : ℂ) + (α : ℂ)) ^ (-s - 1) / 12 -
        s * (s + 1) * (s + 2) * ((N : ℂ) + (α : ℂ)) ^ (-s - 3) / 720) -
      s * (s + 1) * (s + 2) * (s + 3) / 24 * ∫ u in Ioi ((N : ℝ) + α),
        (((Int.fract (u - α)) ^ 4 - 2 * (Int.fract (u - α)) ^ 3 +
          (Int.fract (u - α)) ^ 2 - 1 / 30 : ℝ) : ℂ) * (u : ℂ) ^ (-s - 4) := by
  have hs0 : s ≠ 0 := by intro h; rw [h] at hs; simp at hs; linarith
  have hs1 : s ≠ 1 := by intro h; rw [h] at hs; simp at hs
  have hsm1 : -s - 1 ≠ 0 := by intro h; have := congrArg Complex.re h; simp at this; linarith
  have hsm2 : -s - 2 ≠ 0 := by intro h; have := congrArg Complex.re h; simp at this; linarith
  have hsm3 : -s - 3 ≠ 0 := by intro h; have := congrArg Complex.re h; simp at this; linarith
  have hsm4 : -s - 4 ≠ 0 := by intro h; have := congrArg Complex.re h; simp at this; linarith
  set c : ℝ := (N : ℝ) + α with hcdef
  have hc : 0 < c := by rw [hcdef]; positivity
  set y : ℕ → ℝ := fun k => ((k + N : ℕ) : ℝ) + α with hydef
  have hypos : ∀ k, 0 < y k := fun k => by simp only [hydef]; positivity
  have hy0 : y 0 = c := by simp [hydef, hcdef]
  have hysucc : ∀ k, y (k + 1) = y k + 1 := fun k => by simp only [hydef]; push_cast; ring
  set Qf : ℝ → ℂ := fun x => (x : ℂ) ^ (1 - s) / (s - 1) + (x : ℂ) ^ (-s) / 2 +
    s * (x : ℂ) ^ (-s - 1) / 12 - s * (s + 1) * (s + 2) * (x : ℂ) ^ (-s - 3) / 720 with hQdef
  set Bf : ℝ → ℂ := fun u =>
    (((Int.fract (u - α)) ^ 4 - 2 * (Int.fract (u - α)) ^ 3 +
      (Int.fract (u - α)) ^ 2 - 1 / 30 : ℝ) : ℂ) * (u : ℂ) ^ (-s - 4) with hBfdef
  have hBr : Continuous fun x : ℝ =>
      (Int.fract x) ^ 4 - 2 * (Int.fract x) ^ 3 + (Int.fract x) ^ 2 - 1 / 30 :=
    ContinuousOn.comp_fract'' (f := fun y : ℝ => y ^ 4 - 2 * y ^ 3 + y ^ 2 - 1 / 30)
      (by fun_prop) (by norm_num)
  have hBc : Continuous fun u : ℝ =>
      (((Int.fract (u - α)) ^ 4 - 2 * (Int.fract (u - α)) ^ 3 +
        (Int.fract (u - α)) ^ 2 - 1 / 30 : ℝ) : ℂ) :=
    Complex.continuous_ofReal.comp (hBr.comp (continuous_id.sub continuous_const))
  have hBfi : ∀ a b : ℝ, 0 < a → 0 < b → IntervalIntegrable Bf volume a b := by
    intro a b ha hb
    apply ContinuousOn.intervalIntegrable
    intro u hu
    have hu0 : 0 < u := lt_of_lt_of_le (lt_inf_iff.mpr ⟨ha, hb⟩) hu.1
    apply ContinuousAt.continuousWithinAt
    exact hBc.continuousAt.mul (hasDerivAt_ofReal_cpow_const hu0.ne' hsm4).continuousAt
  have hcongr : ∀ k, (∫ u in y k..y k + 1,
      ((((u : ℂ) - (y k : ℂ)) ^ 4 - 2 * ((u : ℂ) - (y k : ℂ)) ^ 3 +
        ((u : ℂ) - (y k : ℂ)) ^ 2 - 1 / 30) * (u : ℂ) ^ (-s - 4))) =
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
      Qf c - Qf (y k) - s * (s + 1) * (s + 2) * (s + 3) / 24 * ∫ u in c..y k, Bf u := by
    intro k
    induction k with
    | zero => simp [hy0]
    | succ k ih =>
      rw [Finset.sum_range_succ, ih, hysucc]
      have hu := em4_unit_t334 (hypos k) hs0 hs1 hsm1 hsm2 hsm3 hsm4
      rw [hcongr k] at hu
      rw [← intervalIntegral.integral_add_adjacent_intervals
        (hBfi c (y k) hc (hypos k)) (hBfi (y k) (y k + 1) (hypos k) (by linarith [hypos k]))]
      simp only [hQdef] at hu ⊢
      linear_combination hu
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
    have h4 := ((hcpow0 (-s - 3) (by simp; linarith)).const_mul
      (s * (s + 1) * (s + 2))).div_const 720
    have := ((h1.add h2).add h3).sub h4
    simp only [zero_div, mul_zero, add_zero, sub_zero] at this
    exact this
  have hBint : IntegrableOn Bf (Ioi c) := by
    have hm : Measurable (fun x : ℝ =>
        (Int.fract (x - α)) ^ 4 - 2 * (Int.fract (x - α)) ^ 3 +
          (Int.fract (x - α)) ^ 2 - 1 / 30) := by
      have hf : Measurable (fun x : ℝ => Int.fract (x - α)) :=
        measurable_fract.comp (measurable_id.sub_const α)
      exact ((((hf.pow_const 4).sub ((hf.pow_const 3).const_mul 2)).add
        (hf.pow_const 2)).sub_const _)
    refine (integrableOn_Ioi_rpow_of_lt (show -s.re - 4 < -1 by linarith) hc).mono' ?_ ?_
    · exact ((Complex.measurable_ofReal.comp hm).mul
        (Complex.measurable_ofReal.pow_const _)).aestronglyMeasurable
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
      rw [mem_Ioi] at hx
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
        Complex.norm_cpow_eq_rpow_re_of_pos (by linarith)]
      have hB := abs_B4_le_t334 (Int.fract_nonneg (x - α)) (Int.fract_lt_one (x - α)).le
      have hnn : 0 ≤ x ^ (-s.re - 4) := Real.rpow_nonneg (by linarith) _
      calc |Int.fract (x - α) ^ 4 - 2 * Int.fract (x - α) ^ 3 +
              Int.fract (x - α) ^ 2 - 1 / 30| * x ^ (-s - 4).re
          ≤ (1 / 30) * x ^ (-s.re - 4) := by
            simp only [sub_re, neg_re, re_ofNat]
            exact mul_le_mul_of_nonneg_right hB hnn
        _ ≤ 1 * x ^ (-s.re - 4) := mul_le_mul_of_nonneg_right (by norm_num) hnn
        _ = x ^ (-s.re - 4) := one_mul _
  have hIntLim : Tendsto (fun k => ∫ u in c..y k, Bf u) atTop (𝓝 (∫ u in Ioi c, Bf u)) :=
    (MeasureTheory.intervalIntegral_tendsto_integral_Ioi c hBint tendsto_id).comp hy
  have hRHS : Tendsto (fun k => (∑ n ∈ Finset.range N, ((n : ℂ) + (α : ℂ)) ^ (-s)) +
      (Qf c - Qf (y k) - s * (s + 1) * (s + 2) * (s + 3) / 24 * ∫ u in c..y k, Bf u)) atTop
      (𝓝 ((∑ n ∈ Finset.range N, ((n : ℂ) + (α : ℂ)) ^ (-s)) +
        (Qf c - 0 - s * (s + 1) * (s + 2) * (s + 3) / 24 * ∫ u in Ioi c, Bf u))) :=
    tendsto_const_nhds.add ((tendsto_const_nhds.sub hQ0).sub (hIntLim.const_mul _))
  have hLHS : Tendsto (fun k => ∑ n ∈ Finset.range (k + N), ((n : ℂ) + (α : ℂ)) ^ (-s)) atTop
      (𝓝 (hurwitzZeta (α : UnitAddCircle) s)) := by
    have hsum := hasSum_hurwitzZeta_of_one_lt_re (a := (α : UnitAddCircle)) hs
    have hcongr2 : ∀ n : ℕ, ((n : ℂ) + (α : ℂ)) ^ (-s) = 1 / ((n : ℂ) + (α : ℂ)) ^ s := by
      intro n; rw [cpow_neg, one_div]
    have hlift : (QuotientAddGroup.mk α : UnitAddCircle).liftIoc 0 = α := by
      rw [AddCircle.liftIoc_coe_apply]
      have h0 : (0 : ℝ) < α := hα0
      have h1 : α ≤ 0 + 1 := by linarith
      rw [show (⌈(0 : ℝ) - α⌉ : ℤ) = 0 by
        rw [Int.ceil_eq_iff]; norm_num; constructor <;> linarith]
      simp
    have hsum' : HasSum (fun n : ℕ => ((n : ℂ) + (α : ℂ)) ^ (-s))
        (hurwitzZeta (α : UnitAddCircle) s) := by
      refine hsum.congr_fun fun n => ?_
      rw [hlift, hcongr2 n]
    exact hsum'.tendsto_sum_nat.comp (tendsto_add_atTop_nat N)
  have hEq : ∀ k, (∑ n ∈ Finset.range (k + N), ((n : ℂ) + (α : ℂ)) ^ (-s)) =
      (∑ n ∈ Finset.range N, ((n : ℂ) + (α : ℂ)) ^ (-s)) +
        (Qf c - Qf (y k) - s * (s + 1) * (s + 2) * (s + 3) / 24 * ∫ u in c..y k, Bf u) := by
    intro k
    rw [add_comm k N, Finset.sum_range_add, ← stepB k]
    congr 1
    refine Finset.sum_congr rfl fun m _ => ?_
    simp only [hydef]; push_cast; ring_nf
  have heq_lim := tendsto_nhds_unique hLHS (hRHS.congr (fun k => (hEq k).symm))
  simp only [sub_zero, hQdef, hcdef] at heq_lim
  push_cast at heq_lim ⊢
  linear_combination heq_lim

lemma EM4_shift_int_analyticOnNhd_t334 {α c : ℝ} (hc : 0 < c) :
    AnalyticOnNhd ℂ (fun s : ℂ => ∫ u in Ioi c,
      (((Int.fract (u - α)) ^ 4 - 2 * (Int.fract (u - α)) ^ 3 +
        (Int.fract (u - α)) ^ 2 - 1 / 30 : ℝ) : ℂ) * (u : ℂ) ^ (-s - 4))
      {s : ℂ | -3 < s.re} := by
  set B : ℝ → ℂ := fun u =>
    (((Int.fract (u - α)) ^ 4 - 2 * (Int.fract (u - α)) ^ 3 +
      (Int.fract (u - α)) ^ 2 - 1 / 30 : ℝ) : ℂ) with hBdef
  set g : ℝ → ℂ := (Ioi c).indicator B with hgdef
  have hBr : Continuous fun x : ℝ =>
      (Int.fract x) ^ 4 - 2 * (Int.fract x) ^ 3 + (Int.fract x) ^ 2 - 1 / 30 :=
    ContinuousOn.comp_fract'' (f := fun y : ℝ => y ^ 4 - 2 * y ^ 3 + y ^ 2 - 1 / 30)
      (by fun_prop) (by norm_num)
  have hBc : Continuous B :=
    Complex.continuous_ofReal.comp (hBr.comp (continuous_id.sub continuous_const))
  have hBb : ∀ x, ‖B x‖ ≤ 1 := by
    intro x
    simp only [hBdef, Complex.norm_real, Real.norm_eq_abs]
    exact (abs_B4_le_t334 (Int.fract_nonneg _) (Int.fract_lt_one _).le).trans (by norm_num)
  have hgb : ∀ x, ‖g x‖ ≤ 1 := by
    intro x; simp only [hgdef, indicator]; split_ifs; exact hBb x; simp
  have key : ∀ s : ℂ, (∫ u in Ioi c, B u * (u : ℂ) ^ (-s - 4)) = mellin g (-s - 3) := by
    intro s
    calc (∫ u in Ioi c, B u * (u : ℂ) ^ (-s - 4))
        = ∫ t in Ioi 0 ∩ Ioi c, (t : ℂ) ^ (-s - 3 - 1) • B t := by
          rw [Ioi_inter_Ioi, sup_eq_right.mpr hc.le]
          refine setIntegral_congr_fun measurableSet_Ioi (fun t _ => ?_)
          simp only [smul_eq_mul]
          rw [show -s - 3 - 1 = -s - 4 by ring]; ring
      _ = ∫ t in Ioi 0, (Ioi c).indicator (fun t => (t : ℂ) ^ (-s - 3 - 1) • B t) t :=
          (setIntegral_indicator measurableSet_Ioi).symm
      _ = mellin g (-s - 3) := by
          unfold mellin; congr 1; ext t; simp only [hgdef, indicator]; split_ifs <;> simp
  have hfun : (fun s : ℂ => ∫ u in Ioi c, B u * (u : ℂ) ^ (-s - 4)) =
      fun s => mellin g (-s - 3) := funext key
  rw [hfun]
  have hfc : LocallyIntegrableOn g (Ioi 0) :=
    ((hBc.locallyIntegrable).indicator measurableSet_Ioi).locallyIntegrableOn _
  have hf_top : g =O[atTop] (· ^ (-(0 : ℝ))) := by
    refine Asymptotics.IsBigO.of_bound 1 (Eventually.of_forall fun x => ?_)
    simp only [neg_zero, Real.rpow_zero, norm_one, mul_one]; exact hgb x
  have hd : DifferentiableOn ℂ (fun s => mellin g (-s - 3)) {s : ℂ | -3 < s.re} := by
    intro z hz
    have hz' : -3 < z.re := hz
    have hf_bot : g =O[𝓝[>] 0] (· ^ (-((-z - 3).re - 1))) := by
      refine (Asymptotics.isBigO_zero _ _).congr' ?_ EventuallyEq.rfl
      filter_upwards [Ioo_mem_nhdsGT hc] with t ht
      have hn : t ∉ Ioi c := by rw [mem_Ioi, not_lt]; exact ht.2.le
      simp only [hgdef]; exact (Set.indicator_of_notMem hn _).symm
    have hm : DifferentiableAt ℂ (mellin g) (-z - 3) :=
      mellin_differentiableAt_of_isBigO_rpow hfc hf_top
        (by simp only [sub_re, neg_re, re_ofNat]; linarith) hf_bot (by linarith)
    exact (hm.comp z ((differentiableAt_id.neg).sub_const 3)).differentiableWithinAt
  exact hd.analyticOnNhd (isOpen_lt continuous_const Complex.continuous_re)

lemma isPreconnected_EM4_pieces_t334 :
    IsPreconnected ((({z : ℂ | -3 < z.re} ∩ {z : ℂ | 0 < z.im} ∪ {z : ℂ | 1 < z.re}) ∪
      ({z : ℂ | -3 < z.re} ∩ {z : ℂ | z.im < 0})) ∪ ({z : ℂ | -3 < z.re} ∩ {z : ℂ | z.re < 1})) := by
  have hHp : IsPreconnected ({z : ℂ | -3 < z.re} ∩ {z : ℂ | 0 < z.im}) :=
    ((convex_halfSpace_re_gt (-3)).inter (convex_halfSpace_im_gt 0)).isPreconnected
  have hR : IsPreconnected {z : ℂ | 1 < z.re} := (convex_halfSpace_re_gt 1).isPreconnected
  have hHm : IsPreconnected ({z : ℂ | -3 < z.re} ∩ {z : ℂ | z.im < 0}) :=
    ((convex_halfSpace_re_gt (-3)).inter (convex_halfSpace_im_lt 0)).isPreconnected
  have hS : IsPreconnected ({z : ℂ | -3 < z.re} ∩ {z : ℂ | z.re < 1}) :=
    ((convex_halfSpace_re_gt (-3)).inter (convex_halfSpace_re_lt 1)).isPreconnected
  have m1 : (2 + I : ℂ) ∈ {z : ℂ | -3 < z.re} ∩ {z : ℂ | 0 < z.im} := by
    constructor <;> simp; norm_num
  have m2 : (2 + I : ℂ) ∈ {z : ℂ | 1 < z.re} := by show (1 : ℝ) < (2 + I).re; norm_num
  have U1 := IsPreconnected.union (2 + I) m1 m2 hHp hR
  have m3 : (2 - I : ℂ) ∈ {z : ℂ | -3 < z.re} ∩ {z : ℂ | 0 < z.im} ∪ {z : ℂ | 1 < z.re} := by
    right; show (1 : ℝ) < (2 - I).re; norm_num
  have m4 : (2 - I : ℂ) ∈ {z : ℂ | -3 < z.re} ∩ {z : ℂ | z.im < 0} := by
    constructor <;> simp; norm_num
  have U2 := IsPreconnected.union (2 - I) m3 m4 U1 hHm
  have m5 : ((1 / 2 : ℂ) + I) ∈ ({z : ℂ | -3 < z.re} ∩ {z : ℂ | 0 < z.im} ∪ {z : ℂ | 1 < z.re}) ∪
      ({z : ℂ | -3 < z.re} ∩ {z : ℂ | z.im < 0}) := by
    left; left; constructor
    · show (-3 : ℝ) < ((1 / 2 : ℂ) + I).re; norm_num
    · show (0 : ℝ) < ((1 / 2 : ℂ) + I).im; norm_num
  have m6 : ((1 / 2 : ℂ) + I) ∈ {z : ℂ | -3 < z.re} ∩ {z : ℂ | z.re < 1} := by
    constructor
    · show (-3 : ℝ) < ((1 / 2 : ℂ) + I).re; norm_num
    · show ((1 / 2 : ℂ) + I).re < 1; norm_num
  exact IsPreconnected.union ((1 / 2 : ℂ) + I) m5 m6 U2 hS

theorem hurwitzZeta_EM4_eq_t334 {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) {s : ℂ}
    (hs : -3 < s.re) (h1 : s ≠ 1) (N : ℕ) :
    hurwitzZeta (α : UnitAddCircle) s =
      ((∑ n ∈ Finset.range N, ((n : ℂ) + (α : ℂ)) ^ (-s)) +
        ((N : ℂ) + (α : ℂ)) ^ (1 - s) / (s - 1) + ((N : ℂ) + (α : ℂ)) ^ (-s) / 2 +
        s * ((N : ℂ) + (α : ℂ)) ^ (-s - 1) / 12 -
        s * (s + 1) * (s + 2) * ((N : ℂ) + (α : ℂ)) ^ (-s - 3) / 720) -
      s * (s + 1) * (s + 2) * (s + 3) / 24 * ∫ u in Ioi ((N : ℝ) + α),
        (((Int.fract (u - α)) ^ 4 - 2 * (Int.fract (u - α)) ^ 3 +
          (Int.fract (u - α)) ^ 2 - 1 / 30 : ℝ) : ℂ) * (u : ℂ) ^ (-s - 4) := by
  set U : Set ℂ := (({z : ℂ | -3 < z.re} ∩ {z : ℂ | 0 < z.im} ∪ {z : ℂ | 1 < z.re}) ∪
      ({z : ℂ | -3 < z.re} ∩ {z : ℂ | z.im < 0})) ∪ ({z : ℂ | -3 < z.re} ∩ {z : ℂ | z.re < 1})
  set V : Set ℂ := {z : ℂ | -3 < z.re} ∩ {1}ᶜ
  have hVo : IsOpen V := (isOpen_lt continuous_const Complex.continuous_re).inter
    isOpen_compl_singleton
  have hUV : U ⊆ V := by
    intro z hz
    rcases hz with ((⟨h0, him⟩ | h1') | ⟨h0, him⟩) | ⟨h0, hre⟩
    · exact ⟨h0, fun h => by rw [mem_singleton_iff] at h; rw [h] at him; simp at him⟩
    · have h1'' : (1 : ℝ) < z.re := h1'
      exact ⟨by linarith, fun h => by rw [mem_singleton_iff] at h; rw [h] at h1''; simp at h1''⟩
    · exact ⟨h0, fun h => by rw [mem_singleton_iff] at h; rw [h] at him; simp at him⟩
    · have hre' : z.re < 1 := hre
      exact ⟨h0, fun h => by rw [mem_singleton_iff] at h; rw [h] at hre'; simp at hre'⟩
  have hsU : s ∈ U := by
    rcases lt_trichotomy 0 s.im with him | him | him
    · exact Or.inl (Or.inl (Or.inl ⟨hs, him⟩))
    · rcases lt_trichotomy 1 s.re with hre | hre | hre
      · exact Or.inl (Or.inl (Or.inr hre))
      · exfalso; exact h1 (Complex.ext (by simp [hre]) (by simp [him]))
      · exact Or.inr ⟨hs, hre⟩
    · exact Or.inl (Or.inr ⟨hs, him⟩)
  have h2U : (2 : ℂ) ∈ U := Or.inl (Or.inl (Or.inr (by show (1 : ℝ) < (2 : ℂ).re; norm_num)))
  have hc : (0 : ℝ) < (N : ℝ) + α := by positivity
  have hb : ∀ m : ℕ, ((m : ℂ) + (α : ℂ)) ≠ 0 := by
    intro m h
    have := congrArg Complex.re h
    simp only [add_re, natCast_re, ofReal_re, zero_re] at this
    linarith [Nat.cast_nonneg (α := ℝ) m]
  have hInt := EM4_shift_int_analyticOnNhd_t334 (α := α) hc
  have hF : AnalyticOnNhd ℂ (fun z : ℂ => hurwitzZeta (α : UnitAddCircle) z) U := by
    intro z hz
    have hd : DifferentiableOn ℂ (fun z : ℂ => hurwitzZeta (α : UnitAddCircle) z) ({1}ᶜ) :=
      fun w hw => (differentiableAt_hurwitzZeta _ hw).differentiableWithinAt
    exact hd.analyticAt (isOpen_compl_singleton.mem_nhds (hUV hz).2)
  have hG : AnalyticOnNhd ℂ (fun z : ℂ =>
      ((∑ n ∈ Finset.range N, ((n : ℂ) + (α : ℂ)) ^ (-z)) +
        ((N : ℂ) + (α : ℂ)) ^ (1 - z) / (z - 1) + ((N : ℂ) + (α : ℂ)) ^ (-z) / 2 +
        z * ((N : ℂ) + (α : ℂ)) ^ (-z - 1) / 12 -
        z * (z + 1) * (z + 2) * ((N : ℂ) + (α : ℂ)) ^ (-z - 3) / 720) -
      z * (z + 1) * (z + 2) * (z + 3) / 24 * ∫ u in Ioi ((N : ℝ) + α),
        (((Int.fract (u - α)) ^ 4 - 2 * (Int.fract (u - α)) ^ 3 +
          (Int.fract (u - α)) ^ 2 - 1 / 30 : ℝ) : ℂ) * (u : ℂ) ^ (-z - 4)) U := by
    have hd : DifferentiableOn ℂ (fun z : ℂ =>
        ((∑ n ∈ Finset.range N, ((n : ℂ) + (α : ℂ)) ^ (-z)) +
          ((N : ℂ) + (α : ℂ)) ^ (1 - z) / (z - 1) + ((N : ℂ) + (α : ℂ)) ^ (-z) / 2 +
          z * ((N : ℂ) + (α : ℂ)) ^ (-z - 1) / 12 -
          z * (z + 1) * (z + 2) * ((N : ℂ) + (α : ℂ)) ^ (-z - 3) / 720) -
        z * (z + 1) * (z + 2) * (z + 3) / 24 * ∫ u in Ioi ((N : ℝ) + α),
          (((Int.fract (u - α)) ^ 4 - 2 * (Int.fract (u - α)) ^ 3 +
            (Int.fract (u - α)) ^ 2 - 1 / 30 : ℝ) : ℂ) * (u : ℂ) ^ (-z - 4)) V := by
      intro z hz
      have hz1 : z - 1 ≠ 0 := sub_ne_zero.mpr hz.2
      have hI := (hInt z hz.1).differentiableAt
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
      have h4s : DifferentiableAt ℂ
          (fun s : ℂ => s * (s + 1) * (s + 2) * ((N : ℂ) + (α : ℂ)) ^ (-s - 3) / 720) z :=
        (((differentiableAt_id.mul (differentiableAt_id.add_const 1)).mul
          (differentiableAt_id.add_const 2)).mul
          ((hneg.sub_const 3).const_cpow (Or.inl (hb N)))).div_const 720
      have h5s : DifferentiableAt ℂ (fun s : ℂ => s * (s + 1) * (s + 2) * (s + 3) / 24) z :=
        (((differentiableAt_id.mul (differentiableAt_id.add_const 1)).mul
          (differentiableAt_id.add_const 2)).mul (differentiableAt_id.add_const 3)).div_const 24
      exact (((((hsum.add h1s).add h2s).add h3s).sub h4s).sub (h5s.mul hI)).differentiableWithinAt
    intro z hz
    exact hd.analyticAt (hVo.mem_nhds (hUV hz))
  have hev : (fun z : ℂ => hurwitzZeta (α : UnitAddCircle) z) =ᶠ[𝓝 (2 : ℂ)] _ := by
    have hmem : {z : ℂ | 1 < z.re} ∈ 𝓝 (2 : ℂ) :=
      (isOpen_lt continuous_const Complex.continuous_re).mem_nhds
        (show (1 : ℝ) < (2 : ℂ).re by norm_num)
    filter_upwards [hmem] with z hz
    exact hurwitzZeta_EM4_eq_of_one_lt_re_t334 hα0 hα1 hz N
  exact AnalyticOnNhd.eqOn_of_preconnected_of_eventuallyEq hF hG isPreconnected_EM4_pieces_t334
    h2U hev hsU

lemma norm_EM4_shift_int_le_t334 {α c : ℝ} (hc : 0 < c) {s : ℂ} (hs : -3 < s.re) :
    ‖∫ u in Ioi c, (((Int.fract (u - α)) ^ 4 - 2 * (Int.fract (u - α)) ^ 3 +
      (Int.fract (u - α)) ^ 2 - 1 / 30 : ℝ) : ℂ) * (u : ℂ) ^ (-s - 4)‖ ≤
      c ^ (-s.re - 3) / (30 * (s.re + 3)) := by
  have domBound {x : ℝ} (hu : x ∈ Ioi c) :
      |(Int.fract (x - α)) ^ 4 - 2 * (Int.fract (x - α)) ^ 3 +
        (Int.fract (x - α)) ^ 2 - 1 / 30| * ‖(x : ℂ) ^ (-s - 4)‖
        ≤ 1 / 30 * x ^ (-s.re - 4) := by
    rw [mem_Ioi] at hu
    rw [Complex.norm_cpow_eq_rpow_re_of_pos (by linarith)]
    simp only [sub_re, neg_re, re_ofNat]
    exact mul_le_mul_of_nonneg_right
      (abs_B4_le_t334 (Int.fract_nonneg _) (Int.fract_lt_one _).le)
      (Real.rpow_nonneg (by linarith) _)
  have domIntegral : Integrable (fun x : ℝ => 1 / 30 * x ^ (-s.re - 4))
      (volume.restrict (Set.Ioi c)) :=
    (integrableOn_Ioi_rpow_of_lt (by linarith) hc).const_mul _
  have hm : Measurable (fun x : ℝ =>
      (Int.fract (x - α)) ^ 4 - 2 * (Int.fract (x - α)) ^ 3 +
        (Int.fract (x - α)) ^ 2 - 1 / 30) := by
    have hf : Measurable (fun x : ℝ => Int.fract (x - α)) :=
      measurable_fract.comp (measurable_id.sub_const α)
    exact ((((hf.pow_const 4).sub ((hf.pow_const 3).const_mul 2)).add
      (hf.pow_const 2)).sub_const _)
  refine (MeasureTheory.norm_integral_le_integral_norm _).trans ?_
  have hI := integral_Ioi_rpow_of_lt (a := -s.re - 4) (by linarith) hc
  have hval : ∫ x in Ioi c, 1 / 30 * x ^ (-s.re - 4) = c ^ (-s.re - 3) / (30 * (s.re + 3)) := by
    rw [integral_const_mul, hI]
    have e : -s.re - 4 + 1 = -s.re - 3 := by ring
    rw [e]
    have hp : s.re + 3 ≠ 0 := by linarith
    have hp' : -s.re - 3 ≠ 0 := by intro h; apply hp; linarith
    field_simp
    ring
  rw [← hval]
  refine integral_mono_ae ?_ domIntegral ?_
  · refine domIntegral.mono' ?_ ?_
    · exact ((Complex.measurable_ofReal.comp hm).mul
        (Complex.measurable_ofReal.pow_const _)).norm.aestronglyMeasurable
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
      rw [norm_norm, norm_mul, Complex.norm_real, Real.norm_eq_abs]
      exact domBound hx
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    exact domBound hx

/-- Main EM4 approximation for a Dirichlet L-function mod 13, scaled into integers `1..13*N`
and boundary terms at `Y = 13*N + a` (`1 ≤ a ≤ 12`). -/
noncomputable def L13_EM4_main_t334 (χ : DirichletCharacter ℂ 13) (N : ℕ) (s : ℂ) : ℂ :=
  (∑ a ∈ Finset.Icc 1 12, χ a * (∑ n ∈ Finset.range N, ((13 * n + a : ℕ) : ℂ) ^ (-s))) +
  ∑ a ∈ Finset.Icc 1 12, χ a *
    (((13 * N + a : ℕ) : ℂ) ^ (-s) *
      (((13 * N + a : ℕ) : ℂ) / (13 * (s - 1)) + 1 / 2 +
        13 * s / (12 * ((13 * N + a : ℕ) : ℂ)) -
        2197 * s * (s + 1) * (s + 2) / (720 * ((13 * N + a : ℕ) : ℂ) ^ 3)))

lemma cpow_mul_13_identities_t334 {a N : ℕ} (ha : 1 ≤ a) (s : ℂ) :
    let Y : ℂ := ((13 * N + a : ℕ) : ℂ)
    let α : ℂ := ((N : ℂ) + (a : ℂ) / 13)
    (13 : ℂ) ^ (-s) * α ^ (-s) = Y ^ (-s) ∧
    (13 : ℂ) ^ (-s) * α ^ (1 - s) = Y ^ (-s) * (Y / 13) ∧
    (13 : ℂ) ^ (-s) * α ^ (-s - 1) = Y ^ (-s) * (13 / Y) ∧
    (13 : ℂ) ^ (-s) * α ^ (-s - 3) = Y ^ (-s) * (2197 / Y ^ 3) := by
  intro Y α
  have h13 : (0 : ℝ) < 13 := by norm_num
  have hY_pos : (0 : ℝ) < ((13 * N + a : ℕ) : ℝ) := by positivity
  have hα_pos : (0 : ℝ) < (N : ℝ) + (a : ℝ) / 13 := by positivity
  have hY_eq : (13 : ℝ) * ((N : ℝ) + (a : ℝ) / 13) = ((13 * N + a : ℕ) : ℝ) := by
    push_cast; ring
  have hmul : ∀ z : ℂ, (13 : ℂ) ^ z * α ^ z = Y ^ z := fun z => by
    have h := Complex.mul_cpow_ofReal_nonneg h13.le hα_pos.le z
    have hαc : (((N : ℝ) + (a : ℝ) / 13 : ℝ) : ℂ) = α := by push_cast; rfl
    have hYc : ((((13 * N + a : ℕ) : ℝ) : ℂ)) = Y := by push_cast; rfl
    rw [hY_eq, hαc, hYc] at h
    exact h.symm
  have hY0 : Y ≠ 0 := by exact_mod_cast hY_pos.ne'
  have hα0 : α ≠ 0 := by
    have : (((N : ℝ) + (a : ℝ) / 13 : ℝ) : ℂ) = α := by push_cast; rfl
    rw [← this]; exact_mod_cast hα_pos.ne'
  have h13c : (13 : ℂ) ≠ 0 := by norm_num
  refine ⟨hmul (-s), ?_, ?_, ?_⟩
  · rw [show (1 - s) = (-s) + 1 by ring, cpow_add _ _ hα0, cpow_one, ← mul_assoc, hmul (-s)]
    have : α = Y / 13 := by
      have : (13 : ℂ) * α = Y := by
        have h' := congrArg (fun r : ℝ => (r : ℂ)) hY_eq
        push_cast at h' ⊢; exact h'
      field_simp [h13c]; linear_combination this
    rw [this]
  · rw [show (-s - 1) = (-s) + (-1) by ring, cpow_add _ _ hα0, cpow_neg_one, ← mul_assoc,
      hmul (-s)]
    have : α = Y / 13 := by
      have : (13 : ℂ) * α = Y := by
        have h' := congrArg (fun r : ℝ => (r : ℂ)) hY_eq
        push_cast at h' ⊢; exact h'
      field_simp [h13c]; linear_combination this
    rw [this]; field_simp [hY0, h13c]
  · rw [show (-s - 3) = (-s) + (-3) by ring, cpow_add _ _ hα0, ← mul_assoc, hmul (-s)]
    have hα3 : α ^ (-3 : ℂ) = (α ^ (3 : ℕ))⁻¹ := by
      rw [show (-3 : ℂ) = -((3 : ℕ) : ℂ) by norm_num, cpow_neg, cpow_natCast]
    rw [hα3]
    have : (13 : ℂ) * α = Y := by
      have h' := congrArg (fun r : ℝ => (r : ℂ)) hY_eq
      push_cast at h' ⊢; exact h'
    have hα_eq : α = Y / 13 := by field_simp [h13c]; linear_combination this
    rw [hα_eq]
    field_simp [hY0, h13c]
    ring

theorem LFunction_mod13_EM4_bound_t334 (χ : DirichletCharacter ℂ 13) {s : ℂ}
    (hs : -3 < s.re) (h1 : s ≠ 1) (N : ℕ) :
    ‖DirichletCharacter.LFunction χ s - L13_EM4_main_t334 χ N s‖ ≤
      ‖s‖ * ‖s + 1‖ * ‖s + 2‖ * ‖s + 3‖ * (13 : ℝ) ^ (-s.re) *
        (∑ a ∈ Finset.Icc 1 12, ((N : ℝ) + (a : ℝ) / 13) ^ (-s.re - 3)) /
        (720 * (s.re + 3)) := by
  rw [LFunction_mod13_eq_sum_Icc12_t334]
  have hrew : (13 : ℂ) ^ (-s) * ∑ a ∈ Finset.Icc 1 12,
        χ a * hurwitzZeta (((a : ℝ) / 13 : ℝ) : UnitAddCircle) s - L13_EM4_main_t334 χ N s =
      (13 : ℂ) ^ (-s) * ∑ a ∈ Finset.Icc 1 12, χ a *
        (hurwitzZeta (((a : ℝ) / 13 : ℝ) : UnitAddCircle) s -
          ((∑ n ∈ Finset.range N, ((n : ℂ) + ((a : ℝ) / 13 : ℝ)) ^ (-s)) +
            ((N : ℂ) + ((a : ℝ) / 13 : ℝ)) ^ (1 - s) / (s - 1) +
            ((N : ℂ) + ((a : ℝ) / 13 : ℝ)) ^ (-s) / 2 +
            s * ((N : ℂ) + ((a : ℝ) / 13 : ℝ)) ^ (-s - 1) / 12 -
            s * (s + 1) * (s + 2) * ((N : ℂ) + ((a : ℝ) / 13 : ℝ)) ^ (-s - 3) / 720)) := by
    unfold L13_EM4_main_t334
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun a ha => ?_
    have ha1 : 1 ≤ a := (Finset.mem_Icc.mp ha).1
    have hids := cpow_mul_13_identities_t334 (N := N) ha1 s
    have hsum_id : (13 : ℂ) ^ (-s) * (∑ n ∈ Finset.range N, ((n : ℂ) + (a : ℂ) / 13) ^ (-s)) =
        ∑ n ∈ Finset.range N, ((13 * n + a : ℕ) : ℂ) ^ (-s) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun n _ => (cpow_mul_13_identities_t334 (N := n) ha1 s).1
    have hmain_id : (13 : ℂ) ^ (-s) *
        (((∑ n ∈ Finset.range N, ((n : ℂ) + ((a : ℝ) / 13 : ℝ)) ^ (-s)) +
          ((N : ℂ) + ((a : ℝ) / 13 : ℝ)) ^ (1 - s) / (s - 1) +
          ((N : ℂ) + ((a : ℝ) / 13 : ℝ)) ^ (-s) / 2 +
          s * ((N : ℂ) + ((a : ℝ) / 13 : ℝ)) ^ (-s - 1) / 12 -
          s * (s + 1) * (s + 2) * ((N : ℂ) + ((a : ℝ) / 13 : ℝ)) ^ (-s - 3) / 720)) =
        (∑ n ∈ Finset.range N, ((13 * n + a : ℕ) : ℂ) ^ (-s)) +
        (((13 * N + a : ℕ) : ℂ) ^ (-s) *
          (((13 * N + a : ℕ) : ℂ) / (13 * (s - 1)) + 1 / 2 +
            13 * s / (12 * ((13 * N + a : ℕ) : ℂ)) -
            2197 * s * (s + 1) * (s + 2) / (720 * ((13 * N + a : ℕ) : ℂ) ^ 3))) := by
      push_cast
      have h1' := hids.1; have h2' := hids.2.1; have h3' := hids.2.2.1; have h4' := hids.2.2.2
      dsimp only at h1' h2' h3' h4'
      calc (13 : ℂ) ^ (-s) *
            ((∑ n ∈ Finset.range N, ((n : ℂ) + (a : ℂ) / 13) ^ (-s)) +
              ((N : ℂ) + (a : ℂ) / 13) ^ (1 - s) / (s - 1) +
              ((N : ℂ) + (a : ℂ) / 13) ^ (-s) / 2 +
              s * ((N : ℂ) + (a : ℂ) / 13) ^ (-s - 1) / 12 -
              s * (s + 1) * (s + 2) * ((N : ℂ) + (a : ℂ) / 13) ^ (-s - 3) / 720)
          = (13 : ℂ) ^ (-s) * (∑ n ∈ Finset.range N, ((n : ℂ) + (a : ℂ) / 13) ^ (-s)) +
              ((13 : ℂ) ^ (-s) * ((N : ℂ) + (a : ℂ) / 13) ^ (1 - s)) / (s - 1) +
              ((13 : ℂ) ^ (-s) * ((N : ℂ) + (a : ℂ) / 13) ^ (-s)) / 2 +
              s * ((13 : ℂ) ^ (-s) * ((N : ℂ) + (a : ℂ) / 13) ^ (-s - 1)) / 12 -
              s * (s + 1) * (s + 2) * ((13 : ℂ) ^ (-s) * ((N : ℂ) + (a : ℂ) / 13) ^ (-s - 3)) / 720 := by
            ring
        _ = _ := by
            rw [hsum_id, h1', h2', h3', h4']
            push_cast
            ring
    calc (13 : ℂ) ^ (-s) * (χ a * hurwitzZeta (((a : ℝ) / 13 : ℝ) : UnitAddCircle) s) -
          (χ a * ∑ n ∈ Finset.range N, ((13 * n + a : ℕ) : ℂ) ^ (-s) +
            χ a * (((13 * N + a : ℕ) : ℂ) ^ (-s) *
              (((13 * N + a : ℕ) : ℂ) / (13 * (s - 1)) + 1 / 2 +
                13 * s / (12 * ((13 * N + a : ℕ) : ℂ)) -
                2197 * s * (s + 1) * (s + 2) / (720 * ((13 * N + a : ℕ) : ℂ) ^ 3))))
        = χ a * ((13 : ℂ) ^ (-s) * hurwitzZeta (((a : ℝ) / 13 : ℝ) : UnitAddCircle) s -
            ((∑ n ∈ Finset.range N, ((13 * n + a : ℕ) : ℂ) ^ (-s)) +
              (((13 * N + a : ℕ) : ℂ) ^ (-s) *
                (((13 * N + a : ℕ) : ℂ) / (13 * (s - 1)) + 1 / 2 +
                  13 * s / (12 * ((13 * N + a : ℕ) : ℂ)) -
                  2197 * s * (s + 1) * (s + 2) / (720 * ((13 * N + a : ℕ) : ℂ) ^ 3))))) := by
          ring
      _ = _ := by rw [← hmain_id]; ring
  rw [hrew, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos (by norm_num : (0 : ℝ) < 13)]
  simp only [neg_re]
  have hsum : ‖∑ a ∈ Finset.Icc 1 12, χ a *
        (hurwitzZeta (((a : ℝ) / 13 : ℝ) : UnitAddCircle) s -
          ((∑ n ∈ Finset.range N, ((n : ℂ) + ((a : ℝ) / 13 : ℝ)) ^ (-s)) +
            ((N : ℂ) + ((a : ℝ) / 13 : ℝ)) ^ (1 - s) / (s - 1) +
            ((N : ℂ) + ((a : ℝ) / 13 : ℝ)) ^ (-s) / 2 +
            s * ((N : ℂ) + ((a : ℝ) / 13 : ℝ)) ^ (-s - 1) / 12 -
            s * (s + 1) * (s + 2) * ((N : ℂ) + ((a : ℝ) / 13 : ℝ)) ^ (-s - 3) / 720))‖ ≤
      ∑ a ∈ Finset.Icc 1 12,
        ‖s‖ * ‖s + 1‖ * ‖s + 2‖ * ‖s + 3‖ * ((N : ℝ) + (a : ℝ) / 13) ^ (-s.re - 3) /
          (720 * (s.re + 3)) := by
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun a ha => ?_)
    have ha1 : 1 ≤ a := (Finset.mem_Icc.mp ha).1
    have ha12 : a ≤ 12 := (Finset.mem_Icc.mp ha).2
    have hα0 : 0 < (a : ℝ) / 13 := by positivity
    have hα1 : (a : ℝ) / 13 ≤ 1 := by
      rw [div_le_one (by norm_num)]; exact_mod_cast (show a ≤ 13 by omega)
    rw [norm_mul]
    have hχ1 : ‖χ a‖ ≤ 1 := DirichletCharacter.norm_le_one χ _
    have hEM := hurwitzZeta_EM4_eq_t334 hα0 hα1 hs h1 N
    rw [hEM, sub_sub_cancel_left, norm_neg, norm_mul, norm_div, norm_mul, norm_mul, norm_mul]
    have h24 : ‖(24 : ℂ)‖ = 24 := by norm_num
    rw [h24]
    have hc : (0 : ℝ) < (N : ℝ) + (a : ℝ) / 13 := by positivity
    have hb := norm_EM4_shift_int_le_t334 (α := (a : ℝ) / 13) hc hs
    calc ‖χ a‖ * (‖s‖ * ‖s + 1‖ * ‖s + 2‖ * ‖s + 3‖ / 24 * _)
        ≤ 1 * (‖s‖ * ‖s + 1‖ * ‖s + 2‖ * ‖s + 3‖ / 24 *
            (((N : ℝ) + (a : ℝ) / 13) ^ (-s.re - 3) / (30 * (s.re + 3)))) := by
          apply mul_le_mul hχ1 (mul_le_mul_of_nonneg_left hb (by positivity))
            (by positivity) (by norm_num)
      _ = _ := by ring
  calc (13 : ℝ) ^ (-s.re) * ‖_‖
      ≤ (13 : ℝ) ^ (-s.re) * (∑ a ∈ Finset.Icc 1 12,
          ‖s‖ * ‖s + 1‖ * ‖s + 2‖ * ‖s + 3‖ * ((N : ℝ) + (a : ℝ) / 13) ^ (-s.re - 3) /
            (720 * (s.re + 3))) :=
        mul_le_mul_of_nonneg_left hsum (Real.rpow_nonneg (by norm_num) _)
    _ = _ := by
        rw [← Finset.sum_div, ← Finset.mul_sum]
        ring

/-! ## Part 2: Two-point quadratic chord interpolation on a circle -/

/-- Two-point linear interpolation error for a twice-differentiable function `g : ℝ → ℂ` on
`[a, b]`: if `‖g''(t)‖ ≤ M₂` for all `t ∈ [a, b]`, then for all `t ∈ [a, b]`,
`‖g t‖ ≤ max ‖g a‖ ‖g b‖ + M₂ * (b - a) ^ 2 / 8`. -/
lemma norm_le_max_add_quad_t334 (g : ℝ → ℂ) (hg : ContDiff ℝ 2 g) {a b M₂ : ℝ}
    (hab : a < b) (hM2 : 0 ≤ M₂)
    (hderiv2 : ∀ t ∈ Icc a b, ‖deriv (deriv g) t‖ ≤ M₂)
    {t : ℝ} (ht : t ∈ Icc a b) :
    ‖g t‖ ≤ max ‖g a‖ ‖g b‖ + M₂ * (b - a) ^ 2 / 8 := by
  set L : ℝ → ℂ := fun u =>
    (((b - u) / (b - a) : ℝ) : ℂ) * g a + (((u - a) / (b - a) : ℝ) : ℂ) * g b
  set φ : ℝ → ℂ := fun u => g u - L u
  have hba : (0 : ℝ) < b - a := sub_pos.mpr hab
  have hφa : φ a = 0 := by
    simp only [φ, L, sub_self, zero_div, ofReal_zero, zero_mul, add_zero,
      div_self hba.ne', ofReal_one, one_mul]
  have hφb : φ b = 0 := by
    simp only [φ, L, sub_self, zero_div, ofReal_zero, zero_mul, zero_add,
      div_self hba.ne', ofReal_one, one_mul]
  have hL_norm : ‖L t‖ ≤ max ‖g a‖ ‖g b‖ := by
    have h1 : 0 ≤ (b - t) / (b - a) := div_nonneg (by linarith [ht.2]) hba.le
    have h2 : 0 ≤ (t - a) / (b - a) := div_nonneg (by linarith [ht.1]) hba.le
    have hsum : (b - t) / (b - a) + (t - a) / (b - a) = 1 := by field_simp [hba.ne']; ring
    calc ‖L t‖ ≤ ‖(((b - t) / (b - a) : ℝ) : ℂ) * g a‖ +
            ‖(((t - a) / (b - a) : ℝ) : ℂ) * g b‖ := norm_add_le _ _
      _ = (b - t) / (b - a) * ‖g a‖ + (t - a) / (b - a) * ‖g b‖ := by
          rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
            Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg h1, abs_of_nonneg h2]
      _ ≤ (b - t) / (b - a) * max ‖g a‖ ‖g b‖ + (t - a) / (b - a) * max ‖g a‖ ‖g b‖ :=
          add_le_add (mul_le_mul_of_nonneg_left (le_max_left _ _) h1)
            (mul_le_mul_of_nonneg_left (le_max_right _ _) h2)
      _ = max ‖g a‖ ‖g b‖ := by rw [← add_mul, hsum, one_mul]
  -- Peano kernel representation:
  -- φ(t) = - ((b-t)/(b-a)) ∫_a^t (u-a) g''(u) du - ((t-a)/(b-a)) ∫_t^b (b-u) g''(u) du
  have hg1 : ContDiff ℝ 1 g := hg.of_le (by norm_num)
  have hg' : ContDiff ℝ 1 (deriv g) := contDiff_one_iff_deriv.mp (by
    rw [show (1 : WithTop ℕ∞) + 1 = 2 by norm_num]; exact hg) |>.2
  have hcont2 : Continuous (deriv (deriv g)) := hg'.continuous_deriv le_rfl
  have hLderiv : ∀ u : ℝ, HasDerivAt L ((g b - g a) / ((b - a : ℝ) : ℂ)) u := by
    intro u
    have h1 : HasDerivAt (fun x : ℝ => (((b - x) / (b - a) : ℝ) : ℂ))
        (((-1 / (b - a) : ℝ) : ℂ)) u := by
      simpa using (((hasDerivAt_const u b).sub (hasDerivAt_id u)).div_const (b - a)).ofReal_comp
    have h2 : HasDerivAt (fun x : ℝ => (((x - a) / (b - a) : ℝ) : ℂ))
        (((1 / (b - a) : ℝ) : ℂ)) u := by
      simpa using (((hasDerivAt_id u).sub_const a).div_const (b - a)).ofReal_comp
    have h3 := (h1.mul_const (g a)).add (h2.mul_const (g b))
    convert h3 using 1
    push_cast
    have hbac : ((b - a : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hba.ne'
    field_simp [hbac]; ring
  have hφderiv : ∀ u : ℝ, HasDerivAt φ (deriv g u - (g b - g a) / ((b - a : ℝ) : ℂ)) u :=
    fun u => (hg1.differentiable le_rfl u).hasDerivAt.sub (hLderiv u)
  -- Integration by parts on [a, t]: ∫_a^t (u - a) g''(u) du = (t - a) φ'(t) - φ(t)
  have hibp_left : ∫ u in a..t, (((u - a : ℝ) : ℂ)) * deriv (deriv g) u =
      (((t - a : ℝ) : ℂ)) * deriv φ t - φ t := by
    set F : ℝ → ℂ := fun u => (((u - a : ℝ) : ℂ)) * deriv φ u - φ u
    have hFderiv : ∀ u ∈ uIcc a t, HasDerivAt F ((((u - a : ℝ) : ℂ)) * deriv (deriv g) u) u := by
      intro u _
      have hlin : HasDerivAt (fun x : ℝ => (((x - a : ℝ) : ℂ))) 1 u := by
        simpa using ((hasDerivAt_id u).sub_const a).ofReal_comp
      have hφ'eq : deriv φ = fun x => deriv g x - (g b - g a) / ((b - a : ℝ) : ℂ) :=
        funext fun x => (hφderiv x).deriv
      have hφ'' : HasDerivAt (deriv φ) (deriv (deriv g) u) u := by
        rw [hφ'eq]
        simpa using (hg'.differentiable le_rfl u).hasDerivAt.sub_const _
      have hmul := (hlin.mul hφ'').sub (hφderiv u)
      convert hmul using 1
      rw [(hφderiv u).deriv]; ring
    have hFint : IntervalIntegrable (fun u => (((u - a : ℝ) : ℂ)) * deriv (deriv g) u) volume a t :=
      ((Complex.continuous_ofReal.comp (continuous_id.sub continuous_const)).mul hcont2).intervalIntegrable a t
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hFderiv hFint
    simp only [F, sub_self, ofReal_zero, zero_mul, hφa, sub_zero] at hftc
    exact hftc
  -- Integration by parts on [t, b]: ∫_t^b (b - u) g''(u) du = -(b - t) φ'(t) - φ(t)
  have hibp_right : ∫ u in t..b, (((b - u : ℝ) : ℂ)) * deriv (deriv g) u =
      -(((b - t : ℝ) : ℂ)) * deriv φ t - φ t := by
    set F : ℝ → ℂ := fun u => (((b - u : ℝ) : ℂ)) * deriv φ u + φ u
    have hFderiv : ∀ u ∈ uIcc t b, HasDerivAt F ((((b - u : ℝ) : ℂ)) * deriv (deriv g) u) u := by
      intro u _
      have hlin : HasDerivAt (fun x : ℝ => (((b - x : ℝ) : ℂ))) (-1) u := by
        simpa using ((hasDerivAt_const u b).sub (hasDerivAt_id u)).ofReal_comp
      have hφ'eq : deriv φ = fun x => deriv g x - (g b - g a) / ((b - a : ℝ) : ℂ) :=
        funext fun x => (hφderiv x).deriv
      have hφ'' : HasDerivAt (deriv φ) (deriv (deriv g) u) u := by
        rw [hφ'eq]
        simpa using (hg'.differentiable le_rfl u).hasDerivAt.sub_const _
      have hmul := (hlin.mul hφ'').add (hφderiv u)
      convert hmul using 1
      rw [(hφderiv u).deriv]; ring
    have hFint : IntervalIntegrable (fun u => (((b - u : ℝ) : ℂ)) * deriv (deriv g) u) volume t b :=
      ((Complex.continuous_ofReal.comp (continuous_const.sub continuous_id)).mul hcont2).intervalIntegrable t b
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hFderiv hFint
    simp only [F, sub_self, ofReal_zero, zero_mul, hφb, add_zero] at hftc
    linear_combination hftc
  -- Combine: ((b - t)/(b - a)) * hibp_left + ((t - a)/(b - a)) * hibp_right = - φ t
  have hpeano : φ t =
      -((((b - t) / (b - a) : ℝ) : ℂ) * ∫ u in a..t, (((u - a : ℝ) : ℂ)) * deriv (deriv g) u) -
      ((((t - a) / (b - a) : ℝ) : ℂ) * ∫ u in t..b, (((b - u : ℝ) : ℂ)) * deriv (deriv g) u) := by
    rw [hibp_left, hibp_right]
    have hbac : ((b - a : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hba.ne'
    push_cast
    field_simp [hbac]
    ring
  have hI1 : ‖∫ u in a..t, (((u - a : ℝ) : ℂ)) * deriv (deriv g) u‖ ≤ M₂ * (t - a) ^ 2 / 2 := by
    have h1 := intervalIntegral.norm_integral_le_integral_norm ht.1
    refine h1.trans ?_
    have hle : ∫ u in a..t, ‖(((u - a : ℝ) : ℂ)) * deriv (deriv g) u‖ ≤
        ∫ u in a..t, M₂ * (u - a) := by
      refine intervalIntegral.integral_mono_on ht.1
        (((Complex.continuous_ofReal.comp (continuous_id.sub continuous_const)).mul hcont2).norm.intervalIntegrable a t)
        ((continuous_const.mul (continuous_id.sub continuous_const)).intervalIntegrable a t)
        fun u hu => ?_
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by linarith [hu.1])]
      have h2 := hderiv2 u ⟨hu.1, hu.2.trans ht.2⟩
      nlinarith [hu.1]
    refine hle.trans (le_of_eq ?_)
    have hftc : ∫ u in a..t, M₂ * (u - a) = M₂ * (t - a) ^ 2 / 2 := by
      have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
        (f := fun u => M₂ * (u - a) ^ 2 / 2)
        (f' := fun u => M₂ * (u - a))
        (fun u _ => by
          have := (((hasDerivAt_id u).sub_const a).pow 2).const_mul M₂ |>.div_const 2
          convert this using 1; ring)
        ((continuous_const.mul (continuous_id.sub continuous_const)).intervalIntegrable a t)
      simpa using h
    exact hftc
  have hI2 : ‖∫ u in t..b, (((b - u : ℝ) : ℂ)) * deriv (deriv g) u‖ ≤ M₂ * (b - t) ^ 2 / 2 := by
    have h1 := intervalIntegral.norm_integral_le_integral_norm ht.2
    refine h1.trans ?_
    have hle : ∫ u in t..b, ‖(((b - u : ℝ) : ℂ)) * deriv (deriv g) u‖ ≤
        ∫ u in t..b, M₂ * (b - u) := by
      refine intervalIntegral.integral_mono_on ht.2
        (((Complex.continuous_ofReal.comp (continuous_const.sub continuous_id)).mul hcont2).norm.intervalIntegrable t b)
        ((continuous_const.mul (continuous_const.sub continuous_id)).intervalIntegrable t b)
        fun u hu => ?_
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by linarith [hu.2])]
      have h2 := hderiv2 u ⟨ht.1.trans hu.1, hu.2⟩
      nlinarith [hu.2]
    refine hle.trans (le_of_eq ?_)
    have hftc : ∫ u in t..b, M₂ * (b - u) = M₂ * (b - t) ^ 2 / 2 := by
      have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
        (f := fun u => -(M₂ * (b - u) ^ 2 / 2))
        (f' := fun u => M₂ * (b - u))
        (fun u _ => by
          have := (((hasDerivAt_const u b).sub (hasDerivAt_id u)).pow 2).const_mul M₂ |>.div_const 2 |>.neg
          convert this using 1; ring)
        ((continuous_const.mul (continuous_const.sub continuous_id)).intervalIntegrable t b)
      simpa using h
    exact hftc
  have hφ_norm : ‖φ t‖ ≤ M₂ * (b - a) ^ 2 / 8 := by
    rw [hpeano, sub_eq_add_neg]
    have h1 : 0 ≤ (b - t) / (b - a) := div_nonneg (by linarith [ht.2]) hba.le
    have h2 : 0 ≤ (t - a) / (b - a) := div_nonneg (by linarith [ht.1]) hba.le
    calc ‖_ + _‖ ≤ ‖-((((b - t) / (b - a) : ℝ) : ℂ) * _)‖ + ‖-((((t - a) / (b - a) : ℝ) : ℂ) * _)‖ :=
          norm_add_le _ _
      _ = (b - t) / (b - a) * ‖∫ u in a..t, (((u - a : ℝ) : ℂ)) * deriv (deriv g) u‖ +
          (t - a) / (b - a) * ‖∫ u in t..b, (((b - u : ℝ) : ℂ)) * deriv (deriv g) u‖ := by
          rw [norm_neg, norm_neg, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
            Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg h1, abs_of_nonneg h2]
      _ ≤ (b - t) / (b - a) * (M₂ * (t - a) ^ 2 / 2) +
          (t - a) / (b - a) * (M₂ * (b - t) ^ 2 / 2) :=
          add_le_add (mul_le_mul_of_nonneg_left hI1 h1) (mul_le_mul_of_nonneg_left hI2 h2)
      _ = M₂ * ((t - a) * (b - t)) / 2 := by field_simp [hba.ne']; ring
      _ ≤ M₂ * ((b - a) ^ 2 / 4) / 2 := by
          have hq : (t - a) * (b - t) ≤ (b - a) ^ 2 / 4 := by nlinarith
          have := mul_le_mul_of_nonneg_left hq hM2
          linarith
      _ = M₂ * (b - a) ^ 2 / 8 := by ring
  calc ‖g t‖ = ‖L t + φ t‖ := by simp only [φ, add_sub_cancel]
    _ ≤ ‖L t‖ + ‖φ t‖ := norm_add_le _ _
    _ ≤ max ‖g a‖ ‖g b‖ + M₂ * (b - a) ^ 2 / 8 := add_le_add hL_norm hφ_norm

/-! ## Part 3: Character classification mod 13 -/

lemma thirteen_units_powers_t334 (a : ZMod 13) (ha : a ≠ 0) :
    ∃ j : Fin 12, a = (2 : ZMod 13) ^ (j : ℕ) := by
  have h : ∀ a : ZMod 13, a ≠ 0 → ∃ j : Fin 12, a = (2 : ZMod 13) ^ (j : ℕ) := by decide
  exact h a ha

lemma thirteen_primitive_generator_exp_t334 (χ : DirichletCharacter ℂ 13)
    (hχ : χ.IsPrimitive) :
    ∃ j : Fin 12, 0 < (j : ℕ) ∧ χ 2 = ((Real.sqrt 3 : ℂ) / 2 + Complex.I / 2) ^ (j : ℕ) := by
  have hroot : χ 2 ^ 12 = 1 := by
    have h := map_pow χ (2 : ZMod 13) 12
    rw [show (2 : ZMod 13) ^ 12 = 1 by decide, map_one] at h
    exact h.symm
  obtain ⟨j, hj, he⟩ := (Complex.isPrimitiveRoot_exp 12 (by decide)).eq_pow_of_pow_eq_one hroot
  have hj0 : j ≠ 0 := by
    intro hz
    rw [hz, pow_zero] at he
    have hne : χ ≠ 1 := by
      intro h; have hc : χ.conductor = 1 := by rw [h, DirichletCharacter.conductor_one]
      have hp : χ.conductor = 13 := hχ; omega
    have : Nontrivial (ZMod 13) := ⟨⟨0, 1, by decide⟩⟩
    apply hne
    ext a
    obtain ⟨m, hm⟩ := thirteen_units_powers_t334 (a : ZMod 13) (Units.ne_zero a)
    rw [hm, map_pow, map_pow, ← he, MulChar.one_apply (show IsUnit (2 : ZMod 13) from
      ⟨⟨2, 7, by decide, by decide⟩, rfl⟩)]
  have hrad : Complex.exp (2 * Real.pi * Complex.I / 12) =
      (Real.sqrt 3 : ℂ) / 2 + Complex.I / 2 := by
    have h1 : (2 * Real.pi * Complex.I / 12 : ℂ) = ((Real.pi / 6 : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    rw [h1, Complex.exp_ofReal_mul_I, Real.cos_pi_div_six, Real.sin_pi_div_six]
    push_cast; ring
  exact ⟨⟨j, hj⟩, Nat.pos_of_ne_zero hj0, by rw [← hrad]; exact he.symm⟩

end LeanLab.HelfgottMajor.ThirteenLDisk_t334
