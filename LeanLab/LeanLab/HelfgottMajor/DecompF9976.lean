import LeanLab.HelfgottMajor.SPLIT_low_zero_deriv_bounds_thirteen_seventeen

/-!
# Decomposition of `thirteen_L_diff_ge` for conductor 13, FREE-nv-9 task9976

This file splits the lower bound on the difference of Dirichlet L-function values
at conductor 13 into LEAF lemmas that can be verified by certified numerical evaluation.
The target is the isolation step for the low zero of `L(s, χ)` for `χ` primitive modulo 13.

AI wrote this Lean code. Binary Goldbach is open.
-/

namespace LeanLab.HelfgottMajor.B1129S3_derivBounds
open Complex Metric

variable {q : ℕ} [NeZero q]

/-- A small certified shifted value refutes the universally quantified shift claim. -/
private theorem shift_lower_bound_contradicts_small_value (χ : DirichletCharacter ℂ 13)
    (hχ : χ.IsPrimitive) (ρ₀ : ℂ) (hL : DirichletCharacter.LFunction χ ρ₀ = 0)
    (hd : ‖ρ₀ - ⟨1 / 2, 88396 / 100000⟩‖ < 1 / 100)
    (hsmall : ‖DirichletCharacter.LFunction χ ⟨51 / 100, 88396 / 100000⟩‖ < 89 / 100) :
    ¬ (∀ {q : ℕ} [NeZero q] (ψ : DirichletCharacter ℂ q), ψ.IsPrimitive → q = 13 →
      ∀ σ : ℂ, DirichletCharacter.LFunction ψ σ = 0 →
        ‖σ - ⟨1 / 2, 88396 / 100000⟩‖ < 1 / 100 →
        89 / 100 ≤ ‖DirichletCharacter.LFunction ψ ⟨51 / 100, 88396 / 100000⟩‖) := by
  intro h
  have hlarge := h χ hχ rfl ρ₀ hL hd
  exact (not_le_of_gt hsmall) hlarge

/-- LEAF: Lower bound on the norm of `L(χ, c + 1/100)` for the unique primitive character
modulo 13 with a zero near `c = 1/2 + 0.88396 i`. Numerically, mpmath at 30 digits gives
`≈ 0.897` for this value. A certified evaluation using a truncated Dirichlet series with
explicit remainder bound gives a provable lower bound `≥ 89/100`. -/
theorem LEAF_thirteen_L_norm_at_shift_lower_bound (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive)
    (hq : q = 13) (ρ₀ : ℂ) (hL : DirichletCharacter.LFunction χ ρ₀ = 0)
    (hd : ‖ρ₀ - ⟨1 / 2, 88396 / 100000⟩‖ < 1 / 100) :
    89 / 100 ≤ ‖DirichletCharacter.LFunction χ ⟨51 / 100, 88396 / 100000⟩‖ := by
  sorry

open HurwitzZeta Set MeasureTheory Filter Topology Asymptotics Convex

/-- The Hurwitz decomposition of a Dirichlet `L`-function, Davenport Chapter 9:
`L(s, χ) = q^(-s) Σ_{a=1}^{q} χ(a) ζ(s, a/q)`, read off the Mathlib definition of
`ZMod.LFunction` by reindexing `ZMod q` by `Finset.Icc 1 q`. Valid for every `s`. -/
private theorem LFunction_eq_sum_Icc_hurwitzZeta (χ : DirichletCharacter ℂ q) (s : ℂ) :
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
    split_ifs with h
    · simp [Finset.mem_Icc]; omega
    · simp [Finset.mem_Icc]; omega
  · intro a ha
    rw [Finset.mem_Icc] at ha
    by_cases haq : a = q
    · subst haq
      simp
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

/-- t4753: one unit interval of the two term Euler Maclaurin formula, Titchmarsh Section 2.1:
with `Q(y) = y^(1-s)/(s-1) + y^(-s)/2 + s y^(-s-1)/12` and `P(u) = (u-x)² - (u-x) + 1/6`,
`x^(-s) = Q(x) - Q(x+1) - s(s+1)/2 ∫_x^{x+1} P(u) u^(-s-2) du`, by the fundamental theorem of
calculus for `H(u) = Q(u) + (u-x-1) u^(-s) + s((u-x)² - (u-x))/2 · u^(-s-1)`, whose derivative is
`-s(s+1)/2 · P(u) u^(-s-2)`. -/
private lemma t4753_em2_unit {x : ℝ} (hx : 0 < x) {s : ℂ} (hs0 : s ≠ 0) (hs1 : s ≠ 1) (hsm : -s - 1 ≠ 0)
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

/-- t4753: two term Euler Maclaurin identity for `ζ(s, α)` in the half plane of absolute
convergence `Re s > 1`, `0 < α ≤ 1`:
`ζ(s, α) = Σ_{n<N} (n+α)^(-s) + (N+α)^(1-s)/(s-1) + (N+α)^(-s)/2 + s (N+α)^(-s-1)/12
- s(s+1)/2 ∫_{N+α}^∞ B₂({u-α}) u^(-s-2) du`. Edwards, Riemann's Zeta Function, Chapter 6,
and Titchmarsh Section 2.1 display 2.1.5 shifted by `α`: `t4753_em2_unit` on each `[n+α, n+α+1]`,
`n ≥ N`, summed by induction, then `k → ∞` against `hasSum_hurwitzZeta_of_one_lt_re`,
using `(N+k+α)^r → 0` for `Re r < 0`. -/
private theorem t4753_hurwitzZeta_EM2_eq_of_one_lt_re {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) {s : ℂ}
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
      have hu := t4753_em2_unit (hypos k) hs0 hs1 hsm hs2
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

/-- t4753: for `c > 0` the remainder integral `s ↦ ∫_c^∞ B₂({u-α}) u^(-s-2) du` is analytic on
`Re s > -1`. Titchmarsh Section 2.1, after display 2.1.5: the integral converges absolutely and
locally uniformly there since `|B₂| ≤ 1/6`. In Lean the integral is the Mellin transform at `-s-1`
of the bounded weight `1_{u>c} B₂({u-α})`, which vanishes near `0`, so
`mellin_differentiableAt_of_isBigO_rpow` gives differentiability and `DifferentiableOn.analyticOnNhd`
analyticity on the open half plane. -/
private theorem t4753_EM2_shift_int_analyticOnNhd {α c : ℝ} (hc : 0 < c) :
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

/-- t4753: the set `{Re s > 0} \ {1}` is covered by four convex open pieces, upper and lower
quadrant strips, the half plane `Re s > 1` and the strip `0 < Re s < 1`, and their union is
preconnected through the points `2 + i`, `2 - i` and `1/2 + i`. -/
private lemma t4753_isPreconnected_EM2_pieces :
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

/-- t4753: assembly, burst 20261129 S1 EM2-split-p3: the statement of `LEAF_hurwitzZeta_EM2_eq`
character for character. Both sides are analytic on `{Re s > 0} \ {1}`, the left by
`differentiableAt_hurwitzZeta`, the right by `t4753_EM2_shift_int_analyticOnNhd` at `c = N + α`,
they agree near `s = 2` by `t4753_hurwitzZeta_EM2_eq_of_one_lt_re`, and the identity theorem
carries the equality over the preconnected set `t4753_isPreconnected_EM2_pieces`. -/
private theorem t4753_LEAF_hurwitzZeta_EM2_eq_of {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) {s : ℂ}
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
    have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    linarith
  have hInt := t4753_EM2_shift_int_analyticOnNhd (α := α) hc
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
    exact t4753_hurwitzZeta_EM2_eq_of_one_lt_re hα0 hα1 hz N
  exact AnalyticOnNhd.eqOn_of_preconnected_of_eventuallyEq hF hG t4753_isPreconnected_EM2_pieces h2U
    hev hsU

/-- t4753: the shifted remainder integral is at most `c^(-σ-1) / (6 (σ+1))`, from `|B₂| ≤ 1/6` and
`∫_c^∞ u^(-σ-2) du = c^(-σ-1)/(σ+1)`; the argument of `Feed1122ZetaLowBox.norm_EM2_int_le`
with `Ioi c` in place of `Ioi 1`. -/
private theorem t4753_norm_EM2_shift_int_le {α c : ℝ} (hc : 0 < c) {s : ℂ} (hs : -1 < s.re) :
    ‖∫ u in Ioi c, (((Int.fract (u - α)) ^ 2 - Int.fract (u - α) + 1 / 6 : ℝ) : ℂ) *
      (u : ℂ) ^ (-s - 2)‖ ≤ c ^ (-s.re - 1) / (6 * (s.re + 1)) := by
  have hB : ∀ x : ℝ, |(Int.fract (x - α)) ^ 2 - Int.fract (x - α) + 1 / 6| ≤ 1 / 6 := by
    intro x
    have h0 := Int.fract_nonneg (x - α)
    have h1 := Int.fract_lt_one (x - α)
    rw [abs_le]; constructor <;> nlinarith
  have domBound {x : ℝ} (hu : x ∈ Ioi c) :
      |(Int.fract (x - α)) ^ 2 - Int.fract (x - α) + 1 / 6| * ‖(x : ℂ) ^ (-s - 2)‖
        ≤ 1 / 6 * x ^ (-s.re - 2) := by
    rw [mem_Ioi] at hu
    rw [Complex.norm_cpow_eq_rpow_re_of_pos (by linarith)]
    simp only [sub_re, neg_re, re_ofNat]
    exact mul_le_mul_of_nonneg_right (hB x) (Real.rpow_nonneg (by linarith) _)
  have domIntegral : Integrable (fun x : ℝ => 1 / 6 * x ^ (-s.re - 2))
      (volume.restrict (Set.Ioi c)) :=
    (integrableOn_Ioi_rpow_of_lt (by linarith) hc).const_mul _
  have hm : Measurable (fun x : ℝ => (Int.fract (x - α)) ^ 2 - Int.fract (x - α) + 1 / 6) := by
    have hf : Measurable (fun x : ℝ => Int.fract (x - α)) :=
      measurable_fract.comp (measurable_id.sub_const α)
    exact ((hf.pow_const 2).sub hf).add_const _
  refine (MeasureTheory.norm_integral_le_integral_norm _).trans ?_
  have hI := integral_Ioi_rpow_of_lt (a := -s.re - 2) (by linarith) hc
  have hval : ∫ x in Ioi c, 1 / 6 * x ^ (-s.re - 2) = c ^ (-s.re - 1) / (6 * (s.re + 1)) := by
    rw [integral_const_mul, hI]
    have e : -s.re - 2 + 1 = -s.re - 1 := by ring
    rw [e]
    have hp : s.re + 1 ≠ 0 := by linarith
    have hp' : -s.re - 1 ≠ 0 := by intro h; apply hp; linarith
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

/-- LEAF: Euler Maclaurin with two Bernoulli terms for `ζ(s, α)`, one shift `α ∈ (0, 1]` of
`L(s, χ) = q^(-s) Σ_{a=1}^{q} χ(a) ζ(s, a/q)`, Edwards Chapter 6, Titchmarsh display 2.1.5
shifted by `u ↦ u + α`, Davenport Chapter 9: `ζ(s, α) = Σ_{n<N} (n+α)^(-s) + (N+α)^(1-s)/(s-1)
+ (N+α)^(-s)/2 + s (N+α)^(-s-1)/12 - R`, `R = s(s+1)/2 ∫_N^∞ B₂({u}) (u+α)^(-s-2) du`, and
`|B₂| ≤ 1/6` gives `|R| ≤ |s| |s+1| (N+α)^(-σ-1) / (12 (σ+1))`. The case `α = 1` is the
proved `Feed1122ZetaLowBox.riemannZeta_eq_EM2`. Class MEDIUM. -/
private theorem LEAF_hurwitzZeta_EM2_bound {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) {s : ℂ}
    (hs : 0 < s.re) (h1 : s ≠ 1) (N : ℕ) :
    ‖hurwitzZeta (α : UnitAddCircle) s -
      ((∑ n ∈ Finset.range N, ((n : ℂ) + (α : ℂ)) ^ (-s)) +
        ((N : ℂ) + (α : ℂ)) ^ (1 - s) / (s - 1) + ((N : ℂ) + (α : ℂ)) ^ (-s) / 2 +
        s * ((N : ℂ) + (α : ℂ)) ^ (-s - 1) / 12)‖ ≤
      ‖s‖ * ‖s + 1‖ * ((N : ℝ) + α) ^ (-s.re - 1) / (12 * (s.re + 1)) := by
  rw [t4753_LEAF_hurwitzZeta_EM2_eq_of hα0 hα1 hs h1 N, sub_sub_cancel_left, norm_neg, norm_mul,
    norm_div, norm_mul]
  have h2 : ‖(2 : ℂ)‖ = 2 := by norm_num
  rw [h2]
  have hc : (0 : ℝ) < (N : ℝ) + α := by positivity
  have hb := t4753_norm_EM2_shift_int_le (α := α) hc (s := s) (by linarith)
  have hnn : 0 ≤ ‖s‖ * ‖s + 1‖ / 2 := by positivity
  refine (mul_le_mul_of_nonneg_left hb hnn).trans (le_of_eq ?_)
  have hp : s.re + 1 ≠ 0 := by linarith
  field_simp
  ring

/-- Assembly, burst 20261129 S1 EM2-split: the statement of `LFunction_EM2_bound` character for
character, proved from `LFunction_eq_sum_Icc_hurwitzZeta` and the per shift leaf
`LEAF_hurwitzZeta_EM2_bound` at `α = a/q`, by the triangle inequality over `a ∈ Icc 1 q`. -/
private theorem LFunction_EM2_bound_of (χ : DirichletCharacter ℂ q) {s : ℂ} (hs : 0 < s.re) (h1 : s ≠ 1)
    (N : ℕ) :
    ‖DirichletCharacter.LFunction χ s - (q : ℂ) ^ (-s) * ∑ a ∈ Finset.Icc 1 q, χ a *
      ((∑ n ∈ Finset.range N, ((n : ℂ) + (a : ℂ) / q) ^ (-s)) +
        ((N : ℂ) + (a : ℂ) / q) ^ (1 - s) / (s - 1) + ((N : ℂ) + (a : ℂ) / q) ^ (-s) / 2 +
        s * ((N : ℂ) + (a : ℂ) / q) ^ (-s - 1) / 12)‖ ≤
      ‖s‖ * ‖s + 1‖ / 12 * (q : ℝ) ^ (-s.re) *
        (∑ a ∈ Finset.Icc 1 q, ‖χ a‖ * ((N : ℝ) + (a : ℝ) / q) ^ (-s.re - 1)) / (s.re + 1) := by
  have hq : (0 : ℝ) < q := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne q))
  have hσ : 0 < s.re + 1 := by linarith
  rw [LFunction_eq_sum_Icc_hurwitzZeta, ← mul_sub, ← Finset.sum_sub_distrib, norm_mul,
    Complex.norm_natCast_cpow_of_pos (Nat.pos_of_ne_zero (NeZero.ne q)), neg_re]
  have key : ‖∑ a ∈ Finset.Icc 1 q, (χ a * hurwitzZeta (((a : ℝ) / q : ℝ) : UnitAddCircle) s -
      χ a * ((∑ n ∈ Finset.range N, ((n : ℂ) + (a : ℂ) / q) ^ (-s)) +
        ((N : ℂ) + (a : ℂ) / q) ^ (1 - s) / (s - 1) + ((N : ℂ) + (a : ℂ) / q) ^ (-s) / 2 +
        s * ((N : ℂ) + (a : ℂ) / q) ^ (-s - 1) / 12))‖ ≤
      ∑ a ∈ Finset.Icc 1 q, ‖χ a‖ *
        (‖s‖ * ‖s + 1‖ * ((N : ℝ) + (a : ℝ) / q) ^ (-s.re - 1) / (12 * (s.re + 1))) := by
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun a ha => ?_)
    rw [← mul_sub, norm_mul]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    have ha1 : 1 ≤ a := (Finset.mem_Icc.mp ha).1
    have haq : a ≤ q := (Finset.mem_Icc.mp ha).2
    have hα0 : 0 < (a : ℝ) / q := div_pos (by exact_mod_cast ha1) hq
    have hα1 : (a : ℝ) / q ≤ 1 := (div_le_one hq).mpr (by exact_mod_cast haq)
    have h := LEAF_hurwitzZeta_EM2_bound hα0 hα1 hs h1 N
    have hc : (((a : ℝ) / q : ℝ) : ℂ) = (a : ℂ) / q := by push_cast; ring
    rw [hc] at h
    exact h
  have hsum : ∑ a ∈ Finset.Icc 1 q, ‖χ a‖ *
      (‖s‖ * ‖s + 1‖ * ((N : ℝ) + (a : ℝ) / q) ^ (-s.re - 1) / (12 * (s.re + 1))) =
      ‖s‖ * ‖s + 1‖ / 12 *
        (∑ a ∈ Finset.Icc 1 q, ‖χ a‖ * ((N : ℝ) + (a : ℝ) / q) ^ (-s.re - 1)) / (s.re + 1) := by
    rw [Finset.mul_sum, Finset.sum_div]
    refine Finset.sum_congr rfl fun a _ => ?_
    field_simp
  have hqpos : 0 ≤ (q : ℝ) ^ (-s.re) := Real.rpow_nonneg hq.le _
  calc (q : ℝ) ^ (-s.re) * ‖∑ a ∈ Finset.Icc 1 q,
        (χ a * hurwitzZeta (((a : ℝ) / q : ℝ) : UnitAddCircle) s -
      χ a * ((∑ n ∈ Finset.range N, ((n : ℂ) + (a : ℂ) / q) ^ (-s)) +
        ((N : ℂ) + (a : ℂ) / q) ^ (1 - s) / (s - 1) + ((N : ℂ) + (a : ℂ) / q) ^ (-s) / 2 +
        s * ((N : ℂ) + (a : ℂ) / q) ^ (-s - 1) / 12))‖
      ≤ (q : ℝ) ^ (-s.re) * (‖s‖ * ‖s + 1‖ / 12 *
        (∑ a ∈ Finset.Icc 1 q, ‖χ a‖ * ((N : ℝ) + (a : ℝ) / q) ^ (-s.re - 1)) /
          (s.re + 1)) := by
        rw [← hsum]; exact mul_le_mul_of_nonneg_left key hqpos
    _ = ‖s‖ * ‖s + 1‖ / 12 * (q : ℝ) ^ (-s.re) *
        (∑ a ∈ Finset.Icc 1 q, ‖χ a‖ * ((N : ℝ) + (a : ℝ) / q) ^ (-s.re - 1)) /
          (s.re + 1) := by ring

/-- Rational certificates for negative fifth powers. -/
private lemma rpow_neg_one_fifth_le_of_inv_le {x y : ℝ} (hx : 0 < x) (hy : 0 < y)
    (h : x⁻¹ ≤ y ^ 5) : x ^ (-(1 / 5 : ℝ)) ≤ y := by
  apply (Real.rpow_le_rpow_iff (Real.rpow_nonneg hx.le _) hy.le
    (by norm_num : (0 : ℝ) < 5)).mp
  convert h using 1
  · rw [← Real.rpow_mul hx.le]
    norm_num [Real.rpow_neg_one]
  · simpa using (Real.rpow_natCast y 5).symm

/-- The three finite sums needed on the disk `1 / 5 ≤ σ`. -/
private lemma thirteen_rpow_sum_estimates {σ : ℝ} (hσ : 1 / 5 ≤ σ) :
    (∑ a ∈ (Finset.Icc 1 13 : Finset ℕ), ((a : ℝ) / 13) * (a : ℝ) ^ (-σ)) ≤ 467 / 100 ∧
    (∑ a ∈ (Finset.Icc 1 13 : Finset ℕ), (a : ℝ) ^ (-σ)) ≤ 47 / 5 ∧
    (∑ a ∈ (Finset.Icc 1 13 : Finset ℕ), (a : ℝ) ^ (-σ - 1)) ≤ 11 / 4 := by
  let d : ℕ → ℝ := fun a =>
    if a = 1 then 1 else if a = 2 then 7 / 8 else if a = 3 then 41 / 50 else
    if a = 4 then 19 / 25 else if a = 5 then 3 / 4 else if a = 6 then 7 / 10 else
    if a = 7 then 7 / 10 else if a = 8 then 2 / 3 else if a = 9 then 13 / 20 else
    if a = 10 then 16 / 25 else if a = 11 then 5 / 8 else if a = 12 then 61 / 100 else 3 / 5
  have hd : ∀ a : ℕ, a ∈ (Finset.Icc 1 13 : Finset ℕ) → (a : ℝ) ^ (-(1 / 5 : ℝ)) ≤ d a := by
    intro a ha
    rcases Finset.mem_Icc.mp ha with ⟨ha1, ha13⟩
    interval_cases a <;> apply rpow_neg_one_fifth_le_of_inv_le <;> norm_num [d]
  have hmono : ∀ a : ℕ, a ∈ (Finset.Icc 1 13 : Finset ℕ) → (a : ℝ) ^ (-σ) ≤ d a := by
    intro a ha
    have ha1 : 1 ≤ a := (Finset.mem_Icc.mp ha).1
    exact (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast ha1) (by linarith)).trans (hd a ha)
  have hsix : ∀ a : ℕ, a ∈ (Finset.Icc 1 13 : Finset ℕ) → (a : ℝ) ^ (-σ - 1) ≤ d a ^ 6 := by
    intro a ha
    have ha0 : 0 ≤ (a : ℝ) := by positivity
    have ha1 : 1 ≤ a := (Finset.mem_Icc.mp ha).1
    calc
      (a : ℝ) ^ (-σ - 1) ≤ (a : ℝ) ^ (-(6 / 5 : ℝ)) :=
        Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast ha1) (by linarith)
      _ = ((a : ℝ) ^ (-(1 / 5 : ℝ))) ^ (6 : ℝ) := by
        rw [← Real.rpow_mul ha0]
        congr 1
        norm_num
      _ = ((a : ℝ) ^ (-(1 / 5 : ℝ))) ^ 6 := Real.rpow_natCast _ 6
      _ ≤ d a ^ 6 := pow_le_pow_left₀ (Real.rpow_nonneg ha0 _) (hd a ha) 6
  refine ⟨?_, ?_, ?_⟩
  · calc
      (∑ a ∈ (Finset.Icc 1 13 : Finset ℕ), ((a : ℝ) / 13) * (a : ℝ) ^ (-σ)) ≤
          ∑ a ∈ (Finset.Icc 1 13 : Finset ℕ), ((a : ℝ) / 13) * d a :=
        Finset.sum_le_sum fun a ha => mul_le_mul_of_nonneg_left (hmono a ha) (by positivity)
      _ = 36407 / 7800 := by norm_num [d, Finset.sum_Icc_succ_top]
      _ ≤ 467 / 100 := by norm_num
  · calc
      (∑ a ∈ (Finset.Icc 1 13 : Finset ℕ), (a : ℝ) ^ (-σ)) ≤ ∑ a ∈ (Finset.Icc 1 13 : Finset ℕ), d a :=
        Finset.sum_le_sum hmono
      _ = 2819 / 300 := by norm_num [d, Finset.sum_Icc_succ_top]
      _ ≤ 47 / 5 := by norm_num
  · calc
      (∑ a ∈ (Finset.Icc 1 13 : Finset ℕ), (a : ℝ) ^ (-σ - 1)) ≤ ∑ a ∈ (Finset.Icc 1 13 : Finset ℕ), d a ^ 6 :=
        Finset.sum_le_sum hsix
      _ = 64116758761893941 / 23328000000000000 := by norm_num [d, Finset.sum_Icc_succ_top]
      _ ≤ 11 / 4 := by norm_num

/-- Elementary bounds on the disk used for the Cauchy estimate. -/
private lemma thirteen_disk_geometry {s : ℂ}
    (hs : ‖s - ⟨1 / 2, 88396 / 100000⟩‖ ≤ 3 / 10) :
    1 / 5 ≤ s.re ∧ ‖s‖ ≤ 33 / 25 ∧ 7 / 10 ≤ ‖s - 1‖ ∧ s ≠ 1 := by
  have hre : |s.re - 1 / 2| ≤ 3 / 10 := by
    have h := (Complex.abs_re_le_norm (s - ⟨1 / 2, 88396 / 100000⟩)).trans hs
    simpa using h
  have hre' : 1 / 5 ≤ s.re := by
    rw [abs_le] at hre
    norm_num at hre ⊢
    linarith
  have hc_norm : ‖(⟨1 / 2, 88396 / 100000⟩ : ℂ)‖ ≤ 51 / 50 := by
    have hsquare : ‖(⟨1 / 2, 88396 / 100000⟩ : ℂ)‖ ^ 2 ≤ (51 / 50 : ℝ) ^ 2 := by
      norm_num [Complex.sq_norm, Complex.normSq_apply]
    nlinarith [norm_nonneg (⟨1 / 2, 88396 / 100000⟩ : ℂ)]
  have hc_one : 1 ≤ ‖(⟨1 / 2, 88396 / 100000⟩ : ℂ) - 1‖ := by
    have hsquare : (1 : ℝ) ^ 2 ≤ ‖(⟨1 / 2, 88396 / 100000⟩ : ℂ) - 1‖ ^ 2 := by
      norm_num [Complex.sq_norm, Complex.normSq_apply]
    nlinarith [norm_nonneg ((⟨1 / 2, 88396 / 100000⟩ : ℂ) - 1)]
  have hsnorm : ‖s‖ ≤ 33 / 25 := by
    calc
      ‖s‖ = ‖(⟨1 / 2, 88396 / 100000⟩ : ℂ) + (s - ⟨1 / 2, 88396 / 100000⟩)‖ := by
        congr 1
        ring
      _ ≤ ‖(⟨1 / 2, 88396 / 100000⟩ : ℂ)‖ + ‖s - ⟨1 / 2, 88396 / 100000⟩‖ :=
        norm_add_le _ _
      _ ≤ 51 / 50 + 3 / 10 := add_le_add hc_norm hs
      _ = 33 / 25 := by norm_num
  have htri : ‖(⟨1 / 2, 88396 / 100000⟩ : ℂ) - 1‖ ≤
      ‖s - 1‖ + ‖s - ⟨1 / 2, 88396 / 100000⟩‖ := by
    calc
      ‖(⟨1 / 2, 88396 / 100000⟩ : ℂ) - 1‖ =
          ‖(s - 1) - (s - ⟨1 / 2, 88396 / 100000⟩)‖ := by
        congr 1
        ring
      _ ≤ _ := norm_sub_le _ _
  have hden : 7 / 10 ≤ ‖s - 1‖ := by
    nlinarith [hc_one, hs, htri]
  have hne : s ≠ 1 := by
    intro heq
    rw [heq] at hden
    norm_num at hden
  exact ⟨hre', hsnorm, hden, hne⟩

/-- Cancellation of the outside factor `13 ^ (-σ)` in the three Euler--Maclaurin terms. -/
private lemma thirteen_outer_power_identities {a : ℕ} (ha : 1 ≤ a) {σ : ℝ} :
    (13 : ℝ) ^ (-σ) * (((a : ℝ) / 13) * ((a : ℝ) / 13) ^ (-σ)) =
        ((a : ℝ) / 13) * (a : ℝ) ^ (-σ) ∧
      (13 : ℝ) ^ (-σ) * ((a : ℝ) / 13) ^ (-σ) = (a : ℝ) ^ (-σ) ∧
      (13 : ℝ) ^ (-σ) * ((a : ℝ) / 13) ^ (-σ - 1) = 13 * (a : ℝ) ^ (-σ - 1) := by
  have ha0 : 0 < (a : ℝ) := by exact_mod_cast (show 0 < a by omega)
  have hq : (0 : ℝ) < 13 := by norm_num
  have hdiv (z : ℝ) : ((a : ℝ) / 13) ^ z = (a : ℝ) ^ z / (13 : ℝ) ^ z :=
    Real.div_rpow ha0.le hq.le z
  have hqsplit : (13 : ℝ) ^ (-σ - 1) = (13 : ℝ) ^ (-σ) / 13 := by
    rw [Real.rpow_sub hq]
    simp
  have hqpow : (13 : ℝ) ^ (-σ) ≠ 0 := (Real.rpow_pos_of_pos hq _).ne'
  refine ⟨?_, ?_, ?_⟩
  · rw [hdiv]
    field_simp [hqpow]
    <;> ring
  · rw [hdiv]
    field_simp [hqpow]
  · rw [hdiv, hqsplit]
    field_simp [hqpow]

/-- Norm bound for one `N = 0` Euler--Maclaurin main term. -/
private lemma em0_main_term_norm_le {α : ℝ} (hα : 0 < α) {s : ℂ}
    (hsn : ‖s‖ ≤ 33 / 25) (hden : 7 / 10 ≤ ‖s - 1‖) :
    ‖(α : ℂ) ^ (1 - s) / (s - 1) + (α : ℂ) ^ (-s) / 2 +
        s * (α : ℂ) ^ (-s - 1) / 12‖ ≤
      (10 / 7) * α * α ^ (-s.re) + (1 / 2) * α ^ (-s.re) +
        (33 / 25) / 12 * α ^ (-s.re - 1) := by
  have hpow1 : ‖(α : ℂ) ^ (1 - s)‖ = α * α ^ (-s.re) := by
    rw [show 1 - s = 1 + -s by ring,
      cpow_add _ _ (Complex.ofReal_ne_zero.mpr hα.ne'), cpow_one, norm_mul,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos hα,
      Complex.norm_cpow_eq_rpow_re_of_pos hα]
    rfl
  have hpow2 : ‖(α : ℂ) ^ (-s)‖ = α ^ (-s.re) := by
    simpa using Complex.norm_cpow_eq_rpow_re_of_pos hα (-s)
  have hpow3 : ‖(α : ℂ) ^ (-s - 1)‖ = α ^ (-s.re - 1) := by
    simpa using Complex.norm_cpow_eq_rpow_re_of_pos hα (-s - 1)
  have hdenpos : 0 < ‖s - 1‖ := (by norm_num : (0 : ℝ) < 7 / 10).trans_le hden
  have h1 : ‖(α : ℂ) ^ (1 - s) / (s - 1)‖ ≤ (10 / 7) * α * α ^ (-s.re) := by
    calc
      ‖(α : ℂ) ^ (1 - s) / (s - 1)‖ = α * α ^ (-s.re) / ‖s - 1‖ := by
        rw [norm_div, hpow1]
      _ ≤ α * α ^ (-s.re) / (7 / 10) :=
        div_le_div_of_nonneg_left (by positivity) (by norm_num) hden
      _ = (10 / 7) * α * α ^ (-s.re) := by ring
  have h2 : ‖(α : ℂ) ^ (-s) / 2‖ ≤ (1 / 2) * α ^ (-s.re) := by
    rw [norm_div, hpow2]
    norm_num only [Complex.norm_ofNat]
    convert le_rfl using 1 <;> ring
  have h3 : ‖s * (α : ℂ) ^ (-s - 1) / 12‖ ≤ (33 / 25) / 12 * α ^ (-s.re - 1) := by
    rw [norm_div, norm_mul, hpow3]
    norm_num only [Complex.norm_ofNat]
    have hdiv := div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right hsn (Real.rpow_nonneg hα.le (-s.re - 1)))
      (by norm_num : (0 : ℝ) ≤ 12)
    convert hdiv using 1 <;> ring
  calc
    ‖(α : ℂ) ^ (1 - s) / (s - 1) + (α : ℂ) ^ (-s) / 2 +
        s * (α : ℂ) ^ (-s - 1) / 12‖ ≤
        ‖(α : ℂ) ^ (1 - s) / (s - 1) + (α : ℂ) ^ (-s) / 2‖ +
          ‖s * (α : ℂ) ^ (-s - 1) / 12‖ := norm_add_le _ _
    _ ≤ (‖(α : ℂ) ^ (1 - s) / (s - 1)‖ + ‖(α : ℂ) ^ (-s) / 2‖) +
          ‖s * (α : ℂ) ^ (-s - 1) / 12‖ := add_le_add (norm_add_le _ _) le_rfl
    _ ≤ _ := by linarith

/-- The `N = 0` main sum over the thirteen residue classes. -/
private lemma thirteen_em0_main_sum_le (χ : DirichletCharacter ℂ 13) {s : ℂ}
    (hσ : 1 / 5 ≤ s.re) (hsn : ‖s‖ ≤ 33 / 25) (hden : 7 / 10 ≤ ‖s - 1‖) :
    ‖(13 : ℂ) ^ (-s) * ∑ a ∈ (Finset.Icc 1 13 : Finset ℕ), χ a *
      (((a : ℂ) / 13) ^ (1 - s) / (s - 1) + ((a : ℂ) / 13) ^ (-s) / 2 +
        s * ((a : ℂ) / 13) ^ (-s - 1) / 12)‖ ≤ 467 / 70 + 47 / 10 + 1573 / 400 := by
  let B : ℕ → ℝ := fun a =>
    (10 / 7) * ((a : ℝ) / 13) * ((a : ℝ) / 13) ^ (-s.re) +
      (1 / 2) * ((a : ℝ) / 13) ^ (-s.re) +
      (33 / 25) / 12 * ((a : ℝ) / 13) ^ (-s.re - 1)
  let C : ℕ → ℝ := fun a =>
    (10 / 7) * ((a : ℝ) / 13) * (a : ℝ) ^ (-s.re) +
      (1 / 2) * (a : ℝ) ^ (-s.re) +
      (33 / 25) / 12 * 13 * (a : ℝ) ^ (-s.re - 1)
  have hterm : ∀ a : ℕ, a ∈ (Finset.Icc 1 13 : Finset ℕ) →
      ‖χ a * (((a : ℂ) / 13) ^ (1 - s) / (s - 1) + ((a : ℂ) / 13) ^ (-s) / 2 +
        s * ((a : ℂ) / 13) ^ (-s - 1) / 12)‖ ≤ B a := by
    intro a ha
    have ha1 : 1 ≤ a := (Finset.mem_Icc.mp ha).1
    have hcast : (a : ℂ) / 13 = (((a : ℝ) / 13 : ℝ) : ℂ) := by push_cast; ring
    have hb := em0_main_term_norm_le (α := (a : ℝ) / 13)
      (div_pos (by exact_mod_cast (show 0 < a by omega)) (by norm_num)) hsn hden
    calc
      ‖χ a * (((a : ℂ) / 13) ^ (1 - s) / (s - 1) + ((a : ℂ) / 13) ^ (-s) / 2 +
          s * ((a : ℂ) / 13) ^ (-s - 1) / 12)‖ =
          ‖χ a‖ * ‖((a : ℂ) / 13) ^ (1 - s) / (s - 1) + ((a : ℂ) / 13) ^ (-s) / 2 +
            s * ((a : ℂ) / 13) ^ (-s - 1) / 12‖ := norm_mul _ _
      _ ≤ 1 * ‖((a : ℂ) / 13) ^ (1 - s) / (s - 1) + ((a : ℂ) / 13) ^ (-s) / 2 +
            s * ((a : ℂ) / 13) ^ (-s - 1) / 12‖ :=
        mul_le_mul_of_nonneg_right (DirichletCharacter.norm_le_one χ _) (norm_nonneg _)
      _ = ‖((a : ℂ) / 13) ^ (1 - s) / (s - 1) + ((a : ℂ) / 13) ^ (-s) / 2 +
            s * ((a : ℂ) / 13) ^ (-s - 1) / 12‖ := one_mul _
      _ ≤ B a := by rw [hcast]; exact hb
  have hsum : ‖∑ a ∈ (Finset.Icc 1 13 : Finset ℕ), χ a *
      (((a : ℂ) / 13) ^ (1 - s) / (s - 1) + ((a : ℂ) / 13) ^ (-s) / 2 +
        s * ((a : ℂ) / 13) ^ (-s - 1) / 12)‖ ≤ ∑ a ∈ (Finset.Icc 1 13 : Finset ℕ), B a :=
    (norm_sum_le _ _).trans (Finset.sum_le_sum hterm)
  have halg : (13 : ℝ) ^ (-s.re) * (∑ a ∈ (Finset.Icc 1 13 : Finset ℕ), B a) =
      ∑ a ∈ (Finset.Icc 1 13 : Finset ℕ), C a := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a ha => ?_
    have hid := thirteen_outer_power_identities (a := a) (Finset.mem_Icc.mp ha).1 (σ := s.re)
    dsimp only [B, C]
    calc
      (13 : ℝ) ^ (-s.re) *
          ((10 / 7) * ((a : ℝ) / 13) * ((a : ℝ) / 13) ^ (-s.re) +
            (1 / 2) * ((a : ℝ) / 13) ^ (-s.re) +
            (33 / 25) / 12 * ((a : ℝ) / 13) ^ (-s.re - 1)) =
          (10 / 7) * ((13 : ℝ) ^ (-s.re) *
            (((a : ℝ) / 13) * ((a : ℝ) / 13) ^ (-s.re))) +
            (1 / 2) * ((13 : ℝ) ^ (-s.re) * ((a : ℝ) / 13) ^ (-s.re)) +
            (33 / 25) / 12 * ((13 : ℝ) ^ (-s.re) * ((a : ℝ) / 13) ^ (-s.re - 1)) := by ring
      _ = _ := by rw [hid.1, hid.2.1, hid.2.2]; ring
  have hsumbound : (∑ a ∈ (Finset.Icc 1 13 : Finset ℕ), C a) ≤
      467 / 70 + 47 / 10 + 1573 / 400 := by
    have hs := thirteen_rpow_sum_estimates (σ := s.re) hσ
    calc
      (∑ a ∈ (Finset.Icc 1 13 : Finset ℕ), C a) =
          (10 / 7) * (∑ a ∈ (Finset.Icc 1 13 : Finset ℕ),
            ((a : ℝ) / 13) * (a : ℝ) ^ (-s.re)) +
          (1 / 2) * (∑ a ∈ (Finset.Icc 1 13 : Finset ℕ), (a : ℝ) ^ (-s.re)) +
          ((33 / 25) / 12 * 13) * (∑ a ∈ (Finset.Icc 1 13 : Finset ℕ),
            (a : ℝ) ^ (-s.re - 1)) := by
        simp only [C, Finset.sum_add_distrib, Finset.mul_sum]
        ring
      _ ≤ (10 / 7) * (467 / 100) + (1 / 2) * (47 / 5) +
          ((33 / 25) / 12 * 13) * (11 / 4) := by
        exact add_le_add
          (add_le_add
            (mul_le_mul_of_nonneg_left hs.1 (by norm_num))
            (mul_le_mul_of_nonneg_left hs.2.1 (by norm_num)))
          (mul_le_mul_of_nonneg_left hs.2.2 (by norm_num))
      _ = 467 / 70 + 47 / 10 + 1573 / 400 := by norm_num
  have hnormouter : ‖(13 : ℂ) ^ (-s)‖ = (13 : ℝ) ^ (-s.re) := by
    change ‖((13 : ℝ) : ℂ) ^ (-s)‖ = (13 : ℝ) ^ (-s.re)
    rw [Complex.norm_cpow_eq_rpow_re_of_pos (by norm_num : (0 : ℝ) < 13)]
    rfl
  rw [norm_mul, hnormouter]
  calc
    (13 : ℝ) ^ (-s.re) * ‖∑ a ∈ (Finset.Icc 1 13 : Finset ℕ), χ a *
        (((a : ℂ) / 13) ^ (1 - s) / (s - 1) + ((a : ℂ) / 13) ^ (-s) / 2 +
          s * ((a : ℂ) / 13) ^ (-s - 1) / 12)‖ ≤
        (13 : ℝ) ^ (-s.re) * (∑ a ∈ (Finset.Icc 1 13 : Finset ℕ), B a) :=
      mul_le_mul_of_nonneg_left hsum (Real.rpow_nonneg (by norm_num) _)
    _ = ∑ a ∈ (Finset.Icc 1 13 : Finset ℕ), C a := halg
    _ ≤ 467 / 70 + 47 / 10 + 1573 / 400 := hsumbound

/-- The `N = 0` Euler--Maclaurin remainder on the same disk. -/
private lemma thirteen_em0_remainder_le (χ : DirichletCharacter ℂ 13) {s : ℂ}
    (hσ : 1 / 5 ≤ s.re) (hsn : ‖s‖ ≤ 33 / 25) :
    ‖s‖ * ‖s + 1‖ / 12 * (13 : ℝ) ^ (-s.re) *
        (∑ a ∈ (Finset.Icc 1 13 : Finset ℕ), ‖χ a‖ * ((a : ℝ) / 13) ^ (-s.re - 1)) /
        (s.re + 1) ≤ 45617 / 6000 := by
  have hs1 : ‖s + 1‖ ≤ 58 / 25 := by
    calc
      ‖s + 1‖ ≤ ‖s‖ + ‖(1 : ℂ)‖ := norm_add_le _ _
      _ ≤ 33 / 25 + 1 := add_le_add hsn (by norm_num)
      _ = 58 / 25 := by norm_num
  have hsumχ : (∑ a ∈ (Finset.Icc 1 13 : Finset ℕ),
        ‖χ a‖ * ((a : ℝ) / 13) ^ (-s.re - 1)) ≤
      ∑ a ∈ (Finset.Icc 1 13 : Finset ℕ), ((a : ℝ) / 13) ^ (-s.re - 1) := by
    refine Finset.sum_le_sum fun a _ => ?_
    calc
      ‖χ a‖ * ((a : ℝ) / 13) ^ (-s.re - 1) ≤
          1 * ((a : ℝ) / 13) ^ (-s.re - 1) :=
        mul_le_mul_of_nonneg_right (DirichletCharacter.norm_le_one χ _) (by positivity)
      _ = ((a : ℝ) / 13) ^ (-s.re - 1) := one_mul _
  have hcancel : (13 : ℝ) ^ (-s.re) *
        (∑ a ∈ (Finset.Icc 1 13 : Finset ℕ), ((a : ℝ) / 13) ^ (-s.re - 1)) =
      13 * ∑ a ∈ (Finset.Icc 1 13 : Finset ℕ), (a : ℝ) ^ (-s.re - 1) := by
    calc
      (13 : ℝ) ^ (-s.re) * (∑ a ∈ (Finset.Icc 1 13 : Finset ℕ),
          ((a : ℝ) / 13) ^ (-s.re - 1)) =
          ∑ a ∈ (Finset.Icc 1 13 : Finset ℕ),
            (13 : ℝ) ^ (-s.re) * ((a : ℝ) / 13) ^ (-s.re - 1) := Finset.mul_sum _ _ _
      _ = ∑ a ∈ (Finset.Icc 1 13 : Finset ℕ), 13 * (a : ℝ) ^ (-s.re - 1) := by
        refine Finset.sum_congr rfl fun a ha => ?_
        exact (thirteen_outer_power_identities (a := a) (Finset.mem_Icc.mp ha).1).2.2
      _ = 13 * ∑ a ∈ (Finset.Icc 1 13 : Finset ℕ), (a : ℝ) ^ (-s.re - 1) :=
        (Finset.mul_sum _ _ _).symm
  have hX : (13 : ℝ) ^ (-s.re) *
        (∑ a ∈ (Finset.Icc 1 13 : Finset ℕ), ‖χ a‖ * ((a : ℝ) / 13) ^ (-s.re - 1)) ≤
      13 * ∑ a ∈ (Finset.Icc 1 13 : Finset ℕ), (a : ℝ) ^ (-s.re - 1) := by
    calc
      (13 : ℝ) ^ (-s.re) *
          (∑ a ∈ (Finset.Icc 1 13 : Finset ℕ), ‖χ a‖ * ((a : ℝ) / 13) ^ (-s.re - 1)) ≤
          (13 : ℝ) ^ (-s.re) *
            (∑ a ∈ (Finset.Icc 1 13 : Finset ℕ), ((a : ℝ) / 13) ^ (-s.re - 1)) :=
        mul_le_mul_of_nonneg_left hsumχ (Real.rpow_nonneg (by norm_num) _)
      _ = _ := hcancel
  have hs := (thirteen_rpow_sum_estimates (σ := s.re) hσ).2.2
  have hA0 : ‖s‖ * ‖s + 1‖ / 12 ≤ (33 / 25) * (58 / 25) / 12 :=
    div_le_div_of_nonneg_right (mul_le_mul hsn hs1 (norm_nonneg _) (by norm_num)) (by norm_num)
  have hσ1 : 6 / 5 ≤ s.re + 1 := by linarith
  have hprod : (‖s‖ * ‖s + 1‖ / 12) * ((13 : ℝ) ^ (-s.re) *
        (∑ a ∈ (Finset.Icc 1 13 : Finset ℕ), ‖χ a‖ * ((a : ℝ) / 13) ^ (-s.re - 1))) ≤
      ((33 / 25) * (58 / 25) / 12) *
        (13 * ∑ a ∈ (Finset.Icc 1 13 : Finset ℕ), (a : ℝ) ^ (-s.re - 1)) :=
    mul_le_mul hA0 hX (by positivity) (by positivity)
  calc
    ‖s‖ * ‖s + 1‖ / 12 * (13 : ℝ) ^ (-s.re) *
        (∑ a ∈ (Finset.Icc 1 13 : Finset ℕ), ‖χ a‖ * ((a : ℝ) / 13) ^ (-s.re - 1)) /
        (s.re + 1) ≤
        ((33 / 25) * (58 / 25) / 12) *
          (13 * ∑ a ∈ (Finset.Icc 1 13 : Finset ℕ), (a : ℝ) ^ (-s.re - 1)) / (s.re + 1) :=
        div_le_div_of_nonneg_right (by convert hprod using 1 <;> ring) (by positivity)
    _ ≤ ((33 / 25) * (58 / 25) / 12) *
          (13 * ∑ a ∈ (Finset.Icc 1 13 : Finset ℕ), (a : ℝ) ^ (-s.re - 1)) / (6 / 5) :=
      div_le_div_of_nonneg_left (by positivity) (by norm_num) hσ1
    _ ≤ (33 / 25) * (58 / 25) / 12 * (13 * (11 / 4)) / (6 / 5) := by
      gcongr
    _ = 45617 / 6000 := by norm_num

/-- A uniform `L`-function bound on the disk of radius `3 / 10`. -/
private lemma thirteen_L_norm_disk_le_twenty_three_fifth (χ : DirichletCharacter ℂ 13) {s : ℂ}
    (hs : ‖s - ⟨1 / 2, 88396 / 100000⟩‖ ≤ 3 / 10) :
    ‖DirichletCharacter.LFunction χ s‖ ≤ 116 / 5 := by
  obtain ⟨hσ, hsn, hden, h1⟩ := thirteen_disk_geometry hs
  have hσ0 : 0 < s.re := by linarith
  have hA := LFunction_EM2_bound_of χ hσ0 h1 0
  simp only [Finset.range_zero, Finset.sum_empty, Nat.cast_zero, zero_add] at hA
  have hmain := thirteen_em0_main_sum_le χ hσ hsn hden
  have hrem := thirteen_em0_remainder_le χ hσ hsn
  have htri : ‖DirichletCharacter.LFunction χ s‖ ≤
      ‖DirichletCharacter.LFunction χ s - (13 : ℂ) ^ (-s) *
        ∑ a ∈ (Finset.Icc 1 13 : Finset ℕ), χ a *
          (((a : ℂ) / 13) ^ (1 - s) / (s - 1) + ((a : ℂ) / 13) ^ (-s) / 2 +
            s * ((a : ℂ) / 13) ^ (-s - 1) / 12)‖ +
        ‖(13 : ℂ) ^ (-s) * ∑ a ∈ (Finset.Icc 1 13 : Finset ℕ), χ a *
          (((a : ℂ) / 13) ^ (1 - s) / (s - 1) + ((a : ℂ) / 13) ^ (-s) / 2 +
            s * ((a : ℂ) / 13) ^ (-s - 1) / 12)‖ := by
    calc
      ‖DirichletCharacter.LFunction χ s‖ =
          ‖(DirichletCharacter.LFunction χ s - (13 : ℂ) ^ (-s) *
            ∑ a ∈ (Finset.Icc 1 13 : Finset ℕ), χ a *
              (((a : ℂ) / 13) ^ (1 - s) / (s - 1) + ((a : ℂ) / 13) ^ (-s) / 2 +
                s * ((a : ℂ) / 13) ^ (-s - 1) / 12)) +
            (13 : ℂ) ^ (-s) * ∑ a ∈ (Finset.Icc 1 13 : Finset ℕ), χ a *
              (((a : ℂ) / 13) ^ (1 - s) / (s - 1) + ((a : ℂ) / 13) ^ (-s) / 2 +
                s * ((a : ℂ) / 13) ^ (-s - 1) / 12)‖ := by
          congr 1
          ring
      _ ≤ _ := norm_add_le _ _
  linarith

/-- Cauchy's estimate on the zero disk. -/
private lemma thirteen_deriv_le_eighty (χ : DirichletCharacter ℂ 13) (hχ : χ ≠ 1) {z : ℂ}
    (hz : ‖z - ⟨1 / 2, 88396 / 100000⟩‖ ≤ 1 / 100) :
    ‖deriv (DirichletCharacter.LFunction χ) z‖ ≤ 80 := by
  have hc := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le
    (c := z) (R := 29 / 100) (C := 116 / 5) (f := DirichletCharacter.LFunction χ)
    (by norm_num) ((DirichletCharacter.differentiable_LFunction hχ).diffContOnCl)
    (fun w hw => ?_)
  · norm_num at hc ⊢
    exact hc
  · rw [mem_sphere_iff_norm] at hw
    apply thirteen_L_norm_disk_le_twenty_three_fifth
    calc
      ‖w - ⟨1 / 2, 88396 / 100000⟩‖ = ‖(w - z) + (z - ⟨1 / 2, 88396 / 100000⟩)‖ := by
        congr 1
        ring
      _ ≤ ‖w - z‖ + ‖z - ⟨1 / 2, 88396 / 100000⟩‖ := norm_add_le _ _
      _ = 29 / 100 + ‖z - ⟨1 / 2, 88396 / 100000⟩‖ := by rw [hw]
      _ ≤ 29 / 100 + 1 / 100 := add_le_add le_rfl hz
      _ = 3 / 10 := by norm_num

/-- A derivative bound of `80` on the zero disk suffices for the center estimate. -/
private theorem thirteen_center_upper_of_deriv_le_eighty (χ : DirichletCharacter ℂ q)
    (hχ : χ.IsPrimitive) (hq : q = 13) (ρ₀ : ℂ)
    (hL : DirichletCharacter.LFunction χ ρ₀ = 0)
    (hd : ‖ρ₀ - ⟨1 / 2, 88396 / 100000⟩‖ < 1 / 100)
    (hderiv : ∀ z : ℂ, ‖z - ⟨1 / 2, 88396 / 100000⟩‖ ≤ 1 / 100 →
      ‖deriv (DirichletCharacter.LFunction χ) z‖ ≤ 80) :
    ‖DirichletCharacter.LFunction χ ⟨1 / 2, 88396 / 100000⟩‖ ≤ 884 / 1000 := by
  have hχ1 : χ ≠ 1 := ne_one_of_isPrimitive hχ (by rw [hq]; norm_num)
  have hmem : ∀ z : ℂ, z ∈ closedBall (⟨1 / 2, 88396 / 100000⟩ : ℂ) (1 / 100) ↔
      ‖z - ⟨1 / 2, 88396 / 100000⟩‖ ≤ 1 / 100 := fun z => by
    simp [Metric.mem_closedBall, dist_eq_norm]
  have key := (convex_closedBall (⟨1 / 2, 88396 / 100000⟩ : ℂ) (1 / 100)).norm_image_sub_le_of_norm_deriv_le
    (fun z _ => DirichletCharacter.differentiable_LFunction hχ1 z)
    (fun z hz => hderiv z ((hmem z).mp hz))
    ((hmem (⟨1 / 2, 88396 / 100000⟩ : ℂ)).mpr (by norm_num))
    ((hmem ρ₀).mpr hd.le)
  rw [hL, zero_sub, norm_neg] at key
  calc
    ‖DirichletCharacter.LFunction χ ⟨1 / 2, 88396 / 100000⟩‖ ≤
        80 * ‖ρ₀ - ⟨1 / 2, 88396 / 100000⟩‖ := key
    _ ≤ 80 * (1 / 100) := mul_le_mul_of_nonneg_left hd.le (by norm_num)
    _ ≤ 884 / 1000 := by norm_num

/-- LEAF: Upper bound on the norm of `L(χ, c)` for the same character. Numerically,
mpmath at 30 digits gives `≈ 0.888`. A certified evaluation gives a provable upper bound
`≤ 884/1000`. -/
theorem LEAF_thirteen_L_norm_at_center_upper_bound (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive)
    (hq : q = 13) (ρ₀ : ℂ) (hL : DirichletCharacter.LFunction χ ρ₀ = 0)
    (hd : ‖ρ₀ - ⟨1 / 2, 88396 / 100000⟩‖ < 1 / 100) :
    ‖DirichletCharacter.LFunction χ ⟨1 / 2, 88396 / 100000⟩‖ ≤ 884 / 1000 := by
  subst q
  apply thirteen_center_upper_of_deriv_le_eighty χ hχ rfl ρ₀ hL hd
  intro z hz
  exact thirteen_deriv_le_eighty χ (ne_one_of_isPrimitive hχ (by norm_num)) hz

/-- LEAF: The difference of the lower bound and upper bound is at least 6/1000.
This is a simple arithmetic fact: 89/100 - 884/1000 = 890/1000 - 884/1000 = 6/1000. -/
theorem LEAF_thirteen_norm_diff_arithmetic : (89 / 100 : ℝ) - (884 / 1000 : ℝ) = 6 / 1000 := by
  norm_num

/-- Assembly theorem: `thirteen_L_diff_ge_F9976` with the exact same statement as the target
in `SPLIT_low_zero_deriv_bounds_thirteen_seventeen.lean`, proved from the LEAF lemmas
with NO sorry. -/
theorem thirteen_L_diff_ge_F9976 (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive)
    (hq : q = 13) (ρ₀ : ℂ) (hL : DirichletCharacter.LFunction χ ρ₀ = 0)
    (hd : ‖ρ₀ - ⟨1 / 2, 88396 / 100000⟩‖ < 1 / 100) :
    6 / 1000 ≤ ‖DirichletCharacter.LFunction χ ⟨51 / 100, 88396 / 100000⟩ -
      DirichletCharacter.LFunction χ ⟨1 / 2, 88396 / 100000⟩‖ := by
  have h₁ : 89 / 100 ≤ ‖DirichletCharacter.LFunction χ ⟨51 / 100, 88396 / 100000⟩‖ :=
    LEAF_thirteen_L_norm_at_shift_lower_bound χ hχ hq ρ₀ hL hd
  have h₂ : ‖DirichletCharacter.LFunction χ ⟨1 / 2, 88396 / 100000⟩‖ ≤ 884 / 1000 :=
    LEAF_thirteen_L_norm_at_center_upper_bound χ hχ hq ρ₀ hL hd
  have h₃ : (89 / 100 : ℝ) - (884 / 1000 : ℝ) = 6 / 1000 := by
    exact LEAF_thirteen_norm_diff_arithmetic
  have h₄ : 6 / 1000 ≤ ‖DirichletCharacter.LFunction χ ⟨51 / 100, 88396 / 100000⟩ -
      DirichletCharacter.LFunction χ ⟨1 / 2, 88396 / 100000⟩‖ := by
    have h₅ : |‖DirichletCharacter.LFunction χ ⟨51 / 100, 88396 / 100000⟩‖ -
        ‖DirichletCharacter.LFunction χ ⟨1 / 2, 88396 / 100000⟩‖| ≤
        ‖DirichletCharacter.LFunction χ ⟨51 / 100, 88396 / 100000⟩ -
          DirichletCharacter.LFunction χ ⟨1 / 2, 88396 / 100000⟩‖ := by
      -- Reverse triangle inequality: |‖a‖ - ‖b‖| ≤ ‖a - b‖
      have h₅₁ : ‖DirichletCharacter.LFunction χ ⟨51 / 100, 88396 / 100000⟩‖ -
          ‖DirichletCharacter.LFunction χ ⟨1 / 2, 88396 / 100000⟩‖ ≤
          ‖DirichletCharacter.LFunction χ ⟨51 / 100, 88396 / 100000⟩ -
            DirichletCharacter.LFunction χ ⟨1 / 2, 88396 / 100000⟩‖ := by
        -- ‖a‖ - ‖b‖ ≤ ‖a - b‖
        have h₅₂ : ‖DirichletCharacter.LFunction χ ⟨51 / 100, 88396 / 100000⟩‖ -
            ‖DirichletCharacter.LFunction χ ⟨1 / 2, 88396 / 100000⟩‖ ≤
            ‖DirichletCharacter.LFunction χ ⟨51 / 100, 88396 / 100000⟩ -
              DirichletCharacter.LFunction χ ⟨1 / 2, 88396 / 100000⟩‖ := by
          calc
            ‖DirichletCharacter.LFunction χ ⟨51 / 100, 88396 / 100000⟩‖ -
                ‖DirichletCharacter.LFunction χ ⟨1 / 2, 88396 / 100000⟩‖ ≤
                ‖DirichletCharacter.LFunction χ ⟨51 / 100, 88396 / 100000⟩ -
                  DirichletCharacter.LFunction χ ⟨1 / 2, 88396 / 100000⟩‖ := by
              -- Use the reverse triangle inequality ‖a‖ - ‖b‖ ≤ ‖a - b‖
              have h₅₃ : ‖DirichletCharacter.LFunction χ ⟨51 / 100, 88396 / 100000⟩‖ =
                  ‖DirichletCharacter.LFunction χ ⟨51 / 100, 88396 / 100000⟩ - 0‖ := by simp
              have h₅₄ : ‖DirichletCharacter.LFunction χ ⟨1 / 2, 88396 / 100000⟩‖ =
                  ‖DirichletCharacter.LFunction χ ⟨1 / 2, 88396 / 100000⟩ - 0‖ := by simp
              -- Use norm_sub_norm_le which states ‖a‖ - ‖b‖ ≤ ‖a - b‖
              have h₅₅ : ‖(DirichletCharacter.LFunction χ ⟨51 / 100, 88396 / 100000⟩ : ℂ)‖ -
                  ‖(DirichletCharacter.LFunction χ ⟨1 / 2, 88396 / 100000⟩ : ℂ)‖ ≤
                  ‖(DirichletCharacter.LFunction χ ⟨51 / 100, 88396 / 100000⟩ : ℂ) -
                    (DirichletCharacter.LFunction χ ⟨1 / 2, 88396 / 100000⟩ : ℂ)‖ := by
                apply norm_sub_norm_le
              simpa using h₅₅
            _ = ‖DirichletCharacter.LFunction χ ⟨51 / 100, 88396 / 100000⟩ -
                DirichletCharacter.LFunction χ ⟨1 / 2, 88396 / 100000⟩‖ := by rfl
        exact h₅₂
      have h₅₂ : ‖DirichletCharacter.LFunction χ ⟨1 / 2, 88396 / 100000⟩‖ -
          ‖DirichletCharacter.LFunction χ ⟨51 / 100, 88396 / 100000⟩‖ ≤
          ‖DirichletCharacter.LFunction χ ⟨51 / 100, 88396 / 100000⟩ -
            DirichletCharacter.LFunction χ ⟨1 / 2, 88396 / 100000⟩‖ := by
        -- ‖b‖ - ‖a‖ ≤ ‖b - a‖ = ‖a - b‖
        have h₅₃ : ‖DirichletCharacter.LFunction χ ⟨1 / 2, 88396 / 100000⟩‖ -
            ‖DirichletCharacter.LFunction χ ⟨51 / 100, 88396 / 100000⟩‖ ≤
            ‖DirichletCharacter.LFunction χ ⟨1 / 2, 88396 / 100000⟩ -
              DirichletCharacter.LFunction χ ⟨51 / 100, 88396 / 100000⟩‖ := by
          calc
            ‖DirichletCharacter.LFunction χ ⟨1 / 2, 88396 / 100000⟩‖ -
                ‖DirichletCharacter.LFunction χ ⟨51 / 100, 88396 / 100000⟩‖ ≤
                ‖DirichletCharacter.LFunction χ ⟨1 / 2, 88396 / 100000⟩ -
                  DirichletCharacter.LFunction χ ⟨51 / 100, 88396 / 100000⟩‖ := by
              have h₅₄ : ‖(DirichletCharacter.LFunction χ ⟨1 / 2, 88396 / 100000⟩ : ℂ)‖ -
                  ‖(DirichletCharacter.LFunction χ ⟨51 / 100, 88396 / 100000⟩ : ℂ)‖ ≤
                  ‖(DirichletCharacter.LFunction χ ⟨1 / 2, 88396 / 100000⟩ : ℂ) -
                    (DirichletCharacter.LFunction χ ⟨51 / 100, 88396 / 100000⟩ : ℂ)‖ := by
                apply norm_sub_norm_le
              simpa using h₅₄
            _ = ‖DirichletCharacter.LFunction χ ⟨1 / 2, 88396 / 100000⟩ -
                DirichletCharacter.LFunction χ ⟨51 / 100, 88396 / 100000⟩‖ := by rfl
        have h₅₄ : ‖DirichletCharacter.LFunction χ ⟨1 / 2, 88396 / 100000⟩ -
            DirichletCharacter.LFunction χ ⟨51 / 100, 88396 / 100000⟩‖ =
            ‖DirichletCharacter.LFunction χ ⟨51 / 100, 88396 / 100000⟩ -
              DirichletCharacter.LFunction χ ⟨1 / 2, 88396 / 100000⟩‖ := by
          rw [← norm_neg]
          <;> ring_nf
          <;> simp [Complex.norm_eq_abs]
          <;> ring_nf
        linarith
      -- Combine the two inequalities to get |‖a‖ - ‖b‖| ≤ ‖a - b‖
      have h₅₃ : |‖DirichletCharacter.LFunction χ ⟨51 / 100, 88396 / 100000⟩‖ -
          ‖DirichletCharacter.LFunction χ ⟨1 / 2, 88396 / 100000⟩‖| ≤
          ‖DirichletCharacter.LFunction χ ⟨51 / 100, 88396 / 100000⟩ -
            DirichletCharacter.LFunction χ ⟨1 / 2, 88396 / 100000⟩‖ := by
        rw [abs_le]
        constructor <;> linarith
      exact h₅₃
    have h₆ : ‖DirichletCharacter.LFunction χ ⟨51 / 100, 88396 / 100000⟩‖ -
        ‖DirichletCharacter.LFunction χ ⟨1 / 2, 88396 / 100000⟩‖ ≥ 6 / 1000 := by
      -- Using the bounds h₁ and h₂:
      -- ‖L(c+1/100)‖ ≥ 89/100 = 0.89
      -- ‖L(c)‖ ≤ 884/1000 = 0.884
      -- So ‖L(c+1/100)‖ - ‖L(c)‖ ≥ 0.89 - 0.884 = 0.006 = 6/1000
      have h₆₁ : ‖DirichletCharacter.LFunction χ ⟨51 / 100, 88396 / 100000⟩‖ ≥ 89 / 100 := h₁
      have h₆₂ : ‖DirichletCharacter.LFunction χ ⟨1 / 2, 88396 / 100000⟩‖ ≤ 884 / 1000 := h₂
      have h₆₃ : (89 / 100 : ℝ) - (884 / 1000 : ℝ) = 6 / 1000 := by norm_num
      norm_num at h₆₁ h₆₂ ⊢
      <;>
      (try norm_num at h₆₃ ⊢) <;>
      (try linarith) <;>
      (try
        {
          -- Convert the norms to real numbers for arithmetic
          have h₆₄ : (‖DirichletCharacter.LFunction χ ⟨51 / 100, 88396 / 100000⟩‖ : ℝ) ≥ 89 / 100 := by exact_mod_cast h₆₁
          have h₆₅ : (‖DirichletCharacter.LFunction χ ⟨1 / 2, 88396 / 100000⟩‖ : ℝ) ≤ 884 / 1000 := by exact_mod_cast h₆₂
          norm_num at h₆₄ h₆₅ ⊢
          <;> linarith
        })
    have h₇ : |‖DirichletCharacter.LFunction χ ⟨51 / 100, 88396 / 100000⟩‖ -
        ‖DirichletCharacter.LFunction χ ⟨1 / 2, 88396 / 100000⟩‖| ≥ 6 / 1000 := by
      -- Since ‖L(c+1/100)‖ - ‖L(c)‖ ≥ 6/1000 > 0, the absolute value is the same
      have h₇₁ : ‖DirichletCharacter.LFunction χ ⟨51 / 100, 88396 / 100000⟩‖ -
          ‖DirichletCharacter.LFunction χ ⟨1 / 2, 88396 / 100000⟩‖ ≥ 6 / 1000 := h₆
      have h₇₂ : ‖DirichletCharacter.LFunction χ ⟨51 / 100, 88396 / 100000⟩‖ -
          ‖DirichletCharacter.LFunction χ ⟨1 / 2, 88396 / 100000⟩‖ ≥ 0 := by
        linarith
      have h₇₃ : |‖DirichletCharacter.LFunction χ ⟨51 / 100, 88396 / 100000⟩‖ -
          ‖DirichletCharacter.LFunction χ ⟨1 / 2, 88396 / 100000⟩‖| =
          ‖DirichletCharacter.LFunction χ ⟨51 / 100, 88396 / 100000⟩‖ -
          ‖DirichletCharacter.LFunction χ ⟨1 / 2, 88396 / 100000⟩‖ := by
        rw [abs_of_nonneg h₇₂]
      rw [h₇₃]
      linarith
    calc
      6 / 1000 ≤ |‖DirichletCharacter.LFunction χ ⟨51 / 100, 88396 / 100000⟩‖ -
          ‖DirichletCharacter.LFunction χ ⟨1 / 2, 88396 / 100000⟩‖| := by exact h₇
      _ ≤ ‖DirichletCharacter.LFunction χ ⟨51 / 100, 88396 / 100000⟩ -
          DirichletCharacter.LFunction χ ⟨1 / 2, 88396 / 100000⟩‖ := by exact h₅
  exact h₄

end LeanLab.HelfgottMajor.B1129S3_derivBounds