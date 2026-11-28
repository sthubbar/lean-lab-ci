import LeanLab.HelfgottMajor.Feed1122ZetaLowBox
import Mathlib.NumberTheory.LSeries.DirichletContinuation
import LeanLab.HelfgottMajor.Feed1127HurwitzEM2Split

/-!
# Hurwitz Euler Maclaurin reduction of `LFunction_EM2_bound`, burst 20261127 S1 p3

`Feed1127LowZeroEMHalf.LFunction_EM2_bound` bounds the distance from `L(s, χ)` to the two term
Euler Maclaurin main part of `q^(-s) Σ_{a=1}^{q} χ(a) ζ(s, a/q)`. This file proves it from one
formula for a single Hurwitz zeta function.

* `hurwitzZeta_EM2`, was LEAF MEDIUM, now from the two leaves of `Feed1127HurwitzEM2Split`: for `0 < α ≤ 1`, `Re s > 0`, `s ≠ 1`, any cut `N`,
  `ζ(s, α) = Σ_{n<N} (n+α)^(-s) + (N+α)^(1-s)/(s-1) + (N+α)^(-s)/2 + s (N+α)^(-s-1)/12
  - s(s+1)/2 ∫_N^∞ B₂({u}) (u+α)^(-s-2) du`, Edwards Chapter 6 and Titchmarsh display 2.1.5
  shifted, the analogue of `Feed1122ZetaLowBox.riemannZeta_eq_EM2`. Checked with mpmath at three
  points, residual below `2e-6`, the error of the numerical tail integral.
* PROVED `shift_rpow_facts`, `norm_EM2_shift_le`: the remainder integral is at most
  `(N+α)^(-σ-1) / (6(σ+1))`.
* PROVED `sum_zmod_eq_sum_Icc`: the sum over `ZMod q` in Mathlib's `ZMod.LFunction` as a sum over
  `a = 1, ..., q`.
* PROVED `LFunction_EM2_bound_of_hurwitz`: the exact statement of `LFunction_EM2_bound`.

AI wrote this Lean code. Binary Goldbach is open.
-/

namespace LeanLab.HelfgottMajor.Feed1127HurwitzEM2
open Complex Set MeasureTheory Filter Topology HurwitzZeta

/-- Integrability and value of `∫_N^∞ (u+α)^(-σ-2) du = (N+α)^(-σ-1)/(σ+1)` for `N + α > 0`, `σ > -1`. -/
lemma shift_rpow_facts {α N σ : ℝ} (hN : 0 < N + α) (hσ : -1 < σ) :
    IntegrableOn (fun u : ℝ => (u + α) ^ (-σ - 2)) (Ioi N) ∧
    ∫ u in Ioi N, (u + α) ^ (-σ - 2) = (N + α) ^ (-σ - 1) / (σ + 1) := by
  have hp : 0 < σ + 1 := by linarith
  have hderiv : ∀ x ∈ Ici N, HasDerivAt (fun u : ℝ => -(u + α) ^ (-σ - 1) / (σ + 1))
      ((x + α) ^ (-σ - 2)) x := by
    intro x hx
    have hx' : 0 < x + α := by have := mem_Ici.mp hx; linarith
    have h1 : HasDerivAt (fun u : ℝ => u + α) 1 x := (hasDerivAt_id x).add_const α
    have h2 := h1.rpow_const (p := -σ - 1) (Or.inl hx'.ne')
    convert (h2.neg).div_const (σ + 1) using 1
    have : (-σ - 1 - 1) = -σ - 2 := by ring
    rw [this]
    field_simp
    ring
  have hpos : ∀ x ∈ Ioi N, 0 ≤ (x + α) ^ (-σ - 2) := by
    intro x hx
    exact Real.rpow_nonneg (by have := mem_Ioi.mp hx; linarith) _
  have hlim : Tendsto (fun u : ℝ => -(u + α) ^ (-σ - 1) / (σ + 1)) atTop (𝓝 0) := by
    have h := (tendsto_rpow_neg_atTop hp).comp (tendsto_atTop_add_const_right atTop α tendsto_id)
    have h2 := (h.neg).div_const (σ + 1)
    simp only [neg_zero, zero_div] at h2
    convert h2 using 2
    simp only [Function.comp_apply, id]
    rw [show -σ - 1 = -(σ + 1) by ring]
  refine ⟨integrableOn_Ioi_deriv_of_nonneg' hderiv hpos hlim, ?_⟩
  rw [integral_Ioi_of_hasDerivAt_of_nonneg' hderiv hpos hlim]
  ring

open LeanLab.HelfgottMajor.Feed1122ZetaLowBox in
/-- The shifted remainder integral is at most `(N+α)^(-σ-1)/(6(σ+1))`, from `|B₂| ≤ 1/6`, the
argument of `Feed1122ZetaLowBox.norm_EM2_int_le`. -/
lemma norm_EM2_shift_le {α : ℝ} {N : ℕ} (hN : 0 < (N : ℝ) + α) {s : ℂ} (hs : -1 < s.re) :
    ‖∫ u in Ioi (N : ℝ), (((Int.fract u) ^ 2 - Int.fract u + 1 / 6 : ℝ) : ℂ) *
      (((u + α : ℝ)) : ℂ) ^ (-s - 2)‖ ≤ ((N : ℝ) + α) ^ (-s.re - 1) / (6 * (s.re + 1)) := by
  obtain ⟨hint, hval⟩ := shift_rpow_facts (σ := s.re) hN hs
  have domBound {x : ℝ} (hu : x ∈ Ioi (N : ℝ)) :
      |(Int.fract x) ^ 2 - Int.fract x + 1 / 6| * ‖((x + α : ℝ) : ℂ) ^ (-s - 2)‖
        ≤ 1 / 6 * (x + α) ^ (-s.re - 2) := by
    rw [mem_Ioi] at hu
    rw [Complex.norm_cpow_eq_rpow_re_of_pos (by linarith)]
    simp only [sub_re, neg_re, re_ofNat]
    exact mul_le_mul_of_nonneg_right (abs_bernoulli2_fract_le x)
      (Real.rpow_nonneg (by linarith) _)
  have domIntegral : Integrable (fun x : ℝ => 1 / 6 * (x + α) ^ (-s.re - 2))
      (volume.restrict (Set.Ioi (N : ℝ))) := hint.const_mul _
  refine (MeasureTheory.norm_integral_le_integral_norm _).trans ?_
  have hval' : ∫ x in Ioi (N : ℝ), 1 / 6 * (x + α) ^ (-s.re - 2) =
      ((N : ℝ) + α) ^ (-s.re - 1) / (6 * (s.re + 1)) := by
    rw [integral_const_mul, hval]
    have : s.re + 1 ≠ 0 := by linarith
    field_simp
  rw [← hval']
  refine integral_mono_ae ?_ domIntegral ?_
  · refine domIntegral.mono' ?_ ?_
    · exact ((Complex.measurable_ofReal.comp
        (((measurable_fract.pow_const 2).sub measurable_fract).add_const _)).mul
        ((Complex.measurable_ofReal.comp (measurable_id.add_const α)).pow_const _)).norm.aestronglyMeasurable
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
      rw [norm_norm, norm_mul, Complex.norm_real, Real.norm_eq_abs]
      exact domBound hx
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    exact domBound hx

/-- Reduced burst-20261127 S1 p4 by the identity theorem to the leaves `hurwitzZeta_EM2_re_gt_one`
and `differentiableOn_EM2_rhs` of `Feed1127HurwitzEM2Split`; was a LEAF MEDIUM.
Euler Maclaurin with two Bernoulli terms for the Hurwitz zeta function `ζ(s, α)`,
`0 < α ≤ 1`, valid in `Re s > 0`, Edwards, Riemann's Zeta Function, Chapter 6, and Titchmarsh
Section 2.1 display 2.1.5 with `n` replaced by `n + α`; the Hurwitz analogue of
`Feed1122ZetaLowBox.riemannZeta_eq_EM2`. Class MEDIUM. -/
theorem hurwitzZeta_EM2 {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) {s : ℂ} (hs : 0 < s.re) (h1 : s ≠ 1)
    (N : ℕ) :
    hurwitzZeta (α : UnitAddCircle) s = (∑ n ∈ Finset.range N, ((n : ℂ) + α) ^ (-s)) +
      ((N : ℂ) + α) ^ (1 - s) / (s - 1) + ((N : ℂ) + α) ^ (-s) / 2 +
      s * ((N : ℂ) + α) ^ (-s - 1) / 12 - s * (s + 1) / 2 *
      ∫ u in Ioi (N : ℝ), (((Int.fract u) ^ 2 - Int.fract u + 1 / 6 : ℝ) : ℂ) *
        ((u + α : ℝ) : ℂ) ^ (-s - 2) := by
  exact LeanLab.HelfgottMajor.Feed1127HurwitzEM2Split.hurwitzZeta_EM2_of_leaves hα0 hα1 hs h1 N

variable {q : ℕ} [NeZero q]

/-- A sum over `ZMod q` of a function of the residue as a sum over `a = 1, ..., q`, for a
function on `ℕ` taking equal values at `0` and `q`. -/
lemma sum_zmod_eq_sum_Icc (f : ℕ → ℂ) (hf : f 0 = f q) (g : ZMod q → ℂ)
    (hg : ∀ a : ℕ, g a = f a) : ∑ j : ZMod q, g j = ∑ a ∈ Finset.Icc 1 q, f a := by
  have h1 : ∑ j : ZMod q, g j = ∑ a ∈ Finset.range q, f a := by
    refine Finset.sum_nbij' (fun j => j.val) (fun a => (a : ZMod q)) ?_ ?_ ?_ ?_ ?_
    · intro j _; simpa using ZMod.val_lt j
    · intro a _; exact Finset.mem_univ _
    · intro j _; exact ZMod.natCast_zmod_val j
    · intro a ha; exact ZMod.val_cast_of_lt (by simpa using ha)
    · intro j _; rw [← hg, ZMod.natCast_zmod_val]
  rw [h1]
  have h2 : ∑ a ∈ Finset.Icc 1 q, f a = ∑ k ∈ Finset.range q, f (k + 1) := by
    rw [← Finset.Ico_add_one_right_eq_Icc, Finset.sum_Ico_eq_sum_range]
    simp [add_comm]
  rw [h2]
  have h3 := Finset.sum_range_succ f q
  have h4 := Finset.sum_range_succ' f q
  rw [← hf] at h3
  linear_combination h4 - h3

/-- The statement of `Feed1127LowZeroEMHalf.LFunction_EM2_bound`, from `hurwitzZeta_EM2` summed over
`a` with weights `χ(a)` in `L(s, χ) = q^(-s) Σ_j χ(j) ζ(s, j/q)` and `norm_EM2_shift_le`. -/
theorem LFunction_EM2_bound_of_hurwitz (χ : DirichletCharacter ℂ q) {s : ℂ} (hs : 0 < s.re)
    (h1 : s ≠ 1) (N : ℕ) :
    ‖DirichletCharacter.LFunction χ s - (q : ℂ) ^ (-s) * ∑ a ∈ Finset.Icc 1 q, χ a *
      ((∑ n ∈ Finset.range N, ((n : ℂ) + (a : ℂ) / q) ^ (-s)) +
        ((N : ℂ) + (a : ℂ) / q) ^ (1 - s) / (s - 1) + ((N : ℂ) + (a : ℂ) / q) ^ (-s) / 2 +
        s * ((N : ℂ) + (a : ℂ) / q) ^ (-s - 1) / 12)‖ ≤
      ‖s‖ * ‖s + 1‖ / 12 * (q : ℝ) ^ (-s.re) *
        (∑ a ∈ Finset.Icc 1 q, ‖χ a‖ * ((N : ℝ) + (a : ℝ) / q) ^ (-s.re - 1)) / (s.re + 1) := by
  have hq0 : (0 : ℝ) < q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
  set I : ℕ → ℂ := fun a => ∫ u in Ioi (N : ℝ), (((Int.fract u) ^ 2 - Int.fract u + 1 / 6 : ℝ) : ℂ) *
        ((u + (a : ℝ) / q : ℝ) : ℂ) ^ (-s - 2) with hI
  set M : ℕ → ℂ := fun a => (∑ n ∈ Finset.range N, ((n : ℂ) + (a : ℂ) / q) ^ (-s)) +
        ((N : ℂ) + (a : ℂ) / q) ^ (1 - s) / (s - 1) + ((N : ℂ) + (a : ℂ) / q) ^ (-s) / 2 +
        s * ((N : ℂ) + (a : ℂ) / q) ^ (-s - 1) / 12 with hM
  have hsum : ∑ j : ZMod q, χ j * hurwitzZeta (ZMod.toAddCircle j) s =
      ∑ a ∈ Finset.Icc 1 q, χ a * hurwitzZeta (((a : ℝ) / q : ℝ) : UnitAddCircle) s := by
    refine sum_zmod_eq_sum_Icc (fun a : ℕ => χ a * hurwitzZeta (((a : ℝ) / q : ℝ) : UnitAddCircle) s)
      ?_ _ ?_
    · simp only [Nat.cast_zero, zero_div, ZMod.natCast_self]
      rw [div_self hq0.ne', AddCircle.coe_period]
      simp
    · intro a
      rw [ZMod.toAddCircle_natCast]
  have hEM : ∀ a ∈ Finset.Icc 1 q, hurwitzZeta (((a : ℝ) / q : ℝ) : UnitAddCircle) s =
      M a - s * (s + 1) / 2 * I a := by
    intro a ha
    rw [Finset.mem_Icc] at ha
    have hα0 : 0 < (a : ℝ) / q := div_pos (by exact_mod_cast ha.1) hq0
    have hα1 : (a : ℝ) / q ≤ 1 := (div_le_one hq0).mpr (by exact_mod_cast ha.2)
    rw [hurwitzZeta_EM2 hα0 hα1 hs h1 N, hM, hI]
    push_cast
    rfl
  have hL : DirichletCharacter.LFunction χ s = (q : ℂ) ^ (-s) *
      ∑ a ∈ Finset.Icc 1 q, χ a * (M a - s * (s + 1) / 2 * I a) := by
    rw [DirichletCharacter.LFunction, ZMod.LFunction, hsum]
    congr 1
    exact Finset.sum_congr rfl fun a ha => by rw [hEM a ha]
  rw [hL, ← mul_sub, ← Finset.sum_sub_distrib]
  have hdiff : ∀ a ∈ Finset.Icc 1 q, χ a * (M a - s * (s + 1) / 2 * I a) - χ a * M a =
      -(s * (s + 1) / 2) * (χ a * I a) := fun a _ => by ring
  rw [Finset.sum_congr rfl hdiff, ← Finset.mul_sum, norm_mul, norm_mul, norm_neg,
    norm_natCast_cpow_of_pos (Nat.pos_of_ne_zero (NeZero.ne q))]
  simp only [neg_re]
  have hbound : ‖∑ a ∈ Finset.Icc 1 q, χ a * I a‖ ≤
      ∑ a ∈ Finset.Icc 1 q, ‖χ a‖ * (((N : ℝ) + (a : ℝ) / q) ^ (-s.re - 1) / (6 * (s.re + 1))) := by
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun a ha => ?_)
    rw [norm_mul]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    rw [Finset.mem_Icc] at ha
    have hα0 : 0 < (N : ℝ) + (a : ℝ) / q := by
      have : 0 < (a : ℝ) / q := div_pos (by exact_mod_cast ha.1) hq0
      positivity
    exact norm_EM2_shift_le hα0 (by linarith)
  have hc : ‖s * (s + 1) / 2‖ = ‖s‖ * ‖s + 1‖ / 2 := by
    rw [norm_div, norm_mul, Complex.norm_ofNat]
  rw [hc]
  have hpos : 0 ≤ (q : ℝ) ^ (-s.re) * (‖s‖ * ‖s + 1‖ / 2) := by positivity
  calc (q : ℝ) ^ (-s.re) * (‖s‖ * ‖s + 1‖ / 2 * ‖∑ a ∈ Finset.Icc 1 q, χ a * I a‖)
      = (q : ℝ) ^ (-s.re) * (‖s‖ * ‖s + 1‖ / 2) * ‖∑ a ∈ Finset.Icc 1 q, χ a * I a‖ := by ring
    _ ≤ (q : ℝ) ^ (-s.re) * (‖s‖ * ‖s + 1‖ / 2) *
        ∑ a ∈ Finset.Icc 1 q, ‖χ a‖ * (((N : ℝ) + (a : ℝ) / q) ^ (-s.re - 1) / (6 * (s.re + 1))) :=
        mul_le_mul_of_nonneg_left hbound hpos
    _ = _ := by
        have : s.re + 1 ≠ 0 := by linarith
        rw [Finset.mul_sum, Finset.mul_sum, Finset.sum_div]
        refine Finset.sum_congr rfl fun a _ => ?_
        field_simp
        ring

end LeanLab.HelfgottMajor.Feed1127HurwitzEM2
