import LeanLab.ChenDoubleSieve.Table1Algebra
import LeanLab.ChenDoubleSieve.KernelIntegrability
import LeanLab.ChenDoubleSieve.Feed1122_Burst9Matrix_entry_5_0_p2_left

/-!
# Feed 1122 split of `Burst9Matrix.entry_0_0`

Source: Wu 2004, arXiv 0705.1652, display 7.1, kernel Xi2 of display 3.22, page 15; matrix `A` on page 31.
The parent asks that the truncated Maple value `1551926/10^7` be a lower bound for
`a_{1,1} = ∫ tableKernel 0` over the grid panel `[1, 11/5]`. The split cuts the panel at
its midpoint `8/5` by additivity of the interval integral. The two half panel bounds were computed
in double precision Gauss Legendre quadrature with breakpoints at every window endpoint,
whole panel value 0.155192657414, margin 5.741e-08, shared between the halves.
This file does not import `Burst9Matrix`, to avoid a cycle.

The two half panel bounds are certified here by `log_affine_div_bounds`: every window term is a
rational combination of `log (al + be t)/(5t)` and `log (al + be t)/(5 (sp - t))`, each bounded from
the power series of `log` at its midpoint with an explicit remainder (the `(5 (sp-t))⁻¹` family
after the substitution `t ↦ 227/50 - t`), and the `sigma0` integral on each half panel is the
certified quadrature of `task3529` (left) and of `Feed1122_Burst9Matrix_entry_5_0_p2_right`
(right). The single added import `Feed1122_Burst9Matrix_entry_5_0_p2_left` supplies those panels
and the toolkit (`log_enclosure`, `integral_sub_pow_div`, `integral_one_div_exp`,
`sigma0_div_two_integrable_Icc`); its whole closure is sorry free.
AI wrote the Lean code. Binary Goldbach is OPEN.
-/

set_option maxHeartbeats 4000000

noncomputable section
namespace LeanLab.ChenDoubleSieve.Feed1122_Burst9Matrix_entry_0_0

open Real Set MeasureTheory intervalIntegral
open LeanLab.ChenDoubleSieve.Wu04Table
open LeanLab.ChenDoubleSieve.Wu04Functional
open LeanLab.ChenDoubleSieve.Wu04Integral
open LeanLab.ChenDoubleSieve.Feed1122_Burst9Matrix_entry_5_0_p2_kit


/-! ## Two-sided bounds for `∫ log (al + be * t)/t` from the logarithm series -/

/-- Pointwise two-sided bound for `log (al + be * t)` from the series of `log` at `t = c`: with
`x = be * (c - t)/(al + be * c)` we have `al + be * t = (al + be * c) * (1 - x)`, and the
remainder of the alternating series after `n` terms is at most `r ^ (n + 1)/(1 - r)` when
`|x| ≤ r`. -/
private theorem log_affine_pointwise {al be c r t : ℝ} (hc : 0 < al + be * c) (hr0 : 0 ≤ r)
    (hr1 : r < 1) (hx : |be * (c - t) / (al + be * c)| ≤ r) (n : ℕ) :
    log (al + be * c) -
        (∑ i ∈ Finset.range n, (be * (c - t) / (al + be * c)) ^ (i + 1) / ((i : ℝ) + 1)) -
        r ^ (n + 1) / (1 - r) ≤ log (al + be * t) ∧
    log (al + be * t) ≤ log (al + be * c) -
        (∑ i ∈ Finset.range n, (be * (c - t) / (al + be * c)) ^ (i + 1) / ((i : ℝ) + 1)) +
        r ^ (n + 1) / (1 - r) := by
  set x : ℝ := be * (c - t) / (al + be * c) with hxdef
  have hx1 : |x| < 1 := lt_of_le_of_lt hx hr1
  have hxlt : x < 1 := lt_of_le_of_lt (le_abs_self x) hx1
  have h1x : (0 : ℝ) < 1 - x := by linarith
  have harg : al + be * t = (al + be * c) * (1 - x) := by
    rw [hxdef]; field_simp; ring
  have hlog : log (al + be * t) = log (al + be * c) + log (1 - x) := by
    rw [harg, Real.log_mul (ne_of_gt hc) (ne_of_gt h1x)]
  have hS := Real.abs_log_sub_add_sum_range_le hx1 n
  have hb : |x| ^ (n + 1) / (1 - |x|) ≤ r ^ (n + 1) / (1 - r) := by
    refine div_le_div₀ (by positivity) (pow_le_pow_left₀ (abs_nonneg _) hx _) (by linarith) ?_
    linarith
  have hb' := le_trans hS hb
  rw [abs_le] at hb'
  constructor <;> linarith [hb'.1, hb'.2]

/-- **The affine logarithm integral.** Two-sided bounds for `∫ log (al + be * t)/t` on a positive
interval, by integrating the series bound of `log_affine_pointwise` against `1/t`. -/
private theorem log_affine_div_bounds {al be a b c r : ℝ} (ha : 0 < a) (hab : a ≤ b)
    (hc : 0 < al + be * c) (hr0 : 0 ≤ r) (hr1 : r < 1)
    (hxr : ∀ t ∈ uIcc a b, |be * (c - t) / (al + be * c)| ≤ r) (n : ℕ) :
    (log (al + be * c) - r ^ (n + 1) / (1 - r)) * log (b / a) -
        ∑ i ∈ Finset.range n, ((be / (al + be * c)) ^ (i + 1) / ((i : ℝ) + 1)) *
          (∫ t in a..b, (c - t) ^ (i + 1) / t)
      ≤ ∫ t in a..b, log (al + be * t) / t ∧
    (∫ t in a..b, log (al + be * t) / t)
      ≤ (log (al + be * c) + r ^ (n + 1) / (1 - r)) * log (b / a) -
        ∑ i ∈ Finset.range n, ((be / (al + be * c)) ^ (i + 1) / ((i : ℝ) + 1)) *
          (∫ t in a..b, (c - t) ^ (i + 1) / t) := by
  have hmem : ∀ t ∈ uIcc a b, (0 : ℝ) < t := by
    intro t ht
    rw [uIcc_of_le hab] at ht
    exact lt_of_lt_of_le ha ht.1
  have hinv : IntervalIntegrable (fun t : ℝ => 1 / t) volume a b :=
    ContinuousOn.intervalIntegrable (continuousOn_const.div continuousOn_id
      (fun t ht => ne_of_gt (hmem t ht)))
  have hterm : ∀ i ∈ Finset.range n, IntervalIntegrable
      (fun t : ℝ => ((be / (al + be * c)) ^ (i + 1) / ((i : ℝ) + 1)) *
        ((c - t) ^ (i + 1) / t)) volume a b := by
    intro i _
    refine ContinuousOn.intervalIntegrable ?_
    refine continuousOn_const.mul ?_
    have hbase : ContinuousOn (fun t : ℝ => c - t) (uIcc a b) :=
      continuousOn_const.sub continuousOn_id
    exact (hbase.pow (i + 1)).div continuousOn_id (fun t ht => ne_of_gt (hmem t ht))
  have hsum_eq : ∀ t ∈ uIcc a b,
      (∑ i ∈ Finset.range n, (be * (c - t) / (al + be * c)) ^ (i + 1) / ((i : ℝ) + 1)) / t =
      ∑ i ∈ Finset.range n, ((be / (al + be * c)) ^ (i + 1) / ((i : ℝ) + 1)) *
        ((c - t) ^ (i + 1) / t) := by
    intro t ht
    have ht0 : t ≠ 0 := ne_of_gt (hmem t ht)
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    have hp1 : (be * (c - t)) ^ (i + 1) = be ^ (i + 1) * (c - t) ^ (i + 1) := by
      rw [mul_pow]
    have hp2 : (be / (al + be * c)) ^ (i + 1) = be ^ (i + 1) / (al + be * c) ^ (i + 1) := by
      rw [div_pow]
    rw [div_pow, hp1, hp2]
    field_simp
  have hcontS : ContinuousOn (fun t : ℝ =>
      (∑ i ∈ Finset.range n, (be * (c - t) / (al + be * c)) ^ (i + 1) / ((i : ℝ) + 1)) / t)
      (uIcc a b) := by
    refine ContinuousOn.div ?_ continuousOn_id (fun t ht => ne_of_gt (hmem t ht))
    refine continuousOn_finsetSum _ (fun i _ => ?_)
    exact ((((continuousOn_const.mul (continuousOn_const.sub continuousOn_id)).div_const
      (al + be * c)).pow (i + 1)).div_const ((i : ℝ) + 1))
  have hseries : (∫ t in a..b,
      (∑ i ∈ Finset.range n, (be * (c - t) / (al + be * c)) ^ (i + 1) / ((i : ℝ) + 1)) / t) =
      ∑ i ∈ Finset.range n, ((be / (al + be * c)) ^ (i + 1) / ((i : ℝ) + 1)) *
        (∫ t in a..b, (c - t) ^ (i + 1) / t) := by
    rw [intervalIntegral.integral_congr hsum_eq]
    rw [intervalIntegral.integral_finsetSum hterm]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [intervalIntegral.integral_const_mul]
  constructor
  · -- lower bound
    have hpt : ∀ t ∈ uIcc a b,
        (log (al + be * c) -
            (∑ i ∈ Finset.range n, (be * (c - t) / (al + be * c)) ^ (i + 1) / ((i : ℝ) + 1)) -
            r ^ (n + 1) / (1 - r)) / t ≤ log (al + be * t) / t := by
      intro t ht
      exact div_le_div_of_nonneg_right ((log_affine_pointwise hc hr0 hr1 (hxr t ht) n).1)
        (hmem t ht).le
    have hcont1 : ContinuousOn (fun t : ℝ =>
        (log (al + be * c) -
          (∑ i ∈ Finset.range n, (be * (c - t) / (al + be * c)) ^ (i + 1) / ((i : ℝ) + 1)) -
          r ^ (n + 1) / (1 - r)) / t) (uIcc a b) := by
      refine ContinuousOn.div ?_ continuousOn_id (fun t ht => ne_of_gt (hmem t ht))
      refine (continuousOn_const.sub ?_).sub continuousOn_const
      refine continuousOn_finsetSum _ (fun i _ => ?_)
      exact ((((continuousOn_const.mul (continuousOn_const.sub continuousOn_id)).div_const
        (al + be * c)).pow (i + 1)).div_const ((i : ℝ) + 1))
    have hcont2 : ContinuousOn (fun t : ℝ => log (al + be * t) / t) (uIcc a b) := by
      refine ContinuousOn.div ?_ continuousOn_id (fun t ht => ne_of_gt (hmem t ht))
      refine Real.continuousOn_log.comp (continuousOn_const.add (continuousOn_const.mul
        continuousOn_id)) ?_
      intro t ht
      have h2 := hxr t ht
      have hxlt : be * (c - t) / (al + be * c) < 1 :=
        lt_of_le_of_lt (le_abs_self _) (lt_of_le_of_lt h2 hr1)
      have harg : al + be * t = (al + be * c) * (1 - be * (c - t) / (al + be * c)) := by
        field_simp; ring
      have hpos : (0 : ℝ) < al + be * t := by
        rw [harg]
        exact mul_pos hc (by linarith)
      simpa using hpos.ne'
    rw [uIcc_of_le hab] at hpt
    have hmono := intervalIntegral.integral_mono_on (μ := volume) hab
      hcont1.intervalIntegrable hcont2.intervalIntegrable hpt
    have hcomp : (∫ t in a..b,
        (log (al + be * c) -
          (∑ i ∈ Finset.range n, (be * (c - t) / (al + be * c)) ^ (i + 1) / ((i : ℝ) + 1)) -
          r ^ (n + 1) / (1 - r)) / t) =
        (log (al + be * c) - r ^ (n + 1) / (1 - r)) * log (b / a) -
          ∑ i ∈ Finset.range n, ((be / (al + be * c)) ^ (i + 1) / ((i : ℝ) + 1)) *
            (∫ t in a..b, (c - t) ^ (i + 1) / t) := by
      have hcongr : ∀ t ∈ uIcc a b,
          (log (al + be * c) -
            (∑ i ∈ Finset.range n, (be * (c - t) / (al + be * c)) ^ (i + 1) / ((i : ℝ) + 1)) -
            r ^ (n + 1) / (1 - r)) / t =
          (log (al + be * c) - r ^ (n + 1) / (1 - r)) * (1 / t) -
            (∑ i ∈ Finset.range n, (be * (c - t) / (al + be * c)) ^ (i + 1) / ((i : ℝ) + 1)) / t := by
        intro t ht
        have ht0 : t ≠ 0 := ne_of_gt (hmem t ht)
        field_simp
        ring
      rw [intervalIntegral.integral_congr hcongr]
      rw [intervalIntegral.integral_sub (hinv.const_mul _) hcontS.intervalIntegrable]
      rw [intervalIntegral.integral_const_mul, integral_one_div_exp ha hab, hseries]
    linarith [hmono, hcomp]
  · -- upper bound
    have hpt : ∀ t ∈ uIcc a b,
        log (al + be * t) / t ≤
          (log (al + be * c) -
            (∑ i ∈ Finset.range n, (be * (c - t) / (al + be * c)) ^ (i + 1) / ((i : ℝ) + 1)) +
            r ^ (n + 1) / (1 - r)) / t := by
      intro t ht
      exact div_le_div_of_nonneg_right ((log_affine_pointwise hc hr0 hr1 (hxr t ht) n).2)
        (hmem t ht).le
    have hcont1 : ContinuousOn (fun t : ℝ =>
        (log (al + be * c) -
          (∑ i ∈ Finset.range n, (be * (c - t) / (al + be * c)) ^ (i + 1) / ((i : ℝ) + 1)) +
          r ^ (n + 1) / (1 - r)) / t) (uIcc a b) := by
      refine ContinuousOn.div ?_ continuousOn_id (fun t ht => ne_of_gt (hmem t ht))
      refine (continuousOn_const.sub ?_).add continuousOn_const
      refine continuousOn_finsetSum _ (fun i _ => ?_)
      exact ((((continuousOn_const.mul (continuousOn_const.sub continuousOn_id)).div_const
        (al + be * c)).pow (i + 1)).div_const ((i : ℝ) + 1))
    have hcont2 : ContinuousOn (fun t : ℝ => log (al + be * t) / t) (uIcc a b) := by
      refine ContinuousOn.div ?_ continuousOn_id (fun t ht => ne_of_gt (hmem t ht))
      refine Real.continuousOn_log.comp (continuousOn_const.add (continuousOn_const.mul
        continuousOn_id)) ?_
      intro t ht
      have h2 := hxr t ht
      have hxlt : be * (c - t) / (al + be * c) < 1 :=
        lt_of_le_of_lt (le_abs_self _) (lt_of_le_of_lt h2 hr1)
      have harg : al + be * t = (al + be * c) * (1 - be * (c - t) / (al + be * c)) := by
        field_simp; ring
      have hpos : (0 : ℝ) < al + be * t := by
        rw [harg]
        exact mul_pos hc (by linarith)
      simpa using hpos.ne'
    rw [uIcc_of_le hab] at hpt
    have hmono := intervalIntegral.integral_mono_on (μ := volume) hab
      hcont2.intervalIntegrable hcont1.intervalIntegrable hpt
    have hcomp : (∫ t in a..b,
        (log (al + be * c) -
          (∑ i ∈ Finset.range n, (be * (c - t) / (al + be * c)) ^ (i + 1) / ((i : ℝ) + 1)) +
          r ^ (n + 1) / (1 - r)) / t) =
        (log (al + be * c) + r ^ (n + 1) / (1 - r)) * log (b / a) -
          ∑ i ∈ Finset.range n, ((be / (al + be * c)) ^ (i + 1) / ((i : ℝ) + 1)) *
            (∫ t in a..b, (c - t) ^ (i + 1) / t) := by
      have hcongr : ∀ t ∈ uIcc a b,
          (log (al + be * c) -
            (∑ i ∈ Finset.range n, (be * (c - t) / (al + be * c)) ^ (i + 1) / ((i : ℝ) + 1)) +
            r ^ (n + 1) / (1 - r)) / t =
          (log (al + be * c) + r ^ (n + 1) / (1 - r)) * (1 / t) -
            (∑ i ∈ Finset.range n, (be * (c - t) / (al + be * c)) ^ (i + 1) / ((i : ℝ) + 1)) / t := by
        intro t ht
        have ht0 : t ≠ 0 := ne_of_gt (hmem t ht)
        field_simp
        ring
      rw [intervalIntegral.integral_congr hcongr]
      rw [intervalIntegral.integral_sub (hinv.const_mul _) hcontS.intervalIntegrable]
      rw [intervalIntegral.integral_const_mul, integral_one_div_exp ha hab, hseries]
    linarith [hmono, hcomp]


/-! ## Exact integrals and integrability of the pieces -/

/-- `∫ 1/(sp - t) = log ((sp - p)/(sp - q))` on `[p, q] ⊆ [0, sp)`. -/
private theorem integral_one_div_sp_sub {p q sp : ℝ} (hpq : p ≤ q) (hs : q < sp) :
    (∫ t in p..q, 1 / (sp - t)) = log ((sp - p) / (sp - q)) := by
  rw [intervalIntegral.integral_comp_sub_left (f := fun w : ℝ => 1 / w) sp,
    integral_one_div_exp (by linarith) (by linarith)]

/-- Integrability of `log (al + be * t)/t` on a positive interval. -/
private theorem int_log_div_t {al be p q : ℝ} (ha : 0 < p) (hab : p ≤ q)
    (hpos : ∀ t ∈ uIcc p q, 0 < al + be * t) :
    IntervalIntegrable (fun t : ℝ => log (al + be * t) / t) volume p q := by
  refine ContinuousOn.intervalIntegrable ?_
  have hmem : ∀ t ∈ uIcc p q, (0 : ℝ) < t := by
    intro t ht
    rw [uIcc_of_le hab] at ht
    exact lt_of_lt_of_le ha ht.1
  refine ContinuousOn.div ?_ continuousOn_id (fun t ht => ne_of_gt (hmem t ht))
  refine Real.continuousOn_log.comp (continuousOn_const.add (continuousOn_const.mul
    continuousOn_id)) ?_
  intro t ht
  simpa using (hpos t ht).ne'

/-- Integrability of `log (al + be * t)/(sp - t)` on `[p, q] ⊆ [0, sp)`. -/
private theorem int_log_div_shift {al be p q sp : ℝ} (hab : p ≤ q) (hsp : q < sp)
    (hpos : ∀ t ∈ uIcc p q, 0 < al + be * t) :
    IntervalIntegrable (fun t : ℝ => log (al + be * t) / (sp - t)) volume p q := by
  refine ContinuousOn.intervalIntegrable ?_
  have hmem : ∀ t ∈ uIcc p q, (0 : ℝ) < sp - t := by
    intro t ht
    rw [uIcc_of_le hab] at ht
    linarith [ht.2]
  refine ContinuousOn.div ?_ (continuousOn_const.sub continuousOn_id)
    (fun t ht => ne_of_gt (hmem t ht))
  refine Real.continuousOn_log.comp (continuousOn_const.add (continuousOn_const.mul
    continuousOn_id)) ?_
  intro t ht
  simpa using (hpos t ht).ne'

/-- Integrability of `sigma0 t/(5t)` on `[p, q] ⊆ [1, 11/5]`. -/
private theorem int_sigma0_div_five {p q : ℝ} (hp : (1 : ℝ) ≤ p) (hq : q ≤ 11/5) (hpq : p ≤ q) :
    IntervalIntegrable (fun t : ℝ => sigma0 t / (5 * t)) volume p q := by
  have h2 := sigma0_div_two_integrable_Icc (a := p) (b := q) hp hq hpq
  have := h2.const_mul (2 / 5 : ℝ)
  refine this.congr (fun t _ => ?_)
  field_simp

/-- Integrability of `1/(sp - t)` on `[p, q] ⊆ [0, sp)`. -/
private theorem int_inv_shift {p q sp : ℝ} (hpq : p ≤ q) (hsp : q < sp) :
    IntervalIntegrable (fun t : ℝ => 1 / (sp - t)) volume p q := by
  refine ContinuousOn.intervalIntegrable ?_
  refine ContinuousOn.div continuousOn_const (continuousOn_const.sub continuousOn_id) ?_
  intro t ht
  rw [uIcc_of_le hpq] at ht
  have : (0 : ℝ) < sp - t := by linarith [ht.2]
  exact ne_of_gt this




/-! ## Integrability of the elementary integrands -/

/-- `(5t)⁻¹ log (al + be t)` is interval integrable where the logarithm's argument is positive. -/
private theorem II_t {al be p q : ℝ} (ha : 0 < p) (hab : p ≤ q)
    (hpos : ∀ t ∈ uIcc p q, 0 < al + be * t) :
    IntervalIntegrable (fun t : ℝ => (5 * t)⁻¹ * log (al + be * t)) volume p q := by
  refine ContinuousOn.intervalIntegrable ?_
  have hmem : ∀ t ∈ uIcc p q, (0 : ℝ) < t := by
    intro t ht
    rw [uIcc_of_le hab] at ht
    exact lt_of_lt_of_le ha ht.1
  refine ContinuousOn.mul ?_ ?_
  · refine ContinuousOn.inv₀ ?_ (fun t ht => ?_)
    · exact continuousOn_const.mul continuousOn_id
    · exact ne_of_gt (mul_pos (by norm_num) (hmem t ht))
  · refine Real.continuousOn_log.comp ?_ (fun t ht => (hpos t ht).ne')
    exact continuousOn_const.add (continuousOn_const.mul continuousOn_id)

/-- `(5(sp-t))⁻¹ log (al + be t)` is interval integrable on `[p,q] ⊆ [0, sp)`. -/
private theorem II_s {al be p q : ℝ} (hab : p ≤ q) (hsp : q < 227/50)
    (hpos : ∀ t ∈ uIcc p q, 0 < al + be * t) :
    IntervalIntegrable (fun t : ℝ => (5 * (227/50 - t))⁻¹ * log (al + be * t)) volume p q := by
  refine ContinuousOn.intervalIntegrable ?_
  have hmem : ∀ t ∈ uIcc p q, (0 : ℝ) < 227/50 - t := by
    intro t ht
    rw [uIcc_of_le hab] at ht
    linarith [ht.2]
  refine ContinuousOn.mul ?_ ?_
  · refine ContinuousOn.inv₀ ?_ (fun t ht => ?_)
    · exact continuousOn_const.mul (continuousOn_const.sub continuousOn_id)
    · exact ne_of_gt (mul_pos (by norm_num) (hmem t ht))
  · refine Real.continuousOn_log.comp ?_ (fun t ht => (hpos t ht).ne')
    exact continuousOn_const.add (continuousOn_const.mul continuousOn_id)

/-- Integrability of `c * (5t)⁻¹`. -/
private theorem II_t_const {p q : ℝ} (ha : 0 < p) (hab : p ≤ q) (c : ℝ) :
    IntervalIntegrable (fun t : ℝ => c * (5 * t)⁻¹) volume p q := by
  refine ContinuousOn.intervalIntegrable ?_
  have hmem : ∀ t ∈ uIcc p q, (0 : ℝ) < t := by
    intro t ht
    rw [uIcc_of_le hab] at ht
    exact lt_of_lt_of_le ha ht.1
  refine ContinuousOn.mul continuousOn_const ?_
  refine ContinuousOn.inv₀ ?_ (fun t ht => ?_)
  · exact continuousOn_const.mul continuousOn_id
  · exact ne_of_gt (mul_pos (by norm_num) (hmem t ht))

/-- Integrability of `c * (5(sp-t))⁻¹`. -/
private theorem II_s_const {p q : ℝ} (hab : p ≤ q) (hsp : q < 227/50) (c : ℝ) :
    IntervalIntegrable (fun t : ℝ => c * (5 * (227/50 - t))⁻¹) volume p q := by
  refine ContinuousOn.intervalIntegrable ?_
  have hmem : ∀ t ∈ uIcc p q, (0 : ℝ) < 227/50 - t := by
    intro t ht
    rw [uIcc_of_le hab] at ht
    linarith [ht.2]
  refine ContinuousOn.mul continuousOn_const ?_
  refine ContinuousOn.inv₀ ?_ (fun t ht => ?_)
  · exact continuousOn_const.mul (continuousOn_const.sub continuousOn_id)
  · exact ne_of_gt (mul_pos (by norm_num) (hmem t ht))

/-- `∫ (5t)⁻¹ = (1/5) log (b/a)` on a positive interval. -/
private theorem int_five_inv {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    (∫ t in a..b, (5 * t)⁻¹) = (1/5) * log (b / a) := by
  have h : (∫ t in a..b, (5 * t)⁻¹) = ∫ t in a..b, (1/5 : ℝ) * (1 / t) := by
    refine intervalIntegral.integral_congr (fun t ht => ?_)
    rw [Set.uIcc_of_le hab] at ht
    have ht0 : t ≠ 0 := by linarith [ht.1]
    field_simp
  rw [h, intervalIntegral.integral_const_mul, integral_one_div_exp ha hab]

/-- `∫ (5(sp-t))⁻¹ = (1/5) log ((sp-a)/(sp-b))`. -/
private theorem int_five_inv_shift {a b : ℝ} (hab : a ≤ b) (hb : b < 227/50) :
    (∫ t in a..b, (5 * (227/50 - t))⁻¹) = (1/5) * log ((227/50 - a) / (227/50 - b)) := by
  have h : (∫ t in a..b, (5 * (227/50 - t))⁻¹)
      = ∫ t in a..b, (1/5 : ℝ) * (1 / (227/50 - t)) := by
    refine intervalIntegral.integral_congr (fun t ht => ?_)
    rw [Set.uIcc_of_le hab] at ht
    have ht0 : (227/50 : ℝ) - t ≠ 0 := by linarith [ht.2]
    field_simp
  rw [h, intervalIntegral.integral_const_mul,
    integral_one_div_sp_sub (sp := (227/50 : ℝ)) hab hb]

/-- `tableKernel 0` is the row-0 `Xi2` kernel. -/
private theorem tableKernel_zero_eq (t : ℝ) :
    tableKernel 0 t = Xi2 (tableParams ⟨0, by norm_num⟩) t := by
  simp [tableKernel]

/-- The substitution `t ↦ 227/50 - t` for the `(227/50 - t)⁻¹` weight. -/
private theorem shift_gen {al be al2 be2 p q : ℝ}
    (hsub : ∀ w : ℝ, al + be * (227/50 - w) = al2 + be2 * w) :
    (∫ t in p..q, log (al + be * t) / (227/50 - t))
      = ∫ w in (227/50 - q)..(227/50 - p), log (al2 + be2 * w) / w := by
  have h1 : (∫ t in p..q, log (al + be * t) / (227/50 - t))
      = ∫ t in p..q, (fun w : ℝ => log (al + be * (227/50 - w)) / w) (227/50 - t) := by
    refine intervalIntegral.integral_congr (fun t _ => ?_)
    simp only
    have h2 : (227/50 : ℝ) - (227/50 - t) = t := by ring
    rw [h2]
  rw [h1, intervalIntegral.integral_comp_sub_left
    (f := fun w : ℝ => log (al + be * (227/50 - w)) / w) (227/50)]
  refine intervalIntegral.integral_congr (fun w _ => ?_)
  rw [show al + be * (227/50 - w) = al2 + be2 * w from hsub w]


/-- LEAF: Wu 2004 display 7.1, kernel Xi2 of display 3.22, page 15: the kernel of row 1 is interval integrable on the panel
`[1, 11/5]`; it is a finite sum of window indicators times continuous functions and the
continuous term `σ₀(t)`. MEDIUM. -/
theorem leaf_integrable :
    IntervalIntegrable (tableKernel 0) volume (1 : ℝ) (11/5 : ℝ) := by
  apply (LeanLab.ChenDoubleSieve.Burst8P2.table_kernel_integrable 0).mono_set
  intro t ht
  rw [Set.uIcc_of_le (by norm_num)] at ht
  rw [Set.uIcc_of_le (by norm_num)]
  exact ⟨by linarith [ht.1], by linarith [ht.2]⟩


/-! ## Decimal enclosures of the logarithms -/

/-- Two-sided decimal enclosure of `9607/8700`. -/
private theorem lg0 : (0.09916897376706342365 : ℝ) ≤ log (9607/8700) ∧ log (9607/8700) ≤ (0.09916897376706342366 : ℝ) := by
  have h := log_enclosure (y := (9607/8700 : ℝ)) (x := (907/18307 : ℝ)) (by norm_num) (by norm_num) (by norm_num) 9
  constructor
  · refine le_trans ?_ h.1
    norm_num [Finset.sum_range_succ]
  · refine le_trans h.2 ?_
    norm_num [Finset.sum_range_succ]
/-- Two-sided decimal enclosure of `10514/9607`. -/
private theorem lg1 : (0.09021570296965484850 : ℝ) ≤ log (10514/9607) ∧ log (10514/9607) ≤ (0.09021570296965484851 : ℝ) := by
  have h := log_enclosure (y := (10514/9607 : ℝ)) (x := (907/20121 : ℝ)) (by norm_num) (by norm_num) (by norm_num) 8
  constructor
  · refine le_trans ?_ h.1
    norm_num [Finset.sum_range_succ]
  · refine le_trans h.2 ?_
    norm_num [Finset.sum_range_succ]
/-- Two-sided decimal enclosure of `11421/10514`. -/
private theorem lg2 : (0.08274606367121368501 : ℝ) ≤ log (11421/10514) ∧ log (11421/10514) ≤ (0.08274606367121368502 : ℝ) := by
  have h := log_enclosure (y := (11421/10514 : ℝ)) (x := (907/21935 : ℝ)) (by norm_num) (by norm_num) (by norm_num) 8
  constructor
  · refine le_trans ?_ h.1
    norm_num [Finset.sum_range_succ]
  · refine le_trans h.2 ?_
    norm_num [Finset.sum_range_succ]
/-- Two-sided decimal enclosure of `293868459/124891400`. -/
private theorem lg3 : (0.85568768917302710113 : ℝ) ≤ log (293868459/124891400) ∧ log (293868459/124891400) ≤ (0.85568768917302710114 : ℝ) := by
  have h := log_enclosure (y := (293868459/249782800 : ℝ)) (x := (44085659/543651259 : ℝ)) (by norm_num) (by norm_num) (by norm_num) 10
  have hy : (293868459/124891400 : ℝ) = (2:ℝ) ^ 1 * (293868459/249782800 : ℝ) := by norm_num
  have hlog : log (293868459/124891400 : ℝ) = (1 : ℝ) * log 2 + log (293868459/249782800 : ℝ) := by
    rw [hy, Real.log_mul (by positivity) (by norm_num), Real.log_pow]
    push_cast
    ring
  constructor
  · rw [hlog]
    refine le_trans ?_ (add_le_add (mul_le_mul_of_nonneg_left b9_log_two_tight.1 (by norm_num)) h.1)
    norm_num [Finset.sum_range_succ]
  · rw [hlog]
    refine le_trans (add_le_add (mul_le_mul_of_nonneg_left b9_log_two_tight.2 (by norm_num)) h.2) ?_
    norm_num [Finset.sum_range_succ]
/-- Two-sided decimal enclosure of `87000928/81976131`. -/
private theorem lg4 : (0.05949066573953063645 : ℝ) ≤ log (87000928/81976131) ∧ log (87000928/81976131) ≤ (0.05949066573953063646 : ℝ) := by
  have h := log_enclosure (y := (87000928/81976131 : ℝ)) (x := (5024797/168977059 : ℝ)) (by norm_num) (by norm_num) (by norm_num) 7
  constructor
  · refine le_trans ?_ h.1
    norm_num [Finset.sum_range_succ]
  · refine le_trans h.2 ?_
    norm_num [Finset.sum_range_succ]
/-- Two-sided decimal enclosure of `146998183/124891400`. -/
private theorem lg5 : (0.16297566648128184167 : ℝ) ≤ log (146998183/124891400) ∧ log (146998183/124891400) ≤ (0.16297566648128184168 : ℝ) := by
  have h := log_enclosure (y := (146998183/124891400 : ℝ)) (x := (22106783/271889583 : ℝ)) (by norm_num) (by norm_num) (by norm_num) 10
  constructor
  · refine le_trans ?_ h.1
    norm_num [Finset.sum_range_succ]
  · refine le_trans h.2 ?_
    norm_num [Finset.sum_range_succ]
/-- Two-sided decimal enclosure of `19 / 10`. -/
private theorem lg6 : (0.64185388617239477599 : ℝ) ≤ log (19 / 10) ∧ log (19 / 10) ≤ (0.64185388617239477600 : ℝ) := by
  have h := log_enclosure (y := (19/10 : ℝ)) (x := (9/29 : ℝ)) (by norm_num) (by norm_num) (by norm_num) 22
  constructor
  · refine le_trans ?_ h.1
    norm_num [Finset.sum_range_succ]
  · refine le_trans h.2 ?_
    norm_num [Finset.sum_range_succ]
/-- Two-sided decimal enclosure of `149938083/62445700`. -/
private theorem lg7 : (0.87592504976224082192 : ℝ) ≤ log (149938083/62445700) ∧ log (149938083/62445700) ≤ (0.87592504976224082193 : ℝ) := by
  have h := log_enclosure (y := (149938083/124891400 : ℝ)) (x := (25046683/274829483 : ℝ)) (by norm_num) (by norm_num) (by norm_num) 11
  have hy : (149938083/62445700 : ℝ) = (2:ℝ) ^ 1 * (149938083/124891400 : ℝ) := by norm_num
  have hlog : log (149938083/62445700 : ℝ) = (1 : ℝ) * log 2 + log (149938083/124891400 : ℝ) := by
    rw [hy, Real.log_mul (by positivity) (by norm_num), Real.log_pow]
    push_cast
    ring
  constructor
  · rw [hlog]
    refine le_trans ?_ (add_le_add (mul_le_mul_of_nonneg_left b9_log_two_tight.1 (by norm_num)) h.1)
    norm_num [Finset.sum_range_succ]
  · rw [hlog]
    refine le_trans (add_le_add (mul_le_mul_of_nonneg_left b9_log_two_tight.2 (by norm_num)) h.2) ?_
    norm_num [Finset.sum_range_succ]
/-- Two-sided decimal enclosure of `193797/191632`. -/
private theorem lg8 : (0.01123435325553937836 : ℝ) ≤ log (193797/191632) ∧ log (193797/191632) ≤ (0.01123435325553937837 : ℝ) := by
  have h := log_enclosure (y := (193797/191632 : ℝ)) (x := (2165/385429 : ℝ)) (by norm_num) (by norm_num) (by norm_num) 5
  constructor
  · refine le_trans ?_ h.1
    norm_num [Finset.sum_range_succ]
  · refine le_trans h.2 ?_
    norm_num [Finset.sum_range_succ]
/-- Two-sided decimal enclosure of `35247619/31222850`. -/
private theorem lg9 : (0.12124778232069238568 : ℝ) ≤ log (35247619/31222850) ∧ log (35247619/31222850) ≤ (0.12124778232069238569 : ℝ) := by
  have h := log_enclosure (y := (35247619/31222850 : ℝ)) (x := (4024769/66470469 : ℝ)) (by norm_num) (by norm_num) (by norm_num) 9
  constructor
  · refine le_trans ?_ h.1
    norm_num [Finset.sum_range_succ]
  · refine le_trans h.2 ?_
    norm_num [Finset.sum_range_succ]
/-- Two-sided decimal enclosure of `23139699/3538000`. -/
private theorem lg10 : (1.87798811816459697913 : ℝ) ≤ log (23139699/3538000) ∧ log (23139699/3538000) ≤ (1.87798811816459697914 : ℝ) := by
  have h := log_enclosure (y := (23139699/14152000 : ℝ)) (x := (8987699/37291699 : ℝ)) (by norm_num) (by norm_num) (by norm_num) 18
  have hy : (23139699/3538000 : ℝ) = (2:ℝ) ^ 2 * (23139699/14152000 : ℝ) := by norm_num
  have hlog : log (23139699/3538000 : ℝ) = (2 : ℝ) * log 2 + log (23139699/14152000 : ℝ) := by
    rw [hy, Real.log_mul (by positivity) (by norm_num), Real.log_pow]
    push_cast
    ring
  constructor
  · rw [hlog]
    refine le_trans ?_ (add_le_add (mul_le_mul_of_nonneg_left b9_log_two_tight.1 (by norm_num)) h.1)
    norm_num [Finset.sum_range_succ]
  · rw [hlog]
    refine le_trans (add_le_add (mul_le_mul_of_nonneg_left b9_log_two_tight.2 (by norm_num)) h.2) ?_
    norm_num [Finset.sum_range_succ]
/-- Two-sided decimal enclosure of `15964229/5118500`. -/
private theorem lg11 : (1.13748910448165913885 : ℝ) ≤ log (15964229/5118500) ∧ log (15964229/5118500) ≤ (1.13748910448165913886 : ℝ) := by
  have h := log_enclosure (y := (15964229/10237000 : ℝ)) (x := (5727229/26201229 : ℝ)) (by norm_num) (by norm_num) (by norm_num) 17
  have hy : (15964229/5118500 : ℝ) = (2:ℝ) ^ 1 * (15964229/10237000 : ℝ) := by norm_num
  have hlog : log (15964229/5118500 : ℝ) = (1 : ℝ) * log 2 + log (15964229/10237000 : ℝ) := by
    rw [hy, Real.log_mul (by positivity) (by norm_num), Real.log_pow]
    push_cast
    ring
  constructor
  · rw [hlog]
    refine le_trans ?_ (add_le_add (mul_le_mul_of_nonneg_left b9_log_two_tight.1 (by norm_num)) h.1)
    norm_num [Finset.sum_range_succ]
  · rw [hlog]
    refine le_trans (add_le_add (mul_le_mul_of_nonneg_left b9_log_two_tight.2 (by norm_num)) h.2) ?_
    norm_num [Finset.sum_range_succ]
/-- Two-sided decimal enclosure of `86565/86132`. -/
private theorem lg12 : (0.00501457358667785360 : ℝ) ≤ log (86565/86132) ∧ log (86565/86132) ≤ (0.00501457358667785361 : ℝ) := by
  have h := log_enclosure (y := (86565/86132 : ℝ)) (x := (433/172697 : ℝ)) (by norm_num) (by norm_num) (by norm_num) 4
  constructor
  · refine le_trans ?_ h.1
    norm_num [Finset.sum_range_succ]
  · refine le_trans h.2 ?_
    norm_num [Finset.sum_range_succ]
/-- Two-sided decimal enclosure of `227 / 50`. -/
private theorem lg13 : (1.51292701205325661639 : ℝ) ≤ log (227 / 50) ∧ log (227 / 50) ≤ (1.51292701205325661640 : ℝ) := by
  have h := log_enclosure (y := (227/200 : ℝ)) (x := (27/427 : ℝ)) (by norm_num) (by norm_num) (by norm_num) 9
  have hy : (227 / 50 : ℝ) = (2:ℝ) ^ 2 * (227/200 : ℝ) := by norm_num
  have hlog : log (227 / 50 : ℝ) = (2 : ℝ) * log 2 + log (227/200 : ℝ) := by
    rw [hy, Real.log_mul (by positivity) (by norm_num), Real.log_pow]
    push_cast
    ring
  constructor
  · rw [hlog]
    refine le_trans ?_ (add_le_add (mul_le_mul_of_nonneg_left b9_log_two_tight.1 (by norm_num)) h.1)
    norm_num [Finset.sum_range_succ]
  · rw [hlog]
    refine le_trans (add_le_add (mul_le_mul_of_nonneg_left b9_log_two_tight.2 (by norm_num)) h.2) ?_
    norm_num [Finset.sum_range_succ]
/-- Two-sided decimal enclosure of `77921/31900`. -/
private theorem lg14 : (0.89308948313669454518 : ℝ) ≤ log (77921/31900) ∧ log (77921/31900) ≤ (0.89308948313669454519 : ℝ) := by
  have h := log_enclosure (y := (77921/63800 : ℝ)) (x := (14121/141721 : ℝ)) (by norm_num) (by norm_num) (by norm_num) 11
  have hy : (77921/31900 : ℝ) = (2:ℝ) ^ 1 * (77921/63800 : ℝ) := by norm_num
  have hlog : log (77921/31900 : ℝ) = (1 : ℝ) * log 2 + log (77921/63800 : ℝ) := by
    rw [hy, Real.log_mul (by positivity) (by norm_num), Real.log_pow]
    push_cast
    ring
  constructor
  · rw [hlog]
    refine le_trans ?_ (add_le_add (mul_le_mul_of_nonneg_left b9_log_two_tight.1 (by norm_num)) h.1)
    norm_num [Finset.sum_range_succ]
  · rw [hlog]
    refine le_trans (add_le_add (mul_le_mul_of_nonneg_left b9_log_two_tight.2 (by norm_num)) h.2) ?_
    norm_num [Finset.sum_range_succ]
/-- Two-sided decimal enclosure of `23548/22473`. -/
private theorem lg15 : (0.04672630253215937644 : ℝ) ≤ log (23548/22473) ∧ log (23548/22473) ≤ (0.04672630253215937645 : ℝ) := by
  have h := log_enclosure (y := (23548/22473 : ℝ)) (x := (1075/46021 : ℝ)) (by norm_num) (by norm_num) (by norm_num) 7
  constructor
  · refine le_trans ?_ h.1
    norm_num [Finset.sum_range_succ]
  · refine le_trans h.2 ?_
    norm_num [Finset.sum_range_succ]
/-- Two-sided decimal enclosure of `17343/15950`. -/
private theorem lg16 : (0.08373013753759514361 : ℝ) ≤ log (17343/15950) ∧ log (17343/15950) ≤ (0.08373013753759514362 : ℝ) := by
  have h := log_enclosure (y := (17343/15950 : ℝ)) (x := (1393/33293 : ℝ)) (by norm_num) (by norm_num) (by norm_num) 8
  constructor
  · refine le_trans ?_ h.1
    norm_num [Finset.sum_range_succ]
  · refine le_trans h.2 ?_
    norm_num [Finset.sum_range_succ]
/-- Two-sided decimal enclosure of `4079113/638000`. -/
private theorem lg17 : (1.85529655845740128718 : ℝ) ≤ log (4079113/638000) ∧ log (4079113/638000) ≤ (1.85529655845740128719 : ℝ) := by
  have h := log_enclosure (y := (4079113/2552000 : ℝ)) (x := (1527113/6631113 : ℝ)) (by norm_num) (by norm_num) (by norm_num) 18
  have hy : (4079113/638000 : ℝ) = (2:ℝ) ^ 2 * (4079113/2552000 : ℝ) := by norm_num
  have hlog : log (4079113/638000 : ℝ) = (2 : ℝ) * log 2 + log (4079113/2552000 : ℝ) := by
    rw [hy, Real.log_mul (by positivity) (by norm_num), Real.log_pow]
    push_cast
    ring
  constructor
  · rw [hlog]
    refine le_trans ?_ (add_le_add (mul_le_mul_of_nonneg_left b9_log_two_tight.1 (by norm_num)) h.1)
    norm_num [Finset.sum_range_succ]
  · rw [hlog]
    refine le_trans (add_le_add (mul_le_mul_of_nonneg_left b9_log_two_tight.2 (by norm_num)) h.2) ?_
    norm_num [Finset.sum_range_succ]
/-- Two-sided decimal enclosure of `481291/159500`. -/
private theorem lg18 : (1.10442815455341821267 : ℝ) ≤ log (481291/159500) ∧ log (481291/159500) ≤ (1.10442815455341821268 : ℝ) := by
  have h := log_enclosure (y := (481291/319000 : ℝ)) (x := (162291/800291 : ℝ)) (by norm_num) (by norm_num) (by norm_num) 16
  have hy : (481291/159500 : ℝ) = (2:ℝ) ^ 1 * (481291/319000 : ℝ) := by norm_num
  have hlog : log (481291/159500 : ℝ) = (1 : ℝ) * log 2 + log (481291/319000 : ℝ) := by
    rw [hy, Real.log_mul (by positivity) (by norm_num), Real.log_pow]
    push_cast
    ring
  constructor
  · rw [hlog]
    refine le_trans ?_ (add_le_add (mul_le_mul_of_nonneg_left b9_log_two_tight.1 (by norm_num)) h.1)
    norm_num [Finset.sum_range_succ]
  · rw [hlog]
    refine le_trans (add_le_add (mul_le_mul_of_nonneg_left b9_log_two_tight.2 (by norm_num)) h.2) ?_
    norm_num [Finset.sum_range_succ]
/-- Two-sided decimal enclosure of `9773/2200`. -/
private theorem lg19 : (1.49116612099242853017 : ℝ) ≤ log (9773/2200) ∧ log (9773/2200) ≤ (1.49116612099242853018 : ℝ) := by
  have h := log_enclosure (y := (9773/8800 : ℝ)) (x := (973/18573 : ℝ)) (by norm_num) (by norm_num) (by norm_num) 9
  have hy : (9773/2200 : ℝ) = (2:ℝ) ^ 2 * (9773/8800 : ℝ) := by norm_num
  have hlog : log (9773/2200 : ℝ) = (2 : ℝ) * log 2 + log (9773/8800 : ℝ) := by
    rw [hy, Real.log_mul (by positivity) (by norm_num), Real.log_pow]
    push_cast
    ring
  constructor
  · rw [hlog]
    refine le_trans ?_ (add_le_add (mul_le_mul_of_nonneg_left b9_log_two_tight.1 (by norm_num)) h.1)
    norm_num [Finset.sum_range_succ]
  · rw [hlog]
    refine le_trans (add_le_add (mul_le_mul_of_nonneg_left b9_log_two_tight.2 (by norm_num)) h.2) ?_
    norm_num [Finset.sum_range_succ]
/-- Two-sided decimal enclosure of `9988/9773`. -/
private theorem lg20 : (0.02176089106082808622 : ℝ) ≤ log (9988/9773) ∧ log (9988/9773) ≤ (0.02176089106082808623 : ℝ) := by
  have h := log_enclosure (y := (9988/9773 : ℝ)) (x := (215/19761 : ℝ)) (by norm_num) (by norm_num) (by norm_num) 6
  constructor
  · refine le_trans ?_ h.1
    norm_num [Finset.sum_range_succ]
  · refine le_trans h.2 ?_
    norm_num [Finset.sum_range_succ]
/-- Two-sided decimal enclosure of `5507/2200`. -/
private theorem lg21 : (0.91756264991607427163 : ℝ) ≤ log (5507/2200) ∧ log (5507/2200) ≤ (0.91756264991607427164 : ℝ) := by
  have h := log_enclosure (y := (5507/4400 : ℝ)) (x := (1107/9907 : ℝ)) (by norm_num) (by norm_num) (by norm_num) 12
  have hy : (5507/2200 : ℝ) = (2:ℝ) ^ 1 * (5507/4400 : ℝ) := by norm_num
  have hlog : log (5507/2200 : ℝ) = (1 : ℝ) * log 2 + log (5507/4400 : ℝ) := by
    rw [hy, Real.log_mul (by positivity) (by norm_num), Real.log_pow]
    push_cast
    ring
  constructor
  · rw [hlog]
    refine le_trans ?_ (add_le_add (mul_le_mul_of_nonneg_left b9_log_two_tight.1 (by norm_num)) h.1)
    norm_num [Finset.sum_range_succ]
  · rw [hlog]
    refine le_trans (add_le_add (mul_le_mul_of_nonneg_left b9_log_two_tight.2 (by norm_num)) h.2) ?_
    norm_num [Finset.sum_range_succ]
/-- Two-sided decimal enclosure of `1683/1624`. -/
private theorem lg22 : (0.03568567346918274656 : ℝ) ≤ log (1683/1624) ∧ log (1683/1624) ≤ (0.03568567346918274657 : ℝ) := by
  have h := log_enclosure (y := (1683/1624 : ℝ)) (x := (59/3307 : ℝ)) (by norm_num) (by norm_num) (by norm_num) 6
  constructor
  · refine le_trans ?_ h.1
    norm_num [Finset.sum_range_succ]
  · refine le_trans h.2 ?_
    norm_num [Finset.sum_range_succ]
/-- Two-sided decimal enclosure of `2259/2200`. -/
private theorem lg23 : (0.02646487712159604749 : ℝ) ≤ log (2259/2200) ∧ log (2259/2200) ≤ (0.02646487712159604750 : ℝ) := by
  have h := log_enclosure (y := (2259/2200 : ℝ)) (x := (59/4459 : ℝ)) (by norm_num) (by norm_num) (by norm_num) 6
  constructor
  · refine le_trans ?_ h.1
    norm_num [Finset.sum_range_succ]
  · refine le_trans h.2 ?_
    norm_num [Finset.sum_range_succ]
/-- Two-sided decimal enclosure of `4481/2200`. -/
private theorem lg24 : (0.71138887543973580463 : ℝ) ≤ log (4481/2200) ∧ log (4481/2200) ≤ (0.71138887543973580464 : ℝ) := by
  have h := log_enclosure (y := (4481/4400 : ℝ)) (x := (81/8881 : ℝ)) (by norm_num) (by norm_num) (by norm_num) 5
  have hy : (4481/2200 : ℝ) = (2:ℝ) ^ 1 * (4481/4400 : ℝ) := by norm_num
  have hlog : log (4481/2200 : ℝ) = (1 : ℝ) * log 2 + log (4481/4400 : ℝ) := by
    rw [hy, Real.log_mul (by positivity) (by norm_num), Real.log_pow]
    push_cast
    ring
  constructor
  · rw [hlog]
    refine le_trans ?_ (add_le_add (mul_le_mul_of_nonneg_left b9_log_two_tight.1 (by norm_num)) h.1)
    norm_num [Finset.sum_range_succ]
  · rw [hlog]
    refine le_trans (add_le_add (mul_le_mul_of_nonneg_left b9_log_two_tight.2 (by norm_num)) h.2) ?_
    norm_num [Finset.sum_range_succ]
/-- Two-sided decimal enclosure of `1359593/220000`. -/
private theorem lg25 : (1.82131312288323571736 : ℝ) ≤ log (1359593/220000) ∧ log (1359593/220000) ≤ (1.82131312288323571737 : ℝ) := by
  have h := log_enclosure (y := (1359593/880000 : ℝ)) (x := (479593/2239593 : ℝ)) (by norm_num) (by norm_num) (by norm_num) 17
  have hy : (1359593/220000 : ℝ) = (2:ℝ) ^ 2 * (1359593/880000 : ℝ) := by norm_num
  have hlog : log (1359593/220000 : ℝ) = (2 : ℝ) * log 2 + log (1359593/880000 : ℝ) := by
    rw [hy, Real.log_mul (by positivity) (by norm_num), Real.log_pow]
    push_cast
    ring
  constructor
  · rw [hlog]
    refine le_trans ?_ (add_le_add (mul_le_mul_of_nonneg_left b9_log_two_tight.1 (by norm_num)) h.1)
    norm_num [Finset.sum_range_succ]
  · rw [hlog]
    refine le_trans (add_le_add (mul_le_mul_of_nonneg_left b9_log_two_tight.2 (by norm_num)) h.2) ?_
    norm_num [Finset.sum_range_succ]
/-- Two-sided decimal enclosure of `157841/55000`. -/
private theorem lg26 : (1.05425501199146988322 : ℝ) ≤ log (157841/55000) ∧ log (157841/55000) ≤ (1.05425501199146988323 : ℝ) := by
  have h := log_enclosure (y := (157841/110000 : ℝ)) (x := (47841/267841 : ℝ)) (by norm_num) (by norm_num) (by norm_num) 15
  have hy : (157841/55000 : ℝ) = (2:ℝ) ^ 1 * (157841/110000 : ℝ) := by norm_num
  have hlog : log (157841/55000 : ℝ) = (1 : ℝ) * log 2 + log (157841/110000 : ℝ) := by
    rw [hy, Real.log_mul (by positivity) (by norm_num), Real.log_pow]
    push_cast
    ring
  constructor
  · rw [hlog]
    refine le_trans ?_ (add_le_add (mul_le_mul_of_nonneg_left b9_log_two_tight.1 (by norm_num)) h.1)
    norm_num [Finset.sum_range_succ]
  · rw [hlog]
    refine le_trans (add_le_add (mul_le_mul_of_nonneg_left b9_log_two_tight.2 (by norm_num)) h.2) ?_
    norm_num [Finset.sum_range_succ]
/-- Two-sided decimal enclosure of `93869/22000`. -/
private theorem lg27 : (1.45085773990305341292 : ℝ) ≤ log (93869/22000) ∧ log (93869/22000) ≤ (1.45085773990305341293 : ℝ) := by
  have h := log_enclosure (y := (93869/88000 : ℝ)) (x := (5869/181869 : ℝ)) (by norm_num) (by norm_num) (by norm_num) 7
  have hy : (93869/22000 : ℝ) = (2:ℝ) ^ 2 * (93869/88000 : ℝ) := by norm_num
  have hlog : log (93869/22000 : ℝ) = (2 : ℝ) * log 2 + log (93869/88000 : ℝ) := by
    rw [hy, Real.log_mul (by positivity) (by norm_num), Real.log_pow]
    push_cast
    ring
  constructor
  · rw [hlog]
    refine le_trans ?_ (add_le_add (mul_le_mul_of_nonneg_left b9_log_two_tight.1 (by norm_num)) h.1)
    norm_num [Finset.sum_range_succ]
  · rw [hlog]
    refine le_trans (add_le_add (mul_le_mul_of_nonneg_left b9_log_two_tight.2 (by norm_num)) h.2) ?_
    norm_num [Finset.sum_range_succ]
/-- Two-sided decimal enclosure of `3370/3311`. -/
private theorem lg28 : (0.01766248579916113588 : ℝ) ≤ log (3370/3311) ∧ log (3370/3311) ≤ (0.01766248579916113589 : ℝ) := by
  have h := log_enclosure (y := (3370/3311 : ℝ)) (x := (59/6681 : ℝ)) (by norm_num) (by norm_num) (by norm_num) 5
  constructor
  · refine le_trans ?_ h.1
    norm_num [Finset.sum_range_succ]
  · refine le_trans h.2 ?_
    norm_num [Finset.sum_range_succ]
/-- Two-sided decimal enclosure of `6 / 5`. -/
private theorem lg29 : (0.18232155679395462621 : ℝ) ≤ log (6 / 5) ∧ log (6 / 5) ≤ (0.18232155679395462622 : ℝ) := by
  have h := log_enclosure (y := (6/5 : ℝ)) (x := (1/11 : ℝ)) (by norm_num) (by norm_num) (by norm_num) 11
  constructor
  · refine le_trans ?_ h.1
    norm_num [Finset.sum_range_succ]
  · refine le_trans h.2 ?_
    norm_num [Finset.sum_range_succ]
/-- Two-sided decimal enclosure of `513/200`. -/
private theorem lg30 : (0.94195847862273285674 : ℝ) ≤ log (513/200) ∧ log (513/200) ≤ (0.94195847862273285675 : ℝ) := by
  have h := log_enclosure (y := (513/400 : ℝ)) (x := (113/913 : ℝ)) (by norm_num) (by norm_num) (by norm_num) 12
  have hy : (513/200 : ℝ) = (2:ℝ) ^ 1 * (513/400 : ℝ) := by norm_num
  have hlog : log (513/200 : ℝ) = (1 : ℝ) * log 2 + log (513/400 : ℝ) := by
    rw [hy, Real.log_mul (by positivity) (by norm_num), Real.log_pow]
    push_cast
    ring
  constructor
  · rw [hlog]
    refine le_trans ?_ (add_le_add (mul_le_mul_of_nonneg_left b9_log_two_tight.1 (by norm_num)) h.1)
    norm_num [Finset.sum_range_succ]
  · rw [hlog]
    refine le_trans (add_le_add (mul_le_mul_of_nonneg_left b9_log_two_tight.2 (by norm_num)) h.2) ?_
    norm_num [Finset.sum_range_succ]
/-- Two-sided decimal enclosure of `160/153`. -/
private theorem lg31 : (0.04473589384139145864 : ℝ) ≤ log (160/153) ∧ log (160/153) ≤ (0.04473589384139145865 : ℝ) := by
  have h := log_enclosure (y := (160/153 : ℝ)) (x := (7/313 : ℝ)) (by norm_num) (by norm_num) (by norm_num) 7
  constructor
  · refine le_trans ?_ h.1
    norm_num [Finset.sum_range_succ]
  · refine le_trans h.2 ?_
    norm_num [Finset.sum_range_succ]
/-- Two-sided decimal enclosure of `79/40`. -/
private theorem lg32 : (0.68056839835308519132 : ℝ) ≤ log (79/40) ∧ log (79/40) ≤ (0.68056839835308519133 : ℝ) := by
  have h := log_enclosure (y := (79/40 : ℝ)) (x := (39/119 : ℝ)) (by norm_num) (by norm_num) (by norm_num) 23
  constructor
  · refine le_trans ?_ h.1
    norm_num [Finset.sum_range_succ]
  · refine le_trans h.2 ?_
    norm_num [Finset.sum_range_succ]
/-- Two-sided decimal enclosure of `23847/4000`. -/
private theorem lg33 : (1.78536406213919465981 : ℝ) ≤ log (23847/4000) ∧ log (23847/4000) ≤ (1.78536406213919465982 : ℝ) := by
  have h := log_enclosure (y := (23847/16000 : ℝ)) (x := (7847/39847 : ℝ)) (by norm_num) (by norm_num) (by norm_num) 16
  have hy : (23847/4000 : ℝ) = (2:ℝ) ^ 2 * (23847/16000 : ℝ) := by norm_num
  have hlog : log (23847/4000 : ℝ) = (2 : ℝ) * log 2 + log (23847/16000 : ℝ) := by
    rw [hy, Real.log_mul (by positivity) (by norm_num), Real.log_pow]
    push_cast
    ring
  constructor
  · rw [hlog]
    refine le_trans ?_ (add_le_add (mul_le_mul_of_nonneg_left b9_log_two_tight.1 (by norm_num)) h.1)
    norm_num [Finset.sum_range_succ]
  · rw [hlog]
    refine le_trans (add_le_add (mul_le_mul_of_nonneg_left b9_log_two_tight.2 (by norm_num)) h.2) ?_
    norm_num [Finset.sum_range_succ]
/-- Two-sided decimal enclosure of `2719/1000`. -/
private theorem lg34 : (1.00026416565033366119 : ℝ) ≤ log (2719/1000) ∧ log (2719/1000) ≤ (1.00026416565033366120 : ℝ) := by
  have h := log_enclosure (y := (2719/2000 : ℝ)) (x := (719/4719 : ℝ)) (by norm_num) (by norm_num) (by norm_num) 14
  have hy : (2719/1000 : ℝ) = (2:ℝ) ^ 1 * (2719/2000 : ℝ) := by norm_num
  have hlog : log (2719/1000 : ℝ) = (1 : ℝ) * log 2 + log (2719/2000 : ℝ) := by
    rw [hy, Real.log_mul (by positivity) (by norm_num), Real.log_pow]
    push_cast
    ring
  constructor
  · rw [hlog]
    refine le_trans ?_ (add_le_add (mul_le_mul_of_nonneg_left b9_log_two_tight.1 (by norm_num)) h.1)
    norm_num [Finset.sum_range_succ]
  · rw [hlog]
    refine le_trans (add_le_add (mul_le_mul_of_nonneg_left b9_log_two_tight.2 (by norm_num)) h.2) ?_
    norm_num [Finset.sum_range_succ]
/-- Two-sided decimal enclosure of `327/80`. -/
private theorem lg35 : (1.40793353622337177950 : ℝ) ≤ log (327/80) ∧ log (327/80) ≤ (1.40793353622337177951 : ℝ) := by
  have h := log_enclosure (y := (327/320 : ℝ)) (x := (7/647 : ℝ)) (by norm_num) (by norm_num) (by norm_num) 6
  have hy : (327/80 : ℝ) = (2:ℝ) ^ 2 * (327/320 : ℝ) := by norm_num
  have hlog : log (327/80 : ℝ) = (2 : ℝ) * log 2 + log (327/320 : ℝ) := by
    rw [hy, Real.log_mul (by positivity) (by norm_num), Real.log_pow]
    push_cast
    ring
  constructor
  · rw [hlog]
    refine le_trans ?_ (add_le_add (mul_le_mul_of_nonneg_left b9_log_two_tight.1 (by norm_num)) h.1)
    norm_num [Finset.sum_range_succ]
  · rw [hlog]
    refine le_trans (add_le_add (mul_le_mul_of_nonneg_left b9_log_two_tight.2 (by norm_num)) h.2) ?_
    norm_num [Finset.sum_range_succ]
/-- Two-sided decimal enclosure of `43/42`. -/
private theorem lg36 : (0.02353049741019411755 : ℝ) ≤ log (43/42) ∧ log (43/42) ≤ (0.02353049741019411756 : ℝ) := by
  have h := log_enclosure (y := (43/42 : ℝ)) (x := (1/85 : ℝ)) (by norm_num) (by norm_num) (by norm_num) 6
  constructor
  · refine le_trans ?_ h.1
    norm_num [Finset.sum_range_succ]
  · refine le_trans h.2 ?_
    norm_num [Finset.sum_range_succ]
/-- Two-sided decimal enclosure of `4807 / 1000`. -/
private theorem lg37 : (1.57007318891182364282 : ℝ) ≤ log (4807 / 1000) ∧ log (4807 / 1000) ≤ (1.57007318891182364283 : ℝ) := by
  have h := log_enclosure (y := (4807/4000 : ℝ)) (x := (807/8807 : ℝ)) (by norm_num) (by norm_num) (by norm_num) 11
  have hy : (4807 / 1000 : ℝ) = (2:ℝ) ^ 2 * (4807/4000 : ℝ) := by norm_num
  have hlog : log (4807 / 1000 : ℝ) = (2 : ℝ) * log 2 + log (4807/4000 : ℝ) := by
    rw [hy, Real.log_mul (by positivity) (by norm_num), Real.log_pow]
    push_cast
    ring
  constructor
  · rw [hlog]
    refine le_trans ?_ (add_le_add (mul_le_mul_of_nonneg_left b9_log_two_tight.1 (by norm_num)) h.1)
    norm_num [Finset.sum_range_succ]
  · rw [hlog]
    refine le_trans (add_le_add (mul_le_mul_of_nonneg_left b9_log_two_tight.2 (by norm_num)) h.2) ?_
    norm_num [Finset.sum_range_succ]
/-- Two-sided decimal enclosure of `8051/3050`. -/
private theorem lg38 : (0.97065471669852343822 : ℝ) ≤ log (8051/3050) ∧ log (8051/3050) ≤ (0.97065471669852343823 : ℝ) := by
  have h := log_enclosure (y := (8051/6100 : ℝ)) (x := (1951/14151 : ℝ)) (by norm_num) (by norm_num) (by norm_num) 13
  have hy : (8051/3050 : ℝ) = (2:ℝ) ^ 1 * (8051/6100 : ℝ) := by norm_num
  have hlog : log (8051/3050 : ℝ) = (1 : ℝ) * log 2 + log (8051/6100 : ℝ) := by
    rw [hy, Real.log_mul (by positivity) (by norm_num), Real.log_pow]
    push_cast
    ring
  constructor
  · rw [hlog]
    refine le_trans ?_ (add_le_add (mul_le_mul_of_nonneg_left b9_log_two_tight.1 (by norm_num)) h.1)
    norm_num [Finset.sum_range_succ]
  · rw [hlog]
    refine le_trans (add_le_add (mul_le_mul_of_nonneg_left b9_log_two_tight.2 (by norm_num)) h.2) ?_
    norm_num [Finset.sum_range_succ]
/-- Two-sided decimal enclosure of `2561/2440`. -/
private theorem lg39 : (0.04839976791227769122 : ℝ) ≤ log (2561/2440) ∧ log (2561/2440) ≤ (0.04839976791227769123 : ℝ) := by
  have h := log_enclosure (y := (2561/2440 : ℝ)) (x := (121/5001 : ℝ)) (by norm_num) (by norm_num) (by norm_num) 7
  constructor
  · refine le_trans ?_ h.1
    norm_num [Finset.sum_range_succ]
  · refine le_trans h.2 ?_
    norm_num [Finset.sum_range_succ]
/-- Two-sided decimal enclosure of `2898/1525`. -/
private theorem lg40 : (0.64202643383911569016 : ℝ) ≤ log (2898/1525) ∧ log (2898/1525) ≤ (0.64202643383911569017 : ℝ) := by
  have h := log_enclosure (y := (2898/1525 : ℝ)) (x := (1373/4423 : ℝ)) (by norm_num) (by norm_num) (by norm_num) 22
  constructor
  · refine le_trans ?_ h.1
    norm_num [Finset.sum_range_succ]
  · refine le_trans h.2 ?_
    norm_num [Finset.sum_range_succ]
/-- Two-sided decimal enclosure of `868969/152500`. -/
private theorem lg41 : (1.74014285539405051409 : ℝ) ≤ log (868969/152500) ∧ log (868969/152500) ≤ (1.74014285539405051410 : ℝ) := by
  have h := log_enclosure (y := (868969/610000 : ℝ)) (x := (258969/1478969 : ℝ)) (by norm_num) (by norm_num) (by norm_num) 15
  have hy : (868969/152500 : ℝ) = (2:ℝ) ^ 2 * (868969/610000 : ℝ) := by norm_num
  have hlog : log (868969/152500 : ℝ) = (2 : ℝ) * log 2 + log (868969/610000 : ℝ) := by
    rw [hy, Real.log_mul (by positivity) (by norm_num), Real.log_pow]
    push_cast
    ring
  constructor
  · rw [hlog]
    refine le_trans ?_ (add_le_add (mul_le_mul_of_nonneg_left b9_log_two_tight.1 (by norm_num)) h.1)
    norm_num [Finset.sum_range_succ]
  · rw [hlog]
    refine le_trans (add_le_add (mul_le_mul_of_nonneg_left b9_log_two_tight.2 (by norm_num)) h.2) ?_
    norm_num [Finset.sum_range_succ]
/-- Two-sided decimal enclosure of `3171/1250`. -/
private theorem lg42 : (0.93090344424200051747 : ℝ) ≤ log (3171/1250) ∧ log (3171/1250) ≤ (0.93090344424200051748 : ℝ) := by
  have h := log_enclosure (y := (3171/2500 : ℝ)) (x := (671/5671 : ℝ)) (by norm_num) (by norm_num) (by norm_num) 12
  have hy : (3171/1250 : ℝ) = (2:ℝ) ^ 1 * (3171/2500 : ℝ) := by norm_num
  have hlog : log (3171/1250 : ℝ) = (1 : ℝ) * log 2 + log (3171/2500 : ℝ) := by
    rw [hy, Real.log_mul (by positivity) (by norm_num), Real.log_pow]
    push_cast
    ring
  constructor
  · rw [hlog]
    refine le_trans ?_ (add_le_add (mul_le_mul_of_nonneg_left b9_log_two_tight.1 (by norm_num)) h.1)
    norm_num [Finset.sum_range_succ]
  · rw [hlog]
    refine le_trans (add_le_add (mul_le_mul_of_nonneg_left b9_log_two_tight.2 (by norm_num)) h.2) ?_
    norm_num [Finset.sum_range_succ]
/-- Two-sided decimal enclosure of `29516/7625`. -/
private theorem lg43 : (1.35350016670264489052 : ℝ) ≤ log (29516/7625) ∧ log (29516/7625) ≤ (1.35350016670264489053 : ℝ) := by
  have h := log_enclosure (y := (14758/7625 : ℝ)) (x := (7133/22383 : ℝ)) (by norm_num) (by norm_num) (by norm_num) 22
  have hy : (29516/7625 : ℝ) = (2:ℝ) ^ 1 * (14758/7625 : ℝ) := by norm_num
  have hlog : log (29516/7625 : ℝ) = (1 : ℝ) * log 2 + log (14758/7625 : ℝ) := by
    rw [hy, Real.log_mul (by positivity) (by norm_num), Real.log_pow]
    push_cast
    ring
  constructor
  · rw [hlog]
    refine le_trans ?_ (add_le_add (mul_le_mul_of_nonneg_left b9_log_two_tight.1 (by norm_num)) h.1)
    norm_num [Finset.sum_range_succ]
  · rw [hlog]
    refine le_trans (add_le_add (mul_le_mul_of_nonneg_left b9_log_two_tight.2 (by norm_num)) h.2) ?_
    norm_num [Finset.sum_range_succ]
/-- Two-sided decimal enclosure of `8967/8725`. -/
private theorem lg44 : (0.02735870388141963795 : ℝ) ≤ log (8967/8725) ∧ log (8967/8725) ≤ (0.02735870388141963796 : ℝ) := by
  have h := log_enclosure (y := (8967/8725 : ℝ)) (x := (121/8846 : ℝ)) (by norm_num) (by norm_num) (by norm_num) 6
  constructor
  · refine le_trans ?_ h.1
    norm_num [Finset.sum_range_succ]
  · refine le_trans h.2 ?_
    norm_num [Finset.sum_range_succ]
/-- Two-sided decimal enclosure of `167595143/62445700`. -/
private theorem lg45 : (0.98725382879755952690 : ℝ) ≤ log (167595143/62445700) ∧ log (167595143/62445700) ≤ (0.98725382879755952691 : ℝ) := by
  have h := log_enclosure (y := (167595143/124891400 : ℝ)) (x := (42703743/292486543 : ℝ)) (by norm_num) (by norm_num) (by norm_num) 13
  have hy : (167595143/62445700 : ℝ) = (2:ℝ) ^ 1 * (167595143/124891400 : ℝ) := by norm_num
  have hlog : log (167595143/62445700 : ℝ) = (1 : ℝ) * log 2 + log (167595143/124891400 : ℝ) := by
    rw [hy, Real.log_mul (by positivity) (by norm_num), Real.log_pow]
    push_cast
    ring
  constructor
  · rw [hlog]
    refine le_trans ?_ (add_le_add (mul_le_mul_of_nonneg_left b9_log_two_tight.1 (by norm_num)) h.1)
    norm_num [Finset.sum_range_succ]
  · rw [hlog]
    refine le_trans (add_le_add (mul_le_mul_of_nonneg_left b9_log_two_tight.2 (by norm_num)) h.2) ?_
    norm_num [Finset.sum_range_succ]
/-- Two-sided decimal enclosure of `52715529/52433914`. -/
private theorem lg46 : (0.00535648435796992933 : ℝ) ≤ log (52715529/52433914) ∧ log (52715529/52433914) ≤ (0.00535648435796992934 : ℝ) := by
  have h := log_enclosure (y := (52715529/52433914 : ℝ)) (x := (281615/105149443 : ℝ)) (by norm_num) (by norm_num) (by norm_num) 4
  constructor
  · refine le_trans ?_ h.1
    norm_num [Finset.sum_range_succ]
  · refine le_trans h.2 ?_
    norm_num [Finset.sum_range_succ]
/-- Two-sided decimal enclosure of `23181667/12489140`. -/
private theorem lg47 : (0.61850228408736369740 : ℝ) ≤ log (23181667/12489140) ∧ log (23181667/12489140) ≤ (0.61850228408736369741 : ℝ) := by
  have h := log_enclosure (y := (23181667/12489140 : ℝ)) (x := (10692527/35670807 : ℝ)) (by norm_num) (by norm_num) (by norm_num) 21
  constructor
  · refine le_trans ?_ h.1
    norm_num [Finset.sum_range_succ]
  · refine le_trans h.2 ?_
    norm_num [Finset.sum_range_succ]
/-- Two-sided decimal enclosure of `19608287/3538000`. -/
private theorem lg48 : (1.71239068726400472920 : ℝ) ≤ log (19608287/3538000) ∧ log (19608287/3538000) ≤ (1.71239068726400472921 : ℝ) := by
  have h := log_enclosure (y := (19608287/14152000 : ℝ)) (x := (5456287/33760287 : ℝ)) (by norm_num) (by norm_num) (by norm_num) 14
  have hy : (19608287/3538000 : ℝ) = (2:ℝ) ^ 2 * (19608287/14152000 : ℝ) := by norm_num
  have hlog : log (19608287/3538000 : ℝ) = (2 : ℝ) * log 2 + log (19608287/14152000 : ℝ) := by
    rw [hy, Real.log_mul (by positivity) (by norm_num), Real.log_pow]
    push_cast
    ring
  constructor
  · rw [hlog]
    refine le_trans ?_ (add_le_add (mul_le_mul_of_nonneg_left b9_log_two_tight.1 (by norm_num)) h.1)
    norm_num [Finset.sum_range_succ]
  · rw [hlog]
    refine le_trans (add_le_add (mul_le_mul_of_nonneg_left b9_log_two_tight.2 (by norm_num)) h.2) ?_
    norm_num [Finset.sum_range_succ]
/-- Two-sided decimal enclosure of `16118843/4306600`. -/
private theorem lg49 : (1.31984023061867257070 : ℝ) ≤ log (16118843/4306600) ∧ log (16118843/4306600) ≤ (1.31984023061867257071 : ℝ) := by
  have h := log_enclosure (y := (16118843/8613200 : ℝ)) (x := (7505643/24732043 : ℝ)) (by norm_num) (by norm_num) (by norm_num) 22
  have hy : (16118843/4306600 : ℝ) = (2:ℝ) ^ 1 * (16118843/8613200 : ℝ) := by norm_num
  have hlog : log (16118843/4306600 : ℝ) = (1 : ℝ) * log 2 + log (16118843/8613200 : ℝ) := by
    rw [hy, Real.log_mul (by positivity) (by norm_num), Real.log_pow]
    push_cast
    ring
  constructor
  · rw [hlog]
    refine le_trans ?_ (add_le_add (mul_le_mul_of_nonneg_left b9_log_two_tight.1 (by norm_num)) h.1)
    norm_num [Finset.sum_range_succ]
  · rw [hlog]
    refine le_trans (add_le_add (mul_le_mul_of_nonneg_left b9_log_two_tight.2 (by norm_num)) h.2) ?_
    norm_num [Finset.sum_range_succ]
/-- Two-sided decimal enclosure of `17863565/17807242`. -/
private theorem lg50 : (0.00315793510401971193 : ℝ) ≤ log (17863565/17807242) ∧ log (17863565/17807242) ≤ (0.00315793510401971194 : ℝ) := by
  have h := log_enclosure (y := (17863565/17807242 : ℝ)) (x := (56323/35670807 : ℝ)) (by norm_num) (by norm_num) (by norm_num) 4
  constructor
  · refine le_trans ?_ h.1
    norm_num [Finset.sum_range_succ]
  · refine le_trans h.2 ?_
    norm_num [Finset.sum_range_succ]
/-- Two-sided decimal enclosure of `36 / 25`. -/
private theorem lg51 : (0.36464311358790925242 : ℝ) ≤ log (36 / 25) ∧ log (36 / 25) ≤ (0.36464311358790925243 : ℝ) := by
  have h := log_enclosure (y := (36/25 : ℝ)) (x := (11/61 : ℝ)) (by norm_num) (by norm_num) (by norm_num) 15
  constructor
  · refine le_trans ?_ h.1
    norm_num [Finset.sum_range_succ]
  · refine le_trans h.2 ?_
    norm_num [Finset.sum_range_succ]
/-- Two-sided decimal enclosure of `14022271/5118500`. -/
private theorem lg52 : (1.00778542399254290567 : ℝ) ≤ log (14022271/5118500) ∧ log (14022271/5118500) ≤ (1.00778542399254290568 : ℝ) := by
  have h := log_enclosure (y := (14022271/10237000 : ℝ)) (x := (3785271/24259271 : ℝ)) (by norm_num) (by norm_num) (by norm_num) 14
  have hy : (14022271/5118500 : ℝ) = (2:ℝ) ^ 1 * (14022271/10237000 : ℝ) := by norm_num
  have hlog : log (14022271/5118500 : ℝ) = (1 : ℝ) * log 2 + log (14022271/10237000 : ℝ) := by
    rw [hy, Real.log_mul (by positivity) (by norm_num), Real.log_pow]
    push_cast
    ring
  constructor
  · rw [hlog]
    refine le_trans ?_ (add_le_add (mul_le_mul_of_nonneg_left b9_log_two_tight.1 (by norm_num)) h.1)
    norm_num [Finset.sum_range_succ]
  · rw [hlog]
    refine le_trans (add_le_add (mul_le_mul_of_nonneg_left b9_log_two_tight.2 (by norm_num)) h.2) ?_
    norm_num [Finset.sum_range_succ]
/-- Two-sided decimal enclosure of `4582826/4320945`. -/
private theorem lg53 : (0.05884171007496260692 : ℝ) ≤ log (4582826/4320945) ∧ log (4582826/4320945) ≤ (0.05884171007496260693 : ℝ) := by
  have h := log_enclosure (y := (4582826/4320945 : ℝ)) (x := (261881/8903771 : ℝ)) (by norm_num) (by norm_num) (by norm_num) 7
  constructor
  · refine le_trans ?_ h.1
    norm_num [Finset.sum_range_succ]
  · refine le_trans h.2 ?_
    norm_num [Finset.sum_range_succ]
/-- Two-sided decimal enclosure of `9215719/5118500`. -/
private theorem lg54 : (0.58804918565961484108 : ℝ) ≤ log (9215719/5118500) ∧ log (9215719/5118500) ≤ (0.58804918565961484109 : ℝ) := by
  have h := log_enclosure (y := (9215719/5118500 : ℝ)) (x := (4097219/14334219 : ℝ)) (by norm_num) (by norm_num) (by norm_num) 21
  constructor
  · refine le_trans ?_ h.1
    norm_num [Finset.sum_range_succ]
  · refine le_trans h.2 ?_
    norm_num [Finset.sum_range_succ]
/-- Two-sided decimal enclosure of `7298050/7036169`. -/
private theorem lg55 : (0.03654334326687745020 : ℝ) ≤ log (7298050/7036169) ∧ log (7298050/7036169) ≤ (0.03654334326687745021 : ℝ) := by
  have h := log_enclosure (y := (7298050/7036169 : ℝ)) (x := (261881/14334219 : ℝ)) (by norm_num) (by norm_num) (by norm_num) 6
  constructor
  · refine le_trans ?_ h.1
    norm_num [Finset.sum_range_succ]
  · refine le_trans h.2 ?_
    norm_num [Finset.sum_range_succ]
/-- Two-sided decimal enclosure of `14546033/5118500`. -/
private theorem lg56 : (1.04445688301701217107 : ℝ) ≤ log (14546033/5118500) ∧ log (14546033/5118500) ≤ (1.04445688301701217108 : ℝ) := by
  have h := log_enclosure (y := (14546033/10237000 : ℝ)) (x := (4309033/24783033 : ℝ)) (by norm_num) (by norm_num) (by norm_num) 15
  have hy : (14546033/5118500 : ℝ) = (2:ℝ) ^ 1 * (14546033/10237000 : ℝ) := by norm_num
  have hlog : log (14546033/5118500 : ℝ) = (1 : ℝ) * log 2 + log (14546033/10237000 : ℝ) := by
    rw [hy, Real.log_mul (by positivity) (by norm_num), Real.log_pow]
    push_cast
    ring
  constructor
  · rw [hlog]
    refine le_trans ?_ (add_le_add (mul_le_mul_of_nonneg_left b9_log_two_tight.1 (by norm_num)) h.1)
    norm_num [Finset.sum_range_succ]
  · rw [hlog]
    refine le_trans (add_le_add (mul_le_mul_of_nonneg_left b9_log_two_tight.2 (by norm_num)) h.2) ?_
    norm_num [Finset.sum_range_succ]
/-- Two-sided decimal enclosure of `4844707/4582826`. -/
private theorem lg57 : (0.05557093038916900323 : ℝ) ≤ log (4844707/4582826) ∧ log (4844707/4582826) ≤ (0.05557093038916900324 : ℝ) := by
  have h := log_enclosure (y := (4844707/4582826 : ℝ)) (x := (261881/9427533 : ℝ)) (by norm_num) (by norm_num) (by norm_num) 7
  constructor
  · refine le_trans ?_ h.1
    norm_num [Finset.sum_range_succ]
  · refine le_trans h.2 ?_
    norm_num [Finset.sum_range_succ]
/-- Two-sided decimal enclosure of `8691957/5118500`. -/
private theorem lg58 : (0.52953668792648527756 : ℝ) ≤ log (8691957/5118500) ∧ log (8691957/5118500) ≤ (0.52953668792648527757 : ℝ) := by
  have h := log_enclosure (y := (8691957/5118500 : ℝ)) (x := (3573457/13810457 : ℝ)) (by norm_num) (by norm_num) (by norm_num) 19
  constructor
  · refine le_trans ?_ h.1
    norm_num [Finset.sum_range_succ]
  · refine le_trans h.2 ?_
    norm_num [Finset.sum_range_succ]
/-- Two-sided decimal enclosure of `7036169/6774288`. -/
private theorem lg59 : (0.03792957692375200400 : ℝ) ≤ log (7036169/6774288) ∧ log (7036169/6774288) ≤ (0.03792957692375200401 : ℝ) := by
  have h := log_enclosure (y := (7036169/6774288 : ℝ)) (x := (261881/13810457 : ℝ)) (by norm_num) (by norm_num) (by norm_num) 6
  constructor
  · refine le_trans ?_ h.1
    norm_num [Finset.sum_range_succ]
  · refine le_trans h.2 ?_
    norm_num [Finset.sum_range_succ]
/-- Two-sided decimal enclosure of `3013959/1023700`. -/
private theorem lg60 : (1.07983098198305546437 : ℝ) ≤ log (3013959/1023700) ∧ log (3013959/1023700) ≤ (1.07983098198305546438 : ℝ) := by
  have h := log_enclosure (y := (3013959/2047400 : ℝ)) (x := (966559/5061359 : ℝ)) (by norm_num) (by norm_num) (by norm_num) 16
  have hy : (3013959/1023700 : ℝ) = (2:ℝ) ^ 1 * (3013959/2047400 : ℝ) := by norm_num
  have hlog : log (3013959/1023700 : ℝ) = (1 : ℝ) * log 2 + log (3013959/2047400 : ℝ) := by
    rw [hy, Real.log_mul (by positivity) (by norm_num), Real.log_pow]
    push_cast
    ring
  constructor
  · rw [hlog]
    refine le_trans ?_ (add_le_add (mul_le_mul_of_nonneg_left b9_log_two_tight.1 (by norm_num)) h.1)
    norm_num [Finset.sum_range_succ]
  · rw [hlog]
    refine le_trans (add_le_add (mul_le_mul_of_nonneg_left b9_log_two_tight.2 (by norm_num)) h.2) ?_
    norm_num [Finset.sum_range_succ]
/-- Two-sided decimal enclosure of `5106588/4844707`. -/
private theorem lg61 : (0.05264470202808513236 : ℝ) ≤ log (5106588/4844707) ∧ log (5106588/4844707) ≤ (0.05264470202808513237 : ℝ) := by
  have h := log_enclosure (y := (5106588/4844707 : ℝ)) (x := (261881/9951295 : ℝ)) (by norm_num) (by norm_num) (by norm_num) 7
  constructor
  · refine le_trans ?_ h.1
    norm_num [Finset.sum_range_succ]
  · refine le_trans h.2 ?_
    norm_num [Finset.sum_range_succ]
/-- Two-sided decimal enclosure of `1633639/1023700`. -/
private theorem lg62 : (0.46738652685298597076 : ℝ) ≤ log (1633639/1023700) ∧ log (1633639/1023700) ≤ (0.46738652685298597077 : ℝ) := by
  have h := log_enclosure (y := (1633639/1023700 : ℝ)) (x := (609939/2657339 : ℝ)) (by norm_num) (by norm_num) (by norm_num) 17
  constructor
  · refine le_trans ?_ h.1
    norm_num [Finset.sum_range_succ]
  · refine le_trans h.2 ?_
    norm_num [Finset.sum_range_succ]
/-- Two-sided decimal enclosure of `6774288/6512407`. -/
private theorem lg63 : (0.03942514224506901214 : ℝ) ≤ log (6774288/6512407) ∧ log (6774288/6512407) ≤ (0.03942514224506901215 : ℝ) := by
  have h := log_enclosure (y := (6774288/6512407 : ℝ)) (x := (261881/13286695 : ℝ)) (by norm_num) (by norm_num) (by norm_num) 7
  constructor
  · refine le_trans ?_ h.1
    norm_num [Finset.sum_range_succ]
  · refine le_trans h.2 ?_
    norm_num [Finset.sum_range_succ]
/-- Two-sided decimal enclosure of `15593557/5118500`. -/
private theorem lg64 : (1.11399638874400402539 : ℝ) ≤ log (15593557/5118500) ∧ log (15593557/5118500) ≤ (1.11399638874400402540 : ℝ) := by
  have h := log_enclosure (y := (15593557/10237000 : ℝ)) (x := (5356557/25830557 : ℝ)) (by norm_num) (by norm_num) (by norm_num) 16
  have hy : (15593557/5118500 : ℝ) = (2:ℝ) ^ 1 * (15593557/10237000 : ℝ) := by norm_num
  have hlog : log (15593557/5118500 : ℝ) = (1 : ℝ) * log 2 + log (15593557/10237000 : ℝ) := by
    rw [hy, Real.log_mul (by positivity) (by norm_num), Real.log_pow]
    push_cast
    ring
  constructor
  · rw [hlog]
    refine le_trans ?_ (add_le_add (mul_le_mul_of_nonneg_left b9_log_two_tight.1 (by norm_num)) h.1)
    norm_num [Finset.sum_range_succ]
  · rw [hlog]
    refine le_trans (add_le_add (mul_le_mul_of_nonneg_left b9_log_two_tight.2 (by norm_num)) h.2) ?_
    norm_num [Finset.sum_range_succ]
/-- Two-sided decimal enclosure of `5368469/5106588`. -/
private theorem lg65 : (0.05001129462455212990 : ℝ) ≤ log (5368469/5106588) ∧ log (5368469/5106588) ≤ (0.05001129462455212991 : ℝ) := by
  have h := log_enclosure (y := (5368469/5106588 : ℝ)) (x := (261881/10475057 : ℝ)) (by norm_num) (by norm_num) (by norm_num) 7
  constructor
  · refine le_trans ?_ h.1
    norm_num [Finset.sum_range_succ]
  · refine le_trans h.2 ?_
    norm_num [Finset.sum_range_succ]
/-- Two-sided decimal enclosure of `7644433/5118500`. -/
private theorem lg66 : (0.40111624313124626053 : ℝ) ≤ log (7644433/5118500) ∧ log (7644433/5118500) ≤ (0.40111624313124626054 : ℝ) := by
  have h := log_enclosure (y := (7644433/5118500 : ℝ)) (x := (2525933/12762933 : ℝ)) (by norm_num) (by norm_num) (by norm_num) 16
  constructor
  · refine le_trans ?_ h.1
    norm_num [Finset.sum_range_succ]
  · refine le_trans h.2 ?_
    norm_num [Finset.sum_range_succ]
/-- Two-sided decimal enclosure of `6512407/6250526`. -/
private theorem lg67 : (0.04104350654013953350 : ℝ) ≤ log (6512407/6250526) ∧ log (6512407/6250526) ≤ (0.04104350654013953351 : ℝ) := by
  have h := log_enclosure (y := (6512407/6250526 : ℝ)) (x := (261881/12762933 : ℝ)) (by norm_num) (by norm_num) (by norm_num) 7
  constructor
  · refine le_trans ?_ h.1
    norm_num [Finset.sum_range_succ]
  · refine le_trans h.2 ?_
    norm_num [Finset.sum_range_succ]
/-- Two-sided decimal enclosure of `16117319/5118500`. -/
private theorem lg68 : (1.14703298073242140525 : ℝ) ≤ log (16117319/5118500) ∧ log (16117319/5118500) ≤ (1.14703298073242140526 : ℝ) := by
  have h := log_enclosure (y := (16117319/10237000 : ℝ)) (x := (5880319/26354319 : ℝ)) (by norm_num) (by norm_num) (by norm_num) 17
  have hy : (16117319/5118500 : ℝ) = (2:ℝ) ^ 1 * (16117319/10237000 : ℝ) := by norm_num
  have hlog : log (16117319/5118500 : ℝ) = (1 : ℝ) * log 2 + log (16117319/10237000 : ℝ) := by
    rw [hy, Real.log_mul (by positivity) (by norm_num), Real.log_pow]
    push_cast
    ring
  constructor
  · rw [hlog]
    refine le_trans ?_ (add_le_add (mul_le_mul_of_nonneg_left b9_log_two_tight.1 (by norm_num)) h.1)
    norm_num [Finset.sum_range_succ]
  · rw [hlog]
    refine le_trans (add_le_add (mul_le_mul_of_nonneg_left b9_log_two_tight.2 (by norm_num)) h.2) ?_
    norm_num [Finset.sum_range_succ]
/-- Two-sided decimal enclosure of `5630350/5368469`. -/
private theorem lg69 : (0.04762884173151812281 : ℝ) ≤ log (5630350/5368469) ∧ log (5630350/5368469) ≤ (0.04762884173151812282 : ℝ) := by
  have h := log_enclosure (y := (5630350/5368469 : ℝ)) (x := (261881/10998819 : ℝ)) (by norm_num) (by norm_num) (by norm_num) 7
  constructor
  · refine le_trans ?_ h.1
    norm_num [Finset.sum_range_succ]
  · refine le_trans h.2 ?_
    norm_num [Finset.sum_range_succ]
/-- Two-sided decimal enclosure of `7120671/5118500`. -/
private theorem lg70 : (0.33014053517877161100 : ℝ) ≤ log (7120671/5118500) ∧ log (7120671/5118500) ≤ (0.33014053517877161101 : ℝ) := by
  have h := log_enclosure (y := (7120671/5118500 : ℝ)) (x := (2002171/12239171 : ℝ)) (by norm_num) (by norm_num) (by norm_num) 14
  constructor
  · refine le_trans ?_ h.1
    norm_num [Finset.sum_range_succ]
  · refine le_trans h.2 ?_
    norm_num [Finset.sum_range_succ]
/-- Two-sided decimal enclosure of `6250526/5988645`. -/
private theorem lg71 : (0.04280044401970283302 : ℝ) ≤ log (6250526/5988645) ∧ log (6250526/5988645) ≤ (0.04280044401970283303 : ℝ) := by
  have h := log_enclosure (y := (6250526/5988645 : ℝ)) (x := (261881/12239171 : ℝ)) (by norm_num) (by norm_num) (by norm_num) 7
  constructor
  · refine le_trans ?_ h.1
    norm_num [Finset.sum_range_succ]
  · refine le_trans h.2 ?_
    norm_num [Finset.sum_range_succ]
/-- Two-sided decimal enclosure of `800000000 / 22972653`. -/
private theorem lg72 : (3.55030721916008248932 : ℝ) ≤ log (800000000 / 22972653) ∧ log (800000000 / 22972653) ≤ (3.55030721916008248933 : ℝ) := by
  have h := log_enclosure (y := (25000000/22972653 : ℝ)) (x := (2027347/47972653 : ℝ)) (by norm_num) (by norm_num) (by norm_num) 8
  have hy : (800000000 / 22972653 : ℝ) = (2:ℝ) ^ 5 * (25000000/22972653 : ℝ) := by norm_num
  have hlog : log (800000000 / 22972653 : ℝ) = (5 : ℝ) * log 2 + log (25000000/22972653 : ℝ) := by
    rw [hy, Real.log_mul (by positivity) (by norm_num), Real.log_pow]
    push_cast
    ring
  constructor
  · rw [hlog]
    refine le_trans ?_ (add_le_add (mul_le_mul_of_nonneg_left b9_log_two_tight.1 (by norm_num)) h.1)
    norm_num [Finset.sum_range_succ]
  · rw [hlog]
    refine le_trans (add_le_add (mul_le_mul_of_nonneg_left b9_log_two_tight.2 (by norm_num)) h.2) ?_
    norm_num [Finset.sum_range_succ]

/-! ## Splitting the window logarithms into affine pieces -/

/-- Splits a window logarithm of `Xi2` on the whole panel `[1, 11/5]`. -/
private theorem W3split {t : ℝ} (h1 : (1:ℝ) ≤ t) (h2 : t ≤ 11/5) :
    log ((t + 1) / (19 / 10 * (253 / 100 - t))) = log (1 + t) - log (19 / 10) - log (253 / 100 - t) := by
  have hA : (t + 1 : ℝ) ≠ 0 := by linarith
  have hC : ((253 / 100 - t : ℝ)) ≠ 0 := by linarith
  have hB : ((19 / 10 : ℝ) * (253 / 100 - t) : ℝ) ≠ 0 := by positivity
  rw [Real.log_div hA hB, Real.log_mul (by positivity) hC]
  ring

/-- Splits a window logarithm of `Xi2` on the whole panel `[1, 11/5]`. -/
private theorem W4split {t : ℝ} (h1 : (1:ℝ) ≤ t) (h2 : t ≤ 11/5) :
    log ((t + 1) / (36 / 25 * (177 / 50 - t))) = log (1 + t) - log (36 / 25) - log (177 / 50 - t) := by
  have hA : (t + 1 : ℝ) ≠ 0 := by linarith
  have hC : ((177 / 50 - t : ℝ)) ≠ 0 := by linarith
  have hB : ((36 / 25 : ℝ) * (177 / 50 - t) : ℝ) ≠ 0 := by positivity
  rw [Real.log_div hA hB, Real.log_mul (by positivity) hC]
  ring

/-- Splits a window logarithm of `Xi2` on the whole panel `[1, 11/5]`. -/
private theorem W5split {t : ℝ} (h1 : (1:ℝ) ≤ t) (h2 : t ≤ 11/5) :
    log ((t + 1) / (6 / 5 * (177 / 50 - t))) = log (1 + t) - log (6 / 5) - log (177 / 50 - t) := by
  have hA : (t + 1 : ℝ) ≠ 0 := by linarith
  have hC : ((177 / 50 - t : ℝ)) ≠ 0 := by linarith
  have hB : ((6 / 5 : ℝ) * (177 / 50 - t) : ℝ) ≠ 0 := by positivity
  rw [Real.log_div hA hB, Real.log_mul (by positivity) hC]
  ring

/-- Splits a window logarithm of `Xi2` on the whole panel `[1, 11/5]`. -/
private theorem W6split {t : ℝ} (h1 : (1:ℝ) ≤ t) (h2 : t ≤ 11/5) :
    log ((t + 1) ^ 2 / (4807 / 1000)) = 2 * log (1 + t) - log (4807 / 1000) := by
  have hA : (t + 1 : ℝ) ≠ 0 := by linarith
  have hP : ((t + 1) ^ 2 : ℝ) ≠ 0 := by positivity
  rw [Real.log_div hP (by norm_num), Real.log_pow]
  push_cast
  ring

/-- Splits a window logarithm of `Xi2` on the whole panel `[1, 11/5]`. -/
private theorem W7split {t : ℝ} (h1 : (1:ℝ) ≤ t) (h2 : t ≤ 11/5) :
    log (51529 / 2500 / ((57431 / 5000 - 353 / 100 * t) * (4086 / 625 - 61 / 25 * t))) = 2 * log (227 / 50) - log (57431 / 5000 - 353 / 100 * t) - log (4086 / 625 - 61 / 25 * t) := by
  have hk : (51529 / 2500 : ℝ) = (227/50) ^ 2 := by norm_num
  have h4 : (0:ℝ) < 57431 / 5000 - 353 / 100 * t := by linarith
  have h5 : (0:ℝ) < 4086 / 625 - 61 / 25 * t := by linarith
  have hP : ((57431 / 5000 - 353 / 100 * t) * (4086 / 625 - 61 / 25 * t)) ≠ 0 :=
    ne_of_gt (mul_pos h4 h5)
  rw [hk, Real.log_div (by positivity) hP, Real.log_mul h4.ne' h5.ne', Real.log_pow]
  push_cast
  ring

/-- Splits a window logarithm of `Xi2` on the whole panel `[1, 11/5]`. -/
private theorem W8split {t : ℝ} (h1 : (1:ℝ) ≤ t) (h2 : t ≤ 11/5) :
    log (227 / 50 * (177 / 50 - t) / (57431 / 5000 - 353 / 100 * t)) = log (227 / 50) + log (177 / 50 - t) - log (57431 / 5000 - 353 / 100 * t) := by
  have h4 : (0:ℝ) < 57431 / 5000 - 353 / 100 * t := by linarith
  have h3 : (0:ℝ) < 177 / 50 - t := by linarith
  have hN : ((227 / 50 : ℝ) * (177 / 50 - t)) ≠ 0 := by positivity
  rw [Real.log_div hN h4.ne', Real.log_mul (by norm_num) h3.ne']
  try ring

/-- Splits a window logarithm of `Xi2` on the whole panel `[1, 11/5]`. -/
private theorem W9split {t : ℝ} (h1 : (1:ℝ) ≤ t) (h2 : t ≤ 11/5) :
    log (227 / 50 / (4313 / 500 - 29 / 10 * t)) = log (227 / 50) - log (4313 / 500 - 29 / 10 * t) := by
  have h6 : (0:ℝ) < 4313 / 500 - 29 / 10 * t := by linarith
  rw [Real.log_div (by norm_num) h6.ne']
  try ring

/-! ## The individual integrals -/

/-- Bounds for `∫ t in (3807/2900 : ℝ)..(750008/538325 : ℝ), (5 * t)⁻¹ * log (1 + t)` by the logarithm series at the midpoint. -/
private theorem in0_lo :
    (0.010178488930 : ℝ) ≤ ∫ t in (3807/2900 : ℝ)..(750008/538325 : ℝ), (5 * t)⁻¹ * log (1 + t) := by
  have hxr : ∀ t ∈ uIcc (3807/2900 : ℝ) (750008/538325 : ℝ), |(1 : ℝ) * ((168977059/124891400 : ℝ) - t) / ((1 : ℝ) + (1 : ℝ) * (168977059/124891400 : ℝ))| ≤ (85493983/5000000000 : ℝ) := by
    intro t ht
    rw [uIcc_of_le (by norm_num)] at ht
    rw [abs_div, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < (1 : ℝ) + (1 : ℝ) * (168977059/124891400 : ℝ)), (by norm_num : |(1 : ℝ)| = (1 : ℝ))]
    rw [div_le_iff₀ (by norm_num : (0:ℝ) < (1 : ℝ) + (1 : ℝ) * (168977059/124891400 : ℝ))]
    have habs : |168977059/124891400 - t| ≤ (750008/538325 - 3807/2900) / 2 := by
      rw [abs_le]
      constructor <;> linarith [ht.1, ht.2]
    nlinarith [habs, abs_nonneg (168977059/124891400 - t)]
  have hmain := (log_affine_div_bounds (al := (1 : ℝ)) (be := (1 : ℝ)) (a := (3807/2900 : ℝ)) (b := (750008/538325 : ℝ)) (c := (168977059/124891400 : ℝ)) (r := (85493983/5000000000 : ℝ)) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hxr 6).1
  have hconv : (∫ t in (3807/2900 : ℝ)..(750008/538325 : ℝ), log ((1 : ℝ) + (1 : ℝ) * t) / t) = ∫ t in (3807/2900 : ℝ)..(750008/538325 : ℝ), log (1 + t) / t := by
    refine intervalIntegral.integral_congr (fun x _ => ?_)
    have hx : (1 : ℝ) + (1 : ℝ) * x = 1 + x := by ring
    rw [hx]
  rw [hconv] at hmain
  have heq : (∫ t in (3807/2900 : ℝ)..(750008/538325 : ℝ), (5 * t)⁻¹ * log (1 + t)) = (1/5) * ∫ t in (3807/2900 : ℝ)..(750008/538325 : ℝ), log (1 + t) / t := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr (fun t ht => ?_)
    rw [Set.uIcc_of_le (by norm_num)] at ht
    have ht0 : t ≠ 0 := by linarith [ht.1]
    field_simp
  rw [heq]
  have hv : log ((1 : ℝ) + (1 : ℝ) * (168977059/124891400 : ℝ)) = log (293868459/124891400) := by
    congr 1
    norm_num
  have hr : ((750008/538325 : ℝ) / (3807/2900 : ℝ)) = (87000928/81976131 : ℝ) := by norm_num
  rw [hv, hr] at hmain
  simp only [integral_sub_pow_div (a := (3807/2900 : ℝ)) (b := (750008/538325 : ℝ)) (c := (168977059/124891400 : ℝ)) (by norm_num) (by norm_num)] at hmain
  simp only [Finset.sum_range_succ] at hmain
  norm_num [Nat.choose] at hmain
  have hY := (lg3).1
  have hX := (lg4).1
  have hX0 : (0:ℝ) < log (87000928/81976131) := by
    have h := (lg4).1
    linarith
  have h3 : (899374211226793556723631696162328465432157606637654402050320678136459587837844986489458077522001805842670441158031579/148367577416074200466933902012927717941019012526961871819426421875000000000000000000000000000000000000000000000000000000 : ℝ) ≤ (log (293868459/124891400) - (33384805738020410802644429378907555031053682820966263327/76789156515625000000000000000000000000000000000000000000000000000000 : ℝ) - (32831962473873369721754057322612493606950504676860427/38642845982006450883072628167370799856425190746594460 : ℝ)) := by linarith
  have hAp : (0:ℝ) < (899374211226793556723631696162328465432157606637654402050320678136459587837844986489458077522001805842670441158031579/148367577416074200466933902012927717941019012526961871819426421875000000000000000000000000000000000000000000000000000000 : ℝ) := by norm_num
  have hBp : (0:ℝ) < (log (293868459/124891400) - (33384805738020410802644429378907555031053682820966263327/76789156515625000000000000000000000000000000000000000000000000000000 : ℝ) - (32831962473873369721754057322612493606950504676860427/38642845982006450883072628167370799856425190746594460 : ℝ)) := by linarith [h3, hAp]
  have h4 : (899374211226793556723631696162328465432157606637654402050320678136459587837844986489458077522001805842670441158031579/148367577416074200466933902012927717941019012526961871819426421875000000000000000000000000000000000000000000000000000000 : ℝ) * (0.05949066573953063645 : ℝ) ≤ (log (293868459/124891400) - (33384805738020410802644429378907555031053682820966263327/76789156515625000000000000000000000000000000000000000000000000000000 : ℝ) - (32831962473873369721754057322612493606950504676860427/38642845982006450883072628167370799856425190746594460 : ℝ)) * log (87000928/81976131) := mul_le_mul h3 hX (by norm_num) (le_of_lt hBp)
  have key : (0.010178488930 : ℝ) ≤ (1/5) * ((899374211226793556723631696162328465432157606637654402050320678136459587837844986489458077522001805842670441158031579/148367577416074200466933902012927717941019012526961871819426421875000000000000000000000000000000000000000000000000000000 : ℝ) * (1189813314790612729/20000000000000000000 : ℝ) - ((-385400033490953809222219882888210739701645824530086/7626877496448641621659071348823184182189182384196275) : ℝ)) := by norm_num
  linarith [hmain, h4, key]

/-- Bounds for `∫ t in (3807/2900 : ℝ)..(750008/538325 : ℝ), (5 * t)⁻¹ * log (1 + t)` by the logarithm series at the midpoint. -/
private theorem in0_hi :
    (∫ t in (3807/2900 : ℝ)..(750008/538325 : ℝ), (5 * t)⁻¹ * log (1 + t)) ≤ (0.010178488931 : ℝ) := by
  have hxr : ∀ t ∈ uIcc (3807/2900 : ℝ) (750008/538325 : ℝ), |(1 : ℝ) * ((168977059/124891400 : ℝ) - t) / ((1 : ℝ) + (1 : ℝ) * (168977059/124891400 : ℝ))| ≤ (85493983/5000000000 : ℝ) := by
    intro t ht
    rw [uIcc_of_le (by norm_num)] at ht
    rw [abs_div, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < (1 : ℝ) + (1 : ℝ) * (168977059/124891400 : ℝ)), (by norm_num : |(1 : ℝ)| = (1 : ℝ))]
    rw [div_le_iff₀ (by norm_num : (0:ℝ) < (1 : ℝ) + (1 : ℝ) * (168977059/124891400 : ℝ))]
    have habs : |168977059/124891400 - t| ≤ (750008/538325 - 3807/2900) / 2 := by
      rw [abs_le]
      constructor <;> linarith [ht.1, ht.2]
    nlinarith [habs, abs_nonneg (168977059/124891400 - t)]
  have hmain := (log_affine_div_bounds (al := (1 : ℝ)) (be := (1 : ℝ)) (a := (3807/2900 : ℝ)) (b := (750008/538325 : ℝ)) (c := (168977059/124891400 : ℝ)) (r := (85493983/5000000000 : ℝ)) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hxr 6).2
  have hconv : (∫ t in (3807/2900 : ℝ)..(750008/538325 : ℝ), log ((1 : ℝ) + (1 : ℝ) * t) / t) = ∫ t in (3807/2900 : ℝ)..(750008/538325 : ℝ), log (1 + t) / t := by
    refine intervalIntegral.integral_congr (fun x _ => ?_)
    have hx : (1 : ℝ) + (1 : ℝ) * x = 1 + x := by ring
    rw [hx]
  rw [hconv] at hmain
  have heq : (∫ t in (3807/2900 : ℝ)..(750008/538325 : ℝ), (5 * t)⁻¹ * log (1 + t)) = (1/5) * ∫ t in (3807/2900 : ℝ)..(750008/538325 : ℝ), log (1 + t) / t := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr (fun t ht => ?_)
    rw [Set.uIcc_of_le (by norm_num)] at ht
    have ht0 : t ≠ 0 := by linarith [ht.1]
    field_simp
  rw [heq]
  have hv : log ((1 : ℝ) + (1 : ℝ) * (168977059/124891400 : ℝ)) = log (293868459/124891400) := by
    congr 1
    norm_num
  have hr : ((750008/538325 : ℝ) / (3807/2900 : ℝ)) = (87000928/81976131 : ℝ) := by norm_num
  rw [hv, hr] at hmain
  simp only [integral_sub_pow_div (a := (3807/2900 : ℝ)) (b := (750008/538325 : ℝ)) (c := (168977059/124891400 : ℝ)) (by norm_num) (by norm_num)] at hmain
  simp only [Finset.sum_range_succ] at hmain
  norm_num [Nat.choose] at hmain
  have hY := (lg3).2
  have hX := (lg4).2
  have hX0 : (0:ℝ) < log (87000928/81976131) := by
    have h := (lg4).1
    linarith
  have h3 : (log (293868459/124891400) + (33384805738020410802644429378907555031053682820966263327/76789156515625000000000000000000000000000000000000000000000000000000 : ℝ) - (32831962473873369721754057322612493606950504676860427/38642845982006450883072628167370799856425190746594460 : ℝ)) ≤ (899374211355801948834660264092788075939484921727466151852080033056738073075757669760541922477998194157329558841968421/148367577416074200466933902012927717941019012526961871819426421875000000000000000000000000000000000000000000000000000000 : ℝ) := by linarith
  have hBp : (0:ℝ) < (899374211355801948834660264092788075939484921727466151852080033056738073075757669760541922477998194157329558841968421/148367577416074200466933902012927717941019012526961871819426421875000000000000000000000000000000000000000000000000000000 : ℝ) := by norm_num
  have s1 : (log (293868459/124891400) + (33384805738020410802644429378907555031053682820966263327/76789156515625000000000000000000000000000000000000000000000000000000 : ℝ) - (32831962473873369721754057322612493606950504676860427/38642845982006450883072628167370799856425190746594460 : ℝ)) * log (87000928/81976131) ≤ (899374211355801948834660264092788075939484921727466151852080033056738073075757669760541922477998194157329558841968421/148367577416074200466933902012927717941019012526961871819426421875000000000000000000000000000000000000000000000000000000 : ℝ) * log (87000928/81976131) := mul_le_mul_of_nonneg_right h3 (le_of_lt hX0)
  have s2 : (899374211355801948834660264092788075939484921727466151852080033056738073075757669760541922477998194157329558841968421/148367577416074200466933902012927717941019012526961871819426421875000000000000000000000000000000000000000000000000000000 : ℝ) * log (87000928/81976131) ≤ (899374211355801948834660264092788075939484921727466151852080033056738073075757669760541922477998194157329558841968421/148367577416074200466933902012927717941019012526961871819426421875000000000000000000000000000000000000000000000000000000 : ℝ) * (0.05949066573953063646 : ℝ) := mul_le_mul_of_nonneg_left (by linarith [hX]) (le_of_lt hBp)
  have h4 := le_trans s1 s2
  have key : (1/5) * ((899374211355801948834660264092788075939484921727466151852080033056738073075757669760541922477998194157329558841968421/148367577416074200466933902012927717941019012526961871819426421875000000000000000000000000000000000000000000000000000000 : ℝ) * (2974533286976531823/50000000000000000000 : ℝ) - ((-385400033490953809222219882888210739701645824530086/7626877496448641621659071348823184182189182384196275) : ℝ)) ≤ (0.010178488931 : ℝ) := by norm_num
  linarith [hmain, h4, key]

/-- Bounds for `∫ t in (3807/2900 : ℝ)..(750008/538325 : ℝ), (5 * t)⁻¹ * log (253/100 - t)` by the logarithm series at the midpoint. -/
private theorem in1_lo :
    (0.001940821026 : ℝ) ≤ ∫ t in (3807/2900 : ℝ)..(750008/538325 : ℝ), (5 * t)⁻¹ * log (253/100 - t) := by
  have hxr : ∀ t ∈ uIcc (3807/2900 : ℝ) (750008/538325 : ℝ), |((-1) : ℝ) * ((168977059/124891400 : ℝ) - t) / ((253/100 : ℝ) + ((-1) : ℝ) * (168977059/124891400 : ℝ))| ≤ (341827151/10000000000 : ℝ) := by
    intro t ht
    rw [uIcc_of_le (by norm_num)] at ht
    rw [abs_div, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < (253/100 : ℝ) + ((-1) : ℝ) * (168977059/124891400 : ℝ)), (by norm_num : |((-1) : ℝ)| = (1 : ℝ))]
    rw [div_le_iff₀ (by norm_num : (0:ℝ) < (253/100 : ℝ) + ((-1) : ℝ) * (168977059/124891400 : ℝ))]
    have habs : |168977059/124891400 - t| ≤ (750008/538325 - 3807/2900) / 2 := by
      rw [abs_le]
      constructor <;> linarith [ht.1, ht.2]
    nlinarith [habs, abs_nonneg (168977059/124891400 - t)]
  have hmain := (log_affine_div_bounds (al := (253/100 : ℝ)) (be := ((-1) : ℝ)) (a := (3807/2900 : ℝ)) (b := (750008/538325 : ℝ)) (c := (168977059/124891400 : ℝ)) (r := (341827151/10000000000 : ℝ)) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hxr 8).1
  have hconv : (∫ t in (3807/2900 : ℝ)..(750008/538325 : ℝ), log ((253/100 : ℝ) + ((-1) : ℝ) * t) / t) = ∫ t in (3807/2900 : ℝ)..(750008/538325 : ℝ), log (253/100 - t) / t := by
    refine intervalIntegral.integral_congr (fun x _ => ?_)
    have hx : (253/100 : ℝ) + ((-1) : ℝ) * x = 253/100 - x := by ring
    rw [hx]
  rw [hconv] at hmain
  have heq : (∫ t in (3807/2900 : ℝ)..(750008/538325 : ℝ), (5 * t)⁻¹ * log (253/100 - t)) = (1/5) * ∫ t in (3807/2900 : ℝ)..(750008/538325 : ℝ), log (253/100 - t) / t := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr (fun t ht => ?_)
    rw [Set.uIcc_of_le (by norm_num)] at ht
    have ht0 : t ≠ 0 := by linarith [ht.1]
    field_simp
  rw [heq]
  have hv : log ((253/100 : ℝ) + ((-1) : ℝ) * (168977059/124891400 : ℝ)) = log (146998183/124891400) := by
    congr 1
    norm_num
  have hr : ((750008/538325 : ℝ) / (3807/2900 : ℝ)) = (87000928/81976131 : ℝ) := by norm_num
  rw [hv, hr] at hmain
  simp only [integral_sub_pow_div (a := (3807/2900 : ℝ)) (b := (750008/538325 : ℝ)) (c := (168977059/124891400 : ℝ)) (by norm_num) (by norm_num)] at hmain
  simp only [Finset.sum_range_succ] at hmain
  norm_num [Nat.choose] at hmain
  have hY := (lg5).1
  have hX := (lg4).1
  have hX0 : (0:ℝ) < log (87000928/81976131) := by
    have h := (lg4).1
    linarith
  have h3 : (3255761236031827227562177769592893191264631113296911463168786085796813724747030176140844257174874804659890231363121311426861729287688395095546841487443893189/4421911038807514257140380254039286245871351368998842376533716720461828063238900000000000000000000000000000000000000000000000000000000000000000000000000000000 : ℝ) ≤ (log (146998183/124891400) - (63717539684740802833964163007586953867067194685372312608254894897854238854351/965817284900000000000000000000000000000000000000000000000000000000000000000000000000000000 : ℝ) - ((-104992833613409976050651857207067301626602780606908446815664978606549/183136545926090176443905979386113438395819762740667528367350996058440) : ℝ)) := by linarith
  have hAp : (0:ℝ) < (3255761236031827227562177769592893191264631113296911463168786085796813724747030176140844257174874804659890231363121311426861729287688395095546841487443893189/4421911038807514257140380254039286245871351368998842376533716720461828063238900000000000000000000000000000000000000000000000000000000000000000000000000000000 : ℝ) := by norm_num
  have hBp : (0:ℝ) < (log (146998183/124891400) - (63717539684740802833964163007586953867067194685372312608254894897854238854351/965817284900000000000000000000000000000000000000000000000000000000000000000000000000000000 : ℝ) - ((-104992833613409976050651857207067301626602780606908446815664978606549/183136545926090176443905979386113438395819762740667528367350996058440) : ℝ)) := by linarith [h3, hAp]
  have h4 : (3255761236031827227562177769592893191264631113296911463168786085796813724747030176140844257174874804659890231363121311426861729287688395095546841487443893189/4421911038807514257140380254039286245871351368998842376533716720461828063238900000000000000000000000000000000000000000000000000000000000000000000000000000000 : ℝ) * (0.05949066573953063645 : ℝ) ≤ (log (146998183/124891400) - (63717539684740802833964163007586953867067194685372312608254894897854238854351/965817284900000000000000000000000000000000000000000000000000000000000000000000000000000000 : ℝ) - ((-104992833613409976050651857207067301626602780606908446815664978606549/183136545926090176443905979386113438395819762740667528367350996058440) : ℝ)) * log (87000928/81976131) := mul_le_mul h3 hX (by norm_num) (le_of_lt hBp)
  have key : (0.001940821026 : ℝ) ≤ (1/5) * ((3255761236031827227562177769592893191264631113296911463168786085796813724747030176140844257174874804659890231363121311426861729287688395095546841487443893189/4421911038807514257140380254039286245871351368998842376533716720461828063238900000000000000000000000000000000000000000000000000000000000000000000000000000000 : ℝ) * (1189813314790612729/20000000000000000000 : ℝ) - (81959368493140205901172759057229038315318599639894512744269572984898/2403667165279933565826265979442738878945134385971261309821481823267025 : ℝ)) := by norm_num
  linarith [hmain, h4, key]

/-- Bounds for `∫ t in (3807/2900 : ℝ)..(750008/538325 : ℝ), (5 * t)⁻¹ * log (253/100 - t)` by the logarithm series at the midpoint. -/
private theorem in1_hi :
    (∫ t in (3807/2900 : ℝ)..(750008/538325 : ℝ), (5 * t)⁻¹ * log (253/100 - t)) ≤ (0.001940821027 : ℝ) := by
  have hxr : ∀ t ∈ uIcc (3807/2900 : ℝ) (750008/538325 : ℝ), |((-1) : ℝ) * ((168977059/124891400 : ℝ) - t) / ((253/100 : ℝ) + ((-1) : ℝ) * (168977059/124891400 : ℝ))| ≤ (341827151/10000000000 : ℝ) := by
    intro t ht
    rw [uIcc_of_le (by norm_num)] at ht
    rw [abs_div, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < (253/100 : ℝ) + ((-1) : ℝ) * (168977059/124891400 : ℝ)), (by norm_num : |((-1) : ℝ)| = (1 : ℝ))]
    rw [div_le_iff₀ (by norm_num : (0:ℝ) < (253/100 : ℝ) + ((-1) : ℝ) * (168977059/124891400 : ℝ))]
    have habs : |168977059/124891400 - t| ≤ (750008/538325 - 3807/2900) / 2 := by
      rw [abs_le]
      constructor <;> linarith [ht.1, ht.2]
    nlinarith [habs, abs_nonneg (168977059/124891400 - t)]
  have hmain := (log_affine_div_bounds (al := (253/100 : ℝ)) (be := ((-1) : ℝ)) (a := (3807/2900 : ℝ)) (b := (750008/538325 : ℝ)) (c := (168977059/124891400 : ℝ)) (r := (341827151/10000000000 : ℝ)) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hxr 8).2
  have hconv : (∫ t in (3807/2900 : ℝ)..(750008/538325 : ℝ), log ((253/100 : ℝ) + ((-1) : ℝ) * t) / t) = ∫ t in (3807/2900 : ℝ)..(750008/538325 : ℝ), log (253/100 - t) / t := by
    refine intervalIntegral.integral_congr (fun x _ => ?_)
    have hx : (253/100 : ℝ) + ((-1) : ℝ) * x = 253/100 - x := by ring
    rw [hx]
  rw [hconv] at hmain
  have heq : (∫ t in (3807/2900 : ℝ)..(750008/538325 : ℝ), (5 * t)⁻¹ * log (253/100 - t)) = (1/5) * ∫ t in (3807/2900 : ℝ)..(750008/538325 : ℝ), log (253/100 - t) / t := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr (fun t ht => ?_)
    rw [Set.uIcc_of_le (by norm_num)] at ht
    have ht0 : t ≠ 0 := by linarith [ht.1]
    field_simp
  rw [heq]
  have hv : log ((253/100 : ℝ) + ((-1) : ℝ) * (168977059/124891400 : ℝ)) = log (146998183/124891400) := by
    congr 1
    norm_num
  have hr : ((750008/538325 : ℝ) / (3807/2900 : ℝ)) = (87000928/81976131 : ℝ) := by norm_num
  rw [hv, hr] at hmain
  simp only [integral_sub_pow_div (a := (3807/2900 : ℝ)) (b := (750008/538325 : ℝ)) (c := (168977059/124891400 : ℝ)) (by norm_num) (by norm_num)] at hmain
  simp only [Finset.sum_range_succ] at hmain
  norm_num [Nat.choose] at hmain
  have hY := (lg5).2
  have hX := (lg4).2
  have hX0 : (0:ℝ) < log (87000928/81976131) := by
    have h := (lg4).1
    linarith
  have h3 : (log (146998183/124891400) + (63717539684740802833964163007586953867067194685372312608254894897854238854351/965817284900000000000000000000000000000000000000000000000000000000000000000000000000000000 : ℝ) - ((-104992833613409976050651857207067301626602780606908446815664978606549/183136545926090176443905979386113438395819762740667528367350996058440) : ℝ)) ≤ (3255761236032410678113035480352005913682822009326940934225095163280439786474394046699588057827440195340109768636878688573138270712311604904453158512556106811/4421911038807514257140380254039286245871351368998842376533716720461828063238900000000000000000000000000000000000000000000000000000000000000000000000000000000 : ℝ) := by linarith
  have hBp : (0:ℝ) < (3255761236032410678113035480352005913682822009326940934225095163280439786474394046699588057827440195340109768636878688573138270712311604904453158512556106811/4421911038807514257140380254039286245871351368998842376533716720461828063238900000000000000000000000000000000000000000000000000000000000000000000000000000000 : ℝ) := by norm_num
  have s1 : (log (146998183/124891400) + (63717539684740802833964163007586953867067194685372312608254894897854238854351/965817284900000000000000000000000000000000000000000000000000000000000000000000000000000000 : ℝ) - ((-104992833613409976050651857207067301626602780606908446815664978606549/183136545926090176443905979386113438395819762740667528367350996058440) : ℝ)) * log (87000928/81976131) ≤ (3255761236032410678113035480352005913682822009326940934225095163280439786474394046699588057827440195340109768636878688573138270712311604904453158512556106811/4421911038807514257140380254039286245871351368998842376533716720461828063238900000000000000000000000000000000000000000000000000000000000000000000000000000000 : ℝ) * log (87000928/81976131) := mul_le_mul_of_nonneg_right h3 (le_of_lt hX0)
  have s2 : (3255761236032410678113035480352005913682822009326940934225095163280439786474394046699588057827440195340109768636878688573138270712311604904453158512556106811/4421911038807514257140380254039286245871351368998842376533716720461828063238900000000000000000000000000000000000000000000000000000000000000000000000000000000 : ℝ) * log (87000928/81976131) ≤ (3255761236032410678113035480352005913682822009326940934225095163280439786474394046699588057827440195340109768636878688573138270712311604904453158512556106811/4421911038807514257140380254039286245871351368998842376533716720461828063238900000000000000000000000000000000000000000000000000000000000000000000000000000000 : ℝ) * (0.05949066573953063646 : ℝ) := mul_le_mul_of_nonneg_left (by linarith [hX]) (le_of_lt hBp)
  have h4 := le_trans s1 s2
  have key : (1/5) * ((3255761236032410678113035480352005913682822009326940934225095163280439786474394046699588057827440195340109768636878688573138270712311604904453158512556106811/4421911038807514257140380254039286245871351368998842376533716720461828063238900000000000000000000000000000000000000000000000000000000000000000000000000000000 : ℝ) * (2974533286976531823/50000000000000000000 : ℝ) - (81959368493140205901172759057229038315318599639894512744269572984898/2403667165279933565826265979442738878945134385971261309821481823267025 : ℝ)) ≤ (0.001940821027 : ℝ) := by norm_num
  linarith [hmain, h4, key]

/-- Bounds for `∫ t in (750008/538325 : ℝ)..(2043/1450 : ℝ), (5 * t)⁻¹ * log (1 + t)` by the logarithm series at the midpoint. -/
private theorem in2_lo :
    (0.001968072474 : ℝ) ≤ ∫ t in (750008/538325 : ℝ)..(2043/1450 : ℝ), (5 * t)⁻¹ * log (1 + t) := by
  have hxr : ∀ t ∈ uIcc (750008/538325 : ℝ) (2043/1450 : ℝ), |(1 : ℝ) * ((87492383/62445700 : ℝ) - t) / ((1 : ℝ) + (1 : ℝ) * (87492383/62445700 : ℝ))| ≤ (32777197/10000000000 : ℝ) := by
    intro t ht
    rw [uIcc_of_le (by norm_num)] at ht
    rw [abs_div, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < (1 : ℝ) + (1 : ℝ) * (87492383/62445700 : ℝ)), (by norm_num : |(1 : ℝ)| = (1 : ℝ))]
    rw [div_le_iff₀ (by norm_num : (0:ℝ) < (1 : ℝ) + (1 : ℝ) * (87492383/62445700 : ℝ))]
    have habs : |87492383/62445700 - t| ≤ (2043/1450 - 750008/538325) / 2 := by
      rw [abs_le]
      constructor <;> linarith [ht.1, ht.2]
    nlinarith [habs, abs_nonneg (87492383/62445700 - t)]
  have hmain := (log_affine_div_bounds (al := (1 : ℝ)) (be := (1 : ℝ)) (a := (750008/538325 : ℝ)) (b := (2043/1450 : ℝ)) (c := (87492383/62445700 : ℝ)) (r := (32777197/10000000000 : ℝ)) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hxr 4).1
  have hconv : (∫ t in (750008/538325 : ℝ)..(2043/1450 : ℝ), log ((1 : ℝ) + (1 : ℝ) * t) / t) = ∫ t in (750008/538325 : ℝ)..(2043/1450 : ℝ), log (1 + t) / t := by
    refine intervalIntegral.integral_congr (fun x _ => ?_)
    have hx : (1 : ℝ) + (1 : ℝ) * x = 1 + x := by ring
    rw [hx]
  rw [hconv] at hmain
  have heq : (∫ t in (750008/538325 : ℝ)..(2043/1450 : ℝ), (5 * t)⁻¹ * log (1 + t)) = (1/5) * ∫ t in (750008/538325 : ℝ)..(2043/1450 : ℝ), log (1 + t) / t := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr (fun t ht => ?_)
    rw [Set.uIcc_of_le (by norm_num)] at ht
    have ht0 : t ≠ 0 := by linarith [ht.1]
    field_simp
  rw [heq]
  have hv : log ((1 : ℝ) + (1 : ℝ) * (87492383/62445700 : ℝ)) = log (149938083/62445700) := by
    congr 1
    norm_num
  have hr : ((2043/1450 : ℝ) / (750008/538325 : ℝ)) = (193797/191632 : ℝ) := by norm_num
  rw [hv, hr] at hmain
  simp only [integral_sub_pow_div (a := (750008/538325 : ℝ)) (b := (2043/1450 : ℝ)) (c := (87492383/62445700 : ℝ)) (by norm_num) (by norm_num)] at hmain
  simp only [Finset.sum_range_succ] at hmain
  norm_num [Nat.choose] at hmain
  have hY := (lg7).1
  have hX := (lg8).1
  have hX0 : (0:ℝ) < log (193797/191632) := by
    have h := (lg8).1
    linarith
  have h3 : (452324680607260064934687059458769951232183899475548760167125748865874781096506001/16791934346458613630317618648242917763219210000000000000000000000000000000000000000 : ℝ) ≤ (log (149938083/62445700) - (37831978727334531095064491170837965757/99672228030000000000000000000000000000000000000000 : ℝ) - (1716363909487986784990665059018275/2021658551636405750002089361129284 : ℝ)) := by linarith
  have hAp : (0:ℝ) < (452324680607260064934687059458769951232183899475548760167125748865874781096506001/16791934346458613630317618648242917763219210000000000000000000000000000000000000000 : ℝ) := by norm_num
  have hBp : (0:ℝ) < (log (149938083/62445700) - (37831978727334531095064491170837965757/99672228030000000000000000000000000000000000000000 : ℝ) - (1716363909487986784990665059018275/2021658551636405750002089361129284 : ℝ)) := by linarith [h3, hAp]
  have h4 : (452324680607260064934687059458769951232183899475548760167125748865874781096506001/16791934346458613630317618648242917763219210000000000000000000000000000000000000000 : ℝ) * (0.01123435325553937836 : ℝ) ≤ (log (149938083/62445700) - (37831978727334531095064491170837965757/99672228030000000000000000000000000000000000000000 : ℝ) - (1716363909487986784990665059018275/2021658551636405750002089361129284 : ℝ)) * log (193797/191632) := mul_le_mul h3 hX (by norm_num) (le_of_lt hBp)
  have key : (0.001968072474 : ℝ) ≤ (1/5) * ((452324680607260064934687059458769951232183899475548760167125748865874781096506001/16791934346458613630317618648242917763219210000000000000000000000000000000000000000 : ℝ) * (280858831388484459/25000000000000000000 : ℝ) - ((-14461543813857061897677702629875/1516243913727304312501567020846963) : ℝ)) := by norm_num
  linarith [hmain, h4, key]

/-- Bounds for `∫ t in (750008/538325 : ℝ)..(2043/1450 : ℝ), (5 * t)⁻¹ * log (1 + t)` by the logarithm series at the midpoint. -/
private theorem in2_hi :
    (∫ t in (750008/538325 : ℝ)..(2043/1450 : ℝ), (5 * t)⁻¹ * log (1 + t)) ≤ (0.001968072475 : ℝ) := by
  have hxr : ∀ t ∈ uIcc (750008/538325 : ℝ) (2043/1450 : ℝ), |(1 : ℝ) * ((87492383/62445700 : ℝ) - t) / ((1 : ℝ) + (1 : ℝ) * (87492383/62445700 : ℝ))| ≤ (32777197/10000000000 : ℝ) := by
    intro t ht
    rw [uIcc_of_le (by norm_num)] at ht
    rw [abs_div, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < (1 : ℝ) + (1 : ℝ) * (87492383/62445700 : ℝ)), (by norm_num : |(1 : ℝ)| = (1 : ℝ))]
    rw [div_le_iff₀ (by norm_num : (0:ℝ) < (1 : ℝ) + (1 : ℝ) * (87492383/62445700 : ℝ))]
    have habs : |87492383/62445700 - t| ≤ (2043/1450 - 750008/538325) / 2 := by
      rw [abs_le]
      constructor <;> linarith [ht.1, ht.2]
    nlinarith [habs, abs_nonneg (87492383/62445700 - t)]
  have hmain := (log_affine_div_bounds (al := (1 : ℝ)) (be := (1 : ℝ)) (a := (750008/538325 : ℝ)) (b := (2043/1450 : ℝ)) (c := (87492383/62445700 : ℝ)) (r := (32777197/10000000000 : ℝ)) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hxr 4).2
  have hconv : (∫ t in (750008/538325 : ℝ)..(2043/1450 : ℝ), log ((1 : ℝ) + (1 : ℝ) * t) / t) = ∫ t in (750008/538325 : ℝ)..(2043/1450 : ℝ), log (1 + t) / t := by
    refine intervalIntegral.integral_congr (fun x _ => ?_)
    have hx : (1 : ℝ) + (1 : ℝ) * x = 1 + x := by ring
    rw [hx]
  rw [hconv] at hmain
  have heq : (∫ t in (750008/538325 : ℝ)..(2043/1450 : ℝ), (5 * t)⁻¹ * log (1 + t)) = (1/5) * ∫ t in (750008/538325 : ℝ)..(2043/1450 : ℝ), log (1 + t) / t := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr (fun t ht => ?_)
    rw [Set.uIcc_of_le (by norm_num)] at ht
    have ht0 : t ≠ 0 := by linarith [ht.1]
    field_simp
  rw [heq]
  have hv : log ((1 : ℝ) + (1 : ℝ) * (87492383/62445700 : ℝ)) = log (149938083/62445700) := by
    congr 1
    norm_num
  have hr : ((2043/1450 : ℝ) / (750008/538325 : ℝ)) = (193797/191632 : ℝ) := by norm_num
  rw [hv, hr] at hmain
  simp only [integral_sub_pow_div (a := (750008/538325 : ℝ)) (b := (2043/1450 : ℝ)) (c := (87492383/62445700 : ℝ)) (by norm_num) (by norm_num)] at hmain
  simp only [Finset.sum_range_succ] at hmain
  norm_num [Nat.choose] at hmain
  have hY := (lg7).2
  have hX := (lg8).2
  have hX0 : (0:ℝ) < log (193797/191632) := by
    have h := (lg8).1
    linarith
  have h3 : (log (149938083/62445700) + (37831978727334531095064491170837965757/99672228030000000000000000000000000000000000000000 : ℝ) - (1716363909487986784990665059018275/2021658551636405750002089361129284 : ℝ)) ≤ (452324680620007288989180143093680245018733120299817568531232751134125218903493999/16791934346458613630317618648242917763219210000000000000000000000000000000000000000 : ℝ) := by linarith
  have hBp : (0:ℝ) < (452324680620007288989180143093680245018733120299817568531232751134125218903493999/16791934346458613630317618648242917763219210000000000000000000000000000000000000000 : ℝ) := by norm_num
  have s1 : (log (149938083/62445700) + (37831978727334531095064491170837965757/99672228030000000000000000000000000000000000000000 : ℝ) - (1716363909487986784990665059018275/2021658551636405750002089361129284 : ℝ)) * log (193797/191632) ≤ (452324680620007288989180143093680245018733120299817568531232751134125218903493999/16791934346458613630317618648242917763219210000000000000000000000000000000000000000 : ℝ) * log (193797/191632) := mul_le_mul_of_nonneg_right h3 (le_of_lt hX0)
  have s2 : (452324680620007288989180143093680245018733120299817568531232751134125218903493999/16791934346458613630317618648242917763219210000000000000000000000000000000000000000 : ℝ) * log (193797/191632) ≤ (452324680620007288989180143093680245018733120299817568531232751134125218903493999/16791934346458613630317618648242917763219210000000000000000000000000000000000000000 : ℝ) * (0.01123435325553937837 : ℝ) := mul_le_mul_of_nonneg_left (by linarith [hX]) (le_of_lt hBp)
  have h4 := le_trans s1 s2
  have key : (1/5) * ((452324680620007288989180143093680245018733120299817568531232751134125218903493999/16791934346458613630317618648242917763219210000000000000000000000000000000000000000 : ℝ) * (1123435325553937837/100000000000000000000 : ℝ) - ((-14461543813857061897677702629875/1516243913727304312501567020846963) : ℝ)) ≤ (0.001968072475 : ℝ) := by norm_num
  linarith [hmain, h4, key]

/-- Bounds for `∫ t in (750008/538325 : ℝ)..(2043/1450 : ℝ), (5 * t)⁻¹ * log (253/100 - t)` by the logarithm series at the midpoint. -/
private theorem in3_lo :
    (0.000272439212 : ℝ) ≤ ∫ t in (750008/538325 : ℝ)..(2043/1450 : ℝ), (5 * t)⁻¹ * log (253/100 - t) := by
  have hxr : ∀ t ∈ uIcc (750008/538325 : ℝ) (2043/1450 : ℝ), |((-1) : ℝ) * ((87492383/62445700 : ℝ) - t) / ((253/100 : ℝ) + ((-1) : ℝ) * (87492383/62445700 : ℝ))| ≤ (69714639/10000000000 : ℝ) := by
    intro t ht
    rw [uIcc_of_le (by norm_num)] at ht
    rw [abs_div, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < (253/100 : ℝ) + ((-1) : ℝ) * (87492383/62445700 : ℝ)), (by norm_num : |((-1) : ℝ)| = (1 : ℝ))]
    rw [div_le_iff₀ (by norm_num : (0:ℝ) < (253/100 : ℝ) + ((-1) : ℝ) * (87492383/62445700 : ℝ))]
    have habs : |87492383/62445700 - t| ≤ (2043/1450 - 750008/538325) / 2 := by
      rw [abs_le]
      constructor <;> linarith [ht.1, ht.2]
    nlinarith [habs, abs_nonneg (87492383/62445700 - t)]
  have hmain := (log_affine_div_bounds (al := (253/100 : ℝ)) (be := ((-1) : ℝ)) (a := (750008/538325 : ℝ)) (b := (2043/1450 : ℝ)) (c := (87492383/62445700 : ℝ)) (r := (69714639/10000000000 : ℝ)) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hxr 5).1
  have hconv : (∫ t in (750008/538325 : ℝ)..(2043/1450 : ℝ), log ((253/100 : ℝ) + ((-1) : ℝ) * t) / t) = ∫ t in (750008/538325 : ℝ)..(2043/1450 : ℝ), log (253/100 - t) / t := by
    refine intervalIntegral.integral_congr (fun x _ => ?_)
    have hx : (253/100 : ℝ) + ((-1) : ℝ) * x = 253/100 - x := by ring
    rw [hx]
  rw [hconv] at hmain
  have heq : (∫ t in (750008/538325 : ℝ)..(2043/1450 : ℝ), (5 * t)⁻¹ * log (253/100 - t)) = (1/5) * ∫ t in (750008/538325 : ℝ)..(2043/1450 : ℝ), log (253/100 - t) / t := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr (fun t ht => ?_)
    rw [Set.uIcc_of_le (by norm_num)] at ht
    have ht0 : t ≠ 0 := by linarith [ht.1]
    field_simp
  rw [heq]
  have hv : log ((253/100 : ℝ) + ((-1) : ℝ) * (87492383/62445700 : ℝ)) = log (35247619/31222850) := by
    congr 1
    norm_num
  have hr : ((2043/1450 : ℝ) / (750008/538325 : ℝ)) = (193797/191632 : ℝ) := by norm_num
  rw [hv, hr] at hmain
  simp only [integral_sub_pow_div (a := (750008/538325 : ℝ)) (b := (2043/1450 : ℝ)) (c := (87492383/62445700 : ℝ)) (by norm_num) (by norm_num)] at hmain
  simp only [Finset.sum_range_succ] at hmain
  norm_num [Nat.choose] at hmain
  have hY := (lg9).1
  have hX := (lg8).1
  have hX0 : (0:ℝ) < log (193797/191632) := by
    have h := (lg8).1
    linarith
  have h3 : (1233047949070755530273786669342570628709538008210493405548656080268735328905780081338971398533/1006395033457709150745370484946169916721386700000000000000000000000000000000000000000000000000 : ℝ) ≤ (log (35247619/31222850) - (114800531021920705285853450487685047417713776161/993028536100000000000000000000000000000000000000000000000000 : ℝ) - ((-358023881163047073168900813249002023/324307307392459663917727122386543040) : ℝ)) := by linarith
  have hAp : (0:ℝ) < (1233047949070755530273786669342570628709538008210493405548656080268735328905780081338971398533/1006395033457709150745370484946169916721386700000000000000000000000000000000000000000000000000 : ℝ) := by norm_num
  have hBp : (0:ℝ) < (log (35247619/31222850) - (114800531021920705285853450487685047417713776161/993028536100000000000000000000000000000000000000000000000000 : ℝ) - ((-358023881163047073168900813249002023/324307307392459663917727122386543040) : ℝ)) := by linarith [h3, hAp]
  have h4 : (1233047949070755530273786669342570628709538008210493405548656080268735328905780081338971398533/1006395033457709150745370484946169916721386700000000000000000000000000000000000000000000000000 : ℝ) * (0.01123435325553937836 : ℝ) ≤ (log (35247619/31222850) - (114800531021920705285853450487685047417713776161/993028536100000000000000000000000000000000000000000000000000 : ℝ) - ((-358023881163047073168900813249002023/324307307392459663917727122386543040) : ℝ)) * log (193797/191632) := mul_le_mul h3 hX (by norm_num) (le_of_lt hBp)
  have key : (0.000272439212 : ℝ) ≤ (1/5) * ((1233047949070755530273786669342570628709538008210493405548656080268735328905780081338971398533/1006395033457709150745370484946169916721386700000000000000000000000000000000000000000000000000 : ℝ) * (280858831388484459/25000000000000000000 : ℝ) - (97165660764663196366899969792828691669/7834502424429453200042080618121271470256 : ℝ)) := by norm_num
  linarith [hmain, h4, key]

/-- Bounds for `∫ t in (750008/538325 : ℝ)..(2043/1450 : ℝ), (5 * t)⁻¹ * log (253/100 - t)` by the logarithm series at the midpoint. -/
private theorem in3_hi :
    (∫ t in (750008/538325 : ℝ)..(2043/1450 : ℝ), (5 * t)⁻¹ * log (253/100 - t)) ≤ (0.000272439213 : ℝ) := by
  have hxr : ∀ t ∈ uIcc (750008/538325 : ℝ) (2043/1450 : ℝ), |((-1) : ℝ) * ((87492383/62445700 : ℝ) - t) / ((253/100 : ℝ) + ((-1) : ℝ) * (87492383/62445700 : ℝ))| ≤ (69714639/10000000000 : ℝ) := by
    intro t ht
    rw [uIcc_of_le (by norm_num)] at ht
    rw [abs_div, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < (253/100 : ℝ) + ((-1) : ℝ) * (87492383/62445700 : ℝ)), (by norm_num : |((-1) : ℝ)| = (1 : ℝ))]
    rw [div_le_iff₀ (by norm_num : (0:ℝ) < (253/100 : ℝ) + ((-1) : ℝ) * (87492383/62445700 : ℝ))]
    have habs : |87492383/62445700 - t| ≤ (2043/1450 - 750008/538325) / 2 := by
      rw [abs_le]
      constructor <;> linarith [ht.1, ht.2]
    nlinarith [habs, abs_nonneg (87492383/62445700 - t)]
  have hmain := (log_affine_div_bounds (al := (253/100 : ℝ)) (be := ((-1) : ℝ)) (a := (750008/538325 : ℝ)) (b := (2043/1450 : ℝ)) (c := (87492383/62445700 : ℝ)) (r := (69714639/10000000000 : ℝ)) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hxr 5).2
  have hconv : (∫ t in (750008/538325 : ℝ)..(2043/1450 : ℝ), log ((253/100 : ℝ) + ((-1) : ℝ) * t) / t) = ∫ t in (750008/538325 : ℝ)..(2043/1450 : ℝ), log (253/100 - t) / t := by
    refine intervalIntegral.integral_congr (fun x _ => ?_)
    have hx : (253/100 : ℝ) + ((-1) : ℝ) * x = 253/100 - x := by ring
    rw [hx]
  rw [hconv] at hmain
  have heq : (∫ t in (750008/538325 : ℝ)..(2043/1450 : ℝ), (5 * t)⁻¹ * log (253/100 - t)) = (1/5) * ∫ t in (750008/538325 : ℝ)..(2043/1450 : ℝ), log (253/100 - t) / t := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr (fun t ht => ?_)
    rw [Set.uIcc_of_le (by norm_num)] at ht
    have ht0 : t ≠ 0 := by linarith [ht.1]
    field_simp
  rw [heq]
  have hv : log ((253/100 : ℝ) + ((-1) : ℝ) * (87492383/62445700 : ℝ)) = log (35247619/31222850) := by
    congr 1
    norm_num
  have hr : ((2043/1450 : ℝ) / (750008/538325 : ℝ)) = (193797/191632 : ℝ) := by norm_num
  rw [hv, hr] at hmain
  simp only [integral_sub_pow_div (a := (750008/538325 : ℝ)) (b := (2043/1450 : ℝ)) (c := (87492383/62445700 : ℝ)) (by norm_num) (by norm_num)] at hmain
  simp only [Finset.sum_range_succ] at hmain
  norm_num [Nat.choose] at hmain
  have hY := (lg9).2
  have hX := (lg8).2
  have hX0 : (0:ℝ) < log (193797/191632) := by
    have h := (lg8).1
    linarith
  have h3 : (log (35247619/31222850) + (114800531021920705285853450487685047417713776161/993028536100000000000000000000000000000000000000000000000000 : ℝ) - ((-358023881163047073168900813249002023/324307307392459663917727122386543040) : ℝ)) ≤ (1233047949070988221853244017425405441493971223636623943020202698731264671094219918661028601467/1006395033457709150745370484946169916721386700000000000000000000000000000000000000000000000000 : ℝ) := by linarith
  have hBp : (0:ℝ) < (1233047949070988221853244017425405441493971223636623943020202698731264671094219918661028601467/1006395033457709150745370484946169916721386700000000000000000000000000000000000000000000000000 : ℝ) := by norm_num
  have s1 : (log (35247619/31222850) + (114800531021920705285853450487685047417713776161/993028536100000000000000000000000000000000000000000000000000 : ℝ) - ((-358023881163047073168900813249002023/324307307392459663917727122386543040) : ℝ)) * log (193797/191632) ≤ (1233047949070988221853244017425405441493971223636623943020202698731264671094219918661028601467/1006395033457709150745370484946169916721386700000000000000000000000000000000000000000000000000 : ℝ) * log (193797/191632) := mul_le_mul_of_nonneg_right h3 (le_of_lt hX0)
  have s2 : (1233047949070988221853244017425405441493971223636623943020202698731264671094219918661028601467/1006395033457709150745370484946169916721386700000000000000000000000000000000000000000000000000 : ℝ) * log (193797/191632) ≤ (1233047949070988221853244017425405441493971223636623943020202698731264671094219918661028601467/1006395033457709150745370484946169916721386700000000000000000000000000000000000000000000000000 : ℝ) * (0.01123435325553937837 : ℝ) := mul_le_mul_of_nonneg_left (by linarith [hX]) (le_of_lt hBp)
  have h4 := le_trans s1 s2
  have key : (1/5) * ((1233047949070988221853244017425405441493971223636623943020202698731264671094219918661028601467/1006395033457709150745370484946169916721386700000000000000000000000000000000000000000000000000 : ℝ) * (1123435325553937837/100000000000000000000 : ℝ) - (97165660764663196366899969792828691669/7834502424429453200042080618121271470256 : ℝ)) ≤ (0.000272439213 : ℝ) := by norm_num
  linarith [hmain, h4, key]

/-- Bounds for `∫ t in (750008/538325 : ℝ)..(2043/1450 : ℝ), (5 * t)⁻¹ * log (57431/5000 - 353/100 * t)` by the logarithm series at the midpoint. -/
private theorem in4_lo :
    (0.004219607499 : ℝ) ≤ ∫ t in (750008/538325 : ℝ)..(2043/1450 : ℝ), (5 * t)⁻¹ * log (57431/5000 - 353/100 * t) := by
  have hxr : ∀ t ∈ uIcc (750008/538325 : ℝ) (2043/1450 : ℝ), |((-353/100) : ℝ) * ((87492383/62445700 : ℝ) - t) / ((57431/5000 : ℝ) + ((-353/100) : ℝ) * (87492383/62445700 : ℝ))| ≤ (42477217/10000000000 : ℝ) := by
    intro t ht
    rw [uIcc_of_le (by norm_num)] at ht
    rw [abs_div, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < (57431/5000 : ℝ) + ((-353/100) : ℝ) * (87492383/62445700 : ℝ)), (by norm_num : |((-353/100) : ℝ)| = (353/100 : ℝ))]
    rw [div_le_iff₀ (by norm_num : (0:ℝ) < (57431/5000 : ℝ) + ((-353/100) : ℝ) * (87492383/62445700 : ℝ))]
    have habs : |87492383/62445700 - t| ≤ (2043/1450 - 750008/538325) / 2 := by
      rw [abs_le]
      constructor <;> linarith [ht.1, ht.2]
    nlinarith [habs, abs_nonneg (87492383/62445700 - t)]
  have hmain := (log_affine_div_bounds (al := (57431/5000 : ℝ)) (be := ((-353/100) : ℝ)) (a := (750008/538325 : ℝ)) (b := (2043/1450 : ℝ)) (c := (87492383/62445700 : ℝ)) (r := (42477217/10000000000 : ℝ)) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hxr 4).1
  have hconv : (∫ t in (750008/538325 : ℝ)..(2043/1450 : ℝ), log ((57431/5000 : ℝ) + ((-353/100) : ℝ) * t) / t) = ∫ t in (750008/538325 : ℝ)..(2043/1450 : ℝ), log (57431/5000 - 353/100 * t) / t := by
    refine intervalIntegral.integral_congr (fun x _ => ?_)
    have hx : (57431/5000 : ℝ) + ((-353/100) : ℝ) * x = 57431/5000 - 353/100 * x := by ring
    rw [hx]
  rw [hconv] at hmain
  have heq : (∫ t in (750008/538325 : ℝ)..(2043/1450 : ℝ), (5 * t)⁻¹ * log (57431/5000 - 353/100 * t)) = (1/5) * ∫ t in (750008/538325 : ℝ)..(2043/1450 : ℝ), log (57431/5000 - 353/100 * t) / t := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr (fun t ht => ?_)
    rw [Set.uIcc_of_le (by norm_num)] at ht
    have ht0 : t ≠ 0 := by linarith [ht.1]
    field_simp
  rw [heq]
  have hv : log ((57431/5000 : ℝ) + ((-353/100) : ℝ) * (87492383/62445700 : ℝ)) = log (23139699/3538000) := by
    congr 1
    norm_num
  have hr : ((2043/1450 : ℝ) / (750008/538325 : ℝ)) = (193797/191632 : ℝ) := by norm_num
  rw [hv, hr] at hmain
  simp only [integral_sub_pow_div (a := (750008/538325 : ℝ)) (b := (2043/1450 : ℝ)) (c := (87492383/62445700 : ℝ)) (by norm_num) (by norm_num)] at hmain
  simp only [Finset.sum_range_succ] at hmain
  norm_num [Nat.choose] at hmain
  have hY := (lg10).1
  have hX := (lg8).1
  have hX0 : (0:ℝ) < log (193797/191632) := by
    have h := (lg8).1
    linarith
  have h3 : (590097077764523215795322000952524868680513581726817684716824418501/244786073532956902989189810000000000000000000000000000000000000000 : ℝ) ≤ (log (23139699/3538000) - (138286656268957692734731477037151725857/99575227830000000000000000000000000000000000000000 : ℝ) - ((-9821097803593504429/18437271914973802500) : ℝ)) := by linarith
  have hAp : (0:ℝ) < (590097077764523215795322000952524868680513581726817684716824418501/244786073532956902989189810000000000000000000000000000000000000000 : ℝ) := by norm_num
  have hBp : (0:ℝ) < (log (23139699/3538000) - (138286656268957692734731477037151725857/99575227830000000000000000000000000000000000000000 : ℝ) - ((-9821097803593504429/18437271914973802500) : ℝ)) := by linarith [h3, hAp]
  have h4 : (590097077764523215795322000952524868680513581726817684716824418501/244786073532956902989189810000000000000000000000000000000000000000 : ℝ) * (0.01123435325553937836 : ℝ) ≤ (log (23139699/3538000) - (138286656268957692734731477037151725857/99575227830000000000000000000000000000000000000000 : ℝ) - ((-9821097803593504429/18437271914973802500) : ℝ)) * log (193797/191632) := mul_le_mul h3 hX (by norm_num) (le_of_lt hBp)
  have key : (0.004219607499 : ℝ) ≤ (1/5) * ((590097077764523215795322000952524868680513581726817684716824418501/244786073532956902989189810000000000000000000000000000000000000000 : ℝ) * (280858831388484459/25000000000000000000 : ℝ) - (182048885000607607/30421498659706774125 : ℝ)) := by norm_num
  linarith [hmain, h4, key]

/-- Bounds for `∫ t in (750008/538325 : ℝ)..(2043/1450 : ℝ), (5 * t)⁻¹ * log (57431/5000 - 353/100 * t)` by the logarithm series at the midpoint. -/
private theorem in4_hi :
    (∫ t in (750008/538325 : ℝ)..(2043/1450 : ℝ), (5 * t)⁻¹ * log (57431/5000 - 353/100 * t)) ≤ (0.004219607500 : ℝ) := by
  have hxr : ∀ t ∈ uIcc (750008/538325 : ℝ) (2043/1450 : ℝ), |((-353/100) : ℝ) * ((87492383/62445700 : ℝ) - t) / ((57431/5000 : ℝ) + ((-353/100) : ℝ) * (87492383/62445700 : ℝ))| ≤ (42477217/10000000000 : ℝ) := by
    intro t ht
    rw [uIcc_of_le (by norm_num)] at ht
    rw [abs_div, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < (57431/5000 : ℝ) + ((-353/100) : ℝ) * (87492383/62445700 : ℝ)), (by norm_num : |((-353/100) : ℝ)| = (353/100 : ℝ))]
    rw [div_le_iff₀ (by norm_num : (0:ℝ) < (57431/5000 : ℝ) + ((-353/100) : ℝ) * (87492383/62445700 : ℝ))]
    have habs : |87492383/62445700 - t| ≤ (2043/1450 - 750008/538325) / 2 := by
      rw [abs_le]
      constructor <;> linarith [ht.1, ht.2]
    nlinarith [habs, abs_nonneg (87492383/62445700 - t)]
  have hmain := (log_affine_div_bounds (al := (57431/5000 : ℝ)) (be := ((-353/100) : ℝ)) (a := (750008/538325 : ℝ)) (b := (2043/1450 : ℝ)) (c := (87492383/62445700 : ℝ)) (r := (42477217/10000000000 : ℝ)) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hxr 4).2
  have hconv : (∫ t in (750008/538325 : ℝ)..(2043/1450 : ℝ), log ((57431/5000 : ℝ) + ((-353/100) : ℝ) * t) / t) = ∫ t in (750008/538325 : ℝ)..(2043/1450 : ℝ), log (57431/5000 - 353/100 * t) / t := by
    refine intervalIntegral.integral_congr (fun x _ => ?_)
    have hx : (57431/5000 : ℝ) + ((-353/100) : ℝ) * x = 57431/5000 - 353/100 * x := by ring
    rw [hx]
  rw [hconv] at hmain
  have heq : (∫ t in (750008/538325 : ℝ)..(2043/1450 : ℝ), (5 * t)⁻¹ * log (57431/5000 - 353/100 * t)) = (1/5) * ∫ t in (750008/538325 : ℝ)..(2043/1450 : ℝ), log (57431/5000 - 353/100 * t) / t := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr (fun t ht => ?_)
    rw [Set.uIcc_of_le (by norm_num)] at ht
    have ht0 : t ≠ 0 := by linarith [ht.1]
    field_simp
  rw [heq]
  have hv : log ((57431/5000 : ℝ) + ((-353/100) : ℝ) * (87492383/62445700 : ℝ)) = log (23139699/3538000) := by
    congr 1
    norm_num
  have hr : ((2043/1450 : ℝ) / (750008/538325 : ℝ)) = (193797/191632 : ℝ) := by norm_num
  rw [hv, hr] at hmain
  simp only [integral_sub_pow_div (a := (750008/538325 : ℝ)) (b := (2043/1450 : ℝ)) (c := (87492383/62445700 : ℝ)) (by norm_num) (by norm_num)] at hmain
  simp only [Finset.sum_range_succ] at hmain
  norm_num [Nat.choose] at hmain
  have hY := (lg10).2
  have hX := (lg8).2
  have hX0 : (0:ℝ) < log (193797/191632) := by
    have h := (lg8).1
    linarith
  have h3 : (log (23139699/3538000) + (138286656268957692734731477037151725857/99575227830000000000000000000000000000000000000000 : ℝ) - ((-9821097803593504429/18437271914973802500) : ℝ)) ≤ (590097077765203116780128072245162079893735646973182315283175581499/244786073532956902989189810000000000000000000000000000000000000000 : ℝ) := by linarith
  have hBp : (0:ℝ) < (590097077765203116780128072245162079893735646973182315283175581499/244786073532956902989189810000000000000000000000000000000000000000 : ℝ) := by norm_num
  have s1 : (log (23139699/3538000) + (138286656268957692734731477037151725857/99575227830000000000000000000000000000000000000000 : ℝ) - ((-9821097803593504429/18437271914973802500) : ℝ)) * log (193797/191632) ≤ (590097077765203116780128072245162079893735646973182315283175581499/244786073532956902989189810000000000000000000000000000000000000000 : ℝ) * log (193797/191632) := mul_le_mul_of_nonneg_right h3 (le_of_lt hX0)
  have s2 : (590097077765203116780128072245162079893735646973182315283175581499/244786073532956902989189810000000000000000000000000000000000000000 : ℝ) * log (193797/191632) ≤ (590097077765203116780128072245162079893735646973182315283175581499/244786073532956902989189810000000000000000000000000000000000000000 : ℝ) * (0.01123435325553937837 : ℝ) := mul_le_mul_of_nonneg_left (by linarith [hX]) (le_of_lt hBp)
  have h4 := le_trans s1 s2
  have key : (1/5) * ((590097077765203116780128072245162079893735646973182315283175581499/244786073532956902989189810000000000000000000000000000000000000000 : ℝ) * (1123435325553937837/100000000000000000000 : ℝ) - (182048885000607607/30421498659706774125 : ℝ)) ≤ (0.004219607500 : ℝ) := by norm_num
  linarith [hmain, h4, key]

/-- Bounds for `∫ t in (750008/538325 : ℝ)..(2043/1450 : ℝ), (5 * t)⁻¹ * log (4086/625 - 61/25 * t)` by the logarithm series at the midpoint. -/
private theorem in5_lo :
    (0.002555802591 : ℝ) ≤ ∫ t in (750008/538325 : ℝ)..(2043/1450 : ℝ), (5 * t)⁻¹ * log (4086/625 - 61/25 * t) := by
  have hxr : ∀ t ∈ uIcc (750008/538325 : ℝ) (2043/1450 : ℝ), |((-61/25) : ℝ) * ((87492383/62445700 : ℝ) - t) / ((4086/625 : ℝ) + ((-61/25) : ℝ) * (87492383/62445700 : ℝ))| ≤ (30784763/5000000000 : ℝ) := by
    intro t ht
    rw [uIcc_of_le (by norm_num)] at ht
    rw [abs_div, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < (4086/625 : ℝ) + ((-61/25) : ℝ) * (87492383/62445700 : ℝ)), (by norm_num : |((-61/25) : ℝ)| = (61/25 : ℝ))]
    rw [div_le_iff₀ (by norm_num : (0:ℝ) < (4086/625 : ℝ) + ((-61/25) : ℝ) * (87492383/62445700 : ℝ))]
    have habs : |87492383/62445700 - t| ≤ (2043/1450 - 750008/538325) / 2 := by
      rw [abs_le]
      constructor <;> linarith [ht.1, ht.2]
    nlinarith [habs, abs_nonneg (87492383/62445700 - t)]
  have hmain := (log_affine_div_bounds (al := (4086/625 : ℝ)) (be := ((-61/25) : ℝ)) (a := (750008/538325 : ℝ)) (b := (2043/1450 : ℝ)) (c := (87492383/62445700 : ℝ)) (r := (30784763/5000000000 : ℝ)) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hxr 5).1
  have hconv : (∫ t in (750008/538325 : ℝ)..(2043/1450 : ℝ), log ((4086/625 : ℝ) + ((-61/25) : ℝ) * t) / t) = ∫ t in (750008/538325 : ℝ)..(2043/1450 : ℝ), log (4086/625 - 61/25 * t) / t := by
    refine intervalIntegral.integral_congr (fun x _ => ?_)
    have hx : (4086/625 : ℝ) + ((-61/25) : ℝ) * x = 4086/625 - 61/25 * x := by ring
    rw [hx]
  rw [hconv] at hmain
  have heq : (∫ t in (750008/538325 : ℝ)..(2043/1450 : ℝ), (5 * t)⁻¹ * log (4086/625 - 61/25 * t)) = (1/5) * ∫ t in (750008/538325 : ℝ)..(2043/1450 : ℝ), log (4086/625 - 61/25 * t) / t := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr (fun t ht => ?_)
    rw [Set.uIcc_of_le (by norm_num)] at ht
    have ht0 : t ≠ 0 := by linarith [ht.1]
    field_simp
  rw [heq]
  have hv : log ((4086/625 : ℝ) + ((-61/25) : ℝ) * (87492383/62445700 : ℝ)) = log (15964229/5118500) := by
    congr 1
    norm_num
  have hr : ((2043/1450 : ℝ) / (750008/538325 : ℝ)) = (193797/191632 : ℝ) := by norm_num
  rw [hv, hr] at hmain
  simp only [integral_sub_pow_div (a := (750008/538325 : ℝ)) (b := (2043/1450 : ℝ)) (c := (87492383/62445700 : ℝ)) (by norm_num) (by norm_num)] at hmain
  simp only [Finset.sum_range_succ] at hmain
  norm_num [Nat.choose] at hmain
  have hY := (lg11).1
  have hX := (lg8).1
  have hX0 : (0:ℝ) < log (193797/191632) := by
    have h := (lg8).1
    linarith
  have h3 : (18053827823295097891440363803051257116122570197295010444730311102910047226042267579/8904858725732483181097184003459853125000000000000000000000000000000000000000000000 : ℝ) ≤ (log (15964229/5118500) - (851167214214212618725680541636947991522604809/15528797615625000000000000000000000000000000000000000000000 : ℝ) - ((-287054711904555396380571643013/322560906337301197605076312500) : ℝ)) := by linarith
  have hAp : (0:ℝ) < (18053827823295097891440363803051257116122570197295010444730311102910047226042267579/8904858725732483181097184003459853125000000000000000000000000000000000000000000000 : ℝ) := by norm_num
  have hBp : (0:ℝ) < (log (15964229/5118500) - (851167214214212618725680541636947991522604809/15528797615625000000000000000000000000000000000000000000000 : ℝ) - ((-287054711904555396380571643013/322560906337301197605076312500) : ℝ)) := by linarith [h3, hAp]
  have h4 : (18053827823295097891440363803051257116122570197295010444730311102910047226042267579/8904858725732483181097184003459853125000000000000000000000000000000000000000000000 : ℝ) * (0.01123435325553937836 : ℝ) ≤ (log (15964229/5118500) - (851167214214212618725680541636947991522604809/15528797615625000000000000000000000000000000000000000000000 : ℝ) - ((-287054711904555396380571643013/322560906337301197605076312500) : ℝ)) * log (193797/191632) := mul_le_mul h3 hX (by norm_num) (le_of_lt hBp)
  have key : (0.002555802591 : ℝ) ≤ (1/5) * ((18053827823295097891440363803051257116122570197295010444730311102910047226042267579/8904858725732483181097184003459853125000000000000000000000000000000000000000000000 : ℝ) * (280858831388484459/25000000000000000000 : ℝ) - (483728273523982475862462439/48384135950595179640761446875 : ℝ)) := by norm_num
  linarith [hmain, h4, key]

/-- Bounds for `∫ t in (750008/538325 : ℝ)..(2043/1450 : ℝ), (5 * t)⁻¹ * log (4086/625 - 61/25 * t)` by the logarithm series at the midpoint. -/
private theorem in5_hi :
    (∫ t in (750008/538325 : ℝ)..(2043/1450 : ℝ), (5 * t)⁻¹ * log (4086/625 - 61/25 * t)) ≤ (0.002555802592 : ℝ) := by
  have hxr : ∀ t ∈ uIcc (750008/538325 : ℝ) (2043/1450 : ℝ), |((-61/25) : ℝ) * ((87492383/62445700 : ℝ) - t) / ((4086/625 : ℝ) + ((-61/25) : ℝ) * (87492383/62445700 : ℝ))| ≤ (30784763/5000000000 : ℝ) := by
    intro t ht
    rw [uIcc_of_le (by norm_num)] at ht
    rw [abs_div, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < (4086/625 : ℝ) + ((-61/25) : ℝ) * (87492383/62445700 : ℝ)), (by norm_num : |((-61/25) : ℝ)| = (61/25 : ℝ))]
    rw [div_le_iff₀ (by norm_num : (0:ℝ) < (4086/625 : ℝ) + ((-61/25) : ℝ) * (87492383/62445700 : ℝ))]
    have habs : |87492383/62445700 - t| ≤ (2043/1450 - 750008/538325) / 2 := by
      rw [abs_le]
      constructor <;> linarith [ht.1, ht.2]
    nlinarith [habs, abs_nonneg (87492383/62445700 - t)]
  have hmain := (log_affine_div_bounds (al := (4086/625 : ℝ)) (be := ((-61/25) : ℝ)) (a := (750008/538325 : ℝ)) (b := (2043/1450 : ℝ)) (c := (87492383/62445700 : ℝ)) (r := (30784763/5000000000 : ℝ)) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hxr 5).2
  have hconv : (∫ t in (750008/538325 : ℝ)..(2043/1450 : ℝ), log ((4086/625 : ℝ) + ((-61/25) : ℝ) * t) / t) = ∫ t in (750008/538325 : ℝ)..(2043/1450 : ℝ), log (4086/625 - 61/25 * t) / t := by
    refine intervalIntegral.integral_congr (fun x _ => ?_)
    have hx : (4086/625 : ℝ) + ((-61/25) : ℝ) * x = 4086/625 - 61/25 * x := by ring
    rw [hx]
  rw [hconv] at hmain
  have heq : (∫ t in (750008/538325 : ℝ)..(2043/1450 : ℝ), (5 * t)⁻¹ * log (4086/625 - 61/25 * t)) = (1/5) * ∫ t in (750008/538325 : ℝ)..(2043/1450 : ℝ), log (4086/625 - 61/25 * t) / t := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr (fun t ht => ?_)
    rw [Set.uIcc_of_le (by norm_num)] at ht
    have ht0 : t ≠ 0 := by linarith [ht.1]
    field_simp
  rw [heq]
  have hv : log ((4086/625 : ℝ) + ((-61/25) : ℝ) * (87492383/62445700 : ℝ)) = log (15964229/5118500) := by
    congr 1
    norm_num
  have hr : ((2043/1450 : ℝ) / (750008/538325 : ℝ)) = (193797/191632 : ℝ) := by norm_num
  rw [hv, hr] at hmain
  simp only [integral_sub_pow_div (a := (750008/538325 : ℝ)) (b := (2043/1450 : ℝ)) (c := (87492383/62445700 : ℝ)) (by norm_num) (by norm_num)] at hmain
  simp only [Finset.sum_range_succ] at hmain
  norm_num [Nat.choose] at hmain
  have hY := (lg11).2
  have hX := (lg8).2
  have hX0 : (0:ℝ) < log (193797/191632) := by
    have h := (lg8).1
    linarith
  have h3 : (log (15964229/5118500) + (851167214214212618725680541636947991522604809/15528797615625000000000000000000000000000000000000000000000 : ℝ) - ((-287054711904555396380571643013/322560906337301197605076312500) : ℝ)) ≤ (54161483469888222242780893514617366308131114588628652697059066691269858321873197263/26714576177197449543291552010379559375000000000000000000000000000000000000000000000 : ℝ) := by linarith
  have hBp : (0:ℝ) < (54161483469888222242780893514617366308131114588628652697059066691269858321873197263/26714576177197449543291552010379559375000000000000000000000000000000000000000000000 : ℝ) := by norm_num
  have s1 : (log (15964229/5118500) + (851167214214212618725680541636947991522604809/15528797615625000000000000000000000000000000000000000000000 : ℝ) - ((-287054711904555396380571643013/322560906337301197605076312500) : ℝ)) * log (193797/191632) ≤ (54161483469888222242780893514617366308131114588628652697059066691269858321873197263/26714576177197449543291552010379559375000000000000000000000000000000000000000000000 : ℝ) * log (193797/191632) := mul_le_mul_of_nonneg_right h3 (le_of_lt hX0)
  have s2 : (54161483469888222242780893514617366308131114588628652697059066691269858321873197263/26714576177197449543291552010379559375000000000000000000000000000000000000000000000 : ℝ) * log (193797/191632) ≤ (54161483469888222242780893514617366308131114588628652697059066691269858321873197263/26714576177197449543291552010379559375000000000000000000000000000000000000000000000 : ℝ) * (0.01123435325553937837 : ℝ) := mul_le_mul_of_nonneg_left (by linarith [hX]) (le_of_lt hBp)
  have h4 := le_trans s1 s2
  have key : (1/5) * ((54161483469888222242780893514617366308131114588628652697059066691269858321873197263/26714576177197449543291552010379559375000000000000000000000000000000000000000000000 : ℝ) * (1123435325553937837/100000000000000000000 : ℝ) - (483728273523982475862462439/48384135950595179640761446875 : ℝ)) ≤ (0.002555802592 : ℝ) := by norm_num
  linarith [hmain, h4, key]

/-- Bounds for `∫ t in (750008/538325 : ℝ)..(2043/1450 : ℝ), (5 * (227/50 - t))⁻¹ * log (57431/5000 - 353/100 * t)` by the logarithm series at the midpoint. -/
private theorem in6_lo :
    (0.001883455346 : ℝ) ≤ ∫ t in (750008/538325 : ℝ)..(2043/1450 : ℝ), (5 * (227/50 - t))⁻¹ * log (57431/5000 - 353/100 * t) := by
  have hxr : ∀ t ∈ uIcc (454/145 : ℝ) (135519/43066 : ℝ), |(353/100 : ℝ) * ((39202219/12489140 : ℝ) - t) / (((-227/50) : ℝ) + (353/100 : ℝ) * (39202219/12489140 : ℝ))| ≤ (42477217/10000000000 : ℝ) := by
    intro t ht
    rw [uIcc_of_le (by norm_num)] at ht
    rw [abs_div, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < ((-227/50) : ℝ) + (353/100 : ℝ) * (39202219/12489140 : ℝ)), (by norm_num : |(353/100 : ℝ)| = (353/100 : ℝ))]
    rw [div_le_iff₀ (by norm_num : (0:ℝ) < ((-227/50) : ℝ) + (353/100 : ℝ) * (39202219/12489140 : ℝ))]
    have habs : |39202219/12489140 - t| ≤ (135519/43066 - 454/145) / 2 := by
      rw [abs_le]
      constructor <;> linarith [ht.1, ht.2]
    nlinarith [habs, abs_nonneg (39202219/12489140 - t)]
  have hmain := (log_affine_div_bounds (al := ((-227/50) : ℝ)) (be := (353/100 : ℝ)) (a := (454/145 : ℝ)) (b := (135519/43066 : ℝ)) (c := (39202219/12489140 : ℝ)) (r := (42477217/10000000000 : ℝ)) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hxr 4).1
  have heq : (∫ t in (750008/538325 : ℝ)..(2043/1450 : ℝ), (5 * (227/50 - t))⁻¹ * log (57431/5000 - 353/100 * t)) = (1/5) * ∫ t in (750008/538325 : ℝ)..(2043/1450 : ℝ), log (57431/5000 - 353/100 * t) / (227/50 - t) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr (fun t ht => ?_)
    rw [Set.uIcc_of_le (by norm_num)] at ht
    have ht0 : (227/50 : ℝ) - t ≠ 0 := by linarith [ht.2]
    field_simp
  rw [heq]
  have hsub : (∫ t in (750008/538325 : ℝ)..(2043/1450 : ℝ), log (57431/5000 - 353/100 * t) / (227/50 - t)) = ∫ t in (454/145 : ℝ)..(135519/43066 : ℝ), log (((-227/50) + (353/100) * t)) / t := by
    have h1 : (∫ t in (750008/538325 : ℝ)..(2043/1450 : ℝ), log (57431/5000 - 353/100 * t) / (227/50 - t)) = ∫ t in (750008/538325 : ℝ)..(2043/1450 : ℝ), log ((57431/5000 : ℝ) + ((-353/100) : ℝ) * t) / (227/50 - t) := by
      refine intervalIntegral.integral_congr (fun x _ => ?_)
      have hx : (57431/5000 - 353/100 * x) = (57431/5000 : ℝ) + ((-353/100) : ℝ) * x := by ring
      rw [hx]
    rw [h1, shift_gen (al := (57431/5000 : ℝ)) (be := ((-353/100) : ℝ)) (al2 := ((-227/50) : ℝ)) (be2 := (353/100 : ℝ)) (p := (750008/538325 : ℝ)) (q := (2043/1450 : ℝ)) (by intro x; ring)]
    rw [show (227/50 : ℝ) - (2043/1450 : ℝ) = (454/145 : ℝ) by norm_num, show (227/50 : ℝ) - (750008/538325 : ℝ) = (135519/43066 : ℝ) by norm_num]
    try
      refine intervalIntegral.integral_congr (fun x _ => ?_)
      congr 1
      ring
  rw [hsub]
  have hv : log (((-227/50) : ℝ) + (353/100 : ℝ) * (39202219/12489140 : ℝ)) = log (23139699/3538000) := by
    congr 1
    norm_num
  have hr : ((135519/43066 : ℝ) / (454/145 : ℝ)) = (86565/86132 : ℝ) := by norm_num
  rw [hv, hr] at hmain
  simp only [integral_sub_pow_div (a := (454/145 : ℝ)) (b := (135519/43066 : ℝ)) (c := (39202219/12489140 : ℝ)) (by norm_num) (by norm_num)] at hmain
  simp only [Finset.sum_range_succ] at hmain
  norm_num [Nat.choose] at hmain
  have hY := (lg10).1
  have hX := (lg12).2
  have hX0 : (0:ℝ) < log (86565/86132) := by
    have h := (lg12).1
    linarith
  have h3 : ((-5891389381644086488751388492734699799216200216645887426020324562908953/1194637634198674005554909336070000000000000000000000000000000000000000) : ℝ) ≤ (log (23139699/3538000) - (138286656268957692734731477037151725857/99575227830000000000000000000000000000000000000000 : ℝ) - (980352825672843019985/143968052323803435948 : ℝ)) := by linarith
  have hneg : ((-5891389381644086488751388492734699799216200216645887426020324562908953/1194637634198674005554909336070000000000000000000000000000000000000000) : ℝ) ≤ 0 := by norm_num
  have s1 : ((-5891389381644086488751388492734699799216200216645887426020324562908953/1194637634198674005554909336070000000000000000000000000000000000000000) : ℝ) * (0.00501457358667785361 : ℝ) ≤ ((-5891389381644086488751388492734699799216200216645887426020324562908953/1194637634198674005554909336070000000000000000000000000000000000000000) : ℝ) * log (86565/86132) := mul_le_mul_of_nonpos_left (by linarith [hX]) hneg
  have s2 : ((-5891389381644086488751388492734699799216200216645887426020324562908953/1194637634198674005554909336070000000000000000000000000000000000000000) : ℝ) * log (86565/86132) ≤ (log (23139699/3538000) - (138286656268957692734731477037151725857/99575227830000000000000000000000000000000000000000 : ℝ) - (980352825672843019985/143968052323803435948 : ℝ)) * log (86565/86132) := mul_le_mul_of_nonneg_right h3 (le_of_lt hX0)
  have h4 := le_trans s1 s2
  have key : (0.001883455346 : ℝ) ≤ (1/5) * (((-5891389381644086488751388492734699799216200216645887426020324562908953/1194637634198674005554909336070000000000000000000000000000000000000000) : ℝ) * (501457358667785361/100000000000000000000 : ℝ) - ((-3687034988453764961/107976039242852576961) : ℝ)) := by norm_num
  linarith [hmain, h4, key]

/-- Bounds for `∫ t in (750008/538325 : ℝ)..(2043/1450 : ℝ), (5 * (227/50 - t))⁻¹ * log (57431/5000 - 353/100 * t)` by the logarithm series at the midpoint. -/
private theorem in6_hi :
    (∫ t in (750008/538325 : ℝ)..(2043/1450 : ℝ), (5 * (227/50 - t))⁻¹ * log (57431/5000 - 353/100 * t)) ≤ (0.001883455347 : ℝ) := by
  have hxr : ∀ t ∈ uIcc (454/145 : ℝ) (135519/43066 : ℝ), |(353/100 : ℝ) * ((39202219/12489140 : ℝ) - t) / (((-227/50) : ℝ) + (353/100 : ℝ) * (39202219/12489140 : ℝ))| ≤ (42477217/10000000000 : ℝ) := by
    intro t ht
    rw [uIcc_of_le (by norm_num)] at ht
    rw [abs_div, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < ((-227/50) : ℝ) + (353/100 : ℝ) * (39202219/12489140 : ℝ)), (by norm_num : |(353/100 : ℝ)| = (353/100 : ℝ))]
    rw [div_le_iff₀ (by norm_num : (0:ℝ) < ((-227/50) : ℝ) + (353/100 : ℝ) * (39202219/12489140 : ℝ))]
    have habs : |39202219/12489140 - t| ≤ (135519/43066 - 454/145) / 2 := by
      rw [abs_le]
      constructor <;> linarith [ht.1, ht.2]
    nlinarith [habs, abs_nonneg (39202219/12489140 - t)]
  have hmain := (log_affine_div_bounds (al := ((-227/50) : ℝ)) (be := (353/100 : ℝ)) (a := (454/145 : ℝ)) (b := (135519/43066 : ℝ)) (c := (39202219/12489140 : ℝ)) (r := (42477217/10000000000 : ℝ)) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hxr 4).2
  have heq : (∫ t in (750008/538325 : ℝ)..(2043/1450 : ℝ), (5 * (227/50 - t))⁻¹ * log (57431/5000 - 353/100 * t)) = (1/5) * ∫ t in (750008/538325 : ℝ)..(2043/1450 : ℝ), log (57431/5000 - 353/100 * t) / (227/50 - t) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr (fun t ht => ?_)
    rw [Set.uIcc_of_le (by norm_num)] at ht
    have ht0 : (227/50 : ℝ) - t ≠ 0 := by linarith [ht.2]
    field_simp
  rw [heq]
  have hsub : (∫ t in (750008/538325 : ℝ)..(2043/1450 : ℝ), log (57431/5000 - 353/100 * t) / (227/50 - t)) = ∫ t in (454/145 : ℝ)..(135519/43066 : ℝ), log (((-227/50) + (353/100) * t)) / t := by
    have h1 : (∫ t in (750008/538325 : ℝ)..(2043/1450 : ℝ), log (57431/5000 - 353/100 * t) / (227/50 - t)) = ∫ t in (750008/538325 : ℝ)..(2043/1450 : ℝ), log ((57431/5000 : ℝ) + ((-353/100) : ℝ) * t) / (227/50 - t) := by
      refine intervalIntegral.integral_congr (fun x _ => ?_)
      have hx : (57431/5000 - 353/100 * x) = (57431/5000 : ℝ) + ((-353/100) : ℝ) * x := by ring
      rw [hx]
    rw [h1, shift_gen (al := (57431/5000 : ℝ)) (be := ((-353/100) : ℝ)) (al2 := ((-227/50) : ℝ)) (be2 := (353/100 : ℝ)) (p := (750008/538325 : ℝ)) (q := (2043/1450 : ℝ)) (by intro x; ring)]
    rw [show (227/50 : ℝ) - (2043/1450 : ℝ) = (454/145 : ℝ) by norm_num, show (227/50 : ℝ) - (750008/538325 : ℝ) = (135519/43066 : ℝ) by norm_num]
    try
      refine intervalIntegral.integral_congr (fun x _ => ?_)
      congr 1
      ring
  rw [hsub]
  have hv : log (((-227/50) : ℝ) + (353/100 : ℝ) * (39202219/12489140 : ℝ)) = log (23139699/3538000) := by
    congr 1
    norm_num
  have hr : ((135519/43066 : ℝ) / (454/145 : ℝ)) = (86565/86132 : ℝ) := by norm_num
  rw [hv, hr] at hmain
  simp only [integral_sub_pow_div (a := (454/145 : ℝ)) (b := (135519/43066 : ℝ)) (c := (39202219/12489140 : ℝ)) (by norm_num) (by norm_num)] at hmain
  simp only [Finset.sum_range_succ] at hmain
  norm_num [Nat.choose] at hmain
  have hY := (lg10).2
  have hX := (lg12).1
  have hX0 : (0:ℝ) < log (86565/86132) := by
    have h := (lg12).1
    linarith
  have h3 : (log (23139699/3538000) + (138286656268957692734731477037151725857/99575227830000000000000000000000000000000000000000 : ℝ) - (980352825672843019985/143968052323803435948 : ℝ)) ≤ ((-5891389381640768345311873262802865996091938797555212573979675437091047/1194637634198674005554909336070000000000000000000000000000000000000000) : ℝ) := by linarith
  have hneg : ((-5891389381640768345311873262802865996091938797555212573979675437091047/1194637634198674005554909336070000000000000000000000000000000000000000) : ℝ) ≤ 0 := by norm_num
  have s1 : (log (23139699/3538000) + (138286656268957692734731477037151725857/99575227830000000000000000000000000000000000000000 : ℝ) - (980352825672843019985/143968052323803435948 : ℝ)) * log (86565/86132) ≤ ((-5891389381640768345311873262802865996091938797555212573979675437091047/1194637634198674005554909336070000000000000000000000000000000000000000) : ℝ) * log (86565/86132) := mul_le_mul_of_nonneg_right h3 (le_of_lt hX0)
  have s2 : ((-5891389381640768345311873262802865996091938797555212573979675437091047/1194637634198674005554909336070000000000000000000000000000000000000000) : ℝ) * log (86565/86132) ≤ ((-5891389381640768345311873262802865996091938797555212573979675437091047/1194637634198674005554909336070000000000000000000000000000000000000000) : ℝ) * (0.00501457358667785360 : ℝ) := by
    exact mul_le_mul_of_nonpos_left (by linarith [hX]) hneg
  have h4 := le_trans s1 s2
  have key : (1/5) * (((-5891389381640768345311873262802865996091938797555212573979675437091047/1194637634198674005554909336070000000000000000000000000000000000000000) : ℝ) * (6268216983347317/1250000000000000000 : ℝ) - ((-3687034988453764961/107976039242852576961) : ℝ)) ≤ (0.001883455347 : ℝ) := by norm_num
  linarith [hmain, h4, key]

/-- Bounds for `∫ t in (750008/538325 : ℝ)..(2043/1450 : ℝ), (5 * (227/50 - t))⁻¹ * log (4086/625 - 61/25 * t)` by the logarithm series at the midpoint. -/
private theorem in7_lo :
    (0.001140793066 : ℝ) ≤ ∫ t in (750008/538325 : ℝ)..(2043/1450 : ℝ), (5 * (227/50 - t))⁻¹ * log (4086/625 - 61/25 * t) := by
  have hxr : ∀ t ∈ uIcc (454/145 : ℝ) (135519/43066 : ℝ), |(61/25 : ℝ) * ((39202219/12489140 : ℝ) - t) / (((-227/50) : ℝ) + (61/25 : ℝ) * (39202219/12489140 : ℝ))| ≤ (30784763/5000000000 : ℝ) := by
    intro t ht
    rw [uIcc_of_le (by norm_num)] at ht
    rw [abs_div, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < ((-227/50) : ℝ) + (61/25 : ℝ) * (39202219/12489140 : ℝ)), (by norm_num : |(61/25 : ℝ)| = (61/25 : ℝ))]
    rw [div_le_iff₀ (by norm_num : (0:ℝ) < ((-227/50) : ℝ) + (61/25 : ℝ) * (39202219/12489140 : ℝ))]
    have habs : |39202219/12489140 - t| ≤ (135519/43066 - 454/145) / 2 := by
      rw [abs_le]
      constructor <;> linarith [ht.1, ht.2]
    nlinarith [habs, abs_nonneg (39202219/12489140 - t)]
  have hmain := (log_affine_div_bounds (al := ((-227/50) : ℝ)) (be := (61/25 : ℝ)) (a := (454/145 : ℝ)) (b := (135519/43066 : ℝ)) (c := (39202219/12489140 : ℝ)) (r := (30784763/5000000000 : ℝ)) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hxr 4).1
  have heq : (∫ t in (750008/538325 : ℝ)..(2043/1450 : ℝ), (5 * (227/50 - t))⁻¹ * log (4086/625 - 61/25 * t)) = (1/5) * ∫ t in (750008/538325 : ℝ)..(2043/1450 : ℝ), log (4086/625 - 61/25 * t) / (227/50 - t) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr (fun t ht => ?_)
    rw [Set.uIcc_of_le (by norm_num)] at ht
    have ht0 : (227/50 : ℝ) - t ≠ 0 := by linarith [ht.2]
    field_simp
  rw [heq]
  have hsub : (∫ t in (750008/538325 : ℝ)..(2043/1450 : ℝ), log (4086/625 - 61/25 * t) / (227/50 - t)) = ∫ t in (454/145 : ℝ)..(135519/43066 : ℝ), log (((-227/50) + (61/25) * t)) / t := by
    have h1 : (∫ t in (750008/538325 : ℝ)..(2043/1450 : ℝ), log (4086/625 - 61/25 * t) / (227/50 - t)) = ∫ t in (750008/538325 : ℝ)..(2043/1450 : ℝ), log ((4086/625 : ℝ) + ((-61/25) : ℝ) * t) / (227/50 - t) := by
      refine intervalIntegral.integral_congr (fun x _ => ?_)
      have hx : (4086/625 - 61/25 * x) = (4086/625 : ℝ) + ((-61/25) : ℝ) * x := by ring
      rw [hx]
    rw [h1, shift_gen (al := (4086/625 : ℝ)) (be := ((-61/25) : ℝ)) (al2 := ((-227/50) : ℝ)) (be2 := (61/25 : ℝ)) (p := (750008/538325 : ℝ)) (q := (2043/1450 : ℝ)) (by intro x; ring)]
    rw [show (227/50 : ℝ) - (2043/1450 : ℝ) = (454/145 : ℝ) by norm_num, show (227/50 : ℝ) - (750008/538325 : ℝ) = (135519/43066 : ℝ) by norm_num]
    try
      refine intervalIntegral.integral_congr (fun x _ => ?_)
      congr 1
      ring
  rw [hsub]
  have hv : log (((-227/50) : ℝ) + (61/25 : ℝ) * (39202219/12489140 : ℝ)) = log (15964229/5118500) := by
    congr 1
    norm_num
  have hr : ((135519/43066 : ℝ) / (454/145 : ℝ)) = (86565/86132 : ℝ) := by norm_num
  rw [hv, hr] at hmain
  simp only [integral_sub_pow_div (a := (454/145 : ℝ)) (b := (135519/43066 : ℝ)) (c := (39202219/12489140 : ℝ)) (by norm_num) (by norm_num)] at hmain
  simp only [Finset.sum_range_succ] at hmain
  norm_num [Nat.choose] at hmain
  have hY := (lg11).1
  have hX := (lg12).2
  have hX0 : (0:ℝ) < log (86565/86132) := by
    have h := (lg12).1
    linarith
  have h3 : ((-1394828936101060564787877889048559369876089638101643813988578467214763/75972460583268018096297444823125000000000000000000000000000000000000) : ℝ) ≤ (log (15964229/5118500) - (27648977327329517486481235591677220043/3105759523125000000000000000000000000000000000000 : ℝ) - (5723225270567338679705/293541570173436612492 : ℝ)) := by linarith
  have hneg : ((-1394828936101060564787877889048559369876089638101643813988578467214763/75972460583268018096297444823125000000000000000000000000000000000000) : ℝ) ≤ 0 := by norm_num
  have s1 : ((-1394828936101060564787877889048559369876089638101643813988578467214763/75972460583268018096297444823125000000000000000000000000000000000000) : ℝ) * (0.00501457358667785361 : ℝ) ≤ ((-1394828936101060564787877889048559369876089638101643813988578467214763/75972460583268018096297444823125000000000000000000000000000000000000) : ℝ) * log (86565/86132) := mul_le_mul_of_nonpos_left (by linarith [hX]) hneg
  have s2 : ((-1394828936101060564787877889048559369876089638101643813988578467214763/75972460583268018096297444823125000000000000000000000000000000000000) : ℝ) * log (86565/86132) ≤ (log (15964229/5118500) - (27648977327329517486481235591677220043/3105759523125000000000000000000000000000000000000 : ℝ) - (5723225270567338679705/293541570173436612492 : ℝ)) * log (86565/86132) := mul_le_mul_of_nonneg_right h3 (le_of_lt hX0)
  have h4 := le_trans s1 s2
  have key : (0.001140793066 : ℝ) ≤ (1/5) * (((-1394828936101060564787877889048559369876089638101643813988578467214763/75972460583268018096297444823125000000000000000000000000000000000000) : ℝ) * (501457358667785361/100000000000000000000 : ℝ) - ((-21524638048295712149/220156177630077459369) : ℝ)) := by norm_num
  linarith [hmain, h4, key]

/-- Bounds for `∫ t in (750008/538325 : ℝ)..(2043/1450 : ℝ), (5 * (227/50 - t))⁻¹ * log (4086/625 - 61/25 * t)` by the logarithm series at the midpoint. -/
private theorem in7_hi :
    (∫ t in (750008/538325 : ℝ)..(2043/1450 : ℝ), (5 * (227/50 - t))⁻¹ * log (4086/625 - 61/25 * t)) ≤ (0.001140793067 : ℝ) := by
  have hxr : ∀ t ∈ uIcc (454/145 : ℝ) (135519/43066 : ℝ), |(61/25 : ℝ) * ((39202219/12489140 : ℝ) - t) / (((-227/50) : ℝ) + (61/25 : ℝ) * (39202219/12489140 : ℝ))| ≤ (30784763/5000000000 : ℝ) := by
    intro t ht
    rw [uIcc_of_le (by norm_num)] at ht
    rw [abs_div, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < ((-227/50) : ℝ) + (61/25 : ℝ) * (39202219/12489140 : ℝ)), (by norm_num : |(61/25 : ℝ)| = (61/25 : ℝ))]
    rw [div_le_iff₀ (by norm_num : (0:ℝ) < ((-227/50) : ℝ) + (61/25 : ℝ) * (39202219/12489140 : ℝ))]
    have habs : |39202219/12489140 - t| ≤ (135519/43066 - 454/145) / 2 := by
      rw [abs_le]
      constructor <;> linarith [ht.1, ht.2]
    nlinarith [habs, abs_nonneg (39202219/12489140 - t)]
  have hmain := (log_affine_div_bounds (al := ((-227/50) : ℝ)) (be := (61/25 : ℝ)) (a := (454/145 : ℝ)) (b := (135519/43066 : ℝ)) (c := (39202219/12489140 : ℝ)) (r := (30784763/5000000000 : ℝ)) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hxr 4).2
  have heq : (∫ t in (750008/538325 : ℝ)..(2043/1450 : ℝ), (5 * (227/50 - t))⁻¹ * log (4086/625 - 61/25 * t)) = (1/5) * ∫ t in (750008/538325 : ℝ)..(2043/1450 : ℝ), log (4086/625 - 61/25 * t) / (227/50 - t) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr (fun t ht => ?_)
    rw [Set.uIcc_of_le (by norm_num)] at ht
    have ht0 : (227/50 : ℝ) - t ≠ 0 := by linarith [ht.2]
    field_simp
  rw [heq]
  have hsub : (∫ t in (750008/538325 : ℝ)..(2043/1450 : ℝ), log (4086/625 - 61/25 * t) / (227/50 - t)) = ∫ t in (454/145 : ℝ)..(135519/43066 : ℝ), log (((-227/50) + (61/25) * t)) / t := by
    have h1 : (∫ t in (750008/538325 : ℝ)..(2043/1450 : ℝ), log (4086/625 - 61/25 * t) / (227/50 - t)) = ∫ t in (750008/538325 : ℝ)..(2043/1450 : ℝ), log ((4086/625 : ℝ) + ((-61/25) : ℝ) * t) / (227/50 - t) := by
      refine intervalIntegral.integral_congr (fun x _ => ?_)
      have hx : (4086/625 - 61/25 * x) = (4086/625 : ℝ) + ((-61/25) : ℝ) * x := by ring
      rw [hx]
    rw [h1, shift_gen (al := (4086/625 : ℝ)) (be := ((-61/25) : ℝ)) (al2 := ((-227/50) : ℝ)) (be2 := (61/25 : ℝ)) (p := (750008/538325 : ℝ)) (q := (2043/1450 : ℝ)) (by intro x; ring)]
    rw [show (227/50 : ℝ) - (2043/1450 : ℝ) = (454/145 : ℝ) by norm_num, show (227/50 : ℝ) - (750008/538325 : ℝ) = (135519/43066 : ℝ) by norm_num]
    try
      refine intervalIntegral.integral_congr (fun x _ => ?_)
      congr 1
      ring
  rw [hsub]
  have hv : log (((-227/50) : ℝ) + (61/25 : ℝ) * (39202219/12489140 : ℝ)) = log (15964229/5118500) := by
    congr 1
    norm_num
  have hr : ((135519/43066 : ℝ) / (454/145 : ℝ)) = (86565/86132 : ℝ) := by norm_num
  rw [hv, hr] at hmain
  simp only [integral_sub_pow_div (a := (454/145 : ℝ)) (b := (135519/43066 : ℝ)) (c := (39202219/12489140 : ℝ)) (by norm_num) (by norm_num)] at hmain
  simp only [Finset.sum_range_succ] at hmain
  norm_num [Nat.choose] at hmain
  have hY := (lg11).2
  have hX := (lg12).1
  have hX0 : (0:ℝ) < log (86565/86132) := by
    have h := (lg12).1
    linarith
  have h3 : (log (15964229/5118500) + (27648977327329517486481235591677220043/3105759523125000000000000000000000000000000000000 : ℝ) - (5723225270567338679705/293541570173436612492 : ℝ)) ≤ ((-464942978699902625805797496178861991063007943772770812003807177595079/25324153527756006032099148274375000000000000000000000000000000000000) : ℝ) := by linarith
  have hneg : ((-464942978699902625805797496178861991063007943772770812003807177595079/25324153527756006032099148274375000000000000000000000000000000000000) : ℝ) ≤ 0 := by norm_num
  have s1 : (log (15964229/5118500) + (27648977327329517486481235591677220043/3105759523125000000000000000000000000000000000000 : ℝ) - (5723225270567338679705/293541570173436612492 : ℝ)) * log (86565/86132) ≤ ((-464942978699902625805797496178861991063007943772770812003807177595079/25324153527756006032099148274375000000000000000000000000000000000000) : ℝ) * log (86565/86132) := mul_le_mul_of_nonneg_right h3 (le_of_lt hX0)
  have s2 : ((-464942978699902625805797496178861991063007943772770812003807177595079/25324153527756006032099148274375000000000000000000000000000000000000) : ℝ) * log (86565/86132) ≤ ((-464942978699902625805797496178861991063007943772770812003807177595079/25324153527756006032099148274375000000000000000000000000000000000000) : ℝ) * (0.00501457358667785360 : ℝ) := by
    exact mul_le_mul_of_nonpos_left (by linarith [hX]) hneg
  have h4 := le_trans s1 s2
  have key : (1/5) * (((-464942978699902625805797496178861991063007943772770812003807177595079/25324153527756006032099148274375000000000000000000000000000000000000) : ℝ) * (6268216983347317/1250000000000000000 : ℝ) - ((-21524638048295712149/220156177630077459369) : ℝ)) ≤ (0.001140793067 : ℝ) := by norm_num
  linarith [hmain, h4, key]

/-- Bounds for `∫ t in (2043/1450 : ℝ)..(406/275 : ℝ), (5 * t)⁻¹ * log (1 + t)` by the logarithm series at the midpoint. -/
private theorem in8_lo :
    (0.008344853315 : ℝ) ≤ ∫ t in (2043/1450 : ℝ)..(406/275 : ℝ), (5 * t)⁻¹ * log (1 + t) := by
  have hxr : ∀ t ∈ uIcc (2043/1450 : ℝ) (406/275 : ℝ), |(1 : ℝ) * ((46021/31900 : ℝ) - t) / ((1 : ℝ) + (1 : ℝ) * (46021/31900 : ℝ))| ≤ (68980121/5000000000 : ℝ) := by
    intro t ht
    rw [uIcc_of_le (by norm_num)] at ht
    rw [abs_div, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < (1 : ℝ) + (1 : ℝ) * (46021/31900 : ℝ)), (by norm_num : |(1 : ℝ)| = (1 : ℝ))]
    rw [div_le_iff₀ (by norm_num : (0:ℝ) < (1 : ℝ) + (1 : ℝ) * (46021/31900 : ℝ))]
    have habs : |46021/31900 - t| ≤ (406/275 - 2043/1450) / 2 := by
      rw [abs_le]
      constructor <;> linarith [ht.1, ht.2]
    nlinarith [habs, abs_nonneg (46021/31900 - t)]
  have hmain := (log_affine_div_bounds (al := (1 : ℝ)) (be := (1 : ℝ)) (a := (2043/1450 : ℝ)) (b := (406/275 : ℝ)) (c := (46021/31900 : ℝ)) (r := (68980121/5000000000 : ℝ)) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hxr 6).1
  have hconv : (∫ t in (2043/1450 : ℝ)..(406/275 : ℝ), log ((1 : ℝ) + (1 : ℝ) * t) / t) = ∫ t in (2043/1450 : ℝ)..(406/275 : ℝ), log (1 + t) / t := by
    refine intervalIntegral.integral_congr (fun x _ => ?_)
    have hx : (1 : ℝ) + (1 : ℝ) * x = 1 + x := by ring
    rw [hx]
  rw [hconv] at hmain
  have heq : (∫ t in (2043/1450 : ℝ)..(406/275 : ℝ), (5 * t)⁻¹ * log (1 + t)) = (1/5) * ∫ t in (2043/1450 : ℝ)..(406/275 : ℝ), log (1 + t) / t := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr (fun t ht => ?_)
    rw [Set.uIcc_of_le (by norm_num)] at ht
    have ht0 : t ≠ 0 := by linarith [ht.1]
    field_simp
  rw [heq]
  have hv : log ((1 : ℝ) + (1 : ℝ) * (46021/31900 : ℝ)) = log (77921/31900) := by
    congr 1
    norm_num
  have hr : ((406/275 : ℝ) / (2043/1450 : ℝ)) = (23548/22473 : ℝ) := by norm_num
  rw [hv, hr] at hmain
  simp only [integral_sub_pow_div (a := (2043/1450 : ℝ)) (b := (406/275 : ℝ)) (c := (46021/31900 : ℝ)) (by norm_num) (by norm_num)] at hmain
  simp only [Finset.sum_range_succ] at hmain
  norm_num [Nat.choose] at hmain
  have hY := (lg14).1
  have hX := (lg15).1
  have hX0 : (0:ℝ) < log (23548/22473) := by
    have h := (lg15).1
    linarith
  have h3 : (129853749476713271025569497477243459370616137681623677722561888771915252803880230089796434628439/17245821390939103795511602174897529280609375000000000000000000000000000000000000000000000000000000 : ℝ) ≤ (log (77921/31900) - (7431349089587353668954922716142892416350299421735643241/77047185609375000000000000000000000000000000000000000000000000000000 : ℝ) - (11893133675448523589484560973587/13430072432528142840765163411260 : ℝ)) := by linarith
  have hAp : (0:ℝ) < (129853749476713271025569497477243459370616137681623677722561888771915252803880230089796434628439/17245821390939103795511602174897529280609375000000000000000000000000000000000000000000000000000000 : ℝ) := by norm_num
  have hBp : (0:ℝ) < (log (77921/31900) - (7431349089587353668954922716142892416350299421735643241/77047185609375000000000000000000000000000000000000000000000000000000 : ℝ) - (11893133675448523589484560973587/13430072432528142840765163411260 : ℝ)) := by linarith [h3, hAp]
  have h4 : (129853749476713271025569497477243459370616137681623677722561888771915252803880230089796434628439/17245821390939103795511602174897529280609375000000000000000000000000000000000000000000000000000000 : ℝ) * (0.04672630253215937644 : ℝ) ≤ (log (77921/31900) - (7431349089587353668954922716142892416350299421735643241/77047185609375000000000000000000000000000000000000000000000000000000 : ℝ) - (11893133675448523589484560973587/13430072432528142840765163411260 : ℝ)) * log (23548/22473) := mul_le_mul h3 hX (by norm_num) (le_of_lt hBp)
  have key : (0.008344853315 : ℝ) ≤ (1/5) * ((129853749476713271025569497477243459370616137681623677722561888771915252803880230089796434628439/17245821390939103795511602174897529280609375000000000000000000000000000000000000000000000000000000 : ℝ) * (1168157563303984411/25000000000000000000 : ℝ) - ((-83345224366172063908189258970/2014510864879221426114774511689) : ℝ)) := by norm_num
  linarith [hmain, h4, key]

/-- Bounds for `∫ t in (2043/1450 : ℝ)..(406/275 : ℝ), (5 * t)⁻¹ * log (1 + t)` by the logarithm series at the midpoint. -/
private theorem in8_hi :
    (∫ t in (2043/1450 : ℝ)..(406/275 : ℝ), (5 * t)⁻¹ * log (1 + t)) ≤ (0.008344853316 : ℝ) := by
  have hxr : ∀ t ∈ uIcc (2043/1450 : ℝ) (406/275 : ℝ), |(1 : ℝ) * ((46021/31900 : ℝ) - t) / ((1 : ℝ) + (1 : ℝ) * (46021/31900 : ℝ))| ≤ (68980121/5000000000 : ℝ) := by
    intro t ht
    rw [uIcc_of_le (by norm_num)] at ht
    rw [abs_div, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < (1 : ℝ) + (1 : ℝ) * (46021/31900 : ℝ)), (by norm_num : |(1 : ℝ)| = (1 : ℝ))]
    rw [div_le_iff₀ (by norm_num : (0:ℝ) < (1 : ℝ) + (1 : ℝ) * (46021/31900 : ℝ))]
    have habs : |46021/31900 - t| ≤ (406/275 - 2043/1450) / 2 := by
      rw [abs_le]
      constructor <;> linarith [ht.1, ht.2]
    nlinarith [habs, abs_nonneg (46021/31900 - t)]
  have hmain := (log_affine_div_bounds (al := (1 : ℝ)) (be := (1 : ℝ)) (a := (2043/1450 : ℝ)) (b := (406/275 : ℝ)) (c := (46021/31900 : ℝ)) (r := (68980121/5000000000 : ℝ)) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hxr 6).2
  have hconv : (∫ t in (2043/1450 : ℝ)..(406/275 : ℝ), log ((1 : ℝ) + (1 : ℝ) * t) / t) = ∫ t in (2043/1450 : ℝ)..(406/275 : ℝ), log (1 + t) / t := by
    refine intervalIntegral.integral_congr (fun x _ => ?_)
    have hx : (1 : ℝ) + (1 : ℝ) * x = 1 + x := by ring
    rw [hx]
  rw [hconv] at hmain
  have heq : (∫ t in (2043/1450 : ℝ)..(406/275 : ℝ), (5 * t)⁻¹ * log (1 + t)) = (1/5) * ∫ t in (2043/1450 : ℝ)..(406/275 : ℝ), log (1 + t) / t := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr (fun t ht => ?_)
    rw [Set.uIcc_of_le (by norm_num)] at ht
    have ht0 : t ≠ 0 := by linarith [ht.1]
    field_simp
  rw [heq]
  have hv : log ((1 : ℝ) + (1 : ℝ) * (46021/31900 : ℝ)) = log (77921/31900) := by
    congr 1
    norm_num
  have hr : ((406/275 : ℝ) / (2043/1450 : ℝ)) = (23548/22473 : ℝ) := by norm_num
  rw [hv, hr] at hmain
  simp only [integral_sub_pow_div (a := (2043/1450 : ℝ)) (b := (406/275 : ℝ)) (c := (46021/31900 : ℝ)) (by norm_num) (by norm_num)] at hmain
  simp only [Finset.sum_range_succ] at hmain
  norm_num [Nat.choose] at hmain
  have hY := (lg14).2
  have hX := (lg15).2
  have hX0 : (0:ℝ) < log (23548/22473) := by
    have h := (lg15).1
    linarith
  have h3 : (log (77921/31900) + (7431349089587353668954922716142892416350299421735643241/77047185609375000000000000000000000000000000000000000000000000000000 : ℝ) - (11893133675448523589484560973587/13430072432528142840765163411260 : ℝ)) ≤ (43284583160013352138726573024257697304524275903621277607218953742694915732039923303401188457187/5748607130313034598503867391632509760203125000000000000000000000000000000000000000000000000000000 : ℝ) := by linarith
  have hBp : (0:ℝ) < (43284583160013352138726573024257697304524275903621277607218953742694915732039923303401188457187/5748607130313034598503867391632509760203125000000000000000000000000000000000000000000000000000000 : ℝ) := by norm_num
  have s1 : (log (77921/31900) + (7431349089587353668954922716142892416350299421735643241/77047185609375000000000000000000000000000000000000000000000000000000 : ℝ) - (11893133675448523589484560973587/13430072432528142840765163411260 : ℝ)) * log (23548/22473) ≤ (43284583160013352138726573024257697304524275903621277607218953742694915732039923303401188457187/5748607130313034598503867391632509760203125000000000000000000000000000000000000000000000000000000 : ℝ) * log (23548/22473) := mul_le_mul_of_nonneg_right h3 (le_of_lt hX0)
  have s2 : (43284583160013352138726573024257697304524275903621277607218953742694915732039923303401188457187/5748607130313034598503867391632509760203125000000000000000000000000000000000000000000000000000000 : ℝ) * log (23548/22473) ≤ (43284583160013352138726573024257697304524275903621277607218953742694915732039923303401188457187/5748607130313034598503867391632509760203125000000000000000000000000000000000000000000000000000000 : ℝ) * (0.04672630253215937645 : ℝ) := mul_le_mul_of_nonneg_left (by linarith [hX]) (le_of_lt hBp)
  have h4 := le_trans s1 s2
  have key : (1/5) * ((43284583160013352138726573024257697304524275903621277607218953742694915732039923303401188457187/5748607130313034598503867391632509760203125000000000000000000000000000000000000000000000000000000 : ℝ) * (934526050643187529/20000000000000000000 : ℝ) - ((-83345224366172063908189258970/2014510864879221426114774511689) : ℝ)) ≤ (0.008344853316 : ℝ) := by norm_num
  linarith [hmain, h4, key]

/-- Bounds for `∫ t in (2043/1450 : ℝ)..(406/275 : ℝ), (5 * t)⁻¹ * log (253/100 - t)` by the logarithm series at the midpoint. -/
private theorem in9_lo :
    (0.000783239158 : ℝ) ≤ ∫ t in (2043/1450 : ℝ)..(406/275 : ℝ), (5 * t)⁻¹ * log (253/100 - t) := by
  have hxr : ∀ t ∈ uIcc (2043/1450 : ℝ) (406/275 : ℝ), |((-1) : ℝ) * ((46021/31900 : ℝ) - t) / ((253/100 : ℝ) + ((-1) : ℝ) * (46021/31900 : ℝ))| ≤ (19370207/625000000 : ℝ) := by
    intro t ht
    rw [uIcc_of_le (by norm_num)] at ht
    rw [abs_div, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < (253/100 : ℝ) + ((-1) : ℝ) * (46021/31900 : ℝ)), (by norm_num : |((-1) : ℝ)| = (1 : ℝ))]
    rw [div_le_iff₀ (by norm_num : (0:ℝ) < (253/100 : ℝ) + ((-1) : ℝ) * (46021/31900 : ℝ))]
    have habs : |46021/31900 - t| ≤ (406/275 - 2043/1450) / 2 := by
      rw [abs_le]
      constructor <;> linarith [ht.1, ht.2]
    nlinarith [habs, abs_nonneg (46021/31900 - t)]
  have hmain := (log_affine_div_bounds (al := (253/100 : ℝ)) (be := ((-1) : ℝ)) (a := (2043/1450 : ℝ)) (b := (406/275 : ℝ)) (c := (46021/31900 : ℝ)) (r := (19370207/625000000 : ℝ)) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hxr 7).1
  have hconv : (∫ t in (2043/1450 : ℝ)..(406/275 : ℝ), log ((253/100 : ℝ) + ((-1) : ℝ) * t) / t) = ∫ t in (2043/1450 : ℝ)..(406/275 : ℝ), log (253/100 - t) / t := by
    refine intervalIntegral.integral_congr (fun x _ => ?_)
    have hx : (253/100 : ℝ) + ((-1) : ℝ) * x = 253/100 - x := by ring
    rw [hx]
  rw [hconv] at hmain
  have heq : (∫ t in (2043/1450 : ℝ)..(406/275 : ℝ), (5 * t)⁻¹ * log (253/100 - t)) = (1/5) * ∫ t in (2043/1450 : ℝ)..(406/275 : ℝ), log (253/100 - t) / t := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr (fun t ht => ?_)
    rw [Set.uIcc_of_le (by norm_num)] at ht
    have ht0 : t ≠ 0 := by linarith [ht.1]
    field_simp
  rw [heq]
  have hv : log ((253/100 : ℝ) + ((-1) : ℝ) * (46021/31900 : ℝ)) = log (17343/15950) := by
    congr 1
    norm_num
  have hr : ((406/275 : ℝ) / (2043/1450 : ℝ)) = (23548/22473 : ℝ) := by norm_num
  rw [hv, hr] at hmain
  simp only [integral_sub_pow_div (a := (2043/1450 : ℝ)) (b := (406/275 : ℝ)) (c := (46021/31900 : ℝ)) (by norm_num) (by norm_num)] at hmain
  simp only [Finset.sum_range_succ] at hmain
  norm_num [Nat.choose] at hmain
  have hY := (lg16).1
  have hX := (lg15).1
  have hX0 : (0:ℝ) < log (23548/22473) := by
    have h := (lg15).1
    linarith
  have h3 : (110399165954807268869494819339565387596589979100420401951099516814113531634956468125972451960801908551/74530659043851438107887934153394133778549730777740478515625000000000000000000000000000000000000000000 : ℝ) ≤ (log (17343/15950) - (19818651217134301556571230294662334650206228818827105593601/22561467923223972320556640625000000000000000000000000000000000000000000 : ℝ) - ((-738666146914287860236276834622063/528551842796592004112232960807840) : ℝ)) := by linarith
  have hAp : (0:ℝ) < (110399165954807268869494819339565387596589979100420401951099516814113531634956468125972451960801908551/74530659043851438107887934153394133778549730777740478515625000000000000000000000000000000000000000000 : ℝ) := by norm_num
  have hBp : (0:ℝ) < (log (17343/15950) - (19818651217134301556571230294662334650206228818827105593601/22561467923223972320556640625000000000000000000000000000000000000000000 : ℝ) - ((-738666146914287860236276834622063/528551842796592004112232960807840) : ℝ)) := by linarith [h3, hAp]
  have h4 : (110399165954807268869494819339565387596589979100420401951099516814113531634956468125972451960801908551/74530659043851438107887934153394133778549730777740478515625000000000000000000000000000000000000000000 : ℝ) * (0.04672630253215937644 : ℝ) ≤ (log (17343/15950) - (19818651217134301556571230294662334650206228818827105593601/22561467923223972320556640625000000000000000000000000000000000000000000 : ℝ) - ((-738666146914287860236276834622063/528551842796592004112232960807840) : ℝ)) * log (23548/22473) := mul_le_mul h3 hX (by norm_num) (le_of_lt hBp)
  have key : (0.000783239158 : ℝ) ≤ (1/5) * ((110399165954807268869494819339565387596589979100420401951099516814113531634956468125972451960801908551/74530659043851438107887934153394133778549730777740478515625000000000000000000000000000000000000000000 : ℝ) * (1168157563303984411/25000000000000000000 : ℝ) - (289910304088486772074255334803555/4439835479491372834542756870785856 : ℝ)) := by norm_num
  linarith [hmain, h4, key]

/-- Bounds for `∫ t in (2043/1450 : ℝ)..(406/275 : ℝ), (5 * t)⁻¹ * log (253/100 - t)` by the logarithm series at the midpoint. -/
private theorem in9_hi :
    (∫ t in (2043/1450 : ℝ)..(406/275 : ℝ), (5 * t)⁻¹ * log (253/100 - t)) ≤ (0.000783239159 : ℝ) := by
  have hxr : ∀ t ∈ uIcc (2043/1450 : ℝ) (406/275 : ℝ), |((-1) : ℝ) * ((46021/31900 : ℝ) - t) / ((253/100 : ℝ) + ((-1) : ℝ) * (46021/31900 : ℝ))| ≤ (19370207/625000000 : ℝ) := by
    intro t ht
    rw [uIcc_of_le (by norm_num)] at ht
    rw [abs_div, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < (253/100 : ℝ) + ((-1) : ℝ) * (46021/31900 : ℝ)), (by norm_num : |((-1) : ℝ)| = (1 : ℝ))]
    rw [div_le_iff₀ (by norm_num : (0:ℝ) < (253/100 : ℝ) + ((-1) : ℝ) * (46021/31900 : ℝ))]
    have habs : |46021/31900 - t| ≤ (406/275 - 2043/1450) / 2 := by
      rw [abs_le]
      constructor <;> linarith [ht.1, ht.2]
    nlinarith [habs, abs_nonneg (46021/31900 - t)]
  have hmain := (log_affine_div_bounds (al := (253/100 : ℝ)) (be := ((-1) : ℝ)) (a := (2043/1450 : ℝ)) (b := (406/275 : ℝ)) (c := (46021/31900 : ℝ)) (r := (19370207/625000000 : ℝ)) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hxr 7).2
  have hconv : (∫ t in (2043/1450 : ℝ)..(406/275 : ℝ), log ((253/100 : ℝ) + ((-1) : ℝ) * t) / t) = ∫ t in (2043/1450 : ℝ)..(406/275 : ℝ), log (253/100 - t) / t := by
    refine intervalIntegral.integral_congr (fun x _ => ?_)
    have hx : (253/100 : ℝ) + ((-1) : ℝ) * x = 253/100 - x := by ring
    rw [hx]
  rw [hconv] at hmain
  have heq : (∫ t in (2043/1450 : ℝ)..(406/275 : ℝ), (5 * t)⁻¹ * log (253/100 - t)) = (1/5) * ∫ t in (2043/1450 : ℝ)..(406/275 : ℝ), log (253/100 - t) / t := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr (fun t ht => ?_)
    rw [Set.uIcc_of_le (by norm_num)] at ht
    have ht0 : t ≠ 0 := by linarith [ht.1]
    field_simp
  rw [heq]
  have hv : log ((253/100 : ℝ) + ((-1) : ℝ) * (46021/31900 : ℝ)) = log (17343/15950) := by
    congr 1
    norm_num
  have hr : ((406/275 : ℝ) / (2043/1450 : ℝ)) = (23548/22473 : ℝ) := by norm_num
  rw [hv, hr] at hmain
  simp only [integral_sub_pow_div (a := (2043/1450 : ℝ)) (b := (406/275 : ℝ)) (c := (46021/31900 : ℝ)) (by norm_num) (by norm_num)] at hmain
  simp only [Finset.sum_range_succ] at hmain
  norm_num [Nat.choose] at hmain
  have hY := (lg16).2
  have hX := (lg15).2
  have hX0 : (0:ℝ) < log (23548/22473) := by
    have h := (lg15).1
    linarith
  have h3 : (log (17343/15950) + (19818651217134301556571230294662334650206228818827105593601/22561467923223972320556640625000000000000000000000000000000000000000000 : ℝ) - ((-738666146914287860236276834622063/528551842796592004112232960807840) : ℝ)) ≤ (110399165954938208678022116631765996343867061692417266768643302852748956158012281874027548039198091449/74530659043851438107887934153394133778549730777740478515625000000000000000000000000000000000000000000 : ℝ) := by linarith
  have hBp : (0:ℝ) < (110399165954938208678022116631765996343867061692417266768643302852748956158012281874027548039198091449/74530659043851438107887934153394133778549730777740478515625000000000000000000000000000000000000000000 : ℝ) := by norm_num
  have s1 : (log (17343/15950) + (19818651217134301556571230294662334650206228818827105593601/22561467923223972320556640625000000000000000000000000000000000000000000 : ℝ) - ((-738666146914287860236276834622063/528551842796592004112232960807840) : ℝ)) * log (23548/22473) ≤ (110399165954938208678022116631765996343867061692417266768643302852748956158012281874027548039198091449/74530659043851438107887934153394133778549730777740478515625000000000000000000000000000000000000000000 : ℝ) * log (23548/22473) := mul_le_mul_of_nonneg_right h3 (le_of_lt hX0)
  have s2 : (110399165954938208678022116631765996343867061692417266768643302852748956158012281874027548039198091449/74530659043851438107887934153394133778549730777740478515625000000000000000000000000000000000000000000 : ℝ) * log (23548/22473) ≤ (110399165954938208678022116631765996343867061692417266768643302852748956158012281874027548039198091449/74530659043851438107887934153394133778549730777740478515625000000000000000000000000000000000000000000 : ℝ) * (0.04672630253215937645 : ℝ) := mul_le_mul_of_nonneg_left (by linarith [hX]) (le_of_lt hBp)
  have h4 := le_trans s1 s2
  have key : (1/5) * ((110399165954938208678022116631765996343867061692417266768643302852748956158012281874027548039198091449/74530659043851438107887934153394133778549730777740478515625000000000000000000000000000000000000000000 : ℝ) * (934526050643187529/20000000000000000000 : ℝ) - (289910304088486772074255334803555/4439835479491372834542756870785856 : ℝ)) ≤ (0.000783239159 : ℝ) := by norm_num
  linarith [hmain, h4, key]

/-- Bounds for `∫ t in (2043/1450 : ℝ)..(406/275 : ℝ), (5 * t)⁻¹ * log (57431/5000 - 353/100 * t)` by the logarithm series at the midpoint. -/
private theorem in10_lo :
    (0.017339044478 : ℝ) ≤ ∫ t in (2043/1450 : ℝ)..(406/275 : ℝ), (5 * t)⁻¹ * log (57431/5000 - 353/100 * t) := by
  have hxr : ∀ t ∈ uIcc (2043/1450 : ℝ) (406/275 : ℝ), |((-353/100) : ℝ) * ((46021/31900 : ℝ) - t) / ((57431/5000 : ℝ) + ((-353/100) : ℝ) * (46021/31900 : ℝ))| ≤ (186057607/10000000000 : ℝ) := by
    intro t ht
    rw [uIcc_of_le (by norm_num)] at ht
    rw [abs_div, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < (57431/5000 : ℝ) + ((-353/100) : ℝ) * (46021/31900 : ℝ)), (by norm_num : |((-353/100) : ℝ)| = (353/100 : ℝ))]
    rw [div_le_iff₀ (by norm_num : (0:ℝ) < (57431/5000 : ℝ) + ((-353/100) : ℝ) * (46021/31900 : ℝ))]
    have habs : |46021/31900 - t| ≤ (406/275 - 2043/1450) / 2 := by
      rw [abs_le]
      constructor <;> linarith [ht.1, ht.2]
    nlinarith [habs, abs_nonneg (46021/31900 - t)]
  have hmain := (log_affine_div_bounds (al := (57431/5000 : ℝ)) (be := ((-353/100) : ℝ)) (a := (2043/1450 : ℝ)) (b := (406/275 : ℝ)) (c := (46021/31900 : ℝ)) (r := (186057607/10000000000 : ℝ)) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hxr 6).1
  have hconv : (∫ t in (2043/1450 : ℝ)..(406/275 : ℝ), log ((57431/5000 : ℝ) + ((-353/100) : ℝ) * t) / t) = ∫ t in (2043/1450 : ℝ)..(406/275 : ℝ), log (57431/5000 - 353/100 * t) / t := by
    refine intervalIntegral.integral_congr (fun x _ => ?_)
    have hx : (57431/5000 : ℝ) + ((-353/100) : ℝ) * x = 57431/5000 - 353/100 * x := by ring
    rw [hx]
  rw [hconv] at hmain
  have heq : (∫ t in (2043/1450 : ℝ)..(406/275 : ℝ), (5 * t)⁻¹ * log (57431/5000 - 353/100 * t)) = (1/5) * ∫ t in (2043/1450 : ℝ)..(406/275 : ℝ), log (57431/5000 - 353/100 * t) / t := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr (fun t ht => ?_)
    rw [Set.uIcc_of_le (by norm_num)] at ht
    have ht0 : t ≠ 0 := by linarith [ht.1]
    field_simp
  rw [heq]
  have hv : log ((57431/5000 : ℝ) + ((-353/100) : ℝ) * (46021/31900 : ℝ)) = log (4079113/638000) := by
    congr 1
    norm_num
  have hr : ((406/275 : ℝ) / (2043/1450 : ℝ)) = (23548/22473 : ℝ) := by norm_num
  rw [hv, hr] at hmain
  simp only [integral_sub_pow_div (a := (2043/1450 : ℝ)) (b := (406/275 : ℝ)) (c := (46021/31900 : ℝ)) (by norm_num) (by norm_num)] at hmain
  simp only [Finset.sum_range_succ] at hmain
  norm_num [Nat.choose] at hmain
  have hY := (lg17).1
  have hX := (lg15).1
  have hX0 : (0:ℝ) < log (23548/22473) := by
    have h := (lg15).1
    linarith
  have h3 : (36529557569306635042963098035148584912417152102411799870752231783088555313456586214493720952879716685687916371/15070118517010111179585471476280520322192377359779000000000000000000000000000000000000000000000000000000000000 : ℝ) ≤ (log (4079113/638000) - (7718484147418760369849159484579888203872037244894433620343/9813942393000000000000000000000000000000000000000000000000000000000000 : ℝ) - ((-98240548820491034365319915404412331331146373/172753034944744402852474084324040573797837500) : ℝ)) := by linarith
  have hAp : (0:ℝ) < (36529557569306635042963098035148584912417152102411799870752231783088555313456586214493720952879716685687916371/15070118517010111179585471476280520322192377359779000000000000000000000000000000000000000000000000000000000000 : ℝ) := by norm_num
  have hBp : (0:ℝ) < (log (4079113/638000) - (7718484147418760369849159484579888203872037244894433620343/9813942393000000000000000000000000000000000000000000000000000000000000 : ℝ) - ((-98240548820491034365319915404412331331146373/172753034944744402852474084324040573797837500) : ℝ)) := by linarith [h3, hAp]
  have h4 : (36529557569306635042963098035148584912417152102411799870752231783088555313456586214493720952879716685687916371/15070118517010111179585471476280520322192377359779000000000000000000000000000000000000000000000000000000000000 : ℝ) * (0.04672630253215937644 : ℝ) ≤ (log (4079113/638000) - (7718484147418760369849159484579888203872037244894433620343/9813942393000000000000000000000000000000000000000000000000000000000000 : ℝ) - ((-98240548820491034365319915404412331331146373/172753034944744402852474084324040573797837500) : ℝ)) * log (23548/22473) := mul_le_mul h3 hX (by norm_num) (le_of_lt hBp)
  have key : (0.017339044478 : ℝ) ≤ (1/5) * ((36529557569306635042963098035148584912417152102411799870752231783088555313456586214493720952879716685687916371/15070118517010111179585471476280520322192377359779000000000000000000000000000000000000000000000000000000000000 : ℝ) * (1168157563303984411/25000000000000000000 : ℝ) - (137691413679836190125686817515260757562726/5182591048342332085574222529721217213935125 : ℝ)) := by norm_num
  linarith [hmain, h4, key]

/-- Bounds for `∫ t in (2043/1450 : ℝ)..(406/275 : ℝ), (5 * t)⁻¹ * log (57431/5000 - 353/100 * t)` by the logarithm series at the midpoint. -/
private theorem in10_hi :
    (∫ t in (2043/1450 : ℝ)..(406/275 : ℝ), (5 * t)⁻¹ * log (57431/5000 - 353/100 * t)) ≤ (0.017339044479 : ℝ) := by
  have hxr : ∀ t ∈ uIcc (2043/1450 : ℝ) (406/275 : ℝ), |((-353/100) : ℝ) * ((46021/31900 : ℝ) - t) / ((57431/5000 : ℝ) + ((-353/100) : ℝ) * (46021/31900 : ℝ))| ≤ (186057607/10000000000 : ℝ) := by
    intro t ht
    rw [uIcc_of_le (by norm_num)] at ht
    rw [abs_div, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < (57431/5000 : ℝ) + ((-353/100) : ℝ) * (46021/31900 : ℝ)), (by norm_num : |((-353/100) : ℝ)| = (353/100 : ℝ))]
    rw [div_le_iff₀ (by norm_num : (0:ℝ) < (57431/5000 : ℝ) + ((-353/100) : ℝ) * (46021/31900 : ℝ))]
    have habs : |46021/31900 - t| ≤ (406/275 - 2043/1450) / 2 := by
      rw [abs_le]
      constructor <;> linarith [ht.1, ht.2]
    nlinarith [habs, abs_nonneg (46021/31900 - t)]
  have hmain := (log_affine_div_bounds (al := (57431/5000 : ℝ)) (be := ((-353/100) : ℝ)) (a := (2043/1450 : ℝ)) (b := (406/275 : ℝ)) (c := (46021/31900 : ℝ)) (r := (186057607/10000000000 : ℝ)) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hxr 6).2
  have hconv : (∫ t in (2043/1450 : ℝ)..(406/275 : ℝ), log ((57431/5000 : ℝ) + ((-353/100) : ℝ) * t) / t) = ∫ t in (2043/1450 : ℝ)..(406/275 : ℝ), log (57431/5000 - 353/100 * t) / t := by
    refine intervalIntegral.integral_congr (fun x _ => ?_)
    have hx : (57431/5000 : ℝ) + ((-353/100) : ℝ) * x = 57431/5000 - 353/100 * x := by ring
    rw [hx]
  rw [hconv] at hmain
  have heq : (∫ t in (2043/1450 : ℝ)..(406/275 : ℝ), (5 * t)⁻¹ * log (57431/5000 - 353/100 * t)) = (1/5) * ∫ t in (2043/1450 : ℝ)..(406/275 : ℝ), log (57431/5000 - 353/100 * t) / t := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr (fun t ht => ?_)
    rw [Set.uIcc_of_le (by norm_num)] at ht
    have ht0 : t ≠ 0 := by linarith [ht.1]
    field_simp
  rw [heq]
  have hv : log ((57431/5000 : ℝ) + ((-353/100) : ℝ) * (46021/31900 : ℝ)) = log (4079113/638000) := by
    congr 1
    norm_num
  have hr : ((406/275 : ℝ) / (2043/1450 : ℝ)) = (23548/22473 : ℝ) := by norm_num
  rw [hv, hr] at hmain
  simp only [integral_sub_pow_div (a := (2043/1450 : ℝ)) (b := (406/275 : ℝ)) (c := (46021/31900 : ℝ)) (by norm_num) (by norm_num)] at hmain
  simp only [Finset.sum_range_succ] at hmain
  norm_num [Nat.choose] at hmain
  have hY := (lg17).2
  have hX := (lg15).2
  have hX0 : (0:ℝ) < log (23548/22473) := by
    have h := (lg15).1
    linarith
  have h3 : (log (4079113/638000) + (7718484147418760369849159484579888203872037244894433620343/9813942393000000000000000000000000000000000000000000000000000000000000 : ℝ) - ((-98240548820491034365319915404412331331146373/172753034944744402852474084324040573797837500) : ℝ)) ≤ (109588672707991019345962170397979515605356136486336802465184303333527024059630241356518837141360849942936250887/45210355551030333538756414428841560966577132079337000000000000000000000000000000000000000000000000000000000000 : ℝ) := by linarith
  have hBp : (0:ℝ) < (109588672707991019345962170397979515605356136486336802465184303333527024059630241356518837141360849942936250887/45210355551030333538756414428841560966577132079337000000000000000000000000000000000000000000000000000000000000 : ℝ) := by norm_num
  have s1 : (log (4079113/638000) + (7718484147418760369849159484579888203872037244894433620343/9813942393000000000000000000000000000000000000000000000000000000000000 : ℝ) - ((-98240548820491034365319915404412331331146373/172753034944744402852474084324040573797837500) : ℝ)) * log (23548/22473) ≤ (109588672707991019345962170397979515605356136486336802465184303333527024059630241356518837141360849942936250887/45210355551030333538756414428841560966577132079337000000000000000000000000000000000000000000000000000000000000 : ℝ) * log (23548/22473) := mul_le_mul_of_nonneg_right h3 (le_of_lt hX0)
  have s2 : (109588672707991019345962170397979515605356136486336802465184303333527024059630241356518837141360849942936250887/45210355551030333538756414428841560966577132079337000000000000000000000000000000000000000000000000000000000000 : ℝ) * log (23548/22473) ≤ (109588672707991019345962170397979515605356136486336802465184303333527024059630241356518837141360849942936250887/45210355551030333538756414428841560966577132079337000000000000000000000000000000000000000000000000000000000000 : ℝ) * (0.04672630253215937645 : ℝ) := mul_le_mul_of_nonneg_left (by linarith [hX]) (le_of_lt hBp)
  have h4 := le_trans s1 s2
  have key : (1/5) * ((109588672707991019345962170397979515605356136486336802465184303333527024059630241356518837141360849942936250887/45210355551030333538756414428841560966577132079337000000000000000000000000000000000000000000000000000000000000 : ℝ) * (934526050643187529/20000000000000000000 : ℝ) - (137691413679836190125686817515260757562726/5182591048342332085574222529721217213935125 : ℝ)) ≤ (0.017339044479 : ℝ) := by norm_num
  linarith [hmain, h4, key]

/-- Bounds for `∫ t in (2043/1450 : ℝ)..(406/275 : ℝ), (5 * t)⁻¹ * log (4086/625 - 61/25 * t)` by the logarithm series at the midpoint. -/
private theorem in11_lo :
    (0.010321995249 : ℝ) ≤ ∫ t in (2043/1450 : ℝ)..(406/275 : ℝ), (5 * t)⁻¹ * log (4086/625 - 61/25 * t) := by
  have hxr : ∀ t ∈ uIcc (2043/1450 : ℝ) (406/275 : ℝ), |((-61/25) : ℝ) * ((46021/31900 : ℝ) - t) / ((4086/625 : ℝ) + ((-61/25) : ℝ) * (46021/31900 : ℝ))| ≤ (136248133/5000000000 : ℝ) := by
    intro t ht
    rw [uIcc_of_le (by norm_num)] at ht
    rw [abs_div, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < (4086/625 : ℝ) + ((-61/25) : ℝ) * (46021/31900 : ℝ)), (by norm_num : |((-61/25) : ℝ)| = (61/25 : ℝ))]
    rw [div_le_iff₀ (by norm_num : (0:ℝ) < (4086/625 : ℝ) + ((-61/25) : ℝ) * (46021/31900 : ℝ))]
    have habs : |46021/31900 - t| ≤ (406/275 - 2043/1450) / 2 := by
      rw [abs_le]
      constructor <;> linarith [ht.1, ht.2]
    nlinarith [habs, abs_nonneg (46021/31900 - t)]
  have hmain := (log_affine_div_bounds (al := (4086/625 : ℝ)) (be := ((-61/25) : ℝ)) (a := (2043/1450 : ℝ)) (b := (406/275 : ℝ)) (c := (46021/31900 : ℝ)) (r := (136248133/5000000000 : ℝ)) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hxr 7).1
  have hconv : (∫ t in (2043/1450 : ℝ)..(406/275 : ℝ), log ((4086/625 : ℝ) + ((-61/25) : ℝ) * t) / t) = ∫ t in (2043/1450 : ℝ)..(406/275 : ℝ), log (4086/625 - 61/25 * t) / t := by
    refine intervalIntegral.integral_congr (fun x _ => ?_)
    have hx : (4086/625 : ℝ) + ((-61/25) : ℝ) * x = 4086/625 - 61/25 * x := by ring
    rw [hx]
  rw [hconv] at hmain
  have heq : (∫ t in (2043/1450 : ℝ)..(406/275 : ℝ), (5 * t)⁻¹ * log (4086/625 - 61/25 * t)) = (1/5) * ∫ t in (2043/1450 : ℝ)..(406/275 : ℝ), log (4086/625 - 61/25 * t) / t := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr (fun t ht => ?_)
    rw [Set.uIcc_of_le (by norm_num)] at ht
    have ht0 : t ≠ 0 := by linarith [ht.1]
    field_simp
  rw [heq]
  have hv : log ((4086/625 : ℝ) + ((-61/25) : ℝ) * (46021/31900 : ℝ)) = log (481291/159500) := by
    congr 1
    norm_num
  have hr : ((406/275 : ℝ) / (2043/1450 : ℝ)) = (23548/22473 : ℝ) := by norm_num
  rw [hv, hr] at hmain
  simp only [integral_sub_pow_div (a := (2043/1450 : ℝ)) (b := (406/275 : ℝ)) (c := (46021/31900 : ℝ)) (by norm_num) (by norm_num)] at hmain
  simp only [Finset.sum_range_succ] at hmain
  norm_num [Nat.choose] at hmain
  have hY := (lg18).1
  have hX := (lg15).1
  have hX0 : (0:ℝ) < log (23548/22473) := by
    have h := (lg15).1
    linarith
  have h3 : (33236045899326369982129310638009607370843395359530752463288839383963404344058418653322200503024849220261838164282889803/15911593124386185107489949563257592807780966326721796875000000000000000000000000000000000000000000000000000000000000000 : ℝ) ≤ (log (481291/159500) - (118752969707679689306755071417477864283087261726806973104439887841/379980614609375000000000000000000000000000000000000000000000000000000000000000 : ℝ) - ((-12881277579336388875870637190360818531161920919/13085859278590689756081629123336684237786562500) : ℝ)) := by linarith
  have hAp : (0:ℝ) < (33236045899326369982129310638009607370843395359530752463288839383963404344058418653322200503024849220261838164282889803/15911593124386185107489949563257592807780966326721796875000000000000000000000000000000000000000000000000000000000000000 : ℝ) := by norm_num
  have hBp : (0:ℝ) < (log (481291/159500) - (118752969707679689306755071417477864283087261726806973104439887841/379980614609375000000000000000000000000000000000000000000000000000000000000000 : ℝ) - ((-12881277579336388875870637190360818531161920919/13085859278590689756081629123336684237786562500) : ℝ)) := by linarith [h3, hAp]
  have h4 : (33236045899326369982129310638009607370843395359530752463288839383963404344058418653322200503024849220261838164282889803/15911593124386185107489949563257592807780966326721796875000000000000000000000000000000000000000000000000000000000000000 : ℝ) * (0.04672630253215937644 : ℝ) ≤ (log (481291/159500) - (118752969707679689306755071417477864283087261726806973104439887841/379980614609375000000000000000000000000000000000000000000000000000000000000000 : ℝ) - ((-12881277579336388875870637190360818531161920919/13085859278590689756081629123336684237786562500) : ℝ)) * log (23548/22473) := mul_le_mul h3 hX (by norm_num) (le_of_lt hBp)
  have key : (0.010321995249 : ℝ) ≤ (1/5) * ((33236045899326369982129310638009607370843395359530752463288839383963404344058418653322200503024849220261838164282889803/15911593124386185107489949563257592807780966326721796875000000000000000000000000000000000000000000000000000000000000000 : ℝ) * (1168157563303984411/25000000000000000000 : ℝ) - (126386484027520801615441542266046603598788446/2748030448504044848777142115900703689935178125 : ℝ)) := by norm_num
  linarith [hmain, h4, key]

/-- Bounds for `∫ t in (2043/1450 : ℝ)..(406/275 : ℝ), (5 * t)⁻¹ * log (4086/625 - 61/25 * t)` by the logarithm series at the midpoint. -/
private theorem in11_hi :
    (∫ t in (2043/1450 : ℝ)..(406/275 : ℝ), (5 * t)⁻¹ * log (4086/625 - 61/25 * t)) ≤ (0.010321995250 : ℝ) := by
  have hxr : ∀ t ∈ uIcc (2043/1450 : ℝ) (406/275 : ℝ), |((-61/25) : ℝ) * ((46021/31900 : ℝ) - t) / ((4086/625 : ℝ) + ((-61/25) : ℝ) * (46021/31900 : ℝ))| ≤ (136248133/5000000000 : ℝ) := by
    intro t ht
    rw [uIcc_of_le (by norm_num)] at ht
    rw [abs_div, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < (4086/625 : ℝ) + ((-61/25) : ℝ) * (46021/31900 : ℝ)), (by norm_num : |((-61/25) : ℝ)| = (61/25 : ℝ))]
    rw [div_le_iff₀ (by norm_num : (0:ℝ) < (4086/625 : ℝ) + ((-61/25) : ℝ) * (46021/31900 : ℝ))]
    have habs : |46021/31900 - t| ≤ (406/275 - 2043/1450) / 2 := by
      rw [abs_le]
      constructor <;> linarith [ht.1, ht.2]
    nlinarith [habs, abs_nonneg (46021/31900 - t)]
  have hmain := (log_affine_div_bounds (al := (4086/625 : ℝ)) (be := ((-61/25) : ℝ)) (a := (2043/1450 : ℝ)) (b := (406/275 : ℝ)) (c := (46021/31900 : ℝ)) (r := (136248133/5000000000 : ℝ)) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hxr 7).2
  have hconv : (∫ t in (2043/1450 : ℝ)..(406/275 : ℝ), log ((4086/625 : ℝ) + ((-61/25) : ℝ) * t) / t) = ∫ t in (2043/1450 : ℝ)..(406/275 : ℝ), log (4086/625 - 61/25 * t) / t := by
    refine intervalIntegral.integral_congr (fun x _ => ?_)
    have hx : (4086/625 : ℝ) + ((-61/25) : ℝ) * x = 4086/625 - 61/25 * x := by ring
    rw [hx]
  rw [hconv] at hmain
  have heq : (∫ t in (2043/1450 : ℝ)..(406/275 : ℝ), (5 * t)⁻¹ * log (4086/625 - 61/25 * t)) = (1/5) * ∫ t in (2043/1450 : ℝ)..(406/275 : ℝ), log (4086/625 - 61/25 * t) / t := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr (fun t ht => ?_)
    rw [Set.uIcc_of_le (by norm_num)] at ht
    have ht0 : t ≠ 0 := by linarith [ht.1]
    field_simp
  rw [heq]
  have hv : log ((4086/625 : ℝ) + ((-61/25) : ℝ) * (46021/31900 : ℝ)) = log (481291/159500) := by
    congr 1
    norm_num
  have hr : ((406/275 : ℝ) / (2043/1450 : ℝ)) = (23548/22473 : ℝ) := by norm_num
  rw [hv, hr] at hmain
  simp only [integral_sub_pow_div (a := (2043/1450 : ℝ)) (b := (406/275 : ℝ)) (c := (46021/31900 : ℝ)) (by norm_num) (by norm_num)] at hmain
  simp only [Finset.sum_range_succ] at hmain
  norm_num [Nat.choose] at hmain
  have hY := (lg18).2
  have hX := (lg15).2
  have hX0 : (0:ℝ) < log (23548/22473) := by
    have h := (lg15).1
    linarith
  have h3 : (log (481291/159500) + (118752969707679689306755071417477864283087261726806973104439887841/379980614609375000000000000000000000000000000000000000000000000000000000000000 : ℝ) - ((-12881277579336388875870637190360818531161920919/13085859278590689756081629123336684237786562500) : ℝ)) ≤ (33236045899336315484051686981239885584460346592740734846487071953090396437191581346677799496975150779738161835717110197/15911593124386185107489949563257592807780966326721796875000000000000000000000000000000000000000000000000000000000000000 : ℝ) := by linarith
  have hBp : (0:ℝ) < (33236045899336315484051686981239885584460346592740734846487071953090396437191581346677799496975150779738161835717110197/15911593124386185107489949563257592807780966326721796875000000000000000000000000000000000000000000000000000000000000000 : ℝ) := by norm_num
  have s1 : (log (481291/159500) + (118752969707679689306755071417477864283087261726806973104439887841/379980614609375000000000000000000000000000000000000000000000000000000000000000 : ℝ) - ((-12881277579336388875870637190360818531161920919/13085859278590689756081629123336684237786562500) : ℝ)) * log (23548/22473) ≤ (33236045899336315484051686981239885584460346592740734846487071953090396437191581346677799496975150779738161835717110197/15911593124386185107489949563257592807780966326721796875000000000000000000000000000000000000000000000000000000000000000 : ℝ) * log (23548/22473) := mul_le_mul_of_nonneg_right h3 (le_of_lt hX0)
  have s2 : (33236045899336315484051686981239885584460346592740734846487071953090396437191581346677799496975150779738161835717110197/15911593124386185107489949563257592807780966326721796875000000000000000000000000000000000000000000000000000000000000000 : ℝ) * log (23548/22473) ≤ (33236045899336315484051686981239885584460346592740734846487071953090396437191581346677799496975150779738161835717110197/15911593124386185107489949563257592807780966326721796875000000000000000000000000000000000000000000000000000000000000000 : ℝ) * (0.04672630253215937645 : ℝ) := mul_le_mul_of_nonneg_left (by linarith [hX]) (le_of_lt hBp)
  have h4 := le_trans s1 s2
  have key : (1/5) * ((33236045899336315484051686981239885584460346592740734846487071953090396437191581346677799496975150779738161835717110197/15911593124386185107489949563257592807780966326721796875000000000000000000000000000000000000000000000000000000000000000 : ℝ) * (934526050643187529/20000000000000000000 : ℝ) - (126386484027520801615441542266046603598788446/2748030448504044848777142115900703689935178125 : ℝ)) ≤ (0.010321995250 : ℝ) := by norm_num
  linarith [hmain, h4, key]

/-- Bounds for `∫ t in (2043/1450 : ℝ)..(406/275 : ℝ), (5 * t)⁻¹ * log (4313/500 - 29/10 * t)` by the logarithm series at the midpoint. -/
private theorem in12_lo :
    (0.013936183004 : ℝ) ≤ ∫ t in (2043/1450 : ℝ)..(406/275 : ℝ), (5 * t)⁻¹ * log (4313/500 - 29/10 * t) := by
  have hxr : ∀ t ∈ uIcc (2043/1450 : ℝ) (406/275 : ℝ), |((-29/10) : ℝ) * ((46021/31900 : ℝ) - t) / ((4313/500 : ℝ) + ((-29/10) : ℝ) * (46021/31900 : ℝ))| ≤ (219993861/10000000000 : ℝ) := by
    intro t ht
    rw [uIcc_of_le (by norm_num)] at ht
    rw [abs_div, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < (4313/500 : ℝ) + ((-29/10) : ℝ) * (46021/31900 : ℝ)), (by norm_num : |((-29/10) : ℝ)| = (29/10 : ℝ))]
    rw [div_le_iff₀ (by norm_num : (0:ℝ) < (4313/500 : ℝ) + ((-29/10) : ℝ) * (46021/31900 : ℝ))]
    have habs : |46021/31900 - t| ≤ (406/275 - 2043/1450) / 2 := by
      rw [abs_le]
      constructor <;> linarith [ht.1, ht.2]
    nlinarith [habs, abs_nonneg (46021/31900 - t)]
  have hmain := (log_affine_div_bounds (al := (4313/500 : ℝ)) (be := ((-29/10) : ℝ)) (a := (2043/1450 : ℝ)) (b := (406/275 : ℝ)) (c := (46021/31900 : ℝ)) (r := (219993861/10000000000 : ℝ)) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hxr 7).1
  have hconv : (∫ t in (2043/1450 : ℝ)..(406/275 : ℝ), log ((4313/500 : ℝ) + ((-29/10) : ℝ) * t) / t) = ∫ t in (2043/1450 : ℝ)..(406/275 : ℝ), log (4313/500 - 29/10 * t) / t := by
    refine intervalIntegral.integral_congr (fun x _ => ?_)
    have hx : (4313/500 : ℝ) + ((-29/10) : ℝ) * x = 4313/500 - 29/10 * x := by ring
    rw [hx]
  rw [hconv] at hmain
  have heq : (∫ t in (2043/1450 : ℝ)..(406/275 : ℝ), (5 * t)⁻¹ * log (4313/500 - 29/10 * t)) = (1/5) * ∫ t in (2043/1450 : ℝ)..(406/275 : ℝ), log (4313/500 - 29/10 * t) / t := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr (fun t ht => ?_)
    rw [Set.uIcc_of_le (by norm_num)] at ht
    have ht0 : t ≠ 0 := by linarith [ht.1]
    field_simp
  rw [heq]
  have hv : log ((4313/500 : ℝ) + ((-29/10) : ℝ) * (46021/31900 : ℝ)) = log (9773/2200) := by
    congr 1
    norm_num
  have hr : ((406/275 : ℝ) / (2043/1450 : ℝ)) = (23548/22473 : ℝ) := by norm_num
  rw [hv, hr] at hmain
  simp only [integral_sub_pow_div (a := (2043/1450 : ℝ)) (b := (406/275 : ℝ)) (c := (46021/31900 : ℝ)) (by norm_num) (by norm_num)] at hmain
  simp only [Finset.sum_range_succ] at hmain
  norm_num [Nat.choose] at hmain
  have hY := (lg19).1
  have hX := (lg15).1
  have hX0 : (0:ℝ) < log (23548/22473) := by
    have h := (lg15).1
    linarith
  have h3 : (1324916736981381515533557544878967943572848727498408119743088392282891151601515351865203433292343780367289507/603053324015031939544375665920936939670000000000000000000000000000000000000000000000000000000000000000000000 : ℝ) ≤ (log (9773/2200) - (5486362444190943909643020751786049852430519390777256754095069875681/97800061390000000000000000000000000000000000000000000000000000000000000000000000 : ℝ) - ((-39443538254369145127316620694585987/55881056424827945111792986292812500) : ℝ)) := by linarith
  have hAp : (0:ℝ) < (1324916736981381515533557544878967943572848727498408119743088392282891151601515351865203433292343780367289507/603053324015031939544375665920936939670000000000000000000000000000000000000000000000000000000000000000000000 : ℝ) := by norm_num
  have hBp : (0:ℝ) < (log (9773/2200) - (5486362444190943909643020751786049852430519390777256754095069875681/97800061390000000000000000000000000000000000000000000000000000000000000000000000 : ℝ) - ((-39443538254369145127316620694585987/55881056424827945111792986292812500) : ℝ)) := by linarith [h3, hAp]
  have h4 : (1324916736981381515533557544878967943572848727498408119743088392282891151601515351865203433292343780367289507/603053324015031939544375665920936939670000000000000000000000000000000000000000000000000000000000000000000000 : ℝ) * (0.04672630253215937644 : ℝ) ≤ (log (9773/2200) - (5486362444190943909643020751786049852430519390777256754095069875681/97800061390000000000000000000000000000000000000000000000000000000000000000000000 : ℝ) - ((-39443538254369145127316620694585987/55881056424827945111792986292812500) : ℝ)) * log (23548/22473) := mul_le_mul h3 hX (by norm_num) (le_of_lt hBp)
  have key : (0.013936183004 : ℝ) ≤ (1/5) * ((1324916736981381515533557544878967943572848727498408119743088392282891151601515351865203433292343780367289507/603053324015031939544375665920936939670000000000000000000000000000000000000000000000000000000000000000000000 : ℝ) * (1168157563303984411/25000000000000000000 : ℝ) - (386990940952894318409304991454158/11735021849213868473476527121490625 : ℝ)) := by norm_num
  linarith [hmain, h4, key]

/-- Bounds for `∫ t in (2043/1450 : ℝ)..(406/275 : ℝ), (5 * t)⁻¹ * log (4313/500 - 29/10 * t)` by the logarithm series at the midpoint. -/
private theorem in12_hi :
    (∫ t in (2043/1450 : ℝ)..(406/275 : ℝ), (5 * t)⁻¹ * log (4313/500 - 29/10 * t)) ≤ (0.013936183005 : ℝ) := by
  have hxr : ∀ t ∈ uIcc (2043/1450 : ℝ) (406/275 : ℝ), |((-29/10) : ℝ) * ((46021/31900 : ℝ) - t) / ((4313/500 : ℝ) + ((-29/10) : ℝ) * (46021/31900 : ℝ))| ≤ (219993861/10000000000 : ℝ) := by
    intro t ht
    rw [uIcc_of_le (by norm_num)] at ht
    rw [abs_div, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < (4313/500 : ℝ) + ((-29/10) : ℝ) * (46021/31900 : ℝ)), (by norm_num : |((-29/10) : ℝ)| = (29/10 : ℝ))]
    rw [div_le_iff₀ (by norm_num : (0:ℝ) < (4313/500 : ℝ) + ((-29/10) : ℝ) * (46021/31900 : ℝ))]
    have habs : |46021/31900 - t| ≤ (406/275 - 2043/1450) / 2 := by
      rw [abs_le]
      constructor <;> linarith [ht.1, ht.2]
    nlinarith [habs, abs_nonneg (46021/31900 - t)]
  have hmain := (log_affine_div_bounds (al := (4313/500 : ℝ)) (be := ((-29/10) : ℝ)) (a := (2043/1450 : ℝ)) (b := (406/275 : ℝ)) (c := (46021/31900 : ℝ)) (r := (219993861/10000000000 : ℝ)) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hxr 7).2
  have hconv : (∫ t in (2043/1450 : ℝ)..(406/275 : ℝ), log ((4313/500 : ℝ) + ((-29/10) : ℝ) * t) / t) = ∫ t in (2043/1450 : ℝ)..(406/275 : ℝ), log (4313/500 - 29/10 * t) / t := by
    refine intervalIntegral.integral_congr (fun x _ => ?_)
    have hx : (4313/500 : ℝ) + ((-29/10) : ℝ) * x = 4313/500 - 29/10 * x := by ring
    rw [hx]
  rw [hconv] at hmain
  have heq : (∫ t in (2043/1450 : ℝ)..(406/275 : ℝ), (5 * t)⁻¹ * log (4313/500 - 29/10 * t)) = (1/5) * ∫ t in (2043/1450 : ℝ)..(406/275 : ℝ), log (4313/500 - 29/10 * t) / t := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr (fun t ht => ?_)
    rw [Set.uIcc_of_le (by norm_num)] at ht
    have ht0 : t ≠ 0 := by linarith [ht.1]
    field_simp
  rw [heq]
  have hv : log ((4313/500 : ℝ) + ((-29/10) : ℝ) * (46021/31900 : ℝ)) = log (9773/2200) := by
    congr 1
    norm_num
  have hr : ((406/275 : ℝ) / (2043/1450 : ℝ)) = (23548/22473 : ℝ) := by norm_num
  rw [hv, hr] at hmain
  simp only [integral_sub_pow_div (a := (2043/1450 : ℝ)) (b := (406/275 : ℝ)) (c := (46021/31900 : ℝ)) (by norm_num) (by norm_num)] at hmain
  simp only [Finset.sum_range_succ] at hmain
  norm_num [Nat.choose] at hmain
  have hY := (lg19).2
  have hX := (lg15).2
  have hX0 : (0:ℝ) < log (23548/22473) := by
    have h := (lg15).1
    linarith
  have h3 : (log (9773/2200) + (5486362444190943909643020751786049852430519390777256754095069875681/97800061390000000000000000000000000000000000000000000000000000000000000000000000 : ℝ) - ((-39443538254369145127316620694585987/55881056424827945111792986292812500) : ℝ)) ≤ (1324916736981449175397091171326204999147692090892713379341411607717108848398484648134796566707656219632710493/603053324015031939544375665920936939670000000000000000000000000000000000000000000000000000000000000000000000 : ℝ) := by linarith
  have hBp : (0:ℝ) < (1324916736981449175397091171326204999147692090892713379341411607717108848398484648134796566707656219632710493/603053324015031939544375665920936939670000000000000000000000000000000000000000000000000000000000000000000000 : ℝ) := by norm_num
  have s1 : (log (9773/2200) + (5486362444190943909643020751786049852430519390777256754095069875681/97800061390000000000000000000000000000000000000000000000000000000000000000000000 : ℝ) - ((-39443538254369145127316620694585987/55881056424827945111792986292812500) : ℝ)) * log (23548/22473) ≤ (1324916736981449175397091171326204999147692090892713379341411607717108848398484648134796566707656219632710493/603053324015031939544375665920936939670000000000000000000000000000000000000000000000000000000000000000000000 : ℝ) * log (23548/22473) := mul_le_mul_of_nonneg_right h3 (le_of_lt hX0)
  have s2 : (1324916736981449175397091171326204999147692090892713379341411607717108848398484648134796566707656219632710493/603053324015031939544375665920936939670000000000000000000000000000000000000000000000000000000000000000000000 : ℝ) * log (23548/22473) ≤ (1324916736981449175397091171326204999147692090892713379341411607717108848398484648134796566707656219632710493/603053324015031939544375665920936939670000000000000000000000000000000000000000000000000000000000000000000000 : ℝ) * (0.04672630253215937645 : ℝ) := mul_le_mul_of_nonneg_left (by linarith [hX]) (le_of_lt hBp)
  have h4 := le_trans s1 s2
  have key : (1/5) * ((1324916736981449175397091171326204999147692090892713379341411607717108848398484648134796566707656219632710493/603053324015031939544375665920936939670000000000000000000000000000000000000000000000000000000000000000000000 : ℝ) * (934526050643187529/20000000000000000000 : ℝ) - (386990940952894318409304991454158/11735021849213868473476527121490625 : ℝ)) ≤ (0.013936183005 : ℝ) := by norm_num
  linarith [hmain, h4, key]

/-- Bounds for `∫ t in (2043/1450 : ℝ)..(406/275 : ℝ), (5 * (227/50 - t))⁻¹ * log (57431/5000 - 353/100 * t)` by the logarithm series at the midpoint. -/
private theorem in13_lo :
    (0.008074036421 : ℝ) ≤ ∫ t in (2043/1450 : ℝ)..(406/275 : ℝ), (5 * (227/50 - t))⁻¹ * log (57431/5000 - 353/100 * t) := by
  have hxr : ∀ t ∈ uIcc (337/110 : ℝ) (454/145 : ℝ), |(353/100 : ℝ) * ((19761/6380 : ℝ) - t) / (((-227/50) : ℝ) + (353/100 : ℝ) * (19761/6380 : ℝ))| ≤ (186057607/10000000000 : ℝ) := by
    intro t ht
    rw [uIcc_of_le (by norm_num)] at ht
    rw [abs_div, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < ((-227/50) : ℝ) + (353/100 : ℝ) * (19761/6380 : ℝ)), (by norm_num : |(353/100 : ℝ)| = (353/100 : ℝ))]
    rw [div_le_iff₀ (by norm_num : (0:ℝ) < ((-227/50) : ℝ) + (353/100 : ℝ) * (19761/6380 : ℝ))]
    have habs : |19761/6380 - t| ≤ (454/145 - 337/110) / 2 := by
      rw [abs_le]
      constructor <;> linarith [ht.1, ht.2]
    nlinarith [habs, abs_nonneg (19761/6380 - t)]
  have hmain := (log_affine_div_bounds (al := ((-227/50) : ℝ)) (be := (353/100 : ℝ)) (a := (337/110 : ℝ)) (b := (454/145 : ℝ)) (c := (19761/6380 : ℝ)) (r := (186057607/10000000000 : ℝ)) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hxr 6).1
  have heq : (∫ t in (2043/1450 : ℝ)..(406/275 : ℝ), (5 * (227/50 - t))⁻¹ * log (57431/5000 - 353/100 * t)) = (1/5) * ∫ t in (2043/1450 : ℝ)..(406/275 : ℝ), log (57431/5000 - 353/100 * t) / (227/50 - t) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr (fun t ht => ?_)
    rw [Set.uIcc_of_le (by norm_num)] at ht
    have ht0 : (227/50 : ℝ) - t ≠ 0 := by linarith [ht.2]
    field_simp
  rw [heq]
  have hsub : (∫ t in (2043/1450 : ℝ)..(406/275 : ℝ), log (57431/5000 - 353/100 * t) / (227/50 - t)) = ∫ t in (337/110 : ℝ)..(454/145 : ℝ), log (((-227/50) + (353/100) * t)) / t := by
    have h1 : (∫ t in (2043/1450 : ℝ)..(406/275 : ℝ), log (57431/5000 - 353/100 * t) / (227/50 - t)) = ∫ t in (2043/1450 : ℝ)..(406/275 : ℝ), log ((57431/5000 : ℝ) + ((-353/100) : ℝ) * t) / (227/50 - t) := by
      refine intervalIntegral.integral_congr (fun x _ => ?_)
      have hx : (57431/5000 - 353/100 * x) = (57431/5000 : ℝ) + ((-353/100) : ℝ) * x := by ring
      rw [hx]
    rw [h1, shift_gen (al := (57431/5000 : ℝ)) (be := ((-353/100) : ℝ)) (al2 := ((-227/50) : ℝ)) (be2 := (353/100 : ℝ)) (p := (2043/1450 : ℝ)) (q := (406/275 : ℝ)) (by intro x; ring)]
    rw [show (227/50 : ℝ) - (406/275 : ℝ) = (337/110 : ℝ) by norm_num, show (227/50 : ℝ) - (2043/1450 : ℝ) = (454/145 : ℝ) by norm_num]
    try
      refine intervalIntegral.integral_congr (fun x _ => ?_)
      congr 1
      ring
  rw [hsub]
  have hv : log (((-227/50) : ℝ) + (353/100 : ℝ) * (19761/6380 : ℝ)) = log (4079113/638000) := by
    congr 1
    norm_num
  have hr : ((454/145 : ℝ) / (337/110 : ℝ)) = (9988/9773 : ℝ) := by norm_num
  rw [hv, hr] at hmain
  simp only [integral_sub_pow_div (a := (337/110 : ℝ)) (b := (454/145 : ℝ)) (c := (19761/6380 : ℝ)) (by norm_num) (by norm_num)] at hmain
  simp only [Finset.sum_range_succ] at hmain
  norm_num [Nat.choose] at hmain
  have hY := (lg17).1
  have hX := (lg20).2
  have hX0 : (0:ℝ) < log (9988/9773) := by
    have h := (lg20).1
    linarith
  have h3 : ((-552254502261768029147373649723327762188355470093963999427743304650734334059630241356518837141360849942936250887/45210355551030333538756414428841560966577132079337000000000000000000000000000000000000000000000000000000000000) : ℝ) ≤ (log (4079113/638000) - (7718484147418760369849159484579888203872037244894433620343/9813942393000000000000000000000000000000000000000000000000000000000000 : ℝ) - (1296386495555404505888292779142094207699041/92134951970530348187986178306154972692180 : ℝ)) := by linarith
  have hneg : ((-552254502261768029147373649723327762188355470093963999427743304650734334059630241356518837141360849942936250887/45210355551030333538756414428841560966577132079337000000000000000000000000000000000000000000000000000000000000) : ℝ) ≤ 0 := by norm_num
  have s1 : ((-552254502261768029147373649723327762188355470093963999427743304650734334059630241356518837141360849942936250887/45210355551030333538756414428841560966577132079337000000000000000000000000000000000000000000000000000000000000) : ℝ) * (0.02176089106082808623 : ℝ) ≤ ((-552254502261768029147373649723327762188355470093963999427743304650734334059630241356518837141360849942936250887/45210355551030333538756414428841560966577132079337000000000000000000000000000000000000000000000000000000000000) : ℝ) * log (9988/9773) := mul_le_mul_of_nonpos_left (by linarith [hX]) hneg
  have s2 : ((-552254502261768029147373649723327762188355470093963999427743304650734334059630241356518837141360849942936250887/45210355551030333538756414428841560966577132079337000000000000000000000000000000000000000000000000000000000000) : ℝ) * log (9988/9773) ≤ (log (4079113/638000) - (7718484147418760369849159484579888203872037244894433620343/9813942393000000000000000000000000000000000000000000000000000000000000 : ℝ) - (1296386495555404505888292779142094207699041/92134951970530348187986178306154972692180 : ℝ)) * log (9988/9773) := mul_le_mul_of_nonneg_right h3 (le_of_lt hX0)
  have h4 := le_trans s1 s2
  have key : (0.008074036421 : ℝ) ≤ (1/5) * (((-552254502261768029147373649723327762188355470093963999427743304650734334059630241356518837141360849942936250887/45210355551030333538756414428841560966577132079337000000000000000000000000000000000000000000000000000000000000) : ℝ) * (2176089106082808623/100000000000000000000 : ℝ) - ((-12694623439316098907370233726422346368586/41460728386738656684593780237769737711481) : ℝ)) := by norm_num
  linarith [hmain, h4, key]

/-- Bounds for `∫ t in (2043/1450 : ℝ)..(406/275 : ℝ), (5 * (227/50 - t))⁻¹ * log (57431/5000 - 353/100 * t)` by the logarithm series at the midpoint. -/
private theorem in13_hi :
    (∫ t in (2043/1450 : ℝ)..(406/275 : ℝ), (5 * (227/50 - t))⁻¹ * log (57431/5000 - 353/100 * t)) ≤ (0.008074036422 : ℝ) := by
  have hxr : ∀ t ∈ uIcc (337/110 : ℝ) (454/145 : ℝ), |(353/100 : ℝ) * ((19761/6380 : ℝ) - t) / (((-227/50) : ℝ) + (353/100 : ℝ) * (19761/6380 : ℝ))| ≤ (186057607/10000000000 : ℝ) := by
    intro t ht
    rw [uIcc_of_le (by norm_num)] at ht
    rw [abs_div, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < ((-227/50) : ℝ) + (353/100 : ℝ) * (19761/6380 : ℝ)), (by norm_num : |(353/100 : ℝ)| = (353/100 : ℝ))]
    rw [div_le_iff₀ (by norm_num : (0:ℝ) < ((-227/50) : ℝ) + (353/100 : ℝ) * (19761/6380 : ℝ))]
    have habs : |19761/6380 - t| ≤ (454/145 - 337/110) / 2 := by
      rw [abs_le]
      constructor <;> linarith [ht.1, ht.2]
    nlinarith [habs, abs_nonneg (19761/6380 - t)]
  have hmain := (log_affine_div_bounds (al := ((-227/50) : ℝ)) (be := (353/100 : ℝ)) (a := (337/110 : ℝ)) (b := (454/145 : ℝ)) (c := (19761/6380 : ℝ)) (r := (186057607/10000000000 : ℝ)) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hxr 6).2
  have heq : (∫ t in (2043/1450 : ℝ)..(406/275 : ℝ), (5 * (227/50 - t))⁻¹ * log (57431/5000 - 353/100 * t)) = (1/5) * ∫ t in (2043/1450 : ℝ)..(406/275 : ℝ), log (57431/5000 - 353/100 * t) / (227/50 - t) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr (fun t ht => ?_)
    rw [Set.uIcc_of_le (by norm_num)] at ht
    have ht0 : (227/50 : ℝ) - t ≠ 0 := by linarith [ht.2]
    field_simp
  rw [heq]
  have hsub : (∫ t in (2043/1450 : ℝ)..(406/275 : ℝ), log (57431/5000 - 353/100 * t) / (227/50 - t)) = ∫ t in (337/110 : ℝ)..(454/145 : ℝ), log (((-227/50) + (353/100) * t)) / t := by
    have h1 : (∫ t in (2043/1450 : ℝ)..(406/275 : ℝ), log (57431/5000 - 353/100 * t) / (227/50 - t)) = ∫ t in (2043/1450 : ℝ)..(406/275 : ℝ), log ((57431/5000 : ℝ) + ((-353/100) : ℝ) * t) / (227/50 - t) := by
      refine intervalIntegral.integral_congr (fun x _ => ?_)
      have hx : (57431/5000 - 353/100 * x) = (57431/5000 : ℝ) + ((-353/100) : ℝ) * x := by ring
      rw [hx]
    rw [h1, shift_gen (al := (57431/5000 : ℝ)) (be := ((-353/100) : ℝ)) (al2 := ((-227/50) : ℝ)) (be2 := (353/100 : ℝ)) (p := (2043/1450 : ℝ)) (q := (406/275 : ℝ)) (by intro x; ring)]
    rw [show (227/50 : ℝ) - (406/275 : ℝ) = (337/110 : ℝ) by norm_num, show (227/50 : ℝ) - (2043/1450 : ℝ) = (454/145 : ℝ) by norm_num]
    try
      refine intervalIntegral.integral_congr (fun x _ => ?_)
      congr 1
      ring
  rw [hsub]
  have hv : log (((-227/50) : ℝ) + (353/100 : ℝ) * (19761/6380 : ℝ)) = log (4079113/638000) := by
    congr 1
    norm_num
  have hr : ((454/145 : ℝ) / (337/110 : ℝ)) = (9988/9773 : ℝ) := by norm_num
  rw [hv, hr] at hmain
  simp only [integral_sub_pow_div (a := (337/110 : ℝ)) (b := (454/145 : ℝ)) (c := (19761/6380 : ℝ)) (by norm_num) (by norm_num)] at hmain
  simp only [Finset.sum_range_succ] at hmain
  norm_num [Nat.choose] at hmain
  have hY := (lg17).2
  have hX := (lg20).1
  have hX0 : (0:ℝ) < log (9988/9773) := by
    have h := (lg20).1
    linarith
  have h3 : (log (4079113/638000) + (7718484147418760369849159484579888203872037244894433620343/9813942393000000000000000000000000000000000000000000000000000000000000 : ℝ) - (1296386495555404505888292779142094207699041/92134951970530348187986178306154972692180 : ℝ)) ≤ ((-552254502261696914930300773430794001320250789914862596574815696666472975940369758643481162858639150057063749113/45210355551030333538756414428841560966577132079337000000000000000000000000000000000000000000000000000000000000) : ℝ) := by linarith
  have hneg : ((-552254502261696914930300773430794001320250789914862596574815696666472975940369758643481162858639150057063749113/45210355551030333538756414428841560966577132079337000000000000000000000000000000000000000000000000000000000000) : ℝ) ≤ 0 := by norm_num
  have s1 : (log (4079113/638000) + (7718484147418760369849159484579888203872037244894433620343/9813942393000000000000000000000000000000000000000000000000000000000000 : ℝ) - (1296386495555404505888292779142094207699041/92134951970530348187986178306154972692180 : ℝ)) * log (9988/9773) ≤ ((-552254502261696914930300773430794001320250789914862596574815696666472975940369758643481162858639150057063749113/45210355551030333538756414428841560966577132079337000000000000000000000000000000000000000000000000000000000000) : ℝ) * log (9988/9773) := mul_le_mul_of_nonneg_right h3 (le_of_lt hX0)
  have s2 : ((-552254502261696914930300773430794001320250789914862596574815696666472975940369758643481162858639150057063749113/45210355551030333538756414428841560966577132079337000000000000000000000000000000000000000000000000000000000000) : ℝ) * log (9988/9773) ≤ ((-552254502261696914930300773430794001320250789914862596574815696666472975940369758643481162858639150057063749113/45210355551030333538756414428841560966577132079337000000000000000000000000000000000000000000000000000000000000) : ℝ) * (0.02176089106082808622 : ℝ) := by
    exact mul_le_mul_of_nonpos_left (by linarith [hX]) hneg
  have h4 := le_trans s1 s2
  have key : (1/5) * (((-552254502261696914930300773430794001320250789914862596574815696666472975940369758643481162858639150057063749113/45210355551030333538756414428841560966577132079337000000000000000000000000000000000000000000000000000000000000) : ℝ) * (1088044553041404311/50000000000000000000 : ℝ) - ((-12694623439316098907370233726422346368586/41460728386738656684593780237769737711481) : ℝ)) ≤ (0.008074036422 : ℝ) := by norm_num
  linarith [hmain, h4, key]

/-- Bounds for `∫ t in (2043/1450 : ℝ)..(406/275 : ℝ), (5 * (227/50 - t))⁻¹ * log (4086/625 - 61/25 * t)` by the logarithm series at the midpoint. -/
private theorem in14_lo :
    (0.004805699218 : ℝ) ≤ ∫ t in (2043/1450 : ℝ)..(406/275 : ℝ), (5 * (227/50 - t))⁻¹ * log (4086/625 - 61/25 * t) := by
  have hxr : ∀ t ∈ uIcc (337/110 : ℝ) (454/145 : ℝ), |(61/25 : ℝ) * ((19761/6380 : ℝ) - t) / (((-227/50) : ℝ) + (61/25 : ℝ) * (19761/6380 : ℝ))| ≤ (136248133/5000000000 : ℝ) := by
    intro t ht
    rw [uIcc_of_le (by norm_num)] at ht
    rw [abs_div, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < ((-227/50) : ℝ) + (61/25 : ℝ) * (19761/6380 : ℝ)), (by norm_num : |(61/25 : ℝ)| = (61/25 : ℝ))]
    rw [div_le_iff₀ (by norm_num : (0:ℝ) < ((-227/50) : ℝ) + (61/25 : ℝ) * (19761/6380 : ℝ))]
    have habs : |19761/6380 - t| ≤ (454/145 - 337/110) / 2 := by
      rw [abs_le]
      constructor <;> linarith [ht.1, ht.2]
    nlinarith [habs, abs_nonneg (19761/6380 - t)]
  have hmain := (log_affine_div_bounds (al := ((-227/50) : ℝ)) (be := (61/25 : ℝ)) (a := (337/110 : ℝ)) (b := (454/145 : ℝ)) (c := (19761/6380 : ℝ)) (r := (136248133/5000000000 : ℝ)) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hxr 7).1
  have heq : (∫ t in (2043/1450 : ℝ)..(406/275 : ℝ), (5 * (227/50 - t))⁻¹ * log (4086/625 - 61/25 * t)) = (1/5) * ∫ t in (2043/1450 : ℝ)..(406/275 : ℝ), log (4086/625 - 61/25 * t) / (227/50 - t) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr (fun t ht => ?_)
    rw [Set.uIcc_of_le (by norm_num)] at ht
    have ht0 : (227/50 : ℝ) - t ≠ 0 := by linarith [ht.2]
    field_simp
  rw [heq]
  have hsub : (∫ t in (2043/1450 : ℝ)..(406/275 : ℝ), log (4086/625 - 61/25 * t) / (227/50 - t)) = ∫ t in (337/110 : ℝ)..(454/145 : ℝ), log (((-227/50) + (61/25) * t)) / t := by
    have h1 : (∫ t in (2043/1450 : ℝ)..(406/275 : ℝ), log (4086/625 - 61/25 * t) / (227/50 - t)) = ∫ t in (2043/1450 : ℝ)..(406/275 : ℝ), log ((4086/625 : ℝ) + ((-61/25) : ℝ) * t) / (227/50 - t) := by
      refine intervalIntegral.integral_congr (fun x _ => ?_)
      have hx : (4086/625 - 61/25 * x) = (4086/625 : ℝ) + ((-61/25) : ℝ) * x := by ring
      rw [hx]
    rw [h1, shift_gen (al := (4086/625 : ℝ)) (be := ((-61/25) : ℝ)) (al2 := ((-227/50) : ℝ)) (be2 := (61/25 : ℝ)) (p := (2043/1450 : ℝ)) (q := (406/275 : ℝ)) (by intro x; ring)]
    rw [show (227/50 : ℝ) - (406/275 : ℝ) = (337/110 : ℝ) by norm_num, show (227/50 : ℝ) - (2043/1450 : ℝ) = (454/145 : ℝ) by norm_num]
    try
      refine intervalIntegral.integral_congr (fun x _ => ?_)
      congr 1
      ring
  rw [hsub]
  have hv : log (((-227/50) : ℝ) + (61/25 : ℝ) * (19761/6380 : ℝ)) = log (481291/159500) := by
    congr 1
    norm_num
  have hr : ((454/145 : ℝ) / (337/110 : ℝ)) = (9988/9773 : ℝ) := by norm_num
  rw [hv, hr] at hmain
  simp only [integral_sub_pow_div (a := (337/110 : ℝ)) (b := (454/145 : ℝ)) (c := (19761/6380 : ℝ)) (by norm_num) (by norm_num)] at hmain
  simp only [Finset.sum_range_succ] at hmain
  norm_num [Nat.choose] at hmain
  have hY := (lg18).1
  have hX := (lg20).2
  have hX0 : (0:ℝ) < log (9988/9773) := by
    have h := (lg20).1
    linarith
  have h3 : ((-383627229042490795491268530600850347668560085429063786349815880088005227950848797335239685642425021539962594547959587171/2273084732055169301069992794751084686825852332388828125000000000000000000000000000000000000000000000000000000000000000) : ℝ) ≤ (log (481291/159500) - (118752969707679689306755071417477864283087261726806973104439887841/379980614609375000000000000000000000000000000000000000000000000000000000000000 : ℝ) - (20324073016999137072218774977809241409136279/119642141975686306341317751984792541602620 : ℝ)) := by linarith
  have hneg : ((-383627229042490795491268530600850347668560085429063786349815880088005227950848797335239685642425021539962594547959587171/2273084732055169301069992794751084686825852332388828125000000000000000000000000000000000000000000000000000000000000000) : ℝ) ≤ 0 := by norm_num
  have s1 : ((-383627229042490795491268530600850347668560085429063786349815880088005227950848797335239685642425021539962594547959587171/2273084732055169301069992794751084686825852332388828125000000000000000000000000000000000000000000000000000000000000000) : ℝ) * (0.02176089106082808623 : ℝ) ≤ ((-383627229042490795491268530600850347668560085429063786349815880088005227950848797335239685642425021539962594547959587171/2273084732055169301069992794751084686825852332388828125000000000000000000000000000000000000000000000000000000000000000) : ℝ) * log (9988/9773) := mul_le_mul_of_nonpos_left (by linarith [hX]) hneg
  have s2 : ((-383627229042490795491268530600850347668560085429063786349815880088005227950848797335239685642425021539962594547959587171/2273084732055169301069992794751084686825852332388828125000000000000000000000000000000000000000000000000000000000000000) : ℝ) * log (9988/9773) ≤ (log (481291/159500) - (118752969707679689306755071417477864283087261726806973104439887841/379980614609375000000000000000000000000000000000000000000000000000000000000000 : ℝ) - (20324073016999137072218774977809241409136279/119642141975686306341317751984792541602620 : ℝ)) * log (9988/9773) := mul_le_mul_of_nonneg_right h3 (le_of_lt hX0)
  have h4 := le_trans s1 s2
  have key : (0.004805699218 : ℝ) ≤ (1/5) * (((-383627229042490795491268530600850347668560085429063786349815880088005227950848797335239685642425021539962594547959587171/2273084732055169301069992794751084686825852332388828125000000000000000000000000000000000000000000000000000000000000000) : ℝ) * (2176089106082808623/100000000000000000000 : ℝ) - ((-9752039370559541849956454515712044904576566/2638109230563883054826056431264675542337771) : ℝ)) := by norm_num
  linarith [hmain, h4, key]

/-- Bounds for `∫ t in (2043/1450 : ℝ)..(406/275 : ℝ), (5 * (227/50 - t))⁻¹ * log (4086/625 - 61/25 * t)` by the logarithm series at the midpoint. -/
private theorem in14_hi :
    (∫ t in (2043/1450 : ℝ)..(406/275 : ℝ), (5 * (227/50 - t))⁻¹ * log (4086/625 - 61/25 * t)) ≤ (0.004805699219 : ℝ) := by
  have hxr : ∀ t ∈ uIcc (337/110 : ℝ) (454/145 : ℝ), |(61/25 : ℝ) * ((19761/6380 : ℝ) - t) / (((-227/50) : ℝ) + (61/25 : ℝ) * (19761/6380 : ℝ))| ≤ (136248133/5000000000 : ℝ) := by
    intro t ht
    rw [uIcc_of_le (by norm_num)] at ht
    rw [abs_div, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < ((-227/50) : ℝ) + (61/25 : ℝ) * (19761/6380 : ℝ)), (by norm_num : |(61/25 : ℝ)| = (61/25 : ℝ))]
    rw [div_le_iff₀ (by norm_num : (0:ℝ) < ((-227/50) : ℝ) + (61/25 : ℝ) * (19761/6380 : ℝ))]
    have habs : |19761/6380 - t| ≤ (454/145 - 337/110) / 2 := by
      rw [abs_le]
      constructor <;> linarith [ht.1, ht.2]
    nlinarith [habs, abs_nonneg (19761/6380 - t)]
  have hmain := (log_affine_div_bounds (al := ((-227/50) : ℝ)) (be := (61/25 : ℝ)) (a := (337/110 : ℝ)) (b := (454/145 : ℝ)) (c := (19761/6380 : ℝ)) (r := (136248133/5000000000 : ℝ)) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hxr 7).2
  have heq : (∫ t in (2043/1450 : ℝ)..(406/275 : ℝ), (5 * (227/50 - t))⁻¹ * log (4086/625 - 61/25 * t)) = (1/5) * ∫ t in (2043/1450 : ℝ)..(406/275 : ℝ), log (4086/625 - 61/25 * t) / (227/50 - t) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr (fun t ht => ?_)
    rw [Set.uIcc_of_le (by norm_num)] at ht
    have ht0 : (227/50 : ℝ) - t ≠ 0 := by linarith [ht.2]
    field_simp
  rw [heq]
  have hsub : (∫ t in (2043/1450 : ℝ)..(406/275 : ℝ), log (4086/625 - 61/25 * t) / (227/50 - t)) = ∫ t in (337/110 : ℝ)..(454/145 : ℝ), log (((-227/50) + (61/25) * t)) / t := by
    have h1 : (∫ t in (2043/1450 : ℝ)..(406/275 : ℝ), log (4086/625 - 61/25 * t) / (227/50 - t)) = ∫ t in (2043/1450 : ℝ)..(406/275 : ℝ), log ((4086/625 : ℝ) + ((-61/25) : ℝ) * t) / (227/50 - t) := by
      refine intervalIntegral.integral_congr (fun x _ => ?_)
      have hx : (4086/625 - 61/25 * x) = (4086/625 : ℝ) + ((-61/25) : ℝ) * x := by ring
      rw [hx]
    rw [h1, shift_gen (al := (4086/625 : ℝ)) (be := ((-61/25) : ℝ)) (al2 := ((-227/50) : ℝ)) (be2 := (61/25 : ℝ)) (p := (2043/1450 : ℝ)) (q := (406/275 : ℝ)) (by intro x; ring)]
    rw [show (227/50 : ℝ) - (406/275 : ℝ) = (337/110 : ℝ) by norm_num, show (227/50 : ℝ) - (2043/1450 : ℝ) = (454/145 : ℝ) by norm_num]
    try
      refine intervalIntegral.integral_congr (fun x _ => ?_)
      congr 1
      ring
  rw [hsub]
  have hv : log (((-227/50) : ℝ) + (61/25 : ℝ) * (19761/6380 : ℝ)) = log (481291/159500) := by
    congr 1
    norm_num
  have hr : ((454/145 : ℝ) / (337/110 : ℝ)) = (9988/9773 : ℝ) := by norm_num
  rw [hv, hr] at hmain
  simp only [integral_sub_pow_div (a := (337/110 : ℝ)) (b := (454/145 : ℝ)) (c := (19761/6380 : ℝ)) (by norm_num) (by norm_num)] at hmain
  simp only [Finset.sum_range_succ] at hmain
  norm_num [Nat.choose] at hmain
  have hY := (lg18).2
  have hX := (lg20).1
  have hX0 : (0:ℝ) < log (9988/9773) := by
    have h := (lg20).1
    linarith
  have h3 : (log (481291/159500) + (118752969707679689306755071417477864283087261726806973104439887841/379980614609375000000000000000000000000000000000000000000000000000000000000000 : ℝ) - (20324073016999137072218774977809241409136279/119642141975686306341317751984792541602620 : ℝ)) ≤ ((-383627229042489374705279619694674593638043378110033788866501846863844229080401202664760314357574978460037405452040412829/2273084732055169301069992794751084686825852332388828125000000000000000000000000000000000000000000000000000000000000000) : ℝ) := by linarith
  have hneg : ((-383627229042489374705279619694674593638043378110033788866501846863844229080401202664760314357574978460037405452040412829/2273084732055169301069992794751084686825852332388828125000000000000000000000000000000000000000000000000000000000000000) : ℝ) ≤ 0 := by norm_num
  have s1 : (log (481291/159500) + (118752969707679689306755071417477864283087261726806973104439887841/379980614609375000000000000000000000000000000000000000000000000000000000000000 : ℝ) - (20324073016999137072218774977809241409136279/119642141975686306341317751984792541602620 : ℝ)) * log (9988/9773) ≤ ((-383627229042489374705279619694674593638043378110033788866501846863844229080401202664760314357574978460037405452040412829/2273084732055169301069992794751084686825852332388828125000000000000000000000000000000000000000000000000000000000000000) : ℝ) * log (9988/9773) := mul_le_mul_of_nonneg_right h3 (le_of_lt hX0)
  have s2 : ((-383627229042489374705279619694674593638043378110033788866501846863844229080401202664760314357574978460037405452040412829/2273084732055169301069992794751084686825852332388828125000000000000000000000000000000000000000000000000000000000000000) : ℝ) * log (9988/9773) ≤ ((-383627229042489374705279619694674593638043378110033788866501846863844229080401202664760314357574978460037405452040412829/2273084732055169301069992794751084686825852332388828125000000000000000000000000000000000000000000000000000000000000000) : ℝ) * (0.02176089106082808622 : ℝ) := by
    exact mul_le_mul_of_nonpos_left (by linarith [hX]) hneg
  have h4 := le_trans s1 s2
  have key : (1/5) * (((-383627229042489374705279619694674593638043378110033788866501846863844229080401202664760314357574978460037405452040412829/2273084732055169301069992794751084686825852332388828125000000000000000000000000000000000000000000000000000000000000000) : ℝ) * (1088044553041404311/50000000000000000000 : ℝ) - ((-9752039370559541849956454515712044904576566/2638109230563883054826056431264675542337771) : ℝ)) ≤ (0.004805699219 : ℝ) := by norm_num
  linarith [hmain, h4, key]

/-- Bounds for `∫ t in (2043/1450 : ℝ)..(406/275 : ℝ), (5 * (227/50 - t))⁻¹ * log (4313/500 - 29/10 * t)` by the logarithm series at the midpoint. -/
private theorem in15_lo :
    (0.006489122303 : ℝ) ≤ ∫ t in (2043/1450 : ℝ)..(406/275 : ℝ), (5 * (227/50 - t))⁻¹ * log (4313/500 - 29/10 * t) := by
  have hxr : ∀ t ∈ uIcc (337/110 : ℝ) (454/145 : ℝ), |(29/10 : ℝ) * ((19761/6380 : ℝ) - t) / (((-227/50) : ℝ) + (29/10 : ℝ) * (19761/6380 : ℝ))| ≤ (219993861/10000000000 : ℝ) := by
    intro t ht
    rw [uIcc_of_le (by norm_num)] at ht
    rw [abs_div, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < ((-227/50) : ℝ) + (29/10 : ℝ) * (19761/6380 : ℝ)), (by norm_num : |(29/10 : ℝ)| = (29/10 : ℝ))]
    rw [div_le_iff₀ (by norm_num : (0:ℝ) < ((-227/50) : ℝ) + (29/10 : ℝ) * (19761/6380 : ℝ))]
    have habs : |19761/6380 - t| ≤ (454/145 - 337/110) / 2 := by
      rw [abs_le]
      constructor <;> linarith [ht.1, ht.2]
    nlinarith [habs, abs_nonneg (19761/6380 - t)]
  have hmain := (log_affine_div_bounds (al := ((-227/50) : ℝ)) (be := (29/10 : ℝ)) (a := (337/110 : ℝ)) (b := (454/145 : ℝ)) (c := (19761/6380 : ℝ)) (r := (219993861/10000000000 : ℝ)) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hxr 6).1
  have heq : (∫ t in (2043/1450 : ℝ)..(406/275 : ℝ), (5 * (227/50 - t))⁻¹ * log (4313/500 - 29/10 * t)) = (1/5) * ∫ t in (2043/1450 : ℝ)..(406/275 : ℝ), log (4313/500 - 29/10 * t) / (227/50 - t) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr (fun t ht => ?_)
    rw [Set.uIcc_of_le (by norm_num)] at ht
    have ht0 : (227/50 : ℝ) - t ≠ 0 := by linarith [ht.2]
    field_simp
  rw [heq]
  have hsub : (∫ t in (2043/1450 : ℝ)..(406/275 : ℝ), log (4313/500 - 29/10 * t) / (227/50 - t)) = ∫ t in (337/110 : ℝ)..(454/145 : ℝ), log (((-227/50) + (29/10) * t)) / t := by
    have h1 : (∫ t in (2043/1450 : ℝ)..(406/275 : ℝ), log (4313/500 - 29/10 * t) / (227/50 - t)) = ∫ t in (2043/1450 : ℝ)..(406/275 : ℝ), log ((4313/500 : ℝ) + ((-29/10) : ℝ) * t) / (227/50 - t) := by
      refine intervalIntegral.integral_congr (fun x _ => ?_)
      have hx : (4313/500 - 29/10 * x) = (4313/500 : ℝ) + ((-29/10) : ℝ) * x := by ring
      rw [hx]
    rw [h1, shift_gen (al := (4313/500 : ℝ)) (be := ((-29/10) : ℝ)) (al2 := ((-227/50) : ℝ)) (be2 := (29/10 : ℝ)) (p := (2043/1450 : ℝ)) (q := (406/275 : ℝ)) (by intro x; ring)]
    rw [show (227/50 : ℝ) - (406/275 : ℝ) = (337/110 : ℝ) by norm_num, show (227/50 : ℝ) - (2043/1450 : ℝ) = (454/145 : ℝ) by norm_num]
    try
      refine intervalIntegral.integral_congr (fun x _ => ?_)
      congr 1
      ring
  rw [hsub]
  have hv : log (((-227/50) : ℝ) + (29/10 : ℝ) * (19761/6380 : ℝ)) = log (9773/2200) := by
    congr 1
    norm_num
  have hr : ((454/145 : ℝ) / (337/110 : ℝ)) = (9988/9773 : ℝ) := by norm_num
  rw [hv, hr] at hmain
  simp only [integral_sub_pow_div (a := (337/110 : ℝ)) (b := (454/145 : ℝ)) (c := (19761/6380 : ℝ)) (by norm_num) (by norm_num)] at hmain
  simp only [Finset.sum_range_succ] at hmain
  norm_num [Nat.choose] at hmain
  have hY := (lg19).1
  have hX := (lg20).2
  have hX0 : (0:ℝ) < log (9988/9773) := by
    have h := (lg20).1
    linarith
  have h3 : ((-8127493689004070064908422956304773648448517478134781264420898801884436901295263734627974610761/293838380774549872361840281982399000000000000000000000000000000000000000000000000000000000000) : ℝ) ≤ (log (9773/2200) - (24938707013242264563205337587970465468718326602655774808621/9780006139000000000000000000000000000000000000000000000000000000000000 : ℝ) - (507983342271778246151521257/17425987103384877125777780 : ℝ)) := by linarith
  have hneg : ((-8127493689004070064908422956304773648448517478134781264420898801884436901295263734627974610761/293838380774549872361840281982399000000000000000000000000000000000000000000000000000000000000) : ℝ) ≤ 0 := by norm_num
  have s1 : ((-8127493689004070064908422956304773648448517478134781264420898801884436901295263734627974610761/293838380774549872361840281982399000000000000000000000000000000000000000000000000000000000000) : ℝ) * (0.02176089106082808623 : ℝ) ≤ ((-8127493689004070064908422956304773648448517478134781264420898801884436901295263734627974610761/293838380774549872361840281982399000000000000000000000000000000000000000000000000000000000000) : ℝ) * log (9988/9773) := mul_le_mul_of_nonpos_left (by linarith [hX]) hneg
  have s2 : ((-8127493689004070064908422956304773648448517478134781264420898801884436901295263734627974610761/293838380774549872361840281982399000000000000000000000000000000000000000000000000000000000000) : ℝ) * log (9988/9773) ≤ (log (9773/2200) - (24938707013242264563205337587970465468718326602655774808621/9780006139000000000000000000000000000000000000000000000000000000000000 : ℝ) - (507983342271778246151521257/17425987103384877125777780 : ℝ)) * log (9988/9773) := mul_le_mul_of_nonneg_right h3 (le_of_lt hX0)
  have h4 := le_trans s1 s2
  have key : (0.006489122303 : ℝ) ≤ (1/5) * (((-8127493689004070064908422956304773648448517478134781264420898801884436901295263734627974610761/293838380774549872361840281982399000000000000000000000000000000000000000000000000000000000000) : ℝ) * (2176089106082808623/100000000000000000000 : ℝ) - ((-4974349194179294544189722/7841694196523194706600001) : ℝ)) := by norm_num
  linarith [hmain, h4, key]

/-- Bounds for `∫ t in (2043/1450 : ℝ)..(406/275 : ℝ), (5 * (227/50 - t))⁻¹ * log (4313/500 - 29/10 * t)` by the logarithm series at the midpoint. -/
private theorem in15_hi :
    (∫ t in (2043/1450 : ℝ)..(406/275 : ℝ), (5 * (227/50 - t))⁻¹ * log (4313/500 - 29/10 * t)) ≤ (0.006489122304 : ℝ) := by
  have hxr : ∀ t ∈ uIcc (337/110 : ℝ) (454/145 : ℝ), |(29/10 : ℝ) * ((19761/6380 : ℝ) - t) / (((-227/50) : ℝ) + (29/10 : ℝ) * (19761/6380 : ℝ))| ≤ (219993861/10000000000 : ℝ) := by
    intro t ht
    rw [uIcc_of_le (by norm_num)] at ht
    rw [abs_div, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < ((-227/50) : ℝ) + (29/10 : ℝ) * (19761/6380 : ℝ)), (by norm_num : |(29/10 : ℝ)| = (29/10 : ℝ))]
    rw [div_le_iff₀ (by norm_num : (0:ℝ) < ((-227/50) : ℝ) + (29/10 : ℝ) * (19761/6380 : ℝ))]
    have habs : |19761/6380 - t| ≤ (454/145 - 337/110) / 2 := by
      rw [abs_le]
      constructor <;> linarith [ht.1, ht.2]
    nlinarith [habs, abs_nonneg (19761/6380 - t)]
  have hmain := (log_affine_div_bounds (al := ((-227/50) : ℝ)) (be := (29/10 : ℝ)) (a := (337/110 : ℝ)) (b := (454/145 : ℝ)) (c := (19761/6380 : ℝ)) (r := (219993861/10000000000 : ℝ)) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hxr 6).2
  have heq : (∫ t in (2043/1450 : ℝ)..(406/275 : ℝ), (5 * (227/50 - t))⁻¹ * log (4313/500 - 29/10 * t)) = (1/5) * ∫ t in (2043/1450 : ℝ)..(406/275 : ℝ), log (4313/500 - 29/10 * t) / (227/50 - t) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr (fun t ht => ?_)
    rw [Set.uIcc_of_le (by norm_num)] at ht
    have ht0 : (227/50 : ℝ) - t ≠ 0 := by linarith [ht.2]
    field_simp
  rw [heq]
  have hsub : (∫ t in (2043/1450 : ℝ)..(406/275 : ℝ), log (4313/500 - 29/10 * t) / (227/50 - t)) = ∫ t in (337/110 : ℝ)..(454/145 : ℝ), log (((-227/50) + (29/10) * t)) / t := by
    have h1 : (∫ t in (2043/1450 : ℝ)..(406/275 : ℝ), log (4313/500 - 29/10 * t) / (227/50 - t)) = ∫ t in (2043/1450 : ℝ)..(406/275 : ℝ), log ((4313/500 : ℝ) + ((-29/10) : ℝ) * t) / (227/50 - t) := by
      refine intervalIntegral.integral_congr (fun x _ => ?_)
      have hx : (4313/500 - 29/10 * x) = (4313/500 : ℝ) + ((-29/10) : ℝ) * x := by ring
      rw [hx]
    rw [h1, shift_gen (al := (4313/500 : ℝ)) (be := ((-29/10) : ℝ)) (al2 := ((-227/50) : ℝ)) (be2 := (29/10 : ℝ)) (p := (2043/1450 : ℝ)) (q := (406/275 : ℝ)) (by intro x; ring)]
    rw [show (227/50 : ℝ) - (406/275 : ℝ) = (337/110 : ℝ) by norm_num, show (227/50 : ℝ) - (2043/1450 : ℝ) = (454/145 : ℝ) by norm_num]
    try
      refine intervalIntegral.integral_congr (fun x _ => ?_)
      congr 1
      ring
  rw [hsub]
  have hv : log (((-227/50) : ℝ) + (29/10 : ℝ) * (19761/6380 : ℝ)) = log (9773/2200) := by
    congr 1
    norm_num
  have hr : ((454/145 : ℝ) / (337/110 : ℝ)) = (9988/9773 : ℝ) := by norm_num
  rw [hv, hr] at hmain
  simp only [integral_sub_pow_div (a := (337/110 : ℝ)) (b := (454/145 : ℝ)) (c := (19761/6380 : ℝ)) (by norm_num) (by norm_num)] at hmain
  simp only [Finset.sum_range_succ] at hmain
  norm_num [Nat.choose] at hmain
  have hY := (lg19).2
  have hX := (lg20).1
  have hX0 : (0:ℝ) < log (9988/9773) := by
    have h := (lg20).1
    linarith
  have h3 : (log (9773/2200) + (24938707013242264563205337587970465468718326602655774808621/9780006139000000000000000000000000000000000000000000000000000000000000 : ℝ) - (507983342271778246151521257/17425987103384877125777780 : ℝ)) ≤ ((-8127493689002571507709664387357825387695922972284439085579101198115563098704736265372025389239/293838380774549872361840281982399000000000000000000000000000000000000000000000000000000000000) : ℝ) := by linarith
  have hneg : ((-8127493689002571507709664387357825387695922972284439085579101198115563098704736265372025389239/293838380774549872361840281982399000000000000000000000000000000000000000000000000000000000000) : ℝ) ≤ 0 := by norm_num
  have s1 : (log (9773/2200) + (24938707013242264563205337587970465468718326602655774808621/9780006139000000000000000000000000000000000000000000000000000000000000 : ℝ) - (507983342271778246151521257/17425987103384877125777780 : ℝ)) * log (9988/9773) ≤ ((-8127493689002571507709664387357825387695922972284439085579101198115563098704736265372025389239/293838380774549872361840281982399000000000000000000000000000000000000000000000000000000000000) : ℝ) * log (9988/9773) := mul_le_mul_of_nonneg_right h3 (le_of_lt hX0)
  have s2 : ((-8127493689002571507709664387357825387695922972284439085579101198115563098704736265372025389239/293838380774549872361840281982399000000000000000000000000000000000000000000000000000000000000) : ℝ) * log (9988/9773) ≤ ((-8127493689002571507709664387357825387695922972284439085579101198115563098704736265372025389239/293838380774549872361840281982399000000000000000000000000000000000000000000000000000000000000) : ℝ) * (0.02176089106082808622 : ℝ) := by
    exact mul_le_mul_of_nonpos_left (by linarith [hX]) hneg
  have h4 := le_trans s1 s2
  have key : (1/5) * (((-8127493689002571507709664387357825387695922972284439085579101198115563098704736265372025389239/293838380774549872361840281982399000000000000000000000000000000000000000000000000000000000000) : ℝ) * (1088044553041404311/50000000000000000000 : ℝ) - ((-4974349194179294544189722/7841694196523194706600001) : ℝ)) ≤ (0.006489122304 : ℝ) := by norm_num
  linarith [hmain, h4, key]

/-- Bounds for `∫ t in (406/275 : ℝ)..(153/100 : ℝ), (5 * t)⁻¹ * log (1 + t)` by the logarithm series at the midpoint. -/
private theorem in16_lo :
    (0.006548176887 : ℝ) ≤ ∫ t in (406/275 : ℝ)..(153/100 : ℝ), (5 * t)⁻¹ * log (1 + t) := by
  have hxr : ∀ t ∈ uIcc (406/275 : ℝ) (153/100 : ℝ), |(1 : ℝ) * ((3307/2200 : ℝ) - t) / ((1 : ℝ) + (1 : ℝ) * (3307/2200 : ℝ))| ≤ (26784093/2500000000 : ℝ) := by
    intro t ht
    rw [uIcc_of_le (by norm_num)] at ht
    rw [abs_div, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < (1 : ℝ) + (1 : ℝ) * (3307/2200 : ℝ)), (by norm_num : |(1 : ℝ)| = (1 : ℝ))]
    rw [div_le_iff₀ (by norm_num : (0:ℝ) < (1 : ℝ) + (1 : ℝ) * (3307/2200 : ℝ))]
    have habs : |3307/2200 - t| ≤ (153/100 - 406/275) / 2 := by
      rw [abs_le]
      constructor <;> linarith [ht.1, ht.2]
    nlinarith [habs, abs_nonneg (3307/2200 - t)]
  have hmain := (log_affine_div_bounds (al := (1 : ℝ)) (be := (1 : ℝ)) (a := (406/275 : ℝ)) (b := (153/100 : ℝ)) (c := (3307/2200 : ℝ)) (r := (26784093/2500000000 : ℝ)) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hxr 5).1
  have hconv : (∫ t in (406/275 : ℝ)..(153/100 : ℝ), log ((1 : ℝ) + (1 : ℝ) * t) / t) = ∫ t in (406/275 : ℝ)..(153/100 : ℝ), log (1 + t) / t := by
    refine intervalIntegral.integral_congr (fun x _ => ?_)
    have hx : (1 : ℝ) + (1 : ℝ) * x = 1 + x := by ring
    rw [hx]
  rw [hconv] at hmain
  have heq : (∫ t in (406/275 : ℝ)..(153/100 : ℝ), (5 * t)⁻¹ * log (1 + t)) = (1/5) * ∫ t in (406/275 : ℝ)..(153/100 : ℝ), log (1 + t) / t := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr (fun t ht => ?_)
    rw [Set.uIcc_of_le (by norm_num)] at ht
    have ht0 : t ≠ 0 := by linarith [ht.1]
    field_simp
  rw [heq]
  have hv : log ((1 : ℝ) + (1 : ℝ) * (3307/2200 : ℝ)) = log (5507/2200) := by
    congr 1
    norm_num
  have hr : ((153/100 : ℝ) / (406/275 : ℝ)) = (1683/1624 : ℝ) := by norm_num
  rw [hv, hr] at hmain
  simp only [integral_sub_pow_div (a := (406/275 : ℝ)) (b := (153/100 : ℝ)) (c := (3307/2200 : ℝ)) (by norm_num) (by norm_num)] at hmain
  simp only [Finset.sum_range_succ] at hmain
  norm_num [Nat.choose] at hmain
  have hY := (lg21).1
  have hX := (lg22).1
  have hX0 : (0:ℝ) < log (1683/1624) := by
    have h := (lg22).1
    linarith
  have h3 : (60325873599803853744773153999234546185965585168838227197211551315695163471/3669937866837990938947761166699218750000000000000000000000000000000000000000 : ℝ) ≤ (log (5507/2200) - (369199977311398819597905128622210151830055449/241524990917968750000000000000000000000000000000000000000 : ℝ) - (273849263212766910059/303897153904412658420 : ℝ)) := by linarith
  have hAp : (0:ℝ) < (60325873599803853744773153999234546185965585168838227197211551315695163471/3669937866837990938947761166699218750000000000000000000000000000000000000000 : ℝ) := by norm_num
  have hBp : (0:ℝ) < (log (5507/2200) - (369199977311398819597905128622210151830055449/241524990917968750000000000000000000000000000000000000000 : ℝ) - (273849263212766910059/303897153904412658420 : ℝ)) := by linarith [h3, hAp]
  have h4 : (60325873599803853744773153999234546185965585168838227197211551315695163471/3669937866837990938947761166699218750000000000000000000000000000000000000000 : ℝ) * (0.03568567346918274656 : ℝ) ≤ (log (5507/2200) - (369199977311398819597905128622210151830055449/241524990917968750000000000000000000000000000000000000000 : ℝ) - (273849263212766910059/303897153904412658420 : ℝ)) * log (1683/1624) := mul_le_mul h3 hX (by norm_num) (le_of_lt hBp)
  have key : (0.006548176887 : ℝ) ≤ (1/5) * ((60325873599803853744773153999234546185965585168838227197211551315695163471/3669937866837990938947761166699218750000000000000000000000000000000000000000 : ℝ) * (111517729591196083/3125000000000000000 : ℝ) - ((-36643488230741844097/1139614327141547469075) : ℝ)) := by norm_num
  linarith [hmain, h4, key]

/-- Bounds for `∫ t in (406/275 : ℝ)..(153/100 : ℝ), (5 * t)⁻¹ * log (1 + t)` by the logarithm series at the midpoint. -/
private theorem in16_hi :
    (∫ t in (406/275 : ℝ)..(153/100 : ℝ), (5 * t)⁻¹ * log (1 + t)) ≤ (0.006548176888 : ℝ) := by
  have hxr : ∀ t ∈ uIcc (406/275 : ℝ) (153/100 : ℝ), |(1 : ℝ) * ((3307/2200 : ℝ) - t) / ((1 : ℝ) + (1 : ℝ) * (3307/2200 : ℝ))| ≤ (26784093/2500000000 : ℝ) := by
    intro t ht
    rw [uIcc_of_le (by norm_num)] at ht
    rw [abs_div, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < (1 : ℝ) + (1 : ℝ) * (3307/2200 : ℝ)), (by norm_num : |(1 : ℝ)| = (1 : ℝ))]
    rw [div_le_iff₀ (by norm_num : (0:ℝ) < (1 : ℝ) + (1 : ℝ) * (3307/2200 : ℝ))]
    have habs : |3307/2200 - t| ≤ (153/100 - 406/275) / 2 := by
      rw [abs_le]
      constructor <;> linarith [ht.1, ht.2]
    nlinarith [habs, abs_nonneg (3307/2200 - t)]
  have hmain := (log_affine_div_bounds (al := (1 : ℝ)) (be := (1 : ℝ)) (a := (406/275 : ℝ)) (b := (153/100 : ℝ)) (c := (3307/2200 : ℝ)) (r := (26784093/2500000000 : ℝ)) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hxr 5).2
  have hconv : (∫ t in (406/275 : ℝ)..(153/100 : ℝ), log ((1 : ℝ) + (1 : ℝ) * t) / t) = ∫ t in (406/275 : ℝ)..(153/100 : ℝ), log (1 + t) / t := by
    refine intervalIntegral.integral_congr (fun x _ => ?_)
    have hx : (1 : ℝ) + (1 : ℝ) * x = 1 + x := by ring
    rw [hx]
  rw [hconv] at hmain
  have heq : (∫ t in (406/275 : ℝ)..(153/100 : ℝ), (5 * t)⁻¹ * log (1 + t)) = (1/5) * ∫ t in (406/275 : ℝ)..(153/100 : ℝ), log (1 + t) / t := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr (fun t ht => ?_)
    rw [Set.uIcc_of_le (by norm_num)] at ht
    have ht0 : t ≠ 0 := by linarith [ht.1]
    field_simp
  rw [heq]
  have hv : log ((1 : ℝ) + (1 : ℝ) * (3307/2200 : ℝ)) = log (5507/2200) := by
    congr 1
    norm_num
  have hr : ((153/100 : ℝ) / (406/275 : ℝ)) = (1683/1624 : ℝ) := by norm_num
  rw [hv, hr] at hmain
  simp only [integral_sub_pow_div (a := (406/275 : ℝ)) (b := (153/100 : ℝ)) (c := (3307/2200 : ℝ)) (by norm_num) (by norm_num)] at hmain
  simp only [Finset.sum_range_succ] at hmain
  norm_num [Nat.choose] at hmain
  have hY := (lg21).2
  have hX := (lg22).2
  have hX0 : (0:ℝ) < log (1683/1624) := by
    have h := (lg22).1
    linarith
  have h3 : (log (5507/2200) + (369199977311398819597905128622210151830055449/241524990917968750000000000000000000000000000000000000000 : ℝ) - (273849263212766910059/303897153904412658420 : ℝ)) ≤ (60325873611023736014123315536831441970821181890732085302788448684304836529/3669937866837990938947761166699218750000000000000000000000000000000000000000 : ℝ) := by linarith
  have hBp : (0:ℝ) < (60325873611023736014123315536831441970821181890732085302788448684304836529/3669937866837990938947761166699218750000000000000000000000000000000000000000 : ℝ) := by norm_num
  have s1 : (log (5507/2200) + (369199977311398819597905128622210151830055449/241524990917968750000000000000000000000000000000000000000 : ℝ) - (273849263212766910059/303897153904412658420 : ℝ)) * log (1683/1624) ≤ (60325873611023736014123315536831441970821181890732085302788448684304836529/3669937866837990938947761166699218750000000000000000000000000000000000000000 : ℝ) * log (1683/1624) := mul_le_mul_of_nonneg_right h3 (le_of_lt hX0)
  have s2 : (60325873611023736014123315536831441970821181890732085302788448684304836529/3669937866837990938947761166699218750000000000000000000000000000000000000000 : ℝ) * log (1683/1624) ≤ (60325873611023736014123315536831441970821181890732085302788448684304836529/3669937866837990938947761166699218750000000000000000000000000000000000000000 : ℝ) * (0.03568567346918274657 : ℝ) := mul_le_mul_of_nonneg_left (by linarith [hX]) (le_of_lt hBp)
  have h4 := le_trans s1 s2
  have key : (1/5) * ((60325873611023736014123315536831441970821181890732085302788448684304836529/3669937866837990938947761166699218750000000000000000000000000000000000000000 : ℝ) * (3568567346918274657/100000000000000000000 : ℝ) - ((-36643488230741844097/1139614327141547469075) : ℝ)) ≤ (0.006548176888 : ℝ) := by norm_num
  linarith [hmain, h4, key]

/-- Bounds for `∫ t in (406/275 : ℝ)..(153/100 : ℝ), (5 * t)⁻¹ * log (253/100 - t)` by the logarithm series at the midpoint. -/
private theorem in17_lo :
    (0.000189180538 : ℝ) ≤ ∫ t in (406/275 : ℝ)..(153/100 : ℝ), (5 * t)⁻¹ * log (253/100 - t) := by
  have hxr : ∀ t ∈ uIcc (406/275 : ℝ) (153/100 : ℝ), |((-1) : ℝ) * ((3307/2200 : ℝ) - t) / ((253/100 : ℝ) + ((-1) : ℝ) * (3307/2200 : ℝ))| ≤ (261177513/10000000000 : ℝ) := by
    intro t ht
    rw [uIcc_of_le (by norm_num)] at ht
    rw [abs_div, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < (253/100 : ℝ) + ((-1) : ℝ) * (3307/2200 : ℝ)), (by norm_num : |((-1) : ℝ)| = (1 : ℝ))]
    rw [div_le_iff₀ (by norm_num : (0:ℝ) < (253/100 : ℝ) + ((-1) : ℝ) * (3307/2200 : ℝ))]
    have habs : |3307/2200 - t| ≤ (153/100 - 406/275) / 2 := by
      rw [abs_le]
      constructor <;> linarith [ht.1, ht.2]
    nlinarith [habs, abs_nonneg (3307/2200 - t)]
  have hmain := (log_affine_div_bounds (al := (253/100 : ℝ)) (be := ((-1) : ℝ)) (a := (406/275 : ℝ)) (b := (153/100 : ℝ)) (c := (3307/2200 : ℝ)) (r := (261177513/10000000000 : ℝ)) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hxr 7).1
  have hconv : (∫ t in (406/275 : ℝ)..(153/100 : ℝ), log ((253/100 : ℝ) + ((-1) : ℝ) * t) / t) = ∫ t in (406/275 : ℝ)..(153/100 : ℝ), log (253/100 - t) / t := by
    refine intervalIntegral.integral_congr (fun x _ => ?_)
    have hx : (253/100 : ℝ) + ((-1) : ℝ) * x = 253/100 - x := by ring
    rw [hx]
  rw [hconv] at hmain
  have heq : (∫ t in (406/275 : ℝ)..(153/100 : ℝ), (5 * t)⁻¹ * log (253/100 - t)) = (1/5) * ∫ t in (406/275 : ℝ)..(153/100 : ℝ), log (253/100 - t) / t := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr (fun t ht => ?_)
    rw [Set.uIcc_of_le (by norm_num)] at ht
    have ht0 : t ≠ 0 := by linarith [ht.1]
    field_simp
  rw [heq]
  have hv : log ((253/100 : ℝ) + ((-1) : ℝ) * (3307/2200 : ℝ)) = log (2259/2200) := by
    congr 1
    norm_num
  have hr : ((153/100 : ℝ) / (406/275 : ℝ)) = (1683/1624 : ℝ) := by norm_num
  rw [hv, hr] at hmain
  simp only [integral_sub_pow_div (a := (406/275 : ℝ)) (b := (153/100 : ℝ)) (c := (3307/2200 : ℝ)) (by norm_num) (by norm_num)] at hmain
  simp only [Finset.sum_range_succ] at hmain
  norm_num [Nat.choose] at hmain
  have hY := (lg23).1
  have hX := (lg22).1
  have hX0 : (0:ℝ) < log (1683/1624) := by
    have h := (lg22).1
    linarith
  have h3 : (425489301696168746963542219592972652508592753867863060720323291535885528231666784236730574252810209132707/204652995753594418465304268925165710000000000000000000000000000000000000000000000000000000000000000000000 : ℝ) ≤ (log (2259/2200) - (21651413624121815087114808535906391476868190262814255943296780870721/97388224870000000000000000000000000000000000000000000000000000000000000000000000 : ℝ) - ((-86267756881649556976413431/42028283404236653988270660) : ℝ)) := by linarith
  have hAp : (0:ℝ) < (425489301696168746963542219592972652508592753867863060720323291535885528231666784236730574252810209132707/204652995753594418465304268925165710000000000000000000000000000000000000000000000000000000000000000000000 : ℝ) := by norm_num
  have hBp : (0:ℝ) < (log (2259/2200) - (21651413624121815087114808535906391476868190262814255943296780870721/97388224870000000000000000000000000000000000000000000000000000000000000000000000 : ℝ) - ((-86267756881649556976413431/42028283404236653988270660) : ℝ)) := by linarith [h3, hAp]
  have h4 : (425489301696168746963542219592972652508592753867863060720323291535885528231666784236730574252810209132707/204652995753594418465304268925165710000000000000000000000000000000000000000000000000000000000000000000000 : ℝ) * (0.03568567346918274656 : ℝ) ≤ (log (2259/2200) - (21651413624121815087114808535906391476868190262814255943296780870721/97388224870000000000000000000000000000000000000000000000000000000000000000000000 : ℝ) - ((-86267756881649556976413431/42028283404236653988270660) : ℝ)) * log (1683/1624) := mul_le_mul h3 hX (by norm_num) (le_of_lt hBp)
  have key : (0.000189180538 : ℝ) ≤ (1/5) * ((425489301696168746963542219592972652508592753867863060720323291535885528231666784236730574252810209132707/204652995753594418465304268925165710000000000000000000000000000000000000000000000000000000000000000000000 : ℝ) * (111517729591196083/3125000000000000000 : ℝ) - (80809589710307995129878826/1103242439361212167192104825 : ℝ)) := by norm_num
  linarith [hmain, h4, key]

/-- Bounds for `∫ t in (406/275 : ℝ)..(153/100 : ℝ), (5 * t)⁻¹ * log (253/100 - t)` by the logarithm series at the midpoint. -/
private theorem in17_hi :
    (∫ t in (406/275 : ℝ)..(153/100 : ℝ), (5 * t)⁻¹ * log (253/100 - t)) ≤ (0.000189180539 : ℝ) := by
  have hxr : ∀ t ∈ uIcc (406/275 : ℝ) (153/100 : ℝ), |((-1) : ℝ) * ((3307/2200 : ℝ) - t) / ((253/100 : ℝ) + ((-1) : ℝ) * (3307/2200 : ℝ))| ≤ (261177513/10000000000 : ℝ) := by
    intro t ht
    rw [uIcc_of_le (by norm_num)] at ht
    rw [abs_div, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < (253/100 : ℝ) + ((-1) : ℝ) * (3307/2200 : ℝ)), (by norm_num : |((-1) : ℝ)| = (1 : ℝ))]
    rw [div_le_iff₀ (by norm_num : (0:ℝ) < (253/100 : ℝ) + ((-1) : ℝ) * (3307/2200 : ℝ))]
    have habs : |3307/2200 - t| ≤ (153/100 - 406/275) / 2 := by
      rw [abs_le]
      constructor <;> linarith [ht.1, ht.2]
    nlinarith [habs, abs_nonneg (3307/2200 - t)]
  have hmain := (log_affine_div_bounds (al := (253/100 : ℝ)) (be := ((-1) : ℝ)) (a := (406/275 : ℝ)) (b := (153/100 : ℝ)) (c := (3307/2200 : ℝ)) (r := (261177513/10000000000 : ℝ)) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hxr 7).2
  have hconv : (∫ t in (406/275 : ℝ)..(153/100 : ℝ), log ((253/100 : ℝ) + ((-1) : ℝ) * t) / t) = ∫ t in (406/275 : ℝ)..(153/100 : ℝ), log (253/100 - t) / t := by
    refine intervalIntegral.integral_congr (fun x _ => ?_)
    have hx : (253/100 : ℝ) + ((-1) : ℝ) * x = 253/100 - x := by ring
    rw [hx]
  rw [hconv] at hmain
  have heq : (∫ t in (406/275 : ℝ)..(153/100 : ℝ), (5 * t)⁻¹ * log (253/100 - t)) = (1/5) * ∫ t in (406/275 : ℝ)..(153/100 : ℝ), log (253/100 - t) / t := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr (fun t ht => ?_)
    rw [Set.uIcc_of_le (by norm_num)] at ht
    have ht0 : t ≠ 0 := by linarith [ht.1]
    field_simp
  rw [heq]
  have hv : log ((253/100 : ℝ) + ((-1) : ℝ) * (3307/2200 : ℝ)) = log (2259/2200) := by
    congr 1
    norm_num
  have hr : ((153/100 : ℝ) / (406/275 : ℝ)) = (1683/1624 : ℝ) := by norm_num
  rw [hv, hr] at hmain
  simp only [integral_sub_pow_div (a := (406/275 : ℝ)) (b := (153/100 : ℝ)) (c := (3307/2200 : ℝ)) (by norm_num) (by norm_num)] at hmain
  simp only [Finset.sum_range_succ] at hmain
  norm_num [Nat.choose] at hmain
  have hY := (lg23).2
  have hX := (lg22).2
  have hX0 : (0:ℝ) < log (1683/1624) := by
    have h := (lg22).1
    linarith
  have h3 : (log (2259/2200) + (21651413624121815087114808535906391476868190262814255943296780870721/97388224870000000000000000000000000000000000000000000000000000000000000000000000 : ℝ) - ((-86267756881649556976413431/42028283404236653988270660) : ℝ)) ≤ (425489301696259744140378443777357195718643990679947732179676708464114471768333215763269425747189790867293/204652995753594418465304268925165710000000000000000000000000000000000000000000000000000000000000000000000 : ℝ) := by linarith
  have hBp : (0:ℝ) < (425489301696259744140378443777357195718643990679947732179676708464114471768333215763269425747189790867293/204652995753594418465304268925165710000000000000000000000000000000000000000000000000000000000000000000000 : ℝ) := by norm_num
  have s1 : (log (2259/2200) + (21651413624121815087114808535906391476868190262814255943296780870721/97388224870000000000000000000000000000000000000000000000000000000000000000000000 : ℝ) - ((-86267756881649556976413431/42028283404236653988270660) : ℝ)) * log (1683/1624) ≤ (425489301696259744140378443777357195718643990679947732179676708464114471768333215763269425747189790867293/204652995753594418465304268925165710000000000000000000000000000000000000000000000000000000000000000000000 : ℝ) * log (1683/1624) := mul_le_mul_of_nonneg_right h3 (le_of_lt hX0)
  have s2 : (425489301696259744140378443777357195718643990679947732179676708464114471768333215763269425747189790867293/204652995753594418465304268925165710000000000000000000000000000000000000000000000000000000000000000000000 : ℝ) * log (1683/1624) ≤ (425489301696259744140378443777357195718643990679947732179676708464114471768333215763269425747189790867293/204652995753594418465304268925165710000000000000000000000000000000000000000000000000000000000000000000000 : ℝ) * (0.03568567346918274657 : ℝ) := mul_le_mul_of_nonneg_left (by linarith [hX]) (le_of_lt hBp)
  have h4 := le_trans s1 s2
  have key : (1/5) * ((425489301696259744140378443777357195718643990679947732179676708464114471768333215763269425747189790867293/204652995753594418465304268925165710000000000000000000000000000000000000000000000000000000000000000000000 : ℝ) * (3568567346918274657/100000000000000000000 : ℝ) - (80809589710307995129878826/1103242439361212167192104825 : ℝ)) ≤ (0.000189180539 : ℝ) := by norm_num
  linarith [hmain, h4, key]

/-- Bounds for `∫ t in (406/275 : ℝ)..(153/100 : ℝ), (5 * t)⁻¹ * log (177/50 - t)` by the logarithm series at the midpoint. -/
private theorem in18_lo :
    (0.005077630897 : ℝ) ≤ ∫ t in (406/275 : ℝ)..(153/100 : ℝ), (5 * t)⁻¹ * log (177/50 - t) := by
  have hxr : ∀ t ∈ uIcc (406/275 : ℝ) (153/100 : ℝ), |((-1) : ℝ) * ((3307/2200 : ℝ) - t) / ((177/50 : ℝ) + ((-1) : ℝ) * (3307/2200 : ℝ))| ≤ (131667039/10000000000 : ℝ) := by
    intro t ht
    rw [uIcc_of_le (by norm_num)] at ht
    rw [abs_div, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < (177/50 : ℝ) + ((-1) : ℝ) * (3307/2200 : ℝ)), (by norm_num : |((-1) : ℝ)| = (1 : ℝ))]
    rw [div_le_iff₀ (by norm_num : (0:ℝ) < (177/50 : ℝ) + ((-1) : ℝ) * (3307/2200 : ℝ))]
    have habs : |3307/2200 - t| ≤ (153/100 - 406/275) / 2 := by
      rw [abs_le]
      constructor <;> linarith [ht.1, ht.2]
    nlinarith [habs, abs_nonneg (3307/2200 - t)]
  have hmain := (log_affine_div_bounds (al := (177/50 : ℝ)) (be := ((-1) : ℝ)) (a := (406/275 : ℝ)) (b := (153/100 : ℝ)) (c := (3307/2200 : ℝ)) (r := (131667039/10000000000 : ℝ)) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hxr 6).1
  have hconv : (∫ t in (406/275 : ℝ)..(153/100 : ℝ), log ((177/50 : ℝ) + ((-1) : ℝ) * t) / t) = ∫ t in (406/275 : ℝ)..(153/100 : ℝ), log (177/50 - t) / t := by
    refine intervalIntegral.integral_congr (fun x _ => ?_)
    have hx : (177/50 : ℝ) + ((-1) : ℝ) * x = 177/50 - x := by ring
    rw [hx]
  rw [hconv] at hmain
  have heq : (∫ t in (406/275 : ℝ)..(153/100 : ℝ), (5 * t)⁻¹ * log (177/50 - t)) = (1/5) * ∫ t in (406/275 : ℝ)..(153/100 : ℝ), log (177/50 - t) / t := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr (fun t ht => ?_)
    rw [Set.uIcc_of_le (by norm_num)] at ht
    have ht0 : t ≠ 0 := by linarith [ht.1]
    field_simp
  rw [heq]
  have hv : log ((177/50 : ℝ) + ((-1) : ℝ) * (3307/2200 : ℝ)) = log (4481/2200) := by
    congr 1
    norm_num
  have hr : ((153/100 : ℝ) / (406/275 : ℝ)) = (1683/1624 : ℝ) := by norm_num
  rw [hv, hr] at hmain
  simp only [integral_sub_pow_div (a := (406/275 : ℝ)) (b := (153/100 : ℝ)) (c := (3307/2200 : ℝ)) (by norm_num) (by norm_num)] at hmain
  simp only [Finset.sum_range_succ] at hmain
  norm_num [Nat.choose] at hmain
  have hY := (lg24).1
  have hX := (lg22).1
  have hX0 : (0:ℝ) < log (1683/1624) := by
    have h := (lg22).1
    linarith
  have h3 : (100162254304730532133367693526401444530121082726279399571638014468391802743155564223162248801/79890190692342033422698978580641000000000000000000000000000000000000000000000000000000000000 : ℝ) ≤ (log (4481/2200) - (686024274460837293281696124728162923293397265098819115679/9868332961000000000000000000000000000000000000000000000000000000000000 : ℝ) - ((-87814753638093906956303/161912231798563922457620) : ℝ)) := by linarith
  have hAp : (0:ℝ) < (100162254304730532133367693526401444530121082726279399571638014468391802743155564223162248801/79890190692342033422698978580641000000000000000000000000000000000000000000000000000000000000 : ℝ) := by norm_num
  have hBp : (0:ℝ) < (log (4481/2200) - (686024274460837293281696124728162923293397265098819115679/9868332961000000000000000000000000000000000000000000000000000000000000 : ℝ) - ((-87814753638093906956303/161912231798563922457620) : ℝ)) := by linarith [h3, hAp]
  have h4 : (100162254304730532133367693526401444530121082726279399571638014468391802743155564223162248801/79890190692342033422698978580641000000000000000000000000000000000000000000000000000000000000 : ℝ) * (0.03568567346918274656 : ℝ) ≤ (log (4481/2200) - (686024274460837293281696124728162923293397265098819115679/9868332961000000000000000000000000000000000000000000000000000000000000 : ℝ) - ((-87814753638093906956303/161912231798563922457620) : ℝ)) * log (1683/1624) := mul_le_mul h3 hX (by norm_num) (le_of_lt hBp)
  have key : (0.005077630897 : ℝ) ≤ (1/5) * ((100162254304730532133367693526401444530121082726279399571638014468391802743155564223162248801/79890190692342033422698978580641000000000000000000000000000000000000000000000000000000000000 : ℝ) * (111517729591196083/3125000000000000000 : ℝ) - (3916803891764974650018/202390289748204903072025 : ℝ)) := by norm_num
  linarith [hmain, h4, key]

/-- Bounds for `∫ t in (406/275 : ℝ)..(153/100 : ℝ), (5 * t)⁻¹ * log (177/50 - t)` by the logarithm series at the midpoint. -/
private theorem in18_hi :
    (∫ t in (406/275 : ℝ)..(153/100 : ℝ), (5 * t)⁻¹ * log (177/50 - t)) ≤ (0.005077630898 : ℝ) := by
  have hxr : ∀ t ∈ uIcc (406/275 : ℝ) (153/100 : ℝ), |((-1) : ℝ) * ((3307/2200 : ℝ) - t) / ((177/50 : ℝ) + ((-1) : ℝ) * (3307/2200 : ℝ))| ≤ (131667039/10000000000 : ℝ) := by
    intro t ht
    rw [uIcc_of_le (by norm_num)] at ht
    rw [abs_div, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < (177/50 : ℝ) + ((-1) : ℝ) * (3307/2200 : ℝ)), (by norm_num : |((-1) : ℝ)| = (1 : ℝ))]
    rw [div_le_iff₀ (by norm_num : (0:ℝ) < (177/50 : ℝ) + ((-1) : ℝ) * (3307/2200 : ℝ))]
    have habs : |3307/2200 - t| ≤ (153/100 - 406/275) / 2 := by
      rw [abs_le]
      constructor <;> linarith [ht.1, ht.2]
    nlinarith [habs, abs_nonneg (3307/2200 - t)]
  have hmain := (log_affine_div_bounds (al := (177/50 : ℝ)) (be := ((-1) : ℝ)) (a := (406/275 : ℝ)) (b := (153/100 : ℝ)) (c := (3307/2200 : ℝ)) (r := (131667039/10000000000 : ℝ)) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hxr 6).2
  have hconv : (∫ t in (406/275 : ℝ)..(153/100 : ℝ), log ((177/50 : ℝ) + ((-1) : ℝ) * t) / t) = ∫ t in (406/275 : ℝ)..(153/100 : ℝ), log (177/50 - t) / t := by
    refine intervalIntegral.integral_congr (fun x _ => ?_)
    have hx : (177/50 : ℝ) + ((-1) : ℝ) * x = 177/50 - x := by ring
    rw [hx]
  rw [hconv] at hmain
  have heq : (∫ t in (406/275 : ℝ)..(153/100 : ℝ), (5 * t)⁻¹ * log (177/50 - t)) = (1/5) * ∫ t in (406/275 : ℝ)..(153/100 : ℝ), log (177/50 - t) / t := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr (fun t ht => ?_)
    rw [Set.uIcc_of_le (by norm_num)] at ht
    have ht0 : t ≠ 0 := by linarith [ht.1]
    field_simp
  rw [heq]
  have hv : log ((177/50 : ℝ) + ((-1) : ℝ) * (3307/2200 : ℝ)) = log (4481/2200) := by
    congr 1
    norm_num
  have hr : ((153/100 : ℝ) / (406/275 : ℝ)) = (1683/1624 : ℝ) := by norm_num
  rw [hv, hr] at hmain
  simp only [integral_sub_pow_div (a := (406/275 : ℝ)) (b := (153/100 : ℝ)) (c := (3307/2200 : ℝ)) (by norm_num) (by norm_num)] at hmain
  simp only [Finset.sum_range_succ] at hmain
  norm_num [Nat.choose] at hmain
  have hY := (lg24).2
  have hX := (lg22).2
  have hX0 : (0:ℝ) < log (1683/1624) := by
    have h := (lg22).1
    linarith
  have h3 : (log (4481/2200) + (686024274460837293281696124728162923293397265098819115679/9868332961000000000000000000000000000000000000000000000000000000000000 : ℝ) - ((-87814753638093906956303/161912231798563922457620) : ℝ)) ≤ (100162254304741639706301189905704647846730518011862670428361985531608197256844435776837751199/79890190692342033422698978580641000000000000000000000000000000000000000000000000000000000000 : ℝ) := by linarith
  have hBp : (0:ℝ) < (100162254304741639706301189905704647846730518011862670428361985531608197256844435776837751199/79890190692342033422698978580641000000000000000000000000000000000000000000000000000000000000 : ℝ) := by norm_num
  have s1 : (log (4481/2200) + (686024274460837293281696124728162923293397265098819115679/9868332961000000000000000000000000000000000000000000000000000000000000 : ℝ) - ((-87814753638093906956303/161912231798563922457620) : ℝ)) * log (1683/1624) ≤ (100162254304741639706301189905704647846730518011862670428361985531608197256844435776837751199/79890190692342033422698978580641000000000000000000000000000000000000000000000000000000000000 : ℝ) * log (1683/1624) := mul_le_mul_of_nonneg_right h3 (le_of_lt hX0)
  have s2 : (100162254304741639706301189905704647846730518011862670428361985531608197256844435776837751199/79890190692342033422698978580641000000000000000000000000000000000000000000000000000000000000 : ℝ) * log (1683/1624) ≤ (100162254304741639706301189905704647846730518011862670428361985531608197256844435776837751199/79890190692342033422698978580641000000000000000000000000000000000000000000000000000000000000 : ℝ) * (0.03568567346918274657 : ℝ) := mul_le_mul_of_nonneg_left (by linarith [hX]) (le_of_lt hBp)
  have h4 := le_trans s1 s2
  have key : (1/5) * ((100162254304741639706301189905704647846730518011862670428361985531608197256844435776837751199/79890190692342033422698978580641000000000000000000000000000000000000000000000000000000000000 : ℝ) * (3568567346918274657/100000000000000000000 : ℝ) - (3916803891764974650018/202390289748204903072025 : ℝ)) ≤ (0.005077630898 : ℝ) := by norm_num
  linarith [hmain, h4, key]

/-- Bounds for `∫ t in (406/275 : ℝ)..(153/100 : ℝ), (5 * t)⁻¹ * log (57431/5000 - 353/100 * t)` by the logarithm series at the midpoint. -/
private theorem in19_lo :
    (0.012999328175 : ℝ) ≤ ∫ t in (406/275 : ℝ)..(153/100 : ℝ), (5 * t)⁻¹ * log (57431/5000 - 353/100 * t) := by
  have hxr : ∀ t ∈ uIcc (406/275 : ℝ) (153/100 : ℝ), |((-353/100) : ℝ) * ((3307/2200 : ℝ) - t) / ((57431/5000 : ℝ) + ((-353/100) : ℝ) * (3307/2200 : ℝ))| ≤ (153185549/10000000000 : ℝ) := by
    intro t ht
    rw [uIcc_of_le (by norm_num)] at ht
    rw [abs_div, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < (57431/5000 : ℝ) + ((-353/100) : ℝ) * (3307/2200 : ℝ)), (by norm_num : |((-353/100) : ℝ)| = (353/100 : ℝ))]
    rw [div_le_iff₀ (by norm_num : (0:ℝ) < (57431/5000 : ℝ) + ((-353/100) : ℝ) * (3307/2200 : ℝ))]
    have habs : |3307/2200 - t| ≤ (153/100 - 406/275) / 2 := by
      rw [abs_le]
      constructor <;> linarith [ht.1, ht.2]
    nlinarith [habs, abs_nonneg (3307/2200 - t)]
  have hmain := (log_affine_div_bounds (al := (57431/5000 : ℝ)) (be := ((-353/100) : ℝ)) (a := (406/275 : ℝ)) (b := (153/100 : ℝ)) (c := (3307/2200 : ℝ)) (r := (153185549/10000000000 : ℝ)) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hxr 6).1
  have hconv : (∫ t in (406/275 : ℝ)..(153/100 : ℝ), log ((57431/5000 : ℝ) + ((-353/100) : ℝ) * t) / t) = ∫ t in (406/275 : ℝ)..(153/100 : ℝ), log (57431/5000 - 353/100 * t) / t := by
    refine intervalIntegral.integral_congr (fun x _ => ?_)
    have hx : (57431/5000 : ℝ) + ((-353/100) : ℝ) * x = 57431/5000 - 353/100 * x := by ring
    rw [hx]
  rw [hconv] at hmain
  have heq : (∫ t in (406/275 : ℝ)..(153/100 : ℝ), (5 * t)⁻¹ * log (57431/5000 - 353/100 * t)) = (1/5) * ∫ t in (406/275 : ℝ)..(153/100 : ℝ), log (57431/5000 - 353/100 * t) / t := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr (fun t ht => ?_)
    rw [Set.uIcc_of_le (by norm_num)] at ht
    have ht0 : t ≠ 0 := by linarith [ht.1]
    field_simp
  rw [heq]
  have hv : log ((57431/5000 : ℝ) + ((-353/100) : ℝ) * (3307/2200 : ℝ)) = log (1359593/220000) := by
    congr 1
    norm_num
  have hr : ((153/100 : ℝ) / (406/275 : ℝ)) = (1683/1624 : ℝ) := by norm_num
  rw [hv, hr] at hmain
  simp only [integral_sub_pow_div (a := (406/275 : ℝ)) (b := (153/100 : ℝ)) (c := (3307/2200 : ℝ)) (by norm_num) (by norm_num)] at hmain
  simp only [Finset.sum_range_succ] at hmain
  norm_num [Nat.choose] at hmain
  have hY := (lg25).1
  have hX := (lg22).1
  have hX0 : (0:ℝ) < log (1683/1624) := by
    have h := (lg22).1
    linarith
  have h3 : (450221920164825611541320147505317412841534784034695178749661982969902707247308952565363379839335206452144897/186582337030488508173841263413260144608161167497000000000000000000000000000000000000000000000000000000000000 : ℝ) ≤ (log (1359593/220000) - (1979359052331628355250955293447912417009843396319496821349/9846814451000000000000000000000000000000000000000000000000000000000000 : ℝ) - ((-224228986505986714910887557285437066461/378969945983982689700509445322664066940) : ℝ)) := by linarith
  have hAp : (0:ℝ) < (450221920164825611541320147505317412841534784034695178749661982969902707247308952565363379839335206452144897/186582337030488508173841263413260144608161167497000000000000000000000000000000000000000000000000000000000000 : ℝ) := by norm_num
  have hBp : (0:ℝ) < (log (1359593/220000) - (1979359052331628355250955293447912417009843396319496821349/9846814451000000000000000000000000000000000000000000000000000000000000 : ℝ) - ((-224228986505986714910887557285437066461/378969945983982689700509445322664066940) : ℝ)) := by linarith [h3, hAp]
  have h4 : (450221920164825611541320147505317412841534784034695178749661982969902707247308952565363379839335206452144897/186582337030488508173841263413260144608161167497000000000000000000000000000000000000000000000000000000000000 : ℝ) * (0.03568567346918274656 : ℝ) ≤ (log (1359593/220000) - (1979359052331628355250955293447912417009843396319496821349/9846814451000000000000000000000000000000000000000000000000000000000000 : ℝ) - ((-224228986505986714910887557285437066461/378969945983982689700509445322664066940) : ℝ)) * log (1683/1624) := mul_le_mul h3 hX (by norm_num) (le_of_lt hBp)
  have key : (0.012999328175 : ℝ) ≤ (1/5) * ((450221920164825611541320147505317412841534784034695178749661982969902707247308952565363379839335206452144897/186582337030488508173841263413260144608161167497000000000000000000000000000000000000000000000000000000000000 : ℝ) * (111517729591196083/3125000000000000000 : ℝ) - (30003972072840537583432290844207820498/1421137297439935086376910419959990251025 : ℝ)) := by norm_num
  linarith [hmain, h4, key]

/-- Bounds for `∫ t in (406/275 : ℝ)..(153/100 : ℝ), (5 * t)⁻¹ * log (57431/5000 - 353/100 * t)` by the logarithm series at the midpoint. -/
private theorem in19_hi :
    (∫ t in (406/275 : ℝ)..(153/100 : ℝ), (5 * t)⁻¹ * log (57431/5000 - 353/100 * t)) ≤ (0.012999328176 : ℝ) := by
  have hxr : ∀ t ∈ uIcc (406/275 : ℝ) (153/100 : ℝ), |((-353/100) : ℝ) * ((3307/2200 : ℝ) - t) / ((57431/5000 : ℝ) + ((-353/100) : ℝ) * (3307/2200 : ℝ))| ≤ (153185549/10000000000 : ℝ) := by
    intro t ht
    rw [uIcc_of_le (by norm_num)] at ht
    rw [abs_div, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < (57431/5000 : ℝ) + ((-353/100) : ℝ) * (3307/2200 : ℝ)), (by norm_num : |((-353/100) : ℝ)| = (353/100 : ℝ))]
    rw [div_le_iff₀ (by norm_num : (0:ℝ) < (57431/5000 : ℝ) + ((-353/100) : ℝ) * (3307/2200 : ℝ))]
    have habs : |3307/2200 - t| ≤ (153/100 - 406/275) / 2 := by
      rw [abs_le]
      constructor <;> linarith [ht.1, ht.2]
    nlinarith [habs, abs_nonneg (3307/2200 - t)]
  have hmain := (log_affine_div_bounds (al := (57431/5000 : ℝ)) (be := ((-353/100) : ℝ)) (a := (406/275 : ℝ)) (b := (153/100 : ℝ)) (c := (3307/2200 : ℝ)) (r := (153185549/10000000000 : ℝ)) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hxr 6).2
  have hconv : (∫ t in (406/275 : ℝ)..(153/100 : ℝ), log ((57431/5000 : ℝ) + ((-353/100) : ℝ) * t) / t) = ∫ t in (406/275 : ℝ)..(153/100 : ℝ), log (57431/5000 - 353/100 * t) / t := by
    refine intervalIntegral.integral_congr (fun x _ => ?_)
    have hx : (57431/5000 : ℝ) + ((-353/100) : ℝ) * x = 57431/5000 - 353/100 * x := by ring
    rw [hx]
  rw [hconv] at hmain
  have heq : (∫ t in (406/275 : ℝ)..(153/100 : ℝ), (5 * t)⁻¹ * log (57431/5000 - 353/100 * t)) = (1/5) * ∫ t in (406/275 : ℝ)..(153/100 : ℝ), log (57431/5000 - 353/100 * t) / t := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr (fun t ht => ?_)
    rw [Set.uIcc_of_le (by norm_num)] at ht
    have ht0 : t ≠ 0 := by linarith [ht.1]
    field_simp
  rw [heq]
  have hv : log ((57431/5000 : ℝ) + ((-353/100) : ℝ) * (3307/2200 : ℝ)) = log (1359593/220000) := by
    congr 1
    norm_num
  have hr : ((153/100 : ℝ) / (406/275 : ℝ)) = (1683/1624 : ℝ) := by norm_num
  rw [hv, hr] at hmain
  simp only [integral_sub_pow_div (a := (406/275 : ℝ)) (b := (153/100 : ℝ)) (c := (3307/2200 : ℝ)) (by norm_num) (by norm_num)] at hmain
  simp only [Finset.sum_range_succ] at hmain
  norm_num [Nat.choose] at hmain
  have hY := (lg25).2
  have hX := (lg22).2
  have hX0 : (0:ℝ) < log (1683/1624) := by
    have h := (lg22).1
    linarith
  have h3 : (log (1359593/220000) + (1979359052331628355250955293447912417009843396319496821349/9846814451000000000000000000000000000000000000000000000000000000000000 : ℝ) - ((-224228986505986714910887557285437066461/378969945983982689700509445322664066940) : ℝ)) ≤ (450221920164900623302500473311996920132207908615362543733835450000907292752691047434636620160664793547855103/186582337030488508173841263413260144608161167497000000000000000000000000000000000000000000000000000000000000 : ℝ) := by linarith
  have hBp : (0:ℝ) < (450221920164900623302500473311996920132207908615362543733835450000907292752691047434636620160664793547855103/186582337030488508173841263413260144608161167497000000000000000000000000000000000000000000000000000000000000 : ℝ) := by norm_num
  have s1 : (log (1359593/220000) + (1979359052331628355250955293447912417009843396319496821349/9846814451000000000000000000000000000000000000000000000000000000000000 : ℝ) - ((-224228986505986714910887557285437066461/378969945983982689700509445322664066940) : ℝ)) * log (1683/1624) ≤ (450221920164900623302500473311996920132207908615362543733835450000907292752691047434636620160664793547855103/186582337030488508173841263413260144608161167497000000000000000000000000000000000000000000000000000000000000 : ℝ) * log (1683/1624) := mul_le_mul_of_nonneg_right h3 (le_of_lt hX0)
  have s2 : (450221920164900623302500473311996920132207908615362543733835450000907292752691047434636620160664793547855103/186582337030488508173841263413260144608161167497000000000000000000000000000000000000000000000000000000000000 : ℝ) * log (1683/1624) ≤ (450221920164900623302500473311996920132207908615362543733835450000907292752691047434636620160664793547855103/186582337030488508173841263413260144608161167497000000000000000000000000000000000000000000000000000000000000 : ℝ) * (0.03568567346918274657 : ℝ) := mul_le_mul_of_nonneg_left (by linarith [hX]) (le_of_lt hBp)
  have h4 := le_trans s1 s2
  have key : (1/5) * ((450221920164900623302500473311996920132207908615362543733835450000907292752691047434636620160664793547855103/186582337030488508173841263413260144608161167497000000000000000000000000000000000000000000000000000000000000 : ℝ) * (3568567346918274657/100000000000000000000 : ℝ) - (30003972072840537583432290844207820498/1421137297439935086376910419959990251025 : ℝ)) ≤ (0.012999328176 : ℝ) := by norm_num
  linarith [hmain, h4, key]

/-- Bounds for `∫ t in (406/275 : ℝ)..(153/100 : ℝ), (5 * t)⁻¹ * log (4086/625 - 61/25 * t)` by the logarithm series at the midpoint. -/
private theorem in20_lo :
    (0.007524709410 : ℝ) ≤ ∫ t in (406/275 : ℝ)..(153/100 : ℝ), (5 * t)⁻¹ * log (4086/625 - 61/25 * t) := by
  have hxr : ∀ t ∈ uIcc (406/275 : ℝ) (153/100 : ℝ), |((-61/25) : ℝ) * ((3307/2200 : ℝ) - t) / ((4086/625 : ℝ) + ((-61/25) : ℝ) * (3307/2200 : ℝ))| ≤ (57003567/2500000000 : ℝ) := by
    intro t ht
    rw [uIcc_of_le (by norm_num)] at ht
    rw [abs_div, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < (4086/625 : ℝ) + ((-61/25) : ℝ) * (3307/2200 : ℝ)), (by norm_num : |((-61/25) : ℝ)| = (61/25 : ℝ))]
    rw [div_le_iff₀ (by norm_num : (0:ℝ) < (4086/625 : ℝ) + ((-61/25) : ℝ) * (3307/2200 : ℝ))]
    have habs : |3307/2200 - t| ≤ (153/100 - 406/275) / 2 := by
      rw [abs_le]
      constructor <;> linarith [ht.1, ht.2]
    nlinarith [habs, abs_nonneg (3307/2200 - t)]
  have hmain := (log_affine_div_bounds (al := (4086/625 : ℝ)) (be := ((-61/25) : ℝ)) (a := (406/275 : ℝ)) (b := (153/100 : ℝ)) (c := (3307/2200 : ℝ)) (r := (57003567/2500000000 : ℝ)) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hxr 7).1
  have hconv : (∫ t in (406/275 : ℝ)..(153/100 : ℝ), log ((4086/625 : ℝ) + ((-61/25) : ℝ) * t) / t) = ∫ t in (406/275 : ℝ)..(153/100 : ℝ), log (4086/625 - 61/25 * t) / t := by
    refine intervalIntegral.integral_congr (fun x _ => ?_)
    have hx : (4086/625 : ℝ) + ((-61/25) : ℝ) * x = 4086/625 - 61/25 * x := by ring
    rw [hx]
  rw [hconv] at hmain
  have heq : (∫ t in (406/275 : ℝ)..(153/100 : ℝ), (5 * t)⁻¹ * log (4086/625 - 61/25 * t)) = (1/5) * ∫ t in (406/275 : ℝ)..(153/100 : ℝ), log (4086/625 - 61/25 * t) / t := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr (fun t ht => ?_)
    rw [Set.uIcc_of_le (by norm_num)] at ht
    have ht0 : t ≠ 0 := by linarith [ht.1]
    field_simp
  rw [heq]
  have hv : log ((4086/625 : ℝ) + ((-61/25) : ℝ) * (3307/2200 : ℝ)) = log (157841/55000) := by
    congr 1
    norm_num
  have hr : ((153/100 : ℝ) / (406/275 : ℝ)) = (1683/1624 : ℝ) := by norm_num
  rw [hv, hr] at hmain
  simp only [integral_sub_pow_div (a := (406/275 : ℝ)) (b := (153/100 : ℝ)) (c := (3307/2200 : ℝ)) (by norm_num) (by norm_num)] at hmain
  simp only [Finset.sum_range_succ] at hmain
  norm_num [Nat.choose] at hmain
  have hY := (lg26).1
  have hX := (lg22).1
  have hX0 : (0:ℝ) < log (1683/1624) := by
    have h := (lg22).1
    linarith
  have h3 : (58487427040033460483826276714845347063167991633676709871687676279311066346948487047617400165324779872145060427753/25476496239723842434239103280431598608617658637084960937500000000000000000000000000000000000000000000000000000000 : ℝ) ≤ (log (157841/55000) - (111484954286769241663561602101187446441274400292711453881600641/1491086690063476562500000000000000000000000000000000000000000000000000000000 : ℝ) - ((-424236946142658053698095667507631483781/341717170564231793491589979858633147340) : ℝ)) := by linarith
  have hAp : (0:ℝ) < (58487427040033460483826276714845347063167991633676709871687676279311066346948487047617400165324779872145060427753/25476496239723842434239103280431598608617658637084960937500000000000000000000000000000000000000000000000000000000 : ℝ) := by norm_num
  have hBp : (0:ℝ) < (log (157841/55000) - (111484954286769241663561602101187446441274400292711453881600641/1491086690063476562500000000000000000000000000000000000000000000000000000000 : ℝ) - ((-424236946142658053698095667507631483781/341717170564231793491589979858633147340) : ℝ)) := by linarith [h3, hAp]
  have h4 : (58487427040033460483826276714845347063167991633676709871687676279311066346948487047617400165324779872145060427753/25476496239723842434239103280431598608617658637084960937500000000000000000000000000000000000000000000000000000000 : ℝ) * (0.03568567346918274656 : ℝ) ≤ (log (157841/55000) - (111484954286769241663561602101187446441274400292711453881600641/1491086690063476562500000000000000000000000000000000000000000000000000000000 : ℝ) - ((-424236946142658053698095667507631483781/341717170564231793491589979858633147340) : ℝ)) * log (1683/1624) := mul_le_mul h3 hX (by norm_num) (le_of_lt hBp)
  have key : (0.007524709410 : ℝ) ≤ (1/5) * ((58487427040033460483826276714845347063167991633676709871687676279311066346948487047617400165324779872145060427753/25476496239723842434239103280431598608617658637084960937500000000000000000000000000000000000000000000000000000000 : ℝ) * (111517729591196083/3125000000000000000 : ℝ) - (397387834569100549926863588708413427206/8970075727311084579154236971289120117675 : ℝ)) := by norm_num
  linarith [hmain, h4, key]

/-- Bounds for `∫ t in (406/275 : ℝ)..(153/100 : ℝ), (5 * t)⁻¹ * log (4086/625 - 61/25 * t)` by the logarithm series at the midpoint. -/
private theorem in20_hi :
    (∫ t in (406/275 : ℝ)..(153/100 : ℝ), (5 * t)⁻¹ * log (4086/625 - 61/25 * t)) ≤ (0.007524709411 : ℝ) := by
  have hxr : ∀ t ∈ uIcc (406/275 : ℝ) (153/100 : ℝ), |((-61/25) : ℝ) * ((3307/2200 : ℝ) - t) / ((4086/625 : ℝ) + ((-61/25) : ℝ) * (3307/2200 : ℝ))| ≤ (57003567/2500000000 : ℝ) := by
    intro t ht
    rw [uIcc_of_le (by norm_num)] at ht
    rw [abs_div, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < (4086/625 : ℝ) + ((-61/25) : ℝ) * (3307/2200 : ℝ)), (by norm_num : |((-61/25) : ℝ)| = (61/25 : ℝ))]
    rw [div_le_iff₀ (by norm_num : (0:ℝ) < (4086/625 : ℝ) + ((-61/25) : ℝ) * (3307/2200 : ℝ))]
    have habs : |3307/2200 - t| ≤ (153/100 - 406/275) / 2 := by
      rw [abs_le]
      constructor <;> linarith [ht.1, ht.2]
    nlinarith [habs, abs_nonneg (3307/2200 - t)]
  have hmain := (log_affine_div_bounds (al := (4086/625 : ℝ)) (be := ((-61/25) : ℝ)) (a := (406/275 : ℝ)) (b := (153/100 : ℝ)) (c := (3307/2200 : ℝ)) (r := (57003567/2500000000 : ℝ)) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hxr 7).2
  have hconv : (∫ t in (406/275 : ℝ)..(153/100 : ℝ), log ((4086/625 : ℝ) + ((-61/25) : ℝ) * t) / t) = ∫ t in (406/275 : ℝ)..(153/100 : ℝ), log (4086/625 - 61/25 * t) / t := by
    refine intervalIntegral.integral_congr (fun x _ => ?_)
    have hx : (4086/625 : ℝ) + ((-61/25) : ℝ) * x = 4086/625 - 61/25 * x := by ring
    rw [hx]
  rw [hconv] at hmain
  have heq : (∫ t in (406/275 : ℝ)..(153/100 : ℝ), (5 * t)⁻¹ * log (4086/625 - 61/25 * t)) = (1/5) * ∫ t in (406/275 : ℝ)..(153/100 : ℝ), log (4086/625 - 61/25 * t) / t := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr (fun t ht => ?_)
    rw [Set.uIcc_of_le (by norm_num)] at ht
    have ht0 : t ≠ 0 := by linarith [ht.1]
    field_simp
  rw [heq]
  have hv : log ((4086/625 : ℝ) + ((-61/25) : ℝ) * (3307/2200 : ℝ)) = log (157841/55000) := by
    congr 1
    norm_num
  have hr : ((153/100 : ℝ) / (406/275 : ℝ)) = (1683/1624 : ℝ) := by norm_num
  rw [hv, hr] at hmain
  simp only [integral_sub_pow_div (a := (406/275 : ℝ)) (b := (153/100 : ℝ)) (c := (3307/2200 : ℝ)) (by norm_num) (by norm_num)] at hmain
  simp only [Finset.sum_range_succ] at hmain
  norm_num [Nat.choose] at hmain
  have hY := (lg26).2
  have hX := (lg22).2
  have hX0 : (0:ℝ) < log (1683/1624) := by
    have h := (lg22).1
    linarith
  have h3 : (log (157841/55000) + (111484954286769241663561602101187446441274400292711453881600641/1491086690063476562500000000000000000000000000000000000000000000000000000000 : ℝ) - ((-424236946142658053698095667507631483781/341717170564231793491589979858633147340) : ℝ)) ≤ (58487427040037270116394977428183472496972796568683474386926667095902556699926512952382599834675220127854939572247/25476496239723842434239103280431598608617658637084960937500000000000000000000000000000000000000000000000000000000 : ℝ) := by linarith
  have hBp : (0:ℝ) < (58487427040037270116394977428183472496972796568683474386926667095902556699926512952382599834675220127854939572247/25476496239723842434239103280431598608617658637084960937500000000000000000000000000000000000000000000000000000000 : ℝ) := by norm_num
  have s1 : (log (157841/55000) + (111484954286769241663561602101187446441274400292711453881600641/1491086690063476562500000000000000000000000000000000000000000000000000000000 : ℝ) - ((-424236946142658053698095667507631483781/341717170564231793491589979858633147340) : ℝ)) * log (1683/1624) ≤ (58487427040037270116394977428183472496972796568683474386926667095902556699926512952382599834675220127854939572247/25476496239723842434239103280431598608617658637084960937500000000000000000000000000000000000000000000000000000000 : ℝ) * log (1683/1624) := mul_le_mul_of_nonneg_right h3 (le_of_lt hX0)
  have s2 : (58487427040037270116394977428183472496972796568683474386926667095902556699926512952382599834675220127854939572247/25476496239723842434239103280431598608617658637084960937500000000000000000000000000000000000000000000000000000000 : ℝ) * log (1683/1624) ≤ (58487427040037270116394977428183472496972796568683474386926667095902556699926512952382599834675220127854939572247/25476496239723842434239103280431598608617658637084960937500000000000000000000000000000000000000000000000000000000 : ℝ) * (0.03568567346918274657 : ℝ) := mul_le_mul_of_nonneg_left (by linarith [hX]) (le_of_lt hBp)
  have h4 := le_trans s1 s2
  have key : (1/5) * ((58487427040037270116394977428183472496972796568683474386926667095902556699926512952382599834675220127854939572247/25476496239723842434239103280431598608617658637084960937500000000000000000000000000000000000000000000000000000000 : ℝ) * (3568567346918274657/100000000000000000000 : ℝ) - (397387834569100549926863588708413427206/8970075727311084579154236971289120117675 : ℝ)) ≤ (0.007524709411 : ℝ) := by norm_num
  linarith [hmain, h4, key]

/-- Bounds for `∫ t in (406/275 : ℝ)..(153/100 : ℝ), (5 * t)⁻¹ * log (4313/500 - 29/10 * t)` by the logarithm series at the midpoint. -/
private theorem in21_lo :
    (0.010355345601 : ℝ) ≤ ∫ t in (406/275 : ℝ)..(153/100 : ℝ), (5 * t)⁻¹ * log (4313/500 - 29/10 * t) := by
  have hxr : ∀ t ∈ uIcc (406/275 : ℝ) (153/100 : ℝ), |((-29/10) : ℝ) * ((3307/2200 : ℝ) - t) / ((4313/500 : ℝ) + ((-29/10) : ℝ) * (3307/2200 : ℝ))| ≤ (182275299/10000000000 : ℝ) := by
    intro t ht
    rw [uIcc_of_le (by norm_num)] at ht
    rw [abs_div, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < (4313/500 : ℝ) + ((-29/10) : ℝ) * (3307/2200 : ℝ)), (by norm_num : |((-29/10) : ℝ)| = (29/10 : ℝ))]
    rw [div_le_iff₀ (by norm_num : (0:ℝ) < (4313/500 : ℝ) + ((-29/10) : ℝ) * (3307/2200 : ℝ))]
    have habs : |3307/2200 - t| ≤ (153/100 - 406/275) / 2 := by
      rw [abs_le]
      constructor <;> linarith [ht.1, ht.2]
    nlinarith [habs, abs_nonneg (3307/2200 - t)]
  have hmain := (log_affine_div_bounds (al := (4313/500 : ℝ)) (be := ((-29/10) : ℝ)) (a := (406/275 : ℝ)) (b := (153/100 : ℝ)) (c := (3307/2200 : ℝ)) (r := (182275299/10000000000 : ℝ)) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hxr 6).1
  have hconv : (∫ t in (406/275 : ℝ)..(153/100 : ℝ), log ((4313/500 : ℝ) + ((-29/10) : ℝ) * t) / t) = ∫ t in (406/275 : ℝ)..(153/100 : ℝ), log (4313/500 - 29/10 * t) / t := by
    refine intervalIntegral.integral_congr (fun x _ => ?_)
    have hx : (4313/500 : ℝ) + ((-29/10) : ℝ) * x = 4313/500 - 29/10 * x := by ring
    rw [hx]
  rw [hconv] at hmain
  have heq : (∫ t in (406/275 : ℝ)..(153/100 : ℝ), (5 * t)⁻¹ * log (4313/500 - 29/10 * t)) = (1/5) * ∫ t in (406/275 : ℝ)..(153/100 : ℝ), log (4313/500 - 29/10 * t) / t := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr (fun t ht => ?_)
    rw [Set.uIcc_of_le (by norm_num)] at ht
    have ht0 : t ≠ 0 := by linarith [ht.1]
    field_simp
  rw [heq]
  have hv : log ((4313/500 : ℝ) + ((-29/10) : ℝ) * (3307/2200 : ℝ)) = log (93869/22000) := by
    congr 1
    norm_num
  have hr : ((153/100 : ℝ) / (406/275 : ℝ)) = (1683/1624 : ℝ) := by norm_num
  rw [hv, hr] at hmain
  simp only [integral_sub_pow_div (a := (406/275 : ℝ)) (b := (153/100 : ℝ)) (c := (3307/2200 : ℝ)) (by norm_num) (by norm_num)] at hmain
  simp only [Finset.sum_range_succ] at hmain
  norm_num [Nat.choose] at hmain
  have hY := (lg27).1
  have hX := (lg22).1
  have hX0 : (0:ℝ) < log (1683/1624) := by
    have h := (lg22).1
    linarith
  have h3 : (41645068012495957215308599098757932609729538438552300588729358397066025916713546910350233162567665543/20149545399478688258194391454595129862943000000000000000000000000000000000000000000000000000000000000 : ℝ) ≤ (log (93869/22000) - (6684897232440621264166189771632344286009596533575179037099/9817724701000000000000000000000000000000000000000000000000000000000000 : ℝ) - ((-25282729944309649249405895463109/41047281347023968172265398816860) : ℝ)) := by linarith
  have hAp : (0:ℝ) < (41645068012495957215308599098757932609729538438552300588729358397066025916713546910350233162567665543/20149545399478688258194391454595129862943000000000000000000000000000000000000000000000000000000000000 : ℝ) := by norm_num
  have hBp : (0:ℝ) < (log (93869/22000) - (6684897232440621264166189771632344286009596533575179037099/9817724701000000000000000000000000000000000000000000000000000000000000 : ℝ) - ((-25282729944309649249405895463109/41047281347023968172265398816860) : ℝ)) := by linarith [h3, hAp]
  have h4 : (41645068012495957215308599098757932609729538438552300588729358397066025916713546910350233162567665543/20149545399478688258194391454595129862943000000000000000000000000000000000000000000000000000000000000 : ℝ) * (0.03568567346918274656 : ℝ) ≤ (log (93869/22000) - (6684897232440621264166189771632344286009596533575179037099/9817724701000000000000000000000000000000000000000000000000000000000000 : ℝ) - ((-25282729944309649249405895463109/41047281347023968172265398816860) : ℝ)) * log (1683/1624) := mul_le_mul h3 hX (by norm_num) (le_of_lt hBp)
  have key : (0.010355345601 : ℝ) ≤ (1/5) * ((41645068012495957215308599098757932609729538438552300588729358397066025916713546910350233162567665543/20149545399478688258194391454595129862943000000000000000000000000000000000000000000000000000000000000 : ℝ) * (111517729591196083/3125000000000000000 : ℝ) - (57340268972882923332606853318/2608937373751523400779580433275 : ℝ)) := by norm_num
  linarith [hmain, h4, key]

/-- Bounds for `∫ t in (406/275 : ℝ)..(153/100 : ℝ), (5 * t)⁻¹ * log (4313/500 - 29/10 * t)` by the logarithm series at the midpoint. -/
private theorem in21_hi :
    (∫ t in (406/275 : ℝ)..(153/100 : ℝ), (5 * t)⁻¹ * log (4313/500 - 29/10 * t)) ≤ (0.010355345602 : ℝ) := by
  have hxr : ∀ t ∈ uIcc (406/275 : ℝ) (153/100 : ℝ), |((-29/10) : ℝ) * ((3307/2200 : ℝ) - t) / ((4313/500 : ℝ) + ((-29/10) : ℝ) * (3307/2200 : ℝ))| ≤ (182275299/10000000000 : ℝ) := by
    intro t ht
    rw [uIcc_of_le (by norm_num)] at ht
    rw [abs_div, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < (4313/500 : ℝ) + ((-29/10) : ℝ) * (3307/2200 : ℝ)), (by norm_num : |((-29/10) : ℝ)| = (29/10 : ℝ))]
    rw [div_le_iff₀ (by norm_num : (0:ℝ) < (4313/500 : ℝ) + ((-29/10) : ℝ) * (3307/2200 : ℝ))]
    have habs : |3307/2200 - t| ≤ (153/100 - 406/275) / 2 := by
      rw [abs_le]
      constructor <;> linarith [ht.1, ht.2]
    nlinarith [habs, abs_nonneg (3307/2200 - t)]
  have hmain := (log_affine_div_bounds (al := (4313/500 : ℝ)) (be := ((-29/10) : ℝ)) (a := (406/275 : ℝ)) (b := (153/100 : ℝ)) (c := (3307/2200 : ℝ)) (r := (182275299/10000000000 : ℝ)) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hxr 6).2
  have hconv : (∫ t in (406/275 : ℝ)..(153/100 : ℝ), log ((4313/500 : ℝ) + ((-29/10) : ℝ) * t) / t) = ∫ t in (406/275 : ℝ)..(153/100 : ℝ), log (4313/500 - 29/10 * t) / t := by
    refine intervalIntegral.integral_congr (fun x _ => ?_)
    have hx : (4313/500 : ℝ) + ((-29/10) : ℝ) * x = 4313/500 - 29/10 * x := by ring
    rw [hx]
  rw [hconv] at hmain
  have heq : (∫ t in (406/275 : ℝ)..(153/100 : ℝ), (5 * t)⁻¹ * log (4313/500 - 29/10 * t)) = (1/5) * ∫ t in (406/275 : ℝ)..(153/100 : ℝ), log (4313/500 - 29/10 * t) / t := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr (fun t ht => ?_)
    rw [Set.uIcc_of_le (by norm_num)] at ht
    have ht0 : t ≠ 0 := by linarith [ht.1]
    field_simp
  rw [heq]
  have hv : log ((4313/500 : ℝ) + ((-29/10) : ℝ) * (3307/2200 : ℝ)) = log (93869/22000) := by
    congr 1
    norm_num
  have hr : ((153/100 : ℝ) / (406/275 : ℝ)) = (1683/1624 : ℝ) := by norm_num
  rw [hv, hr] at hmain
  simp only [integral_sub_pow_div (a := (406/275 : ℝ)) (b := (153/100 : ℝ)) (c := (3307/2200 : ℝ)) (by norm_num) (by norm_num)] at hmain
  simp only [Finset.sum_range_succ] at hmain
  norm_num [Nat.choose] at hmain
  have hY := (lg27).2
  have hX := (lg22).2
  have hX0 : (0:ℝ) < log (1683/1624) := by
    have h := (lg22).1
    linarith
  have h3 : (log (93869/22000) + (6684897232440621264166189771632344286009596533575179037099/9817724701000000000000000000000000000000000000000000000000000000000000 : ℝ) - ((-25282729944309649249405895463109/41047281347023968172265398816860) : ℝ)) ≤ (41645068012523396901257687758879733894864257686830226680747191602933974083286453089649766837432334457/20149545399478688258194391454595129862943000000000000000000000000000000000000000000000000000000000000 : ℝ) := by linarith
  have hBp : (0:ℝ) < (41645068012523396901257687758879733894864257686830226680747191602933974083286453089649766837432334457/20149545399478688258194391454595129862943000000000000000000000000000000000000000000000000000000000000 : ℝ) := by norm_num
  have s1 : (log (93869/22000) + (6684897232440621264166189771632344286009596533575179037099/9817724701000000000000000000000000000000000000000000000000000000000000 : ℝ) - ((-25282729944309649249405895463109/41047281347023968172265398816860) : ℝ)) * log (1683/1624) ≤ (41645068012523396901257687758879733894864257686830226680747191602933974083286453089649766837432334457/20149545399478688258194391454595129862943000000000000000000000000000000000000000000000000000000000000 : ℝ) * log (1683/1624) := mul_le_mul_of_nonneg_right h3 (le_of_lt hX0)
  have s2 : (41645068012523396901257687758879733894864257686830226680747191602933974083286453089649766837432334457/20149545399478688258194391454595129862943000000000000000000000000000000000000000000000000000000000000 : ℝ) * log (1683/1624) ≤ (41645068012523396901257687758879733894864257686830226680747191602933974083286453089649766837432334457/20149545399478688258194391454595129862943000000000000000000000000000000000000000000000000000000000000 : ℝ) * (0.03568567346918274657 : ℝ) := mul_le_mul_of_nonneg_left (by linarith [hX]) (le_of_lt hBp)
  have h4 := le_trans s1 s2
  have key : (1/5) * ((41645068012523396901257687758879733894864257686830226680747191602933974083286453089649766837432334457/20149545399478688258194391454595129862943000000000000000000000000000000000000000000000000000000000000 : ℝ) * (3568567346918274657/100000000000000000000 : ℝ) - (57340268972882923332606853318/2608937373751523400779580433275 : ℝ)) ≤ (0.010355345602 : ℝ) := by norm_num
  linarith [hmain, h4, key]

/-- Bounds for `∫ t in (406/275 : ℝ)..(153/100 : ℝ), (5 * (227/50 - t))⁻¹ * log (57431/5000 - 353/100 * t)` by the logarithm series at the midpoint. -/
private theorem in22_lo :
    (0.006433485965 : ℝ) ≤ ∫ t in (406/275 : ℝ)..(153/100 : ℝ), (5 * (227/50 - t))⁻¹ * log (57431/5000 - 353/100 * t) := by
  have hxr : ∀ t ∈ uIcc (301/100 : ℝ) (337/110 : ℝ), |(353/100 : ℝ) * ((6681/2200 : ℝ) - t) / (((-227/50) : ℝ) + (353/100 : ℝ) * (6681/2200 : ℝ))| ≤ (153185549/10000000000 : ℝ) := by
    intro t ht
    rw [uIcc_of_le (by norm_num)] at ht
    rw [abs_div, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < ((-227/50) : ℝ) + (353/100 : ℝ) * (6681/2200 : ℝ)), (by norm_num : |(353/100 : ℝ)| = (353/100 : ℝ))]
    rw [div_le_iff₀ (by norm_num : (0:ℝ) < ((-227/50) : ℝ) + (353/100 : ℝ) * (6681/2200 : ℝ))]
    have habs : |6681/2200 - t| ≤ (337/110 - 301/100) / 2 := by
      rw [abs_le]
      constructor <;> linarith [ht.1, ht.2]
    nlinarith [habs, abs_nonneg (6681/2200 - t)]
  have hmain := (log_affine_div_bounds (al := ((-227/50) : ℝ)) (be := (353/100 : ℝ)) (a := (301/100 : ℝ)) (b := (337/110 : ℝ)) (c := (6681/2200 : ℝ)) (r := (153185549/10000000000 : ℝ)) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hxr 6).1
  have heq : (∫ t in (406/275 : ℝ)..(153/100 : ℝ), (5 * (227/50 - t))⁻¹ * log (57431/5000 - 353/100 * t)) = (1/5) * ∫ t in (406/275 : ℝ)..(153/100 : ℝ), log (57431/5000 - 353/100 * t) / (227/50 - t) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr (fun t ht => ?_)
    rw [Set.uIcc_of_le (by norm_num)] at ht
    have ht0 : (227/50 : ℝ) - t ≠ 0 := by linarith [ht.2]
    field_simp
  rw [heq]
  have hsub : (∫ t in (406/275 : ℝ)..(153/100 : ℝ), log (57431/5000 - 353/100 * t) / (227/50 - t)) = ∫ t in (301/100 : ℝ)..(337/110 : ℝ), log (((-227/50) + (353/100) * t)) / t := by
    have h1 : (∫ t in (406/275 : ℝ)..(153/100 : ℝ), log (57431/5000 - 353/100 * t) / (227/50 - t)) = ∫ t in (406/275 : ℝ)..(153/100 : ℝ), log ((57431/5000 : ℝ) + ((-353/100) : ℝ) * t) / (227/50 - t) := by
      refine intervalIntegral.integral_congr (fun x _ => ?_)
      have hx : (57431/5000 - 353/100 * x) = (57431/5000 : ℝ) + ((-353/100) : ℝ) * x := by ring
      rw [hx]
    rw [h1, shift_gen (al := (57431/5000 : ℝ)) (be := ((-353/100) : ℝ)) (al2 := ((-227/50) : ℝ)) (be2 := (353/100 : ℝ)) (p := (406/275 : ℝ)) (q := (153/100 : ℝ)) (by intro x; ring)]
    rw [show (227/50 : ℝ) - (153/100 : ℝ) = (301/100 : ℝ) by norm_num, show (227/50 : ℝ) - (406/275 : ℝ) = (337/110 : ℝ) by norm_num]
    try
      refine intervalIntegral.integral_congr (fun x _ => ?_)
      congr 1
      ring
  rw [hsub]
  have hv : log (((-227/50) : ℝ) + (353/100 : ℝ) * (6681/2200 : ℝ)) = log (1359593/220000) := by
    congr 1
    norm_num
  have hr : ((337/110 : ℝ) / (301/100 : ℝ)) = (3370/3311 : ℝ) := by norm_num
  rw [hv, hr] at hmain
  simp only [integral_sub_pow_div (a := (301/100 : ℝ)) (b := (337/110 : ℝ)) (c := (6681/2200 : ℝ)) (by norm_num) (by norm_num)] at hmain
  simp only [Finset.sum_range_succ] at hmain
  norm_num [Nat.choose] at hmain
  have hY := (lg25).1
  have hX := (lg28).2
  have hX0 : (0:ℝ) < log (3370/3311) := by
    have h := (lg28).1
    linarith
  have h3 : ((-814892506360446838186662151840604400057284886309501607083446005676699097584230349144878873386888264515951701/62194112343496169391280421137753381536053722499000000000000000000000000000000000000000000000000000000000000) : ℝ) ≤ (log (1359593/220000) - (1979359052331628355250955293447912417009843396319496821349/9846814451000000000000000000000000000000000000000000000000000000000000 : ℝ) - (1885213667742987599283902571705193196001/126323315327994229900169815107554688980 : ℝ)) := by linarith
  have hneg : ((-814892506360446838186662151840604400057284886309501607083446005676699097584230349144878873386888264515951701/62194112343496169391280421137753381536053722499000000000000000000000000000000000000000000000000000000000000) : ℝ) ≤ 0 := by norm_num
  have s1 : ((-814892506360446838186662151840604400057284886309501607083446005676699097584230349144878873386888264515951701/62194112343496169391280421137753381536053722499000000000000000000000000000000000000000000000000000000000000) : ℝ) * (0.01766248579916113589 : ℝ) ≤ ((-814892506360446838186662151840604400057284886309501607083446005676699097584230349144878873386888264515951701/62194112343496169391280421137753381536053722499000000000000000000000000000000000000000000000000000000000000) : ℝ) * log (3370/3311) := mul_le_mul_of_nonpos_left (by linarith [hX]) hneg
  have s2 : ((-814892506360446838186662151840604400057284886309501607083446005676699097584230349144878873386888264515951701/62194112343496169391280421137753381536053722499000000000000000000000000000000000000000000000000000000000000) : ℝ) * log (3370/3311) ≤ (log (1359593/220000) - (1979359052331628355250955293447912417009843396319496821349/9846814451000000000000000000000000000000000000000000000000000000000000 : ℝ) - (1885213667742987599283902571705193196001/126323315327994229900169815107554688980 : ℝ)) * log (3370/3311) := mul_le_mul_of_nonneg_right h3 (le_of_lt hX0)
  have h4 := le_trans s1 s2
  have key : (0.006433485965 : ℝ) ≤ (1/5) * (((-814892506360446838186662151840604400057284886309501607083446005676699097584230349144878873386888264515951701/62194112343496169391280421137753381536053722499000000000000000000000000000000000000000000000000000000000000) : ℝ) * (1766248579916113589/100000000000000000000 : ℝ) - ((-374595432175429306711283527416768653878/1421137297439935086376910419959990251025) : ℝ)) := by norm_num
  linarith [hmain, h4, key]

/-- Bounds for `∫ t in (406/275 : ℝ)..(153/100 : ℝ), (5 * (227/50 - t))⁻¹ * log (57431/5000 - 353/100 * t)` by the logarithm series at the midpoint. -/
private theorem in22_hi :
    (∫ t in (406/275 : ℝ)..(153/100 : ℝ), (5 * (227/50 - t))⁻¹ * log (57431/5000 - 353/100 * t)) ≤ (0.006433485966 : ℝ) := by
  have hxr : ∀ t ∈ uIcc (301/100 : ℝ) (337/110 : ℝ), |(353/100 : ℝ) * ((6681/2200 : ℝ) - t) / (((-227/50) : ℝ) + (353/100 : ℝ) * (6681/2200 : ℝ))| ≤ (153185549/10000000000 : ℝ) := by
    intro t ht
    rw [uIcc_of_le (by norm_num)] at ht
    rw [abs_div, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < ((-227/50) : ℝ) + (353/100 : ℝ) * (6681/2200 : ℝ)), (by norm_num : |(353/100 : ℝ)| = (353/100 : ℝ))]
    rw [div_le_iff₀ (by norm_num : (0:ℝ) < ((-227/50) : ℝ) + (353/100 : ℝ) * (6681/2200 : ℝ))]
    have habs : |6681/2200 - t| ≤ (337/110 - 301/100) / 2 := by
      rw [abs_le]
      constructor <;> linarith [ht.1, ht.2]
    nlinarith [habs, abs_nonneg (6681/2200 - t)]
  have hmain := (log_affine_div_bounds (al := ((-227/50) : ℝ)) (be := (353/100 : ℝ)) (a := (301/100 : ℝ)) (b := (337/110 : ℝ)) (c := (6681/2200 : ℝ)) (r := (153185549/10000000000 : ℝ)) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hxr 6).2
  have heq : (∫ t in (406/275 : ℝ)..(153/100 : ℝ), (5 * (227/50 - t))⁻¹ * log (57431/5000 - 353/100 * t)) = (1/5) * ∫ t in (406/275 : ℝ)..(153/100 : ℝ), log (57431/5000 - 353/100 * t) / (227/50 - t) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr (fun t ht => ?_)
    rw [Set.uIcc_of_le (by norm_num)] at ht
    have ht0 : (227/50 : ℝ) - t ≠ 0 := by linarith [ht.2]
    field_simp
  rw [heq]
  have hsub : (∫ t in (406/275 : ℝ)..(153/100 : ℝ), log (57431/5000 - 353/100 * t) / (227/50 - t)) = ∫ t in (301/100 : ℝ)..(337/110 : ℝ), log (((-227/50) + (353/100) * t)) / t := by
    have h1 : (∫ t in (406/275 : ℝ)..(153/100 : ℝ), log (57431/5000 - 353/100 * t) / (227/50 - t)) = ∫ t in (406/275 : ℝ)..(153/100 : ℝ), log ((57431/5000 : ℝ) + ((-353/100) : ℝ) * t) / (227/50 - t) := by
      refine intervalIntegral.integral_congr (fun x _ => ?_)
      have hx : (57431/5000 - 353/100 * x) = (57431/5000 : ℝ) + ((-353/100) : ℝ) * x := by ring
      rw [hx]
    rw [h1, shift_gen (al := (57431/5000 : ℝ)) (be := ((-353/100) : ℝ)) (al2 := ((-227/50) : ℝ)) (be2 := (353/100 : ℝ)) (p := (406/275 : ℝ)) (q := (153/100 : ℝ)) (by intro x; ring)]
    rw [show (227/50 : ℝ) - (153/100 : ℝ) = (301/100 : ℝ) by norm_num, show (227/50 : ℝ) - (406/275 : ℝ) = (337/110 : ℝ) by norm_num]
    try
      refine intervalIntegral.integral_congr (fun x _ => ?_)
      congr 1
      ring
  rw [hsub]
  have hv : log (((-227/50) : ℝ) + (353/100 : ℝ) * (6681/2200 : ℝ)) = log (1359593/220000) := by
    congr 1
    norm_num
  have hr : ((337/110 : ℝ) / (301/100 : ℝ)) = (3370/3311 : ℝ) := by norm_num
  rw [hv, hr] at hmain
  simp only [integral_sub_pow_div (a := (301/100 : ℝ)) (b := (337/110 : ℝ)) (c := (6681/2200 : ℝ)) (by norm_num) (by norm_num)] at hmain
  simp only [Finset.sum_range_succ] at hmain
  norm_num [Nat.choose] at hmain
  have hY := (lg25).2
  have hX := (lg28).1
  have hX0 : (0:ℝ) < log (3370/3311) := by
    have h := (lg28).1
    linarith
  have h3 : (log (1359593/220000) + (1979359052331628355250955293447912417009843396319496821349/9846814451000000000000000000000000000000000000000000000000000000000000 : ℝ) - (1885213667742987599283902571705193196001/126323315327994229900169815107554688980 : ℝ)) ≤ ((-814892506360421834266268709905044564293727178115945818755388183333030902415769650855121126613111735484048299/62194112343496169391280421137753381536053722499000000000000000000000000000000000000000000000000000000000000) : ℝ) := by linarith
  have hneg : ((-814892506360421834266268709905044564293727178115945818755388183333030902415769650855121126613111735484048299/62194112343496169391280421137753381536053722499000000000000000000000000000000000000000000000000000000000000) : ℝ) ≤ 0 := by norm_num
  have s1 : (log (1359593/220000) + (1979359052331628355250955293447912417009843396319496821349/9846814451000000000000000000000000000000000000000000000000000000000000 : ℝ) - (1885213667742987599283902571705193196001/126323315327994229900169815107554688980 : ℝ)) * log (3370/3311) ≤ ((-814892506360421834266268709905044564293727178115945818755388183333030902415769650855121126613111735484048299/62194112343496169391280421137753381536053722499000000000000000000000000000000000000000000000000000000000000) : ℝ) * log (3370/3311) := mul_le_mul_of_nonneg_right h3 (le_of_lt hX0)
  have s2 : ((-814892506360421834266268709905044564293727178115945818755388183333030902415769650855121126613111735484048299/62194112343496169391280421137753381536053722499000000000000000000000000000000000000000000000000000000000000) : ℝ) * log (3370/3311) ≤ ((-814892506360421834266268709905044564293727178115945818755388183333030902415769650855121126613111735484048299/62194112343496169391280421137753381536053722499000000000000000000000000000000000000000000000000000000000000) : ℝ) * (0.01766248579916113588 : ℝ) := by
    exact mul_le_mul_of_nonpos_left (by linarith [hX]) hneg
  have h4 := le_trans s1 s2
  have key : (1/5) * (((-814892506360421834266268709905044564293727178115945818755388183333030902415769650855121126613111735484048299/62194112343496169391280421137753381536053722499000000000000000000000000000000000000000000000000000000000000) : ℝ) * (441562144979028397/25000000000000000000 : ℝ) - ((-374595432175429306711283527416768653878/1421137297439935086376910419959990251025) : ℝ)) ≤ (0.006433485966 : ℝ) := by norm_num
  linarith [hmain, h4, key]

/-- Bounds for `∫ t in (406/275 : ℝ)..(153/100 : ℝ), (5 * (227/50 - t))⁻¹ * log (4086/625 - 61/25 * t)` by the logarithm series at the midpoint. -/
private theorem in23_lo :
    (0.003723609557 : ℝ) ≤ ∫ t in (406/275 : ℝ)..(153/100 : ℝ), (5 * (227/50 - t))⁻¹ * log (4086/625 - 61/25 * t) := by
  have hxr : ∀ t ∈ uIcc (301/100 : ℝ) (337/110 : ℝ), |(61/25 : ℝ) * ((6681/2200 : ℝ) - t) / (((-227/50) : ℝ) + (61/25 : ℝ) * (6681/2200 : ℝ))| ≤ (57003567/2500000000 : ℝ) := by
    intro t ht
    rw [uIcc_of_le (by norm_num)] at ht
    rw [abs_div, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < ((-227/50) : ℝ) + (61/25 : ℝ) * (6681/2200 : ℝ)), (by norm_num : |(61/25 : ℝ)| = (61/25 : ℝ))]
    rw [div_le_iff₀ (by norm_num : (0:ℝ) < ((-227/50) : ℝ) + (61/25 : ℝ) * (6681/2200 : ℝ))]
    have habs : |6681/2200 - t| ≤ (337/110 - 301/100) / 2 := by
      rw [abs_le]
      constructor <;> linarith [ht.1, ht.2]
    nlinarith [habs, abs_nonneg (6681/2200 - t)]
  have hmain := (log_affine_div_bounds (al := ((-227/50) : ℝ)) (be := (61/25 : ℝ)) (a := (301/100 : ℝ)) (b := (337/110 : ℝ)) (c := (6681/2200 : ℝ)) (r := (57003567/2500000000 : ℝ)) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hxr 6).1
  have heq : (∫ t in (406/275 : ℝ)..(153/100 : ℝ), (5 * (227/50 - t))⁻¹ * log (4086/625 - 61/25 * t)) = (1/5) * ∫ t in (406/275 : ℝ)..(153/100 : ℝ), log (4086/625 - 61/25 * t) / (227/50 - t) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr (fun t ht => ?_)
    rw [Set.uIcc_of_le (by norm_num)] at ht
    have ht0 : (227/50 : ℝ) - t ≠ 0 := by linarith [ht.2]
    field_simp
  rw [heq]
  have hsub : (∫ t in (406/275 : ℝ)..(153/100 : ℝ), log (4086/625 - 61/25 * t) / (227/50 - t)) = ∫ t in (301/100 : ℝ)..(337/110 : ℝ), log (((-227/50) + (61/25) * t)) / t := by
    have h1 : (∫ t in (406/275 : ℝ)..(153/100 : ℝ), log (4086/625 - 61/25 * t) / (227/50 - t)) = ∫ t in (406/275 : ℝ)..(153/100 : ℝ), log ((4086/625 : ℝ) + ((-61/25) : ℝ) * t) / (227/50 - t) := by
      refine intervalIntegral.integral_congr (fun x _ => ?_)
      have hx : (4086/625 - 61/25 * x) = (4086/625 : ℝ) + ((-61/25) : ℝ) * x := by ring
      rw [hx]
    rw [h1, shift_gen (al := (4086/625 : ℝ)) (be := ((-61/25) : ℝ)) (al2 := ((-227/50) : ℝ)) (be2 := (61/25 : ℝ)) (p := (406/275 : ℝ)) (q := (153/100 : ℝ)) (by intro x; ring)]
    rw [show (227/50 : ℝ) - (153/100 : ℝ) = (301/100 : ℝ) by norm_num, show (227/50 : ℝ) - (406/275 : ℝ) = (337/110 : ℝ) by norm_num]
    try
      refine intervalIntegral.integral_congr (fun x _ => ?_)
      congr 1
      ring
  rw [hsub]
  have hv : log (((-227/50) : ℝ) + (61/25 : ℝ) * (6681/2200 : ℝ)) = log (157841/55000) := by
    congr 1
    norm_num
  have hr : ((337/110 : ℝ) / (301/100 : ℝ)) = (3370/3311 : ℝ) := by norm_num
  rw [hv, hr] at hmain
  simp only [integral_sub_pow_div (a := (301/100 : ℝ)) (b := (337/110 : ℝ)) (c := (6681/2200 : ℝ)) (by norm_num) (by norm_num)] at hmain
  simp only [Finset.sum_range_succ] at hmain
  norm_num [Nat.choose] at hmain
  have hY := (lg26).1
  have hX := (lg28).2
  have hX0 : (0:ℝ) < log (3370/3311) := by
    have h := (lg28).1
    linarith
  have h3 : ((-867354332016986655505175508486673715551339703287910375905097813429757093894415416972750657545781743/9223204269657926080853192509435480228699462890625000000000000000000000000000000000000000000000000) : ℝ) ≤ (log (157841/55000) - (1955754001969196798922453433505090066403641026406495823/596434676025390625000000000000000000000000000000000000000000000000 : ℝ) - (29410695809628835450182355897005009/309277935720333204654946596220820 : ℝ)) := by linarith
  have hneg : ((-867354332016986655505175508486673715551339703287910375905097813429757093894415416972750657545781743/9223204269657926080853192509435480228699462890625000000000000000000000000000000000000000000000000) : ℝ) ≤ 0 := by norm_num
  have s1 : ((-867354332016986655505175508486673715551339703287910375905097813429757093894415416972750657545781743/9223204269657926080853192509435480228699462890625000000000000000000000000000000000000000000000000) : ℝ) * (0.01766248579916113589 : ℝ) ≤ ((-867354332016986655505175508486673715551339703287910375905097813429757093894415416972750657545781743/9223204269657926080853192509435480228699462890625000000000000000000000000000000000000000000000000) : ℝ) * log (3370/3311) := mul_le_mul_of_nonpos_left (by linarith [hX]) hneg
  have s2 : ((-867354332016986655505175508486673715551339703287910375905097813429757093894415416972750657545781743/9223204269657926080853192509435480228699462890625000000000000000000000000000000000000000000000000) : ℝ) * log (3370/3311) ≤ (log (157841/55000) - (1955754001969196798922453433505090066403641026406495823/596434676025390625000000000000000000000000000000000000000000000000 : ℝ) - (29410695809628835450182355897005009/309277935720333204654946596220820 : ℝ)) * log (3370/3311) := mul_le_mul_of_nonneg_right h3 (le_of_lt hX0)
  have h4 := le_trans s1 s2
  have key : (0.003723609557 : ℝ) ≤ (1/5) * (((-867354332016986655505175508486673715551339703287910375905097813429757093894415416972750657545781743/9223204269657926080853192509435480228699462890625000000000000000000000000000000000000000000000000) : ℝ) * (1766248579916113589/100000000000000000000 : ℝ) - ((-5843983015809652421728123776138902/3479376776853748552368149207484225) : ℝ)) := by norm_num
  linarith [hmain, h4, key]

/-- Bounds for `∫ t in (406/275 : ℝ)..(153/100 : ℝ), (5 * (227/50 - t))⁻¹ * log (4086/625 - 61/25 * t)` by the logarithm series at the midpoint. -/
private theorem in23_hi :
    (∫ t in (406/275 : ℝ)..(153/100 : ℝ), (5 * (227/50 - t))⁻¹ * log (4086/625 - 61/25 * t)) ≤ (0.003723609558 : ℝ) := by
  have hxr : ∀ t ∈ uIcc (301/100 : ℝ) (337/110 : ℝ), |(61/25 : ℝ) * ((6681/2200 : ℝ) - t) / (((-227/50) : ℝ) + (61/25 : ℝ) * (6681/2200 : ℝ))| ≤ (57003567/2500000000 : ℝ) := by
    intro t ht
    rw [uIcc_of_le (by norm_num)] at ht
    rw [abs_div, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < ((-227/50) : ℝ) + (61/25 : ℝ) * (6681/2200 : ℝ)), (by norm_num : |(61/25 : ℝ)| = (61/25 : ℝ))]
    rw [div_le_iff₀ (by norm_num : (0:ℝ) < ((-227/50) : ℝ) + (61/25 : ℝ) * (6681/2200 : ℝ))]
    have habs : |6681/2200 - t| ≤ (337/110 - 301/100) / 2 := by
      rw [abs_le]
      constructor <;> linarith [ht.1, ht.2]
    nlinarith [habs, abs_nonneg (6681/2200 - t)]
  have hmain := (log_affine_div_bounds (al := ((-227/50) : ℝ)) (be := (61/25 : ℝ)) (a := (301/100 : ℝ)) (b := (337/110 : ℝ)) (c := (6681/2200 : ℝ)) (r := (57003567/2500000000 : ℝ)) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hxr 6).2
  have heq : (∫ t in (406/275 : ℝ)..(153/100 : ℝ), (5 * (227/50 - t))⁻¹ * log (4086/625 - 61/25 * t)) = (1/5) * ∫ t in (406/275 : ℝ)..(153/100 : ℝ), log (4086/625 - 61/25 * t) / (227/50 - t) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr (fun t ht => ?_)
    rw [Set.uIcc_of_le (by norm_num)] at ht
    have ht0 : (227/50 : ℝ) - t ≠ 0 := by linarith [ht.2]
    field_simp
  rw [heq]
  have hsub : (∫ t in (406/275 : ℝ)..(153/100 : ℝ), log (4086/625 - 61/25 * t) / (227/50 - t)) = ∫ t in (301/100 : ℝ)..(337/110 : ℝ), log (((-227/50) + (61/25) * t)) / t := by
    have h1 : (∫ t in (406/275 : ℝ)..(153/100 : ℝ), log (4086/625 - 61/25 * t) / (227/50 - t)) = ∫ t in (406/275 : ℝ)..(153/100 : ℝ), log ((4086/625 : ℝ) + ((-61/25) : ℝ) * t) / (227/50 - t) := by
      refine intervalIntegral.integral_congr (fun x _ => ?_)
      have hx : (4086/625 - 61/25 * x) = (4086/625 : ℝ) + ((-61/25) : ℝ) * x := by ring
      rw [hx]
    rw [h1, shift_gen (al := (4086/625 : ℝ)) (be := ((-61/25) : ℝ)) (al2 := ((-227/50) : ℝ)) (be2 := (61/25 : ℝ)) (p := (406/275 : ℝ)) (q := (153/100 : ℝ)) (by intro x; ring)]
    rw [show (227/50 : ℝ) - (153/100 : ℝ) = (301/100 : ℝ) by norm_num, show (227/50 : ℝ) - (406/275 : ℝ) = (337/110 : ℝ) by norm_num]
    try
      refine intervalIntegral.integral_congr (fun x _ => ?_)
      congr 1
      ring
  rw [hsub]
  have hv : log (((-227/50) : ℝ) + (61/25 : ℝ) * (6681/2200 : ℝ)) = log (157841/55000) := by
    congr 1
    norm_num
  have hr : ((337/110 : ℝ) / (301/100 : ℝ)) = (3370/3311 : ℝ) := by norm_num
  rw [hv, hr] at hmain
  simp only [integral_sub_pow_div (a := (301/100 : ℝ)) (b := (337/110 : ℝ)) (c := (6681/2200 : ℝ)) (by norm_num) (by norm_num)] at hmain
  simp only [Finset.sum_range_succ] at hmain
  norm_num [Nat.choose] at hmain
  have hY := (lg26).2
  have hX := (lg28).1
  have hX0 : (0:ℝ) < log (3370/3311) := by
    have h := (lg28).1
    linarith
  have h3 : (log (157841/55000) + (1955754001969196798922453433505090066403641026406495823/596434676025390625000000000000000000000000000000000000000000000000 : ℝ) - (29410695809628835450182355897005009/309277935720333204654946596220820 : ℝ)) ≤ ((-867354332016926168349032695077243680801615427259211316219575807175711656105584583027249342454218257/9223204269657926080853192509435480228699462890625000000000000000000000000000000000000000000000000) : ℝ) := by linarith
  have hneg : ((-867354332016926168349032695077243680801615427259211316219575807175711656105584583027249342454218257/9223204269657926080853192509435480228699462890625000000000000000000000000000000000000000000000000) : ℝ) ≤ 0 := by norm_num
  have s1 : (log (157841/55000) + (1955754001969196798922453433505090066403641026406495823/596434676025390625000000000000000000000000000000000000000000000000 : ℝ) - (29410695809628835450182355897005009/309277935720333204654946596220820 : ℝ)) * log (3370/3311) ≤ ((-867354332016926168349032695077243680801615427259211316219575807175711656105584583027249342454218257/9223204269657926080853192509435480228699462890625000000000000000000000000000000000000000000000000) : ℝ) * log (3370/3311) := mul_le_mul_of_nonneg_right h3 (le_of_lt hX0)
  have s2 : ((-867354332016926168349032695077243680801615427259211316219575807175711656105584583027249342454218257/9223204269657926080853192509435480228699462890625000000000000000000000000000000000000000000000000) : ℝ) * log (3370/3311) ≤ ((-867354332016926168349032695077243680801615427259211316219575807175711656105584583027249342454218257/9223204269657926080853192509435480228699462890625000000000000000000000000000000000000000000000000) : ℝ) * (0.01766248579916113588 : ℝ) := by
    exact mul_le_mul_of_nonpos_left (by linarith [hX]) hneg
  have h4 := le_trans s1 s2
  have key : (1/5) * (((-867354332016926168349032695077243680801615427259211316219575807175711656105584583027249342454218257/9223204269657926080853192509435480228699462890625000000000000000000000000000000000000000000000000) : ℝ) * (441562144979028397/25000000000000000000 : ℝ) - ((-5843983015809652421728123776138902/3479376776853748552368149207484225) : ℝ)) ≤ (0.003723609558 : ℝ) := by norm_num
  linarith [hmain, h4, key]

/-- Bounds for `∫ t in (406/275 : ℝ)..(153/100 : ℝ), (5 * (227/50 - t))⁻¹ * log (4313/500 - 29/10 * t)` by the logarithm series at the midpoint. -/
private theorem in24_lo :
    (0.005124765658 : ℝ) ≤ ∫ t in (406/275 : ℝ)..(153/100 : ℝ), (5 * (227/50 - t))⁻¹ * log (4313/500 - 29/10 * t) := by
  have hxr : ∀ t ∈ uIcc (301/100 : ℝ) (337/110 : ℝ), |(29/10 : ℝ) * ((6681/2200 : ℝ) - t) / (((-227/50) : ℝ) + (29/10 : ℝ) * (6681/2200 : ℝ))| ≤ (182275299/10000000000 : ℝ) := by
    intro t ht
    rw [uIcc_of_le (by norm_num)] at ht
    rw [abs_div, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < ((-227/50) : ℝ) + (29/10 : ℝ) * (6681/2200 : ℝ)), (by norm_num : |(29/10 : ℝ)| = (29/10 : ℝ))]
    rw [div_le_iff₀ (by norm_num : (0:ℝ) < ((-227/50) : ℝ) + (29/10 : ℝ) * (6681/2200 : ℝ))]
    have habs : |6681/2200 - t| ≤ (337/110 - 301/100) / 2 := by
      rw [abs_le]
      constructor <;> linarith [ht.1, ht.2]
    nlinarith [habs, abs_nonneg (6681/2200 - t)]
  have hmain := (log_affine_div_bounds (al := ((-227/50) : ℝ)) (be := (29/10 : ℝ)) (a := (301/100 : ℝ)) (b := (337/110 : ℝ)) (c := (6681/2200 : ℝ)) (r := (182275299/10000000000 : ℝ)) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hxr 6).1
  have heq : (∫ t in (406/275 : ℝ)..(153/100 : ℝ), (5 * (227/50 - t))⁻¹ * log (4313/500 - 29/10 * t)) = (1/5) * ∫ t in (406/275 : ℝ)..(153/100 : ℝ), log (4313/500 - 29/10 * t) / (227/50 - t) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr (fun t ht => ?_)
    rw [Set.uIcc_of_le (by norm_num)] at ht
    have ht0 : (227/50 : ℝ) - t ≠ 0 := by linarith [ht.2]
    field_simp
  rw [heq]
  have hsub : (∫ t in (406/275 : ℝ)..(153/100 : ℝ), log (4313/500 - 29/10 * t) / (227/50 - t)) = ∫ t in (301/100 : ℝ)..(337/110 : ℝ), log (((-227/50) + (29/10) * t)) / t := by
    have h1 : (∫ t in (406/275 : ℝ)..(153/100 : ℝ), log (4313/500 - 29/10 * t) / (227/50 - t)) = ∫ t in (406/275 : ℝ)..(153/100 : ℝ), log ((4313/500 : ℝ) + ((-29/10) : ℝ) * t) / (227/50 - t) := by
      refine intervalIntegral.integral_congr (fun x _ => ?_)
      have hx : (4313/500 - 29/10 * x) = (4313/500 : ℝ) + ((-29/10) : ℝ) * x := by ring
      rw [hx]
    rw [h1, shift_gen (al := (4313/500 : ℝ)) (be := ((-29/10) : ℝ)) (al2 := ((-227/50) : ℝ)) (be2 := (29/10 : ℝ)) (p := (406/275 : ℝ)) (q := (153/100 : ℝ)) (by intro x; ring)]
    rw [show (227/50 : ℝ) - (153/100 : ℝ) = (301/100 : ℝ) by norm_num, show (227/50 : ℝ) - (406/275 : ℝ) = (337/110 : ℝ) by norm_num]
    try
      refine intervalIntegral.integral_congr (fun x _ => ?_)
      congr 1
      ring
  rw [hsub]
  have hv : log (((-227/50) : ℝ) + (29/10 : ℝ) * (6681/2200 : ℝ)) = log (93869/22000) := by
    congr 1
    norm_num
  have hr : ((337/110 : ℝ) / (301/100 : ℝ)) = (3370/3311 : ℝ) := by norm_num
  rw [hv, hr] at hmain
  simp only [integral_sub_pow_div (a := (301/100 : ℝ)) (b := (337/110 : ℝ)) (c := (6681/2200 : ℝ)) (by norm_num) (by norm_num)] at hmain
  simp only [Finset.sum_range_succ] at hmain
  norm_num [Nat.choose] at hmain
  have hY := (lg27).1
  have hX := (lg28).2
  have hX0 : (0:ℝ) < log (3370/3311) := by
    have h := (lg28).1
    linarith
  have h3 : ((-205465992879804995158750076331398062538137087187149233137090213867644658027762151029883255612477444819/6716515133159562752731463818198376620981000000000000000000000000000000000000000000000000000000000000) : ℝ) ≤ (log (93869/22000) - (6684897232440621264166189771632344286009596533575179037099/9817724701000000000000000000000000000000000000000000000000000000000000 : ℝ) - (438412580104227880678230688568169/13682427115674656057421799605620 : ℝ)) := by linarith
  have hneg : ((-205465992879804995158750076331398062538137087187149233137090213867644658027762151029883255612477444819/6716515133159562752731463818198376620981000000000000000000000000000000000000000000000000000000000000) : ℝ) ≤ 0 := by norm_num
  have s1 : ((-205465992879804995158750076331398062538137087187149233137090213867644658027762151029883255612477444819/6716515133159562752731463818198376620981000000000000000000000000000000000000000000000000000000000000) : ℝ) * (0.01766248579916113589 : ℝ) ≤ ((-205465992879804995158750076331398062538137087187149233137090213867644658027762151029883255612477444819/6716515133159562752731463818198376620981000000000000000000000000000000000000000000000000000000000000) : ℝ) * log (3370/3311) := mul_le_mul_of_nonpos_left (by linarith [hX]) hneg
  have s2 : ((-205465992879804995158750076331398062538137087187149233137090213867644658027762151029883255612477444819/6716515133159562752731463818198376620981000000000000000000000000000000000000000000000000000000000000) : ℝ) * log (3370/3311) ≤ (log (93869/22000) - (6684897232440621264166189771632344286009596533575179037099/9817724701000000000000000000000000000000000000000000000000000000000000 : ℝ) - (438412580104227880678230688568169/13682427115674656057421799605620 : ℝ)) * log (3370/3311) := mul_le_mul_of_nonneg_right h3 (le_of_lt hX0)
  have h4 := le_trans s1 s2
  have key : (0.005124765658 : ℝ) ≤ (1/5) * (((-205465992879804995158750076331398062538137087187149233137090213867644658027762151029883255612477444819/6716515133159562752731463818198376620981000000000000000000000000000000000000000000000000000000000000) : ℝ) * (1766248579916113589/100000000000000000000 : ℝ) - ((-1476501410363311161549130129298/2608937373751523400779580433275) : ℝ)) := by norm_num
  linarith [hmain, h4, key]

/-- Bounds for `∫ t in (406/275 : ℝ)..(153/100 : ℝ), (5 * (227/50 - t))⁻¹ * log (4313/500 - 29/10 * t)` by the logarithm series at the midpoint. -/
private theorem in24_hi :
    (∫ t in (406/275 : ℝ)..(153/100 : ℝ), (5 * (227/50 - t))⁻¹ * log (4313/500 - 29/10 * t)) ≤ (0.005124765659 : ℝ) := by
  have hxr : ∀ t ∈ uIcc (301/100 : ℝ) (337/110 : ℝ), |(29/10 : ℝ) * ((6681/2200 : ℝ) - t) / (((-227/50) : ℝ) + (29/10 : ℝ) * (6681/2200 : ℝ))| ≤ (182275299/10000000000 : ℝ) := by
    intro t ht
    rw [uIcc_of_le (by norm_num)] at ht
    rw [abs_div, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < ((-227/50) : ℝ) + (29/10 : ℝ) * (6681/2200 : ℝ)), (by norm_num : |(29/10 : ℝ)| = (29/10 : ℝ))]
    rw [div_le_iff₀ (by norm_num : (0:ℝ) < ((-227/50) : ℝ) + (29/10 : ℝ) * (6681/2200 : ℝ))]
    have habs : |6681/2200 - t| ≤ (337/110 - 301/100) / 2 := by
      rw [abs_le]
      constructor <;> linarith [ht.1, ht.2]
    nlinarith [habs, abs_nonneg (6681/2200 - t)]
  have hmain := (log_affine_div_bounds (al := ((-227/50) : ℝ)) (be := (29/10 : ℝ)) (a := (301/100 : ℝ)) (b := (337/110 : ℝ)) (c := (6681/2200 : ℝ)) (r := (182275299/10000000000 : ℝ)) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hxr 6).2
  have heq : (∫ t in (406/275 : ℝ)..(153/100 : ℝ), (5 * (227/50 - t))⁻¹ * log (4313/500 - 29/10 * t)) = (1/5) * ∫ t in (406/275 : ℝ)..(153/100 : ℝ), log (4313/500 - 29/10 * t) / (227/50 - t) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr (fun t ht => ?_)
    rw [Set.uIcc_of_le (by norm_num)] at ht
    have ht0 : (227/50 : ℝ) - t ≠ 0 := by linarith [ht.2]
    field_simp
  rw [heq]
  have hsub : (∫ t in (406/275 : ℝ)..(153/100 : ℝ), log (4313/500 - 29/10 * t) / (227/50 - t)) = ∫ t in (301/100 : ℝ)..(337/110 : ℝ), log (((-227/50) + (29/10) * t)) / t := by
    have h1 : (∫ t in (406/275 : ℝ)..(153/100 : ℝ), log (4313/500 - 29/10 * t) / (227/50 - t)) = ∫ t in (406/275 : ℝ)..(153/100 : ℝ), log ((4313/500 : ℝ) + ((-29/10) : ℝ) * t) / (227/50 - t) := by
      refine intervalIntegral.integral_congr (fun x _ => ?_)
      have hx : (4313/500 - 29/10 * x) = (4313/500 : ℝ) + ((-29/10) : ℝ) * x := by ring
      rw [hx]
    rw [h1, shift_gen (al := (4313/500 : ℝ)) (be := ((-29/10) : ℝ)) (al2 := ((-227/50) : ℝ)) (be2 := (29/10 : ℝ)) (p := (406/275 : ℝ)) (q := (153/100 : ℝ)) (by intro x; ring)]
    rw [show (227/50 : ℝ) - (153/100 : ℝ) = (301/100 : ℝ) by norm_num, show (227/50 : ℝ) - (406/275 : ℝ) = (337/110 : ℝ) by norm_num]
    try
      refine intervalIntegral.integral_congr (fun x _ => ?_)
      congr 1
      ring
  rw [hsub]
  have hv : log (((-227/50) : ℝ) + (29/10 : ℝ) * (6681/2200 : ℝ)) = log (93869/22000) := by
    congr 1
    norm_num
  have hr : ((337/110 : ℝ) / (301/100 : ℝ)) = (3370/3311 : ℝ) := by norm_num
  rw [hv, hr] at hmain
  simp only [integral_sub_pow_div (a := (301/100 : ℝ)) (b := (337/110 : ℝ)) (c := (6681/2200 : ℝ)) (by norm_num) (by norm_num)] at hmain
  simp only [Finset.sum_range_succ] at hmain
  norm_num [Nat.choose] at hmain
  have hY := (lg27).2
  have hX := (lg28).1
  have hX0 : (0:ℝ) < log (3370/3311) := by
    have h := (lg28).1
    linarith
  have h3 : (log (93869/22000) + (6684897232440621264166189771632344286009596533575179037099/9817724701000000000000000000000000000000000000000000000000000000000000 : ℝ) - (438412580104227880678230688568169/13682427115674656057421799605620 : ℝ)) ≤ ((-205465992879795848596767046778024128776425514104389924439750936132355341972237848970116744387522555181/6716515133159562752731463818198376620981000000000000000000000000000000000000000000000000000000000000) : ℝ) := by linarith
  have hneg : ((-205465992879795848596767046778024128776425514104389924439750936132355341972237848970116744387522555181/6716515133159562752731463818198376620981000000000000000000000000000000000000000000000000000000000000) : ℝ) ≤ 0 := by norm_num
  have s1 : (log (93869/22000) + (6684897232440621264166189771632344286009596533575179037099/9817724701000000000000000000000000000000000000000000000000000000000000 : ℝ) - (438412580104227880678230688568169/13682427115674656057421799605620 : ℝ)) * log (3370/3311) ≤ ((-205465992879795848596767046778024128776425514104389924439750936132355341972237848970116744387522555181/6716515133159562752731463818198376620981000000000000000000000000000000000000000000000000000000000000) : ℝ) * log (3370/3311) := mul_le_mul_of_nonneg_right h3 (le_of_lt hX0)
  have s2 : ((-205465992879795848596767046778024128776425514104389924439750936132355341972237848970116744387522555181/6716515133159562752731463818198376620981000000000000000000000000000000000000000000000000000000000000) : ℝ) * log (3370/3311) ≤ ((-205465992879795848596767046778024128776425514104389924439750936132355341972237848970116744387522555181/6716515133159562752731463818198376620981000000000000000000000000000000000000000000000000000000000000) : ℝ) * (0.01766248579916113588 : ℝ) := by
    exact mul_le_mul_of_nonpos_left (by linarith [hX]) hneg
  have h4 := le_trans s1 s2
  have key : (1/5) * (((-205465992879795848596767046778024128776425514104389924439750936132355341972237848970116744387522555181/6716515133159562752731463818198376620981000000000000000000000000000000000000000000000000000000000000) : ℝ) * (441562144979028397/25000000000000000000 : ℝ) - ((-1476501410363311161549130129298/2608937373751523400779580433275) : ℝ)) ≤ (0.005124765659 : ℝ) := by norm_num
  linarith [hmain, h4, key]

/-- Bounds for `∫ t in (153/100 : ℝ)..(8/5 : ℝ), (5 * t)⁻¹ * log (1 + t)` by the logarithm series at the midpoint. -/
private theorem in25_lo :
    (0.008426682922 : ℝ) ≤ ∫ t in (153/100 : ℝ)..(8/5 : ℝ), (5 * t)⁻¹ * log (1 + t) := by
  have hxr : ∀ t ∈ uIcc (153/100 : ℝ) (8/5 : ℝ), |(1 : ℝ) * ((313/200 : ℝ) - t) / ((1 : ℝ) + (1 : ℝ) * (313/200 : ℝ))| ≤ (68226121/5000000000 : ℝ) := by
    intro t ht
    rw [uIcc_of_le (by norm_num)] at ht
    rw [abs_div, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < (1 : ℝ) + (1 : ℝ) * (313/200 : ℝ)), (by norm_num : |(1 : ℝ)| = (1 : ℝ))]
    rw [div_le_iff₀ (by norm_num : (0:ℝ) < (1 : ℝ) + (1 : ℝ) * (313/200 : ℝ))]
    have habs : |313/200 - t| ≤ (8/5 - 153/100) / 2 := by
      rw [abs_le]
      constructor <;> linarith [ht.1, ht.2]
    nlinarith [habs, abs_nonneg (313/200 - t)]
  have hmain := (log_affine_div_bounds (al := (1 : ℝ)) (be := (1 : ℝ)) (a := (153/100 : ℝ)) (b := (8/5 : ℝ)) (c := (313/200 : ℝ)) (r := (68226121/5000000000 : ℝ)) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hxr 6).1
  have hconv : (∫ t in (153/100 : ℝ)..(8/5 : ℝ), log ((1 : ℝ) + (1 : ℝ) * t) / t) = ∫ t in (153/100 : ℝ)..(8/5 : ℝ), log (1 + t) / t := by
    refine intervalIntegral.integral_congr (fun x _ => ?_)
    have hx : (1 : ℝ) + (1 : ℝ) * x = 1 + x := by ring
    rw [hx]
  rw [hconv] at hmain
  have heq : (∫ t in (153/100 : ℝ)..(8/5 : ℝ), (5 * t)⁻¹ * log (1 + t)) = (1/5) * ∫ t in (153/100 : ℝ)..(8/5 : ℝ), log (1 + t) / t := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr (fun t ht => ?_)
    rw [Set.uIcc_of_le (by norm_num)] at ht
    have ht0 : t ≠ 0 := by linarith [ht.1]
    field_simp
  rw [heq]
  have hv : log ((1 : ℝ) + (1 : ℝ) * (313/200 : ℝ)) = log (513/200) := by
    congr 1
    norm_num
  have hr : ((8/5 : ℝ) / (153/100 : ℝ)) = (160/153 : ℝ) := by norm_num
  rw [hv, hr] at hmain
  simp only [integral_sub_pow_div (a := (153/100 : ℝ)) (b := (8/5 : ℝ)) (c := (313/200 : ℝ)) (by norm_num) (by norm_num)] at hmain
  simp only [Finset.sum_range_succ] at hmain
  norm_num [Nat.choose] at hmain
  have hY := (lg30).1
  have hX := (lg31).1
  have hX0 : (0:ℝ) < log (160/153) := by
    have h := (lg31).1
    linarith
  have h3 : (41389704948535936666314148859764521037370126031856079216638790836246283907295915093/4213554614536061721469364578125000000000000000000000000000000000000000000000000000000 : ℝ) ≤ (log (513/200) - (6881050751391968427013625285919472285186637111198205241/77058966859375000000000000000000000000000000000000000000000000000000 : ℝ) - (1019376186685907923/1093592293347348540 : ℝ)) := by linarith
  have hAp : (0:ℝ) < (41389704948535936666314148859764521037370126031856079216638790836246283907295915093/4213554614536061721469364578125000000000000000000000000000000000000000000000000000000 : ℝ) := by norm_num
  have hBp : (0:ℝ) < (log (513/200) - (6881050751391968427013625285919472285186637111198205241/77058966859375000000000000000000000000000000000000000000000000000000 : ℝ) - (1019376186685907923/1093592293347348540 : ℝ)) := by linarith [h3, hAp]
  have h4 : (41389704948535936666314148859764521037370126031856079216638790836246283907295915093/4213554614536061721469364578125000000000000000000000000000000000000000000000000000000 : ℝ) * (0.04473589384139145864 : ℝ) ≤ (log (513/200) - (6881050751391968427013625285919472285186637111198205241/77058966859375000000000000000000000000000000000000000000000000000000 : ℝ) - (1019376186685907923/1093592293347348540 : ℝ)) * log (160/153) := mul_le_mul h3 hX (by norm_num) (le_of_lt hBp)
  have key : (0.008426682922 : ℝ) ≤ (1/5) * ((41389704948535936666314148859764521037370126031856079216638790836246283907295915093/4213554614536061721469364578125000000000000000000000000000000000000000000000000000000 : ℝ) * (559198673017393233/12500000000000000000 : ℝ) - ((-170985783949719298/4100971100052557025) : ℝ)) := by norm_num
  linarith [hmain, h4, key]

/-- Bounds for `∫ t in (153/100 : ℝ)..(8/5 : ℝ), (5 * t)⁻¹ * log (1 + t)` by the logarithm series at the midpoint. -/
private theorem in25_hi :
    (∫ t in (153/100 : ℝ)..(8/5 : ℝ), (5 * t)⁻¹ * log (1 + t)) ≤ (0.008426682923 : ℝ) := by
  have hxr : ∀ t ∈ uIcc (153/100 : ℝ) (8/5 : ℝ), |(1 : ℝ) * ((313/200 : ℝ) - t) / ((1 : ℝ) + (1 : ℝ) * (313/200 : ℝ))| ≤ (68226121/5000000000 : ℝ) := by
    intro t ht
    rw [uIcc_of_le (by norm_num)] at ht
    rw [abs_div, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < (1 : ℝ) + (1 : ℝ) * (313/200 : ℝ)), (by norm_num : |(1 : ℝ)| = (1 : ℝ))]
    rw [div_le_iff₀ (by norm_num : (0:ℝ) < (1 : ℝ) + (1 : ℝ) * (313/200 : ℝ))]
    have habs : |313/200 - t| ≤ (8/5 - 153/100) / 2 := by
      rw [abs_le]
      constructor <;> linarith [ht.1, ht.2]
    nlinarith [habs, abs_nonneg (313/200 - t)]
  have hmain := (log_affine_div_bounds (al := (1 : ℝ)) (be := (1 : ℝ)) (a := (153/100 : ℝ)) (b := (8/5 : ℝ)) (c := (313/200 : ℝ)) (r := (68226121/5000000000 : ℝ)) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hxr 6).2
  have hconv : (∫ t in (153/100 : ℝ)..(8/5 : ℝ), log ((1 : ℝ) + (1 : ℝ) * t) / t) = ∫ t in (153/100 : ℝ)..(8/5 : ℝ), log (1 + t) / t := by
    refine intervalIntegral.integral_congr (fun x _ => ?_)
    have hx : (1 : ℝ) + (1 : ℝ) * x = 1 + x := by ring
    rw [hx]
  rw [hconv] at hmain
  have heq : (∫ t in (153/100 : ℝ)..(8/5 : ℝ), (5 * t)⁻¹ * log (1 + t)) = (1/5) * ∫ t in (153/100 : ℝ)..(8/5 : ℝ), log (1 + t) / t := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr (fun t ht => ?_)
    rw [Set.uIcc_of_le (by norm_num)] at ht
    have ht0 : t ≠ 0 := by linarith [ht.1]
    field_simp
  rw [heq]
  have hv : log ((1 : ℝ) + (1 : ℝ) * (313/200 : ℝ)) = log (513/200) := by
    congr 1
    norm_num
  have hr : ((8/5 : ℝ) / (153/100 : ℝ)) = (160/153 : ℝ) := by norm_num
  rw [hv, hr] at hmain
  simp only [integral_sub_pow_div (a := (153/100 : ℝ)) (b := (8/5 : ℝ)) (c := (313/200 : ℝ)) (by norm_num) (by norm_num)] at hmain
  simp only [Finset.sum_range_succ] at hmain
  norm_num [Nat.choose] at hmain
  have hY := (lg30).2
  have hX := (lg31).2
  have hX0 : (0:ℝ) < log (160/153) := by
    have h := (lg31).1
    linarith
  have h3 : (log (513/200) + (6881050751391968427013625285919472285186637111198205241/77058966859375000000000000000000000000000000000000000000000000000000 : ℝ) - (1019376186685907923/1093592293347348540 : ℝ)) ≤ (41389704949288443115635118867729471934015845374393920783361209163753716092704084907/4213554614536061721469364578125000000000000000000000000000000000000000000000000000000 : ℝ) := by linarith
  have hBp : (0:ℝ) < (41389704949288443115635118867729471934015845374393920783361209163753716092704084907/4213554614536061721469364578125000000000000000000000000000000000000000000000000000000 : ℝ) := by norm_num
  have s1 : (log (513/200) + (6881050751391968427013625285919472285186637111198205241/77058966859375000000000000000000000000000000000000000000000000000000 : ℝ) - (1019376186685907923/1093592293347348540 : ℝ)) * log (160/153) ≤ (41389704949288443115635118867729471934015845374393920783361209163753716092704084907/4213554614536061721469364578125000000000000000000000000000000000000000000000000000000 : ℝ) * log (160/153) := mul_le_mul_of_nonneg_right h3 (le_of_lt hX0)
  have s2 : (41389704949288443115635118867729471934015845374393920783361209163753716092704084907/4213554614536061721469364578125000000000000000000000000000000000000000000000000000000 : ℝ) * log (160/153) ≤ (41389704949288443115635118867729471934015845374393920783361209163753716092704084907/4213554614536061721469364578125000000000000000000000000000000000000000000000000000000 : ℝ) * (0.04473589384139145865 : ℝ) := mul_le_mul_of_nonneg_left (by linarith [hX]) (le_of_lt hBp)
  have h4 := le_trans s1 s2
  have key : (1/5) * ((41389704949288443115635118867729471934015845374393920783361209163753716092704084907/4213554614536061721469364578125000000000000000000000000000000000000000000000000000000 : ℝ) * (894717876827829173/20000000000000000000 : ℝ) - ((-170985783949719298/4100971100052557025) : ℝ)) ≤ (0.008426682923 : ℝ) := by norm_num
  linarith [hmain, h4, key]

/-- Bounds for `∫ t in (153/100 : ℝ)..(8/5 : ℝ), (5 * t)⁻¹ * log (177/50 - t)` by the logarithm series at the midpoint. -/
private theorem in26_lo :
    (0.006089880941 : ℝ) ≤ ∫ t in (153/100 : ℝ)..(8/5 : ℝ), (5 * t)⁻¹ * log (177/50 - t) := by
  have hxr : ∀ t ∈ uIcc (153/100 : ℝ) (8/5 : ℝ), |((-1) : ℝ) * ((313/200 : ℝ) - t) / ((177/50 : ℝ) + ((-1) : ℝ) * (313/200 : ℝ))| ≤ (17721519/1000000000 : ℝ) := by
    intro t ht
    rw [uIcc_of_le (by norm_num)] at ht
    rw [abs_div, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < (177/50 : ℝ) + ((-1) : ℝ) * (313/200 : ℝ)), (by norm_num : |((-1) : ℝ)| = (1 : ℝ))]
    rw [div_le_iff₀ (by norm_num : (0:ℝ) < (177/50 : ℝ) + ((-1) : ℝ) * (313/200 : ℝ))]
    have habs : |313/200 - t| ≤ (8/5 - 153/100) / 2 := by
      rw [abs_le]
      constructor <;> linarith [ht.1, ht.2]
    nlinarith [habs, abs_nonneg (313/200 - t)]
  have hmain := (log_affine_div_bounds (al := (177/50 : ℝ)) (be := ((-1) : ℝ)) (a := (153/100 : ℝ)) (b := (8/5 : ℝ)) (c := (313/200 : ℝ)) (r := (17721519/1000000000 : ℝ)) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hxr 6).1
  have hconv : (∫ t in (153/100 : ℝ)..(8/5 : ℝ), log ((177/50 : ℝ) + ((-1) : ℝ) * t) / t) = ∫ t in (153/100 : ℝ)..(8/5 : ℝ), log (177/50 - t) / t := by
    refine intervalIntegral.integral_congr (fun x _ => ?_)
    have hx : (177/50 : ℝ) + ((-1) : ℝ) * x = 177/50 - x := by ring
    rw [hx]
  rw [hconv] at hmain
  have heq : (∫ t in (153/100 : ℝ)..(8/5 : ℝ), (5 * t)⁻¹ * log (177/50 - t)) = (1/5) * ∫ t in (153/100 : ℝ)..(8/5 : ℝ), log (177/50 - t) / t := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr (fun t ht => ?_)
    rw [Set.uIcc_of_le (by norm_num)] at ht
    have ht0 : t ≠ 0 := by linarith [ht.1]
    field_simp
  rw [heq]
  have hv : log ((177/50 : ℝ) + ((-1) : ℝ) * (313/200 : ℝ)) = log (79/40) := by
    congr 1
    norm_num
  have hr : ((8/5 : ℝ) / (153/100 : ℝ)) = (160/153 : ℝ) := by norm_num
  rw [hv, hr] at hmain
  simp only [integral_sub_pow_div (a := (153/100 : ℝ)) (b := (8/5 : ℝ)) (c := (313/200 : ℝ)) (by norm_num) (by norm_num)] at hmain
  simp only [Finset.sum_range_succ] at hmain
  norm_num [Nat.choose] at hmain
  have hY := (lg32).1
  have hX := (lg31).1
  have hX0 : (0:ℝ) < log (160/153) := by
    have h := (lg31).1
    linarith
  have h3 : (297884541630147523375690874573924109931491443036758987341251139240382278481/238779576559322943601000000000000000000000000000000000000000000000000000000 : ℝ) ≤ (log (79/40) - (548916913754606477057381826971124574853345497612239/982278481000000000000000000000000000000000000000000000000000000 : ℝ) - ((-8613819188656507/15192965970062500) : ℝ)) := by linarith
  have hAp : (0:ℝ) < (297884541630147523375690874573924109931491443036758987341251139240382278481/238779576559322943601000000000000000000000000000000000000000000000000000000 : ℝ) := by norm_num
  have hBp : (0:ℝ) < (log (79/40) - (548916913754606477057381826971124574853345497612239/982278481000000000000000000000000000000000000000000000000000000 : ℝ) - ((-8613819188656507/15192965970062500) : ℝ)) := by linarith [h3, hAp]
  have h4 : (297884541630147523375690874573924109931491443036758987341251139240382278481/238779576559322943601000000000000000000000000000000000000000000000000000000 : ℝ) * (0.04473589384139145864 : ℝ) ≤ (log (79/40) - (548916913754606477057381826971124574853345497612239/982278481000000000000000000000000000000000000000000000000000000 : ℝ) - ((-8613819188656507/15192965970062500) : ℝ)) * log (160/153) := mul_le_mul h3 hX (by norm_num) (le_of_lt hBp)
  have key : (0.006089880941 : ℝ) ≤ (1/5) * ((297884541630147523375690874573924109931491443036758987341251139240382278481/238779576559322943601000000000000000000000000000000000000000000000000000000 : ℝ) * (559198673017393233/12500000000000000000 : ℝ) - (481615844729894/18991207462578125 : ℝ)) := by norm_num
  linarith [hmain, h4, key]

/-- Bounds for `∫ t in (153/100 : ℝ)..(8/5 : ℝ), (5 * t)⁻¹ * log (177/50 - t)` by the logarithm series at the midpoint. -/
private theorem in26_hi :
    (∫ t in (153/100 : ℝ)..(8/5 : ℝ), (5 * t)⁻¹ * log (177/50 - t)) ≤ (0.006089880942 : ℝ) := by
  have hxr : ∀ t ∈ uIcc (153/100 : ℝ) (8/5 : ℝ), |((-1) : ℝ) * ((313/200 : ℝ) - t) / ((177/50 : ℝ) + ((-1) : ℝ) * (313/200 : ℝ))| ≤ (17721519/1000000000 : ℝ) := by
    intro t ht
    rw [uIcc_of_le (by norm_num)] at ht
    rw [abs_div, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < (177/50 : ℝ) + ((-1) : ℝ) * (313/200 : ℝ)), (by norm_num : |((-1) : ℝ)| = (1 : ℝ))]
    rw [div_le_iff₀ (by norm_num : (0:ℝ) < (177/50 : ℝ) + ((-1) : ℝ) * (313/200 : ℝ))]
    have habs : |313/200 - t| ≤ (8/5 - 153/100) / 2 := by
      rw [abs_le]
      constructor <;> linarith [ht.1, ht.2]
    nlinarith [habs, abs_nonneg (313/200 - t)]
  have hmain := (log_affine_div_bounds (al := (177/50 : ℝ)) (be := ((-1) : ℝ)) (a := (153/100 : ℝ)) (b := (8/5 : ℝ)) (c := (313/200 : ℝ)) (r := (17721519/1000000000 : ℝ)) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hxr 6).2
  have hconv : (∫ t in (153/100 : ℝ)..(8/5 : ℝ), log ((177/50 : ℝ) + ((-1) : ℝ) * t) / t) = ∫ t in (153/100 : ℝ)..(8/5 : ℝ), log (177/50 - t) / t := by
    refine intervalIntegral.integral_congr (fun x _ => ?_)
    have hx : (177/50 : ℝ) + ((-1) : ℝ) * x = 177/50 - x := by ring
    rw [hx]
  rw [hconv] at hmain
  have heq : (∫ t in (153/100 : ℝ)..(8/5 : ℝ), (5 * t)⁻¹ * log (177/50 - t)) = (1/5) * ∫ t in (153/100 : ℝ)..(8/5 : ℝ), log (177/50 - t) / t := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr (fun t ht => ?_)
    rw [Set.uIcc_of_le (by norm_num)] at ht
    have ht0 : t ≠ 0 := by linarith [ht.1]
    field_simp
  rw [heq]
  have hv : log ((177/50 : ℝ) + ((-1) : ℝ) * (313/200 : ℝ)) = log (79/40) := by
    congr 1
    norm_num
  have hr : ((8/5 : ℝ) / (153/100 : ℝ)) = (160/153 : ℝ) := by norm_num
  rw [hv, hr] at hmain
  simp only [integral_sub_pow_div (a := (153/100 : ℝ)) (b := (8/5 : ℝ)) (c := (313/200 : ℝ)) (by norm_num) (by norm_num)] at hmain
  simp only [Finset.sum_range_succ] at hmain
  norm_num [Nat.choose] at hmain
  have hY := (lg32).2
  have hX := (lg31).2
  have hX0 : (0:ℝ) < log (160/153) := by
    have h := (lg31).1
    linarith
  have h3 : (log (79/40) + (548916913754606477057381826971124574853345497612239/982278481000000000000000000000000000000000000000000000000000000 : ℝ) - ((-8613819188656507/15192965970062500) : ℝ)) ≤ (297884541630414393009792765329718428991158556963241012658748860759617721519/238779576559322943601000000000000000000000000000000000000000000000000000000 : ℝ) := by linarith
  have hBp : (0:ℝ) < (297884541630414393009792765329718428991158556963241012658748860759617721519/238779576559322943601000000000000000000000000000000000000000000000000000000 : ℝ) := by norm_num
  have s1 : (log (79/40) + (548916913754606477057381826971124574853345497612239/982278481000000000000000000000000000000000000000000000000000000 : ℝ) - ((-8613819188656507/15192965970062500) : ℝ)) * log (160/153) ≤ (297884541630414393009792765329718428991158556963241012658748860759617721519/238779576559322943601000000000000000000000000000000000000000000000000000000 : ℝ) * log (160/153) := mul_le_mul_of_nonneg_right h3 (le_of_lt hX0)
  have s2 : (297884541630414393009792765329718428991158556963241012658748860759617721519/238779576559322943601000000000000000000000000000000000000000000000000000000 : ℝ) * log (160/153) ≤ (297884541630414393009792765329718428991158556963241012658748860759617721519/238779576559322943601000000000000000000000000000000000000000000000000000000 : ℝ) * (0.04473589384139145865 : ℝ) := mul_le_mul_of_nonneg_left (by linarith [hX]) (le_of_lt hBp)
  have h4 := le_trans s1 s2
  have key : (1/5) * ((297884541630414393009792765329718428991158556963241012658748860759617721519/238779576559322943601000000000000000000000000000000000000000000000000000000 : ℝ) * (894717876827829173/20000000000000000000 : ℝ) - (481615844729894/18991207462578125 : ℝ)) ≤ (0.006089880942 : ℝ) := by norm_num
  linarith [hmain, h4, key]

/-- Bounds for `∫ t in (153/100 : ℝ)..(8/5 : ℝ), (5 * t)⁻¹ * log (57431/5000 - 353/100 * t)` by the logarithm series at the midpoint. -/
private theorem in27_lo :
    (0.015974713386 : ℝ) ≤ ∫ t in (153/100 : ℝ)..(8/5 : ℝ), (5 * t)⁻¹ * log (57431/5000 - 353/100 * t) := by
  have hxr : ∀ t ∈ uIcc (153/100 : ℝ) (8/5 : ℝ), |((-353/100) : ℝ) * ((313/200 : ℝ) - t) / ((57431/5000 : ℝ) + ((-353/100) : ℝ) * (313/200 : ℝ))| ≤ (12952363/625000000 : ℝ) := by
    intro t ht
    rw [uIcc_of_le (by norm_num)] at ht
    rw [abs_div, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < (57431/5000 : ℝ) + ((-353/100) : ℝ) * (313/200 : ℝ)), (by norm_num : |((-353/100) : ℝ)| = (353/100 : ℝ))]
    rw [div_le_iff₀ (by norm_num : (0:ℝ) < (57431/5000 : ℝ) + ((-353/100) : ℝ) * (313/200 : ℝ))]
    have habs : |313/200 - t| ≤ (8/5 - 153/100) / 2 := by
      rw [abs_le]
      constructor <;> linarith [ht.1, ht.2]
    nlinarith [habs, abs_nonneg (313/200 - t)]
  have hmain := (log_affine_div_bounds (al := (57431/5000 : ℝ)) (be := ((-353/100) : ℝ)) (a := (153/100 : ℝ)) (b := (8/5 : ℝ)) (c := (313/200 : ℝ)) (r := (12952363/625000000 : ℝ)) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hxr 6).1
  have hconv : (∫ t in (153/100 : ℝ)..(8/5 : ℝ), log ((57431/5000 : ℝ) + ((-353/100) : ℝ) * t) / t) = ∫ t in (153/100 : ℝ)..(8/5 : ℝ), log (57431/5000 - 353/100 * t) / t := by
    refine intervalIntegral.integral_congr (fun x _ => ?_)
    have hx : (57431/5000 : ℝ) + ((-353/100) : ℝ) * x = 57431/5000 - 353/100 * x := by ring
    rw [hx]
  rw [hconv] at hmain
  have heq : (∫ t in (153/100 : ℝ)..(8/5 : ℝ), (5 * t)⁻¹ * log (57431/5000 - 353/100 * t)) = (1/5) * ∫ t in (153/100 : ℝ)..(8/5 : ℝ), log (57431/5000 - 353/100 * t) / t := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr (fun t ht => ?_)
    rw [Set.uIcc_of_le (by norm_num)] at ht
    have ht0 : t ≠ 0 := by linarith [ht.1]
    field_simp
  rw [heq]
  have hv : log ((57431/5000 : ℝ) + ((-353/100) : ℝ) * (313/200 : ℝ)) = log (23847/4000) := by
    congr 1
    norm_num
  have hr : ((8/5 : ℝ) / (153/100 : ℝ)) = (160/153 : ℝ) := by norm_num
  rw [hv, hr] at hmain
  simp only [integral_sub_pow_div (a := (153/100 : ℝ)) (b := (8/5 : ℝ)) (c := (313/200 : ℝ)) (by norm_num) (by norm_num)] at hmain
  simp only [Finset.sum_range_succ] at hmain
  norm_num [Nat.choose] at hmain
  have hY := (lg33).1
  have hX := (lg31).1
  have hX0 : (0:ℝ) < log (160/153) := by
    have h := (lg31).1
    linarith
  have h3 : (1785157492239174004286555568267132607748095356518758225762803762589468193801463076555973/745461691448878637521008898938846409320831298828125000000000000000000000000000000000000 : ℝ) ≤ (log (23847/4000) - (61156560383115279144126445640200923232441428924067/36480881989002227783203125000000000000000000000000000000000000 : ℝ) - ((-21011687756415084689634639509089/34482899966596689740777799187500) : ℝ)) := by linarith
  have hAp : (0:ℝ) < (1785157492239174004286555568267132607748095356518758225762803762589468193801463076555973/745461691448878637521008898938846409320831298828125000000000000000000000000000000000000 : ℝ) := by norm_num
  have hBp : (0:ℝ) < (log (23847/4000) - (61156560383115279144126445640200923232441428924067/36480881989002227783203125000000000000000000000000000000000000 : ℝ) - ((-21011687756415084689634639509089/34482899966596689740777799187500) : ℝ)) := by linarith [h3, hAp]
  have h4 : (1785157492239174004286555568267132607748095356518758225762803762589468193801463076555973/745461691448878637521008898938846409320831298828125000000000000000000000000000000000000 : ℝ) * (0.04473589384139145864 : ℝ) ≤ (log (23847/4000) - (61156560383115279144126445640200923232441428924067/36480881989002227783203125000000000000000000000000000000000000 : ℝ) - ((-21011687756415084689634639509089/34482899966596689740777799187500) : ℝ)) * log (160/153) := mul_le_mul h3 hX (by norm_num) (le_of_lt hBp)
  have key : (0.015974713386 : ℝ) ≤ (1/5) * ((1785157492239174004286555568267132607748095356518758225762803762589468193801463076555973/745461691448878637521008898938846409320831298828125000000000000000000000000000000000000 : ℝ) * (559198673017393233/12500000000000000000 : ℝ) - (3524432658156752876328725541814/129310874874737586527916746953125 : ℝ)) := by norm_num
  linarith [hmain, h4, key]

/-- Bounds for `∫ t in (153/100 : ℝ)..(8/5 : ℝ), (5 * t)⁻¹ * log (57431/5000 - 353/100 * t)` by the logarithm series at the midpoint. -/
private theorem in27_hi :
    (∫ t in (153/100 : ℝ)..(8/5 : ℝ), (5 * t)⁻¹ * log (57431/5000 - 353/100 * t)) ≤ (0.015974713387 : ℝ) := by
  have hxr : ∀ t ∈ uIcc (153/100 : ℝ) (8/5 : ℝ), |((-353/100) : ℝ) * ((313/200 : ℝ) - t) / ((57431/5000 : ℝ) + ((-353/100) : ℝ) * (313/200 : ℝ))| ≤ (12952363/625000000 : ℝ) := by
    intro t ht
    rw [uIcc_of_le (by norm_num)] at ht
    rw [abs_div, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < (57431/5000 : ℝ) + ((-353/100) : ℝ) * (313/200 : ℝ)), (by norm_num : |((-353/100) : ℝ)| = (353/100 : ℝ))]
    rw [div_le_iff₀ (by norm_num : (0:ℝ) < (57431/5000 : ℝ) + ((-353/100) : ℝ) * (313/200 : ℝ))]
    have habs : |313/200 - t| ≤ (8/5 - 153/100) / 2 := by
      rw [abs_le]
      constructor <;> linarith [ht.1, ht.2]
    nlinarith [habs, abs_nonneg (313/200 - t)]
  have hmain := (log_affine_div_bounds (al := (57431/5000 : ℝ)) (be := ((-353/100) : ℝ)) (a := (153/100 : ℝ)) (b := (8/5 : ℝ)) (c := (313/200 : ℝ)) (r := (12952363/625000000 : ℝ)) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hxr 6).2
  have hconv : (∫ t in (153/100 : ℝ)..(8/5 : ℝ), log ((57431/5000 : ℝ) + ((-353/100) : ℝ) * t) / t) = ∫ t in (153/100 : ℝ)..(8/5 : ℝ), log (57431/5000 - 353/100 * t) / t := by
    refine intervalIntegral.integral_congr (fun x _ => ?_)
    have hx : (57431/5000 : ℝ) + ((-353/100) : ℝ) * x = 57431/5000 - 353/100 * x := by ring
    rw [hx]
  rw [hconv] at hmain
  have heq : (∫ t in (153/100 : ℝ)..(8/5 : ℝ), (5 * t)⁻¹ * log (57431/5000 - 353/100 * t)) = (1/5) * ∫ t in (153/100 : ℝ)..(8/5 : ℝ), log (57431/5000 - 353/100 * t) / t := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr (fun t ht => ?_)
    rw [Set.uIcc_of_le (by norm_num)] at ht
    have ht0 : t ≠ 0 := by linarith [ht.1]
    field_simp
  rw [heq]
  have hv : log ((57431/5000 : ℝ) + ((-353/100) : ℝ) * (313/200 : ℝ)) = log (23847/4000) := by
    congr 1
    norm_num
  have hr : ((8/5 : ℝ) / (153/100 : ℝ)) = (160/153 : ℝ) := by norm_num
  rw [hv, hr] at hmain
  simp only [integral_sub_pow_div (a := (153/100 : ℝ)) (b := (8/5 : ℝ)) (c := (313/200 : ℝ)) (by norm_num) (by norm_num)] at hmain
  simp only [Finset.sum_range_succ] at hmain
  norm_num [Nat.choose] at hmain
  have hY := (lg33).2
  have hX := (lg31).2
  have hX0 : (0:ℝ) < log (160/153) := by
    have h := (lg31).1
    linarith
  have h3 : (log (23847/4000) + (61156560383115279144126445640200923232441428924067/36480881989002227783203125000000000000000000000000000000000000 : ℝ) - ((-21011687756415084689634639509089/34482899966596689740777799187500) : ℝ)) ≤ (1785157492241673388654297111757425768879743967876358169591467172469125556198536923444027/745461691448878637521008898938846409320831298828125000000000000000000000000000000000000 : ℝ) := by linarith
  have hBp : (0:ℝ) < (1785157492241673388654297111757425768879743967876358169591467172469125556198536923444027/745461691448878637521008898938846409320831298828125000000000000000000000000000000000000 : ℝ) := by norm_num
  have s1 : (log (23847/4000) + (61156560383115279144126445640200923232441428924067/36480881989002227783203125000000000000000000000000000000000000 : ℝ) - ((-21011687756415084689634639509089/34482899966596689740777799187500) : ℝ)) * log (160/153) ≤ (1785157492241673388654297111757425768879743967876358169591467172469125556198536923444027/745461691448878637521008898938846409320831298828125000000000000000000000000000000000000 : ℝ) * log (160/153) := mul_le_mul_of_nonneg_right h3 (le_of_lt hX0)
  have s2 : (1785157492241673388654297111757425768879743967876358169591467172469125556198536923444027/745461691448878637521008898938846409320831298828125000000000000000000000000000000000000 : ℝ) * log (160/153) ≤ (1785157492241673388654297111757425768879743967876358169591467172469125556198536923444027/745461691448878637521008898938846409320831298828125000000000000000000000000000000000000 : ℝ) * (0.04473589384139145865 : ℝ) := mul_le_mul_of_nonneg_left (by linarith [hX]) (le_of_lt hBp)
  have h4 := le_trans s1 s2
  have key : (1/5) * ((1785157492241673388654297111757425768879743967876358169591467172469125556198536923444027/745461691448878637521008898938846409320831298828125000000000000000000000000000000000000 : ℝ) * (894717876827829173/20000000000000000000 : ℝ) - (3524432658156752876328725541814/129310874874737586527916746953125 : ℝ)) ≤ (0.015974713387 : ℝ) := by norm_num
  linarith [hmain, h4, key]

/-- Bounds for `∫ t in (153/100 : ℝ)..(8/5 : ℝ), (5 * t)⁻¹ * log (4086/625 - 61/25 * t)` by the logarithm series at the midpoint. -/
private theorem in28_lo :
    (0.008950166219 : ℝ) ≤ ∫ t in (153/100 : ℝ)..(8/5 : ℝ), (5 * t)⁻¹ * log (4086/625 - 61/25 * t) := by
  have hxr : ∀ t ∈ uIcc (153/100 : ℝ) (8/5 : ℝ), |((-61/25) : ℝ) * ((313/200 : ℝ) - t) / ((4086/625 : ℝ) + ((-61/25) : ℝ) * (313/200 : ℝ))| ≤ (157043031/5000000000 : ℝ) := by
    intro t ht
    rw [uIcc_of_le (by norm_num)] at ht
    rw [abs_div, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < (4086/625 : ℝ) + ((-61/25) : ℝ) * (313/200 : ℝ)), (by norm_num : |((-61/25) : ℝ)| = (61/25 : ℝ))]
    rw [div_le_iff₀ (by norm_num : (0:ℝ) < (4086/625 : ℝ) + ((-61/25) : ℝ) * (313/200 : ℝ))]
    have habs : |313/200 - t| ≤ (8/5 - 153/100) / 2 := by
      rw [abs_le]
      constructor <;> linarith [ht.1, ht.2]
    nlinarith [habs, abs_nonneg (313/200 - t)]
  have hmain := (log_affine_div_bounds (al := (4086/625 : ℝ)) (be := ((-61/25) : ℝ)) (a := (153/100 : ℝ)) (b := (8/5 : ℝ)) (c := (313/200 : ℝ)) (r := (157043031/5000000000 : ℝ)) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hxr 7).1
  have hconv : (∫ t in (153/100 : ℝ)..(8/5 : ℝ), log ((4086/625 : ℝ) + ((-61/25) : ℝ) * t) / t) = ∫ t in (153/100 : ℝ)..(8/5 : ℝ), log (4086/625 - 61/25 * t) / t := by
    refine intervalIntegral.integral_congr (fun x _ => ?_)
    have hx : (4086/625 : ℝ) + ((-61/25) : ℝ) * x = 4086/625 - 61/25 * x := by ring
    rw [hx]
  rw [hconv] at hmain
  have heq : (∫ t in (153/100 : ℝ)..(8/5 : ℝ), (5 * t)⁻¹ * log (4086/625 - 61/25 * t)) = (1/5) * ∫ t in (153/100 : ℝ)..(8/5 : ℝ), log (4086/625 - 61/25 * t) / t := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr (fun t ht => ?_)
    rw [Set.uIcc_of_le (by norm_num)] at ht
    have ht0 : t ≠ 0 := by linarith [ht.1]
    field_simp
  rw [heq]
  have hv : log ((4086/625 : ℝ) + ((-61/25) : ℝ) * (313/200 : ℝ)) = log (2719/1000) := by
    congr 1
    norm_num
  have hr : ((8/5 : ℝ) / (153/100 : ℝ)) = (160/153 : ℝ) := by norm_num
  rw [hv, hr] at hmain
  simp only [integral_sub_pow_div (a := (153/100 : ℝ)) (b := (8/5 : ℝ)) (c := (313/200 : ℝ)) (by norm_num) (by norm_num)] at hmain
  simp only [Finset.sum_range_succ] at hmain
  norm_num [Nat.choose] at hmain
  have hY := (lg34).1
  have hX := (lg31).1
  have hX0 : (0:ℝ) < log (160/153) := by
    have h := (lg31).1
    linarith
  have h3 : (7922170060663332915100645452776238302424176807796575274967199458115821959967755580437711472441432410407/2909799960971669500528770513693620078125000000000000000000000000000000000000000000000000000000000000000 : ℝ) ≤ (log (2719/1000) - (369955382254494032447307157273664993124114313789686078416293221441/378356013203125000000000000000000000000000000000000000000000000000000000000000 : ℝ) - ((-4139290489322931388845900912483/2403325059130146072977647812500) : ℝ)) := by linarith
  have hAp : (0:ℝ) < (7922170060663332915100645452776238302424176807796575274967199458115821959967755580437711472441432410407/2909799960971669500528770513693620078125000000000000000000000000000000000000000000000000000000000000000 : ℝ) := by norm_num
  have hBp : (0:ℝ) < (log (2719/1000) - (369955382254494032447307157273664993124114313789686078416293221441/378356013203125000000000000000000000000000000000000000000000000000000000000000 : ℝ) - ((-4139290489322931388845900912483/2403325059130146072977647812500) : ℝ)) := by linarith [h3, hAp]
  have h4 : (7922170060663332915100645452776238302424176807796575274967199458115821959967755580437711472441432410407/2909799960971669500528770513693620078125000000000000000000000000000000000000000000000000000000000000000 : ℝ) * (0.04473589384139145864 : ℝ) ≤ (log (2719/1000) - (369955382254494032447307157273664993124114313789686078416293221441/378356013203125000000000000000000000000000000000000000000000000000000000000000 : ℝ) - ((-4139290489322931388845900912483/2403325059130146072977647812500) : ℝ)) * log (160/153) := mul_le_mul h3 hX (by norm_num) (le_of_lt hBp)
  have key : (0.008950166219 : ℝ) ≤ (1/5) * ((7922170060663332915100645452776238302424176807796575274967199458115821959967755580437711472441432410407/2909799960971669500528770513693620078125000000000000000000000000000000000000000000000000000000000000000 : ℝ) * (559198673017393233/12500000000000000000 : ℝ) - (99196801375854148720507999654/1287495567391149681952311328125 : ℝ)) := by norm_num
  linarith [hmain, h4, key]

/-- Bounds for `∫ t in (153/100 : ℝ)..(8/5 : ℝ), (5 * t)⁻¹ * log (4086/625 - 61/25 * t)` by the logarithm series at the midpoint. -/
private theorem in28_hi :
    (∫ t in (153/100 : ℝ)..(8/5 : ℝ), (5 * t)⁻¹ * log (4086/625 - 61/25 * t)) ≤ (0.008950166220 : ℝ) := by
  have hxr : ∀ t ∈ uIcc (153/100 : ℝ) (8/5 : ℝ), |((-61/25) : ℝ) * ((313/200 : ℝ) - t) / ((4086/625 : ℝ) + ((-61/25) : ℝ) * (313/200 : ℝ))| ≤ (157043031/5000000000 : ℝ) := by
    intro t ht
    rw [uIcc_of_le (by norm_num)] at ht
    rw [abs_div, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < (4086/625 : ℝ) + ((-61/25) : ℝ) * (313/200 : ℝ)), (by norm_num : |((-61/25) : ℝ)| = (61/25 : ℝ))]
    rw [div_le_iff₀ (by norm_num : (0:ℝ) < (4086/625 : ℝ) + ((-61/25) : ℝ) * (313/200 : ℝ))]
    have habs : |313/200 - t| ≤ (8/5 - 153/100) / 2 := by
      rw [abs_le]
      constructor <;> linarith [ht.1, ht.2]
    nlinarith [habs, abs_nonneg (313/200 - t)]
  have hmain := (log_affine_div_bounds (al := (4086/625 : ℝ)) (be := ((-61/25) : ℝ)) (a := (153/100 : ℝ)) (b := (8/5 : ℝ)) (c := (313/200 : ℝ)) (r := (157043031/5000000000 : ℝ)) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hxr 7).2
  have hconv : (∫ t in (153/100 : ℝ)..(8/5 : ℝ), log ((4086/625 : ℝ) + ((-61/25) : ℝ) * t) / t) = ∫ t in (153/100 : ℝ)..(8/5 : ℝ), log (4086/625 - 61/25 * t) / t := by
    refine intervalIntegral.integral_congr (fun x _ => ?_)
    have hx : (4086/625 : ℝ) + ((-61/25) : ℝ) * x = 4086/625 - 61/25 * x := by ring
    rw [hx]
  rw [hconv] at hmain
  have heq : (∫ t in (153/100 : ℝ)..(8/5 : ℝ), (5 * t)⁻¹ * log (4086/625 - 61/25 * t)) = (1/5) * ∫ t in (153/100 : ℝ)..(8/5 : ℝ), log (4086/625 - 61/25 * t) / t := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr (fun t ht => ?_)
    rw [Set.uIcc_of_le (by norm_num)] at ht
    have ht0 : t ≠ 0 := by linarith [ht.1]
    field_simp
  rw [heq]
  have hv : log ((4086/625 : ℝ) + ((-61/25) : ℝ) * (313/200 : ℝ)) = log (2719/1000) := by
    congr 1
    norm_num
  have hr : ((8/5 : ℝ) / (153/100 : ℝ)) = (160/153 : ℝ) := by norm_num
  rw [hv, hr] at hmain
  simp only [integral_sub_pow_div (a := (153/100 : ℝ)) (b := (8/5 : ℝ)) (c := (313/200 : ℝ)) (by norm_num) (by norm_num)] at hmain
  simp only [Finset.sum_range_succ] at hmain
  norm_num [Nat.choose] at hmain
  have hY := (lg34).2
  have hX := (lg31).2
  have hX0 : (0:ℝ) < log (160/153) := by
    have h := (lg31).1
    linarith
  have h3 : (log (2719/1000) + (369955382254494032447307157273664993124114313789686078416293221441/378356013203125000000000000000000000000000000000000000000000000000000000000000 : ℝ) - ((-4139290489322931388845900912483/2403325059130146072977647812500) : ℝ)) ≤ (7922170060669023302591710157433788209339864629294211086751550541884178040032244419562288527558567589593/2909799960971669500528770513693620078125000000000000000000000000000000000000000000000000000000000000000 : ℝ) := by linarith
  have hBp : (0:ℝ) < (7922170060669023302591710157433788209339864629294211086751550541884178040032244419562288527558567589593/2909799960971669500528770513693620078125000000000000000000000000000000000000000000000000000000000000000 : ℝ) := by norm_num
  have s1 : (log (2719/1000) + (369955382254494032447307157273664993124114313789686078416293221441/378356013203125000000000000000000000000000000000000000000000000000000000000000 : ℝ) - ((-4139290489322931388845900912483/2403325059130146072977647812500) : ℝ)) * log (160/153) ≤ (7922170060669023302591710157433788209339864629294211086751550541884178040032244419562288527558567589593/2909799960971669500528770513693620078125000000000000000000000000000000000000000000000000000000000000000 : ℝ) * log (160/153) := mul_le_mul_of_nonneg_right h3 (le_of_lt hX0)
  have s2 : (7922170060669023302591710157433788209339864629294211086751550541884178040032244419562288527558567589593/2909799960971669500528770513693620078125000000000000000000000000000000000000000000000000000000000000000 : ℝ) * log (160/153) ≤ (7922170060669023302591710157433788209339864629294211086751550541884178040032244419562288527558567589593/2909799960971669500528770513693620078125000000000000000000000000000000000000000000000000000000000000000 : ℝ) * (0.04473589384139145865 : ℝ) := mul_le_mul_of_nonneg_left (by linarith [hX]) (le_of_lt hBp)
  have h4 := le_trans s1 s2
  have key : (1/5) * ((7922170060669023302591710157433788209339864629294211086751550541884178040032244419562288527558567589593/2909799960971669500528770513693620078125000000000000000000000000000000000000000000000000000000000000000 : ℝ) * (894717876827829173/20000000000000000000 : ℝ) - (99196801375854148720507999654/1287495567391149681952311328125 : ℝ)) ≤ (0.008950166220 : ℝ) := by norm_num
  linarith [hmain, h4, key]

/-- Bounds for `∫ t in (153/100 : ℝ)..(8/5 : ℝ), (5 * t)⁻¹ * log (4313/500 - 29/10 * t)` by the logarithm series at the midpoint. -/
private theorem in29_lo :
    (0.012597769929 : ℝ) ≤ ∫ t in (153/100 : ℝ)..(8/5 : ℝ), (5 * t)⁻¹ * log (4313/500 - 29/10 * t) := by
  have hxr : ∀ t ∈ uIcc (153/100 : ℝ) (8/5 : ℝ), |((-29/10) : ℝ) * ((313/200 : ℝ) - t) / ((4313/500 : ℝ) + ((-29/10) : ℝ) * (313/200 : ℝ))| ≤ (248318043/10000000000 : ℝ) := by
    intro t ht
    rw [uIcc_of_le (by norm_num)] at ht
    rw [abs_div, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < (4313/500 : ℝ) + ((-29/10) : ℝ) * (313/200 : ℝ)), (by norm_num : |((-29/10) : ℝ)| = (29/10 : ℝ))]
    rw [div_le_iff₀ (by norm_num : (0:ℝ) < (4313/500 : ℝ) + ((-29/10) : ℝ) * (313/200 : ℝ))]
    have habs : |313/200 - t| ≤ (8/5 - 153/100) / 2 := by
      rw [abs_le]
      constructor <;> linarith [ht.1, ht.2]
    nlinarith [habs, abs_nonneg (313/200 - t)]
  have hmain := (log_affine_div_bounds (al := (4313/500 : ℝ)) (be := ((-29/10) : ℝ)) (a := (153/100 : ℝ)) (b := (8/5 : ℝ)) (c := (313/200 : ℝ)) (r := (248318043/10000000000 : ℝ)) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hxr 7).1
  have hconv : (∫ t in (153/100 : ℝ)..(8/5 : ℝ), log ((4313/500 : ℝ) + ((-29/10) : ℝ) * t) / t) = ∫ t in (153/100 : ℝ)..(8/5 : ℝ), log (4313/500 - 29/10 * t) / t := by
    refine intervalIntegral.integral_congr (fun x _ => ?_)
    have hx : (4313/500 : ℝ) + ((-29/10) : ℝ) * x = 4313/500 - 29/10 * x := by ring
    rw [hx]
  rw [hconv] at hmain
  have heq : (∫ t in (153/100 : ℝ)..(8/5 : ℝ), (5 * t)⁻¹ * log (4313/500 - 29/10 * t)) = (1/5) * ∫ t in (153/100 : ℝ)..(8/5 : ℝ), log (4313/500 - 29/10 * t) / t := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr (fun t ht => ?_)
    rw [Set.uIcc_of_le (by norm_num)] at ht
    have ht0 : t ≠ 0 := by linarith [ht.1]
    field_simp
  rw [heq]
  have hv : log ((4313/500 : ℝ) + ((-29/10) : ℝ) * (313/200 : ℝ)) = log (327/80) := by
    congr 1
    norm_num
  have hr : ((8/5 : ℝ) / (153/100 : ℝ)) = (160/153 : ℝ) := by norm_num
  rw [hv, hr] at hmain
  simp only [integral_sub_pow_div (a := (153/100 : ℝ)) (b := (8/5 : ℝ)) (c := (313/200 : ℝ)) (by norm_num) (by norm_num)] at hmain
  simp only [Finset.sum_range_succ] at hmain
  norm_num [Nat.choose] at hmain
  have hY := (lg35).1
  have hX := (lg31).1
  have hX0 : (0:ℝ) < log (160/153) := by
    have h := (lg31).1
    linarith
  have h3 : (209282263952227541196505561571987607319264495520971309083191817033875268690288336512879412189203893/90968405535240595561990269990000000000000000000000000000000000000000000000000000000000000000000000 : ℝ) ≤ (log (327/80) - (14456601683488757608915662161758951835832181525747967677621272485601/97516819570000000000000000000000000000000000000000000000000000000000000000000000 : ℝ) - ((-20330225603083827288291696229/22774618245916916674804687500) : ℝ)) := by linarith
  have hAp : (0:ℝ) < (209282263952227541196505561571987607319264495520971309083191817033875268690288336512879412189203893/90968405535240595561990269990000000000000000000000000000000000000000000000000000000000000000000000 : ℝ) := by norm_num
  have hBp : (0:ℝ) < (log (327/80) - (14456601683488757608915662161758951835832181525747967677621272485601/97516819570000000000000000000000000000000000000000000000000000000000000000000000 : ℝ) - ((-20330225603083827288291696229/22774618245916916674804687500) : ℝ)) := by linarith [h3, hAp]
  have h4 : (209282263952227541196505561571987607319264495520971309083191817033875268690288336512879412189203893/90968405535240595561990269990000000000000000000000000000000000000000000000000000000000000000000000 : ℝ) * (0.04473589384139145864 : ℝ) ≤ (log (327/80) - (14456601683488757608915662161758951835832181525747967677621272485601/97516819570000000000000000000000000000000000000000000000000000000000000000000000 : ℝ) - ((-20330225603083827288291696229/22774618245916916674804687500) : ℝ)) * log (160/153) := mul_le_mul h3 hX (by norm_num) (le_of_lt hBp)
  have key : (0.012597769929 : ℝ) ≤ (1/5) * ((209282263952227541196505561571987607319264495520971309083191817033875268690288336512879412189203893/90968405535240595561990269990000000000000000000000000000000000000000000000000000000000000000000000 : ℝ) * (559198673017393233/12500000000000000000 : ℝ) - (18043787753559567907288126/451877346149145172119140625 : ℝ)) := by norm_num
  linarith [hmain, h4, key]

/-- Bounds for `∫ t in (153/100 : ℝ)..(8/5 : ℝ), (5 * t)⁻¹ * log (4313/500 - 29/10 * t)` by the logarithm series at the midpoint. -/
private theorem in29_hi :
    (∫ t in (153/100 : ℝ)..(8/5 : ℝ), (5 * t)⁻¹ * log (4313/500 - 29/10 * t)) ≤ (0.012597769930 : ℝ) := by
  have hxr : ∀ t ∈ uIcc (153/100 : ℝ) (8/5 : ℝ), |((-29/10) : ℝ) * ((313/200 : ℝ) - t) / ((4313/500 : ℝ) + ((-29/10) : ℝ) * (313/200 : ℝ))| ≤ (248318043/10000000000 : ℝ) := by
    intro t ht
    rw [uIcc_of_le (by norm_num)] at ht
    rw [abs_div, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < (4313/500 : ℝ) + ((-29/10) : ℝ) * (313/200 : ℝ)), (by norm_num : |((-29/10) : ℝ)| = (29/10 : ℝ))]
    rw [div_le_iff₀ (by norm_num : (0:ℝ) < (4313/500 : ℝ) + ((-29/10) : ℝ) * (313/200 : ℝ))]
    have habs : |313/200 - t| ≤ (8/5 - 153/100) / 2 := by
      rw [abs_le]
      constructor <;> linarith [ht.1, ht.2]
    nlinarith [habs, abs_nonneg (313/200 - t)]
  have hmain := (log_affine_div_bounds (al := (4313/500 : ℝ)) (be := ((-29/10) : ℝ)) (a := (153/100 : ℝ)) (b := (8/5 : ℝ)) (c := (313/200 : ℝ)) (r := (248318043/10000000000 : ℝ)) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hxr 7).2
  have hconv : (∫ t in (153/100 : ℝ)..(8/5 : ℝ), log ((4313/500 : ℝ) + ((-29/10) : ℝ) * t) / t) = ∫ t in (153/100 : ℝ)..(8/5 : ℝ), log (4313/500 - 29/10 * t) / t := by
    refine intervalIntegral.integral_congr (fun x _ => ?_)
    have hx : (4313/500 : ℝ) + ((-29/10) : ℝ) * x = 4313/500 - 29/10 * x := by ring
    rw [hx]
  rw [hconv] at hmain
  have heq : (∫ t in (153/100 : ℝ)..(8/5 : ℝ), (5 * t)⁻¹ * log (4313/500 - 29/10 * t)) = (1/5) * ∫ t in (153/100 : ℝ)..(8/5 : ℝ), log (4313/500 - 29/10 * t) / t := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr (fun t ht => ?_)
    rw [Set.uIcc_of_le (by norm_num)] at ht
    have ht0 : t ≠ 0 := by linarith [ht.1]
    field_simp
  rw [heq]
  have hv : log ((4313/500 : ℝ) + ((-29/10) : ℝ) * (313/200 : ℝ)) = log (327/80) := by
    congr 1
    norm_num
  have hr : ((8/5 : ℝ) / (153/100 : ℝ)) = (160/153 : ℝ) := by norm_num
  rw [hv, hr] at hmain
  simp only [integral_sub_pow_div (a := (153/100 : ℝ)) (b := (8/5 : ℝ)) (c := (313/200 : ℝ)) (by norm_num) (by norm_num)] at hmain
  simp only [Finset.sum_range_succ] at hmain
  norm_num [Nat.choose] at hmain
  have hY := (lg35).2
  have hX := (lg31).2
  have hX0 : (0:ℝ) < log (160/153) := by
    have h := (lg31).1
    linarith
  have h3 : (log (327/80) + (14456601683488757608915662161758951835832181525747967677621272485601/97516819570000000000000000000000000000000000000000000000000000000000000000000000 : ℝ) - ((-20330225603083827288291696229/22774618245916916674804687500) : ℝ)) ≤ (209282263952254512831855416022859971788396501588928690916808182966124731309711663487120587810796107/90968405535240595561990269990000000000000000000000000000000000000000000000000000000000000000000000 : ℝ) := by linarith
  have hBp : (0:ℝ) < (209282263952254512831855416022859971788396501588928690916808182966124731309711663487120587810796107/90968405535240595561990269990000000000000000000000000000000000000000000000000000000000000000000000 : ℝ) := by norm_num
  have s1 : (log (327/80) + (14456601683488757608915662161758951835832181525747967677621272485601/97516819570000000000000000000000000000000000000000000000000000000000000000000000 : ℝ) - ((-20330225603083827288291696229/22774618245916916674804687500) : ℝ)) * log (160/153) ≤ (209282263952254512831855416022859971788396501588928690916808182966124731309711663487120587810796107/90968405535240595561990269990000000000000000000000000000000000000000000000000000000000000000000000 : ℝ) * log (160/153) := mul_le_mul_of_nonneg_right h3 (le_of_lt hX0)
  have s2 : (209282263952254512831855416022859971788396501588928690916808182966124731309711663487120587810796107/90968405535240595561990269990000000000000000000000000000000000000000000000000000000000000000000000 : ℝ) * log (160/153) ≤ (209282263952254512831855416022859971788396501588928690916808182966124731309711663487120587810796107/90968405535240595561990269990000000000000000000000000000000000000000000000000000000000000000000000 : ℝ) * (0.04473589384139145865 : ℝ) := mul_le_mul_of_nonneg_left (by linarith [hX]) (le_of_lt hBp)
  have h4 := le_trans s1 s2
  have key : (1/5) * ((209282263952254512831855416022859971788396501588928690916808182966124731309711663487120587810796107/90968405535240595561990269990000000000000000000000000000000000000000000000000000000000000000000000 : ℝ) * (894717876827829173/20000000000000000000 : ℝ) - (18043787753559567907288126/451877346149145172119140625 : ℝ)) ≤ (0.012597769930 : ℝ) := by norm_num
  linarith [hmain, h4, key]

/-- Bounds for `∫ t in (153/100 : ℝ)..(8/5 : ℝ), (5 * (227/50 - t))⁻¹ * log (57431/5000 - 353/100 * t)` by the logarithm series at the midpoint. -/
private theorem in30_lo :
    (0.008401381463 : ℝ) ≤ ∫ t in (153/100 : ℝ)..(8/5 : ℝ), (5 * (227/50 - t))⁻¹ * log (57431/5000 - 353/100 * t) := by
  have hxr : ∀ t ∈ uIcc (147/50 : ℝ) (301/100 : ℝ), |(353/100 : ℝ) * ((119/40 : ℝ) - t) / (((-227/50) : ℝ) + (353/100 : ℝ) * (119/40 : ℝ))| ≤ (12952363/625000000 : ℝ) := by
    intro t ht
    rw [uIcc_of_le (by norm_num)] at ht
    rw [abs_div, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < ((-227/50) : ℝ) + (353/100 : ℝ) * (119/40 : ℝ)), (by norm_num : |(353/100 : ℝ)| = (353/100 : ℝ))]
    rw [div_le_iff₀ (by norm_num : (0:ℝ) < ((-227/50) : ℝ) + (353/100 : ℝ) * (119/40 : ℝ))]
    have habs : |119/40 - t| ≤ (301/100 - 147/50) / 2 := by
      rw [abs_le]
      constructor <;> linarith [ht.1, ht.2]
    nlinarith [habs, abs_nonneg (119/40 - t)]
  have hmain := (log_affine_div_bounds (al := ((-227/50) : ℝ)) (be := (353/100 : ℝ)) (a := (147/50 : ℝ)) (b := (301/100 : ℝ)) (c := (119/40 : ℝ)) (r := (12952363/625000000 : ℝ)) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hxr 6).1
  have heq : (∫ t in (153/100 : ℝ)..(8/5 : ℝ), (5 * (227/50 - t))⁻¹ * log (57431/5000 - 353/100 * t)) = (1/5) * ∫ t in (153/100 : ℝ)..(8/5 : ℝ), log (57431/5000 - 353/100 * t) / (227/50 - t) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr (fun t ht => ?_)
    rw [Set.uIcc_of_le (by norm_num)] at ht
    have ht0 : (227/50 : ℝ) - t ≠ 0 := by linarith [ht.2]
    field_simp
  rw [heq]
  have hsub : (∫ t in (153/100 : ℝ)..(8/5 : ℝ), log (57431/5000 - 353/100 * t) / (227/50 - t)) = ∫ t in (147/50 : ℝ)..(301/100 : ℝ), log (((-227/50) + (353/100) * t)) / t := by
    have h1 : (∫ t in (153/100 : ℝ)..(8/5 : ℝ), log (57431/5000 - 353/100 * t) / (227/50 - t)) = ∫ t in (153/100 : ℝ)..(8/5 : ℝ), log ((57431/5000 : ℝ) + ((-353/100) : ℝ) * t) / (227/50 - t) := by
      refine intervalIntegral.integral_congr (fun x _ => ?_)
      have hx : (57431/5000 - 353/100 * x) = (57431/5000 : ℝ) + ((-353/100) : ℝ) * x := by ring
      rw [hx]
    rw [h1, shift_gen (al := (57431/5000 : ℝ)) (be := ((-353/100) : ℝ)) (al2 := ((-227/50) : ℝ)) (be2 := (353/100 : ℝ)) (p := (153/100 : ℝ)) (q := (8/5 : ℝ)) (by intro x; ring)]
    rw [show (227/50 : ℝ) - (8/5 : ℝ) = (147/50 : ℝ) by norm_num, show (227/50 : ℝ) - (153/100 : ℝ) = (301/100 : ℝ) by norm_num]
    try
      refine intervalIntegral.integral_congr (fun x _ => ?_)
      congr 1
      ring
  rw [hsub]
  have hv : log (((-227/50) : ℝ) + (353/100 : ℝ) * (119/40 : ℝ)) = log (23847/4000) := by
    congr 1
    norm_num
  have hr : ((301/100 : ℝ) / (147/50 : ℝ)) = (43/42 : ℝ) := by norm_num
  rw [hv, hr] at hmain
  simp only [integral_sub_pow_div (a := (147/50 : ℝ)) (b := (301/100 : ℝ)) (c := (119/40 : ℝ)) (by norm_num) (by norm_num)] at hmain
  simp only [Finset.sum_range_succ] at hmain
  norm_num [Nat.choose] at hmain
  have hY := (lg33).1
  have hX := (lg36).2
  have hX0 : (0:ℝ) < log (43/42) := by
    have h := (lg36).1
    linarith
  have h3 : ((-10532028934894137640722915356666808670694287455981241774237196237410531806198536923444027/745461691448878637521008898938846409320831298828125000000000000000000000000000000000000) : ℝ) ≤ (log (23847/4000) - (61156560383115279144126445640200923232441428924067/36480881989002227783203125000000000000000000000000000000000000 : ℝ) - (175598624620015728295708677763/11034527989310940717048895740 : ℝ)) := by linarith
  have hneg : ((-10532028934894137640722915356666808670694287455981241774237196237410531806198536923444027/745461691448878637521008898938846409320831298828125000000000000000000000000000000000000) : ℝ) ≤ 0 := by norm_num
  have s1 : ((-10532028934894137640722915356666808670694287455981241774237196237410531806198536923444027/745461691448878637521008898938846409320831298828125000000000000000000000000000000000000) : ℝ) * (0.02353049741019411756 : ℝ) ≤ ((-10532028934894137640722915356666808670694287455981241774237196237410531806198536923444027/745461691448878637521008898938846409320831298828125000000000000000000000000000000000000) : ℝ) * log (43/42) := mul_le_mul_of_nonpos_left (by linarith [hX]) hneg
  have s2 : ((-10532028934894137640722915356666808670694287455981241774237196237410531806198536923444027/745461691448878637521008898938846409320831298828125000000000000000000000000000000000000) : ℝ) * log (43/42) ≤ (log (23847/4000) - (61156560383115279144126445640200923232441428924067/36480881989002227783203125000000000000000000000000000000000000 : ℝ) - (175598624620015728295708677763/11034527989310940717048895740 : ℝ)) * log (43/42) := mul_le_mul_of_nonneg_right h3 (le_of_lt hX0)
  have h4 := le_trans s1 s2
  have key : (0.008401381463 : ℝ) ≤ (1/5) * (((-10532028934894137640722915356666808670694287455981241774237196237410531806198536923444027/745461691448878637521008898938846409320831298828125000000000000000000000000000000000000) : ℝ) * (588262435254852939/25000000000000000000 : ℝ) - ((-48420507296231551650502784689826/129310874874737586527916746953125) : ℝ)) := by norm_num
  linarith [hmain, h4, key]

/-- Bounds for `∫ t in (153/100 : ℝ)..(8/5 : ℝ), (5 * (227/50 - t))⁻¹ * log (57431/5000 - 353/100 * t)` by the logarithm series at the midpoint. -/
private theorem in30_hi :
    (∫ t in (153/100 : ℝ)..(8/5 : ℝ), (5 * (227/50 - t))⁻¹ * log (57431/5000 - 353/100 * t)) ≤ (0.008401381464 : ℝ) := by
  have hxr : ∀ t ∈ uIcc (147/50 : ℝ) (301/100 : ℝ), |(353/100 : ℝ) * ((119/40 : ℝ) - t) / (((-227/50) : ℝ) + (353/100 : ℝ) * (119/40 : ℝ))| ≤ (12952363/625000000 : ℝ) := by
    intro t ht
    rw [uIcc_of_le (by norm_num)] at ht
    rw [abs_div, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < ((-227/50) : ℝ) + (353/100 : ℝ) * (119/40 : ℝ)), (by norm_num : |(353/100 : ℝ)| = (353/100 : ℝ))]
    rw [div_le_iff₀ (by norm_num : (0:ℝ) < ((-227/50) : ℝ) + (353/100 : ℝ) * (119/40 : ℝ))]
    have habs : |119/40 - t| ≤ (301/100 - 147/50) / 2 := by
      rw [abs_le]
      constructor <;> linarith [ht.1, ht.2]
    nlinarith [habs, abs_nonneg (119/40 - t)]
  have hmain := (log_affine_div_bounds (al := ((-227/50) : ℝ)) (be := (353/100 : ℝ)) (a := (147/50 : ℝ)) (b := (301/100 : ℝ)) (c := (119/40 : ℝ)) (r := (12952363/625000000 : ℝ)) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hxr 6).2
  have heq : (∫ t in (153/100 : ℝ)..(8/5 : ℝ), (5 * (227/50 - t))⁻¹ * log (57431/5000 - 353/100 * t)) = (1/5) * ∫ t in (153/100 : ℝ)..(8/5 : ℝ), log (57431/5000 - 353/100 * t) / (227/50 - t) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr (fun t ht => ?_)
    rw [Set.uIcc_of_le (by norm_num)] at ht
    have ht0 : (227/50 : ℝ) - t ≠ 0 := by linarith [ht.2]
    field_simp
  rw [heq]
  have hsub : (∫ t in (153/100 : ℝ)..(8/5 : ℝ), log (57431/5000 - 353/100 * t) / (227/50 - t)) = ∫ t in (147/50 : ℝ)..(301/100 : ℝ), log (((-227/50) + (353/100) * t)) / t := by
    have h1 : (∫ t in (153/100 : ℝ)..(8/5 : ℝ), log (57431/5000 - 353/100 * t) / (227/50 - t)) = ∫ t in (153/100 : ℝ)..(8/5 : ℝ), log ((57431/5000 : ℝ) + ((-353/100) : ℝ) * t) / (227/50 - t) := by
      refine intervalIntegral.integral_congr (fun x _ => ?_)
      have hx : (57431/5000 - 353/100 * x) = (57431/5000 : ℝ) + ((-353/100) : ℝ) * x := by ring
      rw [hx]
    rw [h1, shift_gen (al := (57431/5000 : ℝ)) (be := ((-353/100) : ℝ)) (al2 := ((-227/50) : ℝ)) (be2 := (353/100 : ℝ)) (p := (153/100 : ℝ)) (q := (8/5 : ℝ)) (by intro x; ring)]
    rw [show (227/50 : ℝ) - (8/5 : ℝ) = (147/50 : ℝ) by norm_num, show (227/50 : ℝ) - (153/100 : ℝ) = (301/100 : ℝ) by norm_num]
    try
      refine intervalIntegral.integral_congr (fun x _ => ?_)
      congr 1
      ring
  rw [hsub]
  have hv : log (((-227/50) : ℝ) + (353/100 : ℝ) * (119/40 : ℝ)) = log (23847/4000) := by
    congr 1
    norm_num
  have hr : ((301/100 : ℝ) / (147/50 : ℝ)) = (43/42 : ℝ) := by norm_num
  rw [hv, hr] at hmain
  simp only [integral_sub_pow_div (a := (147/50 : ℝ)) (b := (301/100 : ℝ)) (c := (119/40 : ℝ)) (by norm_num) (by norm_num)] at hmain
  simp only [Finset.sum_range_succ] at hmain
  norm_num [Nat.choose] at hmain
  have hY := (lg33).2
  have hX := (lg36).1
  have hX0 : (0:ℝ) < log (43/42) := by
    have h := (lg36).1
    linarith
  have h3 : (log (23847/4000) + (61156560383115279144126445640200923232441428924067/36480881989002227783203125000000000000000000000000000000000000 : ℝ) - (175598624620015728295708677763/11034527989310940717048895740 : ℝ)) ≤ ((-10532028934891638256355173813176515509562638844623641830408532827530874443801463076555973/745461691448878637521008898938846409320831298828125000000000000000000000000000000000000) : ℝ) := by linarith
  have hneg : ((-10532028934891638256355173813176515509562638844623641830408532827530874443801463076555973/745461691448878637521008898938846409320831298828125000000000000000000000000000000000000) : ℝ) ≤ 0 := by norm_num
  have s1 : (log (23847/4000) + (61156560383115279144126445640200923232441428924067/36480881989002227783203125000000000000000000000000000000000000 : ℝ) - (175598624620015728295708677763/11034527989310940717048895740 : ℝ)) * log (43/42) ≤ ((-10532028934891638256355173813176515509562638844623641830408532827530874443801463076555973/745461691448878637521008898938846409320831298828125000000000000000000000000000000000000) : ℝ) * log (43/42) := mul_le_mul_of_nonneg_right h3 (le_of_lt hX0)
  have s2 : ((-10532028934891638256355173813176515509562638844623641830408532827530874443801463076555973/745461691448878637521008898938846409320831298828125000000000000000000000000000000000000) : ℝ) * log (43/42) ≤ ((-10532028934891638256355173813176515509562638844623641830408532827530874443801463076555973/745461691448878637521008898938846409320831298828125000000000000000000000000000000000000) : ℝ) * (0.02353049741019411755 : ℝ) := by
    exact mul_le_mul_of_nonpos_left (by linarith [hX]) hneg
  have h4 := le_trans s1 s2
  have key : (1/5) * (((-10532028934891638256355173813176515509562638844623641830408532827530874443801463076555973/745461691448878637521008898938846409320831298828125000000000000000000000000000000000000) : ℝ) * (470609948203882351/20000000000000000000 : ℝ) - ((-48420507296231551650502784689826/129310874874737586527916746953125) : ℝ)) ≤ (0.008401381464 : ℝ) := by norm_num
  linarith [hmain, h4, key]

/-- Bounds for `∫ t in (153/100 : ℝ)..(8/5 : ℝ), (5 * (227/50 - t))⁻¹ * log (4086/625 - 61/25 * t)` by the logarithm series at the midpoint. -/
private theorem in31_lo :
    (0.004705988861 : ℝ) ≤ ∫ t in (153/100 : ℝ)..(8/5 : ℝ), (5 * (227/50 - t))⁻¹ * log (4086/625 - 61/25 * t) := by
  have hxr : ∀ t ∈ uIcc (147/50 : ℝ) (301/100 : ℝ), |(61/25 : ℝ) * ((119/40 : ℝ) - t) / (((-227/50) : ℝ) + (61/25 : ℝ) * (119/40 : ℝ))| ≤ (157043031/5000000000 : ℝ) := by
    intro t ht
    rw [uIcc_of_le (by norm_num)] at ht
    rw [abs_div, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < ((-227/50) : ℝ) + (61/25 : ℝ) * (119/40 : ℝ)), (by norm_num : |(61/25 : ℝ)| = (61/25 : ℝ))]
    rw [div_le_iff₀ (by norm_num : (0:ℝ) < ((-227/50) : ℝ) + (61/25 : ℝ) * (119/40 : ℝ))]
    have habs : |119/40 - t| ≤ (301/100 - 147/50) / 2 := by
      rw [abs_le]
      constructor <;> linarith [ht.1, ht.2]
    nlinarith [habs, abs_nonneg (119/40 - t)]
  have hmain := (log_affine_div_bounds (al := ((-227/50) : ℝ)) (be := (61/25 : ℝ)) (a := (147/50 : ℝ)) (b := (301/100 : ℝ)) (c := (119/40 : ℝ)) (r := (157043031/5000000000 : ℝ)) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hxr 7).1
  have heq : (∫ t in (153/100 : ℝ)..(8/5 : ℝ), (5 * (227/50 - t))⁻¹ * log (4086/625 - 61/25 * t)) = (1/5) * ∫ t in (153/100 : ℝ)..(8/5 : ℝ), log (4086/625 - 61/25 * t) / (227/50 - t) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr (fun t ht => ?_)
    rw [Set.uIcc_of_le (by norm_num)] at ht
    have ht0 : (227/50 : ℝ) - t ≠ 0 := by linarith [ht.2]
    field_simp
  rw [heq]
  have hsub : (∫ t in (153/100 : ℝ)..(8/5 : ℝ), log (4086/625 - 61/25 * t) / (227/50 - t)) = ∫ t in (147/50 : ℝ)..(301/100 : ℝ), log (((-227/50) + (61/25) * t)) / t := by
    have h1 : (∫ t in (153/100 : ℝ)..(8/5 : ℝ), log (4086/625 - 61/25 * t) / (227/50 - t)) = ∫ t in (153/100 : ℝ)..(8/5 : ℝ), log ((4086/625 : ℝ) + ((-61/25) : ℝ) * t) / (227/50 - t) := by
      refine intervalIntegral.integral_congr (fun x _ => ?_)
      have hx : (4086/625 - 61/25 * x) = (4086/625 : ℝ) + ((-61/25) : ℝ) * x := by ring
      rw [hx]
    rw [h1, shift_gen (al := (4086/625 : ℝ)) (be := ((-61/25) : ℝ)) (al2 := ((-227/50) : ℝ)) (be2 := (61/25 : ℝ)) (p := (153/100 : ℝ)) (q := (8/5 : ℝ)) (by intro x; ring)]
    rw [show (227/50 : ℝ) - (8/5 : ℝ) = (147/50 : ℝ) by norm_num, show (227/50 : ℝ) - (153/100 : ℝ) = (301/100 : ℝ) by norm_num]
    try
      refine intervalIntegral.integral_congr (fun x _ => ?_)
      congr 1
      ring
  rw [hsub]
  have hv : log (((-227/50) : ℝ) + (61/25 : ℝ) * (119/40 : ℝ)) = log (2719/1000) := by
    congr 1
    norm_num
  have hr : ((301/100 : ℝ) / (147/50 : ℝ)) = (43/42 : ℝ) := by norm_num
  rw [hv, hr] at hmain
  simp only [integral_sub_pow_div (a := (147/50 : ℝ)) (b := (301/100 : ℝ)) (c := (119/40 : ℝ)) (by norm_num) (by norm_num)] at hmain
  simp only [Finset.sum_range_succ] at hmain
  norm_num [Nat.choose] at hmain
  have hY := (lg34).1
  have hX := (lg36).2
  have hX0 : (0:ℝ) < log (43/42) := by
    have h := (lg36).1
    linarith
  have h3 : ((-311567222587641254683578278463166375636155924225230039167871200232236076302870961894098123654667957538397/1247057126130715500226615934440122890625000000000000000000000000000000000000000000000000000000000000000) : ℝ) ≤ (log (2719/1000) - (369955382254494032447307157273664993124114313789686078416293221441/378356013203125000000000000000000000000000000000000000000000000000000000000000 : ℝ) - (16535463860884334539436343353/65919773050426863715958340 : ℝ)) := by linarith
  have hneg : ((-311567222587641254683578278463166375636155924225230039167871200232236076302870961894098123654667957538397/1247057126130715500226615934440122890625000000000000000000000000000000000000000000000000000000000000000) : ℝ) ≤ 0 := by norm_num
  have s1 : ((-311567222587641254683578278463166375636155924225230039167871200232236076302870961894098123654667957538397/1247057126130715500226615934440122890625000000000000000000000000000000000000000000000000000000000000000) : ℝ) * (0.02353049741019411756 : ℝ) ≤ ((-311567222587641254683578278463166375636155924225230039167871200232236076302870961894098123654667957538397/1247057126130715500226615934440122890625000000000000000000000000000000000000000000000000000000000000000) : ℝ) * log (43/42) := mul_le_mul_of_nonpos_left (by linarith [hX]) hneg
  have s2 : ((-311567222587641254683578278463166375636155924225230039167871200232236076302870961894098123654667957538397/1247057126130715500226615934440122890625000000000000000000000000000000000000000000000000000000000000000) : ℝ) * log (43/42) ≤ (log (2719/1000) - (369955382254494032447307157273664993124114313789686078416293221441/378356013203125000000000000000000000000000000000000000000000000000000000000000 : ℝ) - (16535463860884334539436343353/65919773050426863715958340 : ℝ)) * log (43/42) := mul_le_mul_of_nonneg_right h3 (le_of_lt hX0)
  have h4 := le_trans s1 s2
  have key : (0.004705988861 : ℝ) ≤ (1/5) * (((-311567222587641254683578278463166375636155924225230039167871200232236076302870961894098123654667957538397/1247057126130715500226615934440122890625000000000000000000000000000000000000000000000000000000000000000) : ℝ) * (588262435254852939/25000000000000000000 : ℝ) - ((-4559616132897933094401017032702/772497340434689809171386796875) : ℝ)) := by norm_num
  linarith [hmain, h4, key]

/-- Bounds for `∫ t in (153/100 : ℝ)..(8/5 : ℝ), (5 * (227/50 - t))⁻¹ * log (4086/625 - 61/25 * t)` by the logarithm series at the midpoint. -/
private theorem in31_hi :
    (∫ t in (153/100 : ℝ)..(8/5 : ℝ), (5 * (227/50 - t))⁻¹ * log (4086/625 - 61/25 * t)) ≤ (0.004705988862 : ℝ) := by
  have hxr : ∀ t ∈ uIcc (147/50 : ℝ) (301/100 : ℝ), |(61/25 : ℝ) * ((119/40 : ℝ) - t) / (((-227/50) : ℝ) + (61/25 : ℝ) * (119/40 : ℝ))| ≤ (157043031/5000000000 : ℝ) := by
    intro t ht
    rw [uIcc_of_le (by norm_num)] at ht
    rw [abs_div, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < ((-227/50) : ℝ) + (61/25 : ℝ) * (119/40 : ℝ)), (by norm_num : |(61/25 : ℝ)| = (61/25 : ℝ))]
    rw [div_le_iff₀ (by norm_num : (0:ℝ) < ((-227/50) : ℝ) + (61/25 : ℝ) * (119/40 : ℝ))]
    have habs : |119/40 - t| ≤ (301/100 - 147/50) / 2 := by
      rw [abs_le]
      constructor <;> linarith [ht.1, ht.2]
    nlinarith [habs, abs_nonneg (119/40 - t)]
  have hmain := (log_affine_div_bounds (al := ((-227/50) : ℝ)) (be := (61/25 : ℝ)) (a := (147/50 : ℝ)) (b := (301/100 : ℝ)) (c := (119/40 : ℝ)) (r := (157043031/5000000000 : ℝ)) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hxr 7).2
  have heq : (∫ t in (153/100 : ℝ)..(8/5 : ℝ), (5 * (227/50 - t))⁻¹ * log (4086/625 - 61/25 * t)) = (1/5) * ∫ t in (153/100 : ℝ)..(8/5 : ℝ), log (4086/625 - 61/25 * t) / (227/50 - t) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr (fun t ht => ?_)
    rw [Set.uIcc_of_le (by norm_num)] at ht
    have ht0 : (227/50 : ℝ) - t ≠ 0 := by linarith [ht.2]
    field_simp
  rw [heq]
  have hsub : (∫ t in (153/100 : ℝ)..(8/5 : ℝ), log (4086/625 - 61/25 * t) / (227/50 - t)) = ∫ t in (147/50 : ℝ)..(301/100 : ℝ), log (((-227/50) + (61/25) * t)) / t := by
    have h1 : (∫ t in (153/100 : ℝ)..(8/5 : ℝ), log (4086/625 - 61/25 * t) / (227/50 - t)) = ∫ t in (153/100 : ℝ)..(8/5 : ℝ), log ((4086/625 : ℝ) + ((-61/25) : ℝ) * t) / (227/50 - t) := by
      refine intervalIntegral.integral_congr (fun x _ => ?_)
      have hx : (4086/625 - 61/25 * x) = (4086/625 : ℝ) + ((-61/25) : ℝ) * x := by ring
      rw [hx]
    rw [h1, shift_gen (al := (4086/625 : ℝ)) (be := ((-61/25) : ℝ)) (al2 := ((-227/50) : ℝ)) (be2 := (61/25 : ℝ)) (p := (153/100 : ℝ)) (q := (8/5 : ℝ)) (by intro x; ring)]
    rw [show (227/50 : ℝ) - (8/5 : ℝ) = (147/50 : ℝ) by norm_num, show (227/50 : ℝ) - (153/100 : ℝ) = (301/100 : ℝ) by norm_num]
    try
      refine intervalIntegral.integral_congr (fun x _ => ?_)
      congr 1
      ring
  rw [hsub]
  have hv : log (((-227/50) : ℝ) + (61/25 : ℝ) * (119/40 : ℝ)) = log (2719/1000) := by
    congr 1
    norm_num
  have hr : ((301/100 : ℝ) / (147/50 : ℝ)) = (43/42 : ℝ) := by norm_num
  rw [hv, hr] at hmain
  simp only [integral_sub_pow_div (a := (147/50 : ℝ)) (b := (301/100 : ℝ)) (c := (119/40 : ℝ)) (by norm_num) (by norm_num)] at hmain
  simp only [Finset.sum_range_succ] at hmain
  norm_num [Nat.choose] at hmain
  have hY := (lg34).2
  have hX := (lg36).1
  have hX0 : (0:ℝ) < log (43/42) := by
    have h := (lg36).1
    linarith
  have h3 : (log (2719/1000) + (369955382254494032447307157273664993124114313789686078416293221441/378356013203125000000000000000000000000000000000000000000000000000000000000000 : ℝ) - (16535463860884334539436343353/65919773050426863715958340 : ℝ)) ≤ ((-311567222587638815946082107875455997104620629444588195248535049767763923697129038105901876345332042461603/1247057126130715500226615934440122890625000000000000000000000000000000000000000000000000000000000000000) : ℝ) := by linarith
  have hneg : ((-311567222587638815946082107875455997104620629444588195248535049767763923697129038105901876345332042461603/1247057126130715500226615934440122890625000000000000000000000000000000000000000000000000000000000000000) : ℝ) ≤ 0 := by norm_num
  have s1 : (log (2719/1000) + (369955382254494032447307157273664993124114313789686078416293221441/378356013203125000000000000000000000000000000000000000000000000000000000000000 : ℝ) - (16535463860884334539436343353/65919773050426863715958340 : ℝ)) * log (43/42) ≤ ((-311567222587638815946082107875455997104620629444588195248535049767763923697129038105901876345332042461603/1247057126130715500226615934440122890625000000000000000000000000000000000000000000000000000000000000000) : ℝ) * log (43/42) := mul_le_mul_of_nonneg_right h3 (le_of_lt hX0)
  have s2 : ((-311567222587638815946082107875455997104620629444588195248535049767763923697129038105901876345332042461603/1247057126130715500226615934440122890625000000000000000000000000000000000000000000000000000000000000000) : ℝ) * log (43/42) ≤ ((-311567222587638815946082107875455997104620629444588195248535049767763923697129038105901876345332042461603/1247057126130715500226615934440122890625000000000000000000000000000000000000000000000000000000000000000) : ℝ) * (0.02353049741019411755 : ℝ) := by
    exact mul_le_mul_of_nonpos_left (by linarith [hX]) hneg
  have h4 := le_trans s1 s2
  have key : (1/5) * (((-311567222587638815946082107875455997104620629444588195248535049767763923697129038105901876345332042461603/1247057126130715500226615934440122890625000000000000000000000000000000000000000000000000000000000000000) : ℝ) * (470609948203882351/20000000000000000000 : ℝ) - ((-4559616132897933094401017032702/772497340434689809171386796875) : ℝ)) ≤ (0.004705988862 : ℝ) := by norm_num
  linarith [hmain, h4, key]

/-- Bounds for `∫ t in (153/100 : ℝ)..(8/5 : ℝ), (5 * (227/50 - t))⁻¹ * log (4313/500 - 29/10 * t)` by the logarithm series at the midpoint. -/
private theorem in32_lo :
    (0.006624933181 : ℝ) ≤ ∫ t in (153/100 : ℝ)..(8/5 : ℝ), (5 * (227/50 - t))⁻¹ * log (4313/500 - 29/10 * t) := by
  have hxr : ∀ t ∈ uIcc (147/50 : ℝ) (301/100 : ℝ), |(29/10 : ℝ) * ((119/40 : ℝ) - t) / (((-227/50) : ℝ) + (29/10 : ℝ) * (119/40 : ℝ))| ≤ (248318043/10000000000 : ℝ) := by
    intro t ht
    rw [uIcc_of_le (by norm_num)] at ht
    rw [abs_div, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < ((-227/50) : ℝ) + (29/10 : ℝ) * (119/40 : ℝ)), (by norm_num : |(29/10 : ℝ)| = (29/10 : ℝ))]
    rw [div_le_iff₀ (by norm_num : (0:ℝ) < ((-227/50) : ℝ) + (29/10 : ℝ) * (119/40 : ℝ))]
    have habs : |119/40 - t| ≤ (301/100 - 147/50) / 2 := by
      rw [abs_le]
      constructor <;> linarith [ht.1, ht.2]
    nlinarith [habs, abs_nonneg (119/40 - t)]
  have hmain := (log_affine_div_bounds (al := ((-227/50) : ℝ)) (be := (29/10 : ℝ)) (a := (147/50 : ℝ)) (b := (301/100 : ℝ)) (c := (119/40 : ℝ)) (r := (248318043/10000000000 : ℝ)) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hxr 7).1
  have heq : (∫ t in (153/100 : ℝ)..(8/5 : ℝ), (5 * (227/50 - t))⁻¹ * log (4313/500 - 29/10 * t)) = (1/5) * ∫ t in (153/100 : ℝ)..(8/5 : ℝ), log (4313/500 - 29/10 * t) / (227/50 - t) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr (fun t ht => ?_)
    rw [Set.uIcc_of_le (by norm_num)] at ht
    have ht0 : (227/50 : ℝ) - t ≠ 0 := by linarith [ht.2]
    field_simp
  rw [heq]
  have hsub : (∫ t in (153/100 : ℝ)..(8/5 : ℝ), log (4313/500 - 29/10 * t) / (227/50 - t)) = ∫ t in (147/50 : ℝ)..(301/100 : ℝ), log (((-227/50) + (29/10) * t)) / t := by
    have h1 : (∫ t in (153/100 : ℝ)..(8/5 : ℝ), log (4313/500 - 29/10 * t) / (227/50 - t)) = ∫ t in (153/100 : ℝ)..(8/5 : ℝ), log ((4313/500 : ℝ) + ((-29/10) : ℝ) * t) / (227/50 - t) := by
      refine intervalIntegral.integral_congr (fun x _ => ?_)
      have hx : (4313/500 - 29/10 * x) = (4313/500 : ℝ) + ((-29/10) : ℝ) * x := by ring
      rw [hx]
    rw [h1, shift_gen (al := (4313/500 : ℝ)) (be := ((-29/10) : ℝ)) (al2 := ((-227/50) : ℝ)) (be2 := (29/10 : ℝ)) (p := (153/100 : ℝ)) (q := (8/5 : ℝ)) (by intro x; ring)]
    rw [show (227/50 : ℝ) - (8/5 : ℝ) = (147/50 : ℝ) by norm_num, show (227/50 : ℝ) - (153/100 : ℝ) = (301/100 : ℝ) by norm_num]
    try
      refine intervalIntegral.integral_congr (fun x _ => ?_)
      congr 1
      ring
  rw [hsub]
  have hv : log (((-227/50) : ℝ) + (29/10 : ℝ) * (119/40 : ℝ)) = log (327/80) := by
    congr 1
    norm_num
  have hr : ((301/100 : ℝ) / (147/50 : ℝ)) = (43/42 : ℝ) := by norm_num
  rw [hv, hr] at hmain
  simp only [integral_sub_pow_div (a := (147/50 : ℝ)) (b := (301/100 : ℝ)) (c := (119/40 : ℝ)) (by norm_num) (by norm_num)] at hmain
  simp only [Finset.sum_range_succ] at hmain
  norm_num [Nat.choose] at hmain
  have hY := (lg35).1
  have hX := (lg36).2
  have hX0 : (0:ℝ) < log (43/42) := by
    have h := (lg36).1
    linarith
  have h3 : ((-2370541552397444716978056770879781218906030416205298010392917792699767741989876427208765966204626903/38986459515103112383710115710000000000000000000000000000000000000000000000000000000000000000000000) : ℝ) ≤ (log (327/80) - (14456601683488757608915662161758951835832181525747967677621272485601/97516819570000000000000000000000000000000000000000000000000000000000000000000000 : ℝ) - (7772479362093313058851667/124935048663315657187500 : ℝ)) := by linarith
  have hneg : ((-2370541552397444716978056770879781218906030416205298010392917792699767741989876427208765966204626903/38986459515103112383710115710000000000000000000000000000000000000000000000000000000000000000000000) : ℝ) ≤ 0 := by norm_num
  have s1 : ((-2370541552397444716978056770879781218906030416205298010392917792699767741989876427208765966204626903/38986459515103112383710115710000000000000000000000000000000000000000000000000000000000000000000000) : ℝ) * (0.02353049741019411756 : ℝ) ≤ ((-2370541552397444716978056770879781218906030416205298010392917792699767741989876427208765966204626903/38986459515103112383710115710000000000000000000000000000000000000000000000000000000000000000000000) : ℝ) * log (43/42) := mul_le_mul_of_nonpos_left (by linarith [hX]) hneg
  have s2 : ((-2370541552397444716978056770879781218906030416205298010392917792699767741989876427208765966204626903/38986459515103112383710115710000000000000000000000000000000000000000000000000000000000000000000000) : ℝ) * log (43/42) ≤ (log (327/80) - (14456601683488757608915662161758951835832181525747967677621272485601/97516819570000000000000000000000000000000000000000000000000000000000000000000000 : ℝ) - (7772479362093313058851667/124935048663315657187500 : ℝ)) * log (43/42) := mul_le_mul_of_nonneg_right h3 (le_of_lt hX0)
  have h4 := le_trans s1 s2
  have key : (0.006624933181 : ℝ) ≤ (1/5) * (((-2370541552397444716978056770879781218906030416205298010392917792699767741989876427208765966204626903/38986459515103112383710115710000000000000000000000000000000000000000000000000000000000000000000000) : ℝ) * (588262435254852939/25000000000000000000 : ℝ) - ((-10716194354981452026417378098/7320413007616151788330078125) : ℝ)) := by norm_num
  linarith [hmain, h4, key]

/-- Bounds for `∫ t in (153/100 : ℝ)..(8/5 : ℝ), (5 * (227/50 - t))⁻¹ * log (4313/500 - 29/10 * t)` by the logarithm series at the midpoint. -/
private theorem in32_hi :
    (∫ t in (153/100 : ℝ)..(8/5 : ℝ), (5 * (227/50 - t))⁻¹ * log (4313/500 - 29/10 * t)) ≤ (0.006624933182 : ℝ) := by
  have hxr : ∀ t ∈ uIcc (147/50 : ℝ) (301/100 : ℝ), |(29/10 : ℝ) * ((119/40 : ℝ) - t) / (((-227/50) : ℝ) + (29/10 : ℝ) * (119/40 : ℝ))| ≤ (248318043/10000000000 : ℝ) := by
    intro t ht
    rw [uIcc_of_le (by norm_num)] at ht
    rw [abs_div, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < ((-227/50) : ℝ) + (29/10 : ℝ) * (119/40 : ℝ)), (by norm_num : |(29/10 : ℝ)| = (29/10 : ℝ))]
    rw [div_le_iff₀ (by norm_num : (0:ℝ) < ((-227/50) : ℝ) + (29/10 : ℝ) * (119/40 : ℝ))]
    have habs : |119/40 - t| ≤ (301/100 - 147/50) / 2 := by
      rw [abs_le]
      constructor <;> linarith [ht.1, ht.2]
    nlinarith [habs, abs_nonneg (119/40 - t)]
  have hmain := (log_affine_div_bounds (al := ((-227/50) : ℝ)) (be := (29/10 : ℝ)) (a := (147/50 : ℝ)) (b := (301/100 : ℝ)) (c := (119/40 : ℝ)) (r := (248318043/10000000000 : ℝ)) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hxr 7).2
  have heq : (∫ t in (153/100 : ℝ)..(8/5 : ℝ), (5 * (227/50 - t))⁻¹ * log (4313/500 - 29/10 * t)) = (1/5) * ∫ t in (153/100 : ℝ)..(8/5 : ℝ), log (4313/500 - 29/10 * t) / (227/50 - t) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr (fun t ht => ?_)
    rw [Set.uIcc_of_le (by norm_num)] at ht
    have ht0 : (227/50 : ℝ) - t ≠ 0 := by linarith [ht.2]
    field_simp
  rw [heq]
  have hsub : (∫ t in (153/100 : ℝ)..(8/5 : ℝ), log (4313/500 - 29/10 * t) / (227/50 - t)) = ∫ t in (147/50 : ℝ)..(301/100 : ℝ), log (((-227/50) + (29/10) * t)) / t := by
    have h1 : (∫ t in (153/100 : ℝ)..(8/5 : ℝ), log (4313/500 - 29/10 * t) / (227/50 - t)) = ∫ t in (153/100 : ℝ)..(8/5 : ℝ), log ((4313/500 : ℝ) + ((-29/10) : ℝ) * t) / (227/50 - t) := by
      refine intervalIntegral.integral_congr (fun x _ => ?_)
      have hx : (4313/500 - 29/10 * x) = (4313/500 : ℝ) + ((-29/10) : ℝ) * x := by ring
      rw [hx]
    rw [h1, shift_gen (al := (4313/500 : ℝ)) (be := ((-29/10) : ℝ)) (al2 := ((-227/50) : ℝ)) (be2 := (29/10 : ℝ)) (p := (153/100 : ℝ)) (q := (8/5 : ℝ)) (by intro x; ring)]
    rw [show (227/50 : ℝ) - (8/5 : ℝ) = (147/50 : ℝ) by norm_num, show (227/50 : ℝ) - (153/100 : ℝ) = (301/100 : ℝ) by norm_num]
    try
      refine intervalIntegral.integral_congr (fun x _ => ?_)
      congr 1
      ring
  rw [hsub]
  have hv : log (((-227/50) : ℝ) + (29/10 : ℝ) * (119/40 : ℝ)) = log (327/80) := by
    congr 1
    norm_num
  have hr : ((301/100 : ℝ) / (147/50 : ℝ)) = (43/42 : ℝ) := by norm_num
  rw [hv, hr] at hmain
  simp only [integral_sub_pow_div (a := (147/50 : ℝ)) (b := (301/100 : ℝ)) (c := (119/40 : ℝ)) (by norm_num) (by norm_num)] at hmain
  simp only [Finset.sum_range_succ] at hmain
  norm_num [Nat.choose] at hmain
  have hY := (lg35).2
  have hX := (lg36).1
  have hX0 : (0:ℝ) < log (43/42) := by
    have h := (lg36).1
    linarith
  have h3 : (log (327/80) + (14456601683488757608915662161758951835832181525747967677621272485601/97516819570000000000000000000000000000000000000000000000000000000000000000000000 : ℝ) - (7772479362093313058851667/124935048663315657187500 : ℝ)) ≤ ((-2370541552397433157705763976115121634133545270747601989607082207300232258010123572791234033795373097/38986459515103112383710115710000000000000000000000000000000000000000000000000000000000000000000000) : ℝ) := by linarith
  have hneg : ((-2370541552397433157705763976115121634133545270747601989607082207300232258010123572791234033795373097/38986459515103112383710115710000000000000000000000000000000000000000000000000000000000000000000000) : ℝ) ≤ 0 := by norm_num
  have s1 : (log (327/80) + (14456601683488757608915662161758951835832181525747967677621272485601/97516819570000000000000000000000000000000000000000000000000000000000000000000000 : ℝ) - (7772479362093313058851667/124935048663315657187500 : ℝ)) * log (43/42) ≤ ((-2370541552397433157705763976115121634133545270747601989607082207300232258010123572791234033795373097/38986459515103112383710115710000000000000000000000000000000000000000000000000000000000000000000000) : ℝ) * log (43/42) := mul_le_mul_of_nonneg_right h3 (le_of_lt hX0)
  have s2 : ((-2370541552397433157705763976115121634133545270747601989607082207300232258010123572791234033795373097/38986459515103112383710115710000000000000000000000000000000000000000000000000000000000000000000000) : ℝ) * log (43/42) ≤ ((-2370541552397433157705763976115121634133545270747601989607082207300232258010123572791234033795373097/38986459515103112383710115710000000000000000000000000000000000000000000000000000000000000000000000) : ℝ) * (0.02353049741019411755 : ℝ) := by
    exact mul_le_mul_of_nonpos_left (by linarith [hX]) hneg
  have h4 := le_trans s1 s2
  have key : (1/5) * (((-2370541552397433157705763976115121634133545270747601989607082207300232258010123572791234033795373097/38986459515103112383710115710000000000000000000000000000000000000000000000000000000000000000000000) : ℝ) * (470609948203882351/20000000000000000000 : ℝ) - ((-10716194354981452026417378098/7320413007616151788330078125) : ℝ)) ≤ (0.006624933182 : ℝ) := by norm_num
  linarith [hmain, h4, key]

/-- Bounds for `∫ t in (8/5 : ℝ)..(2561/1525 : ℝ), (5 * t)⁻¹ * log (1 + t)` by the logarithm series at the midpoint. -/
private theorem in33_lo :
    (0.009394354553 : ℝ) ≤ ∫ t in (8/5 : ℝ)..(2561/1525 : ℝ), (5 * t)⁻¹ * log (1 + t) := by
  have hxr : ∀ t ∈ uIcc (8/5 : ℝ) (2561/1525 : ℝ), |(1 : ℝ) * ((5001/3050 : ℝ) - t) / ((1 : ℝ) + (1 : ℝ) * (5001/3050 : ℝ))| ≤ (15029189/1000000000 : ℝ) := by
    intro t ht
    rw [uIcc_of_le (by norm_num)] at ht
    rw [abs_div, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < (1 : ℝ) + (1 : ℝ) * (5001/3050 : ℝ)), (by norm_num : |(1 : ℝ)| = (1 : ℝ))]
    rw [div_le_iff₀ (by norm_num : (0:ℝ) < (1 : ℝ) + (1 : ℝ) * (5001/3050 : ℝ))]
    have habs : |5001/3050 - t| ≤ (2561/1525 - 8/5) / 2 := by
      rw [abs_le]
      constructor <;> linarith [ht.1, ht.2]
    nlinarith [habs, abs_nonneg (5001/3050 - t)]
  have hmain := (log_affine_div_bounds (al := (1 : ℝ)) (be := (1 : ℝ)) (a := (8/5 : ℝ)) (b := (2561/1525 : ℝ)) (c := (5001/3050 : ℝ)) (r := (15029189/1000000000 : ℝ)) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hxr 6).1
  have hconv : (∫ t in (8/5 : ℝ)..(2561/1525 : ℝ), log ((1 : ℝ) + (1 : ℝ) * t) / t) = ∫ t in (8/5 : ℝ)..(2561/1525 : ℝ), log (1 + t) / t := by
    refine intervalIntegral.integral_congr (fun x _ => ?_)
    have hx : (1 : ℝ) + (1 : ℝ) * x = 1 + x := by ring
    rw [hx]
  rw [hconv] at hmain
  have heq : (∫ t in (8/5 : ℝ)..(2561/1525 : ℝ), (5 * t)⁻¹ * log (1 + t)) = (1/5) * ∫ t in (8/5 : ℝ)..(2561/1525 : ℝ), log (1 + t) / t := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr (fun t ht => ?_)
    rw [Set.uIcc_of_le (by norm_num)] at ht
    have ht0 : t ≠ 0 := by linarith [ht.1]
    field_simp
  rw [heq]
  have hv : log ((1 : ℝ) + (1 : ℝ) * (5001/3050 : ℝ)) = log (8051/3050) := by
    congr 1
    norm_num
  have hr : ((2561/1525 : ℝ) / (8/5 : ℝ)) = (2561/2440 : ℝ) := by norm_num
  rw [hv, hr] at hmain
  simp only [integral_sub_pow_div (a := (8/5 : ℝ)) (b := (2561/1525 : ℝ)) (c := (5001/3050 : ℝ)) (by norm_num) (by norm_num)] at hmain
  simp only [Finset.sum_range_succ] at hmain
  norm_num [Nat.choose] at hmain
  have hY := (lg38).1
  have hX := (lg39).1
  have hX0 : (0:ℝ) < log (2561/2440) := by
    have h := (lg39).1
    linarith
  have h3 : (3054322225524415532182783600794039612537235872522546258947169381865595241456448160571/268239246518998268658658031304611000000000000000000000000000000000000000000000000000000 : ℝ) ≤ (log (8051/3050) - (173200372523570322122313256656427326259084255141229/984970811000000000000000000000000000000000000000000000000000000 : ℝ) - (5224791734701508230713249/5446643565948235366716020 : ℝ)) := by linarith
  have hAp : (0:ℝ) < (3054322225524415532182783600794039612537235872522546258947169381865595241456448160571/268239246518998268658658031304611000000000000000000000000000000000000000000000000000000 : ℝ) := by norm_num
  have hBp : (0:ℝ) < (log (8051/3050) - (173200372523570322122313256656427326259084255141229/984970811000000000000000000000000000000000000000000000000000000 : ℝ) - (5224791734701508230713249/5446643565948235366716020 : ℝ)) := by linarith [h3, hAp]
  have h4 : (3054322225524415532182783600794039612537235872522546258947169381865595241456448160571/268239246518998268658658031304611000000000000000000000000000000000000000000000000000000 : ℝ) * (0.04839976791227769122 : ℝ) ≤ (log (8051/3050) - (173200372523570322122313256656427326259084255141229/984970811000000000000000000000000000000000000000000000000000000 : ℝ) - (5224791734701508230713249/5446643565948235366716020 : ℝ)) * log (2561/2440) := mul_le_mul h3 hX (by norm_num) (le_of_lt hBp)
  have key : (0.009394354553 : ℝ) ≤ (1/5) * ((3054322225524415532182783600794039612537235872522546258947169381865595241456448160571/268239246518998268658658031304611000000000000000000000000000000000000000000000000000000 : ℝ) * (2419988395613884561/50000000000000000000 : ℝ) - ((-2844414239870662730701078/61274740116917647875555225) : ℝ)) := by norm_num
  linarith [hmain, h4, key]

/-- Bounds for `∫ t in (8/5 : ℝ)..(2561/1525 : ℝ), (5 * t)⁻¹ * log (1 + t)` by the logarithm series at the midpoint. -/
private theorem in33_hi :
    (∫ t in (8/5 : ℝ)..(2561/1525 : ℝ), (5 * t)⁻¹ * log (1 + t)) ≤ (0.009394354554 : ℝ) := by
  have hxr : ∀ t ∈ uIcc (8/5 : ℝ) (2561/1525 : ℝ), |(1 : ℝ) * ((5001/3050 : ℝ) - t) / ((1 : ℝ) + (1 : ℝ) * (5001/3050 : ℝ))| ≤ (15029189/1000000000 : ℝ) := by
    intro t ht
    rw [uIcc_of_le (by norm_num)] at ht
    rw [abs_div, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < (1 : ℝ) + (1 : ℝ) * (5001/3050 : ℝ)), (by norm_num : |(1 : ℝ)| = (1 : ℝ))]
    rw [div_le_iff₀ (by norm_num : (0:ℝ) < (1 : ℝ) + (1 : ℝ) * (5001/3050 : ℝ))]
    have habs : |5001/3050 - t| ≤ (2561/1525 - 8/5) / 2 := by
      rw [abs_le]
      constructor <;> linarith [ht.1, ht.2]
    nlinarith [habs, abs_nonneg (5001/3050 - t)]
  have hmain := (log_affine_div_bounds (al := (1 : ℝ)) (be := (1 : ℝ)) (a := (8/5 : ℝ)) (b := (2561/1525 : ℝ)) (c := (5001/3050 : ℝ)) (r := (15029189/1000000000 : ℝ)) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hxr 6).2
  have hconv : (∫ t in (8/5 : ℝ)..(2561/1525 : ℝ), log ((1 : ℝ) + (1 : ℝ) * t) / t) = ∫ t in (8/5 : ℝ)..(2561/1525 : ℝ), log (1 + t) / t := by
    refine intervalIntegral.integral_congr (fun x _ => ?_)
    have hx : (1 : ℝ) + (1 : ℝ) * x = 1 + x := by ring
    rw [hx]
  rw [hconv] at hmain
  have heq : (∫ t in (8/5 : ℝ)..(2561/1525 : ℝ), (5 * t)⁻¹ * log (1 + t)) = (1/5) * ∫ t in (8/5 : ℝ)..(2561/1525 : ℝ), log (1 + t) / t := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr (fun t ht => ?_)
    rw [Set.uIcc_of_le (by norm_num)] at ht
    have ht0 : t ≠ 0 := by linarith [ht.1]
    field_simp
  rw [heq]
  have hv : log ((1 : ℝ) + (1 : ℝ) * (5001/3050 : ℝ)) = log (8051/3050) := by
    congr 1
    norm_num
  have hr : ((2561/1525 : ℝ) / (8/5 : ℝ)) = (2561/2440 : ℝ) := by norm_num
  rw [hv, hr] at hmain
  simp only [integral_sub_pow_div (a := (8/5 : ℝ)) (b := (2561/1525 : ℝ)) (c := (5001/3050 : ℝ)) (by norm_num) (by norm_num)] at hmain
  simp only [Finset.sum_range_succ] at hmain
  norm_num [Nat.choose] at hmain
  have hY := (lg38).2
  have hX := (lg39).2
  have hX0 : (0:ℝ) < log (2561/2440) := by
    have h := (lg39).1
    linarith
  have h3 : (log (8051/3050) + (173200372523570322122313256656427326259084255141229/984970811000000000000000000000000000000000000000000000000000000 : ℝ) - (5224791734701508230713249/5446643565948235366716020 : ℝ)) ≤ (3054322225618751604327710248440793661227880159788403741052830618134404758543551839429/268239246518998268658658031304611000000000000000000000000000000000000000000000000000000 : ℝ) := by linarith
  have hBp : (0:ℝ) < (3054322225618751604327710248440793661227880159788403741052830618134404758543551839429/268239246518998268658658031304611000000000000000000000000000000000000000000000000000000 : ℝ) := by norm_num
  have s1 : (log (8051/3050) + (173200372523570322122313256656427326259084255141229/984970811000000000000000000000000000000000000000000000000000000 : ℝ) - (5224791734701508230713249/5446643565948235366716020 : ℝ)) * log (2561/2440) ≤ (3054322225618751604327710248440793661227880159788403741052830618134404758543551839429/268239246518998268658658031304611000000000000000000000000000000000000000000000000000000 : ℝ) * log (2561/2440) := mul_le_mul_of_nonneg_right h3 (le_of_lt hX0)
  have s2 : (3054322225618751604327710248440793661227880159788403741052830618134404758543551839429/268239246518998268658658031304611000000000000000000000000000000000000000000000000000000 : ℝ) * log (2561/2440) ≤ (3054322225618751604327710248440793661227880159788403741052830618134404758543551839429/268239246518998268658658031304611000000000000000000000000000000000000000000000000000000 : ℝ) * (0.04839976791227769123 : ℝ) := mul_le_mul_of_nonneg_left (by linarith [hX]) (le_of_lt hBp)
  have h4 := le_trans s1 s2
  have key : (1/5) * ((3054322225618751604327710248440793661227880159788403741052830618134404758543551839429/268239246518998268658658031304611000000000000000000000000000000000000000000000000000000 : ℝ) * (4839976791227769123/100000000000000000000 : ℝ) - ((-2844414239870662730701078/61274740116917647875555225) : ℝ)) ≤ (0.009394354554 : ℝ) := by norm_num
  linarith [hmain, h4, key]

/-- Bounds for `∫ t in (8/5 : ℝ)..(2561/1525 : ℝ), (5 * t)⁻¹ * log (177/50 - t)` by the logarithm series at the midpoint. -/
private theorem in34_lo :
    (0.006215712954 : ℝ) ≤ ∫ t in (8/5 : ℝ)..(2561/1525 : ℝ), (5 * t)⁻¹ * log (177/50 - t) := by
  have hxr : ∀ t ∈ uIcc (8/5 : ℝ) (2561/1525 : ℝ), |((-1) : ℝ) * ((5001/3050 : ℝ) - t) / ((177/50 : ℝ) + ((-1) : ℝ) * (5001/3050 : ℝ))| ≤ (104382333/5000000000 : ℝ) := by
    intro t ht
    rw [uIcc_of_le (by norm_num)] at ht
    rw [abs_div, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < (177/50 : ℝ) + ((-1) : ℝ) * (5001/3050 : ℝ)), (by norm_num : |((-1) : ℝ)| = (1 : ℝ))]
    rw [div_le_iff₀ (by norm_num : (0:ℝ) < (177/50 : ℝ) + ((-1) : ℝ) * (5001/3050 : ℝ))]
    have habs : |5001/3050 - t| ≤ (2561/1525 - 8/5) / 2 := by
      rw [abs_le]
      constructor <;> linarith [ht.1, ht.2]
    nlinarith [habs, abs_nonneg (5001/3050 - t)]
  have hmain := (log_affine_div_bounds (al := (177/50 : ℝ)) (be := ((-1) : ℝ)) (a := (8/5 : ℝ)) (b := (2561/1525 : ℝ)) (c := (5001/3050 : ℝ)) (r := (104382333/5000000000 : ℝ)) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hxr 6).1
  have hconv : (∫ t in (8/5 : ℝ)..(2561/1525 : ℝ), log ((177/50 : ℝ) + ((-1) : ℝ) * t) / t) = ∫ t in (8/5 : ℝ)..(2561/1525 : ℝ), log (177/50 - t) / t := by
    refine intervalIntegral.integral_congr (fun x _ => ?_)
    have hx : (177/50 : ℝ) + ((-1) : ℝ) * x = 177/50 - x := by ring
    rw [hx]
  rw [hconv] at hmain
  have heq : (∫ t in (8/5 : ℝ)..(2561/1525 : ℝ), (5 * t)⁻¹ * log (177/50 - t)) = (1/5) * ∫ t in (8/5 : ℝ)..(2561/1525 : ℝ), log (177/50 - t) / t := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr (fun t ht => ?_)
    rw [Set.uIcc_of_le (by norm_num)] at ht
    have ht0 : t ≠ 0 := by linarith [ht.1]
    field_simp
  rw [heq]
  have hv : log ((177/50 : ℝ) + ((-1) : ℝ) * (5001/3050 : ℝ)) = log (2898/1525) := by
    congr 1
    norm_num
  have hr : ((2561/1525 : ℝ) / (8/5 : ℝ)) = (2561/2440 : ℝ) := by norm_num
  rw [hv, hr] at hmain
  simp only [integral_sub_pow_div (a := (8/5 : ℝ)) (b := (2561/1525 : ℝ)) (c := (5001/3050 : ℝ)) (by norm_num) (by norm_num)] at hmain
  simp only [Finset.sum_range_succ] at hmain
  norm_num [Nat.choose] at hmain
  have hY := (lg40).1
  have hX := (lg39).1
  have hX0 : (0:ℝ) < log (2561/2440) := by
    have h := (lg39).1
    linarith
  have h3 : (3598460383182626716748474715358243607728472146460293584295015300977044154811147435961/2913610936486852661494899515625000000000000000000000000000000000000000000000000000000 : ℝ) ≤ (log (2898/1525) - (135017168308140143809762466497023396715053188315679653877/76494026046875000000000000000000000000000000000000000000000000000000 : ℝ) - ((-925203453881858792419/1560141492426739998720) : ℝ)) := by linarith
  have hAp : (0:ℝ) < (3598460383182626716748474715358243607728472146460293584295015300977044154811147435961/2913610936486852661494899515625000000000000000000000000000000000000000000000000000000 : ℝ) := by norm_num
  have hBp : (0:ℝ) < (log (2898/1525) - (135017168308140143809762466497023396715053188315679653877/76494026046875000000000000000000000000000000000000000000000000000000 : ℝ) - ((-925203453881858792419/1560141492426739998720) : ℝ)) := by linarith [h3, hAp]
  have h4 : (3598460383182626716748474715358243607728472146460293584295015300977044154811147435961/2913610936486852661494899515625000000000000000000000000000000000000000000000000000000 : ℝ) * (0.04839976791227769122 : ℝ) ≤ (log (2898/1525) - (135017168308140143809762466497023396715053188315679653877/76494026046875000000000000000000000000000000000000000000000000000000 : ℝ) - ((-925203453881858792419/1560141492426739998720) : ℝ)) * log (2561/2440) := mul_le_mul h3 hX (by norm_num) (le_of_lt hBp)
  have key : (0.006215712954 : ℝ) ≤ (1/5) * ((3598460383182626716748474715358243607728472146460293584295015300977044154811147435961/2913610936486852661494899515625000000000000000000000000000000000000000000000000000000 : ℝ) * (2419988395613884561/50000000000000000000 : ℝ) - (27199234305287583089837/947785956649244549222400 : ℝ)) := by norm_num
  linarith [hmain, h4, key]

/-- Bounds for `∫ t in (8/5 : ℝ)..(2561/1525 : ℝ), (5 * t)⁻¹ * log (177/50 - t)` by the logarithm series at the midpoint. -/
private theorem in34_hi :
    (∫ t in (8/5 : ℝ)..(2561/1525 : ℝ), (5 * t)⁻¹ * log (177/50 - t)) ≤ (0.006215712955 : ℝ) := by
  have hxr : ∀ t ∈ uIcc (8/5 : ℝ) (2561/1525 : ℝ), |((-1) : ℝ) * ((5001/3050 : ℝ) - t) / ((177/50 : ℝ) + ((-1) : ℝ) * (5001/3050 : ℝ))| ≤ (104382333/5000000000 : ℝ) := by
    intro t ht
    rw [uIcc_of_le (by norm_num)] at ht
    rw [abs_div, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < (177/50 : ℝ) + ((-1) : ℝ) * (5001/3050 : ℝ)), (by norm_num : |((-1) : ℝ)| = (1 : ℝ))]
    rw [div_le_iff₀ (by norm_num : (0:ℝ) < (177/50 : ℝ) + ((-1) : ℝ) * (5001/3050 : ℝ))]
    have habs : |5001/3050 - t| ≤ (2561/1525 - 8/5) / 2 := by
      rw [abs_le]
      constructor <;> linarith [ht.1, ht.2]
    nlinarith [habs, abs_nonneg (5001/3050 - t)]
  have hmain := (log_affine_div_bounds (al := (177/50 : ℝ)) (be := ((-1) : ℝ)) (a := (8/5 : ℝ)) (b := (2561/1525 : ℝ)) (c := (5001/3050 : ℝ)) (r := (104382333/5000000000 : ℝ)) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hxr 6).2
  have hconv : (∫ t in (8/5 : ℝ)..(2561/1525 : ℝ), log ((177/50 : ℝ) + ((-1) : ℝ) * t) / t) = ∫ t in (8/5 : ℝ)..(2561/1525 : ℝ), log (177/50 - t) / t := by
    refine intervalIntegral.integral_congr (fun x _ => ?_)
    have hx : (177/50 : ℝ) + ((-1) : ℝ) * x = 177/50 - x := by ring
    rw [hx]
  rw [hconv] at hmain
  have heq : (∫ t in (8/5 : ℝ)..(2561/1525 : ℝ), (5 * t)⁻¹ * log (177/50 - t)) = (1/5) * ∫ t in (8/5 : ℝ)..(2561/1525 : ℝ), log (177/50 - t) / t := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr (fun t ht => ?_)
    rw [Set.uIcc_of_le (by norm_num)] at ht
    have ht0 : t ≠ 0 := by linarith [ht.1]
    field_simp
  rw [heq]
  have hv : log ((177/50 : ℝ) + ((-1) : ℝ) * (5001/3050 : ℝ)) = log (2898/1525) := by
    congr 1
    norm_num
  have hr : ((2561/1525 : ℝ) / (8/5 : ℝ)) = (2561/2440 : ℝ) := by norm_num
  rw [hv, hr] at hmain
  simp only [integral_sub_pow_div (a := (8/5 : ℝ)) (b := (2561/1525 : ℝ)) (c := (5001/3050 : ℝ)) (by norm_num) (by norm_num)] at hmain
  simp only [Finset.sum_range_succ] at hmain
  norm_num [Nat.choose] at hmain
  have hY := (lg40).2
  have hX := (lg39).2
  have hX0 : (0:ℝ) < log (2561/2440) := by
    have h := (lg39).1
    linarith
  have h3 : (log (2898/1525) + (135017168308140143809762466497023396715053188315679653877/76494026046875000000000000000000000000000000000000000000000000000000 : ℝ) - ((-925203453881858792419/1560141492426739998720) : ℝ)) ≤ (3598460383192912160452781435364686896461645006195956415704984699022955845188852564039/2913610936486852661494899515625000000000000000000000000000000000000000000000000000000 : ℝ) := by linarith
  have hBp : (0:ℝ) < (3598460383192912160452781435364686896461645006195956415704984699022955845188852564039/2913610936486852661494899515625000000000000000000000000000000000000000000000000000000 : ℝ) := by norm_num
  have s1 : (log (2898/1525) + (135017168308140143809762466497023396715053188315679653877/76494026046875000000000000000000000000000000000000000000000000000000 : ℝ) - ((-925203453881858792419/1560141492426739998720) : ℝ)) * log (2561/2440) ≤ (3598460383192912160452781435364686896461645006195956415704984699022955845188852564039/2913610936486852661494899515625000000000000000000000000000000000000000000000000000000 : ℝ) * log (2561/2440) := mul_le_mul_of_nonneg_right h3 (le_of_lt hX0)
  have s2 : (3598460383192912160452781435364686896461645006195956415704984699022955845188852564039/2913610936486852661494899515625000000000000000000000000000000000000000000000000000000 : ℝ) * log (2561/2440) ≤ (3598460383192912160452781435364686896461645006195956415704984699022955845188852564039/2913610936486852661494899515625000000000000000000000000000000000000000000000000000000 : ℝ) * (0.04839976791227769123 : ℝ) := mul_le_mul_of_nonneg_left (by linarith [hX]) (le_of_lt hBp)
  have h4 := le_trans s1 s2
  have key : (1/5) * ((3598460383192912160452781435364686896461645006195956415704984699022955845188852564039/2913610936486852661494899515625000000000000000000000000000000000000000000000000000000 : ℝ) * (4839976791227769123/100000000000000000000 : ℝ) - (27199234305287583089837/947785956649244549222400 : ℝ)) ≤ (0.006215712955 : ℝ) := by norm_num
  linarith [hmain, h4, key]

/-- Bounds for `∫ t in (8/5 : ℝ)..(2561/1525 : ℝ), (5 * t)⁻¹ * log (57431/5000 - 353/100 * t)` by the logarithm series at the midpoint. -/
private theorem in35_lo :
    (0.016845446484 : ℝ) ≤ ∫ t in (8/5 : ℝ)..(2561/1525 : ℝ), (5 * t)⁻¹ * log (57431/5000 - 353/100 * t) := by
  have hxr : ∀ t ∈ uIcc (8/5 : ℝ) (2561/1525 : ℝ), |((-353/100) : ℝ) * ((5001/3050 : ℝ) - t) / ((57431/5000 : ℝ) + ((-353/100) : ℝ) * (5001/3050 : ℝ))| ≤ (122884131/5000000000 : ℝ) := by
    intro t ht
    rw [uIcc_of_le (by norm_num)] at ht
    rw [abs_div, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < (57431/5000 : ℝ) + ((-353/100) : ℝ) * (5001/3050 : ℝ)), (by norm_num : |((-353/100) : ℝ)| = (353/100 : ℝ))]
    rw [div_le_iff₀ (by norm_num : (0:ℝ) < (57431/5000 : ℝ) + ((-353/100) : ℝ) * (5001/3050 : ℝ))]
    have habs : |5001/3050 - t| ≤ (2561/1525 - 8/5) / 2 := by
      rw [abs_le]
      constructor <;> linarith [ht.1, ht.2]
    nlinarith [habs, abs_nonneg (5001/3050 - t)]
  have hmain := (log_affine_div_bounds (al := (57431/5000 : ℝ)) (be := ((-353/100) : ℝ)) (a := (8/5 : ℝ)) (b := (2561/1525 : ℝ)) (c := (5001/3050 : ℝ)) (r := (122884131/5000000000 : ℝ)) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hxr 7).1
  have hconv : (∫ t in (8/5 : ℝ)..(2561/1525 : ℝ), log ((57431/5000 : ℝ) + ((-353/100) : ℝ) * t) / t) = ∫ t in (8/5 : ℝ)..(2561/1525 : ℝ), log (57431/5000 - 353/100 * t) / t := by
    refine intervalIntegral.integral_congr (fun x _ => ?_)
    have hx : (57431/5000 : ℝ) + ((-353/100) : ℝ) * x = 57431/5000 - 353/100 * x := by ring
    rw [hx]
  rw [hconv] at hmain
  have heq : (∫ t in (8/5 : ℝ)..(2561/1525 : ℝ), (5 * t)⁻¹ * log (57431/5000 - 353/100 * t)) = (1/5) * ∫ t in (8/5 : ℝ)..(2561/1525 : ℝ), log (57431/5000 - 353/100 * t) / t := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr (fun t ht => ?_)
    rw [Set.uIcc_of_le (by norm_num)] at ht
    have ht0 : t ≠ 0 := by linarith [ht.1]
    field_simp
  rw [heq]
  have hv : log ((57431/5000 : ℝ) + ((-353/100) : ℝ) * (5001/3050 : ℝ)) = log (868969/152500) := by
    congr 1
    norm_num
  have hr : ((2561/1525 : ℝ) / (8/5 : ℝ)) = (2561/2440 : ℝ) := by norm_num
  rw [hv, hr] at hmain
  simp only [integral_sub_pow_div (a := (8/5 : ℝ)) (b := (2561/1525 : ℝ)) (c := (5001/3050 : ℝ)) (by norm_num) (by norm_num)] at hmain
  simp only [Finset.sum_range_succ] at hmain
  norm_num [Nat.choose] at hmain
  have hY := (lg41).1
  have hX := (lg39).1
  have hX0 : (0:ℝ) < log (2561/2440) := by
    have h := (lg39).1
    linarith
  have h3 : (2510509026312274488190707321831913982842317941010235828941978067733692303373408554360994307762229081119450058341808950257/997886456728805938514760119441588249480223988782561484375000000000000000000000000000000000000000000000000000000000000000 : ℝ) ≤ (log (868969/152500) - (51995579277644436939330046596048009867305654575639626117348398241/381024677265625000000000000000000000000000000000000000000000000000000000000000 : ℝ) - ((-650073622482300501070659142650798444055411077/838065577392003750271461399481617579315911360) : ℝ)) := by linarith
  have hAp : (0:ℝ) < (2510509026312274488190707321831913982842317941010235828941978067733692303373408554360994307762229081119450058341808950257/997886456728805938514760119441588249480223988782561484375000000000000000000000000000000000000000000000000000000000000000 : ℝ) := by norm_num
  have hBp : (0:ℝ) < (log (868969/152500) - (51995579277644436939330046596048009867305654575639626117348398241/381024677265625000000000000000000000000000000000000000000000000000000000000000 : ℝ) - ((-650073622482300501070659142650798444055411077/838065577392003750271461399481617579315911360) : ℝ)) := by linarith [h3, hAp]
  have h4 : (2510509026312274488190707321831913982842317941010235828941978067733692303373408554360994307762229081119450058341808950257/997886456728805938514760119441588249480223988782561484375000000000000000000000000000000000000000000000000000000000000000 : ℝ) * (0.04839976791227769122 : ℝ) ≤ (log (868969/152500) - (51995579277644436939330046596048009867305654575639626117348398241/381024677265625000000000000000000000000000000000000000000000000000000000000000 : ℝ) - ((-650073622482300501070659142650798444055411077/838065577392003750271461399481617579315911360) : ℝ)) * log (2561/2440) := mul_le_mul h3 hX (by norm_num) (le_of_lt hBp)
  have key : (0.016845446484 : ℝ) ≤ (1/5) * ((2510509026312274488190707321831913982842317941010235828941978067733692303373408554360994307762229081119450058341808950257/997886456728805938514760119441588249480223988782561484375000000000000000000000000000000000000000000000000000000000000000 : ℝ) * (2419988395613884561/50000000000000000000 : ℝ) - (9909728335584838622686430271254126805274403297/263990656878481181335510340836709537484512078400 : ℝ)) := by norm_num
  linarith [hmain, h4, key]

/-- Bounds for `∫ t in (8/5 : ℝ)..(2561/1525 : ℝ), (5 * t)⁻¹ * log (57431/5000 - 353/100 * t)` by the logarithm series at the midpoint. -/
private theorem in35_hi :
    (∫ t in (8/5 : ℝ)..(2561/1525 : ℝ), (5 * t)⁻¹ * log (57431/5000 - 353/100 * t)) ≤ (0.016845446485 : ℝ) := by
  have hxr : ∀ t ∈ uIcc (8/5 : ℝ) (2561/1525 : ℝ), |((-353/100) : ℝ) * ((5001/3050 : ℝ) - t) / ((57431/5000 : ℝ) + ((-353/100) : ℝ) * (5001/3050 : ℝ))| ≤ (122884131/5000000000 : ℝ) := by
    intro t ht
    rw [uIcc_of_le (by norm_num)] at ht
    rw [abs_div, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < (57431/5000 : ℝ) + ((-353/100) : ℝ) * (5001/3050 : ℝ)), (by norm_num : |((-353/100) : ℝ)| = (353/100 : ℝ))]
    rw [div_le_iff₀ (by norm_num : (0:ℝ) < (57431/5000 : ℝ) + ((-353/100) : ℝ) * (5001/3050 : ℝ))]
    have habs : |5001/3050 - t| ≤ (2561/1525 - 8/5) / 2 := by
      rw [abs_le]
      constructor <;> linarith [ht.1, ht.2]
    nlinarith [habs, abs_nonneg (5001/3050 - t)]
  have hmain := (log_affine_div_bounds (al := (57431/5000 : ℝ)) (be := ((-353/100) : ℝ)) (a := (8/5 : ℝ)) (b := (2561/1525 : ℝ)) (c := (5001/3050 : ℝ)) (r := (122884131/5000000000 : ℝ)) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hxr 7).2
  have hconv : (∫ t in (8/5 : ℝ)..(2561/1525 : ℝ), log ((57431/5000 : ℝ) + ((-353/100) : ℝ) * t) / t) = ∫ t in (8/5 : ℝ)..(2561/1525 : ℝ), log (57431/5000 - 353/100 * t) / t := by
    refine intervalIntegral.integral_congr (fun x _ => ?_)
    have hx : (57431/5000 : ℝ) + ((-353/100) : ℝ) * x = 57431/5000 - 353/100 * x := by ring
    rw [hx]
  rw [hconv] at hmain
  have heq : (∫ t in (8/5 : ℝ)..(2561/1525 : ℝ), (5 * t)⁻¹ * log (57431/5000 - 353/100 * t)) = (1/5) * ∫ t in (8/5 : ℝ)..(2561/1525 : ℝ), log (57431/5000 - 353/100 * t) / t := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr (fun t ht => ?_)
    rw [Set.uIcc_of_le (by norm_num)] at ht
    have ht0 : t ≠ 0 := by linarith [ht.1]
    field_simp
  rw [heq]
  have hv : log ((57431/5000 : ℝ) + ((-353/100) : ℝ) * (5001/3050 : ℝ)) = log (868969/152500) := by
    congr 1
    norm_num
  have hr : ((2561/1525 : ℝ) / (8/5 : ℝ)) = (2561/2440 : ℝ) := by norm_num
  rw [hv, hr] at hmain
  simp only [integral_sub_pow_div (a := (8/5 : ℝ)) (b := (2561/1525 : ℝ)) (c := (5001/3050 : ℝ)) (by norm_num) (by norm_num)] at hmain
  simp only [Finset.sum_range_succ] at hmain
  norm_num [Nat.choose] at hmain
  have hY := (lg41).2
  have hX := (lg39).2
  have hX0 : (0:ℝ) < log (2561/2440) := by
    have h := (lg39).1
    linarith
  have h3 : (log (868969/152500) + (51995579277644436939330046596048009867305654575639626117348398241/381024677265625000000000000000000000000000000000000000000000000000000000000000 : ℝ) - ((-650073622482300501070659142650798444055411077/838065577392003750271461399481617579315911360) : ℝ)) ≤ (2510509026312546836357993378838694376306580395425685563006543695694137816157841445639005692237770918880549941658191049743/997886456728805938514760119441588249480223988782561484375000000000000000000000000000000000000000000000000000000000000000 : ℝ) := by linarith
  have hBp : (0:ℝ) < (2510509026312546836357993378838694376306580395425685563006543695694137816157841445639005692237770918880549941658191049743/997886456728805938514760119441588249480223988782561484375000000000000000000000000000000000000000000000000000000000000000 : ℝ) := by norm_num
  have s1 : (log (868969/152500) + (51995579277644436939330046596048009867305654575639626117348398241/381024677265625000000000000000000000000000000000000000000000000000000000000000 : ℝ) - ((-650073622482300501070659142650798444055411077/838065577392003750271461399481617579315911360) : ℝ)) * log (2561/2440) ≤ (2510509026312546836357993378838694376306580395425685563006543695694137816157841445639005692237770918880549941658191049743/997886456728805938514760119441588249480223988782561484375000000000000000000000000000000000000000000000000000000000000000 : ℝ) * log (2561/2440) := mul_le_mul_of_nonneg_right h3 (le_of_lt hX0)
  have s2 : (2510509026312546836357993378838694376306580395425685563006543695694137816157841445639005692237770918880549941658191049743/997886456728805938514760119441588249480223988782561484375000000000000000000000000000000000000000000000000000000000000000 : ℝ) * log (2561/2440) ≤ (2510509026312546836357993378838694376306580395425685563006543695694137816157841445639005692237770918880549941658191049743/997886456728805938514760119441588249480223988782561484375000000000000000000000000000000000000000000000000000000000000000 : ℝ) * (0.04839976791227769123 : ℝ) := mul_le_mul_of_nonneg_left (by linarith [hX]) (le_of_lt hBp)
  have h4 := le_trans s1 s2
  have key : (1/5) * ((2510509026312546836357993378838694376306580395425685563006543695694137816157841445639005692237770918880549941658191049743/997886456728805938514760119441588249480223988782561484375000000000000000000000000000000000000000000000000000000000000000 : ℝ) * (4839976791227769123/100000000000000000000 : ℝ) - (9909728335584838622686430271254126805274403297/263990656878481181335510340836709537484512078400 : ℝ)) ≤ (0.016845446485 : ℝ) := by norm_num
  linarith [hmain, h4, key]

/-- Bounds for `∫ t in (8/5 : ℝ)..(2561/1525 : ℝ), (5 * t)⁻¹ * log (4086/625 - 61/25 * t)` by the logarithm series at the midpoint. -/
private theorem in36_lo :
    (0.009011731970 : ℝ) ≤ ∫ t in (8/5 : ℝ)..(2561/1525 : ℝ), (5 * t)⁻¹ * log (4086/625 - 61/25 * t) := by
  have hxr : ∀ t ∈ uIcc (8/5 : ℝ) (2561/1525 : ℝ), |((-61/25) : ℝ) * ((5001/3050 : ℝ) - t) / ((4086/625 : ℝ) + ((-61/25) : ℝ) * (5001/3050 : ℝ))| ≤ (381583097/10000000000 : ℝ) := by
    intro t ht
    rw [uIcc_of_le (by norm_num)] at ht
    rw [abs_div, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < (4086/625 : ℝ) + ((-61/25) : ℝ) * (5001/3050 : ℝ)), (by norm_num : |((-61/25) : ℝ)| = (61/25 : ℝ))]
    rw [div_le_iff₀ (by norm_num : (0:ℝ) < (4086/625 : ℝ) + ((-61/25) : ℝ) * (5001/3050 : ℝ))]
    have habs : |5001/3050 - t| ≤ (2561/1525 - 8/5) / 2 := by
      rw [abs_le]
      constructor <;> linarith [ht.1, ht.2]
    nlinarith [habs, abs_nonneg (5001/3050 - t)]
  have hmain := (log_affine_div_bounds (al := (4086/625 : ℝ)) (be := ((-61/25) : ℝ)) (a := (8/5 : ℝ)) (b := (2561/1525 : ℝ)) (c := (5001/3050 : ℝ)) (r := (381583097/10000000000 : ℝ)) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hxr 8).1
  have hconv : (∫ t in (8/5 : ℝ)..(2561/1525 : ℝ), log ((4086/625 : ℝ) + ((-61/25) : ℝ) * t) / t) = ∫ t in (8/5 : ℝ)..(2561/1525 : ℝ), log (4086/625 - 61/25 * t) / t := by
    refine intervalIntegral.integral_congr (fun x _ => ?_)
    have hx : (4086/625 : ℝ) + ((-61/25) : ℝ) * x = 4086/625 - 61/25 * x := by ring
    rw [hx]
  rw [hconv] at hmain
  have heq : (∫ t in (8/5 : ℝ)..(2561/1525 : ℝ), (5 * t)⁻¹ * log (4086/625 - 61/25 * t)) = (1/5) * ∫ t in (8/5 : ℝ)..(2561/1525 : ℝ), log (4086/625 - 61/25 * t) / t := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr (fun t ht => ?_)
    rw [Set.uIcc_of_le (by norm_num)] at ht
    have ht0 : t ≠ 0 := by linarith [ht.1]
    field_simp
  rw [heq]
  have hv : log ((4086/625 : ℝ) + ((-61/25) : ℝ) * (5001/3050 : ℝ)) = log (3171/1250) := by
    congr 1
    norm_num
  have hr : ((2561/1525 : ℝ) / (8/5 : ℝ)) = (2561/2440 : ℝ) := by norm_num
  rw [hv, hr] at hmain
  simp only [integral_sub_pow_div (a := (8/5 : ℝ)) (b := (2561/1525 : ℝ)) (c := (5001/3050 : ℝ)) (by norm_num) (by norm_num)] at hmain
  simp only [Finset.sum_range_succ] at hmain
  norm_num [Nat.choose] at hmain
  have hY := (lg42).1
  have hX := (lg39).2
  have hX0 : (0:ℝ) < log (2561/2440) := by
    have h := (lg39).1
    linarith
  have h3 : ((-1356526863675890885008551212972235811698364153518409845871891009459448448643998440047488711937279405498481882284217/1498661310779352568617711392878490300000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ) ≤ (log (3171/1250) - (171515019289300540336358243230374962649658488580320872891500601658994289932217/961841690300000000000000000000000000000000000000000000000000000000000000000000000000000000 : ℝ) - (114431963903503261885244927/62324655955052962986240040 : ℝ)) := by linarith
  have hneg : ((-1356526863675890885008551212972235811698364153518409845871891009459448448643998440047488711937279405498481882284217/1498661310779352568617711392878490300000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ) ≤ 0 := by norm_num
  have s1 : ((-1356526863675890885008551212972235811698364153518409845871891009459448448643998440047488711937279405498481882284217/1498661310779352568617711392878490300000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ) * (0.04839976791227769123 : ℝ) ≤ ((-1356526863675890885008551212972235811698364153518409845871891009459448448643998440047488711937279405498481882284217/1498661310779352568617711392878490300000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ) * log (2561/2440) := mul_le_mul_of_nonpos_left (by linarith [hX]) hneg
  have s2 : ((-1356526863675890885008551212972235811698364153518409845871891009459448448643998440047488711937279405498481882284217/1498661310779352568617711392878490300000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ) * log (2561/2440) ≤ (log (3171/1250) - (171515019289300540336358243230374962649658488580320872891500601658994289932217/961841690300000000000000000000000000000000000000000000000000000000000000000000000000000000 : ℝ) - (114431963903503261885244927/62324655955052962986240040 : ℝ)) * log (2561/2440) := mul_le_mul_of_nonneg_right h3 (le_of_lt hX0)
  have h4 := le_trans s1 s2
  have key : (0.009011731970 : ℝ) ≤ (1/5) * (((-1356526863675890885008551212972235811698364153518409845871891009459448448643998440047488711937279405498481882284217/1498661310779352568617711392878490300000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ) * (4839976791227769123/100000000000000000000 : ℝ) - ((-17664917215700547823911840454/198776699586647043824239327575) : ℝ)) := by norm_num
  linarith [hmain, h4, key]

/-- Bounds for `∫ t in (8/5 : ℝ)..(2561/1525 : ℝ), (5 * t)⁻¹ * log (4086/625 - 61/25 * t)` by the logarithm series at the midpoint. -/
private theorem in36_hi :
    (∫ t in (8/5 : ℝ)..(2561/1525 : ℝ), (5 * t)⁻¹ * log (4086/625 - 61/25 * t)) ≤ (0.009011731971 : ℝ) := by
  have hxr : ∀ t ∈ uIcc (8/5 : ℝ) (2561/1525 : ℝ), |((-61/25) : ℝ) * ((5001/3050 : ℝ) - t) / ((4086/625 : ℝ) + ((-61/25) : ℝ) * (5001/3050 : ℝ))| ≤ (381583097/10000000000 : ℝ) := by
    intro t ht
    rw [uIcc_of_le (by norm_num)] at ht
    rw [abs_div, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < (4086/625 : ℝ) + ((-61/25) : ℝ) * (5001/3050 : ℝ)), (by norm_num : |((-61/25) : ℝ)| = (61/25 : ℝ))]
    rw [div_le_iff₀ (by norm_num : (0:ℝ) < (4086/625 : ℝ) + ((-61/25) : ℝ) * (5001/3050 : ℝ))]
    have habs : |5001/3050 - t| ≤ (2561/1525 - 8/5) / 2 := by
      rw [abs_le]
      constructor <;> linarith [ht.1, ht.2]
    nlinarith [habs, abs_nonneg (5001/3050 - t)]
  have hmain := (log_affine_div_bounds (al := (4086/625 : ℝ)) (be := ((-61/25) : ℝ)) (a := (8/5 : ℝ)) (b := (2561/1525 : ℝ)) (c := (5001/3050 : ℝ)) (r := (381583097/10000000000 : ℝ)) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hxr 8).2
  have hconv : (∫ t in (8/5 : ℝ)..(2561/1525 : ℝ), log ((4086/625 : ℝ) + ((-61/25) : ℝ) * t) / t) = ∫ t in (8/5 : ℝ)..(2561/1525 : ℝ), log (4086/625 - 61/25 * t) / t := by
    refine intervalIntegral.integral_congr (fun x _ => ?_)
    have hx : (4086/625 : ℝ) + ((-61/25) : ℝ) * x = 4086/625 - 61/25 * x := by ring
    rw [hx]
  rw [hconv] at hmain
  have heq : (∫ t in (8/5 : ℝ)..(2561/1525 : ℝ), (5 * t)⁻¹ * log (4086/625 - 61/25 * t)) = (1/5) * ∫ t in (8/5 : ℝ)..(2561/1525 : ℝ), log (4086/625 - 61/25 * t) / t := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr (fun t ht => ?_)
    rw [Set.uIcc_of_le (by norm_num)] at ht
    have ht0 : t ≠ 0 := by linarith [ht.1]
    field_simp
  rw [heq]
  have hv : log ((4086/625 : ℝ) + ((-61/25) : ℝ) * (5001/3050 : ℝ)) = log (3171/1250) := by
    congr 1
    norm_num
  have hr : ((2561/1525 : ℝ) / (8/5 : ℝ)) = (2561/2440 : ℝ) := by norm_num
  rw [hv, hr] at hmain
  simp only [integral_sub_pow_div (a := (8/5 : ℝ)) (b := (2561/1525 : ℝ)) (c := (5001/3050 : ℝ)) (by norm_num) (by norm_num)] at hmain
  simp only [Finset.sum_range_succ] at hmain
  norm_num [Nat.choose] at hmain
  have hY := (lg42).2
  have hX := (lg39).1
  have hX0 : (0:ℝ) < log (2561/2440) := by
    have h := (lg39).1
    linarith
  have h3 : (log (3171/1250) + (171515019289300540336358243230374962649658488580320872891500601658994289932217/961841690300000000000000000000000000000000000000000000000000000000000000000000000000000000 : ℝ) - (114431963903503261885244927/62324655955052962986240040 : ℝ)) ≤ ((-1356526863675356404265148103427609000666854081688054169128108990540551551356001559952511288062720594501518117715783/1498661310779352568617711392878490300000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ) := by linarith
  have hneg : ((-1356526863675356404265148103427609000666854081688054169128108990540551551356001559952511288062720594501518117715783/1498661310779352568617711392878490300000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ) ≤ 0 := by norm_num
  have s1 : (log (3171/1250) + (171515019289300540336358243230374962649658488580320872891500601658994289932217/961841690300000000000000000000000000000000000000000000000000000000000000000000000000000000 : ℝ) - (114431963903503261885244927/62324655955052962986240040 : ℝ)) * log (2561/2440) ≤ ((-1356526863675356404265148103427609000666854081688054169128108990540551551356001559952511288062720594501518117715783/1498661310779352568617711392878490300000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ) * log (2561/2440) := mul_le_mul_of_nonneg_right h3 (le_of_lt hX0)
  have s2 : ((-1356526863675356404265148103427609000666854081688054169128108990540551551356001559952511288062720594501518117715783/1498661310779352568617711392878490300000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ) * log (2561/2440) ≤ ((-1356526863675356404265148103427609000666854081688054169128108990540551551356001559952511288062720594501518117715783/1498661310779352568617711392878490300000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ) * (0.04839976791227769122 : ℝ) := by
    exact mul_le_mul_of_nonpos_left (by linarith [hX]) hneg
  have h4 := le_trans s1 s2
  have key : (1/5) * (((-1356526863675356404265148103427609000666854081688054169128108990540551551356001559952511288062720594501518117715783/1498661310779352568617711392878490300000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ) * (2419988395613884561/50000000000000000000 : ℝ) - ((-17664917215700547823911840454/198776699586647043824239327575) : ℝ)) ≤ (0.009011731971 : ℝ) := by norm_num
  linarith [hmain, h4, key]

/-- Bounds for `∫ t in (8/5 : ℝ)..(2561/1525 : ℝ), (5 * t)⁻¹ * log (4313/500 - 29/10 * t)` by the logarithm series at the midpoint. -/
private theorem in37_lo :
    (0.013102714144 : ℝ) ≤ ∫ t in (8/5 : ℝ)..(2561/1525 : ℝ), (5 * t)⁻¹ * log (4313/500 - 29/10 * t) := by
  have hxr : ∀ t ∈ uIcc (8/5 : ℝ) (2561/1525 : ℝ), |((-29/10) : ℝ) * ((5001/3050 : ℝ) - t) / ((4313/500 : ℝ) + ((-29/10) : ℝ) * (5001/3050 : ℝ))| ≤ (148605841/5000000000 : ℝ) := by
    intro t ht
    rw [uIcc_of_le (by norm_num)] at ht
    rw [abs_div, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < (4313/500 : ℝ) + ((-29/10) : ℝ) * (5001/3050 : ℝ)), (by norm_num : |((-29/10) : ℝ)| = (29/10 : ℝ))]
    rw [div_le_iff₀ (by norm_num : (0:ℝ) < (4313/500 : ℝ) + ((-29/10) : ℝ) * (5001/3050 : ℝ))]
    have habs : |5001/3050 - t| ≤ (2561/1525 - 8/5) / 2 := by
      rw [abs_le]
      constructor <;> linarith [ht.1, ht.2]
    nlinarith [habs, abs_nonneg (5001/3050 - t)]
  have hmain := (log_affine_div_bounds (al := (4313/500 : ℝ)) (be := ((-29/10) : ℝ)) (a := (8/5 : ℝ)) (b := (2561/1525 : ℝ)) (c := (5001/3050 : ℝ)) (r := (148605841/5000000000 : ℝ)) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hxr 7).1
  have hconv : (∫ t in (8/5 : ℝ)..(2561/1525 : ℝ), log ((4313/500 : ℝ) + ((-29/10) : ℝ) * t) / t) = ∫ t in (8/5 : ℝ)..(2561/1525 : ℝ), log (4313/500 - 29/10 * t) / t := by
    refine intervalIntegral.integral_congr (fun x _ => ?_)
    have hx : (4313/500 : ℝ) + ((-29/10) : ℝ) * x = 4313/500 - 29/10 * x := by ring
    rw [hx]
  rw [hconv] at hmain
  have heq : (∫ t in (8/5 : ℝ)..(2561/1525 : ℝ), (5 * t)⁻¹ * log (4313/500 - 29/10 * t)) = (1/5) * ∫ t in (8/5 : ℝ)..(2561/1525 : ℝ), log (4313/500 - 29/10 * t) / t := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr (fun t ht => ?_)
    rw [Set.uIcc_of_le (by norm_num)] at ht
    have ht0 : t ≠ 0 := by linarith [ht.1]
    field_simp
  rw [heq]
  have hv : log ((4313/500 : ℝ) + ((-29/10) : ℝ) * (5001/3050 : ℝ)) = log (29516/7625) := by
    congr 1
    norm_num
  have hr : ((2561/1525 : ℝ) / (8/5 : ℝ)) = (2561/2440 : ℝ) := by norm_num
  rw [hv, hr] at hmain
  simp only [integral_sub_pow_div (a := (8/5 : ℝ)) (b := (2561/1525 : ℝ)) (c := (5001/3050 : ℝ)) (by norm_num) (by norm_num)] at hmain
  simp only [Finset.sum_range_succ] at hmain
  norm_num [Nat.choose] at hmain
  have hY := (lg43).1
  have hX := (lg39).1
  have hX0 : (0:ℝ) < log (2561/2440) := by
    have h := (lg39).1
    linarith
  have h3 : (7792627777368004567514926980948473341376458607963678586619702378367946807075310735520981349825302753411427/3160364710976372492966921870515215411484375000000000000000000000000000000000000000000000000000000000000000 : ℝ) ≤ (log (29516/7625) - (237841173363060318540174750787637657927986732319475287848800827521/379015168671875000000000000000000000000000000000000000000000000000000000000000 : ℝ) - ((-12447659968514504876311699070453028873/11191556597721510416657051875425648640) : ℝ)) := by linarith
  have hAp : (0:ℝ) < (7792627777368004567514926980948473341376458607963678586619702378367946807075310735520981349825302753411427/3160364710976372492966921870515215411484375000000000000000000000000000000000000000000000000000000000000000 : ℝ) := by norm_num
  have hBp : (0:ℝ) < (log (29516/7625) - (237841173363060318540174750787637657927986732319475287848800827521/379015168671875000000000000000000000000000000000000000000000000000000000000000 : ℝ) - ((-12447659968514504876311699070453028873/11191556597721510416657051875425648640) : ℝ)) := by linarith [h3, hAp]
  have h4 : (7792627777368004567514926980948473341376458607963678586619702378367946807075310735520981349825302753411427/3160364710976372492966921870515215411484375000000000000000000000000000000000000000000000000000000000000000 : ℝ) * (0.04839976791227769122 : ℝ) ≤ (log (29516/7625) - (237841173363060318540174750787637657927986732319475287848800827521/379015168671875000000000000000000000000000000000000000000000000000000000000000 : ℝ) - ((-12447659968514504876311699070453028873/11191556597721510416657051875425648640) : ℝ)) * log (2561/2440) := mul_le_mul h3 hX (by norm_num) (le_of_lt hBp)
  have key : (0.013102714144 : ℝ) ≤ (1/5) * ((7792627777368004567514926980948473341376458607963678586619702378367946807075310735520981349825302753411427/3160364710976372492966921870515215411484375000000000000000000000000000000000000000000000000000000000000000 : ℝ) * (2419988395613884561/50000000000000000000 : ℝ) - (11860020729933916205949932604416527033/220333770517642236327935708797442457600 : ℝ)) := by norm_num
  linarith [hmain, h4, key]

/-- Bounds for `∫ t in (8/5 : ℝ)..(2561/1525 : ℝ), (5 * t)⁻¹ * log (4313/500 - 29/10 * t)` by the logarithm series at the midpoint. -/
private theorem in37_hi :
    (∫ t in (8/5 : ℝ)..(2561/1525 : ℝ), (5 * t)⁻¹ * log (4313/500 - 29/10 * t)) ≤ (0.013102714145 : ℝ) := by
  have hxr : ∀ t ∈ uIcc (8/5 : ℝ) (2561/1525 : ℝ), |((-29/10) : ℝ) * ((5001/3050 : ℝ) - t) / ((4313/500 : ℝ) + ((-29/10) : ℝ) * (5001/3050 : ℝ))| ≤ (148605841/5000000000 : ℝ) := by
    intro t ht
    rw [uIcc_of_le (by norm_num)] at ht
    rw [abs_div, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < (4313/500 : ℝ) + ((-29/10) : ℝ) * (5001/3050 : ℝ)), (by norm_num : |((-29/10) : ℝ)| = (29/10 : ℝ))]
    rw [div_le_iff₀ (by norm_num : (0:ℝ) < (4313/500 : ℝ) + ((-29/10) : ℝ) * (5001/3050 : ℝ))]
    have habs : |5001/3050 - t| ≤ (2561/1525 - 8/5) / 2 := by
      rw [abs_le]
      constructor <;> linarith [ht.1, ht.2]
    nlinarith [habs, abs_nonneg (5001/3050 - t)]
  have hmain := (log_affine_div_bounds (al := (4313/500 : ℝ)) (be := ((-29/10) : ℝ)) (a := (8/5 : ℝ)) (b := (2561/1525 : ℝ)) (c := (5001/3050 : ℝ)) (r := (148605841/5000000000 : ℝ)) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hxr 7).2
  have hconv : (∫ t in (8/5 : ℝ)..(2561/1525 : ℝ), log ((4313/500 : ℝ) + ((-29/10) : ℝ) * t) / t) = ∫ t in (8/5 : ℝ)..(2561/1525 : ℝ), log (4313/500 - 29/10 * t) / t := by
    refine intervalIntegral.integral_congr (fun x _ => ?_)
    have hx : (4313/500 : ℝ) + ((-29/10) : ℝ) * x = 4313/500 - 29/10 * x := by ring
    rw [hx]
  rw [hconv] at hmain
  have heq : (∫ t in (8/5 : ℝ)..(2561/1525 : ℝ), (5 * t)⁻¹ * log (4313/500 - 29/10 * t)) = (1/5) * ∫ t in (8/5 : ℝ)..(2561/1525 : ℝ), log (4313/500 - 29/10 * t) / t := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr (fun t ht => ?_)
    rw [Set.uIcc_of_le (by norm_num)] at ht
    have ht0 : t ≠ 0 := by linarith [ht.1]
    field_simp
  rw [heq]
  have hv : log ((4313/500 : ℝ) + ((-29/10) : ℝ) * (5001/3050 : ℝ)) = log (29516/7625) := by
    congr 1
    norm_num
  have hr : ((2561/1525 : ℝ) / (8/5 : ℝ)) = (2561/2440 : ℝ) := by norm_num
  rw [hv, hr] at hmain
  simp only [integral_sub_pow_div (a := (8/5 : ℝ)) (b := (2561/1525 : ℝ)) (c := (5001/3050 : ℝ)) (by norm_num) (by norm_num)] at hmain
  simp only [Finset.sum_range_succ] at hmain
  norm_num [Nat.choose] at hmain
  have hY := (lg43).2
  have hX := (lg39).2
  have hX0 : (0:ℝ) < log (2561/2440) := by
    have h := (lg39).1
    linarith
  have h3 : (log (29516/7625) + (237841173363060318540174750787637657927986732319475287848800827521/379015168671875000000000000000000000000000000000000000000000000000000000000000 : ℝ) - ((-12447659968514504876311699070453028873/11191556597721510416657051875425648640) : ℝ)) ≤ (7792627777371970977934525250151912497766545435263421142343646010303928192924689264479018650174697246588573/3160364710976372492966921870515215411484375000000000000000000000000000000000000000000000000000000000000000 : ℝ) := by linarith
  have hBp : (0:ℝ) < (7792627777371970977934525250151912497766545435263421142343646010303928192924689264479018650174697246588573/3160364710976372492966921870515215411484375000000000000000000000000000000000000000000000000000000000000000 : ℝ) := by norm_num
  have s1 : (log (29516/7625) + (237841173363060318540174750787637657927986732319475287848800827521/379015168671875000000000000000000000000000000000000000000000000000000000000000 : ℝ) - ((-12447659968514504876311699070453028873/11191556597721510416657051875425648640) : ℝ)) * log (2561/2440) ≤ (7792627777371970977934525250151912497766545435263421142343646010303928192924689264479018650174697246588573/3160364710976372492966921870515215411484375000000000000000000000000000000000000000000000000000000000000000 : ℝ) * log (2561/2440) := mul_le_mul_of_nonneg_right h3 (le_of_lt hX0)
  have s2 : (7792627777371970977934525250151912497766545435263421142343646010303928192924689264479018650174697246588573/3160364710976372492966921870515215411484375000000000000000000000000000000000000000000000000000000000000000 : ℝ) * log (2561/2440) ≤ (7792627777371970977934525250151912497766545435263421142343646010303928192924689264479018650174697246588573/3160364710976372492966921870515215411484375000000000000000000000000000000000000000000000000000000000000000 : ℝ) * (0.04839976791227769123 : ℝ) := mul_le_mul_of_nonneg_left (by linarith [hX]) (le_of_lt hBp)
  have h4 := le_trans s1 s2
  have key : (1/5) * ((7792627777371970977934525250151912497766545435263421142343646010303928192924689264479018650174697246588573/3160364710976372492966921870515215411484375000000000000000000000000000000000000000000000000000000000000000 : ℝ) * (4839976791227769123/100000000000000000000 : ℝ) - (11860020729933916205949932604416527033/220333770517642236327935708797442457600 : ℝ)) ≤ (0.013102714145 : ℝ) := by norm_num
  linarith [hmain, h4, key]

/-- Bounds for `∫ t in (8/5 : ℝ)..(2561/1525 : ℝ), (5 * (227/50 - t))⁻¹ * log (57431/5000 - 353/100 * t)` by the logarithm series at the midpoint. -/
private theorem in38_lo :
    (0.009520446393 : ℝ) ≤ ∫ t in (8/5 : ℝ)..(2561/1525 : ℝ), (5 * (227/50 - t))⁻¹ * log (57431/5000 - 353/100 * t) := by
  have hxr : ∀ t ∈ uIcc (349/122 : ℝ) (147/50 : ℝ), |(353/100 : ℝ) * ((4423/1525 : ℝ) - t) / (((-227/50) : ℝ) + (353/100 : ℝ) * (4423/1525 : ℝ))| ≤ (122884131/5000000000 : ℝ) := by
    intro t ht
    rw [uIcc_of_le (by norm_num)] at ht
    rw [abs_div, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < ((-227/50) : ℝ) + (353/100 : ℝ) * (4423/1525 : ℝ)), (by norm_num : |(353/100 : ℝ)| = (353/100 : ℝ))]
    rw [div_le_iff₀ (by norm_num : (0:ℝ) < ((-227/50) : ℝ) + (353/100 : ℝ) * (4423/1525 : ℝ))]
    have habs : |4423/1525 - t| ≤ (147/50 - 349/122) / 2 := by
      rw [abs_le]
      constructor <;> linarith [ht.1, ht.2]
    nlinarith [habs, abs_nonneg (4423/1525 - t)]
  have hmain := (log_affine_div_bounds (al := ((-227/50) : ℝ)) (be := (353/100 : ℝ)) (a := (349/122 : ℝ)) (b := (147/50 : ℝ)) (c := (4423/1525 : ℝ)) (r := (122884131/5000000000 : ℝ)) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hxr 7).1
  have heq : (∫ t in (8/5 : ℝ)..(2561/1525 : ℝ), (5 * (227/50 - t))⁻¹ * log (57431/5000 - 353/100 * t)) = (1/5) * ∫ t in (8/5 : ℝ)..(2561/1525 : ℝ), log (57431/5000 - 353/100 * t) / (227/50 - t) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr (fun t ht => ?_)
    rw [Set.uIcc_of_le (by norm_num)] at ht
    have ht0 : (227/50 : ℝ) - t ≠ 0 := by linarith [ht.2]
    field_simp
  rw [heq]
  have hsub : (∫ t in (8/5 : ℝ)..(2561/1525 : ℝ), log (57431/5000 - 353/100 * t) / (227/50 - t)) = ∫ t in (349/122 : ℝ)..(147/50 : ℝ), log (((-227/50) + (353/100) * t)) / t := by
    have h1 : (∫ t in (8/5 : ℝ)..(2561/1525 : ℝ), log (57431/5000 - 353/100 * t) / (227/50 - t)) = ∫ t in (8/5 : ℝ)..(2561/1525 : ℝ), log ((57431/5000 : ℝ) + ((-353/100) : ℝ) * t) / (227/50 - t) := by
      refine intervalIntegral.integral_congr (fun x _ => ?_)
      have hx : (57431/5000 - 353/100 * x) = (57431/5000 : ℝ) + ((-353/100) : ℝ) * x := by ring
      rw [hx]
    rw [h1, shift_gen (al := (57431/5000 : ℝ)) (be := ((-353/100) : ℝ)) (al2 := ((-227/50) : ℝ)) (be2 := (353/100 : ℝ)) (p := (8/5 : ℝ)) (q := (2561/1525 : ℝ)) (by intro x; ring)]
    rw [show (227/50 : ℝ) - (2561/1525 : ℝ) = (349/122 : ℝ) by norm_num, show (227/50 : ℝ) - (8/5 : ℝ) = (147/50 : ℝ) by norm_num]
    try
      refine intervalIntegral.integral_congr (fun x _ => ?_)
      congr 1
      ring
  rw [hsub]
  have hv : log (((-227/50) : ℝ) + (353/100 : ℝ) * (4423/1525 : ℝ)) = log (868969/152500) := by
    congr 1
    norm_num
  have hr : ((147/50 : ℝ) / (349/122 : ℝ)) = (8967/8725 : ℝ) := by norm_num
  rw [hv, hr] at hmain
  simp only [integral_sub_pow_div (a := (349/122 : ℝ)) (b := (147/50 : ℝ)) (c := (4423/1525 : ℝ)) (by norm_num) (by norm_num)] at hmain
  simp only [Finset.sum_range_succ] at hmain
  norm_num [Nat.choose] at hmain
  have hY := (lg41).1
  have hX := (lg44).2
  have hX0 : (0:ℝ) < log (8967/8725) := by
    have h := (lg44).1
    linarith
  have h3 : ((-72441849267530569664689140926699284965154208532658721498281487671798923089879774336917017076713312756641649824974573149229/2993659370186417815544280358324764748440671966347684453125000000000000000000000000000000000000000000000000000000000000000) : ℝ) ≤ (log (868969/152500) - (51995579277644436939330046596048009867305654575639626117348398241/381024677265625000000000000000000000000000000000000000000000000000000000000000 : ℝ) - (4075916803567567309487821848867355651543684121/157137295761000703175899012402803296121733380 : ℝ)) := by linarith
  have hneg : ((-72441849267530569664689140926699284965154208532658721498281487671798923089879774336917017076713312756641649824974573149229/2993659370186417815544280358324764748440671966347684453125000000000000000000000000000000000000000000000000000000000000000) : ℝ) ≤ 0 := by norm_num
  have s1 : ((-72441849267530569664689140926699284965154208532658721498281487671798923089879774336917017076713312756641649824974573149229/2993659370186417815544280358324764748440671966347684453125000000000000000000000000000000000000000000000000000000000000000) : ℝ) * (0.02735870388141963796 : ℝ) ≤ ((-72441849267530569664689140926699284965154208532658721498281487671798923089879774336917017076713312756641649824974573149229/2993659370186417815544280358324764748440671966347684453125000000000000000000000000000000000000000000000000000000000000000) : ℝ) * log (8967/8725) := mul_le_mul_of_nonpos_left (by linarith [hX]) hneg
  have s2 : ((-72441849267530569664689140926699284965154208532658721498281487671798923089879774336917017076713312756641649824974573149229/2993659370186417815544280358324764748440671966347684453125000000000000000000000000000000000000000000000000000000000000000) : ℝ) * log (8967/8725) ≤ (log (868969/152500) - (51995579277644436939330046596048009867305654575639626117348398241/381024677265625000000000000000000000000000000000000000000000000000000000000000 : ℝ) - (4075916803567567309487821848867355651543684121/157137295761000703175899012402803296121733380 : ℝ)) * log (8967/8725) := mul_le_mul_of_nonneg_right h3 (le_of_lt hX0)
  have h4 := le_trans s1 s2
  have key : (0.009520446393 : ℝ) ≤ (1/5) * (((-72441849267530569664689140926699284965154208532658721498281487671798923089879774336917017076713312756641649824974573149229/2993659370186417815544280358324764748440671966347684453125000000000000000000000000000000000000000000000000000000000000000) : ℝ) * (683967597035490949/25000000000000000000 : ℝ) - ((-187338288745883030652241352601235449086018944567/263990656878481181335510340836709537484512078400) : ℝ)) := by norm_num
  linarith [hmain, h4, key]

/-- Bounds for `∫ t in (8/5 : ℝ)..(2561/1525 : ℝ), (5 * (227/50 - t))⁻¹ * log (57431/5000 - 353/100 * t)` by the logarithm series at the midpoint. -/
private theorem in38_hi :
    (∫ t in (8/5 : ℝ)..(2561/1525 : ℝ), (5 * (227/50 - t))⁻¹ * log (57431/5000 - 353/100 * t)) ≤ (0.009520446394 : ℝ) := by
  have hxr : ∀ t ∈ uIcc (349/122 : ℝ) (147/50 : ℝ), |(353/100 : ℝ) * ((4423/1525 : ℝ) - t) / (((-227/50) : ℝ) + (353/100 : ℝ) * (4423/1525 : ℝ))| ≤ (122884131/5000000000 : ℝ) := by
    intro t ht
    rw [uIcc_of_le (by norm_num)] at ht
    rw [abs_div, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < ((-227/50) : ℝ) + (353/100 : ℝ) * (4423/1525 : ℝ)), (by norm_num : |(353/100 : ℝ)| = (353/100 : ℝ))]
    rw [div_le_iff₀ (by norm_num : (0:ℝ) < ((-227/50) : ℝ) + (353/100 : ℝ) * (4423/1525 : ℝ))]
    have habs : |4423/1525 - t| ≤ (147/50 - 349/122) / 2 := by
      rw [abs_le]
      constructor <;> linarith [ht.1, ht.2]
    nlinarith [habs, abs_nonneg (4423/1525 - t)]
  have hmain := (log_affine_div_bounds (al := ((-227/50) : ℝ)) (be := (353/100 : ℝ)) (a := (349/122 : ℝ)) (b := (147/50 : ℝ)) (c := (4423/1525 : ℝ)) (r := (122884131/5000000000 : ℝ)) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hxr 7).2
  have heq : (∫ t in (8/5 : ℝ)..(2561/1525 : ℝ), (5 * (227/50 - t))⁻¹ * log (57431/5000 - 353/100 * t)) = (1/5) * ∫ t in (8/5 : ℝ)..(2561/1525 : ℝ), log (57431/5000 - 353/100 * t) / (227/50 - t) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr (fun t ht => ?_)
    rw [Set.uIcc_of_le (by norm_num)] at ht
    have ht0 : (227/50 : ℝ) - t ≠ 0 := by linarith [ht.2]
    field_simp
  rw [heq]
  have hsub : (∫ t in (8/5 : ℝ)..(2561/1525 : ℝ), log (57431/5000 - 353/100 * t) / (227/50 - t)) = ∫ t in (349/122 : ℝ)..(147/50 : ℝ), log (((-227/50) + (353/100) * t)) / t := by
    have h1 : (∫ t in (8/5 : ℝ)..(2561/1525 : ℝ), log (57431/5000 - 353/100 * t) / (227/50 - t)) = ∫ t in (8/5 : ℝ)..(2561/1525 : ℝ), log ((57431/5000 : ℝ) + ((-353/100) : ℝ) * t) / (227/50 - t) := by
      refine intervalIntegral.integral_congr (fun x _ => ?_)
      have hx : (57431/5000 - 353/100 * x) = (57431/5000 : ℝ) + ((-353/100) : ℝ) * x := by ring
      rw [hx]
    rw [h1, shift_gen (al := (57431/5000 : ℝ)) (be := ((-353/100) : ℝ)) (al2 := ((-227/50) : ℝ)) (be2 := (353/100 : ℝ)) (p := (8/5 : ℝ)) (q := (2561/1525 : ℝ)) (by intro x; ring)]
    rw [show (227/50 : ℝ) - (2561/1525 : ℝ) = (349/122 : ℝ) by norm_num, show (227/50 : ℝ) - (8/5 : ℝ) = (147/50 : ℝ) by norm_num]
    try
      refine intervalIntegral.integral_congr (fun x _ => ?_)
      congr 1
      ring
  rw [hsub]
  have hv : log (((-227/50) : ℝ) + (353/100 : ℝ) * (4423/1525 : ℝ)) = log (868969/152500) := by
    congr 1
    norm_num
  have hr : ((147/50 : ℝ) / (349/122 : ℝ)) = (8967/8725 : ℝ) := by norm_num
  rw [hv, hr] at hmain
  simp only [integral_sub_pow_div (a := (349/122 : ℝ)) (b := (147/50 : ℝ)) (c := (4423/1525 : ℝ)) (by norm_num) (by norm_num)] at hmain
  simp only [Finset.sum_range_succ] at hmain
  norm_num [Nat.choose] at hmain
  have hY := (lg41).2
  have hX := (lg44).1
  have hX0 : (0:ℝ) < log (8967/8725) := by
    have h := (lg44).1
    linarith
  have h3 : (log (868969/152500) + (51995579277644436939330046596048009867305654575639626117348398241/381024677265625000000000000000000000000000000000000000000000000000000000000000 : ℝ) - (4075916803567567309487821848867355651543684121/157137295761000703175899012402803296121733380 : ℝ)) ≤ ((-72441849267529752620187282755678943784761421169412372296087790787917586551526475663082982923286687243358350175025426850771/2993659370186417815544280358324764748440671966347684453125000000000000000000000000000000000000000000000000000000000000000) : ℝ) := by linarith
  have hneg : ((-72441849267529752620187282755678943784761421169412372296087790787917586551526475663082982923286687243358350175025426850771/2993659370186417815544280358324764748440671966347684453125000000000000000000000000000000000000000000000000000000000000000) : ℝ) ≤ 0 := by norm_num
  have s1 : (log (868969/152500) + (51995579277644436939330046596048009867305654575639626117348398241/381024677265625000000000000000000000000000000000000000000000000000000000000000 : ℝ) - (4075916803567567309487821848867355651543684121/157137295761000703175899012402803296121733380 : ℝ)) * log (8967/8725) ≤ ((-72441849267529752620187282755678943784761421169412372296087790787917586551526475663082982923286687243358350175025426850771/2993659370186417815544280358324764748440671966347684453125000000000000000000000000000000000000000000000000000000000000000) : ℝ) * log (8967/8725) := mul_le_mul_of_nonneg_right h3 (le_of_lt hX0)
  have s2 : ((-72441849267529752620187282755678943784761421169412372296087790787917586551526475663082982923286687243358350175025426850771/2993659370186417815544280358324764748440671966347684453125000000000000000000000000000000000000000000000000000000000000000) : ℝ) * log (8967/8725) ≤ ((-72441849267529752620187282755678943784761421169412372296087790787917586551526475663082982923286687243358350175025426850771/2993659370186417815544280358324764748440671966347684453125000000000000000000000000000000000000000000000000000000000000000) : ℝ) * (0.02735870388141963795 : ℝ) := by
    exact mul_le_mul_of_nonpos_left (by linarith [hX]) hneg
  have h4 := le_trans s1 s2
  have key : (1/5) * (((-72441849267529752620187282755678943784761421169412372296087790787917586551526475663082982923286687243358350175025426850771/2993659370186417815544280358324764748440671966347684453125000000000000000000000000000000000000000000000000000000000000000) : ℝ) * (547174077628392759/20000000000000000000 : ℝ) - ((-187338288745883030652241352601235449086018944567/263990656878481181335510340836709537484512078400) : ℝ)) ≤ (0.009520446394 : ℝ) := by norm_num
  linarith [hmain, h4, key]

/-- Bounds for `∫ t in (8/5 : ℝ)..(2561/1525 : ℝ), (5 * (227/50 - t))⁻¹ * log (4086/625 - 61/25 * t)` by the logarithm series at the midpoint. -/
private theorem in39_lo :
    (0.005091381513 : ℝ) ≤ ∫ t in (8/5 : ℝ)..(2561/1525 : ℝ), (5 * (227/50 - t))⁻¹ * log (4086/625 - 61/25 * t) := by
  have hxr : ∀ t ∈ uIcc (349/122 : ℝ) (147/50 : ℝ), |(61/25 : ℝ) * ((4423/1525 : ℝ) - t) / (((-227/50) : ℝ) + (61/25 : ℝ) * (4423/1525 : ℝ))| ≤ (381583097/10000000000 : ℝ) := by
    intro t ht
    rw [uIcc_of_le (by norm_num)] at ht
    rw [abs_div, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < ((-227/50) : ℝ) + (61/25 : ℝ) * (4423/1525 : ℝ)), (by norm_num : |(61/25 : ℝ)| = (61/25 : ℝ))]
    rw [div_le_iff₀ (by norm_num : (0:ℝ) < ((-227/50) : ℝ) + (61/25 : ℝ) * (4423/1525 : ℝ))]
    have habs : |4423/1525 - t| ≤ (147/50 - 349/122) / 2 := by
      rw [abs_le]
      constructor <;> linarith [ht.1, ht.2]
    nlinarith [habs, abs_nonneg (4423/1525 - t)]
  have hmain := (log_affine_div_bounds (al := ((-227/50) : ℝ)) (be := (61/25 : ℝ)) (a := (349/122 : ℝ)) (b := (147/50 : ℝ)) (c := (4423/1525 : ℝ)) (r := (381583097/10000000000 : ℝ)) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hxr 8).1
  have heq : (∫ t in (8/5 : ℝ)..(2561/1525 : ℝ), (5 * (227/50 - t))⁻¹ * log (4086/625 - 61/25 * t)) = (1/5) * ∫ t in (8/5 : ℝ)..(2561/1525 : ℝ), log (4086/625 - 61/25 * t) / (227/50 - t) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr (fun t ht => ?_)
    rw [Set.uIcc_of_le (by norm_num)] at ht
    have ht0 : (227/50 : ℝ) - t ≠ 0 := by linarith [ht.2]
    field_simp
  rw [heq]
  have hsub : (∫ t in (8/5 : ℝ)..(2561/1525 : ℝ), log (4086/625 - 61/25 * t) / (227/50 - t)) = ∫ t in (349/122 : ℝ)..(147/50 : ℝ), log (((-227/50) + (61/25) * t)) / t := by
    have h1 : (∫ t in (8/5 : ℝ)..(2561/1525 : ℝ), log (4086/625 - 61/25 * t) / (227/50 - t)) = ∫ t in (8/5 : ℝ)..(2561/1525 : ℝ), log ((4086/625 : ℝ) + ((-61/25) : ℝ) * t) / (227/50 - t) := by
      refine intervalIntegral.integral_congr (fun x _ => ?_)
      have hx : (4086/625 - 61/25 * x) = (4086/625 : ℝ) + ((-61/25) : ℝ) * x := by ring
      rw [hx]
    rw [h1, shift_gen (al := (4086/625 : ℝ)) (be := ((-61/25) : ℝ)) (al2 := ((-227/50) : ℝ)) (be2 := (61/25 : ℝ)) (p := (8/5 : ℝ)) (q := (2561/1525 : ℝ)) (by intro x; ring)]
    rw [show (227/50 : ℝ) - (2561/1525 : ℝ) = (349/122 : ℝ) by norm_num, show (227/50 : ℝ) - (8/5 : ℝ) = (147/50 : ℝ) by norm_num]
    try
      refine intervalIntegral.integral_congr (fun x _ => ?_)
      congr 1
      ring
  rw [hsub]
  have hv : log (((-227/50) : ℝ) + (61/25 : ℝ) * (4423/1525 : ℝ)) = log (3171/1250) := by
    congr 1
    norm_num
  have hr : ((147/50 : ℝ) / (349/122 : ℝ)) = (8967/8725 : ℝ) := by norm_num
  rw [hv, hr] at hmain
  simp only [integral_sub_pow_div (a := (349/122 : ℝ)) (b := (147/50 : ℝ)) (c := (4423/1525 : ℝ)) (by norm_num) (by norm_num)] at hmain
  simp only [Finset.sum_range_succ] at hmain
  norm_num [Nat.choose] at hmain
  have hY := (lg42).1
  have hX := (lg44).2
  have hX0 : (0:ℝ) < log (8967/8725) := by
    have h := (lg44).1
    linarith
  have h3 : ((-7736078643492899584228246751358370922782410467211234286998765476913063441271553273765151573439020490179475539629666747737/9832716860023332202700804448675774858300000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ) ≤ (log (3171/1250) - (171515019289300540336358243230374962649658488580320872891500601658994289932217/961841690300000000000000000000000000000000000000000000000000000000000000000000000000000000 : ℝ) - (40262509057329379203039984437416/51114008465137811269090112805 : ℝ)) := by linarith
  have hneg : ((-7736078643492899584228246751358370922782410467211234286998765476913063441271553273765151573439020490179475539629666747737/9832716860023332202700804448675774858300000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ) ≤ 0 := by norm_num
  have s1 : ((-7736078643492899584228246751358370922782410467211234286998765476913063441271553273765151573439020490179475539629666747737/9832716860023332202700804448675774858300000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ) * (0.02735870388141963796 : ℝ) ≤ ((-7736078643492899584228246751358370922782410467211234286998765476913063441271553273765151573439020490179475539629666747737/9832716860023332202700804448675774858300000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ) * log (8967/8725) := mul_le_mul_of_nonpos_left (by linarith [hX]) hneg
  have s2 : ((-7736078643492899584228246751358370922782410467211234286998765476913063441271553273765151573439020490179475539629666747737/9832716860023332202700804448675774858300000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ) * log (8967/8725) ≤ (log (3171/1250) - (171515019289300540336358243230374962649658488580320872891500601658994289932217/961841690300000000000000000000000000000000000000000000000000000000000000000000000000000000 : ℝ) - (40262509057329379203039984437416/51114008465137811269090112805 : ℝ)) * log (8967/8725) := mul_le_mul_of_nonneg_right h3 (le_of_lt hX0)
  have h4 := le_trans s1 s2
  have key : (0.005091381513 : ℝ) ≤ (1/5) * (((-7736078643492899584228246751358370922782410467211234286998765476913063441271553273765151573439020490179475539629666747737/9832716860023332202700804448675774858300000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ) * (683967597035490949/25000000000000000000 : ℝ) - ((-231321190781708260922495659347979/10733941777678940366508923689050) : ℝ)) := by norm_num
  linarith [hmain, h4, key]

/-- Bounds for `∫ t in (8/5 : ℝ)..(2561/1525 : ℝ), (5 * (227/50 - t))⁻¹ * log (4086/625 - 61/25 * t)` by the logarithm series at the midpoint. -/
private theorem in39_hi :
    (∫ t in (8/5 : ℝ)..(2561/1525 : ℝ), (5 * (227/50 - t))⁻¹ * log (4086/625 - 61/25 * t)) ≤ (0.005091381514 : ℝ) := by
  have hxr : ∀ t ∈ uIcc (349/122 : ℝ) (147/50 : ℝ), |(61/25 : ℝ) * ((4423/1525 : ℝ) - t) / (((-227/50) : ℝ) + (61/25 : ℝ) * (4423/1525 : ℝ))| ≤ (381583097/10000000000 : ℝ) := by
    intro t ht
    rw [uIcc_of_le (by norm_num)] at ht
    rw [abs_div, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < ((-227/50) : ℝ) + (61/25 : ℝ) * (4423/1525 : ℝ)), (by norm_num : |(61/25 : ℝ)| = (61/25 : ℝ))]
    rw [div_le_iff₀ (by norm_num : (0:ℝ) < ((-227/50) : ℝ) + (61/25 : ℝ) * (4423/1525 : ℝ))]
    have habs : |4423/1525 - t| ≤ (147/50 - 349/122) / 2 := by
      rw [abs_le]
      constructor <;> linarith [ht.1, ht.2]
    nlinarith [habs, abs_nonneg (4423/1525 - t)]
  have hmain := (log_affine_div_bounds (al := ((-227/50) : ℝ)) (be := (61/25 : ℝ)) (a := (349/122 : ℝ)) (b := (147/50 : ℝ)) (c := (4423/1525 : ℝ)) (r := (381583097/10000000000 : ℝ)) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hxr 8).2
  have heq : (∫ t in (8/5 : ℝ)..(2561/1525 : ℝ), (5 * (227/50 - t))⁻¹ * log (4086/625 - 61/25 * t)) = (1/5) * ∫ t in (8/5 : ℝ)..(2561/1525 : ℝ), log (4086/625 - 61/25 * t) / (227/50 - t) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr (fun t ht => ?_)
    rw [Set.uIcc_of_le (by norm_num)] at ht
    have ht0 : (227/50 : ℝ) - t ≠ 0 := by linarith [ht.2]
    field_simp
  rw [heq]
  have hsub : (∫ t in (8/5 : ℝ)..(2561/1525 : ℝ), log (4086/625 - 61/25 * t) / (227/50 - t)) = ∫ t in (349/122 : ℝ)..(147/50 : ℝ), log (((-227/50) + (61/25) * t)) / t := by
    have h1 : (∫ t in (8/5 : ℝ)..(2561/1525 : ℝ), log (4086/625 - 61/25 * t) / (227/50 - t)) = ∫ t in (8/5 : ℝ)..(2561/1525 : ℝ), log ((4086/625 : ℝ) + ((-61/25) : ℝ) * t) / (227/50 - t) := by
      refine intervalIntegral.integral_congr (fun x _ => ?_)
      have hx : (4086/625 - 61/25 * x) = (4086/625 : ℝ) + ((-61/25) : ℝ) * x := by ring
      rw [hx]
    rw [h1, shift_gen (al := (4086/625 : ℝ)) (be := ((-61/25) : ℝ)) (al2 := ((-227/50) : ℝ)) (be2 := (61/25 : ℝ)) (p := (8/5 : ℝ)) (q := (2561/1525 : ℝ)) (by intro x; ring)]
    rw [show (227/50 : ℝ) - (2561/1525 : ℝ) = (349/122 : ℝ) by norm_num, show (227/50 : ℝ) - (8/5 : ℝ) = (147/50 : ℝ) by norm_num]
    try
      refine intervalIntegral.integral_congr (fun x _ => ?_)
      congr 1
      ring
  rw [hsub]
  have hv : log (((-227/50) : ℝ) + (61/25 : ℝ) * (4423/1525 : ℝ)) = log (3171/1250) := by
    congr 1
    norm_num
  have hr : ((147/50 : ℝ) / (349/122 : ℝ)) = (8967/8725 : ℝ) := by norm_num
  rw [hv, hr] at hmain
  simp only [integral_sub_pow_div (a := (349/122 : ℝ)) (b := (147/50 : ℝ)) (c := (4423/1525 : ℝ)) (by norm_num) (by norm_num)] at hmain
  simp only [Finset.sum_range_succ] at hmain
  norm_num [Nat.choose] at hmain
  have hY := (lg42).2
  have hX := (lg44).1
  have hX0 : (0:ℝ) < log (8967/8725) := by
    have h := (lg44).1
    linarith
  have h3 : (log (3171/1250) + (171515019289300540336358243230374962649658488580320872891500601658994289932217/961841690300000000000000000000000000000000000000000000000000000000000000000000000000000000 : ℝ) - (40262509057329379203039984437416/51114008465137811269090112805 : ℝ)) ≤ ((-7736078643492896077500089283556648626275232729629955323403649523086936558728446726234848426560979509820524460370333252263/9832716860023332202700804448675774858300000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ) := by linarith
  have hneg : ((-7736078643492896077500089283556648626275232729629955323403649523086936558728446726234848426560979509820524460370333252263/9832716860023332202700804448675774858300000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ) ≤ 0 := by norm_num
  have s1 : (log (3171/1250) + (171515019289300540336358243230374962649658488580320872891500601658994289932217/961841690300000000000000000000000000000000000000000000000000000000000000000000000000000000 : ℝ) - (40262509057329379203039984437416/51114008465137811269090112805 : ℝ)) * log (8967/8725) ≤ ((-7736078643492896077500089283556648626275232729629955323403649523086936558728446726234848426560979509820524460370333252263/9832716860023332202700804448675774858300000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ) * log (8967/8725) := mul_le_mul_of_nonneg_right h3 (le_of_lt hX0)
  have s2 : ((-7736078643492896077500089283556648626275232729629955323403649523086936558728446726234848426560979509820524460370333252263/9832716860023332202700804448675774858300000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ) * log (8967/8725) ≤ ((-7736078643492896077500089283556648626275232729629955323403649523086936558728446726234848426560979509820524460370333252263/9832716860023332202700804448675774858300000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ) * (0.02735870388141963795 : ℝ) := by
    exact mul_le_mul_of_nonpos_left (by linarith [hX]) hneg
  have h4 := le_trans s1 s2
  have key : (1/5) * (((-7736078643492896077500089283556648626275232729629955323403649523086936558728446726234848426560979509820524460370333252263/9832716860023332202700804448675774858300000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ) * (547174077628392759/20000000000000000000 : ℝ) - ((-231321190781708260922495659347979/10733941777678940366508923689050) : ℝ)) ≤ (0.005091381514 : ℝ) := by norm_num
  linarith [hmain, h4, key]

/-- Bounds for `∫ t in (8/5 : ℝ)..(2561/1525 : ℝ), (5 * (227/50 - t))⁻¹ * log (4313/500 - 29/10 * t)` by the logarithm series at the midpoint. -/
private theorem in40_lo :
    (0.007404454560 : ℝ) ≤ ∫ t in (8/5 : ℝ)..(2561/1525 : ℝ), (5 * (227/50 - t))⁻¹ * log (4313/500 - 29/10 * t) := by
  have hxr : ∀ t ∈ uIcc (349/122 : ℝ) (147/50 : ℝ), |(29/10 : ℝ) * ((4423/1525 : ℝ) - t) / (((-227/50) : ℝ) + (29/10 : ℝ) * (4423/1525 : ℝ))| ≤ (148605841/5000000000 : ℝ) := by
    intro t ht
    rw [uIcc_of_le (by norm_num)] at ht
    rw [abs_div, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < ((-227/50) : ℝ) + (29/10 : ℝ) * (4423/1525 : ℝ)), (by norm_num : |(29/10 : ℝ)| = (29/10 : ℝ))]
    rw [div_le_iff₀ (by norm_num : (0:ℝ) < ((-227/50) : ℝ) + (29/10 : ℝ) * (4423/1525 : ℝ))]
    have habs : |4423/1525 - t| ≤ (147/50 - 349/122) / 2 := by
      rw [abs_le]
      constructor <;> linarith [ht.1, ht.2]
    nlinarith [habs, abs_nonneg (4423/1525 - t)]
  have hmain := (log_affine_div_bounds (al := ((-227/50) : ℝ)) (be := (29/10 : ℝ)) (a := (349/122 : ℝ)) (b := (147/50 : ℝ)) (c := (4423/1525 : ℝ)) (r := (148605841/5000000000 : ℝ)) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hxr 7).1
  have heq : (∫ t in (8/5 : ℝ)..(2561/1525 : ℝ), (5 * (227/50 - t))⁻¹ * log (4313/500 - 29/10 * t)) = (1/5) * ∫ t in (8/5 : ℝ)..(2561/1525 : ℝ), log (4313/500 - 29/10 * t) / (227/50 - t) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr (fun t ht => ?_)
    rw [Set.uIcc_of_le (by norm_num)] at ht
    have ht0 : (227/50 : ℝ) - t ≠ 0 := by linarith [ht.2]
    field_simp
  rw [heq]
  have hsub : (∫ t in (8/5 : ℝ)..(2561/1525 : ℝ), log (4313/500 - 29/10 * t) / (227/50 - t)) = ∫ t in (349/122 : ℝ)..(147/50 : ℝ), log (((-227/50) + (29/10) * t)) / t := by
    have h1 : (∫ t in (8/5 : ℝ)..(2561/1525 : ℝ), log (4313/500 - 29/10 * t) / (227/50 - t)) = ∫ t in (8/5 : ℝ)..(2561/1525 : ℝ), log ((4313/500 : ℝ) + ((-29/10) : ℝ) * t) / (227/50 - t) := by
      refine intervalIntegral.integral_congr (fun x _ => ?_)
      have hx : (4313/500 - 29/10 * x) = (4313/500 : ℝ) + ((-29/10) : ℝ) * x := by ring
      rw [hx]
    rw [h1, shift_gen (al := (4313/500 : ℝ)) (be := ((-29/10) : ℝ)) (al2 := ((-227/50) : ℝ)) (be2 := (29/10 : ℝ)) (p := (8/5 : ℝ)) (q := (2561/1525 : ℝ)) (by intro x; ring)]
    rw [show (227/50 : ℝ) - (2561/1525 : ℝ) = (349/122 : ℝ) by norm_num, show (227/50 : ℝ) - (8/5 : ℝ) = (147/50 : ℝ) by norm_num]
    try
      refine intervalIntegral.integral_congr (fun x _ => ?_)
      congr 1
      ring
  rw [hsub]
  have hv : log (((-227/50) : ℝ) + (29/10 : ℝ) * (4423/1525 : ℝ)) = log (29516/7625) := by
    congr 1
    norm_num
  have hr : ((147/50 : ℝ) / (349/122 : ℝ)) = (8967/8725 : ℝ) := by norm_num
  rw [hv, hr] at hmain
  simp only [integral_sub_pow_div (a := (349/122 : ℝ)) (b := (147/50 : ℝ)) (c := (4423/1525 : ℝ)) (by norm_num) (by norm_num)] at hmain
  simp only [Finset.sum_range_succ] at hmain
  norm_num [Nat.choose] at hmain
  have hY := (lg43).1
  have hX := (lg44).2
  have hX0 : (0:ℝ) < log (8967/8725) := by
    have h := (lg44).1
    linarith
  have h3 : ((-683242193316343160138416721344610221164267634580085274284667946697903972078774067793437055950524091739765719/9481094132929117478900765611545646234453125000000000000000000000000000000000000000000000000000000000000000) : ℝ) ≤ (log (29516/7625) - (237841173363060318540174750787637657927986732319475287848800827521/379015168671875000000000000000000000000000000000000000000000000000000000000000 : ℝ) - (19257471687981111123259599886551201713/262302107759097900390399653330288640 : ℝ)) := by linarith
  have hneg : ((-683242193316343160138416721344610221164267634580085274284667946697903972078774067793437055950524091739765719/9481094132929117478900765611545646234453125000000000000000000000000000000000000000000000000000000000000000) : ℝ) ≤ 0 := by norm_num
  have s1 : ((-683242193316343160138416721344610221164267634580085274284667946697903972078774067793437055950524091739765719/9481094132929117478900765611545646234453125000000000000000000000000000000000000000000000000000000000000000) : ℝ) * (0.02735870388141963796 : ℝ) ≤ ((-683242193316343160138416721344610221164267634580085274284667946697903972078774067793437055950524091739765719/9481094132929117478900765611545646234453125000000000000000000000000000000000000000000000000000000000000000) : ℝ) * log (8967/8725) := mul_le_mul_of_nonpos_left (by linarith [hX]) hneg
  have s2 : ((-683242193316343160138416721344610221164267634580085274284667946697903972078774067793437055950524091739765719/9481094132929117478900765611545646234453125000000000000000000000000000000000000000000000000000000000000000) : ℝ) * log (8967/8725) ≤ (log (29516/7625) - (237841173363060318540174750787637657927986732319475287848800827521/379015168671875000000000000000000000000000000000000000000000000000000000000000 : ℝ) - (19257471687981111123259599886551201713/262302107759097900390399653330288640 : ℝ)) * log (8967/8725) := mul_le_mul_of_nonneg_right h3 (le_of_lt hX0)
  have h4 := le_trans s1 s2
  have key : (0.007404454560 : ℝ) ≤ (1/5) * (((-683242193316343160138416721344610221164267634580085274284667946697903972078774067793437055950524091739765719/9481094132929117478900765611545646234453125000000000000000000000000000000000000000000000000000000000000000) : ℝ) * (683967597035490949/25000000000000000000 : ℝ) - ((-3540481969003298606412939921011801258329/1762670164141137890623485670379539660800) : ℝ)) := by norm_num
  linarith [hmain, h4, key]

/-- Bounds for `∫ t in (8/5 : ℝ)..(2561/1525 : ℝ), (5 * (227/50 - t))⁻¹ * log (4313/500 - 29/10 * t)` by the logarithm series at the midpoint. -/
private theorem in40_hi :
    (∫ t in (8/5 : ℝ)..(2561/1525 : ℝ), (5 * (227/50 - t))⁻¹ * log (4313/500 - 29/10 * t)) ≤ (0.007404454561 : ℝ) := by
  have hxr : ∀ t ∈ uIcc (349/122 : ℝ) (147/50 : ℝ), |(29/10 : ℝ) * ((4423/1525 : ℝ) - t) / (((-227/50) : ℝ) + (29/10 : ℝ) * (4423/1525 : ℝ))| ≤ (148605841/5000000000 : ℝ) := by
    intro t ht
    rw [uIcc_of_le (by norm_num)] at ht
    rw [abs_div, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < ((-227/50) : ℝ) + (29/10 : ℝ) * (4423/1525 : ℝ)), (by norm_num : |(29/10 : ℝ)| = (29/10 : ℝ))]
    rw [div_le_iff₀ (by norm_num : (0:ℝ) < ((-227/50) : ℝ) + (29/10 : ℝ) * (4423/1525 : ℝ))]
    have habs : |4423/1525 - t| ≤ (147/50 - 349/122) / 2 := by
      rw [abs_le]
      constructor <;> linarith [ht.1, ht.2]
    nlinarith [habs, abs_nonneg (4423/1525 - t)]
  have hmain := (log_affine_div_bounds (al := ((-227/50) : ℝ)) (be := (29/10 : ℝ)) (a := (349/122 : ℝ)) (b := (147/50 : ℝ)) (c := (4423/1525 : ℝ)) (r := (148605841/5000000000 : ℝ)) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hxr 7).2
  have heq : (∫ t in (8/5 : ℝ)..(2561/1525 : ℝ), (5 * (227/50 - t))⁻¹ * log (4313/500 - 29/10 * t)) = (1/5) * ∫ t in (8/5 : ℝ)..(2561/1525 : ℝ), log (4313/500 - 29/10 * t) / (227/50 - t) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr (fun t ht => ?_)
    rw [Set.uIcc_of_le (by norm_num)] at ht
    have ht0 : (227/50 : ℝ) - t ≠ 0 := by linarith [ht.2]
    field_simp
  rw [heq]
  have hsub : (∫ t in (8/5 : ℝ)..(2561/1525 : ℝ), log (4313/500 - 29/10 * t) / (227/50 - t)) = ∫ t in (349/122 : ℝ)..(147/50 : ℝ), log (((-227/50) + (29/10) * t)) / t := by
    have h1 : (∫ t in (8/5 : ℝ)..(2561/1525 : ℝ), log (4313/500 - 29/10 * t) / (227/50 - t)) = ∫ t in (8/5 : ℝ)..(2561/1525 : ℝ), log ((4313/500 : ℝ) + ((-29/10) : ℝ) * t) / (227/50 - t) := by
      refine intervalIntegral.integral_congr (fun x _ => ?_)
      have hx : (4313/500 - 29/10 * x) = (4313/500 : ℝ) + ((-29/10) : ℝ) * x := by ring
      rw [hx]
    rw [h1, shift_gen (al := (4313/500 : ℝ)) (be := ((-29/10) : ℝ)) (al2 := ((-227/50) : ℝ)) (be2 := (29/10 : ℝ)) (p := (8/5 : ℝ)) (q := (2561/1525 : ℝ)) (by intro x; ring)]
    rw [show (227/50 : ℝ) - (2561/1525 : ℝ) = (349/122 : ℝ) by norm_num, show (227/50 : ℝ) - (8/5 : ℝ) = (147/50 : ℝ) by norm_num]
    try
      refine intervalIntegral.integral_congr (fun x _ => ?_)
      congr 1
      ring
  rw [hsub]
  have hv : log (((-227/50) : ℝ) + (29/10 : ℝ) * (4423/1525 : ℝ)) = log (29516/7625) := by
    congr 1
    norm_num
  have hr : ((147/50 : ℝ) / (349/122 : ℝ)) = (8967/8725 : ℝ) := by norm_num
  rw [hv, hr] at hmain
  simp only [integral_sub_pow_div (a := (349/122 : ℝ)) (b := (147/50 : ℝ)) (c := (4423/1525 : ℝ)) (by norm_num) (by norm_num)] at hmain
  simp only [Finset.sum_range_succ] at hmain
  norm_num [Nat.choose] at hmain
  have hY := (lg43).2
  have hX := (lg44).1
  have hX0 : (0:ℝ) < log (8967/8725) := by
    have h := (lg44).1
    linarith
  have h3 : (log (29516/7625) + (237841173363060318540174750787637657927986732319475287848800827521/379015168671875000000000000000000000000000000000000000000000000000000000000000 : ℝ) - (19257471687981111123259599886551201713/262302107759097900390399653330288640 : ℝ)) ≤ ((-683242193316331260907157926536999903695097374098186046617496115802096027921225932206562944049475908260234281/9481094132929117478900765611545646234453125000000000000000000000000000000000000000000000000000000000000000) : ℝ) := by linarith
  have hneg : ((-683242193316331260907157926536999903695097374098186046617496115802096027921225932206562944049475908260234281/9481094132929117478900765611545646234453125000000000000000000000000000000000000000000000000000000000000000) : ℝ) ≤ 0 := by norm_num
  have s1 : (log (29516/7625) + (237841173363060318540174750787637657927986732319475287848800827521/379015168671875000000000000000000000000000000000000000000000000000000000000000 : ℝ) - (19257471687981111123259599886551201713/262302107759097900390399653330288640 : ℝ)) * log (8967/8725) ≤ ((-683242193316331260907157926536999903695097374098186046617496115802096027921225932206562944049475908260234281/9481094132929117478900765611545646234453125000000000000000000000000000000000000000000000000000000000000000) : ℝ) * log (8967/8725) := mul_le_mul_of_nonneg_right h3 (le_of_lt hX0)
  have s2 : ((-683242193316331260907157926536999903695097374098186046617496115802096027921225932206562944049475908260234281/9481094132929117478900765611545646234453125000000000000000000000000000000000000000000000000000000000000000) : ℝ) * log (8967/8725) ≤ ((-683242193316331260907157926536999903695097374098186046617496115802096027921225932206562944049475908260234281/9481094132929117478900765611545646234453125000000000000000000000000000000000000000000000000000000000000000) : ℝ) * (0.02735870388141963795 : ℝ) := by
    exact mul_le_mul_of_nonpos_left (by linarith [hX]) hneg
  have h4 := le_trans s1 s2
  have key : (1/5) * (((-683242193316331260907157926536999903695097374098186046617496115802096027921225932206562944049475908260234281/9481094132929117478900765611545646234453125000000000000000000000000000000000000000000000000000000000000000) : ℝ) * (547174077628392759/20000000000000000000 : ℝ) - ((-3540481969003298606412939921011801258329/1762670164141137890623485670379539660800) : ℝ)) ≤ (0.007404454561 : ℝ) := by norm_num
  linarith [hmain, h4, key]

/-- Bounds for `∫ t in (2561/1525 : ℝ)..(864189/511850 : ℝ), (5 * t)⁻¹ * log (1 + t)` by the logarithm series at the midpoint. -/
private theorem in41_lo :
    (0.001057639827 : ℝ) ≤ ∫ t in (2561/1525 : ℝ)..(864189/511850 : ℝ), (5 * t)⁻¹ * log (1 + t) := by
  have hxr : ∀ t ∈ uIcc (2561/1525 : ℝ) (864189/511850 : ℝ), |(1 : ℝ) * ((105149443/62445700 : ℝ) - t) / ((1 : ℝ) + (1 : ℝ) * (105149443/62445700 : ℝ))| ≤ (4200823/2500000000 : ℝ) := by
    intro t ht
    rw [uIcc_of_le (by norm_num)] at ht
    rw [abs_div, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < (1 : ℝ) + (1 : ℝ) * (105149443/62445700 : ℝ)), (by norm_num : |(1 : ℝ)| = (1 : ℝ))]
    rw [div_le_iff₀ (by norm_num : (0:ℝ) < (1 : ℝ) + (1 : ℝ) * (105149443/62445700 : ℝ))]
    have habs : |105149443/62445700 - t| ≤ (864189/511850 - 2561/1525) / 2 := by
      rw [abs_le]
      constructor <;> linarith [ht.1, ht.2]
    nlinarith [habs, abs_nonneg (105149443/62445700 - t)]
  have hmain := (log_affine_div_bounds (al := (1 : ℝ)) (be := (1 : ℝ)) (a := (2561/1525 : ℝ)) (b := (864189/511850 : ℝ)) (c := (105149443/62445700 : ℝ)) (r := (4200823/2500000000 : ℝ)) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hxr 3).1
  have hconv : (∫ t in (2561/1525 : ℝ)..(864189/511850 : ℝ), log ((1 : ℝ) + (1 : ℝ) * t) / t) = ∫ t in (2561/1525 : ℝ)..(864189/511850 : ℝ), log (1 + t) / t := by
    refine intervalIntegral.integral_congr (fun x _ => ?_)
    have hx : (1 : ℝ) + (1 : ℝ) * x = 1 + x := by ring
    rw [hx]
  rw [hconv] at hmain
  have heq : (∫ t in (2561/1525 : ℝ)..(864189/511850 : ℝ), (5 * t)⁻¹ * log (1 + t)) = (1/5) * ∫ t in (2561/1525 : ℝ)..(864189/511850 : ℝ), log (1 + t) / t := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr (fun t ht => ?_)
    rw [Set.uIcc_of_le (by norm_num)] at ht
    have ht0 : t ≠ 0 := by linarith [ht.1]
    field_simp
  rw [heq]
  have hv : log ((1 : ℝ) + (1 : ℝ) * (105149443/62445700 : ℝ)) = log (167595143/62445700) := by
    congr 1
    norm_num
  have hr : ((864189/511850 : ℝ) / (2561/1525 : ℝ)) = (52715529/52433914 : ℝ) := by norm_num
  rw [hv, hr] at hmain
  simp only [integral_sub_pow_div (a := (2561/1525 : ℝ)) (b := (864189/511850 : ℝ)) (c := (105149443/62445700 : ℝ)) (by norm_num) (by norm_num)] at hmain
  simp only [Finset.sum_range_succ] at hmain
  norm_num [Nat.choose] at hmain
  have hY := (lg45).1
  have hX := (lg46).1
  have hX0 : (0:ℝ) < log (52715529/52433914) := by
    have h := (lg46).1
    linarith
  have h3 : (14817108193806895339701910706984495326223573966359596253683113/183575173919307103168633859629416234375000000000000000000000000 : ℝ) ≤ (log (167595143/62445700) - (311413569393866840460174241/38996862140625000000000000000000000000 : ℝ) - (25604857826041559952763877/28244606951809219070335242 : ℝ)) := by linarith
  have hAp : (0:ℝ) < (14817108193806895339701910706984495326223573966359596253683113/183575173919307103168633859629416234375000000000000000000000000 : ℝ) := by norm_num
  have hBp : (0:ℝ) < (log (167595143/62445700) - (311413569393866840460174241/38996862140625000000000000000000000000 : ℝ) - (25604857826041559952763877/28244606951809219070335242 : ℝ)) := by linarith [h3, hAp]
  have h4 : (14817108193806895339701910706984495326223573966359596253683113/183575173919307103168633859629416234375000000000000000000000000 : ℝ) * (0.00535648435796992933 : ℝ) ≤ (log (167595143/62445700) - (311413569393866840460174241/38996862140625000000000000000000000000 : ℝ) - (25604857826041559952763877/28244606951809219070335242 : ℝ)) * log (52715529/52433914) := mul_le_mul h3 hX (by norm_num) (le_of_lt hBp)
  have key : (0.001057639827 : ℝ) ≤ (1/5) * ((14817108193806895339701910706984495326223573966359596253683113/183575173919307103168633859629416234375000000000000000000000000 : ℝ) * (535648435796992933/100000000000000000000 : ℝ) - ((-10827767548680049894195/2229837390932306768710677) : ℝ)) := by norm_num
  linarith [hmain, h4, key]

/-- Bounds for `∫ t in (2561/1525 : ℝ)..(864189/511850 : ℝ), (5 * t)⁻¹ * log (1 + t)` by the logarithm series at the midpoint. -/
private theorem in41_hi :
    (∫ t in (2561/1525 : ℝ)..(864189/511850 : ℝ), (5 * t)⁻¹ * log (1 + t)) ≤ (0.001057639828 : ℝ) := by
  have hxr : ∀ t ∈ uIcc (2561/1525 : ℝ) (864189/511850 : ℝ), |(1 : ℝ) * ((105149443/62445700 : ℝ) - t) / ((1 : ℝ) + (1 : ℝ) * (105149443/62445700 : ℝ))| ≤ (4200823/2500000000 : ℝ) := by
    intro t ht
    rw [uIcc_of_le (by norm_num)] at ht
    rw [abs_div, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < (1 : ℝ) + (1 : ℝ) * (105149443/62445700 : ℝ)), (by norm_num : |(1 : ℝ)| = (1 : ℝ))]
    rw [div_le_iff₀ (by norm_num : (0:ℝ) < (1 : ℝ) + (1 : ℝ) * (105149443/62445700 : ℝ))]
    have habs : |105149443/62445700 - t| ≤ (864189/511850 - 2561/1525) / 2 := by
      rw [abs_le]
      constructor <;> linarith [ht.1, ht.2]
    nlinarith [habs, abs_nonneg (105149443/62445700 - t)]
  have hmain := (log_affine_div_bounds (al := (1 : ℝ)) (be := (1 : ℝ)) (a := (2561/1525 : ℝ)) (b := (864189/511850 : ℝ)) (c := (105149443/62445700 : ℝ)) (r := (4200823/2500000000 : ℝ)) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hxr 3).2
  have hconv : (∫ t in (2561/1525 : ℝ)..(864189/511850 : ℝ), log ((1 : ℝ) + (1 : ℝ) * t) / t) = ∫ t in (2561/1525 : ℝ)..(864189/511850 : ℝ), log (1 + t) / t := by
    refine intervalIntegral.integral_congr (fun x _ => ?_)
    have hx : (1 : ℝ) + (1 : ℝ) * x = 1 + x := by ring
    rw [hx]
  rw [hconv] at hmain
  have heq : (∫ t in (2561/1525 : ℝ)..(864189/511850 : ℝ), (5 * t)⁻¹ * log (1 + t)) = (1/5) * ∫ t in (2561/1525 : ℝ)..(864189/511850 : ℝ), log (1 + t) / t := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr (fun t ht => ?_)
    rw [Set.uIcc_of_le (by norm_num)] at ht
    have ht0 : t ≠ 0 := by linarith [ht.1]
    field_simp
  rw [heq]
  have hv : log ((1 : ℝ) + (1 : ℝ) * (105149443/62445700 : ℝ)) = log (167595143/62445700) := by
    congr 1
    norm_num
  have hr : ((864189/511850 : ℝ) / (2561/1525 : ℝ)) = (52715529/52433914 : ℝ) := by norm_num
  rw [hv, hr] at hmain
  simp only [integral_sub_pow_div (a := (2561/1525 : ℝ)) (b := (864189/511850 : ℝ)) (c := (105149443/62445700 : ℝ)) (by norm_num) (by norm_num)] at hmain
  simp only [Finset.sum_range_succ] at hmain
  norm_num [Nat.choose] at hmain
  have hY := (lg45).2
  have hX := (lg46).2
  have hX0 : (0:ℝ) < log (52715529/52433914) := by
    have h := (lg46).1
    linarith
  have h3 : (log (167595143/62445700) + (311413569393866840460174241/38996862140625000000000000000000000000 : ℝ) - (25604857826041559952763877/28244606951809219070335242 : ℝ)) ≤ (4939036065579604432400302372941914308435694017514533488355629/61191724639769034389544619876472078125000000000000000000000000 : ℝ) := by linarith
  have hBp : (0:ℝ) < (4939036065579604432400302372941914308435694017514533488355629/61191724639769034389544619876472078125000000000000000000000000 : ℝ) := by norm_num
  have s1 : (log (167595143/62445700) + (311413569393866840460174241/38996862140625000000000000000000000000 : ℝ) - (25604857826041559952763877/28244606951809219070335242 : ℝ)) * log (52715529/52433914) ≤ (4939036065579604432400302372941914308435694017514533488355629/61191724639769034389544619876472078125000000000000000000000000 : ℝ) * log (52715529/52433914) := mul_le_mul_of_nonneg_right h3 (le_of_lt hX0)
  have s2 : (4939036065579604432400302372941914308435694017514533488355629/61191724639769034389544619876472078125000000000000000000000000 : ℝ) * log (52715529/52433914) ≤ (4939036065579604432400302372941914308435694017514533488355629/61191724639769034389544619876472078125000000000000000000000000 : ℝ) * (0.00535648435796992934 : ℝ) := mul_le_mul_of_nonneg_left (by linarith [hX]) (le_of_lt hBp)
  have h4 := le_trans s1 s2
  have key : (1/5) * ((4939036065579604432400302372941914308435694017514533488355629/61191724639769034389544619876472078125000000000000000000000000 : ℝ) * (267824217898496467/50000000000000000000 : ℝ) - ((-10827767548680049894195/2229837390932306768710677) : ℝ)) ≤ (0.001057639828 : ℝ) := by norm_num
  linarith [hmain, h4, key]

/-- Bounds for `∫ t in (2561/1525 : ℝ)..(864189/511850 : ℝ), (5 * t)⁻¹ * log (177/50 - t)` by the logarithm series at the midpoint. -/
private theorem in42_lo :
    (0.000662600831 : ℝ) ≤ ∫ t in (2561/1525 : ℝ)..(864189/511850 : ℝ), (5 * t)⁻¹ * log (177/50 - t) := by
  have hxr : ∀ t ∈ uIcc (2561/1525 : ℝ) (864189/511850 : ℝ), |((-1) : ℝ) * ((105149443/62445700 : ℝ) - t) / ((177/50 : ℝ) + ((-1) : ℝ) * (105149443/62445700 : ℝ))| ≤ (4859271/2000000000 : ℝ) := by
    intro t ht
    rw [uIcc_of_le (by norm_num)] at ht
    rw [abs_div, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < (177/50 : ℝ) + ((-1) : ℝ) * (105149443/62445700 : ℝ)), (by norm_num : |((-1) : ℝ)| = (1 : ℝ))]
    rw [div_le_iff₀ (by norm_num : (0:ℝ) < (177/50 : ℝ) + ((-1) : ℝ) * (105149443/62445700 : ℝ))]
    have habs : |105149443/62445700 - t| ≤ (864189/511850 - 2561/1525) / 2 := by
      rw [abs_le]
      constructor <;> linarith [ht.1, ht.2]
    nlinarith [habs, abs_nonneg (105149443/62445700 - t)]
  have hmain := (log_affine_div_bounds (al := (177/50 : ℝ)) (be := ((-1) : ℝ)) (a := (2561/1525 : ℝ)) (b := (864189/511850 : ℝ)) (c := (105149443/62445700 : ℝ)) (r := (4859271/2000000000 : ℝ)) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hxr 4).1
  have hconv : (∫ t in (2561/1525 : ℝ)..(864189/511850 : ℝ), log ((177/50 : ℝ) + ((-1) : ℝ) * t) / t) = ∫ t in (2561/1525 : ℝ)..(864189/511850 : ℝ), log (177/50 - t) / t := by
    refine intervalIntegral.integral_congr (fun x _ => ?_)
    have hx : (177/50 : ℝ) + ((-1) : ℝ) * x = 177/50 - x := by ring
    rw [hx]
  rw [hconv] at hmain
  have heq : (∫ t in (2561/1525 : ℝ)..(864189/511850 : ℝ), (5 * t)⁻¹ * log (177/50 - t)) = (1/5) * ∫ t in (2561/1525 : ℝ)..(864189/511850 : ℝ), log (177/50 - t) / t := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr (fun t ht => ?_)
    rw [Set.uIcc_of_le (by norm_num)] at ht
    have ht0 : t ≠ 0 := by linarith [ht.1]
    field_simp
  rw [heq]
  have hv : log ((177/50 : ℝ) + ((-1) : ℝ) * (105149443/62445700 : ℝ)) = log (23181667/12489140) := by
    congr 1
    norm_num
  have hr : ((864189/511850 : ℝ) / (2561/1525 : ℝ)) = (52715529/52433914 : ℝ) := by norm_num
  rw [hv, hr] at hmain
  simp only [integral_sub_pow_div (a := (2561/1525 : ℝ)) (b := (864189/511850 : ℝ)) (c := (105149443/62445700 : ℝ)) (by norm_num) (by norm_num)] at hmain
  simp only [Finset.sum_range_succ] at hmain
  norm_num [Nat.choose] at hmain
  have hY := (lg47).1
  have hX := (lg46).1
  have hX0 : (0:ℝ) < log (52715529/52433914) := by
    have h := (lg46).1
    linarith
  have h3 : (33014222263868074798737759136927645760720134367344753681667872587768498244987/27656258366628994400348594391986570880432000000000000000000000000000000000000 : ℝ) ≤ (log (23181667/12489140) - (2709290667511235291972001356205351/31922251664000000000000000000000000000000000000 : ℝ) - ((-1245899213364472288779251859358727/2165907550767954060976150757407500) : ℝ)) := by linarith
  have hAp : (0:ℝ) < (33014222263868074798737759136927645760720134367344753681667872587768498244987/27656258366628994400348594391986570880432000000000000000000000000000000000000 : ℝ) := by norm_num
  have hBp : (0:ℝ) < (log (23181667/12489140) - (2709290667511235291972001356205351/31922251664000000000000000000000000000000000000 : ℝ) - ((-1245899213364472288779251859358727/2165907550767954060976150757407500) : ℝ)) := by linarith [h3, hAp]
  have h4 : (33014222263868074798737759136927645760720134367344753681667872587768498244987/27656258366628994400348594391986570880432000000000000000000000000000000000000 : ℝ) * (0.00535648435796992933 : ℝ) ≤ (log (23181667/12489140) - (2709290667511235291972001356205351/31922251664000000000000000000000000000000000000 : ℝ) - ((-1245899213364472288779251859358727/2165907550767954060976150757407500) : ℝ)) * log (52715529/52433914) := mul_le_mul h3 hX (by norm_num) (le_of_lt hBp)
  have key : (0.000662600831 : ℝ) ≤ (1/5) * ((33014222263868074798737759136927645760720134367344753681667872587768498244987/27656258366628994400348594391986570880432000000000000000000000000000000000000 : ℝ) * (535648435796992933/100000000000000000000 : ℝ) - (1001043884668408954026800347783/324886132615193109146422613611125 : ℝ)) := by norm_num
  linarith [hmain, h4, key]

/-- Bounds for `∫ t in (2561/1525 : ℝ)..(864189/511850 : ℝ), (5 * t)⁻¹ * log (177/50 - t)` by the logarithm series at the midpoint. -/
private theorem in42_hi :
    (∫ t in (2561/1525 : ℝ)..(864189/511850 : ℝ), (5 * t)⁻¹ * log (177/50 - t)) ≤ (0.000662600832 : ℝ) := by
  have hxr : ∀ t ∈ uIcc (2561/1525 : ℝ) (864189/511850 : ℝ), |((-1) : ℝ) * ((105149443/62445700 : ℝ) - t) / ((177/50 : ℝ) + ((-1) : ℝ) * (105149443/62445700 : ℝ))| ≤ (4859271/2000000000 : ℝ) := by
    intro t ht
    rw [uIcc_of_le (by norm_num)] at ht
    rw [abs_div, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < (177/50 : ℝ) + ((-1) : ℝ) * (105149443/62445700 : ℝ)), (by norm_num : |((-1) : ℝ)| = (1 : ℝ))]
    rw [div_le_iff₀ (by norm_num : (0:ℝ) < (177/50 : ℝ) + ((-1) : ℝ) * (105149443/62445700 : ℝ))]
    have habs : |105149443/62445700 - t| ≤ (864189/511850 - 2561/1525) / 2 := by
      rw [abs_le]
      constructor <;> linarith [ht.1, ht.2]
    nlinarith [habs, abs_nonneg (105149443/62445700 - t)]
  have hmain := (log_affine_div_bounds (al := (177/50 : ℝ)) (be := ((-1) : ℝ)) (a := (2561/1525 : ℝ)) (b := (864189/511850 : ℝ)) (c := (105149443/62445700 : ℝ)) (r := (4859271/2000000000 : ℝ)) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hxr 4).2
  have hconv : (∫ t in (2561/1525 : ℝ)..(864189/511850 : ℝ), log ((177/50 : ℝ) + ((-1) : ℝ) * t) / t) = ∫ t in (2561/1525 : ℝ)..(864189/511850 : ℝ), log (177/50 - t) / t := by
    refine intervalIntegral.integral_congr (fun x _ => ?_)
    have hx : (177/50 : ℝ) + ((-1) : ℝ) * x = 177/50 - x := by ring
    rw [hx]
  rw [hconv] at hmain
  have heq : (∫ t in (2561/1525 : ℝ)..(864189/511850 : ℝ), (5 * t)⁻¹ * log (177/50 - t)) = (1/5) * ∫ t in (2561/1525 : ℝ)..(864189/511850 : ℝ), log (177/50 - t) / t := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr (fun t ht => ?_)
    rw [Set.uIcc_of_le (by norm_num)] at ht
    have ht0 : t ≠ 0 := by linarith [ht.1]
    field_simp
  rw [heq]
  have hv : log ((177/50 : ℝ) + ((-1) : ℝ) * (105149443/62445700 : ℝ)) = log (23181667/12489140) := by
    congr 1
    norm_num
  have hr : ((864189/511850 : ℝ) / (2561/1525 : ℝ)) = (52715529/52433914 : ℝ) := by norm_num
  rw [hv, hr] at hmain
  simp only [integral_sub_pow_div (a := (2561/1525 : ℝ)) (b := (864189/511850 : ℝ)) (c := (105149443/62445700 : ℝ)) (by norm_num) (by norm_num)] at hmain
  simp only [Finset.sum_range_succ] at hmain
  norm_num [Nat.choose] at hmain
  have hY := (lg47).2
  have hX := (lg46).2
  have hX0 : (0:ℝ) < log (52715529/52433914) := by
    have h := (lg46).1
    linarith
  have h3 : (log (23181667/12489140) + (2709290667511235291972001356205351/31922251664000000000000000000000000000000000000 : ℝ) - ((-1245899213364472288779251859358727/2165907550767954060976150757407500) : ℝ)) ≤ (33014222263872769257505511908593286625924603316474537685690047412231501755013/27656258366628994400348594391986570880432000000000000000000000000000000000000 : ℝ) := by linarith
  have hBp : (0:ℝ) < (33014222263872769257505511908593286625924603316474537685690047412231501755013/27656258366628994400348594391986570880432000000000000000000000000000000000000 : ℝ) := by norm_num
  have s1 : (log (23181667/12489140) + (2709290667511235291972001356205351/31922251664000000000000000000000000000000000000 : ℝ) - ((-1245899213364472288779251859358727/2165907550767954060976150757407500) : ℝ)) * log (52715529/52433914) ≤ (33014222263872769257505511908593286625924603316474537685690047412231501755013/27656258366628994400348594391986570880432000000000000000000000000000000000000 : ℝ) * log (52715529/52433914) := mul_le_mul_of_nonneg_right h3 (le_of_lt hX0)
  have s2 : (33014222263872769257505511908593286625924603316474537685690047412231501755013/27656258366628994400348594391986570880432000000000000000000000000000000000000 : ℝ) * log (52715529/52433914) ≤ (33014222263872769257505511908593286625924603316474537685690047412231501755013/27656258366628994400348594391986570880432000000000000000000000000000000000000 : ℝ) * (0.00535648435796992934 : ℝ) := mul_le_mul_of_nonneg_left (by linarith [hX]) (le_of_lt hBp)
  have h4 := le_trans s1 s2
  have key : (1/5) * ((33014222263872769257505511908593286625924603316474537685690047412231501755013/27656258366628994400348594391986570880432000000000000000000000000000000000000 : ℝ) * (267824217898496467/50000000000000000000 : ℝ) - (1001043884668408954026800347783/324886132615193109146422613611125 : ℝ)) ≤ (0.000662600832 : ℝ) := by norm_num
  linarith [hmain, h4, key]

/-- Bounds for `∫ t in (2561/1525 : ℝ)..(864189/511850 : ℝ), (5 * t)⁻¹ * log (57431/5000 - 353/100 * t)` by the logarithm series at the midpoint. -/
private theorem in43_lo :
    (0.001834480060 : ℝ) ≤ ∫ t in (2561/1525 : ℝ)..(864189/511850 : ℝ), (5 * t)⁻¹ * log (57431/5000 - 353/100 * t) := by
  have hxr : ∀ t ∈ uIcc (2561/1525 : ℝ) (864189/511850 : ℝ), |((-353/100) : ℝ) * ((105149443/62445700 : ℝ) - t) / ((57431/5000 : ℝ) + ((-353/100) : ℝ) * (105149443/62445700 : ℝ))| ≤ (359051/125000000 : ℝ) := by
    intro t ht
    rw [uIcc_of_le (by norm_num)] at ht
    rw [abs_div, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < (57431/5000 : ℝ) + ((-353/100) : ℝ) * (105149443/62445700 : ℝ)), (by norm_num : |((-353/100) : ℝ)| = (353/100 : ℝ))]
    rw [div_le_iff₀ (by norm_num : (0:ℝ) < (57431/5000 : ℝ) + ((-353/100) : ℝ) * (105149443/62445700 : ℝ))]
    have habs : |105149443/62445700 - t| ≤ (864189/511850 - 2561/1525) / 2 := by
      rw [abs_le]
      constructor <;> linarith [ht.1, ht.2]
    nlinarith [habs, abs_nonneg (105149443/62445700 - t)]
  have hmain := (log_affine_div_bounds (al := (57431/5000 : ℝ)) (be := ((-353/100) : ℝ)) (a := (2561/1525 : ℝ)) (b := (864189/511850 : ℝ)) (c := (105149443/62445700 : ℝ)) (r := (359051/125000000 : ℝ)) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hxr 4).1
  have hconv : (∫ t in (2561/1525 : ℝ)..(864189/511850 : ℝ), log ((57431/5000 : ℝ) + ((-353/100) : ℝ) * t) / t) = ∫ t in (2561/1525 : ℝ)..(864189/511850 : ℝ), log (57431/5000 - 353/100 * t) / t := by
    refine intervalIntegral.integral_congr (fun x _ => ?_)
    have hx : (57431/5000 : ℝ) + ((-353/100) : ℝ) * x = 57431/5000 - 353/100 * x := by ring
    rw [hx]
  rw [hconv] at hmain
  have heq : (∫ t in (2561/1525 : ℝ)..(864189/511850 : ℝ), (5 * t)⁻¹ * log (57431/5000 - 353/100 * t)) = (1/5) * ∫ t in (2561/1525 : ℝ)..(864189/511850 : ℝ), log (57431/5000 - 353/100 * t) / t := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr (fun t ht => ?_)
    rw [Set.uIcc_of_le (by norm_num)] at ht
    have ht0 : t ≠ 0 := by linarith [ht.1]
    field_simp
  rw [heq]
  have hv : log ((57431/5000 : ℝ) + ((-353/100) : ℝ) * (105149443/62445700 : ℝ)) = log (19608287/3538000) := by
    congr 1
    norm_num
  have hr : ((864189/511850 : ℝ) / (2561/1525 : ℝ)) = (52715529/52433914 : ℝ) := by norm_num
  rw [hv, hr] at hmain
  simp only [integral_sub_pow_div (a := (2561/1525 : ℝ)) (b := (864189/511850 : ℝ)) (c := (105149443/62445700 : ℝ)) (by norm_num) (by norm_num)] at hmain
  simp only [Finset.sum_range_succ] at hmain
  norm_num [Nat.choose] at hmain
  have hY := (lg48).1
  have hX := (lg46).1
  have hX0 : (0:ℝ) < log (52715529/52433914) := by
    have h := (lg46).1
    linarith
  have h3 : (10302298274076572723570584656557972593638834505471084361964579728191589/4498413964542548349565519289097911325439453125000000000000000000000000 : ℝ) ≤ (log (19608287/3538000) - (5967338899008965869190820251/30429919189453125000000000000000000000000 : ℝ) - ((-640633337921581203815465809157527/1108714897467180591658145611207500) : ℝ)) := by linarith
  have hAp : (0:ℝ) < (10302298274076572723570584656557972593638834505471084361964579728191589/4498413964542548349565519289097911325439453125000000000000000000000000 : ℝ) := by norm_num
  have hBp : (0:ℝ) < (log (19608287/3538000) - (5967338899008965869190820251/30429919189453125000000000000000000000000 : ℝ) - ((-640633337921581203815465809157527/1108714897467180591658145611207500) : ℝ)) := by linarith [h3, hAp]
  have h4 : (10302298274076572723570584656557972593638834505471084361964579728191589/4498413964542548349565519289097911325439453125000000000000000000000000 : ℝ) * (0.00535648435796992933 : ℝ) ≤ (log (19608287/3538000) - (5967338899008965869190820251/30429919189453125000000000000000000000000 : ℝ) - ((-640633337921581203815465809157527/1108714897467180591658145611207500) : ℝ)) * log (52715529/52433914) := mul_le_mul h3 hX (by norm_num) (le_of_lt hBp)
  have key : (0.001834480060 : ℝ) ≤ (1/5) * ((10302298274076572723570584656557972593638834505471084361964579728191589/4498413964542548349565519289097911325439453125000000000000000000000000 : ℝ) * (535648435796992933/100000000000000000000 : ℝ) - (514730308690709628826914042983/166307234620077088748721841681125 : ℝ)) := by norm_num
  linarith [hmain, h4, key]

/-- Bounds for `∫ t in (2561/1525 : ℝ)..(864189/511850 : ℝ), (5 * t)⁻¹ * log (57431/5000 - 353/100 * t)` by the logarithm series at the midpoint. -/
private theorem in43_hi :
    (∫ t in (2561/1525 : ℝ)..(864189/511850 : ℝ), (5 * t)⁻¹ * log (57431/5000 - 353/100 * t)) ≤ (0.001834480061 : ℝ) := by
  have hxr : ∀ t ∈ uIcc (2561/1525 : ℝ) (864189/511850 : ℝ), |((-353/100) : ℝ) * ((105149443/62445700 : ℝ) - t) / ((57431/5000 : ℝ) + ((-353/100) : ℝ) * (105149443/62445700 : ℝ))| ≤ (359051/125000000 : ℝ) := by
    intro t ht
    rw [uIcc_of_le (by norm_num)] at ht
    rw [abs_div, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < (57431/5000 : ℝ) + ((-353/100) : ℝ) * (105149443/62445700 : ℝ)), (by norm_num : |((-353/100) : ℝ)| = (353/100 : ℝ))]
    rw [div_le_iff₀ (by norm_num : (0:ℝ) < (57431/5000 : ℝ) + ((-353/100) : ℝ) * (105149443/62445700 : ℝ))]
    have habs : |105149443/62445700 - t| ≤ (864189/511850 - 2561/1525) / 2 := by
      rw [abs_le]
      constructor <;> linarith [ht.1, ht.2]
    nlinarith [habs, abs_nonneg (105149443/62445700 - t)]
  have hmain := (log_affine_div_bounds (al := (57431/5000 : ℝ)) (be := ((-353/100) : ℝ)) (a := (2561/1525 : ℝ)) (b := (864189/511850 : ℝ)) (c := (105149443/62445700 : ℝ)) (r := (359051/125000000 : ℝ)) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hxr 4).2
  have hconv : (∫ t in (2561/1525 : ℝ)..(864189/511850 : ℝ), log ((57431/5000 : ℝ) + ((-353/100) : ℝ) * t) / t) = ∫ t in (2561/1525 : ℝ)..(864189/511850 : ℝ), log (57431/5000 - 353/100 * t) / t := by
    refine intervalIntegral.integral_congr (fun x _ => ?_)
    have hx : (57431/5000 : ℝ) + ((-353/100) : ℝ) * x = 57431/5000 - 353/100 * x := by ring
    rw [hx]
  rw [hconv] at hmain
  have heq : (∫ t in (2561/1525 : ℝ)..(864189/511850 : ℝ), (5 * t)⁻¹ * log (57431/5000 - 353/100 * t)) = (1/5) * ∫ t in (2561/1525 : ℝ)..(864189/511850 : ℝ), log (57431/5000 - 353/100 * t) / t := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr (fun t ht => ?_)
    rw [Set.uIcc_of_le (by norm_num)] at ht
    have ht0 : t ≠ 0 := by linarith [ht.1]
    field_simp
  rw [heq]
  have hv : log ((57431/5000 : ℝ) + ((-353/100) : ℝ) * (105149443/62445700 : ℝ)) = log (19608287/3538000) := by
    congr 1
    norm_num
  have hr : ((864189/511850 : ℝ) / (2561/1525 : ℝ)) = (52715529/52433914 : ℝ) := by norm_num
  rw [hv, hr] at hmain
  simp only [integral_sub_pow_div (a := (2561/1525 : ℝ)) (b := (864189/511850 : ℝ)) (c := (105149443/62445700 : ℝ)) (by norm_num) (by norm_num)] at hmain
  simp only [Finset.sum_range_succ] at hmain
  norm_num [Nat.choose] at hmain
  have hY := (lg48).2
  have hX := (lg46).2
  have hX0 : (0:ℝ) < log (52715529/52433914) := by
    have h := (lg46).1
    linarith
  have h3 : (log (19608287/3538000) + (5967338899008965869190820251/30429919189453125000000000000000000000000 : ℝ) - ((-640633337921581203815465809157527/1108714897467180591658145611207500) : ℝ)) ≤ (3434099424692779003652795522637861589413182870227500095937750767686137/1499471321514182783188506429699303775146484375000000000000000000000000 : ℝ) := by linarith
  have hBp : (0:ℝ) < (3434099424692779003652795522637861589413182870227500095937750767686137/1499471321514182783188506429699303775146484375000000000000000000000000 : ℝ) := by norm_num
  have s1 : (log (19608287/3538000) + (5967338899008965869190820251/30429919189453125000000000000000000000000 : ℝ) - ((-640633337921581203815465809157527/1108714897467180591658145611207500) : ℝ)) * log (52715529/52433914) ≤ (3434099424692779003652795522637861589413182870227500095937750767686137/1499471321514182783188506429699303775146484375000000000000000000000000 : ℝ) * log (52715529/52433914) := mul_le_mul_of_nonneg_right h3 (le_of_lt hX0)
  have s2 : (3434099424692779003652795522637861589413182870227500095937750767686137/1499471321514182783188506429699303775146484375000000000000000000000000 : ℝ) * log (52715529/52433914) ≤ (3434099424692779003652795522637861589413182870227500095937750767686137/1499471321514182783188506429699303775146484375000000000000000000000000 : ℝ) * (0.00535648435796992934 : ℝ) := mul_le_mul_of_nonneg_left (by linarith [hX]) (le_of_lt hBp)
  have h4 := le_trans s1 s2
  have key : (1/5) * ((3434099424692779003652795522637861589413182870227500095937750767686137/1499471321514182783188506429699303775146484375000000000000000000000000 : ℝ) * (267824217898496467/50000000000000000000 : ℝ) - (514730308690709628826914042983/166307234620077088748721841681125 : ℝ)) ≤ (0.001834480061 : ℝ) := by norm_num
  linarith [hmain, h4, key]

/-- Bounds for `∫ t in (2561/1525 : ℝ)..(864189/511850 : ℝ), (5 * t)⁻¹ * log (4313/500 - 29/10 * t)` by the logarithm series at the midpoint. -/
private theorem in44_lo :
    (0.001413941871 : ℝ) ≤ ∫ t in (2561/1525 : ℝ)..(864189/511850 : ℝ), (5 * t)⁻¹ * log (4313/500 - 29/10 * t) := by
  have hxr : ∀ t ∈ uIcc (2561/1525 : ℝ) (864189/511850 : ℝ), |((-29/10) : ℝ) * ((105149443/62445700 : ℝ) - t) / ((4313/500 : ℝ) + ((-29/10) : ℝ) * (105149443/62445700 : ℝ))| ≤ (6988467/2000000000 : ℝ) := by
    intro t ht
    rw [uIcc_of_le (by norm_num)] at ht
    rw [abs_div, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < (4313/500 : ℝ) + ((-29/10) : ℝ) * (105149443/62445700 : ℝ)), (by norm_num : |((-29/10) : ℝ)| = (29/10 : ℝ))]
    rw [div_le_iff₀ (by norm_num : (0:ℝ) < (4313/500 : ℝ) + ((-29/10) : ℝ) * (105149443/62445700 : ℝ))]
    have habs : |105149443/62445700 - t| ≤ (864189/511850 - 2561/1525) / 2 := by
      rw [abs_le]
      constructor <;> linarith [ht.1, ht.2]
    nlinarith [habs, abs_nonneg (105149443/62445700 - t)]
  have hmain := (log_affine_div_bounds (al := (4313/500 : ℝ)) (be := ((-29/10) : ℝ)) (a := (2561/1525 : ℝ)) (b := (864189/511850 : ℝ)) (c := (105149443/62445700 : ℝ)) (r := (6988467/2000000000 : ℝ)) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hxr 4).1
  have hconv : (∫ t in (2561/1525 : ℝ)..(864189/511850 : ℝ), log ((4313/500 : ℝ) + ((-29/10) : ℝ) * t) / t) = ∫ t in (2561/1525 : ℝ)..(864189/511850 : ℝ), log (4313/500 - 29/10 * t) / t := by
    refine intervalIntegral.integral_congr (fun x _ => ?_)
    have hx : (4313/500 : ℝ) + ((-29/10) : ℝ) * x = 4313/500 - 29/10 * x := by ring
    rw [hx]
  rw [hconv] at hmain
  have heq : (∫ t in (2561/1525 : ℝ)..(864189/511850 : ℝ), (5 * t)⁻¹ * log (4313/500 - 29/10 * t)) = (1/5) * ∫ t in (2561/1525 : ℝ)..(864189/511850 : ℝ), log (4313/500 - 29/10 * t) / t := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr (fun t ht => ?_)
    rw [Set.uIcc_of_le (by norm_num)] at ht
    have ht0 : t ≠ 0 := by linarith [ht.1]
    field_simp
  rw [heq]
  have hv : log ((4313/500 : ℝ) + ((-29/10) : ℝ) * (105149443/62445700 : ℝ)) = log (16118843/4306600) := by
    congr 1
    norm_num
  have hr : ((864189/511850 : ℝ) / (2561/1525 : ℝ)) = (52715529/52433914 : ℝ) := by norm_num
  rw [hv, hr] at hmain
  simp only [integral_sub_pow_div (a := (2561/1525 : ℝ)) (b := (864189/511850 : ℝ)) (c := (105149443/62445700 : ℝ)) (by norm_num) (by norm_num)] at hmain
  simp only [Finset.sum_range_succ] at hmain
  norm_num [Nat.choose] at hmain
  have hY := (lg49).1
  have hX := (lg46).1
  have hX0 : (0:ℝ) < log (52715529/52433914) := by
    have h := (lg46).1
    linarith
  have h3 : (11555224607260657596131983129534033072733556846084677109179769760154049909479/6457828541157247831128229769183015190384000000000000000000000000000000000000 : ℝ) ≤ (log (16118843/4306600) - (16669001808561650239833591072907107/31888184528000000000000000000000000000000000000 : ℝ) - ((-237699538330958497942150622091367/506286939562742597342403789007500) : ℝ)) := by linarith
  have hAp : (0:ℝ) < (11555224607260657596131983129534033072733556846084677109179769760154049909479/6457828541157247831128229769183015190384000000000000000000000000000000000000 : ℝ) := by norm_num
  have hBp : (0:ℝ) < (log (16118843/4306600) - (16669001808561650239833591072907107/31888184528000000000000000000000000000000000000 : ℝ) - ((-237699538330958497942150622091367/506286939562742597342403789007500) : ℝ)) := by linarith [h3, hAp]
  have h4 : (11555224607260657596131983129534033072733556846084677109179769760154049909479/6457828541157247831128229769183015190384000000000000000000000000000000000000 : ℝ) * (0.00535648435796992933 : ℝ) ≤ (log (16118843/4306600) - (16669001808561650239833591072907107/31888184528000000000000000000000000000000000000 : ℝ) - ((-237699538330958497942150622091367/506286939562742597342403789007500) : ℝ)) * log (52715529/52433914) := mul_le_mul h3 hX (by norm_num) (le_of_lt hBp)
  have key : (0.001413941871 : ℝ) ≤ (1/5) * ((11555224607260657596131983129534033072733556846084677109179769760154049909479/6457828541157247831128229769183015190384000000000000000000000000000000000000 : ℝ) * (535648435796992933/100000000000000000000 : ℝ) - (190984637676364410296853898343/75943040934411389601360568351125 : ℝ)) := by norm_num
  linarith [hmain, h4, key]

/-- Bounds for `∫ t in (2561/1525 : ℝ)..(864189/511850 : ℝ), (5 * t)⁻¹ * log (4313/500 - 29/10 * t)` by the logarithm series at the midpoint. -/
private theorem in44_hi :
    (∫ t in (2561/1525 : ℝ)..(864189/511850 : ℝ), (5 * t)⁻¹ * log (4313/500 - 29/10 * t)) ≤ (0.001413941872 : ℝ) := by
  have hxr : ∀ t ∈ uIcc (2561/1525 : ℝ) (864189/511850 : ℝ), |((-29/10) : ℝ) * ((105149443/62445700 : ℝ) - t) / ((4313/500 : ℝ) + ((-29/10) : ℝ) * (105149443/62445700 : ℝ))| ≤ (6988467/2000000000 : ℝ) := by
    intro t ht
    rw [uIcc_of_le (by norm_num)] at ht
    rw [abs_div, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < (4313/500 : ℝ) + ((-29/10) : ℝ) * (105149443/62445700 : ℝ)), (by norm_num : |((-29/10) : ℝ)| = (29/10 : ℝ))]
    rw [div_le_iff₀ (by norm_num : (0:ℝ) < (4313/500 : ℝ) + ((-29/10) : ℝ) * (105149443/62445700 : ℝ))]
    have habs : |105149443/62445700 - t| ≤ (864189/511850 - 2561/1525) / 2 := by
      rw [abs_le]
      constructor <;> linarith [ht.1, ht.2]
    nlinarith [habs, abs_nonneg (105149443/62445700 - t)]
  have hmain := (log_affine_div_bounds (al := (4313/500 : ℝ)) (be := ((-29/10) : ℝ)) (a := (2561/1525 : ℝ)) (b := (864189/511850 : ℝ)) (c := (105149443/62445700 : ℝ)) (r := (6988467/2000000000 : ℝ)) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hxr 4).2
  have hconv : (∫ t in (2561/1525 : ℝ)..(864189/511850 : ℝ), log ((4313/500 : ℝ) + ((-29/10) : ℝ) * t) / t) = ∫ t in (2561/1525 : ℝ)..(864189/511850 : ℝ), log (4313/500 - 29/10 * t) / t := by
    refine intervalIntegral.integral_congr (fun x _ => ?_)
    have hx : (4313/500 : ℝ) + ((-29/10) : ℝ) * x = 4313/500 - 29/10 * x := by ring
    rw [hx]
  rw [hconv] at hmain
  have heq : (∫ t in (2561/1525 : ℝ)..(864189/511850 : ℝ), (5 * t)⁻¹ * log (4313/500 - 29/10 * t)) = (1/5) * ∫ t in (2561/1525 : ℝ)..(864189/511850 : ℝ), log (4313/500 - 29/10 * t) / t := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr (fun t ht => ?_)
    rw [Set.uIcc_of_le (by norm_num)] at ht
    have ht0 : t ≠ 0 := by linarith [ht.1]
    field_simp
  rw [heq]
  have hv : log ((4313/500 : ℝ) + ((-29/10) : ℝ) * (105149443/62445700 : ℝ)) = log (16118843/4306600) := by
    congr 1
    norm_num
  have hr : ((864189/511850 : ℝ) / (2561/1525 : ℝ)) = (52715529/52433914 : ℝ) := by norm_num
  rw [hv, hr] at hmain
  simp only [integral_sub_pow_div (a := (2561/1525 : ℝ)) (b := (864189/511850 : ℝ)) (c := (105149443/62445700 : ℝ)) (by norm_num) (by norm_num)] at hmain
  simp only [Finset.sum_range_succ] at hmain
  norm_num [Nat.choose] at hmain
  have hY := (lg49).2
  have hX := (lg46).2
  have hX0 : (0:ℝ) < log (52715529/52433914) := by
    have h := (lg46).1
    linarith
  have h3 : (log (16118843/4306600) + (16669001808561650239833591072907107/31888184528000000000000000000000000000000000000 : ℝ) - ((-237699538330958497942150622091367/506286939562742597342403789007500) : ℝ)) ≤ (11555224607267409034525539414358060890214818241471191443021670239845950090521/6457828541157247831128229769183015190384000000000000000000000000000000000000 : ℝ) := by linarith
  have hBp : (0:ℝ) < (11555224607267409034525539414358060890214818241471191443021670239845950090521/6457828541157247831128229769183015190384000000000000000000000000000000000000 : ℝ) := by norm_num
  have s1 : (log (16118843/4306600) + (16669001808561650239833591072907107/31888184528000000000000000000000000000000000000 : ℝ) - ((-237699538330958497942150622091367/506286939562742597342403789007500) : ℝ)) * log (52715529/52433914) ≤ (11555224607267409034525539414358060890214818241471191443021670239845950090521/6457828541157247831128229769183015190384000000000000000000000000000000000000 : ℝ) * log (52715529/52433914) := mul_le_mul_of_nonneg_right h3 (le_of_lt hX0)
  have s2 : (11555224607267409034525539414358060890214818241471191443021670239845950090521/6457828541157247831128229769183015190384000000000000000000000000000000000000 : ℝ) * log (52715529/52433914) ≤ (11555224607267409034525539414358060890214818241471191443021670239845950090521/6457828541157247831128229769183015190384000000000000000000000000000000000000 : ℝ) * (0.00535648435796992934 : ℝ) := mul_le_mul_of_nonneg_left (by linarith [hX]) (le_of_lt hBp)
  have h4 := le_trans s1 s2
  have key : (1/5) * ((11555224607267409034525539414358060890214818241471191443021670239845950090521/6457828541157247831128229769183015190384000000000000000000000000000000000000 : ℝ) * (267824217898496467/50000000000000000000 : ℝ) - (190984637676364410296853898343/75943040934411389601360568351125 : ℝ)) ≤ (0.001413941872 : ℝ) := by norm_num
  linarith [hmain, h4, key]

/-- Bounds for `∫ t in (2561/1525 : ℝ)..(864189/511850 : ℝ), (5 * (227/50 - t))⁻¹ * log (177/50 - t)` by the logarithm series at the midpoint. -/
private theorem in45_lo :
    (0.000390636585 : ℝ) ≤ ∫ t in (2561/1525 : ℝ)..(864189/511850 : ℝ), (5 * (227/50 - t))⁻¹ * log (177/50 - t) := by
  have hxr : ∀ t ∈ uIcc (145961/51185 : ℝ) (349/122 : ℝ), |(1 : ℝ) * ((35670807/12489140 : ℝ) - t) / (((-1) : ℝ) + (1 : ℝ) * (35670807/12489140 : ℝ))| ≤ (4859271/2000000000 : ℝ) := by
    intro t ht
    rw [uIcc_of_le (by norm_num)] at ht
    rw [abs_div, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < ((-1) : ℝ) + (1 : ℝ) * (35670807/12489140 : ℝ)), (by norm_num : |(1 : ℝ)| = (1 : ℝ))]
    rw [div_le_iff₀ (by norm_num : (0:ℝ) < ((-1) : ℝ) + (1 : ℝ) * (35670807/12489140 : ℝ))]
    have habs : |35670807/12489140 - t| ≤ (349/122 - 145961/51185) / 2 := by
      rw [abs_le]
      constructor <;> linarith [ht.1, ht.2]
    nlinarith [habs, abs_nonneg (35670807/12489140 - t)]
  have hmain := (log_affine_div_bounds (al := ((-1) : ℝ)) (be := (1 : ℝ)) (a := (145961/51185 : ℝ)) (b := (349/122 : ℝ)) (c := (35670807/12489140 : ℝ)) (r := (4859271/2000000000 : ℝ)) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hxr 4).1
  have heq : (∫ t in (2561/1525 : ℝ)..(864189/511850 : ℝ), (5 * (227/50 - t))⁻¹ * log (177/50 - t)) = (1/5) * ∫ t in (2561/1525 : ℝ)..(864189/511850 : ℝ), log (177/50 - t) / (227/50 - t) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr (fun t ht => ?_)
    rw [Set.uIcc_of_le (by norm_num)] at ht
    have ht0 : (227/50 : ℝ) - t ≠ 0 := by linarith [ht.2]
    field_simp
  rw [heq]
  have hsub : (∫ t in (2561/1525 : ℝ)..(864189/511850 : ℝ), log (177/50 - t) / (227/50 - t)) = ∫ t in (145961/51185 : ℝ)..(349/122 : ℝ), log (((-1) + t)) / t := by
    have h1 : (∫ t in (2561/1525 : ℝ)..(864189/511850 : ℝ), log (177/50 - t) / (227/50 - t)) = ∫ t in (2561/1525 : ℝ)..(864189/511850 : ℝ), log ((177/50 : ℝ) + ((-1) : ℝ) * t) / (227/50 - t) := by
      refine intervalIntegral.integral_congr (fun x _ => ?_)
      have hx : (177/50 - x) = (177/50 : ℝ) + ((-1) : ℝ) * x := by ring
      rw [hx]
    rw [h1, shift_gen (al := (177/50 : ℝ)) (be := ((-1) : ℝ)) (al2 := ((-1) : ℝ)) (be2 := (1 : ℝ)) (p := (2561/1525 : ℝ)) (q := (864189/511850 : ℝ)) (by intro x; ring)]
    rw [show (227/50 : ℝ) - (864189/511850 : ℝ) = (145961/51185 : ℝ) by norm_num, show (227/50 : ℝ) - (2561/1525 : ℝ) = (349/122 : ℝ) by norm_num]
    try
      refine intervalIntegral.integral_congr (fun x _ => ?_)
      congr 1
      ring
  rw [hsub]
  have hv : log (((-1) : ℝ) + (1 : ℝ) * (35670807/12489140 : ℝ)) = log (23181667/12489140) := by
    congr 1
    norm_num
  have hr : ((349/122 : ℝ) / (145961/51185 : ℝ)) = (17863565/17807242 : ℝ) := by norm_num
  rw [hv, hr] at hmain
  simp only [integral_sub_pow_div (a := (145961/51185 : ℝ)) (b := (349/122 : ℝ)) (c := (35670807/12489140 : ℝ)) (by norm_num) (by norm_num)] at hmain
  simp only [Finset.sum_range_succ] at hmain
  norm_num [Nat.choose] at hmain
  have hY := (lg47).1
  have hX := (lg50).2
  have hX0 : (0:ℝ) < log (17863565/17807242) := by
    have h := (lg50).1
    linarith
  have h3 : ((-43513903683122779559007881585985877394602852277551748772777375804077167251671/9218752788876331466782864797328856960144000000000000000000000000000000000000) : ℝ) ≤ (log (23181667/12489140) - (2709290667511235291972001356205351/31922251664000000000000000000000000000000000000 : ℝ) - (6166948855300367421357275570595/1155150693742908832520613737284 : ℝ)) := by linarith
  have hneg : ((-43513903683122779559007881585985877394602852277551748772777375804077167251671/9218752788876331466782864797328856960144000000000000000000000000000000000000) : ℝ) ≤ 0 := by norm_num
  have s1 : ((-43513903683122779559007881585985877394602852277551748772777375804077167251671/9218752788876331466782864797328856960144000000000000000000000000000000000000) : ℝ) * (0.00315793510401971194 : ℝ) ≤ ((-43513903683122779559007881585985877394602852277551748772777375804077167251671/9218752788876331466782864797328856960144000000000000000000000000000000000000) : ℝ) * log (17863565/17807242) := mul_le_mul_of_nonpos_left (by linarith [hX]) hneg
  have s2 : ((-43513903683122779559007881585985877394602852277551748772777375804077167251671/9218752788876331466782864797328856960144000000000000000000000000000000000000) : ℝ) * log (17863565/17807242) ≤ (log (23181667/12489140) - (2709290667511235291972001356205351/31922251664000000000000000000000000000000000000 : ℝ) - (6166948855300367421357275570595/1155150693742908832520613737284 : ℝ)) * log (17863565/17807242) := mul_le_mul_of_nonneg_right h3 (le_of_lt hX0)
  have h4 := le_trans s1 s2
  have key : (0.000390636585 : ℝ) ≤ (1/5) * (((-43513903683122779559007881585985877394602852277551748772777375804077167251671/9218752788876331466782864797328856960144000000000000000000000000000000000000) : ℝ) * (157896755200985597/50000000000000000000 : ℝ) - ((-43818336047292164945299452929/2599089060921544873171380908889) : ℝ)) := by norm_num
  linarith [hmain, h4, key]

/-- Bounds for `∫ t in (2561/1525 : ℝ)..(864189/511850 : ℝ), (5 * (227/50 - t))⁻¹ * log (177/50 - t)` by the logarithm series at the midpoint. -/
private theorem in45_hi :
    (∫ t in (2561/1525 : ℝ)..(864189/511850 : ℝ), (5 * (227/50 - t))⁻¹ * log (177/50 - t)) ≤ (0.000390636586 : ℝ) := by
  have hxr : ∀ t ∈ uIcc (145961/51185 : ℝ) (349/122 : ℝ), |(1 : ℝ) * ((35670807/12489140 : ℝ) - t) / (((-1) : ℝ) + (1 : ℝ) * (35670807/12489140 : ℝ))| ≤ (4859271/2000000000 : ℝ) := by
    intro t ht
    rw [uIcc_of_le (by norm_num)] at ht
    rw [abs_div, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < ((-1) : ℝ) + (1 : ℝ) * (35670807/12489140 : ℝ)), (by norm_num : |(1 : ℝ)| = (1 : ℝ))]
    rw [div_le_iff₀ (by norm_num : (0:ℝ) < ((-1) : ℝ) + (1 : ℝ) * (35670807/12489140 : ℝ))]
    have habs : |35670807/12489140 - t| ≤ (349/122 - 145961/51185) / 2 := by
      rw [abs_le]
      constructor <;> linarith [ht.1, ht.2]
    nlinarith [habs, abs_nonneg (35670807/12489140 - t)]
  have hmain := (log_affine_div_bounds (al := ((-1) : ℝ)) (be := (1 : ℝ)) (a := (145961/51185 : ℝ)) (b := (349/122 : ℝ)) (c := (35670807/12489140 : ℝ)) (r := (4859271/2000000000 : ℝ)) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hxr 4).2
  have heq : (∫ t in (2561/1525 : ℝ)..(864189/511850 : ℝ), (5 * (227/50 - t))⁻¹ * log (177/50 - t)) = (1/5) * ∫ t in (2561/1525 : ℝ)..(864189/511850 : ℝ), log (177/50 - t) / (227/50 - t) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr (fun t ht => ?_)
    rw [Set.uIcc_of_le (by norm_num)] at ht
    have ht0 : (227/50 : ℝ) - t ≠ 0 := by linarith [ht.2]
    field_simp
  rw [heq]
  have hsub : (∫ t in (2561/1525 : ℝ)..(864189/511850 : ℝ), log (177/50 - t) / (227/50 - t)) = ∫ t in (145961/51185 : ℝ)..(349/122 : ℝ), log (((-1) + t)) / t := by
    have h1 : (∫ t in (2561/1525 : ℝ)..(864189/511850 : ℝ), log (177/50 - t) / (227/50 - t)) = ∫ t in (2561/1525 : ℝ)..(864189/511850 : ℝ), log ((177/50 : ℝ) + ((-1) : ℝ) * t) / (227/50 - t) := by
      refine intervalIntegral.integral_congr (fun x _ => ?_)
      have hx : (177/50 - x) = (177/50 : ℝ) + ((-1) : ℝ) * x := by ring
      rw [hx]
    rw [h1, shift_gen (al := (177/50 : ℝ)) (be := ((-1) : ℝ)) (al2 := ((-1) : ℝ)) (be2 := (1 : ℝ)) (p := (2561/1525 : ℝ)) (q := (864189/511850 : ℝ)) (by intro x; ring)]
    rw [show (227/50 : ℝ) - (864189/511850 : ℝ) = (145961/51185 : ℝ) by norm_num, show (227/50 : ℝ) - (2561/1525 : ℝ) = (349/122 : ℝ) by norm_num]
    try
      refine intervalIntegral.integral_congr (fun x _ => ?_)
      congr 1
      ring
  rw [hsub]
  have hv : log (((-1) : ℝ) + (1 : ℝ) * (35670807/12489140 : ℝ)) = log (23181667/12489140) := by
    congr 1
    norm_num
  have hr : ((349/122 : ℝ) / (145961/51185 : ℝ)) = (17863565/17807242 : ℝ) := by norm_num
  rw [hv, hr] at hmain
  simp only [integral_sub_pow_div (a := (145961/51185 : ℝ)) (b := (349/122 : ℝ)) (c := (35670807/12489140 : ℝ)) (by norm_num) (by norm_num)] at hmain
  simp only [Finset.sum_range_succ] at hmain
  norm_num [Nat.choose] at hmain
  have hY := (lg47).2
  have hX := (lg50).1
  have hX0 : (0:ℝ) < log (17863565/17807242) := by
    have h := (lg50).1
    linarith
  have h3 : (log (23181667/12489140) + (2709290667511235291972001356205351/31922251664000000000000000000000000000000000000 : ℝ) - (6166948855300367421357275570595/1155150693742908832520613737284 : ℝ)) ≤ ((-43513903683121214739418630662097330439534695961175154104769984195922832748329/9218752788876331466782864797328856960144000000000000000000000000000000000000) : ℝ) := by linarith
  have hneg : ((-43513903683121214739418630662097330439534695961175154104769984195922832748329/9218752788876331466782864797328856960144000000000000000000000000000000000000) : ℝ) ≤ 0 := by norm_num
  have s1 : (log (23181667/12489140) + (2709290667511235291972001356205351/31922251664000000000000000000000000000000000000 : ℝ) - (6166948855300367421357275570595/1155150693742908832520613737284 : ℝ)) * log (17863565/17807242) ≤ ((-43513903683121214739418630662097330439534695961175154104769984195922832748329/9218752788876331466782864797328856960144000000000000000000000000000000000000) : ℝ) * log (17863565/17807242) := mul_le_mul_of_nonneg_right h3 (le_of_lt hX0)
  have s2 : ((-43513903683121214739418630662097330439534695961175154104769984195922832748329/9218752788876331466782864797328856960144000000000000000000000000000000000000) : ℝ) * log (17863565/17807242) ≤ ((-43513903683121214739418630662097330439534695961175154104769984195922832748329/9218752788876331466782864797328856960144000000000000000000000000000000000000) : ℝ) * (0.00315793510401971193 : ℝ) := by
    exact mul_le_mul_of_nonpos_left (by linarith [hX]) hneg
  have h4 := le_trans s1 s2
  have key : (1/5) * (((-43513903683121214739418630662097330439534695961175154104769984195922832748329/9218752788876331466782864797328856960144000000000000000000000000000000000000) : ℝ) * (315793510401971193/100000000000000000000 : ℝ) - ((-43818336047292164945299452929/2599089060921544873171380908889) : ℝ)) ≤ (0.000390636586 : ℝ) := by norm_num
  linarith [hmain, h4, key]

/-- Bounds for `∫ t in (2561/1525 : ℝ)..(864189/511850 : ℝ), (5 * (227/50 - t))⁻¹ * log (57431/5000 - 353/100 * t)` by the logarithm series at the midpoint. -/
private theorem in46_lo :
    (0.001081521909 : ℝ) ≤ ∫ t in (2561/1525 : ℝ)..(864189/511850 : ℝ), (5 * (227/50 - t))⁻¹ * log (57431/5000 - 353/100 * t) := by
  have hxr : ∀ t ∈ uIcc (145961/51185 : ℝ) (349/122 : ℝ), |(353/100 : ℝ) * ((35670807/12489140 : ℝ) - t) / (((-227/50) : ℝ) + (353/100 : ℝ) * (35670807/12489140 : ℝ))| ≤ (359051/125000000 : ℝ) := by
    intro t ht
    rw [uIcc_of_le (by norm_num)] at ht
    rw [abs_div, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < ((-227/50) : ℝ) + (353/100 : ℝ) * (35670807/12489140 : ℝ)), (by norm_num : |(353/100 : ℝ)| = (353/100 : ℝ))]
    rw [div_le_iff₀ (by norm_num : (0:ℝ) < ((-227/50) : ℝ) + (353/100 : ℝ) * (35670807/12489140 : ℝ))]
    have habs : |35670807/12489140 - t| ≤ (349/122 - 145961/51185) / 2 := by
      rw [abs_le]
      constructor <;> linarith [ht.1, ht.2]
    nlinarith [habs, abs_nonneg (35670807/12489140 - t)]
  have hmain := (log_affine_div_bounds (al := ((-227/50) : ℝ)) (be := (353/100 : ℝ)) (a := (145961/51185 : ℝ)) (b := (349/122 : ℝ)) (c := (35670807/12489140 : ℝ)) (r := (359051/125000000 : ℝ)) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hxr 4).1
  have heq : (∫ t in (2561/1525 : ℝ)..(864189/511850 : ℝ), (5 * (227/50 - t))⁻¹ * log (57431/5000 - 353/100 * t)) = (1/5) * ∫ t in (2561/1525 : ℝ)..(864189/511850 : ℝ), log (57431/5000 - 353/100 * t) / (227/50 - t) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr (fun t ht => ?_)
    rw [Set.uIcc_of_le (by norm_num)] at ht
    have ht0 : (227/50 : ℝ) - t ≠ 0 := by linarith [ht.2]
    field_simp
  rw [heq]
  have hsub : (∫ t in (2561/1525 : ℝ)..(864189/511850 : ℝ), log (57431/5000 - 353/100 * t) / (227/50 - t)) = ∫ t in (145961/51185 : ℝ)..(349/122 : ℝ), log (((-227/50) + (353/100) * t)) / t := by
    have h1 : (∫ t in (2561/1525 : ℝ)..(864189/511850 : ℝ), log (57431/5000 - 353/100 * t) / (227/50 - t)) = ∫ t in (2561/1525 : ℝ)..(864189/511850 : ℝ), log ((57431/5000 : ℝ) + ((-353/100) : ℝ) * t) / (227/50 - t) := by
      refine intervalIntegral.integral_congr (fun x _ => ?_)
      have hx : (57431/5000 - 353/100 * x) = (57431/5000 : ℝ) + ((-353/100) : ℝ) * x := by ring
      rw [hx]
    rw [h1, shift_gen (al := (57431/5000 : ℝ)) (be := ((-353/100) : ℝ)) (al2 := ((-227/50) : ℝ)) (be2 := (353/100 : ℝ)) (p := (2561/1525 : ℝ)) (q := (864189/511850 : ℝ)) (by intro x; ring)]
    rw [show (227/50 : ℝ) - (864189/511850 : ℝ) = (145961/51185 : ℝ) by norm_num, show (227/50 : ℝ) - (2561/1525 : ℝ) = (349/122 : ℝ) by norm_num]
    try
      refine intervalIntegral.integral_congr (fun x _ => ?_)
      congr 1
      ring
  rw [hsub]
  have hv : log (((-227/50) : ℝ) + (353/100 : ℝ) * (35670807/12489140 : ℝ)) = log (19608287/3538000) := by
    congr 1
    norm_num
  have hr : ((349/122 : ℝ) / (145961/51185 : ℝ)) = (17863565/17807242 : ℝ) := by norm_num
  rw [hv, hr] at hmain
  simp only [integral_sub_pow_div (a := (145961/51185 : ℝ)) (b := (349/122 : ℝ)) (c := (35670807/12489140 : ℝ)) (by norm_num) (by norm_num)] at hmain
  simp only [Finset.sum_range_succ] at hmain
  norm_num [Nat.choose] at hmain
  have hY := (lg48).1
  have hX := (lg50).2
  have hX0 : (0:ℝ) < log (17863565/17807242) := by
    have h := (lg50).1
    linarith
  have h3 : ((-29267767844006370900173393946105745433745540494528915638035420271808411/4498413964542548349565519289097911325439453125000000000000000000000000) : ℝ) ≤ (log (19608287/3538000) - (5967338899008965869190820251/30429919189453125000000000000000000000000 : ℝ) - (4859797332246668347804028966835/591314611982496315551010992644 : ℝ)) := by linarith
  have hneg : ((-29267767844006370900173393946105745433745540494528915638035420271808411/4498413964542548349565519289097911325439453125000000000000000000000000) : ℝ) ≤ 0 := by norm_num
  have s1 : ((-29267767844006370900173393946105745433745540494528915638035420271808411/4498413964542548349565519289097911325439453125000000000000000000000000) : ℝ) * (0.00315793510401971194 : ℝ) ≤ ((-29267767844006370900173393946105745433745540494528915638035420271808411/4498413964542548349565519289097911325439453125000000000000000000000000) : ℝ) * log (17863565/17807242) := mul_le_mul_of_nonpos_left (by linarith [hX]) hneg
  have s2 : ((-29267767844006370900173393946105745433745540494528915638035420271808411/4498413964542548349565519289097911325439453125000000000000000000000000) : ℝ) * log (17863565/17807242) ≤ (log (19608287/3538000) - (5967338899008965869190820251/30429919189453125000000000000000000000000 : ℝ) - (4859797332246668347804028966835/591314611982496315551010992644 : ℝ)) * log (17863565/17807242) := mul_le_mul_of_nonneg_right h3 (le_of_lt hX0)
  have h4 := le_trans s1 s2
  have key : (0.001081521909 : ℝ) ≤ (1/5) * (((-29267767844006370900173393946105745433745540494528915638035420271808411/4498413964542548349565519289097911325439453125000000000000000000000000) : ℝ) * (157896755200985597/50000000000000000000 : ℝ) - ((-34530568206846164077553242129/1330457876960616709989774733449) : ℝ)) := by norm_num
  linarith [hmain, h4, key]

/-- Bounds for `∫ t in (2561/1525 : ℝ)..(864189/511850 : ℝ), (5 * (227/50 - t))⁻¹ * log (57431/5000 - 353/100 * t)` by the logarithm series at the midpoint. -/
private theorem in46_hi :
    (∫ t in (2561/1525 : ℝ)..(864189/511850 : ℝ), (5 * (227/50 - t))⁻¹ * log (57431/5000 - 353/100 * t)) ≤ (0.001081521910 : ℝ) := by
  have hxr : ∀ t ∈ uIcc (145961/51185 : ℝ) (349/122 : ℝ), |(353/100 : ℝ) * ((35670807/12489140 : ℝ) - t) / (((-227/50) : ℝ) + (353/100 : ℝ) * (35670807/12489140 : ℝ))| ≤ (359051/125000000 : ℝ) := by
    intro t ht
    rw [uIcc_of_le (by norm_num)] at ht
    rw [abs_div, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < ((-227/50) : ℝ) + (353/100 : ℝ) * (35670807/12489140 : ℝ)), (by norm_num : |(353/100 : ℝ)| = (353/100 : ℝ))]
    rw [div_le_iff₀ (by norm_num : (0:ℝ) < ((-227/50) : ℝ) + (353/100 : ℝ) * (35670807/12489140 : ℝ))]
    have habs : |35670807/12489140 - t| ≤ (349/122 - 145961/51185) / 2 := by
      rw [abs_le]
      constructor <;> linarith [ht.1, ht.2]
    nlinarith [habs, abs_nonneg (35670807/12489140 - t)]
  have hmain := (log_affine_div_bounds (al := ((-227/50) : ℝ)) (be := (353/100 : ℝ)) (a := (145961/51185 : ℝ)) (b := (349/122 : ℝ)) (c := (35670807/12489140 : ℝ)) (r := (359051/125000000 : ℝ)) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hxr 4).2
  have heq : (∫ t in (2561/1525 : ℝ)..(864189/511850 : ℝ), (5 * (227/50 - t))⁻¹ * log (57431/5000 - 353/100 * t)) = (1/5) * ∫ t in (2561/1525 : ℝ)..(864189/511850 : ℝ), log (57431/5000 - 353/100 * t) / (227/50 - t) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr (fun t ht => ?_)
    rw [Set.uIcc_of_le (by norm_num)] at ht
    have ht0 : (227/50 : ℝ) - t ≠ 0 := by linarith [ht.2]
    field_simp
  rw [heq]
  have hsub : (∫ t in (2561/1525 : ℝ)..(864189/511850 : ℝ), log (57431/5000 - 353/100 * t) / (227/50 - t)) = ∫ t in (145961/51185 : ℝ)..(349/122 : ℝ), log (((-227/50) + (353/100) * t)) / t := by
    have h1 : (∫ t in (2561/1525 : ℝ)..(864189/511850 : ℝ), log (57431/5000 - 353/100 * t) / (227/50 - t)) = ∫ t in (2561/1525 : ℝ)..(864189/511850 : ℝ), log ((57431/5000 : ℝ) + ((-353/100) : ℝ) * t) / (227/50 - t) := by
      refine intervalIntegral.integral_congr (fun x _ => ?_)
      have hx : (57431/5000 - 353/100 * x) = (57431/5000 : ℝ) + ((-353/100) : ℝ) * x := by ring
      rw [hx]
    rw [h1, shift_gen (al := (57431/5000 : ℝ)) (be := ((-353/100) : ℝ)) (al2 := ((-227/50) : ℝ)) (be2 := (353/100 : ℝ)) (p := (2561/1525 : ℝ)) (q := (864189/511850 : ℝ)) (by intro x; ring)]
    rw [show (227/50 : ℝ) - (864189/511850 : ℝ) = (145961/51185 : ℝ) by norm_num, show (227/50 : ℝ) - (2561/1525 : ℝ) = (349/122 : ℝ) by norm_num]
    try
      refine intervalIntegral.integral_congr (fun x _ => ?_)
      congr 1
      ring
  rw [hsub]
  have hv : log (((-227/50) : ℝ) + (353/100 : ℝ) * (35670807/12489140 : ℝ)) = log (19608287/3538000) := by
    congr 1
    norm_num
  have hr : ((349/122 : ℝ) / (145961/51185 : ℝ)) = (17863565/17807242 : ℝ) := by norm_num
  rw [hv, hr] at hmain
  simp only [integral_sub_pow_div (a := (145961/51185 : ℝ)) (b := (349/122 : ℝ)) (c := (35670807/12489140 : ℝ)) (by norm_num) (by norm_num)] at hmain
  simp only [Finset.sum_range_succ] at hmain
  norm_num [Nat.choose] at hmain
  have hY := (lg48).2
  have hX := (lg50).1
  have hX0 : (0:ℝ) < log (17863565/17807242) := by
    have h := (lg50).1
    linarith
  have h3 : (log (19608287/3538000) + (5967338899008965869190820251/30429919189453125000000000000000000000000 : ℝ) - (4859797332246668347804028966835/591314611982496315551010992644 : ℝ)) ≤ ((-29267767844004606612785592034750133259144826389317499712186747696941589/4498413964542548349565519289097911325439453125000000000000000000000000) : ℝ) := by linarith
  have hneg : ((-29267767844004606612785592034750133259144826389317499712186747696941589/4498413964542548349565519289097911325439453125000000000000000000000000) : ℝ) ≤ 0 := by norm_num
  have s1 : (log (19608287/3538000) + (5967338899008965869190820251/30429919189453125000000000000000000000000 : ℝ) - (4859797332246668347804028966835/591314611982496315551010992644 : ℝ)) * log (17863565/17807242) ≤ ((-29267767844004606612785592034750133259144826389317499712186747696941589/4498413964542548349565519289097911325439453125000000000000000000000000) : ℝ) * log (17863565/17807242) := mul_le_mul_of_nonneg_right h3 (le_of_lt hX0)
  have s2 : ((-29267767844004606612785592034750133259144826389317499712186747696941589/4498413964542548349565519289097911325439453125000000000000000000000000) : ℝ) * log (17863565/17807242) ≤ ((-29267767844004606612785592034750133259144826389317499712186747696941589/4498413964542548349565519289097911325439453125000000000000000000000000) : ℝ) * (0.00315793510401971193 : ℝ) := by
    exact mul_le_mul_of_nonpos_left (by linarith [hX]) hneg
  have h4 := le_trans s1 s2
  have key : (1/5) * (((-29267767844004606612785592034750133259144826389317499712186747696941589/4498413964542548349565519289097911325439453125000000000000000000000000) : ℝ) * (315793510401971193/100000000000000000000 : ℝ) - ((-34530568206846164077553242129/1330457876960616709989774733449) : ℝ)) ≤ (0.001081521910 : ℝ) := by norm_num
  linarith [hmain, h4, key]

/-- Bounds for `∫ t in (2561/1525 : ℝ)..(864189/511850 : ℝ), (5 * (227/50 - t))⁻¹ * log (4313/500 - 29/10 * t)` by the logarithm series at the midpoint. -/
private theorem in47_lo :
    (0.000833591512 : ℝ) ≤ ∫ t in (2561/1525 : ℝ)..(864189/511850 : ℝ), (5 * (227/50 - t))⁻¹ * log (4313/500 - 29/10 * t) := by
  have hxr : ∀ t ∈ uIcc (145961/51185 : ℝ) (349/122 : ℝ), |(29/10 : ℝ) * ((35670807/12489140 : ℝ) - t) / (((-227/50) : ℝ) + (29/10 : ℝ) * (35670807/12489140 : ℝ))| ≤ (6988467/2000000000 : ℝ) := by
    intro t ht
    rw [uIcc_of_le (by norm_num)] at ht
    rw [abs_div, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < ((-227/50) : ℝ) + (29/10 : ℝ) * (35670807/12489140 : ℝ)), (by norm_num : |(29/10 : ℝ)| = (29/10 : ℝ))]
    rw [div_le_iff₀ (by norm_num : (0:ℝ) < ((-227/50) : ℝ) + (29/10 : ℝ) * (35670807/12489140 : ℝ))]
    have habs : |35670807/12489140 - t| ≤ (349/122 - 145961/51185) / 2 := by
      rw [abs_le]
      constructor <;> linarith [ht.1, ht.2]
    nlinarith [habs, abs_nonneg (35670807/12489140 - t)]
  have hmain := (log_affine_div_bounds (al := ((-227/50) : ℝ)) (be := (29/10 : ℝ)) (a := (145961/51185 : ℝ)) (b := (349/122 : ℝ)) (c := (35670807/12489140 : ℝ)) (r := (6988467/2000000000 : ℝ)) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hxr 4).1
  have heq : (∫ t in (2561/1525 : ℝ)..(864189/511850 : ℝ), (5 * (227/50 - t))⁻¹ * log (4313/500 - 29/10 * t)) = (1/5) * ∫ t in (2561/1525 : ℝ)..(864189/511850 : ℝ), log (4313/500 - 29/10 * t) / (227/50 - t) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr (fun t ht => ?_)
    rw [Set.uIcc_of_le (by norm_num)] at ht
    have ht0 : (227/50 : ℝ) - t ≠ 0 := by linarith [ht.2]
    field_simp
  rw [heq]
  have hsub : (∫ t in (2561/1525 : ℝ)..(864189/511850 : ℝ), log (4313/500 - 29/10 * t) / (227/50 - t)) = ∫ t in (145961/51185 : ℝ)..(349/122 : ℝ), log (((-227/50) + (29/10) * t)) / t := by
    have h1 : (∫ t in (2561/1525 : ℝ)..(864189/511850 : ℝ), log (4313/500 - 29/10 * t) / (227/50 - t)) = ∫ t in (2561/1525 : ℝ)..(864189/511850 : ℝ), log ((4313/500 : ℝ) + ((-29/10) : ℝ) * t) / (227/50 - t) := by
      refine intervalIntegral.integral_congr (fun x _ => ?_)
      have hx : (4313/500 - 29/10 * x) = (4313/500 : ℝ) + ((-29/10) : ℝ) * x := by ring
      rw [hx]
    rw [h1, shift_gen (al := (4313/500 : ℝ)) (be := ((-29/10) : ℝ)) (al2 := ((-227/50) : ℝ)) (be2 := (29/10 : ℝ)) (p := (2561/1525 : ℝ)) (q := (864189/511850 : ℝ)) (by intro x; ring)]
    rw [show (227/50 : ℝ) - (864189/511850 : ℝ) = (145961/51185 : ℝ) by norm_num, show (227/50 : ℝ) - (2561/1525 : ℝ) = (349/122 : ℝ) by norm_num]
    try
      refine intervalIntegral.integral_congr (fun x _ => ?_)
      congr 1
      ring
  rw [hsub]
  have hv : log (((-227/50) : ℝ) + (29/10 : ℝ) * (35670807/12489140 : ℝ)) = log (16118843/4306600) := by
    congr 1
    norm_num
  have hr : ((349/122 : ℝ) / (145961/51185 : ℝ)) = (17863565/17807242 : ℝ) := by norm_num
  rw [hv, hr] at hmain
  simp only [integral_sub_pow_div (a := (145961/51185 : ℝ)) (b := (349/122 : ℝ)) (c := (35670807/12489140 : ℝ)) (by norm_num) (by norm_num)] at hmain
  simp only [Finset.sum_range_succ] at hmain
  norm_num [Nat.choose] at hmain
  have hY := (lg49).1
  have hX := (lg50).2
  have hX0 : (0:ℝ) < log (17863565/17807242) := by
    have h := (lg50).1
    linarith
  have h3 : ((-27876938032748467280036994050972856676083451184638440963606743413281983363507/2152609513719082610376076589727671730128000000000000000000000000000000000000) : ℝ) ≤ (log (16118843/4306600) - (16669001808561650239833591072907107/31888184528000000000000000000000000000000000000 : ℝ) - (3853218880214864849172591414531/270019701100129385249282020804 : ℝ)) := by linarith
  have hneg : ((-27876938032748467280036994050972856676083451184638440963606743413281983363507/2152609513719082610376076589727671730128000000000000000000000000000000000000) : ℝ) ≤ 0 := by norm_num
  have s1 : ((-27876938032748467280036994050972856676083451184638440963606743413281983363507/2152609513719082610376076589727671730128000000000000000000000000000000000000) : ℝ) * (0.00315793510401971194 : ℝ) ≤ ((-27876938032748467280036994050972856676083451184638440963606743413281983363507/2152609513719082610376076589727671730128000000000000000000000000000000000000) : ℝ) * log (17863565/17807242) := mul_le_mul_of_nonpos_left (by linarith [hX]) hneg
  have s2 : ((-27876938032748467280036994050972856676083451184638440963606743413281983363507/2152609513719082610376076589727671730128000000000000000000000000000000000000) : ℝ) * log (17863565/17807242) ≤ (log (16118843/4306600) - (16669001808561650239833591072907107/31888184528000000000000000000000000000000000000 : ℝ) - (3853218880214864849172591414531/270019701100129385249282020804 : ℝ)) * log (17863565/17807242) := mul_le_mul_of_nonneg_right h3 (le_of_lt hX0)
  have h4 := le_trans s1 s2
  have key : (0.000833591512 : ℝ) ≤ (1/5) * (((-27876938032748467280036994050972856676083451184638440963606743413281983363507/2152609513719082610376076589727671730128000000000000000000000000000000000000) : ℝ) * (157896755200985597/50000000000000000000 : ℝ) - ((-27378476689230795773107313281/607544327475291116810884546809) : ℝ)) := by norm_num
  linarith [hmain, h4, key]

/-- Bounds for `∫ t in (2561/1525 : ℝ)..(864189/511850 : ℝ), (5 * (227/50 - t))⁻¹ * log (4313/500 - 29/10 * t)` by the logarithm series at the midpoint. -/
private theorem in47_hi :
    (∫ t in (2561/1525 : ℝ)..(864189/511850 : ℝ), (5 * (227/50 - t))⁻¹ * log (4313/500 - 29/10 * t)) ≤ (0.000833591513 : ℝ) := by
  have hxr : ∀ t ∈ uIcc (145961/51185 : ℝ) (349/122 : ℝ), |(29/10 : ℝ) * ((35670807/12489140 : ℝ) - t) / (((-227/50) : ℝ) + (29/10 : ℝ) * (35670807/12489140 : ℝ))| ≤ (6988467/2000000000 : ℝ) := by
    intro t ht
    rw [uIcc_of_le (by norm_num)] at ht
    rw [abs_div, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < ((-227/50) : ℝ) + (29/10 : ℝ) * (35670807/12489140 : ℝ)), (by norm_num : |(29/10 : ℝ)| = (29/10 : ℝ))]
    rw [div_le_iff₀ (by norm_num : (0:ℝ) < ((-227/50) : ℝ) + (29/10 : ℝ) * (35670807/12489140 : ℝ))]
    have habs : |35670807/12489140 - t| ≤ (349/122 - 145961/51185) / 2 := by
      rw [abs_le]
      constructor <;> linarith [ht.1, ht.2]
    nlinarith [habs, abs_nonneg (35670807/12489140 - t)]
  have hmain := (log_affine_div_bounds (al := ((-227/50) : ℝ)) (be := (29/10 : ℝ)) (a := (145961/51185 : ℝ)) (b := (349/122 : ℝ)) (c := (35670807/12489140 : ℝ)) (r := (6988467/2000000000 : ℝ)) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hxr 4).2
  have heq : (∫ t in (2561/1525 : ℝ)..(864189/511850 : ℝ), (5 * (227/50 - t))⁻¹ * log (4313/500 - 29/10 * t)) = (1/5) * ∫ t in (2561/1525 : ℝ)..(864189/511850 : ℝ), log (4313/500 - 29/10 * t) / (227/50 - t) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr (fun t ht => ?_)
    rw [Set.uIcc_of_le (by norm_num)] at ht
    have ht0 : (227/50 : ℝ) - t ≠ 0 := by linarith [ht.2]
    field_simp
  rw [heq]
  have hsub : (∫ t in (2561/1525 : ℝ)..(864189/511850 : ℝ), log (4313/500 - 29/10 * t) / (227/50 - t)) = ∫ t in (145961/51185 : ℝ)..(349/122 : ℝ), log (((-227/50) + (29/10) * t)) / t := by
    have h1 : (∫ t in (2561/1525 : ℝ)..(864189/511850 : ℝ), log (4313/500 - 29/10 * t) / (227/50 - t)) = ∫ t in (2561/1525 : ℝ)..(864189/511850 : ℝ), log ((4313/500 : ℝ) + ((-29/10) : ℝ) * t) / (227/50 - t) := by
      refine intervalIntegral.integral_congr (fun x _ => ?_)
      have hx : (4313/500 - 29/10 * x) = (4313/500 : ℝ) + ((-29/10) : ℝ) * x := by ring
      rw [hx]
    rw [h1, shift_gen (al := (4313/500 : ℝ)) (be := ((-29/10) : ℝ)) (al2 := ((-227/50) : ℝ)) (be2 := (29/10 : ℝ)) (p := (2561/1525 : ℝ)) (q := (864189/511850 : ℝ)) (by intro x; ring)]
    rw [show (227/50 : ℝ) - (864189/511850 : ℝ) = (145961/51185 : ℝ) by norm_num, show (227/50 : ℝ) - (2561/1525 : ℝ) = (349/122 : ℝ) by norm_num]
    try
      refine intervalIntegral.integral_congr (fun x _ => ?_)
      congr 1
      ring
  rw [hsub]
  have hv : log (((-227/50) : ℝ) + (29/10 : ℝ) * (35670807/12489140 : ℝ)) = log (16118843/4306600) := by
    congr 1
    norm_num
  have hr : ((349/122 : ℝ) / (145961/51185 : ℝ)) = (17863565/17807242 : ℝ) := by norm_num
  rw [hv, hr] at hmain
  simp only [integral_sub_pow_div (a := (145961/51185 : ℝ)) (b := (349/122 : ℝ)) (c := (35670807/12489140 : ℝ)) (by norm_num) (by norm_num)] at hmain
  simp only [Finset.sum_range_succ] at hmain
  norm_num [Nat.choose] at hmain
  have hY := (lg49).2
  have hX := (lg50).1
  have hX0 : (0:ℝ) < log (17863565/17807242) := by
    have h := (lg50).1
    linarith
  have h3 : (log (16118843/4306600) + (16669001808561650239833591072907107/31888184528000000000000000000000000000000000000 : ℝ) - (3853218880214864849172591414531/270019701100129385249282020804 : ℝ)) ≤ ((-27876938032746216800572475289364847403589697386176269518992776586718016636493/2152609513719082610376076589727671730128000000000000000000000000000000000000) : ℝ) := by linarith
  have hneg : ((-27876938032746216800572475289364847403589697386176269518992776586718016636493/2152609513719082610376076589727671730128000000000000000000000000000000000000) : ℝ) ≤ 0 := by norm_num
  have s1 : (log (16118843/4306600) + (16669001808561650239833591072907107/31888184528000000000000000000000000000000000000 : ℝ) - (3853218880214864849172591414531/270019701100129385249282020804 : ℝ)) * log (17863565/17807242) ≤ ((-27876938032746216800572475289364847403589697386176269518992776586718016636493/2152609513719082610376076589727671730128000000000000000000000000000000000000) : ℝ) * log (17863565/17807242) := mul_le_mul_of_nonneg_right h3 (le_of_lt hX0)
  have s2 : ((-27876938032746216800572475289364847403589697386176269518992776586718016636493/2152609513719082610376076589727671730128000000000000000000000000000000000000) : ℝ) * log (17863565/17807242) ≤ ((-27876938032746216800572475289364847403589697386176269518992776586718016636493/2152609513719082610376076589727671730128000000000000000000000000000000000000) : ℝ) * (0.00315793510401971193 : ℝ) := by
    exact mul_le_mul_of_nonpos_left (by linarith [hX]) hneg
  have h4 := le_trans s1 s2
  have key : (1/5) * (((-27876938032746216800572475289364847403589697386176269518992776586718016636493/2152609513719082610376076589727671730128000000000000000000000000000000000000) : ℝ) * (315793510401971193/100000000000000000000 : ℝ) - ((-27378476689230795773107313281/607544327475291116810884546809) : ℝ)) ≤ (0.000833591513 : ℝ) := by norm_num
  linarith [hmain, h4, key]

/-- Bounds for `∫ t in (864189/511850 : ℝ)..(2291413/1279625 : ℝ), (5 * t)⁻¹ * log (1 + t)` by the logarithm series at the midpoint. -/
private theorem in48_lo :
    (0.011857123731 : ℝ) ≤ ∫ t in (864189/511850 : ℝ)..(2291413/1279625 : ℝ), (5 * t)⁻¹ * log (1 + t) := by
  have hxr : ∀ t ∈ uIcc (864189/511850 : ℝ) (2291413/1279625 : ℝ), |(1 : ℝ) * ((8903771/5118500 : ℝ) - t) / ((1 : ℝ) + (1 : ℝ) * (8903771/5118500 : ℝ))| ≤ (186760761/10000000000 : ℝ) := by
    intro t ht
    rw [uIcc_of_le (by norm_num)] at ht
    rw [abs_div, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < (1 : ℝ) + (1 : ℝ) * (8903771/5118500 : ℝ)), (by norm_num : |(1 : ℝ)| = (1 : ℝ))]
    rw [div_le_iff₀ (by norm_num : (0:ℝ) < (1 : ℝ) + (1 : ℝ) * (8903771/5118500 : ℝ))]
    have habs : |8903771/5118500 - t| ≤ (2291413/1279625 - 864189/511850) / 2 := by
      rw [abs_le]
      constructor <;> linarith [ht.1, ht.2]
    nlinarith [habs, abs_nonneg (8903771/5118500 - t)]
  have hmain := (log_affine_div_bounds (al := (1 : ℝ)) (be := (1 : ℝ)) (a := (864189/511850 : ℝ)) (b := (2291413/1279625 : ℝ)) (c := (8903771/5118500 : ℝ)) (r := (186760761/10000000000 : ℝ)) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hxr 6).1
  have hconv : (∫ t in (864189/511850 : ℝ)..(2291413/1279625 : ℝ), log ((1 : ℝ) + (1 : ℝ) * t) / t) = ∫ t in (864189/511850 : ℝ)..(2291413/1279625 : ℝ), log (1 + t) / t := by
    refine intervalIntegral.integral_congr (fun x _ => ?_)
    have hx : (1 : ℝ) + (1 : ℝ) * x = 1 + x := by ring
    rw [hx]
  rw [hconv] at hmain
  have heq : (∫ t in (864189/511850 : ℝ)..(2291413/1279625 : ℝ), (5 * t)⁻¹ * log (1 + t)) = (1/5) * ∫ t in (864189/511850 : ℝ)..(2291413/1279625 : ℝ), log (1 + t) / t := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr (fun t ht => ?_)
    rw [Set.uIcc_of_le (by norm_num)] at ht
    have ht0 : t ≠ 0 := by linarith [ht.1]
    field_simp
  rw [heq]
  have hv : log ((1 : ℝ) + (1 : ℝ) * (8903771/5118500 : ℝ)) = log (14022271/5118500) := by
    congr 1
    norm_num
  have hr : ((2291413/1279625 : ℝ) / (864189/511850 : ℝ)) = (4582826/4320945 : ℝ) := by norm_num
  rw [hv, hr] at hmain
  simp only [integral_sub_pow_div (a := (864189/511850 : ℝ)) (b := (2291413/1279625 : ℝ)) (c := (8903771/5118500 : ℝ)) (by norm_num) (by norm_num)] at hmain
  simp only [Finset.sum_range_succ] at hmain
  norm_num [Nat.choose] at hmain
  have hY := (lg52).1
  have hX := (lg53).1
  have hX0 : (0:ℝ) < log (4582826/4320945) := by
    have h := (lg53).1
    linarith
  have h3 : (3058794240640052335312574195615798211088284551435572973306619116559461451669026779647595026362059925919913152677/223791598655759965749492961476711678862971706366172757000000000000000000000000000000000000000000000000000000000000 : ℝ) ≤ (log (14022271/5118500) - (7925003163861869518448031658392450194779200052472386014921/9813239239000000000000000000000000000000000000000000000000000000000000 : ℝ) - (453418308629993585920744321846217216341096787/456101381420239449538794560059357947266227260 : ℝ)) := by linarith
  have hAp : (0:ℝ) < (3058794240640052335312574195615798211088284551435572973306619116559461451669026779647595026362059925919913152677/223791598655759965749492961476711678862971706366172757000000000000000000000000000000000000000000000000000000000000 : ℝ) := by norm_num
  have hBp : (0:ℝ) < (log (14022271/5118500) - (7925003163861869518448031658392450194779200052472386014921/9813239239000000000000000000000000000000000000000000000000000000000000 : ℝ) - (453418308629993585920744321846217216341096787/456101381420239449538794560059357947266227260 : ℝ)) := by linarith [h3, hAp]
  have h4 : (3058794240640052335312574195615798211088284551435572973306619116559461451669026779647595026362059925919913152677/223791598655759965749492961476711678862971706366172757000000000000000000000000000000000000000000000000000000000000 : ℝ) * (0.05884171007496260692 : ℝ) ≤ (log (14022271/5118500) - (7925003163861869518448031658392450194779200052472386014921/9813239239000000000000000000000000000000000000000000000000000000000000 : ℝ) - (453418308629993585920744321846217216341096787/456101381420239449538794560059357947266227260 : ℝ)) * log (4582826/4320945) := mul_le_mul h3 hX (by norm_num) (le_of_lt hBp)
  have key : (0.011857123731 : ℝ) ≤ (1/5) * ((3058794240640052335312574195615798211088284551435572973306619116559461451669026779647595026362059925919913152677/223791598655759965749492961476711678862971706366172757000000000000000000000000000000000000000000000000000000000000 : ℝ) * (1471042751874065173/25000000000000000000 : ℝ) - ((-100025371651849103420419827079060362187837838/1710380180325897935770479600222592302248352225) : ℝ)) := by norm_num
  linarith [hmain, h4, key]

/-- Bounds for `∫ t in (864189/511850 : ℝ)..(2291413/1279625 : ℝ), (5 * t)⁻¹ * log (1 + t)` by the logarithm series at the midpoint. -/
private theorem in48_hi :
    (∫ t in (864189/511850 : ℝ)..(2291413/1279625 : ℝ), (5 * t)⁻¹ * log (1 + t)) ≤ (0.011857123732 : ℝ) := by
  have hxr : ∀ t ∈ uIcc (864189/511850 : ℝ) (2291413/1279625 : ℝ), |(1 : ℝ) * ((8903771/5118500 : ℝ) - t) / ((1 : ℝ) + (1 : ℝ) * (8903771/5118500 : ℝ))| ≤ (186760761/10000000000 : ℝ) := by
    intro t ht
    rw [uIcc_of_le (by norm_num)] at ht
    rw [abs_div, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < (1 : ℝ) + (1 : ℝ) * (8903771/5118500 : ℝ)), (by norm_num : |(1 : ℝ)| = (1 : ℝ))]
    rw [div_le_iff₀ (by norm_num : (0:ℝ) < (1 : ℝ) + (1 : ℝ) * (8903771/5118500 : ℝ))]
    have habs : |8903771/5118500 - t| ≤ (2291413/1279625 - 864189/511850) / 2 := by
      rw [abs_le]
      constructor <;> linarith [ht.1, ht.2]
    nlinarith [habs, abs_nonneg (8903771/5118500 - t)]
  have hmain := (log_affine_div_bounds (al := (1 : ℝ)) (be := (1 : ℝ)) (a := (864189/511850 : ℝ)) (b := (2291413/1279625 : ℝ)) (c := (8903771/5118500 : ℝ)) (r := (186760761/10000000000 : ℝ)) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hxr 6).2
  have hconv : (∫ t in (864189/511850 : ℝ)..(2291413/1279625 : ℝ), log ((1 : ℝ) + (1 : ℝ) * t) / t) = ∫ t in (864189/511850 : ℝ)..(2291413/1279625 : ℝ), log (1 + t) / t := by
    refine intervalIntegral.integral_congr (fun x _ => ?_)
    have hx : (1 : ℝ) + (1 : ℝ) * x = 1 + x := by ring
    rw [hx]
  rw [hconv] at hmain
  have heq : (∫ t in (864189/511850 : ℝ)..(2291413/1279625 : ℝ), (5 * t)⁻¹ * log (1 + t)) = (1/5) * ∫ t in (864189/511850 : ℝ)..(2291413/1279625 : ℝ), log (1 + t) / t := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr (fun t ht => ?_)
    rw [Set.uIcc_of_le (by norm_num)] at ht
    have ht0 : t ≠ 0 := by linarith [ht.1]
    field_simp
  rw [heq]
  have hv : log ((1 : ℝ) + (1 : ℝ) * (8903771/5118500 : ℝ)) = log (14022271/5118500) := by
    congr 1
    norm_num
  have hr : ((2291413/1279625 : ℝ) / (864189/511850 : ℝ)) = (4582826/4320945 : ℝ) := by norm_num
  rw [hv, hr] at hmain
  simp only [integral_sub_pow_div (a := (864189/511850 : ℝ)) (b := (2291413/1279625 : ℝ)) (c := (8903771/5118500 : ℝ)) (by norm_num) (by norm_num)] at hmain
  simp only [Finset.sum_range_succ] at hmain
  norm_num [Nat.choose] at hmain
  have hY := (lg52).2
  have hX := (lg53).2
  have hX0 : (0:ℝ) < log (4582826/4320945) := by
    have h := (lg53).1
    linarith
  have h3 : (log (14022271/5118500) + (7925003163861869518448031658392450194779200052472386014921/9813239239000000000000000000000000000000000000000000000000000000000000 : ℝ) - (453418308629993585920744321846217216341096787/456101381420239449538794560059357947266227260 : ℝ)) ≤ (3058794241001512826630206876951444825364113040295162539323810407051930498330973220352404973637940074080086847323/223791598655759965749492961476711678862971706366172757000000000000000000000000000000000000000000000000000000000000 : ℝ) := by linarith
  have hBp : (0:ℝ) < (3058794241001512826630206876951444825364113040295162539323810407051930498330973220352404973637940074080086847323/223791598655759965749492961476711678862971706366172757000000000000000000000000000000000000000000000000000000000000 : ℝ) := by norm_num
  have s1 : (log (14022271/5118500) + (7925003163861869518448031658392450194779200052472386014921/9813239239000000000000000000000000000000000000000000000000000000000000 : ℝ) - (453418308629993585920744321846217216341096787/456101381420239449538794560059357947266227260 : ℝ)) * log (4582826/4320945) ≤ (3058794241001512826630206876951444825364113040295162539323810407051930498330973220352404973637940074080086847323/223791598655759965749492961476711678862971706366172757000000000000000000000000000000000000000000000000000000000000 : ℝ) * log (4582826/4320945) := mul_le_mul_of_nonneg_right h3 (le_of_lt hX0)
  have s2 : (3058794241001512826630206876951444825364113040295162539323810407051930498330973220352404973637940074080086847323/223791598655759965749492961476711678862971706366172757000000000000000000000000000000000000000000000000000000000000 : ℝ) * log (4582826/4320945) ≤ (3058794241001512826630206876951444825364113040295162539323810407051930498330973220352404973637940074080086847323/223791598655759965749492961476711678862971706366172757000000000000000000000000000000000000000000000000000000000000 : ℝ) * (0.05884171007496260693 : ℝ) := mul_le_mul_of_nonneg_left (by linarith [hX]) (le_of_lt hBp)
  have h4 := le_trans s1 s2
  have key : (1/5) * ((3058794241001512826630206876951444825364113040295162539323810407051930498330973220352404973637940074080086847323/223791598655759965749492961476711678862971706366172757000000000000000000000000000000000000000000000000000000000000 : ℝ) * (5884171007496260693/100000000000000000000 : ℝ) - ((-100025371651849103420419827079060362187837838/1710380180325897935770479600222592302248352225) : ℝ)) ≤ (0.011857123732 : ℝ) := by norm_num
  linarith [hmain, h4, key]

/-- Bounds for `∫ t in (864189/511850 : ℝ)..(2291413/1279625 : ℝ), (5 * t)⁻¹ * log (177/50 - t)` by the logarithm series at the midpoint. -/
private theorem in49_lo :
    (0.006922059305 : ℝ) ≤ ∫ t in (864189/511850 : ℝ)..(2291413/1279625 : ℝ), (5 * t)⁻¹ * log (177/50 - t) := by
  have hxr : ∀ t ∈ uIcc (864189/511850 : ℝ) (2291413/1279625 : ℝ), |((-1) : ℝ) * ((8903771/5118500 : ℝ) - t) / ((177/50 : ℝ) + ((-1) : ℝ) * (8903771/5118500 : ℝ))| ≤ (35520967/1250000000 : ℝ) := by
    intro t ht
    rw [uIcc_of_le (by norm_num)] at ht
    rw [abs_div, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < (177/50 : ℝ) + ((-1) : ℝ) * (8903771/5118500 : ℝ)), (by norm_num : |((-1) : ℝ)| = (1 : ℝ))]
    rw [div_le_iff₀ (by norm_num : (0:ℝ) < (177/50 : ℝ) + ((-1) : ℝ) * (8903771/5118500 : ℝ))]
    have habs : |8903771/5118500 - t| ≤ (2291413/1279625 - 864189/511850) / 2 := by
      rw [abs_le]
      constructor <;> linarith [ht.1, ht.2]
    nlinarith [habs, abs_nonneg (8903771/5118500 - t)]
  have hmain := (log_affine_div_bounds (al := (177/50 : ℝ)) (be := ((-1) : ℝ)) (a := (864189/511850 : ℝ)) (b := (2291413/1279625 : ℝ)) (c := (8903771/5118500 : ℝ)) (r := (35520967/1250000000 : ℝ)) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hxr 7).1
  have hconv : (∫ t in (864189/511850 : ℝ)..(2291413/1279625 : ℝ), log ((177/50 : ℝ) + ((-1) : ℝ) * t) / t) = ∫ t in (864189/511850 : ℝ)..(2291413/1279625 : ℝ), log (177/50 - t) / t := by
    refine intervalIntegral.integral_congr (fun x _ => ?_)
    have hx : (177/50 : ℝ) + ((-1) : ℝ) * x = 177/50 - x := by ring
    rw [hx]
  rw [hconv] at hmain
  have heq : (∫ t in (864189/511850 : ℝ)..(2291413/1279625 : ℝ), (5 * t)⁻¹ * log (177/50 - t)) = (1/5) * ∫ t in (864189/511850 : ℝ)..(2291413/1279625 : ℝ), log (177/50 - t) / t := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr (fun t ht => ?_)
    rw [Set.uIcc_of_le (by norm_num)] at ht
    have ht0 : t ≠ 0 := by linarith [ht.1]
    field_simp
  rw [heq]
  have hv : log ((177/50 : ℝ) + ((-1) : ℝ) * (8903771/5118500 : ℝ)) = log (9215719/5118500) := by
    congr 1
    norm_num
  have hr : ((2291413/1279625 : ℝ) / (864189/511850 : ℝ)) = (4582826/4320945 : ℝ) := by norm_num
  rw [hv, hr] at hmain
  simp only [integral_sub_pow_div (a := (864189/511850 : ℝ)) (b := (2291413/1279625 : ℝ)) (c := (8903771/5118500 : ℝ)) (by norm_num) (by norm_num)] at hmain
  simp only [Finset.sum_range_succ] at hmain
  norm_num [Nat.choose] at hmain
  have hY := (lg54).1
  have hX := (lg53).1
  have hX0 : (0:ℝ) < log (4582826/4320945) := by
    have h := (lg53).1
    linarith
  have h3 : (301021439296908311924909981269296180573539440503435381930235156782015989074506889236034339821957216531544866758668193775007/228856220197424156566415232405773567014045705238098782098813056945800781250000000000000000000000000000000000000000000000000 : ℝ) ≤ (log (9215719/5118500) - (2534417984808624298788712603302699847488578585484907732482241/5791087307929992675781250000000000000000000000000000000000000000000000000 : ℝ) - ((-574823747343122559456823768696142163255581113512243/790373924717181123688564885204128258689567642509460) : ℝ)) := by linarith
  have hAp : (0:ℝ) < (301021439296908311924909981269296180573539440503435381930235156782015989074506889236034339821957216531544866758668193775007/228856220197424156566415232405773567014045705238098782098813056945800781250000000000000000000000000000000000000000000000000 : ℝ) := by norm_num
  have hBp : (0:ℝ) < (log (9215719/5118500) - (2534417984808624298788712603302699847488578585484907732482241/5791087307929992675781250000000000000000000000000000000000000000000000000 : ℝ) - ((-574823747343122559456823768696142163255581113512243/790373924717181123688564885204128258689567642509460) : ℝ)) := by linarith [h3, hAp]
  have h4 : (301021439296908311924909981269296180573539440503435381930235156782015989074506889236034339821957216531544866758668193775007/228856220197424156566415232405773567014045705238098782098813056945800781250000000000000000000000000000000000000000000000000 : ℝ) * (0.05884171007496260692 : ℝ) ≤ (log (9215719/5118500) - (2534417984808624298788712603302699847488578585484907732482241/5791087307929992675781250000000000000000000000000000000000000000000000000 : ℝ) - ((-574823747343122559456823768696142163255581113512243/790373924717181123688564885204128258689567642509460) : ℝ)) * log (4582826/4320945) := mul_le_mul h3 hX (by norm_num) (le_of_lt hBp)
  have key : (0.006922059305 : ℝ) ≤ (1/5) * ((301021439296908311924909981269296180573539440503435381930235156782015989074506889236034339821957216531544866758668193775007/228856220197424156566415232405773567014045705238098782098813056945800781250000000000000000000000000000000000000000000000000 : ℝ) * (1471042751874065173/25000000000000000000 : ℝ) - (887693950910077865343489869901101442679854725703874/20747315523826004496824828236608366790601150615873325 : ℝ)) := by norm_num
  linarith [hmain, h4, key]

/-- Bounds for `∫ t in (864189/511850 : ℝ)..(2291413/1279625 : ℝ), (5 * t)⁻¹ * log (177/50 - t)` by the logarithm series at the midpoint. -/
private theorem in49_hi :
    (∫ t in (864189/511850 : ℝ)..(2291413/1279625 : ℝ), (5 * t)⁻¹ * log (177/50 - t)) ≤ (0.006922059306 : ℝ) := by
  have hxr : ∀ t ∈ uIcc (864189/511850 : ℝ) (2291413/1279625 : ℝ), |((-1) : ℝ) * ((8903771/5118500 : ℝ) - t) / ((177/50 : ℝ) + ((-1) : ℝ) * (8903771/5118500 : ℝ))| ≤ (35520967/1250000000 : ℝ) := by
    intro t ht
    rw [uIcc_of_le (by norm_num)] at ht
    rw [abs_div, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < (177/50 : ℝ) + ((-1) : ℝ) * (8903771/5118500 : ℝ)), (by norm_num : |((-1) : ℝ)| = (1 : ℝ))]
    rw [div_le_iff₀ (by norm_num : (0:ℝ) < (177/50 : ℝ) + ((-1) : ℝ) * (8903771/5118500 : ℝ))]
    have habs : |8903771/5118500 - t| ≤ (2291413/1279625 - 864189/511850) / 2 := by
      rw [abs_le]
      constructor <;> linarith [ht.1, ht.2]
    nlinarith [habs, abs_nonneg (8903771/5118500 - t)]
  have hmain := (log_affine_div_bounds (al := (177/50 : ℝ)) (be := ((-1) : ℝ)) (a := (864189/511850 : ℝ)) (b := (2291413/1279625 : ℝ)) (c := (8903771/5118500 : ℝ)) (r := (35520967/1250000000 : ℝ)) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hxr 7).2
  have hconv : (∫ t in (864189/511850 : ℝ)..(2291413/1279625 : ℝ), log ((177/50 : ℝ) + ((-1) : ℝ) * t) / t) = ∫ t in (864189/511850 : ℝ)..(2291413/1279625 : ℝ), log (177/50 - t) / t := by
    refine intervalIntegral.integral_congr (fun x _ => ?_)
    have hx : (177/50 : ℝ) + ((-1) : ℝ) * x = 177/50 - x := by ring
    rw [hx]
  rw [hconv] at hmain
  have heq : (∫ t in (864189/511850 : ℝ)..(2291413/1279625 : ℝ), (5 * t)⁻¹ * log (177/50 - t)) = (1/5) * ∫ t in (864189/511850 : ℝ)..(2291413/1279625 : ℝ), log (177/50 - t) / t := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr (fun t ht => ?_)
    rw [Set.uIcc_of_le (by norm_num)] at ht
    have ht0 : t ≠ 0 := by linarith [ht.1]
    field_simp
  rw [heq]
  have hv : log ((177/50 : ℝ) + ((-1) : ℝ) * (8903771/5118500 : ℝ)) = log (9215719/5118500) := by
    congr 1
    norm_num
  have hr : ((2291413/1279625 : ℝ) / (864189/511850 : ℝ)) = (4582826/4320945 : ℝ) := by norm_num
  rw [hv, hr] at hmain
  simp only [integral_sub_pow_div (a := (864189/511850 : ℝ)) (b := (2291413/1279625 : ℝ)) (c := (8903771/5118500 : ℝ)) (by norm_num) (by norm_num)] at hmain
  simp only [Finset.sum_range_succ] at hmain
  norm_num [Nat.choose] at hmain
  have hY := (lg54).2
  have hX := (lg53).2
  have hX0 : (0:ℝ) < log (4582826/4320945) := by
    have h := (lg53).1
    linarith
  have h3 : (log (9215719/5118500) + (2534417984808624298788712603302699847488578585484907732482241/5791087307929992675781250000000000000000000000000000000000000000000000000 : ℝ) - ((-574823747343122559456823768696142163255581113512243/790373924717181123688564885204128258689567642509460) : ℝ)) ≤ (301021439297108625716151243622702116196267594342507997230049944685085207122199548828540855490542783468455133241331806224993/228856220197424156566415232405773567014045705238098782098813056945800781250000000000000000000000000000000000000000000000000 : ℝ) := by linarith
  have hBp : (0:ℝ) < (301021439297108625716151243622702116196267594342507997230049944685085207122199548828540855490542783468455133241331806224993/228856220197424156566415232405773567014045705238098782098813056945800781250000000000000000000000000000000000000000000000000 : ℝ) := by norm_num
  have s1 : (log (9215719/5118500) + (2534417984808624298788712603302699847488578585484907732482241/5791087307929992675781250000000000000000000000000000000000000000000000000 : ℝ) - ((-574823747343122559456823768696142163255581113512243/790373924717181123688564885204128258689567642509460) : ℝ)) * log (4582826/4320945) ≤ (301021439297108625716151243622702116196267594342507997230049944685085207122199548828540855490542783468455133241331806224993/228856220197424156566415232405773567014045705238098782098813056945800781250000000000000000000000000000000000000000000000000 : ℝ) * log (4582826/4320945) := mul_le_mul_of_nonneg_right h3 (le_of_lt hX0)
  have s2 : (301021439297108625716151243622702116196267594342507997230049944685085207122199548828540855490542783468455133241331806224993/228856220197424156566415232405773567014045705238098782098813056945800781250000000000000000000000000000000000000000000000000 : ℝ) * log (4582826/4320945) ≤ (301021439297108625716151243622702116196267594342507997230049944685085207122199548828540855490542783468455133241331806224993/228856220197424156566415232405773567014045705238098782098813056945800781250000000000000000000000000000000000000000000000000 : ℝ) * (0.05884171007496260693 : ℝ) := mul_le_mul_of_nonneg_left (by linarith [hX]) (le_of_lt hBp)
  have h4 := le_trans s1 s2
  have key : (1/5) * ((301021439297108625716151243622702116196267594342507997230049944685085207122199548828540855490542783468455133241331806224993/228856220197424156566415232405773567014045705238098782098813056945800781250000000000000000000000000000000000000000000000000 : ℝ) * (5884171007496260693/100000000000000000000 : ℝ) - (887693950910077865343489869901101442679854725703874/20747315523826004496824828236608366790601150615873325 : ℝ)) ≤ (0.006922059306 : ℝ) := by norm_num
  linarith [hmain, h4, key]

/-- Bounds for `∫ t in (864189/511850 : ℝ)..(2291413/1279625 : ℝ), (5 * (227/50 - t))⁻¹ * log (177/50 - t)` by the logarithm series at the midpoint. -/
private theorem in50_lo :
    (0.004295607566 : ℝ) ≤ ∫ t in (864189/511850 : ℝ)..(2291413/1279625 : ℝ), (5 * (227/50 - t))⁻¹ * log (177/50 - t) := by
  have hxr : ∀ t ∈ uIcc (7036169/2559250 : ℝ) (145961/51185 : ℝ), |(1 : ℝ) * ((14334219/5118500 : ℝ) - t) / (((-1) : ℝ) + (1 : ℝ) * (14334219/5118500 : ℝ))| ≤ (35520967/1250000000 : ℝ) := by
    intro t ht
    rw [uIcc_of_le (by norm_num)] at ht
    rw [abs_div, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < ((-1) : ℝ) + (1 : ℝ) * (14334219/5118500 : ℝ)), (by norm_num : |(1 : ℝ)| = (1 : ℝ))]
    rw [div_le_iff₀ (by norm_num : (0:ℝ) < ((-1) : ℝ) + (1 : ℝ) * (14334219/5118500 : ℝ))]
    have habs : |14334219/5118500 - t| ≤ (145961/51185 - 7036169/2559250) / 2 := by
      rw [abs_le]
      constructor <;> linarith [ht.1, ht.2]
    nlinarith [habs, abs_nonneg (14334219/5118500 - t)]
  have hmain := (log_affine_div_bounds (al := ((-1) : ℝ)) (be := (1 : ℝ)) (a := (7036169/2559250 : ℝ)) (b := (145961/51185 : ℝ)) (c := (14334219/5118500 : ℝ)) (r := (35520967/1250000000 : ℝ)) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hxr 7).1
  have heq : (∫ t in (864189/511850 : ℝ)..(2291413/1279625 : ℝ), (5 * (227/50 - t))⁻¹ * log (177/50 - t)) = (1/5) * ∫ t in (864189/511850 : ℝ)..(2291413/1279625 : ℝ), log (177/50 - t) / (227/50 - t) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr (fun t ht => ?_)
    rw [Set.uIcc_of_le (by norm_num)] at ht
    have ht0 : (227/50 : ℝ) - t ≠ 0 := by linarith [ht.2]
    field_simp
  rw [heq]
  have hsub : (∫ t in (864189/511850 : ℝ)..(2291413/1279625 : ℝ), log (177/50 - t) / (227/50 - t)) = ∫ t in (7036169/2559250 : ℝ)..(145961/51185 : ℝ), log (((-1) + t)) / t := by
    have h1 : (∫ t in (864189/511850 : ℝ)..(2291413/1279625 : ℝ), log (177/50 - t) / (227/50 - t)) = ∫ t in (864189/511850 : ℝ)..(2291413/1279625 : ℝ), log ((177/50 : ℝ) + ((-1) : ℝ) * t) / (227/50 - t) := by
      refine intervalIntegral.integral_congr (fun x _ => ?_)
      have hx : (177/50 - x) = (177/50 : ℝ) + ((-1) : ℝ) * x := by ring
      rw [hx]
    rw [h1, shift_gen (al := (177/50 : ℝ)) (be := ((-1) : ℝ)) (al2 := ((-1) : ℝ)) (be2 := (1 : ℝ)) (p := (864189/511850 : ℝ)) (q := (2291413/1279625 : ℝ)) (by intro x; ring)]
    rw [show (227/50 : ℝ) - (2291413/1279625 : ℝ) = (7036169/2559250 : ℝ) by norm_num, show (227/50 : ℝ) - (864189/511850 : ℝ) = (145961/51185 : ℝ) by norm_num]
    try
      refine intervalIntegral.integral_congr (fun x _ => ?_)
      congr 1
      ring
  rw [hsub]
  have hv : log (((-1) : ℝ) + (1 : ℝ) * (14334219/5118500 : ℝ)) = log (9215719/5118500) := by
    congr 1
    norm_num
  have hr : ((145961/51185 : ℝ) / (7036169/2559250 : ℝ)) = (7298050/7036169 : ℝ) := by norm_num
  rw [hv, hr] at hmain
  simp only [integral_sub_pow_div (a := (7036169/2559250 : ℝ)) (b := (145961/51185 : ℝ)) (c := (14334219/5118500 : ℝ)) (by norm_num) (by norm_num)] at hmain
  simp only [Finset.sum_range_succ] at hmain
  norm_num [Nat.choose] at hmain
  have hY := (lg54).1
  have hX := (lg55).2
  have hX0 : (0:ℝ) < log (7298050/7036169) := by
    have h := (lg55).1
    linarith
  have h3 : ((-2797036135032493006964986695217602118174760550595007446244737377397671510925493110763965660178042783468455133241331806224993/228856220197424156566415232405773567014045705238098782098813056945800781250000000000000000000000000000000000000000000000000) : ℝ) ≤ (log (9215719/5118500) - (2534417984808624298788712603302699847488578585484907732482241/5791087307929992675781250000000000000000000000000000000000000000000000000 : ℝ) - (10124574861574735365740612875544140478193025637250957/790373924717181123688564885204128258689567642509460 : ℝ)) := by linarith
  have hneg : ((-2797036135032493006964986695217602118174760550595007446244737377397671510925493110763965660178042783468455133241331806224993/228856220197424156566415232405773567014045705238098782098813056945800781250000000000000000000000000000000000000000000000000) : ℝ) ≤ 0 := by norm_num
  have s1 : ((-2797036135032493006964986695217602118174760550595007446244737377397671510925493110763965660178042783468455133241331806224993/228856220197424156566415232405773567014045705238098782098813056945800781250000000000000000000000000000000000000000000000000) : ℝ) * (0.03654334326687745021 : ℝ) ≤ ((-2797036135032493006964986695217602118174760550595007446244737377397671510925493110763965660178042783468455133241331806224993/228856220197424156566415232405773567014045705238098782098813056945800781250000000000000000000000000000000000000000000000000) : ℝ) * log (7298050/7036169) := mul_le_mul_of_nonpos_left (by linarith [hX]) hneg
  have s2 : ((-2797036135032493006964986695217602118174760550595007446244737377397671510925493110763965660178042783468455133241331806224993/228856220197424156566415232405773567014045705238098782098813056945800781250000000000000000000000000000000000000000000000000) : ℝ) * log (7298050/7036169) ≤ (log (9215719/5118500) - (2534417984808624298788712603302699847488578585484907732482241/5791087307929992675781250000000000000000000000000000000000000000000000000 : ℝ) - (10124574861574735365740612875544140478193025637250957/790373924717181123688564885204128258689567642509460 : ℝ)) * log (7298050/7036169) := mul_le_mul_of_nonneg_right h3 (le_of_lt hX0)
  have h4 := le_trans s1 s2
  have key : (0.004295607566 : ℝ) ≤ (1/5) * (((-2797036135032493006964986695217602118174760550595007446244737377397671510925493110763965660178042783468455133241331806224993/228856220197424156566415232405773567014045705238098782098813056945800781250000000000000000000000000000000000000000000000000) : ℝ) * (3654334326687745021/100000000000000000000 : ℝ) - ((-29135682962910868839581728298784197456047522378835122/62241946571478013490474484709825100371803451847619975) : ℝ)) := by norm_num
  linarith [hmain, h4, key]

/-- Bounds for `∫ t in (864189/511850 : ℝ)..(2291413/1279625 : ℝ), (5 * (227/50 - t))⁻¹ * log (177/50 - t)` by the logarithm series at the midpoint. -/
private theorem in50_hi :
    (∫ t in (864189/511850 : ℝ)..(2291413/1279625 : ℝ), (5 * (227/50 - t))⁻¹ * log (177/50 - t)) ≤ (0.004295607567 : ℝ) := by
  have hxr : ∀ t ∈ uIcc (7036169/2559250 : ℝ) (145961/51185 : ℝ), |(1 : ℝ) * ((14334219/5118500 : ℝ) - t) / (((-1) : ℝ) + (1 : ℝ) * (14334219/5118500 : ℝ))| ≤ (35520967/1250000000 : ℝ) := by
    intro t ht
    rw [uIcc_of_le (by norm_num)] at ht
    rw [abs_div, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < ((-1) : ℝ) + (1 : ℝ) * (14334219/5118500 : ℝ)), (by norm_num : |(1 : ℝ)| = (1 : ℝ))]
    rw [div_le_iff₀ (by norm_num : (0:ℝ) < ((-1) : ℝ) + (1 : ℝ) * (14334219/5118500 : ℝ))]
    have habs : |14334219/5118500 - t| ≤ (145961/51185 - 7036169/2559250) / 2 := by
      rw [abs_le]
      constructor <;> linarith [ht.1, ht.2]
    nlinarith [habs, abs_nonneg (14334219/5118500 - t)]
  have hmain := (log_affine_div_bounds (al := ((-1) : ℝ)) (be := (1 : ℝ)) (a := (7036169/2559250 : ℝ)) (b := (145961/51185 : ℝ)) (c := (14334219/5118500 : ℝ)) (r := (35520967/1250000000 : ℝ)) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hxr 7).2
  have heq : (∫ t in (864189/511850 : ℝ)..(2291413/1279625 : ℝ), (5 * (227/50 - t))⁻¹ * log (177/50 - t)) = (1/5) * ∫ t in (864189/511850 : ℝ)..(2291413/1279625 : ℝ), log (177/50 - t) / (227/50 - t) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr (fun t ht => ?_)
    rw [Set.uIcc_of_le (by norm_num)] at ht
    have ht0 : (227/50 : ℝ) - t ≠ 0 := by linarith [ht.2]
    field_simp
  rw [heq]
  have hsub : (∫ t in (864189/511850 : ℝ)..(2291413/1279625 : ℝ), log (177/50 - t) / (227/50 - t)) = ∫ t in (7036169/2559250 : ℝ)..(145961/51185 : ℝ), log (((-1) + t)) / t := by
    have h1 : (∫ t in (864189/511850 : ℝ)..(2291413/1279625 : ℝ), log (177/50 - t) / (227/50 - t)) = ∫ t in (864189/511850 : ℝ)..(2291413/1279625 : ℝ), log ((177/50 : ℝ) + ((-1) : ℝ) * t) / (227/50 - t) := by
      refine intervalIntegral.integral_congr (fun x _ => ?_)
      have hx : (177/50 - x) = (177/50 : ℝ) + ((-1) : ℝ) * x := by ring
      rw [hx]
    rw [h1, shift_gen (al := (177/50 : ℝ)) (be := ((-1) : ℝ)) (al2 := ((-1) : ℝ)) (be2 := (1 : ℝ)) (p := (864189/511850 : ℝ)) (q := (2291413/1279625 : ℝ)) (by intro x; ring)]
    rw [show (227/50 : ℝ) - (2291413/1279625 : ℝ) = (7036169/2559250 : ℝ) by norm_num, show (227/50 : ℝ) - (864189/511850 : ℝ) = (145961/51185 : ℝ) by norm_num]
    try
      refine intervalIntegral.integral_congr (fun x _ => ?_)
      congr 1
      ring
  rw [hsub]
  have hv : log (((-1) : ℝ) + (1 : ℝ) * (14334219/5118500 : ℝ)) = log (9215719/5118500) := by
    congr 1
    norm_num
  have hr : ((145961/51185 : ℝ) / (7036169/2559250 : ℝ)) = (7298050/7036169 : ℝ) := by norm_num
  rw [hv, hr] at hmain
  simp only [integral_sub_pow_div (a := (7036169/2559250 : ℝ)) (b := (145961/51185 : ℝ)) (c := (14334219/5118500 : ℝ)) (by norm_num) (by norm_num)] at hmain
  simp only [Finset.sum_range_succ] at hmain
  norm_num [Nat.choose] at hmain
  have hY := (lg54).2
  have hX := (lg55).1
  have hX0 : (0:ℝ) < log (7298050/7036169) := by
    have h := (lg55).1
    linarith
  have h3 : (log (9215719/5118500) + (2534417984808624298788712603302699847488578585484907732482241/5791087307929992675781250000000000000000000000000000000000000000000000000 : ℝ) - (10124574861574735365740612875544140478193025637250957/790373924717181123688564885204128258689567642509460 : ℝ)) ≤ ((-2797036135032292693173745432864196182552032396755934830944922589494602292877800451171459144509457216531544866758668193775007/228856220197424156566415232405773567014045705238098782098813056945800781250000000000000000000000000000000000000000000000000) : ℝ) := by linarith
  have hneg : ((-2797036135032292693173745432864196182552032396755934830944922589494602292877800451171459144509457216531544866758668193775007/228856220197424156566415232405773567014045705238098782098813056945800781250000000000000000000000000000000000000000000000000) : ℝ) ≤ 0 := by norm_num
  have s1 : (log (9215719/5118500) + (2534417984808624298788712603302699847488578585484907732482241/5791087307929992675781250000000000000000000000000000000000000000000000000 : ℝ) - (10124574861574735365740612875544140478193025637250957/790373924717181123688564885204128258689567642509460 : ℝ)) * log (7298050/7036169) ≤ ((-2797036135032292693173745432864196182552032396755934830944922589494602292877800451171459144509457216531544866758668193775007/228856220197424156566415232405773567014045705238098782098813056945800781250000000000000000000000000000000000000000000000000) : ℝ) * log (7298050/7036169) := mul_le_mul_of_nonneg_right h3 (le_of_lt hX0)
  have s2 : ((-2797036135032292693173745432864196182552032396755934830944922589494602292877800451171459144509457216531544866758668193775007/228856220197424156566415232405773567014045705238098782098813056945800781250000000000000000000000000000000000000000000000000) : ℝ) * log (7298050/7036169) ≤ ((-2797036135032292693173745432864196182552032396755934830944922589494602292877800451171459144509457216531544866758668193775007/228856220197424156566415232405773567014045705238098782098813056945800781250000000000000000000000000000000000000000000000000) : ℝ) * (0.03654334326687745020 : ℝ) := by
    exact mul_le_mul_of_nonpos_left (by linarith [hX]) hneg
  have h4 := le_trans s1 s2
  have key : (1/5) * (((-2797036135032292693173745432864196182552032396755934830944922589494602292877800451171459144509457216531544866758668193775007/228856220197424156566415232405773567014045705238098782098813056945800781250000000000000000000000000000000000000000000000000) : ℝ) * (182716716334387251/5000000000000000000 : ℝ) - ((-29135682962910868839581728298784197456047522378835122/62241946571478013490474484709825100371803451847619975) : ℝ)) ≤ (0.004295607567 : ℝ) := by norm_num
  linarith [hmain, h4, key]

/-- Bounds for `∫ t in (2291413/1279625 : ℝ)..(4844707/2559250 : ℝ), (5 * t)⁻¹ * log (1 + t)` by the logarithm series at the midpoint. -/
private theorem in51_lo :
    (0.011605834287 : ℝ) ≤ ∫ t in (2291413/1279625 : ℝ)..(4844707/2559250 : ℝ), (5 * t)⁻¹ * log (1 + t) := by
  have hxr : ∀ t ∈ uIcc (2291413/1279625 : ℝ) (4844707/2559250 : ℝ), |(1 : ℝ) * ((9427533/5118500 : ℝ) - t) / ((1 : ℝ) + (1 : ℝ) * (9427533/5118500 : ℝ))| ≤ (45009007/2500000000 : ℝ) := by
    intro t ht
    rw [uIcc_of_le (by norm_num)] at ht
    rw [abs_div, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < (1 : ℝ) + (1 : ℝ) * (9427533/5118500 : ℝ)), (by norm_num : |(1 : ℝ)| = (1 : ℝ))]
    rw [div_le_iff₀ (by norm_num : (0:ℝ) < (1 : ℝ) + (1 : ℝ) * (9427533/5118500 : ℝ))]
    have habs : |9427533/5118500 - t| ≤ (4844707/2559250 - 2291413/1279625) / 2 := by
      rw [abs_le]
      constructor <;> linarith [ht.1, ht.2]
    nlinarith [habs, abs_nonneg (9427533/5118500 - t)]
  have hmain := (log_affine_div_bounds (al := (1 : ℝ)) (be := (1 : ℝ)) (a := (2291413/1279625 : ℝ)) (b := (4844707/2559250 : ℝ)) (c := (9427533/5118500 : ℝ)) (r := (45009007/2500000000 : ℝ)) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hxr 6).1
  have hconv : (∫ t in (2291413/1279625 : ℝ)..(4844707/2559250 : ℝ), log ((1 : ℝ) + (1 : ℝ) * t) / t) = ∫ t in (2291413/1279625 : ℝ)..(4844707/2559250 : ℝ), log (1 + t) / t := by
    refine intervalIntegral.integral_congr (fun x _ => ?_)
    have hx : (1 : ℝ) + (1 : ℝ) * x = 1 + x := by ring
    rw [hx]
  rw [hconv] at hmain
  have heq : (∫ t in (2291413/1279625 : ℝ)..(4844707/2559250 : ℝ), (5 * t)⁻¹ * log (1 + t)) = (1/5) * ∫ t in (2291413/1279625 : ℝ)..(4844707/2559250 : ℝ), log (1 + t) / t := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr (fun t ht => ?_)
    rw [Set.uIcc_of_le (by norm_num)] at ht
    have ht0 : t ≠ 0 := by linarith [ht.1]
    field_simp
  rw [heq]
  have hv : log ((1 : ℝ) + (1 : ℝ) * (9427533/5118500 : ℝ)) = log (14546033/5118500) := by
    congr 1
    norm_num
  have hr : ((4844707/2559250 : ℝ) / (2291413/1279625 : ℝ)) = (4844707/4582826 : ℝ) := by norm_num
  rw [hv, hr] at hmain
  simp only [integral_sub_pow_div (a := (2291413/1279625 : ℝ)) (b := (4844707/2559250 : ℝ)) (c := (9427533/5118500 : ℝ)) (by norm_num) (by norm_num)] at hmain
  simp only [Finset.sum_range_succ] at hmain
  norm_num [Nat.choose] at hmain
  have hY := (lg56).1
  have hX := (lg57).1
  have hX0 : (0:ℝ) < log (4844707/4582826) := by
    have h := (lg57).1
    linarith
  have h3 : (92129541218521240235507703887426092411147719304118362256325259680709862564042207646179931774451634357778833/5677502918632018139752338471339200127820821468439261962890625000000000000000000000000000000000000000000000000 : ℝ) ≤ (log (14546033/5118500) - (374193311719575308891564641447707642898419240554710543/599363035400390625000000000000000000000000000000000000000000000000 : ℝ) - (194799382534244168254817451669236753304902481/189451220155386910622572523455326287818719380 : ℝ)) := by linarith
  have hAp : (0:ℝ) < (92129541218521240235507703887426092411147719304118362256325259680709862564042207646179931774451634357778833/5677502918632018139752338471339200127820821468439261962890625000000000000000000000000000000000000000000000000 : ℝ) := by norm_num
  have hBp : (0:ℝ) < (log (14546033/5118500) - (374193311719575308891564641447707642898419240554710543/599363035400390625000000000000000000000000000000000000000000000000 : ℝ) - (194799382534244168254817451669236753304902481/189451220155386910622572523455326287818719380 : ℝ)) := by linarith [h3, hAp]
  have h4 : (92129541218521240235507703887426092411147719304118362256325259680709862564042207646179931774451634357778833/5677502918632018139752338471339200127820821468439261962890625000000000000000000000000000000000000000000000000 : ℝ) * (0.05557093038916900323 : ℝ) ≤ (log (14546033/5118500) - (374193311719575308891564641447707642898419240554710543/599363035400390625000000000000000000000000000000000000000000000000 : ℝ) - (194799382534244168254817451669236753304902481/189451220155386910622572523455326287818719380 : ℝ)) * log (4844707/4582826) := mul_le_mul h3 hX (by norm_num) (le_of_lt hBp)
  have key : (0.011605834287 : ℝ) ≤ (1/5) * ((92129541218521240235507703887426092411147719304118362256325259680709862564042207646179931774451634357778833/5677502918632018139752338471339200127820821468439261962890625000000000000000000000000000000000000000000000000 : ℝ) * (5557093038916900323/100000000000000000000 : ℝ) - ((-121757158033938125078479764067742062178755994/2131326226748102744503940888872420737960593025) : ℝ)) := by norm_num
  linarith [hmain, h4, key]

/-- Bounds for `∫ t in (2291413/1279625 : ℝ)..(4844707/2559250 : ℝ), (5 * t)⁻¹ * log (1 + t)` by the logarithm series at the midpoint. -/
private theorem in51_hi :
    (∫ t in (2291413/1279625 : ℝ)..(4844707/2559250 : ℝ), (5 * t)⁻¹ * log (1 + t)) ≤ (0.011605834288 : ℝ) := by
  have hxr : ∀ t ∈ uIcc (2291413/1279625 : ℝ) (4844707/2559250 : ℝ), |(1 : ℝ) * ((9427533/5118500 : ℝ) - t) / ((1 : ℝ) + (1 : ℝ) * (9427533/5118500 : ℝ))| ≤ (45009007/2500000000 : ℝ) := by
    intro t ht
    rw [uIcc_of_le (by norm_num)] at ht
    rw [abs_div, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < (1 : ℝ) + (1 : ℝ) * (9427533/5118500 : ℝ)), (by norm_num : |(1 : ℝ)| = (1 : ℝ))]
    rw [div_le_iff₀ (by norm_num : (0:ℝ) < (1 : ℝ) + (1 : ℝ) * (9427533/5118500 : ℝ))]
    have habs : |9427533/5118500 - t| ≤ (4844707/2559250 - 2291413/1279625) / 2 := by
      rw [abs_le]
      constructor <;> linarith [ht.1, ht.2]
    nlinarith [habs, abs_nonneg (9427533/5118500 - t)]
  have hmain := (log_affine_div_bounds (al := (1 : ℝ)) (be := (1 : ℝ)) (a := (2291413/1279625 : ℝ)) (b := (4844707/2559250 : ℝ)) (c := (9427533/5118500 : ℝ)) (r := (45009007/2500000000 : ℝ)) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hxr 6).2
  have hconv : (∫ t in (2291413/1279625 : ℝ)..(4844707/2559250 : ℝ), log ((1 : ℝ) + (1 : ℝ) * t) / t) = ∫ t in (2291413/1279625 : ℝ)..(4844707/2559250 : ℝ), log (1 + t) / t := by
    refine intervalIntegral.integral_congr (fun x _ => ?_)
    have hx : (1 : ℝ) + (1 : ℝ) * x = 1 + x := by ring
    rw [hx]
  rw [hconv] at hmain
  have heq : (∫ t in (2291413/1279625 : ℝ)..(4844707/2559250 : ℝ), (5 * t)⁻¹ * log (1 + t)) = (1/5) * ∫ t in (2291413/1279625 : ℝ)..(4844707/2559250 : ℝ), log (1 + t) / t := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr (fun t ht => ?_)
    rw [Set.uIcc_of_le (by norm_num)] at ht
    have ht0 : t ≠ 0 := by linarith [ht.1]
    field_simp
  rw [heq]
  have hv : log ((1 : ℝ) + (1 : ℝ) * (9427533/5118500 : ℝ)) = log (14546033/5118500) := by
    congr 1
    norm_num
  have hr : ((4844707/2559250 : ℝ) / (2291413/1279625 : ℝ)) = (4844707/4582826 : ℝ) := by norm_num
  rw [hv, hr] at hmain
  simp only [integral_sub_pow_div (a := (2291413/1279625 : ℝ)) (b := (4844707/2559250 : ℝ)) (c := (9427533/5118500 : ℝ)) (by norm_num) (by norm_num)] at hmain
  simp only [Finset.sum_range_succ] at hmain
  norm_num [Nat.choose] at hmain
  have hY := (lg56).2
  have hX := (lg57).2
  have hX0 : (0:ℝ) < log (4844707/4582826) := by
    have h := (lg57).1
    linarith
  have h3 : (log (14546033/5118500) + (374193311719575308891564641447707642898419240554710543/599363035400390625000000000000000000000000000000000000000000000000 : ℝ) - (194799382534244168254817451669236753304902481/189451220155386910622572523455326287818719380 : ℝ)) ≤ (92129541225610378240208591357258057521615909412234357278262830681911365463301542353820068225548365642221167/5677502918632018139752338471339200127820821468439261962890625000000000000000000000000000000000000000000000000 : ℝ) := by linarith
  have hBp : (0:ℝ) < (92129541225610378240208591357258057521615909412234357278262830681911365463301542353820068225548365642221167/5677502918632018139752338471339200127820821468439261962890625000000000000000000000000000000000000000000000000 : ℝ) := by norm_num
  have s1 : (log (14546033/5118500) + (374193311719575308891564641447707642898419240554710543/599363035400390625000000000000000000000000000000000000000000000000 : ℝ) - (194799382534244168254817451669236753304902481/189451220155386910622572523455326287818719380 : ℝ)) * log (4844707/4582826) ≤ (92129541225610378240208591357258057521615909412234357278262830681911365463301542353820068225548365642221167/5677502918632018139752338471339200127820821468439261962890625000000000000000000000000000000000000000000000000 : ℝ) * log (4844707/4582826) := mul_le_mul_of_nonneg_right h3 (le_of_lt hX0)
  have s2 : (92129541225610378240208591357258057521615909412234357278262830681911365463301542353820068225548365642221167/5677502918632018139752338471339200127820821468439261962890625000000000000000000000000000000000000000000000000 : ℝ) * log (4844707/4582826) ≤ (92129541225610378240208591357258057521615909412234357278262830681911365463301542353820068225548365642221167/5677502918632018139752338471339200127820821468439261962890625000000000000000000000000000000000000000000000000 : ℝ) * (0.05557093038916900324 : ℝ) := mul_le_mul_of_nonneg_left (by linarith [hX]) (le_of_lt hBp)
  have h4 := le_trans s1 s2
  have key : (1/5) * ((92129541225610378240208591357258057521615909412234357278262830681911365463301542353820068225548365642221167/5677502918632018139752338471339200127820821468439261962890625000000000000000000000000000000000000000000000000 : ℝ) * (1389273259729225081/25000000000000000000 : ℝ) - ((-121757158033938125078479764067742062178755994/2131326226748102744503940888872420737960593025) : ℝ)) ≤ (0.011605834288 : ℝ) := by norm_num
  linarith [hmain, h4, key]

/-- Bounds for `∫ t in (2291413/1279625 : ℝ)..(4844707/2559250 : ℝ), (5 * t)⁻¹ * log (177/50 - t)` by the logarithm series at the midpoint. -/
private theorem in52_lo :
    (0.005886788794 : ℝ) ≤ ∫ t in (2291413/1279625 : ℝ)..(4844707/2559250 : ℝ), (5 * t)⁻¹ * log (177/50 - t) := by
  have hxr : ∀ t ∈ uIcc (2291413/1279625 : ℝ) (4844707/2559250 : ℝ), |((-1) : ℝ) * ((9427533/5118500 : ℝ) - t) / ((177/50 : ℝ) + ((-1) : ℝ) * (9427533/5118500 : ℝ))| ≤ (301291183/10000000000 : ℝ) := by
    intro t ht
    rw [uIcc_of_le (by norm_num)] at ht
    rw [abs_div, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < (177/50 : ℝ) + ((-1) : ℝ) * (9427533/5118500 : ℝ)), (by norm_num : |((-1) : ℝ)| = (1 : ℝ))]
    rw [div_le_iff₀ (by norm_num : (0:ℝ) < (177/50 : ℝ) + ((-1) : ℝ) * (9427533/5118500 : ℝ))]
    have habs : |9427533/5118500 - t| ≤ (4844707/2559250 - 2291413/1279625) / 2 := by
      rw [abs_le]
      constructor <;> linarith [ht.1, ht.2]
    nlinarith [habs, abs_nonneg (9427533/5118500 - t)]
  have hmain := (log_affine_div_bounds (al := (177/50 : ℝ)) (be := ((-1) : ℝ)) (a := (2291413/1279625 : ℝ)) (b := (4844707/2559250 : ℝ)) (c := (9427533/5118500 : ℝ)) (r := (301291183/10000000000 : ℝ)) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hxr 7).1
  have hconv : (∫ t in (2291413/1279625 : ℝ)..(4844707/2559250 : ℝ), log ((177/50 : ℝ) + ((-1) : ℝ) * t) / t) = ∫ t in (2291413/1279625 : ℝ)..(4844707/2559250 : ℝ), log (177/50 - t) / t := by
    refine intervalIntegral.integral_congr (fun x _ => ?_)
    have hx : (177/50 : ℝ) + ((-1) : ℝ) * x = 177/50 - x := by ring
    rw [hx]
  rw [hconv] at hmain
  have heq : (∫ t in (2291413/1279625 : ℝ)..(4844707/2559250 : ℝ), (5 * t)⁻¹ * log (177/50 - t)) = (1/5) * ∫ t in (2291413/1279625 : ℝ)..(4844707/2559250 : ℝ), log (177/50 - t) / t := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr (fun t ht => ?_)
    rw [Set.uIcc_of_le (by norm_num)] at ht
    have ht0 : t ≠ 0 := by linarith [ht.1]
    field_simp
  rw [heq]
  have hv : log ((177/50 : ℝ) + ((-1) : ℝ) * (9427533/5118500 : ℝ)) = log (8691957/5118500) := by
    congr 1
    norm_num
  have hr : ((4844707/2559250 : ℝ) / (2291413/1279625 : ℝ)) = (4844707/4582826 : ℝ) := by norm_num
  rw [hv, hr] at hmain
  simp only [integral_sub_pow_div (a := (2291413/1279625 : ℝ)) (b := (4844707/2559250 : ℝ)) (c := (9427533/5118500 : ℝ)) (by norm_num) (by norm_num)] at hmain
  simp only [Finset.sum_range_succ] at hmain
  norm_num [Nat.choose] at hmain
  have hY := (lg58).1
  have hX := (lg57).1
  have hX0 : (0:ℝ) < log (4844707/4582826) := by
    have h := (lg57).1
    linarith
  have h3 : (2845113049313408805265858010061319215914794934737237509903066754743769697859386848175356081587630362669772236382923703186521/2052121653313313176309623639230814221580676445376976230000000000000000000000000000000000000000000000000000000000000000000000 : ℝ) ≤ (log (8691957/5118500) - (67903378222056193483286976709180356953873682307263288387619097216641/96987088170000000000000000000000000000000000000000000000000000000000000000000000 : ℝ) - ((-22844624140285025145537145941346322027258560427/26659974352901274468173630760429766588296701940) : ℝ)) := by linarith
  have hAp : (0:ℝ) < (2845113049313408805265858010061319215914794934737237509903066754743769697859386848175356081587630362669772236382923703186521/2052121653313313176309623639230814221580676445376976230000000000000000000000000000000000000000000000000000000000000000000000 : ℝ) := by norm_num
  have hBp : (0:ℝ) < (log (8691957/5118500) - (67903378222056193483286976709180356953873682307263288387619097216641/96987088170000000000000000000000000000000000000000000000000000000000000000000000 : ℝ) - ((-22844624140285025145537145941346322027258560427/26659974352901274468173630760429766588296701940) : ℝ)) := by linarith [h3, hAp]
  have h4 : (2845113049313408805265858010061319215914794934737237509903066754743769697859386848175356081587630362669772236382923703186521/2052121653313313176309623639230814221580676445376976230000000000000000000000000000000000000000000000000000000000000000000000 : ℝ) * (0.05557093038916900323 : ℝ) ≤ (log (8691957/5118500) - (67903378222056193483286976709180356953873682307263288387619097216641/96987088170000000000000000000000000000000000000000000000000000000000000000000000 : ℝ) - ((-22844624140285025145537145941346322027258560427/26659974352901274468173630760429766588296701940) : ℝ)) * log (4844707/4582826) := mul_le_mul h3 hX (by norm_num) (le_of_lt hBp)
  have key : (0.005886788794 : ℝ) ≤ (1/5) * ((2845113049313408805265858010061319215914794934737237509903066754743769697859386848175356081587630362669772236382923703186521/2052121653313313176309623639230814221580676445376976230000000000000000000000000000000000000000000000000000000000000000000000 : ℝ) * (5557093038916900323/100000000000000000000 : ℝ) - (218608122047743103035463756570378998064465520748582/4591547407896363121874288774753467087877634862493925 : ℝ)) := by norm_num
  linarith [hmain, h4, key]

/-- Bounds for `∫ t in (2291413/1279625 : ℝ)..(4844707/2559250 : ℝ), (5 * t)⁻¹ * log (177/50 - t)` by the logarithm series at the midpoint. -/
private theorem in52_hi :
    (∫ t in (2291413/1279625 : ℝ)..(4844707/2559250 : ℝ), (5 * t)⁻¹ * log (177/50 - t)) ≤ (0.005886788795 : ℝ) := by
  have hxr : ∀ t ∈ uIcc (2291413/1279625 : ℝ) (4844707/2559250 : ℝ), |((-1) : ℝ) * ((9427533/5118500 : ℝ) - t) / ((177/50 : ℝ) + ((-1) : ℝ) * (9427533/5118500 : ℝ))| ≤ (301291183/10000000000 : ℝ) := by
    intro t ht
    rw [uIcc_of_le (by norm_num)] at ht
    rw [abs_div, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < (177/50 : ℝ) + ((-1) : ℝ) * (9427533/5118500 : ℝ)), (by norm_num : |((-1) : ℝ)| = (1 : ℝ))]
    rw [div_le_iff₀ (by norm_num : (0:ℝ) < (177/50 : ℝ) + ((-1) : ℝ) * (9427533/5118500 : ℝ))]
    have habs : |9427533/5118500 - t| ≤ (4844707/2559250 - 2291413/1279625) / 2 := by
      rw [abs_le]
      constructor <;> linarith [ht.1, ht.2]
    nlinarith [habs, abs_nonneg (9427533/5118500 - t)]
  have hmain := (log_affine_div_bounds (al := (177/50 : ℝ)) (be := ((-1) : ℝ)) (a := (2291413/1279625 : ℝ)) (b := (4844707/2559250 : ℝ)) (c := (9427533/5118500 : ℝ)) (r := (301291183/10000000000 : ℝ)) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hxr 7).2
  have hconv : (∫ t in (2291413/1279625 : ℝ)..(4844707/2559250 : ℝ), log ((177/50 : ℝ) + ((-1) : ℝ) * t) / t) = ∫ t in (2291413/1279625 : ℝ)..(4844707/2559250 : ℝ), log (177/50 - t) / t := by
    refine intervalIntegral.integral_congr (fun x _ => ?_)
    have hx : (177/50 : ℝ) + ((-1) : ℝ) * x = 177/50 - x := by ring
    rw [hx]
  rw [hconv] at hmain
  have heq : (∫ t in (2291413/1279625 : ℝ)..(4844707/2559250 : ℝ), (5 * t)⁻¹ * log (177/50 - t)) = (1/5) * ∫ t in (2291413/1279625 : ℝ)..(4844707/2559250 : ℝ), log (177/50 - t) / t := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr (fun t ht => ?_)
    rw [Set.uIcc_of_le (by norm_num)] at ht
    have ht0 : t ≠ 0 := by linarith [ht.1]
    field_simp
  rw [heq]
  have hv : log ((177/50 : ℝ) + ((-1) : ℝ) * (9427533/5118500 : ℝ)) = log (8691957/5118500) := by
    congr 1
    norm_num
  have hr : ((4844707/2559250 : ℝ) / (2291413/1279625 : ℝ)) = (4844707/4582826 : ℝ) := by norm_num
  rw [hv, hr] at hmain
  simp only [integral_sub_pow_div (a := (2291413/1279625 : ℝ)) (b := (4844707/2559250 : ℝ)) (c := (9427533/5118500 : ℝ)) (by norm_num) (by norm_num)] at hmain
  simp only [Finset.sum_range_succ] at hmain
  norm_num [Nat.choose] at hmain
  have hY := (lg58).2
  have hX := (lg57).2
  have hX0 : (0:ℝ) < log (4844707/4582826) := by
    have h := (lg57).1
    linarith
  have h3 : (log (8691957/5118500) + (67903378222056193483286976709180356953873682307263288387619097216641/96987088170000000000000000000000000000000000000000000000000000000000000000000000 : ℝ) - ((-22844624140285025145537145941346322027258560427/26659974352901274468173630760429766588296701940) : ℝ)) ≤ (2845113049316282301035387755261216565037520647137461359991924032280144862040613151824643918412369637330227763617076296813479/2052121653313313176309623639230814221580676445376976230000000000000000000000000000000000000000000000000000000000000000000000 : ℝ) := by linarith
  have hBp : (0:ℝ) < (2845113049316282301035387755261216565037520647137461359991924032280144862040613151824643918412369637330227763617076296813479/2052121653313313176309623639230814221580676445376976230000000000000000000000000000000000000000000000000000000000000000000000 : ℝ) := by norm_num
  have s1 : (log (8691957/5118500) + (67903378222056193483286976709180356953873682307263288387619097216641/96987088170000000000000000000000000000000000000000000000000000000000000000000000 : ℝ) - ((-22844624140285025145537145941346322027258560427/26659974352901274468173630760429766588296701940) : ℝ)) * log (4844707/4582826) ≤ (2845113049316282301035387755261216565037520647137461359991924032280144862040613151824643918412369637330227763617076296813479/2052121653313313176309623639230814221580676445376976230000000000000000000000000000000000000000000000000000000000000000000000 : ℝ) * log (4844707/4582826) := mul_le_mul_of_nonneg_right h3 (le_of_lt hX0)
  have s2 : (2845113049316282301035387755261216565037520647137461359991924032280144862040613151824643918412369637330227763617076296813479/2052121653313313176309623639230814221580676445376976230000000000000000000000000000000000000000000000000000000000000000000000 : ℝ) * log (4844707/4582826) ≤ (2845113049316282301035387755261216565037520647137461359991924032280144862040613151824643918412369637330227763617076296813479/2052121653313313176309623639230814221580676445376976230000000000000000000000000000000000000000000000000000000000000000000000 : ℝ) * (0.05557093038916900324 : ℝ) := mul_le_mul_of_nonneg_left (by linarith [hX]) (le_of_lt hBp)
  have h4 := le_trans s1 s2
  have key : (1/5) * ((2845113049316282301035387755261216565037520647137461359991924032280144862040613151824643918412369637330227763617076296813479/2052121653313313176309623639230814221580676445376976230000000000000000000000000000000000000000000000000000000000000000000000 : ℝ) * (1389273259729225081/25000000000000000000 : ℝ) - (218608122047743103035463756570378998064465520748582/4591547407896363121874288774753467087877634862493925 : ℝ)) ≤ (0.005886788795 : ℝ) := by norm_num
  linarith [hmain, h4, key]

/-- Bounds for `∫ t in (2291413/1279625 : ℝ)..(4844707/2559250 : ℝ), (5 * (227/50 - t))⁻¹ * log (177/50 - t)` by the logarithm series at the midpoint. -/
private theorem in53_lo :
    (0.004014427309 : ℝ) ≤ ∫ t in (2291413/1279625 : ℝ)..(4844707/2559250 : ℝ), (5 * (227/50 - t))⁻¹ * log (177/50 - t) := by
  have hxr : ∀ t ∈ uIcc (3387144/1279625 : ℝ) (7036169/2559250 : ℝ), |(1 : ℝ) * ((13810457/5118500 : ℝ) - t) / (((-1) : ℝ) + (1 : ℝ) * (13810457/5118500 : ℝ))| ≤ (301291183/10000000000 : ℝ) := by
    intro t ht
    rw [uIcc_of_le (by norm_num)] at ht
    rw [abs_div, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < ((-1) : ℝ) + (1 : ℝ) * (13810457/5118500 : ℝ)), (by norm_num : |(1 : ℝ)| = (1 : ℝ))]
    rw [div_le_iff₀ (by norm_num : (0:ℝ) < ((-1) : ℝ) + (1 : ℝ) * (13810457/5118500 : ℝ))]
    have habs : |13810457/5118500 - t| ≤ (7036169/2559250 - 3387144/1279625) / 2 := by
      rw [abs_le]
      constructor <;> linarith [ht.1, ht.2]
    nlinarith [habs, abs_nonneg (13810457/5118500 - t)]
  have hmain := (log_affine_div_bounds (al := ((-1) : ℝ)) (be := (1 : ℝ)) (a := (3387144/1279625 : ℝ)) (b := (7036169/2559250 : ℝ)) (c := (13810457/5118500 : ℝ)) (r := (301291183/10000000000 : ℝ)) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hxr 7).1
  have heq : (∫ t in (2291413/1279625 : ℝ)..(4844707/2559250 : ℝ), (5 * (227/50 - t))⁻¹ * log (177/50 - t)) = (1/5) * ∫ t in (2291413/1279625 : ℝ)..(4844707/2559250 : ℝ), log (177/50 - t) / (227/50 - t) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr (fun t ht => ?_)
    rw [Set.uIcc_of_le (by norm_num)] at ht
    have ht0 : (227/50 : ℝ) - t ≠ 0 := by linarith [ht.2]
    field_simp
  rw [heq]
  have hsub : (∫ t in (2291413/1279625 : ℝ)..(4844707/2559250 : ℝ), log (177/50 - t) / (227/50 - t)) = ∫ t in (3387144/1279625 : ℝ)..(7036169/2559250 : ℝ), log (((-1) + t)) / t := by
    have h1 : (∫ t in (2291413/1279625 : ℝ)..(4844707/2559250 : ℝ), log (177/50 - t) / (227/50 - t)) = ∫ t in (2291413/1279625 : ℝ)..(4844707/2559250 : ℝ), log ((177/50 : ℝ) + ((-1) : ℝ) * t) / (227/50 - t) := by
      refine intervalIntegral.integral_congr (fun x _ => ?_)
      have hx : (177/50 - x) = (177/50 : ℝ) + ((-1) : ℝ) * x := by ring
      rw [hx]
    rw [h1, shift_gen (al := (177/50 : ℝ)) (be := ((-1) : ℝ)) (al2 := ((-1) : ℝ)) (be2 := (1 : ℝ)) (p := (2291413/1279625 : ℝ)) (q := (4844707/2559250 : ℝ)) (by intro x; ring)]
    rw [show (227/50 : ℝ) - (4844707/2559250 : ℝ) = (3387144/1279625 : ℝ) by norm_num, show (227/50 : ℝ) - (2291413/1279625 : ℝ) = (7036169/2559250 : ℝ) by norm_num]
    try
      refine intervalIntegral.integral_congr (fun x _ => ?_)
      congr 1
      ring
  rw [hsub]
  have hv : log (((-1) : ℝ) + (1 : ℝ) * (13810457/5118500 : ℝ)) = log (8691957/5118500) := by
    congr 1
    norm_num
  have hr : ((7036169/2559250 : ℝ) / (3387144/1279625 : ℝ)) = (7036169/6774288 : ℝ) := by norm_num
  rw [hv, hr] at hmain
  simp only [integral_sub_pow_div (a := (3387144/1279625 : ℝ)) (b := (7036169/2559250 : ℝ)) (c := (13810457/5118500 : ℝ)) (by norm_num) (by norm_num)] at hmain
  simp only [Finset.sum_range_succ] at hmain
  norm_num [Nat.choose] at hmain
  have hY := (lg58).1
  have hX := (lg59).2
  have hX0 : (0:ℝ) < log (7036169/6774288) := by
    have h := (lg59).1
    linarith
  have h3 : ((-549769140896894569798257811280791092380823357088630665621177937066378381037033688667364466246110671571570873071274912750179707157/40391910502165943249302322090980116323372454474355023135090000000000000000000000000000000000000000000000000000000000000000000000) : ℝ) ≤ (log (8691957/5118500) - (67903378222056193483286976709180356953873682307263288387619097216641/96987088170000000000000000000000000000000000000000000000000000000000000000000000 : ℝ) - (7420155293110908624724928973599293847145200294266159/524748275188155785357061574257539095757443984285020 : ℝ)) := by linarith
  have hneg : ((-549769140896894569798257811280791092380823357088630665621177937066378381037033688667364466246110671571570873071274912750179707157/40391910502165943249302322090980116323372454474355023135090000000000000000000000000000000000000000000000000000000000000000000000) : ℝ) ≤ 0 := by norm_num
  have s1 : ((-549769140896894569798257811280791092380823357088630665621177937066378381037033688667364466246110671571570873071274912750179707157/40391910502165943249302322090980116323372454474355023135090000000000000000000000000000000000000000000000000000000000000000000000) : ℝ) * (0.03792957692375200401 : ℝ) ≤ ((-549769140896894569798257811280791092380823357088630665621177937066378381037033688667364466246110671571570873071274912750179707157/40391910502165943249302322090980116323372454474355023135090000000000000000000000000000000000000000000000000000000000000000000000) : ℝ) * log (7036169/6774288) := mul_le_mul_of_nonpos_left (by linarith [hX]) hneg
  have s2 : ((-549769140896894569798257811280791092380823357088630665621177937066378381037033688667364466246110671571570873071274912750179707157/40391910502165943249302322090980116323372454474355023135090000000000000000000000000000000000000000000000000000000000000000000000) : ℝ) * log (7036169/6774288) ≤ (log (8691957/5118500) - (67903378222056193483286976709180356953873682307263288387619097216641/96987088170000000000000000000000000000000000000000000000000000000000000000000000 : ℝ) - (7420155293110908624724928973599293847145200294266159/524748275188155785357061574257539095757443984285020 : ℝ)) * log (7036169/6774288) := mul_le_mul_of_nonneg_right h3 (le_of_lt hX0)
  have h4 := le_trans s1 s2
  have key : (0.004014427309 : ℝ) ≤ (1/5) * (((-549769140896894569798257811280791092380823357088630665621177937066378381037033688667364466246110671571570873071274912750179707157/40391910502165943249302322090980116323372454474355023135090000000000000000000000000000000000000000000000000000000000000000000000) : ℝ) * (3792957692375200401/100000000000000000000 : ℝ) - ((-7387709361222032165035525566271750469951038275198946/13774642223689089365622866324260401263632904587481775) : ℝ)) := by norm_num
  linarith [hmain, h4, key]

/-- Bounds for `∫ t in (2291413/1279625 : ℝ)..(4844707/2559250 : ℝ), (5 * (227/50 - t))⁻¹ * log (177/50 - t)` by the logarithm series at the midpoint. -/
private theorem in53_hi :
    (∫ t in (2291413/1279625 : ℝ)..(4844707/2559250 : ℝ), (5 * (227/50 - t))⁻¹ * log (177/50 - t)) ≤ (0.004014427310 : ℝ) := by
  have hxr : ∀ t ∈ uIcc (3387144/1279625 : ℝ) (7036169/2559250 : ℝ), |(1 : ℝ) * ((13810457/5118500 : ℝ) - t) / (((-1) : ℝ) + (1 : ℝ) * (13810457/5118500 : ℝ))| ≤ (301291183/10000000000 : ℝ) := by
    intro t ht
    rw [uIcc_of_le (by norm_num)] at ht
    rw [abs_div, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < ((-1) : ℝ) + (1 : ℝ) * (13810457/5118500 : ℝ)), (by norm_num : |(1 : ℝ)| = (1 : ℝ))]
    rw [div_le_iff₀ (by norm_num : (0:ℝ) < ((-1) : ℝ) + (1 : ℝ) * (13810457/5118500 : ℝ))]
    have habs : |13810457/5118500 - t| ≤ (7036169/2559250 - 3387144/1279625) / 2 := by
      rw [abs_le]
      constructor <;> linarith [ht.1, ht.2]
    nlinarith [habs, abs_nonneg (13810457/5118500 - t)]
  have hmain := (log_affine_div_bounds (al := ((-1) : ℝ)) (be := (1 : ℝ)) (a := (3387144/1279625 : ℝ)) (b := (7036169/2559250 : ℝ)) (c := (13810457/5118500 : ℝ)) (r := (301291183/10000000000 : ℝ)) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hxr 7).2
  have heq : (∫ t in (2291413/1279625 : ℝ)..(4844707/2559250 : ℝ), (5 * (227/50 - t))⁻¹ * log (177/50 - t)) = (1/5) * ∫ t in (2291413/1279625 : ℝ)..(4844707/2559250 : ℝ), log (177/50 - t) / (227/50 - t) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr (fun t ht => ?_)
    rw [Set.uIcc_of_le (by norm_num)] at ht
    have ht0 : (227/50 : ℝ) - t ≠ 0 := by linarith [ht.2]
    field_simp
  rw [heq]
  have hsub : (∫ t in (2291413/1279625 : ℝ)..(4844707/2559250 : ℝ), log (177/50 - t) / (227/50 - t)) = ∫ t in (3387144/1279625 : ℝ)..(7036169/2559250 : ℝ), log (((-1) + t)) / t := by
    have h1 : (∫ t in (2291413/1279625 : ℝ)..(4844707/2559250 : ℝ), log (177/50 - t) / (227/50 - t)) = ∫ t in (2291413/1279625 : ℝ)..(4844707/2559250 : ℝ), log ((177/50 : ℝ) + ((-1) : ℝ) * t) / (227/50 - t) := by
      refine intervalIntegral.integral_congr (fun x _ => ?_)
      have hx : (177/50 - x) = (177/50 : ℝ) + ((-1) : ℝ) * x := by ring
      rw [hx]
    rw [h1, shift_gen (al := (177/50 : ℝ)) (be := ((-1) : ℝ)) (al2 := ((-1) : ℝ)) (be2 := (1 : ℝ)) (p := (2291413/1279625 : ℝ)) (q := (4844707/2559250 : ℝ)) (by intro x; ring)]
    rw [show (227/50 : ℝ) - (4844707/2559250 : ℝ) = (3387144/1279625 : ℝ) by norm_num, show (227/50 : ℝ) - (2291413/1279625 : ℝ) = (7036169/2559250 : ℝ) by norm_num]
    try
      refine intervalIntegral.integral_congr (fun x _ => ?_)
      congr 1
      ring
  rw [hsub]
  have hv : log (((-1) : ℝ) + (1 : ℝ) * (13810457/5118500 : ℝ)) = log (8691957/5118500) := by
    congr 1
    norm_num
  have hr : ((7036169/2559250 : ℝ) / (3387144/1279625 : ℝ)) = (7036169/6774288 : ℝ) := by norm_num
  rw [hv, hr] at hmain
  simp only [integral_sub_pow_div (a := (3387144/1279625 : ℝ)) (b := (7036169/2559250 : ℝ)) (c := (13810457/5118500 : ℝ)) (by norm_num) (by norm_num)] at hmain
  simp only [Finset.sum_range_succ] at hmain
  norm_num [Nat.choose] at hmain
  have hY := (lg58).2
  have hX := (lg59).1
  have hX0 : (0:ℝ) < log (7036169/6774288) := by
    have h := (lg59).1
    linarith
  have h3 : (log (8691957/5118500) + (67903378222056193483286976709180356953873682307263288387619097216641/96987088170000000000000000000000000000000000000000000000000000000000000000000000 : ℝ) - (7420155293110908624724928973599293847145200294266159/524748275188155785357061574257539095757443984285020 : ℝ)) ≤ ((-549769140896838010781026157306021512858040746891457059579878959272629908680454611332635533753889328428429126928725087249820292843/40391910502165943249302322090980116323372454474355023135090000000000000000000000000000000000000000000000000000000000000000000000) : ℝ) := by linarith
  have hneg : ((-549769140896838010781026157306021512858040746891457059579878959272629908680454611332635533753889328428429126928725087249820292843/40391910502165943249302322090980116323372454474355023135090000000000000000000000000000000000000000000000000000000000000000000000) : ℝ) ≤ 0 := by norm_num
  have s1 : (log (8691957/5118500) + (67903378222056193483286976709180356953873682307263288387619097216641/96987088170000000000000000000000000000000000000000000000000000000000000000000000 : ℝ) - (7420155293110908624724928973599293847145200294266159/524748275188155785357061574257539095757443984285020 : ℝ)) * log (7036169/6774288) ≤ ((-549769140896838010781026157306021512858040746891457059579878959272629908680454611332635533753889328428429126928725087249820292843/40391910502165943249302322090980116323372454474355023135090000000000000000000000000000000000000000000000000000000000000000000000) : ℝ) * log (7036169/6774288) := mul_le_mul_of_nonneg_right h3 (le_of_lt hX0)
  have s2 : ((-549769140896838010781026157306021512858040746891457059579878959272629908680454611332635533753889328428429126928725087249820292843/40391910502165943249302322090980116323372454474355023135090000000000000000000000000000000000000000000000000000000000000000000000) : ℝ) * log (7036169/6774288) ≤ ((-549769140896838010781026157306021512858040746891457059579878959272629908680454611332635533753889328428429126928725087249820292843/40391910502165943249302322090980116323372454474355023135090000000000000000000000000000000000000000000000000000000000000000000000) : ℝ) * (0.03792957692375200400 : ℝ) := by
    exact mul_le_mul_of_nonpos_left (by linarith [hX]) hneg
  have h4 := le_trans s1 s2
  have key : (1/5) * (((-549769140896838010781026157306021512858040746891457059579878959272629908680454611332635533753889328428429126928725087249820292843/40391910502165943249302322090980116323372454474355023135090000000000000000000000000000000000000000000000000000000000000000000000) : ℝ) * (9482394230938001/250000000000000000 : ℝ) - ((-7387709361222032165035525566271750469951038275198946/13774642223689089365622866324260401263632904587481775) : ℝ)) ≤ (0.004014427310 : ℝ) := by norm_num
  linarith [hmain, h4, key]

/-- Bounds for `∫ t in (4844707/2559250 : ℝ)..(2553294/1279625 : ℝ), (5 * t)⁻¹ * log (1 + t)` by the logarithm series at the midpoint. -/
private theorem in54_lo :
    (0.011367340543 : ℝ) ≤ ∫ t in (4844707/2559250 : ℝ)..(2553294/1279625 : ℝ), (5 * t)⁻¹ * log (1 + t) := by
  have hxr : ∀ t ∈ uIcc (4844707/2559250 : ℝ) (2553294/1279625 : ℝ), |(1 : ℝ) * ((1990259/1023700 : ℝ) - t) / ((1 : ℝ) + (1 : ℝ) * (1990259/1023700 : ℝ))| ≤ (173778741/10000000000 : ℝ) := by
    intro t ht
    rw [uIcc_of_le (by norm_num)] at ht
    rw [abs_div, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < (1 : ℝ) + (1 : ℝ) * (1990259/1023700 : ℝ)), (by norm_num : |(1 : ℝ)| = (1 : ℝ))]
    rw [div_le_iff₀ (by norm_num : (0:ℝ) < (1 : ℝ) + (1 : ℝ) * (1990259/1023700 : ℝ))]
    have habs : |1990259/1023700 - t| ≤ (2553294/1279625 - 4844707/2559250) / 2 := by
      rw [abs_le]
      constructor <;> linarith [ht.1, ht.2]
    nlinarith [habs, abs_nonneg (1990259/1023700 - t)]
  have hmain := (log_affine_div_bounds (al := (1 : ℝ)) (be := (1 : ℝ)) (a := (4844707/2559250 : ℝ)) (b := (2553294/1279625 : ℝ)) (c := (1990259/1023700 : ℝ)) (r := (173778741/10000000000 : ℝ)) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hxr 6).1
  have hconv : (∫ t in (4844707/2559250 : ℝ)..(2553294/1279625 : ℝ), log ((1 : ℝ) + (1 : ℝ) * t) / t) = ∫ t in (4844707/2559250 : ℝ)..(2553294/1279625 : ℝ), log (1 + t) / t := by
    refine intervalIntegral.integral_congr (fun x _ => ?_)
    have hx : (1 : ℝ) + (1 : ℝ) * x = 1 + x := by ring
    rw [hx]
  rw [hconv] at hmain
  have heq : (∫ t in (4844707/2559250 : ℝ)..(2553294/1279625 : ℝ), (5 * t)⁻¹ * log (1 + t)) = (1/5) * ∫ t in (4844707/2559250 : ℝ)..(2553294/1279625 : ℝ), log (1 + t) / t := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr (fun t ht => ?_)
    rw [Set.uIcc_of_le (by norm_num)] at ht
    have ht0 : t ≠ 0 := by linarith [ht.1]
    field_simp
  rw [heq]
  have hv : log ((1 : ℝ) + (1 : ℝ) * (1990259/1023700 : ℝ)) = log (3013959/1023700) := by
    congr 1
    norm_num
  have hr : ((2553294/1279625 : ℝ) / (4844707/2559250 : ℝ)) = (5106588/4844707 : ℝ) := by norm_num
  rw [hv, hr] at hmain
  simp only [integral_sub_pow_div (a := (4844707/2559250 : ℝ)) (b := (2553294/1279625 : ℝ)) (c := (1990259/1023700 : ℝ)) (by norm_num) (by norm_num)] at hmain
  simp only [Finset.sum_range_succ] at hmain
  norm_num [Nat.choose] at hmain
  have hY := (lg60).1
  have hX := (lg61).1
  have hX0 : (0:ℝ) < log (5106588/4844707) := by
    have h := (lg61).1
    linarith
  have h3 : (419909207193653782920180464189586069143317352359233700014317592118132307938341573954291703300485312900285337/22096924643699980157631897100449024847057515910257000000000000000000000000000000000000000000000000000000000000 : ℝ) ≤ (log (3013959/1023700) - (4786042221086444210021798444160781502183631358335203030781/9826221259000000000000000000000000000000000000000000000000000000000000 : ℝ) - (47711188282347451387893179667137796807427/44975426588244261633986674918713073214460 : ℝ)) := by linarith
  have hAp : (0:ℝ) < (419909207193653782920180464189586069143317352359233700014317592118132307938341573954291703300485312900285337/22096924643699980157631897100449024847057515910257000000000000000000000000000000000000000000000000000000000000 : ℝ) := by norm_num
  have hBp : (0:ℝ) < (log (3013959/1023700) - (4786042221086444210021798444160781502183631358335203030781/9826221259000000000000000000000000000000000000000000000000000000000000 : ℝ) - (47711188282347451387893179667137796807427/44975426588244261633986674918713073214460 : ℝ)) := by linarith [h3, hAp]
  have h4 : (419909207193653782920180464189586069143317352359233700014317592118132307938341573954291703300485312900285337/22096924643699980157631897100449024847057515910257000000000000000000000000000000000000000000000000000000000000 : ℝ) * (0.05264470202808513236 : ℝ) ≤ (log (3013959/1023700) - (4786042221086444210021798444160781502183631358335203030781/9826221259000000000000000000000000000000000000000000000000000000000000 : ℝ) - (47711188282347451387893179667137796807427/44975426588244261633986674918713073214460 : ℝ)) * log (5106588/4844707) := mul_le_mul h3 hX (by norm_num) (le_of_lt hBp)
  have key : (0.011367340543 : ℝ) ≤ (1/5) * ((419909207193653782920180464189586069143317352359233700014317592118132307938341573954291703300485312900285337/22096924643699980157631897100449024847057515910257000000000000000000000000000000000000000000000000000000000000 : ℝ) * (1316117550702128309/25000000000000000000 : ℝ) - ((-29428840572800069556047496035082143729832322/527055780330987441023281346703668826731953125) : ℝ)) := by norm_num
  linarith [hmain, h4, key]

/-- Bounds for `∫ t in (4844707/2559250 : ℝ)..(2553294/1279625 : ℝ), (5 * t)⁻¹ * log (1 + t)` by the logarithm series at the midpoint. -/
private theorem in54_hi :
    (∫ t in (4844707/2559250 : ℝ)..(2553294/1279625 : ℝ), (5 * t)⁻¹ * log (1 + t)) ≤ (0.011367340544 : ℝ) := by
  have hxr : ∀ t ∈ uIcc (4844707/2559250 : ℝ) (2553294/1279625 : ℝ), |(1 : ℝ) * ((1990259/1023700 : ℝ) - t) / ((1 : ℝ) + (1 : ℝ) * (1990259/1023700 : ℝ))| ≤ (173778741/10000000000 : ℝ) := by
    intro t ht
    rw [uIcc_of_le (by norm_num)] at ht
    rw [abs_div, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < (1 : ℝ) + (1 : ℝ) * (1990259/1023700 : ℝ)), (by norm_num : |(1 : ℝ)| = (1 : ℝ))]
    rw [div_le_iff₀ (by norm_num : (0:ℝ) < (1 : ℝ) + (1 : ℝ) * (1990259/1023700 : ℝ))]
    have habs : |1990259/1023700 - t| ≤ (2553294/1279625 - 4844707/2559250) / 2 := by
      rw [abs_le]
      constructor <;> linarith [ht.1, ht.2]
    nlinarith [habs, abs_nonneg (1990259/1023700 - t)]
  have hmain := (log_affine_div_bounds (al := (1 : ℝ)) (be := (1 : ℝ)) (a := (4844707/2559250 : ℝ)) (b := (2553294/1279625 : ℝ)) (c := (1990259/1023700 : ℝ)) (r := (173778741/10000000000 : ℝ)) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hxr 6).2
  have hconv : (∫ t in (4844707/2559250 : ℝ)..(2553294/1279625 : ℝ), log ((1 : ℝ) + (1 : ℝ) * t) / t) = ∫ t in (4844707/2559250 : ℝ)..(2553294/1279625 : ℝ), log (1 + t) / t := by
    refine intervalIntegral.integral_congr (fun x _ => ?_)
    have hx : (1 : ℝ) + (1 : ℝ) * x = 1 + x := by ring
    rw [hx]
  rw [hconv] at hmain
  have heq : (∫ t in (4844707/2559250 : ℝ)..(2553294/1279625 : ℝ), (5 * t)⁻¹ * log (1 + t)) = (1/5) * ∫ t in (4844707/2559250 : ℝ)..(2553294/1279625 : ℝ), log (1 + t) / t := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr (fun t ht => ?_)
    rw [Set.uIcc_of_le (by norm_num)] at ht
    have ht0 : t ≠ 0 := by linarith [ht.1]
    field_simp
  rw [heq]
  have hv : log ((1 : ℝ) + (1 : ℝ) * (1990259/1023700 : ℝ)) = log (3013959/1023700) := by
    congr 1
    norm_num
  have hr : ((2553294/1279625 : ℝ) / (4844707/2559250 : ℝ)) = (5106588/4844707 : ℝ) := by norm_num
  rw [hv, hr] at hmain
  simp only [integral_sub_pow_div (a := (4844707/2559250 : ℝ)) (b := (2553294/1279625 : ℝ)) (c := (1990259/1023700 : ℝ)) (by norm_num) (by norm_num)] at hmain
  simp only [Finset.sum_range_succ] at hmain
  norm_num [Nat.choose] at hmain
  have hY := (lg60).2
  have hX := (lg61).2
  have hX0 : (0:ℝ) < log (5106588/4844707) := by
    have h := (lg61).1
    linarith
  have h3 : (log (3013959/1023700) + (4786042221086444210021798444160781502183631358335203030781/9826221259000000000000000000000000000000000000000000000000000000000000 : ℝ) - (47711188282347451387893179667137796807427/44975426588244261633986674918713073214460 : ℝ)) ≤ (419909207215179212197420798992890354671780020253394155202974329070617692061658426045708296699514687099714663/22096924643699980157631897100449024847057515910257000000000000000000000000000000000000000000000000000000000000 : ℝ) := by linarith
  have hBp : (0:ℝ) < (419909207215179212197420798992890354671780020253394155202974329070617692061658426045708296699514687099714663/22096924643699980157631897100449024847057515910257000000000000000000000000000000000000000000000000000000000000 : ℝ) := by norm_num
  have s1 : (log (3013959/1023700) + (4786042221086444210021798444160781502183631358335203030781/9826221259000000000000000000000000000000000000000000000000000000000000 : ℝ) - (47711188282347451387893179667137796807427/44975426588244261633986674918713073214460 : ℝ)) * log (5106588/4844707) ≤ (419909207215179212197420798992890354671780020253394155202974329070617692061658426045708296699514687099714663/22096924643699980157631897100449024847057515910257000000000000000000000000000000000000000000000000000000000000 : ℝ) * log (5106588/4844707) := mul_le_mul_of_nonneg_right h3 (le_of_lt hX0)
  have s2 : (419909207215179212197420798992890354671780020253394155202974329070617692061658426045708296699514687099714663/22096924643699980157631897100449024847057515910257000000000000000000000000000000000000000000000000000000000000 : ℝ) * log (5106588/4844707) ≤ (419909207215179212197420798992890354671780020253394155202974329070617692061658426045708296699514687099714663/22096924643699980157631897100449024847057515910257000000000000000000000000000000000000000000000000000000000000 : ℝ) * (0.05264470202808513237 : ℝ) := mul_le_mul_of_nonneg_left (by linarith [hX]) (le_of_lt hBp)
  have h4 := le_trans s1 s2
  have key : (1/5) * ((419909207215179212197420798992890354671780020253394155202974329070617692061658426045708296699514687099714663/22096924643699980157631897100449024847057515910257000000000000000000000000000000000000000000000000000000000000 : ℝ) * (5264470202808513237/100000000000000000000 : ℝ) - ((-29428840572800069556047496035082143729832322/527055780330987441023281346703668826731953125) : ℝ)) ≤ (0.011367340544 : ℝ) := by norm_num
  linarith [hmain, h4, key]

/-- Bounds for `∫ t in (4844707/2559250 : ℝ)..(2553294/1279625 : ℝ), (5 * t)⁻¹ * log (177/50 - t)` by the logarithm series at the midpoint. -/
private theorem in55_lo :
    (0.004922242536 : ℝ) ≤ ∫ t in (4844707/2559250 : ℝ)..(2553294/1279625 : ℝ), (5 * t)⁻¹ * log (177/50 - t) := by
  have hxr : ∀ t ∈ uIcc (4844707/2559250 : ℝ) (2553294/1279625 : ℝ), |((-1) : ℝ) * ((1990259/1023700 : ℝ) - t) / ((177/50 : ℝ) + ((-1) : ℝ) * (1990259/1023700 : ℝ))| ≤ (320610613/10000000000 : ℝ) := by
    intro t ht
    rw [uIcc_of_le (by norm_num)] at ht
    rw [abs_div, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < (177/50 : ℝ) + ((-1) : ℝ) * (1990259/1023700 : ℝ)), (by norm_num : |((-1) : ℝ)| = (1 : ℝ))]
    rw [div_le_iff₀ (by norm_num : (0:ℝ) < (177/50 : ℝ) + ((-1) : ℝ) * (1990259/1023700 : ℝ))]
    have habs : |1990259/1023700 - t| ≤ (2553294/1279625 - 4844707/2559250) / 2 := by
      rw [abs_le]
      constructor <;> linarith [ht.1, ht.2]
    nlinarith [habs, abs_nonneg (1990259/1023700 - t)]
  have hmain := (log_affine_div_bounds (al := (177/50 : ℝ)) (be := ((-1) : ℝ)) (a := (4844707/2559250 : ℝ)) (b := (2553294/1279625 : ℝ)) (c := (1990259/1023700 : ℝ)) (r := (320610613/10000000000 : ℝ)) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hxr 7).1
  have hconv : (∫ t in (4844707/2559250 : ℝ)..(2553294/1279625 : ℝ), log ((177/50 : ℝ) + ((-1) : ℝ) * t) / t) = ∫ t in (4844707/2559250 : ℝ)..(2553294/1279625 : ℝ), log (177/50 - t) / t := by
    refine intervalIntegral.integral_congr (fun x _ => ?_)
    have hx : (177/50 : ℝ) + ((-1) : ℝ) * x = 177/50 - x := by ring
    rw [hx]
  rw [hconv] at hmain
  have heq : (∫ t in (4844707/2559250 : ℝ)..(2553294/1279625 : ℝ), (5 * t)⁻¹ * log (177/50 - t)) = (1/5) * ∫ t in (4844707/2559250 : ℝ)..(2553294/1279625 : ℝ), log (177/50 - t) / t := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr (fun t ht => ?_)
    rw [Set.uIcc_of_le (by norm_num)] at ht
    have ht0 : t ≠ 0 := by linarith [ht.1]
    field_simp
  rw [heq]
  have hv : log ((177/50 : ℝ) + ((-1) : ℝ) * (1990259/1023700 : ℝ)) = log (1633639/1023700) := by
    congr 1
    norm_num
  have hr : ((2553294/1279625 : ℝ) / (4844707/2559250 : ℝ)) = (5106588/4844707 : ℝ) := by norm_num
  rw [hv, hr] at hmain
  simp only [integral_sub_pow_div (a := (4844707/2559250 : ℝ)) (b := (2553294/1279625 : ℝ)) (c := (1990259/1023700 : ℝ)) (by norm_num) (by norm_num)] at hmain
  simp only [Finset.sum_range_succ] at hmain
  norm_num [Nat.choose] at hmain
  have hY := (lg62).1
  have hX := (lg61).1
  have hX0 : (0:ℝ) < log (5106588/4844707) := by
    have h := (lg61).1
    linarith
  have h3 : (32747429029527656985345819485906084337090825521797947007077731005806452095707755162822046984639656979895334923357321442997887/21039656781849885906370883060895357817650416844666952110000000000000000000000000000000000000000000000000000000000000000000000 : ℝ) ≤ (log (1633639/1023700) - (111640855490109690985104225848231327953886340554594436849529518292321/96793893870000000000000000000000000000000000000000000000000000000000000000000000 : ℝ) - ((-4734550084508183815278126945567825554243853267/4347310752909146479896828033434575952688743060) : ℝ)) := by linarith
  have hAp : (0:ℝ) < (32747429029527656985345819485906084337090825521797947007077731005806452095707755162822046984639656979895334923357321442997887/21039656781849885906370883060895357817650416844666952110000000000000000000000000000000000000000000000000000000000000000000000 : ℝ) := by norm_num
  have hBp : (0:ℝ) < (log (1633639/1023700) - (111640855490109690985104225848231327953886340554594436849529518292321/96793893870000000000000000000000000000000000000000000000000000000000000000000000 : ℝ) - ((-4734550084508183815278126945567825554243853267/4347310752909146479896828033434575952688743060) : ℝ)) := by linarith [h3, hAp]
  have h4 : (32747429029527656985345819485906084337090825521797947007077731005806452095707755162822046984639656979895334923357321442997887/21039656781849885906370883060895357817650416844666952110000000000000000000000000000000000000000000000000000000000000000000000 : ℝ) * (0.05264470202808513236 : ℝ) ≤ (log (1633639/1023700) - (111640855490109690985104225848231327953886340554594436849529518292321/96793893870000000000000000000000000000000000000000000000000000000000000000000000 : ℝ) - ((-4734550084508183815278126945567825554243853267/4347310752909146479896828033434575952688743060) : ℝ)) * log (5106588/4844707) := mul_le_mul h3 hX (by norm_num) (le_of_lt hBp)
  have key : (0.004922242536 : ℝ) ≤ (1/5) * ((32747429029527656985345819485906084337090825521797947007077731005806452095707755162822046984639656979895334923357321442997887/21039656781849885906370883060895357817650416844666952110000000000000000000000000000000000000000000000000000000000000000000000 : ℝ) * (1316117550702128309/25000000000000000000 : ℝ) - (4088828217078706286264139356771377846039695323846/71323067039915684435807334923536011723799690828125 : ℝ)) := by norm_num
  linarith [hmain, h4, key]

/-- Bounds for `∫ t in (4844707/2559250 : ℝ)..(2553294/1279625 : ℝ), (5 * t)⁻¹ * log (177/50 - t)` by the logarithm series at the midpoint. -/
private theorem in55_hi :
    (∫ t in (4844707/2559250 : ℝ)..(2553294/1279625 : ℝ), (5 * t)⁻¹ * log (177/50 - t)) ≤ (0.004922242537 : ℝ) := by
  have hxr : ∀ t ∈ uIcc (4844707/2559250 : ℝ) (2553294/1279625 : ℝ), |((-1) : ℝ) * ((1990259/1023700 : ℝ) - t) / ((177/50 : ℝ) + ((-1) : ℝ) * (1990259/1023700 : ℝ))| ≤ (320610613/10000000000 : ℝ) := by
    intro t ht
    rw [uIcc_of_le (by norm_num)] at ht
    rw [abs_div, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < (177/50 : ℝ) + ((-1) : ℝ) * (1990259/1023700 : ℝ)), (by norm_num : |((-1) : ℝ)| = (1 : ℝ))]
    rw [div_le_iff₀ (by norm_num : (0:ℝ) < (177/50 : ℝ) + ((-1) : ℝ) * (1990259/1023700 : ℝ))]
    have habs : |1990259/1023700 - t| ≤ (2553294/1279625 - 4844707/2559250) / 2 := by
      rw [abs_le]
      constructor <;> linarith [ht.1, ht.2]
    nlinarith [habs, abs_nonneg (1990259/1023700 - t)]
  have hmain := (log_affine_div_bounds (al := (177/50 : ℝ)) (be := ((-1) : ℝ)) (a := (4844707/2559250 : ℝ)) (b := (2553294/1279625 : ℝ)) (c := (1990259/1023700 : ℝ)) (r := (320610613/10000000000 : ℝ)) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hxr 7).2
  have hconv : (∫ t in (4844707/2559250 : ℝ)..(2553294/1279625 : ℝ), log ((177/50 : ℝ) + ((-1) : ℝ) * t) / t) = ∫ t in (4844707/2559250 : ℝ)..(2553294/1279625 : ℝ), log (177/50 - t) / t := by
    refine intervalIntegral.integral_congr (fun x _ => ?_)
    have hx : (177/50 : ℝ) + ((-1) : ℝ) * x = 177/50 - x := by ring
    rw [hx]
  rw [hconv] at hmain
  have heq : (∫ t in (4844707/2559250 : ℝ)..(2553294/1279625 : ℝ), (5 * t)⁻¹ * log (177/50 - t)) = (1/5) * ∫ t in (4844707/2559250 : ℝ)..(2553294/1279625 : ℝ), log (177/50 - t) / t := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr (fun t ht => ?_)
    rw [Set.uIcc_of_le (by norm_num)] at ht
    have ht0 : t ≠ 0 := by linarith [ht.1]
    field_simp
  rw [heq]
  have hv : log ((177/50 : ℝ) + ((-1) : ℝ) * (1990259/1023700 : ℝ)) = log (1633639/1023700) := by
    congr 1
    norm_num
  have hr : ((2553294/1279625 : ℝ) / (4844707/2559250 : ℝ)) = (5106588/4844707 : ℝ) := by norm_num
  rw [hv, hr] at hmain
  simp only [integral_sub_pow_div (a := (4844707/2559250 : ℝ)) (b := (2553294/1279625 : ℝ)) (c := (1990259/1023700 : ℝ)) (by norm_num) (by norm_num)] at hmain
  simp only [Finset.sum_range_succ] at hmain
  norm_num [Nat.choose] at hmain
  have hY := (lg62).2
  have hX := (lg61).2
  have hX0 : (0:ℝ) < log (5106588/4844707) := by
    have h := (lg61).1
    linarith
  have h3 : (log (1633639/1023700) + (111640855490109690985104225848231327953886340554594436849529518292321/96793893870000000000000000000000000000000000000000000000000000000000000000000000 : ℝ) - ((-4734550084508183815278126945567825554243853267/4347310752909146479896828033434575952688743060) : ℝ)) ≤ (32747429029576190734709829051730627672817903020089812396635105431517778032592244837177953015360343020104665076642678557002113/21039656781849885906370883060895357817650416844666952110000000000000000000000000000000000000000000000000000000000000000000000 : ℝ) := by linarith
  have hBp : (0:ℝ) < (32747429029576190734709829051730627672817903020089812396635105431517778032592244837177953015360343020104665076642678557002113/21039656781849885906370883060895357817650416844666952110000000000000000000000000000000000000000000000000000000000000000000000 : ℝ) := by norm_num
  have s1 : (log (1633639/1023700) + (111640855490109690985104225848231327953886340554594436849529518292321/96793893870000000000000000000000000000000000000000000000000000000000000000000000 : ℝ) - ((-4734550084508183815278126945567825554243853267/4347310752909146479896828033434575952688743060) : ℝ)) * log (5106588/4844707) ≤ (32747429029576190734709829051730627672817903020089812396635105431517778032592244837177953015360343020104665076642678557002113/21039656781849885906370883060895357817650416844666952110000000000000000000000000000000000000000000000000000000000000000000000 : ℝ) * log (5106588/4844707) := mul_le_mul_of_nonneg_right h3 (le_of_lt hX0)
  have s2 : (32747429029576190734709829051730627672817903020089812396635105431517778032592244837177953015360343020104665076642678557002113/21039656781849885906370883060895357817650416844666952110000000000000000000000000000000000000000000000000000000000000000000000 : ℝ) * log (5106588/4844707) ≤ (32747429029576190734709829051730627672817903020089812396635105431517778032592244837177953015360343020104665076642678557002113/21039656781849885906370883060895357817650416844666952110000000000000000000000000000000000000000000000000000000000000000000000 : ℝ) * (0.05264470202808513237 : ℝ) := mul_le_mul_of_nonneg_left (by linarith [hX]) (le_of_lt hBp)
  have h4 := le_trans s1 s2
  have key : (1/5) * ((32747429029576190734709829051730627672817903020089812396635105431517778032592244837177953015360343020104665076642678557002113/21039656781849885906370883060895357817650416844666952110000000000000000000000000000000000000000000000000000000000000000000000 : ℝ) * (5264470202808513237/100000000000000000000 : ℝ) - (4088828217078706286264139356771377846039695323846/71323067039915684435807334923536011723799690828125 : ℝ)) ≤ (0.004922242537 : ℝ) := by norm_num
  linarith [hmain, h4, key]

/-- Bounds for `∫ t in (4844707/2559250 : ℝ)..(2553294/1279625 : ℝ), (5 * (227/50 - t))⁻¹ * log (177/50 - t)` by the logarithm series at the midpoint. -/
private theorem in56_lo :
    (0.003682343225 : ℝ) ≤ ∫ t in (4844707/2559250 : ℝ)..(2553294/1279625 : ℝ), (5 * (227/50 - t))⁻¹ * log (177/50 - t) := by
  have hxr : ∀ t ∈ uIcc (6512407/2559250 : ℝ) (3387144/1279625 : ℝ), |(1 : ℝ) * ((2657339/1023700 : ℝ) - t) / (((-1) : ℝ) + (1 : ℝ) * (2657339/1023700 : ℝ))| ≤ (320610613/10000000000 : ℝ) := by
    intro t ht
    rw [uIcc_of_le (by norm_num)] at ht
    rw [abs_div, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < ((-1) : ℝ) + (1 : ℝ) * (2657339/1023700 : ℝ)), (by norm_num : |(1 : ℝ)| = (1 : ℝ))]
    rw [div_le_iff₀ (by norm_num : (0:ℝ) < ((-1) : ℝ) + (1 : ℝ) * (2657339/1023700 : ℝ))]
    have habs : |2657339/1023700 - t| ≤ (3387144/1279625 - 6512407/2559250) / 2 := by
      rw [abs_le]
      constructor <;> linarith [ht.1, ht.2]
    nlinarith [habs, abs_nonneg (2657339/1023700 - t)]
  have hmain := (log_affine_div_bounds (al := ((-1) : ℝ)) (be := (1 : ℝ)) (a := (6512407/2559250 : ℝ)) (b := (3387144/1279625 : ℝ)) (c := (2657339/1023700 : ℝ)) (r := (320610613/10000000000 : ℝ)) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hxr 7).1
  have heq : (∫ t in (4844707/2559250 : ℝ)..(2553294/1279625 : ℝ), (5 * (227/50 - t))⁻¹ * log (177/50 - t)) = (1/5) * ∫ t in (4844707/2559250 : ℝ)..(2553294/1279625 : ℝ), log (177/50 - t) / (227/50 - t) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr (fun t ht => ?_)
    rw [Set.uIcc_of_le (by norm_num)] at ht
    have ht0 : (227/50 : ℝ) - t ≠ 0 := by linarith [ht.2]
    field_simp
  rw [heq]
  have hsub : (∫ t in (4844707/2559250 : ℝ)..(2553294/1279625 : ℝ), log (177/50 - t) / (227/50 - t)) = ∫ t in (6512407/2559250 : ℝ)..(3387144/1279625 : ℝ), log (((-1) + t)) / t := by
    have h1 : (∫ t in (4844707/2559250 : ℝ)..(2553294/1279625 : ℝ), log (177/50 - t) / (227/50 - t)) = ∫ t in (4844707/2559250 : ℝ)..(2553294/1279625 : ℝ), log ((177/50 : ℝ) + ((-1) : ℝ) * t) / (227/50 - t) := by
      refine intervalIntegral.integral_congr (fun x _ => ?_)
      have hx : (177/50 - x) = (177/50 : ℝ) + ((-1) : ℝ) * x := by ring
      rw [hx]
    rw [h1, shift_gen (al := (177/50 : ℝ)) (be := ((-1) : ℝ)) (al2 := ((-1) : ℝ)) (be2 := (1 : ℝ)) (p := (4844707/2559250 : ℝ)) (q := (2553294/1279625 : ℝ)) (by intro x; ring)]
    rw [show (227/50 : ℝ) - (2553294/1279625 : ℝ) = (6512407/2559250 : ℝ) by norm_num, show (227/50 : ℝ) - (4844707/2559250 : ℝ) = (3387144/1279625 : ℝ) by norm_num]
    try
      refine intervalIntegral.integral_congr (fun x _ => ?_)
      congr 1
      ring
  rw [hsub]
  have hv : log (((-1) : ℝ) + (1 : ℝ) * (2657339/1023700 : ℝ)) = log (1633639/1023700) := by
    congr 1
    norm_num
  have hr : ((3387144/1279625 : ℝ) / (6512407/2559250 : ℝ)) = (6774288/6512407 : ℝ) := by norm_num
  rw [hv, hr] at hmain
  simp only [integral_sub_pow_div (a := (6512407/2559250 : ℝ)) (b := (3387144/1279625 : ℝ)) (c := (2657339/1023700 : ℝ)) (by norm_num) (by norm_num)] at hmain
  simp only [Finset.sum_range_succ] at hmain
  norm_num [Nat.choose] at hmain
  have hY := (lg62).1
  have hX := (lg63).2
  have hX0 : (0:ℝ) < log (6774288/6512407) := by
    have h := (lg63).1
    linarith
  have h3 : ((-107560712579629428375735071412037400033937891925143062352307422998064515968097414945725984338453447673368221692214226185667371/7013218927283295302123627686965119272550138948222317370000000000000000000000000000000000000000000000000000000000000000000000) : ℝ) ≤ (log (1633639/1023700) - (111640855490109690985104225848231327953886340554594436849529518292321/96793893870000000000000000000000000000000000000000000000000000000000000000000000 : ℝ) - (206117830301300001835184088673919766810821552231/13041932258727439439690484100303727858066229180 : ℝ)) := by linarith
  have hneg : ((-107560712579629428375735071412037400033937891925143062352307422998064515968097414945725984338453447673368221692214226185667371/7013218927283295302123627686965119272550138948222317370000000000000000000000000000000000000000000000000000000000000000000000) : ℝ) ≤ 0 := by norm_num
  have s1 : ((-107560712579629428375735071412037400033937891925143062352307422998064515968097414945725984338453447673368221692214226185667371/7013218927283295302123627686965119272550138948222317370000000000000000000000000000000000000000000000000000000000000000000000) : ℝ) * (0.03942514224506901215 : ℝ) ≤ ((-107560712579629428375735071412037400033937891925143062352307422998064515968097414945725984338453447673368221692214226185667371/7013218927283295302123627686965119272550138948222317370000000000000000000000000000000000000000000000000000000000000000000000) : ℝ) * log (6774288/6512407) := mul_le_mul_of_nonpos_left (by linarith [hX]) hneg
  have s2 : ((-107560712579629428375735071412037400033937891925143062352307422998064515968097414945725984338453447673368221692214226185667371/7013218927283295302123627686965119272550138948222317370000000000000000000000000000000000000000000000000000000000000000000000) : ℝ) * log (6774288/6512407) ≤ (log (1633639/1023700) - (111640855490109690985104225848231327953886340554594436849529518292321/96793893870000000000000000000000000000000000000000000000000000000000000000000000 : ℝ) - (206117830301300001835184088673919766810821552231/13041932258727439439690484100303727858066229180 : ℝ)) * log (6774288/6512407) := mul_le_mul_of_nonneg_right h3 (le_of_lt hX0)
  have h4 := le_trans s1 s2
  have key : (0.003682343225 : ℝ) ≤ (1/5) * (((-107560712579629428375735071412037400033937891925143062352307422998064515968097414945725984338453447673368221692214226185667371/7013218927283295302123627686965119272550138948222317370000000000000000000000000000000000000000000000000000000000000000000000) : ℝ) * (788502844901380243/20000000000000000000 : ℝ) - ((-133317652008027209986445622148391863569667778855662/213969201119747053307422004770608035171399072484375) : ℝ)) := by norm_num
  linarith [hmain, h4, key]

/-- Bounds for `∫ t in (4844707/2559250 : ℝ)..(2553294/1279625 : ℝ), (5 * (227/50 - t))⁻¹ * log (177/50 - t)` by the logarithm series at the midpoint. -/
private theorem in56_hi :
    (∫ t in (4844707/2559250 : ℝ)..(2553294/1279625 : ℝ), (5 * (227/50 - t))⁻¹ * log (177/50 - t)) ≤ (0.003682343226 : ℝ) := by
  have hxr : ∀ t ∈ uIcc (6512407/2559250 : ℝ) (3387144/1279625 : ℝ), |(1 : ℝ) * ((2657339/1023700 : ℝ) - t) / (((-1) : ℝ) + (1 : ℝ) * (2657339/1023700 : ℝ))| ≤ (320610613/10000000000 : ℝ) := by
    intro t ht
    rw [uIcc_of_le (by norm_num)] at ht
    rw [abs_div, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < ((-1) : ℝ) + (1 : ℝ) * (2657339/1023700 : ℝ)), (by norm_num : |(1 : ℝ)| = (1 : ℝ))]
    rw [div_le_iff₀ (by norm_num : (0:ℝ) < ((-1) : ℝ) + (1 : ℝ) * (2657339/1023700 : ℝ))]
    have habs : |2657339/1023700 - t| ≤ (3387144/1279625 - 6512407/2559250) / 2 := by
      rw [abs_le]
      constructor <;> linarith [ht.1, ht.2]
    nlinarith [habs, abs_nonneg (2657339/1023700 - t)]
  have hmain := (log_affine_div_bounds (al := ((-1) : ℝ)) (be := (1 : ℝ)) (a := (6512407/2559250 : ℝ)) (b := (3387144/1279625 : ℝ)) (c := (2657339/1023700 : ℝ)) (r := (320610613/10000000000 : ℝ)) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hxr 7).2
  have heq : (∫ t in (4844707/2559250 : ℝ)..(2553294/1279625 : ℝ), (5 * (227/50 - t))⁻¹ * log (177/50 - t)) = (1/5) * ∫ t in (4844707/2559250 : ℝ)..(2553294/1279625 : ℝ), log (177/50 - t) / (227/50 - t) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr (fun t ht => ?_)
    rw [Set.uIcc_of_le (by norm_num)] at ht
    have ht0 : (227/50 : ℝ) - t ≠ 0 := by linarith [ht.2]
    field_simp
  rw [heq]
  have hsub : (∫ t in (4844707/2559250 : ℝ)..(2553294/1279625 : ℝ), log (177/50 - t) / (227/50 - t)) = ∫ t in (6512407/2559250 : ℝ)..(3387144/1279625 : ℝ), log (((-1) + t)) / t := by
    have h1 : (∫ t in (4844707/2559250 : ℝ)..(2553294/1279625 : ℝ), log (177/50 - t) / (227/50 - t)) = ∫ t in (4844707/2559250 : ℝ)..(2553294/1279625 : ℝ), log ((177/50 : ℝ) + ((-1) : ℝ) * t) / (227/50 - t) := by
      refine intervalIntegral.integral_congr (fun x _ => ?_)
      have hx : (177/50 - x) = (177/50 : ℝ) + ((-1) : ℝ) * x := by ring
      rw [hx]
    rw [h1, shift_gen (al := (177/50 : ℝ)) (be := ((-1) : ℝ)) (al2 := ((-1) : ℝ)) (be2 := (1 : ℝ)) (p := (4844707/2559250 : ℝ)) (q := (2553294/1279625 : ℝ)) (by intro x; ring)]
    rw [show (227/50 : ℝ) - (2553294/1279625 : ℝ) = (6512407/2559250 : ℝ) by norm_num, show (227/50 : ℝ) - (4844707/2559250 : ℝ) = (3387144/1279625 : ℝ) by norm_num]
    try
      refine intervalIntegral.integral_congr (fun x _ => ?_)
      congr 1
      ring
  rw [hsub]
  have hv : log (((-1) : ℝ) + (1 : ℝ) * (2657339/1023700 : ℝ)) = log (1633639/1023700) := by
    congr 1
    norm_num
  have hr : ((3387144/1279625 : ℝ) / (6512407/2559250 : ℝ)) = (6774288/6512407 : ℝ) := by norm_num
  rw [hv, hr] at hmain
  simp only [integral_sub_pow_div (a := (6512407/2559250 : ℝ)) (b := (3387144/1279625 : ℝ)) (c := (2657339/1023700 : ℝ)) (by norm_num) (by norm_num)] at hmain
  simp only [Finset.sum_range_succ] at hmain
  norm_num [Nat.choose] at hmain
  have hY := (lg62).2
  have hX := (lg63).1
  have hX0 : (0:ℝ) < log (6774288/6512407) := by
    have h := (lg63).1
    linarith
  have h3 : (log (1633639/1023700) + (111640855490109690985104225848231327953886340554594436849529518292321/96793893870000000000000000000000000000000000000000000000000000000000000000000000 : ℝ) - (206117830301300001835184088673919766810821552231/13041932258727439439690484100303727858066229180 : ℝ)) ≤ ((-322682137738839751377841204670287656766086598277137321667364894568482221967407755162822046984639656979895334923357321442997887/21039656781849885906370883060895357817650416844666952110000000000000000000000000000000000000000000000000000000000000000000000) : ℝ) := by linarith
  have hneg : ((-322682137738839751377841204670287656766086598277137321667364894568482221967407755162822046984639656979895334923357321442997887/21039656781849885906370883060895357817650416844666952110000000000000000000000000000000000000000000000000000000000000000000000) : ℝ) ≤ 0 := by norm_num
  have s1 : (log (1633639/1023700) + (111640855490109690985104225848231327953886340554594436849529518292321/96793893870000000000000000000000000000000000000000000000000000000000000000000000 : ℝ) - (206117830301300001835184088673919766810821552231/13041932258727439439690484100303727858066229180 : ℝ)) * log (6774288/6512407) ≤ ((-322682137738839751377841204670287656766086598277137321667364894568482221967407755162822046984639656979895334923357321442997887/21039656781849885906370883060895357817650416844666952110000000000000000000000000000000000000000000000000000000000000000000000) : ℝ) * log (6774288/6512407) := mul_le_mul_of_nonneg_right h3 (le_of_lt hX0)
  have s2 : ((-322682137738839751377841204670287656766086598277137321667364894568482221967407755162822046984639656979895334923357321442997887/21039656781849885906370883060895357817650416844666952110000000000000000000000000000000000000000000000000000000000000000000000) : ℝ) * log (6774288/6512407) ≤ ((-322682137738839751377841204670287656766086598277137321667364894568482221967407755162822046984639656979895334923357321442997887/21039656781849885906370883060895357817650416844666952110000000000000000000000000000000000000000000000000000000000000000000000) : ℝ) * (0.03942514224506901214 : ℝ) := by
    exact mul_le_mul_of_nonpos_left (by linarith [hX]) hneg
  have h4 := le_trans s1 s2
  have key : (1/5) * (((-322682137738839751377841204670287656766086598277137321667364894568482221967407755162822046984639656979895334923357321442997887/21039656781849885906370883060895357817650416844666952110000000000000000000000000000000000000000000000000000000000000000000000) : ℝ) * (1971257112253450607/50000000000000000000 : ℝ) - ((-133317652008027209986445622148391863569667778855662/213969201119747053307422004770608035171399072484375) : ℝ)) ≤ (0.003682343226 : ℝ) := by norm_num
  linarith [hmain, h4, key]

/-- Bounds for `∫ t in (2553294/1279625 : ℝ)..(5368469/2559250 : ℝ), (5 * t)⁻¹ * log (1 + t)` by the logarithm series at the midpoint. -/
private theorem in57_lo :
    (0.011140609855 : ℝ) ≤ ∫ t in (2553294/1279625 : ℝ)..(5368469/2559250 : ℝ), (5 * t)⁻¹ * log (1 + t) := by
  have hxr : ∀ t ∈ uIcc (2553294/1279625 : ℝ) (5368469/2559250 : ℝ), |(1 : ℝ) * ((10475057/5118500 : ℝ) - t) / ((1 : ℝ) + (1 : ℝ) * (10475057/5118500 : ℝ))| ≤ (167941799/10000000000 : ℝ) := by
    intro t ht
    rw [uIcc_of_le (by norm_num)] at ht
    rw [abs_div, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < (1 : ℝ) + (1 : ℝ) * (10475057/5118500 : ℝ)), (by norm_num : |(1 : ℝ)| = (1 : ℝ))]
    rw [div_le_iff₀ (by norm_num : (0:ℝ) < (1 : ℝ) + (1 : ℝ) * (10475057/5118500 : ℝ))]
    have habs : |10475057/5118500 - t| ≤ (5368469/2559250 - 2553294/1279625) / 2 := by
      rw [abs_le]
      constructor <;> linarith [ht.1, ht.2]
    nlinarith [habs, abs_nonneg (10475057/5118500 - t)]
  have hmain := (log_affine_div_bounds (al := (1 : ℝ)) (be := (1 : ℝ)) (a := (2553294/1279625 : ℝ)) (b := (5368469/2559250 : ℝ)) (c := (10475057/5118500 : ℝ)) (r := (167941799/10000000000 : ℝ)) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hxr 6).1
  have hconv : (∫ t in (2553294/1279625 : ℝ)..(5368469/2559250 : ℝ), log ((1 : ℝ) + (1 : ℝ) * t) / t) = ∫ t in (2553294/1279625 : ℝ)..(5368469/2559250 : ℝ), log (1 + t) / t := by
    refine intervalIntegral.integral_congr (fun x _ => ?_)
    have hx : (1 : ℝ) + (1 : ℝ) * x = 1 + x := by ring
    rw [hx]
  rw [hconv] at hmain
  have heq : (∫ t in (2553294/1279625 : ℝ)..(5368469/2559250 : ℝ), (5 * t)⁻¹ * log (1 + t)) = (1/5) * ∫ t in (2553294/1279625 : ℝ)..(5368469/2559250 : ℝ), log (1 + t) / t := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr (fun t ht => ?_)
    rw [Set.uIcc_of_le (by norm_num)] at ht
    have ht0 : t ≠ 0 := by linarith [ht.1]
    field_simp
  rw [heq]
  have hv : log ((1 : ℝ) + (1 : ℝ) * (10475057/5118500 : ℝ)) = log (15593557/5118500) := by
    congr 1
    norm_num
  have hr : ((5368469/2559250 : ℝ) / (2553294/1279625 : ℝ)) = (5368469/5106588 : ℝ) := by norm_num
  rw [hv, hr] at hmain
  simp only [integral_sub_pow_div (a := (2553294/1279625 : ℝ)) (b := (5368469/2559250 : ℝ)) (c := (10475057/5118500 : ℝ)) (by norm_num) (by norm_num)] at hmain
  simp only [Finset.sum_range_succ] at hmain
  norm_num [Nat.choose] at hmain
  have hY := (lg64).1
  have hX := (lg65).1
  have hX0 : (0:ℝ) < log (5368469/5106588) := by
    have h := (lg65).1
    linarith
  have h3 : (190293624285674345001629125976683795013936675640549901965355183114092432279782318321971913869942476768252949603/8654475804074153795837356146987755724380787231702003000000000000000000000000000000000000000000000000000000000000 : ℝ) ≤ (log (15593557/5118500) - (3768006188474933055918910579035652659929403423045363552599/9832058201000000000000000000000000000000000000000000000000000000000000 : ℝ) - (941994621596273975765175229125897188061494603/862625720332904965878629975783643208510454940 : ℝ)) := by linarith
  have hAp : (0:ℝ) < (190293624285674345001629125976683795013936675640549901965355183114092432279782318321971913869942476768252949603/8654475804074153795837356146987755724380787231702003000000000000000000000000000000000000000000000000000000000000 : ℝ) := by norm_num
  have hBp : (0:ℝ) < (log (15593557/5118500) - (3768006188474933055918910579035652659929403423045363552599/9832058201000000000000000000000000000000000000000000000000000000000000 : ℝ) - (941994621596273975765175229125897188061494603/862625720332904965878629975783643208510454940 : ℝ)) := by linarith [h3, hAp]
  have h4 : (190293624285674345001629125976683795013936675640549901965355183114092432279782318321971913869942476768252949603/8654475804074153795837356146987755724380787231702003000000000000000000000000000000000000000000000000000000000000 : ℝ) * (0.05001129462455212990 : ℝ) ≤ (log (15593557/5118500) - (3768006188474933055918910579035652659929403423045363552599/9832058201000000000000000000000000000000000000000000000000000000000000 : ℝ) - (941994621596273975765175229125897188061494603/862625720332904965878629975783643208510454940 : ℝ)) * log (5368469/5106588) := mul_le_mul h3 hX (by norm_num) (le_of_lt hBp)
  have key : (0.011140609855 : ℝ) ≤ (1/5) * ((190293624285674345001629125976683795013936675640549901965355183114092432279782318321971913869942476768252949603/8654475804074153795837356146987755724380787231702003000000000000000000000000000000000000000000000000000000000000 : ℝ) * (500112946245521299/10000000000000000000 : ℝ) - ((-176633636223670422641793011996789060702789126/3234846451248393622044862409188662031914206025) : ℝ)) := by norm_num
  linarith [hmain, h4, key]

/-- Bounds for `∫ t in (2553294/1279625 : ℝ)..(5368469/2559250 : ℝ), (5 * t)⁻¹ * log (1 + t)` by the logarithm series at the midpoint. -/
private theorem in57_hi :
    (∫ t in (2553294/1279625 : ℝ)..(5368469/2559250 : ℝ), (5 * t)⁻¹ * log (1 + t)) ≤ (0.011140609856 : ℝ) := by
  have hxr : ∀ t ∈ uIcc (2553294/1279625 : ℝ) (5368469/2559250 : ℝ), |(1 : ℝ) * ((10475057/5118500 : ℝ) - t) / ((1 : ℝ) + (1 : ℝ) * (10475057/5118500 : ℝ))| ≤ (167941799/10000000000 : ℝ) := by
    intro t ht
    rw [uIcc_of_le (by norm_num)] at ht
    rw [abs_div, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < (1 : ℝ) + (1 : ℝ) * (10475057/5118500 : ℝ)), (by norm_num : |(1 : ℝ)| = (1 : ℝ))]
    rw [div_le_iff₀ (by norm_num : (0:ℝ) < (1 : ℝ) + (1 : ℝ) * (10475057/5118500 : ℝ))]
    have habs : |10475057/5118500 - t| ≤ (5368469/2559250 - 2553294/1279625) / 2 := by
      rw [abs_le]
      constructor <;> linarith [ht.1, ht.2]
    nlinarith [habs, abs_nonneg (10475057/5118500 - t)]
  have hmain := (log_affine_div_bounds (al := (1 : ℝ)) (be := (1 : ℝ)) (a := (2553294/1279625 : ℝ)) (b := (5368469/2559250 : ℝ)) (c := (10475057/5118500 : ℝ)) (r := (167941799/10000000000 : ℝ)) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hxr 6).2
  have hconv : (∫ t in (2553294/1279625 : ℝ)..(5368469/2559250 : ℝ), log ((1 : ℝ) + (1 : ℝ) * t) / t) = ∫ t in (2553294/1279625 : ℝ)..(5368469/2559250 : ℝ), log (1 + t) / t := by
    refine intervalIntegral.integral_congr (fun x _ => ?_)
    have hx : (1 : ℝ) + (1 : ℝ) * x = 1 + x := by ring
    rw [hx]
  rw [hconv] at hmain
  have heq : (∫ t in (2553294/1279625 : ℝ)..(5368469/2559250 : ℝ), (5 * t)⁻¹ * log (1 + t)) = (1/5) * ∫ t in (2553294/1279625 : ℝ)..(5368469/2559250 : ℝ), log (1 + t) / t := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr (fun t ht => ?_)
    rw [Set.uIcc_of_le (by norm_num)] at ht
    have ht0 : t ≠ 0 := by linarith [ht.1]
    field_simp
  rw [heq]
  have hv : log ((1 : ℝ) + (1 : ℝ) * (10475057/5118500 : ℝ)) = log (15593557/5118500) := by
    congr 1
    norm_num
  have hr : ((5368469/2559250 : ℝ) / (2553294/1279625 : ℝ)) = (5368469/5106588 : ℝ) := by norm_num
  rw [hv, hr] at hmain
  simp only [integral_sub_pow_div (a := (2553294/1279625 : ℝ)) (b := (5368469/2559250 : ℝ)) (c := (10475057/5118500 : ℝ)) (by norm_num) (by norm_num)] at hmain
  simp only [Finset.sum_range_succ] at hmain
  norm_num [Nat.choose] at hmain
  have hY := (lg64).2
  have hX := (lg65).2
  have hX0 : (0:ℝ) < log (5368469/5106588) := by
    have h := (lg65).1
    linarith
  have h3 : (log (15593557/5118500) + (3768006188474933055918910579035652659929403423045363552599/9832058201000000000000000000000000000000000000000000000000000000000000 : ℝ) - (941994621596273975765175229125897188061494603/862625720332904965878629975783643208510454940 : ℝ)) ≤ (190293624292307771726035175447871383336282936965255955135590395054639937720217681678028086130057523231747050397/8654475804074153795837356146987755724380787231702003000000000000000000000000000000000000000000000000000000000000 : ℝ) := by linarith
  have hBp : (0:ℝ) < (190293624292307771726035175447871383336282936965255955135590395054639937720217681678028086130057523231747050397/8654475804074153795837356146987755724380787231702003000000000000000000000000000000000000000000000000000000000000 : ℝ) := by norm_num
  have s1 : (log (15593557/5118500) + (3768006188474933055918910579035652659929403423045363552599/9832058201000000000000000000000000000000000000000000000000000000000000 : ℝ) - (941994621596273975765175229125897188061494603/862625720332904965878629975783643208510454940 : ℝ)) * log (5368469/5106588) ≤ (190293624292307771726035175447871383336282936965255955135590395054639937720217681678028086130057523231747050397/8654475804074153795837356146987755724380787231702003000000000000000000000000000000000000000000000000000000000000 : ℝ) * log (5368469/5106588) := mul_le_mul_of_nonneg_right h3 (le_of_lt hX0)
  have s2 : (190293624292307771726035175447871383336282936965255955135590395054639937720217681678028086130057523231747050397/8654475804074153795837356146987755724380787231702003000000000000000000000000000000000000000000000000000000000000 : ℝ) * log (5368469/5106588) ≤ (190293624292307771726035175447871383336282936965255955135590395054639937720217681678028086130057523231747050397/8654475804074153795837356146987755724380787231702003000000000000000000000000000000000000000000000000000000000000 : ℝ) * (0.05001129462455212991 : ℝ) := mul_le_mul_of_nonneg_left (by linarith [hX]) (le_of_lt hBp)
  have h4 := le_trans s1 s2
  have key : (1/5) * ((190293624292307771726035175447871383336282936965255955135590395054639937720217681678028086130057523231747050397/8654475804074153795837356146987755724380787231702003000000000000000000000000000000000000000000000000000000000000 : ℝ) * (5001129462455212991/100000000000000000000 : ℝ) - ((-176633636223670422641793011996789060702789126/3234846451248393622044862409188662031914206025) : ℝ)) ≤ (0.011140609856 : ℝ) := by norm_num
  linarith [hmain, h4, key]

/-- Bounds for `∫ t in (2553294/1279625 : ℝ)..(5368469/2559250 : ℝ), (5 * t)⁻¹ * log (177/50 - t)` by the logarithm series at the midpoint. -/
private theorem in58_lo :
    (0.004012967730 : ℝ) ≤ ∫ t in (2553294/1279625 : ℝ)..(5368469/2559250 : ℝ), (5 * t)⁻¹ * log (177/50 - t) := by
  have hxr : ∀ t ∈ uIcc (2553294/1279625 : ℝ) (5368469/2559250 : ℝ), |((-1) : ℝ) * ((10475057/5118500 : ℝ) - t) / ((177/50 : ℝ) + ((-1) : ℝ) * (10475057/5118500 : ℝ))| ≤ (342577403/10000000000 : ℝ) := by
    intro t ht
    rw [uIcc_of_le (by norm_num)] at ht
    rw [abs_div, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < (177/50 : ℝ) + ((-1) : ℝ) * (10475057/5118500 : ℝ)), (by norm_num : |((-1) : ℝ)| = (1 : ℝ))]
    rw [div_le_iff₀ (by norm_num : (0:ℝ) < (177/50 : ℝ) + ((-1) : ℝ) * (10475057/5118500 : ℝ))]
    have habs : |10475057/5118500 - t| ≤ (5368469/2559250 - 2553294/1279625) / 2 := by
      rw [abs_le]
      constructor <;> linarith [ht.1, ht.2]
    nlinarith [habs, abs_nonneg (10475057/5118500 - t)]
  have hmain := (log_affine_div_bounds (al := (177/50 : ℝ)) (be := ((-1) : ℝ)) (a := (2553294/1279625 : ℝ)) (b := (5368469/2559250 : ℝ)) (c := (10475057/5118500 : ℝ)) (r := (342577403/10000000000 : ℝ)) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hxr 7).1
  have hconv : (∫ t in (2553294/1279625 : ℝ)..(5368469/2559250 : ℝ), log ((177/50 : ℝ) + ((-1) : ℝ) * t) / t) = ∫ t in (2553294/1279625 : ℝ)..(5368469/2559250 : ℝ), log (177/50 - t) / t := by
    refine intervalIntegral.integral_congr (fun x _ => ?_)
    have hx : (177/50 : ℝ) + ((-1) : ℝ) * x = 177/50 - x := by ring
    rw [hx]
  rw [hconv] at hmain
  have heq : (∫ t in (2553294/1279625 : ℝ)..(5368469/2559250 : ℝ), (5 * t)⁻¹ * log (177/50 - t)) = (1/5) * ∫ t in (2553294/1279625 : ℝ)..(5368469/2559250 : ℝ), log (177/50 - t) / t := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr (fun t ht => ?_)
    rw [Set.uIcc_of_le (by norm_num)] at ht
    have ht0 : t ≠ 0 := by linarith [ht.1]
    field_simp
  rw [heq]
  have hv : log ((177/50 : ℝ) + ((-1) : ℝ) * (10475057/5118500 : ℝ)) = log (7644433/5118500) := by
    congr 1
    norm_num
  have hr : ((5368469/2559250 : ℝ) / (2553294/1279625 : ℝ)) = (5368469/5106588 : ℝ) := by norm_num
  rw [hv, hr] at hmain
  simp only [integral_sub_pow_div (a := (2553294/1279625 : ℝ)) (b := (5368469/2559250 : ℝ)) (c := (10475057/5118500 : ℝ)) (by norm_num) (by norm_num)] at hmain
  simp only [Finset.sum_range_succ] at hmain
  norm_num [Nat.choose] at hmain
  have hY := (lg66).1
  have hX := (lg65).1
  have hX0 : (0:ℝ) < log (5368469/5106588) := by
    have h := (lg65).1
    linarith
  have h3 : (2029146643250846565911153894993973858600043162880964874439890745868848369640482434834924402167068301669398832772274705184262309321/1031279123651437751215894214780841271222902695973719783496830000000000000000000000000000000000000000000000000000000000000000000000 : ℝ) ≤ (log (7644433/5118500) - (189701035728111430906017964632812156242305247871141923355262119316961/96574225970000000000000000000000000000000000000000000000000000000000000000000000 : ℝ) - ((-334557967061721122208605591535234561524138278404549/213572330151897100670263692465158728773169932344780) : ℝ)) := by linarith
  have hAp : (0:ℝ) < (2029146643250846565911153894993973858600043162880964874439890745868848369640482434834924402167068301669398832772274705184262309321/1031279123651437751215894214780841271222902695973719783496830000000000000000000000000000000000000000000000000000000000000000000000 : ℝ) := by norm_num
  have hBp : (0:ℝ) < (log (7644433/5118500) - (189701035728111430906017964632812156242305247871141923355262119316961/96574225970000000000000000000000000000000000000000000000000000000000000000000000 : ℝ) - ((-334557967061721122208605591535234561524138278404549/213572330151897100670263692465158728773169932344780) : ℝ)) := by linarith [h3, hAp]
  have h4 : (2029146643250846565911153894993973858600043162880964874439890745868848369640482434834924402167068301669398832772274705184262309321/1031279123651437751215894214780841271222902695973719783496830000000000000000000000000000000000000000000000000000000000000000000000 : ℝ) * (0.05001129462455212990 : ℝ) ≤ (log (7644433/5118500) - (189701035728111430906017964632812156242305247871141923355262119316961/96574225970000000000000000000000000000000000000000000000000000000000000000000000 : ℝ) - ((-334557967061721122208605591535234561524138278404549/213572330151897100670263692465158728773169932344780) : ℝ)) * log (5368469/5106588) := mul_le_mul h3 hX (by norm_num) (le_of_lt hBp)
  have key : (0.004012967730 : ℝ) ≤ (1/5) * ((2029146643250846565911153894993973858600043162880964874439890745868848369640482434834924402167068301669398832772274705184262309321/1031279123651437751215894214780841271222902695973719783496830000000000000000000000000000000000000000000000000000000000000000000000 : ℝ) * (500112946245521299/10000000000000000000 : ℝ) - (439181316788586836674338762988785482581692457895206/5606273666487298892594421927210416630295710724050475 : ℝ)) := by norm_num
  linarith [hmain, h4, key]

/-- Bounds for `∫ t in (2553294/1279625 : ℝ)..(5368469/2559250 : ℝ), (5 * t)⁻¹ * log (177/50 - t)` by the logarithm series at the midpoint. -/
private theorem in58_hi :
    (∫ t in (2553294/1279625 : ℝ)..(5368469/2559250 : ℝ), (5 * t)⁻¹ * log (177/50 - t)) ≤ (0.004012967731 : ℝ) := by
  have hxr : ∀ t ∈ uIcc (2553294/1279625 : ℝ) (5368469/2559250 : ℝ), |((-1) : ℝ) * ((10475057/5118500 : ℝ) - t) / ((177/50 : ℝ) + ((-1) : ℝ) * (10475057/5118500 : ℝ))| ≤ (342577403/10000000000 : ℝ) := by
    intro t ht
    rw [uIcc_of_le (by norm_num)] at ht
    rw [abs_div, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < (177/50 : ℝ) + ((-1) : ℝ) * (10475057/5118500 : ℝ)), (by norm_num : |((-1) : ℝ)| = (1 : ℝ))]
    rw [div_le_iff₀ (by norm_num : (0:ℝ) < (177/50 : ℝ) + ((-1) : ℝ) * (10475057/5118500 : ℝ))]
    have habs : |10475057/5118500 - t| ≤ (5368469/2559250 - 2553294/1279625) / 2 := by
      rw [abs_le]
      constructor <;> linarith [ht.1, ht.2]
    nlinarith [habs, abs_nonneg (10475057/5118500 - t)]
  have hmain := (log_affine_div_bounds (al := (177/50 : ℝ)) (be := ((-1) : ℝ)) (a := (2553294/1279625 : ℝ)) (b := (5368469/2559250 : ℝ)) (c := (10475057/5118500 : ℝ)) (r := (342577403/10000000000 : ℝ)) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hxr 7).2
  have hconv : (∫ t in (2553294/1279625 : ℝ)..(5368469/2559250 : ℝ), log ((177/50 : ℝ) + ((-1) : ℝ) * t) / t) = ∫ t in (2553294/1279625 : ℝ)..(5368469/2559250 : ℝ), log (177/50 - t) / t := by
    refine intervalIntegral.integral_congr (fun x _ => ?_)
    have hx : (177/50 : ℝ) + ((-1) : ℝ) * x = 177/50 - x := by ring
    rw [hx]
  rw [hconv] at hmain
  have heq : (∫ t in (2553294/1279625 : ℝ)..(5368469/2559250 : ℝ), (5 * t)⁻¹ * log (177/50 - t)) = (1/5) * ∫ t in (2553294/1279625 : ℝ)..(5368469/2559250 : ℝ), log (177/50 - t) / t := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr (fun t ht => ?_)
    rw [Set.uIcc_of_le (by norm_num)] at ht
    have ht0 : t ≠ 0 := by linarith [ht.1]
    field_simp
  rw [heq]
  have hv : log ((177/50 : ℝ) + ((-1) : ℝ) * (10475057/5118500 : ℝ)) = log (7644433/5118500) := by
    congr 1
    norm_num
  have hr : ((5368469/2559250 : ℝ) / (2553294/1279625 : ℝ)) = (5368469/5106588 : ℝ) := by norm_num
  rw [hv, hr] at hmain
  simp only [integral_sub_pow_div (a := (2553294/1279625 : ℝ)) (b := (5368469/2559250 : ℝ)) (c := (10475057/5118500 : ℝ)) (by norm_num) (by norm_num)] at hmain
  simp only [Finset.sum_range_succ] at hmain
  norm_num [Nat.choose] at hmain
  have hY := (lg66).2
  have hX := (lg65).2
  have hX0 : (0:ℝ) < log (5368469/5106588) := by
    have h := (lg65).1
    linarith
  have h3 : (log (7644433/5118500) + (189701035728111430906017964632812156242305247871141923355262119316961/96574225970000000000000000000000000000000000000000000000000000000000000000000000 : ℝ) - ((-334557967061721122208605591535234561524138278404549/213572330151897100670263692465158728773169932344780) : ℝ)) ≤ (2029146643254898055144734790442436086035357180681706528925347402586349117412725665165075597832931698330601167227725294815737690679/1031279123651437751215894214780841271222902695973719783496830000000000000000000000000000000000000000000000000000000000000000000000 : ℝ) := by linarith
  have hBp : (0:ℝ) < (2029146643254898055144734790442436086035357180681706528925347402586349117412725665165075597832931698330601167227725294815737690679/1031279123651437751215894214780841271222902695973719783496830000000000000000000000000000000000000000000000000000000000000000000000 : ℝ) := by norm_num
  have s1 : (log (7644433/5118500) + (189701035728111430906017964632812156242305247871141923355262119316961/96574225970000000000000000000000000000000000000000000000000000000000000000000000 : ℝ) - ((-334557967061721122208605591535234561524138278404549/213572330151897100670263692465158728773169932344780) : ℝ)) * log (5368469/5106588) ≤ (2029146643254898055144734790442436086035357180681706528925347402586349117412725665165075597832931698330601167227725294815737690679/1031279123651437751215894214780841271222902695973719783496830000000000000000000000000000000000000000000000000000000000000000000000 : ℝ) * log (5368469/5106588) := mul_le_mul_of_nonneg_right h3 (le_of_lt hX0)
  have s2 : (2029146643254898055144734790442436086035357180681706528925347402586349117412725665165075597832931698330601167227725294815737690679/1031279123651437751215894214780841271222902695973719783496830000000000000000000000000000000000000000000000000000000000000000000000 : ℝ) * log (5368469/5106588) ≤ (2029146643254898055144734790442436086035357180681706528925347402586349117412725665165075597832931698330601167227725294815737690679/1031279123651437751215894214780841271222902695973719783496830000000000000000000000000000000000000000000000000000000000000000000000 : ℝ) * (0.05001129462455212991 : ℝ) := mul_le_mul_of_nonneg_left (by linarith [hX]) (le_of_lt hBp)
  have h4 := le_trans s1 s2
  have key : (1/5) * ((2029146643254898055144734790442436086035357180681706528925347402586349117412725665165075597832931698330601167227725294815737690679/1031279123651437751215894214780841271222902695973719783496830000000000000000000000000000000000000000000000000000000000000000000000 : ℝ) * (5001129462455212991/100000000000000000000 : ℝ) - (439181316788586836674338762988785482581692457895206/5606273666487298892594421927210416630295710724050475 : ℝ)) ≤ (0.004012967731 : ℝ) := by norm_num
  linarith [hmain, h4, key]

/-- Bounds for `∫ t in (2553294/1279625 : ℝ)..(5368469/2559250 : ℝ), (5 * (227/50 - t))⁻¹ * log (177/50 - t)` by the logarithm series at the midpoint. -/
private theorem in59_lo :
    (0.003289113022 : ℝ) ≤ ∫ t in (2553294/1279625 : ℝ)..(5368469/2559250 : ℝ), (5 * (227/50 - t))⁻¹ * log (177/50 - t) := by
  have hxr : ∀ t ∈ uIcc (3125263/1279625 : ℝ) (6512407/2559250 : ℝ), |(1 : ℝ) * ((12762933/5118500 : ℝ) - t) / (((-1) : ℝ) + (1 : ℝ) * (12762933/5118500 : ℝ))| ≤ (342577403/10000000000 : ℝ) := by
    intro t ht
    rw [uIcc_of_le (by norm_num)] at ht
    rw [abs_div, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < ((-1) : ℝ) + (1 : ℝ) * (12762933/5118500 : ℝ)), (by norm_num : |(1 : ℝ)| = (1 : ℝ))]
    rw [div_le_iff₀ (by norm_num : (0:ℝ) < ((-1) : ℝ) + (1 : ℝ) * (12762933/5118500 : ℝ))]
    have habs : |12762933/5118500 - t| ≤ (6512407/2559250 - 3125263/1279625) / 2 := by
      rw [abs_le]
      constructor <;> linarith [ht.1, ht.2]
    nlinarith [habs, abs_nonneg (12762933/5118500 - t)]
  have hmain := (log_affine_div_bounds (al := ((-1) : ℝ)) (be := (1 : ℝ)) (a := (3125263/1279625 : ℝ)) (b := (6512407/2559250 : ℝ)) (c := (12762933/5118500 : ℝ)) (r := (342577403/10000000000 : ℝ)) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hxr 7).1
  have heq : (∫ t in (2553294/1279625 : ℝ)..(5368469/2559250 : ℝ), (5 * (227/50 - t))⁻¹ * log (177/50 - t)) = (1/5) * ∫ t in (2553294/1279625 : ℝ)..(5368469/2559250 : ℝ), log (177/50 - t) / (227/50 - t) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr (fun t ht => ?_)
    rw [Set.uIcc_of_le (by norm_num)] at ht
    have ht0 : (227/50 : ℝ) - t ≠ 0 := by linarith [ht.2]
    field_simp
  rw [heq]
  have hsub : (∫ t in (2553294/1279625 : ℝ)..(5368469/2559250 : ℝ), log (177/50 - t) / (227/50 - t)) = ∫ t in (3125263/1279625 : ℝ)..(6512407/2559250 : ℝ), log (((-1) + t)) / t := by
    have h1 : (∫ t in (2553294/1279625 : ℝ)..(5368469/2559250 : ℝ), log (177/50 - t) / (227/50 - t)) = ∫ t in (2553294/1279625 : ℝ)..(5368469/2559250 : ℝ), log ((177/50 : ℝ) + ((-1) : ℝ) * t) / (227/50 - t) := by
      refine intervalIntegral.integral_congr (fun x _ => ?_)
      have hx : (177/50 - x) = (177/50 : ℝ) + ((-1) : ℝ) * x := by ring
      rw [hx]
    rw [h1, shift_gen (al := (177/50 : ℝ)) (be := ((-1) : ℝ)) (al2 := ((-1) : ℝ)) (be2 := (1 : ℝ)) (p := (2553294/1279625 : ℝ)) (q := (5368469/2559250 : ℝ)) (by intro x; ring)]
    rw [show (227/50 : ℝ) - (5368469/2559250 : ℝ) = (3125263/1279625 : ℝ) by norm_num, show (227/50 : ℝ) - (2553294/1279625 : ℝ) = (6512407/2559250 : ℝ) by norm_num]
    try
      refine intervalIntegral.integral_congr (fun x _ => ?_)
      congr 1
      ring
  rw [hsub]
  have hv : log (((-1) : ℝ) + (1 : ℝ) * (12762933/5118500 : ℝ)) = log (7644433/5118500) := by
    congr 1
    norm_num
  have hr : ((6512407/2559250 : ℝ) / (3125263/1279625 : ℝ)) = (6512407/6250526 : ℝ) := by norm_num
  rw [hv, hr] at hmain
  simp only [integral_sub_pow_div (a := (3125263/1279625 : ℝ)) (b := (6512407/2559250 : ℝ)) (c := (12762933/5118500 : ℝ)) (by norm_num) (by norm_num)] at hmain
  simp only [Finset.sum_range_succ] at hmain
  norm_num [Nat.choose] at hmain
  have hY := (lg66).1
  have hX := (lg67).2
  have hX0 : (0:ℝ) < log (6512407/6250526) := by
    have h := (lg67).1
    linarith
  have h3 : ((-18074284675436335367735820682829193522875864446680166804375909254131151630359517565165075597832931698330601167227725294815737690679/1031279123651437751215894214780841271222902695973719783496830000000000000000000000000000000000000000000000000000000000000000000000) : ℝ) ≤ (log (7644433/5118500) - (189701035728111430906017964632812156242305247871141923355262119316961/96574225970000000000000000000000000000000000000000000000000000000000000000000000 : ℝ) - (3828753955299872501578628284613877561973403559478251/213572330151897100670263692465158728773169932344780 : ℝ)) := by linarith
  have hneg : ((-18074284675436335367735820682829193522875864446680166804375909254131151630359517565165075597832931698330601167227725294815737690679/1031279123651437751215894214780841271222902695973719783496830000000000000000000000000000000000000000000000000000000000000000000000) : ℝ) ≤ 0 := by norm_num
  have s1 : ((-18074284675436335367735820682829193522875864446680166804375909254131151630359517565165075597832931698330601167227725294815737690679/1031279123651437751215894214780841271222902695973719783496830000000000000000000000000000000000000000000000000000000000000000000000) : ℝ) * (0.04104350654013953351 : ℝ) ≤ ((-18074284675436335367735820682829193522875864446680166804375909254131151630359517565165075597832931698330601167227725294815737690679/1031279123651437751215894214780841271222902695973719783496830000000000000000000000000000000000000000000000000000000000000000000000) : ℝ) * log (6512407/6250526) := mul_le_mul_of_nonpos_left (by linarith [hX]) hneg
  have s2 : ((-18074284675436335367735820682829193522875864446680166804375909254131151630359517565165075597832931698330601167227725294815737690679/1031279123651437751215894214780841271222902695973719783496830000000000000000000000000000000000000000000000000000000000000000000000) : ℝ) * log (6512407/6250526) ≤ (log (7644433/5118500) - (189701035728111430906017964632812156242305247871141923355262119316961/96574225970000000000000000000000000000000000000000000000000000000000000000000000 : ℝ) - (3828753955299872501578628284613877561973403559478251/213572330151897100670263692465158728773169932344780 : ℝ)) * log (6512407/6250526) := mul_le_mul_of_nonneg_right h3 (le_of_lt hX0)
  have h4 := le_trans s1 s2
  have key : (0.003289113022 : ℝ) ≤ (1/5) * (((-18074284675436335367735820682829193522875864446680166804375909254131151630359517565165075597832931698330601167227725294815737690679/1031279123651437751215894214780841271222902695973719783496830000000000000000000000000000000000000000000000000000000000000000000000) : ℝ) * (4104350654013953351/100000000000000000000 : ℝ) - ((-12374910293951788126423966921870769317462388167822018/16818820999461896677783265781631249890887132172151425) : ℝ)) := by norm_num
  linarith [hmain, h4, key]

/-- Bounds for `∫ t in (2553294/1279625 : ℝ)..(5368469/2559250 : ℝ), (5 * (227/50 - t))⁻¹ * log (177/50 - t)` by the logarithm series at the midpoint. -/
private theorem in59_hi :
    (∫ t in (2553294/1279625 : ℝ)..(5368469/2559250 : ℝ), (5 * (227/50 - t))⁻¹ * log (177/50 - t)) ≤ (0.003289113023 : ℝ) := by
  have hxr : ∀ t ∈ uIcc (3125263/1279625 : ℝ) (6512407/2559250 : ℝ), |(1 : ℝ) * ((12762933/5118500 : ℝ) - t) / (((-1) : ℝ) + (1 : ℝ) * (12762933/5118500 : ℝ))| ≤ (342577403/10000000000 : ℝ) := by
    intro t ht
    rw [uIcc_of_le (by norm_num)] at ht
    rw [abs_div, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < ((-1) : ℝ) + (1 : ℝ) * (12762933/5118500 : ℝ)), (by norm_num : |(1 : ℝ)| = (1 : ℝ))]
    rw [div_le_iff₀ (by norm_num : (0:ℝ) < ((-1) : ℝ) + (1 : ℝ) * (12762933/5118500 : ℝ))]
    have habs : |12762933/5118500 - t| ≤ (6512407/2559250 - 3125263/1279625) / 2 := by
      rw [abs_le]
      constructor <;> linarith [ht.1, ht.2]
    nlinarith [habs, abs_nonneg (12762933/5118500 - t)]
  have hmain := (log_affine_div_bounds (al := ((-1) : ℝ)) (be := (1 : ℝ)) (a := (3125263/1279625 : ℝ)) (b := (6512407/2559250 : ℝ)) (c := (12762933/5118500 : ℝ)) (r := (342577403/10000000000 : ℝ)) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hxr 7).2
  have heq : (∫ t in (2553294/1279625 : ℝ)..(5368469/2559250 : ℝ), (5 * (227/50 - t))⁻¹ * log (177/50 - t)) = (1/5) * ∫ t in (2553294/1279625 : ℝ)..(5368469/2559250 : ℝ), log (177/50 - t) / (227/50 - t) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr (fun t ht => ?_)
    rw [Set.uIcc_of_le (by norm_num)] at ht
    have ht0 : (227/50 : ℝ) - t ≠ 0 := by linarith [ht.2]
    field_simp
  rw [heq]
  have hsub : (∫ t in (2553294/1279625 : ℝ)..(5368469/2559250 : ℝ), log (177/50 - t) / (227/50 - t)) = ∫ t in (3125263/1279625 : ℝ)..(6512407/2559250 : ℝ), log (((-1) + t)) / t := by
    have h1 : (∫ t in (2553294/1279625 : ℝ)..(5368469/2559250 : ℝ), log (177/50 - t) / (227/50 - t)) = ∫ t in (2553294/1279625 : ℝ)..(5368469/2559250 : ℝ), log ((177/50 : ℝ) + ((-1) : ℝ) * t) / (227/50 - t) := by
      refine intervalIntegral.integral_congr (fun x _ => ?_)
      have hx : (177/50 - x) = (177/50 : ℝ) + ((-1) : ℝ) * x := by ring
      rw [hx]
    rw [h1, shift_gen (al := (177/50 : ℝ)) (be := ((-1) : ℝ)) (al2 := ((-1) : ℝ)) (be2 := (1 : ℝ)) (p := (2553294/1279625 : ℝ)) (q := (5368469/2559250 : ℝ)) (by intro x; ring)]
    rw [show (227/50 : ℝ) - (5368469/2559250 : ℝ) = (3125263/1279625 : ℝ) by norm_num, show (227/50 : ℝ) - (2553294/1279625 : ℝ) = (6512407/2559250 : ℝ) by norm_num]
    try
      refine intervalIntegral.integral_congr (fun x _ => ?_)
      congr 1
      ring
  rw [hsub]
  have hv : log (((-1) : ℝ) + (1 : ℝ) * (12762933/5118500 : ℝ)) = log (7644433/5118500) := by
    congr 1
    norm_num
  have hr : ((6512407/2559250 : ℝ) / (3125263/1279625 : ℝ)) = (6512407/6250526 : ℝ) := by norm_num
  rw [hv, hr] at hmain
  simp only [integral_sub_pow_div (a := (3125263/1279625 : ℝ)) (b := (6512407/2559250 : ℝ)) (c := (12762933/5118500 : ℝ)) (by norm_num) (by norm_num)] at hmain
  simp only [Finset.sum_range_succ] at hmain
  norm_num [Nat.choose] at hmain
  have hY := (lg66).2
  have hX := (lg67).1
  have hX0 : (0:ℝ) < log (6512407/6250526) := by
    have h := (lg67).1
    linarith
  have h3 : (log (7644433/5118500) + (189701035728111430906017964632812156242305247871141923355262119316961/96574225970000000000000000000000000000000000000000000000000000000000000000000000 : ℝ) - (3828753955299872501578628284613877561973403559478251/213572330151897100670263692465158728773169932344780 : ℝ)) ≤ ((-18074284675432283878502239787380731295440550428879425149890452597413650882587274334834924402167068301669398832772274705184262309321/1031279123651437751215894214780841271222902695973719783496830000000000000000000000000000000000000000000000000000000000000000000000) : ℝ) := by linarith
  have hneg : ((-18074284675432283878502239787380731295440550428879425149890452597413650882587274334834924402167068301669398832772274705184262309321/1031279123651437751215894214780841271222902695973719783496830000000000000000000000000000000000000000000000000000000000000000000000) : ℝ) ≤ 0 := by norm_num
  have s1 : (log (7644433/5118500) + (189701035728111430906017964632812156242305247871141923355262119316961/96574225970000000000000000000000000000000000000000000000000000000000000000000000 : ℝ) - (3828753955299872501578628284613877561973403559478251/213572330151897100670263692465158728773169932344780 : ℝ)) * log (6512407/6250526) ≤ ((-18074284675432283878502239787380731295440550428879425149890452597413650882587274334834924402167068301669398832772274705184262309321/1031279123651437751215894214780841271222902695973719783496830000000000000000000000000000000000000000000000000000000000000000000000) : ℝ) * log (6512407/6250526) := mul_le_mul_of_nonneg_right h3 (le_of_lt hX0)
  have s2 : ((-18074284675432283878502239787380731295440550428879425149890452597413650882587274334834924402167068301669398832772274705184262309321/1031279123651437751215894214780841271222902695973719783496830000000000000000000000000000000000000000000000000000000000000000000000) : ℝ) * log (6512407/6250526) ≤ ((-18074284675432283878502239787380731295440550428879425149890452597413650882587274334834924402167068301669398832772274705184262309321/1031279123651437751215894214780841271222902695973719783496830000000000000000000000000000000000000000000000000000000000000000000000) : ℝ) * (0.04104350654013953350 : ℝ) := by
    exact mul_le_mul_of_nonpos_left (by linarith [hX]) hneg
  have h4 := le_trans s1 s2
  have key : (1/5) * (((-18074284675432283878502239787380731295440550428879425149890452597413650882587274334834924402167068301669398832772274705184262309321/1031279123651437751215894214780841271222902695973719783496830000000000000000000000000000000000000000000000000000000000000000000000) : ℝ) * (82087013080279067/2000000000000000000 : ℝ) - ((-12374910293951788126423966921870769317462388167822018/16818820999461896677783265781631249890887132172151425) : ℝ)) ≤ (0.003289113023 : ℝ) := by norm_num
  linarith [hmain, h4, key]

/-- Bounds for `∫ t in (5368469/2559250 : ℝ)..(11/5 : ℝ), (5 * t)⁻¹ * log (1 + t)` by the logarithm series at the midpoint. -/
private theorem in60_lo :
    (0.010924722538 : ℝ) ≤ ∫ t in (5368469/2559250 : ℝ)..(11/5 : ℝ), (5 * t)⁻¹ * log (1 + t) := by
  have hxr : ∀ t ∈ uIcc (5368469/2559250 : ℝ) (11/5 : ℝ), |(1 : ℝ) * ((10998819/5118500 : ℝ) - t) / ((1 : ℝ) + (1 : ℝ) * (10998819/5118500 : ℝ))| ≤ (8124211/500000000 : ℝ) := by
    intro t ht
    rw [uIcc_of_le (by norm_num)] at ht
    rw [abs_div, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < (1 : ℝ) + (1 : ℝ) * (10998819/5118500 : ℝ)), (by norm_num : |(1 : ℝ)| = (1 : ℝ))]
    rw [div_le_iff₀ (by norm_num : (0:ℝ) < (1 : ℝ) + (1 : ℝ) * (10998819/5118500 : ℝ))]
    have habs : |10998819/5118500 - t| ≤ (11/5 - 5368469/2559250) / 2 := by
      rw [abs_le]
      constructor <;> linarith [ht.1, ht.2]
    nlinarith [habs, abs_nonneg (10998819/5118500 - t)]
  have hmain := (log_affine_div_bounds (al := (1 : ℝ)) (be := (1 : ℝ)) (a := (5368469/2559250 : ℝ)) (b := (11/5 : ℝ)) (c := (10998819/5118500 : ℝ)) (r := (8124211/500000000 : ℝ)) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hxr 6).1
  have hconv : (∫ t in (5368469/2559250 : ℝ)..(11/5 : ℝ), log ((1 : ℝ) + (1 : ℝ) * t) / t) = ∫ t in (5368469/2559250 : ℝ)..(11/5 : ℝ), log (1 + t) / t := by
    refine intervalIntegral.integral_congr (fun x _ => ?_)
    have hx : (1 : ℝ) + (1 : ℝ) * x = 1 + x := by ring
    rw [hx]
  rw [hconv] at hmain
  have heq : (∫ t in (5368469/2559250 : ℝ)..(11/5 : ℝ), (5 * t)⁻¹ * log (1 + t)) = (1/5) * ∫ t in (5368469/2559250 : ℝ)..(11/5 : ℝ), log (1 + t) / t := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr (fun t ht => ?_)
    rw [Set.uIcc_of_le (by norm_num)] at ht
    have ht0 : t ≠ 0 := by linarith [ht.1]
    field_simp
  rw [heq]
  have hv : log ((1 : ℝ) + (1 : ℝ) * (10998819/5118500 : ℝ)) = log (16117319/5118500) := by
    congr 1
    norm_num
  have hr : ((11/5 : ℝ) / (5368469/2559250 : ℝ)) = (5630350/5368469 : ℝ) := by norm_num
  rw [hv, hr] at hmain
  simp only [integral_sub_pow_div (a := (5368469/2559250 : ℝ)) (b := (11/5 : ℝ)) (c := (10998819/5118500 : ℝ)) (by norm_num) (by norm_num)] at hmain
  simp only [Finset.sum_range_succ] at hmain
  norm_num [Nat.choose] at hmain
  have hY := (lg68).1
  have hX := (lg69).1
  have hX0 : (0:ℝ) < log (5630350/5368469) := by
    have h := (lg69).1
    linarith
  have h3 : (3391300412459746362578343318810523989063091631411375034369404229240031859226748079489363512325316181749/134720064676278792228898743532408178405167821249170453125000000000000000000000000000000000000000000000000 : ℝ) ≤ (log (16117319/5118500) - (2335975910655412705145715161354586246692811060571/7685559203125000000000000000000000000000000000000000000000000 : ℝ) - (393301392763047407596122255092008345952451969/350579733017997464504174633652241965417441620 : ℝ)) := by linarith
  have hAp : (0:ℝ) < (3391300412459746362578343318810523989063091631411375034369404229240031859226748079489363512325316181749/134720064676278792228898743532408178405167821249170453125000000000000000000000000000000000000000000000000 : ℝ) := by norm_num
  have hBp : (0:ℝ) < (log (16117319/5118500) - (2335975910655412705145715161354586246692811060571/7685559203125000000000000000000000000000000000000000000000000 : ℝ) - (393301392763047407596122255092008345952451969/350579733017997464504174633652241965417441620 : ℝ)) := by linarith [h3, hAp]
  have h4 : (3391300412459746362578343318810523989063091631411375034369404229240031859226748079489363512325316181749/134720064676278792228898743532408178405167821249170453125000000000000000000000000000000000000000000000000 : ℝ) * (0.04762884173151812281 : ℝ) ≤ (log (16117319/5118500) - (2335975910655412705145715161354586246692811060571/7685559203125000000000000000000000000000000000000000000000000 : ℝ) - (393301392763047407596122255092008345952451969/350579733017997464504174633652241965417441620 : ℝ)) * log (5630350/5368469) := mul_le_mul h3 hX (by norm_num) (le_of_lt hBp)
  have key : (0.010924722538 : ℝ) ≤ (1/5) * ((3391300412459746362578343318810523989063091631411375034369404229240031859226748079489363512325316181749/134720064676278792228898743532408178405167821249170453125000000000000000000000000000000000000000000000000 : ℝ) * (4762884173151812281/100000000000000000000 : ℝ) - ((-210708012925566320561292223600084590827188982/3944021996452471475671964628587722110946218225) : ℝ)) := by norm_num
  linarith [hmain, h4, key]

/-- Bounds for `∫ t in (5368469/2559250 : ℝ)..(11/5 : ℝ), (5 * t)⁻¹ * log (1 + t)` by the logarithm series at the midpoint. -/
private theorem in60_hi :
    (∫ t in (5368469/2559250 : ℝ)..(11/5 : ℝ), (5 * t)⁻¹ * log (1 + t)) ≤ (0.010924722539 : ℝ) := by
  have hxr : ∀ t ∈ uIcc (5368469/2559250 : ℝ) (11/5 : ℝ), |(1 : ℝ) * ((10998819/5118500 : ℝ) - t) / ((1 : ℝ) + (1 : ℝ) * (10998819/5118500 : ℝ))| ≤ (8124211/500000000 : ℝ) := by
    intro t ht
    rw [uIcc_of_le (by norm_num)] at ht
    rw [abs_div, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < (1 : ℝ) + (1 : ℝ) * (10998819/5118500 : ℝ)), (by norm_num : |(1 : ℝ)| = (1 : ℝ))]
    rw [div_le_iff₀ (by norm_num : (0:ℝ) < (1 : ℝ) + (1 : ℝ) * (10998819/5118500 : ℝ))]
    have habs : |10998819/5118500 - t| ≤ (11/5 - 5368469/2559250) / 2 := by
      rw [abs_le]
      constructor <;> linarith [ht.1, ht.2]
    nlinarith [habs, abs_nonneg (10998819/5118500 - t)]
  have hmain := (log_affine_div_bounds (al := (1 : ℝ)) (be := (1 : ℝ)) (a := (5368469/2559250 : ℝ)) (b := (11/5 : ℝ)) (c := (10998819/5118500 : ℝ)) (r := (8124211/500000000 : ℝ)) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hxr 6).2
  have hconv : (∫ t in (5368469/2559250 : ℝ)..(11/5 : ℝ), log ((1 : ℝ) + (1 : ℝ) * t) / t) = ∫ t in (5368469/2559250 : ℝ)..(11/5 : ℝ), log (1 + t) / t := by
    refine intervalIntegral.integral_congr (fun x _ => ?_)
    have hx : (1 : ℝ) + (1 : ℝ) * x = 1 + x := by ring
    rw [hx]
  rw [hconv] at hmain
  have heq : (∫ t in (5368469/2559250 : ℝ)..(11/5 : ℝ), (5 * t)⁻¹ * log (1 + t)) = (1/5) * ∫ t in (5368469/2559250 : ℝ)..(11/5 : ℝ), log (1 + t) / t := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr (fun t ht => ?_)
    rw [Set.uIcc_of_le (by norm_num)] at ht
    have ht0 : t ≠ 0 := by linarith [ht.1]
    field_simp
  rw [heq]
  have hv : log ((1 : ℝ) + (1 : ℝ) * (10998819/5118500 : ℝ)) = log (16117319/5118500) := by
    congr 1
    norm_num
  have hr : ((11/5 : ℝ) / (5368469/2559250 : ℝ)) = (5630350/5368469 : ℝ) := by norm_num
  rw [hv, hr] at hmain
  simp only [integral_sub_pow_div (a := (5368469/2559250 : ℝ)) (b := (11/5 : ℝ)) (c := (10998819/5118500 : ℝ)) (by norm_num) (by norm_num)] at hmain
  simp only [Finset.sum_range_succ] at hmain
  norm_num [Nat.choose] at hmain
  have hY := (lg68).2
  have hX := (lg69).2
  have hX0 : (0:ℝ) < log (5630350/5368469) := by
    have h := (lg69).1
    linarith
  have h3 : (log (16117319/5118500) + (2335975910655412705145715161354586246692811060571/7685559203125000000000000000000000000000000000000000000000000 : ℝ) - (393301392763047407596122255092008345952451969/350579733017997464504174633652241965417441620 : ℝ)) ≤ (3391300412541640945034948774044253946642369106463040191816866332435180484523251920510636487674683818251/134720064676278792228898743532408178405167821249170453125000000000000000000000000000000000000000000000000 : ℝ) := by linarith
  have hBp : (0:ℝ) < (3391300412541640945034948774044253946642369106463040191816866332435180484523251920510636487674683818251/134720064676278792228898743532408178405167821249170453125000000000000000000000000000000000000000000000000 : ℝ) := by norm_num
  have s1 : (log (16117319/5118500) + (2335975910655412705145715161354586246692811060571/7685559203125000000000000000000000000000000000000000000000000 : ℝ) - (393301392763047407596122255092008345952451969/350579733017997464504174633652241965417441620 : ℝ)) * log (5630350/5368469) ≤ (3391300412541640945034948774044253946642369106463040191816866332435180484523251920510636487674683818251/134720064676278792228898743532408178405167821249170453125000000000000000000000000000000000000000000000000 : ℝ) * log (5630350/5368469) := mul_le_mul_of_nonneg_right h3 (le_of_lt hX0)
  have s2 : (3391300412541640945034948774044253946642369106463040191816866332435180484523251920510636487674683818251/134720064676278792228898743532408178405167821249170453125000000000000000000000000000000000000000000000000 : ℝ) * log (5630350/5368469) ≤ (3391300412541640945034948774044253946642369106463040191816866332435180484523251920510636487674683818251/134720064676278792228898743532408178405167821249170453125000000000000000000000000000000000000000000000000 : ℝ) * (0.04762884173151812282 : ℝ) := mul_le_mul_of_nonneg_left (by linarith [hX]) (le_of_lt hBp)
  have h4 := le_trans s1 s2
  have key : (1/5) * ((3391300412541640945034948774044253946642369106463040191816866332435180484523251920510636487674683818251/134720064676278792228898743532408178405167821249170453125000000000000000000000000000000000000000000000000 : ℝ) * (2381442086575906141/50000000000000000000 : ℝ) - ((-210708012925566320561292223600084590827188982/3944021996452471475671964628587722110946218225) : ℝ)) ≤ (0.010924722539 : ℝ) := by norm_num
  linarith [hmain, h4, key]

/-- Bounds for `∫ t in (5368469/2559250 : ℝ)..(11/5 : ℝ), (5 * t)⁻¹ * log (177/50 - t)` by the logarithm series at the midpoint. -/
private theorem in61_lo :
    (0.003145475306 : ℝ) ≤ ∫ t in (5368469/2559250 : ℝ)..(11/5 : ℝ), (5 * t)⁻¹ * log (177/50 - t) := by
  have hxr : ∀ t ∈ uIcc (5368469/2559250 : ℝ) (11/5 : ℝ), |((-1) : ℝ) * ((10998819/5118500 : ℝ) - t) / ((177/50 : ℝ) + ((-1) : ℝ) * (10998819/5118500 : ℝ))| ≤ (183887867/5000000000 : ℝ) := by
    intro t ht
    rw [uIcc_of_le (by norm_num)] at ht
    rw [abs_div, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < (177/50 : ℝ) + ((-1) : ℝ) * (10998819/5118500 : ℝ)), (by norm_num : |((-1) : ℝ)| = (1 : ℝ))]
    rw [div_le_iff₀ (by norm_num : (0:ℝ) < (177/50 : ℝ) + ((-1) : ℝ) * (10998819/5118500 : ℝ))]
    have habs : |10998819/5118500 - t| ≤ (11/5 - 5368469/2559250) / 2 := by
      rw [abs_le]
      constructor <;> linarith [ht.1, ht.2]
    nlinarith [habs, abs_nonneg (10998819/5118500 - t)]
  have hmain := (log_affine_div_bounds (al := (177/50 : ℝ)) (be := ((-1) : ℝ)) (a := (5368469/2559250 : ℝ)) (b := (11/5 : ℝ)) (c := (10998819/5118500 : ℝ)) (r := (183887867/5000000000 : ℝ)) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hxr 8).1
  have hconv : (∫ t in (5368469/2559250 : ℝ)..(11/5 : ℝ), log ((177/50 : ℝ) + ((-1) : ℝ) * t) / t) = ∫ t in (5368469/2559250 : ℝ)..(11/5 : ℝ), log (177/50 - t) / t := by
    refine intervalIntegral.integral_congr (fun x _ => ?_)
    have hx : (177/50 : ℝ) + ((-1) : ℝ) * x = 177/50 - x := by ring
    rw [hx]
  rw [hconv] at hmain
  have heq : (∫ t in (5368469/2559250 : ℝ)..(11/5 : ℝ), (5 * t)⁻¹ * log (177/50 - t)) = (1/5) * ∫ t in (5368469/2559250 : ℝ)..(11/5 : ℝ), log (177/50 - t) / t := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr (fun t ht => ?_)
    rw [Set.uIcc_of_le (by norm_num)] at ht
    have ht0 : t ≠ 0 := by linarith [ht.1]
    field_simp
  rw [heq]
  have hv : log ((177/50 : ℝ) + ((-1) : ℝ) * (10998819/5118500 : ℝ)) = log (7120671/5118500) := by
    congr 1
    norm_num
  have hr : ((11/5 : ℝ) / (5368469/2559250 : ℝ)) = (5630350/5368469 : ℝ) := by norm_num
  rw [hv, hr] at hmain
  simp only [integral_sub_pow_div (a := (5368469/2559250 : ℝ)) (b := (11/5 : ℝ)) (c := (10998819/5118500 : ℝ)) (by norm_num) (by norm_num)] at hmain
  simp only [Finset.sum_range_succ] at hmain
  norm_num [Nat.choose] at hmain
  have hY := (lg70).1
  have hX := (lg69).2
  have hX0 : (0:ℝ) < log (5630350/5368469) := by
    have h := (lg69).1
    linarith
  have h3 : ((-2030658676131500052516085898588763690935651860247960736383723626118589402636364564511494124759662362327957617508262072246195818040228745147/1895195206924827911569257911682705270617676999056669066398489453125000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ) ≤ (log (7120671/5118500) - (240423921875860832633357140910660256579699059153835743637425162169619733147/1881293801953125000000000000000000000000000000000000000000000000000000000000000000000000 : ℝ) - (395352943443311203499297651383889194919762639127523161/282068998147995705525414532762948677378469765982880280 : ℝ)) := by linarith
  have hneg : ((-2030658676131500052516085898588763690935651860247960736383723626118589402636364564511494124759662362327957617508262072246195818040228745147/1895195206924827911569257911682705270617676999056669066398489453125000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ) ≤ 0 := by norm_num
  have s1 : ((-2030658676131500052516085898588763690935651860247960736383723626118589402636364564511494124759662362327957617508262072246195818040228745147/1895195206924827911569257911682705270617676999056669066398489453125000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ) * (0.04762884173151812282 : ℝ) ≤ ((-2030658676131500052516085898588763690935651860247960736383723626118589402636364564511494124759662362327957617508262072246195818040228745147/1895195206924827911569257911682705270617676999056669066398489453125000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ) * log (5630350/5368469) := mul_le_mul_of_nonpos_left (by linarith [hX]) hneg
  have s2 : ((-2030658676131500052516085898588763690935651860247960736383723626118589402636364564511494124759662362327957617508262072246195818040228745147/1895195206924827911569257911682705270617676999056669066398489453125000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ) * log (5630350/5368469) ≤ (log (7120671/5118500) - (240423921875860832633357140910660256579699059153835743637425162169619733147/1881293801953125000000000000000000000000000000000000000000000000000000000000000000000000 : ℝ) - (395352943443311203499297651383889194919762639127523161/282068998147995705525414532762948677378469765982880280 : ℝ)) * log (5630350/5368469) := mul_le_mul_of_nonneg_right h3 (le_of_lt hX0)
  have h4 := le_trans s1 s2
  have key : (0.003145475306 : ℝ) ≤ (1/5) * (((-2030658676131500052516085898588763690935651860247960736383723626118589402636364564511494124759662362327957617508262072246195818040228745147/1895195206924827911569257911682705270617676999056669066398489453125000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ) * (2381442086575906141/50000000000000000000 : ℝ) - ((-180178276449223461610265743034712490035605380452916354954/2698871432904791409930356926292488313741871029644946379075) : ℝ)) := by norm_num
  linarith [hmain, h4, key]

/-- Bounds for `∫ t in (5368469/2559250 : ℝ)..(11/5 : ℝ), (5 * t)⁻¹ * log (177/50 - t)` by the logarithm series at the midpoint. -/
private theorem in61_hi :
    (∫ t in (5368469/2559250 : ℝ)..(11/5 : ℝ), (5 * t)⁻¹ * log (177/50 - t)) ≤ (0.003145475307 : ℝ) := by
  have hxr : ∀ t ∈ uIcc (5368469/2559250 : ℝ) (11/5 : ℝ), |((-1) : ℝ) * ((10998819/5118500 : ℝ) - t) / ((177/50 : ℝ) + ((-1) : ℝ) * (10998819/5118500 : ℝ))| ≤ (183887867/5000000000 : ℝ) := by
    intro t ht
    rw [uIcc_of_le (by norm_num)] at ht
    rw [abs_div, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < (177/50 : ℝ) + ((-1) : ℝ) * (10998819/5118500 : ℝ)), (by norm_num : |((-1) : ℝ)| = (1 : ℝ))]
    rw [div_le_iff₀ (by norm_num : (0:ℝ) < (177/50 : ℝ) + ((-1) : ℝ) * (10998819/5118500 : ℝ))]
    have habs : |10998819/5118500 - t| ≤ (11/5 - 5368469/2559250) / 2 := by
      rw [abs_le]
      constructor <;> linarith [ht.1, ht.2]
    nlinarith [habs, abs_nonneg (10998819/5118500 - t)]
  have hmain := (log_affine_div_bounds (al := (177/50 : ℝ)) (be := ((-1) : ℝ)) (a := (5368469/2559250 : ℝ)) (b := (11/5 : ℝ)) (c := (10998819/5118500 : ℝ)) (r := (183887867/5000000000 : ℝ)) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hxr 8).2
  have hconv : (∫ t in (5368469/2559250 : ℝ)..(11/5 : ℝ), log ((177/50 : ℝ) + ((-1) : ℝ) * t) / t) = ∫ t in (5368469/2559250 : ℝ)..(11/5 : ℝ), log (177/50 - t) / t := by
    refine intervalIntegral.integral_congr (fun x _ => ?_)
    have hx : (177/50 : ℝ) + ((-1) : ℝ) * x = 177/50 - x := by ring
    rw [hx]
  rw [hconv] at hmain
  have heq : (∫ t in (5368469/2559250 : ℝ)..(11/5 : ℝ), (5 * t)⁻¹ * log (177/50 - t)) = (1/5) * ∫ t in (5368469/2559250 : ℝ)..(11/5 : ℝ), log (177/50 - t) / t := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr (fun t ht => ?_)
    rw [Set.uIcc_of_le (by norm_num)] at ht
    have ht0 : t ≠ 0 := by linarith [ht.1]
    field_simp
  rw [heq]
  have hv : log ((177/50 : ℝ) + ((-1) : ℝ) * (10998819/5118500 : ℝ)) = log (7120671/5118500) := by
    congr 1
    norm_num
  have hr : ((11/5 : ℝ) / (5368469/2559250 : ℝ)) = (5630350/5368469 : ℝ) := by norm_num
  rw [hv, hr] at hmain
  simp only [integral_sub_pow_div (a := (5368469/2559250 : ℝ)) (b := (11/5 : ℝ)) (c := (10998819/5118500 : ℝ)) (by norm_num) (by norm_num)] at hmain
  simp only [Finset.sum_range_succ] at hmain
  norm_num [Nat.choose] at hmain
  have hY := (lg70).2
  have hX := (lg69).1
  have hX0 : (0:ℝ) < log (5630350/5368469) := by
    have h := (lg69).1
    linarith
  have h3 : (log (7120671/5118500) + (240423921875860832633357140910660256579699059153835743637425162169619733147/1881293801953125000000000000000000000000000000000000000000000000000000000000000000000000 : ℝ) - (395352943443311203499297651383889194919762639127523161/282068998147995705525414532762948677378469765982880280 : ℝ)) ≤ ((-2030658676131015651534460117566718683826404163007146295369202050153656207946320072207255875240337637672042382491737927753804181959771254853/1895195206924827911569257911682705270617676999056669066398489453125000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ) := by linarith
  have hneg : ((-2030658676131015651534460117566718683826404163007146295369202050153656207946320072207255875240337637672042382491737927753804181959771254853/1895195206924827911569257911682705270617676999056669066398489453125000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ) ≤ 0 := by norm_num
  have s1 : (log (7120671/5118500) + (240423921875860832633357140910660256579699059153835743637425162169619733147/1881293801953125000000000000000000000000000000000000000000000000000000000000000000000000 : ℝ) - (395352943443311203499297651383889194919762639127523161/282068998147995705525414532762948677378469765982880280 : ℝ)) * log (5630350/5368469) ≤ ((-2030658676131015651534460117566718683826404163007146295369202050153656207946320072207255875240337637672042382491737927753804181959771254853/1895195206924827911569257911682705270617676999056669066398489453125000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ) * log (5630350/5368469) := mul_le_mul_of_nonneg_right h3 (le_of_lt hX0)
  have s2 : ((-2030658676131015651534460117566718683826404163007146295369202050153656207946320072207255875240337637672042382491737927753804181959771254853/1895195206924827911569257911682705270617676999056669066398489453125000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ) * log (5630350/5368469) ≤ ((-2030658676131015651534460117566718683826404163007146295369202050153656207946320072207255875240337637672042382491737927753804181959771254853/1895195206924827911569257911682705270617676999056669066398489453125000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ) * (0.04762884173151812281 : ℝ) := by
    exact mul_le_mul_of_nonpos_left (by linarith [hX]) hneg
  have h4 := le_trans s1 s2
  have key : (1/5) * (((-2030658676131015651534460117566718683826404163007146295369202050153656207946320072207255875240337637672042382491737927753804181959771254853/1895195206924827911569257911682705270617676999056669066398489453125000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ) * (4762884173151812281/100000000000000000000 : ℝ) - ((-180178276449223461610265743034712490035605380452916354954/2698871432904791409930356926292488313741871029644946379075) : ℝ)) ≤ (0.003145475307 : ℝ) := by norm_num
  linarith [hmain, h4, key]

/-- Bounds for `∫ t in (5368469/2559250 : ℝ)..(11/5 : ℝ), (5 * (227/50 - t))⁻¹ * log (177/50 - t)` by the logarithm series at the midpoint. -/
private theorem in62_lo :
    (0.002821855291 : ℝ) ≤ ∫ t in (5368469/2559250 : ℝ)..(11/5 : ℝ), (5 * (227/50 - t))⁻¹ * log (177/50 - t) := by
  have hxr : ∀ t ∈ uIcc (117/50 : ℝ) (3125263/1279625 : ℝ), |(1 : ℝ) * ((12239171/5118500 : ℝ) - t) / (((-1) : ℝ) + (1 : ℝ) * (12239171/5118500 : ℝ))| ≤ (183887867/5000000000 : ℝ) := by
    intro t ht
    rw [uIcc_of_le (by norm_num)] at ht
    rw [abs_div, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < ((-1) : ℝ) + (1 : ℝ) * (12239171/5118500 : ℝ)), (by norm_num : |(1 : ℝ)| = (1 : ℝ))]
    rw [div_le_iff₀ (by norm_num : (0:ℝ) < ((-1) : ℝ) + (1 : ℝ) * (12239171/5118500 : ℝ))]
    have habs : |12239171/5118500 - t| ≤ (3125263/1279625 - 117/50) / 2 := by
      rw [abs_le]
      constructor <;> linarith [ht.1, ht.2]
    nlinarith [habs, abs_nonneg (12239171/5118500 - t)]
  have hmain := (log_affine_div_bounds (al := ((-1) : ℝ)) (be := (1 : ℝ)) (a := (117/50 : ℝ)) (b := (3125263/1279625 : ℝ)) (c := (12239171/5118500 : ℝ)) (r := (183887867/5000000000 : ℝ)) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hxr 8).1
  have heq : (∫ t in (5368469/2559250 : ℝ)..(11/5 : ℝ), (5 * (227/50 - t))⁻¹ * log (177/50 - t)) = (1/5) * ∫ t in (5368469/2559250 : ℝ)..(11/5 : ℝ), log (177/50 - t) / (227/50 - t) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr (fun t ht => ?_)
    rw [Set.uIcc_of_le (by norm_num)] at ht
    have ht0 : (227/50 : ℝ) - t ≠ 0 := by linarith [ht.2]
    field_simp
  rw [heq]
  have hsub : (∫ t in (5368469/2559250 : ℝ)..(11/5 : ℝ), log (177/50 - t) / (227/50 - t)) = ∫ t in (117/50 : ℝ)..(3125263/1279625 : ℝ), log (((-1) + t)) / t := by
    have h1 : (∫ t in (5368469/2559250 : ℝ)..(11/5 : ℝ), log (177/50 - t) / (227/50 - t)) = ∫ t in (5368469/2559250 : ℝ)..(11/5 : ℝ), log ((177/50 : ℝ) + ((-1) : ℝ) * t) / (227/50 - t) := by
      refine intervalIntegral.integral_congr (fun x _ => ?_)
      have hx : (177/50 - x) = (177/50 : ℝ) + ((-1) : ℝ) * x := by ring
      rw [hx]
    rw [h1, shift_gen (al := (177/50 : ℝ)) (be := ((-1) : ℝ)) (al2 := ((-1) : ℝ)) (be2 := (1 : ℝ)) (p := (5368469/2559250 : ℝ)) (q := (11/5 : ℝ)) (by intro x; ring)]
    rw [show (227/50 : ℝ) - (11/5 : ℝ) = (117/50 : ℝ) by norm_num, show (227/50 : ℝ) - (5368469/2559250 : ℝ) = (3125263/1279625 : ℝ) by norm_num]
    try
      refine intervalIntegral.integral_congr (fun x _ => ?_)
      congr 1
      ring
  rw [hsub]
  have hv : log (((-1) : ℝ) + (1 : ℝ) * (12239171/5118500 : ℝ)) = log (7120671/5118500) := by
    congr 1
    norm_num
  have hr : ((3125263/1279625 : ℝ) / (117/50 : ℝ)) = (6250526/5988645 : ℝ) := by norm_num
  rw [hv, hr] at hmain
  simp only [integral_sub_pow_div (a := (117/50 : ℝ)) (b := (3125263/1279625 : ℝ)) (c := (12239171/5118500 : ℝ)) (by norm_num) (by norm_num)] at hmain
  simp only [Finset.sum_range_succ] at hmain
  norm_num [Nat.choose] at hmain
  have hY := (lg70).1
  have hX := (lg71).2
  have hX0 : (0:ℝ) < log (6250526/5988645) := by
    have h := (lg71).1
    linarith
  have h3 : ((-123900541274438622708825128163370627508038128054578324717585558070321355023565729302586637650849381586411243309490569152002430254053980265636489/4144791917544598642601967052850076426840859596936935248213496433984375000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ) ≤ (log (7120671/5118500) - (240423921875860832633357140910660256579699059153835743637425162169619733147/1881293801953125000000000000000000000000000000000000000000000000000000000000000000000000 : ℝ) - (7990388633582847006283000013953591214005361858033019592703/264379242406999974850320678493958038897162876373382502440 : ℝ)) := by linarith
  have hneg : ((-123900541274438622708825128163370627508038128054578324717585558070321355023565729302586637650849381586411243309490569152002430254053980265636489/4144791917544598642601967052850076426840859596936935248213496433984375000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ) ≤ 0 := by norm_num
  have s1 : ((-123900541274438622708825128163370627508038128054578324717585558070321355023565729302586637650849381586411243309490569152002430254053980265636489/4144791917544598642601967052850076426840859596936935248213496433984375000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ) * (0.04280044401970283303 : ℝ) ≤ ((-123900541274438622708825128163370627508038128054578324717585558070321355023565729302586637650849381586411243309490569152002430254053980265636489/4144791917544598642601967052850076426840859596936935248213496433984375000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ) * log (6250526/5988645) := mul_le_mul_of_nonpos_left (by linarith [hX]) hneg
  have s2 : ((-123900541274438622708825128163370627508038128054578324717585558070321355023565729302586637650849381586411243309490569152002430254053980265636489/4144791917544598642601967052850076426840859596936935248213496433984375000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ) * log (6250526/5988645) ≤ (log (7120671/5118500) - (240423921875860832633357140910660256579699059153835743637425162169619733147/1881293801953125000000000000000000000000000000000000000000000000000000000000000000000000 : ℝ) - (7990388633582847006283000013953591214005361858033019592703/264379242406999974850320678493958038897162876373382502440 : ℝ)) * log (6250526/5988645) := mul_le_mul_of_nonneg_right h3 (le_of_lt hX0)
  have h4 := le_trans s1 s2
  have key : (0.002821855291 : ℝ) ≤ (1/5) * (((-123900541274438622708825128163370627508038128054578324717585558070321355023565729302586637650849381586411243309490569152002430254053980265636489/4144791917544598642601967052850076426840859596936935248213496433984375000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ) * (4280044401970283303/100000000000000000000 : ℝ) - ((-31420024372476695350364045267281251148179777085884853039714/24289842896143122689373212336632394823676839266804517411675) : ℝ)) := by norm_num
  linarith [hmain, h4, key]

/-- Bounds for `∫ t in (5368469/2559250 : ℝ)..(11/5 : ℝ), (5 * (227/50 - t))⁻¹ * log (177/50 - t)` by the logarithm series at the midpoint. -/
private theorem in62_hi :
    (∫ t in (5368469/2559250 : ℝ)..(11/5 : ℝ), (5 * (227/50 - t))⁻¹ * log (177/50 - t)) ≤ (0.002821855292 : ℝ) := by
  have hxr : ∀ t ∈ uIcc (117/50 : ℝ) (3125263/1279625 : ℝ), |(1 : ℝ) * ((12239171/5118500 : ℝ) - t) / (((-1) : ℝ) + (1 : ℝ) * (12239171/5118500 : ℝ))| ≤ (183887867/5000000000 : ℝ) := by
    intro t ht
    rw [uIcc_of_le (by norm_num)] at ht
    rw [abs_div, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < ((-1) : ℝ) + (1 : ℝ) * (12239171/5118500 : ℝ)), (by norm_num : |(1 : ℝ)| = (1 : ℝ))]
    rw [div_le_iff₀ (by norm_num : (0:ℝ) < ((-1) : ℝ) + (1 : ℝ) * (12239171/5118500 : ℝ))]
    have habs : |12239171/5118500 - t| ≤ (3125263/1279625 - 117/50) / 2 := by
      rw [abs_le]
      constructor <;> linarith [ht.1, ht.2]
    nlinarith [habs, abs_nonneg (12239171/5118500 - t)]
  have hmain := (log_affine_div_bounds (al := ((-1) : ℝ)) (be := (1 : ℝ)) (a := (117/50 : ℝ)) (b := (3125263/1279625 : ℝ)) (c := (12239171/5118500 : ℝ)) (r := (183887867/5000000000 : ℝ)) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hxr 8).2
  have heq : (∫ t in (5368469/2559250 : ℝ)..(11/5 : ℝ), (5 * (227/50 - t))⁻¹ * log (177/50 - t)) = (1/5) * ∫ t in (5368469/2559250 : ℝ)..(11/5 : ℝ), log (177/50 - t) / (227/50 - t) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr (fun t ht => ?_)
    rw [Set.uIcc_of_le (by norm_num)] at ht
    have ht0 : (227/50 : ℝ) - t ≠ 0 := by linarith [ht.2]
    field_simp
  rw [heq]
  have hsub : (∫ t in (5368469/2559250 : ℝ)..(11/5 : ℝ), log (177/50 - t) / (227/50 - t)) = ∫ t in (117/50 : ℝ)..(3125263/1279625 : ℝ), log (((-1) + t)) / t := by
    have h1 : (∫ t in (5368469/2559250 : ℝ)..(11/5 : ℝ), log (177/50 - t) / (227/50 - t)) = ∫ t in (5368469/2559250 : ℝ)..(11/5 : ℝ), log ((177/50 : ℝ) + ((-1) : ℝ) * t) / (227/50 - t) := by
      refine intervalIntegral.integral_congr (fun x _ => ?_)
      have hx : (177/50 - x) = (177/50 : ℝ) + ((-1) : ℝ) * x := by ring
      rw [hx]
    rw [h1, shift_gen (al := (177/50 : ℝ)) (be := ((-1) : ℝ)) (al2 := ((-1) : ℝ)) (be2 := (1 : ℝ)) (p := (5368469/2559250 : ℝ)) (q := (11/5 : ℝ)) (by intro x; ring)]
    rw [show (227/50 : ℝ) - (11/5 : ℝ) = (117/50 : ℝ) by norm_num, show (227/50 : ℝ) - (5368469/2559250 : ℝ) = (3125263/1279625 : ℝ) by norm_num]
    try
      refine intervalIntegral.integral_congr (fun x _ => ?_)
      congr 1
      ring
  rw [hsub]
  have hv : log (((-1) : ℝ) + (1 : ℝ) * (12239171/5118500 : ℝ)) = log (7120671/5118500) := by
    congr 1
    norm_num
  have hr : ((3125263/1279625 : ℝ) / (117/50 : ℝ)) = (6250526/5988645 : ℝ) := by norm_num
  rw [hv, hr] at hmain
  simp only [integral_sub_pow_div (a := (117/50 : ℝ)) (b := (3125263/1279625 : ℝ)) (c := (12239171/5118500 : ℝ)) (by norm_num) (by norm_num)] at hmain
  simp only [Finset.sum_range_succ] at hmain
  norm_num [Nat.choose] at hmain
  have hY := (lg70).2
  have hX := (lg71).1
  have hX0 : (0:ℝ) < log (6250526/5988645) := by
    have h := (lg71).1
    linarith
  have h3 : (log (7120671/5118500) + (240423921875860832633357140910660256579699059153835743637425162169619733147/1881293801953125000000000000000000000000000000000000000000000000000000000000000000000000 : ℝ) - (7990388633582847006283000013953591214005361858033019592703/264379242406999974850320678493958038897162876373382502440 : ℝ)) ≤ ((-123900541274437563323878312580275415077490203340712663535086799383686046126778601997917268599150618413588756690509430847997569745946019734363511/4144791917544598642601967052850076426840859596936935248213496433984375000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ) := by linarith
  have hneg : ((-123900541274437563323878312580275415077490203340712663535086799383686046126778601997917268599150618413588756690509430847997569745946019734363511/4144791917544598642601967052850076426840859596936935248213496433984375000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ) ≤ 0 := by norm_num
  have s1 : (log (7120671/5118500) + (240423921875860832633357140910660256579699059153835743637425162169619733147/1881293801953125000000000000000000000000000000000000000000000000000000000000000000000000 : ℝ) - (7990388633582847006283000013953591214005361858033019592703/264379242406999974850320678493958038897162876373382502440 : ℝ)) * log (6250526/5988645) ≤ ((-123900541274437563323878312580275415077490203340712663535086799383686046126778601997917268599150618413588756690509430847997569745946019734363511/4144791917544598642601967052850076426840859596936935248213496433984375000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ) * log (6250526/5988645) := mul_le_mul_of_nonneg_right h3 (le_of_lt hX0)
  have s2 : ((-123900541274437563323878312580275415077490203340712663535086799383686046126778601997917268599150618413588756690509430847997569745946019734363511/4144791917544598642601967052850076426840859596936935248213496433984375000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ) * log (6250526/5988645) ≤ ((-123900541274437563323878312580275415077490203340712663535086799383686046126778601997917268599150618413588756690509430847997569745946019734363511/4144791917544598642601967052850076426840859596936935248213496433984375000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ) * (0.04280044401970283302 : ℝ) := by
    exact mul_le_mul_of_nonpos_left (by linarith [hX]) hneg
  have h4 := le_trans s1 s2
  have key : (1/5) * (((-123900541274437563323878312580275415077490203340712663535086799383686046126778601997917268599150618413588756690509430847997569745946019734363511/4144791917544598642601967052850076426840859596936935248213496433984375000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ) * (2140022200985141651/50000000000000000000 : ℝ) - ((-31420024372476695350364045267281251148179777085884853039714/24289842896143122689373212336632394823676839266804517411675) : ℝ)) ≤ (0.002821855292 : ℝ) := by norm_num
  linarith [hmain, h4, key]

/-- `tableKernel 0` is interval integrable on any subinterval of the panel. -/
private theorem tb0_integrable_piece {a b : ℝ} (h1 : (1:ℝ) ≤ a) (h2 : b ≤ 11/5) (h12 : a ≤ b) :
    IntervalIntegrable (fun t : ℝ => tableKernel 0 t) volume a b := by
  refine leaf_integrable.mono_set ?_
  intro x hx
  simp only [Set.uIcc_of_le h12, Set.uIcc_of_le (by norm_num : (1:ℝ) ≤ 11/5)] at hx ⊢
  exact ⟨hx.1.trans' h1, hx.2.trans h2⟩

/-- The panel kernel minus its `sigma0` part. -/
private theorem diff_integrable_piece {a b : ℝ} (h1 : (1:ℝ) ≤ a) (h2 : b ≤ 11/5) (h12 : a ≤ b) :
    IntervalIntegrable (fun t : ℝ => (tableKernel 0 t - log (800000000 / 22972653) * (sigma0 t / (5 * t)))) volume a b := by
  refine (tb0_integrable_piece h1 h2 h12).sub ?_
  have h := (int_sigma0_div_five (p := a) (q := b) h1 h2 h12).const_mul (log (800000000 / 22972653))
  refine h.congr_uIoo (fun x _ => ?_)
  ring


/-- `Xi2` on `]1, 9607/8700[` as an explicit combination of affine logarithms. -/
private theorem pl1_dec {t : ℝ} (h1 : (1 : ℝ) < t) (h2 : t < (9607/8700 : ℝ)) :
    Xi2 (tableParams ⟨0, by norm_num⟩) t =
      sigma0 t / (5 * t) * log (800000000 / 22972653) := by
  have n_w0 : ¬ (((127/50 : ℝ)) ≤ t ∧ t ≤ (3 : ℝ)) := by
    intro hc
    linarith [hc.1, h2, (by norm_num : (9607/8700 : ℝ) < (127/50 : ℝ))]
  have n_w1 : ¬ (((3807/2900 : ℝ)) ≤ t ∧ t ≤ (153/100 : ℝ)) := by
    intro hc
    linarith [hc.1, h2, (by norm_num : (9607/8700 : ℝ) < (3807/2900 : ℝ))]
  have n_w2 : ¬ (((2561/1525 : ℝ)) ≤ t ∧ t ≤ (127/50 : ℝ)) := by
    intro hc
    linarith [hc.1, h2, (by norm_num : (9607/8700 : ℝ) < (2561/1525 : ℝ))]
  have n_w3 : ¬ (((406/275 : ℝ)) ≤ t ∧ t ≤ (127/50 : ℝ)) := by
    intro hc
    linarith [hc.1, h2, (by norm_num : (9607/8700 : ℝ) < (406/275 : ℝ))]
  have n_w4 : ¬ (((153/100 : ℝ)) ≤ t ∧ t ≤ (127/50 : ℝ)) := by
    intro hc
    linarith [hc.1, h2, (by norm_num : (9607/8700 : ℝ) < (153/100 : ℝ))]
  have n_w5 : ¬ (((750008/538325 : ℝ)) ≤ t ∧ t ≤ (2561/1525 : ℝ)) := by
    intro hc
    linarith [hc.1, h2, (by norm_num : (9607/8700 : ℝ) < (750008/538325 : ℝ))]
  have n_w6 : ¬ (((2561/1525 : ℝ)) ≤ t ∧ t ≤ (864189/511850 : ℝ)) := by
    intro hc
    linarith [hc.1, h2, (by norm_num : (9607/8700 : ℝ) < (2561/1525 : ℝ))]
  have n_w7 : ¬ (((2043/1450 : ℝ)) ≤ t ∧ t ≤ (864189/511850 : ℝ)) := by
    intro hc
    linarith [hc.1, h2, (by norm_num : (9607/8700 : ℝ) < (2043/1450 : ℝ))]
  have n_w8 : ¬ (((864189/511850 : ℝ)) ≤ t ∧ t ≤ (127/50 : ℝ)) := by
    intro hc
    linarith [hc.1, h2, (by norm_num : (9607/8700 : ℝ) < (864189/511850 : ℝ))]
  have hlo : (1:ℝ) ≤ t := by
    linarith [(by norm_num : (1:ℝ) ≤ 1)]
  have hhi : t ≤ 11/5 := by
    linarith [h2, (by norm_num : (9607/8700 : ℝ) ≤ (11/5:ℝ))]
  simp only [Xi2, ind, alpha, tableParams]
  norm_num
  simp only [if_neg n_w0, if_neg n_w1, if_neg n_w2, if_neg n_w3, if_neg n_w4, if_neg n_w5, if_neg n_w6, if_neg n_w7, if_neg n_w8]
  try
    simp only [one_div]
    field_simp
    try ring
    try ring_nf
  try simp only [zero_div, zero_mul, add_zero, mul_zero]
  try ring_nf

/-- Lower bound for the window part of the kernel on `[1, 9607/8700]`. -/
private theorem pl1_win :
    (0.000000000000 : ℝ) ≤ ∫ t in (1 : ℝ)..(9607/8700 : ℝ),
      (tableKernel 0 t - log (800000000 / 22972653) * (sigma0 t / (5 * t))) := by
  have hpt : ∀ t ∈ Set.Ioo (1 : ℝ) (9607/8700 : ℝ),
      (tableKernel 0 t - log (800000000 / 22972653) * (sigma0 t / (5 * t))) = (0:ℝ) := by
    intro t ht
    rw [tableKernel_zero_eq, pl1_dec ht.1 ht.2]
    ring
  have hae : ∀ᵐ t ∂(volume : Measure ℝ), t ∈ Set.uIoc (1 : ℝ) (9607/8700 : ℝ) →
      (tableKernel 0 t - log (800000000 / 22972653) * (sigma0 t / (5 * t))) = (0:ℝ) := by
    have hne : ∀ᵐ t ∂(volume : Measure ℝ), t ≠ (9607/8700 : ℝ) := by
      rw [MeasureTheory.ae_iff]
      simp
    filter_upwards [hne] with t hneB hmem
    rw [Set.uIoc_of_le (by norm_num)] at hmem
    exact hpt t ⟨hmem.1, lt_of_le_of_ne hmem.2 hneB⟩
  rw [intervalIntegral.integral_congr_ae hae]
  simp
  have key : (0.000000000000 : ℝ) ≤ (0:ℝ) := by norm_num
  linarith [key]

/-- `Xi2` on `]9607/8700, 5257/4350[` as an explicit combination of affine logarithms. -/
private theorem pl2_dec {t : ℝ} (h1 : (9607/8700 : ℝ) < t) (h2 : t < (5257/4350 : ℝ)) :
    Xi2 (tableParams ⟨0, by norm_num⟩) t =
      sigma0 t / (5 * t) * log (800000000 / 22972653) := by
  have n_w0 : ¬ (((127/50 : ℝ)) ≤ t ∧ t ≤ (3 : ℝ)) := by
    intro hc
    linarith [hc.1, h2, (by norm_num : (5257/4350 : ℝ) < (127/50 : ℝ))]
  have n_w1 : ¬ (((3807/2900 : ℝ)) ≤ t ∧ t ≤ (153/100 : ℝ)) := by
    intro hc
    linarith [hc.1, h2, (by norm_num : (5257/4350 : ℝ) < (3807/2900 : ℝ))]
  have n_w2 : ¬ (((2561/1525 : ℝ)) ≤ t ∧ t ≤ (127/50 : ℝ)) := by
    intro hc
    linarith [hc.1, h2, (by norm_num : (5257/4350 : ℝ) < (2561/1525 : ℝ))]
  have n_w3 : ¬ (((406/275 : ℝ)) ≤ t ∧ t ≤ (127/50 : ℝ)) := by
    intro hc
    linarith [hc.1, h2, (by norm_num : (5257/4350 : ℝ) < (406/275 : ℝ))]
  have n_w4 : ¬ (((153/100 : ℝ)) ≤ t ∧ t ≤ (127/50 : ℝ)) := by
    intro hc
    linarith [hc.1, h2, (by norm_num : (5257/4350 : ℝ) < (153/100 : ℝ))]
  have n_w5 : ¬ (((750008/538325 : ℝ)) ≤ t ∧ t ≤ (2561/1525 : ℝ)) := by
    intro hc
    linarith [hc.1, h2, (by norm_num : (5257/4350 : ℝ) < (750008/538325 : ℝ))]
  have n_w6 : ¬ (((2561/1525 : ℝ)) ≤ t ∧ t ≤ (864189/511850 : ℝ)) := by
    intro hc
    linarith [hc.1, h2, (by norm_num : (5257/4350 : ℝ) < (2561/1525 : ℝ))]
  have n_w7 : ¬ (((2043/1450 : ℝ)) ≤ t ∧ t ≤ (864189/511850 : ℝ)) := by
    intro hc
    linarith [hc.1, h2, (by norm_num : (5257/4350 : ℝ) < (2043/1450 : ℝ))]
  have n_w8 : ¬ (((864189/511850 : ℝ)) ≤ t ∧ t ≤ (127/50 : ℝ)) := by
    intro hc
    linarith [hc.1, h2, (by norm_num : (5257/4350 : ℝ) < (864189/511850 : ℝ))]
  have hlo : (1:ℝ) ≤ t := by
    linarith [(by norm_num : (1:ℝ) ≤ 9607/8700)]
  have hhi : t ≤ 11/5 := by
    linarith [h2, (by norm_num : (5257/4350 : ℝ) ≤ (11/5:ℝ))]
  simp only [Xi2, ind, alpha, tableParams]
  norm_num
  simp only [if_neg n_w0, if_neg n_w1, if_neg n_w2, if_neg n_w3, if_neg n_w4, if_neg n_w5, if_neg n_w6, if_neg n_w7, if_neg n_w8]
  try
    simp only [one_div]
    field_simp
    try ring
    try ring_nf
  try simp only [zero_div, zero_mul, add_zero, mul_zero]
  try ring_nf

/-- Lower bound for the window part of the kernel on `[9607/8700, 5257/4350]`. -/
private theorem pl2_win :
    (0.000000000000 : ℝ) ≤ ∫ t in (9607/8700 : ℝ)..(5257/4350 : ℝ),
      (tableKernel 0 t - log (800000000 / 22972653) * (sigma0 t / (5 * t))) := by
  have hpt : ∀ t ∈ Set.Ioo (9607/8700 : ℝ) (5257/4350 : ℝ),
      (tableKernel 0 t - log (800000000 / 22972653) * (sigma0 t / (5 * t))) = (0:ℝ) := by
    intro t ht
    rw [tableKernel_zero_eq, pl2_dec ht.1 ht.2]
    ring
  have hae : ∀ᵐ t ∂(volume : Measure ℝ), t ∈ Set.uIoc (9607/8700 : ℝ) (5257/4350 : ℝ) →
      (tableKernel 0 t - log (800000000 / 22972653) * (sigma0 t / (5 * t))) = (0:ℝ) := by
    have hne : ∀ᵐ t ∂(volume : Measure ℝ), t ≠ (5257/4350 : ℝ) := by
      rw [MeasureTheory.ae_iff]
      simp
    filter_upwards [hne] with t hneB hmem
    rw [Set.uIoc_of_le (by norm_num)] at hmem
    exact hpt t ⟨hmem.1, lt_of_le_of_ne hmem.2 hneB⟩
  rw [intervalIntegral.integral_congr_ae hae]
  simp
  have key : (0.000000000000 : ℝ) ≤ (0:ℝ) := by norm_num
  linarith [key]

/-- `Xi2` on `]5257/4350, 3807/2900[` as an explicit combination of affine logarithms. -/
private theorem pl3_dec {t : ℝ} (h1 : (5257/4350 : ℝ) < t) (h2 : t < (3807/2900 : ℝ)) :
    Xi2 (tableParams ⟨0, by norm_num⟩) t =
      sigma0 t / (5 * t) * log (800000000 / 22972653) := by
  have n_w0 : ¬ (((127/50 : ℝ)) ≤ t ∧ t ≤ (3 : ℝ)) := by
    intro hc
    linarith [hc.1, h2, (by norm_num : (3807/2900 : ℝ) < (127/50 : ℝ))]
  have n_w1 : ¬ (((3807/2900 : ℝ)) ≤ t ∧ t ≤ (153/100 : ℝ)) := by
    intro hc
    linarith [hc.1, h2]
  have n_w2 : ¬ (((2561/1525 : ℝ)) ≤ t ∧ t ≤ (127/50 : ℝ)) := by
    intro hc
    linarith [hc.1, h2, (by norm_num : (3807/2900 : ℝ) < (2561/1525 : ℝ))]
  have n_w3 : ¬ (((406/275 : ℝ)) ≤ t ∧ t ≤ (127/50 : ℝ)) := by
    intro hc
    linarith [hc.1, h2, (by norm_num : (3807/2900 : ℝ) < (406/275 : ℝ))]
  have n_w4 : ¬ (((153/100 : ℝ)) ≤ t ∧ t ≤ (127/50 : ℝ)) := by
    intro hc
    linarith [hc.1, h2, (by norm_num : (3807/2900 : ℝ) < (153/100 : ℝ))]
  have n_w5 : ¬ (((750008/538325 : ℝ)) ≤ t ∧ t ≤ (2561/1525 : ℝ)) := by
    intro hc
    linarith [hc.1, h2, (by norm_num : (3807/2900 : ℝ) < (750008/538325 : ℝ))]
  have n_w6 : ¬ (((2561/1525 : ℝ)) ≤ t ∧ t ≤ (864189/511850 : ℝ)) := by
    intro hc
    linarith [hc.1, h2, (by norm_num : (3807/2900 : ℝ) < (2561/1525 : ℝ))]
  have n_w7 : ¬ (((2043/1450 : ℝ)) ≤ t ∧ t ≤ (864189/511850 : ℝ)) := by
    intro hc
    linarith [hc.1, h2, (by norm_num : (3807/2900 : ℝ) < (2043/1450 : ℝ))]
  have n_w8 : ¬ (((864189/511850 : ℝ)) ≤ t ∧ t ≤ (127/50 : ℝ)) := by
    intro hc
    linarith [hc.1, h2, (by norm_num : (3807/2900 : ℝ) < (864189/511850 : ℝ))]
  have hlo : (1:ℝ) ≤ t := by
    linarith [(by norm_num : (1:ℝ) ≤ 5257/4350)]
  have hhi : t ≤ 11/5 := by
    linarith [h2, (by norm_num : (3807/2900 : ℝ) ≤ (11/5:ℝ))]
  simp only [Xi2, ind, alpha, tableParams]
  norm_num
  simp only [if_neg n_w0, if_neg n_w1, if_neg n_w2, if_neg n_w3, if_neg n_w4, if_neg n_w5, if_neg n_w6, if_neg n_w7, if_neg n_w8]
  try
    simp only [one_div]
    field_simp
    try ring
    try ring_nf
  try simp only [zero_div, zero_mul, add_zero, mul_zero]
  try ring_nf

/-- Lower bound for the window part of the kernel on `[5257/4350, 3807/2900]`. -/
private theorem pl3_win :
    (0.000000000000 : ℝ) ≤ ∫ t in (5257/4350 : ℝ)..(3807/2900 : ℝ),
      (tableKernel 0 t - log (800000000 / 22972653) * (sigma0 t / (5 * t))) := by
  have hpt : ∀ t ∈ Set.Ioo (5257/4350 : ℝ) (3807/2900 : ℝ),
      (tableKernel 0 t - log (800000000 / 22972653) * (sigma0 t / (5 * t))) = (0:ℝ) := by
    intro t ht
    rw [tableKernel_zero_eq, pl3_dec ht.1 ht.2]
    ring
  have hae : ∀ᵐ t ∂(volume : Measure ℝ), t ∈ Set.uIoc (5257/4350 : ℝ) (3807/2900 : ℝ) →
      (tableKernel 0 t - log (800000000 / 22972653) * (sigma0 t / (5 * t))) = (0:ℝ) := by
    have hne : ∀ᵐ t ∂(volume : Measure ℝ), t ≠ (3807/2900 : ℝ) := by
      rw [MeasureTheory.ae_iff]
      simp
    filter_upwards [hne] with t hneB hmem
    rw [Set.uIoc_of_le (by norm_num)] at hmem
    exact hpt t ⟨hmem.1, lt_of_le_of_ne hmem.2 hneB⟩
  rw [intervalIntegral.integral_congr_ae hae]
  simp
  have key : (0.000000000000 : ℝ) ≤ (0:ℝ) := by norm_num
  linarith [key]

/-- `Xi2` on `]3807/2900, 750008/538325[` as an explicit combination of affine logarithms. -/
private theorem pl4_dec {t : ℝ} (h1 : (3807/2900 : ℝ) < t) (h2 : t < (750008/538325 : ℝ)) :
    Xi2 (tableParams ⟨0, by norm_num⟩) t =
      sigma0 t / (5 * t) * log (800000000 / 22972653) + 1 * ((5 * t)⁻¹ * log (1 + t)) + (-1) * ((5 * t)⁻¹ * log (253/100 - t)) + ((-1) * log (19/10)) * ((5 * t)⁻¹) := by
  have n_w0 : ¬ (((127/50 : ℝ)) ≤ t ∧ t ≤ (3 : ℝ)) := by
    intro hc
    linarith [hc.1, h2, (by norm_num : (750008/538325 : ℝ) < (127/50 : ℝ))]
  have p_w1 : ((3807/2900 : ℝ)) ≤ t ∧ t ≤ (153/100 : ℝ) := by
    constructor
    · linarith
    · linarith [h2, (by norm_num : (750008/538325 : ℝ) ≤ (153/100 : ℝ))]
  have n_w2 : ¬ (((2561/1525 : ℝ)) ≤ t ∧ t ≤ (127/50 : ℝ)) := by
    intro hc
    linarith [hc.1, h2, (by norm_num : (750008/538325 : ℝ) < (2561/1525 : ℝ))]
  have n_w3 : ¬ (((406/275 : ℝ)) ≤ t ∧ t ≤ (127/50 : ℝ)) := by
    intro hc
    linarith [hc.1, h2, (by norm_num : (750008/538325 : ℝ) < (406/275 : ℝ))]
  have n_w4 : ¬ (((153/100 : ℝ)) ≤ t ∧ t ≤ (127/50 : ℝ)) := by
    intro hc
    linarith [hc.1, h2, (by norm_num : (750008/538325 : ℝ) < (153/100 : ℝ))]
  have n_w5 : ¬ (((750008/538325 : ℝ)) ≤ t ∧ t ≤ (2561/1525 : ℝ)) := by
    intro hc
    linarith [hc.1, h2]
  have n_w6 : ¬ (((2561/1525 : ℝ)) ≤ t ∧ t ≤ (864189/511850 : ℝ)) := by
    intro hc
    linarith [hc.1, h2, (by norm_num : (750008/538325 : ℝ) < (2561/1525 : ℝ))]
  have n_w7 : ¬ (((2043/1450 : ℝ)) ≤ t ∧ t ≤ (864189/511850 : ℝ)) := by
    intro hc
    linarith [hc.1, h2, (by norm_num : (750008/538325 : ℝ) < (2043/1450 : ℝ))]
  have n_w8 : ¬ (((864189/511850 : ℝ)) ≤ t ∧ t ≤ (127/50 : ℝ)) := by
    intro hc
    linarith [hc.1, h2, (by norm_num : (750008/538325 : ℝ) < (864189/511850 : ℝ))]
  have hlo : (1:ℝ) ≤ t := by
    linarith [(by norm_num : (1:ℝ) ≤ 3807/2900)]
  have hhi : t ≤ 11/5 := by
    linarith [h2, (by norm_num : (750008/538325 : ℝ) ≤ (11/5:ℝ))]
  simp only [Xi2, ind, alpha, tableParams]
  norm_num
  simp only [if_neg n_w0, if_pos p_w1, if_neg n_w2, if_neg n_w3, if_neg n_w4, if_neg n_w5, if_neg n_w6, if_neg n_w7, if_neg n_w8]
  rw [W3split hlo hhi]
  try
    simp only [one_div]
    field_simp
    try ring
    try ring_nf
  try simp only [zero_div, zero_mul, add_zero, mul_zero]
  try ring_nf

/-- Lower bound for the window part of the kernel on `[3807/2900, 750008/538325]`. -/
private theorem pl4_win :
    (0.000600804903 : ℝ) ≤ ∫ t in (3807/2900 : ℝ)..(750008/538325 : ℝ),
      (tableKernel 0 t - log (800000000 / 22972653) * (sigma0 t / (5 * t))) := by
  have hpt : ∀ t ∈ Set.Ioo (3807/2900 : ℝ) (750008/538325 : ℝ),
      (tableKernel 0 t - log (800000000 / 22972653) * (sigma0 t / (5 * t))) = 1 * ((5 * t)⁻¹ * log (1 + t)) + (-1) * ((5 * t)⁻¹ * log (253/100 - t)) + ((-1) * log (19/10)) * ((5 * t)⁻¹) := by
    intro t ht
    rw [tableKernel_zero_eq, pl4_dec ht.1 ht.2]
    ring
  have hae : ∀ᵐ t ∂(volume : Measure ℝ), t ∈ Set.uIoc (3807/2900 : ℝ) (750008/538325 : ℝ) →
      (tableKernel 0 t - log (800000000 / 22972653) * (sigma0 t / (5 * t))) = 1 * ((5 * t)⁻¹ * log (1 + t)) + (-1) * ((5 * t)⁻¹ * log (253/100 - t)) + ((-1) * log (19/10)) * ((5 * t)⁻¹) := by
    have hne : ∀ᵐ t ∂(volume : Measure ℝ), t ≠ (750008/538325 : ℝ) := by
      rw [MeasureTheory.ae_iff]
      simp
    filter_upwards [hne] with t hneB hmem
    rw [Set.uIoc_of_le (by norm_num)] at hmem
    exact hpt t ⟨hmem.1, lt_of_le_of_ne hmem.2 hneB⟩
  rw [intervalIntegral.integral_congr_ae hae]
  have u1 : IntervalIntegrable (fun t : ℝ => (5 * t)⁻¹ * log (1 + t)) volume (3807/2900 : ℝ) (750008/538325 : ℝ) := by
    refine (II_t (al := (1 : ℝ)) (be := (1 : ℝ)) (p := (3807/2900 : ℝ)) (q := (750008/538325 : ℝ)) (by norm_num) (by norm_num) ?_).congr_uIoo (fun x _ => ?_)
    · intro x hx
      rw [uIcc_of_le (by norm_num)] at hx
      linarith [hx.1, hx.2]
    · show (5 * x)⁻¹ * log ((1 : ℝ) + (1 : ℝ) * x) = (5 * x)⁻¹ * log (1 + x)
      rw [show (1 : ℝ) + (1 : ℝ) * x = 1 + x by ring]
      try ring
  have i1 : IntervalIntegrable (fun t : ℝ => 1 * ((5 * t)⁻¹ * log (1 + t))) volume (3807/2900 : ℝ) (750008/538325 : ℝ) :=
    (u1).const_mul (1)
  have u2 : IntervalIntegrable (fun t : ℝ => (5 * t)⁻¹ * log (253/100 - t)) volume (3807/2900 : ℝ) (750008/538325 : ℝ) := by
    refine (II_t (al := (253/100 : ℝ)) (be := ((-1) : ℝ)) (p := (3807/2900 : ℝ)) (q := (750008/538325 : ℝ)) (by norm_num) (by norm_num) ?_).congr_uIoo (fun x _ => ?_)
    · intro x hx
      rw [uIcc_of_le (by norm_num)] at hx
      linarith [hx.1, hx.2]
    · show (5 * x)⁻¹ * log ((253/100 : ℝ) + ((-1) : ℝ) * x) = (5 * x)⁻¹ * log (253/100 - x)
      rw [show (253/100 : ℝ) + ((-1) : ℝ) * x = 253/100 - x by ring]
      try ring
  have i2 : IntervalIntegrable (fun t : ℝ => (-1) * ((5 * t)⁻¹ * log (253/100 - t))) volume (3807/2900 : ℝ) (750008/538325 : ℝ) :=
    (u2).const_mul ((-1))
  have u3 : IntervalIntegrable (fun t : ℝ => (5 * t)⁻¹) volume (3807/2900 : ℝ) (750008/538325 : ℝ) := by
    refine (II_t_const (p := (3807/2900 : ℝ)) (q := (750008/538325 : ℝ)) (by norm_num) (by norm_num) (1:ℝ)).congr_uIoo (fun x _ => ?_)
    show (1:ℝ) * (5 * x)⁻¹ = (5 * x)⁻¹
    try ring
  have i3 : IntervalIntegrable (fun t : ℝ => (((-1) * log (19/10))) * (5 * t)⁻¹) volume (3807/2900 : ℝ) (750008/538325 : ℝ) :=
    (u3).const_mul (((-1) * log (19/10)))
  have p2 := (i1).add i2
  have p3 := (p2).add i3
  have hsplit : (∫ t in (3807/2900 : ℝ)..(750008/538325 : ℝ), (1 * ((5 * t)⁻¹ * log (1 + t)) + (-1) * ((5 * t)⁻¹ * log (253/100 - t)) + ((-1) * log (19/10)) * ((5 * t)⁻¹))) = 1 * (∫ t in (3807/2900 : ℝ)..(750008/538325 : ℝ), (5 * t)⁻¹ * log (1 + t)) + (-1) * (∫ t in (3807/2900 : ℝ)..(750008/538325 : ℝ), (5 * t)⁻¹ * log (253/100 - t)) + ((-1) * log (19/10)) * (∫ t in (3807/2900 : ℝ)..(750008/538325 : ℝ), (5 * t)⁻¹) := by
    rw [intervalIntegral.integral_add p2 i3, intervalIntegral.integral_add i1 i2]
    rw [intervalIntegral.integral_const_mul (1) (fun t : ℝ => (5 * t)⁻¹ * log (1 + t))]
    rw [intervalIntegral.integral_const_mul ((-1)) (fun t : ℝ => (5 * t)⁻¹ * log (253/100 - t))]
    rw [intervalIntegral.integral_const_mul (((-1) * log (19/10))) (fun t : ℝ => (5 * t)⁻¹)]
  rw [hsplit]
  have b1 := in0_lo
  have b2 := in1_hi
  have gx3 : ((-80231735771549347/125000000000000000) : ℝ) ≤ ((-1) * log (19/10)) := by
    have c3_1 := (lg6).2
    linarith [c3_1]
  have gy3 : ((-1) * log (19/10)) ≤ ((-64185388617239477599/100000000000000000000) : ℝ) := by
    have d3_1 := (lg6).1
    linarith [d3_1]
  have gl3 : (-0.641853886173 : ℝ) ≤ ((-1) * log (19/10)) := by linarith [gx3]
  have gh3 : ((-1) * log (19/10)) ≤ (-0.641853886172 : ℝ) := by linarith [gy3]
  have hp3 : ((-80231735771549347/125000000000000000) : ℝ) * ((1/5) * (2974533286976531823/50000000000000000000 : ℝ)) ≤ ((-1) * log (19/10)) * (∫ t in (3807/2900 : ℝ)..(750008/538325 : ℝ), (5 * t)⁻¹) := by
    rw [int_five_inv (a := (3807/2900 : ℝ)) (b := (750008/538325 : ℝ)) (by norm_num) (by norm_num)]
    have hc : log ((750008/538325 : ℝ) / (3807/2900 : ℝ)) = log (87000928/81976131) := by
      have hh : ((750008/538325 : ℝ) / (3807/2900 : ℝ)) = (87000928/81976131 : ℝ) := by norm_num
      rw [hh]
    rw [hc]
    have hL := (lg4)
    have hneg : ((-1) * log (19/10)) ≤ (0:ℝ) := by linarith [gy3]
    have s1 : ((-80231735771549347/125000000000000000) : ℝ) * log (87000928/81976131) ≤ ((-1) * log (19/10)) * log (87000928/81976131) := by
      exact mul_le_mul_of_nonneg_right (by linarith [gx3]) (by linarith [hL.1])
    have s2 : ((-1) * log (19/10)) * ((1/5) * log (87000928/81976131)) ≤ ((-1) * log (19/10)) * ((1/5) * log (87000928/81976131)) := by
      exact le_refl _
    have s3 : ((-1) * log (19/10)) * ((1/5) * (2974533286976531823/50000000000000000000 : ℝ)) ≤ ((-1) * log (19/10)) * ((1/5) * log (87000928/81976131)) := by
      exact mul_le_mul_of_nonpos_left (by linarith [hL.2]) hneg
    linarith [s1, s2, s3]
  have key : (0.000600804903 : ℝ) ≤ 1 * (0.010178488930 : ℝ) + -1 * (0.001940821027 : ℝ) + (-0.641853886173 : ℝ) * ((1/5) * (2974533286976531823/50000000000000000000 : ℝ)) := by norm_num
  linarith [b1, b2, hp3, key]

/-- `Xi2` on `]750008/538325, 2043/1450[` as an explicit combination of affine logarithms. -/
private theorem pl5_dec {t : ℝ} (h1 : (750008/538325 : ℝ) < t) (h2 : t < (2043/1450 : ℝ)) :
    Xi2 (tableParams ⟨0, by norm_num⟩) t =
      sigma0 t / (5 * t) * log (800000000 / 22972653) + 1 * ((5 * t)⁻¹ * log (1 + t)) + (-1) * ((5 * t)⁻¹ * log (253/100 - t)) + (-1) * ((5 * t)⁻¹ * log (57431/5000 - 353/100 * t)) + (-1) * ((5 * t)⁻¹ * log (4086/625 - 61/25 * t)) + (((-1) * log (19/10)) + (2 * log (227/50))) * ((5 * t)⁻¹) + (-1) * ((5 * (227/50 - t))⁻¹ * log (57431/5000 - 353/100 * t)) + (-1) * ((5 * (227/50 - t))⁻¹ * log (4086/625 - 61/25 * t)) + (2 * log (227/50)) * ((5 * (227/50 - t))⁻¹) := by
  have n_w0 : ¬ (((127/50 : ℝ)) ≤ t ∧ t ≤ (3 : ℝ)) := by
    intro hc
    linarith [hc.1, h2, (by norm_num : (2043/1450 : ℝ) < (127/50 : ℝ))]
  have p_w1 : ((3807/2900 : ℝ)) ≤ t ∧ t ≤ (153/100 : ℝ) := by
    constructor
    · linarith [h1, (by norm_num : (3807/2900 : ℝ) ≤ (750008/538325 : ℝ))]
    · linarith [h2, (by norm_num : (2043/1450 : ℝ) ≤ (153/100 : ℝ))]
  have n_w2 : ¬ (((2561/1525 : ℝ)) ≤ t ∧ t ≤ (127/50 : ℝ)) := by
    intro hc
    linarith [hc.1, h2, (by norm_num : (2043/1450 : ℝ) < (2561/1525 : ℝ))]
  have n_w3 : ¬ (((406/275 : ℝ)) ≤ t ∧ t ≤ (127/50 : ℝ)) := by
    intro hc
    linarith [hc.1, h2, (by norm_num : (2043/1450 : ℝ) < (406/275 : ℝ))]
  have n_w4 : ¬ (((153/100 : ℝ)) ≤ t ∧ t ≤ (127/50 : ℝ)) := by
    intro hc
    linarith [hc.1, h2, (by norm_num : (2043/1450 : ℝ) < (153/100 : ℝ))]
  have p_w5 : ((750008/538325 : ℝ)) ≤ t ∧ t ≤ (2561/1525 : ℝ) := by
    constructor
    · linarith
    · linarith [h2, (by norm_num : (2043/1450 : ℝ) ≤ (2561/1525 : ℝ))]
  have n_w6 : ¬ (((2561/1525 : ℝ)) ≤ t ∧ t ≤ (864189/511850 : ℝ)) := by
    intro hc
    linarith [hc.1, h2, (by norm_num : (2043/1450 : ℝ) < (2561/1525 : ℝ))]
  have n_w7 : ¬ (((2043/1450 : ℝ)) ≤ t ∧ t ≤ (864189/511850 : ℝ)) := by
    intro hc
    linarith [hc.1, h2]
  have n_w8 : ¬ (((864189/511850 : ℝ)) ≤ t ∧ t ≤ (127/50 : ℝ)) := by
    intro hc
    linarith [hc.1, h2, (by norm_num : (2043/1450 : ℝ) < (864189/511850 : ℝ))]
  have hlo : (1:ℝ) ≤ t := by
    linarith [(by norm_num : (1:ℝ) ≤ 750008/538325)]
  have hhi : t ≤ 11/5 := by
    linarith [h2, (by norm_num : (2043/1450 : ℝ) ≤ (11/5:ℝ))]
  simp only [Xi2, ind, alpha, tableParams]
  norm_num
  simp only [if_neg n_w0, if_pos p_w1, if_neg n_w2, if_neg n_w3, if_neg n_w4, if_pos p_w5, if_neg n_w6, if_neg n_w7, if_neg n_w8]
  rw [W3split hlo hhi, W7split hlo hhi]
  have hq0 : t ≠ 0 := by linarith [hlo]
  have hq1 : ((227:ℝ) - t * 50) ≠ 0 := by linarith [hhi]
  have hq2 : ((227:ℝ)/50 - t) ≠ 0 := by linarith [hhi]
  have hq3 : (1 - t / (227/50) : ℝ) ≠ 0 := by
    intro hh
    apply hq2
    field_simp at hh
    linarith
  try
    simp only [one_div]
    field_simp
    try ring
    try ring_nf
  try simp only [zero_div, zero_mul, add_zero, mul_zero]
  try ring_nf

/-- Lower bound for the window part of the kernel on `[750008/538325, 2043/1450]`. -/
private theorem pl5_win :
    (0.000287188230 : ℝ) ≤ ∫ t in (750008/538325 : ℝ)..(2043/1450 : ℝ),
      (tableKernel 0 t - log (800000000 / 22972653) * (sigma0 t / (5 * t))) := by
  have hpt : ∀ t ∈ Set.Ioo (750008/538325 : ℝ) (2043/1450 : ℝ),
      (tableKernel 0 t - log (800000000 / 22972653) * (sigma0 t / (5 * t))) = 1 * ((5 * t)⁻¹ * log (1 + t)) + (-1) * ((5 * t)⁻¹ * log (253/100 - t)) + (-1) * ((5 * t)⁻¹ * log (57431/5000 - 353/100 * t)) + (-1) * ((5 * t)⁻¹ * log (4086/625 - 61/25 * t)) + (((-1) * log (19/10)) + (2 * log (227/50))) * ((5 * t)⁻¹) + (-1) * ((5 * (227/50 - t))⁻¹ * log (57431/5000 - 353/100 * t)) + (-1) * ((5 * (227/50 - t))⁻¹ * log (4086/625 - 61/25 * t)) + (2 * log (227/50)) * ((5 * (227/50 - t))⁻¹) := by
    intro t ht
    rw [tableKernel_zero_eq, pl5_dec ht.1 ht.2]
    ring
  have hae : ∀ᵐ t ∂(volume : Measure ℝ), t ∈ Set.uIoc (750008/538325 : ℝ) (2043/1450 : ℝ) →
      (tableKernel 0 t - log (800000000 / 22972653) * (sigma0 t / (5 * t))) = 1 * ((5 * t)⁻¹ * log (1 + t)) + (-1) * ((5 * t)⁻¹ * log (253/100 - t)) + (-1) * ((5 * t)⁻¹ * log (57431/5000 - 353/100 * t)) + (-1) * ((5 * t)⁻¹ * log (4086/625 - 61/25 * t)) + (((-1) * log (19/10)) + (2 * log (227/50))) * ((5 * t)⁻¹) + (-1) * ((5 * (227/50 - t))⁻¹ * log (57431/5000 - 353/100 * t)) + (-1) * ((5 * (227/50 - t))⁻¹ * log (4086/625 - 61/25 * t)) + (2 * log (227/50)) * ((5 * (227/50 - t))⁻¹) := by
    have hne : ∀ᵐ t ∂(volume : Measure ℝ), t ≠ (2043/1450 : ℝ) := by
      rw [MeasureTheory.ae_iff]
      simp
    filter_upwards [hne] with t hneB hmem
    rw [Set.uIoc_of_le (by norm_num)] at hmem
    exact hpt t ⟨hmem.1, lt_of_le_of_ne hmem.2 hneB⟩
  rw [intervalIntegral.integral_congr_ae hae]
  have u1 : IntervalIntegrable (fun t : ℝ => (5 * t)⁻¹ * log (1 + t)) volume (750008/538325 : ℝ) (2043/1450 : ℝ) := by
    refine (II_t (al := (1 : ℝ)) (be := (1 : ℝ)) (p := (750008/538325 : ℝ)) (q := (2043/1450 : ℝ)) (by norm_num) (by norm_num) ?_).congr_uIoo (fun x _ => ?_)
    · intro x hx
      rw [uIcc_of_le (by norm_num)] at hx
      linarith [hx.1, hx.2]
    · show (5 * x)⁻¹ * log ((1 : ℝ) + (1 : ℝ) * x) = (5 * x)⁻¹ * log (1 + x)
      rw [show (1 : ℝ) + (1 : ℝ) * x = 1 + x by ring]
      try ring
  have i1 : IntervalIntegrable (fun t : ℝ => 1 * ((5 * t)⁻¹ * log (1 + t))) volume (750008/538325 : ℝ) (2043/1450 : ℝ) :=
    (u1).const_mul (1)
  have u2 : IntervalIntegrable (fun t : ℝ => (5 * t)⁻¹ * log (253/100 - t)) volume (750008/538325 : ℝ) (2043/1450 : ℝ) := by
    refine (II_t (al := (253/100 : ℝ)) (be := ((-1) : ℝ)) (p := (750008/538325 : ℝ)) (q := (2043/1450 : ℝ)) (by norm_num) (by norm_num) ?_).congr_uIoo (fun x _ => ?_)
    · intro x hx
      rw [uIcc_of_le (by norm_num)] at hx
      linarith [hx.1, hx.2]
    · show (5 * x)⁻¹ * log ((253/100 : ℝ) + ((-1) : ℝ) * x) = (5 * x)⁻¹ * log (253/100 - x)
      rw [show (253/100 : ℝ) + ((-1) : ℝ) * x = 253/100 - x by ring]
      try ring
  have i2 : IntervalIntegrable (fun t : ℝ => (-1) * ((5 * t)⁻¹ * log (253/100 - t))) volume (750008/538325 : ℝ) (2043/1450 : ℝ) :=
    (u2).const_mul ((-1))
  have u3 : IntervalIntegrable (fun t : ℝ => (5 * t)⁻¹ * log (57431/5000 - 353/100 * t)) volume (750008/538325 : ℝ) (2043/1450 : ℝ) := by
    refine (II_t (al := (57431/5000 : ℝ)) (be := ((-353/100) : ℝ)) (p := (750008/538325 : ℝ)) (q := (2043/1450 : ℝ)) (by norm_num) (by norm_num) ?_).congr_uIoo (fun x _ => ?_)
    · intro x hx
      rw [uIcc_of_le (by norm_num)] at hx
      linarith [hx.1, hx.2]
    · show (5 * x)⁻¹ * log ((57431/5000 : ℝ) + ((-353/100) : ℝ) * x) = (5 * x)⁻¹ * log (57431/5000 - 353/100 * x)
      rw [show (57431/5000 : ℝ) + ((-353/100) : ℝ) * x = 57431/5000 - 353/100 * x by ring]
      try ring
  have i3 : IntervalIntegrable (fun t : ℝ => (-1) * ((5 * t)⁻¹ * log (57431/5000 - 353/100 * t))) volume (750008/538325 : ℝ) (2043/1450 : ℝ) :=
    (u3).const_mul ((-1))
  have u4 : IntervalIntegrable (fun t : ℝ => (5 * t)⁻¹ * log (4086/625 - 61/25 * t)) volume (750008/538325 : ℝ) (2043/1450 : ℝ) := by
    refine (II_t (al := (4086/625 : ℝ)) (be := ((-61/25) : ℝ)) (p := (750008/538325 : ℝ)) (q := (2043/1450 : ℝ)) (by norm_num) (by norm_num) ?_).congr_uIoo (fun x _ => ?_)
    · intro x hx
      rw [uIcc_of_le (by norm_num)] at hx
      linarith [hx.1, hx.2]
    · show (5 * x)⁻¹ * log ((4086/625 : ℝ) + ((-61/25) : ℝ) * x) = (5 * x)⁻¹ * log (4086/625 - 61/25 * x)
      rw [show (4086/625 : ℝ) + ((-61/25) : ℝ) * x = 4086/625 - 61/25 * x by ring]
      try ring
  have i4 : IntervalIntegrable (fun t : ℝ => (-1) * ((5 * t)⁻¹ * log (4086/625 - 61/25 * t))) volume (750008/538325 : ℝ) (2043/1450 : ℝ) :=
    (u4).const_mul ((-1))
  have u5 : IntervalIntegrable (fun t : ℝ => (5 * t)⁻¹) volume (750008/538325 : ℝ) (2043/1450 : ℝ) := by
    refine (II_t_const (p := (750008/538325 : ℝ)) (q := (2043/1450 : ℝ)) (by norm_num) (by norm_num) (1:ℝ)).congr_uIoo (fun x _ => ?_)
    show (1:ℝ) * (5 * x)⁻¹ = (5 * x)⁻¹
    try ring
  have i5 : IntervalIntegrable (fun t : ℝ => ((((-1) * log (19/10)) + (2 * log (227/50)))) * (5 * t)⁻¹) volume (750008/538325 : ℝ) (2043/1450 : ℝ) :=
    (u5).const_mul ((((-1) * log (19/10)) + (2 * log (227/50))))
  have u6 : IntervalIntegrable (fun t : ℝ => (5 * (227/50 - t))⁻¹ * log (57431/5000 - 353/100 * t)) volume (750008/538325 : ℝ) (2043/1450 : ℝ) := by
    refine (II_s (al := (57431/5000 : ℝ)) (be := ((-353/100) : ℝ)) (p := (750008/538325 : ℝ)) (q := (2043/1450 : ℝ)) (by norm_num) (by norm_num) ?_).congr_uIoo (fun x _ => ?_)
    · intro x hx
      rw [uIcc_of_le (by norm_num)] at hx
      linarith [hx.1, hx.2]
    · show (5 * (227/50 - x))⁻¹ * log ((57431/5000 : ℝ) + ((-353/100) : ℝ) * x) = (5 * (227/50 - x))⁻¹ * log (57431/5000 - 353/100 * x)
      rw [show (57431/5000 : ℝ) + ((-353/100) : ℝ) * x = 57431/5000 - 353/100 * x by ring]
      try ring
  have i6 : IntervalIntegrable (fun t : ℝ => (-1) * ((5 * (227/50 - t))⁻¹ * log (57431/5000 - 353/100 * t))) volume (750008/538325 : ℝ) (2043/1450 : ℝ) :=
    (u6).const_mul ((-1))
  have u7 : IntervalIntegrable (fun t : ℝ => (5 * (227/50 - t))⁻¹ * log (4086/625 - 61/25 * t)) volume (750008/538325 : ℝ) (2043/1450 : ℝ) := by
    refine (II_s (al := (4086/625 : ℝ)) (be := ((-61/25) : ℝ)) (p := (750008/538325 : ℝ)) (q := (2043/1450 : ℝ)) (by norm_num) (by norm_num) ?_).congr_uIoo (fun x _ => ?_)
    · intro x hx
      rw [uIcc_of_le (by norm_num)] at hx
      linarith [hx.1, hx.2]
    · show (5 * (227/50 - x))⁻¹ * log ((4086/625 : ℝ) + ((-61/25) : ℝ) * x) = (5 * (227/50 - x))⁻¹ * log (4086/625 - 61/25 * x)
      rw [show (4086/625 : ℝ) + ((-61/25) : ℝ) * x = 4086/625 - 61/25 * x by ring]
      try ring
  have i7 : IntervalIntegrable (fun t : ℝ => (-1) * ((5 * (227/50 - t))⁻¹ * log (4086/625 - 61/25 * t))) volume (750008/538325 : ℝ) (2043/1450 : ℝ) :=
    (u7).const_mul ((-1))
  have u8 : IntervalIntegrable (fun t : ℝ => (5 * (227/50 - t))⁻¹) volume (750008/538325 : ℝ) (2043/1450 : ℝ) := by
    refine (II_s_const (p := (750008/538325 : ℝ)) (q := (2043/1450 : ℝ)) (by norm_num) (by norm_num) (1:ℝ)).congr_uIoo (fun x _ => ?_)
    show (1:ℝ) * (5 * (227/50 - x))⁻¹ = (5 * (227/50 - x))⁻¹
    try ring
  have i8 : IntervalIntegrable (fun t : ℝ => ((2 * log (227/50))) * (5 * (227/50 - t))⁻¹) volume (750008/538325 : ℝ) (2043/1450 : ℝ) :=
    (u8).const_mul ((2 * log (227/50)))
  have p2 := (i1).add i2
  have p3 := (p2).add i3
  have p4 := (p3).add i4
  have p5 := (p4).add i5
  have p6 := (p5).add i6
  have p7 := (p6).add i7
  have p8 := (p7).add i8
  have hsplit : (∫ t in (750008/538325 : ℝ)..(2043/1450 : ℝ), (1 * ((5 * t)⁻¹ * log (1 + t)) + (-1) * ((5 * t)⁻¹ * log (253/100 - t)) + (-1) * ((5 * t)⁻¹ * log (57431/5000 - 353/100 * t)) + (-1) * ((5 * t)⁻¹ * log (4086/625 - 61/25 * t)) + (((-1) * log (19/10)) + (2 * log (227/50))) * ((5 * t)⁻¹) + (-1) * ((5 * (227/50 - t))⁻¹ * log (57431/5000 - 353/100 * t)) + (-1) * ((5 * (227/50 - t))⁻¹ * log (4086/625 - 61/25 * t)) + (2 * log (227/50)) * ((5 * (227/50 - t))⁻¹))) = 1 * (∫ t in (750008/538325 : ℝ)..(2043/1450 : ℝ), (5 * t)⁻¹ * log (1 + t)) + (-1) * (∫ t in (750008/538325 : ℝ)..(2043/1450 : ℝ), (5 * t)⁻¹ * log (253/100 - t)) + (-1) * (∫ t in (750008/538325 : ℝ)..(2043/1450 : ℝ), (5 * t)⁻¹ * log (57431/5000 - 353/100 * t)) + (-1) * (∫ t in (750008/538325 : ℝ)..(2043/1450 : ℝ), (5 * t)⁻¹ * log (4086/625 - 61/25 * t)) + (((-1) * log (19/10)) + (2 * log (227/50))) * (∫ t in (750008/538325 : ℝ)..(2043/1450 : ℝ), (5 * t)⁻¹) + (-1) * (∫ t in (750008/538325 : ℝ)..(2043/1450 : ℝ), (5 * (227/50 - t))⁻¹ * log (57431/5000 - 353/100 * t)) + (-1) * (∫ t in (750008/538325 : ℝ)..(2043/1450 : ℝ), (5 * (227/50 - t))⁻¹ * log (4086/625 - 61/25 * t)) + (2 * log (227/50)) * (∫ t in (750008/538325 : ℝ)..(2043/1450 : ℝ), (5 * (227/50 - t))⁻¹) := by
    rw [intervalIntegral.integral_add p7 i8, intervalIntegral.integral_add p6 i7, intervalIntegral.integral_add p5 i6, intervalIntegral.integral_add p4 i5, intervalIntegral.integral_add p3 i4, intervalIntegral.integral_add p2 i3, intervalIntegral.integral_add i1 i2]
    rw [intervalIntegral.integral_const_mul (1) (fun t : ℝ => (5 * t)⁻¹ * log (1 + t))]
    rw [intervalIntegral.integral_const_mul ((-1)) (fun t : ℝ => (5 * t)⁻¹ * log (253/100 - t))]
    rw [intervalIntegral.integral_const_mul ((-1)) (fun t : ℝ => (5 * t)⁻¹ * log (57431/5000 - 353/100 * t))]
    rw [intervalIntegral.integral_const_mul ((-1)) (fun t : ℝ => (5 * t)⁻¹ * log (4086/625 - 61/25 * t))]
    rw [intervalIntegral.integral_const_mul ((((-1) * log (19/10)) + (2 * log (227/50)))) (fun t : ℝ => (5 * t)⁻¹)]
    rw [intervalIntegral.integral_const_mul ((-1)) (fun t : ℝ => (5 * (227/50 - t))⁻¹ * log (57431/5000 - 353/100 * t))]
    rw [intervalIntegral.integral_const_mul ((-1)) (fun t : ℝ => (5 * (227/50 - t))⁻¹ * log (4086/625 - 61/25 * t))]
    rw [intervalIntegral.integral_const_mul ((2 * log (227/50))) (fun t : ℝ => (5 * (227/50 - t))⁻¹)]
  rw [hsplit]
  have b1 := in2_lo
  have b2 := in3_hi
  have b3 := in4_hi
  have b4 := in5_hi
  have b6 := in6_hi
  have b7 := in7_hi
  have gx5 : (119200006896705922839/50000000000000000000 : ℝ) ≤ (((-1) * log (19/10)) + (2 * log (227/50))) := by
    have c5_1 := (lg6).2
    have c5_2 := (lg13).1
    linarith [c5_1, c5_2]
  have gy5 : (((-1) * log (19/10)) + (2 * log (227/50))) ≤ (238400013793411845681/100000000000000000000 : ℝ) := by
    have d5_1 := (lg6).1
    have d5_2 := (lg13).2
    linarith [d5_1, d5_2]
  have gl5 : (2.384000137934 : ℝ) ≤ (((-1) * log (19/10)) + (2 * log (227/50))) := by linarith [gx5]
  have gh5 : (((-1) * log (19/10)) + (2 * log (227/50))) ≤ (2.384000137935 : ℝ) := by linarith [gy5]
  have gx8 : (151292701205325661639/50000000000000000000 : ℝ) ≤ (2 * log (227/50)) := by
    have c8_1 := (lg13).1
    linarith [c8_1]
  have gy8 : (2 * log (227/50)) ≤ (3782317530133141541/1250000000000000000 : ℝ) := by
    have d8_1 := (lg13).2
    linarith [d8_1]
  have gl8 : (3.025854024106 : ℝ) ≤ (2 * log (227/50)) := by linarith [gx8]
  have gh8 : (2 * log (227/50)) ≤ (3.025854024107 : ℝ) := by linarith [gy8]
  have hp5 : (119200006896705922839/50000000000000000000 : ℝ) * ((1/5) * (280858831388484459/25000000000000000000 : ℝ)) ≤ (((-1) * log (19/10)) + (2 * log (227/50))) * (∫ t in (750008/538325 : ℝ)..(2043/1450 : ℝ), (5 * t)⁻¹) := by
    rw [int_five_inv (a := (750008/538325 : ℝ)) (b := (2043/1450 : ℝ)) (by norm_num) (by norm_num)]
    have hc : log ((2043/1450 : ℝ) / (750008/538325 : ℝ)) = log (193797/191632) := by
      have hh : ((2043/1450 : ℝ) / (750008/538325 : ℝ)) = (193797/191632 : ℝ) := by norm_num
      rw [hh]
    rw [hc]
    have hL := (lg8)
    have hgp : (0:ℝ) ≤ (((-1) * log (19/10)) + (2 * log (227/50))) := by linarith [gl5]
    have hYL : (280858831388484459/25000000000000000000 : ℝ) ≤ log (193797/191632) := by linarith [hL.1]
    exact mul_le_mul (by linarith [gx5]) (by linarith [hL.1]) (by norm_num) hgp
  have hp8 : (151292701205325661639/50000000000000000000 : ℝ) * ((1/5) * (6268216983347317/1250000000000000000 : ℝ)) ≤ (2 * log (227/50)) * (∫ t in (750008/538325 : ℝ)..(2043/1450 : ℝ), (5 * (227/50 - t))⁻¹) := by
    rw [int_five_inv_shift (a := (750008/538325 : ℝ)) (b := (2043/1450 : ℝ)) (by norm_num) (by norm_num)]
    have hc : log ((227/50 - (750008/538325 : ℝ)) / (227/50 - (2043/1450 : ℝ))) = log (86565/86132) := by
      have hh : ((227/50 - (750008/538325 : ℝ)) / (227/50 - (2043/1450 : ℝ))) = (86565/86132 : ℝ) := by norm_num
      rw [hh]
    rw [hc]
    have hL := (lg12)
    have hgp : (0:ℝ) ≤ (2 * log (227/50)) := by linarith [gl8]
    have hYL : (6268216983347317/1250000000000000000 : ℝ) ≤ log (86565/86132) := by linarith [hL.1]
    exact mul_le_mul (by linarith [gx8]) (by linarith [hL.1]) (by norm_num) hgp
  have key : (0.000287188230 : ℝ) ≤ 1 * (0.001968072474 : ℝ) + -1 * (0.000272439213 : ℝ) + -1 * (0.004219607500 : ℝ) + -1 * (0.002555802592 : ℝ) + (2.384000137934 : ℝ) * ((1/5) * (280858831388484459/25000000000000000000 : ℝ)) + -1 * (0.001883455347 : ℝ) + -1 * (0.001140793067 : ℝ) + (3.025854024106 : ℝ) * ((1/5) * (6268216983347317/1250000000000000000 : ℝ)) := by norm_num
  linarith [b1, b2, b3, b4, b6, b7, hp5, hp8, key]

/-- `Xi2` on `]2043/1450, 406/275[` as an explicit combination of affine logarithms. -/
private theorem pl6_dec {t : ℝ} (h1 : (2043/1450 : ℝ) < t) (h2 : t < (406/275 : ℝ)) :
    Xi2 (tableParams ⟨0, by norm_num⟩) t =
      sigma0 t / (5 * t) * log (800000000 / 22972653) + 1 * ((5 * t)⁻¹ * log (1 + t)) + (-1) * ((5 * t)⁻¹ * log (253/100 - t)) + (-1) * ((5 * t)⁻¹ * log (57431/5000 - 353/100 * t)) + (-1) * ((5 * t)⁻¹ * log (4086/625 - 61/25 * t)) + (-1) * ((5 * t)⁻¹ * log (4313/500 - 29/10 * t)) + (((-1) * log (19/10)) + (3 * log (227/50))) * ((5 * t)⁻¹) + (-1) * ((5 * (227/50 - t))⁻¹ * log (57431/5000 - 353/100 * t)) + (-1) * ((5 * (227/50 - t))⁻¹ * log (4086/625 - 61/25 * t)) + (-1) * ((5 * (227/50 - t))⁻¹ * log (4313/500 - 29/10 * t)) + (3 * log (227/50)) * ((5 * (227/50 - t))⁻¹) := by
  have n_w0 : ¬ (((127/50 : ℝ)) ≤ t ∧ t ≤ (3 : ℝ)) := by
    intro hc
    linarith [hc.1, h2, (by norm_num : (406/275 : ℝ) < (127/50 : ℝ))]
  have p_w1 : ((3807/2900 : ℝ)) ≤ t ∧ t ≤ (153/100 : ℝ) := by
    constructor
    · linarith [h1, (by norm_num : (3807/2900 : ℝ) ≤ (2043/1450 : ℝ))]
    · linarith [h2, (by norm_num : (406/275 : ℝ) ≤ (153/100 : ℝ))]
  have n_w2 : ¬ (((2561/1525 : ℝ)) ≤ t ∧ t ≤ (127/50 : ℝ)) := by
    intro hc
    linarith [hc.1, h2, (by norm_num : (406/275 : ℝ) < (2561/1525 : ℝ))]
  have n_w3 : ¬ (((406/275 : ℝ)) ≤ t ∧ t ≤ (127/50 : ℝ)) := by
    intro hc
    linarith [hc.1, h2]
  have n_w4 : ¬ (((153/100 : ℝ)) ≤ t ∧ t ≤ (127/50 : ℝ)) := by
    intro hc
    linarith [hc.1, h2, (by norm_num : (406/275 : ℝ) < (153/100 : ℝ))]
  have p_w5 : ((750008/538325 : ℝ)) ≤ t ∧ t ≤ (2561/1525 : ℝ) := by
    constructor
    · linarith [h1, (by norm_num : (750008/538325 : ℝ) ≤ (2043/1450 : ℝ))]
    · linarith [h2, (by norm_num : (406/275 : ℝ) ≤ (2561/1525 : ℝ))]
  have n_w6 : ¬ (((2561/1525 : ℝ)) ≤ t ∧ t ≤ (864189/511850 : ℝ)) := by
    intro hc
    linarith [hc.1, h2, (by norm_num : (406/275 : ℝ) < (2561/1525 : ℝ))]
  have p_w7 : ((2043/1450 : ℝ)) ≤ t ∧ t ≤ (864189/511850 : ℝ) := by
    constructor
    · linarith
    · linarith [h2, (by norm_num : (406/275 : ℝ) ≤ (864189/511850 : ℝ))]
  have n_w8 : ¬ (((864189/511850 : ℝ)) ≤ t ∧ t ≤ (127/50 : ℝ)) := by
    intro hc
    linarith [hc.1, h2, (by norm_num : (406/275 : ℝ) < (864189/511850 : ℝ))]
  have hlo : (1:ℝ) ≤ t := by
    linarith [(by norm_num : (1:ℝ) ≤ 2043/1450)]
  have hhi : t ≤ 11/5 := by
    linarith [h2, (by norm_num : (406/275 : ℝ) ≤ (11/5:ℝ))]
  simp only [Xi2, ind, alpha, tableParams]
  norm_num
  simp only [if_neg n_w0, if_pos p_w1, if_neg n_w2, if_neg n_w3, if_neg n_w4, if_pos p_w5, if_neg n_w6, if_pos p_w7, if_neg n_w8]
  rw [W3split hlo hhi, W7split hlo hhi, W9split hlo hhi]
  have hq0 : t ≠ 0 := by linarith [hlo]
  have hq1 : ((227:ℝ) - t * 50) ≠ 0 := by linarith [hhi]
  have hq2 : ((227:ℝ)/50 - t) ≠ 0 := by linarith [hhi]
  have hq3 : (1 - t / (227/50) : ℝ) ≠ 0 := by
    intro hh
    apply hq2
    field_simp at hh
    linarith
  try
    simp only [one_div]
    field_simp
    try ring
    try ring_nf
  try simp only [zero_div, zero_mul, add_zero, mul_zero]
  try ring_nf

/-- Lower bound for the window part of the kernel on `[2043/1450, 406/275]`. -/
private theorem pl6_win :
    (0.002766916803 : ℝ) ≤ ∫ t in (2043/1450 : ℝ)..(406/275 : ℝ),
      (tableKernel 0 t - log (800000000 / 22972653) * (sigma0 t / (5 * t))) := by
  have hpt : ∀ t ∈ Set.Ioo (2043/1450 : ℝ) (406/275 : ℝ),
      (tableKernel 0 t - log (800000000 / 22972653) * (sigma0 t / (5 * t))) = 1 * ((5 * t)⁻¹ * log (1 + t)) + (-1) * ((5 * t)⁻¹ * log (253/100 - t)) + (-1) * ((5 * t)⁻¹ * log (57431/5000 - 353/100 * t)) + (-1) * ((5 * t)⁻¹ * log (4086/625 - 61/25 * t)) + (-1) * ((5 * t)⁻¹ * log (4313/500 - 29/10 * t)) + (((-1) * log (19/10)) + (3 * log (227/50))) * ((5 * t)⁻¹) + (-1) * ((5 * (227/50 - t))⁻¹ * log (57431/5000 - 353/100 * t)) + (-1) * ((5 * (227/50 - t))⁻¹ * log (4086/625 - 61/25 * t)) + (-1) * ((5 * (227/50 - t))⁻¹ * log (4313/500 - 29/10 * t)) + (3 * log (227/50)) * ((5 * (227/50 - t))⁻¹) := by
    intro t ht
    rw [tableKernel_zero_eq, pl6_dec ht.1 ht.2]
    ring
  have hae : ∀ᵐ t ∂(volume : Measure ℝ), t ∈ Set.uIoc (2043/1450 : ℝ) (406/275 : ℝ) →
      (tableKernel 0 t - log (800000000 / 22972653) * (sigma0 t / (5 * t))) = 1 * ((5 * t)⁻¹ * log (1 + t)) + (-1) * ((5 * t)⁻¹ * log (253/100 - t)) + (-1) * ((5 * t)⁻¹ * log (57431/5000 - 353/100 * t)) + (-1) * ((5 * t)⁻¹ * log (4086/625 - 61/25 * t)) + (-1) * ((5 * t)⁻¹ * log (4313/500 - 29/10 * t)) + (((-1) * log (19/10)) + (3 * log (227/50))) * ((5 * t)⁻¹) + (-1) * ((5 * (227/50 - t))⁻¹ * log (57431/5000 - 353/100 * t)) + (-1) * ((5 * (227/50 - t))⁻¹ * log (4086/625 - 61/25 * t)) + (-1) * ((5 * (227/50 - t))⁻¹ * log (4313/500 - 29/10 * t)) + (3 * log (227/50)) * ((5 * (227/50 - t))⁻¹) := by
    have hne : ∀ᵐ t ∂(volume : Measure ℝ), t ≠ (406/275 : ℝ) := by
      rw [MeasureTheory.ae_iff]
      simp
    filter_upwards [hne] with t hneB hmem
    rw [Set.uIoc_of_le (by norm_num)] at hmem
    exact hpt t ⟨hmem.1, lt_of_le_of_ne hmem.2 hneB⟩
  rw [intervalIntegral.integral_congr_ae hae]
  have u1 : IntervalIntegrable (fun t : ℝ => (5 * t)⁻¹ * log (1 + t)) volume (2043/1450 : ℝ) (406/275 : ℝ) := by
    refine (II_t (al := (1 : ℝ)) (be := (1 : ℝ)) (p := (2043/1450 : ℝ)) (q := (406/275 : ℝ)) (by norm_num) (by norm_num) ?_).congr_uIoo (fun x _ => ?_)
    · intro x hx
      rw [uIcc_of_le (by norm_num)] at hx
      linarith [hx.1, hx.2]
    · show (5 * x)⁻¹ * log ((1 : ℝ) + (1 : ℝ) * x) = (5 * x)⁻¹ * log (1 + x)
      rw [show (1 : ℝ) + (1 : ℝ) * x = 1 + x by ring]
      try ring
  have i1 : IntervalIntegrable (fun t : ℝ => 1 * ((5 * t)⁻¹ * log (1 + t))) volume (2043/1450 : ℝ) (406/275 : ℝ) :=
    (u1).const_mul (1)
  have u2 : IntervalIntegrable (fun t : ℝ => (5 * t)⁻¹ * log (253/100 - t)) volume (2043/1450 : ℝ) (406/275 : ℝ) := by
    refine (II_t (al := (253/100 : ℝ)) (be := ((-1) : ℝ)) (p := (2043/1450 : ℝ)) (q := (406/275 : ℝ)) (by norm_num) (by norm_num) ?_).congr_uIoo (fun x _ => ?_)
    · intro x hx
      rw [uIcc_of_le (by norm_num)] at hx
      linarith [hx.1, hx.2]
    · show (5 * x)⁻¹ * log ((253/100 : ℝ) + ((-1) : ℝ) * x) = (5 * x)⁻¹ * log (253/100 - x)
      rw [show (253/100 : ℝ) + ((-1) : ℝ) * x = 253/100 - x by ring]
      try ring
  have i2 : IntervalIntegrable (fun t : ℝ => (-1) * ((5 * t)⁻¹ * log (253/100 - t))) volume (2043/1450 : ℝ) (406/275 : ℝ) :=
    (u2).const_mul ((-1))
  have u3 : IntervalIntegrable (fun t : ℝ => (5 * t)⁻¹ * log (57431/5000 - 353/100 * t)) volume (2043/1450 : ℝ) (406/275 : ℝ) := by
    refine (II_t (al := (57431/5000 : ℝ)) (be := ((-353/100) : ℝ)) (p := (2043/1450 : ℝ)) (q := (406/275 : ℝ)) (by norm_num) (by norm_num) ?_).congr_uIoo (fun x _ => ?_)
    · intro x hx
      rw [uIcc_of_le (by norm_num)] at hx
      linarith [hx.1, hx.2]
    · show (5 * x)⁻¹ * log ((57431/5000 : ℝ) + ((-353/100) : ℝ) * x) = (5 * x)⁻¹ * log (57431/5000 - 353/100 * x)
      rw [show (57431/5000 : ℝ) + ((-353/100) : ℝ) * x = 57431/5000 - 353/100 * x by ring]
      try ring
  have i3 : IntervalIntegrable (fun t : ℝ => (-1) * ((5 * t)⁻¹ * log (57431/5000 - 353/100 * t))) volume (2043/1450 : ℝ) (406/275 : ℝ) :=
    (u3).const_mul ((-1))
  have u4 : IntervalIntegrable (fun t : ℝ => (5 * t)⁻¹ * log (4086/625 - 61/25 * t)) volume (2043/1450 : ℝ) (406/275 : ℝ) := by
    refine (II_t (al := (4086/625 : ℝ)) (be := ((-61/25) : ℝ)) (p := (2043/1450 : ℝ)) (q := (406/275 : ℝ)) (by norm_num) (by norm_num) ?_).congr_uIoo (fun x _ => ?_)
    · intro x hx
      rw [uIcc_of_le (by norm_num)] at hx
      linarith [hx.1, hx.2]
    · show (5 * x)⁻¹ * log ((4086/625 : ℝ) + ((-61/25) : ℝ) * x) = (5 * x)⁻¹ * log (4086/625 - 61/25 * x)
      rw [show (4086/625 : ℝ) + ((-61/25) : ℝ) * x = 4086/625 - 61/25 * x by ring]
      try ring
  have i4 : IntervalIntegrable (fun t : ℝ => (-1) * ((5 * t)⁻¹ * log (4086/625 - 61/25 * t))) volume (2043/1450 : ℝ) (406/275 : ℝ) :=
    (u4).const_mul ((-1))
  have u5 : IntervalIntegrable (fun t : ℝ => (5 * t)⁻¹ * log (4313/500 - 29/10 * t)) volume (2043/1450 : ℝ) (406/275 : ℝ) := by
    refine (II_t (al := (4313/500 : ℝ)) (be := ((-29/10) : ℝ)) (p := (2043/1450 : ℝ)) (q := (406/275 : ℝ)) (by norm_num) (by norm_num) ?_).congr_uIoo (fun x _ => ?_)
    · intro x hx
      rw [uIcc_of_le (by norm_num)] at hx
      linarith [hx.1, hx.2]
    · show (5 * x)⁻¹ * log ((4313/500 : ℝ) + ((-29/10) : ℝ) * x) = (5 * x)⁻¹ * log (4313/500 - 29/10 * x)
      rw [show (4313/500 : ℝ) + ((-29/10) : ℝ) * x = 4313/500 - 29/10 * x by ring]
      try ring
  have i5 : IntervalIntegrable (fun t : ℝ => (-1) * ((5 * t)⁻¹ * log (4313/500 - 29/10 * t))) volume (2043/1450 : ℝ) (406/275 : ℝ) :=
    (u5).const_mul ((-1))
  have u6 : IntervalIntegrable (fun t : ℝ => (5 * t)⁻¹) volume (2043/1450 : ℝ) (406/275 : ℝ) := by
    refine (II_t_const (p := (2043/1450 : ℝ)) (q := (406/275 : ℝ)) (by norm_num) (by norm_num) (1:ℝ)).congr_uIoo (fun x _ => ?_)
    show (1:ℝ) * (5 * x)⁻¹ = (5 * x)⁻¹
    try ring
  have i6 : IntervalIntegrable (fun t : ℝ => ((((-1) * log (19/10)) + (3 * log (227/50)))) * (5 * t)⁻¹) volume (2043/1450 : ℝ) (406/275 : ℝ) :=
    (u6).const_mul ((((-1) * log (19/10)) + (3 * log (227/50))))
  have u7 : IntervalIntegrable (fun t : ℝ => (5 * (227/50 - t))⁻¹ * log (57431/5000 - 353/100 * t)) volume (2043/1450 : ℝ) (406/275 : ℝ) := by
    refine (II_s (al := (57431/5000 : ℝ)) (be := ((-353/100) : ℝ)) (p := (2043/1450 : ℝ)) (q := (406/275 : ℝ)) (by norm_num) (by norm_num) ?_).congr_uIoo (fun x _ => ?_)
    · intro x hx
      rw [uIcc_of_le (by norm_num)] at hx
      linarith [hx.1, hx.2]
    · show (5 * (227/50 - x))⁻¹ * log ((57431/5000 : ℝ) + ((-353/100) : ℝ) * x) = (5 * (227/50 - x))⁻¹ * log (57431/5000 - 353/100 * x)
      rw [show (57431/5000 : ℝ) + ((-353/100) : ℝ) * x = 57431/5000 - 353/100 * x by ring]
      try ring
  have i7 : IntervalIntegrable (fun t : ℝ => (-1) * ((5 * (227/50 - t))⁻¹ * log (57431/5000 - 353/100 * t))) volume (2043/1450 : ℝ) (406/275 : ℝ) :=
    (u7).const_mul ((-1))
  have u8 : IntervalIntegrable (fun t : ℝ => (5 * (227/50 - t))⁻¹ * log (4086/625 - 61/25 * t)) volume (2043/1450 : ℝ) (406/275 : ℝ) := by
    refine (II_s (al := (4086/625 : ℝ)) (be := ((-61/25) : ℝ)) (p := (2043/1450 : ℝ)) (q := (406/275 : ℝ)) (by norm_num) (by norm_num) ?_).congr_uIoo (fun x _ => ?_)
    · intro x hx
      rw [uIcc_of_le (by norm_num)] at hx
      linarith [hx.1, hx.2]
    · show (5 * (227/50 - x))⁻¹ * log ((4086/625 : ℝ) + ((-61/25) : ℝ) * x) = (5 * (227/50 - x))⁻¹ * log (4086/625 - 61/25 * x)
      rw [show (4086/625 : ℝ) + ((-61/25) : ℝ) * x = 4086/625 - 61/25 * x by ring]
      try ring
  have i8 : IntervalIntegrable (fun t : ℝ => (-1) * ((5 * (227/50 - t))⁻¹ * log (4086/625 - 61/25 * t))) volume (2043/1450 : ℝ) (406/275 : ℝ) :=
    (u8).const_mul ((-1))
  have u9 : IntervalIntegrable (fun t : ℝ => (5 * (227/50 - t))⁻¹ * log (4313/500 - 29/10 * t)) volume (2043/1450 : ℝ) (406/275 : ℝ) := by
    refine (II_s (al := (4313/500 : ℝ)) (be := ((-29/10) : ℝ)) (p := (2043/1450 : ℝ)) (q := (406/275 : ℝ)) (by norm_num) (by norm_num) ?_).congr_uIoo (fun x _ => ?_)
    · intro x hx
      rw [uIcc_of_le (by norm_num)] at hx
      linarith [hx.1, hx.2]
    · show (5 * (227/50 - x))⁻¹ * log ((4313/500 : ℝ) + ((-29/10) : ℝ) * x) = (5 * (227/50 - x))⁻¹ * log (4313/500 - 29/10 * x)
      rw [show (4313/500 : ℝ) + ((-29/10) : ℝ) * x = 4313/500 - 29/10 * x by ring]
      try ring
  have i9 : IntervalIntegrable (fun t : ℝ => (-1) * ((5 * (227/50 - t))⁻¹ * log (4313/500 - 29/10 * t))) volume (2043/1450 : ℝ) (406/275 : ℝ) :=
    (u9).const_mul ((-1))
  have u10 : IntervalIntegrable (fun t : ℝ => (5 * (227/50 - t))⁻¹) volume (2043/1450 : ℝ) (406/275 : ℝ) := by
    refine (II_s_const (p := (2043/1450 : ℝ)) (q := (406/275 : ℝ)) (by norm_num) (by norm_num) (1:ℝ)).congr_uIoo (fun x _ => ?_)
    show (1:ℝ) * (5 * (227/50 - x))⁻¹ = (5 * (227/50 - x))⁻¹
    try ring
  have i10 : IntervalIntegrable (fun t : ℝ => ((3 * log (227/50))) * (5 * (227/50 - t))⁻¹) volume (2043/1450 : ℝ) (406/275 : ℝ) :=
    (u10).const_mul ((3 * log (227/50)))
  have p2 := (i1).add i2
  have p3 := (p2).add i3
  have p4 := (p3).add i4
  have p5 := (p4).add i5
  have p6 := (p5).add i6
  have p7 := (p6).add i7
  have p8 := (p7).add i8
  have p9 := (p8).add i9
  have p10 := (p9).add i10
  have hsplit : (∫ t in (2043/1450 : ℝ)..(406/275 : ℝ), (1 * ((5 * t)⁻¹ * log (1 + t)) + (-1) * ((5 * t)⁻¹ * log (253/100 - t)) + (-1) * ((5 * t)⁻¹ * log (57431/5000 - 353/100 * t)) + (-1) * ((5 * t)⁻¹ * log (4086/625 - 61/25 * t)) + (-1) * ((5 * t)⁻¹ * log (4313/500 - 29/10 * t)) + (((-1) * log (19/10)) + (3 * log (227/50))) * ((5 * t)⁻¹) + (-1) * ((5 * (227/50 - t))⁻¹ * log (57431/5000 - 353/100 * t)) + (-1) * ((5 * (227/50 - t))⁻¹ * log (4086/625 - 61/25 * t)) + (-1) * ((5 * (227/50 - t))⁻¹ * log (4313/500 - 29/10 * t)) + (3 * log (227/50)) * ((5 * (227/50 - t))⁻¹))) = 1 * (∫ t in (2043/1450 : ℝ)..(406/275 : ℝ), (5 * t)⁻¹ * log (1 + t)) + (-1) * (∫ t in (2043/1450 : ℝ)..(406/275 : ℝ), (5 * t)⁻¹ * log (253/100 - t)) + (-1) * (∫ t in (2043/1450 : ℝ)..(406/275 : ℝ), (5 * t)⁻¹ * log (57431/5000 - 353/100 * t)) + (-1) * (∫ t in (2043/1450 : ℝ)..(406/275 : ℝ), (5 * t)⁻¹ * log (4086/625 - 61/25 * t)) + (-1) * (∫ t in (2043/1450 : ℝ)..(406/275 : ℝ), (5 * t)⁻¹ * log (4313/500 - 29/10 * t)) + (((-1) * log (19/10)) + (3 * log (227/50))) * (∫ t in (2043/1450 : ℝ)..(406/275 : ℝ), (5 * t)⁻¹) + (-1) * (∫ t in (2043/1450 : ℝ)..(406/275 : ℝ), (5 * (227/50 - t))⁻¹ * log (57431/5000 - 353/100 * t)) + (-1) * (∫ t in (2043/1450 : ℝ)..(406/275 : ℝ), (5 * (227/50 - t))⁻¹ * log (4086/625 - 61/25 * t)) + (-1) * (∫ t in (2043/1450 : ℝ)..(406/275 : ℝ), (5 * (227/50 - t))⁻¹ * log (4313/500 - 29/10 * t)) + (3 * log (227/50)) * (∫ t in (2043/1450 : ℝ)..(406/275 : ℝ), (5 * (227/50 - t))⁻¹) := by
    rw [intervalIntegral.integral_add p9 i10, intervalIntegral.integral_add p8 i9, intervalIntegral.integral_add p7 i8, intervalIntegral.integral_add p6 i7, intervalIntegral.integral_add p5 i6, intervalIntegral.integral_add p4 i5, intervalIntegral.integral_add p3 i4, intervalIntegral.integral_add p2 i3, intervalIntegral.integral_add i1 i2]
    rw [intervalIntegral.integral_const_mul (1) (fun t : ℝ => (5 * t)⁻¹ * log (1 + t))]
    rw [intervalIntegral.integral_const_mul ((-1)) (fun t : ℝ => (5 * t)⁻¹ * log (253/100 - t))]
    rw [intervalIntegral.integral_const_mul ((-1)) (fun t : ℝ => (5 * t)⁻¹ * log (57431/5000 - 353/100 * t))]
    rw [intervalIntegral.integral_const_mul ((-1)) (fun t : ℝ => (5 * t)⁻¹ * log (4086/625 - 61/25 * t))]
    rw [intervalIntegral.integral_const_mul ((-1)) (fun t : ℝ => (5 * t)⁻¹ * log (4313/500 - 29/10 * t))]
    rw [intervalIntegral.integral_const_mul ((((-1) * log (19/10)) + (3 * log (227/50)))) (fun t : ℝ => (5 * t)⁻¹)]
    rw [intervalIntegral.integral_const_mul ((-1)) (fun t : ℝ => (5 * (227/50 - t))⁻¹ * log (57431/5000 - 353/100 * t))]
    rw [intervalIntegral.integral_const_mul ((-1)) (fun t : ℝ => (5 * (227/50 - t))⁻¹ * log (4086/625 - 61/25 * t))]
    rw [intervalIntegral.integral_const_mul ((-1)) (fun t : ℝ => (5 * (227/50 - t))⁻¹ * log (4313/500 - 29/10 * t))]
    rw [intervalIntegral.integral_const_mul ((3 * log (227/50))) (fun t : ℝ => (5 * (227/50 - t))⁻¹)]
  rw [hsplit]
  have b1 := in8_lo
  have b2 := in9_hi
  have b3 := in10_hi
  have b4 := in11_hi
  have b5 := in12_hi
  have b7 := in13_hi
  have b8 := in14_hi
  have b9 := in15_hi
  have gx6 : (389692714998737507317/100000000000000000000 : ℝ) ≤ (((-1) * log (19/10)) + (3 * log (227/50))) := by
    have c6_1 := (lg6).2
    have c6_2 := (lg13).1
    linarith [c6_1, c6_2]
  have gy6 : (((-1) * log (19/10)) + (3 * log (227/50))) ≤ (389692714998737507321/100000000000000000000 : ℝ) := by
    have d6_1 := (lg6).1
    have d6_2 := (lg13).2
    linarith [d6_1, d6_2]
  have gl6 : (3.896927149987 : ℝ) ≤ (((-1) * log (19/10)) + (3 * log (227/50))) := by linarith [gx6]
  have gh6 : (((-1) * log (19/10)) + (3 * log (227/50))) ≤ (3.896927149988 : ℝ) := by linarith [gy6]
  have gx10 : (453878103615976984917/100000000000000000000 : ℝ) ≤ (3 * log (227/50)) := by
    have c10_1 := (lg13).1
    linarith [c10_1]
  have gy10 : (3 * log (227/50)) ≤ (11346952590399424623/2500000000000000000 : ℝ) := by
    have d10_1 := (lg13).2
    linarith [d10_1]
  have gl10 : (4.538781036159 : ℝ) ≤ (3 * log (227/50)) := by linarith [gx10]
  have gh10 : (3 * log (227/50)) ≤ (4.538781036160 : ℝ) := by linarith [gy10]
  have hp6 : (389692714998737507317/100000000000000000000 : ℝ) * ((1/5) * (1168157563303984411/25000000000000000000 : ℝ)) ≤ (((-1) * log (19/10)) + (3 * log (227/50))) * (∫ t in (2043/1450 : ℝ)..(406/275 : ℝ), (5 * t)⁻¹) := by
    rw [int_five_inv (a := (2043/1450 : ℝ)) (b := (406/275 : ℝ)) (by norm_num) (by norm_num)]
    have hc : log ((406/275 : ℝ) / (2043/1450 : ℝ)) = log (23548/22473) := by
      have hh : ((406/275 : ℝ) / (2043/1450 : ℝ)) = (23548/22473 : ℝ) := by norm_num
      rw [hh]
    rw [hc]
    have hL := (lg15)
    have hgp : (0:ℝ) ≤ (((-1) * log (19/10)) + (3 * log (227/50))) := by linarith [gl6]
    have hYL : (1168157563303984411/25000000000000000000 : ℝ) ≤ log (23548/22473) := by linarith [hL.1]
    exact mul_le_mul (by linarith [gx6]) (by linarith [hL.1]) (by norm_num) hgp
  have hp10 : (453878103615976984917/100000000000000000000 : ℝ) * ((1/5) * (1088044553041404311/50000000000000000000 : ℝ)) ≤ (3 * log (227/50)) * (∫ t in (2043/1450 : ℝ)..(406/275 : ℝ), (5 * (227/50 - t))⁻¹) := by
    rw [int_five_inv_shift (a := (2043/1450 : ℝ)) (b := (406/275 : ℝ)) (by norm_num) (by norm_num)]
    have hc : log ((227/50 - (2043/1450 : ℝ)) / (227/50 - (406/275 : ℝ))) = log (9988/9773) := by
      have hh : ((227/50 - (2043/1450 : ℝ)) / (227/50 - (406/275 : ℝ))) = (9988/9773 : ℝ) := by norm_num
      rw [hh]
    rw [hc]
    have hL := (lg20)
    have hgp : (0:ℝ) ≤ (3 * log (227/50)) := by linarith [gl10]
    have hYL : (1088044553041404311/50000000000000000000 : ℝ) ≤ log (9988/9773) := by linarith [hL.1]
    exact mul_le_mul (by linarith [gx10]) (by linarith [hL.1]) (by norm_num) hgp
  have key : (0.002766916803 : ℝ) ≤ 1 * (0.008344853315 : ℝ) + -1 * (0.000783239159 : ℝ) + -1 * (0.017339044479 : ℝ) + -1 * (0.010321995250 : ℝ) + -1 * (0.013936183005 : ℝ) + (3.896927149987 : ℝ) * ((1/5) * (1168157563303984411/25000000000000000000 : ℝ)) + -1 * (0.008074036422 : ℝ) + -1 * (0.004805699219 : ℝ) + -1 * (0.006489122304 : ℝ) + (4.538781036159 : ℝ) * ((1/5) * (1088044553041404311/50000000000000000000 : ℝ)) := by norm_num
  linarith [b1, b2, b3, b4, b5, b7, b8, b9, hp6, hp10, key]

/-- `Xi2` on `]406/275, 153/100[` as an explicit combination of affine logarithms. -/
private theorem pl7_dec {t : ℝ} (h1 : (406/275 : ℝ) < t) (h2 : t < (153/100 : ℝ)) :
    Xi2 (tableParams ⟨0, by norm_num⟩) t =
      sigma0 t / (5 * t) * log (800000000 / 22972653) + 2 * ((5 * t)⁻¹ * log (1 + t)) + (-1) * ((5 * t)⁻¹ * log (253/100 - t)) + (-1) * ((5 * t)⁻¹ * log (177/50 - t)) + (-1) * ((5 * t)⁻¹ * log (57431/5000 - 353/100 * t)) + (-1) * ((5 * t)⁻¹ * log (4086/625 - 61/25 * t)) + (-1) * ((5 * t)⁻¹ * log (4313/500 - 29/10 * t)) + (((-1) * log (19/10)) + ((-1) * log (6/5)) + (3 * log (227/50))) * ((5 * t)⁻¹) + (-1) * ((5 * (227/50 - t))⁻¹ * log (57431/5000 - 353/100 * t)) + (-1) * ((5 * (227/50 - t))⁻¹ * log (4086/625 - 61/25 * t)) + (-1) * ((5 * (227/50 - t))⁻¹ * log (4313/500 - 29/10 * t)) + (3 * log (227/50)) * ((5 * (227/50 - t))⁻¹) := by
  have n_w0 : ¬ (((127/50 : ℝ)) ≤ t ∧ t ≤ (3 : ℝ)) := by
    intro hc
    linarith [hc.1, h2, (by norm_num : (153/100 : ℝ) < (127/50 : ℝ))]
  have p_w1 : ((3807/2900 : ℝ)) ≤ t ∧ t ≤ (153/100 : ℝ) := by
    constructor
    · linarith [h1, (by norm_num : (3807/2900 : ℝ) ≤ (406/275 : ℝ))]
    · linarith
  have n_w2 : ¬ (((2561/1525 : ℝ)) ≤ t ∧ t ≤ (127/50 : ℝ)) := by
    intro hc
    linarith [hc.1, h2, (by norm_num : (153/100 : ℝ) < (2561/1525 : ℝ))]
  have p_w3 : ((406/275 : ℝ)) ≤ t ∧ t ≤ (127/50 : ℝ) := by
    constructor
    · linarith
    · linarith [h2, (by norm_num : (153/100 : ℝ) ≤ (127/50 : ℝ))]
  have n_w4 : ¬ (((153/100 : ℝ)) ≤ t ∧ t ≤ (127/50 : ℝ)) := by
    intro hc
    linarith [hc.1, h2]
  have p_w5 : ((750008/538325 : ℝ)) ≤ t ∧ t ≤ (2561/1525 : ℝ) := by
    constructor
    · linarith [h1, (by norm_num : (750008/538325 : ℝ) ≤ (406/275 : ℝ))]
    · linarith [h2, (by norm_num : (153/100 : ℝ) ≤ (2561/1525 : ℝ))]
  have n_w6 : ¬ (((2561/1525 : ℝ)) ≤ t ∧ t ≤ (864189/511850 : ℝ)) := by
    intro hc
    linarith [hc.1, h2, (by norm_num : (153/100 : ℝ) < (2561/1525 : ℝ))]
  have p_w7 : ((2043/1450 : ℝ)) ≤ t ∧ t ≤ (864189/511850 : ℝ) := by
    constructor
    · linarith [h1, (by norm_num : (2043/1450 : ℝ) ≤ (406/275 : ℝ))]
    · linarith [h2, (by norm_num : (153/100 : ℝ) ≤ (864189/511850 : ℝ))]
  have n_w8 : ¬ (((864189/511850 : ℝ)) ≤ t ∧ t ≤ (127/50 : ℝ)) := by
    intro hc
    linarith [hc.1, h2, (by norm_num : (153/100 : ℝ) < (864189/511850 : ℝ))]
  have hlo : (1:ℝ) ≤ t := by
    linarith [(by norm_num : (1:ℝ) ≤ 406/275)]
  have hhi : t ≤ 11/5 := by
    linarith [h2, (by norm_num : (153/100 : ℝ) ≤ (11/5:ℝ))]
  simp only [Xi2, ind, alpha, tableParams]
  norm_num
  simp only [if_neg n_w0, if_pos p_w1, if_neg n_w2, if_pos p_w3, if_neg n_w4, if_pos p_w5, if_neg n_w6, if_pos p_w7, if_neg n_w8]
  rw [W3split hlo hhi, W5split hlo hhi, W7split hlo hhi, W9split hlo hhi]
  have hq0 : t ≠ 0 := by linarith [hlo]
  have hq1 : ((227:ℝ) - t * 50) ≠ 0 := by linarith [hhi]
  have hq2 : ((227:ℝ)/50 - t) ≠ 0 := by linarith [hhi]
  have hq3 : (1 - t / (227/50) : ℝ) ≠ 0 := by
    intro hh
    apply hq2
    field_simp at hh
    linarith
  try
    simp only [one_div]
    field_simp
    try ring
    try ring_nf
  try simp only [zero_div, zero_mul, add_zero, mul_zero]
  try ring_nf

/-- Lower bound for the window part of the kernel on `[406/275, 153/100]`. -/
private theorem pl7_win :
    (0.004213169537 : ℝ) ≤ ∫ t in (406/275 : ℝ)..(153/100 : ℝ),
      (tableKernel 0 t - log (800000000 / 22972653) * (sigma0 t / (5 * t))) := by
  have hpt : ∀ t ∈ Set.Ioo (406/275 : ℝ) (153/100 : ℝ),
      (tableKernel 0 t - log (800000000 / 22972653) * (sigma0 t / (5 * t))) = 2 * ((5 * t)⁻¹ * log (1 + t)) + (-1) * ((5 * t)⁻¹ * log (253/100 - t)) + (-1) * ((5 * t)⁻¹ * log (177/50 - t)) + (-1) * ((5 * t)⁻¹ * log (57431/5000 - 353/100 * t)) + (-1) * ((5 * t)⁻¹ * log (4086/625 - 61/25 * t)) + (-1) * ((5 * t)⁻¹ * log (4313/500 - 29/10 * t)) + (((-1) * log (19/10)) + ((-1) * log (6/5)) + (3 * log (227/50))) * ((5 * t)⁻¹) + (-1) * ((5 * (227/50 - t))⁻¹ * log (57431/5000 - 353/100 * t)) + (-1) * ((5 * (227/50 - t))⁻¹ * log (4086/625 - 61/25 * t)) + (-1) * ((5 * (227/50 - t))⁻¹ * log (4313/500 - 29/10 * t)) + (3 * log (227/50)) * ((5 * (227/50 - t))⁻¹) := by
    intro t ht
    rw [tableKernel_zero_eq, pl7_dec ht.1 ht.2]
    ring
  have hae : ∀ᵐ t ∂(volume : Measure ℝ), t ∈ Set.uIoc (406/275 : ℝ) (153/100 : ℝ) →
      (tableKernel 0 t - log (800000000 / 22972653) * (sigma0 t / (5 * t))) = 2 * ((5 * t)⁻¹ * log (1 + t)) + (-1) * ((5 * t)⁻¹ * log (253/100 - t)) + (-1) * ((5 * t)⁻¹ * log (177/50 - t)) + (-1) * ((5 * t)⁻¹ * log (57431/5000 - 353/100 * t)) + (-1) * ((5 * t)⁻¹ * log (4086/625 - 61/25 * t)) + (-1) * ((5 * t)⁻¹ * log (4313/500 - 29/10 * t)) + (((-1) * log (19/10)) + ((-1) * log (6/5)) + (3 * log (227/50))) * ((5 * t)⁻¹) + (-1) * ((5 * (227/50 - t))⁻¹ * log (57431/5000 - 353/100 * t)) + (-1) * ((5 * (227/50 - t))⁻¹ * log (4086/625 - 61/25 * t)) + (-1) * ((5 * (227/50 - t))⁻¹ * log (4313/500 - 29/10 * t)) + (3 * log (227/50)) * ((5 * (227/50 - t))⁻¹) := by
    have hne : ∀ᵐ t ∂(volume : Measure ℝ), t ≠ (153/100 : ℝ) := by
      rw [MeasureTheory.ae_iff]
      simp
    filter_upwards [hne] with t hneB hmem
    rw [Set.uIoc_of_le (by norm_num)] at hmem
    exact hpt t ⟨hmem.1, lt_of_le_of_ne hmem.2 hneB⟩
  rw [intervalIntegral.integral_congr_ae hae]
  have u1 : IntervalIntegrable (fun t : ℝ => (5 * t)⁻¹ * log (1 + t)) volume (406/275 : ℝ) (153/100 : ℝ) := by
    refine (II_t (al := (1 : ℝ)) (be := (1 : ℝ)) (p := (406/275 : ℝ)) (q := (153/100 : ℝ)) (by norm_num) (by norm_num) ?_).congr_uIoo (fun x _ => ?_)
    · intro x hx
      rw [uIcc_of_le (by norm_num)] at hx
      linarith [hx.1, hx.2]
    · show (5 * x)⁻¹ * log ((1 : ℝ) + (1 : ℝ) * x) = (5 * x)⁻¹ * log (1 + x)
      rw [show (1 : ℝ) + (1 : ℝ) * x = 1 + x by ring]
      try ring
  have i1 : IntervalIntegrable (fun t : ℝ => 2 * ((5 * t)⁻¹ * log (1 + t))) volume (406/275 : ℝ) (153/100 : ℝ) :=
    (u1).const_mul (2)
  have u2 : IntervalIntegrable (fun t : ℝ => (5 * t)⁻¹ * log (253/100 - t)) volume (406/275 : ℝ) (153/100 : ℝ) := by
    refine (II_t (al := (253/100 : ℝ)) (be := ((-1) : ℝ)) (p := (406/275 : ℝ)) (q := (153/100 : ℝ)) (by norm_num) (by norm_num) ?_).congr_uIoo (fun x _ => ?_)
    · intro x hx
      rw [uIcc_of_le (by norm_num)] at hx
      linarith [hx.1, hx.2]
    · show (5 * x)⁻¹ * log ((253/100 : ℝ) + ((-1) : ℝ) * x) = (5 * x)⁻¹ * log (253/100 - x)
      rw [show (253/100 : ℝ) + ((-1) : ℝ) * x = 253/100 - x by ring]
      try ring
  have i2 : IntervalIntegrable (fun t : ℝ => (-1) * ((5 * t)⁻¹ * log (253/100 - t))) volume (406/275 : ℝ) (153/100 : ℝ) :=
    (u2).const_mul ((-1))
  have u3 : IntervalIntegrable (fun t : ℝ => (5 * t)⁻¹ * log (177/50 - t)) volume (406/275 : ℝ) (153/100 : ℝ) := by
    refine (II_t (al := (177/50 : ℝ)) (be := ((-1) : ℝ)) (p := (406/275 : ℝ)) (q := (153/100 : ℝ)) (by norm_num) (by norm_num) ?_).congr_uIoo (fun x _ => ?_)
    · intro x hx
      rw [uIcc_of_le (by norm_num)] at hx
      linarith [hx.1, hx.2]
    · show (5 * x)⁻¹ * log ((177/50 : ℝ) + ((-1) : ℝ) * x) = (5 * x)⁻¹ * log (177/50 - x)
      rw [show (177/50 : ℝ) + ((-1) : ℝ) * x = 177/50 - x by ring]
      try ring
  have i3 : IntervalIntegrable (fun t : ℝ => (-1) * ((5 * t)⁻¹ * log (177/50 - t))) volume (406/275 : ℝ) (153/100 : ℝ) :=
    (u3).const_mul ((-1))
  have u4 : IntervalIntegrable (fun t : ℝ => (5 * t)⁻¹ * log (57431/5000 - 353/100 * t)) volume (406/275 : ℝ) (153/100 : ℝ) := by
    refine (II_t (al := (57431/5000 : ℝ)) (be := ((-353/100) : ℝ)) (p := (406/275 : ℝ)) (q := (153/100 : ℝ)) (by norm_num) (by norm_num) ?_).congr_uIoo (fun x _ => ?_)
    · intro x hx
      rw [uIcc_of_le (by norm_num)] at hx
      linarith [hx.1, hx.2]
    · show (5 * x)⁻¹ * log ((57431/5000 : ℝ) + ((-353/100) : ℝ) * x) = (5 * x)⁻¹ * log (57431/5000 - 353/100 * x)
      rw [show (57431/5000 : ℝ) + ((-353/100) : ℝ) * x = 57431/5000 - 353/100 * x by ring]
      try ring
  have i4 : IntervalIntegrable (fun t : ℝ => (-1) * ((5 * t)⁻¹ * log (57431/5000 - 353/100 * t))) volume (406/275 : ℝ) (153/100 : ℝ) :=
    (u4).const_mul ((-1))
  have u5 : IntervalIntegrable (fun t : ℝ => (5 * t)⁻¹ * log (4086/625 - 61/25 * t)) volume (406/275 : ℝ) (153/100 : ℝ) := by
    refine (II_t (al := (4086/625 : ℝ)) (be := ((-61/25) : ℝ)) (p := (406/275 : ℝ)) (q := (153/100 : ℝ)) (by norm_num) (by norm_num) ?_).congr_uIoo (fun x _ => ?_)
    · intro x hx
      rw [uIcc_of_le (by norm_num)] at hx
      linarith [hx.1, hx.2]
    · show (5 * x)⁻¹ * log ((4086/625 : ℝ) + ((-61/25) : ℝ) * x) = (5 * x)⁻¹ * log (4086/625 - 61/25 * x)
      rw [show (4086/625 : ℝ) + ((-61/25) : ℝ) * x = 4086/625 - 61/25 * x by ring]
      try ring
  have i5 : IntervalIntegrable (fun t : ℝ => (-1) * ((5 * t)⁻¹ * log (4086/625 - 61/25 * t))) volume (406/275 : ℝ) (153/100 : ℝ) :=
    (u5).const_mul ((-1))
  have u6 : IntervalIntegrable (fun t : ℝ => (5 * t)⁻¹ * log (4313/500 - 29/10 * t)) volume (406/275 : ℝ) (153/100 : ℝ) := by
    refine (II_t (al := (4313/500 : ℝ)) (be := ((-29/10) : ℝ)) (p := (406/275 : ℝ)) (q := (153/100 : ℝ)) (by norm_num) (by norm_num) ?_).congr_uIoo (fun x _ => ?_)
    · intro x hx
      rw [uIcc_of_le (by norm_num)] at hx
      linarith [hx.1, hx.2]
    · show (5 * x)⁻¹ * log ((4313/500 : ℝ) + ((-29/10) : ℝ) * x) = (5 * x)⁻¹ * log (4313/500 - 29/10 * x)
      rw [show (4313/500 : ℝ) + ((-29/10) : ℝ) * x = 4313/500 - 29/10 * x by ring]
      try ring
  have i6 : IntervalIntegrable (fun t : ℝ => (-1) * ((5 * t)⁻¹ * log (4313/500 - 29/10 * t))) volume (406/275 : ℝ) (153/100 : ℝ) :=
    (u6).const_mul ((-1))
  have u7 : IntervalIntegrable (fun t : ℝ => (5 * t)⁻¹) volume (406/275 : ℝ) (153/100 : ℝ) := by
    refine (II_t_const (p := (406/275 : ℝ)) (q := (153/100 : ℝ)) (by norm_num) (by norm_num) (1:ℝ)).congr_uIoo (fun x _ => ?_)
    show (1:ℝ) * (5 * x)⁻¹ = (5 * x)⁻¹
    try ring
  have i7 : IntervalIntegrable (fun t : ℝ => ((((-1) * log (19/10)) + ((-1) * log (6/5)) + (3 * log (227/50)))) * (5 * t)⁻¹) volume (406/275 : ℝ) (153/100 : ℝ) :=
    (u7).const_mul ((((-1) * log (19/10)) + ((-1) * log (6/5)) + (3 * log (227/50))))
  have u8 : IntervalIntegrable (fun t : ℝ => (5 * (227/50 - t))⁻¹ * log (57431/5000 - 353/100 * t)) volume (406/275 : ℝ) (153/100 : ℝ) := by
    refine (II_s (al := (57431/5000 : ℝ)) (be := ((-353/100) : ℝ)) (p := (406/275 : ℝ)) (q := (153/100 : ℝ)) (by norm_num) (by norm_num) ?_).congr_uIoo (fun x _ => ?_)
    · intro x hx
      rw [uIcc_of_le (by norm_num)] at hx
      linarith [hx.1, hx.2]
    · show (5 * (227/50 - x))⁻¹ * log ((57431/5000 : ℝ) + ((-353/100) : ℝ) * x) = (5 * (227/50 - x))⁻¹ * log (57431/5000 - 353/100 * x)
      rw [show (57431/5000 : ℝ) + ((-353/100) : ℝ) * x = 57431/5000 - 353/100 * x by ring]
      try ring
  have i8 : IntervalIntegrable (fun t : ℝ => (-1) * ((5 * (227/50 - t))⁻¹ * log (57431/5000 - 353/100 * t))) volume (406/275 : ℝ) (153/100 : ℝ) :=
    (u8).const_mul ((-1))
  have u9 : IntervalIntegrable (fun t : ℝ => (5 * (227/50 - t))⁻¹ * log (4086/625 - 61/25 * t)) volume (406/275 : ℝ) (153/100 : ℝ) := by
    refine (II_s (al := (4086/625 : ℝ)) (be := ((-61/25) : ℝ)) (p := (406/275 : ℝ)) (q := (153/100 : ℝ)) (by norm_num) (by norm_num) ?_).congr_uIoo (fun x _ => ?_)
    · intro x hx
      rw [uIcc_of_le (by norm_num)] at hx
      linarith [hx.1, hx.2]
    · show (5 * (227/50 - x))⁻¹ * log ((4086/625 : ℝ) + ((-61/25) : ℝ) * x) = (5 * (227/50 - x))⁻¹ * log (4086/625 - 61/25 * x)
      rw [show (4086/625 : ℝ) + ((-61/25) : ℝ) * x = 4086/625 - 61/25 * x by ring]
      try ring
  have i9 : IntervalIntegrable (fun t : ℝ => (-1) * ((5 * (227/50 - t))⁻¹ * log (4086/625 - 61/25 * t))) volume (406/275 : ℝ) (153/100 : ℝ) :=
    (u9).const_mul ((-1))
  have u10 : IntervalIntegrable (fun t : ℝ => (5 * (227/50 - t))⁻¹ * log (4313/500 - 29/10 * t)) volume (406/275 : ℝ) (153/100 : ℝ) := by
    refine (II_s (al := (4313/500 : ℝ)) (be := ((-29/10) : ℝ)) (p := (406/275 : ℝ)) (q := (153/100 : ℝ)) (by norm_num) (by norm_num) ?_).congr_uIoo (fun x _ => ?_)
    · intro x hx
      rw [uIcc_of_le (by norm_num)] at hx
      linarith [hx.1, hx.2]
    · show (5 * (227/50 - x))⁻¹ * log ((4313/500 : ℝ) + ((-29/10) : ℝ) * x) = (5 * (227/50 - x))⁻¹ * log (4313/500 - 29/10 * x)
      rw [show (4313/500 : ℝ) + ((-29/10) : ℝ) * x = 4313/500 - 29/10 * x by ring]
      try ring
  have i10 : IntervalIntegrable (fun t : ℝ => (-1) * ((5 * (227/50 - t))⁻¹ * log (4313/500 - 29/10 * t))) volume (406/275 : ℝ) (153/100 : ℝ) :=
    (u10).const_mul ((-1))
  have u11 : IntervalIntegrable (fun t : ℝ => (5 * (227/50 - t))⁻¹) volume (406/275 : ℝ) (153/100 : ℝ) := by
    refine (II_s_const (p := (406/275 : ℝ)) (q := (153/100 : ℝ)) (by norm_num) (by norm_num) (1:ℝ)).congr_uIoo (fun x _ => ?_)
    show (1:ℝ) * (5 * (227/50 - x))⁻¹ = (5 * (227/50 - x))⁻¹
    try ring
  have i11 : IntervalIntegrable (fun t : ℝ => ((3 * log (227/50))) * (5 * (227/50 - t))⁻¹) volume (406/275 : ℝ) (153/100 : ℝ) :=
    (u11).const_mul ((3 * log (227/50)))
  have p2 := (i1).add i2
  have p3 := (p2).add i3
  have p4 := (p3).add i4
  have p5 := (p4).add i5
  have p6 := (p5).add i6
  have p7 := (p6).add i7
  have p8 := (p7).add i8
  have p9 := (p8).add i9
  have p10 := (p9).add i10
  have p11 := (p10).add i11
  have hsplit : (∫ t in (406/275 : ℝ)..(153/100 : ℝ), (2 * ((5 * t)⁻¹ * log (1 + t)) + (-1) * ((5 * t)⁻¹ * log (253/100 - t)) + (-1) * ((5 * t)⁻¹ * log (177/50 - t)) + (-1) * ((5 * t)⁻¹ * log (57431/5000 - 353/100 * t)) + (-1) * ((5 * t)⁻¹ * log (4086/625 - 61/25 * t)) + (-1) * ((5 * t)⁻¹ * log (4313/500 - 29/10 * t)) + (((-1) * log (19/10)) + ((-1) * log (6/5)) + (3 * log (227/50))) * ((5 * t)⁻¹) + (-1) * ((5 * (227/50 - t))⁻¹ * log (57431/5000 - 353/100 * t)) + (-1) * ((5 * (227/50 - t))⁻¹ * log (4086/625 - 61/25 * t)) + (-1) * ((5 * (227/50 - t))⁻¹ * log (4313/500 - 29/10 * t)) + (3 * log (227/50)) * ((5 * (227/50 - t))⁻¹))) = 2 * (∫ t in (406/275 : ℝ)..(153/100 : ℝ), (5 * t)⁻¹ * log (1 + t)) + (-1) * (∫ t in (406/275 : ℝ)..(153/100 : ℝ), (5 * t)⁻¹ * log (253/100 - t)) + (-1) * (∫ t in (406/275 : ℝ)..(153/100 : ℝ), (5 * t)⁻¹ * log (177/50 - t)) + (-1) * (∫ t in (406/275 : ℝ)..(153/100 : ℝ), (5 * t)⁻¹ * log (57431/5000 - 353/100 * t)) + (-1) * (∫ t in (406/275 : ℝ)..(153/100 : ℝ), (5 * t)⁻¹ * log (4086/625 - 61/25 * t)) + (-1) * (∫ t in (406/275 : ℝ)..(153/100 : ℝ), (5 * t)⁻¹ * log (4313/500 - 29/10 * t)) + (((-1) * log (19/10)) + ((-1) * log (6/5)) + (3 * log (227/50))) * (∫ t in (406/275 : ℝ)..(153/100 : ℝ), (5 * t)⁻¹) + (-1) * (∫ t in (406/275 : ℝ)..(153/100 : ℝ), (5 * (227/50 - t))⁻¹ * log (57431/5000 - 353/100 * t)) + (-1) * (∫ t in (406/275 : ℝ)..(153/100 : ℝ), (5 * (227/50 - t))⁻¹ * log (4086/625 - 61/25 * t)) + (-1) * (∫ t in (406/275 : ℝ)..(153/100 : ℝ), (5 * (227/50 - t))⁻¹ * log (4313/500 - 29/10 * t)) + (3 * log (227/50)) * (∫ t in (406/275 : ℝ)..(153/100 : ℝ), (5 * (227/50 - t))⁻¹) := by
    rw [intervalIntegral.integral_add p10 i11, intervalIntegral.integral_add p9 i10, intervalIntegral.integral_add p8 i9, intervalIntegral.integral_add p7 i8, intervalIntegral.integral_add p6 i7, intervalIntegral.integral_add p5 i6, intervalIntegral.integral_add p4 i5, intervalIntegral.integral_add p3 i4, intervalIntegral.integral_add p2 i3, intervalIntegral.integral_add i1 i2]
    rw [intervalIntegral.integral_const_mul (2) (fun t : ℝ => (5 * t)⁻¹ * log (1 + t))]
    rw [intervalIntegral.integral_const_mul ((-1)) (fun t : ℝ => (5 * t)⁻¹ * log (253/100 - t))]
    rw [intervalIntegral.integral_const_mul ((-1)) (fun t : ℝ => (5 * t)⁻¹ * log (177/50 - t))]
    rw [intervalIntegral.integral_const_mul ((-1)) (fun t : ℝ => (5 * t)⁻¹ * log (57431/5000 - 353/100 * t))]
    rw [intervalIntegral.integral_const_mul ((-1)) (fun t : ℝ => (5 * t)⁻¹ * log (4086/625 - 61/25 * t))]
    rw [intervalIntegral.integral_const_mul ((-1)) (fun t : ℝ => (5 * t)⁻¹ * log (4313/500 - 29/10 * t))]
    rw [intervalIntegral.integral_const_mul ((((-1) * log (19/10)) + ((-1) * log (6/5)) + (3 * log (227/50)))) (fun t : ℝ => (5 * t)⁻¹)]
    rw [intervalIntegral.integral_const_mul ((-1)) (fun t : ℝ => (5 * (227/50 - t))⁻¹ * log (57431/5000 - 353/100 * t))]
    rw [intervalIntegral.integral_const_mul ((-1)) (fun t : ℝ => (5 * (227/50 - t))⁻¹ * log (4086/625 - 61/25 * t))]
    rw [intervalIntegral.integral_const_mul ((-1)) (fun t : ℝ => (5 * (227/50 - t))⁻¹ * log (4313/500 - 29/10 * t))]
    rw [intervalIntegral.integral_const_mul ((3 * log (227/50))) (fun t : ℝ => (5 * (227/50 - t))⁻¹)]
  rw [hsplit]
  have b1 := in16_lo
  have b2 := in17_hi
  have b3 := in18_hi
  have b4 := in19_hi
  have b5 := in20_hi
  have b6 := in21_hi
  have b8 := in22_hi
  have b9 := in23_hi
  have b10 := in24_hi
  have gx7 : (74292111863868408939/20000000000000000000 : ℝ) ≤ (((-1) * log (19/10)) + ((-1) * log (6/5)) + (3 * log (227/50))) := by
    have c7_1 := (lg6).2
    have c7_2 := (lg29).2
    have c7_3 := (lg13).1
    linarith [c7_1, c7_2, c7_3]
  have gy7 : (((-1) * log (19/10)) + ((-1) * log (6/5)) + (3 * log (227/50))) ≤ (3714605593193420447/1000000000000000000 : ℝ) := by
    have d7_1 := (lg6).1
    have d7_2 := (lg29).1
    have d7_3 := (lg13).2
    linarith [d7_1, d7_2, d7_3]
  have gl7 : (3.714605593193 : ℝ) ≤ (((-1) * log (19/10)) + ((-1) * log (6/5)) + (3 * log (227/50))) := by linarith [gx7]
  have gh7 : (((-1) * log (19/10)) + ((-1) * log (6/5)) + (3 * log (227/50))) ≤ (3.714605593194 : ℝ) := by linarith [gy7]
  have gx11 : (453878103615976984917/100000000000000000000 : ℝ) ≤ (3 * log (227/50)) := by
    have c11_1 := (lg13).1
    linarith [c11_1]
  have gy11 : (3 * log (227/50)) ≤ (11346952590399424623/2500000000000000000 : ℝ) := by
    have d11_1 := (lg13).2
    linarith [d11_1]
  have gl11 : (4.538781036159 : ℝ) ≤ (3 * log (227/50)) := by linarith [gx11]
  have gh11 : (3 * log (227/50)) ≤ (4.538781036160 : ℝ) := by linarith [gy11]
  have hp7 : (74292111863868408939/20000000000000000000 : ℝ) * ((1/5) * (111517729591196083/3125000000000000000 : ℝ)) ≤ (((-1) * log (19/10)) + ((-1) * log (6/5)) + (3 * log (227/50))) * (∫ t in (406/275 : ℝ)..(153/100 : ℝ), (5 * t)⁻¹) := by
    rw [int_five_inv (a := (406/275 : ℝ)) (b := (153/100 : ℝ)) (by norm_num) (by norm_num)]
    have hc : log ((153/100 : ℝ) / (406/275 : ℝ)) = log (1683/1624) := by
      have hh : ((153/100 : ℝ) / (406/275 : ℝ)) = (1683/1624 : ℝ) := by norm_num
      rw [hh]
    rw [hc]
    have hL := (lg22)
    have hgp : (0:ℝ) ≤ (((-1) * log (19/10)) + ((-1) * log (6/5)) + (3 * log (227/50))) := by linarith [gl7]
    have hYL : (111517729591196083/3125000000000000000 : ℝ) ≤ log (1683/1624) := by linarith [hL.1]
    exact mul_le_mul (by linarith [gx7]) (by linarith [hL.1]) (by norm_num) hgp
  have hp11 : (453878103615976984917/100000000000000000000 : ℝ) * ((1/5) * (441562144979028397/25000000000000000000 : ℝ)) ≤ (3 * log (227/50)) * (∫ t in (406/275 : ℝ)..(153/100 : ℝ), (5 * (227/50 - t))⁻¹) := by
    rw [int_five_inv_shift (a := (406/275 : ℝ)) (b := (153/100 : ℝ)) (by norm_num) (by norm_num)]
    have hc : log ((227/50 - (406/275 : ℝ)) / (227/50 - (153/100 : ℝ))) = log (3370/3311) := by
      have hh : ((227/50 - (406/275 : ℝ)) / (227/50 - (153/100 : ℝ))) = (3370/3311 : ℝ) := by norm_num
      rw [hh]
    rw [hc]
    have hL := (lg28)
    have hgp : (0:ℝ) ≤ (3 * log (227/50)) := by linarith [gl11]
    have hYL : (441562144979028397/25000000000000000000 : ℝ) ≤ log (3370/3311) := by linarith [hL.1]
    exact mul_le_mul (by linarith [gx11]) (by linarith [hL.1]) (by norm_num) hgp
  have key : (0.004213169537 : ℝ) ≤ 2 * (0.006548176887 : ℝ) + -1 * (0.000189180539 : ℝ) + -1 * (0.005077630898 : ℝ) + -1 * (0.012999328176 : ℝ) + -1 * (0.007524709411 : ℝ) + -1 * (0.010355345602 : ℝ) + (3.714605593193 : ℝ) * ((1/5) * (111517729591196083/3125000000000000000 : ℝ)) + -1 * (0.006433485966 : ℝ) + -1 * (0.003723609558 : ℝ) + -1 * (0.005124765659 : ℝ) + (4.538781036159 : ℝ) * ((1/5) * (441562144979028397/25000000000000000000 : ℝ)) := by norm_num
  linarith [b1, b2, b3, b4, b5, b6, b8, b9, b10, hp7, hp11, key]

/-- `Xi2` on `]153/100, 8/5[` as an explicit combination of affine logarithms. -/
private theorem pl8_dec {t : ℝ} (h1 : (153/100 : ℝ) < t) (h2 : t < (8/5 : ℝ)) :
    Xi2 (tableParams ⟨0, by norm_num⟩) t =
      sigma0 t / (5 * t) * log (800000000 / 22972653) + 3 * ((5 * t)⁻¹ * log (1 + t)) + (-1) * ((5 * t)⁻¹ * log (177/50 - t)) + (-1) * ((5 * t)⁻¹ * log (57431/5000 - 353/100 * t)) + (-1) * ((5 * t)⁻¹ * log (4086/625 - 61/25 * t)) + (-1) * ((5 * t)⁻¹ * log (4313/500 - 29/10 * t)) + (((-1) * log (6/5)) + ((-1) * log (4807/1000)) + (3 * log (227/50))) * ((5 * t)⁻¹) + (-1) * ((5 * (227/50 - t))⁻¹ * log (57431/5000 - 353/100 * t)) + (-1) * ((5 * (227/50 - t))⁻¹ * log (4086/625 - 61/25 * t)) + (-1) * ((5 * (227/50 - t))⁻¹ * log (4313/500 - 29/10 * t)) + (3 * log (227/50)) * ((5 * (227/50 - t))⁻¹) := by
  have n_w0 : ¬ (((127/50 : ℝ)) ≤ t ∧ t ≤ (3 : ℝ)) := by
    intro hc
    linarith [hc.1, h2, (by norm_num : (8/5 : ℝ) < (127/50 : ℝ))]
  have n_w1 : ¬ (((3807/2900 : ℝ)) ≤ t ∧ t ≤ (153/100 : ℝ)) := by
    intro hc
    linarith [hc.2, h1]
  have n_w2 : ¬ (((2561/1525 : ℝ)) ≤ t ∧ t ≤ (127/50 : ℝ)) := by
    intro hc
    linarith [hc.1, h2, (by norm_num : (8/5 : ℝ) < (2561/1525 : ℝ))]
  have p_w3 : ((406/275 : ℝ)) ≤ t ∧ t ≤ (127/50 : ℝ) := by
    constructor
    · linarith [h1, (by norm_num : (406/275 : ℝ) ≤ (153/100 : ℝ))]
    · linarith [h2, (by norm_num : (8/5 : ℝ) ≤ (127/50 : ℝ))]
  have p_w4 : ((153/100 : ℝ)) ≤ t ∧ t ≤ (127/50 : ℝ) := by
    constructor
    · linarith
    · linarith [h2, (by norm_num : (8/5 : ℝ) ≤ (127/50 : ℝ))]
  have p_w5 : ((750008/538325 : ℝ)) ≤ t ∧ t ≤ (2561/1525 : ℝ) := by
    constructor
    · linarith [h1, (by norm_num : (750008/538325 : ℝ) ≤ (153/100 : ℝ))]
    · linarith [h2, (by norm_num : (8/5 : ℝ) ≤ (2561/1525 : ℝ))]
  have n_w6 : ¬ (((2561/1525 : ℝ)) ≤ t ∧ t ≤ (864189/511850 : ℝ)) := by
    intro hc
    linarith [hc.1, h2, (by norm_num : (8/5 : ℝ) < (2561/1525 : ℝ))]
  have p_w7 : ((2043/1450 : ℝ)) ≤ t ∧ t ≤ (864189/511850 : ℝ) := by
    constructor
    · linarith [h1, (by norm_num : (2043/1450 : ℝ) ≤ (153/100 : ℝ))]
    · linarith [h2, (by norm_num : (8/5 : ℝ) ≤ (864189/511850 : ℝ))]
  have n_w8 : ¬ (((864189/511850 : ℝ)) ≤ t ∧ t ≤ (127/50 : ℝ)) := by
    intro hc
    linarith [hc.1, h2, (by norm_num : (8/5 : ℝ) < (864189/511850 : ℝ))]
  have hlo : (1:ℝ) ≤ t := by
    linarith [(by norm_num : (1:ℝ) ≤ 153/100)]
  have hhi : t ≤ 11/5 := by
    linarith [h2, (by norm_num : (8/5 : ℝ) ≤ (11/5:ℝ))]
  simp only [Xi2, ind, alpha, tableParams]
  norm_num
  simp only [if_neg n_w0, if_neg n_w1, if_neg n_w2, if_pos p_w3, if_pos p_w4, if_pos p_w5, if_neg n_w6, if_pos p_w7, if_neg n_w8]
  rw [W5split hlo hhi, W6split hlo hhi, W7split hlo hhi, W9split hlo hhi]
  have hq0 : t ≠ 0 := by linarith [hlo]
  have hq1 : ((227:ℝ) - t * 50) ≠ 0 := by linarith [hhi]
  have hq2 : ((227:ℝ)/50 - t) ≠ 0 := by linarith [hhi]
  have hq3 : (1 - t / (227/50) : ℝ) ≠ 0 := by
    intro hh
    apply hq2
    field_simp at hh
    linarith
  try
    simp only [one_div]
    field_simp
    try ring
    try ring_nf
  try simp only [zero_div, zero_mul, add_zero, mul_zero]
  try ring_nf

/-- Lower bound for the window part of the kernel on `[153/100, 8/5]`. -/
private theorem pl8_win :
    (0.008225466120 : ℝ) ≤ ∫ t in (153/100 : ℝ)..(8/5 : ℝ),
      (tableKernel 0 t - log (800000000 / 22972653) * (sigma0 t / (5 * t))) := by
  have hpt : ∀ t ∈ Set.Ioo (153/100 : ℝ) (8/5 : ℝ),
      (tableKernel 0 t - log (800000000 / 22972653) * (sigma0 t / (5 * t))) = 3 * ((5 * t)⁻¹ * log (1 + t)) + (-1) * ((5 * t)⁻¹ * log (177/50 - t)) + (-1) * ((5 * t)⁻¹ * log (57431/5000 - 353/100 * t)) + (-1) * ((5 * t)⁻¹ * log (4086/625 - 61/25 * t)) + (-1) * ((5 * t)⁻¹ * log (4313/500 - 29/10 * t)) + (((-1) * log (6/5)) + ((-1) * log (4807/1000)) + (3 * log (227/50))) * ((5 * t)⁻¹) + (-1) * ((5 * (227/50 - t))⁻¹ * log (57431/5000 - 353/100 * t)) + (-1) * ((5 * (227/50 - t))⁻¹ * log (4086/625 - 61/25 * t)) + (-1) * ((5 * (227/50 - t))⁻¹ * log (4313/500 - 29/10 * t)) + (3 * log (227/50)) * ((5 * (227/50 - t))⁻¹) := by
    intro t ht
    rw [tableKernel_zero_eq, pl8_dec ht.1 ht.2]
    ring
  have hae : ∀ᵐ t ∂(volume : Measure ℝ), t ∈ Set.uIoc (153/100 : ℝ) (8/5 : ℝ) →
      (tableKernel 0 t - log (800000000 / 22972653) * (sigma0 t / (5 * t))) = 3 * ((5 * t)⁻¹ * log (1 + t)) + (-1) * ((5 * t)⁻¹ * log (177/50 - t)) + (-1) * ((5 * t)⁻¹ * log (57431/5000 - 353/100 * t)) + (-1) * ((5 * t)⁻¹ * log (4086/625 - 61/25 * t)) + (-1) * ((5 * t)⁻¹ * log (4313/500 - 29/10 * t)) + (((-1) * log (6/5)) + ((-1) * log (4807/1000)) + (3 * log (227/50))) * ((5 * t)⁻¹) + (-1) * ((5 * (227/50 - t))⁻¹ * log (57431/5000 - 353/100 * t)) + (-1) * ((5 * (227/50 - t))⁻¹ * log (4086/625 - 61/25 * t)) + (-1) * ((5 * (227/50 - t))⁻¹ * log (4313/500 - 29/10 * t)) + (3 * log (227/50)) * ((5 * (227/50 - t))⁻¹) := by
    have hne : ∀ᵐ t ∂(volume : Measure ℝ), t ≠ (8/5 : ℝ) := by
      rw [MeasureTheory.ae_iff]
      simp
    filter_upwards [hne] with t hneB hmem
    rw [Set.uIoc_of_le (by norm_num)] at hmem
    exact hpt t ⟨hmem.1, lt_of_le_of_ne hmem.2 hneB⟩
  rw [intervalIntegral.integral_congr_ae hae]
  have u1 : IntervalIntegrable (fun t : ℝ => (5 * t)⁻¹ * log (1 + t)) volume (153/100 : ℝ) (8/5 : ℝ) := by
    refine (II_t (al := (1 : ℝ)) (be := (1 : ℝ)) (p := (153/100 : ℝ)) (q := (8/5 : ℝ)) (by norm_num) (by norm_num) ?_).congr_uIoo (fun x _ => ?_)
    · intro x hx
      rw [uIcc_of_le (by norm_num)] at hx
      linarith [hx.1, hx.2]
    · show (5 * x)⁻¹ * log ((1 : ℝ) + (1 : ℝ) * x) = (5 * x)⁻¹ * log (1 + x)
      rw [show (1 : ℝ) + (1 : ℝ) * x = 1 + x by ring]
      try ring
  have i1 : IntervalIntegrable (fun t : ℝ => 3 * ((5 * t)⁻¹ * log (1 + t))) volume (153/100 : ℝ) (8/5 : ℝ) :=
    (u1).const_mul (3)
  have u2 : IntervalIntegrable (fun t : ℝ => (5 * t)⁻¹ * log (177/50 - t)) volume (153/100 : ℝ) (8/5 : ℝ) := by
    refine (II_t (al := (177/50 : ℝ)) (be := ((-1) : ℝ)) (p := (153/100 : ℝ)) (q := (8/5 : ℝ)) (by norm_num) (by norm_num) ?_).congr_uIoo (fun x _ => ?_)
    · intro x hx
      rw [uIcc_of_le (by norm_num)] at hx
      linarith [hx.1, hx.2]
    · show (5 * x)⁻¹ * log ((177/50 : ℝ) + ((-1) : ℝ) * x) = (5 * x)⁻¹ * log (177/50 - x)
      rw [show (177/50 : ℝ) + ((-1) : ℝ) * x = 177/50 - x by ring]
      try ring
  have i2 : IntervalIntegrable (fun t : ℝ => (-1) * ((5 * t)⁻¹ * log (177/50 - t))) volume (153/100 : ℝ) (8/5 : ℝ) :=
    (u2).const_mul ((-1))
  have u3 : IntervalIntegrable (fun t : ℝ => (5 * t)⁻¹ * log (57431/5000 - 353/100 * t)) volume (153/100 : ℝ) (8/5 : ℝ) := by
    refine (II_t (al := (57431/5000 : ℝ)) (be := ((-353/100) : ℝ)) (p := (153/100 : ℝ)) (q := (8/5 : ℝ)) (by norm_num) (by norm_num) ?_).congr_uIoo (fun x _ => ?_)
    · intro x hx
      rw [uIcc_of_le (by norm_num)] at hx
      linarith [hx.1, hx.2]
    · show (5 * x)⁻¹ * log ((57431/5000 : ℝ) + ((-353/100) : ℝ) * x) = (5 * x)⁻¹ * log (57431/5000 - 353/100 * x)
      rw [show (57431/5000 : ℝ) + ((-353/100) : ℝ) * x = 57431/5000 - 353/100 * x by ring]
      try ring
  have i3 : IntervalIntegrable (fun t : ℝ => (-1) * ((5 * t)⁻¹ * log (57431/5000 - 353/100 * t))) volume (153/100 : ℝ) (8/5 : ℝ) :=
    (u3).const_mul ((-1))
  have u4 : IntervalIntegrable (fun t : ℝ => (5 * t)⁻¹ * log (4086/625 - 61/25 * t)) volume (153/100 : ℝ) (8/5 : ℝ) := by
    refine (II_t (al := (4086/625 : ℝ)) (be := ((-61/25) : ℝ)) (p := (153/100 : ℝ)) (q := (8/5 : ℝ)) (by norm_num) (by norm_num) ?_).congr_uIoo (fun x _ => ?_)
    · intro x hx
      rw [uIcc_of_le (by norm_num)] at hx
      linarith [hx.1, hx.2]
    · show (5 * x)⁻¹ * log ((4086/625 : ℝ) + ((-61/25) : ℝ) * x) = (5 * x)⁻¹ * log (4086/625 - 61/25 * x)
      rw [show (4086/625 : ℝ) + ((-61/25) : ℝ) * x = 4086/625 - 61/25 * x by ring]
      try ring
  have i4 : IntervalIntegrable (fun t : ℝ => (-1) * ((5 * t)⁻¹ * log (4086/625 - 61/25 * t))) volume (153/100 : ℝ) (8/5 : ℝ) :=
    (u4).const_mul ((-1))
  have u5 : IntervalIntegrable (fun t : ℝ => (5 * t)⁻¹ * log (4313/500 - 29/10 * t)) volume (153/100 : ℝ) (8/5 : ℝ) := by
    refine (II_t (al := (4313/500 : ℝ)) (be := ((-29/10) : ℝ)) (p := (153/100 : ℝ)) (q := (8/5 : ℝ)) (by norm_num) (by norm_num) ?_).congr_uIoo (fun x _ => ?_)
    · intro x hx
      rw [uIcc_of_le (by norm_num)] at hx
      linarith [hx.1, hx.2]
    · show (5 * x)⁻¹ * log ((4313/500 : ℝ) + ((-29/10) : ℝ) * x) = (5 * x)⁻¹ * log (4313/500 - 29/10 * x)
      rw [show (4313/500 : ℝ) + ((-29/10) : ℝ) * x = 4313/500 - 29/10 * x by ring]
      try ring
  have i5 : IntervalIntegrable (fun t : ℝ => (-1) * ((5 * t)⁻¹ * log (4313/500 - 29/10 * t))) volume (153/100 : ℝ) (8/5 : ℝ) :=
    (u5).const_mul ((-1))
  have u6 : IntervalIntegrable (fun t : ℝ => (5 * t)⁻¹) volume (153/100 : ℝ) (8/5 : ℝ) := by
    refine (II_t_const (p := (153/100 : ℝ)) (q := (8/5 : ℝ)) (by norm_num) (by norm_num) (1:ℝ)).congr_uIoo (fun x _ => ?_)
    show (1:ℝ) * (5 * x)⁻¹ = (5 * x)⁻¹
    try ring
  have i6 : IntervalIntegrable (fun t : ℝ => ((((-1) * log (6/5)) + ((-1) * log (4807/1000)) + (3 * log (227/50)))) * (5 * t)⁻¹) volume (153/100 : ℝ) (8/5 : ℝ) :=
    (u6).const_mul ((((-1) * log (6/5)) + ((-1) * log (4807/1000)) + (3 * log (227/50))))
  have u7 : IntervalIntegrable (fun t : ℝ => (5 * (227/50 - t))⁻¹ * log (57431/5000 - 353/100 * t)) volume (153/100 : ℝ) (8/5 : ℝ) := by
    refine (II_s (al := (57431/5000 : ℝ)) (be := ((-353/100) : ℝ)) (p := (153/100 : ℝ)) (q := (8/5 : ℝ)) (by norm_num) (by norm_num) ?_).congr_uIoo (fun x _ => ?_)
    · intro x hx
      rw [uIcc_of_le (by norm_num)] at hx
      linarith [hx.1, hx.2]
    · show (5 * (227/50 - x))⁻¹ * log ((57431/5000 : ℝ) + ((-353/100) : ℝ) * x) = (5 * (227/50 - x))⁻¹ * log (57431/5000 - 353/100 * x)
      rw [show (57431/5000 : ℝ) + ((-353/100) : ℝ) * x = 57431/5000 - 353/100 * x by ring]
      try ring
  have i7 : IntervalIntegrable (fun t : ℝ => (-1) * ((5 * (227/50 - t))⁻¹ * log (57431/5000 - 353/100 * t))) volume (153/100 : ℝ) (8/5 : ℝ) :=
    (u7).const_mul ((-1))
  have u8 : IntervalIntegrable (fun t : ℝ => (5 * (227/50 - t))⁻¹ * log (4086/625 - 61/25 * t)) volume (153/100 : ℝ) (8/5 : ℝ) := by
    refine (II_s (al := (4086/625 : ℝ)) (be := ((-61/25) : ℝ)) (p := (153/100 : ℝ)) (q := (8/5 : ℝ)) (by norm_num) (by norm_num) ?_).congr_uIoo (fun x _ => ?_)
    · intro x hx
      rw [uIcc_of_le (by norm_num)] at hx
      linarith [hx.1, hx.2]
    · show (5 * (227/50 - x))⁻¹ * log ((4086/625 : ℝ) + ((-61/25) : ℝ) * x) = (5 * (227/50 - x))⁻¹ * log (4086/625 - 61/25 * x)
      rw [show (4086/625 : ℝ) + ((-61/25) : ℝ) * x = 4086/625 - 61/25 * x by ring]
      try ring
  have i8 : IntervalIntegrable (fun t : ℝ => (-1) * ((5 * (227/50 - t))⁻¹ * log (4086/625 - 61/25 * t))) volume (153/100 : ℝ) (8/5 : ℝ) :=
    (u8).const_mul ((-1))
  have u9 : IntervalIntegrable (fun t : ℝ => (5 * (227/50 - t))⁻¹ * log (4313/500 - 29/10 * t)) volume (153/100 : ℝ) (8/5 : ℝ) := by
    refine (II_s (al := (4313/500 : ℝ)) (be := ((-29/10) : ℝ)) (p := (153/100 : ℝ)) (q := (8/5 : ℝ)) (by norm_num) (by norm_num) ?_).congr_uIoo (fun x _ => ?_)
    · intro x hx
      rw [uIcc_of_le (by norm_num)] at hx
      linarith [hx.1, hx.2]
    · show (5 * (227/50 - x))⁻¹ * log ((4313/500 : ℝ) + ((-29/10) : ℝ) * x) = (5 * (227/50 - x))⁻¹ * log (4313/500 - 29/10 * x)
      rw [show (4313/500 : ℝ) + ((-29/10) : ℝ) * x = 4313/500 - 29/10 * x by ring]
      try ring
  have i9 : IntervalIntegrable (fun t : ℝ => (-1) * ((5 * (227/50 - t))⁻¹ * log (4313/500 - 29/10 * t))) volume (153/100 : ℝ) (8/5 : ℝ) :=
    (u9).const_mul ((-1))
  have u10 : IntervalIntegrable (fun t : ℝ => (5 * (227/50 - t))⁻¹) volume (153/100 : ℝ) (8/5 : ℝ) := by
    refine (II_s_const (p := (153/100 : ℝ)) (q := (8/5 : ℝ)) (by norm_num) (by norm_num) (1:ℝ)).congr_uIoo (fun x _ => ?_)
    show (1:ℝ) * (5 * (227/50 - x))⁻¹ = (5 * (227/50 - x))⁻¹
    try ring
  have i10 : IntervalIntegrable (fun t : ℝ => ((3 * log (227/50))) * (5 * (227/50 - t))⁻¹) volume (153/100 : ℝ) (8/5 : ℝ) :=
    (u10).const_mul ((3 * log (227/50)))
  have p2 := (i1).add i2
  have p3 := (p2).add i3
  have p4 := (p3).add i4
  have p5 := (p4).add i5
  have p6 := (p5).add i6
  have p7 := (p6).add i7
  have p8 := (p7).add i8
  have p9 := (p8).add i9
  have p10 := (p9).add i10
  have hsplit : (∫ t in (153/100 : ℝ)..(8/5 : ℝ), (3 * ((5 * t)⁻¹ * log (1 + t)) + (-1) * ((5 * t)⁻¹ * log (177/50 - t)) + (-1) * ((5 * t)⁻¹ * log (57431/5000 - 353/100 * t)) + (-1) * ((5 * t)⁻¹ * log (4086/625 - 61/25 * t)) + (-1) * ((5 * t)⁻¹ * log (4313/500 - 29/10 * t)) + (((-1) * log (6/5)) + ((-1) * log (4807/1000)) + (3 * log (227/50))) * ((5 * t)⁻¹) + (-1) * ((5 * (227/50 - t))⁻¹ * log (57431/5000 - 353/100 * t)) + (-1) * ((5 * (227/50 - t))⁻¹ * log (4086/625 - 61/25 * t)) + (-1) * ((5 * (227/50 - t))⁻¹ * log (4313/500 - 29/10 * t)) + (3 * log (227/50)) * ((5 * (227/50 - t))⁻¹))) = 3 * (∫ t in (153/100 : ℝ)..(8/5 : ℝ), (5 * t)⁻¹ * log (1 + t)) + (-1) * (∫ t in (153/100 : ℝ)..(8/5 : ℝ), (5 * t)⁻¹ * log (177/50 - t)) + (-1) * (∫ t in (153/100 : ℝ)..(8/5 : ℝ), (5 * t)⁻¹ * log (57431/5000 - 353/100 * t)) + (-1) * (∫ t in (153/100 : ℝ)..(8/5 : ℝ), (5 * t)⁻¹ * log (4086/625 - 61/25 * t)) + (-1) * (∫ t in (153/100 : ℝ)..(8/5 : ℝ), (5 * t)⁻¹ * log (4313/500 - 29/10 * t)) + (((-1) * log (6/5)) + ((-1) * log (4807/1000)) + (3 * log (227/50))) * (∫ t in (153/100 : ℝ)..(8/5 : ℝ), (5 * t)⁻¹) + (-1) * (∫ t in (153/100 : ℝ)..(8/5 : ℝ), (5 * (227/50 - t))⁻¹ * log (57431/5000 - 353/100 * t)) + (-1) * (∫ t in (153/100 : ℝ)..(8/5 : ℝ), (5 * (227/50 - t))⁻¹ * log (4086/625 - 61/25 * t)) + (-1) * (∫ t in (153/100 : ℝ)..(8/5 : ℝ), (5 * (227/50 - t))⁻¹ * log (4313/500 - 29/10 * t)) + (3 * log (227/50)) * (∫ t in (153/100 : ℝ)..(8/5 : ℝ), (5 * (227/50 - t))⁻¹) := by
    rw [intervalIntegral.integral_add p9 i10, intervalIntegral.integral_add p8 i9, intervalIntegral.integral_add p7 i8, intervalIntegral.integral_add p6 i7, intervalIntegral.integral_add p5 i6, intervalIntegral.integral_add p4 i5, intervalIntegral.integral_add p3 i4, intervalIntegral.integral_add p2 i3, intervalIntegral.integral_add i1 i2]
    rw [intervalIntegral.integral_const_mul (3) (fun t : ℝ => (5 * t)⁻¹ * log (1 + t))]
    rw [intervalIntegral.integral_const_mul ((-1)) (fun t : ℝ => (5 * t)⁻¹ * log (177/50 - t))]
    rw [intervalIntegral.integral_const_mul ((-1)) (fun t : ℝ => (5 * t)⁻¹ * log (57431/5000 - 353/100 * t))]
    rw [intervalIntegral.integral_const_mul ((-1)) (fun t : ℝ => (5 * t)⁻¹ * log (4086/625 - 61/25 * t))]
    rw [intervalIntegral.integral_const_mul ((-1)) (fun t : ℝ => (5 * t)⁻¹ * log (4313/500 - 29/10 * t))]
    rw [intervalIntegral.integral_const_mul ((((-1) * log (6/5)) + ((-1) * log (4807/1000)) + (3 * log (227/50)))) (fun t : ℝ => (5 * t)⁻¹)]
    rw [intervalIntegral.integral_const_mul ((-1)) (fun t : ℝ => (5 * (227/50 - t))⁻¹ * log (57431/5000 - 353/100 * t))]
    rw [intervalIntegral.integral_const_mul ((-1)) (fun t : ℝ => (5 * (227/50 - t))⁻¹ * log (4086/625 - 61/25 * t))]
    rw [intervalIntegral.integral_const_mul ((-1)) (fun t : ℝ => (5 * (227/50 - t))⁻¹ * log (4313/500 - 29/10 * t))]
    rw [intervalIntegral.integral_const_mul ((3 * log (227/50))) (fun t : ℝ => (5 * (227/50 - t))⁻¹)]
  rw [hsplit]
  have b1 := in25_lo
  have b2 := in26_hi
  have b3 := in27_hi
  have b4 := in28_hi
  have b5 := in29_hi
  have b7 := in30_hi
  have b8 := in31_hi
  have b9 := in32_hi
  have gx6 : (69659657261349789503/25000000000000000000 : ℝ) ≤ (((-1) * log (6/5)) + ((-1) * log (4807/1000)) + (3 * log (227/50))) := by
    have c6_1 := (lg29).2
    have c6_2 := (lg37).2
    have c6_3 := (lg13).1
    linarith [c6_1, c6_2, c6_3]
  have gy6 : (((-1) * log (6/5)) + ((-1) * log (4807/1000)) + (3 * log (227/50))) ≤ (278638629045399158017/100000000000000000000 : ℝ) := by
    have d6_1 := (lg29).1
    have d6_2 := (lg37).1
    have d6_3 := (lg13).2
    linarith [d6_1, d6_2, d6_3]
  have gl6 : (2.786386290453 : ℝ) ≤ (((-1) * log (6/5)) + ((-1) * log (4807/1000)) + (3 * log (227/50))) := by linarith [gx6]
  have gh6 : (((-1) * log (6/5)) + ((-1) * log (4807/1000)) + (3 * log (227/50))) ≤ (2.786386290454 : ℝ) := by linarith [gy6]
  have gx10 : (453878103615976984917/100000000000000000000 : ℝ) ≤ (3 * log (227/50)) := by
    have c10_1 := (lg13).1
    linarith [c10_1]
  have gy10 : (3 * log (227/50)) ≤ (11346952590399424623/2500000000000000000 : ℝ) := by
    have d10_1 := (lg13).2
    linarith [d10_1]
  have gl10 : (4.538781036159 : ℝ) ≤ (3 * log (227/50)) := by linarith [gx10]
  have gh10 : (3 * log (227/50)) ≤ (4.538781036160 : ℝ) := by linarith [gy10]
  have hp6 : (69659657261349789503/25000000000000000000 : ℝ) * ((1/5) * (559198673017393233/12500000000000000000 : ℝ)) ≤ (((-1) * log (6/5)) + ((-1) * log (4807/1000)) + (3 * log (227/50))) * (∫ t in (153/100 : ℝ)..(8/5 : ℝ), (5 * t)⁻¹) := by
    rw [int_five_inv (a := (153/100 : ℝ)) (b := (8/5 : ℝ)) (by norm_num) (by norm_num)]
    have hc : log ((8/5 : ℝ) / (153/100 : ℝ)) = log (160/153) := by
      have hh : ((8/5 : ℝ) / (153/100 : ℝ)) = (160/153 : ℝ) := by norm_num
      rw [hh]
    rw [hc]
    have hL := (lg31)
    have hgp : (0:ℝ) ≤ (((-1) * log (6/5)) + ((-1) * log (4807/1000)) + (3 * log (227/50))) := by linarith [gl6]
    have hYL : (559198673017393233/12500000000000000000 : ℝ) ≤ log (160/153) := by linarith [hL.1]
    exact mul_le_mul (by linarith [gx6]) (by linarith [hL.1]) (by norm_num) hgp
  have hp10 : (453878103615976984917/100000000000000000000 : ℝ) * ((1/5) * (470609948203882351/20000000000000000000 : ℝ)) ≤ (3 * log (227/50)) * (∫ t in (153/100 : ℝ)..(8/5 : ℝ), (5 * (227/50 - t))⁻¹) := by
    rw [int_five_inv_shift (a := (153/100 : ℝ)) (b := (8/5 : ℝ)) (by norm_num) (by norm_num)]
    have hc : log ((227/50 - (153/100 : ℝ)) / (227/50 - (8/5 : ℝ))) = log (43/42) := by
      have hh : ((227/50 - (153/100 : ℝ)) / (227/50 - (8/5 : ℝ))) = (43/42 : ℝ) := by norm_num
      rw [hh]
    rw [hc]
    have hL := (lg36)
    have hgp : (0:ℝ) ≤ (3 * log (227/50)) := by linarith [gl10]
    have hYL : (470609948203882351/20000000000000000000 : ℝ) ≤ log (43/42) := by linarith [hL.1]
    exact mul_le_mul (by linarith [gx10]) (by linarith [hL.1]) (by norm_num) hgp
  have key : (0.008225466120 : ℝ) ≤ 3 * (0.008426682922 : ℝ) + -1 * (0.006089880942 : ℝ) + -1 * (0.015974713387 : ℝ) + -1 * (0.008950166220 : ℝ) + -1 * (0.012597769930 : ℝ) + (2.786386290453 : ℝ) * ((1/5) * (559198673017393233/12500000000000000000 : ℝ)) + -1 * (0.008401381464 : ℝ) + -1 * (0.004705988862 : ℝ) + -1 * (0.006624933182 : ℝ) + (4.538781036159 : ℝ) * ((1/5) * (470609948203882351/20000000000000000000 : ℝ)) := by norm_num
  linarith [b1, b2, b3, b4, b5, b7, b8, b9, hp6, hp10, key]

/-! ## The left panel `[1, 8/5]` -/

/-- The half panel bound. -/
private theorem panel_left : (19081379911/1000000000000 : ℝ) ≤ ∫ t in (1 : ℝ)..(8/5 : ℝ), tableKernel 0 t := by
  have hD1 : IntervalIntegrable (fun t : ℝ => (tableKernel 0 t - log (800000000 / 22972653) * (sigma0 t / (5 * t)))) volume (1 : ℝ) (8/5 : ℝ) :=
    diff_integrable_piece (by norm_num) (by norm_num) (by norm_num)
  have d1 : (∫ t in (1 : ℝ)..(8/5 : ℝ), (tableKernel 0 t - log (800000000 / 22972653) * (sigma0 t / (5 * t)))) = (∫ t in (1 : ℝ)..(9607/8700 : ℝ), (tableKernel 0 t - log (800000000 / 22972653) * (sigma0 t / (5 * t)))) + (∫ t in (9607/8700 : ℝ)..(8/5 : ℝ), (tableKernel 0 t - log (800000000 / 22972653) * (sigma0 t / (5 * t)))) := by
    exact (intervalIntegral.integral_add_adjacent_intervals
      (diff_integrable_piece (by norm_num) (by norm_num) (by norm_num))
      (diff_integrable_piece (by norm_num) (by norm_num) (by norm_num))).symm
  have d2 : (∫ t in (9607/8700 : ℝ)..(8/5 : ℝ), (tableKernel 0 t - log (800000000 / 22972653) * (sigma0 t / (5 * t)))) = (∫ t in (9607/8700 : ℝ)..(5257/4350 : ℝ), (tableKernel 0 t - log (800000000 / 22972653) * (sigma0 t / (5 * t)))) + (∫ t in (5257/4350 : ℝ)..(8/5 : ℝ), (tableKernel 0 t - log (800000000 / 22972653) * (sigma0 t / (5 * t)))) := by
    exact (intervalIntegral.integral_add_adjacent_intervals
      (diff_integrable_piece (by norm_num) (by norm_num) (by norm_num))
      (diff_integrable_piece (by norm_num) (by norm_num) (by norm_num))).symm
  have d3 : (∫ t in (5257/4350 : ℝ)..(8/5 : ℝ), (tableKernel 0 t - log (800000000 / 22972653) * (sigma0 t / (5 * t)))) = (∫ t in (5257/4350 : ℝ)..(3807/2900 : ℝ), (tableKernel 0 t - log (800000000 / 22972653) * (sigma0 t / (5 * t)))) + (∫ t in (3807/2900 : ℝ)..(8/5 : ℝ), (tableKernel 0 t - log (800000000 / 22972653) * (sigma0 t / (5 * t)))) := by
    exact (intervalIntegral.integral_add_adjacent_intervals
      (diff_integrable_piece (by norm_num) (by norm_num) (by norm_num))
      (diff_integrable_piece (by norm_num) (by norm_num) (by norm_num))).symm
  have d4 : (∫ t in (3807/2900 : ℝ)..(8/5 : ℝ), (tableKernel 0 t - log (800000000 / 22972653) * (sigma0 t / (5 * t)))) = (∫ t in (3807/2900 : ℝ)..(750008/538325 : ℝ), (tableKernel 0 t - log (800000000 / 22972653) * (sigma0 t / (5 * t)))) + (∫ t in (750008/538325 : ℝ)..(8/5 : ℝ), (tableKernel 0 t - log (800000000 / 22972653) * (sigma0 t / (5 * t)))) := by
    exact (intervalIntegral.integral_add_adjacent_intervals
      (diff_integrable_piece (by norm_num) (by norm_num) (by norm_num))
      (diff_integrable_piece (by norm_num) (by norm_num) (by norm_num))).symm
  have d5 : (∫ t in (750008/538325 : ℝ)..(8/5 : ℝ), (tableKernel 0 t - log (800000000 / 22972653) * (sigma0 t / (5 * t)))) = (∫ t in (750008/538325 : ℝ)..(2043/1450 : ℝ), (tableKernel 0 t - log (800000000 / 22972653) * (sigma0 t / (5 * t)))) + (∫ t in (2043/1450 : ℝ)..(8/5 : ℝ), (tableKernel 0 t - log (800000000 / 22972653) * (sigma0 t / (5 * t)))) := by
    exact (intervalIntegral.integral_add_adjacent_intervals
      (diff_integrable_piece (by norm_num) (by norm_num) (by norm_num))
      (diff_integrable_piece (by norm_num) (by norm_num) (by norm_num))).symm
  have d6 : (∫ t in (2043/1450 : ℝ)..(8/5 : ℝ), (tableKernel 0 t - log (800000000 / 22972653) * (sigma0 t / (5 * t)))) = (∫ t in (2043/1450 : ℝ)..(406/275 : ℝ), (tableKernel 0 t - log (800000000 / 22972653) * (sigma0 t / (5 * t)))) + (∫ t in (406/275 : ℝ)..(8/5 : ℝ), (tableKernel 0 t - log (800000000 / 22972653) * (sigma0 t / (5 * t)))) := by
    exact (intervalIntegral.integral_add_adjacent_intervals
      (diff_integrable_piece (by norm_num) (by norm_num) (by norm_num))
      (diff_integrable_piece (by norm_num) (by norm_num) (by norm_num))).symm
  have d7 : (∫ t in (406/275 : ℝ)..(8/5 : ℝ), (tableKernel 0 t - log (800000000 / 22972653) * (sigma0 t / (5 * t)))) = (∫ t in (406/275 : ℝ)..(153/100 : ℝ), (tableKernel 0 t - log (800000000 / 22972653) * (sigma0 t / (5 * t)))) + (∫ t in (153/100 : ℝ)..(8/5 : ℝ), (tableKernel 0 t - log (800000000 / 22972653) * (sigma0 t / (5 * t)))) := by
    exact (intervalIntegral.integral_add_adjacent_intervals
      (diff_integrable_piece (by norm_num) (by norm_num) (by norm_num))
      (diff_integrable_piece (by norm_num) (by norm_num) (by norm_num))).symm
  have b1 := pl1_win
  have b2 := pl2_win
  have b3 := pl3_win
  have b4 := pl4_win
  have b5 := pl5_win
  have b6 := pl6_win
  have b7 := pl7_win
  have b8 := pl8_win
  have hDsum : ((0.000000000000 : ℝ) + (0.000000000000 : ℝ) + (0.000000000000 : ℝ) + (0.000600804903 : ℝ) + (0.000287188230 : ℝ) + (0.002766916803 : ℝ) + (0.004213169537 : ℝ) + (0.008225466120 : ℝ)) ≤ ∫ t in (1 : ℝ)..(8/5 : ℝ), (tableKernel 0 t - log (800000000 / 22972653) * (sigma0 t / (5 * t))) := by
    linarith [d1, d2, d3, d4, d5, d6, d7, b1, b2, b3, b4, b5, b6, b7, b8]
  have hsub : (∫ t in (1 : ℝ)..(8/5 : ℝ), (tableKernel 0 t - log (800000000 / 22972653) * (sigma0 t / (5 * t)))) = (∫ t in (1 : ℝ)..(8/5 : ℝ), tableKernel 0 t) - log (800000000 / 22972653) * (∫ t in (1 : ℝ)..(8/5 : ℝ), sigma0 t / (5 * t)) := by
    rw [intervalIntegral.integral_sub (tb0_integrable_piece (by norm_num) (by norm_num) (by norm_num)) ((int_sigma0_div_five (p := (1 : ℝ)) (q := (8/5 : ℝ)) (by norm_num) (by norm_num) (by norm_num)).const_mul (log (800000000 / 22972653))), intervalIntegral.integral_const_mul]
  have hfive : (∫ t in (1 : ℝ)..(8/5 : ℝ), sigma0 t / (5 * t)) = (2/5) * (∫ t in (1 : ℝ)..(8/5 : ℝ), sigma0 t / (2 * t)) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr (fun t ht => ?_)
    rw [Set.uIcc_of_le (by norm_num)] at ht
    have ht0 : t ≠ 0 := by linarith [ht.1]
    field_simp
  have etot : (∫ t in (1 : ℝ)..(8/5 : ℝ), tableKernel 0 t) = (∫ t in (1 : ℝ)..(8/5 : ℝ), (tableKernel 0 t - log (800000000 / 22972653) * (sigma0 t / (5 * t)))) + log (800000000 / 22972653) * (2/5) * (∫ t in (1 : ℝ)..(8/5 : ℝ), sigma0 t / (2 * t)) := by
    rw [hfive] at hsub
    linarith [hsub]
  have hs : (0.0021039266 : ℝ) ≤ ∫ t in (1 : ℝ)..(8/5 : ℝ), sigma0 t / (2 * t) := LeanLab.ChenDoubleSieve.Feed1122_Burst9Matrix_entry_5_0_p2_left.leaf_sigma_left
  have hs0 : (0:ℝ) ≤ (0.0021039266 : ℝ) := by norm_num
  have hT := lg72.1
  have hT0 : (0:ℝ) ≤ (3.55030721916008248932 : ℝ) := by norm_num
  have hX0 : (0:ℝ) ≤ (2/5) * (0.0021039266 : ℝ) := by norm_num
  have hp : (3.55030721916008248932 : ℝ) * (2/5) * (0.0021039266 : ℝ) ≤ log (800000000 / 22972653) * (2/5) * (∫ t in (1 : ℝ)..(8/5 : ℝ), sigma0 t / (2 * t)) := by
    have h1 : (3.55030721916008248932 : ℝ) * (2/5) ≤ log (800000000 / 22972653) * (2/5) := mul_le_mul_of_nonneg_right hT (by norm_num)
    have h1p : (0:ℝ) ≤ log (800000000 / 22972653) * (2/5) := by nlinarith [hT, hT0]
    exact mul_le_mul h1 hs (by norm_num) h1p
  have key : (19081379911/1000000000000 : ℝ) ≤ ((0.000000000000 : ℝ) + (0.000000000000 : ℝ) + (0.000000000000 : ℝ) + (0.000600804903 : ℝ) + (0.000287188230 : ℝ) + (0.002766916803 : ℝ) + (0.004213169537 : ℝ) + (0.008225466120 : ℝ)) + (3.55030721916008248932 : ℝ) * (2/5) * (0.0021039266 : ℝ) := by norm_num
  linarith [hDsum, etot, hp, key]

/-- `Xi2` on `]8/5, 2561/1525[` as an explicit combination of affine logarithms. -/
private theorem pr1_dec {t : ℝ} (h1 : (8/5 : ℝ) < t) (h2 : t < (2561/1525 : ℝ)) :
    Xi2 (tableParams ⟨0, by norm_num⟩) t =
      sigma0 t / (5 * t) * log (800000000 / 22972653) + 3 * ((5 * t)⁻¹ * log (1 + t)) + (-1) * ((5 * t)⁻¹ * log (177/50 - t)) + (-1) * ((5 * t)⁻¹ * log (57431/5000 - 353/100 * t)) + (-1) * ((5 * t)⁻¹ * log (4086/625 - 61/25 * t)) + (-1) * ((5 * t)⁻¹ * log (4313/500 - 29/10 * t)) + (((-1) * log (6/5)) + ((-1) * log (4807/1000)) + (3 * log (227/50))) * ((5 * t)⁻¹) + (-1) * ((5 * (227/50 - t))⁻¹ * log (57431/5000 - 353/100 * t)) + (-1) * ((5 * (227/50 - t))⁻¹ * log (4086/625 - 61/25 * t)) + (-1) * ((5 * (227/50 - t))⁻¹ * log (4313/500 - 29/10 * t)) + (3 * log (227/50)) * ((5 * (227/50 - t))⁻¹) := by
  have n_w0 : ¬ (((127/50 : ℝ)) ≤ t ∧ t ≤ (3 : ℝ)) := by
    intro hc
    linarith [hc.1, h2, (by norm_num : (2561/1525 : ℝ) < (127/50 : ℝ))]
  have n_w1 : ¬ (((3807/2900 : ℝ)) ≤ t ∧ t ≤ (153/100 : ℝ)) := by
    intro hc
    linarith [hc.2, h1, (by norm_num : (153/100 : ℝ) < (8/5 : ℝ))]
  have n_w2 : ¬ (((2561/1525 : ℝ)) ≤ t ∧ t ≤ (127/50 : ℝ)) := by
    intro hc
    linarith [hc.1, h2]
  have p_w3 : ((406/275 : ℝ)) ≤ t ∧ t ≤ (127/50 : ℝ) := by
    constructor
    · linarith [h1, (by norm_num : (406/275 : ℝ) ≤ (8/5 : ℝ))]
    · linarith [h2, (by norm_num : (2561/1525 : ℝ) ≤ (127/50 : ℝ))]
  have p_w4 : ((153/100 : ℝ)) ≤ t ∧ t ≤ (127/50 : ℝ) := by
    constructor
    · linarith [h1, (by norm_num : (153/100 : ℝ) ≤ (8/5 : ℝ))]
    · linarith [h2, (by norm_num : (2561/1525 : ℝ) ≤ (127/50 : ℝ))]
  have p_w5 : ((750008/538325 : ℝ)) ≤ t ∧ t ≤ (2561/1525 : ℝ) := by
    constructor
    · linarith [h1, (by norm_num : (750008/538325 : ℝ) ≤ (8/5 : ℝ))]
    · linarith
  have n_w6 : ¬ (((2561/1525 : ℝ)) ≤ t ∧ t ≤ (864189/511850 : ℝ)) := by
    intro hc
    linarith [hc.1, h2]
  have p_w7 : ((2043/1450 : ℝ)) ≤ t ∧ t ≤ (864189/511850 : ℝ) := by
    constructor
    · linarith [h1, (by norm_num : (2043/1450 : ℝ) ≤ (8/5 : ℝ))]
    · linarith [h2, (by norm_num : (2561/1525 : ℝ) ≤ (864189/511850 : ℝ))]
  have n_w8 : ¬ (((864189/511850 : ℝ)) ≤ t ∧ t ≤ (127/50 : ℝ)) := by
    intro hc
    linarith [hc.1, h2, (by norm_num : (2561/1525 : ℝ) < (864189/511850 : ℝ))]
  have hlo : (1:ℝ) ≤ t := by
    linarith [(by norm_num : (1:ℝ) ≤ 8/5)]
  have hhi : t ≤ 11/5 := by
    linarith [h2, (by norm_num : (2561/1525 : ℝ) ≤ (11/5:ℝ))]
  simp only [Xi2, ind, alpha, tableParams]
  norm_num
  simp only [if_neg n_w0, if_neg n_w1, if_neg n_w2, if_pos p_w3, if_pos p_w4, if_pos p_w5, if_neg n_w6, if_pos p_w7, if_neg n_w8]
  rw [W5split hlo hhi, W6split hlo hhi, W7split hlo hhi, W9split hlo hhi]
  have hq0 : t ≠ 0 := by linarith [hlo]
  have hq1 : ((227:ℝ) - t * 50) ≠ 0 := by linarith [hhi]
  have hq2 : ((227:ℝ)/50 - t) ≠ 0 := by linarith [hhi]
  have hq3 : (1 - t / (227/50) : ℝ) ≠ 0 := by
    intro hh
    apply hq2
    field_simp at hh
    linarith
  try
    simp only [one_div]
    field_simp
    try ring
    try ring_nf
  try simp only [zero_div, zero_mul, add_zero, mul_zero]
  try ring_nf

/-- Lower bound for the window part of the kernel on `[8/5, 2561/1525]`. -/
private theorem pr1_win :
    (0.012798298858 : ℝ) ≤ ∫ t in (8/5 : ℝ)..(2561/1525 : ℝ),
      (tableKernel 0 t - log (800000000 / 22972653) * (sigma0 t / (5 * t))) := by
  have hpt : ∀ t ∈ Set.Ioo (8/5 : ℝ) (2561/1525 : ℝ),
      (tableKernel 0 t - log (800000000 / 22972653) * (sigma0 t / (5 * t))) = 3 * ((5 * t)⁻¹ * log (1 + t)) + (-1) * ((5 * t)⁻¹ * log (177/50 - t)) + (-1) * ((5 * t)⁻¹ * log (57431/5000 - 353/100 * t)) + (-1) * ((5 * t)⁻¹ * log (4086/625 - 61/25 * t)) + (-1) * ((5 * t)⁻¹ * log (4313/500 - 29/10 * t)) + (((-1) * log (6/5)) + ((-1) * log (4807/1000)) + (3 * log (227/50))) * ((5 * t)⁻¹) + (-1) * ((5 * (227/50 - t))⁻¹ * log (57431/5000 - 353/100 * t)) + (-1) * ((5 * (227/50 - t))⁻¹ * log (4086/625 - 61/25 * t)) + (-1) * ((5 * (227/50 - t))⁻¹ * log (4313/500 - 29/10 * t)) + (3 * log (227/50)) * ((5 * (227/50 - t))⁻¹) := by
    intro t ht
    rw [tableKernel_zero_eq, pr1_dec ht.1 ht.2]
    ring
  have hae : ∀ᵐ t ∂(volume : Measure ℝ), t ∈ Set.uIoc (8/5 : ℝ) (2561/1525 : ℝ) →
      (tableKernel 0 t - log (800000000 / 22972653) * (sigma0 t / (5 * t))) = 3 * ((5 * t)⁻¹ * log (1 + t)) + (-1) * ((5 * t)⁻¹ * log (177/50 - t)) + (-1) * ((5 * t)⁻¹ * log (57431/5000 - 353/100 * t)) + (-1) * ((5 * t)⁻¹ * log (4086/625 - 61/25 * t)) + (-1) * ((5 * t)⁻¹ * log (4313/500 - 29/10 * t)) + (((-1) * log (6/5)) + ((-1) * log (4807/1000)) + (3 * log (227/50))) * ((5 * t)⁻¹) + (-1) * ((5 * (227/50 - t))⁻¹ * log (57431/5000 - 353/100 * t)) + (-1) * ((5 * (227/50 - t))⁻¹ * log (4086/625 - 61/25 * t)) + (-1) * ((5 * (227/50 - t))⁻¹ * log (4313/500 - 29/10 * t)) + (3 * log (227/50)) * ((5 * (227/50 - t))⁻¹) := by
    have hne : ∀ᵐ t ∂(volume : Measure ℝ), t ≠ (2561/1525 : ℝ) := by
      rw [MeasureTheory.ae_iff]
      simp
    filter_upwards [hne] with t hneB hmem
    rw [Set.uIoc_of_le (by norm_num)] at hmem
    exact hpt t ⟨hmem.1, lt_of_le_of_ne hmem.2 hneB⟩
  rw [intervalIntegral.integral_congr_ae hae]
  have u1 : IntervalIntegrable (fun t : ℝ => (5 * t)⁻¹ * log (1 + t)) volume (8/5 : ℝ) (2561/1525 : ℝ) := by
    refine (II_t (al := (1 : ℝ)) (be := (1 : ℝ)) (p := (8/5 : ℝ)) (q := (2561/1525 : ℝ)) (by norm_num) (by norm_num) ?_).congr_uIoo (fun x _ => ?_)
    · intro x hx
      rw [uIcc_of_le (by norm_num)] at hx
      linarith [hx.1, hx.2]
    · show (5 * x)⁻¹ * log ((1 : ℝ) + (1 : ℝ) * x) = (5 * x)⁻¹ * log (1 + x)
      rw [show (1 : ℝ) + (1 : ℝ) * x = 1 + x by ring]
      try ring
  have i1 : IntervalIntegrable (fun t : ℝ => 3 * ((5 * t)⁻¹ * log (1 + t))) volume (8/5 : ℝ) (2561/1525 : ℝ) :=
    (u1).const_mul (3)
  have u2 : IntervalIntegrable (fun t : ℝ => (5 * t)⁻¹ * log (177/50 - t)) volume (8/5 : ℝ) (2561/1525 : ℝ) := by
    refine (II_t (al := (177/50 : ℝ)) (be := ((-1) : ℝ)) (p := (8/5 : ℝ)) (q := (2561/1525 : ℝ)) (by norm_num) (by norm_num) ?_).congr_uIoo (fun x _ => ?_)
    · intro x hx
      rw [uIcc_of_le (by norm_num)] at hx
      linarith [hx.1, hx.2]
    · show (5 * x)⁻¹ * log ((177/50 : ℝ) + ((-1) : ℝ) * x) = (5 * x)⁻¹ * log (177/50 - x)
      rw [show (177/50 : ℝ) + ((-1) : ℝ) * x = 177/50 - x by ring]
      try ring
  have i2 : IntervalIntegrable (fun t : ℝ => (-1) * ((5 * t)⁻¹ * log (177/50 - t))) volume (8/5 : ℝ) (2561/1525 : ℝ) :=
    (u2).const_mul ((-1))
  have u3 : IntervalIntegrable (fun t : ℝ => (5 * t)⁻¹ * log (57431/5000 - 353/100 * t)) volume (8/5 : ℝ) (2561/1525 : ℝ) := by
    refine (II_t (al := (57431/5000 : ℝ)) (be := ((-353/100) : ℝ)) (p := (8/5 : ℝ)) (q := (2561/1525 : ℝ)) (by norm_num) (by norm_num) ?_).congr_uIoo (fun x _ => ?_)
    · intro x hx
      rw [uIcc_of_le (by norm_num)] at hx
      linarith [hx.1, hx.2]
    · show (5 * x)⁻¹ * log ((57431/5000 : ℝ) + ((-353/100) : ℝ) * x) = (5 * x)⁻¹ * log (57431/5000 - 353/100 * x)
      rw [show (57431/5000 : ℝ) + ((-353/100) : ℝ) * x = 57431/5000 - 353/100 * x by ring]
      try ring
  have i3 : IntervalIntegrable (fun t : ℝ => (-1) * ((5 * t)⁻¹ * log (57431/5000 - 353/100 * t))) volume (8/5 : ℝ) (2561/1525 : ℝ) :=
    (u3).const_mul ((-1))
  have u4 : IntervalIntegrable (fun t : ℝ => (5 * t)⁻¹ * log (4086/625 - 61/25 * t)) volume (8/5 : ℝ) (2561/1525 : ℝ) := by
    refine (II_t (al := (4086/625 : ℝ)) (be := ((-61/25) : ℝ)) (p := (8/5 : ℝ)) (q := (2561/1525 : ℝ)) (by norm_num) (by norm_num) ?_).congr_uIoo (fun x _ => ?_)
    · intro x hx
      rw [uIcc_of_le (by norm_num)] at hx
      linarith [hx.1, hx.2]
    · show (5 * x)⁻¹ * log ((4086/625 : ℝ) + ((-61/25) : ℝ) * x) = (5 * x)⁻¹ * log (4086/625 - 61/25 * x)
      rw [show (4086/625 : ℝ) + ((-61/25) : ℝ) * x = 4086/625 - 61/25 * x by ring]
      try ring
  have i4 : IntervalIntegrable (fun t : ℝ => (-1) * ((5 * t)⁻¹ * log (4086/625 - 61/25 * t))) volume (8/5 : ℝ) (2561/1525 : ℝ) :=
    (u4).const_mul ((-1))
  have u5 : IntervalIntegrable (fun t : ℝ => (5 * t)⁻¹ * log (4313/500 - 29/10 * t)) volume (8/5 : ℝ) (2561/1525 : ℝ) := by
    refine (II_t (al := (4313/500 : ℝ)) (be := ((-29/10) : ℝ)) (p := (8/5 : ℝ)) (q := (2561/1525 : ℝ)) (by norm_num) (by norm_num) ?_).congr_uIoo (fun x _ => ?_)
    · intro x hx
      rw [uIcc_of_le (by norm_num)] at hx
      linarith [hx.1, hx.2]
    · show (5 * x)⁻¹ * log ((4313/500 : ℝ) + ((-29/10) : ℝ) * x) = (5 * x)⁻¹ * log (4313/500 - 29/10 * x)
      rw [show (4313/500 : ℝ) + ((-29/10) : ℝ) * x = 4313/500 - 29/10 * x by ring]
      try ring
  have i5 : IntervalIntegrable (fun t : ℝ => (-1) * ((5 * t)⁻¹ * log (4313/500 - 29/10 * t))) volume (8/5 : ℝ) (2561/1525 : ℝ) :=
    (u5).const_mul ((-1))
  have u6 : IntervalIntegrable (fun t : ℝ => (5 * t)⁻¹) volume (8/5 : ℝ) (2561/1525 : ℝ) := by
    refine (II_t_const (p := (8/5 : ℝ)) (q := (2561/1525 : ℝ)) (by norm_num) (by norm_num) (1:ℝ)).congr_uIoo (fun x _ => ?_)
    show (1:ℝ) * (5 * x)⁻¹ = (5 * x)⁻¹
    try ring
  have i6 : IntervalIntegrable (fun t : ℝ => ((((-1) * log (6/5)) + ((-1) * log (4807/1000)) + (3 * log (227/50)))) * (5 * t)⁻¹) volume (8/5 : ℝ) (2561/1525 : ℝ) :=
    (u6).const_mul ((((-1) * log (6/5)) + ((-1) * log (4807/1000)) + (3 * log (227/50))))
  have u7 : IntervalIntegrable (fun t : ℝ => (5 * (227/50 - t))⁻¹ * log (57431/5000 - 353/100 * t)) volume (8/5 : ℝ) (2561/1525 : ℝ) := by
    refine (II_s (al := (57431/5000 : ℝ)) (be := ((-353/100) : ℝ)) (p := (8/5 : ℝ)) (q := (2561/1525 : ℝ)) (by norm_num) (by norm_num) ?_).congr_uIoo (fun x _ => ?_)
    · intro x hx
      rw [uIcc_of_le (by norm_num)] at hx
      linarith [hx.1, hx.2]
    · show (5 * (227/50 - x))⁻¹ * log ((57431/5000 : ℝ) + ((-353/100) : ℝ) * x) = (5 * (227/50 - x))⁻¹ * log (57431/5000 - 353/100 * x)
      rw [show (57431/5000 : ℝ) + ((-353/100) : ℝ) * x = 57431/5000 - 353/100 * x by ring]
      try ring
  have i7 : IntervalIntegrable (fun t : ℝ => (-1) * ((5 * (227/50 - t))⁻¹ * log (57431/5000 - 353/100 * t))) volume (8/5 : ℝ) (2561/1525 : ℝ) :=
    (u7).const_mul ((-1))
  have u8 : IntervalIntegrable (fun t : ℝ => (5 * (227/50 - t))⁻¹ * log (4086/625 - 61/25 * t)) volume (8/5 : ℝ) (2561/1525 : ℝ) := by
    refine (II_s (al := (4086/625 : ℝ)) (be := ((-61/25) : ℝ)) (p := (8/5 : ℝ)) (q := (2561/1525 : ℝ)) (by norm_num) (by norm_num) ?_).congr_uIoo (fun x _ => ?_)
    · intro x hx
      rw [uIcc_of_le (by norm_num)] at hx
      linarith [hx.1, hx.2]
    · show (5 * (227/50 - x))⁻¹ * log ((4086/625 : ℝ) + ((-61/25) : ℝ) * x) = (5 * (227/50 - x))⁻¹ * log (4086/625 - 61/25 * x)
      rw [show (4086/625 : ℝ) + ((-61/25) : ℝ) * x = 4086/625 - 61/25 * x by ring]
      try ring
  have i8 : IntervalIntegrable (fun t : ℝ => (-1) * ((5 * (227/50 - t))⁻¹ * log (4086/625 - 61/25 * t))) volume (8/5 : ℝ) (2561/1525 : ℝ) :=
    (u8).const_mul ((-1))
  have u9 : IntervalIntegrable (fun t : ℝ => (5 * (227/50 - t))⁻¹ * log (4313/500 - 29/10 * t)) volume (8/5 : ℝ) (2561/1525 : ℝ) := by
    refine (II_s (al := (4313/500 : ℝ)) (be := ((-29/10) : ℝ)) (p := (8/5 : ℝ)) (q := (2561/1525 : ℝ)) (by norm_num) (by norm_num) ?_).congr_uIoo (fun x _ => ?_)
    · intro x hx
      rw [uIcc_of_le (by norm_num)] at hx
      linarith [hx.1, hx.2]
    · show (5 * (227/50 - x))⁻¹ * log ((4313/500 : ℝ) + ((-29/10) : ℝ) * x) = (5 * (227/50 - x))⁻¹ * log (4313/500 - 29/10 * x)
      rw [show (4313/500 : ℝ) + ((-29/10) : ℝ) * x = 4313/500 - 29/10 * x by ring]
      try ring
  have i9 : IntervalIntegrable (fun t : ℝ => (-1) * ((5 * (227/50 - t))⁻¹ * log (4313/500 - 29/10 * t))) volume (8/5 : ℝ) (2561/1525 : ℝ) :=
    (u9).const_mul ((-1))
  have u10 : IntervalIntegrable (fun t : ℝ => (5 * (227/50 - t))⁻¹) volume (8/5 : ℝ) (2561/1525 : ℝ) := by
    refine (II_s_const (p := (8/5 : ℝ)) (q := (2561/1525 : ℝ)) (by norm_num) (by norm_num) (1:ℝ)).congr_uIoo (fun x _ => ?_)
    show (1:ℝ) * (5 * (227/50 - x))⁻¹ = (5 * (227/50 - x))⁻¹
    try ring
  have i10 : IntervalIntegrable (fun t : ℝ => ((3 * log (227/50))) * (5 * (227/50 - t))⁻¹) volume (8/5 : ℝ) (2561/1525 : ℝ) :=
    (u10).const_mul ((3 * log (227/50)))
  have p2 := (i1).add i2
  have p3 := (p2).add i3
  have p4 := (p3).add i4
  have p5 := (p4).add i5
  have p6 := (p5).add i6
  have p7 := (p6).add i7
  have p8 := (p7).add i8
  have p9 := (p8).add i9
  have p10 := (p9).add i10
  have hsplit : (∫ t in (8/5 : ℝ)..(2561/1525 : ℝ), (3 * ((5 * t)⁻¹ * log (1 + t)) + (-1) * ((5 * t)⁻¹ * log (177/50 - t)) + (-1) * ((5 * t)⁻¹ * log (57431/5000 - 353/100 * t)) + (-1) * ((5 * t)⁻¹ * log (4086/625 - 61/25 * t)) + (-1) * ((5 * t)⁻¹ * log (4313/500 - 29/10 * t)) + (((-1) * log (6/5)) + ((-1) * log (4807/1000)) + (3 * log (227/50))) * ((5 * t)⁻¹) + (-1) * ((5 * (227/50 - t))⁻¹ * log (57431/5000 - 353/100 * t)) + (-1) * ((5 * (227/50 - t))⁻¹ * log (4086/625 - 61/25 * t)) + (-1) * ((5 * (227/50 - t))⁻¹ * log (4313/500 - 29/10 * t)) + (3 * log (227/50)) * ((5 * (227/50 - t))⁻¹))) = 3 * (∫ t in (8/5 : ℝ)..(2561/1525 : ℝ), (5 * t)⁻¹ * log (1 + t)) + (-1) * (∫ t in (8/5 : ℝ)..(2561/1525 : ℝ), (5 * t)⁻¹ * log (177/50 - t)) + (-1) * (∫ t in (8/5 : ℝ)..(2561/1525 : ℝ), (5 * t)⁻¹ * log (57431/5000 - 353/100 * t)) + (-1) * (∫ t in (8/5 : ℝ)..(2561/1525 : ℝ), (5 * t)⁻¹ * log (4086/625 - 61/25 * t)) + (-1) * (∫ t in (8/5 : ℝ)..(2561/1525 : ℝ), (5 * t)⁻¹ * log (4313/500 - 29/10 * t)) + (((-1) * log (6/5)) + ((-1) * log (4807/1000)) + (3 * log (227/50))) * (∫ t in (8/5 : ℝ)..(2561/1525 : ℝ), (5 * t)⁻¹) + (-1) * (∫ t in (8/5 : ℝ)..(2561/1525 : ℝ), (5 * (227/50 - t))⁻¹ * log (57431/5000 - 353/100 * t)) + (-1) * (∫ t in (8/5 : ℝ)..(2561/1525 : ℝ), (5 * (227/50 - t))⁻¹ * log (4086/625 - 61/25 * t)) + (-1) * (∫ t in (8/5 : ℝ)..(2561/1525 : ℝ), (5 * (227/50 - t))⁻¹ * log (4313/500 - 29/10 * t)) + (3 * log (227/50)) * (∫ t in (8/5 : ℝ)..(2561/1525 : ℝ), (5 * (227/50 - t))⁻¹) := by
    rw [intervalIntegral.integral_add p9 i10, intervalIntegral.integral_add p8 i9, intervalIntegral.integral_add p7 i8, intervalIntegral.integral_add p6 i7, intervalIntegral.integral_add p5 i6, intervalIntegral.integral_add p4 i5, intervalIntegral.integral_add p3 i4, intervalIntegral.integral_add p2 i3, intervalIntegral.integral_add i1 i2]
    rw [intervalIntegral.integral_const_mul (3) (fun t : ℝ => (5 * t)⁻¹ * log (1 + t))]
    rw [intervalIntegral.integral_const_mul ((-1)) (fun t : ℝ => (5 * t)⁻¹ * log (177/50 - t))]
    rw [intervalIntegral.integral_const_mul ((-1)) (fun t : ℝ => (5 * t)⁻¹ * log (57431/5000 - 353/100 * t))]
    rw [intervalIntegral.integral_const_mul ((-1)) (fun t : ℝ => (5 * t)⁻¹ * log (4086/625 - 61/25 * t))]
    rw [intervalIntegral.integral_const_mul ((-1)) (fun t : ℝ => (5 * t)⁻¹ * log (4313/500 - 29/10 * t))]
    rw [intervalIntegral.integral_const_mul ((((-1) * log (6/5)) + ((-1) * log (4807/1000)) + (3 * log (227/50)))) (fun t : ℝ => (5 * t)⁻¹)]
    rw [intervalIntegral.integral_const_mul ((-1)) (fun t : ℝ => (5 * (227/50 - t))⁻¹ * log (57431/5000 - 353/100 * t))]
    rw [intervalIntegral.integral_const_mul ((-1)) (fun t : ℝ => (5 * (227/50 - t))⁻¹ * log (4086/625 - 61/25 * t))]
    rw [intervalIntegral.integral_const_mul ((-1)) (fun t : ℝ => (5 * (227/50 - t))⁻¹ * log (4313/500 - 29/10 * t))]
    rw [intervalIntegral.integral_const_mul ((3 * log (227/50))) (fun t : ℝ => (5 * (227/50 - t))⁻¹)]
  rw [hsplit]
  have b1 := in33_lo
  have b2 := in34_hi
  have b3 := in35_hi
  have b4 := in36_hi
  have b5 := in37_hi
  have b7 := in38_hi
  have b8 := in39_hi
  have b9 := in40_hi
  have gx6 : (69659657261349789503/25000000000000000000 : ℝ) ≤ (((-1) * log (6/5)) + ((-1) * log (4807/1000)) + (3 * log (227/50))) := by
    have c6_1 := (lg29).2
    have c6_2 := (lg37).2
    have c6_3 := (lg13).1
    linarith [c6_1, c6_2, c6_3]
  have gy6 : (((-1) * log (6/5)) + ((-1) * log (4807/1000)) + (3 * log (227/50))) ≤ (278638629045399158017/100000000000000000000 : ℝ) := by
    have d6_1 := (lg29).1
    have d6_2 := (lg37).1
    have d6_3 := (lg13).2
    linarith [d6_1, d6_2, d6_3]
  have gl6 : (2.786386290453 : ℝ) ≤ (((-1) * log (6/5)) + ((-1) * log (4807/1000)) + (3 * log (227/50))) := by linarith [gx6]
  have gh6 : (((-1) * log (6/5)) + ((-1) * log (4807/1000)) + (3 * log (227/50))) ≤ (2.786386290454 : ℝ) := by linarith [gy6]
  have gx10 : (453878103615976984917/100000000000000000000 : ℝ) ≤ (3 * log (227/50)) := by
    have c10_1 := (lg13).1
    linarith [c10_1]
  have gy10 : (3 * log (227/50)) ≤ (11346952590399424623/2500000000000000000 : ℝ) := by
    have d10_1 := (lg13).2
    linarith [d10_1]
  have gl10 : (4.538781036159 : ℝ) ≤ (3 * log (227/50)) := by linarith [gx10]
  have gh10 : (3 * log (227/50)) ≤ (4.538781036160 : ℝ) := by linarith [gy10]
  have hp6 : (69659657261349789503/25000000000000000000 : ℝ) * ((1/5) * (2419988395613884561/50000000000000000000 : ℝ)) ≤ (((-1) * log (6/5)) + ((-1) * log (4807/1000)) + (3 * log (227/50))) * (∫ t in (8/5 : ℝ)..(2561/1525 : ℝ), (5 * t)⁻¹) := by
    rw [int_five_inv (a := (8/5 : ℝ)) (b := (2561/1525 : ℝ)) (by norm_num) (by norm_num)]
    have hc : log ((2561/1525 : ℝ) / (8/5 : ℝ)) = log (2561/2440) := by
      have hh : ((2561/1525 : ℝ) / (8/5 : ℝ)) = (2561/2440 : ℝ) := by norm_num
      rw [hh]
    rw [hc]
    have hL := (lg39)
    have hgp : (0:ℝ) ≤ (((-1) * log (6/5)) + ((-1) * log (4807/1000)) + (3 * log (227/50))) := by linarith [gl6]
    have hYL : (2419988395613884561/50000000000000000000 : ℝ) ≤ log (2561/2440) := by linarith [hL.1]
    exact mul_le_mul (by linarith [gx6]) (by linarith [hL.1]) (by norm_num) hgp
  have hp10 : (453878103615976984917/100000000000000000000 : ℝ) * ((1/5) * (547174077628392759/20000000000000000000 : ℝ)) ≤ (3 * log (227/50)) * (∫ t in (8/5 : ℝ)..(2561/1525 : ℝ), (5 * (227/50 - t))⁻¹) := by
    rw [int_five_inv_shift (a := (8/5 : ℝ)) (b := (2561/1525 : ℝ)) (by norm_num) (by norm_num)]
    have hc : log ((227/50 - (8/5 : ℝ)) / (227/50 - (2561/1525 : ℝ))) = log (8967/8725) := by
      have hh : ((227/50 - (8/5 : ℝ)) / (227/50 - (2561/1525 : ℝ))) = (8967/8725 : ℝ) := by norm_num
      rw [hh]
    rw [hc]
    have hL := (lg44)
    have hgp : (0:ℝ) ≤ (3 * log (227/50)) := by linarith [gl10]
    have hYL : (547174077628392759/20000000000000000000 : ℝ) ≤ log (8967/8725) := by linarith [hL.1]
    exact mul_le_mul (by linarith [gx10]) (by linarith [hL.1]) (by norm_num) hgp
  have key : (0.012798298858 : ℝ) ≤ 3 * (0.009394354553 : ℝ) + -1 * (0.006215712955 : ℝ) + -1 * (0.016845446485 : ℝ) + -1 * (0.009011731971 : ℝ) + -1 * (0.013102714145 : ℝ) + (2.786386290453 : ℝ) * ((1/5) * (2419988395613884561/50000000000000000000 : ℝ)) + -1 * (0.009520446394 : ℝ) + -1 * (0.005091381514 : ℝ) + -1 * (0.007404454561 : ℝ) + (4.538781036159 : ℝ) * ((1/5) * (547174077628392759/20000000000000000000 : ℝ)) := by norm_num
  linarith [b1, b2, b3, b4, b5, b7, b8, b9, hp6, hp10, key]

/-- `Xi2` on `]2561/1525, 864189/511850[` as an explicit combination of affine logarithms. -/
private theorem pr2_dec {t : ℝ} (h1 : (2561/1525 : ℝ) < t) (h2 : t < (864189/511850 : ℝ)) :
    Xi2 (tableParams ⟨0, by norm_num⟩) t =
      sigma0 t / (5 * t) * log (800000000 / 22972653) + 4 * ((5 * t)⁻¹ * log (1 + t)) + (-1) * ((5 * t)⁻¹ * log (177/50 - t)) + (-1) * ((5 * t)⁻¹ * log (57431/5000 - 353/100 * t)) + (-1) * ((5 * t)⁻¹ * log (4313/500 - 29/10 * t)) + (((-1) * log (36/25)) + ((-1) * log (6/5)) + ((-1) * log (4807/1000)) + (2 * log (227/50))) * ((5 * t)⁻¹) + 1 * ((5 * (227/50 - t))⁻¹ * log (177/50 - t)) + (-1) * ((5 * (227/50 - t))⁻¹ * log (57431/5000 - 353/100 * t)) + (-1) * ((5 * (227/50 - t))⁻¹ * log (4313/500 - 29/10 * t)) + (2 * log (227/50)) * ((5 * (227/50 - t))⁻¹) := by
  have n_w0 : ¬ (((127/50 : ℝ)) ≤ t ∧ t ≤ (3 : ℝ)) := by
    intro hc
    linarith [hc.1, h2, (by norm_num : (864189/511850 : ℝ) < (127/50 : ℝ))]
  have n_w1 : ¬ (((3807/2900 : ℝ)) ≤ t ∧ t ≤ (153/100 : ℝ)) := by
    intro hc
    linarith [hc.2, h1, (by norm_num : (153/100 : ℝ) < (2561/1525 : ℝ))]
  have p_w2 : ((2561/1525 : ℝ)) ≤ t ∧ t ≤ (127/50 : ℝ) := by
    constructor
    · linarith
    · linarith [h2, (by norm_num : (864189/511850 : ℝ) ≤ (127/50 : ℝ))]
  have p_w3 : ((406/275 : ℝ)) ≤ t ∧ t ≤ (127/50 : ℝ) := by
    constructor
    · linarith [h1, (by norm_num : (406/275 : ℝ) ≤ (2561/1525 : ℝ))]
    · linarith [h2, (by norm_num : (864189/511850 : ℝ) ≤ (127/50 : ℝ))]
  have p_w4 : ((153/100 : ℝ)) ≤ t ∧ t ≤ (127/50 : ℝ) := by
    constructor
    · linarith [h1, (by norm_num : (153/100 : ℝ) ≤ (2561/1525 : ℝ))]
    · linarith [h2, (by norm_num : (864189/511850 : ℝ) ≤ (127/50 : ℝ))]
  have n_w5 : ¬ (((750008/538325 : ℝ)) ≤ t ∧ t ≤ (2561/1525 : ℝ)) := by
    intro hc
    linarith [hc.2, h1]
  have p_w6 : ((2561/1525 : ℝ)) ≤ t ∧ t ≤ (864189/511850 : ℝ) := by
    constructor
    · linarith
    · linarith
  have p_w7 : ((2043/1450 : ℝ)) ≤ t ∧ t ≤ (864189/511850 : ℝ) := by
    constructor
    · linarith [h1, (by norm_num : (2043/1450 : ℝ) ≤ (2561/1525 : ℝ))]
    · linarith
  have n_w8 : ¬ (((864189/511850 : ℝ)) ≤ t ∧ t ≤ (127/50 : ℝ)) := by
    intro hc
    linarith [hc.1, h2]
  have hlo : (1:ℝ) ≤ t := by
    linarith [(by norm_num : (1:ℝ) ≤ 2561/1525)]
  have hhi : t ≤ 11/5 := by
    linarith [h2, (by norm_num : (864189/511850 : ℝ) ≤ (11/5:ℝ))]
  simp only [Xi2, ind, alpha, tableParams]
  norm_num
  simp only [if_neg n_w0, if_neg n_w1, if_pos p_w2, if_pos p_w3, if_pos p_w4, if_neg n_w5, if_pos p_w6, if_pos p_w7, if_neg n_w8]
  rw [W4split hlo hhi, W5split hlo hhi, W6split hlo hhi, W8split hlo hhi, W9split hlo hhi]
  have hq0 : t ≠ 0 := by linarith [hlo]
  have hq1 : ((227:ℝ) - t * 50) ≠ 0 := by linarith [hhi]
  have hq2 : ((227:ℝ)/50 - t) ≠ 0 := by linarith [hhi]
  have hq3 : (1 - t / (227/50) : ℝ) ≠ 0 := by
    intro hh
    apply hq2
    field_simp at hh
    linarith
  try
    simp only [one_div]
    field_simp
    try ring
    try ring_nf
  try simp only [zero_div, zero_mul, add_zero, mul_zero]
  try ring_nf

/-- Lower bound for the window part of the kernel on `[2561/1525, 864189/511850]`. -/
private theorem pr2_win :
    (0.001679761747 : ℝ) ≤ ∫ t in (2561/1525 : ℝ)..(864189/511850 : ℝ),
      (tableKernel 0 t - log (800000000 / 22972653) * (sigma0 t / (5 * t))) := by
  have hpt : ∀ t ∈ Set.Ioo (2561/1525 : ℝ) (864189/511850 : ℝ),
      (tableKernel 0 t - log (800000000 / 22972653) * (sigma0 t / (5 * t))) = 4 * ((5 * t)⁻¹ * log (1 + t)) + (-1) * ((5 * t)⁻¹ * log (177/50 - t)) + (-1) * ((5 * t)⁻¹ * log (57431/5000 - 353/100 * t)) + (-1) * ((5 * t)⁻¹ * log (4313/500 - 29/10 * t)) + (((-1) * log (36/25)) + ((-1) * log (6/5)) + ((-1) * log (4807/1000)) + (2 * log (227/50))) * ((5 * t)⁻¹) + 1 * ((5 * (227/50 - t))⁻¹ * log (177/50 - t)) + (-1) * ((5 * (227/50 - t))⁻¹ * log (57431/5000 - 353/100 * t)) + (-1) * ((5 * (227/50 - t))⁻¹ * log (4313/500 - 29/10 * t)) + (2 * log (227/50)) * ((5 * (227/50 - t))⁻¹) := by
    intro t ht
    rw [tableKernel_zero_eq, pr2_dec ht.1 ht.2]
    ring
  have hae : ∀ᵐ t ∂(volume : Measure ℝ), t ∈ Set.uIoc (2561/1525 : ℝ) (864189/511850 : ℝ) →
      (tableKernel 0 t - log (800000000 / 22972653) * (sigma0 t / (5 * t))) = 4 * ((5 * t)⁻¹ * log (1 + t)) + (-1) * ((5 * t)⁻¹ * log (177/50 - t)) + (-1) * ((5 * t)⁻¹ * log (57431/5000 - 353/100 * t)) + (-1) * ((5 * t)⁻¹ * log (4313/500 - 29/10 * t)) + (((-1) * log (36/25)) + ((-1) * log (6/5)) + ((-1) * log (4807/1000)) + (2 * log (227/50))) * ((5 * t)⁻¹) + 1 * ((5 * (227/50 - t))⁻¹ * log (177/50 - t)) + (-1) * ((5 * (227/50 - t))⁻¹ * log (57431/5000 - 353/100 * t)) + (-1) * ((5 * (227/50 - t))⁻¹ * log (4313/500 - 29/10 * t)) + (2 * log (227/50)) * ((5 * (227/50 - t))⁻¹) := by
    have hne : ∀ᵐ t ∂(volume : Measure ℝ), t ≠ (864189/511850 : ℝ) := by
      rw [MeasureTheory.ae_iff]
      simp
    filter_upwards [hne] with t hneB hmem
    rw [Set.uIoc_of_le (by norm_num)] at hmem
    exact hpt t ⟨hmem.1, lt_of_le_of_ne hmem.2 hneB⟩
  rw [intervalIntegral.integral_congr_ae hae]
  have u1 : IntervalIntegrable (fun t : ℝ => (5 * t)⁻¹ * log (1 + t)) volume (2561/1525 : ℝ) (864189/511850 : ℝ) := by
    refine (II_t (al := (1 : ℝ)) (be := (1 : ℝ)) (p := (2561/1525 : ℝ)) (q := (864189/511850 : ℝ)) (by norm_num) (by norm_num) ?_).congr_uIoo (fun x _ => ?_)
    · intro x hx
      rw [uIcc_of_le (by norm_num)] at hx
      linarith [hx.1, hx.2]
    · show (5 * x)⁻¹ * log ((1 : ℝ) + (1 : ℝ) * x) = (5 * x)⁻¹ * log (1 + x)
      rw [show (1 : ℝ) + (1 : ℝ) * x = 1 + x by ring]
      try ring
  have i1 : IntervalIntegrable (fun t : ℝ => 4 * ((5 * t)⁻¹ * log (1 + t))) volume (2561/1525 : ℝ) (864189/511850 : ℝ) :=
    (u1).const_mul (4)
  have u2 : IntervalIntegrable (fun t : ℝ => (5 * t)⁻¹ * log (177/50 - t)) volume (2561/1525 : ℝ) (864189/511850 : ℝ) := by
    refine (II_t (al := (177/50 : ℝ)) (be := ((-1) : ℝ)) (p := (2561/1525 : ℝ)) (q := (864189/511850 : ℝ)) (by norm_num) (by norm_num) ?_).congr_uIoo (fun x _ => ?_)
    · intro x hx
      rw [uIcc_of_le (by norm_num)] at hx
      linarith [hx.1, hx.2]
    · show (5 * x)⁻¹ * log ((177/50 : ℝ) + ((-1) : ℝ) * x) = (5 * x)⁻¹ * log (177/50 - x)
      rw [show (177/50 : ℝ) + ((-1) : ℝ) * x = 177/50 - x by ring]
      try ring
  have i2 : IntervalIntegrable (fun t : ℝ => (-1) * ((5 * t)⁻¹ * log (177/50 - t))) volume (2561/1525 : ℝ) (864189/511850 : ℝ) :=
    (u2).const_mul ((-1))
  have u3 : IntervalIntegrable (fun t : ℝ => (5 * t)⁻¹ * log (57431/5000 - 353/100 * t)) volume (2561/1525 : ℝ) (864189/511850 : ℝ) := by
    refine (II_t (al := (57431/5000 : ℝ)) (be := ((-353/100) : ℝ)) (p := (2561/1525 : ℝ)) (q := (864189/511850 : ℝ)) (by norm_num) (by norm_num) ?_).congr_uIoo (fun x _ => ?_)
    · intro x hx
      rw [uIcc_of_le (by norm_num)] at hx
      linarith [hx.1, hx.2]
    · show (5 * x)⁻¹ * log ((57431/5000 : ℝ) + ((-353/100) : ℝ) * x) = (5 * x)⁻¹ * log (57431/5000 - 353/100 * x)
      rw [show (57431/5000 : ℝ) + ((-353/100) : ℝ) * x = 57431/5000 - 353/100 * x by ring]
      try ring
  have i3 : IntervalIntegrable (fun t : ℝ => (-1) * ((5 * t)⁻¹ * log (57431/5000 - 353/100 * t))) volume (2561/1525 : ℝ) (864189/511850 : ℝ) :=
    (u3).const_mul ((-1))
  have u4 : IntervalIntegrable (fun t : ℝ => (5 * t)⁻¹ * log (4313/500 - 29/10 * t)) volume (2561/1525 : ℝ) (864189/511850 : ℝ) := by
    refine (II_t (al := (4313/500 : ℝ)) (be := ((-29/10) : ℝ)) (p := (2561/1525 : ℝ)) (q := (864189/511850 : ℝ)) (by norm_num) (by norm_num) ?_).congr_uIoo (fun x _ => ?_)
    · intro x hx
      rw [uIcc_of_le (by norm_num)] at hx
      linarith [hx.1, hx.2]
    · show (5 * x)⁻¹ * log ((4313/500 : ℝ) + ((-29/10) : ℝ) * x) = (5 * x)⁻¹ * log (4313/500 - 29/10 * x)
      rw [show (4313/500 : ℝ) + ((-29/10) : ℝ) * x = 4313/500 - 29/10 * x by ring]
      try ring
  have i4 : IntervalIntegrable (fun t : ℝ => (-1) * ((5 * t)⁻¹ * log (4313/500 - 29/10 * t))) volume (2561/1525 : ℝ) (864189/511850 : ℝ) :=
    (u4).const_mul ((-1))
  have u5 : IntervalIntegrable (fun t : ℝ => (5 * t)⁻¹) volume (2561/1525 : ℝ) (864189/511850 : ℝ) := by
    refine (II_t_const (p := (2561/1525 : ℝ)) (q := (864189/511850 : ℝ)) (by norm_num) (by norm_num) (1:ℝ)).congr_uIoo (fun x _ => ?_)
    show (1:ℝ) * (5 * x)⁻¹ = (5 * x)⁻¹
    try ring
  have i5 : IntervalIntegrable (fun t : ℝ => ((((-1) * log (36/25)) + ((-1) * log (6/5)) + ((-1) * log (4807/1000)) + (2 * log (227/50)))) * (5 * t)⁻¹) volume (2561/1525 : ℝ) (864189/511850 : ℝ) :=
    (u5).const_mul ((((-1) * log (36/25)) + ((-1) * log (6/5)) + ((-1) * log (4807/1000)) + (2 * log (227/50))))
  have u6 : IntervalIntegrable (fun t : ℝ => (5 * (227/50 - t))⁻¹ * log (177/50 - t)) volume (2561/1525 : ℝ) (864189/511850 : ℝ) := by
    refine (II_s (al := (177/50 : ℝ)) (be := ((-1) : ℝ)) (p := (2561/1525 : ℝ)) (q := (864189/511850 : ℝ)) (by norm_num) (by norm_num) ?_).congr_uIoo (fun x _ => ?_)
    · intro x hx
      rw [uIcc_of_le (by norm_num)] at hx
      linarith [hx.1, hx.2]
    · show (5 * (227/50 - x))⁻¹ * log ((177/50 : ℝ) + ((-1) : ℝ) * x) = (5 * (227/50 - x))⁻¹ * log (177/50 - x)
      rw [show (177/50 : ℝ) + ((-1) : ℝ) * x = 177/50 - x by ring]
      try ring
  have i6 : IntervalIntegrable (fun t : ℝ => 1 * ((5 * (227/50 - t))⁻¹ * log (177/50 - t))) volume (2561/1525 : ℝ) (864189/511850 : ℝ) :=
    (u6).const_mul (1)
  have u7 : IntervalIntegrable (fun t : ℝ => (5 * (227/50 - t))⁻¹ * log (57431/5000 - 353/100 * t)) volume (2561/1525 : ℝ) (864189/511850 : ℝ) := by
    refine (II_s (al := (57431/5000 : ℝ)) (be := ((-353/100) : ℝ)) (p := (2561/1525 : ℝ)) (q := (864189/511850 : ℝ)) (by norm_num) (by norm_num) ?_).congr_uIoo (fun x _ => ?_)
    · intro x hx
      rw [uIcc_of_le (by norm_num)] at hx
      linarith [hx.1, hx.2]
    · show (5 * (227/50 - x))⁻¹ * log ((57431/5000 : ℝ) + ((-353/100) : ℝ) * x) = (5 * (227/50 - x))⁻¹ * log (57431/5000 - 353/100 * x)
      rw [show (57431/5000 : ℝ) + ((-353/100) : ℝ) * x = 57431/5000 - 353/100 * x by ring]
      try ring
  have i7 : IntervalIntegrable (fun t : ℝ => (-1) * ((5 * (227/50 - t))⁻¹ * log (57431/5000 - 353/100 * t))) volume (2561/1525 : ℝ) (864189/511850 : ℝ) :=
    (u7).const_mul ((-1))
  have u8 : IntervalIntegrable (fun t : ℝ => (5 * (227/50 - t))⁻¹ * log (4313/500 - 29/10 * t)) volume (2561/1525 : ℝ) (864189/511850 : ℝ) := by
    refine (II_s (al := (4313/500 : ℝ)) (be := ((-29/10) : ℝ)) (p := (2561/1525 : ℝ)) (q := (864189/511850 : ℝ)) (by norm_num) (by norm_num) ?_).congr_uIoo (fun x _ => ?_)
    · intro x hx
      rw [uIcc_of_le (by norm_num)] at hx
      linarith [hx.1, hx.2]
    · show (5 * (227/50 - x))⁻¹ * log ((4313/500 : ℝ) + ((-29/10) : ℝ) * x) = (5 * (227/50 - x))⁻¹ * log (4313/500 - 29/10 * x)
      rw [show (4313/500 : ℝ) + ((-29/10) : ℝ) * x = 4313/500 - 29/10 * x by ring]
      try ring
  have i8 : IntervalIntegrable (fun t : ℝ => (-1) * ((5 * (227/50 - t))⁻¹ * log (4313/500 - 29/10 * t))) volume (2561/1525 : ℝ) (864189/511850 : ℝ) :=
    (u8).const_mul ((-1))
  have u9 : IntervalIntegrable (fun t : ℝ => (5 * (227/50 - t))⁻¹) volume (2561/1525 : ℝ) (864189/511850 : ℝ) := by
    refine (II_s_const (p := (2561/1525 : ℝ)) (q := (864189/511850 : ℝ)) (by norm_num) (by norm_num) (1:ℝ)).congr_uIoo (fun x _ => ?_)
    show (1:ℝ) * (5 * (227/50 - x))⁻¹ = (5 * (227/50 - x))⁻¹
    try ring
  have i9 : IntervalIntegrable (fun t : ℝ => ((2 * log (227/50))) * (5 * (227/50 - t))⁻¹) volume (2561/1525 : ℝ) (864189/511850 : ℝ) :=
    (u9).const_mul ((2 * log (227/50)))
  have p2 := (i1).add i2
  have p3 := (p2).add i3
  have p4 := (p3).add i4
  have p5 := (p4).add i5
  have p6 := (p5).add i6
  have p7 := (p6).add i7
  have p8 := (p7).add i8
  have p9 := (p8).add i9
  have hsplit : (∫ t in (2561/1525 : ℝ)..(864189/511850 : ℝ), (4 * ((5 * t)⁻¹ * log (1 + t)) + (-1) * ((5 * t)⁻¹ * log (177/50 - t)) + (-1) * ((5 * t)⁻¹ * log (57431/5000 - 353/100 * t)) + (-1) * ((5 * t)⁻¹ * log (4313/500 - 29/10 * t)) + (((-1) * log (36/25)) + ((-1) * log (6/5)) + ((-1) * log (4807/1000)) + (2 * log (227/50))) * ((5 * t)⁻¹) + 1 * ((5 * (227/50 - t))⁻¹ * log (177/50 - t)) + (-1) * ((5 * (227/50 - t))⁻¹ * log (57431/5000 - 353/100 * t)) + (-1) * ((5 * (227/50 - t))⁻¹ * log (4313/500 - 29/10 * t)) + (2 * log (227/50)) * ((5 * (227/50 - t))⁻¹))) = 4 * (∫ t in (2561/1525 : ℝ)..(864189/511850 : ℝ), (5 * t)⁻¹ * log (1 + t)) + (-1) * (∫ t in (2561/1525 : ℝ)..(864189/511850 : ℝ), (5 * t)⁻¹ * log (177/50 - t)) + (-1) * (∫ t in (2561/1525 : ℝ)..(864189/511850 : ℝ), (5 * t)⁻¹ * log (57431/5000 - 353/100 * t)) + (-1) * (∫ t in (2561/1525 : ℝ)..(864189/511850 : ℝ), (5 * t)⁻¹ * log (4313/500 - 29/10 * t)) + (((-1) * log (36/25)) + ((-1) * log (6/5)) + ((-1) * log (4807/1000)) + (2 * log (227/50))) * (∫ t in (2561/1525 : ℝ)..(864189/511850 : ℝ), (5 * t)⁻¹) + 1 * (∫ t in (2561/1525 : ℝ)..(864189/511850 : ℝ), (5 * (227/50 - t))⁻¹ * log (177/50 - t)) + (-1) * (∫ t in (2561/1525 : ℝ)..(864189/511850 : ℝ), (5 * (227/50 - t))⁻¹ * log (57431/5000 - 353/100 * t)) + (-1) * (∫ t in (2561/1525 : ℝ)..(864189/511850 : ℝ), (5 * (227/50 - t))⁻¹ * log (4313/500 - 29/10 * t)) + (2 * log (227/50)) * (∫ t in (2561/1525 : ℝ)..(864189/511850 : ℝ), (5 * (227/50 - t))⁻¹) := by
    rw [intervalIntegral.integral_add p8 i9, intervalIntegral.integral_add p7 i8, intervalIntegral.integral_add p6 i7, intervalIntegral.integral_add p5 i6, intervalIntegral.integral_add p4 i5, intervalIntegral.integral_add p3 i4, intervalIntegral.integral_add p2 i3, intervalIntegral.integral_add i1 i2]
    rw [intervalIntegral.integral_const_mul (4) (fun t : ℝ => (5 * t)⁻¹ * log (1 + t))]
    rw [intervalIntegral.integral_const_mul ((-1)) (fun t : ℝ => (5 * t)⁻¹ * log (177/50 - t))]
    rw [intervalIntegral.integral_const_mul ((-1)) (fun t : ℝ => (5 * t)⁻¹ * log (57431/5000 - 353/100 * t))]
    rw [intervalIntegral.integral_const_mul ((-1)) (fun t : ℝ => (5 * t)⁻¹ * log (4313/500 - 29/10 * t))]
    rw [intervalIntegral.integral_const_mul ((((-1) * log (36/25)) + ((-1) * log (6/5)) + ((-1) * log (4807/1000)) + (2 * log (227/50)))) (fun t : ℝ => (5 * t)⁻¹)]
    rw [intervalIntegral.integral_const_mul (1) (fun t : ℝ => (5 * (227/50 - t))⁻¹ * log (177/50 - t))]
    rw [intervalIntegral.integral_const_mul ((-1)) (fun t : ℝ => (5 * (227/50 - t))⁻¹ * log (57431/5000 - 353/100 * t))]
    rw [intervalIntegral.integral_const_mul ((-1)) (fun t : ℝ => (5 * (227/50 - t))⁻¹ * log (4313/500 - 29/10 * t))]
    rw [intervalIntegral.integral_const_mul ((2 * log (227/50))) (fun t : ℝ => (5 * (227/50 - t))⁻¹)]
  rw [hsplit]
  have b1 := in41_lo
  have b2 := in42_hi
  have b3 := in43_hi
  have b4 := in44_hi
  have b6 := in45_lo
  have b7 := in46_hi
  have b8 := in47_hi
  have gx5 : (9088161648128257113/10000000000000000000 : ℝ) ≤ (((-1) * log (36/25)) + ((-1) * log (6/5)) + ((-1) * log (4807/1000)) + (2 * log (227/50))) := by
    have c5_1 := (lg51).2
    have c5_2 := (lg29).2
    have c5_3 := (lg37).2
    have c5_4 := (lg13).1
    linarith [c5_1, c5_2, c5_3, c5_4]
  have gy5 : (((-1) * log (36/25)) + ((-1) * log (6/5)) + ((-1) * log (4807/1000)) + (2 * log (227/50))) ≤ (18176323296256514227/20000000000000000000 : ℝ) := by
    have d5_1 := (lg51).1
    have d5_2 := (lg29).1
    have d5_3 := (lg37).1
    have d5_4 := (lg13).2
    linarith [d5_1, d5_2, d5_3, d5_4]
  have gl5 : (0.908816164812 : ℝ) ≤ (((-1) * log (36/25)) + ((-1) * log (6/5)) + ((-1) * log (4807/1000)) + (2 * log (227/50))) := by linarith [gx5]
  have gh5 : (((-1) * log (36/25)) + ((-1) * log (6/5)) + ((-1) * log (4807/1000)) + (2 * log (227/50))) ≤ (0.908816164813 : ℝ) := by linarith [gy5]
  have gx9 : (151292701205325661639/50000000000000000000 : ℝ) ≤ (2 * log (227/50)) := by
    have c9_1 := (lg13).1
    linarith [c9_1]
  have gy9 : (2 * log (227/50)) ≤ (3782317530133141541/1250000000000000000 : ℝ) := by
    have d9_1 := (lg13).2
    linarith [d9_1]
  have gl9 : (3.025854024106 : ℝ) ≤ (2 * log (227/50)) := by linarith [gx9]
  have gh9 : (2 * log (227/50)) ≤ (3.025854024107 : ℝ) := by linarith [gy9]
  have hp5 : (9088161648128257113/10000000000000000000 : ℝ) * ((1/5) * (535648435796992933/100000000000000000000 : ℝ)) ≤ (((-1) * log (36/25)) + ((-1) * log (6/5)) + ((-1) * log (4807/1000)) + (2 * log (227/50))) * (∫ t in (2561/1525 : ℝ)..(864189/511850 : ℝ), (5 * t)⁻¹) := by
    rw [int_five_inv (a := (2561/1525 : ℝ)) (b := (864189/511850 : ℝ)) (by norm_num) (by norm_num)]
    have hc : log ((864189/511850 : ℝ) / (2561/1525 : ℝ)) = log (52715529/52433914) := by
      have hh : ((864189/511850 : ℝ) / (2561/1525 : ℝ)) = (52715529/52433914 : ℝ) := by norm_num
      rw [hh]
    rw [hc]
    have hL := (lg46)
    have hgp : (0:ℝ) ≤ (((-1) * log (36/25)) + ((-1) * log (6/5)) + ((-1) * log (4807/1000)) + (2 * log (227/50))) := by linarith [gl5]
    have hYL : (535648435796992933/100000000000000000000 : ℝ) ≤ log (52715529/52433914) := by linarith [hL.1]
    exact mul_le_mul (by linarith [gx5]) (by linarith [hL.1]) (by norm_num) hgp
  have hp9 : (151292701205325661639/50000000000000000000 : ℝ) * ((1/5) * (315793510401971193/100000000000000000000 : ℝ)) ≤ (2 * log (227/50)) * (∫ t in (2561/1525 : ℝ)..(864189/511850 : ℝ), (5 * (227/50 - t))⁻¹) := by
    rw [int_five_inv_shift (a := (2561/1525 : ℝ)) (b := (864189/511850 : ℝ)) (by norm_num) (by norm_num)]
    have hc : log ((227/50 - (2561/1525 : ℝ)) / (227/50 - (864189/511850 : ℝ))) = log (17863565/17807242) := by
      have hh : ((227/50 - (2561/1525 : ℝ)) / (227/50 - (864189/511850 : ℝ))) = (17863565/17807242 : ℝ) := by norm_num
      rw [hh]
    rw [hc]
    have hL := (lg50)
    have hgp : (0:ℝ) ≤ (2 * log (227/50)) := by linarith [gl9]
    have hYL : (315793510401971193/100000000000000000000 : ℝ) ≤ log (17863565/17807242) := by linarith [hL.1]
    exact mul_le_mul (by linarith [gx9]) (by linarith [hL.1]) (by norm_num) hgp
  have key : (0.001679761747 : ℝ) ≤ 4 * (0.001057639827 : ℝ) + -1 * (0.000662600832 : ℝ) + -1 * (0.001834480061 : ℝ) + -1 * (0.001413941872 : ℝ) + (0.908816164812 : ℝ) * ((1/5) * (535648435796992933/100000000000000000000 : ℝ)) + 1 * (0.000390636585 : ℝ) + -1 * (0.001081521910 : ℝ) + -1 * (0.000833591513 : ℝ) + (3.025854024106 : ℝ) * ((1/5) * (315793510401971193/100000000000000000000 : ℝ)) := by norm_num
  linarith [b1, b2, b3, b4, b6, b7, b8, hp5, hp9, key]

/-- `Xi2` on `]864189/511850, 2291413/1279625[` as an explicit combination of affine logarithms. -/
private theorem pr3_dec {t : ℝ} (h1 : (864189/511850 : ℝ) < t) (h2 : t < (2291413/1279625 : ℝ)) :
    Xi2 (tableParams ⟨0, by norm_num⟩) t =
      sigma0 t / (5 * t) * log (800000000 / 22972653) + 4 * ((5 * t)⁻¹ * log (1 + t)) + (-1) * ((5 * t)⁻¹ * log (177/50 - t)) + (((-1) * log (36/25)) + ((-1) * log (6/5)) + ((-1) * log (4807/1000))) * ((5 * t)⁻¹) + 1 * ((5 * (227/50 - t))⁻¹ * log (177/50 - t)) := by
  have n_w0 : ¬ (((127/50 : ℝ)) ≤ t ∧ t ≤ (3 : ℝ)) := by
    intro hc
    linarith [hc.1, h2, (by norm_num : (2291413/1279625 : ℝ) < (127/50 : ℝ))]
  have n_w1 : ¬ (((3807/2900 : ℝ)) ≤ t ∧ t ≤ (153/100 : ℝ)) := by
    intro hc
    linarith [hc.2, h1, (by norm_num : (153/100 : ℝ) < (864189/511850 : ℝ))]
  have p_w2 : ((2561/1525 : ℝ)) ≤ t ∧ t ≤ (127/50 : ℝ) := by
    constructor
    · linarith [h1, (by norm_num : (2561/1525 : ℝ) ≤ (864189/511850 : ℝ))]
    · linarith [h2, (by norm_num : (2291413/1279625 : ℝ) ≤ (127/50 : ℝ))]
  have p_w3 : ((406/275 : ℝ)) ≤ t ∧ t ≤ (127/50 : ℝ) := by
    constructor
    · linarith [h1, (by norm_num : (406/275 : ℝ) ≤ (864189/511850 : ℝ))]
    · linarith [h2, (by norm_num : (2291413/1279625 : ℝ) ≤ (127/50 : ℝ))]
  have p_w4 : ((153/100 : ℝ)) ≤ t ∧ t ≤ (127/50 : ℝ) := by
    constructor
    · linarith [h1, (by norm_num : (153/100 : ℝ) ≤ (864189/511850 : ℝ))]
    · linarith [h2, (by norm_num : (2291413/1279625 : ℝ) ≤ (127/50 : ℝ))]
  have n_w5 : ¬ (((750008/538325 : ℝ)) ≤ t ∧ t ≤ (2561/1525 : ℝ)) := by
    intro hc
    linarith [hc.2, h1, (by norm_num : (2561/1525 : ℝ) < (864189/511850 : ℝ))]
  have n_w6 : ¬ (((2561/1525 : ℝ)) ≤ t ∧ t ≤ (864189/511850 : ℝ)) := by
    intro hc
    linarith [hc.2, h1]
  have n_w7 : ¬ (((2043/1450 : ℝ)) ≤ t ∧ t ≤ (864189/511850 : ℝ)) := by
    intro hc
    linarith [hc.2, h1]
  have p_w8 : ((864189/511850 : ℝ)) ≤ t ∧ t ≤ (127/50 : ℝ) := by
    constructor
    · linarith
    · linarith [h2, (by norm_num : (2291413/1279625 : ℝ) ≤ (127/50 : ℝ))]
  have hlo : (1:ℝ) ≤ t := by
    linarith [(by norm_num : (1:ℝ) ≤ 864189/511850)]
  have hhi : t ≤ 11/5 := by
    linarith [h2, (by norm_num : (2291413/1279625 : ℝ) ≤ (11/5:ℝ))]
  simp only [Xi2, ind, alpha, tableParams]
  norm_num
  simp only [if_neg n_w0, if_neg n_w1, if_pos p_w2, if_pos p_w3, if_pos p_w4, if_neg n_w5, if_neg n_w6, if_neg n_w7, if_pos p_w8]
  rw [W4split hlo hhi, W5split hlo hhi, W6split hlo hhi]
  have hq0 : t ≠ 0 := by linarith [hlo]
  have hq1 : ((227:ℝ) - t * 50) ≠ 0 := by linarith [hhi]
  have hq2 : ((227:ℝ)/50 - t) ≠ 0 := by linarith [hhi]
  have hq3 : (1 - t / (227/50) : ℝ) ≠ 0 := by
    intro hh
    apply hq2
    field_simp at hh
    linarith
  try
    simp only [one_div]
    field_simp
    try ring
    try ring_nf
  try simp only [zero_div, zero_mul, add_zero, mul_zero]
  try ring_nf

/-- Lower bound for the window part of the kernel on `[864189/511850, 2291413/1279625]`. -/
private theorem pr3_win :
    (0.019888017597 : ℝ) ≤ ∫ t in (864189/511850 : ℝ)..(2291413/1279625 : ℝ),
      (tableKernel 0 t - log (800000000 / 22972653) * (sigma0 t / (5 * t))) := by
  have hpt : ∀ t ∈ Set.Ioo (864189/511850 : ℝ) (2291413/1279625 : ℝ),
      (tableKernel 0 t - log (800000000 / 22972653) * (sigma0 t / (5 * t))) = 4 * ((5 * t)⁻¹ * log (1 + t)) + (-1) * ((5 * t)⁻¹ * log (177/50 - t)) + (((-1) * log (36/25)) + ((-1) * log (6/5)) + ((-1) * log (4807/1000))) * ((5 * t)⁻¹) + 1 * ((5 * (227/50 - t))⁻¹ * log (177/50 - t)) := by
    intro t ht
    rw [tableKernel_zero_eq, pr3_dec ht.1 ht.2]
    ring
  have hae : ∀ᵐ t ∂(volume : Measure ℝ), t ∈ Set.uIoc (864189/511850 : ℝ) (2291413/1279625 : ℝ) →
      (tableKernel 0 t - log (800000000 / 22972653) * (sigma0 t / (5 * t))) = 4 * ((5 * t)⁻¹ * log (1 + t)) + (-1) * ((5 * t)⁻¹ * log (177/50 - t)) + (((-1) * log (36/25)) + ((-1) * log (6/5)) + ((-1) * log (4807/1000))) * ((5 * t)⁻¹) + 1 * ((5 * (227/50 - t))⁻¹ * log (177/50 - t)) := by
    have hne : ∀ᵐ t ∂(volume : Measure ℝ), t ≠ (2291413/1279625 : ℝ) := by
      rw [MeasureTheory.ae_iff]
      simp
    filter_upwards [hne] with t hneB hmem
    rw [Set.uIoc_of_le (by norm_num)] at hmem
    exact hpt t ⟨hmem.1, lt_of_le_of_ne hmem.2 hneB⟩
  rw [intervalIntegral.integral_congr_ae hae]
  have u1 : IntervalIntegrable (fun t : ℝ => (5 * t)⁻¹ * log (1 + t)) volume (864189/511850 : ℝ) (2291413/1279625 : ℝ) := by
    refine (II_t (al := (1 : ℝ)) (be := (1 : ℝ)) (p := (864189/511850 : ℝ)) (q := (2291413/1279625 : ℝ)) (by norm_num) (by norm_num) ?_).congr_uIoo (fun x _ => ?_)
    · intro x hx
      rw [uIcc_of_le (by norm_num)] at hx
      linarith [hx.1, hx.2]
    · show (5 * x)⁻¹ * log ((1 : ℝ) + (1 : ℝ) * x) = (5 * x)⁻¹ * log (1 + x)
      rw [show (1 : ℝ) + (1 : ℝ) * x = 1 + x by ring]
      try ring
  have i1 : IntervalIntegrable (fun t : ℝ => 4 * ((5 * t)⁻¹ * log (1 + t))) volume (864189/511850 : ℝ) (2291413/1279625 : ℝ) :=
    (u1).const_mul (4)
  have u2 : IntervalIntegrable (fun t : ℝ => (5 * t)⁻¹ * log (177/50 - t)) volume (864189/511850 : ℝ) (2291413/1279625 : ℝ) := by
    refine (II_t (al := (177/50 : ℝ)) (be := ((-1) : ℝ)) (p := (864189/511850 : ℝ)) (q := (2291413/1279625 : ℝ)) (by norm_num) (by norm_num) ?_).congr_uIoo (fun x _ => ?_)
    · intro x hx
      rw [uIcc_of_le (by norm_num)] at hx
      linarith [hx.1, hx.2]
    · show (5 * x)⁻¹ * log ((177/50 : ℝ) + ((-1) : ℝ) * x) = (5 * x)⁻¹ * log (177/50 - x)
      rw [show (177/50 : ℝ) + ((-1) : ℝ) * x = 177/50 - x by ring]
      try ring
  have i2 : IntervalIntegrable (fun t : ℝ => (-1) * ((5 * t)⁻¹ * log (177/50 - t))) volume (864189/511850 : ℝ) (2291413/1279625 : ℝ) :=
    (u2).const_mul ((-1))
  have u3 : IntervalIntegrable (fun t : ℝ => (5 * t)⁻¹) volume (864189/511850 : ℝ) (2291413/1279625 : ℝ) := by
    refine (II_t_const (p := (864189/511850 : ℝ)) (q := (2291413/1279625 : ℝ)) (by norm_num) (by norm_num) (1:ℝ)).congr_uIoo (fun x _ => ?_)
    show (1:ℝ) * (5 * x)⁻¹ = (5 * x)⁻¹
    try ring
  have i3 : IntervalIntegrable (fun t : ℝ => ((((-1) * log (36/25)) + ((-1) * log (6/5)) + ((-1) * log (4807/1000)))) * (5 * t)⁻¹) volume (864189/511850 : ℝ) (2291413/1279625 : ℝ) :=
    (u3).const_mul ((((-1) * log (36/25)) + ((-1) * log (6/5)) + ((-1) * log (4807/1000))))
  have u4 : IntervalIntegrable (fun t : ℝ => (5 * (227/50 - t))⁻¹ * log (177/50 - t)) volume (864189/511850 : ℝ) (2291413/1279625 : ℝ) := by
    refine (II_s (al := (177/50 : ℝ)) (be := ((-1) : ℝ)) (p := (864189/511850 : ℝ)) (q := (2291413/1279625 : ℝ)) (by norm_num) (by norm_num) ?_).congr_uIoo (fun x _ => ?_)
    · intro x hx
      rw [uIcc_of_le (by norm_num)] at hx
      linarith [hx.1, hx.2]
    · show (5 * (227/50 - x))⁻¹ * log ((177/50 : ℝ) + ((-1) : ℝ) * x) = (5 * (227/50 - x))⁻¹ * log (177/50 - x)
      rw [show (177/50 : ℝ) + ((-1) : ℝ) * x = 177/50 - x by ring]
      try ring
  have i4 : IntervalIntegrable (fun t : ℝ => 1 * ((5 * (227/50 - t))⁻¹ * log (177/50 - t))) volume (864189/511850 : ℝ) (2291413/1279625 : ℝ) :=
    (u4).const_mul (1)
  have p2 := (i1).add i2
  have p3 := (p2).add i3
  have p4 := (p3).add i4
  have hsplit : (∫ t in (864189/511850 : ℝ)..(2291413/1279625 : ℝ), (4 * ((5 * t)⁻¹ * log (1 + t)) + (-1) * ((5 * t)⁻¹ * log (177/50 - t)) + (((-1) * log (36/25)) + ((-1) * log (6/5)) + ((-1) * log (4807/1000))) * ((5 * t)⁻¹) + 1 * ((5 * (227/50 - t))⁻¹ * log (177/50 - t)))) = 4 * (∫ t in (864189/511850 : ℝ)..(2291413/1279625 : ℝ), (5 * t)⁻¹ * log (1 + t)) + (-1) * (∫ t in (864189/511850 : ℝ)..(2291413/1279625 : ℝ), (5 * t)⁻¹ * log (177/50 - t)) + (((-1) * log (36/25)) + ((-1) * log (6/5)) + ((-1) * log (4807/1000))) * (∫ t in (864189/511850 : ℝ)..(2291413/1279625 : ℝ), (5 * t)⁻¹) + 1 * (∫ t in (864189/511850 : ℝ)..(2291413/1279625 : ℝ), (5 * (227/50 - t))⁻¹ * log (177/50 - t)) := by
    rw [intervalIntegral.integral_add p3 i4, intervalIntegral.integral_add p2 i3, intervalIntegral.integral_add i1 i2]
    rw [intervalIntegral.integral_const_mul (4) (fun t : ℝ => (5 * t)⁻¹ * log (1 + t))]
    rw [intervalIntegral.integral_const_mul ((-1)) (fun t : ℝ => (5 * t)⁻¹ * log (177/50 - t))]
    rw [intervalIntegral.integral_const_mul ((((-1) * log (36/25)) + ((-1) * log (6/5)) + ((-1) * log (4807/1000)))) (fun t : ℝ => (5 * t)⁻¹)]
    rw [intervalIntegral.integral_const_mul (1) (fun t : ℝ => (5 * (227/50 - t))⁻¹ * log (177/50 - t))]
  rw [hsplit]
  have b1 := in48_lo
  have b2 := in49_hi
  have b4 := in50_lo
  have gx3 : ((-52925946482342188037/25000000000000000000) : ℝ) ≤ (((-1) * log (36/25)) + ((-1) * log (6/5)) + ((-1) * log (4807/1000))) := by
    have c3_1 := (lg51).2
    have c3_2 := (lg29).2
    have c3_3 := (lg37).2
    linarith [c3_1, c3_2, c3_3]
  have gy3 : (((-1) * log (36/25)) + ((-1) * log (6/5)) + ((-1) * log (4807/1000))) ≤ ((-42340757185873750429/20000000000000000000) : ℝ) := by
    have d3_1 := (lg51).1
    have d3_2 := (lg29).1
    have d3_3 := (lg37).1
    linarith [d3_1, d3_2, d3_3]
  have gl3 : (-2.117037859294 : ℝ) ≤ (((-1) * log (36/25)) + ((-1) * log (6/5)) + ((-1) * log (4807/1000))) := by linarith [gx3]
  have gh3 : (((-1) * log (36/25)) + ((-1) * log (6/5)) + ((-1) * log (4807/1000))) ≤ (-2.117037859293 : ℝ) := by linarith [gy3]
  have hp3 : ((-52925946482342188037/25000000000000000000) : ℝ) * ((1/5) * (5884171007496260693/100000000000000000000 : ℝ)) ≤ (((-1) * log (36/25)) + ((-1) * log (6/5)) + ((-1) * log (4807/1000))) * (∫ t in (864189/511850 : ℝ)..(2291413/1279625 : ℝ), (5 * t)⁻¹) := by
    rw [int_five_inv (a := (864189/511850 : ℝ)) (b := (2291413/1279625 : ℝ)) (by norm_num) (by norm_num)]
    have hc : log ((2291413/1279625 : ℝ) / (864189/511850 : ℝ)) = log (4582826/4320945) := by
      have hh : ((2291413/1279625 : ℝ) / (864189/511850 : ℝ)) = (4582826/4320945 : ℝ) := by norm_num
      rw [hh]
    rw [hc]
    have hL := (lg53)
    have hneg : (((-1) * log (36/25)) + ((-1) * log (6/5)) + ((-1) * log (4807/1000))) ≤ (0:ℝ) := by linarith [gy3]
    have s1 : ((-52925946482342188037/25000000000000000000) : ℝ) * log (4582826/4320945) ≤ (((-1) * log (36/25)) + ((-1) * log (6/5)) + ((-1) * log (4807/1000))) * log (4582826/4320945) := by
      exact mul_le_mul_of_nonneg_right (by linarith [gx3]) (by linarith [hL.1])
    have s2 : (((-1) * log (36/25)) + ((-1) * log (6/5)) + ((-1) * log (4807/1000))) * ((1/5) * log (4582826/4320945)) ≤ (((-1) * log (36/25)) + ((-1) * log (6/5)) + ((-1) * log (4807/1000))) * ((1/5) * log (4582826/4320945)) := by
      exact le_refl _
    have s3 : (((-1) * log (36/25)) + ((-1) * log (6/5)) + ((-1) * log (4807/1000))) * ((1/5) * (5884171007496260693/100000000000000000000 : ℝ)) ≤ (((-1) * log (36/25)) + ((-1) * log (6/5)) + ((-1) * log (4807/1000))) * ((1/5) * log (4582826/4320945)) := by
      exact mul_le_mul_of_nonpos_left (by linarith [hL.2]) hneg
    linarith [s1, s2, s3]
  have key : (0.019888017597 : ℝ) ≤ 4 * (0.011857123731 : ℝ) + -1 * (0.006922059306 : ℝ) + (-2.117037859294 : ℝ) * ((1/5) * (5884171007496260693/100000000000000000000 : ℝ)) + 1 * (0.004295607566 : ℝ) := by norm_num
  linarith [b1, b2, b4, hp3, key]

/-- `Xi2` on `]2291413/1279625, 4844707/2559250[` as an explicit combination of affine logarithms. -/
private theorem pr4_dec {t : ℝ} (h1 : (2291413/1279625 : ℝ) < t) (h2 : t < (4844707/2559250 : ℝ)) :
    Xi2 (tableParams ⟨0, by norm_num⟩) t =
      sigma0 t / (5 * t) * log (800000000 / 22972653) + 4 * ((5 * t)⁻¹ * log (1 + t)) + (-1) * ((5 * t)⁻¹ * log (177/50 - t)) + (((-1) * log (36/25)) + ((-1) * log (6/5)) + ((-1) * log (4807/1000))) * ((5 * t)⁻¹) + 1 * ((5 * (227/50 - t))⁻¹ * log (177/50 - t)) := by
  have n_w0 : ¬ (((127/50 : ℝ)) ≤ t ∧ t ≤ (3 : ℝ)) := by
    intro hc
    linarith [hc.1, h2, (by norm_num : (4844707/2559250 : ℝ) < (127/50 : ℝ))]
  have n_w1 : ¬ (((3807/2900 : ℝ)) ≤ t ∧ t ≤ (153/100 : ℝ)) := by
    intro hc
    linarith [hc.2, h1, (by norm_num : (153/100 : ℝ) < (2291413/1279625 : ℝ))]
  have p_w2 : ((2561/1525 : ℝ)) ≤ t ∧ t ≤ (127/50 : ℝ) := by
    constructor
    · linarith [h1, (by norm_num : (2561/1525 : ℝ) ≤ (2291413/1279625 : ℝ))]
    · linarith [h2, (by norm_num : (4844707/2559250 : ℝ) ≤ (127/50 : ℝ))]
  have p_w3 : ((406/275 : ℝ)) ≤ t ∧ t ≤ (127/50 : ℝ) := by
    constructor
    · linarith [h1, (by norm_num : (406/275 : ℝ) ≤ (2291413/1279625 : ℝ))]
    · linarith [h2, (by norm_num : (4844707/2559250 : ℝ) ≤ (127/50 : ℝ))]
  have p_w4 : ((153/100 : ℝ)) ≤ t ∧ t ≤ (127/50 : ℝ) := by
    constructor
    · linarith [h1, (by norm_num : (153/100 : ℝ) ≤ (2291413/1279625 : ℝ))]
    · linarith [h2, (by norm_num : (4844707/2559250 : ℝ) ≤ (127/50 : ℝ))]
  have n_w5 : ¬ (((750008/538325 : ℝ)) ≤ t ∧ t ≤ (2561/1525 : ℝ)) := by
    intro hc
    linarith [hc.2, h1, (by norm_num : (2561/1525 : ℝ) < (2291413/1279625 : ℝ))]
  have n_w6 : ¬ (((2561/1525 : ℝ)) ≤ t ∧ t ≤ (864189/511850 : ℝ)) := by
    intro hc
    linarith [hc.2, h1, (by norm_num : (864189/511850 : ℝ) < (2291413/1279625 : ℝ))]
  have n_w7 : ¬ (((2043/1450 : ℝ)) ≤ t ∧ t ≤ (864189/511850 : ℝ)) := by
    intro hc
    linarith [hc.2, h1, (by norm_num : (864189/511850 : ℝ) < (2291413/1279625 : ℝ))]
  have p_w8 : ((864189/511850 : ℝ)) ≤ t ∧ t ≤ (127/50 : ℝ) := by
    constructor
    · linarith [h1, (by norm_num : (864189/511850 : ℝ) ≤ (2291413/1279625 : ℝ))]
    · linarith [h2, (by norm_num : (4844707/2559250 : ℝ) ≤ (127/50 : ℝ))]
  have hlo : (1:ℝ) ≤ t := by
    linarith [(by norm_num : (1:ℝ) ≤ 2291413/1279625)]
  have hhi : t ≤ 11/5 := by
    linarith [h2, (by norm_num : (4844707/2559250 : ℝ) ≤ (11/5:ℝ))]
  simp only [Xi2, ind, alpha, tableParams]
  norm_num
  simp only [if_neg n_w0, if_neg n_w1, if_pos p_w2, if_pos p_w3, if_pos p_w4, if_neg n_w5, if_neg n_w6, if_neg n_w7, if_pos p_w8]
  rw [W4split hlo hhi, W5split hlo hhi, W6split hlo hhi]
  have hq0 : t ≠ 0 := by linarith [hlo]
  have hq1 : ((227:ℝ) - t * 50) ≠ 0 := by linarith [hhi]
  have hq2 : ((227:ℝ)/50 - t) ≠ 0 := by linarith [hhi]
  have hq3 : (1 - t / (227/50) : ℝ) ≠ 0 := by
    intro hh
    apply hq2
    field_simp at hh
    linarith
  try
    simp only [one_div]
    field_simp
    try ring
    try ring_nf
  try simp only [zero_div, zero_mul, add_zero, mul_zero]
  try ring_nf

/-- Lower bound for the window part of the kernel on `[2291413/1279625, 4844707/2559250]`. -/
private theorem pr4_win :
    (0.021021822959 : ℝ) ≤ ∫ t in (2291413/1279625 : ℝ)..(4844707/2559250 : ℝ),
      (tableKernel 0 t - log (800000000 / 22972653) * (sigma0 t / (5 * t))) := by
  have hpt : ∀ t ∈ Set.Ioo (2291413/1279625 : ℝ) (4844707/2559250 : ℝ),
      (tableKernel 0 t - log (800000000 / 22972653) * (sigma0 t / (5 * t))) = 4 * ((5 * t)⁻¹ * log (1 + t)) + (-1) * ((5 * t)⁻¹ * log (177/50 - t)) + (((-1) * log (36/25)) + ((-1) * log (6/5)) + ((-1) * log (4807/1000))) * ((5 * t)⁻¹) + 1 * ((5 * (227/50 - t))⁻¹ * log (177/50 - t)) := by
    intro t ht
    rw [tableKernel_zero_eq, pr4_dec ht.1 ht.2]
    ring
  have hae : ∀ᵐ t ∂(volume : Measure ℝ), t ∈ Set.uIoc (2291413/1279625 : ℝ) (4844707/2559250 : ℝ) →
      (tableKernel 0 t - log (800000000 / 22972653) * (sigma0 t / (5 * t))) = 4 * ((5 * t)⁻¹ * log (1 + t)) + (-1) * ((5 * t)⁻¹ * log (177/50 - t)) + (((-1) * log (36/25)) + ((-1) * log (6/5)) + ((-1) * log (4807/1000))) * ((5 * t)⁻¹) + 1 * ((5 * (227/50 - t))⁻¹ * log (177/50 - t)) := by
    have hne : ∀ᵐ t ∂(volume : Measure ℝ), t ≠ (4844707/2559250 : ℝ) := by
      rw [MeasureTheory.ae_iff]
      simp
    filter_upwards [hne] with t hneB hmem
    rw [Set.uIoc_of_le (by norm_num)] at hmem
    exact hpt t ⟨hmem.1, lt_of_le_of_ne hmem.2 hneB⟩
  rw [intervalIntegral.integral_congr_ae hae]
  have u1 : IntervalIntegrable (fun t : ℝ => (5 * t)⁻¹ * log (1 + t)) volume (2291413/1279625 : ℝ) (4844707/2559250 : ℝ) := by
    refine (II_t (al := (1 : ℝ)) (be := (1 : ℝ)) (p := (2291413/1279625 : ℝ)) (q := (4844707/2559250 : ℝ)) (by norm_num) (by norm_num) ?_).congr_uIoo (fun x _ => ?_)
    · intro x hx
      rw [uIcc_of_le (by norm_num)] at hx
      linarith [hx.1, hx.2]
    · show (5 * x)⁻¹ * log ((1 : ℝ) + (1 : ℝ) * x) = (5 * x)⁻¹ * log (1 + x)
      rw [show (1 : ℝ) + (1 : ℝ) * x = 1 + x by ring]
      try ring
  have i1 : IntervalIntegrable (fun t : ℝ => 4 * ((5 * t)⁻¹ * log (1 + t))) volume (2291413/1279625 : ℝ) (4844707/2559250 : ℝ) :=
    (u1).const_mul (4)
  have u2 : IntervalIntegrable (fun t : ℝ => (5 * t)⁻¹ * log (177/50 - t)) volume (2291413/1279625 : ℝ) (4844707/2559250 : ℝ) := by
    refine (II_t (al := (177/50 : ℝ)) (be := ((-1) : ℝ)) (p := (2291413/1279625 : ℝ)) (q := (4844707/2559250 : ℝ)) (by norm_num) (by norm_num) ?_).congr_uIoo (fun x _ => ?_)
    · intro x hx
      rw [uIcc_of_le (by norm_num)] at hx
      linarith [hx.1, hx.2]
    · show (5 * x)⁻¹ * log ((177/50 : ℝ) + ((-1) : ℝ) * x) = (5 * x)⁻¹ * log (177/50 - x)
      rw [show (177/50 : ℝ) + ((-1) : ℝ) * x = 177/50 - x by ring]
      try ring
  have i2 : IntervalIntegrable (fun t : ℝ => (-1) * ((5 * t)⁻¹ * log (177/50 - t))) volume (2291413/1279625 : ℝ) (4844707/2559250 : ℝ) :=
    (u2).const_mul ((-1))
  have u3 : IntervalIntegrable (fun t : ℝ => (5 * t)⁻¹) volume (2291413/1279625 : ℝ) (4844707/2559250 : ℝ) := by
    refine (II_t_const (p := (2291413/1279625 : ℝ)) (q := (4844707/2559250 : ℝ)) (by norm_num) (by norm_num) (1:ℝ)).congr_uIoo (fun x _ => ?_)
    show (1:ℝ) * (5 * x)⁻¹ = (5 * x)⁻¹
    try ring
  have i3 : IntervalIntegrable (fun t : ℝ => ((((-1) * log (36/25)) + ((-1) * log (6/5)) + ((-1) * log (4807/1000)))) * (5 * t)⁻¹) volume (2291413/1279625 : ℝ) (4844707/2559250 : ℝ) :=
    (u3).const_mul ((((-1) * log (36/25)) + ((-1) * log (6/5)) + ((-1) * log (4807/1000))))
  have u4 : IntervalIntegrable (fun t : ℝ => (5 * (227/50 - t))⁻¹ * log (177/50 - t)) volume (2291413/1279625 : ℝ) (4844707/2559250 : ℝ) := by
    refine (II_s (al := (177/50 : ℝ)) (be := ((-1) : ℝ)) (p := (2291413/1279625 : ℝ)) (q := (4844707/2559250 : ℝ)) (by norm_num) (by norm_num) ?_).congr_uIoo (fun x _ => ?_)
    · intro x hx
      rw [uIcc_of_le (by norm_num)] at hx
      linarith [hx.1, hx.2]
    · show (5 * (227/50 - x))⁻¹ * log ((177/50 : ℝ) + ((-1) : ℝ) * x) = (5 * (227/50 - x))⁻¹ * log (177/50 - x)
      rw [show (177/50 : ℝ) + ((-1) : ℝ) * x = 177/50 - x by ring]
      try ring
  have i4 : IntervalIntegrable (fun t : ℝ => 1 * ((5 * (227/50 - t))⁻¹ * log (177/50 - t))) volume (2291413/1279625 : ℝ) (4844707/2559250 : ℝ) :=
    (u4).const_mul (1)
  have p2 := (i1).add i2
  have p3 := (p2).add i3
  have p4 := (p3).add i4
  have hsplit : (∫ t in (2291413/1279625 : ℝ)..(4844707/2559250 : ℝ), (4 * ((5 * t)⁻¹ * log (1 + t)) + (-1) * ((5 * t)⁻¹ * log (177/50 - t)) + (((-1) * log (36/25)) + ((-1) * log (6/5)) + ((-1) * log (4807/1000))) * ((5 * t)⁻¹) + 1 * ((5 * (227/50 - t))⁻¹ * log (177/50 - t)))) = 4 * (∫ t in (2291413/1279625 : ℝ)..(4844707/2559250 : ℝ), (5 * t)⁻¹ * log (1 + t)) + (-1) * (∫ t in (2291413/1279625 : ℝ)..(4844707/2559250 : ℝ), (5 * t)⁻¹ * log (177/50 - t)) + (((-1) * log (36/25)) + ((-1) * log (6/5)) + ((-1) * log (4807/1000))) * (∫ t in (2291413/1279625 : ℝ)..(4844707/2559250 : ℝ), (5 * t)⁻¹) + 1 * (∫ t in (2291413/1279625 : ℝ)..(4844707/2559250 : ℝ), (5 * (227/50 - t))⁻¹ * log (177/50 - t)) := by
    rw [intervalIntegral.integral_add p3 i4, intervalIntegral.integral_add p2 i3, intervalIntegral.integral_add i1 i2]
    rw [intervalIntegral.integral_const_mul (4) (fun t : ℝ => (5 * t)⁻¹ * log (1 + t))]
    rw [intervalIntegral.integral_const_mul ((-1)) (fun t : ℝ => (5 * t)⁻¹ * log (177/50 - t))]
    rw [intervalIntegral.integral_const_mul ((((-1) * log (36/25)) + ((-1) * log (6/5)) + ((-1) * log (4807/1000)))) (fun t : ℝ => (5 * t)⁻¹)]
    rw [intervalIntegral.integral_const_mul (1) (fun t : ℝ => (5 * (227/50 - t))⁻¹ * log (177/50 - t))]
  rw [hsplit]
  have b1 := in51_lo
  have b2 := in52_hi
  have b4 := in53_lo
  have gx3 : ((-52925946482342188037/25000000000000000000) : ℝ) ≤ (((-1) * log (36/25)) + ((-1) * log (6/5)) + ((-1) * log (4807/1000))) := by
    have c3_1 := (lg51).2
    have c3_2 := (lg29).2
    have c3_3 := (lg37).2
    linarith [c3_1, c3_2, c3_3]
  have gy3 : (((-1) * log (36/25)) + ((-1) * log (6/5)) + ((-1) * log (4807/1000))) ≤ ((-42340757185873750429/20000000000000000000) : ℝ) := by
    have d3_1 := (lg51).1
    have d3_2 := (lg29).1
    have d3_3 := (lg37).1
    linarith [d3_1, d3_2, d3_3]
  have gl3 : (-2.117037859294 : ℝ) ≤ (((-1) * log (36/25)) + ((-1) * log (6/5)) + ((-1) * log (4807/1000))) := by linarith [gx3]
  have gh3 : (((-1) * log (36/25)) + ((-1) * log (6/5)) + ((-1) * log (4807/1000))) ≤ (-2.117037859293 : ℝ) := by linarith [gy3]
  have hp3 : ((-52925946482342188037/25000000000000000000) : ℝ) * ((1/5) * (1389273259729225081/25000000000000000000 : ℝ)) ≤ (((-1) * log (36/25)) + ((-1) * log (6/5)) + ((-1) * log (4807/1000))) * (∫ t in (2291413/1279625 : ℝ)..(4844707/2559250 : ℝ), (5 * t)⁻¹) := by
    rw [int_five_inv (a := (2291413/1279625 : ℝ)) (b := (4844707/2559250 : ℝ)) (by norm_num) (by norm_num)]
    have hc : log ((4844707/2559250 : ℝ) / (2291413/1279625 : ℝ)) = log (4844707/4582826) := by
      have hh : ((4844707/2559250 : ℝ) / (2291413/1279625 : ℝ)) = (4844707/4582826 : ℝ) := by norm_num
      rw [hh]
    rw [hc]
    have hL := (lg57)
    have hneg : (((-1) * log (36/25)) + ((-1) * log (6/5)) + ((-1) * log (4807/1000))) ≤ (0:ℝ) := by linarith [gy3]
    have s1 : ((-52925946482342188037/25000000000000000000) : ℝ) * log (4844707/4582826) ≤ (((-1) * log (36/25)) + ((-1) * log (6/5)) + ((-1) * log (4807/1000))) * log (4844707/4582826) := by
      exact mul_le_mul_of_nonneg_right (by linarith [gx3]) (by linarith [hL.1])
    have s2 : (((-1) * log (36/25)) + ((-1) * log (6/5)) + ((-1) * log (4807/1000))) * ((1/5) * log (4844707/4582826)) ≤ (((-1) * log (36/25)) + ((-1) * log (6/5)) + ((-1) * log (4807/1000))) * ((1/5) * log (4844707/4582826)) := by
      exact le_refl _
    have s3 : (((-1) * log (36/25)) + ((-1) * log (6/5)) + ((-1) * log (4807/1000))) * ((1/5) * (1389273259729225081/25000000000000000000 : ℝ)) ≤ (((-1) * log (36/25)) + ((-1) * log (6/5)) + ((-1) * log (4807/1000))) * ((1/5) * log (4844707/4582826)) := by
      exact mul_le_mul_of_nonpos_left (by linarith [hL.2]) hneg
    linarith [s1, s2, s3]
  have key : (0.021021822959 : ℝ) ≤ 4 * (0.011605834287 : ℝ) + -1 * (0.005886788795 : ℝ) + (-2.117037859294 : ℝ) * ((1/5) * (1389273259729225081/25000000000000000000 : ℝ)) + 1 * (0.004014427309 : ℝ) := by norm_num
  linarith [b1, b2, b4, hp3, key]

/-- `Xi2` on `]4844707/2559250, 2553294/1279625[` as an explicit combination of affine logarithms. -/
private theorem pr5_dec {t : ℝ} (h1 : (4844707/2559250 : ℝ) < t) (h2 : t < (2553294/1279625 : ℝ)) :
    Xi2 (tableParams ⟨0, by norm_num⟩) t =
      sigma0 t / (5 * t) * log (800000000 / 22972653) + 4 * ((5 * t)⁻¹ * log (1 + t)) + (-1) * ((5 * t)⁻¹ * log (177/50 - t)) + (((-1) * log (36/25)) + ((-1) * log (6/5)) + ((-1) * log (4807/1000))) * ((5 * t)⁻¹) + 1 * ((5 * (227/50 - t))⁻¹ * log (177/50 - t)) := by
  have n_w0 : ¬ (((127/50 : ℝ)) ≤ t ∧ t ≤ (3 : ℝ)) := by
    intro hc
    linarith [hc.1, h2, (by norm_num : (2553294/1279625 : ℝ) < (127/50 : ℝ))]
  have n_w1 : ¬ (((3807/2900 : ℝ)) ≤ t ∧ t ≤ (153/100 : ℝ)) := by
    intro hc
    linarith [hc.2, h1, (by norm_num : (153/100 : ℝ) < (4844707/2559250 : ℝ))]
  have p_w2 : ((2561/1525 : ℝ)) ≤ t ∧ t ≤ (127/50 : ℝ) := by
    constructor
    · linarith [h1, (by norm_num : (2561/1525 : ℝ) ≤ (4844707/2559250 : ℝ))]
    · linarith [h2, (by norm_num : (2553294/1279625 : ℝ) ≤ (127/50 : ℝ))]
  have p_w3 : ((406/275 : ℝ)) ≤ t ∧ t ≤ (127/50 : ℝ) := by
    constructor
    · linarith [h1, (by norm_num : (406/275 : ℝ) ≤ (4844707/2559250 : ℝ))]
    · linarith [h2, (by norm_num : (2553294/1279625 : ℝ) ≤ (127/50 : ℝ))]
  have p_w4 : ((153/100 : ℝ)) ≤ t ∧ t ≤ (127/50 : ℝ) := by
    constructor
    · linarith [h1, (by norm_num : (153/100 : ℝ) ≤ (4844707/2559250 : ℝ))]
    · linarith [h2, (by norm_num : (2553294/1279625 : ℝ) ≤ (127/50 : ℝ))]
  have n_w5 : ¬ (((750008/538325 : ℝ)) ≤ t ∧ t ≤ (2561/1525 : ℝ)) := by
    intro hc
    linarith [hc.2, h1, (by norm_num : (2561/1525 : ℝ) < (4844707/2559250 : ℝ))]
  have n_w6 : ¬ (((2561/1525 : ℝ)) ≤ t ∧ t ≤ (864189/511850 : ℝ)) := by
    intro hc
    linarith [hc.2, h1, (by norm_num : (864189/511850 : ℝ) < (4844707/2559250 : ℝ))]
  have n_w7 : ¬ (((2043/1450 : ℝ)) ≤ t ∧ t ≤ (864189/511850 : ℝ)) := by
    intro hc
    linarith [hc.2, h1, (by norm_num : (864189/511850 : ℝ) < (4844707/2559250 : ℝ))]
  have p_w8 : ((864189/511850 : ℝ)) ≤ t ∧ t ≤ (127/50 : ℝ) := by
    constructor
    · linarith [h1, (by norm_num : (864189/511850 : ℝ) ≤ (4844707/2559250 : ℝ))]
    · linarith [h2, (by norm_num : (2553294/1279625 : ℝ) ≤ (127/50 : ℝ))]
  have hlo : (1:ℝ) ≤ t := by
    linarith [(by norm_num : (1:ℝ) ≤ 4844707/2559250)]
  have hhi : t ≤ 11/5 := by
    linarith [h2, (by norm_num : (2553294/1279625 : ℝ) ≤ (11/5:ℝ))]
  simp only [Xi2, ind, alpha, tableParams]
  norm_num
  simp only [if_neg n_w0, if_neg n_w1, if_pos p_w2, if_pos p_w3, if_pos p_w4, if_neg n_w5, if_neg n_w6, if_neg n_w7, if_pos p_w8]
  rw [W4split hlo hhi, W5split hlo hhi, W6split hlo hhi]
  have hq0 : t ≠ 0 := by linarith [hlo]
  have hq1 : ((227:ℝ) - t * 50) ≠ 0 := by linarith [hhi]
  have hq2 : ((227:ℝ)/50 - t) ≠ 0 := by linarith [hhi]
  have hq3 : (1 - t / (227/50) : ℝ) ≠ 0 := by
    intro hh
    apply hq2
    field_simp at hh
    linarith
  try
    simp only [one_div]
    field_simp
    try ring
    try ring_nf
  try simp only [zero_div, zero_mul, add_zero, mul_zero]
  try ring_nf

/-- Lower bound for the window part of the kernel on `[4844707/2559250, 2553294/1279625]`. -/
private theorem pr5_win :
    (0.021939297403 : ℝ) ≤ ∫ t in (4844707/2559250 : ℝ)..(2553294/1279625 : ℝ),
      (tableKernel 0 t - log (800000000 / 22972653) * (sigma0 t / (5 * t))) := by
  have hpt : ∀ t ∈ Set.Ioo (4844707/2559250 : ℝ) (2553294/1279625 : ℝ),
      (tableKernel 0 t - log (800000000 / 22972653) * (sigma0 t / (5 * t))) = 4 * ((5 * t)⁻¹ * log (1 + t)) + (-1) * ((5 * t)⁻¹ * log (177/50 - t)) + (((-1) * log (36/25)) + ((-1) * log (6/5)) + ((-1) * log (4807/1000))) * ((5 * t)⁻¹) + 1 * ((5 * (227/50 - t))⁻¹ * log (177/50 - t)) := by
    intro t ht
    rw [tableKernel_zero_eq, pr5_dec ht.1 ht.2]
    ring
  have hae : ∀ᵐ t ∂(volume : Measure ℝ), t ∈ Set.uIoc (4844707/2559250 : ℝ) (2553294/1279625 : ℝ) →
      (tableKernel 0 t - log (800000000 / 22972653) * (sigma0 t / (5 * t))) = 4 * ((5 * t)⁻¹ * log (1 + t)) + (-1) * ((5 * t)⁻¹ * log (177/50 - t)) + (((-1) * log (36/25)) + ((-1) * log (6/5)) + ((-1) * log (4807/1000))) * ((5 * t)⁻¹) + 1 * ((5 * (227/50 - t))⁻¹ * log (177/50 - t)) := by
    have hne : ∀ᵐ t ∂(volume : Measure ℝ), t ≠ (2553294/1279625 : ℝ) := by
      rw [MeasureTheory.ae_iff]
      simp
    filter_upwards [hne] with t hneB hmem
    rw [Set.uIoc_of_le (by norm_num)] at hmem
    exact hpt t ⟨hmem.1, lt_of_le_of_ne hmem.2 hneB⟩
  rw [intervalIntegral.integral_congr_ae hae]
  have u1 : IntervalIntegrable (fun t : ℝ => (5 * t)⁻¹ * log (1 + t)) volume (4844707/2559250 : ℝ) (2553294/1279625 : ℝ) := by
    refine (II_t (al := (1 : ℝ)) (be := (1 : ℝ)) (p := (4844707/2559250 : ℝ)) (q := (2553294/1279625 : ℝ)) (by norm_num) (by norm_num) ?_).congr_uIoo (fun x _ => ?_)
    · intro x hx
      rw [uIcc_of_le (by norm_num)] at hx
      linarith [hx.1, hx.2]
    · show (5 * x)⁻¹ * log ((1 : ℝ) + (1 : ℝ) * x) = (5 * x)⁻¹ * log (1 + x)
      rw [show (1 : ℝ) + (1 : ℝ) * x = 1 + x by ring]
      try ring
  have i1 : IntervalIntegrable (fun t : ℝ => 4 * ((5 * t)⁻¹ * log (1 + t))) volume (4844707/2559250 : ℝ) (2553294/1279625 : ℝ) :=
    (u1).const_mul (4)
  have u2 : IntervalIntegrable (fun t : ℝ => (5 * t)⁻¹ * log (177/50 - t)) volume (4844707/2559250 : ℝ) (2553294/1279625 : ℝ) := by
    refine (II_t (al := (177/50 : ℝ)) (be := ((-1) : ℝ)) (p := (4844707/2559250 : ℝ)) (q := (2553294/1279625 : ℝ)) (by norm_num) (by norm_num) ?_).congr_uIoo (fun x _ => ?_)
    · intro x hx
      rw [uIcc_of_le (by norm_num)] at hx
      linarith [hx.1, hx.2]
    · show (5 * x)⁻¹ * log ((177/50 : ℝ) + ((-1) : ℝ) * x) = (5 * x)⁻¹ * log (177/50 - x)
      rw [show (177/50 : ℝ) + ((-1) : ℝ) * x = 177/50 - x by ring]
      try ring
  have i2 : IntervalIntegrable (fun t : ℝ => (-1) * ((5 * t)⁻¹ * log (177/50 - t))) volume (4844707/2559250 : ℝ) (2553294/1279625 : ℝ) :=
    (u2).const_mul ((-1))
  have u3 : IntervalIntegrable (fun t : ℝ => (5 * t)⁻¹) volume (4844707/2559250 : ℝ) (2553294/1279625 : ℝ) := by
    refine (II_t_const (p := (4844707/2559250 : ℝ)) (q := (2553294/1279625 : ℝ)) (by norm_num) (by norm_num) (1:ℝ)).congr_uIoo (fun x _ => ?_)
    show (1:ℝ) * (5 * x)⁻¹ = (5 * x)⁻¹
    try ring
  have i3 : IntervalIntegrable (fun t : ℝ => ((((-1) * log (36/25)) + ((-1) * log (6/5)) + ((-1) * log (4807/1000)))) * (5 * t)⁻¹) volume (4844707/2559250 : ℝ) (2553294/1279625 : ℝ) :=
    (u3).const_mul ((((-1) * log (36/25)) + ((-1) * log (6/5)) + ((-1) * log (4807/1000))))
  have u4 : IntervalIntegrable (fun t : ℝ => (5 * (227/50 - t))⁻¹ * log (177/50 - t)) volume (4844707/2559250 : ℝ) (2553294/1279625 : ℝ) := by
    refine (II_s (al := (177/50 : ℝ)) (be := ((-1) : ℝ)) (p := (4844707/2559250 : ℝ)) (q := (2553294/1279625 : ℝ)) (by norm_num) (by norm_num) ?_).congr_uIoo (fun x _ => ?_)
    · intro x hx
      rw [uIcc_of_le (by norm_num)] at hx
      linarith [hx.1, hx.2]
    · show (5 * (227/50 - x))⁻¹ * log ((177/50 : ℝ) + ((-1) : ℝ) * x) = (5 * (227/50 - x))⁻¹ * log (177/50 - x)
      rw [show (177/50 : ℝ) + ((-1) : ℝ) * x = 177/50 - x by ring]
      try ring
  have i4 : IntervalIntegrable (fun t : ℝ => 1 * ((5 * (227/50 - t))⁻¹ * log (177/50 - t))) volume (4844707/2559250 : ℝ) (2553294/1279625 : ℝ) :=
    (u4).const_mul (1)
  have p2 := (i1).add i2
  have p3 := (p2).add i3
  have p4 := (p3).add i4
  have hsplit : (∫ t in (4844707/2559250 : ℝ)..(2553294/1279625 : ℝ), (4 * ((5 * t)⁻¹ * log (1 + t)) + (-1) * ((5 * t)⁻¹ * log (177/50 - t)) + (((-1) * log (36/25)) + ((-1) * log (6/5)) + ((-1) * log (4807/1000))) * ((5 * t)⁻¹) + 1 * ((5 * (227/50 - t))⁻¹ * log (177/50 - t)))) = 4 * (∫ t in (4844707/2559250 : ℝ)..(2553294/1279625 : ℝ), (5 * t)⁻¹ * log (1 + t)) + (-1) * (∫ t in (4844707/2559250 : ℝ)..(2553294/1279625 : ℝ), (5 * t)⁻¹ * log (177/50 - t)) + (((-1) * log (36/25)) + ((-1) * log (6/5)) + ((-1) * log (4807/1000))) * (∫ t in (4844707/2559250 : ℝ)..(2553294/1279625 : ℝ), (5 * t)⁻¹) + 1 * (∫ t in (4844707/2559250 : ℝ)..(2553294/1279625 : ℝ), (5 * (227/50 - t))⁻¹ * log (177/50 - t)) := by
    rw [intervalIntegral.integral_add p3 i4, intervalIntegral.integral_add p2 i3, intervalIntegral.integral_add i1 i2]
    rw [intervalIntegral.integral_const_mul (4) (fun t : ℝ => (5 * t)⁻¹ * log (1 + t))]
    rw [intervalIntegral.integral_const_mul ((-1)) (fun t : ℝ => (5 * t)⁻¹ * log (177/50 - t))]
    rw [intervalIntegral.integral_const_mul ((((-1) * log (36/25)) + ((-1) * log (6/5)) + ((-1) * log (4807/1000)))) (fun t : ℝ => (5 * t)⁻¹)]
    rw [intervalIntegral.integral_const_mul (1) (fun t : ℝ => (5 * (227/50 - t))⁻¹ * log (177/50 - t))]
  rw [hsplit]
  have b1 := in54_lo
  have b2 := in55_hi
  have b4 := in56_lo
  have gx3 : ((-52925946482342188037/25000000000000000000) : ℝ) ≤ (((-1) * log (36/25)) + ((-1) * log (6/5)) + ((-1) * log (4807/1000))) := by
    have c3_1 := (lg51).2
    have c3_2 := (lg29).2
    have c3_3 := (lg37).2
    linarith [c3_1, c3_2, c3_3]
  have gy3 : (((-1) * log (36/25)) + ((-1) * log (6/5)) + ((-1) * log (4807/1000))) ≤ ((-42340757185873750429/20000000000000000000) : ℝ) := by
    have d3_1 := (lg51).1
    have d3_2 := (lg29).1
    have d3_3 := (lg37).1
    linarith [d3_1, d3_2, d3_3]
  have gl3 : (-2.117037859294 : ℝ) ≤ (((-1) * log (36/25)) + ((-1) * log (6/5)) + ((-1) * log (4807/1000))) := by linarith [gx3]
  have gh3 : (((-1) * log (36/25)) + ((-1) * log (6/5)) + ((-1) * log (4807/1000))) ≤ (-2.117037859293 : ℝ) := by linarith [gy3]
  have hp3 : ((-52925946482342188037/25000000000000000000) : ℝ) * ((1/5) * (5264470202808513237/100000000000000000000 : ℝ)) ≤ (((-1) * log (36/25)) + ((-1) * log (6/5)) + ((-1) * log (4807/1000))) * (∫ t in (4844707/2559250 : ℝ)..(2553294/1279625 : ℝ), (5 * t)⁻¹) := by
    rw [int_five_inv (a := (4844707/2559250 : ℝ)) (b := (2553294/1279625 : ℝ)) (by norm_num) (by norm_num)]
    have hc : log ((2553294/1279625 : ℝ) / (4844707/2559250 : ℝ)) = log (5106588/4844707) := by
      have hh : ((2553294/1279625 : ℝ) / (4844707/2559250 : ℝ)) = (5106588/4844707 : ℝ) := by norm_num
      rw [hh]
    rw [hc]
    have hL := (lg61)
    have hneg : (((-1) * log (36/25)) + ((-1) * log (6/5)) + ((-1) * log (4807/1000))) ≤ (0:ℝ) := by linarith [gy3]
    have s1 : ((-52925946482342188037/25000000000000000000) : ℝ) * log (5106588/4844707) ≤ (((-1) * log (36/25)) + ((-1) * log (6/5)) + ((-1) * log (4807/1000))) * log (5106588/4844707) := by
      exact mul_le_mul_of_nonneg_right (by linarith [gx3]) (by linarith [hL.1])
    have s2 : (((-1) * log (36/25)) + ((-1) * log (6/5)) + ((-1) * log (4807/1000))) * ((1/5) * log (5106588/4844707)) ≤ (((-1) * log (36/25)) + ((-1) * log (6/5)) + ((-1) * log (4807/1000))) * ((1/5) * log (5106588/4844707)) := by
      exact le_refl _
    have s3 : (((-1) * log (36/25)) + ((-1) * log (6/5)) + ((-1) * log (4807/1000))) * ((1/5) * (5264470202808513237/100000000000000000000 : ℝ)) ≤ (((-1) * log (36/25)) + ((-1) * log (6/5)) + ((-1) * log (4807/1000))) * ((1/5) * log (5106588/4844707)) := by
      exact mul_le_mul_of_nonpos_left (by linarith [hL.2]) hneg
    linarith [s1, s2, s3]
  have key : (0.021939297403 : ℝ) ≤ 4 * (0.011367340543 : ℝ) + -1 * (0.004922242537 : ℝ) + (-2.117037859294 : ℝ) * ((1/5) * (5264470202808513237/100000000000000000000 : ℝ)) + 1 * (0.003682343225 : ℝ) := by norm_num
  linarith [b1, b2, b4, hp3, key]

/-- `Xi2` on `]2553294/1279625, 5368469/2559250[` as an explicit combination of affine logarithms. -/
private theorem pr6_dec {t : ℝ} (h1 : (2553294/1279625 : ℝ) < t) (h2 : t < (5368469/2559250 : ℝ)) :
    Xi2 (tableParams ⟨0, by norm_num⟩) t =
      sigma0 t / (5 * t) * log (800000000 / 22972653) + 4 * ((5 * t)⁻¹ * log (1 + t)) + (-1) * ((5 * t)⁻¹ * log (177/50 - t)) + (((-1) * log (36/25)) + ((-1) * log (6/5)) + ((-1) * log (4807/1000))) * ((5 * t)⁻¹) + 1 * ((5 * (227/50 - t))⁻¹ * log (177/50 - t)) := by
  have n_w0 : ¬ (((127/50 : ℝ)) ≤ t ∧ t ≤ (3 : ℝ)) := by
    intro hc
    linarith [hc.1, h2, (by norm_num : (5368469/2559250 : ℝ) < (127/50 : ℝ))]
  have n_w1 : ¬ (((3807/2900 : ℝ)) ≤ t ∧ t ≤ (153/100 : ℝ)) := by
    intro hc
    linarith [hc.2, h1, (by norm_num : (153/100 : ℝ) < (2553294/1279625 : ℝ))]
  have p_w2 : ((2561/1525 : ℝ)) ≤ t ∧ t ≤ (127/50 : ℝ) := by
    constructor
    · linarith [h1, (by norm_num : (2561/1525 : ℝ) ≤ (2553294/1279625 : ℝ))]
    · linarith [h2, (by norm_num : (5368469/2559250 : ℝ) ≤ (127/50 : ℝ))]
  have p_w3 : ((406/275 : ℝ)) ≤ t ∧ t ≤ (127/50 : ℝ) := by
    constructor
    · linarith [h1, (by norm_num : (406/275 : ℝ) ≤ (2553294/1279625 : ℝ))]
    · linarith [h2, (by norm_num : (5368469/2559250 : ℝ) ≤ (127/50 : ℝ))]
  have p_w4 : ((153/100 : ℝ)) ≤ t ∧ t ≤ (127/50 : ℝ) := by
    constructor
    · linarith [h1, (by norm_num : (153/100 : ℝ) ≤ (2553294/1279625 : ℝ))]
    · linarith [h2, (by norm_num : (5368469/2559250 : ℝ) ≤ (127/50 : ℝ))]
  have n_w5 : ¬ (((750008/538325 : ℝ)) ≤ t ∧ t ≤ (2561/1525 : ℝ)) := by
    intro hc
    linarith [hc.2, h1, (by norm_num : (2561/1525 : ℝ) < (2553294/1279625 : ℝ))]
  have n_w6 : ¬ (((2561/1525 : ℝ)) ≤ t ∧ t ≤ (864189/511850 : ℝ)) := by
    intro hc
    linarith [hc.2, h1, (by norm_num : (864189/511850 : ℝ) < (2553294/1279625 : ℝ))]
  have n_w7 : ¬ (((2043/1450 : ℝ)) ≤ t ∧ t ≤ (864189/511850 : ℝ)) := by
    intro hc
    linarith [hc.2, h1, (by norm_num : (864189/511850 : ℝ) < (2553294/1279625 : ℝ))]
  have p_w8 : ((864189/511850 : ℝ)) ≤ t ∧ t ≤ (127/50 : ℝ) := by
    constructor
    · linarith [h1, (by norm_num : (864189/511850 : ℝ) ≤ (2553294/1279625 : ℝ))]
    · linarith [h2, (by norm_num : (5368469/2559250 : ℝ) ≤ (127/50 : ℝ))]
  have hlo : (1:ℝ) ≤ t := by
    linarith [(by norm_num : (1:ℝ) ≤ 2553294/1279625)]
  have hhi : t ≤ 11/5 := by
    linarith [h2, (by norm_num : (5368469/2559250 : ℝ) ≤ (11/5:ℝ))]
  simp only [Xi2, ind, alpha, tableParams]
  norm_num
  simp only [if_neg n_w0, if_neg n_w1, if_pos p_w2, if_pos p_w3, if_pos p_w4, if_neg n_w5, if_neg n_w6, if_neg n_w7, if_pos p_w8]
  rw [W4split hlo hhi, W5split hlo hhi, W6split hlo hhi]
  have hq0 : t ≠ 0 := by linarith [hlo]
  have hq1 : ((227:ℝ) - t * 50) ≠ 0 := by linarith [hhi]
  have hq2 : ((227:ℝ)/50 - t) ≠ 0 := by linarith [hhi]
  have hq3 : (1 - t / (227/50) : ℝ) ≠ 0 := by
    intro hh
    apply hq2
    field_simp at hh
    linarith
  try
    simp only [one_div]
    field_simp
    try ring
    try ring_nf
  try simp only [zero_div, zero_mul, add_zero, mul_zero]
  try ring_nf

/-- Lower bound for the window part of the kernel on `[2553294/1279625, 5368469/2559250]`. -/
private theorem pr6_win :
    (0.022663423888 : ℝ) ≤ ∫ t in (2553294/1279625 : ℝ)..(5368469/2559250 : ℝ),
      (tableKernel 0 t - log (800000000 / 22972653) * (sigma0 t / (5 * t))) := by
  have hpt : ∀ t ∈ Set.Ioo (2553294/1279625 : ℝ) (5368469/2559250 : ℝ),
      (tableKernel 0 t - log (800000000 / 22972653) * (sigma0 t / (5 * t))) = 4 * ((5 * t)⁻¹ * log (1 + t)) + (-1) * ((5 * t)⁻¹ * log (177/50 - t)) + (((-1) * log (36/25)) + ((-1) * log (6/5)) + ((-1) * log (4807/1000))) * ((5 * t)⁻¹) + 1 * ((5 * (227/50 - t))⁻¹ * log (177/50 - t)) := by
    intro t ht
    rw [tableKernel_zero_eq, pr6_dec ht.1 ht.2]
    ring
  have hae : ∀ᵐ t ∂(volume : Measure ℝ), t ∈ Set.uIoc (2553294/1279625 : ℝ) (5368469/2559250 : ℝ) →
      (tableKernel 0 t - log (800000000 / 22972653) * (sigma0 t / (5 * t))) = 4 * ((5 * t)⁻¹ * log (1 + t)) + (-1) * ((5 * t)⁻¹ * log (177/50 - t)) + (((-1) * log (36/25)) + ((-1) * log (6/5)) + ((-1) * log (4807/1000))) * ((5 * t)⁻¹) + 1 * ((5 * (227/50 - t))⁻¹ * log (177/50 - t)) := by
    have hne : ∀ᵐ t ∂(volume : Measure ℝ), t ≠ (5368469/2559250 : ℝ) := by
      rw [MeasureTheory.ae_iff]
      simp
    filter_upwards [hne] with t hneB hmem
    rw [Set.uIoc_of_le (by norm_num)] at hmem
    exact hpt t ⟨hmem.1, lt_of_le_of_ne hmem.2 hneB⟩
  rw [intervalIntegral.integral_congr_ae hae]
  have u1 : IntervalIntegrable (fun t : ℝ => (5 * t)⁻¹ * log (1 + t)) volume (2553294/1279625 : ℝ) (5368469/2559250 : ℝ) := by
    refine (II_t (al := (1 : ℝ)) (be := (1 : ℝ)) (p := (2553294/1279625 : ℝ)) (q := (5368469/2559250 : ℝ)) (by norm_num) (by norm_num) ?_).congr_uIoo (fun x _ => ?_)
    · intro x hx
      rw [uIcc_of_le (by norm_num)] at hx
      linarith [hx.1, hx.2]
    · show (5 * x)⁻¹ * log ((1 : ℝ) + (1 : ℝ) * x) = (5 * x)⁻¹ * log (1 + x)
      rw [show (1 : ℝ) + (1 : ℝ) * x = 1 + x by ring]
      try ring
  have i1 : IntervalIntegrable (fun t : ℝ => 4 * ((5 * t)⁻¹ * log (1 + t))) volume (2553294/1279625 : ℝ) (5368469/2559250 : ℝ) :=
    (u1).const_mul (4)
  have u2 : IntervalIntegrable (fun t : ℝ => (5 * t)⁻¹ * log (177/50 - t)) volume (2553294/1279625 : ℝ) (5368469/2559250 : ℝ) := by
    refine (II_t (al := (177/50 : ℝ)) (be := ((-1) : ℝ)) (p := (2553294/1279625 : ℝ)) (q := (5368469/2559250 : ℝ)) (by norm_num) (by norm_num) ?_).congr_uIoo (fun x _ => ?_)
    · intro x hx
      rw [uIcc_of_le (by norm_num)] at hx
      linarith [hx.1, hx.2]
    · show (5 * x)⁻¹ * log ((177/50 : ℝ) + ((-1) : ℝ) * x) = (5 * x)⁻¹ * log (177/50 - x)
      rw [show (177/50 : ℝ) + ((-1) : ℝ) * x = 177/50 - x by ring]
      try ring
  have i2 : IntervalIntegrable (fun t : ℝ => (-1) * ((5 * t)⁻¹ * log (177/50 - t))) volume (2553294/1279625 : ℝ) (5368469/2559250 : ℝ) :=
    (u2).const_mul ((-1))
  have u3 : IntervalIntegrable (fun t : ℝ => (5 * t)⁻¹) volume (2553294/1279625 : ℝ) (5368469/2559250 : ℝ) := by
    refine (II_t_const (p := (2553294/1279625 : ℝ)) (q := (5368469/2559250 : ℝ)) (by norm_num) (by norm_num) (1:ℝ)).congr_uIoo (fun x _ => ?_)
    show (1:ℝ) * (5 * x)⁻¹ = (5 * x)⁻¹
    try ring
  have i3 : IntervalIntegrable (fun t : ℝ => ((((-1) * log (36/25)) + ((-1) * log (6/5)) + ((-1) * log (4807/1000)))) * (5 * t)⁻¹) volume (2553294/1279625 : ℝ) (5368469/2559250 : ℝ) :=
    (u3).const_mul ((((-1) * log (36/25)) + ((-1) * log (6/5)) + ((-1) * log (4807/1000))))
  have u4 : IntervalIntegrable (fun t : ℝ => (5 * (227/50 - t))⁻¹ * log (177/50 - t)) volume (2553294/1279625 : ℝ) (5368469/2559250 : ℝ) := by
    refine (II_s (al := (177/50 : ℝ)) (be := ((-1) : ℝ)) (p := (2553294/1279625 : ℝ)) (q := (5368469/2559250 : ℝ)) (by norm_num) (by norm_num) ?_).congr_uIoo (fun x _ => ?_)
    · intro x hx
      rw [uIcc_of_le (by norm_num)] at hx
      linarith [hx.1, hx.2]
    · show (5 * (227/50 - x))⁻¹ * log ((177/50 : ℝ) + ((-1) : ℝ) * x) = (5 * (227/50 - x))⁻¹ * log (177/50 - x)
      rw [show (177/50 : ℝ) + ((-1) : ℝ) * x = 177/50 - x by ring]
      try ring
  have i4 : IntervalIntegrable (fun t : ℝ => 1 * ((5 * (227/50 - t))⁻¹ * log (177/50 - t))) volume (2553294/1279625 : ℝ) (5368469/2559250 : ℝ) :=
    (u4).const_mul (1)
  have p2 := (i1).add i2
  have p3 := (p2).add i3
  have p4 := (p3).add i4
  have hsplit : (∫ t in (2553294/1279625 : ℝ)..(5368469/2559250 : ℝ), (4 * ((5 * t)⁻¹ * log (1 + t)) + (-1) * ((5 * t)⁻¹ * log (177/50 - t)) + (((-1) * log (36/25)) + ((-1) * log (6/5)) + ((-1) * log (4807/1000))) * ((5 * t)⁻¹) + 1 * ((5 * (227/50 - t))⁻¹ * log (177/50 - t)))) = 4 * (∫ t in (2553294/1279625 : ℝ)..(5368469/2559250 : ℝ), (5 * t)⁻¹ * log (1 + t)) + (-1) * (∫ t in (2553294/1279625 : ℝ)..(5368469/2559250 : ℝ), (5 * t)⁻¹ * log (177/50 - t)) + (((-1) * log (36/25)) + ((-1) * log (6/5)) + ((-1) * log (4807/1000))) * (∫ t in (2553294/1279625 : ℝ)..(5368469/2559250 : ℝ), (5 * t)⁻¹) + 1 * (∫ t in (2553294/1279625 : ℝ)..(5368469/2559250 : ℝ), (5 * (227/50 - t))⁻¹ * log (177/50 - t)) := by
    rw [intervalIntegral.integral_add p3 i4, intervalIntegral.integral_add p2 i3, intervalIntegral.integral_add i1 i2]
    rw [intervalIntegral.integral_const_mul (4) (fun t : ℝ => (5 * t)⁻¹ * log (1 + t))]
    rw [intervalIntegral.integral_const_mul ((-1)) (fun t : ℝ => (5 * t)⁻¹ * log (177/50 - t))]
    rw [intervalIntegral.integral_const_mul ((((-1) * log (36/25)) + ((-1) * log (6/5)) + ((-1) * log (4807/1000)))) (fun t : ℝ => (5 * t)⁻¹)]
    rw [intervalIntegral.integral_const_mul (1) (fun t : ℝ => (5 * (227/50 - t))⁻¹ * log (177/50 - t))]
  rw [hsplit]
  have b1 := in57_lo
  have b2 := in58_hi
  have b4 := in59_lo
  have gx3 : ((-52925946482342188037/25000000000000000000) : ℝ) ≤ (((-1) * log (36/25)) + ((-1) * log (6/5)) + ((-1) * log (4807/1000))) := by
    have c3_1 := (lg51).2
    have c3_2 := (lg29).2
    have c3_3 := (lg37).2
    linarith [c3_1, c3_2, c3_3]
  have gy3 : (((-1) * log (36/25)) + ((-1) * log (6/5)) + ((-1) * log (4807/1000))) ≤ ((-42340757185873750429/20000000000000000000) : ℝ) := by
    have d3_1 := (lg51).1
    have d3_2 := (lg29).1
    have d3_3 := (lg37).1
    linarith [d3_1, d3_2, d3_3]
  have gl3 : (-2.117037859294 : ℝ) ≤ (((-1) * log (36/25)) + ((-1) * log (6/5)) + ((-1) * log (4807/1000))) := by linarith [gx3]
  have gh3 : (((-1) * log (36/25)) + ((-1) * log (6/5)) + ((-1) * log (4807/1000))) ≤ (-2.117037859293 : ℝ) := by linarith [gy3]
  have hp3 : ((-52925946482342188037/25000000000000000000) : ℝ) * ((1/5) * (5001129462455212991/100000000000000000000 : ℝ)) ≤ (((-1) * log (36/25)) + ((-1) * log (6/5)) + ((-1) * log (4807/1000))) * (∫ t in (2553294/1279625 : ℝ)..(5368469/2559250 : ℝ), (5 * t)⁻¹) := by
    rw [int_five_inv (a := (2553294/1279625 : ℝ)) (b := (5368469/2559250 : ℝ)) (by norm_num) (by norm_num)]
    have hc : log ((5368469/2559250 : ℝ) / (2553294/1279625 : ℝ)) = log (5368469/5106588) := by
      have hh : ((5368469/2559250 : ℝ) / (2553294/1279625 : ℝ)) = (5368469/5106588 : ℝ) := by norm_num
      rw [hh]
    rw [hc]
    have hL := (lg65)
    have hneg : (((-1) * log (36/25)) + ((-1) * log (6/5)) + ((-1) * log (4807/1000))) ≤ (0:ℝ) := by linarith [gy3]
    have s1 : ((-52925946482342188037/25000000000000000000) : ℝ) * log (5368469/5106588) ≤ (((-1) * log (36/25)) + ((-1) * log (6/5)) + ((-1) * log (4807/1000))) * log (5368469/5106588) := by
      exact mul_le_mul_of_nonneg_right (by linarith [gx3]) (by linarith [hL.1])
    have s2 : (((-1) * log (36/25)) + ((-1) * log (6/5)) + ((-1) * log (4807/1000))) * ((1/5) * log (5368469/5106588)) ≤ (((-1) * log (36/25)) + ((-1) * log (6/5)) + ((-1) * log (4807/1000))) * ((1/5) * log (5368469/5106588)) := by
      exact le_refl _
    have s3 : (((-1) * log (36/25)) + ((-1) * log (6/5)) + ((-1) * log (4807/1000))) * ((1/5) * (5001129462455212991/100000000000000000000 : ℝ)) ≤ (((-1) * log (36/25)) + ((-1) * log (6/5)) + ((-1) * log (4807/1000))) * ((1/5) * log (5368469/5106588)) := by
      exact mul_le_mul_of_nonpos_left (by linarith [hL.2]) hneg
    linarith [s1, s2, s3]
  have key : (0.022663423888 : ℝ) ≤ 4 * (0.011140609855 : ℝ) + -1 * (0.004012967731 : ℝ) + (-2.117037859294 : ℝ) * ((1/5) * (5001129462455212991/100000000000000000000 : ℝ)) + 1 * (0.003289113022 : ℝ) := by norm_num
  linarith [b1, b2, b4, hp3, key]

/-- `Xi2` on `]5368469/2559250, 11/5[` as an explicit combination of affine logarithms. -/
private theorem pr7_dec {t : ℝ} (h1 : (5368469/2559250 : ℝ) < t) (h2 : t < (11/5 : ℝ)) :
    Xi2 (tableParams ⟨0, by norm_num⟩) t =
      sigma0 t / (5 * t) * log (800000000 / 22972653) + 4 * ((5 * t)⁻¹ * log (1 + t)) + (-1) * ((5 * t)⁻¹ * log (177/50 - t)) + (((-1) * log (36/25)) + ((-1) * log (6/5)) + ((-1) * log (4807/1000))) * ((5 * t)⁻¹) + 1 * ((5 * (227/50 - t))⁻¹ * log (177/50 - t)) := by
  have n_w0 : ¬ (((127/50 : ℝ)) ≤ t ∧ t ≤ (3 : ℝ)) := by
    intro hc
    linarith [hc.1, h2, (by norm_num : (11/5 : ℝ) < (127/50 : ℝ))]
  have n_w1 : ¬ (((3807/2900 : ℝ)) ≤ t ∧ t ≤ (153/100 : ℝ)) := by
    intro hc
    linarith [hc.2, h1, (by norm_num : (153/100 : ℝ) < (5368469/2559250 : ℝ))]
  have p_w2 : ((2561/1525 : ℝ)) ≤ t ∧ t ≤ (127/50 : ℝ) := by
    constructor
    · linarith [h1, (by norm_num : (2561/1525 : ℝ) ≤ (5368469/2559250 : ℝ))]
    · linarith [h2, (by norm_num : (11/5 : ℝ) ≤ (127/50 : ℝ))]
  have p_w3 : ((406/275 : ℝ)) ≤ t ∧ t ≤ (127/50 : ℝ) := by
    constructor
    · linarith [h1, (by norm_num : (406/275 : ℝ) ≤ (5368469/2559250 : ℝ))]
    · linarith [h2, (by norm_num : (11/5 : ℝ) ≤ (127/50 : ℝ))]
  have p_w4 : ((153/100 : ℝ)) ≤ t ∧ t ≤ (127/50 : ℝ) := by
    constructor
    · linarith [h1, (by norm_num : (153/100 : ℝ) ≤ (5368469/2559250 : ℝ))]
    · linarith [h2, (by norm_num : (11/5 : ℝ) ≤ (127/50 : ℝ))]
  have n_w5 : ¬ (((750008/538325 : ℝ)) ≤ t ∧ t ≤ (2561/1525 : ℝ)) := by
    intro hc
    linarith [hc.2, h1, (by norm_num : (2561/1525 : ℝ) < (5368469/2559250 : ℝ))]
  have n_w6 : ¬ (((2561/1525 : ℝ)) ≤ t ∧ t ≤ (864189/511850 : ℝ)) := by
    intro hc
    linarith [hc.2, h1, (by norm_num : (864189/511850 : ℝ) < (5368469/2559250 : ℝ))]
  have n_w7 : ¬ (((2043/1450 : ℝ)) ≤ t ∧ t ≤ (864189/511850 : ℝ)) := by
    intro hc
    linarith [hc.2, h1, (by norm_num : (864189/511850 : ℝ) < (5368469/2559250 : ℝ))]
  have p_w8 : ((864189/511850 : ℝ)) ≤ t ∧ t ≤ (127/50 : ℝ) := by
    constructor
    · linarith [h1, (by norm_num : (864189/511850 : ℝ) ≤ (5368469/2559250 : ℝ))]
    · linarith [h2, (by norm_num : (11/5 : ℝ) ≤ (127/50 : ℝ))]
  have hlo : (1:ℝ) ≤ t := by
    linarith [(by norm_num : (1:ℝ) ≤ 5368469/2559250)]
  have hhi : t ≤ 11/5 := by
    linarith [h2, (by norm_num : (11/5 : ℝ) ≤ (11/5:ℝ))]
  simp only [Xi2, ind, alpha, tableParams]
  norm_num
  simp only [if_neg n_w0, if_neg n_w1, if_pos p_w2, if_pos p_w3, if_pos p_w4, if_neg n_w5, if_neg n_w6, if_neg n_w7, if_pos p_w8]
  rw [W4split hlo hhi, W5split hlo hhi, W6split hlo hhi]
  have hq0 : t ≠ 0 := by linarith [hlo]
  have hq1 : ((227:ℝ) - t * 50) ≠ 0 := by linarith [hhi]
  have hq2 : ((227:ℝ)/50 - t) ≠ 0 := by linarith [hhi]
  have hq3 : (1 - t / (227/50) : ℝ) ≠ 0 := by
    intro hh
    apply hq2
    field_simp at hh
    linarith
  try
    simp only [one_div]
    field_simp
    try ring
    try ring_nf
  try simp only [zero_div, zero_mul, add_zero, mul_zero]
  try ring_nf

/-- Lower bound for the window part of the kernel on `[5368469/2559250, 11/5]`. -/
private theorem pr7_win :
    (0.023208857908 : ℝ) ≤ ∫ t in (5368469/2559250 : ℝ)..(11/5 : ℝ),
      (tableKernel 0 t - log (800000000 / 22972653) * (sigma0 t / (5 * t))) := by
  have hpt : ∀ t ∈ Set.Ioo (5368469/2559250 : ℝ) (11/5 : ℝ),
      (tableKernel 0 t - log (800000000 / 22972653) * (sigma0 t / (5 * t))) = 4 * ((5 * t)⁻¹ * log (1 + t)) + (-1) * ((5 * t)⁻¹ * log (177/50 - t)) + (((-1) * log (36/25)) + ((-1) * log (6/5)) + ((-1) * log (4807/1000))) * ((5 * t)⁻¹) + 1 * ((5 * (227/50 - t))⁻¹ * log (177/50 - t)) := by
    intro t ht
    rw [tableKernel_zero_eq, pr7_dec ht.1 ht.2]
    ring
  have hae : ∀ᵐ t ∂(volume : Measure ℝ), t ∈ Set.uIoc (5368469/2559250 : ℝ) (11/5 : ℝ) →
      (tableKernel 0 t - log (800000000 / 22972653) * (sigma0 t / (5 * t))) = 4 * ((5 * t)⁻¹ * log (1 + t)) + (-1) * ((5 * t)⁻¹ * log (177/50 - t)) + (((-1) * log (36/25)) + ((-1) * log (6/5)) + ((-1) * log (4807/1000))) * ((5 * t)⁻¹) + 1 * ((5 * (227/50 - t))⁻¹ * log (177/50 - t)) := by
    have hne : ∀ᵐ t ∂(volume : Measure ℝ), t ≠ (11/5 : ℝ) := by
      rw [MeasureTheory.ae_iff]
      simp
    filter_upwards [hne] with t hneB hmem
    rw [Set.uIoc_of_le (by norm_num)] at hmem
    exact hpt t ⟨hmem.1, lt_of_le_of_ne hmem.2 hneB⟩
  rw [intervalIntegral.integral_congr_ae hae]
  have u1 : IntervalIntegrable (fun t : ℝ => (5 * t)⁻¹ * log (1 + t)) volume (5368469/2559250 : ℝ) (11/5 : ℝ) := by
    refine (II_t (al := (1 : ℝ)) (be := (1 : ℝ)) (p := (5368469/2559250 : ℝ)) (q := (11/5 : ℝ)) (by norm_num) (by norm_num) ?_).congr_uIoo (fun x _ => ?_)
    · intro x hx
      rw [uIcc_of_le (by norm_num)] at hx
      linarith [hx.1, hx.2]
    · show (5 * x)⁻¹ * log ((1 : ℝ) + (1 : ℝ) * x) = (5 * x)⁻¹ * log (1 + x)
      rw [show (1 : ℝ) + (1 : ℝ) * x = 1 + x by ring]
      try ring
  have i1 : IntervalIntegrable (fun t : ℝ => 4 * ((5 * t)⁻¹ * log (1 + t))) volume (5368469/2559250 : ℝ) (11/5 : ℝ) :=
    (u1).const_mul (4)
  have u2 : IntervalIntegrable (fun t : ℝ => (5 * t)⁻¹ * log (177/50 - t)) volume (5368469/2559250 : ℝ) (11/5 : ℝ) := by
    refine (II_t (al := (177/50 : ℝ)) (be := ((-1) : ℝ)) (p := (5368469/2559250 : ℝ)) (q := (11/5 : ℝ)) (by norm_num) (by norm_num) ?_).congr_uIoo (fun x _ => ?_)
    · intro x hx
      rw [uIcc_of_le (by norm_num)] at hx
      linarith [hx.1, hx.2]
    · show (5 * x)⁻¹ * log ((177/50 : ℝ) + ((-1) : ℝ) * x) = (5 * x)⁻¹ * log (177/50 - x)
      rw [show (177/50 : ℝ) + ((-1) : ℝ) * x = 177/50 - x by ring]
      try ring
  have i2 : IntervalIntegrable (fun t : ℝ => (-1) * ((5 * t)⁻¹ * log (177/50 - t))) volume (5368469/2559250 : ℝ) (11/5 : ℝ) :=
    (u2).const_mul ((-1))
  have u3 : IntervalIntegrable (fun t : ℝ => (5 * t)⁻¹) volume (5368469/2559250 : ℝ) (11/5 : ℝ) := by
    refine (II_t_const (p := (5368469/2559250 : ℝ)) (q := (11/5 : ℝ)) (by norm_num) (by norm_num) (1:ℝ)).congr_uIoo (fun x _ => ?_)
    show (1:ℝ) * (5 * x)⁻¹ = (5 * x)⁻¹
    try ring
  have i3 : IntervalIntegrable (fun t : ℝ => ((((-1) * log (36/25)) + ((-1) * log (6/5)) + ((-1) * log (4807/1000)))) * (5 * t)⁻¹) volume (5368469/2559250 : ℝ) (11/5 : ℝ) :=
    (u3).const_mul ((((-1) * log (36/25)) + ((-1) * log (6/5)) + ((-1) * log (4807/1000))))
  have u4 : IntervalIntegrable (fun t : ℝ => (5 * (227/50 - t))⁻¹ * log (177/50 - t)) volume (5368469/2559250 : ℝ) (11/5 : ℝ) := by
    refine (II_s (al := (177/50 : ℝ)) (be := ((-1) : ℝ)) (p := (5368469/2559250 : ℝ)) (q := (11/5 : ℝ)) (by norm_num) (by norm_num) ?_).congr_uIoo (fun x _ => ?_)
    · intro x hx
      rw [uIcc_of_le (by norm_num)] at hx
      linarith [hx.1, hx.2]
    · show (5 * (227/50 - x))⁻¹ * log ((177/50 : ℝ) + ((-1) : ℝ) * x) = (5 * (227/50 - x))⁻¹ * log (177/50 - x)
      rw [show (177/50 : ℝ) + ((-1) : ℝ) * x = 177/50 - x by ring]
      try ring
  have i4 : IntervalIntegrable (fun t : ℝ => 1 * ((5 * (227/50 - t))⁻¹ * log (177/50 - t))) volume (5368469/2559250 : ℝ) (11/5 : ℝ) :=
    (u4).const_mul (1)
  have p2 := (i1).add i2
  have p3 := (p2).add i3
  have p4 := (p3).add i4
  have hsplit : (∫ t in (5368469/2559250 : ℝ)..(11/5 : ℝ), (4 * ((5 * t)⁻¹ * log (1 + t)) + (-1) * ((5 * t)⁻¹ * log (177/50 - t)) + (((-1) * log (36/25)) + ((-1) * log (6/5)) + ((-1) * log (4807/1000))) * ((5 * t)⁻¹) + 1 * ((5 * (227/50 - t))⁻¹ * log (177/50 - t)))) = 4 * (∫ t in (5368469/2559250 : ℝ)..(11/5 : ℝ), (5 * t)⁻¹ * log (1 + t)) + (-1) * (∫ t in (5368469/2559250 : ℝ)..(11/5 : ℝ), (5 * t)⁻¹ * log (177/50 - t)) + (((-1) * log (36/25)) + ((-1) * log (6/5)) + ((-1) * log (4807/1000))) * (∫ t in (5368469/2559250 : ℝ)..(11/5 : ℝ), (5 * t)⁻¹) + 1 * (∫ t in (5368469/2559250 : ℝ)..(11/5 : ℝ), (5 * (227/50 - t))⁻¹ * log (177/50 - t)) := by
    rw [intervalIntegral.integral_add p3 i4, intervalIntegral.integral_add p2 i3, intervalIntegral.integral_add i1 i2]
    rw [intervalIntegral.integral_const_mul (4) (fun t : ℝ => (5 * t)⁻¹ * log (1 + t))]
    rw [intervalIntegral.integral_const_mul ((-1)) (fun t : ℝ => (5 * t)⁻¹ * log (177/50 - t))]
    rw [intervalIntegral.integral_const_mul ((((-1) * log (36/25)) + ((-1) * log (6/5)) + ((-1) * log (4807/1000)))) (fun t : ℝ => (5 * t)⁻¹)]
    rw [intervalIntegral.integral_const_mul (1) (fun t : ℝ => (5 * (227/50 - t))⁻¹ * log (177/50 - t))]
  rw [hsplit]
  have b1 := in60_lo
  have b2 := in61_hi
  have b4 := in62_lo
  have gx3 : ((-52925946482342188037/25000000000000000000) : ℝ) ≤ (((-1) * log (36/25)) + ((-1) * log (6/5)) + ((-1) * log (4807/1000))) := by
    have c3_1 := (lg51).2
    have c3_2 := (lg29).2
    have c3_3 := (lg37).2
    linarith [c3_1, c3_2, c3_3]
  have gy3 : (((-1) * log (36/25)) + ((-1) * log (6/5)) + ((-1) * log (4807/1000))) ≤ ((-42340757185873750429/20000000000000000000) : ℝ) := by
    have d3_1 := (lg51).1
    have d3_2 := (lg29).1
    have d3_3 := (lg37).1
    linarith [d3_1, d3_2, d3_3]
  have gl3 : (-2.117037859294 : ℝ) ≤ (((-1) * log (36/25)) + ((-1) * log (6/5)) + ((-1) * log (4807/1000))) := by linarith [gx3]
  have gh3 : (((-1) * log (36/25)) + ((-1) * log (6/5)) + ((-1) * log (4807/1000))) ≤ (-2.117037859293 : ℝ) := by linarith [gy3]
  have hp3 : ((-52925946482342188037/25000000000000000000) : ℝ) * ((1/5) * (2381442086575906141/50000000000000000000 : ℝ)) ≤ (((-1) * log (36/25)) + ((-1) * log (6/5)) + ((-1) * log (4807/1000))) * (∫ t in (5368469/2559250 : ℝ)..(11/5 : ℝ), (5 * t)⁻¹) := by
    rw [int_five_inv (a := (5368469/2559250 : ℝ)) (b := (11/5 : ℝ)) (by norm_num) (by norm_num)]
    have hc : log ((11/5 : ℝ) / (5368469/2559250 : ℝ)) = log (5630350/5368469) := by
      have hh : ((11/5 : ℝ) / (5368469/2559250 : ℝ)) = (5630350/5368469 : ℝ) := by norm_num
      rw [hh]
    rw [hc]
    have hL := (lg69)
    have hneg : (((-1) * log (36/25)) + ((-1) * log (6/5)) + ((-1) * log (4807/1000))) ≤ (0:ℝ) := by linarith [gy3]
    have s1 : ((-52925946482342188037/25000000000000000000) : ℝ) * log (5630350/5368469) ≤ (((-1) * log (36/25)) + ((-1) * log (6/5)) + ((-1) * log (4807/1000))) * log (5630350/5368469) := by
      exact mul_le_mul_of_nonneg_right (by linarith [gx3]) (by linarith [hL.1])
    have s2 : (((-1) * log (36/25)) + ((-1) * log (6/5)) + ((-1) * log (4807/1000))) * ((1/5) * log (5630350/5368469)) ≤ (((-1) * log (36/25)) + ((-1) * log (6/5)) + ((-1) * log (4807/1000))) * ((1/5) * log (5630350/5368469)) := by
      exact le_refl _
    have s3 : (((-1) * log (36/25)) + ((-1) * log (6/5)) + ((-1) * log (4807/1000))) * ((1/5) * (2381442086575906141/50000000000000000000 : ℝ)) ≤ (((-1) * log (36/25)) + ((-1) * log (6/5)) + ((-1) * log (4807/1000))) * ((1/5) * log (5630350/5368469)) := by
      exact mul_le_mul_of_nonpos_left (by linarith [hL.2]) hneg
    linarith [s1, s2, s3]
  have key : (0.023208857908 : ℝ) ≤ 4 * (0.010924722538 : ℝ) + -1 * (0.003145475307 : ℝ) + (-2.117037859294 : ℝ) * ((1/5) * (2381442086575906141/50000000000000000000 : ℝ)) + 1 * (0.002821855291 : ℝ) := by norm_num
  linarith [b1, b2, b4, hp3, key]

/-! ## The right panel `[8/5, 11/5]` -/

/-- The half panel bound. -/
private theorem panel_right : (136111252071/1000000000000 : ℝ) ≤ ∫ t in (8/5 : ℝ)..(11/5 : ℝ), tableKernel 0 t := by
  have hD1 : IntervalIntegrable (fun t : ℝ => (tableKernel 0 t - log (800000000 / 22972653) * (sigma0 t / (5 * t)))) volume (8/5 : ℝ) (11/5 : ℝ) :=
    diff_integrable_piece (by norm_num) (by norm_num) (by norm_num)
  have d1 : (∫ t in (8/5 : ℝ)..(11/5 : ℝ), (tableKernel 0 t - log (800000000 / 22972653) * (sigma0 t / (5 * t)))) = (∫ t in (8/5 : ℝ)..(2561/1525 : ℝ), (tableKernel 0 t - log (800000000 / 22972653) * (sigma0 t / (5 * t)))) + (∫ t in (2561/1525 : ℝ)..(11/5 : ℝ), (tableKernel 0 t - log (800000000 / 22972653) * (sigma0 t / (5 * t)))) := by
    exact (intervalIntegral.integral_add_adjacent_intervals
      (diff_integrable_piece (by norm_num) (by norm_num) (by norm_num))
      (diff_integrable_piece (by norm_num) (by norm_num) (by norm_num))).symm
  have d2 : (∫ t in (2561/1525 : ℝ)..(11/5 : ℝ), (tableKernel 0 t - log (800000000 / 22972653) * (sigma0 t / (5 * t)))) = (∫ t in (2561/1525 : ℝ)..(864189/511850 : ℝ), (tableKernel 0 t - log (800000000 / 22972653) * (sigma0 t / (5 * t)))) + (∫ t in (864189/511850 : ℝ)..(11/5 : ℝ), (tableKernel 0 t - log (800000000 / 22972653) * (sigma0 t / (5 * t)))) := by
    exact (intervalIntegral.integral_add_adjacent_intervals
      (diff_integrable_piece (by norm_num) (by norm_num) (by norm_num))
      (diff_integrable_piece (by norm_num) (by norm_num) (by norm_num))).symm
  have d3 : (∫ t in (864189/511850 : ℝ)..(11/5 : ℝ), (tableKernel 0 t - log (800000000 / 22972653) * (sigma0 t / (5 * t)))) = (∫ t in (864189/511850 : ℝ)..(2291413/1279625 : ℝ), (tableKernel 0 t - log (800000000 / 22972653) * (sigma0 t / (5 * t)))) + (∫ t in (2291413/1279625 : ℝ)..(11/5 : ℝ), (tableKernel 0 t - log (800000000 / 22972653) * (sigma0 t / (5 * t)))) := by
    exact (intervalIntegral.integral_add_adjacent_intervals
      (diff_integrable_piece (by norm_num) (by norm_num) (by norm_num))
      (diff_integrable_piece (by norm_num) (by norm_num) (by norm_num))).symm
  have d4 : (∫ t in (2291413/1279625 : ℝ)..(11/5 : ℝ), (tableKernel 0 t - log (800000000 / 22972653) * (sigma0 t / (5 * t)))) = (∫ t in (2291413/1279625 : ℝ)..(4844707/2559250 : ℝ), (tableKernel 0 t - log (800000000 / 22972653) * (sigma0 t / (5 * t)))) + (∫ t in (4844707/2559250 : ℝ)..(11/5 : ℝ), (tableKernel 0 t - log (800000000 / 22972653) * (sigma0 t / (5 * t)))) := by
    exact (intervalIntegral.integral_add_adjacent_intervals
      (diff_integrable_piece (by norm_num) (by norm_num) (by norm_num))
      (diff_integrable_piece (by norm_num) (by norm_num) (by norm_num))).symm
  have d5 : (∫ t in (4844707/2559250 : ℝ)..(11/5 : ℝ), (tableKernel 0 t - log (800000000 / 22972653) * (sigma0 t / (5 * t)))) = (∫ t in (4844707/2559250 : ℝ)..(2553294/1279625 : ℝ), (tableKernel 0 t - log (800000000 / 22972653) * (sigma0 t / (5 * t)))) + (∫ t in (2553294/1279625 : ℝ)..(11/5 : ℝ), (tableKernel 0 t - log (800000000 / 22972653) * (sigma0 t / (5 * t)))) := by
    exact (intervalIntegral.integral_add_adjacent_intervals
      (diff_integrable_piece (by norm_num) (by norm_num) (by norm_num))
      (diff_integrable_piece (by norm_num) (by norm_num) (by norm_num))).symm
  have d6 : (∫ t in (2553294/1279625 : ℝ)..(11/5 : ℝ), (tableKernel 0 t - log (800000000 / 22972653) * (sigma0 t / (5 * t)))) = (∫ t in (2553294/1279625 : ℝ)..(5368469/2559250 : ℝ), (tableKernel 0 t - log (800000000 / 22972653) * (sigma0 t / (5 * t)))) + (∫ t in (5368469/2559250 : ℝ)..(11/5 : ℝ), (tableKernel 0 t - log (800000000 / 22972653) * (sigma0 t / (5 * t)))) := by
    exact (intervalIntegral.integral_add_adjacent_intervals
      (diff_integrable_piece (by norm_num) (by norm_num) (by norm_num))
      (diff_integrable_piece (by norm_num) (by norm_num) (by norm_num))).symm
  have b1 := pr1_win
  have b2 := pr2_win
  have b3 := pr3_win
  have b4 := pr4_win
  have b5 := pr5_win
  have b6 := pr6_win
  have b7 := pr7_win
  have hDsum : ((0.012798298858 : ℝ) + (0.001679761747 : ℝ) + (0.019888017597 : ℝ) + (0.021021822959 : ℝ) + (0.021939297403 : ℝ) + (0.022663423888 : ℝ) + (0.023208857908 : ℝ)) ≤ ∫ t in (8/5 : ℝ)..(11/5 : ℝ), (tableKernel 0 t - log (800000000 / 22972653) * (sigma0 t / (5 * t))) := by
    linarith [d1, d2, d3, d4, d5, d6, b1, b2, b3, b4, b5, b6, b7]
  have hsub : (∫ t in (8/5 : ℝ)..(11/5 : ℝ), (tableKernel 0 t - log (800000000 / 22972653) * (sigma0 t / (5 * t)))) = (∫ t in (8/5 : ℝ)..(11/5 : ℝ), tableKernel 0 t) - log (800000000 / 22972653) * (∫ t in (8/5 : ℝ)..(11/5 : ℝ), sigma0 t / (5 * t)) := by
    rw [intervalIntegral.integral_sub (tb0_integrable_piece (by norm_num) (by norm_num) (by norm_num)) ((int_sigma0_div_five (p := (8/5 : ℝ)) (q := (11/5 : ℝ)) (by norm_num) (by norm_num) (by norm_num)).const_mul (log (800000000 / 22972653))), intervalIntegral.integral_const_mul]
  have hfive : (∫ t in (8/5 : ℝ)..(11/5 : ℝ), sigma0 t / (5 * t)) = (2/5) * (∫ t in (8/5 : ℝ)..(11/5 : ℝ), sigma0 t / (2 * t)) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr (fun t ht => ?_)
    rw [Set.uIcc_of_le (by norm_num)] at ht
    have ht0 : t ≠ 0 := by linarith [ht.1]
    field_simp
  have etot : (∫ t in (8/5 : ℝ)..(11/5 : ℝ), tableKernel 0 t) = (∫ t in (8/5 : ℝ)..(11/5 : ℝ), (tableKernel 0 t - log (800000000 / 22972653) * (sigma0 t / (5 * t)))) + log (800000000 / 22972653) * (2/5) * (∫ t in (8/5 : ℝ)..(11/5 : ℝ), sigma0 t / (2 * t)) := by
    rw [hfive] at hsub
    linarith [hsub]
  have hs : (909201015164161089/100000000000000000000 : ℝ) ≤ ∫ t in (8/5 : ℝ)..(11/5 : ℝ), sigma0 t / (2 * t) := LeanLab.ChenDoubleSieve.Feed1122_Burst9Matrix_entry_5_0_p2_right.r5_I_sigma_right
  have hs0 : (0:ℝ) ≤ (909201015164161089/100000000000000000000 : ℝ) := by norm_num
  have hT := lg72.1
  have hT0 : (0:ℝ) ≤ (3.55030721916008248932 : ℝ) := by norm_num
  have hX0 : (0:ℝ) ≤ (2/5) * (909201015164161089/100000000000000000000 : ℝ) := by norm_num
  have hp : (3.55030721916008248932 : ℝ) * (2/5) * (909201015164161089/100000000000000000000 : ℝ) ≤ log (800000000 / 22972653) * (2/5) * (∫ t in (8/5 : ℝ)..(11/5 : ℝ), sigma0 t / (2 * t)) := by
    have h1 : (3.55030721916008248932 : ℝ) * (2/5) ≤ log (800000000 / 22972653) * (2/5) := mul_le_mul_of_nonneg_right hT (by norm_num)
    have h1p : (0:ℝ) ≤ log (800000000 / 22972653) * (2/5) := by nlinarith [hT, hT0]
    exact mul_le_mul h1 hs (by norm_num) h1p
  have key : (136111252071/1000000000000 : ℝ) ≤ ((0.012798298858 : ℝ) + (0.001679761747 : ℝ) + (0.019888017597 : ℝ) + (0.021021822959 : ℝ) + (0.021939297403 : ℝ) + (0.022663423888 : ℝ) + (0.023208857908 : ℝ)) + (3.55030721916008248932 : ℝ) * (2/5) * (909201015164161089/100000000000000000000 : ℝ) := by norm_num
  linarith [hDsum, etot, hp, key]

/-- LEAF: Wu 2004 display 7.1, kernel Xi2 of display 3.22, page 15, left half panel `[1, 8/5]` of `a_{1,1}`:
quadrature value 0.019081392829, stated bound leaves 2.87e-08. HARD. -/
theorem leaf_left :
    (19081364121/1000000000000 : ℝ) ≤ ∫ t in (1 : ℝ)..(8/5 : ℝ), tableKernel 0 t := by
  have h := panel_left
  linarith [h]

/-- LEAF: Wu 2004 display 7.1, kernel Xi2 of display 3.22, page 15, right half panel `[8/5, 11/5]` of `a_{1,1}`:
quadrature value 0.136111264585, stated bound leaves 2.87e-08. HARD. -/
theorem leaf_right :
    (136111235881/1000000000000 : ℝ) ≤ ∫ t in (8/5 : ℝ)..(11/5 : ℝ), tableKernel 0 t := by
  have h := panel_right
  linarith [h]

/-- `Burst9Matrix.entry_0_0` from the three leaves: additivity of the integral at `8/5`. -/
theorem entry_0_0_of_leaves : (candidateMatrixQ 0 0 : ℝ) ≤ integralMatrix 0 0 := by
  have hc : (candidateMatrixQ 0 0 : ℝ) = (775963/5000000 : ℝ) := by
    norm_num [candidateMatrixQ]
  have he : integralMatrix 0 0 = ∫ t in (1 : ℝ)..(11/5 : ℝ), tableKernel 0 t := by
    simp only [integralMatrix, Wu04Functional.grid]
    norm_num
  have hI := leaf_integrable
  have h1 : IntervalIntegrable (tableKernel 0) volume (1 : ℝ) (8/5 : ℝ) :=
    hI.mono_set (Set.uIcc_subset_uIcc Set.left_mem_uIcc (by rw [Set.mem_uIcc]; norm_num))
  have h2 : IntervalIntegrable (tableKernel 0) volume (8/5 : ℝ) (11/5 : ℝ) :=
    hI.mono_set (Set.uIcc_subset_uIcc (by rw [Set.mem_uIcc]; norm_num) Set.right_mem_uIcc)
  rw [hc, he, ← intervalIntegral.integral_add_adjacent_intervals h1 h2]
  have hl := leaf_left
  have hr := leaf_right
  have hn : (775963/5000000 : ℝ) ≤ (19081364121/1000000000000 : ℝ) + (136111235881/1000000000000 : ℝ) := by norm_num
  linarith

end LeanLab.ChenDoubleSieve.Feed1122_Burst9Matrix_entry_0_0
