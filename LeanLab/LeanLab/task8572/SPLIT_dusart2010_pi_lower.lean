/-
SPLIT of the sealed bound `dusart2010_pi_lower` of task8572 into smaller steps.

The sealed statement stays exactly as it is in `DecompF6289R234.lean`; this module carries the
leaves the statement is split into and an assembly that proves the same bound from them. Each
leaf is one inequality or one estimate: an explicit theta lower bound, a finite check at the
split point, a reciprocal logarithm integral estimate, or an elementary comparison of the
truncated comparison expansion against the target function. The sealed statement itself is not
used anywhere in this module.

AI wrote this Lean code. Binary Goldbach is open.
-/
import LeanLab.task8572.DecompF6289R234

namespace LeanLab.BS2022GRH

namespace DecompF6289Task8572

open Real
open LeanLab.BS2022GRH.PaperInputs148
open MeasureTheory intervalIntegral Filter Topology

noncomputable section

/-! ### The reciprocal logarithm integral estimates -/

private lemma ii_one_div_log_pow (m : ℕ) {a b : ℝ} (ha : (1 : ℝ) < a) (hab : a ≤ b) :
    IntervalIntegrable (fun t : ℝ ↦ 1 / (log t) ^ m) volume a b := by
  refine ContinuousOn.intervalIntegrable fun x hx ↦ ContinuousAt.continuousWithinAt ?_
  rw [Set.mem_uIcc] at hx
  have hx1 : (1 : ℝ) < x := by rcases hx with h | h <;> linarith
  have hx0 : (0 : ℝ) < x := by linarith
  have hL : 0 < log x := Real.log_pos hx1
  have hcont : ContinuousAt (fun t : ℝ ↦ (log t) ^ m) x :=
    (Real.continuousAt_log (ne_of_gt hx0)).pow m
  exact continuousAt_const.div hcont (pow_ne_zero m (ne_of_gt hL))

private lemma hasDerivAt_inv_log_pow_d9x4k (m : ℕ) {t : ℝ} (ht : 2 ≤ t) :
    HasDerivAt (fun s : ℝ => 1 / (log s) ^ m) (-(m : ℝ) / (t * (log t) ^ (m + 1))) t := by
  have ht0 : (0 : ℝ) < t := by linarith
  rcases m with _ | m
  · have h0 : (fun s : ℝ => 1 / (log s) ^ 0) = fun _ => (1:ℝ) := by funext s; simp
    rw [h0]
    have hz : (-((0:ℕ) : ℝ) / (t * (log t) ^ (0 + 1))) = 0 := by norm_num
    rw [hz]
    exact hasDerivAt_const (x := t) (c := (1:ℝ))
  · have h1 : HasDerivAt (fun s : ℝ => log s) (1 / t) t := by
      simpa [one_div] using Real.hasDerivAt_log ht0.ne'
    have h2 : HasDerivAt (fun s : ℝ => (log s) ^ (m + 1))
        (((m + 1 : ℕ) : ℝ) * (log t) ^ m * (1 / t)) t := by
      have hh := h1.pow (m + 1)
      convert hh using 1
      simp
    have h3 : HasDerivAt (fun s : ℝ => ((log s) ^ (m + 1))⁻¹)
        (-(((m + 1 : ℕ) : ℝ) * (log t) ^ m * (1 / t)) / ((log t) ^ (m + 1)) ^ 2) t :=
      h2.inv (by have := log_pos (by linarith : (1:ℝ) < t); positivity)
    have hfun : (fun s : ℝ => 1 / (log s) ^ (m + 1)) = fun s => ((log s) ^ (m + 1))⁻¹ := by
      funext s; rw [one_div]
    rw [hfun]
    convert h3 using 1
    have hlt : (0:ℝ) < log t := log_pos (by linarith)
    have ht0' : t ≠ 0 := ht0.ne'
    have hl : log t ≠ 0 := hlt.ne'
    field_simp
    ring

private lemma inv_log_ibp_d9x4k (m : ℕ) {a b : ℝ} (ha : 2 ≤ a) (hab : a ≤ b) :
    (∫ t in a..b, 1 / (log t) ^ m)
      = (b / (log b) ^ m - a / (log a) ^ m)
        + (m : ℝ) * ∫ t in a..b, 1 / (log t) ^ (m + 1) := by
  have ha0 : (0:ℝ) < a := by linarith
  have hder : ∀ t ∈ Set.uIcc a b,
      HasDerivAt (fun s : ℝ => 1 / (log s) ^ m) (-(m : ℝ) / (t * (log t) ^ (m + 1))) t := by
    intro t ht
    rw [Set.uIcc_of_le hab] at ht
    exact hasDerivAt_inv_log_pow_d9x4k m (le_trans ha ht.1)
  have hder_id : ∀ t ∈ Set.uIcc a b, HasDerivAt (fun s : ℝ => s) 1 t :=
    fun t _ => hasDerivAt_id t
  have hcont : IntervalIntegrable (fun t : ℝ => -(m : ℝ) / (t * (log t) ^ (m + 1)))
      MeasureTheory.volume a b := by
    apply ContinuousOn.intervalIntegrable
    apply ContinuousOn.div continuousOn_const
    · refine continuousOn_id.mul ?_
      refine ContinuousOn.pow ?_ (m + 1)
      refine Real.continuousOn_log.mono ?_
      intro t ht
      rw [Set.uIcc_of_le hab] at ht
      simp only [Set.mem_compl_iff, Set.mem_singleton_iff]
      have : (1:ℝ) < t := by linarith [ht.1]
      linarith
    · intro t ht
      rw [Set.uIcc_of_le hab] at ht
      have ht1 : (1:ℝ) < t := by linarith [ht.1]
      have h0 : (0:ℝ) < log t := log_pos ht1
      have : 0 < t * (log t) ^ (m + 1) := by positivity
      exact this.ne'
  have hcont1 : IntervalIntegrable (fun _ : ℝ => (1:ℝ)) MeasureTheory.volume a b :=
    intervalIntegrable_const
  have hIBP := intervalIntegral.integral_mul_deriv_eq_deriv_mul
    (u := fun s : ℝ => 1 / (log s) ^ m) (v := fun s : ℝ => s)
    (u' := fun t : ℝ => -(m : ℝ) / (t * (log t) ^ (m + 1))) (v' := fun _ => (1:ℝ))
    hder hder_id hcont hcont1
  simp only [mul_one] at hIBP
  have hkey : (∫ x in a..b, (-(m : ℝ) / (x * (log x) ^ (m + 1))) * x)
      = -(m : ℝ) * ∫ x in a..b, 1 / (log x) ^ (m + 1) := by
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro x hx
    rw [Set.uIcc_of_le hab] at hx
    have hx1 : (1:ℝ) < x := by linarith [hx.1]
    have hx0 : x ≠ 0 := by positivity
    have hlx : log x ≠ 0 := (log_pos hx1).ne'
    field_simp
  rw [hkey] at hIBP
  have e1 : (1 / (log b) ^ m) * b = b / (log b) ^ m := by ring
  have e2 : (1 / (log a) ^ m) * a = a / (log a) ^ m := by ring
  rw [e1, e2] at hIBP
  linarith [hIBP]

private lemma ii_inv_log_pow_d9x4k (m : ℕ) (a b : ℝ) (ha : 2 ≤ a) (hb : 2 ≤ b) :
    IntervalIntegrable (fun t : ℝ => 1 / (log t) ^ m) MeasureTheory.volume a b := by
  apply ContinuousOn.intervalIntegrable
  apply ContinuousOn.div continuousOn_const
  · refine ContinuousOn.pow ?_ m
    refine Real.continuousOn_log.mono ?_
    intro t ht
    rw [Set.mem_uIcc] at ht
    simp only [Set.mem_compl_iff, Set.mem_singleton_iff]
    rcases ht with h | h <;> linarith [h.1, h.2]
  · intro t ht
    rw [Set.mem_uIcc] at ht
    have h0 : (0:ℝ) < log t := by
      rcases ht with h | h <;> exact log_pos (by linarith [h.1])
    exact pow_ne_zero m h0.ne'

private lemma integral_inv_log_pow_le_d9x4k (m : ℕ) {a b : ℝ} (ha : 2 ≤ a) (hab : a ≤ b) :
    (∫ t in a..b, 1 / (log t) ^ m) ≤ (b - a) / (log a) ^ m := by
  have hmono := intervalIntegral.integral_mono_on hab
    (ii_inv_log_pow_d9x4k m a b ha (le_trans ha hab))
    (intervalIntegrable_const (c := 1 / (log a) ^ m))
    (fun t ht => by
      have hla : (0 : ℝ) < log a := log_pos (by linarith)
      have hlt : log a ≤ log t := log_le_log (by linarith) ht.1
      have hp : (log a) ^ m ≤ (log t) ^ m := pow_le_pow_left₀ hla.le hlt m
      exact one_div_le_one_div_of_le (by positivity) hp)
  rw [intervalIntegral.integral_const, smul_eq_mul] at hmono
  have he : (b - a) * (1 / (log a) ^ m) = (b - a) / (log a) ^ m := by ring
  linarith [hmono, he]

private lemma integral_inv_log_nine_le_d9x4k {x : ℝ} (hx : (3594641 : ℝ) ≤ x) :
    ∫ t in (3594641 : ℝ)..x, 1 / (log t) ^ 9
      ≤ x ^ ((9 : ℝ) / 10) / (log (3594641 : ℝ)) ^ 9
        + (10 / 9 : ℝ) ^ 9 * x / (log x) ^ 9 := by
  have ha : (2 : ℝ) ≤ (3594641 : ℝ) := by norm_num
  have hxpos : 0 < x := by linarith
  have hLa : 0 < log (3594641 : ℝ) := Real.log_pos (by norm_num)
  have hLx : 0 < log x := Real.log_pos (by linarith)
  set y : ℝ := x ^ ((9 : ℝ) / 10) with hydef
  have hypos : 0 < y := Real.rpow_pos_of_pos hxpos _
  have hy_le_x : y ≤ x := by
    rw [hydef]
    have h1 : (1 : ℝ) ≤ x := by linarith
    have h := Real.rpow_le_rpow_of_exponent_le h1 (by norm_num : (9 : ℝ) / 10 ≤ 1)
    simpa [Real.rpow_one] using h
  by_cases hya : (3594641 : ℝ) ≤ y
  · have hsplit : ∫ t in (3594641 : ℝ)..x, 1 / (log t) ^ 9
        = (∫ t in (3594641 : ℝ)..y, 1 / (log t) ^ 9)
          + ∫ t in y..x, 1 / (log t) ^ 9 :=
      (intervalIntegral.integral_add_adjacent_intervals
        (ii_inv_log_pow_d9x4k 9 _ _ ha (le_trans ha hya))
        (ii_inv_log_pow_d9x4k 9 _ _ (le_trans ha hya) (le_trans ha hx))).symm
    have h1 : ∫ t in (3594641 : ℝ)..y, 1 / (log t) ^ 9
        ≤ (y - 3594641) / (log (3594641 : ℝ)) ^ 9 :=
      integral_inv_log_pow_le_d9x4k 9 ha hya
    have h1' : (y - 3594641) / (log (3594641 : ℝ)) ^ 9
        ≤ y / (log (3594641 : ℝ)) ^ 9 := by
      refine div_le_div_of_nonneg_right (by linarith) (by positivity)
    have h2 : ∫ t in y..x, 1 / (log t) ^ 9 ≤ (x - y) / (log y) ^ 9 :=
      integral_inv_log_pow_le_d9x4k 9 (le_trans ha hya) hy_le_x
    have hlogy : log y = (9 / 10 : ℝ) * log x := by
      rw [hydef, Real.log_rpow hxpos]
    have hpow : (log y) ^ 9 = (9 / 10 : ℝ) ^ 9 * (log x) ^ 9 := by
      rw [hlogy, mul_pow]
    have hcoef : (x - y) / (log y) ^ 9 ≤ (10 / 9 : ℝ) ^ 9 * x / (log x) ^ 9 := by
      rw [hpow]
      have h9 : (0 : ℝ) < (9 / 10 : ℝ) ^ 9 := by positivity
      have hxL : (0 : ℝ) < (log x) ^ 9 := by positivity
      have hstep : (x - y) / ((9 / 10 : ℝ) ^ 9 * (log x) ^ 9)
          = (1 / (9 / 10 : ℝ) ^ 9) * ((x - y) / (log x) ^ 9) := by
        field_simp
      have hconst : (1 : ℝ) / (9 / 10 : ℝ) ^ 9 = (10 / 9 : ℝ) ^ 9 := by norm_num
      have hle : (x - y) / (log x) ^ 9 ≤ x / (log x) ^ 9 := by
        refine div_le_div_of_nonneg_right (by linarith) (by positivity)
      rw [hstep, hconst]
      have hxm : 0 ≤ x / (log x) ^ 9 := by positivity
      calc (10 / 9 : ℝ) ^ 9 * ((x - y) / (log x) ^ 9)
          ≤ (10 / 9 : ℝ) ^ 9 * (x / (log x) ^ 9) :=
            mul_le_mul_of_nonneg_left hle (by positivity)
        _ = (10 / 9 : ℝ) ^ 9 * x / (log x) ^ 9 := by ring
    have hrewrite : y / (log (3594641 : ℝ)) ^ 9 = x ^ ((9 : ℝ) / 10) / (log (3594641 : ℝ)) ^ 9 := by
      rw [hydef]
    rw [hsplit]
    linarith [h1, h1', h2, hcoef, hrewrite]
  · have hylt : y < (3594641 : ℝ) := lt_of_not_ge hya
    have h1 : ∫ t in (3594641 : ℝ)..x, 1 / (log t) ^ 9
        ≤ (x - 3594641) / (log (3594641 : ℝ)) ^ 9 :=
      integral_inv_log_pow_le_d9x4k 9 ha hx
    have h1' : (x - 3594641) / (log (3594641 : ℝ)) ^ 9
        ≤ x / (log (3594641 : ℝ)) ^ 9 := by
      refine div_le_div_of_nonneg_right (by linarith) (by positivity)
    have hlogy : log y = (9 / 10 : ℝ) * log x := by
      rw [hydef, Real.log_rpow hxpos]
    have hlog_lt : log y < log (3594641 : ℝ) := Real.log_lt_log hypos hylt
    rw [hlogy] at hlog_lt
    have hlogx_lt : log x ≤ (10 / 9 : ℝ) * log (3594641 : ℝ) := by linarith
    have hpow : (log x) ^ 9 ≤ (10 / 9 : ℝ) ^ 9 * (log (3594641 : ℝ)) ^ 9 := by
      have h := pow_le_pow_left₀ hLx.le hlogx_lt 9
      have hm : ((10 / 9 : ℝ) * log (3594641 : ℝ)) ^ 9
          = (10 / 9 : ℝ) ^ 9 * (log (3594641 : ℝ)) ^ 9 := mul_pow _ _ 9
      linarith
    have hcoef : (1 : ℝ) / (log (3594641 : ℝ)) ^ 9 ≤ (10 / 9 : ℝ) ^ 9 / (log x) ^ 9 := by
      have hLa9 : (0 : ℝ) < (log (3594641 : ℝ)) ^ 9 := by positivity
      have hLx9 : (0 : ℝ) < (log x) ^ 9 := by positivity
      have hmul := mul_le_mul_of_nonneg_left hpow
        (show (0 : ℝ) ≤ 1 / ((log (3594641 : ℝ)) ^ 9 * (log x) ^ 9) by positivity)
      have e1 : (1 / ((log (3594641 : ℝ)) ^ 9 * (log x) ^ 9)) * (log x) ^ 9
          = 1 / (log (3594641 : ℝ)) ^ 9 := by field_simp
      have e2 : (1 / ((log (3594641 : ℝ)) ^ 9 * (log x) ^ 9))
          * ((10 / 9 : ℝ) ^ 9 * (log (3594641 : ℝ)) ^ 9)
          = (10 / 9 : ℝ) ^ 9 / (log x) ^ 9 := by field_simp
      linarith
    have hxle : x / (log (3594641 : ℝ)) ^ 9
        ≤ (10 / 9 : ℝ) ^ 9 * x / (log x) ^ 9 := by
      have := mul_le_mul_of_nonneg_left hcoef hxpos.le
      calc x / (log (3594641 : ℝ)) ^ 9 = x * (1 / (log (3594641 : ℝ)) ^ 9) := by ring
        _ ≤ x * ((10 / 9 : ℝ) ^ 9 / (log x) ^ 9) := this
        _ = (10 / 9 : ℝ) ^ 9 * x / (log x) ^ 9 := by ring
    have hnonneg : 0 ≤ x ^ ((9 : ℝ) / 10) / (log (3594641 : ℝ)) ^ 9 := by positivity
    linarith

/-! ### The leaves -/

/-- LEAF: the Chebyshev theta lower bound with constant `1/5` over the logarithm squared, valid
for `t >= 3594641`. This is the analytic input for the small range step of the split: the tail
integral integrand is compared from below against a reciprocal logarithm with one fifth of the
theta error subtracted. -/
theorem theta_lower_eta_02 (t : ℝ) (ht : (3594641 : ℝ) ≤ t) :
    t - (1 / 5) * t / (log t) ^ 2 ≤ Chebyshev.theta t := by
  sorry

/-- LEAF: the Chebyshev theta lower bound with constant `1` over the logarithm cubed, valid for
`t >= 89967803`. This is the analytic input for the large range step of the split: the stronger
explicit bound that absorbs the tail of the truncated comparison expansion. -/
theorem theta_lower_eta_1_cube (t : ℝ) (ht : (89967803 : ℝ) ≤ t) :
    t - t / (log t) ^ 3 ≤ Chebyshev.theta t := by
  sorry

/-- LEAF: the head constant at the split point `3594641`. The prime counting function there,
minus theta there over the logarithm, is at least `18400`. This is the finite computation step
of the split: the contribution of the interval below where the analytic argument starts, one
point only. -/
theorem head_3594641 :
    (18400 : ℝ) ≤
      (Nat.primeCounting 3594641 : ℝ) - Chebyshev.theta (3594641 : ℝ) / log (3594641 : ℝ) := by
  sorry

/-- LEAF: the reciprocal logarithm squared tail estimate. The difference of the factorial
truncated antiderivative evaluated at two points with `2 <= y <= x` is at most the integral of
the reciprocal logarithm squared over the interval. This is the calculus step turning the
theta lower bound into a comparison term for the tail integral. -/
theorem integral_inv_log_sq_ge {y x : ℝ} (hy : (2 : ℝ) ≤ y) (hyx : y ≤ x) :
    (x / (log x) ^ 2 + 2 * (x / (log x) ^ 3) + 6 * (x / (log x) ^ 4) + 24 * (x / (log x) ^ 5) +
        120 * (x / (log x) ^ 6) + 720 * (x / (log x) ^ 7))
      - (y / (log y) ^ 2 + 2 * (y / (log y) ^ 3) + 6 * (y / (log y) ^ 4) + 24 * (y / (log y) ^ 5) +
        120 * (y / (log y) ^ 6) + 720 * (y / (log y) ^ 7))
      ≤ ∫ t in y..x, 1 / (log t) ^ 2 := by
  have s2 := inv_log_ibp_d9x4k 2 (a := y) (b := x) hy hyx
  have s3 := inv_log_ibp_d9x4k 3 (a := y) (b := x) hy hyx
  have s4 := inv_log_ibp_d9x4k 4 (a := y) (b := x) hy hyx
  have s5 := inv_log_ibp_d9x4k 5 (a := y) (b := x) hy hyx
  have s6 := inv_log_ibp_d9x4k 6 (a := y) (b := x) hy hyx
  have s7 := inv_log_ibp_d9x4k 7 (a := y) (b := x) hy hyx
  have hI8 : 0 ≤ ∫ t in y..x, 1 / (log t) ^ 8 := by
    refine intervalIntegral.integral_nonneg hyx (fun t ht => ?_)
    have ht1 : (1 : ℝ) < t := by linarith [ht.1]
    have hlogt : 0 < log t := Real.log_pos ht1
    exact one_div_nonneg.mpr (pow_nonneg hlogt.le 8)
  have heq : ∫ t in y..x, 1 / (log t) ^ 2
      = (x / (log x) ^ 2 + 2 * (x / (log x) ^ 3) + 6 * (x / (log x) ^ 4) +
          24 * (x / (log x) ^ 5) + 120 * (x / (log x) ^ 6) + 720 * (x / (log x) ^ 7))
        - (y / (log y) ^ 2 + 2 * (y / (log y) ^ 3) + 6 * (y / (log y) ^ 4) +
          24 * (y / (log y) ^ 5) + 120 * (y / (log y) ^ 6) + 720 * (y / (log y) ^ 7))
        + 5040 * ∫ t in y..x, 1 / (log t) ^ 8 := by
    linarith [s2, s3, s4, s5, s6, s7]
  linarith

/-- LEAF: the reciprocal logarithm to the fourth power upper estimate on `[3594641, x]`. The
integral is at most the telescoped difference of the factorial antiderivative plus an explicit
remainder term. This is the calculus step bounding the theta error contribution to the tail
integral on the small range, and on the small piece of the large range. -/
theorem integral_inv_log_pow_four_le {x : ℝ} (hx : (3594641 : ℝ) ≤ x) :
    ∫ t in (3594641 : ℝ)..x, 1 / (log t) ^ 4
      ≤ (x / (log x) ^ 4 + 4 * (x / (log x) ^ 5) + 20 * (x / (log x) ^ 6) + 120 * (x / (log x) ^ 7) +
            840 * (x / (log x) ^ 8))
        - ((3594641 : ℝ) / (log (3594641 : ℝ)) ^ 4 +
            4 * ((3594641 : ℝ) / (log (3594641 : ℝ)) ^ 5) +
            20 * ((3594641 : ℝ) / (log (3594641 : ℝ)) ^ 6) +
            120 * ((3594641 : ℝ) / (log (3594641 : ℝ)) ^ 7) +
            840 * ((3594641 : ℝ) / (log (3594641 : ℝ)) ^ 8))
        + 6720 * x ^ ((9 : ℝ) / 10) / (log (3594641 : ℝ)) ^ 9
        + 17400 * (x / (log x) ^ 9) := by
  have ha : (2 : ℝ) ≤ (3594641 : ℝ) := by norm_num
  have hLx : 0 < log x := Real.log_pos (by linarith)
  have s4 := inv_log_ibp_d9x4k 4 (a := (3594641 : ℝ)) (b := x) ha hx
  have s5 := inv_log_ibp_d9x4k 5 (a := (3594641 : ℝ)) (b := x) ha hx
  have s6 := inv_log_ibp_d9x4k 6 (a := (3594641 : ℝ)) (b := x) ha hx
  have s7 := inv_log_ibp_d9x4k 7 (a := (3594641 : ℝ)) (b := x) ha hx
  have s8 := inv_log_ibp_d9x4k 8 (a := (3594641 : ℝ)) (b := x) ha hx
  have hI9 := integral_inv_log_nine_le_d9x4k hx
  have hcoef : (6720 : ℝ) * (10 / 9 : ℝ) ^ 9 ≤ 17400 := by norm_num
  have hxx : 0 ≤ x / (log x) ^ 9 := by positivity
  have hlead : 6720 * ((10 / 9 : ℝ) ^ 9 * x / (log x) ^ 9) ≤ 17400 * (x / (log x) ^ 9) := by
    have hm := mul_le_mul_of_nonneg_right hcoef hxx
    calc 6720 * ((10 / 9 : ℝ) ^ 9 * x / (log x) ^ 9)
        = (6720 * (10 / 9 : ℝ) ^ 9) * (x / (log x) ^ 9) := by ring
      _ ≤ 17400 * (x / (log x) ^ 9) := hm
  have heq : ∫ t in (3594641 : ℝ)..x, 1 / (log t) ^ 4
      = (x / (log x) ^ 4 + 4 * (x / (log x) ^ 5) + 20 * (x / (log x) ^ 6) +
          120 * (x / (log x) ^ 7) + 840 * (x / (log x) ^ 8))
        - ((3594641 : ℝ) / (log (3594641 : ℝ)) ^ 4 +
            4 * ((3594641 : ℝ) / (log (3594641 : ℝ)) ^ 5) +
            20 * ((3594641 : ℝ) / (log (3594641 : ℝ)) ^ 6) +
            120 * ((3594641 : ℝ) / (log (3594641 : ℝ)) ^ 7) +
            840 * ((3594641 : ℝ) / (log (3594641 : ℝ)) ^ 8))
        + 6720 * ∫ t in (3594641 : ℝ)..x, 1 / (log t) ^ 9 := by
    linarith [s4, s5, s6, s7, s8]
  have h6720 : 6720 * ∫ t in (3594641 : ℝ)..x, 1 / (log t) ^ 9
      ≤ 6720 * (x ^ ((9 : ℝ) / 10) / (log (3594641 : ℝ)) ^ 9)
        + 6720 * ((10 / 9 : ℝ) ^ 9 * x / (log x) ^ 9) := by
    have := mul_le_mul_of_nonneg_left hI9 (show (0 : ℝ) ≤ 6720 by norm_num)
    linarith
  have he1 : 6720 * (x ^ ((9 : ℝ) / 10) / (log (3594641 : ℝ)) ^ 9)
      = 6720 * x ^ ((9 : ℝ) / 10) / (log (3594641 : ℝ)) ^ 9 := by ring
  rw [heq]
  linarith [h6720, hlead, he1]

/-- LEAF: the reciprocal logarithm to the fifth power upper estimate on `[3594641, x]`. The
integral is at most the telescoped difference of the factorial antiderivative plus an explicit
remainder term. This is the calculus step bounding the theta error contribution to the tail
integral on the large piece of the large range. -/
theorem integral_inv_log_pow_five_le {x : ℝ} (hx : (3594641 : ℝ) ≤ x) :
    ∫ t in (3594641 : ℝ)..x, 1 / (log t) ^ 5
      ≤ (x / (log x) ^ 5 + 5 * (x / (log x) ^ 6) + 30 * (x / (log x) ^ 7) + 210 * (x / (log x) ^ 8))
        - ((3594641 : ℝ) / (log (3594641 : ℝ)) ^ 5 +
            5 * ((3594641 : ℝ) / (log (3594641 : ℝ)) ^ 6) +
            30 * ((3594641 : ℝ) / (log (3594641 : ℝ)) ^ 7) +
            210 * ((3594641 : ℝ) / (log (3594641 : ℝ)) ^ 8))
        + 1680 * x ^ ((9 : ℝ) / 10) / (log (3594641 : ℝ)) ^ 9
        + 4360 * (x / (log x) ^ 9) := by
  have ha : (2 : ℝ) ≤ (3594641 : ℝ) := by norm_num
  have hLx : 0 < log x := Real.log_pos (by linarith)
  have s5 := inv_log_ibp_d9x4k 5 (a := (3594641 : ℝ)) (b := x) ha hx
  have s6 := inv_log_ibp_d9x4k 6 (a := (3594641 : ℝ)) (b := x) ha hx
  have s7 := inv_log_ibp_d9x4k 7 (a := (3594641 : ℝ)) (b := x) ha hx
  have s8 := inv_log_ibp_d9x4k 8 (a := (3594641 : ℝ)) (b := x) ha hx
  have hI9 := integral_inv_log_nine_le_d9x4k hx
  have hcoef : (1680 : ℝ) * (10 / 9 : ℝ) ^ 9 ≤ 4360 := by norm_num
  have hxx : 0 ≤ x / (log x) ^ 9 := by positivity
  have hlead : 1680 * ((10 / 9 : ℝ) ^ 9 * x / (log x) ^ 9) ≤ 4360 * (x / (log x) ^ 9) := by
    have hm := mul_le_mul_of_nonneg_right hcoef hxx
    calc 1680 * ((10 / 9 : ℝ) ^ 9 * x / (log x) ^ 9)
        = (1680 * (10 / 9 : ℝ) ^ 9) * (x / (log x) ^ 9) := by ring
      _ ≤ 4360 * (x / (log x) ^ 9) := hm
  have heq : ∫ t in (3594641 : ℝ)..x, 1 / (log t) ^ 5
      = (x / (log x) ^ 5 + 5 * (x / (log x) ^ 6) + 30 * (x / (log x) ^ 7) +
          210 * (x / (log x) ^ 8))
        - ((3594641 : ℝ) / (log (3594641 : ℝ)) ^ 5 +
            5 * ((3594641 : ℝ) / (log (3594641 : ℝ)) ^ 6) +
            30 * ((3594641 : ℝ) / (log (3594641 : ℝ)) ^ 7) +
            210 * ((3594641 : ℝ) / (log (3594641 : ℝ)) ^ 8))
        + 1680 * ∫ t in (3594641 : ℝ)..x, 1 / (log t) ^ 9 := by
    linarith [s5, s6, s7, s8]
  have h1680 : 1680 * ∫ t in (3594641 : ℝ)..x, 1 / (log t) ^ 9
      ≤ 1680 * (x ^ ((9 : ℝ) / 10) / (log (3594641 : ℝ)) ^ 9)
        + 1680 * ((10 / 9 : ℝ) ^ 9 * x / (log x) ^ 9) := by
    have := mul_le_mul_of_nonneg_left hI9 (show (0 : ℝ) ≤ 1680 by norm_num)
    linarith
  have he1 : 1680 * (x ^ ((9 : ℝ) / 10) / (log (3594641 : ℝ)) ^ 9)
      = 1680 * x ^ ((9 : ℝ) / 10) / (log (3594641 : ℝ)) ^ 9 := by ring
  rw [heq]
  linarith [h1680, hlead, he1]

private lemma exp_upper_w_d9x4k {u : ℝ} (hu : 0 ≤ u) {n : ℕ} (hn : u / (n.succ : ℝ) ≤ 1 / 2) :
    exp u ≤ (∑ m ∈ Finset.range n, u ^ m / m.factorial) + u ^ n / n.factorial * 2 := by
  have h := Complex.exp_bound' (x := (u : ℂ)) (n := n)
    (by rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hu]; exact hn)
  have e : Complex.exp (u : ℂ) - ∑ m ∈ Finset.range n, (u : ℂ) ^ m / (m.factorial : ℂ)
      = ((exp u - ∑ m ∈ Finset.range n, u ^ m / m.factorial : ℝ) : ℂ) := by
    push_cast; rfl
  rw [e, Complex.norm_real, Real.norm_eq_abs, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg hu] at h
  have := (abs_le.mp h).2
  linarith

private lemma log_a_bounds_d9x4k :
    (15.094 : ℝ) < log (3594641 : ℝ) ∧ log (3594641 : ℝ) < 15.1 := by
  constructor
  · rw [Real.lt_log_iff_exp_lt (by norm_num)]
    have h1u : exp 1 ≤ (2718282 / 1000000 : ℝ) := by
      have hc : (2.7182818286 : ℝ) ≤ (2718282 / 1000000 : ℝ) := by norm_num
      linarith [Real.exp_one_lt_d9]
    have h15u : exp 15 ≤ (2718282 / 1000000 : ℝ) ^ 15 := by
      rw [show (15 : ℝ) = (15 : ℕ) * 1 by norm_num, Real.exp_nat_mul]
      exact pow_le_pow_left₀ (exp_pos (1 : ℝ)).le h1u 15
    have hsu : exp (94 / 1000 : ℝ) ≤
        (∑ k ∈ Finset.range 8, ((94 / 1000 : ℝ) ^ k) / k.factorial)
          + (94 / 1000 : ℝ) ^ 8 / (8 : ℕ).factorial * 2 :=
      exp_upper_w_d9x4k (by norm_num) (n := 8) (by norm_num)
    have hsum_nonneg : 0 ≤ (∑ k ∈ Finset.range 8, ((94 / 1000 : ℝ) ^ k) / k.factorial) := by
      apply Finset.sum_nonneg
      intro k hk
      positivity
    have hsplit : (15.094 : ℝ) = 15 + 94 / 1000 := by norm_num
    rw [hsplit, Real.exp_add]
    have hprod : exp 15 * exp (94 / 1000 : ℝ) ≤ (2718282 / 1000000 : ℝ) ^ 15 *
        ((∑ k ∈ Finset.range 8, ((94 / 1000 : ℝ) ^ k) / k.factorial)
          + (94 / 1000 : ℝ) ^ 8 / (8 : ℕ).factorial * 2) := by
      gcongr
    have hnum : (2718282 / 1000000 : ℝ) ^ 15 *
        ((∑ k ∈ Finset.range 8, ((94 / 1000 : ℝ) ^ k) / k.factorial)
          + (94 / 1000 : ℝ) ^ 8 / (8 : ℕ).factorial * 2) < 3594641 := by
      norm_num [Finset.sum_range_succ, Nat.factorial]
    exact lt_of_le_of_lt hprod hnum
  · rw [Real.log_lt_iff_lt_exp (by norm_num)]
    have h1 : (2718281 / 1000000 : ℝ) ≤ exp 1 := by
      have hc : (2718281 / 1000000 : ℝ) ≤ (2.7182818283 : ℝ) := by norm_num
      linarith [Real.exp_one_gt_d9]
    have h15 : (2718281 / 1000000 : ℝ) ^ 15 ≤ exp 15 := by
      rw [show (15 : ℝ) = (15 : ℕ) * 1 by norm_num, Real.exp_nat_mul]
      exact pow_le_pow_left₀ (by norm_num) h1 15
    have hs : (∑ k ∈ Finset.range 6, ((1 / 10 : ℝ) ^ k) / k.factorial) ≤
        exp (1 / 10 : ℝ) := Real.sum_le_exp_of_nonneg (by norm_num) 6
    have hspos : 0 ≤ ∑ k ∈ Finset.range 6, ((1 / 10 : ℝ) ^ k) / k.factorial := by
      apply Finset.sum_nonneg
      intro k hk
      positivity
    have hsplit : (15.1 : ℝ) = 15 + 1 / 10 := by norm_num
    rw [hsplit, Real.exp_add]
    have hprod : (2718281 / 1000000 : ℝ) ^ 15 *
        (∑ k ∈ Finset.range 6, ((1 / 10 : ℝ) ^ k) / k.factorial) ≤
        exp 15 * exp (1 / 10 : ℝ) := by
      gcongr
    have hnum : (3594641 : ℝ) < (2718281 / 1000000 : ℝ) ^ 15 *
        (∑ k ∈ Finset.range 6, ((1 / 10 : ℝ) ^ k) / k.factorial) := by
      norm_num [Finset.sum_range_succ, Nat.factorial]
    exact lt_of_lt_of_le hnum hprod

private lemma log_b_lt_1832_d9x4k : log (89967803 : ℝ) < 18.32 := by
  rw [Real.log_lt_iff_lt_exp (by norm_num)]
  have h1 : (2718281 / 1000000 : ℝ) ≤ exp 1 := by
    have hc : (2718281 / 1000000 : ℝ) ≤ (2.7182818283 : ℝ) := by norm_num
    linarith [Real.exp_one_gt_d9]
  have h18 : (2718281 / 1000000 : ℝ) ^ 18 ≤ exp 18 := by
    rw [show (18 : ℝ) = (18 : ℕ) * 1 by norm_num, Real.exp_nat_mul]
    exact pow_le_pow_left₀ (by norm_num) h1 18
  have hs : (∑ k ∈ Finset.range 8, ((32 / 100 : ℝ) ^ k) / k.factorial) ≤
      exp (32 / 100 : ℝ) := Real.sum_le_exp_of_nonneg (by norm_num) 8
  have hspos : 0 ≤ ∑ k ∈ Finset.range 8, ((32 / 100 : ℝ) ^ k) / k.factorial := by
    apply Finset.sum_nonneg
    intro k hk
    positivity
  have hsplit : (18.32 : ℝ) = 18 + 32 / 100 := by norm_num
  rw [hsplit, Real.exp_add]
  have hprod : (2718281 / 1000000 : ℝ) ^ 18 *
      (∑ k ∈ Finset.range 8, ((32 / 100 : ℝ) ^ k) / k.factorial) ≤
      exp 18 * exp (32 / 100 : ℝ) := by
    gcongr
  have hnum : (89967803 : ℝ) < (2718281 / 1000000 : ℝ) ^ 18 *
      (∑ k ∈ Finset.range 8, ((32 / 100 : ℝ) ^ k) / k.factorial) := by
    norm_num [Finset.sum_range_succ, Nat.factorial]
  exact lt_of_lt_of_le hnum hprod

private lemma rpow_B_le_27m_d9x4k :
    (89967803 : ℝ) ^ ((9 : ℝ) / 10) ≤ 27000000 := by
  have hb : (0 : ℝ) < 89967803 := by norm_num
  rw [Real.rpow_def_of_pos hb]
  have hlog := log_b_lt_1832_d9x4k
  have harg : log (89967803 : ℝ) * (9 / 10) ≤ 17 := by linarith
  have hexp : exp (log (89967803 : ℝ) * (9 / 10)) ≤ exp 17 := Real.exp_le_exp.mpr harg
  have h17 : exp (17 : ℝ) ≤ 27000000 := by
    rw [show (17 : ℝ) = (17 : ℕ) * 1 by norm_num, Real.exp_nat_mul]
    have h1 : exp 1 ≤ (27183 / 10000 : ℝ) := by
      have hc : (2.7182818286 : ℝ) ≤ (27183 / 10000 : ℝ) := by norm_num
      linarith [Real.exp_one_lt_d9]
    have hpow := pow_le_pow_left₀ (exp_pos (1 : ℝ)).le h1 17
    have hnum : (27183 / 10000 : ℝ) ^ 17 ≤ 27000000 := by
      norm_num
    exact le_trans hpow hnum
  exact le_trans hexp h17

private lemma a_div_log_cube_le_d9x4k {x : ℝ} (hx : (3594641 : ℝ) ≤ x) :
    (3594641 : ℝ) / (log (3594641 : ℝ)) ^ 3 ≤ x / (log x) ^ 3 := by
  have hapos : (0 : ℝ) < 3594641 := by norm_num
  have hxpos : 0 < x := by linarith
  have ht0pos : 0 < log (3594641 : ℝ) := Real.log_pos (by norm_num)
  have ht0gt3 : (3 : ℝ) < log (3594641 : ℝ) := by linarith [log_a_bounds_d9x4k.1]
  have hlogx : 0 < log x := Real.log_pos (by linarith)
  set r : ℝ := (x / 3594641) ^ ((1 : ℝ) / 3) with hrdef
  have hratio : 1 ≤ x / 3594641 := by
    rw [le_div_iff₀ hapos]
    linarith
  have hr1 : 1 ≤ r := by
    rw [hrdef]
    exact Real.one_le_rpow hratio (by norm_num)
  have hrpos : 0 < r := by linarith
  have hlogdiv : log (x / 3594641) = log x - log (3594641 : ℝ) := by
    rw [Real.log_div hxpos.ne' hapos.ne']
  have hlogr : log (x / 3594641) = 3 * log r := by
    rw [hrdef, Real.log_rpow (by positivity : 0 < x / 3594641)]
    ring
  have hlog_le : log (x / 3594641) ≤ log (3594641 : ℝ) * (r - 1) := by
    have h := Real.log_le_sub_one_of_pos hrpos
    have hmul : 3 * (r - 1) ≤ log (3594641 : ℝ) * (r - 1) :=
      mul_le_mul_of_nonneg_right ht0gt3.le (by linarith)
    linarith [hlogr, h, hmul]
  have hlogx_le : log x ≤ log (3594641 : ℝ) * r := by
    have h1 : log x = log (3594641 : ℝ) + log (x / 3594641) := by linarith [hlogdiv]
    nlinarith [h1, hlog_le]
  have hcube : (log x) ^ 3 ≤ (log (3594641 : ℝ)) ^ 3 * r ^ 3 := by
    have hle := pow_le_pow_left₀ hlogx.le hlogx_le 3
    have hmul : (log (3594641 : ℝ) * r) ^ 3
        = (log (3594641 : ℝ)) ^ 3 * r ^ 3 := mul_pow _ _ 3
    linarith
  have hr3 : r ^ 3 = x / 3594641 := by
    rw [hrdef]
    have h : ((x / 3594641) ^ ((1 : ℝ) / 3)) ^ (3 : ℕ)
        = (x / 3594641) ^ ((1 : ℝ) / 3 * ((3 : ℕ) : ℝ)) :=
      (Real.rpow_mul_natCast (by positivity : (0 : ℝ) ≤ x / 3594641) ((1 : ℝ) / 3) 3).symm
    rw [h]
    have hexp : (1 : ℝ) / 3 * ((3 : ℕ) : ℝ) = 1 := by norm_num
    rw [hexp, Real.rpow_one]
  have hmul : (3594641 : ℝ) * (log x) ^ 3 ≤ x * (log (3594641 : ℝ)) ^ 3 := by
    have hm := mul_le_mul_of_nonneg_left hcube hapos.le
    have hrewrite : r ^ 3 = x / 3594641 := hr3
    have he : (3594641 : ℝ) * ((log (3594641 : ℝ)) ^ 3 * (x / 3594641))
        = x * (log (3594641 : ℝ)) ^ 3 := by
      field_simp [hapos.ne']
    rw [hrewrite] at hm
    linarith [hm, he]
  rw [div_le_div_iff₀ (by positivity : (0 : ℝ) < (log (3594641 : ℝ)) ^ 3)
    (by positivity : (0 : ℝ) < (log x) ^ 3)]
  linarith [hmul]


private lemma cmp_low_alg_d9x4k {t : ℝ} (ht : (15 : ℝ) ≤ t) :
    (1 / t + 1 / t ^ 2 + (9 / 5) * (1 / t ^ 3) + (29 / 5) * (1 / t ^ 4) +
        (116 / 5) * (1 / t ^ 5) + 116 * (1 / t ^ 6) + 696 * (1 / t ^ 7) -
        168 * (1 / t ^ 8) - 3480 * (1 / t ^ 9))
      - 1 / (t - 1 - 1 / t)
      ≥ (-1 / 5 + 14 / (5 * t) + 91 / (5 * t ^ 2) + 108 / t ^ 3 + 683 / t ^ 4 -
          192 / t ^ 5 - 3480 / t ^ 6) / t ^ 3 := by
  have htpos : 0 < t := by linarith
  have hv0 : 0 ≤ 1 / t := by positivity
  have hv15 : 1 / t ≤ 1 / 15 := one_div_le_one_div_of_le (by norm_num : (0:ℝ) < 15) ht
  have hsq : (1 / t) ^ 2 ≤ (1 / t) / 15 := by
    have hm := mul_nonneg hv0 (sub_nonneg.mpr hv15)
    nlinarith
  have hd : 0 < 1 - 1 / t - (1 / t) ^ 2 := by
    nlinarith [hv0, hv15, hsq]
  have hdenpos : 0 < t - 1 - 1 / t := by
    have he : t - 1 - 1 / t = t * (1 - 1 / t - (1 / t) ^ 2) := by
      field_simp
    rw [he]
    positivity
  have hquad : -1 - t + t ^ 2 ≠ 0 := by nlinarith
  have hquad2 : t ^ 2 - t - 1 ≠ 0 := by nlinarith
  have hquad3 : t * (t - 1) - 1 ≠ 0 := by nlinarith
  have hkey : t ^ 3 * (1 / (t - 1 - 1 / t) - 1 / t - 1 / t ^ 2)
      = (2 + 1 / t) / (1 - 1 / t - (1 / t) ^ 2) := by
    have hden : t - 1 - 1 / t ≠ 0 := hdenpos.ne'
    have hdne : 1 - 1 / t - (1 / t) ^ 2 ≠ 0 := hd.ne'
    field_simp [hquad, hquad2, hquad3, htpos.ne']
    try ring_nf
  have hpoly : (2 + 1 / t) / (1 - 1 / t - (1 / t) ^ 2)
      = 2 + 3 * (1 / t) + 5 * (1 / t) ^ 2 + 8 * (1 / t) ^ 3 + 13 * (1 / t) ^ 4
        + (1 / t) ^ 5 * (21 + 13 * (1 / t)) / (1 - 1 / t - (1 / t) ^ 2) := by
    have hdne : 1 - 1 / t - (1 / t) ^ 2 ≠ 0 := hd.ne'
    field_simp [hquad, hquad2, hquad3, htpos.ne']
    try ring_nf
  have hrem : (1 / t) ^ 5 * (21 + 13 * (1 / t)) / (1 - 1 / t - (1 / t) ^ 2)
      ≤ 24 * (1 / t) ^ 5 := by
    rw [div_le_iff₀ hd]
    have hineq : 21 + 13 * (1 / t) ≤ 24 * (1 - 1 / t - (1 / t) ^ 2) := by
      nlinarith [hv0, hv15, hsq]
    have h5 : 0 ≤ (1 / t) ^ 5 := by positivity
    have hm := mul_le_mul_of_nonneg_left hineq h5
    have he : (1 / t) ^ 5 * (24 * (1 - 1 / t - (1 / t) ^ 2))
        = 24 * (1 / t) ^ 5 * (1 - 1 / t - (1 / t) ^ 2) := by ring
    linarith
  have hdiff : (1 / t + 1 / t ^ 2 + (9 / 5) * (1 / t ^ 3) + (29 / 5) * (1 / t ^ 4) +
        (116 / 5) * (1 / t ^ 5) + 116 * (1 / t ^ 6) + 696 * (1 / t ^ 7) -
        168 * (1 / t ^ 8) - 3480 * (1 / t ^ 9))
      - 1 / (t - 1 - 1 / t)
      - (-1 / 5 + 14 / (5 * t) + 91 / (5 * t ^ 2) + 108 / t ^ 3 + 683 / t ^ 4 -
          192 / t ^ 5 - 3480 / t ^ 6) / t ^ 3
      = (24 * (1 / t) ^ 5 - (1 / t) ^ 5 * (21 + 13 * (1 / t)) / (1 - 1 / t - (1 / t) ^ 2)) / t ^ 3 := by
    have hden : t - 1 - 1 / t ≠ 0 := hdenpos.ne'
    have hdne : 1 - 1 / t - (1 / t) ^ 2 ≠ 0 := hd.ne'
    field_simp [hquad, hquad2, hquad3, htpos.ne']
    try ring_nf
  have hnum : 0 ≤ 24 * (1 / t) ^ 5 - (1 / t) ^ 5 * (21 + 13 * (1 / t)) / (1 - 1 / t - (1 / t) ^ 2) := by
    linarith
  have hnonneg : 0 ≤ (24 * (1 / t) ^ 5 - (1 / t) ^ 5 * (21 + 13 * (1 / t)) / (1 - 1 / t - (1 / t) ^ 2)) / t ^ 3 :=
    div_nonneg hnum (by positivity)
  linarith [hdiff, hnonneg]

private lemma cmp_low_R_ge_d9x4k {t : ℝ} (h15 : (15 : ℝ) ≤ t) (h18 : t ≤ 18.32) :
    (-1 / 5 + 14 / (5 * t) + 91 / (5 * t ^ 2) + 108 / t ^ 3 + 683 / t ^ 4 -
        192 / t ^ 5 - 3480 / t ^ 6) ≥ 3 / 100 := by
  have htpos : 0 < t := by linarith
  have hlo : (1 / 18.32 : ℝ) ≤ 1 / t := one_div_le_one_div_of_le htpos h18
  have hhi : 1 / t ≤ 1 / 15 := one_div_le_one_div_of_le (by norm_num) h15
  have hv0 : 0 ≤ 1 / t := by positivity
  have hlo0 : (0 : ℝ) ≤ 1 / 18.32 := by positivity
  have p2 : (1 / 18.32 : ℝ) ^ 2 ≤ (1 / t) ^ 2 := pow_le_pow_left₀ hlo0 hlo 2
  have p3 : (1 / 18.32 : ℝ) ^ 3 ≤ (1 / t) ^ 3 := pow_le_pow_left₀ hlo0 hlo 3
  have p4 : (1 / 18.32 : ℝ) ^ 4 ≤ (1 / t) ^ 4 := pow_le_pow_left₀ hlo0 hlo 4
  have q5 : (1 / t) ^ 5 ≤ (1 / 15 : ℝ) ^ 5 := pow_le_pow_left₀ hv0 hhi 5
  have q6 : (1 / t) ^ 6 ≤ (1 / 15 : ℝ) ^ 6 := pow_le_pow_left₀ hv0 hhi 6
  have e1 : 14 / (5 * t) = (14 / 5) * (1 / t) := by ring
  have e2 : 91 / (5 * t ^ 2) = (91 / 5) * (1 / t) ^ 2 := by field_simp
  have e3 : 108 / t ^ 3 = 108 * (1 / t) ^ 3 := by field_simp
  have e4 : 683 / t ^ 4 = 683 * (1 / t) ^ 4 := by field_simp
  have e5 : 192 / t ^ 5 = 192 * (1 / t) ^ 5 := by field_simp
  have e6 : 3480 / t ^ 6 = 3480 * (1 / t) ^ 6 := by field_simp
  rw [e1, e2, e3, e4, e5, e6]
  have h1 : (14 / 5 : ℝ) * (1 / 18.32) ≤ (14 / 5) * (1 / t) :=
    mul_le_mul_of_nonneg_left hlo (by norm_num)
  have h2 : (91 / 5 : ℝ) * (1 / 18.32) ^ 2 ≤ (91 / 5) * (1 / t) ^ 2 :=
    mul_le_mul_of_nonneg_left p2 (by norm_num)
  have h3 : (108 : ℝ) * (1 / 18.32) ^ 3 ≤ 108 * (1 / t) ^ 3 :=
    mul_le_mul_of_nonneg_left p3 (by norm_num)
  have h4 : (683 : ℝ) * (1 / 18.32) ^ 4 ≤ 683 * (1 / t) ^ 4 :=
    mul_le_mul_of_nonneg_left p4 (by norm_num)
  have h5 : 192 * (1 / t) ^ 5 ≤ 192 * (1 / 15) ^ 5 :=
    mul_le_mul_of_nonneg_left q5 (by norm_num)
  have h6 : 3480 * (1 / t) ^ 6 ≤ 3480 * (1 / 15) ^ 6 :=
    mul_le_mul_of_nonneg_left q6 (by norm_num)
  have hconst : (3 / 100 : ℝ) ≤ -1/5 + (14/5)*(1/18.32) + (91/5)*(1/18.32)^2
      + 108*(1/18.32)^3 + 683*(1/18.32)^4 - 192*(1/15)^5 - 3480*(1/15)^6 := by norm_num
  linarith

private lemma cmp_high_alg_d9x4k {t : ℝ} (ht : (15 : ℝ) ≤ t) :
    (1 / t + 1 / t ^ 2 + 2 * (1 / t ^ 3) + 5 * (1 / t ^ 4) + 23 * (1 / t ^ 5) +
        115 * (1 / t ^ 6) + 690 * (1 / t ^ 7) - 210 * (1 / t ^ 8) - 4360 * (1 / t ^ 9))
      - 1 / (t - 1 - 1 / t)
      ≥ 2 / t ^ 4 := by
  have htpos : 0 < t := by linarith
  have hv0 : 0 ≤ 1 / t := by positivity
  have hv15 : 1 / t ≤ 1 / 15 := one_div_le_one_div_of_le (by norm_num : (0:ℝ) < 15) ht
  have hsq : (1 / t) ^ 2 ≤ (1 / t) / 15 := by
    have hm := mul_nonneg hv0 (sub_nonneg.mpr hv15)
    nlinarith
  have hd : 0 < 1 - 1 / t - (1 / t) ^ 2 := by nlinarith [hv0, hv15, hsq]
  have hdenpos : 0 < t - 1 - 1 / t := by
    have he : t - 1 - 1 / t = t * (1 - 1 / t - (1 / t) ^ 2) := by
      field_simp
    rw [he]
    positivity
  have hquad : -1 - t + t ^ 2 ≠ 0 := by nlinarith
  have hquad2 : t ^ 2 - t - 1 ≠ 0 := by nlinarith
  have hquad3 : t * (t - 1) - 1 ≠ 0 := by nlinarith
  have hkey : t ^ 3 * (1 / (t - 1 - 1 / t) - 1 / t - 1 / t ^ 2)
      = (2 + 1 / t) / (1 - 1 / t - (1 / t) ^ 2) := by
    have hden : t - 1 - 1 / t ≠ 0 := hdenpos.ne'
    have hdne : 1 - 1 / t - (1 / t) ^ 2 ≠ 0 := hd.ne'
    field_simp [hquad, hquad2, hquad3, htpos.ne']
    try ring_nf
  have hpoly : (2 + 1 / t) / (1 - 1 / t - (1 / t) ^ 2)
      = 2 + 3 * (1 / t) + 5 * (1 / t) ^ 2 + 8 * (1 / t) ^ 3 + 13 * (1 / t) ^ 4
        + (1 / t) ^ 5 * (21 + 13 * (1 / t)) / (1 - 1 / t - (1 / t) ^ 2) := by
    have hdne : 1 - 1 / t - (1 / t) ^ 2 ≠ 0 := hd.ne'
    field_simp [hquad, hquad2, hquad3, htpos.ne']
    try ring_nf
  have hrem : (1 / t) ^ 5 * (21 + 13 * (1 / t)) / (1 - 1 / t - (1 / t) ^ 2)
      ≤ 24 * (1 / t) ^ 5 := by
    rw [div_le_iff₀ hd]
    have hineq : 21 + 13 * (1 / t) ≤ 24 * (1 - 1 / t - (1 / t) ^ 2) := by
      nlinarith [hv0, hv15, hsq]
    have h5 : 0 ≤ (1 / t) ^ 5 := by positivity
    have hm := mul_le_mul_of_nonneg_left hineq h5
    have he : (1 / t) ^ 5 * (24 * (1 - 1 / t - (1 / t) ^ 2))
        = 24 * (1 / t) ^ 5 * (1 - 1 / t - (1 / t) ^ 2) := by ring
    linarith
  have hR : (2 * (1 / t) + 18 * (1 / t) ^ 2 + 107 * (1 / t) ^ 3 + 677 * (1 / t) ^ 4 -
      234 * (1 / t) ^ 5 - 4360 * (1 / t) ^ 6) ≥ 2 / t := by
    have hbracket : 0 ≤ 18 * (1 / t) + 107 * (1 / t) ^ 2 + 677 * (1 / t) ^ 3 -
        234 * (1 / t) ^ 4 - 4360 * (1 / t) ^ 5 := by
      have n3 : (1 / t) ^ 3 ≤ (1 / 15 : ℝ) ^ 3 := pow_le_pow_left₀ hv0 hv15 3
      have n4 : (1 / t) ^ 4 ≤ (1 / 15 : ℝ) ^ 4 := pow_le_pow_left₀ hv0 hv15 4
      have h234 : 234 * (1 / 15 : ℝ) ^ 3 ≤ 1 := by norm_num
      have h4360 : 4360 * (1 / 15 : ℝ) ^ 4 ≤ 1 := by norm_num
      have hb3 : 234 * (1 / t) ^ 3 ≤ 234 * (1 / 15 : ℝ) ^ 3 :=
        mul_le_mul_of_nonneg_left n3 (by norm_num)
      have hb4 : 4360 * (1 / t) ^ 4 ≤ 4360 * (1 / 15 : ℝ) ^ 4 :=
        mul_le_mul_of_nonneg_left n4 (by norm_num)
      have hsum : 234 * (1 / t) ^ 3 + 4360 * (1 / t) ^ 4 ≤ 2 := by linarith
      have hm := mul_le_mul_of_nonneg_left hsum hv0
      have he : (1 / t) * (234 * (1 / t) ^ 3 + 4360 * (1 / t) ^ 4)
          = 234 * (1 / t) ^ 4 + 4360 * (1 / t) ^ 5 := by ring
      have hpos : 0 ≤ 107 * (1 / t) ^ 2 + 677 * (1 / t) ^ 3 := by positivity
      nlinarith [hm, he, hpos, hv0]
    have hmul := mul_le_mul_of_nonneg_left hbracket hv0
    have he : (1 / t) * (18 * (1 / t) + 107 * (1 / t) ^ 2 + 677 * (1 / t) ^ 3 -
        234 * (1 / t) ^ 4 - 4360 * (1 / t) ^ 5)
        = 18 * (1 / t) ^ 2 + 107 * (1 / t) ^ 3 + 677 * (1 / t) ^ 4 -
          234 * (1 / t) ^ 5 - 4360 * (1 / t) ^ 6 := by ring
    have h2t : (2 : ℝ) / t = 2 * (1 / t) := by ring
    linarith [hmul, he, h2t]
  have hdiff : (1 / t + 1 / t ^ 2 + 2 * (1 / t ^ 3) + 5 * (1 / t ^ 4) + 23 * (1 / t ^ 5) +
        115 * (1 / t ^ 6) + 690 * (1 / t ^ 7) - 210 * (1 / t ^ 8) - 4360 * (1 / t ^ 9))
      - 1 / (t - 1 - 1 / t)
      - (2 * (1 / t) + 18 * (1 / t) ^ 2 + 107 * (1 / t) ^ 3 + 677 * (1 / t) ^ 4 -
          234 * (1 / t) ^ 5 - 4360 * (1 / t) ^ 6) / t ^ 3
      = (24 * (1 / t) ^ 5 - (1 / t) ^ 5 * (21 + 13 * (1 / t)) / (1 - 1 / t - (1 / t) ^ 2)) / t ^ 3 := by
    have hden : t - 1 - 1 / t ≠ 0 := hdenpos.ne'
    have hdne : 1 - 1 / t - (1 / t) ^ 2 ≠ 0 := hd.ne'
    field_simp [hquad, hquad2, hquad3, htpos.ne']
    try ring_nf
  have hnum : 0 ≤ 24 * (1 / t) ^ 5 - (1 / t) ^ 5 * (21 + 13 * (1 / t)) / (1 - 1 / t - (1 / t) ^ 2) := by
    linarith
  have hnonneg : 0 ≤ (24 * (1 / t) ^ 5 - (1 / t) ^ 5 * (21 + 13 * (1 / t)) / (1 - 1 / t - (1 / t) ^ 2)) / t ^ 3 :=
    div_nonneg hnum (by positivity)
  have hRt : (2 * (1 / t) + 18 * (1 / t) ^ 2 + 107 * (1 / t) ^ 3 + 677 * (1 / t) ^ 4 -
      234 * (1 / t) ^ 5 - 4360 * (1 / t) ^ 6) / t ^ 3 ≥ (2 / t) / t ^ 3 :=
    div_le_div_of_nonneg_right hR (by positivity)
  have he : (2 / t) / t ^ 3 = 2 / t ^ 4 := by field_simp
  linarith [hdiff, hnonneg, hRt, he]

private lemma cmp_base_C_ge_d9x4k :
    (-29 : ℝ) ≤ 18400 -
          ((3594641 : ℝ) / (log (3594641 : ℝ)) ^ 2 +
            2 * ((3594641 : ℝ) / (log (3594641 : ℝ)) ^ 3) +
            6 * ((3594641 : ℝ) / (log (3594641 : ℝ)) ^ 4) +
            24 * ((3594641 : ℝ) / (log (3594641 : ℝ)) ^ 5) +
            120 * ((3594641 : ℝ) / (log (3594641 : ℝ)) ^ 6) +
            720 * ((3594641 : ℝ) / (log (3594641 : ℝ)) ^ 7)) +
          (1 / 5) *
            ((3594641 : ℝ) / (log (3594641 : ℝ)) ^ 4 +
              4 * ((3594641 : ℝ) / (log (3594641 : ℝ)) ^ 5) +
              20 * ((3594641 : ℝ) / (log (3594641 : ℝ)) ^ 6) +
              120 * ((3594641 : ℝ) / (log (3594641 : ℝ)) ^ 7) +
              840 * ((3594641 : ℝ) / (log (3594641 : ℝ)) ^ 8)) := by
  obtain ⟨ht0lo, ht0hi⟩ := log_a_bounds_d9x4k
  have ht0pos : 0 < log (3594641 : ℝ) := Real.log_pos (by norm_num)
  have hp2 : (15.094 : ℝ) ^ 2 < (log (3594641 : ℝ)) ^ 2 :=
    pow_lt_pow_left₀ ht0lo (by norm_num) (by decide : (2 : ℕ) ≠ 0)
  have hp3 : (15.094 : ℝ) ^ 3 < (log (3594641 : ℝ)) ^ 3 :=
    pow_lt_pow_left₀ ht0lo (by norm_num) (by decide : (3 : ℕ) ≠ 0)
  have hp4 : (15.094 : ℝ) ^ 4 < (log (3594641 : ℝ)) ^ 4 :=
    pow_lt_pow_left₀ ht0lo (by norm_num) (by decide : (4 : ℕ) ≠ 0)
  have hp5 : (15.094 : ℝ) ^ 5 < (log (3594641 : ℝ)) ^ 5 :=
    pow_lt_pow_left₀ ht0lo (by norm_num) (by decide : (5 : ℕ) ≠ 0)
  have hK2 : (3594641 : ℝ) / (log (3594641 : ℝ)) ^ 2 < 15778 := by
    rw [div_lt_iff₀ (pow_pos ht0pos 2)]
    nlinarith [hp2]
  have hB2 : 1 + 2 / log (3594641 : ℝ) + 6 / (log (3594641 : ℝ)) ^ 2 +
      24 / (log (3594641 : ℝ)) ^ 3 + 120 / (log (3594641 : ℝ)) ^ 4 +
      720 / (log (3594641 : ℝ)) ^ 5 < 1.16907 := by
    have h1 : 2 / log (3594641 : ℝ) < 0.13251 := by
      rw [div_lt_iff₀ ht0pos]
      linarith
    have h2 : 6 / (log (3594641 : ℝ)) ^ 2 < 0.02634 := by
      rw [div_lt_iff₀ (pow_pos ht0pos 2)]
      nlinarith [hp2]
    have h3 : 24 / (log (3594641 : ℝ)) ^ 3 < 0.00698 := by
      rw [div_lt_iff₀ (pow_pos ht0pos 3)]
      nlinarith [hp3]
    have h4 : 120 / (log (3594641 : ℝ)) ^ 4 < 0.00232 := by
      rw [div_lt_iff₀ (pow_pos ht0pos 4)]
      nlinarith [hp4]
    have h5 : 720 / (log (3594641 : ℝ)) ^ 5 < 0.00092 := by
      rw [div_lt_iff₀ (pow_pos ht0pos 5)]
      nlinarith [hp5]
    linarith
  have hA2fac : ((3594641 : ℝ) / (log (3594641 : ℝ)) ^ 2 +
      2 * ((3594641 : ℝ) / (log (3594641 : ℝ)) ^ 3) +
      6 * ((3594641 : ℝ) / (log (3594641 : ℝ)) ^ 4) +
      24 * ((3594641 : ℝ) / (log (3594641 : ℝ)) ^ 5) +
      120 * ((3594641 : ℝ) / (log (3594641 : ℝ)) ^ 6) +
      720 * ((3594641 : ℝ) / (log (3594641 : ℝ)) ^ 7))
      = ((3594641 : ℝ) / (log (3594641 : ℝ)) ^ 2) *
        (1 + 2 / log (3594641 : ℝ) + 6 / (log (3594641 : ℝ)) ^ 2 +
          24 / (log (3594641 : ℝ)) ^ 3 + 120 / (log (3594641 : ℝ)) ^ 4 +
          720 / (log (3594641 : ℝ)) ^ 5) := by
    field_simp
    try ring
  have hA2lt : ((3594641 : ℝ) / (log (3594641 : ℝ)) ^ 2 +
      2 * ((3594641 : ℝ) / (log (3594641 : ℝ)) ^ 3) +
      6 * ((3594641 : ℝ) / (log (3594641 : ℝ)) ^ 4) +
      24 * ((3594641 : ℝ) / (log (3594641 : ℝ)) ^ 5) +
      120 * ((3594641 : ℝ) / (log (3594641 : ℝ)) ^ 6) +
      720 * ((3594641 : ℝ) / (log (3594641 : ℝ)) ^ 7)) < 18446 := by
    rw [hA2fac]
    have hK2pos : 0 < (3594641 : ℝ) / (log (3594641 : ℝ)) ^ 2 :=
      div_pos (by norm_num) (pow_pos ht0pos 2)
    have hm1 := mul_lt_mul_of_pos_left hB2 hK2pos
    have hm2 := mul_lt_mul_of_pos_right hK2 (by norm_num : (0 : ℝ) < 1.16907)
    have hm3 : (15778 : ℝ) * 1.16907 < 18446 := by norm_num
    linarith
  have hA4fac : ((3594641 : ℝ) / (log (3594641 : ℝ)) ^ 4 +
      4 * ((3594641 : ℝ) / (log (3594641 : ℝ)) ^ 5) +
      20 * ((3594641 : ℝ) / (log (3594641 : ℝ)) ^ 6) +
      120 * ((3594641 : ℝ) / (log (3594641 : ℝ)) ^ 7) +
      840 * ((3594641 : ℝ) / (log (3594641 : ℝ)) ^ 8))
      = ((3594641 : ℝ) / (log (3594641 : ℝ)) ^ 4) *
        (1 + 4 / log (3594641 : ℝ) + 20 / (log (3594641 : ℝ)) ^ 2 +
          120 / (log (3594641 : ℝ)) ^ 3 + 840 / (log (3594641 : ℝ)) ^ 4) := by
    field_simp
    try ring
  have hA4gt : (17 : ℝ) < (1 / 5) *
      ((3594641 : ℝ) / (log (3594641 : ℝ)) ^ 4 +
        4 * ((3594641 : ℝ) / (log (3594641 : ℝ)) ^ 5) +
        20 * ((3594641 : ℝ) / (log (3594641 : ℝ)) ^ 6) +
        120 * ((3594641 : ℝ) / (log (3594641 : ℝ)) ^ 7) +
        840 * ((3594641 : ℝ) / (log (3594641 : ℝ)) ^ 8)) := by
    rw [hA4fac]
    have h69 : (69 : ℝ) < (3594641 : ℝ) / (log (3594641 : ℝ)) ^ 4 := by
      rw [lt_div_iff₀ (pow_pos ht0pos 4)]
      have hq4 : (log (3594641 : ℝ)) ^ 4 < (15.1 : ℝ) ^ 4 :=
        pow_lt_pow_left₀ ht0hi ht0pos.le (by decide : (4 : ℕ) ≠ 0)
      have hnum : (69 : ℝ) * (15.1 : ℝ) ^ 4 < 3594641 := by norm_num
      have hm := mul_lt_mul_of_pos_left hq4 (by norm_num : (0 : ℝ) < 69)
      linarith
    have h4div : (1 / 4 : ℝ) < 4 / log (3594641 : ℝ) := by
      rw [lt_div_iff₀ ht0pos]
      linarith
    have hbr : (5 / 4 : ℝ) < 1 + 4 / log (3594641 : ℝ) +
        20 / (log (3594641 : ℝ)) ^ 2 + 120 / (log (3594641 : ℝ)) ^ 3 +
        840 / (log (3594641 : ℝ)) ^ 4 := by
      have he1 : 0 ≤ 20 / (log (3594641 : ℝ)) ^ 2 :=
        (div_pos (by norm_num) (pow_pos ht0pos 2)).le
      have he2 : 0 ≤ 120 / (log (3594641 : ℝ)) ^ 3 :=
        (div_pos (by norm_num) (pow_pos ht0pos 3)).le
      have he3 : 0 ≤ 840 / (log (3594641 : ℝ)) ^ 4 :=
        (div_pos (by norm_num) (pow_pos ht0pos 4)).le
      have hextra : 0 ≤ 20 / (log (3594641 : ℝ)) ^ 2 + 120 / (log (3594641 : ℝ)) ^ 3 +
          840 / (log (3594641 : ℝ)) ^ 4 := by linarith
      linarith
    have ha4pos : 0 < (3594641 : ℝ) / (log (3594641 : ℝ)) ^ 4 :=
      div_pos (by norm_num) (pow_pos ht0pos 4)
    have hstep1 : ((3594641 : ℝ) / (log (3594641 : ℝ)) ^ 4) * (5 / 4) <
        ((3594641 : ℝ) / (log (3594641 : ℝ)) ^ 4) *
          (1 + 4 / log (3594641 : ℝ) + 20 / (log (3594641 : ℝ)) ^ 2 +
            120 / (log (3594641 : ℝ)) ^ 3 + 840 / (log (3594641 : ℝ)) ^ 4) :=
      mul_lt_mul_of_pos_left hbr ha4pos
    have hstep2 : (69 : ℝ) * (5 / 4) <
        ((3594641 : ℝ) / (log (3594641 : ℝ)) ^ 4) * (5 / 4) :=
      mul_lt_mul_of_pos_right h69 (by norm_num : (0 : ℝ) < 5 / 4)
    have hchain : (69 : ℝ) * (5 / 4) <
        ((3594641 : ℝ) / (log (3594641 : ℝ)) ^ 4) *
          (1 + 4 / log (3594641 : ℝ) + 20 / (log (3594641 : ℝ)) ^ 2 +
            120 / (log (3594641 : ℝ)) ^ 3 + 840 / (log (3594641 : ℝ)) ^ 4) :=
      lt_trans hstep2 hstep1
    have hmul := mul_lt_mul_of_pos_left hchain (by norm_num : (0 : ℝ) < 1 / 5)
    have hlow : (17 : ℝ) < (1 / 5) * ((69 : ℝ) * (5 / 4)) := by norm_num
    linarith
  linarith [hA2lt, hA4gt]

/-- LEAF: the final comparison on the small range. On `[3594641, 89967803]` the shifted
logarithm denominator bound is at most the explicit comparison expression produced by the theta
lower bound and the two integral estimates. This is the algebraic closing step of the split on
the small range. -/
theorem final_cmp_low {x : ℝ} (h1 : (3594641 : ℝ) ≤ x) (h2 : x ≤ (89967803 : ℝ)) :
    x / (log x - 1 - 1 / log x)
      ≤ x / log x + x / (log x) ^ 2 + (9 / 5) * (x / (log x) ^ 3) + (29 / 5) * (x / (log x) ^ 4) +
        (116 / 5) * (x / (log x) ^ 5) + 116 * (x / (log x) ^ 6) + 696 * (x / (log x) ^ 7) -
        168 * (x / (log x) ^ 8) - 3480 * (x / (log x) ^ 9) -
        1344 * x ^ ((9 : ℝ) / 10) / (log (3594641 : ℝ)) ^ 9 +
        (18400 -
          ((3594641 : ℝ) / (log (3594641 : ℝ)) ^ 2 + 2 * ((3594641 : ℝ) / (log (3594641 : ℝ)) ^ 3) +
            6 * ((3594641 : ℝ) / (log (3594641 : ℝ)) ^ 4) +
            24 * ((3594641 : ℝ) / (log (3594641 : ℝ)) ^ 5) +
            120 * ((3594641 : ℝ) / (log (3594641 : ℝ)) ^ 6) +
            720 * ((3594641 : ℝ) / (log (3594641 : ℝ)) ^ 7))
          + (1 / 5) *
            ((3594641 : ℝ) / (log (3594641 : ℝ)) ^ 4 + 4 * ((3594641 : ℝ) / (log (3594641 : ℝ)) ^ 5) +
              20 * ((3594641 : ℝ) / (log (3594641 : ℝ)) ^ 6) +
              120 * ((3594641 : ℝ) / (log (3594641 : ℝ)) ^ 7) +
              840 * ((3594641 : ℝ) / (log (3594641 : ℝ)) ^ 8))) := by
  obtain ⟨ht0lo, ht0hi⟩ := log_a_bounds_d9x4k
  have hblog := log_b_lt_1832_d9x4k
  have hapos : (0 : ℝ) < 3594641 := by norm_num
  have hxpos : 0 < x := by linarith
  have ht0pos : 0 < log (3594641 : ℝ) := Real.log_pos (by norm_num)
  have hlogxpos : 0 < log x := Real.log_pos (by linarith)
  have ht15 : (15 : ℝ) ≤ log x := by
    have h := Real.log_le_log hapos h1
    linarith
  have ht18 : log x ≤ 18.32 := by
    have h := Real.log_le_log hxpos h2
    linarith
  have hp2 : (15.094 : ℝ) ^ 2 < (log (3594641 : ℝ)) ^ 2 :=
    pow_lt_pow_left₀ ht0lo (by norm_num) (by decide : (2 : ℕ) ≠ 0)
  have hp3 : (15.094 : ℝ) ^ 3 < (log (3594641 : ℝ)) ^ 3 :=
    pow_lt_pow_left₀ ht0lo (by norm_num) (by decide : (3 : ℕ) ≠ 0)
  have hp4 : (15.094 : ℝ) ^ 4 < (log (3594641 : ℝ)) ^ 4 :=
    pow_lt_pow_left₀ ht0lo (by norm_num) (by decide : (4 : ℕ) ≠ 0)
  have hp5 : (15.094 : ℝ) ^ 5 < (log (3594641 : ℝ)) ^ 5 :=
    pow_lt_pow_left₀ ht0lo (by norm_num) (by decide : (5 : ℕ) ≠ 0)
  have hK2 : (3594641 : ℝ) / (log (3594641 : ℝ)) ^ 2 < 15778 := by
    rw [div_lt_iff₀ (by positivity)]
    nlinarith [hp2]
  have hB2 : 1 + 2 / log (3594641 : ℝ) + 6 / (log (3594641 : ℝ)) ^ 2 +
      24 / (log (3594641 : ℝ)) ^ 3 + 120 / (log (3594641 : ℝ)) ^ 4 +
      720 / (log (3594641 : ℝ)) ^ 5 < 1.16907 := by
    have h1 : 2 / log (3594641 : ℝ) < 0.13251 := by
      rw [div_lt_iff₀ ht0pos]
      linarith
    have h2 : 6 / (log (3594641 : ℝ)) ^ 2 < 0.02634 := by
      rw [div_lt_iff₀ (by positivity)]
      nlinarith [hp2]
    have h3 : 24 / (log (3594641 : ℝ)) ^ 3 < 0.00698 := by
      rw [div_lt_iff₀ (by positivity)]
      nlinarith [hp3]
    have h4 : 120 / (log (3594641 : ℝ)) ^ 4 < 0.00232 := by
      rw [div_lt_iff₀ (by positivity)]
      nlinarith [hp4]
    have h5 : 720 / (log (3594641 : ℝ)) ^ 5 < 0.00092 := by
      rw [div_lt_iff₀ (by positivity)]
      nlinarith [hp5]
    linarith
  have hA2fac : ((3594641 : ℝ) / (log (3594641 : ℝ)) ^ 2 +
      2 * ((3594641 : ℝ) / (log (3594641 : ℝ)) ^ 3) +
      6 * ((3594641 : ℝ) / (log (3594641 : ℝ)) ^ 4) +
      24 * ((3594641 : ℝ) / (log (3594641 : ℝ)) ^ 5) +
      120 * ((3594641 : ℝ) / (log (3594641 : ℝ)) ^ 6) +
      720 * ((3594641 : ℝ) / (log (3594641 : ℝ)) ^ 7))
      = ((3594641 : ℝ) / (log (3594641 : ℝ)) ^ 2) *
        (1 + 2 / log (3594641 : ℝ) + 6 / (log (3594641 : ℝ)) ^ 2 +
          24 / (log (3594641 : ℝ)) ^ 3 + 120 / (log (3594641 : ℝ)) ^ 4 +
          720 / (log (3594641 : ℝ)) ^ 5) := by
    field_simp
    try ring
  have hA2lt : ((3594641 : ℝ) / (log (3594641 : ℝ)) ^ 2 +
      2 * ((3594641 : ℝ) / (log (3594641 : ℝ)) ^ 3) +
      6 * ((3594641 : ℝ) / (log (3594641 : ℝ)) ^ 4) +
      24 * ((3594641 : ℝ) / (log (3594641 : ℝ)) ^ 5) +
      120 * ((3594641 : ℝ) / (log (3594641 : ℝ)) ^ 6) +
      720 * ((3594641 : ℝ) / (log (3594641 : ℝ)) ^ 7)) < 18446 := by
    rw [hA2fac]
    have hK2pos : 0 < (3594641 : ℝ) / (log (3594641 : ℝ)) ^ 2 :=
      div_pos (by norm_num) (pow_pos ht0pos 2)
    have hm1 := mul_lt_mul_of_pos_left hB2 hK2pos
    have hm2 := mul_lt_mul_of_pos_right hK2 (by norm_num : (0 : ℝ) < 1.16907)
    have hm3 : (15778 : ℝ) * 1.16907 < 18446 := by norm_num
    linarith
  have hA4fac : ((3594641 : ℝ) / (log (3594641 : ℝ)) ^ 4 +
      4 * ((3594641 : ℝ) / (log (3594641 : ℝ)) ^ 5) +
      20 * ((3594641 : ℝ) / (log (3594641 : ℝ)) ^ 6) +
      120 * ((3594641 : ℝ) / (log (3594641 : ℝ)) ^ 7) +
      840 * ((3594641 : ℝ) / (log (3594641 : ℝ)) ^ 8))
      = ((3594641 : ℝ) / (log (3594641 : ℝ)) ^ 4) *
        (1 + 4 / log (3594641 : ℝ) + 20 / (log (3594641 : ℝ)) ^ 2 +
          120 / (log (3594641 : ℝ)) ^ 3 + 840 / (log (3594641 : ℝ)) ^ 4) := by
    field_simp
    try ring
  have hA4gt : (17 : ℝ) < (1 / 5) *
      ((3594641 : ℝ) / (log (3594641 : ℝ)) ^ 4 +
        4 * ((3594641 : ℝ) / (log (3594641 : ℝ)) ^ 5) +
        20 * ((3594641 : ℝ) / (log (3594641 : ℝ)) ^ 6) +
        120 * ((3594641 : ℝ) / (log (3594641 : ℝ)) ^ 7) +
        840 * ((3594641 : ℝ) / (log (3594641 : ℝ)) ^ 8)) := by
    rw [hA4fac]
    have h69 : (69 : ℝ) < (3594641 : ℝ) / (log (3594641 : ℝ)) ^ 4 := by
      rw [lt_div_iff₀ (pow_pos ht0pos 4)]
      have hq4 : (log (3594641 : ℝ)) ^ 4 < (15.1 : ℝ) ^ 4 :=
        pow_lt_pow_left₀ ht0hi ht0pos.le (by decide : (4 : ℕ) ≠ 0)
      have hnum : (69 : ℝ) * (15.1 : ℝ) ^ 4 < 3594641 := by norm_num
      have hm := mul_lt_mul_of_pos_left hq4 (by norm_num : (0 : ℝ) < 69)
      linarith
    have h4div : (1 / 4 : ℝ) < 4 / log (3594641 : ℝ) := by
      rw [lt_div_iff₀ ht0pos]
      linarith
    have hbr : (5 / 4 : ℝ) < 1 + 4 / log (3594641 : ℝ) +
        20 / (log (3594641 : ℝ)) ^ 2 + 120 / (log (3594641 : ℝ)) ^ 3 +
        840 / (log (3594641 : ℝ)) ^ 4 := by
      have he1 : 0 ≤ 20 / (log (3594641 : ℝ)) ^ 2 :=
        (div_pos (by norm_num) (pow_pos ht0pos 2)).le
      have he2 : 0 ≤ 120 / (log (3594641 : ℝ)) ^ 3 :=
        (div_pos (by norm_num) (pow_pos ht0pos 3)).le
      have he3 : 0 ≤ 840 / (log (3594641 : ℝ)) ^ 4 :=
        (div_pos (by norm_num) (pow_pos ht0pos 4)).le
      have hextra : 0 ≤ 20 / (log (3594641 : ℝ)) ^ 2 + 120 / (log (3594641 : ℝ)) ^ 3 +
          840 / (log (3594641 : ℝ)) ^ 4 := by linarith
      linarith
    have ha4pos : 0 < (3594641 : ℝ) / (log (3594641 : ℝ)) ^ 4 :=
      div_pos (by norm_num) (pow_pos ht0pos 4)
    have hstep1 : ((3594641 : ℝ) / (log (3594641 : ℝ)) ^ 4) * (5 / 4) <
        ((3594641 : ℝ) / (log (3594641 : ℝ)) ^ 4) *
          (1 + 4 / log (3594641 : ℝ) + 20 / (log (3594641 : ℝ)) ^ 2 +
            120 / (log (3594641 : ℝ)) ^ 3 + 840 / (log (3594641 : ℝ)) ^ 4) :=
      mul_lt_mul_of_pos_left hbr ha4pos
    have hstep2 : (69 : ℝ) * (5 / 4) <
        ((3594641 : ℝ) / (log (3594641 : ℝ)) ^ 4) * (5 / 4) :=
      mul_lt_mul_of_pos_right h69 (by norm_num : (0 : ℝ) < 5 / 4)
    have hchain : (69 : ℝ) * (5 / 4) <
        ((3594641 : ℝ) / (log (3594641 : ℝ)) ^ 4) *
          (1 + 4 / log (3594641 : ℝ) + 20 / (log (3594641 : ℝ)) ^ 2 +
            120 / (log (3594641 : ℝ)) ^ 3 + 840 / (log (3594641 : ℝ)) ^ 4) :=
      lt_trans hstep2 hstep1
    have hmul := mul_lt_mul_of_pos_left hchain (by norm_num : (0 : ℝ) < 1 / 5)
    have hlow : (17 : ℝ) < (1 / 5) * ((69 : ℝ) * (5 / 4)) := by norm_num
    linarith
  let C : ℝ := 18400 -
          ((3594641 : ℝ) / (log (3594641 : ℝ)) ^ 2 + 2 * ((3594641 : ℝ) / (log (3594641 : ℝ)) ^ 3) +
            6 * ((3594641 : ℝ) / (log (3594641 : ℝ)) ^ 4) +
            24 * ((3594641 : ℝ) / (log (3594641 : ℝ)) ^ 5) +
            120 * ((3594641 : ℝ) / (log (3594641 : ℝ)) ^ 6) +
            720 * ((3594641 : ℝ) / (log (3594641 : ℝ)) ^ 7))
          + (1 / 5) *
            ((3594641 : ℝ) / (log (3594641 : ℝ)) ^ 4 + 4 * ((3594641 : ℝ) / (log (3594641 : ℝ)) ^ 5) +
              20 * ((3594641 : ℝ) / (log (3594641 : ℝ)) ^ 6) +
              120 * ((3594641 : ℝ) / (log (3594641 : ℝ)) ^ 7) +
              840 * ((3594641 : ℝ) / (log (3594641 : ℝ)) ^ 8))
  have hC : (-29 : ℝ) ≤ C := by
    dsimp [C]
    linarith [hA2lt, hA4gt]
  let P : ℝ := 1 / log x + 1 / (log x) ^ 2 + (9 / 5) * (1 / (log x) ^ 3) +
    (29 / 5) * (1 / (log x) ^ 4) + (116 / 5) * (1 / (log x) ^ 5) +
    116 * (1 / (log x) ^ 6) + 696 * (1 / (log x) ^ 7) -
    168 * (1 / (log x) ^ 8) - 3480 * (1 / (log x) ^ 9)
  have halg := cmp_low_alg_d9x4k ht15
  have hR := cmp_low_R_ge_d9x4k ht15 ht18
  have hRdiv : (-1 / 5 + 14 / (5 * log x) + 91 / (5 * (log x) ^ 2) +
      108 / (log x) ^ 3 + 683 / (log x) ^ 4 - 192 / (log x) ^ 5 -
      3480 / (log x) ^ 6) / (log x) ^ 3 ≥ (3 / 100) / (log x) ^ 3 :=
    div_le_div_of_nonneg_right hR (by positivity)
  have hPQ : P - 1 / (log x - 1 - 1 / log x) ≥ (3 / 100) / (log x) ^ 3 := by
    dsimp [P]
    linarith [halg, hRdiv]
  have hxPQ : x * (P - 1 / (log x - 1 - 1 / log x)) ≥ x * ((3 / 100) / (log x) ^ 3) :=
    mul_le_mul_of_nonneg_left hPQ hxpos.le
  have hmono := a_div_log_cube_le_d9x4k h1
  have hdivgt : (1034 : ℝ) < (3594641 : ℝ) / (log (3594641 : ℝ)) ^ 3 := by
    rw [lt_div_iff₀ (pow_pos ht0pos 3)]
    have hr3 : (log (3594641 : ℝ)) ^ 3 < (15.1 : ℝ) ^ 3 :=
      pow_lt_pow_left₀ ht0hi ht0pos.le (by decide : (3 : ℕ) ≠ 0)
    have hnum : (1034 : ℝ) * (15.1 : ℝ) ^ 3 < 3594641 := by norm_num
    have hm := mul_lt_mul_of_pos_left hr3 (by norm_num : (0 : ℝ) < 1034)
    linarith
  have hbase : (31 : ℝ) < (3 / 100) * ((3594641 : ℝ) / (log (3594641 : ℝ)) ^ 3) := by
    have hm := mul_lt_mul_of_pos_left hdivgt (by norm_num : (0 : ℝ) < 3 / 100)
    norm_num at hm
    linarith
  have hstep := mul_le_mul_of_nonneg_left hmono (by norm_num : (0 : ℝ) ≤ 3 / 100)
  have hxterm : (31 : ℝ) < x * ((3 / 100) / (log x) ^ 3) := by
    have hrew : (3 / 100) * (x / (log x) ^ 3) = x * ((3 / 100) / (log x) ^ 3) := by ring
    linarith [hbase, hstep, hrew]
  have hneg : 1344 * x ^ ((9 : ℝ) / 10) / (log (3594641 : ℝ)) ^ 9 ≤ 1 := by
    have hrpow_le : x ^ ((9 : ℝ) / 10) ≤ (89967803 : ℝ) ^ ((9 : ℝ) / 10) :=
      Real.rpow_le_rpow hxpos.le h2 (by norm_num)
    have hxB : x ^ ((9 : ℝ) / 10) ≤ 27000000 := le_trans hrpow_le rpow_B_le_27m_d9x4k
    have hnumle : 1344 * x ^ ((9 : ℝ) / 10) ≤ 1344 * 27000000 :=
      mul_le_mul_of_nonneg_left hxB (by norm_num)
    have h1 : 1344 * x ^ ((9 : ℝ) / 10) / (log (3594641 : ℝ)) ^ 9 ≤
        1344 * 27000000 / (log (3594641 : ℝ)) ^ 9 :=
      div_le_div_of_nonneg_right hnumle (pow_pos ht0pos 9).le
    have hp9 : (15.094 : ℝ) ^ 9 < (log (3594641 : ℝ)) ^ 9 :=
      pow_lt_pow_left₀ ht0lo (by norm_num) (by decide : (9 : ℕ) ≠ 0)
    have h2' : 1344 * 27000000 / (log (3594641 : ℝ)) ^ 9 ≤
        1344 * 27000000 / (15.094 : ℝ) ^ 9 :=
      div_le_div_of_nonneg_left (by norm_num) (pow_pos (by norm_num : (0 : ℝ) < 15.094) 9) hp9.le
    have h3 : 1344 * 27000000 / (15.094 : ℝ) ^ 9 ≤ 1 := by norm_num
    linarith
  have hxP : x * P = x / log x + x / (log x) ^ 2 + (9 / 5) * (x / (log x) ^ 3) +
      (29 / 5) * (x / (log x) ^ 4) + (116 / 5) * (x / (log x) ^ 5) +
      116 * (x / (log x) ^ 6) + 696 * (x / (log x) ^ 7) -
      168 * (x / (log x) ^ 8) - 3480 * (x / (log x) ^ 9) := by
    dsimp [P]
    field_simp
    try ring
  have hxQeq : x * (1 / (log x - 1 - 1 / log x)) = x / (log x - 1 - 1 / log x) := by ring
  have hfinal : x * (1 / (log x - 1 - 1 / log x)) ≤
      x * P - 1344 * x ^ ((9 : ℝ) / 10) / (log (3594641 : ℝ)) ^ 9 + C := by
    have hxsub : x * (P - 1 / (log x - 1 - 1 / log x)) =
        x * P - x * (1 / (log x - 1 - 1 / log x)) := by ring
    rw [hxsub] at hxPQ
    linarith [hxPQ, hxterm, hneg, hC]
  have htarget : x * P - 1344 * x ^ ((9 : ℝ) / 10) / (log (3594641 : ℝ)) ^ 9 + C =
      x / log x + x / (log x) ^ 2 + (9 / 5) * (x / (log x) ^ 3) +
        (29 / 5) * (x / (log x) ^ 4) + (116 / 5) * (x / (log x) ^ 5) +
        116 * (x / (log x) ^ 6) + 696 * (x / (log x) ^ 7) -
        168 * (x / (log x) ^ 8) - 3480 * (x / (log x) ^ 9) -
        1344 * x ^ ((9 : ℝ) / 10) / (log (3594641 : ℝ)) ^ 9 +
        (18400 -
          ((3594641 : ℝ) / (log (3594641 : ℝ)) ^ 2 + 2 * ((3594641 : ℝ) / (log (3594641 : ℝ)) ^ 3) +
            6 * ((3594641 : ℝ) / (log (3594641 : ℝ)) ^ 4) +
            24 * ((3594641 : ℝ) / (log (3594641 : ℝ)) ^ 5) +
            120 * ((3594641 : ℝ) / (log (3594641 : ℝ)) ^ 6) +
            720 * ((3594641 : ℝ) / (log (3594641 : ℝ)) ^ 7))
          + (1 / 5) *
            ((3594641 : ℝ) / (log (3594641 : ℝ)) ^ 4 + 4 * ((3594641 : ℝ) / (log (3594641 : ℝ)) ^ 5) +
              20 * ((3594641 : ℝ) / (log (3594641 : ℝ)) ^ 6) +
              120 * ((3594641 : ℝ) / (log (3594641 : ℝ)) ^ 7) +
              840 * ((3594641 : ℝ) / (log (3594641 : ℝ)) ^ 8))) := by
    dsimp [P, C]
    field_simp
    try ring
  rw [← hxQeq, ← htarget]
  exact hfinal

private lemma log_b_gt_18_d9x4k : (18 : ℝ) < log (89967803 : ℝ) := by
  rw [Real.lt_log_iff_exp_lt (by norm_num)]
  have h1 : exp 1 ≤ (2718282 / 1000000 : ℝ) := by
    have hc : (2.7182818286 : ℝ) ≤ (2718282 / 1000000 : ℝ) := by norm_num
    linarith [Real.exp_one_lt_d9]
  have h18 : exp 18 ≤ (2718282 / 1000000 : ℝ) ^ 18 := by
    rw [show (18 : ℝ) = (18 : ℕ) * 1 by norm_num, Real.exp_nat_mul]
    exact pow_le_pow_left₀ (exp_pos (1 : ℝ)).le h1 18
  have hnum : (2718282 / 1000000 : ℝ) ^ 18 < 89967803 := by norm_num
  exact lt_of_le_of_lt h18 hnum

private lemma B_div_log_four_gt_d9x4k :
    (400 : ℝ) < (89967803 : ℝ) / (log (89967803 : ℝ)) ^ 4 := by
  have hlogB := log_b_lt_1832_d9x4k
  have htpos : 0 < log (89967803 : ℝ) := Real.log_pos (by norm_num)
  rw [lt_div_iff₀ (by positivity)]
  have hp : (log (89967803 : ℝ)) ^ 4 < (18.32 : ℝ) ^ 4 :=
    pow_lt_pow_left₀ hlogB htpos.le (by decide : (4 : ℕ) ≠ 0)
  have hnum : (400 : ℝ) * (18.32 : ℝ) ^ 4 < 89967803 := by norm_num
  have hm := mul_lt_mul_of_pos_left hp (by norm_num : (0 : ℝ) < 400)
  linarith

private lemma B_div_log_four_le_d9x4k {x : ℝ} (hx : (89967803 : ℝ) ≤ x) :
    (89967803 : ℝ) / (log (89967803 : ℝ)) ^ 4 ≤ x / (log x) ^ 4 := by
  have hapos : (0 : ℝ) < 89967803 := by norm_num
  have hxpos : 0 < x := by linarith
  have htBpos : 0 < log (89967803 : ℝ) := Real.log_pos (by norm_num)
  have htBgt4 : (4 : ℝ) < log (89967803 : ℝ) := by
    linarith [log_b_gt_18_d9x4k]
  have hlogx : 0 < log x := Real.log_pos (by linarith)
  set r : ℝ := (x / 89967803) ^ ((1 : ℝ) / 4) with hrdef
  have hratio : 1 ≤ x / 89967803 := by
    rw [le_div_iff₀ hapos]
    linarith
  have hr1 : 1 ≤ r := by
    rw [hrdef]
    exact Real.one_le_rpow hratio (by norm_num)
  have hrpos : 0 < r := by linarith
  have hlogdiv : log (x / 89967803) = log x - log (89967803 : ℝ) := by
    rw [Real.log_div hxpos.ne' hapos.ne']
  have hlogr : log (x / 89967803) = 4 * log r := by
    rw [hrdef, Real.log_rpow (by positivity : 0 < x / 89967803)]
    ring
  have hlog_le : log (x / 89967803) ≤ log (89967803 : ℝ) * (r - 1) := by
    have h := Real.log_le_sub_one_of_pos hrpos
    have hmul : 4 * (r - 1) ≤ log (89967803 : ℝ) * (r - 1) :=
      mul_le_mul_of_nonneg_right htBgt4.le (by linarith)
    linarith [hlogr, h, hmul]
  have hlogx_le : log x ≤ log (89967803 : ℝ) * r := by
    have h1 : log x = log (89967803 : ℝ) + log (x / 89967803) := by linarith [hlogdiv]
    nlinarith [h1, hlog_le]
  have hfour : (log x) ^ 4 ≤ (log (89967803 : ℝ)) ^ 4 * r ^ 4 := by
    have hle := pow_le_pow_left₀ hlogx.le hlogx_le 4
    have hmul : (log (89967803 : ℝ) * r) ^ 4
        = (log (89967803 : ℝ)) ^ 4 * r ^ 4 := mul_pow _ _ 4
    linarith
  have hr4 : r ^ 4 = x / 89967803 := by
    rw [hrdef]
    have h : ((x / 89967803) ^ ((1 : ℝ) / 4)) ^ (4 : ℕ)
        = (x / 89967803) ^ ((1 : ℝ) / 4 * ((4 : ℕ) : ℝ)) :=
      (Real.rpow_mul_natCast (by positivity : (0 : ℝ) ≤ x / 89967803) ((1 : ℝ) / 4) 4).symm
    rw [h]
    have hexp : (1 : ℝ) / 4 * ((4 : ℕ) : ℝ) = 1 := by norm_num
    rw [hexp, Real.rpow_one]
  have hmul : (89967803 : ℝ) * (log x) ^ 4 ≤ x * (log (89967803 : ℝ)) ^ 4 := by
    have hm := mul_le_mul_of_nonneg_left hfour hapos.le
    have he : (89967803 : ℝ) * ((log (89967803 : ℝ)) ^ 4 * (x / 89967803))
        = x * (log (89967803 : ℝ)) ^ 4 := by
      field_simp [hapos.ne']
    rw [hr4] at hm
    linarith [hm, he]
  rw [div_le_div_iff₀ (by positivity : (0 : ℝ) < (log (89967803 : ℝ)) ^ 4)
    (by positivity : (0 : ℝ) < (log x) ^ 4)]
  linarith [hmul]

private lemma neg_rpow_le_x_div_log_four_d9x4k {x : ℝ} (hx : (89967803 : ℝ) ≤ x) :
    1680 * x ^ ((9 : ℝ) / 10) / (log (3594641 : ℝ)) ^ 9 ≤ x / (log x) ^ 4 := by
  have hxpos : 0 < x := by linarith
  have hlogx : 0 < log x := Real.log_pos (by linarith)
  have ht0gt15 : (15 : ℝ) < log (3594641 : ℝ) := by linarith [log_a_bounds_d9x4k.1]
  have ht0pos : 0 < log (3594641 : ℝ) := by linarith
  have ht09 : (15 : ℝ) ^ 9 < (log (3594641 : ℝ)) ^ 9 :=
    pow_lt_pow_left₀ ht0gt15 (by norm_num) (by decide : (9 : ℕ) ≠ 0)
  have hcoef : (1680 : ℝ) * 2560000 ≤ (log (3594641 : ℝ)) ^ 9 := by
    have h15 : (15 : ℝ) ^ 9 = 38443359375 := by norm_num
    linarith
  have hlog_le : log x ≤ 40 * x ^ ((1 : ℝ) / 40) := by
    have h := Real.log_le_rpow_div hxpos.le (by norm_num : (0 : ℝ) < 1 / 40)
    have he : x ^ ((1 : ℝ) / 40) / (1 / 40) = 40 * x ^ ((1 : ℝ) / 40) := by
      field_simp
    linarith
  have hpow4 : (log x) ^ 4 ≤ (40 : ℝ) ^ 4 * x ^ ((1 : ℝ) / 10) := by
    have h := pow_le_pow_left₀ hlogx.le hlog_le 4
    have hr : (x ^ ((1 : ℝ) / 40)) ^ 4 = x ^ ((1 : ℝ) / 10) := by
      rw [← Real.rpow_mul_natCast hxpos.le ((1 : ℝ) / 40) 4]
      norm_num
    have hmul : (40 * x ^ ((1 : ℝ) / 40)) ^ 4
        = (40 : ℝ) ^ 4 * x ^ ((1 : ℝ) / 10) := by
      rw [mul_pow, hr]
    linarith
  have h40 : (40 : ℝ) ^ 4 = 2560000 := by norm_num
  have hpow4' : (log x) ^ 4 ≤ 2560000 * x ^ ((1 : ℝ) / 10) := by
    rw [← h40]
    exact hpow4
  have hc : (2560000 : ℝ) * (1680 / (log (3594641 : ℝ)) ^ 9) ≤ 1 := by
    have hp9 : (0 : ℝ) < (log (3594641 : ℝ)) ^ 9 := pow_pos ht0pos 9
    have hc2 : (2560000 : ℝ) * 1680 / (log (3594641 : ℝ)) ^ 9 ≤ 1 := by
      rw [div_le_iff₀ hp9]
      linarith
    have he : (2560000 : ℝ) * (1680 / (log (3594641 : ℝ)) ^ 9)
        = (2560000 * 1680) / (log (3594641 : ℝ)) ^ 9 := by ring
    linarith
  have hstep : (1680 / (log (3594641 : ℝ)) ^ 9) * (log x) ^ 4 ≤ x ^ ((1 : ℝ) / 10) := by
    have h1 : (1680 / (log (3594641 : ℝ)) ^ 9) * (log x) ^ 4 ≤
        (1680 / (log (3594641 : ℝ)) ^ 9) * (2560000 * x ^ ((1 : ℝ) / 10)) :=
      mul_le_mul_of_nonneg_left hpow4' (by positivity)
    have h2 : (1680 / (log (3594641 : ℝ)) ^ 9) * (2560000 * x ^ ((1 : ℝ) / 10)) =
        ((2560000 : ℝ) * (1680 / (log (3594641 : ℝ)) ^ 9)) * x ^ ((1 : ℝ) / 10) := by ring
    have h3 : ((2560000 : ℝ) * (1680 / (log (3594641 : ℝ)) ^ 9)) * x ^ ((1 : ℝ) / 10) ≤
        1 * x ^ ((1 : ℝ) / 10) :=
      mul_le_mul_of_nonneg_right hc (by positivity)
    rw [h2] at h1
    linarith
  have hmul := mul_le_mul_of_nonneg_right hstep (by positivity : (0 : ℝ) ≤ x ^ ((9 : ℝ) / 10))
  have hpowadd : x ^ ((1 : ℝ) / 10) * x ^ ((9 : ℝ) / 10) = x := by
    rw [← Real.rpow_add hxpos]
    norm_num
  have hfinal : (1680 * x ^ ((9 : ℝ) / 10) / (log (3594641 : ℝ)) ^ 9) * (log x) ^ 4 ≤ x := by
    have he : (1680 * x ^ ((9 : ℝ) / 10) / (log (3594641 : ℝ)) ^ 9) * (log x) ^ 4
        = ((1680 / (log (3594641 : ℝ)) ^ 9) * (log x) ^ 4) * x ^ ((9 : ℝ) / 10) := by ring
    rw [he]
    linarith [hmul, hpowadd]
  rw [le_div_iff₀ (by positivity : (0 : ℝ) < (log x) ^ 4)]
  exact hfinal

/-- LEAF: the final comparison on the large range. For `x >= 89967803` the shifted logarithm
denominator bound is at most the explicit comparison expression produced by the stronger theta
lower bound, the small piece theta bound and the integral estimates. This is the algebraic
closing step of the split on the large range. -/
theorem final_cmp_high {x : ℝ} (h1 : (89967803 : ℝ) ≤ x) :
    x / (log x - 1 - 1 / log x)
      ≤ x / log x + x / (log x) ^ 2 + 2 * (x / (log x) ^ 3) + 5 * (x / (log x) ^ 4) +
        23 * (x / (log x) ^ 5) + 115 * (x / (log x) ^ 6) + 690 * (x / (log x) ^ 7) -
        210 * (x / (log x) ^ 8) - 4360 * (x / (log x) ^ 9) -
        1680 * x ^ ((9 : ℝ) / 10) / (log (3594641 : ℝ)) ^ 9 +
        (18400 -
          ((3594641 : ℝ) / (log (3594641 : ℝ)) ^ 2 + 2 * ((3594641 : ℝ) / (log (3594641 : ℝ)) ^ 3) +
            6 * ((3594641 : ℝ) / (log (3594641 : ℝ)) ^ 4) +
            24 * ((3594641 : ℝ) / (log (3594641 : ℝ)) ^ 5) +
            120 * ((3594641 : ℝ) / (log (3594641 : ℝ)) ^ 6) +
            720 * ((3594641 : ℝ) / (log (3594641 : ℝ)) ^ 7))
          + ((3594641 : ℝ) / (log (3594641 : ℝ)) ^ 5 +
              5 * ((3594641 : ℝ) / (log (3594641 : ℝ)) ^ 6) +
              30 * ((3594641 : ℝ) / (log (3594641 : ℝ)) ^ 7) +
              210 * ((3594641 : ℝ) / (log (3594641 : ℝ)) ^ 8))
          - (1 / 5) *
          (((89967803 : ℝ) / (log (89967803 : ℝ)) ^ 4 - (3594641 : ℝ) / (log (3594641 : ℝ)) ^ 4) +
            4 * ((89967803 : ℝ) / (log (89967803 : ℝ)) ^ 5 - (3594641 : ℝ) / (log (3594641 : ℝ)) ^ 5) +
            20 * ((89967803 : ℝ) / (log (89967803 : ℝ)) ^ 6 - (3594641 : ℝ) / (log (3594641 : ℝ)) ^ 6) +
            120 * ((89967803 : ℝ) / (log (89967803 : ℝ)) ^ 7 - (3594641 : ℝ) / (log (3594641 : ℝ)) ^ 7) +
            840 * ((89967803 : ℝ) / (log (89967803 : ℝ)) ^ 8 - (3594641 : ℝ) / (log (3594641 : ℝ)) ^ 8) +
            6720 * (89967803 : ℝ) ^ ((9 : ℝ) / 10) / (log (3594641 : ℝ)) ^ 9 +
            17400 * ((89967803 : ℝ) / (log (89967803 : ℝ)) ^ 9))) := by
  obtain ⟨ht0lo, ht0hi⟩ := log_a_bounds_d9x4k
  have hlogB18 := log_b_gt_18_d9x4k
  have hlogB1832 := log_b_lt_1832_d9x4k
  have hapos : (0 : ℝ) < 3594641 := by norm_num
  have hBpos : (0 : ℝ) < 89967803 := by norm_num
  have hxpos : 0 < x := by linarith
  have ht0pos : 0 < log (3594641 : ℝ) := Real.log_pos (by norm_num)
  have hlogBpos : 0 < log (89967803 : ℝ) := Real.log_pos (by norm_num)
  have hlogxpos : 0 < log x := Real.log_pos (by linarith)
  have ht15 : (15 : ℝ) ≤ log x := by
    have h := Real.log_le_log hBpos h1
    linarith [hlogB18]
  let Cbase : ℝ := 18400 -
          ((3594641 : ℝ) / (log (3594641 : ℝ)) ^ 2 +
            2 * ((3594641 : ℝ) / (log (3594641 : ℝ)) ^ 3) +
            6 * ((3594641 : ℝ) / (log (3594641 : ℝ)) ^ 4) +
            24 * ((3594641 : ℝ) / (log (3594641 : ℝ)) ^ 5) +
            120 * ((3594641 : ℝ) / (log (3594641 : ℝ)) ^ 6) +
            720 * ((3594641 : ℝ) / (log (3594641 : ℝ)) ^ 7)) +
          (1 / 5) *
            ((3594641 : ℝ) / (log (3594641 : ℝ)) ^ 4 +
              4 * ((3594641 : ℝ) / (log (3594641 : ℝ)) ^ 5) +
              20 * ((3594641 : ℝ) / (log (3594641 : ℝ)) ^ 6) +
              120 * ((3594641 : ℝ) / (log (3594641 : ℝ)) ^ 7) +
              840 * ((3594641 : ℝ) / (log (3594641 : ℝ)) ^ 8))
  have hCbase : (-29 : ℝ) ≤ Cbase := cmp_base_C_ge_d9x4k
  let A5 : ℝ := ((3594641 : ℝ) / (log (3594641 : ℝ)) ^ 5 +
              5 * ((3594641 : ℝ) / (log (3594641 : ℝ)) ^ 6) +
              30 * ((3594641 : ℝ) / (log (3594641 : ℝ)) ^ 7) +
              210 * ((3594641 : ℝ) / (log (3594641 : ℝ)) ^ 8))
  have hA5nonneg : 0 ≤ A5 := by
    have h5 : 0 ≤ (3594641 : ℝ) / (log (3594641 : ℝ)) ^ 5 :=
      (div_pos (by norm_num) (pow_pos ht0pos 5)).le
    have h6 : 0 ≤ 5 * ((3594641 : ℝ) / (log (3594641 : ℝ)) ^ 6) :=
      mul_nonneg (by norm_num) (div_pos (by norm_num) (pow_pos ht0pos 6)).le
    have h7 : 0 ≤ 30 * ((3594641 : ℝ) / (log (3594641 : ℝ)) ^ 7) :=
      mul_nonneg (by norm_num) (div_pos (by norm_num) (pow_pos ht0pos 7)).le
    have h8 : 0 ≤ 210 * ((3594641 : ℝ) / (log (3594641 : ℝ)) ^ 8) :=
      mul_nonneg (by norm_num) (div_pos (by norm_num) (pow_pos ht0pos 8)).le
    dsimp [A5]
    linarith
  let DB : ℝ := (89967803 : ℝ) / (log (89967803 : ℝ)) ^ 4 +
      4 * ((89967803 : ℝ) / (log (89967803 : ℝ)) ^ 5) +
      20 * ((89967803 : ℝ) / (log (89967803 : ℝ)) ^ 6) +
      120 * ((89967803 : ℝ) / (log (89967803 : ℝ)) ^ 7) +
      840 * ((89967803 : ℝ) / (log (89967803 : ℝ)) ^ 8) +
      6720 * (89967803 : ℝ) ^ ((9 : ℝ) / 10) / (log (3594641 : ℝ)) ^ 9 +
      17400 * ((89967803 : ℝ) / (log (89967803 : ℝ)) ^ 9)
  have hDBle : DB ≤ 1140 := by
    have hpow4 : (18 : ℝ) ^ 4 ≤ (log (89967803 : ℝ)) ^ 4 :=
      pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 18) hlogB18.le 4
    have hpow5 : (18 : ℝ) ^ 5 ≤ (log (89967803 : ℝ)) ^ 5 :=
      pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 18) hlogB18.le 5
    have hpow6 : (18 : ℝ) ^ 6 ≤ (log (89967803 : ℝ)) ^ 6 :=
      pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 18) hlogB18.le 6
    have hpow7 : (18 : ℝ) ^ 7 ≤ (log (89967803 : ℝ)) ^ 7 :=
      pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 18) hlogB18.le 7
    have hpow8 : (18 : ℝ) ^ 8 ≤ (log (89967803 : ℝ)) ^ 8 :=
      pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 18) hlogB18.le 8
    have hpow9 : (18 : ℝ) ^ 9 ≤ (log (89967803 : ℝ)) ^ 9 :=
      pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 18) hlogB18.le 9
    have d4 : (89967803 : ℝ) / (log (89967803 : ℝ)) ^ 4 ≤ 858 := by
      have h := div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 89967803)
        (by norm_num : (0 : ℝ) < (18 : ℝ) ^ 4) hpow4
      have hn : (89967803 : ℝ) / (18 : ℝ) ^ 4 ≤ 858 := by norm_num
      linarith
    have d5 : 4 * ((89967803 : ℝ) / (log (89967803 : ℝ)) ^ 5) ≤ 191 := by
      have hdiv := div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 89967803)
        (by norm_num : (0 : ℝ) < (18 : ℝ) ^ 5) hpow5
      have hn : (89967803 : ℝ) / (18 : ℝ) ^ 5 ≤ 191 / 4 := by norm_num
      have hm := mul_le_mul_of_nonneg_left (le_trans hdiv hn) (by norm_num : (0 : ℝ) ≤ 4)
      norm_num at hm ⊢
      linarith
    have d6 : 20 * ((89967803 : ℝ) / (log (89967803 : ℝ)) ^ 6) ≤ 53 := by
      have hdiv := div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 89967803)
        (by norm_num : (0 : ℝ) < (18 : ℝ) ^ 6) hpow6
      have hn : (89967803 : ℝ) / (18 : ℝ) ^ 6 ≤ 53 / 20 := by norm_num
      have hm := mul_le_mul_of_nonneg_left (le_trans hdiv hn) (by norm_num : (0 : ℝ) ≤ 20)
      norm_num at hm ⊢
      linarith
    have d7 : 120 * ((89967803 : ℝ) / (log (89967803 : ℝ)) ^ 7) ≤ 18 := by
      have hdiv := div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 89967803)
        (by norm_num : (0 : ℝ) < (18 : ℝ) ^ 7) hpow7
      have hn : (89967803 : ℝ) / (18 : ℝ) ^ 7 ≤ 18 / 120 := by norm_num
      have hm := mul_le_mul_of_nonneg_left (le_trans hdiv hn) (by norm_num : (0 : ℝ) ≤ 120)
      norm_num at hm ⊢
      linarith
    have d8 : 840 * ((89967803 : ℝ) / (log (89967803 : ℝ)) ^ 8) ≤ 7 := by
      have hdiv := div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 89967803)
        (by norm_num : (0 : ℝ) < (18 : ℝ) ^ 8) hpow8
      have hn : (89967803 : ℝ) / (18 : ℝ) ^ 8 ≤ 7 / 840 := by norm_num
      have hm := mul_le_mul_of_nonneg_left (le_trans hdiv hn) (by norm_num : (0 : ℝ) ≤ 840)
      norm_num at hm ⊢
      linarith
    have d9 : 17400 * ((89967803 : ℝ) / (log (89967803 : ℝ)) ^ 9) ≤ 8 := by
      have hdiv := div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 89967803)
        (by norm_num : (0 : ℝ) < (18 : ℝ) ^ 9) hpow9
      have hn : (89967803 : ℝ) / (18 : ℝ) ^ 9 ≤ 8 / 17400 := by norm_num
      have hm := mul_le_mul_of_nonneg_left (le_trans hdiv hn) (by norm_num : (0 : ℝ) ≤ 17400)
      norm_num at hm ⊢
      linarith
    have dpow : 6720 * (89967803 : ℝ) ^ ((9 : ℝ) / 10) / (log (3594641 : ℝ)) ^ 9 ≤ 5 := by
      have ht0gt15 : (15 : ℝ) < log (3594641 : ℝ) := by linarith
      have ht09 : (15 : ℝ) ^ 9 < (log (3594641 : ℝ)) ^ 9 :=
        pow_lt_pow_left₀ ht0gt15 (by norm_num) (by decide : (9 : ℕ) ≠ 0)
      have hnum : 6720 * (89967803 : ℝ) ^ ((9 : ℝ) / 10) ≤ 6720 * 27000000 :=
        mul_le_mul_of_nonneg_left rpow_B_le_27m_d9x4k (by norm_num)
      have h1 : 6720 * (89967803 : ℝ) ^ ((9 : ℝ) / 10) / (log (3594641 : ℝ)) ^ 9 ≤
          6720 * 27000000 / (log (3594641 : ℝ)) ^ 9 :=
        div_le_div_of_nonneg_right hnum (pow_pos ht0pos 9).le
      have h2 : 6720 * 27000000 / (log (3594641 : ℝ)) ^ 9 ≤
          6720 * 27000000 / (15 : ℝ) ^ 9 :=
        div_le_div_of_nonneg_left (by norm_num)
          (by norm_num : (0 : ℝ) < (15 : ℝ) ^ 9) ht09.le
      have h3 : 6720 * 27000000 / (15 : ℝ) ^ 9 ≤ 5 := by norm_num
      linarith
    dsimp [DB]
    linarith
  let C : ℝ := Cbase + A5 - (1 / 5) * DB
  have hC : (-300 : ℝ) ≤ C := by
    have h : Cbase + A5 - (1 / 5) * DB ≥ -29 + 0 - (1 / 5) * 1140 := by linarith
    have hconst : -29 + (0 : ℝ) - (1 / 5) * 1140 = -257 := by norm_num
    dsimp [C]
    linarith
  let P : ℝ := 1 / log x + 1 / (log x) ^ 2 + 2 * (1 / (log x) ^ 3) +
    5 * (1 / (log x) ^ 4) + 23 * (1 / (log x) ^ 5) + 115 * (1 / (log x) ^ 6) +
    690 * (1 / (log x) ^ 7) - 210 * (1 / (log x) ^ 8) - 4360 * (1 / (log x) ^ 9)
  have halg := cmp_high_alg_d9x4k ht15
  have hPQ : P - 1 / (log x - 1 - 1 / log x) ≥ 2 / (log x) ^ 4 := by
    dsimp [P]
    linarith [halg]
  have hxPQ : x * (P - 1 / (log x - 1 - 1 / log x)) ≥ 2 * (x / (log x) ^ 4) := by
    have h1 := mul_le_mul_of_nonneg_left hPQ hxpos.le
    have he : x * (2 / (log x) ^ 4) = 2 * (x / (log x) ^ 4) := by ring
    rw [he] at h1
    exact h1
  have hmono4 := B_div_log_four_le_d9x4k h1
  have hB4 := B_div_log_four_gt_d9x4k
  have hxlog4 : (400 : ℝ) < x / (log x) ^ 4 := lt_of_lt_of_le hB4 hmono4
  have hnegx := neg_rpow_le_x_div_log_four_d9x4k h1
  have hdiffpos : (0 : ℝ) < x * (P - 1 / (log x - 1 - 1 / log x)) -
      1680 * x ^ ((9 : ℝ) / 10) / (log (3594641 : ℝ)) ^ 9 := by
    have hP2 : 2 * (x / (log x) ^ 4) - 1680 * x ^ ((9 : ℝ) / 10) / (log (3594641 : ℝ)) ^ 9 ≥
        x / (log x) ^ 4 := by linarith [hnegx]
    linarith [hxPQ, hP2, hxlog4]
  have hfinal : x * (1 / (log x - 1 - 1 / log x)) ≤
      x * P - 1680 * x ^ ((9 : ℝ) / 10) / (log (3594641 : ℝ)) ^ 9 + C := by
    have hxsub : x * (P - 1 / (log x - 1 - 1 / log x)) =
        x * P - x * (1 / (log x - 1 - 1 / log x)) := by ring
    rw [hxsub] at hxPQ
    linarith [hxPQ, hdiffpos, hC]
  have hxQeq : x * (1 / (log x - 1 - 1 / log x)) = x / (log x - 1 - 1 / log x) := by ring
  have htarget : x * P - 1680 * x ^ ((9 : ℝ) / 10) / (log (3594641 : ℝ)) ^ 9 + C =
      x / log x + x / (log x) ^ 2 + 2 * (x / (log x) ^ 3) + 5 * (x / (log x) ^ 4) +
        23 * (x / (log x) ^ 5) + 115 * (x / (log x) ^ 6) + 690 * (x / (log x) ^ 7) -
        210 * (x / (log x) ^ 8) - 4360 * (x / (log x) ^ 9) -
        1680 * x ^ ((9 : ℝ) / 10) / (log (3594641 : ℝ)) ^ 9 +
        (18400 -
          ((3594641 : ℝ) / (log (3594641 : ℝ)) ^ 2 + 2 * ((3594641 : ℝ) / (log (3594641 : ℝ)) ^ 3) +
            6 * ((3594641 : ℝ) / (log (3594641 : ℝ)) ^ 4) +
            24 * ((3594641 : ℝ) / (log (3594641 : ℝ)) ^ 5) +
            120 * ((3594641 : ℝ) / (log (3594641 : ℝ)) ^ 6) +
            720 * ((3594641 : ℝ) / (log (3594641 : ℝ)) ^ 7))
          + ((3594641 : ℝ) / (log (3594641 : ℝ)) ^ 5 +
              5 * ((3594641 : ℝ) / (log (3594641 : ℝ)) ^ 6) +
              30 * ((3594641 : ℝ) / (log (3594641 : ℝ)) ^ 7) +
              210 * ((3594641 : ℝ) / (log (3594641 : ℝ)) ^ 8))
          - (1 / 5) *
            (((89967803 : ℝ) / (log (89967803 : ℝ)) ^ 4 - (3594641 : ℝ) / (log (3594641 : ℝ)) ^ 4) +
              4 * ((89967803 : ℝ) / (log (89967803 : ℝ)) ^ 5 - (3594641 : ℝ) / (log (3594641 : ℝ)) ^ 5) +
              20 * ((89967803 : ℝ) / (log (89967803 : ℝ)) ^ 6 - (3594641 : ℝ) / (log (3594641 : ℝ)) ^ 6) +
              120 * ((89967803 : ℝ) / (log (89967803 : ℝ)) ^ 7 - (3594641 : ℝ) / (log (3594641 : ℝ)) ^ 7) +
              840 * ((89967803 : ℝ) / (log (89967803 : ℝ)) ^ 8 - (3594641 : ℝ) / (log (3594641 : ℝ)) ^ 8) +
              6720 * (89967803 : ℝ) ^ ((9 : ℝ) / 10) / (log (3594641 : ℝ)) ^ 9 +
              17400 * ((89967803 : ℝ) / (log (89967803 : ℝ)) ^ 9))) := by
    dsimp [P, C, Cbase, A5, DB]
    field_simp
    try ring
  rw [← hxQeq, ← htarget]
  exact hfinal

/-! ### The assembly -/

/-- The lower bound assembled from the leaves. Abel summation splits the prime counting
function into a theta quotient over the logarithm, a head integral over `[2, 3594641]` and a
tail integral over `[3594641, n]`. The head is bounded below by the head constant leaf, the
tail below by the reciprocal logarithm estimates, and the closing comparison is one of the two
final comparison leaves, by range. Nothing in this proof uses the sealed bound itself. -/
theorem dusart2010_pi_lower_split :
    ∀ n : ℕ, 3594641 ≤ n →
      (n : ℝ) / (log (n : ℝ) - 1 - 1 / log (n : ℝ)) ≤ (Nat.primeCounting n : ℝ) := by
  intro n hn
  have hnc : (3594641 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hx2 : (2 : ℝ) ≤ (n : ℝ) := by linarith
  have hxpos : (0 : ℝ) < (n : ℝ) := by linarith
  have hlog : 0 < log (n : ℝ) := Real.log_pos (by linarith)
  have h3592 : (2 : ℝ) ≤ (3594641 : ℝ) := by norm_num
  have h359899 : (3594641 : ℝ) ≤ (89967803 : ℝ) := by norm_num
  have h1lt3594641 : (1 : ℝ) < (3594641 : ℝ) := by norm_num
  have h89967803gt1 : (1 : ℝ) < (89967803 : ℝ) := by norm_num
  have iht : IntervalIntegrable (fun t : ℝ ↦ Chebyshev.theta t / (t * log t ^ 2)) volume
      2 (n : ℝ) := by
    refine (intervalIntegrable_iff_integrableOn_Icc_of_le hx2).2 ?_
    exact Chebyshev.integrableOn_theta_div_id_mul_log_sq (n : ℝ)
  have iht1 : IntervalIntegrable (fun t : ℝ ↦ Chebyshev.theta t / (t * log t ^ 2)) volume
      2 (3594641 : ℝ) := by
    refine (intervalIntegrable_iff_integrableOn_Icc_of_le h3592).2 ?_
    exact Chebyshev.integrableOn_theta_div_id_mul_log_sq (3594641 : ℝ)
  have iht2 : IntervalIntegrable (fun t : ℝ ↦ Chebyshev.theta t / (t * log t ^ 2)) volume
      (3594641 : ℝ) (n : ℝ) := by
    have hsub : Set.Icc (3594641 : ℝ) (n : ℝ) ⊆ Set.Icc 2 (n : ℝ) :=
      Set.Icc_subset_Icc (by norm_num) le_rfl
    refine (intervalIntegrable_iff_integrableOn_Icc_of_le hnc).2 ?_
    exact (Chebyshev.integrableOn_theta_div_id_mul_log_sq (n : ℝ)).mono_set hsub
  have hsplit : ∫ t in (2 : ℝ)..(n : ℝ), Chebyshev.theta t / (t * log t ^ 2)
      = (∫ t in (2 : ℝ)..(3594641 : ℝ), Chebyshev.theta t / (t * log t ^ 2)) +
        ∫ t in (3594641 : ℝ)..(n : ℝ), Chebyshev.theta t / (t * log t ^ 2) :=
    (intervalIntegral.integral_add_adjacent_intervals iht1 iht2).symm
  have hid := Chebyshev.primeCounting_eq_theta_div_log_add_integral hx2
  rw [Nat.floor_natCast] at hid
  have h3592c : (2 : ℝ) ≤ ((3594641 : ℕ) : ℝ) := by exact_mod_cast (show (2 : ℕ) ≤ 3594641 by norm_num)
  have hida0 := Chebyshev.primeCounting_eq_theta_div_log_add_integral h3592c
  rw [Nat.floor_natCast] at hida0
  have hcast : ((3594641 : ℕ) : ℝ) = (3594641 : ℝ) := by norm_num [Nat.cast_ofNat]
  rw [hcast] at hida0
  have hhead : (18400 : ℝ) ≤ ∫ t in (2 : ℝ)..(3594641 : ℝ), Chebyshev.theta t / (t * log t ^ 2) := by
    have heq : ∫ t in (2 : ℝ)..(3594641 : ℝ), Chebyshev.theta t / (t * log t ^ 2)
        = (Nat.primeCounting 3594641 : ℝ) - Chebyshev.theta (3594641 : ℝ) / log (3594641 : ℝ) := by
      rw [hida0]; ring
    rw [heq]; exact head_3594641
  by_cases hle : (n : ℝ) ≤ (89967803 : ℝ)
  · -- small range: eta = 1/5, k = 2
    have hr : IntervalIntegrable (fun t : ℝ ↦ 1 / (log t) ^ 2 - (1 / 5) * (1 / (log t) ^ 4)) volume
        (3594641 : ℝ) (n : ℝ) :=
      (ii_one_div_log_pow 2 h1lt3594641 hnc).sub ((ii_one_div_log_pow 4 h1lt3594641 hnc).const_mul (1 / 5))
    have hmono : ∫ t in (3594641 : ℝ)..(n : ℝ), (1 / (log t) ^ 2 - (1 / 5) * (1 / (log t) ^ 4))
        ≤ ∫ t in (3594641 : ℝ)..(n : ℝ), Chebyshev.theta t / (t * log t ^ 2) := by
      refine intervalIntegral.integral_mono_on hnc hr iht2 (fun t ht ↦ ?_)
      have ht359 : (3594641 : ℝ) ≤ t := ht.1
      have htpos : (0 : ℝ) < t := by linarith
      have hlogt : 0 < log t := Real.log_pos (by linarith)
      have hθt := theta_lower_eta_02 t ht359
      have hnum : (1 : ℝ) - (1 / 5) / (log t) ^ 2 ≤ Chebyshev.theta t / t := by
        rw [le_div_iff₀ htpos]
        have heq : (1 - (1 / 5) / (log t) ^ 2) * t = t - (1 / 5) * t / (log t) ^ 2 := by
          field_simp
        rw [heq]; linarith
      have hL2 : (0 : ℝ) < (log t) ^ 2 := by positivity
      calc (1 / (log t) ^ 2 - (1 / 5) * (1 / (log t) ^ 4))
          = (1 - (1 / 5) / (log t) ^ 2) / (log t) ^ 2 := by field_simp
        _ ≤ (Chebyshev.theta t / t) / (log t) ^ 2 :=
            div_le_div_of_nonneg_right hnum hL2.le
        _ = Chebyshev.theta t / (t * log t ^ 2) := by field_simp
    have htail : ∫ t in (3594641 : ℝ)..(n : ℝ), (1 / (log t) ^ 2 - (1 / 5) * (1 / (log t) ^ 4))
        = (∫ t in (3594641 : ℝ)..(n : ℝ), 1 / (log t) ^ 2)
          - (1 / 5) * ∫ t in (3594641 : ℝ)..(n : ℝ), 1 / (log t) ^ 4 := by
      rw [intervalIntegral.integral_sub (ii_one_div_log_pow 2 h1lt3594641 hnc)
        ((ii_one_div_log_pow 4 h1lt3594641 hnc).const_mul (1 / 5)),
        intervalIntegral.integral_const_mul (1 / 5)]
    have hΓ := integral_inv_log_sq_ge (y := (3594641 : ℝ)) (x := (n : ℝ)) h3592 hnc
    have h4 := integral_inv_log_pow_four_le hnc
    have hθn := theta_lower_eta_02 (n : ℝ) hnc
    have hθndiv : Chebyshev.theta (n : ℝ) / log (n : ℝ)
        ≥ (n : ℝ) / log (n : ℝ) - (1 / 5) * ((n : ℝ) / (log (n : ℝ)) ^ 3) := by
      have hdiv : Chebyshev.theta (n : ℝ) / log (n : ℝ)
          ≥ ((n : ℝ) - (1 / 5) * (n : ℝ) / (log (n : ℝ)) ^ 2) / log (n : ℝ) :=
        div_le_div_of_nonneg_right hθn hlog.le
      have hlog0 : log (n : ℝ) ≠ 0 := ne_of_gt hlog
      have heq : ((n : ℝ) - (1 / 5) * (n : ℝ) / (log (n : ℝ)) ^ 2) / log (n : ℝ)
          = (n : ℝ) / log (n : ℝ) - (1 / 5) * ((n : ℝ) / (log (n : ℝ)) ^ 3) := by field_simp
      linarith
    have hfin := final_cmp_low hnc hle
    have hS1 : Chebyshev.theta (n : ℝ) / log (n : ℝ)
        + ((∫ t in (2 : ℝ)..(3594641 : ℝ), Chebyshev.theta t / (t * log t ^ 2))
          + ∫ t in (3594641 : ℝ)..(n : ℝ), Chebyshev.theta t / (t * log t ^ 2))
        ≥ (n : ℝ) / log (n : ℝ) - (1 / 5) * ((n : ℝ) / (log (n : ℝ)) ^ 3) + 18400
          + ∫ t in (3594641 : ℝ)..(n : ℝ), (1 / (log t) ^ 2 - (1 / 5) * (1 / (log t) ^ 4)) := by
      linarith [hθndiv, hhead, hmono]
    have hS2 : ∫ t in (3594641 : ℝ)..(n : ℝ), (1 / (log t) ^ 2 - (1 / 5) * (1 / (log t) ^ 4))
        ≥ n / log n ^ 2 + 2 * (n / log n ^ 3) + 6 * (n / log n ^ 4) + 24 * (n / log n ^ 5) +
          120 * (n / log n ^ 6) + 720 * (n / log n ^ 7)
        - (3594641 / log (3594641 : ℝ) ^ 2 + 2 * (3594641 / log (3594641 : ℝ) ^ 3) +
          6 * (3594641 / log (3594641 : ℝ) ^ 4) + 24 * (3594641 / log (3594641 : ℝ) ^ 5) +
          120 * (3594641 / log (3594641 : ℝ) ^ 6) + 720 * (3594641 / log (3594641 : ℝ) ^ 7))
        - (1 / 5) * (n / log n ^ 4 + 4 * (n / log n ^ 5) + 20 * (n / log n ^ 6) + 120 * (n / log n ^ 7) +
          840 * (n / log n ^ 8)
          - (3594641 / log (3594641 : ℝ) ^ 4 + 4 * (3594641 / log (3594641 : ℝ) ^ 5) +
            20 * (3594641 / log (3594641 : ℝ) ^ 6) + 120 * (3594641 / log (3594641 : ℝ) ^ 7) +
            840 * (3594641 / log (3594641 : ℝ) ^ 8))
          + 6720 * n ^ ((9 : ℝ) / 10) / log (3594641 : ℝ) ^ 9 + 17400 * (n / log n ^ 9)) := by
      rw [htail]
      linarith [hΓ, h4]
    calc (n : ℝ) / (log (n : ℝ) - 1 - 1 / log (n : ℝ))
        ≤ (n : ℝ) / log (n : ℝ) + (n : ℝ) / (log (n : ℝ)) ^ 2 + (9 / 5) * ((n : ℝ) / (log (n : ℝ)) ^ 3) + (29 / 5) * ((n : ℝ) / (log (n : ℝ)) ^ 4) +
        (116 / 5) * ((n : ℝ) / (log (n : ℝ)) ^ 5) + 116 * ((n : ℝ) / (log (n : ℝ)) ^ 6) + 696 * ((n : ℝ) / (log (n : ℝ)) ^ 7) -
        168 * ((n : ℝ) / (log (n : ℝ)) ^ 8) - 3480 * ((n : ℝ) / (log (n : ℝ)) ^ 9) -
        1344 * (n : ℝ) ^ ((9 : ℝ) / 10) / (log (3594641 : ℝ)) ^ 9 +
        (18400 -
          ((3594641 : ℝ) / (log (3594641 : ℝ)) ^ 2 + 2 * ((3594641 : ℝ) / (log (3594641 : ℝ)) ^ 3) +
            6 * ((3594641 : ℝ) / (log (3594641 : ℝ)) ^ 4) +
            24 * ((3594641 : ℝ) / (log (3594641 : ℝ)) ^ 5) +
            120 * ((3594641 : ℝ) / (log (3594641 : ℝ)) ^ 6) +
            720 * ((3594641 : ℝ) / (log (3594641 : ℝ)) ^ 7))
          + (1 / 5) *
            ((3594641 : ℝ) / (log (3594641 : ℝ)) ^ 4 + 4 * ((3594641 : ℝ) / (log (3594641 : ℝ)) ^ 5) +
              20 * ((3594641 : ℝ) / (log (3594641 : ℝ)) ^ 6) +
              120 * ((3594641 : ℝ) / (log (3594641 : ℝ)) ^ 7) +
              840 * ((3594641 : ℝ) / (log (3594641 : ℝ)) ^ 8))) := hfin
      _ ≤ (Nat.primeCounting n : ℝ) := by
          rw [hid, hsplit]
          have step2 : (n : ℝ) / log (n : ℝ) + (n : ℝ) / (log (n : ℝ)) ^ 2 + (9 / 5) * ((n : ℝ) / (log (n : ℝ)) ^ 3) + (29 / 5) * ((n : ℝ) / (log (n : ℝ)) ^ 4) +
        (116 / 5) * ((n : ℝ) / (log (n : ℝ)) ^ 5) + 116 * ((n : ℝ) / (log (n : ℝ)) ^ 6) + 696 * ((n : ℝ) / (log (n : ℝ)) ^ 7) -
        168 * ((n : ℝ) / (log (n : ℝ)) ^ 8) - 3480 * ((n : ℝ) / (log (n : ℝ)) ^ 9) -
        1344 * (n : ℝ) ^ ((9 : ℝ) / 10) / (log (3594641 : ℝ)) ^ 9 +
        (18400 -
          ((3594641 : ℝ) / (log (3594641 : ℝ)) ^ 2 + 2 * ((3594641 : ℝ) / (log (3594641 : ℝ)) ^ 3) +
            6 * ((3594641 : ℝ) / (log (3594641 : ℝ)) ^ 4) +
            24 * ((3594641 : ℝ) / (log (3594641 : ℝ)) ^ 5) +
            120 * ((3594641 : ℝ) / (log (3594641 : ℝ)) ^ 6) +
            720 * ((3594641 : ℝ) / (log (3594641 : ℝ)) ^ 7))
          + (1 / 5) *
            ((3594641 : ℝ) / (log (3594641 : ℝ)) ^ 4 + 4 * ((3594641 : ℝ) / (log (3594641 : ℝ)) ^ 5) +
              20 * ((3594641 : ℝ) / (log (3594641 : ℝ)) ^ 6) +
              120 * ((3594641 : ℝ) / (log (3594641 : ℝ)) ^ 7) +
              840 * ((3594641 : ℝ) / (log (3594641 : ℝ)) ^ 8)))
              ≤ (n : ℝ) / log (n : ℝ) - (1 / 5) * ((n : ℝ) / (log (n : ℝ)) ^ 3) + 18400
                + ∫ t in (3594641 : ℝ)..(n : ℝ), (1 / (log t) ^ 2 - (1 / 5) * (1 / (log t) ^ 4)) := by
            linear_combination hS2
          linear_combination hS1 + step2
  · -- large range: eta = 1/5 on [a, B], eta = 1, k = 3 beyond
    have hB : (89967803 : ℝ) ≤ (n : ℝ) := le_of_not_ge hle
    have ihtB : IntervalIntegrable (fun t : ℝ ↦ Chebyshev.theta t / (t * log t ^ 2)) volume
        (3594641 : ℝ) (89967803 : ℝ) := by
      have hsub : Set.Icc (3594641 : ℝ) (89967803 : ℝ) ⊆ Set.Icc 2 (n : ℝ) :=
        Set.Icc_subset_Icc (by norm_num) hB
      refine (intervalIntegrable_iff_integrableOn_Icc_of_le h359899).2 ?_
      exact (Chebyshev.integrableOn_theta_div_id_mul_log_sq (n : ℝ)).mono_set hsub
    have ihtT : IntervalIntegrable (fun t : ℝ ↦ Chebyshev.theta t / (t * log t ^ 2)) volume
        (89967803 : ℝ) (n : ℝ) := by
      have hsub : Set.Icc (89967803 : ℝ) (n : ℝ) ⊆ Set.Icc 2 (n : ℝ) :=
        Set.Icc_subset_Icc (by norm_num) le_rfl
      refine (intervalIntegrable_iff_integrableOn_Icc_of_le hB).2 ?_
      exact (Chebyshev.integrableOn_theta_div_id_mul_log_sq (n : ℝ)).mono_set hsub
    have hsplitB : ∫ t in (3594641 : ℝ)..(n : ℝ), Chebyshev.theta t / (t * log t ^ 2)
        = (∫ t in (3594641 : ℝ)..(89967803 : ℝ), Chebyshev.theta t / (t * log t ^ 2)) +
          ∫ t in (89967803 : ℝ)..(n : ℝ), Chebyshev.theta t / (t * log t ^ 2) :=
      (intervalIntegral.integral_add_adjacent_intervals ihtB ihtT).symm
    -- small piece of the large range
    have hrB : IntervalIntegrable (fun t : ℝ ↦ 1 / (log t) ^ 2 - (1 / 5) * (1 / (log t) ^ 4)) volume
        (3594641 : ℝ) (89967803 : ℝ) :=
      (ii_one_div_log_pow 2 h1lt3594641 h359899).sub ((ii_one_div_log_pow 4 h1lt3594641 h359899).const_mul (1 / 5))
    have hmonoB : ∫ t in (3594641 : ℝ)..(89967803 : ℝ), (1 / (log t) ^ 2 - (1 / 5) * (1 / (log t) ^ 4))
        ≤ ∫ t in (3594641 : ℝ)..(89967803 : ℝ), Chebyshev.theta t / (t * log t ^ 2) := by
      refine intervalIntegral.integral_mono_on h359899 hrB ihtB (fun t ht ↦ ?_)
      have ht359 : (3594641 : ℝ) ≤ t := ht.1
      have htpos : (0 : ℝ) < t := by linarith
      have hlogt : 0 < log t := Real.log_pos (by linarith)
      have hθt := theta_lower_eta_02 t ht359
      have hnum : (1 : ℝ) - (1 / 5) / (log t) ^ 2 ≤ Chebyshev.theta t / t := by
        rw [le_div_iff₀ htpos]
        have heq : (1 - (1 / 5) / (log t) ^ 2) * t = t - (1 / 5) * t / (log t) ^ 2 := by
          field_simp
        rw [heq]; linarith
      have hL2 : (0 : ℝ) < (log t) ^ 2 := by positivity
      calc (1 / (log t) ^ 2 - (1 / 5) * (1 / (log t) ^ 4))
          = (1 - (1 / 5) / (log t) ^ 2) / (log t) ^ 2 := by field_simp
        _ ≤ (Chebyshev.theta t / t) / (log t) ^ 2 :=
            div_le_div_of_nonneg_right hnum hL2.le
        _ = Chebyshev.theta t / (t * log t ^ 2) := by field_simp
    have htailB : ∫ t in (3594641 : ℝ)..(89967803 : ℝ), (1 / (log t) ^ 2 - (1 / 5) * (1 / (log t) ^ 4))
        = (∫ t in (3594641 : ℝ)..(89967803 : ℝ), 1 / (log t) ^ 2)
          - (1 / 5) * ∫ t in (3594641 : ℝ)..(89967803 : ℝ), 1 / (log t) ^ 4 := by
      rw [intervalIntegral.integral_sub (ii_one_div_log_pow 2 h1lt3594641 h359899)
        ((ii_one_div_log_pow 4 h1lt3594641 h359899).const_mul (1 / 5)),
        intervalIntegral.integral_const_mul (1 / 5)]
    -- large piece of the large range
    have hrT : IntervalIntegrable (fun t : ℝ ↦ 1 / (log t) ^ 2 - 1 / (log t) ^ 5) volume
        (89967803 : ℝ) (n : ℝ) :=
      (ii_one_div_log_pow 2 h89967803gt1 hB).sub (ii_one_div_log_pow 5 h89967803gt1 hB)
    have hmonoT : ∫ t in (89967803 : ℝ)..(n : ℝ), (1 / (log t) ^ 2 - 1 / (log t) ^ 5)
        ≤ ∫ t in (89967803 : ℝ)..(n : ℝ), Chebyshev.theta t / (t * log t ^ 2) := by
      refine intervalIntegral.integral_mono_on hB hrT ihtT (fun t ht ↦ ?_)
      have htB : (89967803 : ℝ) ≤ t := ht.1
      have htpos : (0 : ℝ) < t := by linarith
      have hlogt : 0 < log t := Real.log_pos (by linarith)
      have hθt := theta_lower_eta_1_cube t htB
      have hnum : (1 : ℝ) - 1 / (log t) ^ 3 ≤ Chebyshev.theta t / t := by
        rw [le_div_iff₀ htpos]
        have heq : (1 - 1 / (log t) ^ 3) * t = t - t / (log t) ^ 3 := by field_simp
        rw [heq]; linarith
      have hL2 : (0 : ℝ) < (log t) ^ 2 := by positivity
      calc (1 / (log t) ^ 2 - 1 / (log t) ^ 5)
          = (1 - 1 / (log t) ^ 3) / (log t) ^ 2 := by field_simp
        _ ≤ (Chebyshev.theta t / t) / (log t) ^ 2 :=
            div_le_div_of_nonneg_right hnum hL2.le
        _ = Chebyshev.theta t / (t * log t ^ 2) := by field_simp
    have htailT : ∫ t in (89967803 : ℝ)..(n : ℝ), (1 / (log t) ^ 2 - 1 / (log t) ^ 5)
        = (∫ t in (89967803 : ℝ)..(n : ℝ), 1 / (log t) ^ 2)
          - ∫ t in (89967803 : ℝ)..(n : ℝ), 1 / (log t) ^ 5 := by
      rw [intervalIntegral.integral_sub (ii_one_div_log_pow 2 h89967803gt1 hB)
        (ii_one_div_log_pow 5 h89967803gt1 hB)]
    have hΓB := integral_inv_log_sq_ge (y := (3594641 : ℝ)) (x := (89967803 : ℝ)) h3592 h359899
    have h4B := integral_inv_log_pow_four_le h359899
    have hΓT := integral_inv_log_sq_ge (y := (89967803 : ℝ)) (x := (n : ℝ)) (by norm_num) hB
    have h6 := integral_inv_log_pow_five_le hnc
    have h5int : 0 ≤ ∫ t in (3594641 : ℝ)..(89967803 : ℝ), 1 / (log t) ^ 5 := by
      refine intervalIntegral.integral_nonneg h359899 (fun t ht ↦ ?_)
      have hlogt : 0 < log t := Real.log_pos (by linarith [ht.1])
      exact one_div_nonneg.mpr (pow_nonneg hlogt.le 5)
    have h5split : ∫ t in (3594641 : ℝ)..(n : ℝ), 1 / (log t) ^ 5
        = (∫ t in (3594641 : ℝ)..(89967803 : ℝ), 1 / (log t) ^ 5) +
          ∫ t in (89967803 : ℝ)..(n : ℝ), 1 / (log t) ^ 5 :=
      (intervalIntegral.integral_add_adjacent_intervals
        (ii_one_div_log_pow 5 h1lt3594641 h359899)
        (ii_one_div_log_pow 5 h89967803gt1 hB)).symm
    have h5tail : ∫ t in (89967803 : ℝ)..(n : ℝ), 1 / (log t) ^ 5
        ≤ ∫ t in (3594641 : ℝ)..(n : ℝ), 1 / (log t) ^ 5 := by linarith
    have hθn := theta_lower_eta_1_cube (n : ℝ) hB
    have hθndiv : Chebyshev.theta (n : ℝ) / log (n : ℝ)
        ≥ (n : ℝ) / log (n : ℝ) - (n : ℝ) / (log (n : ℝ)) ^ 4 := by
      have hdiv : Chebyshev.theta (n : ℝ) / log (n : ℝ)
          ≥ ((n : ℝ) - (n : ℝ) / (log (n : ℝ)) ^ 3) / log (n : ℝ) :=
        div_le_div_of_nonneg_right hθn hlog.le
      have hlog0 : log (n : ℝ) ≠ 0 := ne_of_gt hlog
      have heq : ((n : ℝ) - (n : ℝ) / (log (n : ℝ)) ^ 3) / log (n : ℝ)
          = (n : ℝ) / log (n : ℝ) - (n : ℝ) / (log (n : ℝ)) ^ 4 := by field_simp
      linarith
    have hfin := final_cmp_high hB
    have hS1 : Chebyshev.theta (n : ℝ) / log (n : ℝ)
        + ((∫ t in (2 : ℝ)..(3594641 : ℝ), Chebyshev.theta t / (t * log t ^ 2))
          + ((∫ t in (3594641 : ℝ)..(89967803 : ℝ), Chebyshev.theta t / (t * log t ^ 2))
            + ∫ t in (89967803 : ℝ)..(n : ℝ), Chebyshev.theta t / (t * log t ^ 2)))
        ≥ (n : ℝ) / log (n : ℝ) - (n : ℝ) / (log (n : ℝ)) ^ 4 + 18400
          + (∫ t in (3594641 : ℝ)..(89967803 : ℝ), (1 / (log t) ^ 2 - (1 / 5) * (1 / (log t) ^ 4)))
          + ∫ t in (89967803 : ℝ)..(n : ℝ), (1 / (log t) ^ 2 - 1 / (log t) ^ 5) := by
      linarith [hθndiv, hhead, hmonoB, hmonoT]
    have hS2 : ∫ t in (3594641 : ℝ)..(89967803 : ℝ), (1 / (log t) ^ 2 - (1 / 5) * (1 / (log t) ^ 4))
        ≥ 89967803 / log 89967803 ^ 2 + 2 * (89967803 / log 89967803 ^ 3) +
          6 * (89967803 / log 89967803 ^ 4) + 24 * (89967803 / log 89967803 ^ 5) +
          120 * (89967803 / log 89967803 ^ 6) + 720 * (89967803 / log 89967803 ^ 7)
        - (3594641 / log (3594641 : ℝ) ^ 2 + 2 * (3594641 / log (3594641 : ℝ) ^ 3) +
          6 * (3594641 / log (3594641 : ℝ) ^ 4) + 24 * (3594641 / log (3594641 : ℝ) ^ 5) +
          120 * (3594641 / log (3594641 : ℝ) ^ 6) + 720 * (3594641 / log (3594641 : ℝ) ^ 7))
        - (1 / 5) * (89967803 / log 89967803 ^ 4 - 3594641 / log (3594641 : ℝ) ^ 4 +
          4 * (89967803 / log 89967803 ^ 5 - 3594641 / log (3594641 : ℝ) ^ 5) +
          20 * (89967803 / log 89967803 ^ 6 - 3594641 / log (3594641 : ℝ) ^ 6) +
          120 * (89967803 / log 89967803 ^ 7 - 3594641 / log (3594641 : ℝ) ^ 7) +
          840 * (89967803 / log 89967803 ^ 8 - 3594641 / log (3594641 : ℝ) ^ 8) +
          6720 * 89967803 ^ ((9 : ℝ) / 10) / log (3594641 : ℝ) ^ 9 +
          17400 * (89967803 / log 89967803 ^ 9)) := by
      rw [htailB]
      linarith [hΓB, h4B]
    have hS3 : ∫ t in (89967803 : ℝ)..(n : ℝ), (1 / (log t) ^ 2 - 1 / (log t) ^ 5)
        ≥ n / log n ^ 2 + 2 * (n / log n ^ 3) + 6 * (n / log n ^ 4) + 24 * (n / log n ^ 5) +
          120 * (n / log n ^ 6) + 720 * (n / log n ^ 7)
        - (89967803 / log 89967803 ^ 2 + 2 * (89967803 / log 89967803 ^ 3) +
          6 * (89967803 / log 89967803 ^ 4) + 24 * (89967803 / log 89967803 ^ 5) +
          120 * (89967803 / log 89967803 ^ 6) + 720 * (89967803 / log 89967803 ^ 7))
        - (n / log n ^ 5 + 5 * (n / log n ^ 6) + 30 * (n / log n ^ 7) + 210 * (n / log n ^ 8) -
          (3594641 / log (3594641 : ℝ) ^ 5 + 5 * (3594641 / log (3594641 : ℝ) ^ 6) +
            30 * (3594641 / log (3594641 : ℝ) ^ 7) +
            210 * (3594641 / log (3594641 : ℝ) ^ 8)) +
          1680 * n ^ ((9 : ℝ) / 10) / log (3594641 : ℝ) ^ 9 +
          4360 * (n / log n ^ 9)) := by
      rw [htailT]
      linarith [hΓT, h5tail, h6]
    calc (n : ℝ) / (log (n : ℝ) - 1 - 1 / log (n : ℝ))
        ≤ (n : ℝ) / log (n : ℝ) + (n : ℝ) / (log (n : ℝ)) ^ 2 + 2 * ((n : ℝ) / (log (n : ℝ)) ^ 3) + 5 * ((n : ℝ) / (log (n : ℝ)) ^ 4) +
        23 * ((n : ℝ) / (log (n : ℝ)) ^ 5) + 115 * ((n : ℝ) / (log (n : ℝ)) ^ 6) + 690 * ((n : ℝ) / (log (n : ℝ)) ^ 7) -
        210 * ((n : ℝ) / (log (n : ℝ)) ^ 8) - 4360 * ((n : ℝ) / (log (n : ℝ)) ^ 9) -
        1680 * (n : ℝ) ^ ((9 : ℝ) / 10) / (log (3594641 : ℝ)) ^ 9 +
        (18400 -
          ((3594641 : ℝ) / (log (3594641 : ℝ)) ^ 2 + 2 * ((3594641 : ℝ) / (log (3594641 : ℝ)) ^ 3) +
            6 * ((3594641 : ℝ) / (log (3594641 : ℝ)) ^ 4) +
            24 * ((3594641 : ℝ) / (log (3594641 : ℝ)) ^ 5) +
            120 * ((3594641 : ℝ) / (log (3594641 : ℝ)) ^ 6) +
            720 * ((3594641 : ℝ) / (log (3594641 : ℝ)) ^ 7))
          + ((3594641 : ℝ) / (log (3594641 : ℝ)) ^ 5 +
              5 * ((3594641 : ℝ) / (log (3594641 : ℝ)) ^ 6) +
              30 * ((3594641 : ℝ) / (log (3594641 : ℝ)) ^ 7) +
              210 * ((3594641 : ℝ) / (log (3594641 : ℝ)) ^ 8))
          - (1 / 5) *
            (((89967803 : ℝ) / (log (89967803 : ℝ)) ^ 4 - (3594641 : ℝ) / (log (3594641 : ℝ)) ^ 4) +
              4 * ((89967803 : ℝ) / (log (89967803 : ℝ)) ^ 5 - (3594641 : ℝ) / (log (3594641 : ℝ)) ^ 5) +
              20 * ((89967803 : ℝ) / (log (89967803 : ℝ)) ^ 6 - (3594641 : ℝ) / (log (3594641 : ℝ)) ^ 6) +
              120 * ((89967803 : ℝ) / (log (89967803 : ℝ)) ^ 7 - (3594641 : ℝ) / (log (3594641 : ℝ)) ^ 7) +
              840 * ((89967803 : ℝ) / (log (89967803 : ℝ)) ^ 8 - (3594641 : ℝ) / (log (3594641 : ℝ)) ^ 8) +
              6720 * (89967803 : ℝ) ^ ((9 : ℝ) / 10) / (log (3594641 : ℝ)) ^ 9 +
              17400 * ((89967803 : ℝ) / (log (89967803 : ℝ)) ^ 9))) := hfin
      _ ≤ (Nat.primeCounting n : ℝ) := by
          rw [hid, hsplit, hsplitB]
          have step2 : (n : ℝ) / log (n : ℝ) + (n : ℝ) / (log (n : ℝ)) ^ 2 + 2 * ((n : ℝ) / (log (n : ℝ)) ^ 3) + 5 * ((n : ℝ) / (log (n : ℝ)) ^ 4) +
        23 * ((n : ℝ) / (log (n : ℝ)) ^ 5) + 115 * ((n : ℝ) / (log (n : ℝ)) ^ 6) + 690 * ((n : ℝ) / (log (n : ℝ)) ^ 7) -
        210 * ((n : ℝ) / (log (n : ℝ)) ^ 8) - 4360 * ((n : ℝ) / (log (n : ℝ)) ^ 9) -
        1680 * (n : ℝ) ^ ((9 : ℝ) / 10) / (log (3594641 : ℝ)) ^ 9 +
        (18400 -
          ((3594641 : ℝ) / (log (3594641 : ℝ)) ^ 2 + 2 * ((3594641 : ℝ) / (log (3594641 : ℝ)) ^ 3) +
            6 * ((3594641 : ℝ) / (log (3594641 : ℝ)) ^ 4) +
            24 * ((3594641 : ℝ) / (log (3594641 : ℝ)) ^ 5) +
            120 * ((3594641 : ℝ) / (log (3594641 : ℝ)) ^ 6) +
            720 * ((3594641 : ℝ) / (log (3594641 : ℝ)) ^ 7))
          + ((3594641 : ℝ) / (log (3594641 : ℝ)) ^ 5 +
              5 * ((3594641 : ℝ) / (log (3594641 : ℝ)) ^ 6) +
              30 * ((3594641 : ℝ) / (log (3594641 : ℝ)) ^ 7) +
              210 * ((3594641 : ℝ) / (log (3594641 : ℝ)) ^ 8))
          - (1 / 5) *
            (((89967803 : ℝ) / (log (89967803 : ℝ)) ^ 4 - (3594641 : ℝ) / (log (3594641 : ℝ)) ^ 4) +
              4 * ((89967803 : ℝ) / (log (89967803 : ℝ)) ^ 5 - (3594641 : ℝ) / (log (3594641 : ℝ)) ^ 5) +
              20 * ((89967803 : ℝ) / (log (89967803 : ℝ)) ^ 6 - (3594641 : ℝ) / (log (3594641 : ℝ)) ^ 6) +
              120 * ((89967803 : ℝ) / (log (89967803 : ℝ)) ^ 7 - (3594641 : ℝ) / (log (3594641 : ℝ)) ^ 7) +
              840 * ((89967803 : ℝ) / (log (89967803 : ℝ)) ^ 8 - (3594641 : ℝ) / (log (3594641 : ℝ)) ^ 8) +
              6720 * (89967803 : ℝ) ^ ((9 : ℝ) / 10) / (log (3594641 : ℝ)) ^ 9 +
              17400 * ((89967803 : ℝ) / (log (89967803 : ℝ)) ^ 9)))
              ≤ (n : ℝ) / log (n : ℝ) - (n : ℝ) / (log (n : ℝ)) ^ 4 + 18400
                + (∫ t in (3594641 : ℝ)..(89967803 : ℝ), (1 / (log t) ^ 2 - (1 / 5) * (1 / (log t) ^ 4)))
                + ∫ t in (89967803 : ℝ)..(n : ℝ), (1 / (log t) ^ 2 - 1 / (log t) ^ 5) := by
            linear_combination hS2 + hS3
          linear_combination hS1 + step2

end

end DecompF6289Task8572

end LeanLab.BS2022GRH
