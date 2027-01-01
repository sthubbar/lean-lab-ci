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
  sorry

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
  sorry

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
  sorry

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
  sorry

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
  sorry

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
