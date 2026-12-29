import LeanLab.LPZ2007.GrahamFiniteReduction
import LeanLab.LPZ2007.GrahamSquarefree
import Mathlib.Algebra.BigOperators.Module
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SumIntegralComparisons

/-!
Graham 1978 page 91. The complementary divisor expansion and its squarefree inner sum.
AI wrote this Lean code. Goldbach is open.
-/

namespace LeanLab.LPZ2007.SplitDensity837

open Finset MeasureTheory
open scoped Interval
open scoped ArithmeticFunction.Moebius

/-- Graham 1978, page 91, first expansion of display 20. Switch the
two divisor sums and parametrize their common multiples. -/
theorem sum_divisor_pairs_lcm (m : ℕ) (F : ℕ → ℕ → ℕ → ℝ) :
    (∑ n ∈ Icc 1 m, ∑ d ∈ n.divisors, ∑ e ∈ n.divisors, F n d e) =
    ∑ d ∈ Icc 1 m, ∑ e ∈ Icc 1 m, ∑ w ∈ Icc 1 (m / d.lcm e), F (d.lcm e * w) d e := by
  have hs (n : ℕ) (hn : n ∈ Icc 1 m) :
      n.divisors = (Icc 1 m).filter (fun d => d ∣ n) := by
    obtain ⟨hn₀, hnm⟩ := mem_Icc.mp hn
    ext d
    simp only [Nat.mem_divisors, mem_filter, mem_Icc]
    constructor
    · rintro ⟨hd, _⟩
      exact ⟨⟨Nat.pos_of_dvd_of_pos hd hn₀, (Nat.le_of_dvd hn₀ hd).trans hnm⟩, hd⟩
    · exact fun ⟨_, hd⟩ => ⟨hd, (show 0 < n from hn₀).ne'⟩
  calc
    _ = ∑ n ∈ Icc 1 m, ∑ d ∈ Icc 1 m, ∑ e ∈ Icc 1 m,
        if d.lcm e ∣ n then F n d e else 0 := by
      refine sum_congr rfl fun n hn => ?_
      rw [hs n hn, sum_filter]
      refine sum_congr rfl fun d _ => ?_
      simp only [sum_filter, Nat.lcm_dvd_iff]
      by_cases hd : d ∣ n <;> simp [hd]
    _ = _ := by
      rw [sum_comm]
      refine sum_congr rfl fun d hd => ?_
      rw [sum_comm]
      refine sum_congr rfl fun e he => ?_
      rw [← sum_filter]
      let l := d.lcm e
      have hl : 0 < l := Nat.lcm_pos (mem_Icc.mp hd).1 (mem_Icc.mp he).1
      refine sum_nbij' (fun n => n / l) (fun w => l * w) ?_ ?_ ?_ ?_ ?_
      · intro n hn
        obtain ⟨hnI, hnl⟩ := mem_filter.mp hn
        have hn₀ := (mem_Icc.mp hnI).1
        exact mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd hn₀ hnl) hl,
          Nat.div_le_div_right (mem_Icc.mp hnI).2⟩
      · intro w hw
        obtain ⟨hw₀, hwm⟩ := mem_Icc.mp hw
        have h := (Nat.le_div_iff_mul_le hl).mp hwm
        exact mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.mul_pos hl hw₀, by simpa [Nat.mul_comm] using h⟩,
          dvd_mul_right l w⟩
      · intro n hn
        rw [Nat.mul_comm, Nat.div_mul_cancel (mem_filter.mp hn).2]
      · intro w _
        exact Nat.mul_div_cancel_left w hl
      · intro n hn
        rw [Nat.mul_comm, Nat.div_mul_cancel (mem_filter.mp hn).2]

/-- The two Möbius weights in Graham 1978, page 91, separate into the
squarefree weight of their shared factor and two exterior Möbius weights. -/
theorem mul_moebius_shared_factor (m r t : ℕ) :
    (μ (m * t) : ℝ) * (μ (m * r) : ℝ) =
      if m.Coprime (r * t) then (μ r : ℝ) * (μ t : ℝ) * (μ m : ℝ) ^ 2 else 0 := by
  simp only [Nat.coprime_mul_iff_right]
  by_cases hr : m.Coprime r
  · by_cases ht : m.Coprime t
    · rw [ite_eq_left ⟨hr, ht⟩,
        ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hr,
        ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime ht]
      push_cast
      ring
    · rw [ite_eq_right (fun h => ht h.2),
        ArithmeticFunction.moebius_eq_zero_of_not_squarefree (mt Nat.coprime_of_squarefree_mul ht)]
      simp
  · rw [ite_eq_right (fun h => hr h.1),
      ArithmeticFunction.moebius_eq_zero_of_not_squarefree (mt Nat.coprime_of_squarefree_mul hr)]
    simp

/-- The squarefree inner sum of Graham 1978, page 91, display 20.
The outer indices are the original two complementary divisors. Their
quotients by their gcd are the two coprime exterior weights. -/
theorem graham_double_tail_squarefree {z₁ z₂ : ℝ} (h₁ : 1 ≤ z₁) (m : ℕ) :
    let B (z : ℝ) (n : ℕ) :=
      ∑ d ∈ n.divisors.filter (fun d => z < (n / d : ℕ)),
        (μ (n / d) : ℝ) * Real.log ((n / d : ℕ) / z)
    (∑ n ∈ Icc 2 m, B z₁ n * B z₂ n) =
      ∑ d ∈ Icc 1 m, ∑ e ∈ Icc 1 m,
        let r := d / d.gcd e
        let t := e / d.gcd e
        (μ r : ℝ) * (μ t : ℝ) *
          ∑ w ∈ (Icc 1 (m / d.lcm e)).filter
              (fun w => z₁ < (w * t : ℕ) ∧ z₂ < (w * r : ℕ) ∧ w.Coprime (r * t)),
            (μ w : ℝ) ^ 2 * Real.log ((w * t : ℕ) / z₁) * Real.log ((w * r : ℕ) / z₂) := by
  intro B
  let W (z : ℝ) (n d : ℕ) := (μ (n / d) : ℝ) * Real.log ((n / d : ℕ) / z)
  let F (n d e : ℕ) :=
    if z₁ < (n / d : ℕ) ∧ z₂ < (n / e : ℕ) then W z₁ n d * W z₂ n e else 0
  have hstart : (∑ n ∈ Icc 2 m, B z₁ n * B z₂ n) = ∑ n ∈ Icc 1 m, B z₁ n * B z₂ n := by
    apply sum_subset (Icc_subset_Icc_left (by decide))
    intro n hn hn'
    have hn₁ : n = 1 := by simp only [mem_Icc] at hn hn'; omega
    subst n
    simp [B, sum_filter, not_lt_of_ge h₁]
  have hexpand (n : ℕ) : B z₁ n * B z₂ n =
      ∑ d ∈ n.divisors, ∑ e ∈ n.divisors, F n d e := by
    change (∑ d ∈ n.divisors.filter (fun d => z₁ < (n / d : ℕ)), W z₁ n d) *
      (∑ e ∈ n.divisors.filter (fun e => z₂ < (n / e : ℕ)), W z₂ n e) = _
    rw [sum_filter, sum_filter, sum_mul]
    simp_rw [mul_sum]
    refine sum_congr rfl fun d _ => sum_congr rfl fun e _ => ?_
    by_cases hd : z₁ < (n / d : ℕ) <;> by_cases he : z₂ < (n / e : ℕ) <;> simp [F, W, hd, he]
  rw [hstart, sum_congr rfl (fun n _ => hexpand n), sum_divisor_pairs_lcm]
  refine sum_congr rfl fun d hd => sum_congr rfl fun e he => ?_
  let q := d.gcd e
  let r := d / q
  let t := e / q
  have hd₀ : 0 < d := (mem_Icc.mp hd).1
  have he₀ : 0 < e := (mem_Icc.mp he).1
  have hq₀ : 0 < q := Nat.gcd_pos_of_pos_left _ hd₀
  have hdr : r * q = d := Nat.div_mul_cancel (Nat.gcd_dvd_left d e)
  have het : t * q = e := Nat.div_mul_cancel (Nat.gcd_dvd_right d e)
  have hld : d.lcm e = d * t := by
    apply Nat.eq_of_mul_eq_mul_left hq₀
    calc
      q * d.lcm e = d * e := Nat.gcd_mul_lcm d e
      _ = q * (d * t) := by rw [← het]; ring
  have hle : d.lcm e = e * r := by
    apply Nat.eq_of_mul_eq_mul_left hq₀
    calc
      q * d.lcm e = d * e := Nat.gcd_mul_lcm d e
      _ = q * (e * r) := by rw [← hdr]; ring
  dsimp only
  rw [sum_filter, mul_sum]
  refine sum_congr rfl fun w _ => ?_
  have hdw : d.lcm e * w / d = w * t := by
    rw [hld, mul_assoc, Nat.mul_div_cancel_left _ hd₀, Nat.mul_comm]
  have hew : d.lcm e * w / e = w * r := by
    rw [hle, mul_assoc, Nat.mul_div_cancel_left _ he₀, Nat.mul_comm]
  simp only [F, W, hdw, hew]
  change (if z₁ < (w * t : ℕ) ∧ z₂ < (w * r : ℕ) then _ else _) =
      (μ r : ℝ) * (μ t : ℝ) *
        (if z₁ < (w * t : ℕ) ∧ z₂ < (w * r : ℕ) ∧ w.Coprime (r * t) then _ else _)
  by_cases hw₁ : z₁ < (w * t : ℕ)
  · by_cases hw₂ : z₂ < (w * r : ℕ)
    · simp only [hw₁, hw₂, true_and, ite_true]
      rw [show ((μ (w * t) : ℝ) * Real.log ((w * t : ℕ) / z₁)) *
          ((μ (w * r) : ℝ) * Real.log ((w * r : ℕ) / z₂)) =
          ((μ (w * t) : ℝ) * (μ (w * r) : ℝ)) * Real.log ((w * t : ℕ) / z₁) *
            Real.log ((w * r : ℕ) / z₂) by ring, mul_moebius_shared_factor]
      split_ifs <;> ring
    · simp only [hw₁, hw₂, true_and, false_and, ite_false, mul_zero]
  · simp only [hw₁, false_and, ite_false, mul_zero]

/-- Summation by parts in the use of Graham 1978, page 88, Lemma 3
on page 91. An increasing nonnegative weight costs at most twice its
last value times the uniform squarefree count error. -/
theorem coprime_squarefree_count_weighted {q : ℕ} (hq : q ≠ 0) (m : ℕ)
    (W : ℕ → ℝ) (hW : Monotone W) (hW₀ : 0 ≤ W 0) :
    let D := (6 / Real.pi ^ 2) * ∏ p ∈ q.primeFactors, (p : ℝ) / (p + 1)
    |(∑ n ∈ (Icc 1 m).filter (fun n => n.Coprime q), (μ n : ℝ) ^ 2 * W n) -
      D * ∑ n ∈ Icc 1 m, W n| ≤
      6 * Real.sqrt (m : ℝ) * (∏ p ∈ q.primeFactors, (1 + (Real.sqrt (p : ℝ))⁻¹)) * W m := by
  intro D
  let A := ∏ p ∈ q.primeFactors, (1 + (Real.sqrt (p : ℝ))⁻¹)
  let C := 3 * Real.sqrt (m : ℝ) * A
  let g (n : ℕ) : ℝ := (if (n + 1).Coprime q then (μ (n + 1) : ℝ) ^ 2 else 0) - D
  let w (n : ℕ) := W (n + 1)
  have hA : 0 ≤ A := prod_nonneg fun _ _ => by positivity
  have hw (n : ℕ) : 0 ≤ w n := hW₀.trans (hW (Nat.zero_le _))
  have hsum (f : ℕ → ℝ) (k : ℕ) :
      (∑ n ∈ Icc 1 k, f n) = ∑ i ∈ range k, f (i + 1) := by
    simpa [Ico_add_one_right_eq_Icc, Nat.add_comm] using sum_Ico_eq_sum_range f 1 (k + 1)
  have hpartial (k : ℕ) (hk : k ≤ m) : |∑ i ∈ range k, g i| ≤ C := by
    have h := coprime_squarefree_count_graham hq k
    rw [sum_filter, hsum, mul_assoc] at h
    have h' : (∑ i ∈ range k, g i) =
        (∑ i ∈ range k, if (i + 1).Coprime q then (μ (i + 1) : ℝ) ^ 2 else 0) - (k : ℝ) * D := by
      simp only [g, sum_sub_distrib, sum_const, card_range, nsmul_eq_mul]
    rw [h']
    exact h.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (by exact_mod_cast hk)) (by norm_num)) hA)
  have hcalc :
      (∑ n ∈ (Icc 1 m).filter (fun n => n.Coprime q), (μ n : ℝ) ^ 2 * W n) -
          D * ∑ n ∈ Icc 1 m, W n =
      ∑ i ∈ range m, w i * g i := by
    rw [sum_filter, hsum, hsum, mul_sum, ← sum_sub_distrib]
    refine sum_congr rfl fun i _ => ?_
    simp only [g, w, mul_sub, mul_ite, mul_zero, mul_comm]
  by_cases hm : m = 0
  · subst m
    simp
  have hm₁ : 1 ≤ m := Nat.pos_of_ne_zero hm
  have hlast : w (m - 1) = W m := congrArg W (Nat.sub_add_cancel hm₁)
  have hlastbound : |w (m - 1) * ∑ i ∈ range m, g i| ≤ W m * C := by
    rw [abs_mul, abs_of_nonneg (hw _), hlast]
    exact mul_le_mul_of_nonneg_left (hpartial m le_rfl) (hW₀.trans (hW (Nat.zero_le _)))
  have hdiff : |∑ i ∈ range (m - 1), (w (i + 1) - w i) * ∑ j ∈ range (i + 1), g j| ≤ W m * C := by
    calc
      _ ≤ ∑ i ∈ range (m - 1), |(w (i + 1) - w i) * ∑ j ∈ range (i + 1), g j| :=
        abs_sum_le_sum_abs _ _
      _ ≤ ∑ i ∈ range (m - 1), (w (i + 1) - w i) * C := by
        refine sum_le_sum fun i hi => ?_
        have hwi : 0 ≤ w (i + 1) - w i := sub_nonneg.mpr (hW (by omega))
        rw [abs_mul, abs_of_nonneg hwi]
        exact mul_le_mul_of_nonneg_left (hpartial (i + 1) (by
          have := mem_range.mp hi
          omega)) hwi
      _ = (W m - w 0) * C := by rw [← sum_mul, sum_range_sub, hlast]
      _ ≤ W m * C := mul_le_mul_of_nonneg_right (sub_le_self _ (hw _)) (by dsimp [C]; positivity)
  rw [hcalc, show (∑ i ∈ range m, w i * g i) = ∑ i ∈ range m, w i • g i by rfl,
    sum_range_by_parts w g, smul_eq_mul]
  simp_rw [smul_eq_mul]
  exact (abs_sub _ _).trans (by dsimp [C, A] at hlastbound hdiff; nlinarith only [hlastbound, hdiff])

/-- The inner squarefree sum in Graham 1978, page 91, admits the
density replacement with a square-root remainder. The two logarithms
are clipped to zero below their cutoffs. -/
theorem graham_squarefree_log_product_error {r t : ℕ} (hr : 0 < r) (ht : 0 < t)
    {z₁ z₂ : ℝ} (hz₁ : 0 < z₁) (hz₂ : 0 < z₂) (m : ℕ) :
    let W (n : ℕ) := max 0 (Real.log ((n * t : ℕ) / z₁)) *
      max 0 (Real.log ((n * r : ℕ) / z₂))
    let D := (6 / Real.pi ^ 2) * ∏ p ∈ (r * t).primeFactors, (p : ℝ) / (p + 1)
    |(∑ n ∈ (Icc 1 m).filter (fun n => n.Coprime (r * t)), (μ n : ℝ) ^ 2 * W n) -
      D * ∑ n ∈ Icc 1 m, W n| ≤
      6 * Real.sqrt (m : ℝ) * (∏ p ∈ (r * t).primeFactors, (1 + (Real.sqrt (p : ℝ))⁻¹)) * W m := by
  intro W D
  have hlog (k : ℕ) (hk : 0 < k) (z : ℝ) (hz : 0 < z) :
      Monotone (fun n : ℕ => max 0 (Real.log ((n * k : ℕ) / z))) := by
    intro a b hab
    by_cases ha : a = 0
    · simp [ha]
    · refine max_le_max le_rfl (Real.log_le_log (by positivity) ?_)
      exact div_le_div_of_nonneg_right (by exact_mod_cast Nat.mul_le_mul_right k hab) hz.le
  have hW : Monotone W := by
    intro a b hab
    exact mul_le_mul (hlog t ht _ hz₁ hab) (hlog r hr _ hz₂ hab)
      (le_max_left _ _) (le_max_left _ _)
  exact coprime_squarefree_count_weighted (Nat.mul_ne_zero hr.ne' ht.ne') m W hW (by dsimp [W]; positivity)

open Set

/-- The elementary integral in the main term on Graham 1978, page 91.
The lower endpoint is the larger of the two logarithmic cutoffs. -/
theorem graham_log_product_integral {a b M : ℝ} (ha : 0 < a) (hab : a ≤ b) (hM : b ≤ M) :
    (∫ x in b..M, Real.log (x / a) * Real.log (x / b)) =
      M * ((Real.log (M / a) - 1) * (Real.log (M / b) - 1) + 1) +
        b * (Real.log (b / a) - 2) := by
  have hb := ha.trans_le hab
  let u (x : ℝ) := Real.log x - Real.log a
  let v (x : ℝ) := Real.log x - Real.log b
  let F (x : ℝ) := x * ((u x - 1) * (v x - 1) + 1)
  have hd (x : ℝ) (hx : x ∈ [[b, M]]) :
      HasDerivAt F (Real.log (x / a) * Real.log (x / b)) x := by
    have hx₀ : 0 < x := hb.trans_le ((uIcc_of_le hM ▸ hx).1)
    have hu : HasDerivAt (fun y => u y - 1) x⁻¹ x :=
      ((Real.hasDerivAt_log hx₀.ne').sub_const _).sub_const _
    have hv : HasDerivAt (fun y => v y - 1) x⁻¹ x :=
      ((Real.hasDerivAt_log hx₀.ne').sub_const _).sub_const _
    convert (hasDerivAt_id x).mul ((hu.mul hv).add_const 1) using 1
    · rfl
    · rw [Real.log_div hx₀.ne' ha.ne', Real.log_div hx₀.ne' hb.ne']
      dsimp [u, v]
      field_simp [hx₀.ne']
      ring
  have hc : ContinuousOn (fun x : ℝ => Real.log (x / a) * Real.log (x / b)) [[b, M]] := by
    refine continuousOn_of_forall_continuousAt fun x hx => ?_
    have hx₀ : 0 < x := hb.trans_le ((uIcc_of_le hM ▸ hx).1)
    have hA : ContinuousAt (fun y : ℝ => y / a) x := by fun_prop
    have hB : ContinuousAt (fun y : ℝ => y / b) x := by fun_prop
    have hₐ : ContinuousAt (fun y : ℝ => Real.log (y / a)) x :=
      (Real.continuousAt_log (div_pos hx₀ ha).ne').comp (f := fun y : ℝ => y / a) hA
    have hᵦ : ContinuousAt (fun y : ℝ => Real.log (y / b)) x :=
      (Real.continuousAt_log (div_pos hx₀ hb).ne').comp (f := fun y : ℝ => y / b) hB
    exact hₐ.mul hᵦ
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hc.intervalIntegrable)]
  dsimp [F, u, v]
  rw [Real.log_div (hb.trans_le hM).ne' ha.ne', Real.log_div (hb.trans_le hM).ne' hb.ne',
    Real.log_div hb.ne' ha.ne']
  ring

/-- Replacing the increasing clipped logarithmic sum by its integral
costs at most its final weight. This is the endpoint correction for
Graham 1978, page 91. -/
theorem graham_log_product_sum_integral_error {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (m : ℕ) :
    let W (x : ℝ) := max 0 (Real.log (x / a)) * max 0 (Real.log (x / b))
    |(∑ n ∈ Finset.Icc 1 m, W n) - ∫ x in 0..(m : ℝ), W x| ≤ W m := by
  intro W
  have hclipped (d : ℝ) (hd : 0 < d) :
      MonotoneOn (fun x : ℝ => max 0 (Real.log (x / d))) (Ici 0) := by
    intro x hx y hy hxy
    obtain rfl | hx₀ := eq_or_lt_of_le (show 0 ≤ x from hx)
    · simp
    · exact max_le_max le_rfl
        (Real.log_le_log (div_pos hx₀ hd) (div_le_div_of_nonneg_right hxy hd.le))
  have hW : MonotoneOn W (Icc (0 : ℝ) (m : ℝ)) := by
    intro x hx y hy hxy
    exact mul_le_mul (hclipped a ha hx.1 hy.1 hxy) (hclipped b hb hx.1 hy.1 hxy)
      (le_max_left _ _) (le_max_left _ _)
  have hl := MonotoneOn.sum_le_integral (x₀ := (0 : ℝ)) (a := m) (f := W) (by simpa using hW)
  have hu := MonotoneOn.integral_le_sum (x₀ := (0 : ℝ)) (a := m) (f := W) (by simpa using hW)
  simp only [zero_add] at hl hu
  have hS : (∑ n ∈ Finset.Icc 1 m, W n) = ∑ i ∈ Finset.range m, W ((i + 1 : ℕ) : ℝ) := by
    simpa [Finset.Ico_add_one_right_eq_Icc, Nat.add_comm] using
      Finset.sum_Ico_eq_sum_range (fun n : ℕ => W n) 1 (m + 1)
  have hW₀ : W 0 = 0 := by simp [W]
  rw [hS, abs_of_nonneg (sub_nonneg.mpr hu)]
  have hdiff : (∑ i ∈ Finset.range m, W ((i + 1 : ℕ) : ℝ)) -
      (∑ i ∈ Finset.range m, W (i : ℝ)) = W m := by
    rw [← Finset.sum_sub_distrib, Finset.sum_range_sub (fun i : ℕ => W (i : ℝ)) m, Nat.cast_zero, hW₀, sub_zero]
  linarith only [hl, hdiff]

/-- Below the larger cutoff the product of clipped logarithms vanishes.
Above it the integrand is the product of the two ordinary logarithms. -/
theorem graham_clipped_log_product_integral {a b M : ℝ} (ha : 0 < a) (hab : a ≤ b) (hM : b ≤ M) :
    (∫ x in 0..M, max 0 (Real.log (x / a)) * max 0 (Real.log (x / b))) =
      M * ((Real.log (M / a) - 1) * (Real.log (M / b) - 1) + 1) +
        b * (Real.log (b / a) - 2) := by
  have hb := ha.trans_le hab
  let W (x : ℝ) := max 0 (Real.log (x / a)) * max 0 (Real.log (x / b))
  have hzero (x : ℝ) (hx : x ∈ [[0, b]]) : W x = 0 := by
    rw [uIcc_of_le hb.le] at hx
    have hh := Real.log_nonpos (div_nonneg hx.1 hb.le) ((div_le_one hb).mpr hx.2)
    simp [W, max_eq_left hh]
  have hpos (x : ℝ) (hx : x ∈ [[b, M]]) : W x = Real.log (x / a) * Real.log (x / b) := by
    rw [uIcc_of_le hM] at hx
    simp only [W, max_eq_right (Real.log_nonneg ((one_le_div ha).mpr (hab.trans hx.1))),
      max_eq_right (Real.log_nonneg ((one_le_div hb).mpr hx.1))]
  have hi₁ : IntervalIntegrable W volume 0 b := by
    refine (intervalIntegrable_const (c := (0 : ℝ))).congr ?_
    exact fun x hx => (hzero x (uIoc_subset_uIcc hx)).symm
  have hi₂ : IntervalIntegrable W volume b M := by
    have hc : ContinuousOn W [[b, M]] := by
      refine continuousOn_of_forall_continuousAt fun x hx => ?_
      rw [uIcc_of_le hM] at hx
      have hx₀ : 0 < x := hb.trans_le hx.1
      unfold W
      exact ((continuousAt_const).max
        ((Real.continuousAt_log (div_pos hx₀ ha).ne').comp (f := fun y : ℝ => y / a) (by fun_prop))).mul
        ((continuousAt_const).max
          ((Real.continuousAt_log (div_pos hx₀ hb).ne').comp (f := fun y : ℝ => y / b) (by fun_prop)))
    exact hc.intervalIntegrable
  change (∫ x in 0..M, W x) = _
  rw [← intervalIntegral.integral_add_adjacent_intervals hi₁ hi₂,
    intervalIntegral.integral_congr hzero, intervalIntegral.integral_congr hpos,
    intervalIntegral.integral_zero, zero_add, graham_log_product_integral ha hab hM]

/-- The squarefree logarithmic sum has the continuous main term on
Graham 1978, page 91, with an explicit square-root remainder and one
endpoint error. The larger cutoff is b. -/
theorem graham_squarefree_log_integral_error {q : ℕ} (hq : q ≠ 0) (m : ℕ)
    {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) (hbm : b ≤ (m : ℝ)) :
    let W (x : ℝ) := max 0 (Real.log (x / a)) * max 0 (Real.log (x / b))
    let D := (6 / Real.pi ^ 2) * ∏ p ∈ q.primeFactors, (p : ℝ) / (p + 1)
    |(∑ n ∈ (Finset.Icc 1 m).filter (fun n => n.Coprime q), (μ n : ℝ) ^ 2 * W n) -
      D * ((m : ℝ) * ((Real.log ((m : ℝ) / a) - 1) * (Real.log ((m : ℝ) / b) - 1) + 1) +
        b * (Real.log (b / a) - 2))| ≤
      (6 * Real.sqrt (m : ℝ) * (∏ p ∈ q.primeFactors, (1 + (Real.sqrt (p : ℝ))⁻¹)) + D) * W m := by
  intro W D
  have hb := ha.trans_le hab
  have hlog (d : ℝ) (hd : 0 < d) :
      Monotone (fun n : ℕ => max 0 (Real.log ((n : ℝ) / d))) := by
    intro u v huv
    by_cases hu : u = 0
    · simp [hu]
    · exact max_le_max le_rfl (Real.log_le_log (by positivity) (by gcongr))
  have hW : Monotone (fun n : ℕ => W n) := fun u v huv =>
    mul_le_mul (hlog a ha huv) (hlog b hb huv) (le_max_left _ _) (le_max_left _ _)
  have h₁ := coprime_squarefree_count_weighted hq m (fun n => W n) hW (by dsimp [W]; positivity)
  have h₂ := graham_log_product_sum_integral_error ha hb m
  dsimp only at h₁ h₂
  have hD : 0 ≤ D := by
    dsimp [D]
    exact mul_nonneg (by positivity) (Finset.prod_nonneg (fun _ _ => by positivity))
  rw [← graham_clipped_log_product_integral ha hab hbm]
  change |(∑ n ∈ (Finset.Icc 1 m).filter (fun n => n.Coprime q), (μ n : ℝ) ^ 2 * W n) -
    D * ∫ x in 0..(m : ℝ), W x| ≤ _
  rw [show (∑ n ∈ (Finset.Icc 1 m).filter (fun n => n.Coprime q), (μ n : ℝ) ^ 2 * W n) -
      D * ∫ x in 0..(m : ℝ), W x =
    ((∑ n ∈ (Finset.Icc 1 m).filter (fun n => n.Coprime q), (μ n : ℝ) ^ 2 * W n) -
      D * ∑ n ∈ Finset.Icc 1 m, W n) + D * ((∑ n ∈ Finset.Icc 1 m, W n) - ∫ x in 0..(m : ℝ), W x) by ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_of_nonneg hD, add_mul]
  exact add_le_add h₁ (mul_le_mul_of_nonneg_left h₂ hD)

end LeanLab.LPZ2007.SplitDensity837
