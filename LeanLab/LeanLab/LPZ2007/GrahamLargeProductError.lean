import LeanLab.LPZ2007.GrahamFiniteReduction
import Mathlib.Analysis.SumIntegralComparisons
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
The accumulated squarefree error in Graham 1978, display 22.
AI wrote this Lean code. Goldbach is open.
-/

open Finset MeasureTheory
open scoped ArithmeticFunction.Moebius

namespace LeanLab.LPZ2007.SplitDensity837

/-- An integral comparison for the reciprocal power used in the outer
error of Graham 1978, page 92, display 22. -/
theorem graham_reciprocal_three_quarters_sum (m : ℕ) :
    (∑ n ∈ Icc 1 m, (n : ℝ) ^ (-(3 / 4) : ℝ)) ≤ 4 * (m : ℝ) ^ (1 / 4 : ℝ) := by
  have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg _
  have hanti : AntitoneOn (fun x : ℝ => x ^ (-(3 / 4) : ℝ)) (Set.Ioc 0 (0 + (m : ℝ))) :=
    fun x hx _ _ hxy => Real.rpow_le_rpow_of_nonpos hx.1 hxy (by norm_num)
  have hi : IntervalIntegrable (fun x : ℝ => x ^ (-(3 / 4) : ℝ)) volume 0 m :=
    intervalIntegral.intervalIntegrable_rpow' (by norm_num)
  have hi' : IntegrableOn (fun x : ℝ => x ^ (-(3 / 4) : ℝ)) (Set.Icc 0 (0 + (m : ℝ))) := by
    rw [zero_add, integrableOn_Icc_iff_integrableOn_Ioc]
    exact (intervalIntegrable_iff_integrableOn_Ioc_of_le hm).mp hi
  have h := hanti.sum_le_integral_of_integrableOn hi'
  simp only [zero_add, integral_rpow (Or.inl (by norm_num : (-1 : ℝ) < -(3 / 4))),
    show (-(3 / 4) + 1 : ℝ) = 1 / 4 by norm_num, Real.zero_rpow (by norm_num : (1 / 4 : ℝ) ≠ 0),
    sub_zero, div_div_eq_mul_div, div_one] at h
  rw [LeanLab.PNTPort.BV.sum_Icc_one_eq_range]
  simpa only [Nat.cast_add, Nat.cast_one, div_eq_mul_inv, inv_div, div_one, mul_comm] using h

/-- The divisor weight with exponent minus a third and the reciprocal
square root logarithmic weight have sum bounded by a constant times the
square root of the cutoff. Graham 1978, pages 92 to 93, display 22. -/
theorem graham_divisor_log_sqrt_sum :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ X : ℝ, 1 ≤ X →
      (∑ n ∈ Icc 1 ⌊X⌋₊,
        (∑ d ∈ n.divisors, (d : ℝ) ^ (-(1 / 3) : ℝ)) *
          (n : ℝ) ^ (-(1 / 2) : ℝ) * Real.log (2 * X / n)) ≤
        C * X ^ (1 / 2 : ℝ) := by
  let D := ∑' d : ℕ, (d : ℝ) ^ (-(4 / 3) : ℝ)
  have hD : 0 ≤ D := tsum_nonneg fun _ => by positivity
  have hs : Summable (fun d : ℕ => (d : ℝ) ^ (-(4 / 3) : ℝ)) :=
    Real.summable_nat_rpow.mpr (by norm_num)
  refine ⟨16 * (2 : ℝ) ^ (1 / 4 : ℝ) * D, by positivity, ?_⟩
  intro X hX
  have hXP : 0 < X := by linarith
  let m := ⌊X⌋₊
  let V (n : ℕ) := ∑ d ∈ n.divisors, (d : ℝ) ^ (-(1 / 3) : ℝ)
  have hV (n : ℕ) : 0 ≤ V n := sum_nonneg fun _ _ => by positivity
  have hpoint (n : ℕ) (hn : n ∈ Icc 1 m) :
      V n * (n : ℝ) ^ (-(1 / 2) : ℝ) * Real.log (2 * X / n) ≤
        (4 * (2 * X) ^ (1 / 4 : ℝ)) * (V n * (n : ℝ) ^ (-(3 / 4) : ℝ)) := by
    have hnP : (0 : ℝ) < n := by exact_mod_cast (mem_Icc.mp hn).1
    have hq : 0 < 2 * X / (n : ℝ) := by positivity
    have hlog := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hq (1 / 4 : ℝ))
    rw [Real.log_rpow hq] at hlog
    have hh : Real.log (2 * X / n) ≤ 4 * (2 * X / (n : ℝ)) ^ (1 / 4 : ℝ) := by linarith
    calc
      _ ≤ V n * (n : ℝ) ^ (-(1 / 2) : ℝ) * (4 * (2 * X / (n : ℝ)) ^ (1 / 4 : ℝ)) :=
        mul_le_mul_of_nonneg_left hh (by positivity)
      _ = _ := by
        rw [Real.div_rpow (by positivity) hnP.le, div_eq_mul_inv ((2 * X) ^ (1 / 4 : ℝ)), ← Real.rpow_neg hnP.le]
        rw [show V n * (n : ℝ) ^ (-(1 / 2) : ℝ) *
            (4 * ((2 * X) ^ (1 / 4 : ℝ) * (n : ℝ) ^ (-(1 / 4) : ℝ))) =
            (4 * (2 * X) ^ (1 / 4 : ℝ)) * (V n * ((n : ℝ) ^ (-(1 / 2) : ℝ) *
              (n : ℝ) ^ (-(1 / 4) : ℝ))) by ring, ← Real.rpow_add hnP]
        norm_num
  have hconv :
      (∑ n ∈ Icc 1 m, V n * (n : ℝ) ^ (-(3 / 4) : ℝ)) =
        ∑ d ∈ Icc 1 m, (d : ℝ) ^ (-(13 / 12) : ℝ) *
          ∑ j ∈ Icc 1 (m / d), (j : ℝ) ^ (-(3 / 4) : ℝ) := by
    calc
      _ = ∑ n ∈ Icc 1 m, ∑ p ∈ n.divisorsAntidiagonal,
          (p.1 : ℝ) ^ (-(13 / 12) : ℝ) * (p.2 : ℝ) ^ (-(3 / 4) : ℝ) := by
        refine sum_congr rfl fun n hn => ?_
        rw [show V n = _ by rfl, sum_mul,
          Nat.sum_divisorsAntidiagonal (fun d j => (d : ℝ) ^ (-(13 / 12) : ℝ) * (j : ℝ) ^ (-(3 / 4) : ℝ))]
        refine sum_congr rfl fun d hd => ?_
        have hdP : (0 : ℝ) < d := by exact_mod_cast Nat.pos_of_mem_divisors hd
        have he : (d : ℝ) * ((n / d : ℕ) : ℝ) = n := by
          exact_mod_cast Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hd)
        conv_lhs => rw [← he, Real.mul_rpow hdP.le (Nat.cast_nonneg _), ← mul_assoc, ← Real.rpow_add hdP]
        norm_num
      _ = _ := by rw [LeanLab.PNTPort.BV.sum_Icc_divisorsAntidiagonal]; simp_rw [mul_sum]
  have hupper :
      (∑ n ∈ Icc 1 m, V n * (n : ℝ) ^ (-(3 / 4) : ℝ)) ≤ 4 * X ^ (1 / 4 : ℝ) * D := by
    rw [hconv]
    calc
      _ ≤ ∑ d ∈ Icc 1 m, (4 * X ^ (1 / 4 : ℝ)) * (d : ℝ) ^ (-(4 / 3) : ℝ) := by
        refine sum_le_sum fun d hd => ?_
        have hdP : (0 : ℝ) < d := by exact_mod_cast (mem_Icc.mp hd).1
        have hmX : (m : ℝ) ≤ X := Nat.floor_le hXP.le
        have hdX : ((m / d : ℕ) : ℝ) ≤ X / d :=
          Nat.cast_div_le.trans (div_le_div_of_nonneg_right hmX hdP.le)
        calc
          _ ≤ (d : ℝ) ^ (-(13 / 12) : ℝ) * (4 * (X / d) ^ (1 / 4 : ℝ)) := by
            gcongr
            exact (graham_reciprocal_three_quarters_sum (m / d)).trans
              (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (Nat.cast_nonneg _) hdX (by norm_num)) (by norm_num))
          _ = _ := by
            rw [Real.div_rpow hXP.le hdP.le, div_eq_mul_inv (X ^ (1 / 4 : ℝ)), ← Real.rpow_neg hdP.le]
            rw [show (d : ℝ) ^ (-(13 / 12) : ℝ) * (4 * (X ^ (1 / 4 : ℝ) * (d : ℝ) ^ (-(1 / 4) : ℝ))) =
                (4 * X ^ (1 / 4 : ℝ)) * ((d : ℝ) ^ (-(13 / 12) : ℝ) * (d : ℝ) ^ (-(1 / 4) : ℝ)) by ring,
              ← Real.rpow_add hdP]
            norm_num
      _ ≤ _ := by
        rw [← mul_sum]
        exact mul_le_mul_of_nonneg_left (hs.sum_le_tsum _ fun _ _ => by positivity) (by positivity)
  calc
    _ ≤ ∑ n ∈ Icc 1 m, (4 * (2 * X) ^ (1 / 4 : ℝ)) * (V n * (n : ℝ) ^ (-(3 / 4) : ℝ)) :=
      sum_le_sum hpoint
    _ ≤ (4 * (2 * X) ^ (1 / 4 : ℝ)) * (4 * X ^ (1 / 4 : ℝ) * D) := by
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left hupper (by positivity)
    _ = _ := by
      rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) hXP.le,
        show 4 * ((2 : ℝ) ^ (1 / 4 : ℝ) * X ^ (1 / 4 : ℝ)) * (4 * X ^ (1 / 4 : ℝ) * D) =
          (16 * (2 : ℝ) ^ (1 / 4 : ℝ) * D) * (X ^ (1 / 4 : ℝ) * X ^ (1 / 4 : ℝ)) by ring,
        ← Real.rpow_add hXP]
      norm_num

/-- The accumulated squarefree-count error in the large product range
is linear in the sample size. Graham 1978, page 92, display 22. -/
theorem graham_large_product_squarefree_error :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ Z W N : ℝ, 1 ≤ Z → Z ≤ W → W ≤ N → N ≤ Z * W →
      N ^ (1 / 2 : ℝ) *
        (∑ q ∈ Icc 1 ⌊N / W⌋₊, (q : ℝ) ^ (-(1 / 2) : ℝ) *
          (∑ t ∈ Icc 1 ⌊N / ((q : ℝ) * W)⌋₊,
            (∑ d ∈ t.divisors, (d : ℝ) ^ (-(1 / 3) : ℝ)) *
              (t : ℝ) ^ (-(1 / 2) : ℝ) * Real.log (2 * (N / ((q : ℝ) * W)) / t)) *
          (∑ r ∈ Icc 1 ⌊N / ((q : ℝ) * Z)⌋₊,
            (∑ d ∈ r.divisors, (d : ℝ) ^ (-(1 / 3) : ℝ)) *
              (r : ℝ) ^ (-(1 / 2) : ℝ) * Real.log (2 * (N / ((q : ℝ) * Z)) / r))) ≤
        C * N := by
  obtain ⟨K, hK, hKsum⟩ := graham_divisor_log_sqrt_sum
  let D := ∑' q : ℕ, (q : ℝ) ^ (-(3 / 2) : ℝ)
  have hD : 0 ≤ D := tsum_nonneg fun _ => by positivity
  have hs : Summable (fun q : ℕ => (q : ℝ) ^ (-(3 / 2) : ℝ)) :=
    Real.summable_nat_rpow.mpr (by norm_num)
  refine ⟨K ^ 2 * D, by positivity, ?_⟩
  intro Z W N hZ hZW hWN hN
  have hZP : 0 < Z := by linarith
  have hWP : 0 < W := hZP.trans_le hZW
  have hNP : 0 < N := hWP.trans_le hWN
  let T (X : ℝ) := ∑ j ∈ Icc 1 ⌊X⌋₊, (∑ d ∈ j.divisors, (d : ℝ) ^ (-(1 / 3) : ℝ)) *
    (j : ℝ) ^ (-(1 / 2) : ℝ) * Real.log (2 * X / j)
  have hT (X : ℝ) (hX : 1 ≤ X) : 0 ≤ T X := by
    apply sum_nonneg
    intro j hj
    have hjP : (0 : ℝ) < j := by exact_mod_cast (mem_Icc.mp hj).1
    have hjX : (j : ℝ) ≤ X := (Nat.le_floor_iff (by linarith)).mp (mem_Icc.mp hj).2
    have hlog : 0 ≤ Real.log (2 * X / j) := Real.log_nonneg
      ((le_div_iff₀ hjP).mpr (by linarith))
    have hd : 0 ≤ ∑ d ∈ j.divisors, (d : ℝ) ^ (-(1 / 3) : ℝ) :=
      sum_nonneg fun _ _ => by positivity
    positivity
  have hpoint (q : ℕ) (hq : q ∈ Icc 1 ⌊N / W⌋₊) :
      (q : ℝ) ^ (-(1 / 2) : ℝ) * T (N / ((q : ℝ) * W)) * T (N / ((q : ℝ) * Z)) ≤
        K ^ 2 * N ^ (1 / 2 : ℝ) * (q : ℝ) ^ (-(3 / 2) : ℝ) := by
    have hqP : (0 : ℝ) < q := by exact_mod_cast (mem_Icc.mp hq).1
    have hqW : (q : ℝ) * W ≤ N :=
      (le_div_iff₀ hWP).mp ((Nat.le_floor_iff (by positivity)).mp (mem_Icc.mp hq).2)
    have hqZ : (q : ℝ) * Z ≤ N := (mul_le_mul_of_nonneg_left hZW hqP.le).trans hqW
    let x := N / ((q : ℝ) * W)
    let y := N / ((q : ℝ) * Z)
    have hx : 1 ≤ x := (le_div_iff₀ (mul_pos hqP hWP)).mpr (by simpa using hqW)
    have hy : 1 ≤ y := (le_div_iff₀ (mul_pos hqP hZP)).mpr (by simpa using hqZ)
    have hxy : x * y ≤ N / (q : ℝ) ^ 2 := by
      dsimp [x, y]
      rw [div_mul_div_comm]
      apply (div_le_div_iff₀ (by positivity) (sq_pos_of_pos hqP)).mpr
      have hm := mul_le_mul_of_nonneg_left hN (show 0 ≤ N * (q : ℝ) ^ 2 by positivity)
      convert hm using 1 <;> ring
    have hpower : x ^ (1 / 2 : ℝ) * y ^ (1 / 2 : ℝ) ≤ N ^ (1 / 2 : ℝ) / q := by
      rw [← Real.mul_rpow (by linarith) (by linarith)]
      refine (Real.rpow_le_rpow (by positivity) hxy (by norm_num)).trans_eq ?_
      rw [Real.div_rpow hNP.le (by positivity), ← Real.rpow_natCast, ← Real.rpow_mul hqP.le]
      norm_num
    change (q : ℝ) ^ (-(1 / 2) : ℝ) * T x * T y ≤ _
    calc
      _ ≤ (q : ℝ) ^ (-(1 / 2) : ℝ) * (K * x ^ (1 / 2 : ℝ)) * (K * y ^ (1 / 2 : ℝ)) := by
        have hx₀ := hT x hx
        have hy₀ := hT y hy
        gcongr
        · exact hKsum x hx
        · exact hKsum y hy
      _ = (K ^ 2 * (q : ℝ) ^ (-(1 / 2) : ℝ)) *
          (x ^ (1 / 2 : ℝ) * y ^ (1 / 2 : ℝ)) := by ring
      _ ≤ (K ^ 2 * (q : ℝ) ^ (-(1 / 2) : ℝ)) * (N ^ (1 / 2 : ℝ) / q) :=
        mul_le_mul_of_nonneg_left hpower (by positivity)
      _ = _ := by
        rw [div_eq_mul_inv (N ^ (1 / 2 : ℝ)), ← Real.rpow_neg_one,
          show (K ^ 2 * (q : ℝ) ^ (-(1 / 2) : ℝ)) *
              (N ^ (1 / 2 : ℝ) * (q : ℝ) ^ (-1 : ℝ)) =
            (K ^ 2 * N ^ (1 / 2 : ℝ)) * ((q : ℝ) ^ (-(1 / 2) : ℝ) * (q : ℝ) ^ (-1 : ℝ)) by ring,
          ← Real.rpow_add hqP]
        norm_num
  change N ^ (1 / 2 : ℝ) *
    (∑ q ∈ Icc 1 ⌊N / W⌋₊, (q : ℝ) ^ (-(1 / 2) : ℝ) * T (N / ((q : ℝ) * W)) *
      T (N / ((q : ℝ) * Z))) ≤ _
  calc
    _ ≤ N ^ (1 / 2 : ℝ) * (∑ q ∈ Icc 1 ⌊N / W⌋₊,
        K ^ 2 * N ^ (1 / 2 : ℝ) * (q : ℝ) ^ (-(3 / 2) : ℝ)) :=
      mul_le_mul_of_nonneg_left (sum_le_sum hpoint) (by positivity)
    _ ≤ N ^ (1 / 2 : ℝ) * (K ^ 2 * N ^ (1 / 2 : ℝ) * D) := by
      rw [← mul_sum]
      gcongr
      exact hs.sum_le_tsum _ fun _ _ => by positivity
    _ = _ := by
      rw [show N ^ (1 / 2 : ℝ) * (K ^ 2 * N ^ (1 / 2 : ℝ) * D) =
        K ^ 2 * D * (N ^ (1 / 2 : ℝ) * N ^ (1 / 2 : ℝ)) by ring, ← Real.rpow_add hNP]
      norm_num

end LeanLab.LPZ2007.SplitDensity837
