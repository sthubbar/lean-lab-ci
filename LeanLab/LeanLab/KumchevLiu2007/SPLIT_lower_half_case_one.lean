/-
Kumchev and Liu 2007, arXiv 0801.0130.
AI wrote the Lean code. Goldbach is open.
-/
import Mathlib.NumberTheory.ArithmeticFunction.Moebius
import LeanLab.KumchevLiu2007.SPLIT_lower_half_progression_energy
import LeanLab.KumchevLiu2007.SmallCutoff674
import Mathlib.Algebra.Order.Chebyshev

namespace LeanLab.KumchevLiu2007.BlockSplit628

open Real Complex MeasureTheory Task556a Eq33RouteD Task674
open scoped BigOperators Topology Classical

set_option maxHeartbeats 800000 in
/-- LEAF. Class MEDIUM. P0088 page 11 display 42, Case 1 with the first
coefficient supported at one. The small divisor block contains only
polylogarithmically many terms. The power margin in the length and the
stronger denominator range allow the use of an unweighted quadratic
estimate separately for each divisor. -/
theorem lower_half_case_one (A : ℝ) (hA : 0 < A) :
    ∃ B0 : ℝ, 0 < B0 ∧ ∀ B : ℝ, B0 ≤ B →
      ∃ C x0 : ℝ, 0 < C ∧ 2 ≤ x0 ∧ ∀ x y : ℝ, x0 ≤ x → x ^ (3 / 5 : ℝ) ≤ y → y ≤ x →
        ∀ α : ℝ, ∀ q : ℕ, ∀ a : ℤ, IsCoprime a (q : ℤ) →
        Real.log x ^ (4 * B + A + 10) ≤ (q : ℝ) →
        (q : ℝ) ≤ y / Real.log x ^ (4 * B + A + 10) →
        |α - (a : ℝ) / (q : ℝ)| < 1 / (q : ℝ) ^ 2 →
        ∀ z : ℝ, 2 ≤ z → z ≤ y / Real.sqrt x / Real.log x ^ (2 * B) →
        ∀ D : ℝ, 1 ≤ D → D ≤ Real.log x ^ B →
        (∫ t in x..2 * x,
          ‖∑ n ∈ (Finset.range (⌊Real.sqrt (3 * x)⌋₊ + 1)).filter
              (fun n : ℕ => t < (n : ℝ) ^ 2 ∧ (n : ℝ) ^ 2 ≤ t + y),
            (∑ d ∈ (n.divisors.filter
                (fun d : ℕ => Squarefree d ∧ ∀ p : ℕ, p.Prime → p ∣ d → (p : ℝ) < z)).filter
                (fun d : ℕ => D ≤ (d : ℝ) ∧ (d : ℝ) < 2 * D),
              ((ArithmeticFunction.moebius d : ℤ) : ℂ)) *
            fourier ((n ^ 2 : ℕ) : ℤ) (α : AddCircle (1 : ℝ))‖ ^ 2) ≤
          C * y ^ 2 / Real.log x ^ A := by
  refine ⟨1, one_pos, fun B hB => ?_⟩
  have hB0 : 0 ≤ B := by linarith
  obtain ⟨x0, hx0⟩ := Filter.eventually_atTop.mp
    ((isLittleO_log_rpow_rpow_atTop (A + 3 * B + 2) (by norm_num : (0 : ℝ) < 1 / 10)).bound
      (by norm_num : (0 : ℝ) < 1 / 8))
  refine ⟨576, max 3 x0, by norm_num, by linarith [le_max_left (3 : ℝ) x0], ?_⟩
  intro x y hx hy1 hy2 α q a hcop hqLo hqHi happ z _ _ D hD1 hD2
  have hx3 : 3 ≤ x := (le_max_left _ _).trans hx
  have hxpos : 0 < x := by linarith
  have hx1 : 1 ≤ x := by linarith
  let L := Real.log x
  have hL1 : 1 ≤ L := (Real.le_log_iff_exp_le hxpos).mpr (Real.exp_one_lt_three.le.trans hx3)
  have hL : 0 < L := by linarith
  let T := L ^ (A + 2 * B)
  let Q := L ^ (4 * B + A + 10)
  have hT : 0 < T := Real.rpow_pos_of_pos hL _
  have hQ : 0 < Q := Real.rpow_pos_of_pos hL _
  have hQ1 : 1 ≤ Q := Real.one_le_rpow hL1 (by positivity)
  have hq0 : (0 : ℝ) < q := hQ.trans_le hqLo
  have hqn : 1 ≤ q := by exact_mod_cast (show 0 < q by exact_mod_cast hq0)
  have hy0 : 0 ≤ y := (Real.rpow_nonneg hxpos.le _).trans hy1
  have hqLe : (q : ℝ) ≤ x := hqHi.trans ((div_le_self hy0 hQ1).trans hy2)
  have hJ : 1 + Real.log (q : ℝ) ≤ 2 * L := by
    have h := Real.log_le_log hq0 hqLe
    linarith
  have hGap : 8 * L ^ (A + 3 * B + 2) ≤ x ^ (1 / 10 : ℝ) := by
    have h := hx0 x ((le_max_right _ _).trans hx)
    rw [Real.norm_of_nonneg (Real.rpow_nonneg hL.le _),
      Real.norm_of_nonneg (Real.rpow_nonneg hxpos.le _)] at h
    linarith
  have hS : x ^ (1 / 10 : ℝ) ≤ Real.sqrt x := by
    rw [Real.sqrt_eq_rpow]
    exact Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num)
  have hyMargin : Real.sqrt x * x ^ (1 / 10 : ℝ) ≤ y := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_add hxpos, show (1 / 2 : ℝ) + 1 / 10 = 3 / 5 by norm_num]
    exact hy1
  have hlt (r : ℝ) (hr : r ≤ A + 3 * B + 2) : L ^ r ≤ L ^ (A + 3 * B + 2) :=
    Real.rpow_le_rpow_of_exponent_le hL1 hr
  have hTL : T * L = L ^ (A + 2 * B + 1) := by
    dsimp [T]
    rw [Real.rpow_add hL (A + 2 * B) 1, Real.rpow_one]
  have hTLQ : T * L ≤ Q := by
    rw [hTL]
    exact Real.rpow_le_rpow_of_exponent_le hL1 (by linarith)
  have hTq : T ≤ (q : ℝ) :=
    (le_mul_of_one_le_right hT.le hL1).trans (hTLQ.trans hqLo)
  have hqJ : (q : ℝ) * (1 + Real.log (q : ℝ)) * T ≤ 2 * y := by
    have h := (le_div_iff₀ hQ).mp hqHi
    calc
      _ ≤ (q : ℝ) * (2 * L) * T := by gcongr
      _ = 2 * ((q : ℝ) * (T * L)) := by ring
      _ ≤ 2 * y := by gcongr; exact (mul_le_mul_of_nonneg_left hTLQ hq0.le).trans h
  let S := Finset.range (⌊Real.sqrt (3 * x)⌋₊ + 1)
  let R := (Finset.range ⌈2 * D⌉₊).filter (fun d : ℕ => D ≤ (d : ℝ) ∧
    Squarefree d ∧ ∀ p : ℕ, p.Prime → p ∣ d → (p : ℝ) < z)
  let μ (d : ℕ) := ((ArithmeticFunction.moebius d : ℤ) : ℂ)
  let phase (n : ℕ) : ℂ := fourier ((n ^ 2 : ℕ) : ℤ) (α : AddCircle (1 : ℝ))
  let f (d : ℕ) (t : ℝ) := ∑ n ∈ (S.filter (fun n => d ∣ n)).filter
      (fun n : ℕ => t < (n : ℝ) ^ 2 ∧ (n : ℝ) ^ 2 ≤ t + y), phase n
  have hR (d : ℕ) (hd : d ∈ R) : 0 < d ∧ (d : ℝ) < 2 * L ^ B := by
    obtain ⟨hr, hlo, _⟩ := Finset.mem_filter.mp hd
    exact ⟨by exact_mod_cast (lt_of_lt_of_le zero_lt_one (hD1.trans hlo)),
      (Nat.lt_ceil.mp (Finset.mem_range.mp hr)).trans_le (by gcongr)⟩
  have hRcard : (R.card : ℝ) ≤ 3 * L ^ B := by
    have h := Finset.card_filter_le (s := Finset.range ⌈2 * D⌉₊)
      (p := fun d : ℕ => D ≤ (d : ℝ) ∧ Squarefree d ∧
        ∀ p : ℕ, p.Prime → p ∣ d → (p : ℝ) < z)
    rw [Finset.card_range] at h
    have hc : (R.card : ℝ) ≤ ⌈2 * D⌉₊ := by exact_mod_cast h
    have hc' : (⌈2 * D⌉₊ : ℝ) < 2 * D + 1 := Nat.ceil_lt_add_one (by linarith)
    have hLpow : 1 ≤ L ^ B := Real.one_le_rpow hL1 hB0
    linarith
  have hEach (d : ℕ) (hd : d ∈ R) :
      (∫ t in x..2 * x, ‖f d t‖ ^ 2) ≤ 64 * y ^ 2 / T := by
    obtain ⟨hd0, hdL⟩ := hR d hd
    have hdpos : 0 < (d : ℝ) := by exact_mod_cast hd0
    have hd1 : 1 ≤ (d : ℝ) := by exact_mod_cast hd0
    let r := Real.sqrt (4 * x / (d : ℝ) ^ 2)
    have hr : r = 2 * Real.sqrt x / d := by
      dsimp [r]
      rw [Real.sqrt_div' _ (by positivity), Real.sqrt_mul (by norm_num : 0 ≤ (4 : ℝ)),
        Real.sqrt_sq hdpos.le]
      congr 1
      norm_num
    have hSmall : 2 * (d : ℝ) ≤ x ^ (1 / 10 : ℝ) := by
      have h := hlt B (by linarith)
      nlinarith
    have hFour : 1 ≤ 4 * x / (d : ℝ) ^ 2 := by
      rw [le_div_iff₀ (sq_pos_of_pos hdpos), one_mul]
      have hd' : (d : ℝ) ≤ 2 * Real.sqrt x := by linarith [hSmall.trans hS]
      nlinarith [pow_le_pow_left₀ hdpos.le hd' 2, Real.sq_sqrt hxpos.le]
    have hLength : r ≤ y / (d : ℝ) ^ 2 := by
      rw [hr, le_div_iff₀ (sq_pos_of_pos hdpos)]
      calc
        _ = Real.sqrt x * (2 * (d : ℝ)) := by field_simp
        _ ≤ _ := (mul_le_mul_of_nonneg_left hSmall (Real.sqrt_nonneg _)).trans hyMargin
    have hr0 : 0 < r := Real.sqrt_pos.mpr (by linarith)
    have hRT : r * T ≤ y := by
      have hr2 : r ≤ 2 * Real.sqrt x := by rw [hr]; exact div_le_self (by positivity) hd1
      have hTgap : 2 * T ≤ x ^ (1 / 10 : ℝ) := by
        have h := hlt (A + 2 * B) (by linarith)
        dsimp [T]
        nlinarith
      calc
        _ ≤ (2 * Real.sqrt x) * T := by gcongr
        _ = Real.sqrt x * (2 * T) := by ring
        _ ≤ _ := (mul_le_mul_of_nonneg_left hTgap (Real.sqrt_nonneg _)).trans hyMargin
    have hJR : (1 + Real.log (q : ℝ)) * T ≤ 2 * r := by
      have hMul : (d : ℝ) * (T * L) ≤ 2 * Real.sqrt x := by
        rw [hTL]
        calc
          _ ≤ (2 * L ^ B) * L ^ (A + 2 * B + 1) := by gcongr
          _ = 2 * L ^ (A + 3 * B + 1) := by
            rw [mul_assoc, ← Real.rpow_add hL]; congr 1; ring
          _ ≤ 2 * Real.sqrt x := by
            have h := hlt (A + 3 * B + 1) (by linarith)
            nlinarith [hS]
      have hTR : T * L ≤ r := by
        rw [hr, le_div_iff₀ hdpos]
        simpa only [mul_comm (T * L)] using hMul
      calc
        _ ≤ (2 * L) * T := by gcongr
        _ = 2 * (T * L) := by ring
        _ ≤ _ := by gcongr
    have h := lower_half_progression_energy x y α d hxpos hy2 hd0 hFour hLength
      hqn hcop happ.le
    refine le_trans ?_ (quadratic_budget_le y r q (1 + Real.log q) T hy0 hr0 hT hRT hTq hJR hqJ)
    convert h using 1
    apply intervalIntegral.integral_congr
    intro t _
    simp only [f, S, phase, Finset.filter_filter]
  have hInt (d : ℕ) : IntervalIntegrable (fun t => ‖μ d * f d t‖ ^ 2) volume x (2 * x) := by
    have h := short_sum_sq_intervalIntegrable (S.filter (fun n => d ∣ n))
      (fun n => μ d * phase n) y x (2 * x)
    simpa only [f, Finset.mul_sum] using h
  have hEach' (d : ℕ) (hd : d ∈ R) :
      (∫ t in x..2 * x, ‖μ d * f d t‖ ^ 2) ≤ 64 * y ^ 2 / T := by
    refine le_trans ?_ (hEach d hd)
    apply intervalIntegral.integral_mono_on (by linarith) (hInt d)
      (short_sum_sq_intervalIntegrable _ phase y x (2 * x))
    intro t _
    rw [norm_mul]
    have hm : ‖μ d‖ ≤ 1 := by
      dsimp [μ]
      rw [Complex.norm_intCast]
      exact_mod_cast ArithmeticFunction.abs_moebius_le_one
    exact pow_le_pow_left₀ (by positivity)
      ((mul_le_mul_of_nonneg_right hm (norm_nonneg _)).trans_eq (one_mul _)) 2
  have hDivEq (n : ℕ) (hn : n ≠ 0) :
      (n.divisors.filter (fun d : ℕ => Squarefree d ∧
        ∀ p : ℕ, p.Prime → p ∣ d → (p : ℝ) < z)).filter
        (fun d : ℕ => D ≤ (d : ℝ) ∧ (d : ℝ) < 2 * D) =
      R.filter (fun d => d ∣ n) := by
    ext d
    simp only [R, Finset.mem_filter, Finset.mem_range, Nat.lt_ceil, Nat.mem_divisors]
    tauto
  have hComm (t : ℝ) :
      (∑ n ∈ S.filter (fun n : ℕ => t < (n : ℝ) ^ 2 ∧ (n : ℝ) ^ 2 ≤ t + y),
        (∑ d ∈ R.filter (fun d => d ∣ n), μ d) * phase n) =
      ∑ d ∈ R, μ d * f d t := by
    calc
      _ = ∑ n ∈ S.filter (fun n : ℕ => t < (n : ℝ) ^ 2 ∧ (n : ℝ) ^ 2 ≤ t + y),
          ∑ d ∈ R, if d ∣ n then μ d * phase n else 0 := by
        refine Finset.sum_congr rfl fun n _ => ?_
        rw [Finset.sum_mul, Finset.sum_filter]
      _ = _ := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun d _ => ?_
        simp only [f, Finset.mul_sum, Finset.filter_filter]
        rw [← Finset.sum_filter]
        simp only [Finset.filter_filter, and_comm]
  have hId : (∫ t in x..2 * x,
        ‖∑ n ∈ S.filter (fun n : ℕ => t < (n : ℝ) ^ 2 ∧ (n : ℝ) ^ 2 ≤ t + y),
            (∑ d ∈ (n.divisors.filter
                (fun d : ℕ => Squarefree d ∧ ∀ p : ℕ, p.Prime → p ∣ d → (p : ℝ) < z)).filter
                (fun d : ℕ => D ≤ (d : ℝ) ∧ (d : ℝ) < 2 * D), μ d) * phase n‖ ^ 2) =
      ∫ t in x..2 * x, ‖∑ d ∈ R, μ d * f d t‖ ^ 2 := by
    refine intervalIntegral.integral_congr fun t ht => ?_
    rw [Set.uIcc_of_le (by linarith)] at ht
    refine congrArg (fun u : ℂ => ‖u‖ ^ 2) ?_
    rw [← hComm t]
    refine Finset.sum_congr rfl fun n hn => ?_
    have hn0 : n ≠ 0 := by
      have h := (Finset.mem_filter.mp hn).2.1
      rintro rfl
      norm_num at h
      linarith [ht.1]
    rw [hDivEq n hn0]
  change (∫ t in x..2 * x, ‖∑ n ∈ S.filter _, _‖ ^ 2) ≤ _
  rw [hId]
  have hI0 : IntervalIntegrable (fun t => ‖∑ d ∈ R, μ d * f d t‖ ^ 2) volume x (2 * x) := by
    let w (n : ℕ) := (∑ d ∈ R.filter (fun d => d ∣ n), μ d) * phase n
    have h := short_sum_sq_intervalIntegrable S w y x (2 * x)
    apply h.congr
    intro t _
    refine congrArg (fun u : ℂ => ‖u‖ ^ 2) ?_
    exact hComm t
  have hIs : IntervalIntegrable (fun t => (R.card : ℝ) * ∑ d ∈ R, ‖μ d * f d t‖ ^ 2)
      volume x (2 * x) := by
    simpa only [Finset.sum_apply] using
      (IntervalIntegrable.sum R (fun d _ => hInt d)).const_mul (R.card : ℝ)
  calc
    _ ≤ ∫ t in x..2 * x, (R.card : ℝ) * ∑ d ∈ R, ‖μ d * f d t‖ ^ 2 := by
      refine intervalIntegral.integral_mono_on (by linarith) hI0 hIs (fun t _ => ?_)
      exact (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2).trans
        sq_sum_le_card_mul_sum_sq
    _ = (R.card : ℝ) * ∑ d ∈ R, ∫ t in x..2 * x, ‖μ d * f d t‖ ^ 2 := by
      rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_finsetSum (fun d _ => hInt d)]
    _ ≤ (R.card : ℝ) * ∑ _d ∈ R, (64 * y ^ 2 / T) := by
      exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum hEach') (by positivity)
    _ = (R.card : ℝ) ^ 2 * (64 * y ^ 2 / T) := by
      rw [Finset.sum_const, nsmul_eq_mul]
      ring
    _ ≤ (3 * L ^ B) ^ 2 * (64 * y ^ 2 / T) := by gcongr
    _ = 576 * y ^ 2 / Real.log x ^ A := by
      have hT' : T = L ^ A * (L ^ B) ^ 2 := by
        dsimp [T]
        rw [Real.rpow_add hL, ← Real.rpow_natCast, ← Real.rpow_mul hL.le]
        congr 2
        push_cast
        ring
      change _ = 576 * y ^ 2 / L ^ A
      rw [hT']
      field_simp [show 0 < L ^ B by positivity, show 0 < L ^ A by positivity]
      ring

end LeanLab.KumchevLiu2007.BlockSplit628
