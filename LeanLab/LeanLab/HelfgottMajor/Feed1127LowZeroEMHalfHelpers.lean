import Mathlib.NumberTheory.LSeries.DirichletContinuation
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Calculus.Deriv.Star
import Mathlib.Analysis.Complex.ExponentialBounds

namespace LeanLab.HelfgottMajor.Feed1127LowZeroEMHalf
open Complex
open MeasureTheory Set Filter Topology HurwitzZeta

private lemma nat_cpow_neg_eq_k7q2 (m : ℕ) (hm : 0 < m) (s : ℂ) :
    ((m:ℂ) ^ (-s)) = ((1/(m:ℝ) : ℝ) : ℂ) * Complex.exp (-(s - 1) * ((Real.log m : ℝ):ℂ)) := by
  have hmc : (m:ℂ) ≠ 0 := by exact_mod_cast hm.ne'
  have hlog : Complex.log (m:ℂ) = ((Real.log m : ℝ):ℂ) := by
    rw [show (m:ℂ) = ((m:ℝ):ℂ) by push_cast; ring]
    exact (Complex.ofReal_log (x := (m:ℝ)) (by exact_mod_cast hm.le)).symm
  rw [Complex.cpow_def_of_ne_zero hmc, hlog]
  have e : ((Real.log m : ℝ):ℂ) * (-s) = -((Real.log m : ℝ):ℂ) + (-(s - 1) * ((Real.log m : ℝ):ℂ)) := by ring
  rw [e, Complex.exp_add]
  have h1 : Complex.exp (-((Real.log m : ℝ):ℂ)) = ((1/(m:ℝ) : ℝ) : ℂ) := by
    rw [← Complex.ofReal_neg, ← Complex.ofReal_exp, Real.exp_neg, Real.exp_log (by exact_mod_cast hm)]
    push_cast; rw [one_div]
  rw [h1]

private lemma nat_cpow_neg_sub_one_eq_k7q2 (m : ℕ) (hm : 0 < m) (s : ℂ) :
    ((m:ℂ) ^ (-s-1)) = ((1/((m:ℝ)^2) : ℝ) : ℂ) * Complex.exp (-(s - 1) * ((Real.log m : ℝ):ℂ)) := by
  have hmc : (m:ℂ) ≠ 0 := by exact_mod_cast hm.ne'
  rw [show (-s-1 : ℂ) = (-s) + (-1) by ring, Complex.cpow_add _ _ hmc, Complex.cpow_neg_one]
  rw [nat_cpow_neg_eq_k7q2 m hm s]
  have hinv : ((m:ℂ)⁻¹) = ((1/(m:ℝ) : ℝ) : ℂ) := by
    have : (m:ℂ) = ((m:ℝ):ℂ) := by push_cast; ring
    rw [this, ← Complex.ofReal_inv]; norm_num
  rw [hinv]
  have hcoef : ((1/(m:ℝ) : ℝ) : ℂ) * ((1/(m:ℝ) : ℝ) : ℂ) = ((1/((m:ℝ)^2) : ℝ) : ℂ) := by
    push_cast; ring
  calc (((1/(m:ℝ) : ℝ) : ℂ) * Complex.exp (-(s - 1) * ((Real.log m : ℝ):ℂ))) * ((1/(m:ℝ) : ℝ) : ℂ)
      = (((1/(m:ℝ) : ℝ) : ℂ) * ((1/(m:ℝ) : ℝ) : ℂ)) * Complex.exp (-(s - 1) * ((Real.log m : ℝ):ℂ)) := by ring
    _ = (((1/((m:ℝ)^2) : ℝ) : ℂ)) * Complex.exp (-(s - 1) * ((Real.log m : ℝ):ℂ)) := by rw [hcoef]

private lemma nat_cpow_one_sub_eq_k7q2 (m : ℕ) (hm : 0 < m) (s : ℂ) :
    ((m:ℂ) ^ (1-s)) = Complex.exp (-(s - 1) * ((Real.log m : ℝ):ℂ)) := by
  have hmc : (m:ℂ) ≠ 0 := by exact_mod_cast hm.ne'
  have hmd : ((m:ℂ)) = ((m:ℝ):ℂ) := by push_cast; ring
  rw [show (1:ℂ) - s = 1 + (-s) by ring, Complex.cpow_add _ _ hmc, Complex.cpow_one]
  rw [nat_cpow_neg_eq_k7q2 m hm s]
  have hmul : ((m:ℂ)) * ((1/(m:ℝ) : ℝ) : ℂ) = 1 := by
    rw [hmd]; push_cast; field_simp
  rw [← mul_assoc, hmul, one_mul]

private lemma cpow_one_sub_eq_k7q2 (A : ℝ) (hA : 0 < A) (s : ℂ) :
    ((A:ℝ):ℂ)^(1-s) = ((A:ℝ):ℂ) * ((A:ℝ):ℂ)^(-s) := by
  have hne : (((A:ℝ)):ℂ) ≠ 0 := by exact_mod_cast hA.ne'
  rw [show (1:ℂ)-s = 1 + (-s) by ring, Complex.cpow_add _ _ hne, Complex.cpow_one]

private lemma cpow_neg_sub_one_eq_k7q2 (A : ℝ) (hA : 0 < A) (s : ℂ) :
    ((A:ℝ):ℂ)^(-s-1) = ((A:ℝ):ℂ)^(-s) / ((A:ℝ):ℂ) := by
  have hne : (((A:ℝ)):ℂ) ≠ 0 := by exact_mod_cast hA.ne'
  rw [show (-s-1:ℂ) = (-s) + (-1) by ring, Complex.cpow_add _ _ hne,
    Complex.cpow_neg_one, div_eq_mul_inv]

private lemma norm_h_le_k7q2 (s : ℂ) (hs0 : 1/2 ≤ s.re) (hs1 : s.re < 1) (ht0 : 0 < s.im) (ht1 : s.im ≤ 1) :
    ‖s - 1‖ ≤ 9/8 := by
  have hsq : ‖s - 1‖ ^ 2 ≤ (9/8 : ℝ)^2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im, sub_zero]
    have h1 : (s.re - 1)^2 ≤ (1/2)^2 := by
      have : 1/2 ≤ s.re := hs0; have : s.re ≤ 1 := le_of_lt hs1
      nlinarith
    have h2 : s.im^2 ≤ 1 := by nlinarith [ht0, ht1]
    nlinarith
  have hnn : 0 ≤ ‖s - 1‖ := norm_nonneg _
  exact (sq_le_sq₀ hnn (by norm_num)).mp hsq

private lemma norm_s_le_k7q2 (s : ℂ) (hs0 : 1/2 ≤ s.re) (hs1 : s.re < 1) (ht0 : 0 < s.im) (ht1 : s.im ≤ 1) :
    ‖s‖ ≤ 3/2 := by
  have hsq : ‖s‖ ^ 2 ≤ (3/2 : ℝ)^2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    have h1 : s.re^2 ≤ 1 := by nlinarith [hs0, hs1]
    have h2 : s.im^2 ≤ 1 := by nlinarith [ht0, ht1]
    nlinarith
  exact (sq_le_sq₀ (norm_nonneg _) (by norm_num)).mp hsq

private lemma norm_s_add_one_le_k7q2 (s : ℂ) (hs0 : 1/2 ≤ s.re) (hs1 : s.re < 1) (ht0 : 0 < s.im) (ht1 : s.im ≤ 1) :
    ‖s + 1‖ ≤ 5/2 := by
  have hsq : ‖s + 1‖ ^ 2 ≤ (5/2 : ℝ)^2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp only [Complex.add_re, Complex.add_im, Complex.one_re, Complex.one_im, add_zero]
    have h1 : (s.re + 1)^2 ≤ 4 := by nlinarith [hs0, hs1]
    have h2 : s.im^2 ≤ 1 := by nlinarith [ht0, ht1]
    nlinarith
  exact (sq_le_sq₀ (norm_nonneg _) (by norm_num)).mp hsq

private lemma cpow_q_mul_div_k7q2 (q m : ℕ) (hq : 0 < q) (hm : 0 < m) (s : ℂ) :
    (q : ℂ) ^ (-s) * ((((m : ℝ) / (q : ℝ)) : ℝ) : ℂ) ^ (-s) = (m : ℂ) ^ (-s) := by
  have hqC : (q:ℂ) = ((q:ℝ):ℂ) := by push_cast; ring
  have hmC : (m:ℂ) = ((m:ℝ):ℂ) := by push_cast; ring
  rw [hqC, hmC, ← Complex.mul_cpow_ofReal_nonneg (by positivity : (0:ℝ) ≤ (q:ℝ)) (by positivity : (0:ℝ) ≤ (m:ℝ)/(q:ℝ)) (-s)]
  congr 1
  push_cast
  rw [div_eq_mul_inv]
  have hqne : (q:ℂ) ≠ 0 := by exact_mod_cast hq.ne'
  calc (q:ℂ) * ((m:ℂ) * (q:ℂ)⁻¹) = (m:ℂ) * ((q:ℂ) * (q:ℂ)⁻¹) := by ring
    _ = (m:ℂ) := by rw [mul_inv_cancel₀ hqne, mul_one]

private lemma rpow_neg_half_le_k7q2 (x u : ℝ) (hx : 0 < x) (hu : 0 < u) (h : 1 ≤ u^2 * x) : x ^ (-(1/2 : ℝ)) ≤ u := by
  have hsqrt : Real.sqrt x ^ 2 = x := Real.sq_sqrt hx.le
  have hsq : (u * Real.sqrt x)^2 = u^2 * x := by rw [mul_pow, hsqrt]
  have hpos : 0 ≤ u * Real.sqrt x := mul_nonneg hu.le (Real.sqrt_nonneg x)
  have hge : 1 ≤ u * Real.sqrt x := by nlinarith
  have hrw : x ^ (-(1/2 : ℝ)) = (Real.sqrt x)⁻¹ := by
    rw [Real.rpow_neg hx.le, ← Real.sqrt_eq_rpow]
  rw [hrw, ← one_div, div_le_iff₀ (Real.sqrt_pos.mpr hx)]
  exact hge

private lemma rpow_neg_three_half_le_k7q2 (x u : ℝ) (hx : 0 < x) (hu : 0 < u) (h : 1 ≤ u^2 * x^3) : x ^ (-(3/2 : ℝ)) ≤ u := by
  have hsqrt : Real.sqrt x ^ 2 = x := Real.sq_sqrt hx.le
  have hsqrtpos : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx
  have hprod : x * Real.sqrt x > 0 := mul_pos hx hsqrtpos
  have hsq : (u * x * Real.sqrt x)^2 = u^2 * x^3 := by
    have : (u * x * Real.sqrt x)^2 = u^2 * x^2 * (Real.sqrt x)^2 := by ring
    rw [this, hsqrt]; ring
  have hpos : 0 ≤ u * x * Real.sqrt x := by positivity
  have hge : 1 ≤ u * x * Real.sqrt x := by nlinarith
  have hrw : x ^ (-(3/2 : ℝ)) = (x * Real.sqrt x)⁻¹ := by
    rw [Real.rpow_neg hx.le]
    congr 1
    rw [show (3/2:ℝ)=1+1/2 by norm_num, Real.rpow_add hx, Real.rpow_one, ← Real.sqrt_eq_rpow]
  rw [hrw, ← one_div, div_le_iff₀ hprod]
  simpa [mul_assoc] using hge

private lemma log_series_bd_k7q2 (p k N : ℕ) (x l : ℝ)
    (hp : 0 < p) (hN : 0 < N) (hx : |x| < 1) (hk7 : k ≤ 7)
    (h1x : (1 - x) = (p:ℝ) / (2:ℝ)^k)
    (hser : |x| ^ (N + 1) / (1 - |x|) ≤ 1 / 10000000)
    (hrat : |(k:ℝ) * ((287209:ℝ)/414355) - (∑ i ∈ Finset.range N, x ^ (i + 1) / (i + 1)) - l| ≤ 1 / 20000) :
    |Real.log p - l| ≤ 1 / 10000 := by
  have hbase : (0:ℝ) < (1 - x) := by rw [h1x]; positivity
  have hle := Real.abs_log_sub_add_sum_range_le (x := x) hx N
  have hlog1x : Real.log (1 - x) = Real.log p - (k : ℝ) * Real.log 2 := by
    rw [h1x, Real.log_div (by positivity) (by positivity), Real.log_pow]
  rw [hlog1x] at hle
  set S : ℝ := ∑ i ∈ Finset.range N, x ^ (i + 1) / (i + 1) with hSdef
  have hle' : |S + (Real.log p - (k:ℝ)*Real.log 2)| ≤ |x| ^ (N + 1) / (1 - |x|) := by
    simpa [S, add_assoc] using hle
  have h2 := Real.log_two_near_10
  have h2' : |(k:ℝ) * Real.log 2 - (k:ℝ) * ((287209:ℝ)/414355)| ≤ (k:ℝ)*(1/10^10) := by
    rw [← mul_sub, abs_mul, abs_of_nonneg (Nat.cast_nonneg k)]
    exact mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg k)
  have hkbound : (k:ℝ) * (1/10^10) ≤ 1 / 100000000 := by
    have hk : (k:ℝ) ≤ 7 := by exact_mod_cast hk7
    linarith
  have hdecomp : Real.log p - l = (S + (Real.log p - (k:ℝ)*Real.log 2)) + ((k:ℝ)*Real.log 2 - (k:ℝ)*((287209:ℝ)/414355)) + ((k:ℝ)*((287209:ℝ)/414355) - S - l) := by ring
  rw [hdecomp]
  have ht1 := abs_add_le ((S + (Real.log p - (k:ℝ)*Real.log 2)) + ((k:ℝ)*Real.log 2 - (k:ℝ)*((287209:ℝ)/414355))) ((k:ℝ)*((287209:ℝ)/414355) - S - l)
  have ht2 := abs_add_le (S + (Real.log p - (k:ℝ)*Real.log 2)) ((k:ℝ)*Real.log 2 - (k:ℝ)*((287209:ℝ)/414355))
  linarith


private lemma log5_k7q2 : |Real.log 5 - ((8047:ℝ)/5000)| ≤ 1/10000 := by
  apply log_series_bd_k7q2 5 2 14 (((-1:ℝ)/4)) ((8047:ℝ)/5000)
  all_goals norm_num [Finset.sum_range_succ]
private lemma log7_k7q2 : |Real.log 7 - ((19459:ℝ)/10000)| ≤ 1/10000 := by
  apply log_series_bd_k7q2 7 3 14 (((1:ℝ)/8)) ((19459:ℝ)/10000)
  all_goals norm_num [Finset.sum_range_succ]
private lemma log11_k7q2 : |Real.log 11 - ((23979:ℝ)/10000)| ≤ 1/10000 := by
  apply log_series_bd_k7q2 11 4 14 (((5:ℝ)/16)) ((23979:ℝ)/10000)
  all_goals norm_num [Finset.sum_range_succ]
private lemma log13_k7q2 : |Real.log 13 - ((25649:ℝ)/10000)| ≤ 1/10000 := by
  apply log_series_bd_k7q2 13 4 14 (((3:ℝ)/16)) ((25649:ℝ)/10000)
  all_goals norm_num [Finset.sum_range_succ]
private lemma log17_k7q2 : |Real.log 17 - ((7083:ℝ)/2500)| ≤ 1/10000 := by
  apply log_series_bd_k7q2 17 4 14 (((-1:ℝ)/16)) ((7083:ℝ)/2500)
  all_goals norm_num [Finset.sum_range_succ]
private lemma log19_k7q2 : |Real.log 19 - ((7361:ℝ)/2500)| ≤ 1/10000 := by
  apply log_series_bd_k7q2 19 4 14 (((-3:ℝ)/16)) ((7361:ℝ)/2500)
  all_goals norm_num [Finset.sum_range_succ]
private lemma log23_k7q2 : |Real.log 23 - ((6271:ℝ)/2000)| ≤ 1/10000 := by
  apply log_series_bd_k7q2 23 5 14 (((9:ℝ)/32)) ((6271:ℝ)/2000)
  all_goals norm_num [Finset.sum_range_succ]
private lemma log25_k7q2 : |Real.log 25 - ((32189:ℝ)/10000)| ≤ 1/10000 := by
  apply log_series_bd_k7q2 25 5 14 (((7:ℝ)/32)) ((32189:ℝ)/10000)
  all_goals norm_num [Finset.sum_range_succ]
private lemma log29_k7q2 : |Real.log 29 - ((33673:ℝ)/10000)| ≤ 1/10000 := by
  apply log_series_bd_k7q2 29 5 14 (((3:ℝ)/32)) ((33673:ℝ)/10000)
  all_goals norm_num [Finset.sum_range_succ]
private lemma log31_k7q2 : |Real.log 31 - ((1717:ℝ)/500)| ≤ 1/10000 := by
  apply log_series_bd_k7q2 31 5 14 (((1:ℝ)/32)) ((1717:ℝ)/500)
  all_goals norm_num [Finset.sum_range_succ]
private lemma log35_k7q2 : |Real.log 35 - ((35553:ℝ)/10000)| ≤ 1/10000 := by
  apply log_series_bd_k7q2 35 5 14 (((-3:ℝ)/32)) ((35553:ℝ)/10000)
  all_goals norm_num [Finset.sum_range_succ]
private lemma log37_k7q2 : |Real.log 37 - ((36109:ℝ)/10000)| ≤ 1/10000 := by
  apply log_series_bd_k7q2 37 5 14 (((-5:ℝ)/32)) ((36109:ℝ)/10000)
  all_goals norm_num [Finset.sum_range_succ]
private lemma log41_k7q2 : |Real.log 41 - ((2321:ℝ)/625)| ≤ 1/10000 := by
  apply log_series_bd_k7q2 41 5 14 (((-9:ℝ)/32)) ((2321:ℝ)/625)
  all_goals norm_num [Finset.sum_range_succ]
private lemma log43_k7q2 : |Real.log 43 - ((9403:ℝ)/2500)| ≤ 1/10000 := by
  apply log_series_bd_k7q2 43 6 14 (((21:ℝ)/64)) ((9403:ℝ)/2500)
  all_goals norm_num [Finset.sum_range_succ]
private lemma log47_k7q2 : |Real.log 47 - ((38501:ℝ)/10000)| ≤ 1/10000 := by
  apply log_series_bd_k7q2 47 6 14 (((17:ℝ)/64)) ((38501:ℝ)/10000)
  all_goals norm_num [Finset.sum_range_succ]
private lemma exp_taylor14_factor_k7q2 (h : ℂ) (L l : ℝ)
    (hR : ‖h‖ ≤ 9/8) (hL : |L| ≤ 4) (hl : |l| ≤ 4) (hδ : |L - l| ≤ 1/10000) :
    ‖Complex.exp (-(h * (L:ℂ))) - ∑ k ∈ Finset.range 14, (-(h * (l:ℂ)))^k / (k.factorial : ℂ)‖
      ≤ ‖h‖ * (1/12) := by
  set u : ℂ := -(h * (L:ℂ)) with hu
  set v : ℂ := -(h * (l:ℂ)) with hv
  have hnormv : ‖v‖ ≤ 9/2 := by
    rw [hv, norm_neg, norm_mul, Complex.norm_real, Real.norm_eq_abs]
    have := mul_le_mul hR hl (abs_nonneg l) (by norm_num)
    norm_num at this ⊢; linarith
  have huv : ‖u - v‖ ≤ ‖h‖ * (1/10000) := by
    have e : u - v = -(h * (((L - l : ℝ)) : ℂ)) := by
      rw [hu, hv]; push_cast; ring
    rw [e, norm_neg, norm_mul, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left hδ (norm_nonneg h)
  have huv1 : ‖u - v‖ ≤ 1 := by
    have : ‖h‖ * (1/10000) ≤ 1 := by nlinarith [norm_nonneg h]
    linarith
  have hexp6 : Real.exp (9/2) ≤ 243 := by
    have hle : Real.exp (9/2) ≤ Real.exp 5 := Real.exp_le_exp.mpr (by norm_num)
    have he : Real.exp 5 = (Real.exp 1)^5 := by
      rw [show (5:ℝ) = ((5:ℕ):ℝ) * 1 by norm_num, Real.exp_nat_mul]
    have h1 : Real.exp 1 < 3 := Real.exp_one_lt_three
    have hp : 0 < Real.exp 1 := Real.exp_pos 1
    have hpow : (Real.exp 1)^5 ≤ 3^5 := pow_le_pow_left₀ hp.le h1.le 5
    rw [he] at hle
    norm_num at hpow ⊢
    linarith
  have hbound1 : ‖Complex.exp v - ∑ k ∈ Finset.range 14, v^k / (k.factorial : ℂ)‖
      ≤ ‖h‖ * (1/30) := by
    have hb := Complex.exp_bound' (x := v) (n := 14) (by
      have h15 : (((Nat.succ 14 : ℕ)) : ℝ) = 15 := by norm_num
      rw [h15]
      rw [div_le_div_iff₀ (by norm_num : (0:ℝ) < 15) (by norm_num : (0:ℝ) < 2)]
      linarith)
    refine hb.trans ?_
    have hvpow : ‖v‖ ^ 14 ≤ ‖h‖ * ((9/8)^13 * 4^14) := by
      rw [hv, norm_neg, norm_mul, Complex.norm_real, Real.norm_eq_abs]
      have hl' : |l| ^ 14 ≤ 4^14 := pow_le_pow_left₀ (abs_nonneg l) hl 14
      have hR' : ‖h‖ ^ 13 ≤ (9/8)^13 := pow_le_pow_left₀ (norm_nonneg h) hR 13
      have hprod : (‖h‖ * |l|)^14 = ‖h‖^14 * |l|^14 := by rw [mul_pow]
      rw [hprod]
      have : ‖h‖^14 = ‖h‖ * ‖h‖^13 := by ring
      rw [this]
      have h2 : ‖h‖ * ‖h‖^13 * |l|^14 ≤ ‖h‖ * ((9/8)^13 * 4^14) := by
        have := mul_le_mul hR' hl' (pow_nonneg (abs_nonneg l) 14) (pow_nonneg (by norm_num : (0:ℝ) ≤ 9/8) 13)
        nlinarith [norm_nonneg h]
      simpa [mul_assoc] using h2
    have hcoef : ((9/8)^13 * 4^14 * (2 / (Nat.factorial 14 : ℝ))) ≤ (1/30 : ℝ) := by
      norm_num [Nat.factorial]
    calc ‖v‖ ^ 14 / (Nat.factorial 14 : ℝ) * 2 = ‖v‖^14 * (2 / (Nat.factorial 14 : ℝ)) := by ring
      _ ≤ (‖h‖ * ((9/8)^13 * 4^14)) * (2 / (Nat.factorial 14 : ℝ)) := by gcongr
      _ = ‖h‖ * (((9/8)^13 * 4^14) * (2 / (Nat.factorial 14 : ℝ))) := by ring
      _ ≤ ‖h‖ * (1/30) := by gcongr
  have hbound2 : ‖Complex.exp u - Complex.exp v‖ ≤ ‖h‖ * (243/5000) := by
    have e : Complex.exp u - Complex.exp v = Complex.exp v * (Complex.exp (u - v) - 1) := by
      rw [Complex.exp_sub]; field_simp [Complex.exp_ne_zero] <;> ring
    rw [e, norm_mul]
    have hnv : ‖Complex.exp v‖ ≤ Real.exp (9/2) := by
      refine (Complex.norm_exp_le_exp_norm v).trans ?_
      exact Real.exp_le_exp.mpr hnormv
    have hdiff := Complex.norm_exp_sub_one_le (x := u - v) huv1
    calc ‖Complex.exp v‖ * ‖Complex.exp (u - v) - 1‖
        ≤ Real.exp (9/2) * (2 * ‖u - v‖) := by gcongr
      _ ≤ 243 * (2 * (‖h‖ * (1/10000))) := by
          have := hexp6
          gcongr
      _ = ‖h‖ * (243/5000) := by ring
  have hsplit : Complex.exp u - ∑ k ∈ Finset.range 14, v^k / (k.factorial : ℂ)
      = (Complex.exp u - Complex.exp v) + (Complex.exp v - ∑ k ∈ Finset.range 14, v^k / (k.factorial : ℂ)) := by ring
  rw [hsplit]
  refine (norm_add_le _ _).trans ?_
  have : ‖h‖ * (243/5000) + ‖h‖ * (1/30) ≤ ‖h‖ * (1/12) := by
    have hn := norm_nonneg h
    nlinarith
  linarith [hbound1, hbound2, this]
private lemma cpow_q_mul_div_neg_sub_one_k7q2 (q m : ℕ) (hq : 0 < q) (hm : 0 < m) (s : ℂ) :
    (q : ℂ) ^ (-s) * ((((m : ℝ) / (q : ℝ)) : ℝ) : ℂ) ^ (-s-1)
      = (q : ℂ) * (m : ℂ) ^ (-s-1) := by
  have hxq : (0:ℝ) < (m:ℝ)/(q:ℝ) := by positivity
  have hxm : (0:ℝ) < (m:ℝ) := by exact_mod_cast hm
  have hmC : (m:ℂ) = ((m:ℝ):ℂ) := by push_cast; ring
  have hqC' : (q:ℂ) = ((q:ℝ):ℂ) := by push_cast; ring
  rw [hmC, hqC']
  rw [cpow_neg_sub_one_eq_k7q2 ((m:ℝ)/(q:ℝ)) hxq s, cpow_neg_sub_one_eq_k7q2 (m:ℝ) hxm s]
  have hqR : ((q:ℝ):ℂ) ≠ 0 := by exact_mod_cast hq.ne'
  have hmR : ((m:ℝ):ℂ) ≠ 0 := by exact_mod_cast hm.ne'
  have hqdiv : ((((m:ℝ)/(q:ℝ)):ℝ):ℂ) = ((m:ℝ):ℂ) / ((q:ℝ):ℂ) := by push_cast; ring
  have h1' : ((q:ℝ):ℂ)^(-s) * ((((m:ℝ)/(q:ℝ)):ℝ):ℂ)^(-s) = ((m:ℝ):ℂ)^(-s) := by
    have h1 := cpow_q_mul_div_k7q2 q m hq hm s
    rw [hqC', hmC] at h1; exact h1
  rw [hqdiv] at h1' ⊢
  rw [mul_div_assoc', h1']
  field_simp [hqR, hmR] <;> ring

private lemma cpow_q_mul_div_one_sub_k7q2 (q m : ℕ) (hq : 0 < q) (hm : 0 < m) (s : ℂ) :
    (q : ℂ) ^ (-s) * ((((m : ℝ) / (q : ℝ)) : ℝ) : ℂ) ^ (1-s)
      = ((m : ℂ) ^ (1-s)) / (q : ℂ) := by
  have hxq : (0:ℝ) < (m:ℝ)/(q:ℝ) := by positivity
  have hxm : (0:ℝ) < (m:ℝ) := by exact_mod_cast hm
  have hmC : (m:ℂ) = ((m:ℝ):ℂ) := by push_cast; ring
  have hqC' : (q:ℂ) = ((q:ℝ):ℂ) := by push_cast; ring
  rw [hmC, hqC']
  rw [cpow_one_sub_eq_k7q2 ((m:ℝ)/(q:ℝ)) hxq s, cpow_one_sub_eq_k7q2 (m:ℝ) hxm s]
  have hqR : ((q:ℝ):ℂ) ≠ 0 := by exact_mod_cast hq.ne'
  have hmR : ((m:ℝ):ℂ) ≠ 0 := by exact_mod_cast hm.ne'
  have hqdiv : ((((m:ℝ)/(q:ℝ)):ℝ):ℂ) = ((m:ℝ):ℂ) / ((q:ℝ):ℂ) := by push_cast; ring
  have h1' : ((q:ℝ):ℂ)^(-s) * ((((m:ℝ)/(q:ℝ)):ℝ):ℂ)^(-s) = ((m:ℝ):ℂ)^(-s) := by
    have h1 := cpow_q_mul_div_k7q2 q m hq hm s
    rw [hqC', hmC] at h1; exact h1
  rw [hqdiv] at h1' ⊢
  have h2 : ((q:ℝ):ℂ) ^ (-s) * (((m:ℝ):ℂ) / ((q:ℝ):ℂ) * (((m:ℝ):ℂ) / ((q:ℝ):ℂ)) ^ (-s))
      = (((m:ℝ):ℂ) / ((q:ℝ):ℂ)) * ((((q:ℝ):ℂ)^(-s)) * (((m:ℝ):ℂ) / ((q:ℝ):ℂ))^(-s)) := by ring
  rw [h2, h1']
  field_simp [hqR, hmR] <;> ring

private lemma sum_Icc_12_k7q2 {M : Type*} [AddCommMonoid M] (f : ℕ → M) :
    (∑ a ∈ (Finset.Icc (1:ℕ) 12 : Finset ℕ), f a) = f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 + f 8 + f 9 + f 10 + f 11 + f 12 := by
  rw [Finset.sum_Icc_succ_top (a := 1) (b := 11) (by norm_num)]
  rw [Finset.sum_Icc_succ_top (a := 1) (b := 10) (by norm_num)]
  rw [Finset.sum_Icc_succ_top (a := 1) (b := 9) (by norm_num)]
  rw [Finset.sum_Icc_succ_top (a := 1) (b := 8) (by norm_num)]
  rw [Finset.sum_Icc_succ_top (a := 1) (b := 7) (by norm_num)]
  rw [Finset.sum_Icc_succ_top (a := 1) (b := 6) (by norm_num)]
  rw [Finset.sum_Icc_succ_top (a := 1) (b := 5) (by norm_num)]
  rw [Finset.sum_Icc_succ_top (a := 1) (b := 4) (by norm_num)]
  rw [Finset.sum_Icc_succ_top (a := 1) (b := 3) (by norm_num)]
  rw [Finset.sum_Icc_succ_top (a := 1) (b := 2) (by norm_num)]
  rw [Finset.sum_Icc_succ_top (a := 1) (b := 1) (by norm_num)]
  simp

private lemma I_pow_mod4_k7q2 (n : ℕ) :
    Complex.I ^ n = (if n % 4 = 0 then (1:ℂ) else if n % 4 = 1 then Complex.I else if n % 4 = 2 then -1 else -Complex.I) := by
  have h4 : Complex.I ^ 4 = 1 := by
    rw [show (4:ℕ) = 2 * 2 by norm_num, pow_mul, Complex.I_sq]
    norm_num
  have hsplit : n = 4 * (n / 4) + n % 4 := (Nat.div_add_mod n 4).symm
  conv_lhs => rw [hsplit]
  rw [pow_add, pow_mul, h4, one_pow, one_mul]
  have hlt : n % 4 < 4 := Nat.mod_lt n (by norm_num)
  interval_cases h : n % 4
  · simp [h]
  · simp [h]
  · simp [h, Complex.I_sq]
  · have h3 : Complex.I ^ 3 = -Complex.I := by
      rw [show (3:ℕ) = 2 + 1 by norm_num, pow_succ, Complex.I_sq]
      ring
    simpa [h, h3]

private lemma Ipow_0_k7q2 : Complex.I ^ 0 = (1:ℂ) := by rw [I_pow_mod4_k7q2]; norm_num
private lemma Ipow_1_k7q2 : Complex.I ^ 1 = Complex.I := by rw [I_pow_mod4_k7q2]; norm_num
private lemma Ipow_2_k7q2 : Complex.I ^ 2 = -1 := by rw [I_pow_mod4_k7q2]; norm_num
private lemma Ipow_3_k7q2 : Complex.I ^ 3 = -Complex.I := by rw [I_pow_mod4_k7q2]; norm_num
private lemma Ipow_4_k7q2 : Complex.I ^ 4 = (1:ℂ) := by rw [I_pow_mod4_k7q2]; norm_num
private lemma Ipow_5_k7q2 : Complex.I ^ 5 = Complex.I := by rw [I_pow_mod4_k7q2]; norm_num
private lemma Ipow_6_k7q2 : Complex.I ^ 6 = -1 := by rw [I_pow_mod4_k7q2]; norm_num
private lemma Ipow_7_k7q2 : Complex.I ^ 7 = -Complex.I := by rw [I_pow_mod4_k7q2]; norm_num
private lemma Ipow_8_k7q2 : Complex.I ^ 8 = (1:ℂ) := by rw [I_pow_mod4_k7q2]; norm_num
private lemma Ipow_9_k7q2 : Complex.I ^ 9 = Complex.I := by rw [I_pow_mod4_k7q2]; norm_num
private lemma Ipow_10_k7q2 : Complex.I ^ 10 = -1 := by rw [I_pow_mod4_k7q2]; norm_num
private lemma Ipow_11_k7q2 : Complex.I ^ 11 = -Complex.I := by rw [I_pow_mod4_k7q2]; norm_num
private lemma Ipow_12_k7q2 : Complex.I ^ 12 = (1:ℂ) := by rw [I_pow_mod4_k7q2]; norm_num
private lemma Ipow_13_k7q2 : Complex.I ^ 13 = Complex.I := by rw [I_pow_mod4_k7q2]; norm_num
private lemma Ipow_14_k7q2 : Complex.I ^ 14 = -1 := by rw [I_pow_mod4_k7q2]; norm_num
private lemma Ipow_15_k7q2 : Complex.I ^ 15 = -Complex.I := by rw [I_pow_mod4_k7q2]; norm_num
private lemma Ipow_16_k7q2 : Complex.I ^ 16 = (1:ℂ) := by rw [I_pow_mod4_k7q2]; norm_num
private lemma Ipow_17_k7q2 : Complex.I ^ 17 = Complex.I := by rw [I_pow_mod4_k7q2]; norm_num
private lemma Ipow_18_k7q2 : Complex.I ^ 18 = -1 := by rw [I_pow_mod4_k7q2]; norm_num
private lemma Ipow_19_k7q2 : Complex.I ^ 19 = -Complex.I := by rw [I_pow_mod4_k7q2]; norm_num
private lemma Ipow_20_k7q2 : Complex.I ^ 20 = (1:ℂ) := by rw [I_pow_mod4_k7q2]; norm_num
private lemma Ipow_21_k7q2 : Complex.I ^ 21 = Complex.I := by rw [I_pow_mod4_k7q2]; norm_num
private lemma Ipow_22_k7q2 : Complex.I ^ 22 = -1 := by rw [I_pow_mod4_k7q2]; norm_num
private lemma Ipow_23_k7q2 : Complex.I ^ 23 = -Complex.I := by rw [I_pow_mod4_k7q2]; norm_num
private lemma Ipow_24_k7q2 : Complex.I ^ 24 = (1:ℂ) := by rw [I_pow_mod4_k7q2]; norm_num

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option Elab.async false in
private theorem EM_main_beats_level_twelve_fixed_k7q2 (χ : DirichletCharacter ℂ 12) (hχ : χ.IsPrimitive) :
    ∀ s : ℂ, 1 / 2 ≤ s.re → s.re < 1 → 0 < s.im → s.im ≤ 1 →
      ‖s‖ * ‖s + 1‖ / 12 * (12 : ℝ) ^ (-s.re) *
        (∑ a ∈ (Finset.Icc (1:ℕ) 12 : Finset ℕ), ‖χ a‖ * ((3 : ℝ) + (a : ℝ) / 12) ^ (-s.re - 1)) / (s.re + 1) <
      ‖(12 : ℂ) ^ (-s) * ∑ a ∈ (Finset.Icc (1:ℕ) 12 : Finset ℕ), χ a *
        ((∑ n ∈ Finset.range 3, ((n : ℂ) + (a : ℂ) / 12) ^ (-s)) +
          ((3 : ℂ) + (a : ℂ) / 12) ^ (1 - s) / (s - 1) + ((3 : ℂ) + (a : ℂ) / 12) ^ (-s) / 2 +
          s * ((3 : ℂ) + (a : ℂ) / 12) ^ (-s - 1) / 12)‖ := by
  have hcond : χ.conductor = 12 := hχ
  have hnot4 : ¬ χ.FactorsThrough 4 := by
    intro hf
    have hle : χ.conductor ≤ 4 := Nat.sInf_le (show 4 ∈ χ.conductorSet from hf)
    rw [hcond] at hle; norm_num at hle
  have hnot6 : ¬ χ.FactorsThrough 6 := by
    intro hf
    have hle : χ.conductor ≤ 6 := Nat.sInf_le (show 6 ∈ χ.conductorSet from hf)
    rw [hcond] at hle; norm_num at hle
  have hker4 : ∀ x : (ZMod 12)ˣ, ZMod.unitsMap (show (4:ℕ) ∣ 12 by norm_num) x = 1 → x = 1 ∨ x = ZMod.unitOfCoprime 5 (by norm_num) := by decide
  have hker6 : ∀ x : (ZMod 12)ˣ, ZMod.unitsMap (show (6:ℕ) ∣ 12 by norm_num) x = 1 → x = 1 ∨ x = ZMod.unitOfCoprime 7 (by norm_num) := by decide
  have hnot4' : ¬ (ZMod.unitsMap (show (4:ℕ) ∣ 12 by norm_num)).ker ≤ χ.toUnitHom.ker := by
    rw [← DirichletCharacter.factorsThrough_iff_ker_unitsMap (show (4:ℕ) ∣ 12 by norm_num)]; exact hnot4
  have hnot6' : ¬ (ZMod.unitsMap (show (6:ℕ) ∣ 12 by norm_num)).ker ≤ χ.toUnitHom.ker := by
    rw [← DirichletCharacter.factorsThrough_iff_ker_unitsMap (show (6:ℕ) ∣ 12 by norm_num)]; exact hnot6
  have hsq5 : χ (5:ℕ) * χ (5:ℕ) = 1 := by
    have hm := map_mul χ (((5:ℕ)):ZMod 12) (((5:ℕ)):ZMod 12)
    have hmul : (((5:ℕ)):ZMod 12) * (((5:ℕ)):ZMod 12) = 1 := by decide
    rw [hmul, map_one] at hm; exact hm.symm
  have h5 : χ (5:ℕ) = -1 := by
    rcases sq_eq_one_iff.mp (by simpa [sq] using hsq5) with h | h
    · exfalso; apply hnot4'; intro x hx
      have hx' : x = 1 ∨ x = ZMod.unitOfCoprime 5 (by norm_num) := hker4 x hx
      rcases hx' with rfl | rfl
      · simp
      · rw [MonoidHom.mem_ker]; apply Units.ext
        rw [MulChar.coe_toUnitHom, Units.val_one]
        have hcu : ((ZMod.unitOfCoprime 5 (by norm_num) : (ZMod 12)ˣ) : ZMod 12) = (5:ZMod 12) := by rw [ZMod.coe_unitOfCoprime]; norm_num
        rw [hcu]; simpa using h
    · exact h
  have hsq7 : χ (7:ℕ) * χ (7:ℕ) = 1 := by
    have hm := map_mul χ (((7:ℕ)):ZMod 12) (((7:ℕ)):ZMod 12)
    have hmul : (((7:ℕ)):ZMod 12) * (((7:ℕ)):ZMod 12) = 1 := by decide
    rw [hmul, map_one] at hm; exact hm.symm
  have h7 : χ (7:ℕ) = -1 := by
    rcases sq_eq_one_iff.mp (by simpa [sq] using hsq7) with h | h
    · exfalso; apply hnot6'; intro x hx
      have hx' : x = 1 ∨ x = ZMod.unitOfCoprime 7 (by norm_num) := hker6 x hx
      rcases hx' with rfl | rfl
      · simp
      · rw [MonoidHom.mem_ker]; apply Units.ext
        rw [MulChar.coe_toUnitHom, Units.val_one]
        have hcu : ((ZMod.unitOfCoprime 7 (by norm_num) : (ZMod 12)ˣ) : ZMod 12) = (7:ZMod 12) := by rw [ZMod.coe_unitOfCoprime]; norm_num
        rw [hcu]; simpa using h
    · exact h
  have h1 : χ (1:ℕ) = 1 := by simpa using map_one χ
  have h11 : χ (11:ℕ) = 1 := by
    have hm := map_mul χ (((5:ℕ)):ZMod 12) (((7:ℕ)):ZMod 12)
    have hmul : (((5:ℕ)):ZMod 12) * (((7:ℕ)):ZMod 12) = ((11:ℕ):ZMod 12) := by decide
    rw [hmul, h5, h7] at hm; norm_num at hm; exact hm
  have hzero : ∀ a : ℕ, ¬ Nat.Coprime a 12 → χ (a:ℕ) = 0 := by
    intro a ha
    have hzi : ¬ IsCoprime (a:ℤ) 12 := by rw [Int.isCoprime_iff_nat_coprime]; exact ha
    have h := (DirichletCharacter.apply_eq_zero_iff (χ:=χ) (n:=12) (a:ℤ)).mpr hzi
    simpa using h
  have h2 : χ (2:ℕ) = 0 := hzero 2 (by norm_num)
  have h3 : χ (3:ℕ) = 0 := hzero 3 (by norm_num)
  have h4 : χ (4:ℕ) = 0 := hzero 4 (by norm_num)
  have h6 : χ (6:ℕ) = 0 := hzero 6 (by norm_num)
  have h8 : χ (8:ℕ) = 0 := hzero 8 (by norm_num)
  have h9 : χ (9:ℕ) = 0 := hzero 9 (by norm_num)
  have h10 : χ (10:ℕ) = 0 := hzero 10 (by norm_num)
  have h12 : χ (12:ℕ) = 0 := hzero 12 (by norm_num)
  intro s hs0 hs1 ht0 ht1
  have hsne : s ≠ 1 := by intro he; rw [he] at ht0; norm_num at ht0
  let h : ℂ := s - 1
  have hdef : h = s - 1 := rfl
  have hne : h ≠ 0 := sub_ne_zero.mpr hsne
  set Eorig : ℂ := (12 : ℂ) ^ (-s) * ∑ a ∈ (Finset.Icc (1:ℕ) 12 : Finset ℕ), χ a *
        ((∑ n ∈ Finset.range 3, ((n : ℂ) + (a : ℂ) / 12) ^ (-s)) +
          ((3 : ℂ) + (a : ℂ) / 12) ^ (1 - s) / (s - 1) + ((3 : ℂ) + (a : ℂ) / 12) ^ (-s) / 2 +
          s * ((3 : ℂ) + (a : ℂ) / 12) ^ (-s - 1) / 12) with hEorigdef
  let F : ℕ → ℂ := fun a =>
        ((∑ n ∈ Finset.range 3, ((n : ℂ) + (a : ℂ) / 12) ^ (-s)) +
          ((3 : ℂ) + (a : ℂ) / 12) ^ (1 - s) / (s - 1) + ((3 : ℂ) + (a : ℂ) / 12) ^ (-s) / 2 +
          s * ((3 : ℂ) + (a : ℂ) / 12) ^ (-s - 1) / 12)
  let G : ℕ → ℂ := fun a =>
        ((∑ n ∈ Finset.range 3, (((12*n+a:ℕ):ℂ) ^ (-s))) +
          (((36+a:ℕ):ℂ) ^ (1 - s)) / (12*(s - 1)) + (((36+a:ℕ):ℂ) ^ (-s)) / 2 +
          s * ((((36+a:ℕ):ℂ) ^ (-s - 1))))
  let Hexp : ℕ → ℂ := fun a =>
        ((∑ n ∈ Finset.range 3, (1/(((12*n+a:ℕ):ℂ))) * Complex.exp (-(h) * ((Real.log (((12*n+a:ℕ):ℝ)):ℝ):ℂ))) +
          ((1/(((36+a:ℕ):ℂ))) * Complex.exp (-(h) * ((Real.log (((36+a:ℕ):ℝ)):ℝ):ℂ))) / 2 +
          (1+h) * ((1/((((36+a:ℕ):ℂ)^2))) * Complex.exp (-(h) * ((Real.log (((36+a:ℕ):ℝ)):ℝ):ℂ))) +
          Complex.exp (-(h) * ((Real.log (((36+a:ℕ):ℝ)):ℝ):ℂ)) / (12*h))
  have hstep : ∀ a ∈ (Finset.Icc (1:ℕ) 12 : Finset ℕ), (12:ℂ)^(-s) * (χ a * F a) = χ a * G a := by
    intro a ha
    have ha1 : 1 ≤ a := (Finset.mem_Icc.mp ha).1
    have hbase_n : ∀ n : ℕ, ((n:ℂ) + (a:ℂ)/12) = ((((((12*n+a:ℕ):ℝ)/12:ℝ)):ℂ)) := by
      intro n
      have haC : (a:ℂ) = ((a:ℝ):ℂ) := by push_cast; ring
      rw [haC]; push_cast <;> field_simp <;> ring
    have hbase_M : ((3:ℂ) + (a:ℂ)/12) = ((((((36+a:ℕ):ℝ)/12:ℝ)):ℂ)) := by
      have haC : (a:ℂ) = ((a:ℝ):ℂ) := by push_cast; ring
      rw [haC]; push_cast <;> field_simp <;> ring
    have hMpos : 0 < 36 + a := by omega
    have hX : (12:ℂ)^(-s) * (∑ n ∈ Finset.range 3, ((n:ℂ) + (a:ℂ)/12)^(-s))
        = ∑ n ∈ Finset.range 3, (((12*n+a:ℕ):ℂ)^(-s)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun n hn => ?_)
      rw [hbase_n n]
      have hmpos : 0 < 12*n + a := by omega
      simpa using cpow_q_mul_div_k7q2 12 (12*n+a) (by norm_num) hmpos s
    have hP : (12:ℂ)^(-s) * ((((3:ℂ)+(a:ℂ)/12)^(1-s))/(s-1))
        = (((36+a:ℕ):ℂ)^(1-s))/(12*(s-1)) := by
      rw [hbase_M]
      have hc : (12:ℂ)^(-s) * (((((36+a:ℕ):ℝ)/12:ℝ)):ℂ)^(1-s) = (((36+a:ℕ):ℂ)^(1-s))/(12:ℂ) := by
        have h0 := cpow_q_mul_div_one_sub_k7q2 12 (36+a) (by norm_num) hMpos s
        simpa using h0
      rw [show (12:ℂ)^(-s) * ((((((36+a:ℕ):ℝ)/12:ℝ)):ℂ)^(1-s)/(s-1)) = ((12:ℂ)^(-s) * ((((((36+a:ℕ):ℝ)/12:ℝ)):ℂ)^(1-s))/(s-1)) by ring, hc]
      field_simp [sub_ne_zero.mpr hsne] <;> ring
    have hH : (12:ℂ)^(-s) * ((((3:ℂ)+(a:ℂ)/12)^(-s))/2)
        = (((36+a:ℕ):ℂ)^(-s))/2 := by
      rw [hbase_M]
      have hc : (12:ℂ)^(-s) * (((((36+a:ℕ):ℝ)/12:ℝ)):ℂ)^(-s) = (((36+a:ℕ):ℂ)^(-s)) := by
        have h0 := cpow_q_mul_div_k7q2 12 (36+a) (by norm_num) hMpos s
        simpa using h0
      rw [← hc]
      ring
    have hB : (12:ℂ)^(-s) * (s * ((((3:ℂ)+(a:ℂ)/12)^(-s-1))) / 12)
        = s * ((((36+a:ℕ):ℂ)^(-s-1))) := by
      rw [hbase_M]
      have hc : (12:ℂ)^(-s) * (((((36+a:ℕ):ℝ)/12:ℝ)):ℂ)^(-s-1) = (12:ℂ) * (((36+a:ℕ):ℂ)^(-s-1)) := by
        have h0 := cpow_q_mul_div_neg_sub_one_k7q2 12 (36+a) (by norm_num) hMpos s
        simpa using h0
      calc (12:ℂ)^(-s) * (s * (((((36+a:ℕ):ℝ)/12:ℝ)):ℂ)^(-s-1) / 12)
          = s * (((12:ℂ)^(-s) * (((((36+a:ℕ):ℝ)/12:ℝ)):ℂ)^(-s-1))) / 12 := by field_simp <;> ring
        _ = s * (((12:ℂ) * (((36+a:ℕ):ℂ)^(-s-1)))) / 12 := by rw [hc]
        _ = s * ((((36+a:ℕ):ℂ)^(-s-1))) := by field_simp <;> ring
    rw [show (12:ℂ)^(-s) * (χ a * F a) = χ a * ((12:ℂ)^(-s) * F a) by ring]
    congr 1
    dsimp only [F,G]
    rw [mul_add, mul_add, mul_add, hX, hP, hH, hB] <;> ring
  have hE_sum : Eorig = ∑ a ∈ (Finset.Icc (1:ℕ) 12 : Finset ℕ), χ a * G a := by
    rw [hEorigdef, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun a ha => hstep a ha)
  have hsumG : (∑ a ∈ (Finset.Icc (1:ℕ) 12 : Finset ℕ), χ a * G a) = G 1 - G 5 - G 7 + G 11 := by
    rw [sum_Icc_12_k7q2]
    simp only [h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12]
    ring
  have hGexp : ∀ a : ℕ, 0 < a → G a = Hexp a := by
    intro a hapos
    have hMpos : 0 < 36 + a := by omega
    have hsum_n : (∑ n ∈ Finset.range 3, (((12*n+a:ℕ):ℂ)^(-s)))
        = ∑ n ∈ Finset.range 3, (1/(((12*n+a:ℕ):ℂ))) * Complex.exp (-(h) * ((Real.log (((12*n+a:ℕ):ℝ)):ℝ):ℂ)) := by
      refine Finset.sum_congr rfl (fun n hn => ?_)
      have hm : 0 < 12*n+a := by omega
      have hc0 := nat_cpow_neg_eq_k7q2 (12*n+a) hm s
      have hc : (((1/(((12*n+a:ℕ):ℝ)) : ℝ) : ℂ)) = (1/(((12*n+a:ℕ):ℂ))) := by push_cast; ring
      rw [hc0, hc, ← hdef]
    have hM_neg : (((36+a:ℕ):ℂ)^(-s))
        = (1/(((36+a:ℕ):ℂ))) * Complex.exp (-(h) * ((Real.log (((36+a:ℕ):ℝ)):ℝ):ℂ)) := by
      have hc0 := nat_cpow_neg_eq_k7q2 (36+a) hMpos s
      have hc : (((1/(((36+a:ℕ):ℝ)) : ℝ) : ℂ)) = (1/(((36+a:ℕ):ℂ))) := by push_cast; ring
      rw [hc0, hc, ← hdef]
    have hM_neg1 : (((36+a:ℕ):ℂ)^(-s-1))
        = (1/((((36+a:ℕ):ℂ)^2))) * Complex.exp (-(h) * ((Real.log (((36+a:ℕ):ℝ)):ℝ):ℂ)) := by
      have hc0 := nat_cpow_neg_sub_one_eq_k7q2 (36+a) hMpos s
      have hc : (((1/(((36+a:ℕ):ℝ)^2) : ℝ) : ℂ)) = (1/((((36+a:ℕ):ℂ)^2))) := by push_cast; ring
      rw [hc0, hc, ← hdef]
    have hM_one : (((36+a:ℕ):ℂ)^(1-s))
        = Complex.exp (-(h) * ((Real.log (((36+a:ℕ):ℝ)):ℝ):ℂ)) := by
      have hc0 := nat_cpow_one_sub_eq_k7q2 (36+a) hMpos s
      rw [hc0, ← hdef]
    dsimp only [G,Hexp]
    rw [hsum_n, hM_neg, hM_neg1, hM_one]
    have hs_eq : s = 1 + h := by rw [hdef]; ring
    have hs_sub : s - 1 = h := by rw [hdef]
    rw [hs_sub, hs_eq]
    ac_rfl
  have hE_exp : Eorig = Hexp 1 - Hexp 5 - Hexp 7 + Hexp 11 := by
    rw [hE_sum, hsumG]
    have hg1 := hGexp 1 (by norm_num)
    have hg5 := hGexp 5 (by norm_num)
    have hg7 := hGexp 7 (by norm_num)
    have hg11 := hGexp 11 (by norm_num)
    rw [hg1, hg5, hg7, hg11] <;> ring
  let l : ℕ → ℝ := fun m => match m with | 1 => (0:ℝ) | 5 => ((8047:ℝ)/5000) | 7 => ((19459:ℝ)/10000) | 11 => ((23979:ℝ)/10000) | 13 => ((25649:ℝ)/10000) | 17 => ((7083:ℝ)/2500) | 19 => ((7361:ℝ)/2500) | 23 => ((6271:ℝ)/2000) | 25 => ((32189:ℝ)/10000) | 29 => ((33673:ℝ)/10000) | 31 => ((1717:ℝ)/500) | 35 => ((35553:ℝ)/10000) | 37 => ((36109:ℝ)/10000) | 41 => ((2321:ℝ)/625) | 43 => ((9403:ℝ)/2500) | 47 => ((38501:ℝ)/10000) | _ => 0
  let T : ℕ → ℂ := fun m => ∑ k ∈ Finset.range 14, (-(h * ((l m : ℝ):ℂ)))^k / ((k.factorial : ℕ):ℂ)
  let Qpole : ℕ → ℂ := fun m => ∑ k ∈ Finset.range 13, h^k * ((-(l m : ℂ))^(k+1) / (((k+1).factorial : ℕ):ℂ))
  have hQpole_rel : ∀ m, h * Qpole m = T m - 1 := by
    intro m
    dsimp only [Qpole,T]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial_zero, Nat.cast_one, div_one, pow_zero, mul_one, zero_add]
    push_cast
    ring
  let Qblock : ℕ → ℂ := fun a =>
    ((∑ n ∈ Finset.range 3, (1/(((12*n+a:ℕ):ℂ))) * T (12*n+a))
      + ((1/(((36+a:ℕ):ℂ))) * T (36+a)) / 2 + (1+h) * ((1/((((36+a:ℕ):ℂ)^2))) * T (36+a)) + (1/12:ℂ) * Qpole (36+a))
  let Qsum : ℂ := Qblock 1 - Qblock 5 - Qblock 7 + Qblock 11
  let z : ℂ := h - (((1/2:ℝ):ℂ)*I)
  let a : ℕ → ℂ := fun k => match k with | 0 => ((((1015054328907122166168691738185763007785746421549226817487683258642236224043173395613159:ℝ)/1232891414287165362936276707180544000000000000000000000000000000000000000000000000000000:ℝ):ℂ)) + ((((3439127499776001012796159268184380991909067674138949914058474407231086058317017557981091:ℝ)/20548190238119422715604611786342400000000000000000000000000000000000000000000000000000000:ℝ):ℂ)) * I | 1 => ((((220985836772353883621468174929492382230133831327985030189557393251427538825688512981091:ℝ)/790315009158439335215561991782400000000000000000000000000000000000000000000000000000000:ℝ):ℂ)) + ((((-16743666955225419632669901249559314070761755415257821964347034581220956936287427044643:ℝ)/68493967460398075718682039287808000000000000000000000000000000000000000000000000000000:ℝ):ℂ)) * I | 2 => ((((-40481501141459791362295749079500667846043719721197915240598566031375701492599149689:ℝ)/188688615593383128701603414016000000000000000000000000000000000000000000000000000000:ℝ):ℂ)) + ((((32393942823895201481191736648838613063259306692661894309256550946547318524089334806727:ℝ)/197578752289609833803890497945600000000000000000000000000000000000000000000000000000000:ℝ):ℂ)) * I | 3 => ((((103875987952311898967628619004568392873040824791852513707972766771854920459701752101:ℝ)/997872486311160776787325747200000000000000000000000000000000000000000000000000000000:ℝ):ℂ)) + ((((-215111614220722385371246681094135469230624212808542468837265769151970217798173862403:ℝ)/3502532426952174326523513372672000000000000000000000000000000000000000000000000000000:ℝ):ℂ)) * I | 4 => ((((-1821950338698862953741575159014330314699058044292986552620549269943325809268093929:ℝ)/53068673135639004947325960192000000000000000000000000000000000000000000000000000000:ℝ):ℂ)) + ((((1910255745390719422370695928415103806928745826452432339921689672470961929544497899:ℝ)/199574497262232155357465149440000000000000000000000000000000000000000000000000000000:ℝ):ℂ)) * I | 5 => ((((10737920474794585271905542607570271147331387598977604652584590556315709439611443273:ℝ)/1496808729466741165180988620800000000000000000000000000000000000000000000000000000000:ℝ):ℂ)) + ((((232453685642796330964633519439905878371589272427105517927681081368750196239871357:ℝ)/68677106410826947578892419072000000000000000000000000000000000000000000000000000000:ℝ):ℂ)) * I | 6 => ((((-72415751788230295746383648848646465066158889742763274785084665054083550029300183:ℝ)/166787258426294015548738732032000000000000000000000000000000000000000000000000000000:ℝ):ℂ)) + ((((-2886171162923733648150571373879793834870193773982132149444206475578252430985193:ℝ)/1000540594563329655869644800000000000000000000000000000000000000000000000000000000:ℝ):ℂ)) * I | 7 => ((((-4328569389136608755492461146178717437662757048270279081957607031787540071731091:ℝ)/93550545591671322823811788800000000000000000000000000000000000000000000000000000000:ℝ):ℂ)) + ((((1901018155533899875859320436293188775722419768991172264265360405107505911127453:ℝ)/1520196365864658995886941568000000000000000000000000000000000000000000000000000000:ℝ):ℂ)) * I | 8 => ((((264293749067452511117453643328526380008125614328262100375175917916387479133917:ℝ)/1314764424531596969415733248000000000000000000000000000000000000000000000000000000:ℝ):ℂ)) + ((((-160272547276185358808981423265358352086016598005960329939537283022801541091056727:ℝ)/187101091183342645647623577600000000000000000000000000000000000000000000000000000000:ℝ):ℂ)) * I | 9 => ((((-34835757446392168443664122631870917603599423634396563987915974312070956712018909:ℝ)/56130327355002793694287073280000000000000000000000000000000000000000000000000000000:ℝ):ℂ)) + ((((16546159345336412534444917794163718110031821005185153698365118494894863108182621:ℝ)/218908276684510895407719585792000000000000000000000000000000000000000000000000000000:ℝ):ℂ)) * I | 10 => ((((36299658537466834497857188040189270892771866768450347081203706937564819079923:ℝ)/2211194713984958539471915008000000000000000000000000000000000000000000000000000000:ℝ):ℂ)) + ((((745408192114369350411901012004691050649316527588219690528838871387897292030949:ℝ)/1711290468140329076045337600000000000000000000000000000000000000000000000000000000:ℝ):ℂ)) * I | 11 => ((((92804461655210568239832544899977645467738176659205011400293779446857031442306727:ℝ)/385896000565644206648223628800000000000000000000000000000000000000000000000000000000:ℝ):ℂ)) + ((((-14389374282625435402482061712564336786259415438288176807978656266157287469983:ℝ)/16722160024511248954756357248000000000000000000000000000000000000000000000000000000:ℝ):ℂ)) * I | 12 => ((((-40618641624274509747689162554955844708193923619733084594888128945432941206143:ℝ)/150499440220601240592807215232000000000000000000000000000000000000000000000000000000:ℝ):ℂ)) + ((((-10373787629753570812157433901297552065186033171348000681435230953325540411506303:ℝ)/128632000188548068882741209600000000000000000000000000000000000000000000000000000000:ℝ):ℂ)) * I | 13 => ((((-10373787629753570812157433901297552065186033171348000681435230953325540411506303:ℝ)/836108001225562447737817862400000000000000000000000000000000000000000000000000000000:ℝ):ℂ)) + ((((813487963000879152153735457429228248913610852143598235642049423121:ℝ)/13935893367059554176000000000000000000000000000000000000000000000000000000:ℝ):ℂ)) * I | 14 => ((((813487963000879152153735457429228248913610852143598235642049423121:ℝ)/97551253569416879232000000000000000000000000000000000000000000000000000000:ℝ):ℂ)) | _ => 0
  let Qz : ℂ := a 0 + ∑ k ∈ Finset.range 14, a (k+1) * z^(k+1)
  have hb1 : Qblock 1 = (((((1773133727:ℝ)/2135640000:ℝ):ℂ)) + ((((547104463489:ℝ)/3285600000000:ℝ):ℂ)) * h + ((((-10194592506101101:ℝ)/98568000000000000:ℝ):ℂ)) * h^2 + ((((175885619769913055209:ℝ)/3942720000000000000000:ℝ):ℂ)) * h^3 + ((((-2659194127474082896166581:ℝ)/197136000000000000000000000:ℝ):ℂ)) * h^4 + ((((29724165545645146219661424529:ℝ)/11828160000000000000000000000000:ℝ):ℂ)) * h^5 + ((((-7708805454314522007557619590461:ℝ)/827971200000000000000000000000000000:ℝ):ℂ)) * h^6 + ((((-13327796446398470967354875277550140551:ℝ)/66237696000000000000000000000000000000000:ℝ):ℂ)) * h^7 + ((((547104987469005996018086451138341707435259:ℝ)/5961392640000000000000000000000000000000000000:ℝ):ℂ)) * h^8 + ((((-16002184593593151995193828599896489507937512031:ℝ)/596139264000000000000000000000000000000000000000000:ℝ):ℂ)) * h^9 + ((((388683341903077882099108564958083471421491098158579:ℝ)/65575319040000000000000000000000000000000000000000000000:ℝ):ℂ)) * h^10 + ((((-7949263017111760183722655454558319660120723766237521911:ℝ)/7869038284800000000000000000000000000000000000000000000000000:ℝ):ℂ)) * h^11 + ((((125370896028052253787060814402588395222013158387055958467499:ℝ)/1022974977024000000000000000000000000000000000000000000000000000000:ℝ):ℂ)) * h^12 + ((((-87015357493600726400870942228413750481118767701971821667579949:ℝ)/1420798579200000000000000000000000000000000000000000000000000000000:ℝ):ℂ)) * h^13 + ((((-177419355206188894693948284822573394569622500045306703781629:ℝ)/85247914752000000000000000000000000000000000000000000000000000000:ℝ):ℂ)) * h^14) := by
    dsimp only [Qblock]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
    dsimp only [T,Qpole,l]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial_zero, Nat.cast_one, div_one, pow_zero, mul_one, zero_add]
    push_cast
    ring_nf
  have hb5 : Qblock 5 = (((((-20948543:ℝ)/6215497500:ℝ):ℂ)) + ((((-1195504204519:ℝ)/15538743750000:ℝ):ℂ)) * h + ((((60865706880863293:ℝ)/932324625000000000:ℝ):ℂ)) * h^2 + ((((-242812194629406087587:ℝ)/9323246250000000000000:ℝ):ℂ)) * h^3 + ((((8128759155921313732074703:ℝ)/1864649250000000000000000000:ℝ):ℂ)) * h^4 + ((((62694728268803300936425863071:ℝ)/55939477500000000000000000000000:ℝ):ℂ)) * h^5 + ((((-8283984313467941137164303516502187:ℝ)/7831526850000000000000000000000000000:ℝ):ℂ)) * h^6 + ((((32145379788573770725492355098744691429:ℝ)/78315268500000000000000000000000000000000:ℝ):ℂ)) * h^7 + ((((-5989896897727495285874155803156108211285877:ℝ)/56386993320000000000000000000000000000000000000:ℝ):ℂ)) * h^8 + ((((53415793741637793983521306403387467967239650761:ℝ)/2819349666000000000000000000000000000000000000000000:ℝ):ℂ)) * h^9 + ((((-14103355676451414275725867852539409791322140739771:ℝ)/8055284760000000000000000000000000000000000000000000000:ℝ):ℂ)) * h^10 + ((((-4496759799877465029775937844986058337847293013380886897:ℝ)/18607707795600000000000000000000000000000000000000000000000000:ℝ):ℂ)) * h^11 + ((((1530140355401789810600746000288607215831921146779229312732343:ℝ)/9676008053712000000000000000000000000000000000000000000000000000000:ℝ):ℂ)) * h^12 + ((((-78824035739266899711269121602427883464483904282190167060496741:ℝ)/868777378560000000000000000000000000000000000000000000000000000000:ℝ):ℂ)) * h^13 + ((((-5156845745868131403068546444410479917336851:ℝ)/2112980894253269070759415626525878906250000000000:ℝ):ℂ)) * h^14) := by
    dsimp only [Qblock]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
    dsimp only [T,Qpole,l]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial_zero, Nat.cast_one, div_one, pow_zero, mul_one, zero_add]
    push_cast
    ring_nf
  have hb7 : Qblock 7 = (((((-16813729081:ℝ)/228702810000:ℝ):ℂ)) + ((((555937998643:ℝ)/1143514050000000:ℝ):ℂ)) * h + ((((72566960916750749:ℝ)/2144088843750000000:ℝ):ℂ)) * h^2 + ((((-1126351809488230232569:ℝ)/42881776875000000000000:ℝ):ℂ)) * h^3 + ((((189205374031768379091188699:ℝ)/17152710750000000000000000000:ℝ):ℂ)) * h^4 + ((((-1435136471648123448754482616519:ℝ)/514581322500000000000000000000000:ℝ):ℂ)) * h^5 + ((((2720931394037113340219658526002983:ℝ)/10291626450000000000000000000000000000:ℝ):ℂ)) * h^6 + ((((87907696615671557663734942218684353291:ℝ)/720413851500000000000000000000000000000000:ℝ):ℂ)) * h^7 + ((((-39012892883989882960188291441831634644264361:ℝ)/518697973080000000000000000000000000000000000000:ℝ):ℂ)) * h^8 + ((((623016426819309476058352853788633443425295668591:ℝ)/25934898654000000000000000000000000000000000000000000:ℝ):ℂ)) * h^9 + ((((-30686130837342249260369382371540228462775106921416259:ℝ)/5705677703880000000000000000000000000000000000000000000000:ℝ):ℂ)) * h^10 + ((((13184315520750275222151823621694620033655377073984200307:ℝ)/15560939192400000000000000000000000000000000000000000000000000:ℝ):ℂ)) * h^11 + ((((-141314478447060926987459040217713386901736466409507613493047:ℝ)/2069966794896000000000000000000000000000000000000000000000000000000:ℝ):ℂ)) * h^12 + ((((-51457627025306397494450229177700827113482318475754880319798010751:ℝ)/474712384962816000000000000000000000000000000000000000000000000000000:ℝ):ℂ)) * h^13 + ((((-4492247435290949691004305454856772193787588415444523:ℝ)/1715684154510498046875000000000000000000000000000000000000:ℝ):ℂ)) * h^14) := by
    dsimp only [Qblock]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
    dsimp only [T,Qpole,l]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial_zero, Nat.cast_one, div_one, pow_zero, mul_one, zero_add]
    push_cast
    ring_nf
  have hb11 : Qblock 11 = (((((-68912435639:ℝ)/469456680000:ℝ):ℂ)) + ((((160273210593877:ℝ)/1341304800000000:ℝ):ℂ)) * h + ((((-2274928089429894377:ℝ)/40239144000000000000:ℝ):ℂ)) * h^2 + ((((23382028046834929884877:ℝ)/1609565760000000000000000:ℝ):ℂ)) * h^3 + ((((23440013807515059240338623:ℝ)/80478288000000000000000000000:ℝ):ℂ)) * h^4 + ((((-10519626507505276651859921696123:ℝ)/4828697280000000000000000000000000:ℝ):ℂ)) * h^5 + ((((393439009795530208950260297157251623:ℝ)/338008809600000000000000000000000000000:ℝ):ℂ)) * h^6 + ((((-10555726242497797742474653677789658709123:ℝ)/27040704768000000000000000000000000000000000:ℝ):ℂ)) * h^7 + ((((230240686635336164731798388043389588964236623:ℝ)/2433663429120000000000000000000000000000000000000:ℝ):ℂ)) * h^8 + ((((-3967662354909056152700818336781095602244222466123:ℝ)/243366342912000000000000000000000000000000000000000000:ℝ):ℂ)) * h^9 + ((((335266036878357790732777414487328421464847252630063:ℝ)/221242129920000000000000000000000000000000000000000000000:ℝ):ℂ)) * h^10 + ((((531986163062031839447154180438471560156945776254452376877:ℝ)/3212435726438400000000000000000000000000000000000000000000000000:ℝ):ℂ)) * h^11 + ((((-6733457946144296180234089436876444500598472903386876593557911:ℝ)/59659520633856000000000000000000000000000000000000000000000000000000:ℝ):ℂ)) * h^12 + ((((-52303206739580550162283868971662101522521717957375803441782631271:ℝ)/348013870364160000000000000000000000000000000000000000000000000000000:ℝ):ℂ)) * h^13 + ((((-408447391275110254026269944967291343253432544684607866000501:ℝ)/137554889472000000000000000000000000000000000000000000000000000000:ℝ):ℂ)) * h^14) := by
    dsimp only [Qblock]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
    dsimp only [T,Qpole,l]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial_zero, Nat.cast_one, div_one, pow_zero, mul_one, zero_add]
    push_cast
    ring_nf
  have hQsumP : Qsum = (((((955595991346634492223039617:ℝ)/1256776096118269672525580000:ℝ):ℂ)) + ((((700811595105622421466535009081:ℝ)/1933501686335799496193200000000:ℝ):ℂ)) * h + ((((-5009531596047944335806776726132851:ℝ)/19335016863357994961932000000000000:ℝ):ℂ)) * h^2 + ((((51716061316990526569224339706906735501:ℝ)/464040404720591879086368000000000000000:ℝ):ℂ)) * h^3 + ((((-3316487477522432010600316898413791608361881:ℝ)/116010101180147969771592000000000000000000000:ℝ):ℂ)) * h^4 + ((((4646473570214415381151445029319548867096390507:ℝ)/2320202023602959395431840000000000000000000000000:ℝ):ℂ)) * h^5 + ((((135597530566564254434911546187665934515458589675841:ℝ)/69606060708088781862955200000000000000000000000000000:ℝ):ℂ)) * h^6 + ((((-8763043829138199003287590171854447727270313786731464883:ℝ)/7795878799305943568650982400000000000000000000000000000000:ℝ):ℂ)) * h^7 + ((((143375092263826736518132299555346138478438152264029281803631:ℝ)/389793939965297178432549120000000000000000000000000000000000000:ℝ):ℂ)) * h^8 + ((((-30210303639216213414753383446118172786959799288790946305355498239:ℝ)/350814545968767460589294208000000000000000000000000000000000000000000:ℝ):ℂ)) * h^9 + ((((51119490420460241677280509843639066205960010530000238978356670328757:ℝ)/3508145459687674605892942080000000000000000000000000000000000000000000000:ℝ):ℂ)) * h^10 + ((((-447701610057255255667488169360258495148897506341595786098639306458265809:ℝ)/308716800452515365318578903040000000000000000000000000000000000000000000000000:ℝ):ℂ)) * h^11 + ((((-1122490355699532537836284425655054457208067248956451676326317407082551274827:ℝ)/13999947927497789822586717696000000000000000000000000000000000000000000000000000000:ℝ):ℂ)) * h^12 + ((((-10373787629753570812157433901297552065186033171348000681435230953325540411506303:ℝ)/836108001225562447737817862400000000000000000000000000000000000000000000000000000000:ℝ):ℂ)) * h^13 + ((((813487963000879152153735457429228248913610852143598235642049423121:ℝ)/97551253569416879232000000000000000000000000000000000000000000000000000000:ℝ):ℂ)) * h^14) := by
    dsimp only [Qsum]
    rw [hb1, hb5, hb7, hb11]
    push_cast
    ring_nf
  have hQeq : Qsum = Qz := by
    rw [hQsumP]
    dsimp only [Qz, z, a]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
    push_cast
    ring_nf
    simp only [Ipow_0_k7q2, Ipow_1_k7q2, Ipow_2_k7q2, Ipow_3_k7q2, Ipow_4_k7q2, Ipow_5_k7q2, Ipow_6_k7q2, Ipow_7_k7q2, Ipow_8_k7q2, Ipow_9_k7q2, Ipow_10_k7q2, Ipow_11_k7q2, Ipow_12_k7q2, Ipow_13_k7q2, Ipow_14_k7q2, Ipow_15_k7q2, Ipow_16_k7q2, Ipow_17_k7q2, Ipow_18_k7q2, Ipow_19_k7q2]
    ring
  let d : ℕ → ℂ := fun m => Complex.exp (-(h * ((Real.log (((m:ℕ):ℝ)):ℝ):ℂ))) - T m
  let D : ℕ → ℂ := fun a =>
    ((∑ n ∈ Finset.range 3, (1/(((12*n+a:ℕ):ℂ))) * d (12*n+a)) +
      ((1/(((36+a:ℕ):ℂ))) * d (36+a)) / 2 +
      (1+h) * ((1/((((36+a:ℕ):ℂ)^2))) * d (36+a)) +
      (1/12:ℂ) * (d (36+a) / h))
  have hblock : ∀ a : ℕ, 0 < a → Hexp a - Qblock a = D a + 1/(12*h) := by
    intro a hapos
    have hMpos : 0 < 36 + a := by omega
    have hMne : (((36+a:ℕ):ℂ)) ≠ 0 := by
      have : (36+a:ℕ) ≠ 0 := by omega
      exact_mod_cast this
    have hMne2 : ((((36+a:ℕ):ℂ)^2)) ≠ 0 := pow_ne_zero 2 hMne
    have hsumdiff : (∑ n ∈ Finset.range 3, (1/(((12*n+a:ℕ):ℂ))) * Complex.exp (-(h) * ((Real.log (((12*n+a:ℕ):ℝ)):ℝ):ℂ)))
        - (∑ n ∈ Finset.range 3, (1/(((12*n+a:ℕ):ℂ))) * T (12*n+a))
        = ∑ n ∈ Finset.range 3, (1/(((12*n+a:ℕ):ℂ))) * (Complex.exp (-(h) * ((Real.log (((12*n+a:ℕ):ℝ)):ℝ):ℂ)) - T (12*n+a)) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl (fun n hn => ?_); ring
    have hQrep : Qpole (36+a) = (T (36+a) - 1) / h := by
      rw [eq_div_iff hne]
      simpa [mul_comm] using hQpole_rel (36+a)
    have hrearr : ((∑ n ∈ Finset.range 3, (1/(((12*n+a:ℕ):ℂ))) * Complex.exp (-(h) * ((Real.log (((12*n+a:ℕ):ℝ)):ℝ):ℂ)))
          + ((1/(((36+a:ℕ):ℂ))) * Complex.exp (-(h) * ((Real.log (((36+a:ℕ):ℝ)):ℝ):ℂ))) / 2
          + (1+h) * ((1/((((36+a:ℕ):ℂ)^2))) * Complex.exp (-(h) * ((Real.log (((36+a:ℕ):ℝ)):ℝ):ℂ)))
          + Complex.exp (-(h) * ((Real.log (((36+a:ℕ):ℝ)):ℝ):ℂ)) / (12*h))
        - ((∑ n ∈ Finset.range 3, (1/(((12*n+a:ℕ):ℂ))) * T (12*n+a))
          + ((1/(((36+a:ℕ):ℂ))) * T (36+a)) / 2
          + (1+h) * ((1/((((36+a:ℕ):ℂ)^2))) * T (36+a))
          + (1/12:ℂ) * Qpole (36+a))
        = ((∑ n ∈ Finset.range 3, (1/(((12*n+a:ℕ):ℂ))) * Complex.exp (-(h) * ((Real.log (((12*n+a:ℕ):ℝ)):ℝ):ℂ)))
            - (∑ n ∈ Finset.range 3, (1/(((12*n+a:ℕ):ℂ))) * T (12*n+a)))
          + (((1/(((36+a:ℕ):ℂ))) * Complex.exp (-(h) * ((Real.log (((36+a:ℕ):ℝ)):ℝ):ℂ))) / 2
             - ((1/(((36+a:ℕ):ℂ))) * T (36+a)) / 2)
          + ((1+h) * ((1/((((36+a:ℕ):ℂ)^2))) * Complex.exp (-(h) * ((Real.log (((36+a:ℕ):ℝ)):ℝ):ℂ)))
             - (1+h) * ((1/((((36+a:ℕ):ℂ)^2))) * T (36+a)))
          + (Complex.exp (-(h) * ((Real.log (((36+a:ℕ):ℝ)):ℝ):ℂ)) / (12*h) - (1/12:ℂ) * Qpole (36+a)) := by abel
    dsimp only [Hexp,Qblock,D,d]
    rw [hrearr, hsumdiff, hQrep]
    set SD : ℂ := ∑ n ∈ Finset.range 3, (1/(((12*n+a:ℕ):ℂ))) * (Complex.exp (-(h) * ((Real.log (((12*n+a:ℕ):ℝ)):ℝ):ℂ)) - T (12*n+a)) with hSD
    rw [hSD]
    field_simp [hne, hMne, hMne2] <;> ring_nf
  have hEdiff : Eorig - Qsum = D 1 - D 5 - D 7 + D 11 := by
    rw [hE_exp]
    dsimp only [Qsum]
    have hb1 := hblock 1 (by norm_num)
    have hb5 := hblock 5 (by norm_num)
    have hb7 := hblock 7 (by norm_num)
    have hb11 := hblock 11 (by norm_num)
    rw [show Hexp 1 - Hexp 5 - Hexp 7 + Hexp 11 - (Qblock 1 - Qblock 5 - Qblock 7 + Qblock 11)
        = (Hexp 1 - Qblock 1) - (Hexp 5 - Qblock 5) - (Hexp 7 - Qblock 7) + (Hexp 11 - Qblock 11) by ring]
    rw [hb1, hb5, hb7, hb11]
    abel
  have hlog1 : |Real.log 1 - l 1| ≤ 1/10000 := by simp [l]
  have hlog5 : |Real.log 5 - l 5| ≤ 1/10000 := by rw [show l 5 = ((8047:ℝ)/5000) by norm_num [l]]; exact log5_k7q2
  have hlog7 : |Real.log 7 - l 7| ≤ 1/10000 := by rw [show l 7 = ((19459:ℝ)/10000) by norm_num [l]]; exact log7_k7q2
  have hlog11 : |Real.log 11 - l 11| ≤ 1/10000 := by rw [show l 11 = ((23979:ℝ)/10000) by norm_num [l]]; exact log11_k7q2
  have hlog13 : |Real.log 13 - l 13| ≤ 1/10000 := by rw [show l 13 = ((25649:ℝ)/10000) by norm_num [l]]; exact log13_k7q2
  have hlog17 : |Real.log 17 - l 17| ≤ 1/10000 := by rw [show l 17 = ((7083:ℝ)/2500) by norm_num [l]]; exact log17_k7q2
  have hlog19 : |Real.log 19 - l 19| ≤ 1/10000 := by rw [show l 19 = ((7361:ℝ)/2500) by norm_num [l]]; exact log19_k7q2
  have hlog23 : |Real.log 23 - l 23| ≤ 1/10000 := by rw [show l 23 = ((6271:ℝ)/2000) by norm_num [l]]; exact log23_k7q2
  have hlog25 : |Real.log 25 - l 25| ≤ 1/10000 := by rw [show l 25 = ((32189:ℝ)/10000) by norm_num [l]]; exact log25_k7q2
  have hlog29 : |Real.log 29 - l 29| ≤ 1/10000 := by rw [show l 29 = ((33673:ℝ)/10000) by norm_num [l]]; exact log29_k7q2
  have hlog31 : |Real.log 31 - l 31| ≤ 1/10000 := by rw [show l 31 = ((1717:ℝ)/500) by norm_num [l]]; exact log31_k7q2
  have hlog35 : |Real.log 35 - l 35| ≤ 1/10000 := by rw [show l 35 = ((35553:ℝ)/10000) by norm_num [l]]; exact log35_k7q2
  have hlog37 : |Real.log 37 - l 37| ≤ 1/10000 := by rw [show l 37 = ((36109:ℝ)/10000) by norm_num [l]]; exact log37_k7q2
  have hlog41 : |Real.log 41 - l 41| ≤ 1/10000 := by rw [show l 41 = ((2321:ℝ)/625) by norm_num [l]]; exact log41_k7q2
  have hlog43 : |Real.log 43 - l 43| ≤ 1/10000 := by rw [show l 43 = ((9403:ℝ)/2500) by norm_num [l]]; exact log43_k7q2
  have hlog47 : |Real.log 47 - l 47| ≤ 1/10000 := by rw [show l 47 = ((38501:ℝ)/10000) by norm_num [l]]; exact log47_k7q2
  have hR : ‖h‖ ≤ 9/8 := by rw [hdef]; exact norm_h_le_k7q2 s hs0 hs1 ht0 ht1
  have hsR : ‖s‖ ≤ 3/2 := norm_s_le_k7q2 s hs0 hs1 ht0 ht1
  have hd_m : ∀ m : ℕ, (m = 1 ∨ m = 5 ∨ m = 7 ∨ m = 11 ∨ m = 13 ∨ m = 17 ∨ m = 19 ∨ m = 23 ∨ m = 25 ∨ m = 29 ∨ m = 31 ∨ m = 35 ∨ m = 37 ∨ m = 41 ∨ m = 43 ∨ m = 47) → ‖d m‖ ≤ ‖h‖ * (1/12) := by
    intro m hm
    have hδ : |Real.log m - l m| ≤ 1/10000 := by
      rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · simpa using hlog1
      · simpa using hlog5
      · simpa using hlog7
      · simpa using hlog11
      · simpa using hlog13
      · simpa using hlog17
      · simpa using hlog19
      · simpa using hlog23
      · simpa using hlog25
      · simpa using hlog29
      · simpa using hlog31
      · simpa using hlog35
      · simpa using hlog37
      · simpa using hlog41
      · simpa using hlog43
      · simpa using hlog47
    have hl : |l m| ≤ 3851/1000 := by
      rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num [l]
    have hl4 : |l m| ≤ 4 := by linarith
    have hL : |Real.log m| ≤ 4 := by
      have hd1 := abs_le.mp hδ
      have hl1 := abs_le.mp hl
      rw [abs_le]; constructor <;> linarith [hd1.1, hd1.2, hl1.1, hl1.2]
    dsimp only [d]
    exact exp_taylor14_factor_k7q2 h (Real.log m) (l m) hR hL hl4 hδ
  have hd_1 : ‖d 1‖ ≤ ‖h‖*(1/12) := hd_m 1 (by simp)
  have hd_5 : ‖d 5‖ ≤ ‖h‖*(1/12) := hd_m 5 (by simp)
  have hd_7 : ‖d 7‖ ≤ ‖h‖*(1/12) := hd_m 7 (by simp)
  have hd_11 : ‖d 11‖ ≤ ‖h‖*(1/12) := hd_m 11 (by simp)
  have hd_13 : ‖d 13‖ ≤ ‖h‖*(1/12) := hd_m 13 (by simp)
  have hd_17 : ‖d 17‖ ≤ ‖h‖*(1/12) := hd_m 17 (by simp)
  have hd_19 : ‖d 19‖ ≤ ‖h‖*(1/12) := hd_m 19 (by simp)
  have hd_23 : ‖d 23‖ ≤ ‖h‖*(1/12) := hd_m 23 (by simp)
  have hd_25 : ‖d 25‖ ≤ ‖h‖*(1/12) := hd_m 25 (by simp)
  have hd_29 : ‖d 29‖ ≤ ‖h‖*(1/12) := hd_m 29 (by simp)
  have hd_31 : ‖d 31‖ ≤ ‖h‖*(1/12) := hd_m 31 (by simp)
  have hd_35 : ‖d 35‖ ≤ ‖h‖*(1/12) := hd_m 35 (by simp)
  have hd_37 : ‖d 37‖ ≤ ‖h‖*(1/12) := hd_m 37 (by simp)
  have hd_41 : ‖d 41‖ ≤ ‖h‖*(1/12) := hd_m 41 (by simp)
  have hd_43 : ‖d 43‖ ≤ ‖h‖*(1/12) := hd_m 43 (by simp)
  have hd_47 : ‖d 47‖ ≤ ‖h‖*(1/12) := hd_m 47 (by simp)
  have hD_bound : ‖D 1 - D 5 - D 7 + D 11‖ ≤ 11/50 := by
    have h1 := norm_add_le (D 1 - D 5 - D 7) (D 11)
    have h2 := norm_sub_le (D 1 - D 5) (D 7)
    have h3 := norm_sub_le (D 1) (D 5)
    have hD1 : ‖D 1‖ ≤ 1/8 := by
      have hb : ‖D 1‖ ≤ ‖h‖ * (1/12) * (1/1 + 1/13 + 1/25 + 1/74 + (3/2)/(37^2)) + 1/144 := by
        have n0 : ‖(1/(((1:ℕ):ℂ))) * d 1‖ ≤ ‖h‖*(1/12)*(1/1) := by
          simp only [norm_mul, norm_div, norm_one, Complex.norm_natCast]; norm_num; nlinarith [hd_1, norm_nonneg h]
        have n1 : ‖(1/(((13:ℕ):ℂ))) * d 13‖ ≤ ‖h‖*(1/12)*(1/13) := by
          simp only [norm_mul, norm_div, norm_one, Complex.norm_natCast]; norm_num; nlinarith [hd_13, norm_nonneg h]
        have n2 : ‖(1/(((25:ℕ):ℂ))) * d 25‖ ≤ ‖h‖*(1/12)*(1/25) := by
          simp only [norm_mul, norm_div, norm_one, Complex.norm_natCast]; norm_num; nlinarith [hd_25, norm_nonneg h]
        have nhalf : ‖((1/(((37:ℕ):ℂ))) * d 37) / 2‖ ≤ ‖h‖*(1/12)*(1/74) := by
          simp only [norm_div, norm_mul, norm_one, Complex.norm_natCast, Complex.norm_ofNat]; norm_num; nlinarith [hd_37, norm_nonneg h]
        have hb2 : ‖(1+h) * ((1/((((37:ℕ):ℂ)^2))) * d 37)‖ ≤ ‖h‖*(1/12)*((3/2)/(37^2)) := by
          have hs1 : ‖(1:ℂ)+h‖ = ‖s‖ := by rw [show (1:ℂ)+h = s by rw [hdef]; ring]
          simp only [norm_mul, norm_div, norm_one, norm_pow, Complex.norm_natCast, hs1]; norm_num
          nlinarith [hd_37, hsR, norm_nonneg h, norm_nonneg (d 37)]
        have hpole : ‖(1/12:ℂ) * (d 37 / h)‖ ≤ 1/144 := by
          have hhpos : 0 < ‖h‖ := norm_pos_iff.mpr hne
          have hratio : ‖d 37‖ / ‖h‖ ≤ 1/12 := by rw [div_le_iff₀ hhpos]; nlinarith [hd_37]
          simp only [norm_mul, norm_div, norm_one, Complex.norm_ofNat]
          change (1/12 : ℝ) * (‖d 37‖ / ‖h‖) ≤ 1/144
          calc (1/12 : ℝ) * (‖d 37‖ / ‖h‖) ≤ (1/12) * (1/12) := by nlinarith
            _ = 1/144 := by norm_num
        rw [show D 1 = ((1/(((1:ℕ):ℂ)))*d 1 + (1/(((13:ℕ):ℂ)))*d 13 + (1/(((25:ℕ):ℂ)))*d 25) + ((1/(((37:ℕ):ℂ))) * d 37) / 2 + (1+h) * ((1/((((37:ℕ):ℂ)^2))) * d 37) + (1/12:ℂ) * (d 37 / h) by dsimp only [D]; simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add] <;> ring]
        have t1 := norm_add_le (((1/(((1:ℕ):ℂ)))*d 1 + (1/(((13:ℕ):ℂ)))*d 13 + (1/(((25:ℕ):ℂ)))*d 25) + ((1/(((37:ℕ):ℂ))) * d 37) / 2 + (1+h) * ((1/((((37:ℕ):ℂ)^2))) * d 37)) ((1/12:ℂ) * (d 37 / h))
        have t2 := norm_add_le (((1/(((1:ℕ):ℂ)))*d 1 + (1/(((13:ℕ):ℂ)))*d 13 + (1/(((25:ℕ):ℂ)))*d 25) + ((1/(((37:ℕ):ℂ))) * d 37) / 2) ((1+h) * ((1/((((37:ℕ):ℂ)^2))) * d 37))
        have t3 := norm_add_le ((1/(((1:ℕ):ℂ)))*d 1 + (1/(((13:ℕ):ℂ)))*d 13 + (1/(((25:ℕ):ℂ)))*d 25) (((1/(((37:ℕ):ℂ))) * d 37) / 2)
        have t4 := norm_add_le ((1/(((1:ℕ):ℂ)))*d 1 + (1/(((13:ℕ):ℂ)))*d 13) ((1/(((25:ℕ):ℂ)))*d 25)
        have t5 := norm_add_le ((1/(((1:ℕ):ℂ)))*d 1) ((1/(((13:ℕ):ℂ)))*d 13)
        nlinarith [t1,t2,t3,t4,t5,n0,n1,n2,nhalf,hb2,hpole,norm_nonneg h]
      have hR' := hR
      have hh := norm_nonneg h
      nlinarith [hb, hR', hh]
    have hD5 : ‖D 5‖ ≤ 1/25 := by
      have hb : ‖D 5‖ ≤ ‖h‖ * (1/12) * (1/5 + 1/17 + 1/29 + 1/82 + (3/2)/(41^2)) + 1/144 := by
        have n0 : ‖(1/(((5:ℕ):ℂ))) * d 5‖ ≤ ‖h‖*(1/12)*(1/5) := by
          simp only [norm_mul, norm_div, norm_one, Complex.norm_natCast]; norm_num; nlinarith [hd_5, norm_nonneg h]
        have n1 : ‖(1/(((17:ℕ):ℂ))) * d 17‖ ≤ ‖h‖*(1/12)*(1/17) := by
          simp only [norm_mul, norm_div, norm_one, Complex.norm_natCast]; norm_num; nlinarith [hd_17, norm_nonneg h]
        have n2 : ‖(1/(((29:ℕ):ℂ))) * d 29‖ ≤ ‖h‖*(1/12)*(1/29) := by
          simp only [norm_mul, norm_div, norm_one, Complex.norm_natCast]; norm_num; nlinarith [hd_29, norm_nonneg h]
        have nhalf : ‖((1/(((41:ℕ):ℂ))) * d 41) / 2‖ ≤ ‖h‖*(1/12)*(1/82) := by
          simp only [norm_div, norm_mul, norm_one, Complex.norm_natCast, Complex.norm_ofNat]; norm_num; nlinarith [hd_41, norm_nonneg h]
        have hb2 : ‖(1+h) * ((1/((((41:ℕ):ℂ)^2))) * d 41)‖ ≤ ‖h‖*(1/12)*((3/2)/(41^2)) := by
          have hs1 : ‖(1:ℂ)+h‖ = ‖s‖ := by rw [show (1:ℂ)+h = s by rw [hdef]; ring]
          simp only [norm_mul, norm_div, norm_one, norm_pow, Complex.norm_natCast, hs1]; norm_num
          nlinarith [hd_41, hsR, norm_nonneg h, norm_nonneg (d 41)]
        have hpole : ‖(1/12:ℂ) * (d 41 / h)‖ ≤ 1/144 := by
          have hhpos : 0 < ‖h‖ := norm_pos_iff.mpr hne
          have hratio : ‖d 41‖ / ‖h‖ ≤ 1/12 := by rw [div_le_iff₀ hhpos]; nlinarith [hd_41]
          simp only [norm_mul, norm_div, norm_one, Complex.norm_ofNat]
          change (1/12 : ℝ) * (‖d 41‖ / ‖h‖) ≤ 1/144
          calc (1/12 : ℝ) * (‖d 41‖ / ‖h‖) ≤ (1/12) * (1/12) := by nlinarith
            _ = 1/144 := by norm_num
        rw [show D 5 = ((1/(((5:ℕ):ℂ)))*d 5 + (1/(((17:ℕ):ℂ)))*d 17 + (1/(((29:ℕ):ℂ)))*d 29) + ((1/(((41:ℕ):ℂ))) * d 41) / 2 + (1+h) * ((1/((((41:ℕ):ℂ)^2))) * d 41) + (1/12:ℂ) * (d 41 / h) by dsimp only [D]; simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add] <;> ring]
        have t1 := norm_add_le (((1/(((5:ℕ):ℂ)))*d 5 + (1/(((17:ℕ):ℂ)))*d 17 + (1/(((29:ℕ):ℂ)))*d 29) + ((1/(((41:ℕ):ℂ))) * d 41) / 2 + (1+h) * ((1/((((41:ℕ):ℂ)^2))) * d 41)) ((1/12:ℂ) * (d 41 / h))
        have t2 := norm_add_le (((1/(((5:ℕ):ℂ)))*d 5 + (1/(((17:ℕ):ℂ)))*d 17 + (1/(((29:ℕ):ℂ)))*d 29) + ((1/(((41:ℕ):ℂ))) * d 41) / 2) ((1+h) * ((1/((((41:ℕ):ℂ)^2))) * d 41))
        have t3 := norm_add_le ((1/(((5:ℕ):ℂ)))*d 5 + (1/(((17:ℕ):ℂ)))*d 17 + (1/(((29:ℕ):ℂ)))*d 29) (((1/(((41:ℕ):ℂ))) * d 41) / 2)
        have t4 := norm_add_le ((1/(((5:ℕ):ℂ)))*d 5 + (1/(((17:ℕ):ℂ)))*d 17) ((1/(((29:ℕ):ℂ)))*d 29)
        have t5 := norm_add_le ((1/(((5:ℕ):ℂ)))*d 5) ((1/(((17:ℕ):ℂ)))*d 17)
        nlinarith [t1,t2,t3,t4,t5,n0,n1,n2,nhalf,hb2,hpole,norm_nonneg h]
      have hR' := hR
      have hh := norm_nonneg h
      nlinarith [hb, hR', hh]
    have hD7 : ‖D 7‖ ≤ 3/100 := by
      have hb : ‖D 7‖ ≤ ‖h‖ * (1/12) * (1/7 + 1/19 + 1/31 + 1/86 + (3/2)/(43^2)) + 1/144 := by
        have n0 : ‖(1/(((7:ℕ):ℂ))) * d 7‖ ≤ ‖h‖*(1/12)*(1/7) := by
          simp only [norm_mul, norm_div, norm_one, Complex.norm_natCast]; norm_num; nlinarith [hd_7, norm_nonneg h]
        have n1 : ‖(1/(((19:ℕ):ℂ))) * d 19‖ ≤ ‖h‖*(1/12)*(1/19) := by
          simp only [norm_mul, norm_div, norm_one, Complex.norm_natCast]; norm_num; nlinarith [hd_19, norm_nonneg h]
        have n2 : ‖(1/(((31:ℕ):ℂ))) * d 31‖ ≤ ‖h‖*(1/12)*(1/31) := by
          simp only [norm_mul, norm_div, norm_one, Complex.norm_natCast]; norm_num; nlinarith [hd_31, norm_nonneg h]
        have nhalf : ‖((1/(((43:ℕ):ℂ))) * d 43) / 2‖ ≤ ‖h‖*(1/12)*(1/86) := by
          simp only [norm_div, norm_mul, norm_one, Complex.norm_natCast, Complex.norm_ofNat]; norm_num; nlinarith [hd_43, norm_nonneg h]
        have hb2 : ‖(1+h) * ((1/((((43:ℕ):ℂ)^2))) * d 43)‖ ≤ ‖h‖*(1/12)*((3/2)/(43^2)) := by
          have hs1 : ‖(1:ℂ)+h‖ = ‖s‖ := by rw [show (1:ℂ)+h = s by rw [hdef]; ring]
          simp only [norm_mul, norm_div, norm_one, norm_pow, Complex.norm_natCast, hs1]; norm_num
          nlinarith [hd_43, hsR, norm_nonneg h, norm_nonneg (d 43)]
        have hpole : ‖(1/12:ℂ) * (d 43 / h)‖ ≤ 1/144 := by
          have hhpos : 0 < ‖h‖ := norm_pos_iff.mpr hne
          have hratio : ‖d 43‖ / ‖h‖ ≤ 1/12 := by rw [div_le_iff₀ hhpos]; nlinarith [hd_43]
          simp only [norm_mul, norm_div, norm_one, Complex.norm_ofNat]
          change (1/12 : ℝ) * (‖d 43‖ / ‖h‖) ≤ 1/144
          calc (1/12 : ℝ) * (‖d 43‖ / ‖h‖) ≤ (1/12) * (1/12) := by nlinarith
            _ = 1/144 := by norm_num
        rw [show D 7 = ((1/(((7:ℕ):ℂ)))*d 7 + (1/(((19:ℕ):ℂ)))*d 19 + (1/(((31:ℕ):ℂ)))*d 31) + ((1/(((43:ℕ):ℂ))) * d 43) / 2 + (1+h) * ((1/((((43:ℕ):ℂ)^2))) * d 43) + (1/12:ℂ) * (d 43 / h) by dsimp only [D]; simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add] <;> ring]
        have t1 := norm_add_le (((1/(((7:ℕ):ℂ)))*d 7 + (1/(((19:ℕ):ℂ)))*d 19 + (1/(((31:ℕ):ℂ)))*d 31) + ((1/(((43:ℕ):ℂ))) * d 43) / 2 + (1+h) * ((1/((((43:ℕ):ℂ)^2))) * d 43)) ((1/12:ℂ) * (d 43 / h))
        have t2 := norm_add_le (((1/(((7:ℕ):ℂ)))*d 7 + (1/(((19:ℕ):ℂ)))*d 19 + (1/(((31:ℕ):ℂ)))*d 31) + ((1/(((43:ℕ):ℂ))) * d 43) / 2) ((1+h) * ((1/((((43:ℕ):ℂ)^2))) * d 43))
        have t3 := norm_add_le ((1/(((7:ℕ):ℂ)))*d 7 + (1/(((19:ℕ):ℂ)))*d 19 + (1/(((31:ℕ):ℂ)))*d 31) (((1/(((43:ℕ):ℂ))) * d 43) / 2)
        have t4 := norm_add_le ((1/(((7:ℕ):ℂ)))*d 7 + (1/(((19:ℕ):ℂ)))*d 19) ((1/(((31:ℕ):ℂ)))*d 31)
        have t5 := norm_add_le ((1/(((7:ℕ):ℂ)))*d 7) ((1/(((19:ℕ):ℂ)))*d 19)
        nlinarith [t1,t2,t3,t4,t5,n0,n1,n2,nhalf,hb2,hpole,norm_nonneg h]
      have hR' := hR
      have hh := norm_nonneg h
      nlinarith [hb, hR', hh]
    have hD11 : ‖D 11‖ ≤ 1/40 := by
      have hb : ‖D 11‖ ≤ ‖h‖ * (1/12) * (1/11 + 1/23 + 1/35 + 1/94 + (3/2)/(47^2)) + 1/144 := by
        have n0 : ‖(1/(((11:ℕ):ℂ))) * d 11‖ ≤ ‖h‖*(1/12)*(1/11) := by
          simp only [norm_mul, norm_div, norm_one, Complex.norm_natCast]; norm_num; nlinarith [hd_11, norm_nonneg h]
        have n1 : ‖(1/(((23:ℕ):ℂ))) * d 23‖ ≤ ‖h‖*(1/12)*(1/23) := by
          simp only [norm_mul, norm_div, norm_one, Complex.norm_natCast]; norm_num; nlinarith [hd_23, norm_nonneg h]
        have n2 : ‖(1/(((35:ℕ):ℂ))) * d 35‖ ≤ ‖h‖*(1/12)*(1/35) := by
          simp only [norm_mul, norm_div, norm_one, Complex.norm_natCast]; norm_num; nlinarith [hd_35, norm_nonneg h]
        have nhalf : ‖((1/(((47:ℕ):ℂ))) * d 47) / 2‖ ≤ ‖h‖*(1/12)*(1/94) := by
          simp only [norm_div, norm_mul, norm_one, Complex.norm_natCast, Complex.norm_ofNat]; norm_num; nlinarith [hd_47, norm_nonneg h]
        have hb2 : ‖(1+h) * ((1/((((47:ℕ):ℂ)^2))) * d 47)‖ ≤ ‖h‖*(1/12)*((3/2)/(47^2)) := by
          have hs1 : ‖(1:ℂ)+h‖ = ‖s‖ := by rw [show (1:ℂ)+h = s by rw [hdef]; ring]
          simp only [norm_mul, norm_div, norm_one, norm_pow, Complex.norm_natCast, hs1]; norm_num
          nlinarith [hd_47, hsR, norm_nonneg h, norm_nonneg (d 47)]
        have hpole : ‖(1/12:ℂ) * (d 47 / h)‖ ≤ 1/144 := by
          have hhpos : 0 < ‖h‖ := norm_pos_iff.mpr hne
          have hratio : ‖d 47‖ / ‖h‖ ≤ 1/12 := by rw [div_le_iff₀ hhpos]; nlinarith [hd_47]
          simp only [norm_mul, norm_div, norm_one, Complex.norm_ofNat]
          change (1/12 : ℝ) * (‖d 47‖ / ‖h‖) ≤ 1/144
          calc (1/12 : ℝ) * (‖d 47‖ / ‖h‖) ≤ (1/12) * (1/12) := by nlinarith
            _ = 1/144 := by norm_num
        rw [show D 11 = ((1/(((11:ℕ):ℂ)))*d 11 + (1/(((23:ℕ):ℂ)))*d 23 + (1/(((35:ℕ):ℂ)))*d 35) + ((1/(((47:ℕ):ℂ))) * d 47) / 2 + (1+h) * ((1/((((47:ℕ):ℂ)^2))) * d 47) + (1/12:ℂ) * (d 47 / h) by dsimp only [D]; simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add] <;> ring]
        have t1 := norm_add_le (((1/(((11:ℕ):ℂ)))*d 11 + (1/(((23:ℕ):ℂ)))*d 23 + (1/(((35:ℕ):ℂ)))*d 35) + ((1/(((47:ℕ):ℂ))) * d 47) / 2 + (1+h) * ((1/((((47:ℕ):ℂ)^2))) * d 47)) ((1/12:ℂ) * (d 47 / h))
        have t2 := norm_add_le (((1/(((11:ℕ):ℂ)))*d 11 + (1/(((23:ℕ):ℂ)))*d 23 + (1/(((35:ℕ):ℂ)))*d 35) + ((1/(((47:ℕ):ℂ))) * d 47) / 2) ((1+h) * ((1/((((47:ℕ):ℂ)^2))) * d 47))
        have t3 := norm_add_le ((1/(((11:ℕ):ℂ)))*d 11 + (1/(((23:ℕ):ℂ)))*d 23 + (1/(((35:ℕ):ℂ)))*d 35) (((1/(((47:ℕ):ℂ))) * d 47) / 2)
        have t4 := norm_add_le ((1/(((11:ℕ):ℂ)))*d 11 + (1/(((23:ℕ):ℂ)))*d 23) ((1/(((35:ℕ):ℂ)))*d 35)
        have t5 := norm_add_le ((1/(((11:ℕ):ℂ)))*d 11) ((1/(((23:ℕ):ℂ)))*d 23)
        nlinarith [t1,t2,t3,t4,t5,n0,n1,n2,nhalf,hb2,hpole,norm_nonneg h]
      have hR' := hR
      have hh := norm_nonneg h
      nlinarith [hb, hR', hh]
    linarith
  have hQ0sq : (((84:ℝ)/100))^2 ≤ ‖a 0‖^2 := by
    dsimp only [a]
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
    norm_num
  have hQ0 : (((84:ℝ)/100)) ≤ ‖a 0‖ := by
    exact (sq_le_sq₀ (by norm_num) (norm_nonneg (a 0))).mp hQ0sq
  have hka1 : ‖a 1‖ ≤ ((371409:ℝ)/1000000) := by
      have hsq : ‖a 1‖^2 ≤ (((371409:ℝ)/1000000))^2 := by
        rw [Complex.sq_norm, Complex.normSq_apply]
        dsimp only [a]
        simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
        norm_num
      exact (sq_le_sq₀ (norm_nonneg _) (by norm_num)).mp hsq
  have hka2 : ‖a 2‖ ≤ ((270017:ℝ)/1000000) := by
      have hsq : ‖a 2‖^2 ≤ (((270017:ℝ)/1000000))^2 := by
        rw [Complex.sq_norm, Complex.normSq_apply]
        dsimp only [a]
        simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
        norm_num
      exact (sq_le_sq₀ (norm_nonneg _) (by norm_num)).mp hsq
  have hka3 : ‖a 3‖ ≤ ((24173:ℝ)/200000) := by
      have hsq : ‖a 3‖^2 ≤ (((24173:ℝ)/200000))^2 := by
        rw [Complex.sq_norm, Complex.normSq_apply]
        dsimp only [a]
        simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
        norm_num
      exact (sq_le_sq₀ (norm_nonneg _) (by norm_num)).mp hsq
  have hka4 : ‖a 4‖ ≤ ((17821:ℝ)/500000) := by
      have hsq : ‖a 4‖^2 ≤ (((17821:ℝ)/500000))^2 := by
        rw [Complex.sq_norm, Complex.normSq_apply]
        dsimp only [a]
        simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
        norm_num
      exact (sq_le_sq₀ (norm_nonneg _) (by norm_num)).mp hsq
  have hka5 : ‖a 5‖ ≤ ((7933:ℝ)/1000000) := by
      have hsq : ‖a 5‖^2 ≤ (((7933:ℝ)/1000000))^2 := by
        rw [Complex.sq_norm, Complex.normSq_apply]
        dsimp only [a]
        simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
        norm_num
      exact (sq_le_sq₀ (norm_nonneg _) (by norm_num)).mp hsq
  have hka6 : ‖a 6‖ ≤ ((1459:ℝ)/500000) := by
      have hsq : ‖a 6‖^2 ≤ (((1459:ℝ)/500000))^2 := by
        rw [Complex.sq_norm, Complex.normSq_apply]
        dsimp only [a]
        simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
        norm_num
      exact (sq_le_sq₀ (norm_nonneg _) (by norm_num)).mp hsq
  have hka7 : ‖a 7‖ ≤ ((313:ℝ)/250000) := by
      have hsq : ‖a 7‖^2 ≤ (((313:ℝ)/250000))^2 := by
        rw [Complex.sq_norm, Complex.normSq_apply]
        dsimp only [a]
        simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
        norm_num
      exact (sq_le_sq₀ (norm_nonneg _) (by norm_num)).mp hsq
  have hka8 : ‖a 8‖ ≤ ((11:ℝ)/12500) := by
      have hsq : ‖a 8‖^2 ≤ (((11:ℝ)/12500))^2 := by
        rw [Complex.sq_norm, Complex.normSq_apply]
        dsimp only [a]
        simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
        norm_num
      exact (sq_le_sq₀ (norm_nonneg _) (by norm_num)).mp hsq
  have hka9 : ‖a 9‖ ≤ ((313:ℝ)/500000) := by
      have hsq : ‖a 9‖^2 ≤ (((313:ℝ)/500000))^2 := by
        rw [Complex.sq_norm, Complex.normSq_apply]
        dsimp only [a]
        simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
        norm_num
      exact (sq_le_sq₀ (norm_nonneg _) (by norm_num)).mp hsq
  have hka10 : ‖a 10‖ ≤ ((109:ℝ)/250000) := by
      have hsq : ‖a 10‖^2 ≤ (((109:ℝ)/250000))^2 := by
        rw [Complex.sq_norm, Complex.normSq_apply]
        dsimp only [a]
        simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
        norm_num
      exact (sq_le_sq₀ (norm_nonneg _) (by norm_num)).mp hsq
  have hka11 : ‖a 11‖ ≤ ((241:ℝ)/1000000) := by
      have hsq : ‖a 11‖^2 ≤ (((241:ℝ)/1000000))^2 := by
        rw [Complex.sq_norm, Complex.normSq_apply]
        dsimp only [a]
        simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
        norm_num
      exact (sq_le_sq₀ (norm_nonneg _) (by norm_num)).mp hsq
  have hka12 : ‖a 12‖ ≤ ((81:ℝ)/1000000) := by
      have hsq : ‖a 12‖^2 ≤ (((81:ℝ)/1000000))^2 := by
        rw [Complex.sq_norm, Complex.normSq_apply]
        dsimp only [a]
        simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
        norm_num
      exact (sq_le_sq₀ (norm_nonneg _) (by norm_num)).mp hsq
  have hka13 : ‖a 13‖ ≤ ((13:ℝ)/1000000) := by
      have hsq : ‖a 13‖^2 ≤ (((13:ℝ)/1000000))^2 := by
        rw [Complex.sq_norm, Complex.normSq_apply]
        dsimp only [a]
        simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
        norm_num
      exact (sq_le_sq₀ (norm_nonneg _) (by norm_num)).mp hsq
  have hka14 : ‖a 14‖ ≤ ((1:ℝ)/1000000) := by
      have hsq : ‖a 14‖^2 ≤ (((1:ℝ)/1000000))^2 := by
        rw [Complex.sq_norm, Complex.normSq_apply]
        dsimp only [a]
        simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
        norm_num
      exact (sq_le_sq₀ (norm_nonneg _) (by norm_num)).mp hsq
  have t1 : ‖a 1‖ * (((71:ℝ)/100))^1 ≤ ((371409:ℝ)/1000000) * (((71:ℝ)/100))^1 := mul_le_mul_of_nonneg_right hka1 (by positivity)
  have t2 : ‖a 2‖ * (((71:ℝ)/100))^2 ≤ ((270017:ℝ)/1000000) * (((71:ℝ)/100))^2 := mul_le_mul_of_nonneg_right hka2 (by positivity)
  have t3 : ‖a 3‖ * (((71:ℝ)/100))^3 ≤ ((24173:ℝ)/200000) * (((71:ℝ)/100))^3 := mul_le_mul_of_nonneg_right hka3 (by positivity)
  have t4 : ‖a 4‖ * (((71:ℝ)/100))^4 ≤ ((17821:ℝ)/500000) * (((71:ℝ)/100))^4 := mul_le_mul_of_nonneg_right hka4 (by positivity)
  have t5 : ‖a 5‖ * (((71:ℝ)/100))^5 ≤ ((7933:ℝ)/1000000) * (((71:ℝ)/100))^5 := mul_le_mul_of_nonneg_right hka5 (by positivity)
  have t6 : ‖a 6‖ * (((71:ℝ)/100))^6 ≤ ((1459:ℝ)/500000) * (((71:ℝ)/100))^6 := mul_le_mul_of_nonneg_right hka6 (by positivity)
  have t7 : ‖a 7‖ * (((71:ℝ)/100))^7 ≤ ((313:ℝ)/250000) * (((71:ℝ)/100))^7 := mul_le_mul_of_nonneg_right hka7 (by positivity)
  have t8 : ‖a 8‖ * (((71:ℝ)/100))^8 ≤ ((11:ℝ)/12500) * (((71:ℝ)/100))^8 := mul_le_mul_of_nonneg_right hka8 (by positivity)
  have t9 : ‖a 9‖ * (((71:ℝ)/100))^9 ≤ ((313:ℝ)/500000) * (((71:ℝ)/100))^9 := mul_le_mul_of_nonneg_right hka9 (by positivity)
  have t10 : ‖a 10‖ * (((71:ℝ)/100))^10 ≤ ((109:ℝ)/250000) * (((71:ℝ)/100))^10 := mul_le_mul_of_nonneg_right hka10 (by positivity)
  have t11 : ‖a 11‖ * (((71:ℝ)/100))^11 ≤ ((241:ℝ)/1000000) * (((71:ℝ)/100))^11 := mul_le_mul_of_nonneg_right hka11 (by positivity)
  have t12 : ‖a 12‖ * (((71:ℝ)/100))^12 ≤ ((81:ℝ)/1000000) * (((71:ℝ)/100))^12 := mul_le_mul_of_nonneg_right hka12 (by positivity)
  have t13 : ‖a 13‖ * (((71:ℝ)/100))^13 ≤ ((13:ℝ)/1000000) * (((71:ℝ)/100))^13 := mul_le_mul_of_nonneg_right hka13 (by positivity)
  have t14 : ‖a 14‖ * (((71:ℝ)/100))^14 ≤ ((1:ℝ)/1000000) * (((71:ℝ)/100))^14 := mul_le_mul_of_nonneg_right hka14 (by positivity)
  have hV : (∑ k ∈ Finset.range 14, ‖a (k+1)‖ * (((71:ℝ)/100))^(k+1)) ≤ 1/2 := by
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
    have hconst : (((371409:ℝ)/1000000) * (((71:ℝ)/100))^1 + ((270017:ℝ)/1000000) * (((71:ℝ)/100))^2 + ((24173:ℝ)/200000) * (((71:ℝ)/100))^3 + ((17821:ℝ)/500000) * (((71:ℝ)/100))^4 + ((7933:ℝ)/1000000) * (((71:ℝ)/100))^5 + ((1459:ℝ)/500000) * (((71:ℝ)/100))^6 + ((313:ℝ)/250000) * (((71:ℝ)/100))^7 + ((11:ℝ)/12500) * (((71:ℝ)/100))^8 + ((313:ℝ)/500000) * (((71:ℝ)/100))^9 + ((109:ℝ)/250000) * (((71:ℝ)/100))^10 + ((241:ℝ)/1000000) * (((71:ℝ)/100))^11 + ((81:ℝ)/1000000) * (((71:ℝ)/100))^12 + ((13:ℝ)/1000000) * (((71:ℝ)/100))^13 + ((1:ℝ)/1000000) * (((71:ℝ)/100))^14) ≤ (1/2:ℝ) := by norm_num
    linarith [t1, t2, t3, t4, t5, t6, t7, t8, t9, t10, t11, t12, t13, t14, hconst]
  have hz : ‖z‖ ≤ (71:ℝ)/100 := by
    dsimp only [z]
    have h1 : (-1/2 : ℝ) ≤ h.re := by rw [hdef]; simp [Complex.sub_re]; linarith
    have h2 : h.re ≤ 0 := by rw [hdef]; simp [Complex.sub_re]; linarith
    have h3 : 0 < h.im := by rw [hdef]; simpa using ht0
    have h4 : h.im ≤ 1 := by rw [hdef]; simpa using ht1
    have hsq : ‖h - (((1/2:ℝ):ℂ)*I)‖^2 ≤ ((71:ℝ)/100)^2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]
      simp only [Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.mul_re, Complex.mul_im, Complex.one_re, Complex.one_im]
      norm_num
      nlinarith [h1, h2, h3, h4]
    exact (sq_le_sq₀ (norm_nonneg _) (by norm_num)).mp hsq
  have hRbound : ‖∑ k ∈ Finset.range 14, a (k+1) * z^(k+1)‖ ≤ 1/2 := by
    refine (norm_sum_le _ _).trans ?_
    have hstep : ∀ k ∈ Finset.range 14, ‖a (k+1) * z^(k+1)‖ ≤ ‖a (k+1)‖ * ((71:ℝ)/100)^(k+1) := by
      intro k hk
      rw [norm_mul, norm_pow]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg z) hz (k+1)) (norm_nonneg _)
    refine (Finset.sum_le_sum hstep).trans hV
  have hQz_eq : Qz = a 0 + ∑ k ∈ Finset.range 14, a (k+1) * z^(k+1) := rfl
  have hQz_low : (((84:ℝ)/100)) - 1/2 ≤ ‖Qz‖ := by
    have hR := hRbound; have hQ := hQ0; rw [hQz_eq]
    have htri : ‖a 0‖ ≤ ‖a 0 + ∑ k ∈ Finset.range 14, a (k+1) * z^(k+1)‖ + ‖∑ k ∈ Finset.range 14, a (k+1) * z^(k+1)‖ := by
      have := norm_sub_le (a 0 + ∑ k ∈ Finset.range 14, a (k+1) * z^(k+1)) (∑ k ∈ Finset.range 14, a (k+1) * z^(k+1))
      simpa using this
    linarith
  have hEdiff_bound : ‖Eorig - Qsum‖ ≤ 11/50 := by
    have hE := hEdiff; have hD := hD_bound
    have : ‖Eorig - Qsum‖ = ‖D 1 - D 5 - D 7 + D 11‖ := by rw [hE]
    rw [this]; exact hD
  have hE_low : (1:ℝ)/20 ≤ ‖Eorig‖ := by
    have hQ := hQz_low; have hD := hEdiff_bound
    have hEq : ‖Qsum‖ = ‖Qz‖ := by rw [hQeq]
    have htri : ‖Qz‖ ≤ ‖Eorig‖ + ‖Eorig - Qsum‖ := by
      have hsub : Eorig - (Eorig - Qsum) = Qsum := by ring
      have := norm_sub_le Eorig (Eorig - Qsum)
      rw [hsub, hEq] at this; exact this
    linarith
  have hLHS : ‖s‖ * ‖s + 1‖ / 12 * (12 : ℝ) ^ (-s.re) *
        (∑ a ∈ (Finset.Icc (1:ℕ) 12 : Finset ℕ), ‖χ a‖ * ((3 : ℝ) + (a : ℝ) / 12) ^ (-s.re - 1)) / (s.re + 1)
        ≤ (2982271:ℝ)/80000000 := by
    have hsR := norm_s_le_k7q2 s hs0 hs1 ht0 ht1
    have hs1R := norm_s_add_one_le_k7q2 s hs0 hs1 ht0 ht1
    have hqpow : (12:ℝ)^(-s.re) ≤ (2887:ℝ)/10000 := by
      have hle : (12:ℝ)^(-s.re) ≤ (12:ℝ)^(-(1/2:ℝ)) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 12) (by linarith)
      refine hle.trans ?_
      exact rpow_neg_half_le_k7q2 12 (2887/10000) (by norm_num) (by norm_num) (by norm_num)
    have hsumχ : (∑ a ∈ (Finset.Icc (1:ℕ) 12 : Finset ℕ), ‖χ a‖ * ((3:ℝ) + (a:ℝ)/12) ^ (-s.re - 1))
        = ((3:ℝ) + (1:ℝ)/12)^(-s.re-1) + ((3:ℝ)+(5:ℝ)/12)^(-s.re-1)
          + ((3:ℝ)+(7:ℝ)/12)^(-s.re-1) + ((3:ℝ)+(11:ℝ)/12)^(-s.re-1) := by
      rw [sum_Icc_12_k7q2]
      simp only [h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12, norm_one, norm_zero, norm_neg, one_mul, zero_mul, add_zero, zero_add] <;> ring
    rw [hsumχ]
    have hbase1 : ((3:ℝ)+(1:ℝ)/12)^(-s.re-1) ≤ (231:ℝ)/1250 := by
      have hbase : (3:ℝ)+(1:ℝ)/12 = (37:ℝ)/12 := by norm_num
      rw [hbase]
      have hle := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ (37:ℝ)/12) (by linarith : -s.re - 1 ≤ -(3/2:ℝ))
      refine hle.trans ?_
      exact rpow_neg_three_half_le_k7q2 ((37:ℝ)/12) (231/1250) (by norm_num) (by norm_num) (by norm_num)
    have hbase5 : ((3:ℝ)+(5:ℝ)/12)^(-s.re-1) ≤ (99:ℝ)/625 := by
      have hbase : (3:ℝ)+(5:ℝ)/12 = (41:ℝ)/12 := by norm_num
      rw [hbase]
      have hle := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ (41:ℝ)/12) (by linarith : -s.re - 1 ≤ -(3/2:ℝ))
      refine hle.trans ?_
      exact rpow_neg_three_half_le_k7q2 ((41:ℝ)/12) (99/625) (by norm_num) (by norm_num) (by norm_num)
    have hbase7 : ((3:ℝ)+(7:ℝ)/12)^(-s.re-1) ≤ (59:ℝ)/400 := by
      have hbase : (3:ℝ)+(7:ℝ)/12 = (43:ℝ)/12 := by norm_num
      rw [hbase]
      have hle := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ (43:ℝ)/12) (by linarith : -s.re - 1 ≤ -(3/2:ℝ))
      refine hle.trans ?_
      exact rpow_neg_three_half_le_k7q2 ((43:ℝ)/12) (59/400) (by norm_num) (by norm_num) (by norm_num)
    have hbase11 : ((3:ℝ)+(11:ℝ)/12)^(-s.re-1) ≤ (1291:ℝ)/10000 := by
      have hbase : (3:ℝ)+(11:ℝ)/12 = (47:ℝ)/12 := by norm_num
      rw [hbase]
      have hle := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ (47:ℝ)/12) (by linarith : -s.re - 1 ≤ -(3/2:ℝ))
      refine hle.trans ?_
      exact rpow_neg_three_half_le_k7q2 ((47:ℝ)/12) (1291/10000) (by norm_num) (by norm_num) (by norm_num)
    have hsum_le : ((3:ℝ)+(1:ℝ)/12)^(-s.re-1) + ((3:ℝ)+(5:ℝ)/12)^(-s.re-1)
          + ((3:ℝ)+(7:ℝ)/12)^(-s.re-1) + ((3:ℝ)+(11:ℝ)/12)^(-s.re-1) ≤ (231:ℝ)/1250 + 99/625 + 59/400 + 1291/10000 := by linarith
    have hfac : ‖s‖ * ‖s+1‖ / 12 / (s.re+1) ≤ 5/24 := by
      have hden : 0 < s.re + 1 := by linarith
      have hnum : ‖s‖ * ‖s+1‖ ≤ (3/2)*(5/2) := mul_le_mul hsR hs1R (norm_nonneg _) (by norm_num)
      have hrew : ‖s‖ * ‖s+1‖ / 12 / (s.re+1) = (‖s‖*‖s+1‖)/(12*(s.re+1)) := by rw [div_div]
      rw [hrew]
      have hbound : (‖s‖*‖s+1‖)/(12*(s.re+1)) ≤ ((3/2)*(5/2))/(12*(3/2)) := by
        apply div_le_div₀ (by norm_num) hnum (by positivity)
        have : (3:ℝ)/2 ≤ s.re+1 := by linarith
        nlinarith
      have heq : ((3/2)*(5/2))/(12*(3/2)) = (5:ℝ)/24 := by norm_num
      linarith
    have hsum_nn : 0 ≤ ((3:ℝ)+(1:ℝ)/12)^(-s.re-1) + ((3:ℝ)+(5:ℝ)/12)^(-s.re-1)
          + ((3:ℝ)+(7:ℝ)/12)^(-s.re-1) + ((3:ℝ)+(11:ℝ)/12)^(-s.re-1) := by positivity
    have hmain : ‖s‖ * ‖s + 1‖ / 12 * (12 : ℝ) ^ (-s.re) *
        (((3:ℝ)+(1:ℝ)/12)^(-s.re-1) + ((3:ℝ)+(5:ℝ)/12)^(-s.re-1)
          + ((3:ℝ)+(7:ℝ)/12)^(-s.re-1) + ((3:ℝ)+(11:ℝ)/12)^(-s.re-1)) / (s.re+1)
        ≤ (5/24) * ((2887:ℝ)/10000) * ((231:ℝ)/1250 + 99/625 + 59/400 + 1291/10000) := by
      have hq := hqpow; have hfac2 := hfac
      have hfacq : ‖s‖ * ‖s+1‖ / 12 / (s.re+1) * (12:ℝ)^(-s.re) ≤ (5/24)*((2887:ℝ)/10000) := by
        exact mul_le_mul hfac2 hq (by positivity) (by norm_num)
      have hrew : ‖s‖ * ‖s + 1‖ / 12 * (12 : ℝ) ^ (-s.re) *
          (((3:ℝ)+(1:ℝ)/12)^(-s.re-1) + ((3:ℝ)+(5:ℝ)/12)^(-s.re-1)
            + ((3:ℝ)+(7:ℝ)/12)^(-s.re-1) + ((3:ℝ)+(11:ℝ)/12)^(-s.re-1)) / (s.re+1)
          = (‖s‖ * ‖s+1‖ / 12 / (s.re+1) * (12:ℝ)^(-s.re)) *
            (((3:ℝ)+(1:ℝ)/12)^(-s.re-1) + ((3:ℝ)+(5:ℝ)/12)^(-s.re-1)
              + ((3:ℝ)+(7:ℝ)/12)^(-s.re-1) + ((3:ℝ)+(11:ℝ)/12)^(-s.re-1)) := by ring
      rw [hrew]
      exact mul_le_mul hfacq hsum_le hsum_nn (by norm_num)
    exact hmain.trans (by norm_num)
  have hE := hE_low
  linarith

/-- Tagged helper wrapper for `EM_main_beats_level_twelve`, proved in the helper module. -/
theorem EM_main_beats_level_twelve_proved_k7q2 {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (hχ : χ.IsPrimitive) (hq : q = 12) :
    ∀ s : ℂ, 1 / 2 ≤ s.re → s.re < 1 → 0 < s.im → s.im ≤ 1 →
      ‖s‖ * ‖s + 1‖ / 12 * (q : ℝ) ^ (-s.re) *
        (∑ a ∈ Finset.Icc 1 q, ‖χ a‖ * ((3 : ℝ) + (a : ℝ) / q) ^ (-s.re - 1)) / (s.re + 1) <
      ‖(q : ℂ) ^ (-s) * ∑ a ∈ Finset.Icc 1 q, χ a *
        ((∑ n ∈ Finset.range 3, ((n : ℂ) + (a : ℂ) / q) ^ (-s)) +
          ((3 : ℂ) + (a : ℂ) / q) ^ (1 - s) / (s - 1) + ((3 : ℂ) + (a : ℂ) / q) ^ (-s) / 2 +
          s * ((3 : ℂ) + (a : ℂ) / q) ^ (-s - 1) / 12)‖ := by
  subst q
  exact EM_main_beats_level_twelve_fixed_k7q2 χ hχ
end LeanLab.HelfgottMajor.Feed1127LowZeroEMHalf
