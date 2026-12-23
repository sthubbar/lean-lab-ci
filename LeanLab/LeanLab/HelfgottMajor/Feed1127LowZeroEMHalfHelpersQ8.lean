import Mathlib.NumberTheory.LSeries.DirichletContinuation
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Calculus.Deriv.Star
import Mathlib.Analysis.Complex.ExponentialBounds

namespace LeanLab.HelfgottMajor.Feed1127LowZeroEMHalf
open Complex
open MeasureTheory Set Filter Topology HurwitzZeta

private lemma nat_cpow_neg_eq_z8m4 (m : ℕ) (hm : 0 < m) (s : ℂ) :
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

private lemma nat_cpow_neg_sub_one_eq_z8m4 (m : ℕ) (hm : 0 < m) (s : ℂ) :
    ((m:ℂ) ^ (-s-1)) = ((1/((m:ℝ)^2) : ℝ) : ℂ) * Complex.exp (-(s - 1) * ((Real.log m : ℝ):ℂ)) := by
  have hmc : (m:ℂ) ≠ 0 := by exact_mod_cast hm.ne'
  rw [show (-s-1 : ℂ) = (-s) + (-1) by ring, Complex.cpow_add _ _ hmc, Complex.cpow_neg_one]
  rw [nat_cpow_neg_eq_z8m4 m hm s]
  have hinv : ((m:ℂ)⁻¹) = ((1/(m:ℝ) : ℝ) : ℂ) := by
    have : (m:ℂ) = ((m:ℝ):ℂ) := by push_cast; ring
    rw [this, ← Complex.ofReal_inv]; norm_num
  rw [hinv]
  have hcoef : ((1/(m:ℝ) : ℝ) : ℂ) * ((1/(m:ℝ) : ℝ) : ℂ) = ((1/((m:ℝ)^2) : ℝ) : ℂ) := by
    push_cast; ring
  calc (((1/(m:ℝ) : ℝ) : ℂ) * Complex.exp (-(s - 1) * ((Real.log m : ℝ):ℂ))) * ((1/(m:ℝ) : ℝ) : ℂ)
      = (((1/(m:ℝ) : ℝ) : ℂ) * ((1/(m:ℝ) : ℝ) : ℂ)) * Complex.exp (-(s - 1) * ((Real.log m : ℝ):ℂ)) := by ring
    _ = (((1/((m:ℝ)^2) : ℝ) : ℂ)) * Complex.exp (-(s - 1) * ((Real.log m : ℝ):ℂ)) := by rw [hcoef]

private lemma nat_cpow_one_sub_eq_z8m4 (m : ℕ) (hm : 0 < m) (s : ℂ) :
    ((m:ℂ) ^ (1-s)) = Complex.exp (-(s - 1) * ((Real.log m : ℝ):ℂ)) := by
  have hmc : (m:ℂ) ≠ 0 := by exact_mod_cast hm.ne'
  have hmd : ((m:ℂ)) = ((m:ℝ):ℂ) := by push_cast; ring
  rw [show (1:ℂ) - s = 1 + (-s) by ring, Complex.cpow_add _ _ hmc, Complex.cpow_one]
  rw [nat_cpow_neg_eq_z8m4 m hm s]
  have hmul : ((m:ℂ)) * ((1/(m:ℝ) : ℝ) : ℂ) = 1 := by
    rw [hmd]; push_cast; field_simp
  rw [← mul_assoc, hmul, one_mul]

private lemma cpow_one_sub_eq_z8m4 (A : ℝ) (hA : 0 < A) (s : ℂ) :
    ((A:ℝ):ℂ)^(1-s) = ((A:ℝ):ℂ) * ((A:ℝ):ℂ)^(-s) := by
  have hne : (((A:ℝ)):ℂ) ≠ 0 := by exact_mod_cast hA.ne'
  rw [show (1:ℂ)-s = 1 + (-s) by ring, Complex.cpow_add _ _ hne, Complex.cpow_one]

private lemma cpow_neg_sub_one_eq_z8m4 (A : ℝ) (hA : 0 < A) (s : ℂ) :
    ((A:ℝ):ℂ)^(-s-1) = ((A:ℝ):ℂ)^(-s) / ((A:ℝ):ℂ) := by
  have hne : (((A:ℝ)):ℂ) ≠ 0 := by exact_mod_cast hA.ne'
  rw [show (-s-1:ℂ) = (-s) + (-1) by ring, Complex.cpow_add _ _ hne,
    Complex.cpow_neg_one, div_eq_mul_inv]

private lemma norm_h_le_z8m4 (s : ℂ) (hs0 : 1/2 ≤ s.re) (hs1 : s.re < 1) (ht0 : 0 < s.im) (ht1 : s.im ≤ 1) :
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

private lemma norm_s_le_z8m4 (s : ℂ) (hs0 : 1/2 ≤ s.re) (hs1 : s.re < 1) (ht0 : 0 < s.im) (ht1 : s.im ≤ 1) :
    ‖s‖ ≤ 3/2 := by
  have hsq : ‖s‖ ^ 2 ≤ (3/2 : ℝ)^2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    have h1 : s.re^2 ≤ 1 := by nlinarith [hs0, hs1]
    have h2 : s.im^2 ≤ 1 := by nlinarith [ht0, ht1]
    nlinarith
  exact (sq_le_sq₀ (norm_nonneg _) (by norm_num)).mp hsq

private lemma norm_s_add_one_le_z8m4 (s : ℂ) (hs0 : 1/2 ≤ s.re) (hs1 : s.re < 1) (ht0 : 0 < s.im) (ht1 : s.im ≤ 1) :
    ‖s + 1‖ ≤ 5/2 := by
  have hsq : ‖s + 1‖ ^ 2 ≤ (5/2 : ℝ)^2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp only [Complex.add_re, Complex.add_im, Complex.one_re, Complex.one_im, add_zero]
    have h1 : (s.re + 1)^2 ≤ 4 := by nlinarith [hs0, hs1]
    have h2 : s.im^2 ≤ 1 := by nlinarith [ht0, ht1]
    nlinarith
  exact (sq_le_sq₀ (norm_nonneg _) (by norm_num)).mp hsq

private lemma cpow_q_mul_div_z8m4 (q m : ℕ) (hq : 0 < q) (hm : 0 < m) (s : ℂ) :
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

private lemma rpow_neg_half_le_z8m4 (x u : ℝ) (hx : 0 < x) (hu : 0 < u) (h : 1 ≤ u^2 * x) : x ^ (-(1/2 : ℝ)) ≤ u := by
  have hsqrt : Real.sqrt x ^ 2 = x := Real.sq_sqrt hx.le
  have hsq : (u * Real.sqrt x)^2 = u^2 * x := by rw [mul_pow, hsqrt]
  have hpos : 0 ≤ u * Real.sqrt x := mul_nonneg hu.le (Real.sqrt_nonneg x)
  have hge : 1 ≤ u * Real.sqrt x := by nlinarith
  have hrw : x ^ (-(1/2 : ℝ)) = (Real.sqrt x)⁻¹ := by
    rw [Real.rpow_neg hx.le, ← Real.sqrt_eq_rpow]
  rw [hrw, ← one_div, div_le_iff₀ (Real.sqrt_pos.mpr hx)]
  exact hge

private lemma rpow_neg_three_half_le_z8m4 (x u : ℝ) (hx : 0 < x) (hu : 0 < u) (h : 1 ≤ u^2 * x^3) : x ^ (-(3/2 : ℝ)) ≤ u := by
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

private lemma log_series_bd_z8m4 (p k N : ℕ) (x l : ℝ)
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


private lemma log5_z8m4 : |Real.log 5 - ((8047:ℝ)/5000)| ≤ 1/10000 := by
  apply log_series_bd_z8m4 5 2 14 (((-1:ℝ)/4)) ((8047:ℝ)/5000)
  all_goals norm_num [Finset.sum_range_succ]
private lemma log7_z8m4 : |Real.log 7 - ((19459:ℝ)/10000)| ≤ 1/10000 := by
  apply log_series_bd_z8m4 7 3 14 (((1:ℝ)/8)) ((19459:ℝ)/10000)
  all_goals norm_num [Finset.sum_range_succ]
private lemma log11_z8m4 : |Real.log 11 - ((23979:ℝ)/10000)| ≤ 1/10000 := by
  apply log_series_bd_z8m4 11 4 14 (((5:ℝ)/16)) ((23979:ℝ)/10000)
  all_goals norm_num [Finset.sum_range_succ]
private lemma log13_z8m4 : |Real.log 13 - ((25649:ℝ)/10000)| ≤ 1/10000 := by
  apply log_series_bd_z8m4 13 4 14 (((3:ℝ)/16)) ((25649:ℝ)/10000)
  all_goals norm_num [Finset.sum_range_succ]
private lemma log17_z8m4 : |Real.log 17 - ((7083:ℝ)/2500)| ≤ 1/10000 := by
  apply log_series_bd_z8m4 17 4 14 (((-1:ℝ)/16)) ((7083:ℝ)/2500)
  all_goals norm_num [Finset.sum_range_succ]
private lemma log19_z8m4 : |Real.log 19 - ((7361:ℝ)/2500)| ≤ 1/10000 := by
  apply log_series_bd_z8m4 19 4 14 (((-3:ℝ)/16)) ((7361:ℝ)/2500)
  all_goals norm_num [Finset.sum_range_succ]
private lemma log23_z8m4 : |Real.log 23 - ((6271:ℝ)/2000)| ≤ 1/10000 := by
  apply log_series_bd_z8m4 23 5 14 (((9:ℝ)/32)) ((6271:ℝ)/2000)
  all_goals norm_num [Finset.sum_range_succ]
private lemma log25_z8m4 : |Real.log 25 - ((32189:ℝ)/10000)| ≤ 1/10000 := by
  apply log_series_bd_z8m4 25 5 14 (((7:ℝ)/32)) ((32189:ℝ)/10000)
  all_goals norm_num [Finset.sum_range_succ]
private lemma log29_z8m4 : |Real.log 29 - ((33673:ℝ)/10000)| ≤ 1/10000 := by
  apply log_series_bd_z8m4 29 5 14 (((3:ℝ)/32)) ((33673:ℝ)/10000)
  all_goals norm_num [Finset.sum_range_succ]
private lemma log31_z8m4 : |Real.log 31 - ((1717:ℝ)/500)| ≤ 1/10000 := by
  apply log_series_bd_z8m4 31 5 14 (((1:ℝ)/32)) ((1717:ℝ)/500)
  all_goals norm_num [Finset.sum_range_succ]
private lemma log35_z8m4 : |Real.log 35 - ((35553:ℝ)/10000)| ≤ 1/10000 := by
  apply log_series_bd_z8m4 35 5 14 (((-3:ℝ)/32)) ((35553:ℝ)/10000)
  all_goals norm_num [Finset.sum_range_succ]
private lemma log37_z8m4 : |Real.log 37 - ((36109:ℝ)/10000)| ≤ 1/10000 := by
  apply log_series_bd_z8m4 37 5 14 (((-5:ℝ)/32)) ((36109:ℝ)/10000)
  all_goals norm_num [Finset.sum_range_succ]
private lemma log41_z8m4 : |Real.log 41 - ((2321:ℝ)/625)| ≤ 1/10000 := by
  apply log_series_bd_z8m4 41 5 14 (((-9:ℝ)/32)) ((2321:ℝ)/625)
  all_goals norm_num [Finset.sum_range_succ]
private lemma log43_z8m4 : |Real.log 43 - ((9403:ℝ)/2500)| ≤ 1/10000 := by
  apply log_series_bd_z8m4 43 6 14 (((21:ℝ)/64)) ((9403:ℝ)/2500)
  all_goals norm_num [Finset.sum_range_succ]
private lemma log47_z8m4 : |Real.log 47 - ((38501:ℝ)/10000)| ≤ 1/10000 := by
  apply log_series_bd_z8m4 47 6 14 (((17:ℝ)/64)) ((38501:ℝ)/10000)
  all_goals norm_num [Finset.sum_range_succ]
private lemma log3_z8m4 : |Real.log 3 - (((5493:ℝ)/5000))| ≤ 1/10000 := by
  apply log_series_bd_z8m4 3 2 14 ((1:ℝ)/4) (((5493:ℝ)/5000))
  all_goals norm_num [Finset.sum_range_succ]
private lemma log9_z8m4 : |Real.log 9 - (((5493:ℝ)/2500))| ≤ 1/10000 := by
  apply log_series_bd_z8m4 9 3 14 ((-1:ℝ)/8) (((5493:ℝ)/2500))
  all_goals norm_num [Finset.sum_range_succ]
private lemma log15_z8m4 : |Real.log 15 - (((27081:ℝ)/10000))| ≤ 1/10000 := by
  apply log_series_bd_z8m4 15 4 14 ((1:ℝ)/16) (((27081:ℝ)/10000))
  all_goals norm_num [Finset.sum_range_succ]
private lemma log21_z8m4 : |Real.log 21 - (((6089:ℝ)/2000))| ≤ 1/10000 := by
  apply log_series_bd_z8m4 21 4 14 ((-5:ℝ)/16) (((6089:ℝ)/2000))
  all_goals norm_num [Finset.sum_range_succ]
private lemma log27_z8m4 : |Real.log 27 - (((16479:ℝ)/5000))| ≤ 1/10000 := by
  apply log_series_bd_z8m4 27 5 14 ((5:ℝ)/32) (((16479:ℝ)/5000))
  all_goals norm_num [Finset.sum_range_succ]
private lemma exp_taylor14_q8_factor_z8m4 (h : ℂ) (L l : ℝ)
    (hR : ‖h‖ ≤ 9/8) (hL : |L| ≤ 4) (hl : |l| ≤ 4) (hδ : |L - l| ≤ 1/10000) :
    ‖Complex.exp (-(h * (L:ℂ))) - ∑ k ∈ Finset.range 14, (-(h * (l:ℂ)))^k / (k.factorial : ℂ)‖
      ≤ ‖h‖ * (1/16) := by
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
  have hexp162 : Real.exp (9/2) ≤ 162 := by
    have h1 : Real.exp 1 < 3 := Real.exp_one_lt_three
    have hp : 0 < Real.exp 1 := Real.exp_pos 1
    have hhalf_pos : 0 < Real.exp (1/2) := Real.exp_pos _
    have hhalf_sq : (Real.exp (1/2))^2 = Real.exp 1 := by
      rw [← Real.exp_nat_mul]; norm_num
    have hhalf : Real.exp (1/2) ≤ 2 := by
      have hlt2 : (Real.exp (1/2))^2 < 2^2 := by
        rw [hhalf_sq]; norm_num; linarith
      nlinarith [hhalf_pos]
    have h4 : Real.exp 4 ≤ 81 := by
      have he : Real.exp 4 = (Real.exp 1)^4 := by
        rw [show (4:ℝ) = ((4:ℕ):ℝ) * 1 by norm_num, Real.exp_nat_mul]
      rw [he]
      have hpow : (Real.exp 1)^4 ≤ 3^4 := pow_le_pow_left₀ hp.le h1.le 4
      norm_num at hpow ⊢
      linarith
    have hsplit : Real.exp (9/2) = Real.exp 4 * Real.exp (1/2) := by
      rw [show (9/2:ℝ) = 4 + 1/2 by norm_num, Real.exp_add]
    rw [hsplit]
    have hmul := mul_le_mul h4 hhalf hhalf_pos.le (by norm_num : (0:ℝ) ≤ 81)
    norm_num at hmul ⊢
    exact hmul
  have hbound1 : ‖Complex.exp v - ∑ k ∈ Finset.range 14, v^k / (k.factorial : ℂ)‖
      ≤ ‖h‖ * (29/1000) := by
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
    have hcoef : ((9/8)^13 * 4^14 * (2 / (Nat.factorial 14 : ℝ))) ≤ (29/1000 : ℝ) := by
      norm_num [Nat.factorial]
    calc ‖v‖ ^ 14 / (Nat.factorial 14 : ℝ) * 2 = ‖v‖^14 * (2 / (Nat.factorial 14 : ℝ)) := by ring
      _ ≤ (‖h‖ * ((9/8)^13 * 4^14)) * (2 / (Nat.factorial 14 : ℝ)) := by gcongr
      _ = ‖h‖ * (((9/8)^13 * 4^14) * (2 / (Nat.factorial 14 : ℝ))) := by ring
      _ ≤ ‖h‖ * (29/1000) := by gcongr
  have hbound2 : ‖Complex.exp u - Complex.exp v‖ ≤ ‖h‖ * (81/2500) := by
    have e : Complex.exp u - Complex.exp v = Complex.exp v * (Complex.exp (u - v) - 1) := by
      rw [Complex.exp_sub]; field_simp [Complex.exp_ne_zero] <;> ring
    rw [e, norm_mul]
    have hnv : ‖Complex.exp v‖ ≤ Real.exp (9/2) := by
      refine (Complex.norm_exp_le_exp_norm v).trans ?_
      exact Real.exp_le_exp.mpr hnormv
    have hdiff := Complex.norm_exp_sub_one_le (x := u - v) huv1
    calc ‖Complex.exp v‖ * ‖Complex.exp (u - v) - 1‖
        ≤ Real.exp (9/2) * (2 * ‖u - v‖) := by gcongr
      _ ≤ 162 * (2 * (‖h‖ * (1/10000))) := by
          have := hexp162
          gcongr
      _ = ‖h‖ * (81/2500) := by ring
  have hsplit : Complex.exp u - ∑ k ∈ Finset.range 14, v^k / (k.factorial : ℂ)
      = (Complex.exp u - Complex.exp v) + (Complex.exp v - ∑ k ∈ Finset.range 14, v^k / (k.factorial : ℂ)) := by ring
  rw [hsplit]
  refine (norm_add_le _ _).trans ?_
  have : ‖h‖ * (81/2500) + ‖h‖ * (29/1000) ≤ ‖h‖ * (1/16) := by
    have hn := norm_nonneg h
    nlinarith
  linarith [hbound1, hbound2, this]
private lemma cpow_q_mul_div_neg_sub_one_z8m4 (q m : ℕ) (hq : 0 < q) (hm : 0 < m) (s : ℂ) :
    (q : ℂ) ^ (-s) * ((((m : ℝ) / (q : ℝ)) : ℝ) : ℂ) ^ (-s-1)
      = (q : ℂ) * (m : ℂ) ^ (-s-1) := by
  have hxq : (0:ℝ) < (m:ℝ)/(q:ℝ) := by positivity
  have hxm : (0:ℝ) < (m:ℝ) := by exact_mod_cast hm
  have hmC : (m:ℂ) = ((m:ℝ):ℂ) := by push_cast; ring
  have hqC' : (q:ℂ) = ((q:ℝ):ℂ) := by push_cast; ring
  rw [hmC, hqC']
  rw [cpow_neg_sub_one_eq_z8m4 ((m:ℝ)/(q:ℝ)) hxq s, cpow_neg_sub_one_eq_z8m4 (m:ℝ) hxm s]
  have hqR : ((q:ℝ):ℂ) ≠ 0 := by exact_mod_cast hq.ne'
  have hmR : ((m:ℝ):ℂ) ≠ 0 := by exact_mod_cast hm.ne'
  have hqdiv : ((((m:ℝ)/(q:ℝ)):ℝ):ℂ) = ((m:ℝ):ℂ) / ((q:ℝ):ℂ) := by push_cast; ring
  have h1' : ((q:ℝ):ℂ)^(-s) * ((((m:ℝ)/(q:ℝ)):ℝ):ℂ)^(-s) = ((m:ℝ):ℂ)^(-s) := by
    have h1 := cpow_q_mul_div_z8m4 q m hq hm s
    rw [hqC', hmC] at h1; exact h1
  rw [hqdiv] at h1' ⊢
  rw [mul_div_assoc', h1']
  field_simp [hqR, hmR] <;> ring

private lemma cpow_q_mul_div_one_sub_z8m4 (q m : ℕ) (hq : 0 < q) (hm : 0 < m) (s : ℂ) :
    (q : ℂ) ^ (-s) * ((((m : ℝ) / (q : ℝ)) : ℝ) : ℂ) ^ (1-s)
      = ((m : ℂ) ^ (1-s)) / (q : ℂ) := by
  have hxq : (0:ℝ) < (m:ℝ)/(q:ℝ) := by positivity
  have hxm : (0:ℝ) < (m:ℝ) := by exact_mod_cast hm
  have hmC : (m:ℂ) = ((m:ℝ):ℂ) := by push_cast; ring
  have hqC' : (q:ℂ) = ((q:ℝ):ℂ) := by push_cast; ring
  rw [hmC, hqC']
  rw [cpow_one_sub_eq_z8m4 ((m:ℝ)/(q:ℝ)) hxq s, cpow_one_sub_eq_z8m4 (m:ℝ) hxm s]
  have hqR : ((q:ℝ):ℂ) ≠ 0 := by exact_mod_cast hq.ne'
  have hmR : ((m:ℝ):ℂ) ≠ 0 := by exact_mod_cast hm.ne'
  have hqdiv : ((((m:ℝ)/(q:ℝ)):ℝ):ℂ) = ((m:ℝ):ℂ) / ((q:ℝ):ℂ) := by push_cast; ring
  have h1' : ((q:ℝ):ℂ)^(-s) * ((((m:ℝ)/(q:ℝ)):ℝ):ℂ)^(-s) = ((m:ℝ):ℂ)^(-s) := by
    have h1 := cpow_q_mul_div_z8m4 q m hq hm s
    rw [hqC', hmC] at h1; exact h1
  rw [hqdiv] at h1' ⊢
  have h2 : ((q:ℝ):ℂ) ^ (-s) * (((m:ℝ):ℂ) / ((q:ℝ):ℂ) * (((m:ℝ):ℂ) / ((q:ℝ):ℂ)) ^ (-s))
      = (((m:ℝ):ℂ) / ((q:ℝ):ℂ)) * ((((q:ℝ):ℂ)^(-s)) * (((m:ℝ):ℂ) / ((q:ℝ):ℂ))^(-s)) := by ring
  rw [h2, h1']
  field_simp [hqR, hmR] <;> ring

private lemma sum_Icc_12_z8m4 {M : Type*} [AddCommMonoid M] (f : ℕ → M) :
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

private lemma I_pow_mod4_z8m4 (n : ℕ) :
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

private lemma Ipow_0_z8m4 : Complex.I ^ 0 = (1:ℂ) := by rw [I_pow_mod4_z8m4]; norm_num
private lemma Ipow_1_z8m4 : Complex.I ^ 1 = Complex.I := by rw [I_pow_mod4_z8m4]; norm_num
private lemma Ipow_2_z8m4 : Complex.I ^ 2 = -1 := by rw [I_pow_mod4_z8m4]; norm_num
private lemma Ipow_3_z8m4 : Complex.I ^ 3 = -Complex.I := by rw [I_pow_mod4_z8m4]; norm_num
private lemma Ipow_4_z8m4 : Complex.I ^ 4 = (1:ℂ) := by rw [I_pow_mod4_z8m4]; norm_num
private lemma Ipow_5_z8m4 : Complex.I ^ 5 = Complex.I := by rw [I_pow_mod4_z8m4]; norm_num
private lemma Ipow_6_z8m4 : Complex.I ^ 6 = -1 := by rw [I_pow_mod4_z8m4]; norm_num
private lemma Ipow_7_z8m4 : Complex.I ^ 7 = -Complex.I := by rw [I_pow_mod4_z8m4]; norm_num
private lemma Ipow_8_z8m4 : Complex.I ^ 8 = (1:ℂ) := by rw [I_pow_mod4_z8m4]; norm_num
private lemma Ipow_9_z8m4 : Complex.I ^ 9 = Complex.I := by rw [I_pow_mod4_z8m4]; norm_num
private lemma Ipow_10_z8m4 : Complex.I ^ 10 = -1 := by rw [I_pow_mod4_z8m4]; norm_num
private lemma Ipow_11_z8m4 : Complex.I ^ 11 = -Complex.I := by rw [I_pow_mod4_z8m4]; norm_num
private lemma Ipow_12_z8m4 : Complex.I ^ 12 = (1:ℂ) := by rw [I_pow_mod4_z8m4]; norm_num
private lemma Ipow_13_z8m4 : Complex.I ^ 13 = Complex.I := by rw [I_pow_mod4_z8m4]; norm_num
private lemma Ipow_14_z8m4 : Complex.I ^ 14 = -1 := by rw [I_pow_mod4_z8m4]; norm_num
private lemma Ipow_15_z8m4 : Complex.I ^ 15 = -Complex.I := by rw [I_pow_mod4_z8m4]; norm_num
private lemma Ipow_16_z8m4 : Complex.I ^ 16 = (1:ℂ) := by rw [I_pow_mod4_z8m4]; norm_num
private lemma Ipow_17_z8m4 : Complex.I ^ 17 = Complex.I := by rw [I_pow_mod4_z8m4]; norm_num
private lemma Ipow_18_z8m4 : Complex.I ^ 18 = -1 := by rw [I_pow_mod4_z8m4]; norm_num
private lemma Ipow_19_z8m4 : Complex.I ^ 19 = -Complex.I := by rw [I_pow_mod4_z8m4]; norm_num
private lemma Ipow_20_z8m4 : Complex.I ^ 20 = (1:ℂ) := by rw [I_pow_mod4_z8m4]; norm_num
private lemma Ipow_21_z8m4 : Complex.I ^ 21 = Complex.I := by rw [I_pow_mod4_z8m4]; norm_num
private lemma Ipow_22_z8m4 : Complex.I ^ 22 = -1 := by rw [I_pow_mod4_z8m4]; norm_num
private lemma Ipow_23_z8m4 : Complex.I ^ 23 = -Complex.I := by rw [I_pow_mod4_z8m4]; norm_num
private lemma Ipow_24_z8m4 : Complex.I ^ 24 = (1:ℂ) := by rw [I_pow_mod4_z8m4]; norm_num

private lemma sum_Icc_8_z8m4 {M : Type*} [AddCommMonoid M] (f : ℕ → M) :
    (∑ a ∈ (Finset.Icc (1:ℕ) 8 : Finset ℕ), f a) = f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 + f 8 := by
  rw [Finset.sum_Icc_succ_top (a := 1) (b := 7) (by norm_num)]
  rw [Finset.sum_Icc_succ_top (a := 1) (b := 6) (by norm_num)]
  rw [Finset.sum_Icc_succ_top (a := 1) (b := 5) (by norm_num)]
  rw [Finset.sum_Icc_succ_top (a := 1) (b := 4) (by norm_num)]
  rw [Finset.sum_Icc_succ_top (a := 1) (b := 3) (by norm_num)]
  rw [Finset.sum_Icc_succ_top (a := 1) (b := 2) (by norm_num)]
  rw [Finset.sum_Icc_succ_top (a := 1) (b := 1) (by norm_num)]
  simp

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option Elab.async false in
private theorem EM_main_beats_level_eight_fixed_z8m4 (χ : DirichletCharacter ℂ 8) (hχ : χ.IsPrimitive) :
    ∀ s : ℂ, 1 / 2 ≤ s.re → s.re < 1 → 0 < s.im → s.im ≤ 1 →
      ‖s‖ * ‖s + 1‖ / 12 * (8 : ℝ) ^ (-s.re) *
        (∑ a ∈ (Finset.Icc (1:ℕ) 8 : Finset ℕ), ‖χ a‖ * ((3 : ℝ) + (a : ℝ) / 8) ^ (-s.re - 1)) / (s.re + 1) <
      ‖(8 : ℂ) ^ (-s) * ∑ a ∈ (Finset.Icc (1:ℕ) 8 : Finset ℕ), χ a *
        ((∑ n ∈ Finset.range 3, ((n : ℂ) + (a : ℂ) / 8) ^ (-s)) +
          ((3 : ℂ) + (a : ℂ) / 8) ^ (1 - s) / (s - 1) + ((3 : ℂ) + (a : ℂ) / 8) ^ (-s) / 2 +
          s * ((3 : ℂ) + (a : ℂ) / 8) ^ (-s - 1) / 12)‖ := by
  have hcond : χ.conductor = 8 := hχ
  have hnot4 : ¬ χ.FactorsThrough 4 := by
    intro hf
    have hle : χ.conductor ≤ 4 := Nat.sInf_le (show 4 ∈ χ.conductorSet from hf)
    rw [hcond] at hle; norm_num at hle
  have hker4 : ∀ y : (ZMod 8)ˣ, ZMod.unitsMap (show (4:ℕ) ∣ 8 by norm_num) y = 1 → y = 1 ∨ y = ZMod.unitOfCoprime 5 (by norm_num) := by decide
  have hnot4' : ¬ (ZMod.unitsMap (show (4:ℕ) ∣ 8 by norm_num)).ker ≤ χ.toUnitHom.ker := by
    rw [← DirichletCharacter.factorsThrough_iff_ker_unitsMap (show (4:ℕ) ∣ 8 by norm_num)]; exact hnot4
  have h1 : χ (1:ℕ) = 1 := by simpa using map_one χ
  have hzero : ∀ a : ℕ, ¬ Nat.Coprime a 8 → χ (a:ℕ) = 0 := by
    intro a ha
    have hzi : ¬ IsCoprime (a:ℤ) 8 := by rw [Int.isCoprime_iff_nat_coprime]; exact ha
    have h := (DirichletCharacter.apply_eq_zero_iff (χ:=χ) (n:=8) (a:ℤ)).mpr hzi
    simpa using h
  have h2 : χ (2:ℕ) = 0 := hzero 2 (by norm_num)
  have h4 : χ (4:ℕ) = 0 := hzero 4 (by norm_num)
  have h6 : χ (6:ℕ) = 0 := hzero 6 (by norm_num)
  have h8 : χ (8:ℕ) = 0 := hzero 8 (by norm_num)
  have hsq5 : χ (5:ℕ) * χ (5:ℕ) = 1 := by
    have hm := map_mul χ (((5:ℕ)):ZMod 8) (((5:ℕ)):ZMod 8)
    have hmul : (((5:ℕ)):ZMod 8) * (((5:ℕ)):ZMod 8) = 1 := by decide
    rw [hmul, map_one] at hm; exact hm.symm
  have h5 : χ (5:ℕ) = -1 := by
    rcases sq_eq_one_iff.mp (by simpa [sq] using hsq5) with h | h
    · exfalso; apply hnot4'; intro y hy
      have hy' : y = 1 ∨ y = ZMod.unitOfCoprime 5 (by norm_num) := hker4 y hy
      rcases hy' with rfl | rfl
      · simp
      · rw [MonoidHom.mem_ker]; apply Units.ext
        rw [MulChar.coe_toUnitHom, Units.val_one]
        have hcu : ((ZMod.unitOfCoprime 5 (by norm_num) : (ZMod 8)ˣ) : ZMod 8) = (5:ZMod 8) := by rw [ZMod.coe_unitOfCoprime]; norm_num
        rw [hcu]; simpa using h
    · exact h
  have hsq3 : χ (3:ℕ) * χ (3:ℕ) = 1 := by
    have hm := map_mul χ (((3:ℕ)):ZMod 8) (((3:ℕ)):ZMod 8)
    have hmul : (((3:ℕ)):ZMod 8) * (((3:ℕ)):ZMod 8) = 1 := by decide
    rw [hmul, map_one] at hm; exact hm.symm
  let x : ℂ := χ (3:ℕ)
  have h3val : χ (3:ℕ) = x := rfl
  have hxcases : x = 1 ∨ x = -1 := by
    rcases sq_eq_one_iff.mp (by simpa [x, sq] using hsq3) with h | h
    · exact Or.inl h
    · exact Or.inr h
  have h7 : χ (7:ℕ) = -x := by
    have hm := map_mul χ (((3:ℕ)):ZMod 8) (((5:ℕ)):ZMod 8)
    have hmul : (((3:ℕ)):ZMod 8) * (((5:ℕ)):ZMod 8) = ((7:ℕ):ZMod 8) := by decide
    rw [hmul, h5] at hm
    rw [mul_neg, mul_one] at hm
    simpa [x] using hm
  have hxnorm : ‖x‖ = 1 := by rcases hxcases with h|h <;> (rw [h]; simp)
  intro s hs0 hs1 ht0 ht1
  have hsne : s ≠ 1 := by intro he; rw [he] at ht0; norm_num at ht0
  let h : ℂ := s - 1
  have hdef : h = s - 1 := rfl
  have hne : h ≠ 0 := sub_ne_zero.mpr hsne

  set Eorig : ℂ := (8 : ℂ) ^ (-s) * ∑ a ∈ (Finset.Icc (1:ℕ) 8 : Finset ℕ), χ a *
        ((∑ n ∈ Finset.range 3, ((n : ℂ) + (a : ℂ) / 8) ^ (-s)) +
          ((3 : ℂ) + (a : ℂ) / 8) ^ (1 - s) / (s - 1) + ((3 : ℂ) + (a : ℂ) / 8) ^ (-s) / 2 +
          s * ((3 : ℂ) + (a : ℂ) / 8) ^ (-s - 1) / 12) with hEorigdef
  let F : ℕ → ℂ := fun a =>
        ((∑ n ∈ Finset.range 3, ((n : ℂ) + (a : ℂ) / 8) ^ (-s)) +
          ((3 : ℂ) + (a : ℂ) / 8) ^ (1 - s) / (s - 1) + ((3 : ℂ) + (a : ℂ) / 8) ^ (-s) / 2 +
          s * ((3 : ℂ) + (a : ℂ) / 8) ^ (-s - 1) / 12)
  let G : ℕ → ℂ := fun a =>
        ((∑ n ∈ Finset.range 3, (((8*n+a:ℕ):ℂ) ^ (-s))) +
          (((24+a:ℕ):ℂ) ^ (1 - s)) / (8*(s - 1)) + (((24+a:ℕ):ℂ) ^ (-s)) / 2 +
          s * ((8:ℂ)/12) * ((((24+a:ℕ):ℂ) ^ (-s - 1))))
  let Hexp : ℕ → ℂ := fun a =>
        ((∑ n ∈ Finset.range 3, (1/(((8*n+a:ℕ):ℂ))) * Complex.exp (-(h) * ((Real.log (((8*n+a:ℕ):ℝ)):ℝ):ℂ))) +
          ((1/(((24+a:ℕ):ℂ))) * Complex.exp (-(h) * ((Real.log (((24+a:ℕ):ℝ)):ℝ):ℂ))) / 2 +
          ((8:ℂ)/12) * ((1+h) * ((1/((((24+a:ℕ):ℂ)^2))) * Complex.exp (-(h) * ((Real.log (((24+a:ℕ):ℝ)):ℝ):ℂ)))) +
          Complex.exp (-(h) * ((Real.log (((24+a:ℕ):ℝ)):ℝ):ℂ)) / (8*h))

  have hstep : ∀ a ∈ (Finset.Icc (1:ℕ) 8 : Finset ℕ), (8:ℂ)^(-s) * (χ a * F a) = χ a * G a := by
    intro a ha
    have ha1 : 1 ≤ a := (Finset.mem_Icc.mp ha).1
    have hbase_n : ∀ n : ℕ, ((n:ℂ) + (a:ℂ)/8) = ((((((8*n+a:ℕ):ℝ)/8:ℝ)):ℂ)) := by
      intro n
      have haC : (a:ℂ) = ((a:ℝ):ℂ) := by push_cast; ring
      rw [haC]; push_cast <;> field_simp <;> ring
    have hbase_M : ((3:ℂ) + (a:ℂ)/8) = ((((((24+a:ℕ):ℝ)/8:ℝ)):ℂ)) := by
      have haC : (a:ℂ) = ((a:ℝ):ℂ) := by push_cast; ring
      rw [haC]; push_cast <;> field_simp <;> ring
    have hMpos : 0 < 24 + a := by omega
    have hX : (8:ℂ)^(-s) * (∑ n ∈ Finset.range 3, ((n:ℂ) + (a:ℂ)/8)^(-s))
        = ∑ n ∈ Finset.range 3, (((8*n+a:ℕ):ℂ)^(-s)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun n hn => ?_)
      rw [hbase_n n]
      have hmpos : 0 < 8*n + a := by omega
      simpa using cpow_q_mul_div_z8m4 8 (8*n+a) (by norm_num) hmpos s
    have hP : (8:ℂ)^(-s) * ((((3:ℂ)+(a:ℂ)/8)^(1-s))/(s-1))
        = (((24+a:ℕ):ℂ)^(1-s))/(8*(s-1)) := by
      rw [hbase_M]
      have hc : (8:ℂ)^(-s) * (((((24+a:ℕ):ℝ)/8:ℝ)):ℂ)^(1-s) = (((24+a:ℕ):ℂ)^(1-s))/(8:ℂ) := by
        have h0 := cpow_q_mul_div_one_sub_z8m4 8 (24+a) (by norm_num) hMpos s
        simpa using h0
      rw [show (8:ℂ)^(-s) * ((((((24+a:ℕ):ℝ)/8:ℝ)):ℂ)^(1-s)/(s-1)) = ((8:ℂ)^(-s) * ((((((24+a:ℕ):ℝ)/8:ℝ)):ℂ)^(1-s))/(s-1)) by ring, hc]
      field_simp [sub_ne_zero.mpr hsne] <;> ring
    have hH : (8:ℂ)^(-s) * ((((3:ℂ)+(a:ℂ)/8)^(-s))/2)
        = (((24+a:ℕ):ℂ)^(-s))/2 := by
      rw [hbase_M]
      have hc : (8:ℂ)^(-s) * (((((24+a:ℕ):ℝ)/8:ℝ)):ℂ)^(-s) = (((24+a:ℕ):ℂ)^(-s)) := by
        have h0 := cpow_q_mul_div_z8m4 8 (24+a) (by norm_num) hMpos s
        simpa using h0
      rw [← hc]
      ring
    have hB : (8:ℂ)^(-s) * (s * ((((3:ℂ)+(a:ℂ)/8)^(-s-1))) / 12)
        = s * ((8:ℂ)/12) * ((((24+a:ℕ):ℂ)^(-s-1))) := by
      rw [hbase_M]
      have hc : (8:ℂ)^(-s) * (((((24+a:ℕ):ℝ)/8:ℝ)):ℂ)^(-s-1) = (8:ℂ) * ((((24+a:ℕ):ℂ)^(-s-1))) := by
        have h0 := cpow_q_mul_div_neg_sub_one_z8m4 8 (24+a) (by norm_num) hMpos s
        simpa using h0
      calc (8:ℂ)^(-s) * (s * (((((24+a:ℕ):ℝ)/8:ℝ)):ℂ)^(-s-1) / 12)
          = s * (((8:ℂ)^(-s) * (((((24+a:ℕ):ℝ)/8:ℝ)):ℂ)^(-s-1))) / 12 := by ring
        _ = s * (((8:ℂ) * ((((24+a:ℕ):ℂ)^(-s-1))))) / 12 := by rw [hc]
        _ = s * ((8:ℂ)/12) * ((((24+a:ℕ):ℂ)^(-s-1))) := by field_simp [show (12:ℂ) ≠ 0 by norm_num] <;> ring
    rw [show (8:ℂ)^(-s) * (χ a * F a) = χ a * ((8:ℂ)^(-s) * F a) by ring]
    congr 1
    dsimp only [F,G]
    rw [mul_add, mul_add, mul_add, hX, hP, hH, hB] <;> ring
  have hE_sum : Eorig = ∑ a ∈ (Finset.Icc (1:ℕ) 8 : Finset ℕ), χ a * G a := by
    rw [hEorigdef, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun a ha => hstep a ha)
  have hsumG : (∑ a ∈ (Finset.Icc (1:ℕ) 8 : Finset ℕ), χ a * G a) = G 1 - G 5 + x * (G 3 - G 7) := by
    rw [sum_Icc_8_z8m4]
    simp only [h1,h2,h3val,h4,h5,h6,h7,h8]
    ring
  have hGexp : ∀ a : ℕ, 0 < a → G a = Hexp a := by
    intro a hapos
    have hMpos : 0 < 24 + a := by omega
    have hsum_n : (∑ n ∈ Finset.range 3, (((8*n+a:ℕ):ℂ)^(-s)))
        = ∑ n ∈ Finset.range 3, (1/(((8*n+a:ℕ):ℂ))) * Complex.exp (-(h) * ((Real.log (((8*n+a:ℕ):ℝ)):ℝ):ℂ)) := by
      refine Finset.sum_congr rfl (fun n hn => ?_)
      have hm : 0 < 8*n+a := by omega
      have hc0 := nat_cpow_neg_eq_z8m4 (8*n+a) hm s
      have hc : (((1/(((8*n+a:ℕ):ℝ)) : ℝ) : ℂ)) = (1/(((8*n+a:ℕ):ℂ))) := by push_cast; ring
      rw [hc0, hc, ← hdef]
    have hM_neg : (((24+a:ℕ):ℂ)^(-s))
        = (1/(((24+a:ℕ):ℂ))) * Complex.exp (-(h) * ((Real.log (((24+a:ℕ):ℝ)):ℝ):ℂ)) := by
      have hc0 := nat_cpow_neg_eq_z8m4 (24+a) hMpos s
      have hc : (((1/(((24+a:ℕ):ℝ)) : ℝ) : ℂ)) = (1/(((24+a:ℕ):ℂ))) := by push_cast; ring
      rw [hc0, hc, ← hdef]
    have hM_neg1 : (((24+a:ℕ):ℂ)^(-s-1))
        = (1/((((24+a:ℕ):ℂ)^2))) * Complex.exp (-(h) * ((Real.log (((24+a:ℕ):ℝ)):ℝ):ℂ)) := by
      have hc0 := nat_cpow_neg_sub_one_eq_z8m4 (24+a) hMpos s
      have hc : (((1/(((24+a:ℕ):ℝ)^2) : ℝ) : ℂ)) = (1/((((24+a:ℕ):ℂ)^2))) := by push_cast; ring
      rw [hc0, hc, ← hdef]
    have hM_one : (((24+a:ℕ):ℂ)^(1-s))
        = Complex.exp (-(h) * ((Real.log (((24+a:ℕ):ℝ)):ℝ):ℂ)) := by
      have hc0 := nat_cpow_one_sub_eq_z8m4 (24+a) hMpos s
      rw [hc0, ← hdef]
    dsimp only [G,Hexp]
    rw [hsum_n, hM_neg, hM_neg1, hM_one]
    have hs_eq : s = 1 + h := by rw [hdef]; ring
    have hs_sub : s - 1 = h := by rw [hdef]
    rw [hs_sub, hs_eq]
    ac_rfl
  have hE_exp : Eorig = Hexp 1 - Hexp 5 + x * (Hexp 3 - Hexp 7) := by
    rw [hE_sum, hsumG]
    have hg1 := hGexp 1 (by norm_num)
    have hg3 := hGexp 3 (by norm_num)
    have hg5 := hGexp 5 (by norm_num)
    have hg7 := hGexp 7 (by norm_num)
    rw [hg1, hg3, hg5, hg7] <;> ring

  let l : ℕ → ℝ := fun m => match m with | 1 => (0:ℝ) | 3 => (((5493:ℝ)/5000)) | 5 => (((8047:ℝ)/5000)) | 7 => (((19459:ℝ)/10000)) | 9 => (((5493:ℝ)/2500)) | 11 => (((23979:ℝ)/10000)) | 13 => (((25649:ℝ)/10000)) | 15 => (((27081:ℝ)/10000)) | 17 => (((7083:ℝ)/2500)) | 19 => (((7361:ℝ)/2500)) | 21 => (((6089:ℝ)/2000)) | 23 => (((6271:ℝ)/2000)) | 25 => (((32189:ℝ)/10000)) | 27 => (((16479:ℝ)/5000)) | 29 => (((33673:ℝ)/10000)) | 31 => (((1717:ℝ)/500)) | _ => 0
  let T : ℕ → ℂ := fun m => ∑ k ∈ Finset.range 14, (-(h * ((l m : ℝ):ℂ)))^k / ((k.factorial : ℕ):ℂ)
  let Qpole : ℕ → ℂ := fun m => ∑ k ∈ Finset.range 13, h^k * ((-(l m : ℂ))^(k+1) / (((k+1).factorial : ℕ):ℂ))
  have hQpole_rel : ∀ m, h * Qpole m = T m - 1 := by
    intro m
    dsimp only [Qpole,T]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial_zero, Nat.cast_one, div_one, pow_zero, mul_one, zero_add]
    push_cast
    ring
  let Qblock : ℕ → ℂ := fun a =>
    ((∑ n ∈ Finset.range 3, (1/(((8*n+a:ℕ):ℂ))) * T (8*n+a))
      + ((1/(((24+a:ℕ):ℂ))) * T (24+a)) / 2 + ((8:ℂ)/12) * ((1+h) * ((1/((((24+a:ℕ):ℂ)^2))) * T (24+a))) + (1/8:ℂ) * Qpole (24+a))
  let Qsum : ℂ := Qblock 1 - Qblock 5 + x * (Qblock 3 - Qblock 7)
  let z : ℂ := h - (((1/2:ℝ):ℂ)*I)
  let a : ℕ → ℂ := fun k => match k with | 0 => (((((159243024752950366174543010197510025264246384986818020719042964581845509:ℝ)/177592951111680000000000000000000000000000000000000000000000000000000000:ℝ):ℂ)) + ((((377480948010510674451049606112679227099952620452991647549571915909745259:ℝ)/4351027302236160000000000000000000000000000000000000000000000000000000000:ℝ):ℂ)) * I) + (((((40464517251907179821612929247706000734230003747678658485130456166031211:ℝ)/178437032866971648000000000000000000000000000000000000000000000000000000:ℝ):ℂ)) + ((((-9679525114788909156554855118213274454537824566107327196694687156524330941:ℝ)/92787257090825256960000000000000000000000000000000000000000000000000000000:ℝ):ℂ)) * I) * x | 1 => (((((5625769470690226397654298637141552780182342352400491237954107013412201:ℝ)/37567739658240000000000000000000000000000000000000000000000000000000000:ℝ):ℂ)) + ((((-1386290448293002072481975342407814672518177958470742487472855987608566791:ℝ)/11965325081149440000000000000000000000000000000000000000000000000000000000:ℝ):ℂ)) * I) + (((((-743599856395432761369168722138937689218140611509127073348043870994730941:ℝ)/3568740657339432960000000000000000000000000000000000000000000000000000000:ℝ):ℂ)) + ((((6791137434288321609661443867567105293700089004219031521195470332128721:ℝ)/96653392802942976000000000000000000000000000000000000000000000000000000:ℝ):ℂ)) * I) * x | 2 => (((((-1244460793986921643080146011020193506395776550803826066138177486395537033:ℝ)/11965325081149440000000000000000000000000000000000000000000000000000000000:ℝ):ℂ)) + ((((10844739926094468919489587536956412413550246134534976840326935080302151:ℝ)/153401603604480000000000000000000000000000000000000000000000000000000000:ℝ):ℂ)) * I) + (((((696246322171903318709853200737988086328229392812072551142026301899857:ℝ)/8786672072994816000000000000000000000000000000000000000000000000000000:ℝ):ℂ)) + ((((-33701946509586888275163746601901916498525972254157229938980521261817:ℝ)/11014631658455040000000000000000000000000000000000000000000000000000000:ℝ):ℂ)) * I) * x | 3 => (((((941738584643297362329385207102383519840822891801201414943461205302151:ℝ)/20918400491520000000000000000000000000000000000000000000000000000000000:ℝ):ℂ)) + ((((-72092298801796784653744343597692026084526107023219836221037340154616559:ℝ)/2991331270287360000000000000000000000000000000000000000000000000000000000:ℝ):ℂ)) * I) + (((((-126954575862190974383122287189621202279389329705779765260626227356353:ℝ)/13517957035376640000000000000000000000000000000000000000000000000000000:ℝ):ℂ)) + ((((-12235011530492095826814849458472318489523176482851586350027701445741:ℝ)/732222672749568000000000000000000000000000000000000000000000000000000:ℝ):ℂ)) * I) * x | 4 => (((((-77542141949525872820609270932957592224369211567268128234183871157688399:ℝ)/5982662540574720000000000000000000000000000000000000000000000000000000000:ℝ):ℂ)) + ((((15090015646296288958371197699970713183526414416433171901665282197849:ℝ)/4183680098304000000000000000000000000000000000000000000000000000000000:ℝ):ℂ)) * I) + (((((-23112831507102504637241973665782717811752253961937797573731153084543:ℝ)/4393336036497408000000000000000000000000000000000000000000000000000000:ℝ):ℂ)) + ((((28845938888098127797859822078173373307893811729043734465447609756353:ℝ)/2703591407075328000000000000000000000000000000000000000000000000000000:ℝ):ℂ)) * I) * x | 5 => (((((2716850316515117951188273360872025962146049532181352208444382197849:ℝ)/1162133360640000000000000000000000000000000000000000000000000000000000:ℝ):ℂ)) + ((((9795752918531118665303983267348720209258328499473977351174174036059:ℝ)/10997541434880000000000000000000000000000000000000000000000000000000000:ℝ):ℂ)) * I) + (((((898726146990121309618205048677908353939525939209465357762946185451:ℝ)/250332537692160000000000000000000000000000000000000000000000000000000:ℝ):ℂ)) + ((((-1008486266103620322327251511067496118865072510381278728930985519469:ℝ)/274583502281088000000000000000000000000000000000000000000000000000000:ℝ):ℂ)) * I) * x | 6 => (((((-73266888002653119803158948148642284169947667880069045633074846299:ℝ)/2225692909440000000000000000000000000000000000000000000000000000000000:ℝ):ℂ)) + ((((-25051999063407612855612737975255723253892104912691410404476158697:ℝ)/25635294720000000000000000000000000000000000000000000000000000000000:ℝ):ℂ)) * I) + (((((-5009203632317043342001126953592169230322071870461063660170687831:ℝ)/4358468290176000000000000000000000000000000000000000000000000000000:ℝ):ℂ)) + ((((13366464044081718137977582676637774417488419145228025804553294877:ℝ)/25602191354880000000000000000000000000000000000000000000000000000000:ℝ):ℂ)) * I) * x | 7 => (((((-122538287106183196166404776952198094601122231127201206960419697849:ℝ)/217900005120000000000000000000000000000000000000000000000000000000000:ℝ):ℂ)) + ((((1184418478999937465228427002373651364393448413254109873992207055849:ℝ)/4451385818880000000000000000000000000000000000000000000000000000000000:ℝ):ℂ)) * I) + (((((-39280287934209943762781708119488738633703259682085650030835356353:ℝ)/140812052451840000000000000000000000000000000000000000000000000000000:ℝ):ℂ)) + ((((-172022636280052435615718275549992808476020985577344510222934867:ℝ)/2080178047584000000000000000000000000000000000000000000000000000000:ℝ):ℂ)) * I) * x | 8 => (((((5159466029421980716951034653062940626456652281735798821740471592851:ℝ)/124638802928640000000000000000000000000000000000000000000000000000000000:ℝ):ℂ)) + ((((1734439661110619319996087284599343703532342018871712218313412201:ℝ)/2964625920000000000000000000000000000000000000000000000000000000000:ℝ):ℂ)) * I) + (((((-4320016699407987190074505777750999012029221313583635998169209813:ℝ)/91527834093696000000000000000000000000000000000000000000000000000000:ℝ):ℂ)) + ((((24496389328868155538606771920411878248354280410188251643867785451:ℝ)/31291567211520000000000000000000000000000000000000000000000000000000:ℝ):ℂ)) * I) * x | 9 => (((((92744268321242902902637293419759754210906074035508052086907197849:ℝ)/130740003072000000000000000000000000000000000000000000000000000000000:ℝ):ℂ)) + ((((1406835418424772187696079094470921215643827657731163683010854257:ℝ)/55576160640000000000000000000000000000000000000000000000000000000000:ℝ):ℂ)) * I) + (((((75195094680584075027736010221330766302895104258638534852217756353:ℝ)/84487231471104000000000000000000000000000000000000000000000000000000:ℝ):ℂ)) + ((((25932609005731468443805022559537971259792383536993711010180263:ℝ)/1040089023792000000000000000000000000000000000000000000000000000000:ℝ):ℂ)) * I) * x | 10 => (((((789769689101631563169537701497888260144145623250743702038019811387:ℝ)/46739551098240000000000000000000000000000000000000000000000000000000000:ℝ):ℂ)) + ((((-94624201373830596554451722058076663074285706804995667129069697849:ℝ)/163425003840000000000000000000000000000000000000000000000000000000000:ℝ):ℂ)) * I) + (((((534694611705083999586804734857440344546808702829329535537023697:ℝ)/34322937785136000000000000000000000000000000000000000000000000000000:ℝ):ℂ)) + ((((-75386248734646200915897485875476323709383296424339117792678556353:ℝ)/105609039338880000000000000000000000000000000000000000000000000000000:ℝ):ℂ)) * I) * x | 11 => (((((-8596813926792059195505354234345053977564546436071340347622245259:ℝ)/27237500640000000000000000000000000000000000000000000000000000000000:ℝ):ℂ)) + ((((-124064564782726483518530658415707410806996648202975323728625154059:ℝ)/11684887774560000000000000000000000000000000000000000000000000000000000:ℝ):ℂ)) * I) + (((((-2783367448711608322262223626466596230607904549371157620480953939:ℝ)/7170984152640000000000000000000000000000000000000000000000000000000:ℝ):ℂ)) + ((((-946777358960781032542881977559256344598741222106822180175659921:ℝ)/94388078909124000000000000000000000000000000000000000000000000000000:ℝ):ℂ)) * I) * x | 12 => (((((-122415499628501857673639226420533159870162884764959290512797097809:ℝ)/23369775549120000000000000000000000000000000000000000000000000000000000:ℝ):ℂ)) + ((((94535329105153678448612483837655059092672162792679282171232197849:ℝ)/898837521120000000000000000000000000000000000000000000000000000000000:ℝ):ℂ)) * I) + (((((-328235412417807098480511663402429451205678338500238917725578313:ℝ)/62925385939416000000000000000000000000000000000000000000000000000000:ℝ):ℂ)) + ((((75033257305497036593671313934158985484928486037362324733139356353:ℝ)/580849716363840000000000000000000000000000000000000000000000000000000:ℝ):ℂ)) * I) * x | 13 => (((((94535329105153678448612483837655059092672162792679282171232197849:ℝ)/5842443887280000000000000000000000000000000000000000000000000000000000:ℝ):ℂ)) + ((((2807068220781917645932069222064503518370717588095652274099249:ℝ)/1753434540000000000000000000000000000000000000000000000000000000000:ℝ):ℂ)) * I) + (((((75033257305497036593671313934158985484928486037362324733139356353:ℝ)/3775523156364960000000000000000000000000000000000000000000000000000000:ℝ):ℂ)) + ((((2560753127021059978787102221626302856300546850679314249:ℝ)/1565333859375000000000000000000000000000000000000000000000000:ℝ):ℂ)) * I) * x | 14 => (((((2807068220781917645932069222064503518370717588095652274099249:ℝ)/12274041780000000000000000000000000000000000000000000000000000000000:ℝ):ℂ))) + (((((2560753127021059978787102221626302856300546850679314249:ℝ)/10957337015625000000000000000000000000000000000000000000000000:ℝ):ℂ))) * x | _ => 0
  let Qz : ℂ := a 0 + ∑ k ∈ Finset.range 14, a (k+1) * z^(k+1)
  have hb1 : Qblock 1 = (((((9652939:ℝ)/12240000:ℝ):ℂ)) + ((((925046661:ℝ)/5440000000:ℝ):ℂ)) * h + ((((-69225168480181:ℝ)/816000000000000:ℝ):ℂ)) * h^2 + ((((2759208727459413539:ℝ)/97920000000000000000:ℝ):ℂ)) * h^3 + ((((-28585993339275091049239:ℝ)/4896000000000000000000000:ℝ):ℂ)) * h^4 + ((((31357495147407615998779241:ℝ)/97920000000000000000000000000:ℝ):ℂ)) * h^5 + ((((238758788071933275192992441561:ℝ)/822528000000000000000000000000000:ℝ):ℂ)) * h^6 + ((((-230159444428036754335773730785642733:ℝ)/1645056000000000000000000000000000000000:ℝ):ℂ)) * h^7 + ((((1894661520925498743754250812533274497683:ℝ)/49351680000000000000000000000000000000000000:ℝ):ℂ)) * h^8 + ((((-109800311714790319243130338112202691632755029:ℝ)/14805504000000000000000000000000000000000000000000:ℝ):ℂ)) * h^9 + ((((1593007257652498342445064246707642278680045269633:ℝ)/1628605440000000000000000000000000000000000000000000000:ℝ):ℂ)) * h^10 + ((((-647079065855484123017763943406880839054130692963891:ℝ)/13028843520000000000000000000000000000000000000000000000000:ℝ):ℂ)) * h^11 + ((((-450245409743195559572272470458317019279524807377945826423:ℝ)/25406244864000000000000000000000000000000000000000000000000000000:ℝ):ℂ)) * h^12 + ((((-10420437639846738120421771902399560314096335741238324515973781:ℝ)/567103680000000000000000000000000000000000000000000000000000000000:ℝ):ℂ)) * h^13 + ((((-39828807489803586078036074621851321580900344041875390546669:ℝ)/58378320000000000000000000000000000000000000000000000000000000000:ℝ):ℂ)) * h^14) := by
    dsimp only [Qblock]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
    dsimp only [T,Qpole,l]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial_zero, Nat.cast_one, div_one, pow_zero, mul_one, zero_add]
    push_cast
    ring_nf
  have hb3 : Qblock 3 = (((((1541869243:ℝ)/18283320000:ℝ):ℂ)) + ((((-22561353235397:ℝ)/182833200000000:ℝ):ℂ)) * h + ((((4810082832713969:ℝ)/101574000000000000:ℝ):ℂ)) * h^2 + ((((-663309687182327239:ℝ)/225720000000000000000:ℝ):ℂ)) * h^3 + ((((-8845357721226880083673:ℝ)/1881000000000000000000000:ℝ):ℂ)) * h^4 + ((((15432710647280696571810263:ℝ)/6270000000000000000000000000:ℝ):ℂ)) * h^5 + ((((-225775585160635177574258768153:ℝ)/329175000000000000000000000000000:ℝ):ℂ)) * h^6 + ((((3036143582691077906272858051915949:ℝ)/26334000000000000000000000000000000000:ℝ):ℂ)) * h^7 + ((((-2980532180302523728099314074352288601:ℝ)/526680000000000000000000000000000000000000:ℝ):ℂ)) * h^8 + ((((-841411550054765379935731275491245169217089:ℝ)/237006000000000000000000000000000000000000000000:ℝ):ℂ)) * h^9 + ((((6997401926448543166201087557914096534730036059:ℝ)/4740120000000000000000000000000000000000000000000000:ℝ):ℂ)) * h^10 + ((((-185176696365199366757792609338470379877073954083041:ℝ)/521413200000000000000000000000000000000000000000000000000:ℝ):ℂ)) * h^11 + ((((50286624192723516906652774729269033047410912557926102711:ℝ)/813404592000000000000000000000000000000000000000000000000000000:ℝ):ℂ)) * h^12 + ((((-333045146435690258396081802781076628775883701380329156325313:ℝ)/13014473472000000000000000000000000000000000000000000000000000000:ℝ):ℂ)) * h^13 + ((((-12435007226634856299836846495432150692565362083279:ℝ)/15640625000000000000000000000000000000000000000000000000:ℝ):ℂ)) * h^14) := by
    dsimp only [Qblock]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
    dsimp only [T,Qpole,l]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial_zero, Nat.cast_one, div_one, pow_zero, mul_one, zero_add]
    push_cast
    ring_nf
  have hb5 : Qblock 5 = (((((-479612363:ℝ)/6122480000:ℝ):ℂ)) + ((((-435741570931:ℝ)/28257600000000:ℝ):ℂ)) * h + ((((3473094225811507:ℝ)/94192000000000000:ℝ):ℂ)) * h^2 + ((((-74963407745472323211:ℝ)/3767680000000000000000:ℝ):ℂ)) * h^3 + ((((9650118203465322537508027:ℝ)/1695456000000000000000000000:ℝ):ℂ)) * h^4 + ((((-793455772679757751064408933:ℝ)/1169280000000000000000000000000:ℝ):ℂ)) * h^5 + ((((-60308856254937678020401071053377:ℝ)/339091200000000000000000000000000000:ℝ):ℂ)) * h^6 + ((((69553808800751438342406159341107022141:ℝ)/569673216000000000000000000000000000000000:ℝ):ℂ)) * h^7 + ((((-639283854672556039423170522423563363808631:ℝ)/17090196480000000000000000000000000000000000000:ℝ):ℂ)) * h^8 + ((((13061616583884390112120319059329502961178215663:ℝ)/1709019648000000000000000000000000000000000000000000:ℝ):ℂ)) * h^9 + ((((-580294188368102372309394410884059924774202782164597:ℝ)/563976483840000000000000000000000000000000000000000000000:ℝ):ℂ)) * h^10 + ((((370040437882919280987851484425545646880139378580368309:ℝ)/7519686451200000000000000000000000000000000000000000000000000:ℝ):ℂ)) * h^11 + ((((17166103048108564996409244123983599381499872291616596147043:ℝ)/977559238656000000000000000000000000000000000000000000000000000000:ℝ):ℂ)) * h^12 + ((((-380026885233439503528899168788989984637310376814779879371149333:ℝ)/10997541434880000000000000000000000000000000000000000000000000000000:ℝ):ℂ)) * h^13 + ((((-71558879971283978360570585032375960836832095506559700073833:ℝ)/78553867392000000000000000000000000000000000000000000000000000000:ℝ):ℂ)) * h^14) := by
    dsimp only [Qblock]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
    dsimp only [T,Qpole,l]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial_zero, Nat.cast_one, div_one, pow_zero, mul_one, zero_add]
    push_cast
    ring_nf
  have hb7 : Qblock 7 = (((((-295997071:ℝ)/1856652000:ℝ):ℂ)) + ((((157991492027:ℝ)/1856652000000:ℝ):ℂ)) * h + ((((-16882053783671:ℝ)/928326000000000:ℝ):ℂ)) * h^2 + ((((-4191971475601457:ℝ)/898380000000000000:ℝ):ℂ)) * h^3 + ((((2902111124131748886571:ℝ)/556995600000000000000000:ℝ):ℂ)) * h^4 + ((((-60425244798782520398192951:ℝ)/27849780000000000000000000000:ℝ):ℂ)) * h^5 + ((((949946047647391358460251126771:ℝ)/1670986800000000000000000000000000:ℝ):ℂ)) * h^6 + ((((-10899293552467738550732893058573111:ℝ)/116969076000000000000000000000000000000:ℝ):ℂ)) * h^7 + ((((119700088679524185984388248928343914793:ℝ)/28072578240000000000000000000000000000000000:ℝ):ℂ)) * h^8 + ((((2434225112267667483726754479615713081807129:ℝ)/842177347200000000000000000000000000000000000000:ℝ):ℂ)) * h^9 + ((((-1054920481677462139799204784323576752753037308399:ℝ)/926395081920000000000000000000000000000000000000000000:ℝ):ℂ)) * h^10 + ((((2339812104517707199560102760594009566365118347353769:ℝ)/9263950819200000000000000000000000000000000000000000000000:ℝ):ℂ)) * h^11 + ((((-558380399903277975912357541487858634714197205292628493337:ℝ)/14451763277952000000000000000000000000000000000000000000000000000:ℝ):ℂ)) * h^12 + ((((-6570345597938386506166856940644192536325025936449221094747589191:ℝ)/144517632779520000000000000000000000000000000000000000000000000000000:ℝ):ℂ)) * h^13 + ((((-1127233370477741462190750193408470923484037:ℝ)/1095733701562500000000000000000000000000000000000:ℝ):ℂ)) * h^14) := by
    dsimp only [Qblock]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
    dsimp only [T,Qpole,l]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial_zero, Nat.cast_one, div_one, pow_zero, mul_one, zero_add]
    push_cast
    ring_nf
  have hQsumP : Qsum = ((((((203032441537:ℝ)/234184860000:ℝ):ℂ))) + (((((689543648492513:ℝ)/2828813553720000:ℝ):ℂ))) * x + ((((((11136731513179:ℝ)/60047400000000:ℝ):ℂ))) + (((((-5897889305606433937:ℝ)/28288135537200000000:ℝ):ℂ))) * x) * h + ((((((-146164093089803101:ℝ)/1200948000000000000:ℝ):ℂ))) + (((((1030017114464104356649:ℝ)/15715630854000000000000:ℝ):ℂ))) * x) * h^2 + ((((((1732053947725677059711:ℝ)/36028440000000000000000:ℝ):ℂ))) + (((((1946153581677231828151:ℝ)/1126568520000000000000000:ℝ):ℂ))) * x) * h^3 + ((((((-27694812687268578678708871:ℝ)/2401896000000000000000000000:ℝ):ℂ))) + (((((-2884915654344782906659317733:ℝ)/291030201000000000000000000000:ℝ):ℂ))) * x) * h^4 + ((((((2481789956309953476980892223:ℝ)/2484720000000000000000000000000:ℝ):ℂ))) + (((((13477731353646523344472330484369:ℝ)/2910302010000000000000000000000000:ℝ):ℂ))) * x) * h^5 + ((((((2023913797053554672493280176885563:ℝ)/4323412800000000000000000000000000000:ℝ):ℂ))) + (((((-54759247047621215219317110001806929:ℝ)/43654530150000000000000000000000000000:ℝ):ℂ))) * x) * h^6 + ((((((-79292606217519588268612645685434317049:ℝ)/302638896000000000000000000000000000000000:ℝ):ℂ))) + (((((2548241690005517472760915936572352735187:ℝ)/12223268442000000000000000000000000000000000:ℝ):ℂ))) * x) * h^7 + ((((((5505424475780465943668793353645991038151637:ℝ)/72633335040000000000000000000000000000000000000:ℝ):ℂ))) + (((((-3638761545984925161229714379666864387842507:ℝ)/366698053260000000000000000000000000000000000000:ℝ):ℂ))) * x) * h^8 + ((((((-164067110105384313137805571561542737082764731817:ℝ)/10895000256000000000000000000000000000000000000000000:ℝ):ℂ))) + (((((-177130691149508532027229034981411338197591976783:ℝ)/27502353994500000000000000000000000000000000000000000:ℝ):ℂ))) * x) * h^9 + ((((((106905749600322211506854434474427271198615965550709:ℝ)/53264445696000000000000000000000000000000000000000000000:ℝ):ℂ))) + (((((2876685607185053861838253383456287788819180667350621:ℝ)/1100094159780000000000000000000000000000000000000000000000:ℝ):ℂ))) * x) * h^10 + ((((((-2369927164717816155713019211242772843027840328436932209:ℝ)/23969000563200000000000000000000000000000000000000000000000000:ℝ):ℂ))) + (((((-18384970268185641782613121943611365857021374321707971851:ℝ)/30252589393950000000000000000000000000000000000000000000000000:ℝ):ℂ))) * x) * h^11 + ((((((-263850424675940135182629119227880149893402150082565314532489:ℝ)/7478328175718400000000000000000000000000000000000000000000000000000:ℝ):ℂ))) + (((((18964439146320131449326506324016004509146896696947286500537509:ℝ)/188776157818248000000000000000000000000000000000000000000000000000000:ℝ):ℂ))) * x) * h^12 + ((((((94535329105153678448612483837655059092672162792679282171232197849:ℝ)/5842443887280000000000000000000000000000000000000000000000000000000000:ℝ):ℂ))) + (((((75033257305497036593671313934158985484928486037362324733139356353:ℝ)/3775523156364960000000000000000000000000000000000000000000000000000000:ℝ):ℂ))) * x) * h^13 + ((((((2807068220781917645932069222064503518370717588095652274099249:ℝ)/12274041780000000000000000000000000000000000000000000000000000000000:ℝ):ℂ))) + (((((2560753127021059978787102221626302856300546850679314249:ℝ)/10957337015625000000000000000000000000000000000000000000000000:ℝ):ℂ))) * x) * h^14) := by
    dsimp only [Qsum]
    rw [hb1, hb3, hb5, hb7]
    push_cast
    ring_nf
  have hQeq : Qsum = Qz := by
    rw [hQsumP]
    dsimp only [Qz, z, a]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
    push_cast
    ring_nf
    simp only [Ipow_0_z8m4, Ipow_1_z8m4, Ipow_2_z8m4, Ipow_3_z8m4, Ipow_4_z8m4, Ipow_5_z8m4, Ipow_6_z8m4, Ipow_7_z8m4, Ipow_8_z8m4, Ipow_9_z8m4, Ipow_10_z8m4, Ipow_11_z8m4, Ipow_12_z8m4, Ipow_13_z8m4, Ipow_14_z8m4, Ipow_15_z8m4, Ipow_16_z8m4, Ipow_17_z8m4, Ipow_18_z8m4, Ipow_19_z8m4]
    ring
  let d : ℕ → ℂ := fun m => Complex.exp (-(h * ((Real.log (((m:ℕ):ℝ)):ℝ):ℂ))) - T m
  let D : ℕ → ℂ := fun a =>
    ((∑ n ∈ Finset.range 3, (1/(((8*n+a:ℕ):ℂ))) * d (8*n+a)) +
      ((1/(((24+a:ℕ):ℂ))) * d (24+a)) / 2 +
      ((8:ℂ)/12) * ((1+h) * ((1/((((24+a:ℕ):ℂ)^2))) * d (24+a))) +
      (1/8:ℂ) * (d (24+a) / h))
  have hblock : ∀ a : ℕ, 0 < a → Hexp a - Qblock a = D a + 1/(8*h) := by
    intro a hapos
    have hMpos : 0 < 24 + a := by omega
    have hMne : (((24+a:ℕ):ℂ)) ≠ 0 := by
      have : (24+a:ℕ) ≠ 0 := by omega
      exact_mod_cast this
    have hMne2 : ((((24+a:ℕ):ℂ)^2)) ≠ 0 := pow_ne_zero 2 hMne
    have hsumdiff : (∑ n ∈ Finset.range 3, (1/(((8*n+a:ℕ):ℂ))) * Complex.exp (-(h) * ((Real.log (((8*n+a:ℕ):ℝ)):ℝ):ℂ)))
        - (∑ n ∈ Finset.range 3, (1/(((8*n+a:ℕ):ℂ))) * T (8*n+a))
        = ∑ n ∈ Finset.range 3, (1/(((8*n+a:ℕ):ℂ))) * (Complex.exp (-(h) * ((Real.log (((8*n+a:ℕ):ℝ)):ℝ):ℂ)) - T (8*n+a)) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl (fun n hn => ?_); ring
    have hQrep : Qpole (24+a) = (T (24+a) - 1) / h := by
      rw [eq_div_iff hne]
      simpa [mul_comm] using hQpole_rel (24+a)
    have hrearr : ((∑ n ∈ Finset.range 3, (1/(((8*n+a:ℕ):ℂ))) * Complex.exp (-(h) * ((Real.log (((8*n+a:ℕ):ℝ)):ℝ):ℂ)))
          + ((1/(((24+a:ℕ):ℂ))) * Complex.exp (-(h) * ((Real.log (((24+a:ℕ):ℝ)):ℝ):ℂ))) / 2
          + ((8:ℂ)/12) * ((1+h) * ((1/((((24+a:ℕ):ℂ)^2))) * Complex.exp (-(h) * ((Real.log (((24+a:ℕ):ℝ)):ℝ):ℂ))))
          + Complex.exp (-(h) * ((Real.log (((24+a:ℕ):ℝ)):ℝ):ℂ)) / (8*h))
        - ((∑ n ∈ Finset.range 3, (1/(((8*n+a:ℕ):ℂ))) * T (8*n+a))
          + ((1/(((24+a:ℕ):ℂ))) * T (24+a)) / 2
          + ((8:ℂ)/12) * ((1+h) * ((1/((((24+a:ℕ):ℂ)^2))) * T (24+a)))
          + (1/8:ℂ) * Qpole (24+a))
        = ((∑ n ∈ Finset.range 3, (1/(((8*n+a:ℕ):ℂ))) * Complex.exp (-(h) * ((Real.log (((8*n+a:ℕ):ℝ)):ℝ):ℂ)))
            - (∑ n ∈ Finset.range 3, (1/(((8*n+a:ℕ):ℂ))) * T (8*n+a)))
          + (((1/(((24+a:ℕ):ℂ))) * Complex.exp (-(h) * ((Real.log (((24+a:ℕ):ℝ)):ℝ):ℂ))) / 2
             - ((1/(((24+a:ℕ):ℂ))) * T (24+a)) / 2)
          + (((8:ℂ)/12) * ((1+h) * ((1/((((24+a:ℕ):ℂ)^2))) * Complex.exp (-(h) * ((Real.log (((24+a:ℕ):ℝ)):ℝ):ℂ))))
             - ((8:ℂ)/12) * ((1+h) * ((1/((((24+a:ℕ):ℂ)^2))) * T (24+a))))
          + (Complex.exp (-(h) * ((Real.log (((24+a:ℕ):ℝ)):ℝ):ℂ)) / (8*h) - (1/8:ℂ) * Qpole (24+a)) := by abel
    dsimp only [Hexp,Qblock,D,d]
    rw [hrearr, hsumdiff, hQrep]
    set SD : ℂ := ∑ n ∈ Finset.range 3, (1/(((8*n+a:ℕ):ℂ))) * (Complex.exp (-(h) * ((Real.log (((8*n+a:ℕ):ℝ)):ℝ):ℂ)) - T (8*n+a)) with hSD
    rw [hSD]
    field_simp [hne, hMne, hMne2] <;> ring_nf
  have hEdiff : Eorig - Qsum = D 1 - D 5 + x * (D 3 - D 7) := by
    rw [hE_exp]
    dsimp only [Qsum]
    have hb1 := hblock 1 (by norm_num)
    have hb5 := hblock 5 (by norm_num)
    have hb3 := hblock 3 (by norm_num)
    have hb7 := hblock 7 (by norm_num)
    have hH1 : Hexp 1 = Qblock 1 + D 1 + 1/(8*h) := by linear_combination hb1
    have hH5 : Hexp 5 = Qblock 5 + D 5 + 1/(8*h) := by linear_combination hb5
    have hH3 : Hexp 3 = Qblock 3 + D 3 + 1/(8*h) := by linear_combination hb3
    have hH7 : Hexp 7 = Qblock 7 + D 7 + 1/(8*h) := by linear_combination hb7
    rw [hH1, hH5, hH3, hH7]
    ring

  have hlog1 : |Real.log 1 - l 1| ≤ 1/10000 := by simp [l]
  have hlog3 : |Real.log 3 - l 3| ≤ 1/10000 := by rw [show l 3 = (((5493:ℝ)/5000)) by norm_num [l]]; exact log3_z8m4
  have hlog5 : |Real.log 5 - l 5| ≤ 1/10000 := by rw [show l 5 = (((8047:ℝ)/5000)) by norm_num [l]]; exact log5_z8m4
  have hlog7 : |Real.log 7 - l 7| ≤ 1/10000 := by rw [show l 7 = (((19459:ℝ)/10000)) by norm_num [l]]; exact log7_z8m4
  have hlog9 : |Real.log 9 - l 9| ≤ 1/10000 := by rw [show l 9 = (((5493:ℝ)/2500)) by norm_num [l]]; exact log9_z8m4
  have hlog11 : |Real.log 11 - l 11| ≤ 1/10000 := by rw [show l 11 = (((23979:ℝ)/10000)) by norm_num [l]]; exact log11_z8m4
  have hlog13 : |Real.log 13 - l 13| ≤ 1/10000 := by rw [show l 13 = (((25649:ℝ)/10000)) by norm_num [l]]; exact log13_z8m4
  have hlog15 : |Real.log 15 - l 15| ≤ 1/10000 := by rw [show l 15 = (((27081:ℝ)/10000)) by norm_num [l]]; exact log15_z8m4
  have hlog17 : |Real.log 17 - l 17| ≤ 1/10000 := by rw [show l 17 = (((7083:ℝ)/2500)) by norm_num [l]]; exact log17_z8m4
  have hlog19 : |Real.log 19 - l 19| ≤ 1/10000 := by rw [show l 19 = (((7361:ℝ)/2500)) by norm_num [l]]; exact log19_z8m4
  have hlog21 : |Real.log 21 - l 21| ≤ 1/10000 := by rw [show l 21 = (((6089:ℝ)/2000)) by norm_num [l]]; exact log21_z8m4
  have hlog23 : |Real.log 23 - l 23| ≤ 1/10000 := by rw [show l 23 = (((6271:ℝ)/2000)) by norm_num [l]]; exact log23_z8m4
  have hlog25 : |Real.log 25 - l 25| ≤ 1/10000 := by rw [show l 25 = (((32189:ℝ)/10000)) by norm_num [l]]; exact log25_z8m4
  have hlog27 : |Real.log 27 - l 27| ≤ 1/10000 := by rw [show l 27 = (((16479:ℝ)/5000)) by norm_num [l]]; exact log27_z8m4
  have hlog29 : |Real.log 29 - l 29| ≤ 1/10000 := by rw [show l 29 = (((33673:ℝ)/10000)) by norm_num [l]]; exact log29_z8m4
  have hlog31 : |Real.log 31 - l 31| ≤ 1/10000 := by rw [show l 31 = (((1717:ℝ)/500)) by norm_num [l]]; exact log31_z8m4
  have hR : ‖h‖ ≤ 9/8 := by rw [hdef]; exact norm_h_le_z8m4 s hs0 hs1 ht0 ht1
  have hsR : ‖s‖ ≤ 3/2 := norm_s_le_z8m4 s hs0 hs1 ht0 ht1
  have hd_m : ∀ m : ℕ, (m = 1 ∨ m = 3 ∨ m = 5 ∨ m = 7 ∨ m = 9 ∨ m = 11 ∨ m = 13 ∨ m = 15 ∨ m = 17 ∨ m = 19 ∨ m = 21 ∨ m = 23 ∨ m = 25 ∨ m = 27 ∨ m = 29 ∨ m = 31) → ‖d m‖ ≤ ‖h‖ * (1/16) := by
    intro m hm
    have hδ : |Real.log m - l m| ≤ 1/10000 := by
      rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · simpa using hlog1
      · simpa using hlog3
      · simpa using hlog5
      · simpa using hlog7
      · simpa using hlog9
      · simpa using hlog11
      · simpa using hlog13
      · simpa using hlog15
      · simpa using hlog17
      · simpa using hlog19
      · simpa using hlog21
      · simpa using hlog23
      · simpa using hlog25
      · simpa using hlog27
      · simpa using hlog29
      · simpa using hlog31
    have hl : |l m| ≤ 3851/1000 := by
      rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num [l]
    have hl4 : |l m| ≤ 4 := by linarith
    have hL : |Real.log m| ≤ 4 := by
      have hd1 := abs_le.mp hδ
      have hl1 := abs_le.mp hl
      rw [abs_le]; constructor <;> linarith [hd1.1, hd1.2, hl1.1, hl1.2]
    dsimp only [d]
    exact exp_taylor14_q8_factor_z8m4 h (Real.log m) (l m) hR hL hl4 hδ
  have hd_1 : ‖d 1‖ ≤ ‖h‖*(1/16) := hd_m 1 (by simp)
  have hd_3 : ‖d 3‖ ≤ ‖h‖*(1/16) := hd_m 3 (by simp)
  have hd_5 : ‖d 5‖ ≤ ‖h‖*(1/16) := hd_m 5 (by simp)
  have hd_7 : ‖d 7‖ ≤ ‖h‖*(1/16) := hd_m 7 (by simp)
  have hd_9 : ‖d 9‖ ≤ ‖h‖*(1/16) := hd_m 9 (by simp)
  have hd_11 : ‖d 11‖ ≤ ‖h‖*(1/16) := hd_m 11 (by simp)
  have hd_13 : ‖d 13‖ ≤ ‖h‖*(1/16) := hd_m 13 (by simp)
  have hd_15 : ‖d 15‖ ≤ ‖h‖*(1/16) := hd_m 15 (by simp)
  have hd_17 : ‖d 17‖ ≤ ‖h‖*(1/16) := hd_m 17 (by simp)
  have hd_19 : ‖d 19‖ ≤ ‖h‖*(1/16) := hd_m 19 (by simp)
  have hd_21 : ‖d 21‖ ≤ ‖h‖*(1/16) := hd_m 21 (by simp)
  have hd_23 : ‖d 23‖ ≤ ‖h‖*(1/16) := hd_m 23 (by simp)
  have hd_25 : ‖d 25‖ ≤ ‖h‖*(1/16) := hd_m 25 (by simp)
  have hd_27 : ‖d 27‖ ≤ ‖h‖*(1/16) := hd_m 27 (by simp)
  have hd_29 : ‖d 29‖ ≤ ‖h‖*(1/16) := hd_m 29 (by simp)
  have hd_31 : ‖d 31‖ ≤ ‖h‖*(1/16) := hd_m 31 (by simp)
  have hD_bound : ‖D 1 - D 5 + x * (D 3 - D 7)‖ ≤ 97/500 := by
    have h1 := norm_add_le (D 1 - D 5) (x * (D 3 - D 7))
    have h2 := norm_sub_le (D 1) (D 5)
    have h3 := norm_sub_le (D 3) (D 7)
    have hmul : ‖x * (D 3 - D 7)‖ = ‖D 3 - D 7‖ := by rw [norm_mul, hxnorm, one_mul]
    have hD1 : ‖D 1‖ ≤ 23/250 := by
      have hb : ‖D 1‖ ≤ ‖h‖ * (1/16) * (1/1 + 1/9 + 1/17 + 1/50 + 1/(25^2)) + 1/128 := by
        have n0 : ‖(1/(((1:ℕ):ℂ))) * d 1‖ ≤ ‖h‖*(1/16)*(1/1) := by
                  simp only [norm_mul, norm_div, norm_one, Complex.norm_natCast]; norm_num; nlinarith [hd_1, norm_nonneg h]
        have n1 : ‖(1/(((9:ℕ):ℂ))) * d 9‖ ≤ ‖h‖*(1/16)*(1/9) := by
                  simp only [norm_mul, norm_div, norm_one, Complex.norm_natCast]; norm_num; nlinarith [hd_9, norm_nonneg h]
        have n2 : ‖(1/(((17:ℕ):ℂ))) * d 17‖ ≤ ‖h‖*(1/16)*(1/17) := by
                  simp only [norm_mul, norm_div, norm_one, Complex.norm_natCast]; norm_num; nlinarith [hd_17, norm_nonneg h]
        have nhalf : ‖((1/(((25:ℕ):ℂ))) * d 25) / 2‖ ≤ ‖h‖*(1/16)*(1/50) := by
          simp only [norm_div, norm_mul, norm_one, Complex.norm_natCast, Complex.norm_ofNat]; norm_num; nlinarith [hd_25, norm_nonneg h]
        have hB2 : ‖((8:ℂ)/12) * ((1+h) * ((1/(((( 25:ℕ):ℂ)^2))) * d 25))‖ ≤ ‖h‖*(1/16)*(1/(25^2)) := by
          have hs1 : ‖(1:ℂ)+h‖ = ‖s‖ := by rw [show (1:ℂ)+h = s by rw [hdef]; ring]
          simp only [norm_mul, norm_div, norm_one, norm_pow, Complex.norm_natCast, Complex.norm_ofNat, hs1]
          norm_num
          nlinarith [hd_25, hsR, norm_nonneg h, norm_nonneg (d 25)]
        have hpole : ‖(1/8:ℂ) * (d 25 / h)‖ ≤ 1/128 := by
          have hhpos : 0 < ‖h‖ := norm_pos_iff.mpr hne
          have hratio : ‖d 25‖ / ‖h‖ ≤ 1/16 := by rw [div_le_iff₀ hhpos]; nlinarith [hd_25]
          simp only [norm_mul, norm_div, norm_one, Complex.norm_ofNat]
          change (1/8 : ℝ) * (‖d 25‖ / ‖h‖) ≤ 1/128
          calc (1/8 : ℝ) * (‖d 25‖ / ‖h‖) ≤ (1/8) * (1/16) := by nlinarith
            _ = 1/128 := by norm_num
        rw [show D 1 = ((1/(((1:ℕ):ℂ)))*d 1 + (1/(((9:ℕ):ℂ)))*d 9 + (1/(((17:ℕ):ℂ)))*d 17) + ((1/(((25:ℕ):ℂ))) * d 25) / 2 + ((8:ℂ)/12) * ((1+h) * ((1/(((( 25:ℕ):ℂ)^2))) * d 25)) + (1/8:ℂ) * (d 25 / h) by dsimp only [D]; simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add] <;> ring]
        have t1 := norm_add_le (((1/(((1:ℕ):ℂ)))*d 1 + (1/(((9:ℕ):ℂ)))*d 9 + (1/(((17:ℕ):ℂ)))*d 17) + ((1/(((25:ℕ):ℂ))) * d 25) / 2 + ((8:ℂ)/12) * ((1+h) * ((1/(((( 25:ℕ):ℂ)^2))) * d 25))) ((1/8:ℂ) * (d 25 / h))
        have t2 := norm_add_le (((1/(((1:ℕ):ℂ)))*d 1 + (1/(((9:ℕ):ℂ)))*d 9 + (1/(((17:ℕ):ℂ)))*d 17) + ((1/(((25:ℕ):ℂ))) * d 25) / 2) (((8:ℂ)/12) * ((1+h) * ((1/(((( 25:ℕ):ℂ)^2))) * d 25)))
        have t3 := norm_add_le ((1/(((1:ℕ):ℂ)))*d 1 + (1/(((9:ℕ):ℂ)))*d 9 + (1/(((17:ℕ):ℂ)))*d 17) (((1/(((25:ℕ):ℂ))) * d 25) / 2)
        have t4 := norm_add_le ((1/(((1:ℕ):ℂ)))*d 1 + (1/(((9:ℕ):ℂ)))*d 9) ((1/(((17:ℕ):ℂ)))*d 17)
        have t5 := norm_add_le ((1/(((1:ℕ):ℂ)))*d 1) ((1/(((9:ℕ):ℂ)))*d 9)
        nlinarith [t1,t2,t3,t4,t5,n0,n1,n2,nhalf,hB2,hpole,norm_nonneg h]
      have hR' := hR
      have hh := norm_nonneg h
      nlinarith [hb, hR', hh]

    have hD5 : ‖D 5‖ ≤ 4/125 := by
      have hb : ‖D 5‖ ≤ ‖h‖ * (1/16) * (1/5 + 1/13 + 1/21 + 1/58 + 1/(29^2)) + 1/128 := by
        have n0 : ‖(1/(((5:ℕ):ℂ))) * d 5‖ ≤ ‖h‖*(1/16)*(1/5) := by
                  simp only [norm_mul, norm_div, norm_one, Complex.norm_natCast]; norm_num; nlinarith [hd_5, norm_nonneg h]
        have n1 : ‖(1/(((13:ℕ):ℂ))) * d 13‖ ≤ ‖h‖*(1/16)*(1/13) := by
                  simp only [norm_mul, norm_div, norm_one, Complex.norm_natCast]; norm_num; nlinarith [hd_13, norm_nonneg h]
        have n2 : ‖(1/(((21:ℕ):ℂ))) * d 21‖ ≤ ‖h‖*(1/16)*(1/21) := by
                  simp only [norm_mul, norm_div, norm_one, Complex.norm_natCast]; norm_num; nlinarith [hd_21, norm_nonneg h]
        have nhalf : ‖((1/(((29:ℕ):ℂ))) * d 29) / 2‖ ≤ ‖h‖*(1/16)*(1/58) := by
          simp only [norm_div, norm_mul, norm_one, Complex.norm_natCast, Complex.norm_ofNat]; norm_num; nlinarith [hd_29, norm_nonneg h]
        have hB2 : ‖((8:ℂ)/12) * ((1+h) * ((1/(((( 29:ℕ):ℂ)^2))) * d 29))‖ ≤ ‖h‖*(1/16)*(1/(29^2)) := by
          have hs1 : ‖(1:ℂ)+h‖ = ‖s‖ := by rw [show (1:ℂ)+h = s by rw [hdef]; ring]
          simp only [norm_mul, norm_div, norm_one, norm_pow, Complex.norm_natCast, Complex.norm_ofNat, hs1]
          norm_num
          nlinarith [hd_29, hsR, norm_nonneg h, norm_nonneg (d 29)]
        have hpole : ‖(1/8:ℂ) * (d 29 / h)‖ ≤ 1/128 := by
          have hhpos : 0 < ‖h‖ := norm_pos_iff.mpr hne
          have hratio : ‖d 29‖ / ‖h‖ ≤ 1/16 := by rw [div_le_iff₀ hhpos]; nlinarith [hd_29]
          simp only [norm_mul, norm_div, norm_one, Complex.norm_ofNat]
          change (1/8 : ℝ) * (‖d 29‖ / ‖h‖) ≤ 1/128
          calc (1/8 : ℝ) * (‖d 29‖ / ‖h‖) ≤ (1/8) * (1/16) := by nlinarith
            _ = 1/128 := by norm_num
        rw [show D 5 = ((1/(((5:ℕ):ℂ)))*d 5 + (1/(((13:ℕ):ℂ)))*d 13 + (1/(((21:ℕ):ℂ)))*d 21) + ((1/(((29:ℕ):ℂ))) * d 29) / 2 + ((8:ℂ)/12) * ((1+h) * ((1/(((( 29:ℕ):ℂ)^2))) * d 29)) + (1/8:ℂ) * (d 29 / h) by dsimp only [D]; simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add] <;> ring]
        have t1 := norm_add_le (((1/(((5:ℕ):ℂ)))*d 5 + (1/(((13:ℕ):ℂ)))*d 13 + (1/(((21:ℕ):ℂ)))*d 21) + ((1/(((29:ℕ):ℂ))) * d 29) / 2 + ((8:ℂ)/12) * ((1+h) * ((1/(((( 29:ℕ):ℂ)^2))) * d 29))) ((1/8:ℂ) * (d 29 / h))
        have t2 := norm_add_le (((1/(((5:ℕ):ℂ)))*d 5 + (1/(((13:ℕ):ℂ)))*d 13 + (1/(((21:ℕ):ℂ)))*d 21) + ((1/(((29:ℕ):ℂ))) * d 29) / 2) (((8:ℂ)/12) * ((1+h) * ((1/(((( 29:ℕ):ℂ)^2))) * d 29)))
        have t3 := norm_add_le ((1/(((5:ℕ):ℂ)))*d 5 + (1/(((13:ℕ):ℂ)))*d 13 + (1/(((21:ℕ):ℂ)))*d 21) (((1/(((29:ℕ):ℂ))) * d 29) / 2)
        have t4 := norm_add_le ((1/(((5:ℕ):ℂ)))*d 5 + (1/(((13:ℕ):ℂ)))*d 13) ((1/(((21:ℕ):ℂ)))*d 21)
        have t5 := norm_add_le ((1/(((5:ℕ):ℂ)))*d 5) ((1/(((13:ℕ):ℂ)))*d 13)
        nlinarith [t1,t2,t3,t4,t5,n0,n1,n2,nhalf,hB2,hpole,norm_nonneg h]
      have hR' := hR
      have hh := norm_nonneg h
      nlinarith [hb, hR', hh]

    have hD3 : ‖D 3‖ ≤ 43/1000 := by
      have hb : ‖D 3‖ ≤ ‖h‖ * (1/16) * (1/3 + 1/11 + 1/19 + 1/54 + 1/(27^2)) + 1/128 := by
        have n0 : ‖(1/(((3:ℕ):ℂ))) * d 3‖ ≤ ‖h‖*(1/16)*(1/3) := by
                  simp only [norm_mul, norm_div, norm_one, Complex.norm_natCast]; norm_num; nlinarith [hd_3, norm_nonneg h]
        have n1 : ‖(1/(((11:ℕ):ℂ))) * d 11‖ ≤ ‖h‖*(1/16)*(1/11) := by
                  simp only [norm_mul, norm_div, norm_one, Complex.norm_natCast]; norm_num; nlinarith [hd_11, norm_nonneg h]
        have n2 : ‖(1/(((19:ℕ):ℂ))) * d 19‖ ≤ ‖h‖*(1/16)*(1/19) := by
                  simp only [norm_mul, norm_div, norm_one, Complex.norm_natCast]; norm_num; nlinarith [hd_19, norm_nonneg h]
        have nhalf : ‖((1/(((27:ℕ):ℂ))) * d 27) / 2‖ ≤ ‖h‖*(1/16)*(1/54) := by
          simp only [norm_div, norm_mul, norm_one, Complex.norm_natCast, Complex.norm_ofNat]; norm_num; nlinarith [hd_27, norm_nonneg h]
        have hB2 : ‖((8:ℂ)/12) * ((1+h) * ((1/(((( 27:ℕ):ℂ)^2))) * d 27))‖ ≤ ‖h‖*(1/16)*(1/(27^2)) := by
          have hs1 : ‖(1:ℂ)+h‖ = ‖s‖ := by rw [show (1:ℂ)+h = s by rw [hdef]; ring]
          simp only [norm_mul, norm_div, norm_one, norm_pow, Complex.norm_natCast, Complex.norm_ofNat, hs1]
          norm_num
          nlinarith [hd_27, hsR, norm_nonneg h, norm_nonneg (d 27)]
        have hpole : ‖(1/8:ℂ) * (d 27 / h)‖ ≤ 1/128 := by
          have hhpos : 0 < ‖h‖ := norm_pos_iff.mpr hne
          have hratio : ‖d 27‖ / ‖h‖ ≤ 1/16 := by rw [div_le_iff₀ hhpos]; nlinarith [hd_27]
          simp only [norm_mul, norm_div, norm_one, Complex.norm_ofNat]
          change (1/8 : ℝ) * (‖d 27‖ / ‖h‖) ≤ 1/128
          calc (1/8 : ℝ) * (‖d 27‖ / ‖h‖) ≤ (1/8) * (1/16) := by nlinarith
            _ = 1/128 := by norm_num
        rw [show D 3 = ((1/(((3:ℕ):ℂ)))*d 3 + (1/(((11:ℕ):ℂ)))*d 11 + (1/(((19:ℕ):ℂ)))*d 19) + ((1/(((27:ℕ):ℂ))) * d 27) / 2 + ((8:ℂ)/12) * ((1+h) * ((1/(((( 27:ℕ):ℂ)^2))) * d 27)) + (1/8:ℂ) * (d 27 / h) by dsimp only [D]; simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add] <;> ring]
        have t1 := norm_add_le (((1/(((3:ℕ):ℂ)))*d 3 + (1/(((11:ℕ):ℂ)))*d 11 + (1/(((19:ℕ):ℂ)))*d 19) + ((1/(((27:ℕ):ℂ))) * d 27) / 2 + ((8:ℂ)/12) * ((1+h) * ((1/(((( 27:ℕ):ℂ)^2))) * d 27))) ((1/8:ℂ) * (d 27 / h))
        have t2 := norm_add_le (((1/(((3:ℕ):ℂ)))*d 3 + (1/(((11:ℕ):ℂ)))*d 11 + (1/(((19:ℕ):ℂ)))*d 19) + ((1/(((27:ℕ):ℂ))) * d 27) / 2) (((8:ℂ)/12) * ((1+h) * ((1/(((( 27:ℕ):ℂ)^2))) * d 27)))
        have t3 := norm_add_le ((1/(((3:ℕ):ℂ)))*d 3 + (1/(((11:ℕ):ℂ)))*d 11 + (1/(((19:ℕ):ℂ)))*d 19) (((1/(((27:ℕ):ℂ))) * d 27) / 2)
        have t4 := norm_add_le ((1/(((3:ℕ):ℂ)))*d 3 + (1/(((11:ℕ):ℂ)))*d 11) ((1/(((19:ℕ):ℂ)))*d 19)
        have t5 := norm_add_le ((1/(((3:ℕ):ℂ)))*d 3) ((1/(((11:ℕ):ℂ)))*d 11)
        nlinarith [t1,t2,t3,t4,t5,n0,n1,n2,nhalf,hB2,hpole,norm_nonneg h]
      have hR' := hR
      have hh := norm_nonneg h
      nlinarith [hb, hR', hh]

    have hD7 : ‖D 7‖ ≤ 27/1000 := by
      have hb : ‖D 7‖ ≤ ‖h‖ * (1/16) * (1/7 + 1/15 + 1/23 + 1/62 + 1/(31^2)) + 1/128 := by
        have n0 : ‖(1/(((7:ℕ):ℂ))) * d 7‖ ≤ ‖h‖*(1/16)*(1/7) := by
                  simp only [norm_mul, norm_div, norm_one, Complex.norm_natCast]; norm_num; nlinarith [hd_7, norm_nonneg h]
        have n1 : ‖(1/(((15:ℕ):ℂ))) * d 15‖ ≤ ‖h‖*(1/16)*(1/15) := by
                  simp only [norm_mul, norm_div, norm_one, Complex.norm_natCast]; norm_num; nlinarith [hd_15, norm_nonneg h]
        have n2 : ‖(1/(((23:ℕ):ℂ))) * d 23‖ ≤ ‖h‖*(1/16)*(1/23) := by
                  simp only [norm_mul, norm_div, norm_one, Complex.norm_natCast]; norm_num; nlinarith [hd_23, norm_nonneg h]
        have nhalf : ‖((1/(((31:ℕ):ℂ))) * d 31) / 2‖ ≤ ‖h‖*(1/16)*(1/62) := by
          simp only [norm_div, norm_mul, norm_one, Complex.norm_natCast, Complex.norm_ofNat]; norm_num; nlinarith [hd_31, norm_nonneg h]
        have hB2 : ‖((8:ℂ)/12) * ((1+h) * ((1/(((( 31:ℕ):ℂ)^2))) * d 31))‖ ≤ ‖h‖*(1/16)*(1/(31^2)) := by
          have hs1 : ‖(1:ℂ)+h‖ = ‖s‖ := by rw [show (1:ℂ)+h = s by rw [hdef]; ring]
          simp only [norm_mul, norm_div, norm_one, norm_pow, Complex.norm_natCast, Complex.norm_ofNat, hs1]
          norm_num
          nlinarith [hd_31, hsR, norm_nonneg h, norm_nonneg (d 31)]
        have hpole : ‖(1/8:ℂ) * (d 31 / h)‖ ≤ 1/128 := by
          have hhpos : 0 < ‖h‖ := norm_pos_iff.mpr hne
          have hratio : ‖d 31‖ / ‖h‖ ≤ 1/16 := by rw [div_le_iff₀ hhpos]; nlinarith [hd_31]
          simp only [norm_mul, norm_div, norm_one, Complex.norm_ofNat]
          change (1/8 : ℝ) * (‖d 31‖ / ‖h‖) ≤ 1/128
          calc (1/8 : ℝ) * (‖d 31‖ / ‖h‖) ≤ (1/8) * (1/16) := by nlinarith
            _ = 1/128 := by norm_num
        rw [show D 7 = ((1/(((7:ℕ):ℂ)))*d 7 + (1/(((15:ℕ):ℂ)))*d 15 + (1/(((23:ℕ):ℂ)))*d 23) + ((1/(((31:ℕ):ℂ))) * d 31) / 2 + ((8:ℂ)/12) * ((1+h) * ((1/(((( 31:ℕ):ℂ)^2))) * d 31)) + (1/8:ℂ) * (d 31 / h) by dsimp only [D]; simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add] <;> ring]
        have t1 := norm_add_le (((1/(((7:ℕ):ℂ)))*d 7 + (1/(((15:ℕ):ℂ)))*d 15 + (1/(((23:ℕ):ℂ)))*d 23) + ((1/(((31:ℕ):ℂ))) * d 31) / 2 + ((8:ℂ)/12) * ((1+h) * ((1/(((( 31:ℕ):ℂ)^2))) * d 31))) ((1/8:ℂ) * (d 31 / h))
        have t2 := norm_add_le (((1/(((7:ℕ):ℂ)))*d 7 + (1/(((15:ℕ):ℂ)))*d 15 + (1/(((23:ℕ):ℂ)))*d 23) + ((1/(((31:ℕ):ℂ))) * d 31) / 2) (((8:ℂ)/12) * ((1+h) * ((1/(((( 31:ℕ):ℂ)^2))) * d 31)))
        have t3 := norm_add_le ((1/(((7:ℕ):ℂ)))*d 7 + (1/(((15:ℕ):ℂ)))*d 15 + (1/(((23:ℕ):ℂ)))*d 23) (((1/(((31:ℕ):ℂ))) * d 31) / 2)
        have t4 := norm_add_le ((1/(((7:ℕ):ℂ)))*d 7 + (1/(((15:ℕ):ℂ)))*d 15) ((1/(((23:ℕ):ℂ)))*d 23)
        have t5 := norm_add_le ((1/(((7:ℕ):ℂ)))*d 7) ((1/(((15:ℕ):ℂ)))*d 15)
        nlinarith [t1,t2,t3,t4,t5,n0,n1,n2,nhalf,hB2,hpole,norm_nonneg h]
      have hR' := hR
      have hh := norm_nonneg h
      nlinarith [hb, hR', hh]

    linarith [h1,h2,h3,hmul,hD1,hD5,hD3,hD7]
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

  have hLHS : ‖s‖ * ‖s + 1‖ / 12 * (8 : ℝ) ^ (-s.re) *
        (∑ a ∈ (Finset.Icc (1:ℕ) 8 : Finset ℕ), ‖χ a‖ * ((3 : ℝ) + (a : ℝ) / 8) ^ (-s.re - 1)) / (s.re + 1)
        ≤ 23/500 := by
    have hsR := norm_s_le_z8m4 s hs0 hs1 ht0 ht1
    have hs1R := norm_s_add_one_le_z8m4 s hs0 hs1 ht0 ht1
    have hqpow : (8:ℝ)^(-s.re) ≤ (354:ℝ)/1000 := by
      have hle : (8:ℝ)^(-s.re) ≤ (8:ℝ)^(-(1/2:ℝ)) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 8) (by linarith)
      refine hle.trans ?_
      exact rpow_neg_half_le_z8m4 8 (354/1000) (by norm_num) (by norm_num) (by norm_num)
    have hsumχ : (∑ a ∈ (Finset.Icc (1:ℕ) 8 : Finset ℕ), ‖χ a‖ * ((3:ℝ) + (a:ℝ)/8) ^ (-s.re - 1))
        = ((3:ℝ) + (1:ℝ)/8)^(-s.re-1) + ((3:ℝ)+(3:ℝ)/8)^(-s.re-1)
          + ((3:ℝ)+(5:ℝ)/8)^(-s.re-1) + ((3:ℝ)+(7:ℝ)/8)^(-s.re-1) := by
      rw [sum_Icc_8_z8m4]
      simp only [h1,h2,h3val,h4,h5,h6,h7,h8, hxnorm, norm_one, norm_zero, norm_neg, one_mul, zero_mul, add_zero, zero_add] <;> ring
    rw [hsumχ]
    have hbase1 : ((3:ℝ)+(1:ℝ)/8)^(-s.re-1) ≤ (1811:ℝ)/10000 := by
      have hbase : (3:ℝ)+(1:ℝ)/8 = (25:ℝ)/8 := by norm_num
      rw [hbase]
      have hle := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ (25:ℝ)/8) (by linarith : -s.re - 1 ≤ -(3/2:ℝ))
      refine hle.trans ?_
      exact rpow_neg_three_half_le_z8m4 ((25:ℝ)/8) (1811/10000) (by norm_num) (by norm_num) (by norm_num)
    have hbase3 : ((3:ℝ)+(3:ℝ)/8)^(-s.re-1) ≤ (1613:ℝ)/10000 := by
      have hbase : (3:ℝ)+(3:ℝ)/8 = (27:ℝ)/8 := by norm_num
      rw [hbase]
      have hle := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ (27:ℝ)/8) (by linarith : -s.re - 1 ≤ -(3/2:ℝ))
      refine hle.trans ?_
      exact rpow_neg_three_half_le_z8m4 ((27:ℝ)/8) (1613/10000) (by norm_num) (by norm_num) (by norm_num)
    have hbase5 : ((3:ℝ)+(5:ℝ)/8)^(-s.re-1) ≤ (1449:ℝ)/10000 := by
      have hbase : (3:ℝ)+(5:ℝ)/8 = (29:ℝ)/8 := by norm_num
      rw [hbase]
      have hle := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ (29:ℝ)/8) (by linarith : -s.re - 1 ≤ -(3/2:ℝ))
      refine hle.trans ?_
      exact rpow_neg_three_half_le_z8m4 ((29:ℝ)/8) (1449/10000) (by norm_num) (by norm_num) (by norm_num)
    have hbase7 : ((3:ℝ)+(7:ℝ)/8)^(-s.re-1) ≤ (1311:ℝ)/10000 := by
      have hbase : (3:ℝ)+(7:ℝ)/8 = (31:ℝ)/8 := by norm_num
      rw [hbase]
      have hle := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ (31:ℝ)/8) (by linarith : -s.re - 1 ≤ -(3/2:ℝ))
      refine hle.trans ?_
      exact rpow_neg_three_half_le_z8m4 ((31:ℝ)/8) (1311/10000) (by norm_num) (by norm_num) (by norm_num)
    have hsum_le : ((3:ℝ)+(1:ℝ)/8)^(-s.re-1) + ((3:ℝ)+(3:ℝ)/8)^(-s.re-1)
          + ((3:ℝ)+(5:ℝ)/8)^(-s.re-1) + ((3:ℝ)+(7:ℝ)/8)^(-s.re-1) ≤ (1811:ℝ)/10000 + 1613/10000 + 1449/10000 + 1311/10000 := by linarith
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
    have hsum_nn : 0 ≤ ((3:ℝ)+(1:ℝ)/8)^(-s.re-1) + ((3:ℝ)+(3:ℝ)/8)^(-s.re-1)
          + ((3:ℝ)+(5:ℝ)/8)^(-s.re-1) + ((3:ℝ)+(7:ℝ)/8)^(-s.re-1) := by positivity
    have hmain : ‖s‖ * ‖s + 1‖ / 12 * (8 : ℝ) ^ (-s.re) *
        (((3:ℝ)+(1:ℝ)/8)^(-s.re-1) + ((3:ℝ)+(3:ℝ)/8)^(-s.re-1)
          + ((3:ℝ)+(5:ℝ)/8)^(-s.re-1) + ((3:ℝ)+(7:ℝ)/8)^(-s.re-1)) / (s.re+1)
        ≤ (5/24) * ((354:ℝ)/1000) * ((1811:ℝ)/10000 + 1613/10000 + 1449/10000 + 1311/10000) := by
      have hq := hqpow; have hfac2 := hfac
      have hfacq : ‖s‖ * ‖s+1‖ / 12 / (s.re+1) * (8:ℝ)^(-s.re) ≤ (5/24)*((354:ℝ)/1000) := by
        exact mul_le_mul hfac2 hq (by positivity) (by norm_num)
      have hrew : ‖s‖ * ‖s + 1‖ / 12 * (8 : ℝ) ^ (-s.re) *
          (((3:ℝ)+(1:ℝ)/8)^(-s.re-1) + ((3:ℝ)+(3:ℝ)/8)^(-s.re-1)
            + ((3:ℝ)+(5:ℝ)/8)^(-s.re-1) + ((3:ℝ)+(7:ℝ)/8)^(-s.re-1)) / (s.re+1)
          = (‖s‖ * ‖s+1‖ / 12 / (s.re+1) * (8:ℝ)^(-s.re)) *
            (((3:ℝ)+(1:ℝ)/8)^(-s.re-1) + ((3:ℝ)+(3:ℝ)/8)^(-s.re-1)
              + ((3:ℝ)+(5:ℝ)/8)^(-s.re-1) + ((3:ℝ)+(7:ℝ)/8)^(-s.re-1)) := by ring
      rw [hrew]
      exact mul_le_mul hfacq hsum_le hsum_nn (by norm_num)
    exact hmain.trans (by norm_num)

  rcases hxcases with hxcases_left | hxcases_right
  · have hxv : x = 1 := hxcases_left
    have hQ0 : (((696:ℝ)/1000)) ≤ ‖a 0‖ := by
      apply (sq_le_sq₀ (by norm_num) (norm_nonneg (a 0))).mp
      rw [Complex.sq_norm, Complex.normSq_apply]
      dsimp only [a]
      simp only [hxv, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.one_re, Complex.one_im, Complex.neg_re, Complex.neg_im, Complex.zero_re, Complex.zero_im]
      norm_num
    have hka1 : ‖a 1‖ ≤ ((37131:ℝ)/500000) := by
      have hsq : ‖a 1‖^2 ≤ ((((37131:ℝ)/500000)))^2 := by
        rw [Complex.sq_norm, Complex.normSq_apply]
        dsimp only [a]
        simp only [hxv, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.one_re, Complex.one_im, Complex.neg_re, Complex.neg_im, Complex.zero_re, Complex.zero_im]
        norm_num
      exact (sq_le_sq₀ (norm_nonneg _) (by norm_num)).mp hsq
    have hka2 : ‖a 2‖ ≤ ((18007:ℝ)/250000) := by
      have hsq : ‖a 2‖^2 ≤ ((((18007:ℝ)/250000)))^2 := by
        rw [Complex.sq_norm, Complex.normSq_apply]
        dsimp only [a]
        simp only [hxv, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.one_re, Complex.one_im, Complex.neg_re, Complex.neg_im, Complex.zero_re, Complex.zero_im]
        norm_num
      exact (sq_le_sq₀ (norm_nonneg _) (by norm_num)).mp hsq
    have hka3 : ‖a 3‖ ≤ ((27087:ℝ)/500000) := by
      have hsq : ‖a 3‖^2 ≤ ((((27087:ℝ)/500000)))^2 := by
        rw [Complex.sq_norm, Complex.normSq_apply]
        dsimp only [a]
        simp only [hxv, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.one_re, Complex.one_im, Complex.neg_re, Complex.neg_im, Complex.zero_re, Complex.zero_im]
        norm_num
      exact (sq_le_sq₀ (norm_nonneg _) (by norm_num)).mp hsq
    have hka4 : ‖a 4‖ ≤ ((23149:ℝ)/1000000) := by
      have hsq : ‖a 4‖^2 ≤ ((((23149:ℝ)/1000000)))^2 := by
        rw [Complex.sq_norm, Complex.normSq_apply]
        dsimp only [a]
        simp only [hxv, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.one_re, Complex.one_im, Complex.neg_re, Complex.neg_im, Complex.zero_re, Complex.zero_im]
        norm_num
      exact (sq_le_sq₀ (norm_nonneg _) (by norm_num)).mp hsq
    have hka5 : ‖a 5‖ ≤ ((6549:ℝ)/1000000) := by
      have hsq : ‖a 5‖^2 ≤ ((((6549:ℝ)/1000000)))^2 := by
        rw [Complex.sq_norm, Complex.normSq_apply]
        dsimp only [a]
        simp only [hxv, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.one_re, Complex.one_im, Complex.neg_re, Complex.neg_im, Complex.zero_re, Complex.zero_im]
        norm_num
      exact (sq_le_sq₀ (norm_nonneg _) (by norm_num)).mp hsq
    have hka6 : ‖a 6‖ ≤ ((1267:ℝ)/1000000) := by
      have hsq : ‖a 6‖^2 ≤ ((((1267:ℝ)/1000000)))^2 := by
        rw [Complex.sq_norm, Complex.normSq_apply]
        dsimp only [a]
        simp only [hxv, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.one_re, Complex.one_im, Complex.neg_re, Complex.neg_im, Complex.zero_re, Complex.zero_im]
        norm_num
      exact (sq_le_sq₀ (norm_nonneg _) (by norm_num)).mp hsq
    have hka7 : ‖a 7‖ ≤ ((431:ℝ)/500000) := by
      have hsq : ‖a 7‖^2 ≤ ((((431:ℝ)/500000)))^2 := by
        rw [Complex.sq_norm, Complex.normSq_apply]
        dsimp only [a]
        simp only [hxv, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.one_re, Complex.one_im, Complex.neg_re, Complex.neg_im, Complex.zero_re, Complex.zero_im]
        norm_num
      exact (sq_le_sq₀ (norm_nonneg _) (by norm_num)).mp hsq
    have hka8 : ‖a 8‖ ≤ ((171:ℝ)/125000) := by
      have hsq : ‖a 8‖^2 ≤ ((((171:ℝ)/125000)))^2 := by
        rw [Complex.sq_norm, Complex.normSq_apply]
        dsimp only [a]
        simp only [hxv, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.one_re, Complex.one_im, Complex.neg_re, Complex.neg_im, Complex.zero_re, Complex.zero_im]
        norm_num
      exact (sq_le_sq₀ (norm_nonneg _) (by norm_num)).mp hsq
    have hka9 : ‖a 9‖ ≤ ((1601:ℝ)/1000000) := by
      have hsq : ‖a 9‖^2 ≤ ((((1601:ℝ)/1000000)))^2 := by
        rw [Complex.sq_norm, Complex.normSq_apply]
        dsimp only [a]
        simp only [hxv, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.one_re, Complex.one_im, Complex.neg_re, Complex.neg_im, Complex.zero_re, Complex.zero_im]
        norm_num
      exact (sq_le_sq₀ (norm_nonneg _) (by norm_num)).mp hsq
    have hka10 : ‖a 10‖ ≤ ((647:ℝ)/500000) := by
      have hsq : ‖a 10‖^2 ≤ ((((647:ℝ)/500000)))^2 := by
        rw [Complex.sq_norm, Complex.normSq_apply]
        dsimp only [a]
        simp only [hxv, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.one_re, Complex.one_im, Complex.neg_re, Complex.neg_im, Complex.zero_re, Complex.zero_im]
        norm_num
      exact (sq_le_sq₀ (norm_nonneg _) (by norm_num)).mp hsq
    have hka11 : ‖a 11‖ ≤ ((141:ℝ)/200000) := by
      have hsq : ‖a 11‖^2 ≤ ((((141:ℝ)/200000)))^2 := by
        rw [Complex.sq_norm, Complex.normSq_apply]
        dsimp only [a]
        simp only [hxv, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.one_re, Complex.one_im, Complex.neg_re, Complex.neg_im, Complex.zero_re, Complex.zero_im]
        norm_num
      exact (sq_le_sq₀ (norm_nonneg _) (by norm_num)).mp hsq
    have hka12 : ‖a 12‖ ≤ ((47:ℝ)/200000) := by
      have hsq : ‖a 12‖^2 ≤ ((((47:ℝ)/200000)))^2 := by
        rw [Complex.sq_norm, Complex.normSq_apply]
        dsimp only [a]
        simp only [hxv, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.one_re, Complex.one_im, Complex.neg_re, Complex.neg_im, Complex.zero_re, Complex.zero_im]
        norm_num
      exact (sq_le_sq₀ (norm_nonneg _) (by norm_num)).mp hsq
    have hka13 : ‖a 13‖ ≤ ((37:ℝ)/1000000) := by
      have hsq : ‖a 13‖^2 ≤ ((((37:ℝ)/1000000)))^2 := by
        rw [Complex.sq_norm, Complex.normSq_apply]
        dsimp only [a]
        simp only [hxv, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.one_re, Complex.one_im, Complex.neg_re, Complex.neg_im, Complex.zero_re, Complex.zero_im]
        norm_num
      exact (sq_le_sq₀ (norm_nonneg _) (by norm_num)).mp hsq
    have hka14 : ‖a 14‖ ≤ ((1:ℝ)/1000000) := by
      have hsq : ‖a 14‖^2 ≤ ((((1:ℝ)/1000000)))^2 := by
        rw [Complex.sq_norm, Complex.normSq_apply]
        dsimp only [a]
        simp only [hxv, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.one_re, Complex.one_im, Complex.neg_re, Complex.neg_im, Complex.zero_re, Complex.zero_im]
        norm_num
      exact (sq_le_sq₀ (norm_nonneg _) (by norm_num)).mp hsq
    have t1 : ‖a 1‖ * (((71:ℝ)/100))^1 ≤ ((37131:ℝ)/500000) * (((71:ℝ)/100))^1 := mul_le_mul_of_nonneg_right hka1 (by positivity)
    have t2 : ‖a 2‖ * (((71:ℝ)/100))^2 ≤ ((18007:ℝ)/250000) * (((71:ℝ)/100))^2 := mul_le_mul_of_nonneg_right hka2 (by positivity)
    have t3 : ‖a 3‖ * (((71:ℝ)/100))^3 ≤ ((27087:ℝ)/500000) * (((71:ℝ)/100))^3 := mul_le_mul_of_nonneg_right hka3 (by positivity)
    have t4 : ‖a 4‖ * (((71:ℝ)/100))^4 ≤ ((23149:ℝ)/1000000) * (((71:ℝ)/100))^4 := mul_le_mul_of_nonneg_right hka4 (by positivity)
    have t5 : ‖a 5‖ * (((71:ℝ)/100))^5 ≤ ((6549:ℝ)/1000000) * (((71:ℝ)/100))^5 := mul_le_mul_of_nonneg_right hka5 (by positivity)
    have t6 : ‖a 6‖ * (((71:ℝ)/100))^6 ≤ ((1267:ℝ)/1000000) * (((71:ℝ)/100))^6 := mul_le_mul_of_nonneg_right hka6 (by positivity)
    have t7 : ‖a 7‖ * (((71:ℝ)/100))^7 ≤ ((431:ℝ)/500000) * (((71:ℝ)/100))^7 := mul_le_mul_of_nonneg_right hka7 (by positivity)
    have t8 : ‖a 8‖ * (((71:ℝ)/100))^8 ≤ ((171:ℝ)/125000) * (((71:ℝ)/100))^8 := mul_le_mul_of_nonneg_right hka8 (by positivity)
    have t9 : ‖a 9‖ * (((71:ℝ)/100))^9 ≤ ((1601:ℝ)/1000000) * (((71:ℝ)/100))^9 := mul_le_mul_of_nonneg_right hka9 (by positivity)
    have t10 : ‖a 10‖ * (((71:ℝ)/100))^10 ≤ ((647:ℝ)/500000) * (((71:ℝ)/100))^10 := mul_le_mul_of_nonneg_right hka10 (by positivity)
    have t11 : ‖a 11‖ * (((71:ℝ)/100))^11 ≤ ((141:ℝ)/200000) * (((71:ℝ)/100))^11 := mul_le_mul_of_nonneg_right hka11 (by positivity)
    have t12 : ‖a 12‖ * (((71:ℝ)/100))^12 ≤ ((47:ℝ)/200000) * (((71:ℝ)/100))^12 := mul_le_mul_of_nonneg_right hka12 (by positivity)
    have t13 : ‖a 13‖ * (((71:ℝ)/100))^13 ≤ ((37:ℝ)/1000000) * (((71:ℝ)/100))^13 := mul_le_mul_of_nonneg_right hka13 (by positivity)
    have t14 : ‖a 14‖ * (((71:ℝ)/100))^14 ≤ ((1:ℝ)/1000000) * (((71:ℝ)/100))^14 := mul_le_mul_of_nonneg_right hka14 (by positivity)
    have hV : (∑ k ∈ Finset.range 14, ‖a (k+1)‖ * (((71:ℝ)/100))^(k+1)) ≤ 13/100 := by
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
      have hconst : (((37131:ℝ)/500000) * (((71:ℝ)/100))^1 + ((18007:ℝ)/250000) * (((71:ℝ)/100))^2 + ((27087:ℝ)/500000) * (((71:ℝ)/100))^3 + ((23149:ℝ)/1000000) * (((71:ℝ)/100))^4 + ((6549:ℝ)/1000000) * (((71:ℝ)/100))^5 + ((1267:ℝ)/1000000) * (((71:ℝ)/100))^6 + ((431:ℝ)/500000) * (((71:ℝ)/100))^7 + ((171:ℝ)/125000) * (((71:ℝ)/100))^8 + ((1601:ℝ)/1000000) * (((71:ℝ)/100))^9 + ((647:ℝ)/500000) * (((71:ℝ)/100))^10 + ((141:ℝ)/200000) * (((71:ℝ)/100))^11 + ((47:ℝ)/200000) * (((71:ℝ)/100))^12 + ((37:ℝ)/1000000) * (((71:ℝ)/100))^13 + ((1:ℝ)/1000000) * (((71:ℝ)/100))^14) ≤ (13/100:ℝ) := by norm_num
      linarith [t1, t2, t3, t4, t5, t6, t7, t8, t9, t10, t11, t12, t13, t14, hconst]
    have hRbound : ‖∑ k ∈ Finset.range 14, a (k+1) * z^(k+1)‖ ≤ 13/100 := by
      refine (norm_sum_le _ _).trans ?_
      have hstep : ∀ k ∈ Finset.range 14, ‖a (k+1) * z^(k+1)‖ ≤ ‖a (k+1)‖ * ((71:ℝ)/100)^(k+1) := by
        intro k hk
        rw [norm_mul, norm_pow]
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg z) hz (k+1)) (norm_nonneg _)
      exact (Finset.sum_le_sum hstep).trans hV
    have hQz_eq : Qz = a 0 + ∑ k ∈ Finset.range 14, a (k+1) * z^(k+1) := rfl
    have hQz_low : (((696:ℝ)/1000)) - 13/100 ≤ ‖Qz‖ := by
      have hR := hRbound; have hQ := hQ0; rw [hQz_eq]
      have htri : ‖a 0‖ ≤ ‖a 0 + ∑ k ∈ Finset.range 14, a (k+1) * z^(k+1)‖ + ‖∑ k ∈ Finset.range 14, a (k+1) * z^(k+1)‖ := by
        have := norm_sub_le (a 0 + ∑ k ∈ Finset.range 14, a (k+1) * z^(k+1)) (∑ k ∈ Finset.range 14, a (k+1) * z^(k+1))
        simpa using this
      linarith
    have hEdiff_bound : ‖Eorig - Qsum‖ ≤ 97/500 := by
      have hE := hEdiff; have hD := hD_bound
      have : ‖Eorig - Qsum‖ = ‖D 1 - D 5 + x * (D 3 - D 7)‖ := by rw [hE]
      rw [this]; exact hD
    have hE_low : (1:ℝ)/20 ≤ ‖Eorig‖ := by
      have hQ := hQz_low; have hD := hEdiff_bound
      have hEq : ‖Qsum‖ = ‖Qz‖ := by rw [hQeq]
      have htri : ‖Qz‖ ≤ ‖Eorig‖ + ‖Eorig - Qsum‖ := by
        have hsub : Eorig - (Eorig - Qsum) = Qsum := by ring
        have := norm_sub_le Eorig (Eorig - Qsum)
        rw [hsub, hEq] at this; exact this
      linarith
    linarith [hLHS, hE_low]
  · have hxv : x = -1 := hxcases_right
    have hQ0 : (((696:ℝ)/1000)) ≤ ‖a 0‖ := by
      apply (sq_le_sq₀ (by norm_num) (norm_nonneg (a 0))).mp
      rw [Complex.sq_norm, Complex.normSq_apply]
      dsimp only [a]
      simp only [hxv, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.one_re, Complex.one_im, Complex.neg_re, Complex.neg_im, Complex.zero_re, Complex.zero_im]
      norm_num
    have hka1 : ‖a 1‖ ≤ ((201797:ℝ)/500000) := by
      have hsq : ‖a 1‖^2 ≤ ((((201797:ℝ)/500000)))^2 := by
        rw [Complex.sq_norm, Complex.normSq_apply]
        dsimp only [a]
        simp only [hxv, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.one_re, Complex.one_im, Complex.neg_re, Complex.neg_im, Complex.zero_re, Complex.zero_im]
        norm_num
      exact (sq_le_sq₀ (norm_nonneg _) (by norm_num)).mp hsq
    have hka2 : ‖a 2‖ ≤ ((197531:ℝ)/1000000) := by
      have hsq : ‖a 2‖^2 ≤ ((((197531:ℝ)/1000000)))^2 := by
        rw [Complex.sq_norm, Complex.normSq_apply]
        dsimp only [a]
        simp only [hxv, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.one_re, Complex.one_im, Complex.neg_re, Complex.neg_im, Complex.zero_re, Complex.zero_im]
        norm_num
      exact (sq_le_sq₀ (norm_nonneg _) (by norm_num)).mp hsq
    have hka3 : ‖a 3‖ ≤ ((54911:ℝ)/1000000) := by
      have hsq : ‖a 3‖^2 ≤ ((((54911:ℝ)/1000000)))^2 := by
        rw [Complex.sq_norm, Complex.normSq_apply]
        dsimp only [a]
        simp only [hxv, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.one_re, Complex.one_im, Complex.neg_re, Complex.neg_im, Complex.zero_re, Complex.zero_im]
        norm_num
      exact (sq_le_sq₀ (norm_nonneg _) (by norm_num)).mp hsq
    have hka4 : ‖a 4‖ ≤ ((10449:ℝ)/1000000) := by
      have hsq : ‖a 4‖^2 ≤ ((((10449:ℝ)/1000000)))^2 := by
        rw [Complex.sq_norm, Complex.normSq_apply]
        dsimp only [a]
        simp only [hxv, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.one_re, Complex.one_im, Complex.neg_re, Complex.neg_im, Complex.zero_re, Complex.zero_im]
        norm_num
      exact (sq_le_sq₀ (norm_nonneg _) (by norm_num)).mp hsq
    have hka5 : ‖a 5‖ ≤ ((4733:ℝ)/1000000) := by
      have hsq : ‖a 5‖^2 ≤ ((((4733:ℝ)/1000000)))^2 := by
        rw [Complex.sq_norm, Complex.normSq_apply]
        dsimp only [a]
        simp only [hxv, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.one_re, Complex.one_im, Complex.neg_re, Complex.neg_im, Complex.zero_re, Complex.zero_im]
        norm_num
      exact (sq_le_sq₀ (norm_nonneg _) (by norm_num)).mp hsq
    have hka6 : ‖a 6‖ ≤ ((187:ℝ)/100000) := by
      have hsq : ‖a 6‖^2 ≤ ((((187:ℝ)/100000)))^2 := by
        rw [Complex.sq_norm, Complex.normSq_apply]
        dsimp only [a]
        simp only [hxv, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.one_re, Complex.one_im, Complex.neg_re, Complex.neg_im, Complex.zero_re, Complex.zero_im]
        norm_num
      exact (sq_le_sq₀ (norm_nonneg _) (by norm_num)).mp hsq
    have hka7 : ‖a 7‖ ≤ ((9:ℝ)/20000) := by
      have hsq : ‖a 7‖^2 ≤ ((((9:ℝ)/20000)))^2 := by
        rw [Complex.sq_norm, Complex.normSq_apply]
        dsimp only [a]
        simp only [hxv, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.one_re, Complex.one_im, Complex.neg_re, Complex.neg_im, Complex.zero_re, Complex.zero_im]
        norm_num
      exact (sq_le_sq₀ (norm_nonneg _) (by norm_num)).mp hsq
    have hka8 : ‖a 8‖ ≤ ((217:ℝ)/1000000) := by
      have hsq : ‖a 8‖^2 ≤ ((((217:ℝ)/1000000)))^2 := by
        rw [Complex.sq_norm, Complex.normSq_apply]
        dsimp only [a]
        simp only [hxv, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.one_re, Complex.one_im, Complex.neg_re, Complex.neg_im, Complex.zero_re, Complex.zero_im]
        norm_num
      exact (sq_le_sq₀ (norm_nonneg _) (by norm_num)).mp hsq
    have hka9 : ‖a 9‖ ≤ ((181:ℝ)/1000000) := by
      have hsq : ‖a 9‖^2 ≤ ((((181:ℝ)/1000000)))^2 := by
        rw [Complex.sq_norm, Complex.normSq_apply]
        dsimp only [a]
        simp only [hxv, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.one_re, Complex.one_im, Complex.neg_re, Complex.neg_im, Complex.zero_re, Complex.zero_im]
        norm_num
      exact (sq_le_sq₀ (norm_nonneg _) (by norm_num)).mp hsq
    have hka10 : ‖a 10‖ ≤ ((27:ℝ)/200000) := by
      have hsq : ‖a 10‖^2 ≤ ((((27:ℝ)/200000)))^2 := by
        rw [Complex.sq_norm, Complex.normSq_apply]
        dsimp only [a]
        simp only [hxv, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.one_re, Complex.one_im, Complex.neg_re, Complex.neg_im, Complex.zero_re, Complex.zero_im]
        norm_num
      exact (sq_le_sq₀ (norm_nonneg _) (by norm_num)).mp hsq
    have hka11 : ‖a 11‖ ≤ ((73:ℝ)/1000000) := by
      have hsq : ‖a 11‖^2 ≤ ((((73:ℝ)/1000000)))^2 := by
        rw [Complex.sq_norm, Complex.normSq_apply]
        dsimp only [a]
        simp only [hxv, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.one_re, Complex.one_im, Complex.neg_re, Complex.neg_im, Complex.zero_re, Complex.zero_im]
        norm_num
      exact (sq_le_sq₀ (norm_nonneg _) (by norm_num)).mp hsq
    have hka12 : ‖a 12‖ ≤ ((1:ℝ)/40000) := by
      have hsq : ‖a 12‖^2 ≤ ((((1:ℝ)/40000)))^2 := by
        rw [Complex.sq_norm, Complex.normSq_apply]
        dsimp only [a]
        simp only [hxv, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.one_re, Complex.one_im, Complex.neg_re, Complex.neg_im, Complex.zero_re, Complex.zero_im]
        norm_num
      exact (sq_le_sq₀ (norm_nonneg _) (by norm_num)).mp hsq
    have hka13 : ‖a 13‖ ≤ ((1:ℝ)/250000) := by
      have hsq : ‖a 13‖^2 ≤ ((((1:ℝ)/250000)))^2 := by
        rw [Complex.sq_norm, Complex.normSq_apply]
        dsimp only [a]
        simp only [hxv, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.one_re, Complex.one_im, Complex.neg_re, Complex.neg_im, Complex.zero_re, Complex.zero_im]
        norm_num
      exact (sq_le_sq₀ (norm_nonneg _) (by norm_num)).mp hsq
    have hka14 : ‖a 14‖ ≤ ((1:ℝ)/1000000) := by
      have hsq : ‖a 14‖^2 ≤ ((((1:ℝ)/1000000)))^2 := by
        rw [Complex.sq_norm, Complex.normSq_apply]
        dsimp only [a]
        simp only [hxv, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.one_re, Complex.one_im, Complex.neg_re, Complex.neg_im, Complex.zero_re, Complex.zero_im]
        norm_num
      exact (sq_le_sq₀ (norm_nonneg _) (by norm_num)).mp hsq
    have t1 : ‖a 1‖ * (((71:ℝ)/100))^1 ≤ ((201797:ℝ)/500000) * (((71:ℝ)/100))^1 := mul_le_mul_of_nonneg_right hka1 (by positivity)
    have t2 : ‖a 2‖ * (((71:ℝ)/100))^2 ≤ ((197531:ℝ)/1000000) * (((71:ℝ)/100))^2 := mul_le_mul_of_nonneg_right hka2 (by positivity)
    have t3 : ‖a 3‖ * (((71:ℝ)/100))^3 ≤ ((54911:ℝ)/1000000) * (((71:ℝ)/100))^3 := mul_le_mul_of_nonneg_right hka3 (by positivity)
    have t4 : ‖a 4‖ * (((71:ℝ)/100))^4 ≤ ((10449:ℝ)/1000000) * (((71:ℝ)/100))^4 := mul_le_mul_of_nonneg_right hka4 (by positivity)
    have t5 : ‖a 5‖ * (((71:ℝ)/100))^5 ≤ ((4733:ℝ)/1000000) * (((71:ℝ)/100))^5 := mul_le_mul_of_nonneg_right hka5 (by positivity)
    have t6 : ‖a 6‖ * (((71:ℝ)/100))^6 ≤ ((187:ℝ)/100000) * (((71:ℝ)/100))^6 := mul_le_mul_of_nonneg_right hka6 (by positivity)
    have t7 : ‖a 7‖ * (((71:ℝ)/100))^7 ≤ ((9:ℝ)/20000) * (((71:ℝ)/100))^7 := mul_le_mul_of_nonneg_right hka7 (by positivity)
    have t8 : ‖a 8‖ * (((71:ℝ)/100))^8 ≤ ((217:ℝ)/1000000) * (((71:ℝ)/100))^8 := mul_le_mul_of_nonneg_right hka8 (by positivity)
    have t9 : ‖a 9‖ * (((71:ℝ)/100))^9 ≤ ((181:ℝ)/1000000) * (((71:ℝ)/100))^9 := mul_le_mul_of_nonneg_right hka9 (by positivity)
    have t10 : ‖a 10‖ * (((71:ℝ)/100))^10 ≤ ((27:ℝ)/200000) * (((71:ℝ)/100))^10 := mul_le_mul_of_nonneg_right hka10 (by positivity)
    have t11 : ‖a 11‖ * (((71:ℝ)/100))^11 ≤ ((73:ℝ)/1000000) * (((71:ℝ)/100))^11 := mul_le_mul_of_nonneg_right hka11 (by positivity)
    have t12 : ‖a 12‖ * (((71:ℝ)/100))^12 ≤ ((1:ℝ)/40000) * (((71:ℝ)/100))^12 := mul_le_mul_of_nonneg_right hka12 (by positivity)
    have t13 : ‖a 13‖ * (((71:ℝ)/100))^13 ≤ ((1:ℝ)/250000) * (((71:ℝ)/100))^13 := mul_le_mul_of_nonneg_right hka13 (by positivity)
    have t14 : ‖a 14‖ * (((71:ℝ)/100))^14 ≤ ((1:ℝ)/1000000) * (((71:ℝ)/100))^14 := mul_le_mul_of_nonneg_right hka14 (by positivity)
    have hV : (∑ k ∈ Finset.range 14, ‖a (k+1)‖ * (((71:ℝ)/100))^(k+1)) ≤ 443/1000 := by
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
      have hconst : (((201797:ℝ)/500000) * (((71:ℝ)/100))^1 + ((197531:ℝ)/1000000) * (((71:ℝ)/100))^2 + ((54911:ℝ)/1000000) * (((71:ℝ)/100))^3 + ((10449:ℝ)/1000000) * (((71:ℝ)/100))^4 + ((4733:ℝ)/1000000) * (((71:ℝ)/100))^5 + ((187:ℝ)/100000) * (((71:ℝ)/100))^6 + ((9:ℝ)/20000) * (((71:ℝ)/100))^7 + ((217:ℝ)/1000000) * (((71:ℝ)/100))^8 + ((181:ℝ)/1000000) * (((71:ℝ)/100))^9 + ((27:ℝ)/200000) * (((71:ℝ)/100))^10 + ((73:ℝ)/1000000) * (((71:ℝ)/100))^11 + ((1:ℝ)/40000) * (((71:ℝ)/100))^12 + ((1:ℝ)/250000) * (((71:ℝ)/100))^13 + ((1:ℝ)/1000000) * (((71:ℝ)/100))^14) ≤ (443/1000:ℝ) := by norm_num
      linarith [t1, t2, t3, t4, t5, t6, t7, t8, t9, t10, t11, t12, t13, t14, hconst]
    have hRbound : ‖∑ k ∈ Finset.range 14, a (k+1) * z^(k+1)‖ ≤ 443/1000 := by
      refine (norm_sum_le _ _).trans ?_
      have hstep : ∀ k ∈ Finset.range 14, ‖a (k+1) * z^(k+1)‖ ≤ ‖a (k+1)‖ * ((71:ℝ)/100)^(k+1) := by
        intro k hk
        rw [norm_mul, norm_pow]
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg z) hz (k+1)) (norm_nonneg _)
      exact (Finset.sum_le_sum hstep).trans hV
    have hQz_eq : Qz = a 0 + ∑ k ∈ Finset.range 14, a (k+1) * z^(k+1) := rfl
    have hQz_low : (((696:ℝ)/1000)) - 443/1000 ≤ ‖Qz‖ := by
      have hR := hRbound; have hQ := hQ0; rw [hQz_eq]
      have htri : ‖a 0‖ ≤ ‖a 0 + ∑ k ∈ Finset.range 14, a (k+1) * z^(k+1)‖ + ‖∑ k ∈ Finset.range 14, a (k+1) * z^(k+1)‖ := by
        have := norm_sub_le (a 0 + ∑ k ∈ Finset.range 14, a (k+1) * z^(k+1)) (∑ k ∈ Finset.range 14, a (k+1) * z^(k+1))
        simpa using this
      linarith
    have hEdiff_bound : ‖Eorig - Qsum‖ ≤ 97/500 := by
      have hE := hEdiff; have hD := hD_bound
      have : ‖Eorig - Qsum‖ = ‖D 1 - D 5 + x * (D 3 - D 7)‖ := by rw [hE]
      rw [this]; exact hD
    have hE_low : (1:ℝ)/20 ≤ ‖Eorig‖ := by
      have hQ := hQz_low; have hD := hEdiff_bound
      have hEq : ‖Qsum‖ = ‖Qz‖ := by rw [hQeq]
      have htri : ‖Qz‖ ≤ ‖Eorig‖ + ‖Eorig - Qsum‖ := by
        have hsub : Eorig - (Eorig - Qsum) = Qsum := by ring
        have := norm_sub_le Eorig (Eorig - Qsum)
        rw [hsub, hEq] at this; exact this
      linarith
    linarith [hLHS, hE_low]


/-- Tagged helper wrapper for `EM_main_beats_level_eight`, proved in the helper module. -/
theorem EM_main_beats_level_eight_proved_z8m4 {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (hχ : χ.IsPrimitive) (hq : q = 8) :
    ∀ s : ℂ, 1 / 2 ≤ s.re → s.re < 1 → 0 < s.im → s.im ≤ 1 →
      ‖s‖ * ‖s + 1‖ / 12 * (q : ℝ) ^ (-s.re) *
        (∑ a ∈ Finset.Icc 1 q, ‖χ a‖ * ((3 : ℝ) + (a : ℝ) / q) ^ (-s.re - 1)) / (s.re + 1) <
      ‖(q : ℂ) ^ (-s) * ∑ a ∈ Finset.Icc 1 q, χ a *
        ((∑ n ∈ Finset.range 3, ((n : ℂ) + (a : ℂ) / q) ^ (-s)) +
          ((3 : ℂ) + (a : ℂ) / q) ^ (1 - s) / (s - 1) + ((3 : ℂ) + (a : ℂ) / q) ^ (-s) / 2 +
          s * ((3 : ℂ) + (a : ℂ) / q) ^ (-s - 1) / 12)‖ := by
  subst q
  exact EM_main_beats_level_eight_fixed_z8m4 χ hχ
end LeanLab.HelfgottMajor.Feed1127LowZeroEMHalf
