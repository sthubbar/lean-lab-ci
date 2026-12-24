import Mathlib.NumberTheory.LSeries.DirichletContinuation
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Calculus.Deriv.Star
import Mathlib.Analysis.Complex.ExponentialBounds
namespace LeanLab.HelfgottMajor.Feed1127LowZeroEMHalf
open Complex
open MeasureTheory Set Filter Topology HurwitzZeta


lemma nat_cpow_neg_eq_h6p3 (m : ℕ) (hm : 0 < m) (s : ℂ) :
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

lemma nat_cpow_neg_sub_one_eq_h6p3 (m : ℕ) (hm : 0 < m) (s : ℂ) :
    ((m:ℂ) ^ (-s-1)) = ((1/((m:ℝ)^2) : ℝ) : ℂ) * Complex.exp (-(s - 1) * ((Real.log m : ℝ):ℂ)) := by
  have hmc : (m:ℂ) ≠ 0 := by exact_mod_cast hm.ne'
  rw [show (-s-1 : ℂ) = (-s) + (-1) by ring, Complex.cpow_add _ _ hmc, Complex.cpow_neg_one]
  rw [nat_cpow_neg_eq_h6p3 m hm s]
  have hinv : ((m:ℂ)⁻¹) = ((1/(m:ℝ) : ℝ) : ℂ) := by
    have : (m:ℂ) = ((m:ℝ):ℂ) := by push_cast; ring
    rw [this, ← Complex.ofReal_inv]; norm_num
  rw [hinv]
  have hcoef : ((1/(m:ℝ) : ℝ) : ℂ) * ((1/(m:ℝ) : ℝ) : ℂ) = ((1/((m:ℝ)^2) : ℝ) : ℂ) := by
    push_cast; ring
  calc (((1/(m:ℝ) : ℝ) : ℂ) * Complex.exp (-(s - 1) * ((Real.log m : ℝ):ℂ))) * ((1/(m:ℝ) : ℝ) : ℂ)
      = (((1/(m:ℝ) : ℝ) : ℂ) * ((1/(m:ℝ) : ℝ) : ℂ)) * Complex.exp (-(s - 1) * ((Real.log m : ℝ):ℂ)) := by ring
    _ = (((1/((m:ℝ)^2) : ℝ) : ℂ)) * Complex.exp (-(s - 1) * ((Real.log m : ℝ):ℂ)) := by rw [hcoef]

lemma nat_cpow_one_sub_eq_h6p3 (m : ℕ) (hm : 0 < m) (s : ℂ) :
    ((m:ℂ) ^ (1-s)) = Complex.exp (-(s - 1) * ((Real.log m : ℝ):ℂ)) := by
  have hmc : (m:ℂ) ≠ 0 := by exact_mod_cast hm.ne'
  have hmd : ((m:ℂ)) = ((m:ℝ):ℂ) := by push_cast; ring
  rw [show (1:ℂ) - s = 1 + (-s) by ring, Complex.cpow_add _ _ hmc, Complex.cpow_one]
  rw [nat_cpow_neg_eq_h6p3 m hm s]
  have hmul : ((m:ℂ)) * ((1/(m:ℝ) : ℝ) : ℂ) = 1 := by
    rw [hmd]; push_cast; field_simp
  rw [← mul_assoc, hmul, one_mul]

lemma cpow_one_sub_eq_h6p3 (A : ℝ) (hA : 0 < A) (s : ℂ) :
    ((A:ℝ):ℂ)^(1-s) = ((A:ℝ):ℂ) * ((A:ℝ):ℂ)^(-s) := by
  have hne : (((A:ℝ)):ℂ) ≠ 0 := by exact_mod_cast hA.ne'
  rw [show (1:ℂ)-s = 1 + (-s) by ring, Complex.cpow_add _ _ hne, Complex.cpow_one]

lemma cpow_neg_sub_one_eq_h6p3 (A : ℝ) (hA : 0 < A) (s : ℂ) :
    ((A:ℝ):ℂ)^(-s-1) = ((A:ℝ):ℂ)^(-s) / ((A:ℝ):ℂ) := by
  have hne : (((A:ℝ)):ℂ) ≠ 0 := by exact_mod_cast hA.ne'
  rw [show (-s-1:ℂ) = (-s) + (-1) by ring, Complex.cpow_add _ _ hne,
    Complex.cpow_neg_one, div_eq_mul_inv]

lemma norm_h_le_h6p3 (s : ℂ) (hs0 : 1/2 ≤ s.re) (hs1 : s.re < 1) (ht0 : 0 < s.im) (ht1 : s.im ≤ 1) :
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

lemma norm_s_le_h6p3 (s : ℂ) (hs0 : 1/2 ≤ s.re) (hs1 : s.re < 1) (ht0 : 0 < s.im) (ht1 : s.im ≤ 1) :
    ‖s‖ ≤ 3/2 := by
  have hsq : ‖s‖ ^ 2 ≤ (3/2 : ℝ)^2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    have h1 : s.re^2 ≤ 1 := by nlinarith [hs0, hs1]
    have h2 : s.im^2 ≤ 1 := by nlinarith [ht0, ht1]
    nlinarith
  exact (sq_le_sq₀ (norm_nonneg _) (by norm_num)).mp hsq

lemma norm_s_add_one_le_h6p3 (s : ℂ) (hs0 : 1/2 ≤ s.re) (hs1 : s.re < 1) (ht0 : 0 < s.im) (ht1 : s.im ≤ 1) :
    ‖s + 1‖ ≤ 5/2 := by
  have hsq : ‖s + 1‖ ^ 2 ≤ (5/2 : ℝ)^2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp only [Complex.add_re, Complex.add_im, Complex.one_re, Complex.one_im, add_zero]
    have h1 : (s.re + 1)^2 ≤ 4 := by nlinarith [hs0, hs1]
    have h2 : s.im^2 ≤ 1 := by nlinarith [ht0, ht1]
    nlinarith
  exact (sq_le_sq₀ (norm_nonneg _) (by norm_num)).mp hsq

lemma cpow_q_mul_div_h6p3 (q m : ℕ) (hq : 0 < q) (hm : 0 < m) (s : ℂ) :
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

lemma rpow_neg_half_le_h6p3 (x u : ℝ) (hx : 0 < x) (hu : 0 < u) (h : 1 ≤ u^2 * x) : x ^ (-(1/2 : ℝ)) ≤ u := by
  have hsqrt : Real.sqrt x ^ 2 = x := Real.sq_sqrt hx.le
  have hsq : (u * Real.sqrt x)^2 = u^2 * x := by rw [mul_pow, hsqrt]
  have hpos : 0 ≤ u * Real.sqrt x := mul_nonneg hu.le (Real.sqrt_nonneg x)
  have hge : 1 ≤ u * Real.sqrt x := by nlinarith
  have hrw : x ^ (-(1/2 : ℝ)) = (Real.sqrt x)⁻¹ := by
    rw [Real.rpow_neg hx.le, ← Real.sqrt_eq_rpow]
  rw [hrw, ← one_div, div_le_iff₀ (Real.sqrt_pos.mpr hx)]
  exact hge

lemma rpow_neg_three_half_le_h6p3 (x u : ℝ) (hx : 0 < x) (hu : 0 < u) (h : 1 ≤ u^2 * x^3) : x ^ (-(3/2 : ℝ)) ≤ u := by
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

lemma log_series_bd_h6p3 (p k N : ℕ) (x l : ℝ)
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


lemma log5_h6p3 : |Real.log 5 - ((8047:ℝ)/5000)| ≤ 1/10000 := by
  apply log_series_bd_h6p3 5 2 14 (((-1:ℝ)/4)) ((8047:ℝ)/5000)
  all_goals norm_num [Finset.sum_range_succ]
lemma log7_h6p3 : |Real.log 7 - ((19459:ℝ)/10000)| ≤ 1/10000 := by
  apply log_series_bd_h6p3 7 3 14 (((1:ℝ)/8)) ((19459:ℝ)/10000)
  all_goals norm_num [Finset.sum_range_succ]
lemma log11_h6p3 : |Real.log 11 - ((23979:ℝ)/10000)| ≤ 1/10000 := by
  apply log_series_bd_h6p3 11 4 14 (((5:ℝ)/16)) ((23979:ℝ)/10000)
  all_goals norm_num [Finset.sum_range_succ]
lemma log13_h6p3 : |Real.log 13 - ((25649:ℝ)/10000)| ≤ 1/10000 := by
  apply log_series_bd_h6p3 13 4 14 (((3:ℝ)/16)) ((25649:ℝ)/10000)
  all_goals norm_num [Finset.sum_range_succ]
lemma log17_h6p3 : |Real.log 17 - ((7083:ℝ)/2500)| ≤ 1/10000 := by
  apply log_series_bd_h6p3 17 4 14 (((-1:ℝ)/16)) ((7083:ℝ)/2500)
  all_goals norm_num [Finset.sum_range_succ]
lemma log19_h6p3 : |Real.log 19 - ((7361:ℝ)/2500)| ≤ 1/10000 := by
  apply log_series_bd_h6p3 19 4 14 (((-3:ℝ)/16)) ((7361:ℝ)/2500)
  all_goals norm_num [Finset.sum_range_succ]
lemma log23_h6p3 : |Real.log 23 - ((6271:ℝ)/2000)| ≤ 1/10000 := by
  apply log_series_bd_h6p3 23 5 14 (((9:ℝ)/32)) ((6271:ℝ)/2000)
  all_goals norm_num [Finset.sum_range_succ]
lemma log25_h6p3 : |Real.log 25 - ((32189:ℝ)/10000)| ≤ 1/10000 := by
  apply log_series_bd_h6p3 25 5 14 (((7:ℝ)/32)) ((32189:ℝ)/10000)
  all_goals norm_num [Finset.sum_range_succ]
lemma log29_h6p3 : |Real.log 29 - ((33673:ℝ)/10000)| ≤ 1/10000 := by
  apply log_series_bd_h6p3 29 5 14 (((3:ℝ)/32)) ((33673:ℝ)/10000)
  all_goals norm_num [Finset.sum_range_succ]
lemma log31_h6p3 : |Real.log 31 - ((1717:ℝ)/500)| ≤ 1/10000 := by
  apply log_series_bd_h6p3 31 5 14 (((1:ℝ)/32)) ((1717:ℝ)/500)
  all_goals norm_num [Finset.sum_range_succ]
lemma log35_h6p3 : |Real.log 35 - ((35553:ℝ)/10000)| ≤ 1/10000 := by
  apply log_series_bd_h6p3 35 5 14 (((-3:ℝ)/32)) ((35553:ℝ)/10000)
  all_goals norm_num [Finset.sum_range_succ]
lemma log37_h6p3 : |Real.log 37 - ((36109:ℝ)/10000)| ≤ 1/10000 := by
  apply log_series_bd_h6p3 37 5 14 (((-5:ℝ)/32)) ((36109:ℝ)/10000)
  all_goals norm_num [Finset.sum_range_succ]
lemma log41_h6p3 : |Real.log 41 - ((2321:ℝ)/625)| ≤ 1/10000 := by
  apply log_series_bd_h6p3 41 5 14 (((-9:ℝ)/32)) ((2321:ℝ)/625)
  all_goals norm_num [Finset.sum_range_succ]
lemma log43_h6p3 : |Real.log 43 - ((9403:ℝ)/2500)| ≤ 1/10000 := by
  apply log_series_bd_h6p3 43 6 14 (((21:ℝ)/64)) ((9403:ℝ)/2500)
  all_goals norm_num [Finset.sum_range_succ]
lemma log47_h6p3 : |Real.log 47 - ((38501:ℝ)/10000)| ≤ 1/10000 := by
  apply log_series_bd_h6p3 47 6 14 (((17:ℝ)/64)) ((38501:ℝ)/10000)
  all_goals norm_num [Finset.sum_range_succ]
lemma log3_h6p3 : |Real.log 3 - (((5493:ℝ)/5000))| ≤ 1/10000 := by
  apply log_series_bd_h6p3 3 2 16 (((1:ℝ)/4)) (((5493:ℝ)/5000))
  all_goals norm_num [Finset.sum_range_succ]
lemma log9_h6p3 : |Real.log 9 - (((5493:ℝ)/2500))| ≤ 1/10000 := by
  apply log_series_bd_h6p3 9 3 16 (((-1:ℝ)/8)) (((5493:ℝ)/2500))
  all_goals norm_num [Finset.sum_range_succ]
lemma log15_h6p3 : |Real.log 15 - (((27081:ℝ)/10000))| ≤ 1/10000 := by
  apply log_series_bd_h6p3 15 4 16 (((1:ℝ)/16)) (((27081:ℝ)/10000))
  all_goals norm_num [Finset.sum_range_succ]
lemma log21_h6p3 : |Real.log 21 - (((6089:ℝ)/2000))| ≤ 1/10000 := by
  apply log_series_bd_h6p3 21 4 16 (((-5:ℝ)/16)) (((6089:ℝ)/2000))
  all_goals norm_num [Finset.sum_range_succ]
lemma log27_h6p3 : |Real.log 27 - (((16479:ℝ)/5000))| ≤ 1/10000 := by
  apply log_series_bd_h6p3 27 5 16 (((5:ℝ)/32)) (((16479:ℝ)/5000))
  all_goals norm_num [Finset.sum_range_succ]
lemma log33_h6p3 : |Real.log 33 - (((6993:ℝ)/2000))| ≤ 1/10000 := by
  apply log_series_bd_h6p3 33 5 16 (((-1:ℝ)/32)) (((6993:ℝ)/2000))
  all_goals norm_num [Finset.sum_range_succ]
lemma log39_h6p3 : |Real.log 39 - (((9159:ℝ)/2500))| ≤ 1/10000 := by
  apply log_series_bd_h6p3 39 5 16 (((-7:ℝ)/32)) (((9159:ℝ)/2500))
  all_goals norm_num [Finset.sum_range_succ]
lemma log45_h6p3 : |Real.log 45 - (((38067:ℝ)/10000))| ≤ 1/10000 := by
  apply log_series_bd_h6p3 45 6 16 (((19:ℝ)/64)) (((38067:ℝ)/10000))
  all_goals norm_num [Finset.sum_range_succ]
lemma log49_h6p3 : |Real.log 49 - (((19459:ℝ)/5000))| ≤ 1/10000 := by
  apply log_series_bd_h6p3 49 6 16 (((15:ℝ)/64)) (((19459:ℝ)/5000))
  all_goals norm_num [Finset.sum_range_succ]
lemma log51_h6p3 : |Real.log 51 - (((19659:ℝ)/5000))| ≤ 1/10000 := by
  apply log_series_bd_h6p3 51 6 16 (((13:ℝ)/64)) (((19659:ℝ)/5000))
  all_goals norm_num [Finset.sum_range_succ]
lemma log53_h6p3 : |Real.log 53 - (((39703:ℝ)/10000))| ≤ 1/10000 := by
  apply log_series_bd_h6p3 53 6 16 (((11:ℝ)/64)) (((39703:ℝ)/10000))
  all_goals norm_num [Finset.sum_range_succ]
lemma log55_h6p3 : |Real.log 55 - (((40073:ℝ)/10000))| ≤ 1/10000 := by
  apply log_series_bd_h6p3 55 6 16 (((9:ℝ)/64)) (((40073:ℝ)/10000))
  all_goals norm_num [Finset.sum_range_succ]
lemma log57_h6p3 : |Real.log 57 - (((40431:ℝ)/10000))| ≤ 1/10000 := by
  apply log_series_bd_h6p3 57 6 16 (((7:ℝ)/64)) (((40431:ℝ)/10000))
  all_goals norm_num [Finset.sum_range_succ]
lemma log59_h6p3 : |Real.log 59 - (((1631:ℝ)/400))| ≤ 1/10000 := by
  apply log_series_bd_h6p3 59 6 16 (((5:ℝ)/64)) (((1631:ℝ)/400))
  all_goals norm_num [Finset.sum_range_succ]
lemma log61_h6p3 : |Real.log 61 - (((41109:ℝ)/10000))| ≤ 1/10000 := by
  apply log_series_bd_h6p3 61 6 16 (((3:ℝ)/64)) (((41109:ℝ)/10000))
  all_goals norm_num [Finset.sum_range_succ]
lemma log63_h6p3 : |Real.log 63 - (((41431:ℝ)/10000))| ≤ 1/10000 := by
  apply log_series_bd_h6p3 63 6 16 (((1:ℝ)/64)) (((41431:ℝ)/10000))
  all_goals norm_num [Finset.sum_range_succ]
lemma exp_taylor16_q16_factor_h6p3 (h : ℂ) (L l : ℝ)
    (hR : ‖h‖ ≤ 9/8) (hl : |l| ≤ 21/5) (hδ : |L - l| ≤ 1/10000) :
    ‖Complex.exp (-(h * (L:ℂ))) - ∑ k ∈ Finset.range 16, (-(h * (l:ℂ)))^k / (k.factorial : ℂ)‖
      ≤ ‖h‖ * (1/16) := by
  set u : ℂ := -(h * (L:ℂ)) with hu
  set v : ℂ := -(h * (l:ℂ)) with hv
  have hnormv : ‖v‖ ≤ 189/40 := by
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
  have hexp243 : Real.exp (189/40) ≤ 243 := by
    have hle : Real.exp (189/40) ≤ Real.exp 5 := Real.exp_le_exp.mpr (by norm_num)
    have he : Real.exp 5 = (Real.exp 1)^5 := by
      rw [show (5:ℝ) = ((5:ℕ):ℝ) * 1 by norm_num, Real.exp_nat_mul]
    rw [he] at hle
    have hpow : (Real.exp 1)^5 ≤ 3^5 := pow_le_pow_left₀ (Real.exp_pos 1).le Real.exp_one_lt_three.le 5
    norm_num at hpow ⊢
    linarith
  have hbound1 : ‖Complex.exp v - ∑ k ∈ Finset.range 16, v^k / (k.factorial : ℂ)‖
      ≤ ‖h‖ * (11/2000) := by
    have hb := Complex.exp_bound' (x := v) (n := 16) (by
      have h17 : (((Nat.succ 16 : ℕ)) : ℝ) = 17 := by norm_num
      rw [h17]
      rw [div_le_div_iff₀ (by norm_num : (0:ℝ) < 17) (by norm_num : (0:ℝ) < 2)]
      linarith)
    refine hb.trans ?_
    have hvpow : ‖v‖ ^ 16 ≤ ‖h‖ * ((9/8)^15 * (21/5)^16) := by
      rw [hv, norm_neg, norm_mul, Complex.norm_real, Real.norm_eq_abs]
      have hl' : |l| ^ 16 ≤ (21/5)^16 := pow_le_pow_left₀ (abs_nonneg l) hl 16
      have hR' : ‖h‖ ^ 15 ≤ (9/8)^15 := pow_le_pow_left₀ (norm_nonneg h) hR 15
      have hprod : (‖h‖ * |l|)^16 = ‖h‖^16 * |l|^16 := by rw [mul_pow]
      rw [hprod]
      have : ‖h‖^16 = ‖h‖ * ‖h‖^15 := by ring
      rw [this]
      have h2 : ‖h‖ * ‖h‖^15 * |l|^16 ≤ ‖h‖ * ((9/8)^15 * (21/5)^16) := by
        have := mul_le_mul hR' hl' (pow_nonneg (abs_nonneg l) 16) (pow_nonneg (by norm_num : (0:ℝ) ≤ 9/8) 15)
        nlinarith [norm_nonneg h]
      simpa [mul_assoc] using h2
    have hcoef : ((9/8)^15 * (21/5)^16 * (2 / (Nat.factorial 16 : ℝ))) ≤ (11/2000 : ℝ) := by
      norm_num [Nat.factorial]
    calc ‖v‖ ^ 16 / (Nat.factorial 16 : ℝ) * 2 = ‖v‖^16 * (2 / (Nat.factorial 16 : ℝ)) := by ring
      _ ≤ (‖h‖ * ((9/8)^15 * (21/5)^16)) * (2 / (Nat.factorial 16 : ℝ)) := by gcongr
      _ = ‖h‖ * (((9/8)^15 * (21/5)^16) * (2 / (Nat.factorial 16 : ℝ))) := by ring
      _ ≤ ‖h‖ * (11/2000) := by gcongr
  have hbound2 : ‖Complex.exp u - Complex.exp v‖ ≤ ‖h‖ * (243/5000) := by
    have e : Complex.exp u - Complex.exp v = Complex.exp v * (Complex.exp (u - v) - 1) := by
      rw [Complex.exp_sub]; field_simp [Complex.exp_ne_zero] <;> ring
    rw [e, norm_mul]
    have hnv : ‖Complex.exp v‖ ≤ Real.exp (189/40) := by
      refine (Complex.norm_exp_le_exp_norm v).trans ?_
      exact Real.exp_le_exp.mpr hnormv
    have hdiff := Complex.norm_exp_sub_one_le (x := u - v) huv1
    calc ‖Complex.exp v‖ * ‖Complex.exp (u - v) - 1‖
        ≤ Real.exp (189/40) * (2 * ‖u - v‖) := by gcongr
      _ ≤ 243 * (2 * (‖h‖ * (1/10000))) := by
          have := hexp243
          gcongr
      _ = ‖h‖ * (243/5000) := by ring
  have hsplit : Complex.exp u - ∑ k ∈ Finset.range 16, v^k / (k.factorial : ℂ)
      = (Complex.exp u - Complex.exp v) + (Complex.exp v - ∑ k ∈ Finset.range 16, v^k / (k.factorial : ℂ)) := by ring
  rw [hsplit]
  refine (norm_add_le _ _).trans ?_
  have : ‖h‖ * (243/5000) + ‖h‖ * (11/2000) ≤ ‖h‖ * (1/16) := by
    have hn := norm_nonneg h
    nlinarith
  linarith [hbound1, hbound2, this]
lemma cpow_q_mul_div_neg_sub_one_h6p3 (q m : ℕ) (hq : 0 < q) (hm : 0 < m) (s : ℂ) :
    (q : ℂ) ^ (-s) * ((((m : ℝ) / (q : ℝ)) : ℝ) : ℂ) ^ (-s-1)
      = (q : ℂ) * (m : ℂ) ^ (-s-1) := by
  have hxq : (0:ℝ) < (m:ℝ)/(q:ℝ) := by positivity
  have hxm : (0:ℝ) < (m:ℝ) := by exact_mod_cast hm
  have hmC : (m:ℂ) = ((m:ℝ):ℂ) := by push_cast; ring
  have hqC' : (q:ℂ) = ((q:ℝ):ℂ) := by push_cast; ring
  rw [hmC, hqC']
  rw [cpow_neg_sub_one_eq_h6p3 ((m:ℝ)/(q:ℝ)) hxq s, cpow_neg_sub_one_eq_h6p3 (m:ℝ) hxm s]
  have hqR : ((q:ℝ):ℂ) ≠ 0 := by exact_mod_cast hq.ne'
  have hmR : ((m:ℝ):ℂ) ≠ 0 := by exact_mod_cast hm.ne'
  have hqdiv : ((((m:ℝ)/(q:ℝ)):ℝ):ℂ) = ((m:ℝ):ℂ) / ((q:ℝ):ℂ) := by push_cast; ring
  have h1' : ((q:ℝ):ℂ)^(-s) * ((((m:ℝ)/(q:ℝ)):ℝ):ℂ)^(-s) = ((m:ℝ):ℂ)^(-s) := by
    have h1 := cpow_q_mul_div_h6p3 q m hq hm s
    rw [hqC', hmC] at h1; exact h1
  rw [hqdiv] at h1' ⊢
  rw [mul_div_assoc', h1']
  field_simp [hqR, hmR] <;> ring

lemma cpow_q_mul_div_one_sub_h6p3 (q m : ℕ) (hq : 0 < q) (hm : 0 < m) (s : ℂ) :
    (q : ℂ) ^ (-s) * ((((m : ℝ) / (q : ℝ)) : ℝ) : ℂ) ^ (1-s)
      = ((m : ℂ) ^ (1-s)) / (q : ℂ) := by
  have hxq : (0:ℝ) < (m:ℝ)/(q:ℝ) := by positivity
  have hxm : (0:ℝ) < (m:ℝ) := by exact_mod_cast hm
  have hmC : (m:ℂ) = ((m:ℝ):ℂ) := by push_cast; ring
  have hqC' : (q:ℂ) = ((q:ℝ):ℂ) := by push_cast; ring
  rw [hmC, hqC']
  rw [cpow_one_sub_eq_h6p3 ((m:ℝ)/(q:ℝ)) hxq s, cpow_one_sub_eq_h6p3 (m:ℝ) hxm s]
  have hqR : ((q:ℝ):ℂ) ≠ 0 := by exact_mod_cast hq.ne'
  have hmR : ((m:ℝ):ℂ) ≠ 0 := by exact_mod_cast hm.ne'
  have hqdiv : ((((m:ℝ)/(q:ℝ)):ℝ):ℂ) = ((m:ℝ):ℂ) / ((q:ℝ):ℂ) := by push_cast; ring
  have h1' : ((q:ℝ):ℂ)^(-s) * ((((m:ℝ)/(q:ℝ)):ℝ):ℂ)^(-s) = ((m:ℝ):ℂ)^(-s) := by
    have h1 := cpow_q_mul_div_h6p3 q m hq hm s
    rw [hqC', hmC] at h1; exact h1
  rw [hqdiv] at h1' ⊢
  have h2 : ((q:ℝ):ℂ) ^ (-s) * (((m:ℝ):ℂ) / ((q:ℝ):ℂ) * (((m:ℝ):ℂ) / ((q:ℝ):ℂ)) ^ (-s))
      = (((m:ℝ):ℂ) / ((q:ℝ):ℂ)) * ((((q:ℝ):ℂ)^(-s)) * (((m:ℝ):ℂ) / ((q:ℝ):ℂ))^(-s)) := by ring
  rw [h2, h1']
  field_simp [hqR, hmR] <;> ring

lemma sum_Icc_12_h6p3 {M : Type*} [AddCommMonoid M] (f : ℕ → M) :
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

lemma I_pow_mod4_h6p3 (n : ℕ) :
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

lemma Ipow_0_h6p3 : Complex.I ^ 0 = (1:ℂ) := by rw [I_pow_mod4_h6p3]; norm_num
lemma Ipow_1_h6p3 : Complex.I ^ 1 = Complex.I := by rw [I_pow_mod4_h6p3]; norm_num
lemma Ipow_2_h6p3 : Complex.I ^ 2 = -1 := by rw [I_pow_mod4_h6p3]; norm_num
lemma Ipow_3_h6p3 : Complex.I ^ 3 = -Complex.I := by rw [I_pow_mod4_h6p3]; norm_num
lemma Ipow_4_h6p3 : Complex.I ^ 4 = (1:ℂ) := by rw [I_pow_mod4_h6p3]; norm_num
lemma Ipow_5_h6p3 : Complex.I ^ 5 = Complex.I := by rw [I_pow_mod4_h6p3]; norm_num
lemma Ipow_6_h6p3 : Complex.I ^ 6 = -1 := by rw [I_pow_mod4_h6p3]; norm_num
lemma Ipow_7_h6p3 : Complex.I ^ 7 = -Complex.I := by rw [I_pow_mod4_h6p3]; norm_num
lemma Ipow_8_h6p3 : Complex.I ^ 8 = (1:ℂ) := by rw [I_pow_mod4_h6p3]; norm_num
lemma Ipow_9_h6p3 : Complex.I ^ 9 = Complex.I := by rw [I_pow_mod4_h6p3]; norm_num
lemma Ipow_10_h6p3 : Complex.I ^ 10 = -1 := by rw [I_pow_mod4_h6p3]; norm_num
lemma Ipow_11_h6p3 : Complex.I ^ 11 = -Complex.I := by rw [I_pow_mod4_h6p3]; norm_num
lemma Ipow_12_h6p3 : Complex.I ^ 12 = (1:ℂ) := by rw [I_pow_mod4_h6p3]; norm_num
lemma Ipow_13_h6p3 : Complex.I ^ 13 = Complex.I := by rw [I_pow_mod4_h6p3]; norm_num
lemma Ipow_14_h6p3 : Complex.I ^ 14 = -1 := by rw [I_pow_mod4_h6p3]; norm_num
lemma Ipow_15_h6p3 : Complex.I ^ 15 = -Complex.I := by rw [I_pow_mod4_h6p3]; norm_num
lemma Ipow_16_h6p3 : Complex.I ^ 16 = (1:ℂ) := by rw [I_pow_mod4_h6p3]; norm_num
lemma Ipow_17_h6p3 : Complex.I ^ 17 = Complex.I := by rw [I_pow_mod4_h6p3]; norm_num
lemma Ipow_18_h6p3 : Complex.I ^ 18 = -1 := by rw [I_pow_mod4_h6p3]; norm_num
lemma Ipow_19_h6p3 : Complex.I ^ 19 = -Complex.I := by rw [I_pow_mod4_h6p3]; norm_num
lemma Ipow_20_h6p3 : Complex.I ^ 20 = (1:ℂ) := by rw [I_pow_mod4_h6p3]; norm_num
lemma Ipow_21_h6p3 : Complex.I ^ 21 = Complex.I := by rw [I_pow_mod4_h6p3]; norm_num
lemma Ipow_22_h6p3 : Complex.I ^ 22 = -1 := by rw [I_pow_mod4_h6p3]; norm_num
lemma Ipow_23_h6p3 : Complex.I ^ 23 = -Complex.I := by rw [I_pow_mod4_h6p3]; norm_num
lemma Ipow_24_h6p3 : Complex.I ^ 24 = (1:ℂ) := by rw [I_pow_mod4_h6p3]; norm_num

lemma sum_Icc_16_h6p3 {M : Type*} [AddCommMonoid M] (f : ℕ → M) :
    (∑ a ∈ (Finset.Icc (1:ℕ) 16 : Finset ℕ), f a) = f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 + f 8 + f 9 + f 10 + f 11 + f 12 + f 13 + f 14 + f 15 + f 16 := by
  rw [Finset.sum_Icc_succ_top (a := 1) (b := 15) (by norm_num)]
  rw [Finset.sum_Icc_succ_top (a := 1) (b := 14) (by norm_num)]
  rw [Finset.sum_Icc_succ_top (a := 1) (b := 13) (by norm_num)]
  rw [Finset.sum_Icc_succ_top (a := 1) (b := 12) (by norm_num)]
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


end LeanLab.HelfgottMajor.Feed1127LowZeroEMHalf
