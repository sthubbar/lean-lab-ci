/-
Split of theorem leaf_short_interval_divisor_fourth_moment561 in
LeanLab.BHP1997.Decomp561b: the unweighted fourth divisor moment on the even
part of the short frequency interval, display 2.8 of the folder.
One moment supply estimate plus three elementary estimates of the interval.
AI wrote the Lean code. Goldbach is open.
-/
import LeanLab.Dudek2014.SmallRange
import LeanLab.BHP1997.Decomp561a
import LeanLab.PNTSieve.SelbergBounds

namespace LeanLab.BHP1997.Decomp561b
open Finset Decomp561a

/-- P0069 page 3, the short frequency interval length H. -/
noncomputable def intervalLength561 (ε x : ℝ) : ℝ :=
  x ^ ((11 / 20 + ε) * (2 * (1 / 16 - 1 / 10 ^ 5)))
/-- P0069 page 6, the even frequencies in K, expanded independently of the sealed file. -/
noncomputable def frequencies561 (ε x : ℝ) : Finset ℕ :=
  (Finset.Icc ⌈x⌉₊ ⌊x + intervalLength561 ε x⌋₊).filter (fun N : ℕ => Even N)

open Real ArithmeticFunction MeasureTheory Filter Topology
open scoped ArithmeticFunction.zeta ArithmeticFunction.omega Classical
set_option maxHeartbeats 8000000

private lemma quart_tsum_eq_u9x2k {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) :
    ∑' e : ℕ, ((e : ℝ) + 1) ^ 4 * q ^ e =
      (1 + 11 * q + 11 * q ^ 2 + q ^ 3) / (1 - q) ^ 5 := by
  have hnorm : ‖q‖ < 1 := by rw [Real.norm_eq_abs, abs_of_nonneg hq0]; exact hq1
  have h1 := hasSum_coe_mul_geometric_of_norm_lt_one hnorm; have h2 := hasSum_sq_mul_geometric_of_norm_lt_one hnorm; have h3 := hasSum_pow_mul_geometric_of_norm_lt_one (k := 3) hnorm; have h4 := hasSum_pow_mul_geometric_of_norm_lt_one (k := 4) hnorm; have h0 := hasSum_geometric_of_norm_lt_one hnorm; have h3' : HasSum (fun n : ℕ => (n : ℝ) ^ 3 * q ^ n) (q * (1 + 4 * q + q ^ 2) / (1 - q) ^ 4) := by
    convert h3 using 1
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Finset.range_zero]
    norm_num [Nat.stirlingSecond]; field_simp; ring
  have h4' : HasSum (fun n : ℕ => (n : ℝ) ^ 4 * q ^ n) (q * (1 + 11 * q + 11 * q ^ 2 + q ^ 3) / (1 - q) ^ 5) := by
    convert h4 using 1
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Finset.range_zero]
    norm_num [Nat.stirlingSecond]; field_simp; ring
  have hcomb : HasSum (fun e : ℕ => ((e : ℝ) ^ 4 + 4 * (e : ℝ) ^ 3 + 6 * (e : ℝ) ^ 2 + 4 * (e : ℝ) + 1) * q ^ e)
      (q * (1 + 11 * q + 11 * q ^ 2 + q ^ 3) / (1 - q) ^ 5 +
        4 * (q * (1 + 4 * q + q ^ 2) / (1 - q) ^ 4) +
        6 * (q * (1 + q) / (1 - q) ^ 3) +
        4 * (q / (1 - q) ^ 2) + (1 - q)⁻¹) := by
    have h := ((((h4'.add (h3'.mul_left 4)).add (h2.mul_left 6)).add (h1.mul_left 4)).add h0)
    convert h using 1
    ext e
    ring
  have hfun : (fun e : ℕ => ((e : ℝ) ^ 4 + 4 * (e : ℝ) ^ 3 + 6 * (e : ℝ) ^ 2 + 4 * (e : ℝ) + 1) * q ^ e)
      = (fun e : ℕ => ((e : ℝ) + 1) ^ 4 * q ^ e) := by
    funext e; ring
  have hval : q * (1 + 11 * q + 11 * q ^ 2 + q ^ 3) / (1 - q) ^ 5 +
        4 * (q * (1 + 4 * q + q ^ 2) / (1 - q) ^ 4) +
        6 * (q * (1 + q) / (1 - q) ^ 3) +
        4 * (q / (1 - q) ^ 2) + (1 - q)⁻¹
      = (1 + 11 * q + 11 * q ^ 2 + q ^ 3) / (1 - q) ^ 5 := by
    have hne : (1 - q) ≠ 0 := by linarith
    field_simp; ring
  rw [hfun, hval] at hcomb; exact hcomb.tsum_eq
private lemma quart_factor_le_u9x2k {q : ℝ} (hq0 : 0 ≤ q) (hq34 : q ≤ 3 / 4) :
    ∑' e : ℕ, ((e : ℝ) + 1) ^ 4 * q ^ e ≤ ((1 + q) / (1 - q) ^ 3) ^ 4 := by
  have hq1 : q < 1 := by linarith
  rw [quart_tsum_eq_u9x2k hq0 hq1]; have hden5 : 0 < (1 - q) ^ 5 := by positivity
  have hden7 : 0 < (1 - q) ^ 7 := by positivity
  have hden3 : 0 < (1 - q) ^ 3 := by positivity
  rw [div_le_iff₀ hden5]; have hrhs : ((1 + q) / (1 - q) ^ 3) ^ 4 * (1 - q) ^ 5 = (1 + q) ^ 4 / (1 - q) ^ 7 := by
    have hne : (1 - q) ≠ 0 := by linarith
    field_simp
  rw [hrhs, le_div_iff₀ hden7]; have hgoal : (1 + 11 * q + 11 * q ^ 2 + q ^ 3) * (1 - q) ^ 7 ≤ (1 + q) ^ 4 := by
    have hu : 0 ≤ 1 - 4 * q / 3 := by linarith
    have hPsum : q ^ 7 + 3 * q ^ 6 - 48 * q ^ 5 + 168 * q ^ 4 - 294 * q ^ 3 + 294 * q ^ 2 - 167 * q + 51
        = 51 * (1 - 4 * q / 3) ^ 7 + 309 * q * (1 - 4 * q / 3) ^ 6
          + 862 * q ^ 2 * (1 - 4 * q / 3) ^ 5 + (12994 / 9 : ℝ) * q ^ 3 * (1 - 4 * q / 3) ^ 4
          + (13960 / 9 : ℝ) * q ^ 4 * (1 - 4 * q / 3) ^ 3
          + (28432 / 27 : ℝ) * q ^ 5 * (1 - 4 * q / 3) ^ 2
          + (100313 / 243 : ℝ) * q ^ 6 * (1 - 4 * q / 3)
          + (1927 / 27 : ℝ) * q ^ 7 := by ring
    have hP : 0 ≤ q ^ 7 + 3 * q ^ 6 - 48 * q ^ 5 + 168 * q ^ 4 - 294 * q ^ 3 + 294 * q ^ 2 - 167 * q + 51 := by
      rw [hPsum]; positivity
    have hdiff : (1 + q) ^ 4 - (1 + 11 * q + 11 * q ^ 2 + q ^ 3) * (1 - q) ^ 7
        = q ^ 2 * (1 + q) * (q ^ 7 + 3 * q ^ 6 - 48 * q ^ 5 + 168 * q ^ 4 - 294 * q ^ 3 + 294 * q ^ 2 - 167 * q + 51) := by ring
    have hq2 : 0 ≤ q ^ 2 := sq_nonneg q; have hq1p : 0 ≤ 1 + q := by linarith
    have hprod : 0 ≤ q ^ 2 * (1 + q) * (q ^ 7 + 3 * q ^ 6 - 48 * q ^ 5 + 168 * q ^ 4 - 294 * q ^ 3 + 294 * q ^ 2 - 167 * q + 51) :=
      mul_nonneg (mul_nonneg hq2 hq1p) hP
    linarith
  calc (1 + 11 * q + 11 * q ^ 2 + q ^ 3) * (1 - q) ^ 7 ≤ (1 + q) ^ 4 := hgoal

private lemma log_factorial_eq_u9x2k (n : ℕ) :
    Real.log ((n.factorial : ℕ) : ℝ) =
      ∑ p ∈ Nat.primesLE n, ((n.factorial.factorization p : ℕ) : ℝ) * Real.log p := by
  rw [Real.log_nat_eq_sum_factorization]; apply Finsupp.sum_of_support_subset
  · intro p hp
    rw [Nat.support_factorization] at hp; have hpp := Nat.prime_of_mem_primeFactors hp; have hle : p ≤ n := (Nat.Prime.dvd_factorial hpp).1 (Nat.dvd_of_mem_primeFactors hp); rw [Nat.primesLE_eq_filter_Icc_zero, mem_filter, Finset.mem_Icc]; exact ⟨⟨Nat.zero_le _, hle⟩, hpp⟩
  · intro p _; simp
private lemma two_terms_le_u9x2k (n p : ℕ) (hp : p.Prime) :
    n / p + n / p ^ 2 ≤ n.factorial.factorization p := by
  rw [Nat.factorization_factorial hp (b := Nat.log p n + 3) (by omega)]; have hsub : ({1, 2} : Finset ℕ) ⊆ Ico 1 (Nat.log p n + 3) := by
    intro i hi; simp at hi; simp; omega
  calc n / p + n / p ^ 2 = ∑ i ∈ ({1, 2} : Finset ℕ), n / p ^ i := by
        rw [sum_pair (by norm_num)]; simp
    _ ≤ _ := sum_le_sum_of_subset hsub
private lemma div_sub_one_le_u9x2k (n d : ℕ) (hd : 0 < d) : (n : ℝ) / d - 1 ≤ ((n / d : ℕ) : ℝ) := by
  have h := Nat.lt_div_mul_add (a := n) hd; have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  rw [sub_le_iff_le_add, div_le_iff₀ hd']; have : (n : ℝ) < ((n / d : ℕ) : ℝ) * d + d := by exact_mod_cast h
  nlinarith
private lemma Q_prime_u9x2k : ∀ p ∈ ({2, 3, 5, 7, 11, 13} : Finset ℕ), p.Prime := by
  intro p hp; simp at hp; rcases hp with h | h | h | h | h | h <;> subst h <;> norm_num
private lemma Q_sub_u9x2k (n : ℕ) (hn : 13 ≤ n) : ({2, 3, 5, 7, 11, 13} : Finset ℕ) ⊆ Nat.primesLE n := by
  intro p hp; have hle : p ≤ 13 := by simp at hp; omega
  rw [Nat.primesLE_eq_filter_Icc_zero, mem_filter, Finset.mem_Icc]; exact ⟨⟨Nat.zero_le _, by omega⟩, Q_prime_u9x2k p hp⟩
private lemma legendre_lower_u9x2k (n : ℕ) (hn : 13 ≤ n) :
    (n : ℝ) * ∑ p ∈ Nat.primesLE n, Real.log p / p - ∑ p ∈ Nat.primesLE n, Real.log p
      + ∑ p ∈ ({2, 3, 5, 7, 11, 13} : Finset ℕ), ((n : ℝ) / p ^ 2 - 1) * Real.log p ≤ Real.log ((n.factorial : ℕ) : ℝ) := by
  rw [log_factorial_eq_u9x2k]; have hQ := Q_sub_u9x2k n hn; have key : ∀ p ∈ Nat.primesLE n,
      ((n : ℝ) / p - 1) * Real.log p + (if p ∈ ({2, 3, 5, 7, 11, 13} : Finset ℕ) then ((n : ℝ) / p ^ 2 - 1) * Real.log p else 0)
        ≤ ((n.factorial.factorization p : ℕ) : ℝ) * Real.log p := by
    intro p hp; have hpp : p.Prime := (Nat.prime_of_mem_primesBelow hp); have hp0 : 0 < p := hpp.pos; have hlog : 0 ≤ Real.log p := Real.log_nonneg (by exact_mod_cast hpp.one_le); have h1 := div_sub_one_le_u9x2k n p hp0; have h2 := div_sub_one_le_u9x2k n (p ^ 2) (by positivity); have h3 : ((n / p : ℕ) : ℝ) + ((n / p ^ 2 : ℕ) : ℝ) ≤ ((n.factorial.factorization p : ℕ) : ℝ) := by
      exact_mod_cast two_terms_le_u9x2k n p hpp
    have h20 : (0 : ℝ) ≤ ((n / p ^ 2 : ℕ) : ℝ) := Nat.cast_nonneg _
    push_cast at h2
    split_ifs
    · nlinarith
    · nlinarith
  calc _ = ∑ p ∈ Nat.primesLE n, (((n : ℝ) / p - 1) * Real.log p
          + (if p ∈ ({2, 3, 5, 7, 11, 13} : Finset ℕ) then ((n : ℝ) / p ^ 2 - 1) * Real.log p else 0)) := by
        rw [sum_add_distrib, ← sum_filter, filter_mem_eq_inter, Finset.inter_eq_right.mpr hQ, mul_sum,
          ← sum_sub_distrib]
        congr 1
        apply sum_congr rfl; intro p hp; ring
    _ ≤ _ := sum_le_sum key
private lemma log_two_bounds_u9x2k : 0.6931471803 < Real.log 2 ∧ Real.log 2 < 0.6931471808 :=
  ⟨Real.log_two_gt_d9, Real.log_two_lt_d9⟩
private lemma log_ge_of_pow_u9x2k (p a b : ℕ) (h : 2 ^ a ≤ p ^ b) (hb : 0 < b) :
    (a : ℝ) / b * Real.log 2 ≤ Real.log p := by
  have hp : (0 : ℝ) < (2 : ℝ) ^ a := by positivity
  have := Real.log_le_log hp (by exact_mod_cast h : (2 : ℝ) ^ a ≤ (p : ℝ) ^ b); rw [Real.log_pow, Real.log_pow] at this; have hb' : (0 : ℝ) < b := by exact_mod_cast hb
  rw [div_mul_eq_mul_div, div_le_iff₀ hb']; linarith
private lemma log_le_of_pow_u9x2k (p a : ℕ) (hp : 0 < p) (h : p ≤ 2 ^ a) :
    Real.log p ≤ a * Real.log 2 := by
  have := Real.log_le_log (by exact_mod_cast hp) (by exact_mod_cast h : ((p : ℕ) : ℝ) ≤ ((2 ^ a : ℕ) : ℝ))
  push_cast at this; rw [Real.log_pow] at this; exact this
private lemma TQ_ge_u9x2k : 2 * Real.log 2 - 1 + 0.04 < ∑ p ∈ ({2, 3, 5, 7, 11, 13} : Finset ℕ), Real.log p / (p : ℝ) ^ 2 := by
  have l3 := log_ge_of_pow_u9x2k 3 19 12 (by norm_num) (by norm_num); have l5 := log_ge_of_pow_u9x2k 5 23 10 (by norm_num) (by norm_num); have l7 := log_ge_of_pow_u9x2k 7 14 5 (by norm_num) (by norm_num); have l11 := log_ge_of_pow_u9x2k 11 10 3 (by norm_num) (by norm_num); have l13 := log_ge_of_pow_u9x2k 13 11 3 (by norm_num) (by norm_num); have h2 := log_two_bounds_u9x2k; rw [sum_insert (by decide), sum_insert (by decide), sum_insert (by decide), sum_insert (by decide),
    sum_insert (by decide), sum_singleton]
  push_cast at l3 l5 l7 l11 l13 ⊢
  norm_num at l3 l5 l7 l11 l13 ⊢; linarith
private lemma thetaQ_le_u9x2k : ∑ p ∈ ({2, 3, 5, 7, 11, 13} : Finset ℕ), Real.log p ≤ 17 * Real.log 2 := by
  have l3 := log_le_of_pow_u9x2k 3 2 (by norm_num) (by norm_num); have l5 := log_le_of_pow_u9x2k 5 3 (by norm_num) (by norm_num); have l7 := log_le_of_pow_u9x2k 7 3 (by norm_num) (by norm_num); have l11 := log_le_of_pow_u9x2k 11 4 (by norm_num) (by norm_num); have l13 := log_le_of_pow_u9x2k 13 4 (by norm_num) (by norm_num); rw [sum_insert (by decide), sum_insert (by decide), sum_insert (by decide), sum_insert (by decide),
    sum_insert (by decide), sum_singleton]
  push_cast at l3 l5 l7 l11 l13 ⊢
  linarith
private theorem sum_log_div_lt_log_u9x2k (n : ℕ) (hn : 1000 ≤ n) :
    ∑ p ∈ Nat.primesLE n, Real.log p / p < Real.log n := by
  have hn13 : 13 ≤ n := by omega
  have hnR : (1000 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  have hL := legendre_lower_u9x2k n hn13; have hfac : Real.log ((n.factorial : ℕ) : ℝ) ≤ n * Real.log n - n + Real.log n + 1 := by
    have h := Real.sum_log_le (x := (n : ℝ)) (by linarith); rw [Nat.floor_natCast, Real.sum_log_eq_log_factorial] at h; exact h
  have hθ : ∑ p ∈ Nat.primesLE n, Real.log p ≤ Real.log 4 * n := by
    rw [← Chebyshev.theta_eq_sum_primesLE_log]; exact Chebyshev.theta_le_log4_mul_x hn0.le
  have hlog4 : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
  have hQs : ∑ p ∈ ({2, 3, 5, 7, 11, 13} : Finset ℕ), ((n : ℝ) / p ^ 2 - 1) * Real.log p
      = n * ∑ p ∈ ({2, 3, 5, 7, 11, 13} : Finset ℕ), Real.log p / (p : ℝ) ^ 2 - ∑ p ∈ ({2, 3, 5, 7, 11, 13} : Finset ℕ), Real.log p := by
    rw [mul_sum, ← sum_sub_distrib]; apply sum_congr rfl; intro p _; ring
  have hT := TQ_ge_u9x2k; have hθQ := thetaQ_le_u9x2k; have h2 := log_two_bounds_u9x2k; have hlogn : Real.log n ≤ n / 100 + 5 := by
    have h1 := Real.log_le_sub_one_of_pos (x := (n : ℝ) / 100) (by positivity); rw [Real.log_div hn0.ne' (by norm_num)] at h1; have : Real.log 100 ≤ 7 * Real.log 2 := by
      have := log_le_of_pow_u9x2k 100 7 (by norm_num) (by norm_num); push_cast at this; exact this
    linarith
  rw [hQs] at hL; set T := ∑ p ∈ ({2, 3, 5, 7, 11, 13} : Finset ℕ), Real.log p / (p : ℝ) ^ 2; set S := ∑ p ∈ Nat.primesLE n, Real.log p / p; rw [hlog4] at hθ; have hnT := mul_lt_mul_of_pos_left hT hn0; have e1 : (n : ℝ) * (2 * Real.log 2 - 1 + 4e-2) = 2 * Real.log 2 * n - n + 4e-2 * n := by ring
  rw [e1] at hnT; have hmain : n * S < n * Real.log n := by
    linarith [h2.2]
  exact lt_of_mul_lt_mul_left hmain hn0.le
private lemma sum_log_prime_div_le_u9x2k (N : ℕ) (hN : 1 ≤ N) :
    (∑ p ∈ (Finset.Icc 1 N).filter Nat.Prime, Real.log p / (p : ℝ)) ≤ Real.log N + 7 := by
  rcases le_or_gt 1000 N with h | h
  · have hlt := sum_log_div_lt_log_u9x2k N h
    have hfilter : (∑ p ∈ (Finset.Icc 1 N).filter Nat.Prime, Real.log p / (p : ℝ))
        = ∑ p ∈ Nat.primesLE N, Real.log p / p := by
      rw [Nat.primesLE_eq_filter_Icc_one]
    rw [hfilter]; linarith
  · have hmono : (∑ p ∈ (Finset.Icc 1 N).filter Nat.Prime, Real.log p / (p : ℝ))
        ≤ ∑ p ∈ (Finset.Icc 1 1000).filter Nat.Prime, Real.log p / (p : ℝ) := by
      apply Finset.sum_le_sum_of_subset_of_nonneg
      · intro p hp
        rw [Finset.mem_filter] at hp ⊢; rw [Finset.mem_Icc] at hp ⊢; exact ⟨⟨hp.1.1, by omega⟩, hp.2⟩
      · intro p hp _; have hp' := (Finset.mem_filter.mp hp).2
        exact div_nonneg (Real.log_nonneg (by exact_mod_cast hp'.one_le : (1 : ℝ) ≤ (p : ℝ))) (Nat.cast_nonneg _)
    have h1000 : (∑ p ∈ (Finset.Icc 1 1000).filter Nat.Prime, Real.log p / (p : ℝ)) < Real.log 1000 := by
      have hlt := sum_log_div_lt_log_u9x2k 1000 le_rfl; have hfilter : (∑ p ∈ (Finset.Icc 1 1000).filter Nat.Prime, Real.log p / (p : ℝ))
          = ∑ p ∈ Nat.primesLE 1000, Real.log p / p := by
        rw [Nat.primesLE_eq_filter_Icc_one]
      rw [hfilter]; exact hlt
    have hlog1000 : Real.log 1000 < 7 := by
      rw [Real.log_lt_iff_lt_exp (by norm_num)]; have he := Real.exp_one_gt_d9
      calc (1000 : ℝ) < 2.7182818283 ^ 7 := by norm_num
        _ ≤ Real.exp 1 ^ 7 := pow_le_pow_left₀ (by norm_num) he.le 7
        _ = Real.exp 7 := by rw [← Real.exp_nat_mul]; norm_num
    have hlogN0 : 0 ≤ Real.log N := Real.log_nonneg (by exact_mod_cast hN); linarith
private lemma primesum_range_eq_u9x2k (n : ℕ) :
    (∑ i ∈ Finset.range (n + 1), (if Nat.Prime i then Real.log i / (i : ℝ) else 0)) =
      ∑ p ∈ (Finset.Icc 1 n).filter Nat.Prime, Real.log p / (p : ℝ) := by
  rw [Finset.sum_filter]; have hset : Finset.range (n + 1) = Finset.Icc 0 n := by
    ext k; simp only [Finset.mem_range, Finset.mem_Icc]; omega
  rw [hset]; have hsplit : Finset.Icc 0 n = insert 0 (Finset.Icc 1 n) := by
    ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  rw [hsplit, Finset.sum_insert (by simp)]; norm_num
private lemma prime_inv_abel_u9x2k (N : ℕ) (hN : 2 ≤ N) :
    (∑ p ∈ (Finset.Icc 1 N).filter Nat.Prime, (1 : ℝ) / (p : ℝ)) =
      (∑ p ∈ (Finset.Icc 1 N).filter Nat.Prime, Real.log p / (p : ℝ)) / Real.log N
        + ∑ n ∈ Finset.Ico 2 N,
          (∑ p ∈ (Finset.Icc 1 n).filter Nat.Prime, Real.log p / (p : ℝ))
            * (1 / Real.log n - 1 / Real.log ((n : ℝ) + 1)) := by
  let f : ℕ → ℝ := fun n => 1 / Real.log n; let g : ℕ → ℝ := fun n => if Nat.Prime n then Real.log n / (n : ℝ) else 0; have hpart := Finset.sum_Ioc_by_parts f g (m := 1) (n := N) (by omega); have hLHS : (∑ i ∈ Finset.Ioc 1 N, f i • g i) =
      ∑ p ∈ (Finset.Icc 1 N).filter Nat.Prime, (1 : ℝ) / (p : ℝ) := by
    have hset : (Finset.Icc 1 N).filter Nat.Prime = (Finset.Ioc 1 N).filter Nat.Prime := by
      ext p; simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ioc]
      constructor
      · rintro ⟨⟨h1, h2⟩, hp⟩; have hp2 := hp.two_le; exact ⟨⟨by omega, h2⟩, hp⟩
      · rintro ⟨⟨h1, h2⟩, hp⟩; exact ⟨⟨by omega, h2⟩, hp⟩
    rw [hset, Finset.sum_filter]; apply Finset.sum_congr rfl; intro p hp
    simp only [f, g, smul_eq_mul]
    split_ifs with hpp
    · have hp0 : (p : ℝ) ≠ 0 := by exact_mod_cast hpp.ne_zero
      have hlogp : Real.log (p : ℝ) ≠ 0 := by
        exact (Real.log_pos (by exact_mod_cast hpp.one_lt : (1 : ℝ) < (p : ℝ))).ne'
      field_simp
    · simp
  have hG : ∀ i : ℕ, 1 ≤ i →
      (∑ j ∈ Finset.range (i + 1), g j) =
        ∑ p ∈ (Finset.Icc 1 i).filter Nat.Prime, Real.log p / (p : ℝ) := by
    intro i hi; have := primesum_range_eq_u9x2k i
    simpa only [g] using this
  have hG2 : (∑ j ∈ Finset.range 2, g j) = 0 := by
    simp [g, Finset.sum_range_succ]
  have hmain := hpart; rw [hLHS, hG N (by omega), hG2, smul_eq_mul, smul_zero, sub_zero] at hmain; have hsum : (∑ i ∈ Finset.Ioc 1 (N - 1), (f (i + 1) - f i) • (∑ j ∈ Finset.range (i + 1), g j))
      = - ∑ n ∈ Finset.Ico 2 N,
          (∑ p ∈ (Finset.Icc 1 n).filter Nat.Prime, Real.log p / (p : ℝ))
            * (1 / Real.log n - 1 / Real.log ((n : ℝ) + 1)) := by
    rw [← Finset.sum_neg_distrib]; have hIoc_eq : Finset.Ioc 1 (N - 1) = Finset.Ico 2 N := by
      ext k; simp only [Finset.mem_Ioc, Finset.mem_Ico]; omega
    rw [← hIoc_eq]; apply Finset.sum_congr rfl; intro i hi; rw [Finset.mem_Ioc] at hi; have hi1 : 1 ≤ i := by omega
    rw [hG i hi1]
    simp only [f, smul_eq_mul]
    have hlogi : Real.log (i : ℝ) ≠ 0 := by
      have hi2 : (1 : ℝ) < (i : ℝ) := by exact_mod_cast (by omega : 1 < i)
      exact (Real.log_pos hi2).ne'
    have hlogi1 : Real.log ((i : ℝ) + 1) ≠ 0 := by
      have hi2 : (1 : ℝ) < (i : ℝ) + 1 := by
        have h : (1 : ℕ) < i + 1 := by omega
        have hR : (1 : ℝ) < ((i + 1 : ℕ) : ℝ) := by exact_mod_cast h
        push_cast at hR; linarith
      exact (Real.log_pos hi2).ne'
    have hcast : ((i + 1 : ℕ) : ℝ) = (i : ℝ) + 1 := by push_cast; ring
    rw [hcast]; field_simp [hlogi, hlogi1]; ring
  rw [hsum] at hmain; have hfN : f N = (Real.log N)⁻¹ := by simp [f, one_div]
  rw [hfN] at hmain
  simpa only [one_mul, div_eq_mul_inv, mul_comm, sub_neg_eq_add] using hmain
private lemma sum_inv_primes_le_u9x2k (N : ℕ) (hN : 2 ≤ N) :
    (∑ p ∈ (Finset.Icc 1 N).filter Nat.Prime, (1 : ℝ) / (p : ℝ)) ≤ Real.log (Real.log N) + 12 := by
  have hN2 : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hlog2pos : 0 < Real.log 2 := Real.log_pos one_lt_two; have hlogNpos : 0 < Real.log N := Real.log_pos (by exact_mod_cast (by omega : 1 < N)); have hLN : Real.log 2 ≤ Real.log N := Real.log_le_log (by norm_num : (0 : ℝ) < 2) hN2; have habel := prime_inv_abel_u9x2k N hN; have hb : (∑ p ∈ (Finset.Icc 1 N).filter Nat.Prime, Real.log p / (p : ℝ)) / Real.log N
      ≤ 1 + 7 / Real.log N := by
    have hF := sum_log_prime_div_le_u9x2k N (by omega)
    calc (∑ p ∈ (Finset.Icc 1 N).filter Nat.Prime, Real.log p / (p : ℝ)) / Real.log N
        ≤ (Real.log N + 7) / Real.log N := div_le_div_of_nonneg_right hF hlogNpos.le
      _ = 1 + 7 / Real.log N := by field_simp
  have hdiff_nonneg : ∀ n ∈ Finset.Ico 2 N, 0 ≤ 1 / Real.log n - 1 / Real.log ((n : ℝ) + 1) := by
    intro n hn; rw [Finset.mem_Ico] at hn; have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn.1
    have hlogpos : 0 < Real.log n := Real.log_pos (by linarith); exact sub_nonneg.mpr (one_div_le_one_div_of_le hlogpos (Real.log_le_log (by linarith) (by linarith)))
  have hterm : ∀ n ∈ Finset.Ico 2 N,
      (∑ p ∈ (Finset.Icc 1 n).filter Nat.Prime, Real.log p / (p : ℝ)) * (1 / Real.log n - 1 / Real.log ((n : ℝ) + 1)) ≤
      (Real.log (Real.log ((n : ℝ) + 1)) - Real.log (Real.log n)) +
        7 * (1 / Real.log n - 1 / Real.log ((n : ℝ) + 1)) := by
    intro n hn; rw [Finset.mem_Ico] at hn; have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn.1
    have hl : 0 < Real.log n := Real.log_pos (by linarith); have hl1 : 0 < Real.log ((n : ℝ) + 1) := Real.log_pos (by linarith); have hd := hdiff_nonneg n (by rw [Finset.mem_Ico]; exact ⟨hn.1, hn.2⟩); have hFn := sum_log_prime_div_le_u9x2k n (by omega); have h1 : (∑ p ∈ (Finset.Icc 1 n).filter Nat.Prime, Real.log p / (p : ℝ)) * (1 / Real.log n - 1 / Real.log ((n : ℝ) + 1)) ≤
        (Real.log n + 7) * (1 / Real.log n - 1 / Real.log ((n : ℝ) + 1)) :=
      mul_le_mul_of_nonneg_right hFn hd
    have h2 : Real.log n * (1 / Real.log n - 1 / Real.log ((n : ℝ) + 1)) ≤
        Real.log (Real.log ((n : ℝ) + 1)) - Real.log (Real.log n) := by
      rw [← Real.log_div hl1.ne' hl.ne']; have := Real.one_sub_inv_le_log_of_pos (div_pos hl1 hl); rw [inv_div] at this; have e : Real.log n * (1 / Real.log n - 1 / Real.log ((n : ℝ) + 1)) =
          1 - Real.log n / Real.log ((n : ℝ) + 1) := by field_simp
      rw [e]; exact this
    have h3 : (Real.log n + 7) * (1 / Real.log n - 1 / Real.log ((n : ℝ) + 1)) =
        Real.log n * (1 / Real.log n - 1 / Real.log ((n : ℝ) + 1)) + 7 * (1 / Real.log n - 1 / Real.log ((n : ℝ) + 1)) := by ring
    rw [h3] at h1; linarith
  have hs := Finset.sum_le_sum hterm; rw [Finset.sum_add_distrib, ← Finset.mul_sum] at hs; have ht1 : ∑ n ∈ Finset.Ico 2 N, (Real.log (Real.log ((n : ℝ) + 1)) - Real.log (Real.log n)) =
      Real.log (Real.log N) - Real.log (Real.log 2) := by
    have htele : ∀ M : ℕ, 2 ≤ M →
        ∑ n ∈ Finset.Ico 2 M, (Real.log (Real.log ((n : ℝ) + 1)) - Real.log (Real.log n)) =
          Real.log (Real.log M) - Real.log (Real.log 2) := by
      intro M hM
      induction M, hM using Nat.le_induction with
      | base => simp
      | succ M hM ih =>
          rw [Finset.sum_Ico_succ_top hM, ih]
          push_cast
          ring
    exact htele N hN
  have ht2 : ∑ n ∈ Finset.Ico 2 N, (1 / Real.log n - 1 / Real.log ((n : ℝ) + 1)) =
      1 / Real.log 2 - 1 / Real.log N := by
    have htele : ∀ M : ℕ, 2 ≤ M →
        ∑ n ∈ Finset.Ico 2 M, (1 / Real.log n - 1 / Real.log ((n : ℝ) + 1)) =
          1 / Real.log 2 - 1 / Real.log M := by
      intro M hM
      induction M, hM using Nat.le_induction with
      | base => simp
      | succ M hM ih =>
          rw [Finset.sum_Ico_succ_top hM, ih]
          push_cast
          ring
    exact htele N hN
  rw [ht1, ht2] at hs; have hl2a : 0.6931471803 < Real.log 2 := Real.log_two_gt_d9; have h7 : 7 / Real.log 2 ≤ 10.11 := by rw [div_le_iff₀ hlog2pos]; linarith
  have hll2 : -Real.log (Real.log 2) ≤ 0.45 := by
    have := Real.one_sub_inv_le_log_of_pos hlog2pos; have hinv : (Real.log 2)⁻¹ ≤ 1.443 := by
      rw [inv_le_comm₀ hlog2pos (by norm_num)]; norm_num; linarith
    linarith
  have hNrec : 1 / Real.log N ≤ 1 / Real.log 2 := one_div_le_one_div_of_le hlog2pos hLN; have hrec2 : 1 / Real.log 2 ≤ 2 := by rw [div_le_iff₀ hlog2pos]; nlinarith [Real.log_two_gt_d9]
  have hNpos2 : 0 ≤ 1 / Real.log N := by positivity
  have h7N2 : 7 * (1 / Real.log N) ≤ 14 := by nlinarith
  have hcomb : (∑ p ∈ (Finset.Icc 1 N).filter Nat.Prime, Real.log p / (p : ℝ)) / Real.log N
      + ∑ n ∈ Finset.Ico 2 N, (∑ p ∈ (Finset.Icc 1 n).filter Nat.Prime, Real.log p / (p : ℝ)) * (1 / Real.log n - 1 / Real.log ((n : ℝ) + 1))
      ≤ Real.log (Real.log N) + 12 := by
    have hb' : (∑ p ∈ (Finset.Icc 1 N).filter Nat.Prime, Real.log p / (p : ℝ)) / Real.log N ≤ 1 + 7 / Real.log N := hb; have hsum_bound := hs; have hcombine : (1 + 7 / Real.log N) + (Real.log (Real.log N) - Real.log (Real.log 2) + 7 * (1 / Real.log 2 - 1 / Real.log N))
        = Real.log (Real.log N) + 1 - Real.log (Real.log 2) + 7 / Real.log 2 := by
      have h1 : Real.log N ≠ 0 := hlogNpos.ne'; have h2 : Real.log 2 ≠ 0 := hlog2pos.ne'; field_simp; ring
    have hLL := hll2; have h7b := h7; have hbound : (1 + 7 / Real.log N) + (Real.log (Real.log N) - Real.log (Real.log 2) + 7 * (1 / Real.log 2 - 1 / Real.log N))
        ≤ Real.log (Real.log N) + 12 := by
      rw [hcombine]; linarith
    linarith
  exact habel.trans_le hcomb

private lemma dvd_card_four_mul_u9x2k {m n : ℕ} (h : m.Coprime n) :
    (((m * n).divisors.card : ℝ)) ^ 4 = (((m.divisors.card : ℝ)) ^ 4) * (((n.divisors.card : ℝ)) ^ 4) := by
  rw [Nat.Coprime.card_divisors_mul h]; push_cast; ring
private lemma dvd_card_four_prime_pow_le_u9x2k {p : ℕ} (hp : p.Prime) (e : ℕ) :
    (((p ^ e).divisors.card : ℝ)) ^ 4 ≤ (16 : ℝ) ^ e := by
  have hcard : ((p ^ e).divisors.card : ℝ) = (e : ℝ) + 1 := by rw [Nat.divisors_prime_pow hp, Finset.card_map, Finset.card_range]; push_cast; ring
  rw [hcard]; have h2 : ∀ e : ℕ, (e : ℝ) + 1 ≤ (2 : ℝ) ^ e := by
    intro e; induction e with
    | zero => norm_num
    | succ e ih =>
      rw [pow_succ]; have he0 : (0 : ℝ) ≤ e := Nat.cast_nonneg e; push_cast
      calc (e : ℝ) + 1 + 1 ≤ 2 * ((e : ℝ) + 1) := by linarith
        _ ≤ 2 * (2 : ℝ) ^ e := by gcongr
        _ = (2 : ℝ) ^ e * 2 := by ring
  calc ((e : ℝ) + 1) ^ 4 ≤ ((2 : ℝ) ^ e) ^ 4 := pow_le_pow_left₀ (by positivity) (h2 e) 4
    _ = (16 : ℝ) ^ e := by rw [← pow_mul, show e * 4 = 4 * e by ring, pow_mul]; norm_num
private lemma exists_pow_le_two_pow_u9x2k (k : ℕ) : ∃ M : ℝ, 1 ≤ M ∧ ∀ a : ℕ, ((a : ℝ) + 1) ^ k ≤ M * 2 ^ a := by
  have ht := tendsto_pow_const_div_const_pow_of_one_lt k (r := 2) one_lt_two; have ht' : Tendsto (fun a : ℕ => ((a + 1 : ℕ) : ℝ) ^ k / 2 ^ (a + 1)) atTop (𝓝 0) := ht.comp (tendsto_add_atTop_nat 1)
  obtain ⟨S, hS⟩ := ht'.bddAbove_range
  refine ⟨max 1 (2 * S), le_max_left _ _, fun a => ?_⟩
  have h1 : ((a + 1 : ℕ) : ℝ) ^ k / 2 ^ (a + 1) ≤ S := hS ⟨a, rfl⟩; have h2 : (0 : ℝ) < 2 ^ (a + 1) := by positivity
  rw [div_le_iff₀ h2] at h1; push_cast at h1; have h3 : (0 : ℝ) < 2 ^ a := by positivity
  calc ((a : ℝ) + 1) ^ k ≤ S * 2 ^ (a + 1) := h1
    _ = (2 * S) * 2 ^ a := by ring
    _ ≤ max 1 (2 * S) * 2 ^ a := by gcongr; exact le_max_right _ _
private lemma prime_pow_factor_le_u9x2k (k : ℕ) (M : ℝ) (hM1 : 1 ≤ M) (hM : ∀ a : ℕ, ((a : ℝ) + 1) ^ k ≤ M * 2 ^ a) (p a : ℕ) (hp : 2 ≤ p) :
    ((a : ℝ) + 1) ^ k ≤ (if p < 2 ^ k then M else 1) * (p : ℝ) ^ a := by
  have hp' : (2 : ℝ) ≤ p := by exact_mod_cast hp
  split_ifs with h
  · calc ((a : ℝ) + 1) ^ k ≤ M * 2 ^ a := hM a
        _ ≤ M * (p : ℝ) ^ a := by gcongr
  · push Not at h
    have ha : (a : ℝ) + 1 ≤ 2 ^ a := by have := Nat.lt_two_pow_self (n := a); exact_mod_cast this
    have hpk : ((2 : ℝ) ^ k) ≤ p := by exact_mod_cast h
    calc ((a : ℝ) + 1) ^ k ≤ ((2 : ℝ) ^ a) ^ k := by gcongr
      _ = ((2 : ℝ) ^ k) ^ a := by rw [← pow_mul, ← pow_mul, mul_comm]
      _ ≤ (p : ℝ) ^ a := by gcongr
      _ = 1 * (p : ℝ) ^ a := by ring
private lemma card_divisors_pow_le_u9x2k (k : ℕ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ n : ℕ, 1 ≤ n → (n.divisors.card : ℝ) ^ k ≤ C * n := by
  obtain ⟨M, hM1, hM⟩ := exists_pow_le_two_pow_u9x2k k
  refine ⟨M ^ (2 ^ k), one_le_pow₀ hM1, fun n hn => ?_⟩
  have hn0 : n ≠ 0 := by omega
  rw [Nat.card_divisors hn0]; push_cast; rw [← prod_pow]; have hg : ∀ p ∈ n.primeFactors, ((n.factorization p : ℝ) + 1) ^ k ≤ (if p < 2 ^ k then M else 1) * (p : ℝ) ^ n.factorization p := by
    intro p hp; exact prime_pow_factor_le_u9x2k k M hM1 hM p _ (Nat.prime_of_mem_primeFactors hp).two_le
  calc ∏ p ∈ n.primeFactors, ((n.factorization p : ℝ) + 1) ^ k
      ≤ ∏ p ∈ n.primeFactors, ((if p < 2 ^ k then M else 1) * (p : ℝ) ^ n.factorization p) := prod_le_prod₀ (fun p _ => by positivity) hg
    _ = (∏ p ∈ n.primeFactors, (if p < 2 ^ k then M else 1)) * ∏ p ∈ n.primeFactors, (p : ℝ) ^ n.factorization p := prod_mul_distrib
    _ ≤ M ^ (2 ^ k) * n := by
        have hn' : (n : ℝ) = ∏ p ∈ n.primeFactors, (p : ℝ) ^ n.factorization p := by
          conv_lhs => rw [Nat.prod_primeFactors_pow_factorization hn0]
          push_cast; rfl
        rw [← hn']; gcongr; rw [← prod_filter, prod_const]; apply pow_le_pow_right₀ hM1
        calc (n.primeFactors.filter (· < 2 ^ k)).card ≤ (range (2 ^ k)).card := by
              apply card_le_card; intro p hp; simp only [mem_filter] at hp; simpa using hp.2
          _ = 2 ^ k := card_range _
private lemma card_divisors_le_rpow_u9x2k (k : ℕ) (hk : 1 ≤ k) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 1 ≤ n → (n.divisors.card : ℝ) ≤ C * (n : ℝ) ^ ((k : ℝ)⁻¹) := by
  obtain ⟨C, hC1, hC⟩ := card_divisors_pow_le_u9x2k k
  refine ⟨C ^ ((k : ℝ)⁻¹), by positivity, fun n hn => ?_⟩
  calc (n.divisors.card : ℝ) = ((n.divisors.card : ℝ) ^ k) ^ ((k : ℝ)⁻¹) := (Real.pow_rpow_inv_natCast (by positivity : (0 : ℝ) ≤ n.divisors.card) (by omega : k ≠ 0)).symm
    _ ≤ (C * n) ^ ((k : ℝ)⁻¹) := Real.rpow_le_rpow (by positivity) (hC n hn) (by positivity)
    _ = C ^ ((k : ℝ)⁻¹) * (n : ℝ) ^ ((k : ℝ)⁻¹) := Real.mul_rpow (by linarith) (by positivity)
private lemma exists_dvd_card_four_le_rpow_u9x2k :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ n : ℕ, 1 ≤ n → (((n.divisors.card : ℝ)) ^ 4) ≤ K * (n : ℝ) ^ (1 / 2000 : ℝ) := by
  obtain ⟨K, hK, hb⟩ := card_divisors_le_rpow_u9x2k 8000 (by norm_num)
  refine ⟨K ^ 4, by positivity, fun n hn => ?_⟩
  have h4 := pow_le_pow_left₀ (Nat.cast_nonneg (α := ℝ) n.divisors.card) (hb n hn) 4
  calc (((n.divisors.card : ℝ)) ^ 4)
      ≤ (K * (n : ℝ) ^ ((8000 : ℝ)⁻¹)) ^ 4 := h4
    _ = K ^ 4 * ((n : ℝ) ^ ((8000 : ℝ)⁻¹)) ^ 4 := by rw [mul_pow]
    _ = K ^ 4 * (n : ℝ) ^ (1 / 2000 : ℝ) := by
        congr 1
        rw [← Real.rpow_natCast ((n : ℝ) ^ ((8000 : ℝ)⁻¹)) 4, ← Real.rpow_mul (Nat.cast_nonneg n)]
        congr 1; norm_num
private lemma card_divisors_mul_le_aux_u9x2k (a b : ℕ) :
    (a * b).divisors.card ≤ a.divisors.card * b.divisors.card := by
  rw [Nat.divisors_mul]; exact Finset.card_mul_le
private lemma divisor_pow_succ_le_aux_u9x2k (r n : ℕ) :
    (n.divisors.card : ℝ) ^ (r + 1) ≤ ∑ d ∈ n.divisors, (d.divisors.card : ℝ) ^ r * ((n / d).divisors.card : ℝ) ^ r := by
  classical
  calc
    _ = ∑ d ∈ n.divisors, (n.divisors.card : ℝ) ^ r := by simp [pow_succ, mul_comm]
    _ ≤ _ := by
      apply Finset.sum_le_sum; intro d hd; have hdn := Nat.dvd_of_mem_divisors hd; have hτ : n.divisors.card ≤ d.divisors.card * (n / d).divisors.card := by
        calc
          _ = (d * (n / d)).divisors.card := by rw [Nat.mul_div_cancel' hdn]
          _ ≤ _ := card_divisors_mul_le_aux_u9x2k d (n / d)
      have hτR : (n.divisors.card : ℝ) ≤ (d.divisors.card : ℝ) * ((n / d).divisors.card : ℝ) := by exact_mod_cast hτ
      simpa only [mul_pow] using
        pow_le_pow_left₀ (by positivity : (0 : ℝ) ≤ n.divisors.card) hτR r
private lemma divisor_harmonic_recurrence_aux_u9x2k (r M : ℕ) :
    (∑ n ∈ Finset.Icc 1 M, (n.divisors.card : ℝ) ^ (r + 1) / n) ≤ (∑ n ∈ Finset.Icc 1 M, (n.divisors.card : ℝ) ^ r / n) ^ 2 := by
  classical
  let s := (Finset.Icc 1 M).sigma (fun n => n.divisors); let t := (Finset.Icc 1 M) ×ˢ (Finset.Icc 1 M); let e : (Σ _ : ℕ, ℕ) → ℕ × ℕ := fun p => (p.2, p.1 / p.2); have hmul : ∀ p ∈ s, p.2 * (p.1 / p.2) = p.1 := by intro p hp; exact Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors (Finset.mem_sigma.mp hp).2)
  have hinj : Set.InjOn e (s : Set (Σ _ : ℕ, ℕ)) := by
    intro p hp q hq he; have hd : p.2 = q.2 := congrArg Prod.fst he; have hquot : p.1 / p.2 = q.1 / q.2 := congrArg Prod.snd he; have hn : p.1 = q.1 := by
      calc
        p.1 = p.2 * (p.1 / p.2) := (hmul p hp).symm
        _ = q.2 * (q.1 / q.2) := by rw [hquot, hd]
        _ = q.1 := hmul q hq
    exact Sigma.ext hn (heq_of_eq hd)
  have hmap : Finset.image e s ⊆ t := by
    intro q hq; obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hq; have hn := Finset.mem_Icc.mp (Finset.mem_sigma.mp hp).1; have hd := (Finset.mem_sigma.mp hp).2; have hqpos : 1 ≤ p.1 / p.2 := by apply Nat.one_le_iff_ne_zero.mpr; intro he; have hh := hmul p hp; rw [he, mul_zero] at hh; omega
    exact Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr
      ⟨Nat.pos_of_mem_divisors hd, (Nat.divisor_le hd).trans hn.2⟩, Finset.mem_Icc.mpr ⟨hqpos, (Nat.div_le_self _ _).trans hn.2⟩⟩
  have hsum : (∑ p ∈ s, (p.2.divisors.card : ℝ) ^ r * ((p.1 / p.2).divisors.card : ℝ) ^ r / p.1) ≤ ∑ p ∈ t, ((p.1.divisors.card : ℝ) ^ r / p.1) * ((p.2.divisors.card : ℝ) ^ r / p.2) := by
    apply Finset.sum_le_sum_of_injOn e hinj hmap
    · intro p hp; dsimp only [e]; rw [div_mul_div_comm, ← Nat.cast_mul, hmul p hp]
    · intro p hp hn; positivity
  calc
    (∑ n ∈ Finset.Icc 1 M, (n.divisors.card : ℝ) ^ (r + 1) / n)
        ≤ ∑ n ∈ Finset.Icc 1 M, (∑ d ∈ n.divisors, (d.divisors.card : ℝ) ^ r * ((n / d).divisors.card : ℝ) ^ r) / n := by
      apply Finset.sum_le_sum; intro n hn; exact div_le_div_of_nonneg_right (divisor_pow_succ_le_aux_u9x2k r n) (Nat.cast_nonneg _)
    _ = ∑ p ∈ s, (p.2.divisors.card : ℝ) ^ r * ((p.1 / p.2).divisors.card : ℝ) ^ r / p.1 := by simp_rw [Finset.sum_div]; exact Finset.sum_sigma' _ _ _
    _ ≤ _ := hsum
    _ = (∑ n ∈ Finset.Icc 1 M, (n.divisors.card : ℝ) ^ r / n) ^ 2 := by rw [Finset.sum_product]; simp_rw [← Finset.mul_sum, ← Finset.sum_mul]; ring
private lemma divisor_harmonic_base_u9x2k (M : ℕ) :
    (∑ n ∈ Finset.Icc 1 M, (n.divisors.card : ℝ) ^ 0 / n) ≤ (1 + Real.log M) ^ (2 ^ 0) := by
  simpa only [pow_zero, pow_one, one_div, harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast] using harmonic_le_one_add_log M
private lemma divisor_harmonic_log_bound_u9x2k (M : ℕ) :
    (∑ n ∈ Finset.Icc 1 M, (n.divisors.card : ℝ) ^ 4 / n) ≤ (1 + Real.log M) ^ 16 := by
  have h0 := divisor_harmonic_base_u9x2k M; have h1 : (∑ n ∈ Finset.Icc 1 M, (n.divisors.card : ℝ) ^ 1 / n) ≤ (1 + Real.log M) ^ 2 := by
    calc (∑ n ∈ Finset.Icc 1 M, (n.divisors.card : ℝ) ^ 1 / n)
        ≤ (∑ n ∈ Finset.Icc 1 M, (n.divisors.card : ℝ) ^ 0 / n) ^ 2 := by simpa using divisor_harmonic_recurrence_aux_u9x2k 0 M
      _ ≤ ((1 + Real.log M) ^ 1) ^ 2 := by
          refine pow_le_pow_left₀ (by positivity) ?_ 2
          simpa using h0
      _ = (1 + Real.log M) ^ 2 := by ring
  have h2 : (∑ n ∈ Finset.Icc 1 M, (n.divisors.card : ℝ) ^ 2 / n) ≤ (1 + Real.log M) ^ 4 := by
    calc (∑ n ∈ Finset.Icc 1 M, (n.divisors.card : ℝ) ^ 2 / n)
        ≤ (∑ n ∈ Finset.Icc 1 M, (n.divisors.card : ℝ) ^ 1 / n) ^ 2 := by simpa using divisor_harmonic_recurrence_aux_u9x2k 1 M
      _ ≤ ((1 + Real.log M) ^ 2) ^ 2 := pow_le_pow_left₀ (by positivity) h1 2
      _ = (1 + Real.log M) ^ 4 := by ring
  have h3 : (∑ n ∈ Finset.Icc 1 M, (n.divisors.card : ℝ) ^ 3 / n) ≤ (1 + Real.log M) ^ 8 := by
    calc (∑ n ∈ Finset.Icc 1 M, (n.divisors.card : ℝ) ^ 3 / n)
        ≤ (∑ n ∈ Finset.Icc 1 M, (n.divisors.card : ℝ) ^ 2 / n) ^ 2 := by simpa using divisor_harmonic_recurrence_aux_u9x2k 2 M
      _ ≤ ((1 + Real.log M) ^ 4) ^ 2 := pow_le_pow_left₀ (by positivity) h2 2
      _ = (1 + Real.log M) ^ 8 := by ring
  calc (∑ n ∈ Finset.Icc 1 M, (n.divisors.card : ℝ) ^ 4 / n)
      ≤ (∑ n ∈ Finset.Icc 1 M, (n.divisors.card : ℝ) ^ 3 / n) ^ 2 := by simpa using divisor_harmonic_recurrence_aux_u9x2k 3 M
    _ ≤ ((1 + Real.log M) ^ 8) ^ 2 := pow_le_pow_left₀ (by positivity) h3 2
    _ = (1 + Real.log M) ^ 16 := by ring
private lemma primeCounting_le_self_u9x2k (n : ℕ) : Nat.primeCounting n ≤ n := by
  rw [← Nat.primesLE_card_eq_primeCounting]; have h : n.primesLE ⊆ Finset.Icc 1 n := by intro p hp; exact Finset.mem_Icc.mpr ⟨(Nat.prime_of_mem_primesLE hp).one_le, Nat.le_of_mem_primesLE hp⟩
  exact (Finset.card_le_card h).trans (by simp)
private lemma primeCounting_le_const_u9x2k :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ n : ℕ, 2 ≤ n → (Nat.primeCounting n : ℝ) ≤ C * (n : ℝ) / Real.log n := by
  have hev := Chebyshev.eventually_primeCounting_le (ε := 1) one_pos; rw [Filter.eventually_atTop] at hev; obtain ⟨X, hX⟩ := hev; let X' : ℝ := max X 2; let C : ℝ := max (Real.log 4 + 1) (Real.log X') + 1; refine ⟨C, by
    have h0 : 0 ≤ max (Real.log 4 + 1) (Real.log X') := le_trans (by positivity) (le_max_left _ _); linarith, fun n hn => ?_⟩
  have hlogpos : 0 < Real.log n := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  by_cases hcase : X' ≤ (n : ℝ)
  · have hXle : X ≤ (n : ℝ) := (le_max_left X 2).trans hcase
    have h1 := hX (n : ℝ) hXle; rw [Nat.floor_natCast] at h1
    calc (Nat.primeCounting n : ℝ) ≤ (Real.log 4 + 1) * (n : ℝ) / Real.log n := h1
      _ ≤ C * (n : ℝ) / Real.log n := by gcongr; linarith [le_max_left (Real.log 4 + 1) (Real.log X')]
  · have hlt : (n : ℝ) < X' := by linarith
    have hloglt : Real.log n ≤ Real.log X' := Real.log_le_log (by positivity) hlt.le; have hpin : (Nat.primeCounting n : ℝ) ≤ (n : ℝ) := by exact_mod_cast primeCounting_le_self_u9x2k n
    have hlogC : Real.log X' ≤ C := by have : Real.log X' ≤ max (Real.log 4 + 1) (Real.log X') := le_max_right _ _; linarith
    have hmul : (Nat.primeCounting n : ℝ) * Real.log n ≤ C * (n : ℝ) := by
      calc (Nat.primeCounting n : ℝ) * Real.log n ≤ (n : ℝ) * Real.log n := mul_le_mul_of_nonneg_right hpin hlogpos.le
        _ ≤ (n : ℝ) * Real.log X' := mul_le_mul_of_nonneg_left hloglt (by positivity)
        _ ≤ (n : ℝ) * C := mul_le_mul_of_nonneg_left hlogC (by positivity)
        _ = C * (n : ℝ) := by ring
    exact (le_div_iff₀ hlogpos).mpr hmul
private lemma prime_sum_dyadic_u9x2k (g B : ℕ → ℝ) (N : ℕ) (hN : 1 ≤ N)
    (hg : ∀ p : ℕ, p.Prime → 0 ≤ g p) (hB : ∀ j, 0 ≤ B j)
    (hblock : ∀ j, ∑ p ∈ (Finset.Ioc (2 ^ j) (2 ^ (j + 1))).filter Nat.Prime, g p ≤ B j) :
    ∑ p ∈ (Finset.Icc 1 N).filter Nat.Prime, g p ≤ ∑ j ∈ Finset.range (Nat.log2 N + 1), B j := by
  have key : ∀ K : ℕ, ∀ M : ℕ, 1 ≤ M → M ≤ 2 ^ K → ∑ p ∈ (Finset.Icc 1 M).filter Nat.Prime, g p ≤ ∑ j ∈ Finset.range K, B j := by
    intro K; induction K with
    | zero =>
      intro M hM1 hMle; have hM : M = 1 := by omega
      subst M; have hfilter : (Finset.Icc 1 1).filter Nat.Prime = ∅ := by
        apply Finset.eq_empty_iff_forall_notMem.mpr; intro x hx; simp only [Finset.mem_filter, Finset.mem_Icc] at hx; have hx1 : x = 1 := by omega
        subst x; exact hx.2.ne_one (by omega)
      rw [hfilter]; simp
    | succ K ih =>
      intro M hM1 hMle
      by_cases hsmall : M ≤ 2 ^ K
      · refine (ih M hM1 hsmall).trans ?_
        exact Finset.sum_le_sum_of_subset_of_nonneg
          (Finset.range_subset_range.mpr (Nat.le_succ K)) (fun _ _ _ => hB _)
      · have hbig : 2 ^ K < M := lt_of_not_ge hsmall
        have hdisj : Disjoint ((Finset.Icc 1 (2 ^ K)).filter Nat.Prime)
            ((Finset.Ioc (2 ^ K) M).filter Nat.Prime) := by
          rw [Finset.disjoint_left]; intro p hp1 hp2; simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ioc] at hp1 hp2; omega
        have hsplit : ∑ p ∈ (Finset.Icc 1 M).filter Nat.Prime, g p = (∑ p ∈ (Finset.Icc 1 (2 ^ K)).filter Nat.Prime, g p) + (∑ p ∈ (Finset.Ioc (2 ^ K) M).filter Nat.Prime, g p) := by
          rw [← Finset.sum_union hdisj]; congr 1; ext p; simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_Icc, Finset.mem_Ioc]; constructor
          · rintro ⟨⟨h1, h2⟩, hp⟩
            by_cases hle : p ≤ 2 ^ K
            · exact Or.inl ⟨⟨h1, hle⟩, hp⟩
            · exact Or.inr ⟨⟨Nat.lt_of_not_ge hle, h2⟩, hp⟩
          · rintro (⟨⟨h1, h2⟩, hp⟩ | ⟨⟨h1, h2⟩, hp⟩)
            · exact ⟨⟨h1, le_of_lt (lt_of_le_of_lt h2 hbig)⟩, hp⟩
            · have hle1 : 1 ≤ 2 ^ K := by
                have := pow_pos (by norm_num : 0 < 2) K; omega
              exact ⟨⟨by omega, h2⟩, hp⟩
        have hfirst : ∑ p ∈ (Finset.Icc 1 (2 ^ K)).filter Nat.Prime, g p ≤ ∑ j ∈ Finset.range K, B j := ih (2 ^ K) (by have := pow_pos (by norm_num : 0 < 2) K; omega) le_rfl; have hsecond : ∑ p ∈ (Finset.Ioc (2 ^ K) M).filter Nat.Prime, g p ≤ B K := by
          refine (Finset.sum_le_sum_of_subset_of_nonneg ?_ ?_).trans (hblock K)
          · intro p hp; simp only [Finset.mem_filter, Finset.mem_Ioc] at hp ⊢; exact ⟨⟨hp.1.1, hp.1.2.trans hMle⟩, hp.2⟩
          · intro p hp _; exact hg p (Finset.mem_filter.mp hp).2
        rw [hsplit, Finset.sum_range_succ]; linarith
  have hNK : N ≤ 2 ^ (Nat.log2 N + 1) := by have h := Nat.lt_pow_succ_log_self (b := 2) one_lt_two N; exact le_of_lt (by simpa [Nat.log2_eq_log_two] using h)
  exact key (Nat.log2 N + 1) N hN hNK
private lemma log2_add_one_le_u9x2k (N : ℕ) (hN : 2 ≤ N) :
    ((Nat.log2 N + 1 : ℕ) : ℝ) ≤ (2 / Real.log 2) * Real.log N := by
  have hlog2pos : 0 < Real.log 2 := Real.log_pos (by norm_num); have hpow : 2 ^ Nat.log2 N ≤ N := by have := Nat.pow_log_le_self 2 (by omega : N ≠ 0); simpa [Nat.log2_eq_log_two] using this
  have hpowR : ((2 : ℝ) ^ Nat.log2 N) ≤ (N : ℝ) := by exact_mod_cast hpow
  have hpos : (0 : ℝ) < (2 : ℝ) ^ Nat.log2 N := by positivity
  have hlog := Real.log_le_log hpos hpowR; rw [Real.log_pow] at hlog; have hlogN2 : Real.log 2 ≤ Real.log N := Real.log_le_log (by norm_num) (by exact_mod_cast hN); have hdiv : (Nat.log2 N : ℝ) ≤ Real.log N / Real.log 2 := by rw [le_div_iff₀ hlog2pos]; simpa [mul_comm] using hlog
  have h1le : (1 : ℝ) ≤ Real.log N / Real.log 2 := by rw [le_div_iff₀ hlog2pos]; linarith
  have heq : (Real.log N / Real.log 2) + 1 ≤ (2 / Real.log 2) * Real.log N := by field_simp; nlinarith
  push_cast; linarith
private lemma list_prod_ge_pow_length_u9x2k (q : ℕ) (l : List ℕ) (hq : 2 ≤ q)
    (hl : ∀ p ∈ l, q ≤ p) : q ^ l.length ≤ l.prod := by
  induction l with
  | nil => simp
  | cons a t ih =>
    have ha : q ≤ a := hl a (by simp); have ht : ∀ p ∈ t, q ≤ p := fun p hp => hl p (by simp [hp]); have ih' := ih ht
    calc q ^ (t.length + 1) = q ^ t.length * q := pow_succ _ _
      _ ≤ t.prod * a := Nat.mul_le_mul ih' ha
      _ = a * t.prod := Nat.mul_comm _ _
      _ = (a :: t).prod := by simp
private lemma factorlist_prod_ge_pow_u9x2k {q n : ℕ} (hq : 2 ≤ q) (hn : n ≠ 0)
    (h : ∀ p : ℕ, p.Prime → p ∣ n → q ≤ p) : q ^ n.primeFactorsList.length ≤ n := by
  have hmain := list_prod_ge_pow_length_u9x2k q n.primeFactorsList hq
    (fun p hp => h p (Nat.prime_of_mem_primeFactorsList hp) (Nat.dvd_of_mem_primeFactorsList hp))
  simpa [Nat.prod_primeFactorsList hn] using hmain
private lemma not_dvd_quot_factor_u9x2k {p e n : ℕ} (hp : p.Prime) (hn : n ≠ 0)
    (he : e = n.factorization p) : ¬ p ∣ n / p ^ e := by
  intro hpm; subst he; have hpe : p ^ n.factorization p ∣ n := (hp.pow_dvd_iff_le_factorization hn).mpr le_rfl; have hfac := Nat.factorization_div hpe; have hqef : (p ^ n.factorization p).factorization = Finsupp.single p (n.factorization p) := hp.factorization_pow; have hquotpos : n / p ^ n.factorization p ≠ 0 := by intro h0; have hle := Nat.le_of_dvd (Nat.pos_of_ne_zero hn) hpe; have hmul := Nat.mul_div_cancel' hpe; rw [h0, mul_zero] at hmul; omega
  have hmfac : (n / p ^ n.factorization p).factorization p = 0 := by rw [hfac, hqef]; simp
  have hdvd := (hp.dvd_iff_one_le_factorization hquotpos).mp hpm; rw [hmfac] at hdvd; omega
private lemma coprime_prime_pow_quot_u9x2k {p e n : ℕ} (hp : p.Prime) (hn : n ≠ 0)
    (he : e = n.factorization p) : Nat.Coprime (p ^ e) (n / p ^ e) := by
  by_contra hnot; have hg1 : Nat.gcd (p ^ e) (n / p ^ e) ≠ 1 := by intro hg; exact hnot (Nat.coprime_iff_gcd_eq_one.mpr hg)
  obtain ⟨q, hqprime, hqg⟩ := Nat.exists_prime_and_dvd hg1; have hq1 : q ∣ p ^ e := hqg.trans (Nat.gcd_dvd_left _ _); have hq2 : q ∣ n / p ^ e := hqg.trans (Nat.gcd_dvd_right _ _); have hqp : q = p := (Nat.prime_dvd_prime_iff_eq hqprime hp).mp (hqprime.dvd_of_dvd_pow hq1); subst hqp; exact not_dvd_quot_factor_u9x2k hp hn he hq2
private lemma card_divisors_four_le_sixteen_pow_length_u9x2k (n : ℕ) :
    (((n.divisors.card : ℝ)) ^ 4) ≤ (16 : ℝ) ^ n.primeFactorsList.length := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rcases Nat.eq_zero_or_pos n with hn0 | hnpos
    · subst n; norm_num [Nat.divisors_zero]
    rcases Nat.lt_or_ge n 2 with hlt | hge
    · have hn1 : n = 1 := by omega
      subst n; norm_num [Nat.divisors_one]
    · let p := Nat.minFac n
      have hpprime : p.Prime := Nat.minFac_prime (by omega); have hpdvd : p ∣ n := Nat.minFac_dvd n; have hn0' : n ≠ 0 := by omega
      let e := n.factorization p; have he1 : 1 ≤ e := hpprime.factorization_pos_of_dvd hn0' hpdvd; have hpe_dvd : p ^ e ∣ n := (hpprime.pow_dvd_iff_le_factorization hn0').mpr le_rfl; let m := n / p ^ e; have hmn : p ^ e * m = n := Nat.mul_div_cancel' hpe_dvd; have hqe_pos : 0 < p ^ e := pow_pos hpprime.pos e; have hmne : m ≠ 0 := by
        intro hm0; have : n = 0 := by rw [← hmn, hm0, mul_zero]
        omega
      have hm1 : 1 ≤ m := Nat.pos_of_ne_zero hmne; have hqe2 : 2 ≤ p ^ e := by
        have hp2 : 2 ≤ p := hpprime.two_le
        calc 2 ≤ p := hp2
          _ = p ^ 1 := (pow_one p).symm
          _ ≤ p ^ e := Nat.pow_le_pow_right hpprime.pos he1
      have hmltn : m < n := by
        have hcast : (((p ^ e : ℕ) : ℝ)) * (m : ℝ) = (n : ℝ) := by exact_mod_cast hmn
        have hqeR : (2 : ℝ) ≤ ((p ^ e : ℕ) : ℝ) := by exact_mod_cast hqe2
        have hmR : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm1
        have : (m : ℝ) < (n : ℝ) := by nlinarith
        exact_mod_cast this
      have hcop : Nat.Coprime (p ^ e) m := coprime_prime_pow_quot_u9x2k hpprime hn0' rfl; have hlen : n.primeFactorsList.length = e + m.primeFactorsList.length := by
        have hperm := Nat.perm_primeFactorsList_mul (a := p ^ e) (b := m)
          (Nat.ne_of_gt hqe_pos) hmne
        rw [hmn] at hperm; have hlen_perm := hperm.length_eq; rw [List.length_append, hpprime.primeFactorsList_pow, List.length_replicate] at hlen_perm; exact hlen_perm
      have hfn : (((n.divisors.card : ℝ)) ^ 4) = ((((p ^ e).divisors.card : ℝ)) ^ 4) * (((m.divisors.card : ℝ)) ^ 4) := by rw [← hmn]; exact dvd_card_four_mul_u9x2k hcop
      calc (((n.divisors.card : ℝ)) ^ 4)
          = ((((p ^ e).divisors.card : ℝ)) ^ 4) * (((m.divisors.card : ℝ)) ^ 4) := hfn
        _ ≤ (16 : ℝ) ^ e * (16 : ℝ) ^ m.primeFactorsList.length := mul_le_mul (dvd_card_four_prime_pow_le_u9x2k hpprime e) (ih m hmltn) (by positivity) (by positivity)
        _ = (16 : ℝ) ^ (e + m.primeFactorsList.length) := (pow_add 16 e _).symm
        _ = (16 : ℝ) ^ n.primeFactorsList.length := by rw [hlen]
private lemma sum_prime_rpow_neg_third_le_u9x2k :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ N : ℕ, 2 ≤ N → ∑ p ∈ (Finset.Icc 1 N).filter Nat.Prime, ((p : ℝ) ^ (1 / 3 : ℝ))⁻¹
        ≤ C * (Real.log N * (N : ℝ) ^ (2 / 3 : ℝ)) := by
  obtain ⟨C0, hC01, hC0⟩ := primeCounting_le_const_u9x2k; have hlog2pos : 0 < Real.log 2 := Real.log_pos (by norm_num); let Kc : ℝ := 2 * C0 / Real.log 2; have hKc0 : 0 ≤ Kc := by positivity
  refine ⟨2 * Kc / Real.log 2, by positivity, fun N hN => ?_⟩
  have hblock : ∀ j : ℕ, ∑ p ∈ (Finset.Ioc (2 ^ j) (2 ^ (j + 1))).filter Nat.Prime, ((p : ℝ) ^ (1 / 3 : ℝ))⁻¹ ≤ Kc * (((2 : ℝ) ^ j) ^ (2 / 3 : ℝ)) := by
    intro j; have hle : ∀ p ∈ (Finset.Ioc (2 ^ j) (2 ^ (j + 1))).filter Nat.Prime, ((p : ℝ) ^ (1 / 3 : ℝ))⁻¹ ≤ (((2 : ℝ) ^ j) ^ (1 / 3 : ℝ))⁻¹ := by
      intro p hp; have hmem := Finset.mem_filter.mp hp; have hlt : (2 : ℕ) ^ j < p := (Finset.mem_Ioc.mp hmem.1).1; have hp0 : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (Nat.pos_of_ne_zero hmem.2.ne_zero)
      have hpow : ((2 : ℝ) ^ j) < (p : ℝ) := by
        have hcast : ((2 ^ j : ℕ) : ℝ) < (p : ℝ) := by exact_mod_cast hlt
        simpa using hcast
      have h1 : ((2 : ℝ) ^ j) ^ (1 / 3 : ℝ) ≤ (p : ℝ) ^ (1 / 3 : ℝ) := Real.rpow_le_rpow (by positivity) hpow.le (by norm_num); exact inv_anti₀ (by positivity) h1
    have hsum := Finset.sum_le_sum hle; have hsum2 : ∑ p ∈ (Finset.Ioc (2 ^ j) (2 ^ (j + 1))).filter Nat.Prime, (((2 : ℝ) ^ j) ^ (1 / 3 : ℝ))⁻¹ = (((Finset.Ioc (2 ^ j) (2 ^ (j + 1))).filter Nat.Prime).card : ℝ) * (((2 : ℝ) ^ j) ^ (1 / 3 : ℝ))⁻¹ := by rw [Finset.sum_const, nsmul_eq_mul]
    have hneg : (((2 : ℝ) ^ j) ^ (1 / 3 : ℝ))⁻¹ = ((2 : ℝ) ^ j) ^ (-(1 / 3) : ℝ) := by rw [Real.rpow_neg (by positivity)]
    have hcard : (((Finset.Ioc (2 ^ j) (2 ^ (j + 1))).filter Nat.Prime).card : ℝ) ≤ C0 * ((2 ^ (j + 1) : ℕ) : ℝ) / Real.log (((2 ^ (j + 1) : ℕ) : ℝ)) := by
      have h1 : (((Finset.Ioc (2 ^ j) (2 ^ (j + 1))).filter Nat.Prime).card : ℝ) ≤ (Nat.primeCounting (2 ^ (j + 1)) : ℝ) := by
        rw [← Nat.primesLE_card_eq_primeCounting]; have hsub : (Finset.Ioc (2 ^ j) (2 ^ (j + 1))).filter Nat.Prime ⊆
            (2 ^ (j + 1)).primesLE := by
          intro p hp; simp only [Finset.mem_filter, Finset.mem_Ioc, Nat.mem_primesLE] at hp ⊢; exact ⟨hp.1.2, hp.2⟩
        exact_mod_cast Finset.card_le_card hsub
      refine h1.trans ?_
      have h2le : 2 ≤ 2 ^ (j + 1) := by
        calc 2 = 2 ^ 1 := by norm_num
          _ ≤ 2 ^ (j + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
      exact hC0 (2 ^ (j + 1)) h2le
    calc ∑ p ∈ (Finset.Ioc (2 ^ j) (2 ^ (j + 1))).filter Nat.Prime, ((p : ℝ) ^ (1 / 3 : ℝ))⁻¹
        ≤ ∑ p ∈ (Finset.Ioc (2 ^ j) (2 ^ (j + 1))).filter Nat.Prime, (((2 : ℝ) ^ j) ^ (1 / 3 : ℝ))⁻¹ := hsum
      _ = (((Finset.Ioc (2 ^ j) (2 ^ (j + 1))).filter Nat.Prime).card : ℝ) * ((2 : ℝ) ^ j) ^ (-(1 / 3) : ℝ) := by rw [hsum2, hneg]
      _ ≤ (C0 * ((2 ^ (j + 1) : ℕ) : ℝ) / Real.log (((2 ^ (j + 1) : ℕ) : ℝ))) * ((2 : ℝ) ^ j) ^ (-(1 / 3) : ℝ) := mul_le_mul_of_nonneg_right hcard (by positivity)
      _ ≤ (C0 * ((2 ^ (j + 1) : ℕ) : ℝ) / Real.log 2) * ((2 : ℝ) ^ j) ^ (-(1 / 3) : ℝ) := by
          have hlogge : Real.log 2 ≤ Real.log (((2 ^ (j + 1) : ℕ) : ℝ)) := by
            apply Real.log_le_log (by norm_num); have h2le : (2 : ℕ) ≤ 2 ^ (j + 1) := by
              calc 2 = 2 ^ 1 := by norm_num
                _ ≤ 2 ^ (j + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
            exact_mod_cast h2le
          have ha : 0 ≤ C0 * ((2 ^ (j + 1) : ℕ) : ℝ) := by positivity
          have hden : C0 * ((2 ^ (j + 1) : ℕ) : ℝ) / Real.log (((2 ^ (j + 1) : ℕ) : ℝ)) ≤ C0 * ((2 ^ (j + 1) : ℕ) : ℝ) / Real.log 2 := div_le_div_of_nonneg_left ha hlog2pos hlogge; exact mul_le_mul_of_nonneg_right hden (by positivity)
      _ ≤ Kc * (((2 : ℝ) ^ j) ^ (2 / 3 : ℝ)) := by
          have hcast2 : ((2 ^ (j + 1) : ℕ) : ℝ) = 2 * (2 : ℝ) ^ j := by rw [Nat.cast_pow]; push_cast; rw [pow_succ]; ring
          have hcombine : (2 : ℝ) ^ j * ((2 : ℝ) ^ j) ^ (-(1 / 3) : ℝ) = ((2 : ℝ) ^ j) ^ (2 / 3 : ℝ) := by
            have hpos : (0 : ℝ) < (2 : ℝ) ^ j := by positivity
            calc (2 : ℝ) ^ j * ((2 : ℝ) ^ j) ^ (-(1 / 3) : ℝ)
                = ((2 : ℝ) ^ j) ^ (1 : ℝ) * ((2 : ℝ) ^ j) ^ (-(1 / 3) : ℝ) := by rw [Real.rpow_one]
              _ = ((2 : ℝ) ^ j) ^ ((1 : ℝ) + -(1 / 3)) := by rw [Real.rpow_add hpos]
              _ = ((2 : ℝ) ^ j) ^ (2 / 3 : ℝ) := by norm_num
          exact le_of_eq (by
            calc (C0 * ((2 ^ (j + 1) : ℕ) : ℝ) / Real.log 2) * ((2 : ℝ) ^ j) ^ (-(1 / 3) : ℝ)
                = (2 * C0 / Real.log 2) * ((2 : ℝ) ^ j * ((2 : ℝ) ^ j) ^ (-(1 / 3) : ℝ)) := by rw [hcast2]; field_simp
              _ = Kc * ((2 : ℝ) ^ j) ^ (2 / 3 : ℝ) := by rw [hcombine])
  have hsum := prime_sum_dyadic_u9x2k (fun p : ℕ => ((p : ℝ) ^ (1 / 3 : ℝ))⁻¹)
    (fun j : ℕ => Kc * (((2 : ℝ) ^ j) ^ (2 / 3 : ℝ))) N (by omega)
    (fun p hp => by positivity) (fun j => by positivity) hblock
  set K := Nat.log2 N + 1 with hKdef; have hKbound : ∀ j ∈ Finset.range K, Kc * (((2 : ℝ) ^ j) ^ (2 / 3 : ℝ)) ≤ Kc * ((N : ℝ) ^ (2 / 3 : ℝ)) := by
    intro j hj; have hjle : j ≤ Nat.log2 N := by rw [Finset.mem_range] at hj; omega
    have hpowle : (2 : ℝ) ^ j ≤ (2 : ℝ) ^ (Nat.log2 N) := pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hjle; have hNle : (2 : ℝ) ^ (Nat.log2 N) ≤ (N : ℝ) := by
      have h2 := Nat.pow_log_le_self 2 (by omega : N ≠ 0); have h3 : 2 ^ Nat.log2 N ≤ N := by simpa [Nat.log2_eq_log_two] using h2
      have hcast : ((2 ^ Nat.log2 N : ℕ) : ℝ) ≤ (N : ℝ) := by exact_mod_cast h3
      simpa using hcast
    have h1 : ((2 : ℝ) ^ j) ^ (2 / 3 : ℝ) ≤ ((2 : ℝ) ^ (Nat.log2 N)) ^ (2 / 3 : ℝ) := Real.rpow_le_rpow (by positivity) hpowle (by norm_num); have h2 : ((2 : ℝ) ^ (Nat.log2 N)) ^ (2 / 3 : ℝ) ≤ (N : ℝ) ^ (2 / 3 : ℝ) := Real.rpow_le_rpow (by positivity) hNle (by norm_num); exact mul_le_mul_of_nonneg_left (h1.trans h2) hKc0
  have hsum2 : ∑ j ∈ Finset.range K, Kc * (((2 : ℝ) ^ j) ^ (2 / 3 : ℝ)) ≤ ∑ j ∈ Finset.range K, Kc * ((N : ℝ) ^ (2 / 3 : ℝ)) := Finset.sum_le_sum hKbound; have hsum3 : ∑ j ∈ Finset.range K, Kc * ((N : ℝ) ^ (2 / 3 : ℝ)) = (K : ℝ) * Kc * ((N : ℝ) ^ (2 / 3 : ℝ)) := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring
  have hKle := log2_add_one_le_u9x2k N (by omega); have hK0 : (0 : ℝ) ≤ (K : ℝ) := by positivity
  have hNK0 : (0 : ℝ) ≤ (N : ℝ) ^ (2 / 3 : ℝ) := by positivity
  calc ∑ p ∈ (Finset.Icc 1 N).filter Nat.Prime, ((p : ℝ) ^ (1 / 3 : ℝ))⁻¹
      ≤ ∑ j ∈ Finset.range K, Kc * (((2 : ℝ) ^ j) ^ (2 / 3 : ℝ)) := hsum
    _ ≤ (K : ℝ) * Kc * ((N : ℝ) ^ (2 / 3 : ℝ)) := hsum2.trans_eq hsum3
    _ ≤ ((2 / Real.log 2) * Real.log N) * Kc * ((N : ℝ) ^ (2 / 3 : ℝ)) := by have := mul_le_mul_of_nonneg_right hKle (by positivity : 0 ≤ Kc * ((N : ℝ) ^ (2 / 3 : ℝ))); nlinarith
    _ = (2 * Kc / Real.log 2) * (Real.log N * (N : ℝ) ^ (2 / 3 : ℝ)) := by ring
private lemma exists_split_u9x2k :
    ∀ (n : ℕ) (_hn : 1 ≤ n) (z : ℝ) (_hz : 1 ≤ z), z < (n : ℝ) → ∃ b d : ℕ, b * d = n ∧ 1 ≤ b ∧ 2 ≤ d ∧ (b : ℝ) ≤ z ∧ (Nat.minFac d).Prime ∧ (∀ p : ℕ, p.Prime → p ∣ b → p < Nat.minFac d) ∧ z < (b : ℝ) * (((Nat.minFac d : ℕ) : ℝ) ^ d.factorization (Nat.minFac d)) := by
  intro n; induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn z hz hzn; have hn1 : n ≠ 1 := by intro h1; subst n; push_cast at hzn; linarith
    have hn0 : n ≠ 0 := by omega
    have hn2 : 2 ≤ n := by omega
    let q := Nat.minFac n; have hqprime : q.Prime := Nat.minFac_prime hn1; have hqdvd : q ∣ n := Nat.minFac_dvd n; have hq2 : 2 ≤ q := hqprime.two_le; let e := n.factorization q; have he1 : 1 ≤ e := hqprime.factorization_pos_of_dvd hn0 hqdvd; have hqepow : q ^ e ∣ n := (hqprime.pow_dvd_iff_le_factorization hn0).mpr le_rfl; let m := n / q ^ e; have hmn : q ^ e * m = n := Nat.mul_div_cancel' hqepow; have hqe_pos : 0 < q ^ e := pow_pos hqprime.pos e; have hmne : m ≠ 0 := by
      intro hm0; have : n = 0 := by rw [← hmn, hm0, mul_zero]
      omega
    have hm1 : 1 ≤ m := Nat.one_le_iff_ne_zero.mpr hmne; have hqnotm : ¬ q ∣ m := by
      intro hqm; have hfac := Nat.factorization_div hqepow; have hqe_fac : (q ^ e).factorization = Finsupp.single q e := hqprime.factorization_pow; have hmfac : m.factorization q = 0 := by rw [show m = n / q ^ e from rfl, hfac, hqe_fac]; simp [e]
      have hdvd := (hqprime.dvd_iff_one_le_factorization hmne).mp hqm; rw [hmfac] at hdvd; omega
    have hmgreater : ∀ p : ℕ, p.Prime → p ∣ m → q < p := by
      intro p hp hpm; have hpdvdn : p ∣ n := by rw [← hmn]; exact dvd_trans hpm ⟨q ^ e, by ring⟩
      have hle : q ≤ p := Nat.minFac_le_of_dvd hp.two_le hpdvdn; have hne : p ≠ q := by intro hpq; subst p; exact hqnotm hpm
      omega
    have hqe2 : 2 ≤ q ^ e := by
      calc 2 ≤ q := hq2
        _ = q ^ 1 := (pow_one q).symm
        _ ≤ q ^ e := Nat.pow_le_pow_right (by omega : 0 < q) he1
    have hmltn : m < n := by
      have hcast : (((q ^ e : ℕ) : ℝ)) * (m : ℝ) = (n : ℝ) := by exact_mod_cast hmn
      have hqeR : (2 : ℝ) ≤ ((q ^ e : ℕ) : ℝ) := by exact_mod_cast hqe2
      have hmR : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm1
      have : (m : ℝ) < (n : ℝ) := by nlinarith
      exact_mod_cast this
    by_cases hcase : ((q ^ e : ℕ) : ℝ) ≤ z
    · let t := z / ((q ^ e : ℕ) : ℝ)
      have hqeRpos : (0 : ℝ) < ((q ^ e : ℕ) : ℝ) := by exact_mod_cast hqe_pos
      have ht1 : 1 ≤ t := by simp only [t]; rw [le_div_iff₀ hqeRpos]; simpa using hcase
      have htn : t < (m : ℝ) := by
        have hcast : (((q ^ e : ℕ) : ℝ)) * (m : ℝ) = (n : ℝ) := by exact_mod_cast hmn
        have hzq : z < ((q ^ e : ℕ) : ℝ) * (m : ℝ) := by rw [hcast]; exact hzn
        simp only [t]; rw [div_lt_iff₀ hqeRpos, mul_comm]; exact hzq
      obtain ⟨b', d', hbd', hb'1, hd'2, hb'z, hq'prime, hq'gt, hcross'⟩ := ih m hmltn hm1 t ht1 htn; refine ⟨q ^ e * b', d', ?_, ?_, hd'2, ?_, hq'prime, ?_, ?_⟩
      · rw [mul_assoc, hbd']; exact hmn
      · exact Nat.succ_le_of_lt (Nat.mul_pos hqe_pos (by omega : 0 < b'))
      · have htq : t * ((q ^ e : ℕ) : ℝ) = z := by
          simp only [t]; field_simp
        have hmul := mul_le_mul_of_nonneg_right hb'z hqeRpos.le; rw [htq] at hmul; have hprod : ((q ^ e * b' : ℕ) : ℝ) = ((q ^ e : ℕ) : ℝ) * (b' : ℝ) := by push_cast; ring
        rw [hprod, mul_comm]; exact hmul
      · intro p hp hpb
        have hdvds := hp.dvd_mul.mp hpb; rcases hdvds with hpqe | hpb'
        · have hpdvdq : p ∣ q := hp.dvd_of_dvd_pow hpqe
          have hpq : p = q := (Nat.prime_dvd_prime_iff_eq hp hqprime).mp hpdvdq; subst p; have hq'dvdm : Nat.minFac d' ∣ m := by have hd'dvd : d' ∣ m := ⟨b', by rw [mul_comm d' b']; exact hbd'.symm⟩; exact (Nat.minFac_dvd d').trans hd'dvd
          exact hmgreater (Nat.minFac d') hq'prime hq'dvdm
        · exact hq'gt p hp hpb'
      · have : t < ((b' : ℝ) * (((Nat.minFac d' : ℕ) : ℝ) ^ d'.factorization (Nat.minFac d'))) := hcross'
        have hlt := mul_lt_mul_of_pos_right this hqeRpos; have htz : t * ((q ^ e : ℕ) : ℝ) = z := by simp only [t]; field_simp
        rw [htz] at hlt; have hprod : ((q ^ e * b' : ℕ) : ℝ) = ((q ^ e : ℕ) : ℝ) * (b' : ℝ) := by push_cast; ring
        rw [hprod]
        calc z < ((b' : ℝ) * (((Nat.minFac d' : ℕ) : ℝ) ^ d'.factorization (Nat.minFac d'))) * ((q ^ e : ℕ) : ℝ) := hlt
          _ = (((q ^ e : ℕ) : ℝ) * (b' : ℝ)) * (((Nat.minFac d' : ℕ) : ℝ) ^ d'.factorization (Nat.minFac d')) := by ring
    · push Not at hcase
      refine ⟨1, n, by simp, by omega, hn2, by simpa using hz, by simpa [q] using hqprime, ?_, ?_⟩
      · intro p hp hpb; have hp1 : p = 1 := Nat.dvd_one.mp (by simpa using hpb); subst p; exact absurd rfl hp.ne_one
      · have hcrossn : z < ((q ^ e : ℕ) : ℝ) := hcase
        have hmin : Nat.minFac n = q := rfl; have hfac : n.factorization (Nat.minFac n) = e := by simp [q, e]
        rw [hmin, hfac]; simpa [q, e] using hcrossn
private lemma card_multiples_Ioc_u9x2k (A B d : ℕ) (hAB : A ≤ B) (hd : 0 < d) :
    ((Finset.Ioc A B).filter (fun n => d ∣ n)).card = B / d - A / d := by
  have hIoc : Finset.Ioc A B = Finset.Ioc 0 B \ Finset.Ioc 0 A := by ext n; simp only [Finset.mem_Ioc, Finset.mem_sdiff]; omega
  have hsubset : ((Finset.Ioc 0 A).filter (fun n => d ∣ n)) ⊆
      ((Finset.Ioc 0 B).filter (fun n => d ∣ n)) := by
    intro n hn; simp only [Finset.mem_filter, Finset.mem_Ioc] at hn ⊢; exact ⟨⟨hn.1.1, hn.1.2.trans hAB⟩, hn.2⟩
  have hset : ((Finset.Ioc 0 B) \ Finset.Ioc 0 A).filter (fun n => d ∣ n) = ((Finset.Ioc 0 B).filter (fun n => d ∣ n)) \
        ((Finset.Ioc 0 A).filter (fun n => d ∣ n)) := by
    ext n; simp only [Finset.mem_filter, Finset.mem_sdiff]; tauto
  rw [hIoc, hset]; have hcard : (((Finset.Ioc 0 B).filter (fun n => d ∣ n)) \
      ((Finset.Ioc 0 A).filter (fun n => d ∣ n))).card = ((Finset.Ioc 0 B).filter (fun n => d ∣ n)).card - ((Finset.Ioc 0 A).filter (fun n => d ∣ n)).card := Finset.card_sdiff_of_subset hsubset
  have hmul : ∀ M : ℕ, ((Finset.Ioc 0 M).filter (fun n => d ∣ n)).card = M / d := by
    intro M; rw [← Nat.card_multiples' M d]; congr 1; ext n; simp only [Finset.mem_filter, Finset.mem_Ioc, Finset.mem_range]; constructor
    · rintro ⟨⟨h1, h2⟩, hdiv⟩
      exact ⟨by omega, by omega, hdiv⟩
    · rintro ⟨hlt, hne, hdiv⟩
      exact ⟨⟨Nat.pos_of_ne_zero hne, Nat.lt_succ_iff.mp hlt⟩, hdiv⟩
  rw [hcard, hmul B, hmul A]
private lemma abs_multiples_sub_div_le_one_u9x2k (A B d : ℕ) (hAB : A ≤ B) (hd : 0 < d) :
    |((B / d - A / d : ℕ) : ℝ) - ((B - A : ℕ) : ℝ) / (d : ℝ)| ≤ 1 := by
  have hd0 : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  have hqB0 : (0 : ℝ) ≤ (B / d : ℕ) := Nat.cast_nonneg _; have hqA0 : (0 : ℝ) ≤ (A / d : ℕ) := Nat.cast_nonneg _; have hB_le : (B / d : ℕ) ≤ B := by exact Nat.div_le_self B d
  have hA_le : (A / d : ℕ) ≤ A := Nat.div_le_self A d; have hqB_upper : ((B / d : ℕ) : ℝ) ≤ (B : ℝ) / (d : ℝ) := by rw [le_div_iff₀ hd0]; exact_mod_cast Nat.div_mul_le_self B d
  have hqA_upper : ((A / d : ℕ) : ℝ) ≤ (A : ℝ) / (d : ℝ) := by rw [le_div_iff₀ hd0]; exact_mod_cast Nat.div_mul_le_self A d
  have hqB_lower : (B : ℝ) / (d : ℝ) < ((B / d : ℕ) : ℝ) + 1 := by
    rw [div_lt_iff₀ hd0]; have hBmod := Nat.mod_lt B hd; have hBeq : d * (B / d) + B % d = B := Nat.div_add_mod B d; have hlt : B < ((B / d : ℕ) + 1) * d := by
      calc B = d * (B / d) + B % d := hBeq.symm
        _ < d * (B / d) + d := Nat.add_lt_add_left hBmod _
        _ = ((B / d : ℕ) + 1) * d := by ring
    have hltR : (B : ℝ) < (((B / d : ℕ) : ℝ) + 1) * (d : ℝ) := by
      have hcast : (B : ℝ) < (((B / d : ℕ) + 1 : ℕ) : ℝ) * (d : ℝ) := by exact_mod_cast hlt
      simpa using hcast
    exact hltR
  have hqA_lower : (A : ℝ) / (d : ℝ) < ((A / d : ℕ) : ℝ) + 1 := by
    rw [div_lt_iff₀ hd0]; have hAmod := Nat.mod_lt A hd; have hAeq : d * (A / d) + A % d = A := Nat.div_add_mod A d; have hlt : A < ((A / d : ℕ) + 1) * d := by
      calc A = d * (A / d) + A % d := hAeq.symm
        _ < d * (A / d) + d := Nat.add_lt_add_left hAmod _
        _ = ((A / d : ℕ) + 1) * d := by ring
    have hltR : (A : ℝ) < (((A / d : ℕ) : ℝ) + 1) * (d : ℝ) := by
      have hcast : (A : ℝ) < (((A / d : ℕ) + 1 : ℕ) : ℝ) * (d : ℝ) := by exact_mod_cast hlt
      simpa using hcast
    exact hltR
  have hsubcast : ((B / d - A / d : ℕ) : ℝ) = (B / d : ℕ) - (A / d : ℕ) := by rw [Nat.cast_sub (Nat.div_le_div_right hAB)]
  have hBAcast : ((B - A : ℕ) : ℝ) = (B : ℝ) - (A : ℝ) := by rw [Nat.cast_sub hAB]
  rw [hsubcast, hBAcast]; have hdiff : ((B : ℝ) - (A : ℝ)) / (d : ℝ) = ((B : ℝ) / (d : ℝ)) - ((A : ℝ) / (d : ℝ)) := by field_simp
  rw [hdiff]; have h1 : -1 < (B / d : ℕ) - (B : ℝ) / (d : ℝ) := by linarith
  have h2 : (B / d : ℕ) - (B : ℝ) / (d : ℝ) ≤ 0 := by linarith
  have h3 : -1 < (A / d : ℕ) - (A : ℝ) / (d : ℝ) := by linarith
  have h4 : (A / d : ℕ) - (A : ℝ) / (d : ℝ) ≤ 0 := by linarith
  have hrewrite : ((B / d : ℕ) - (A / d : ℕ)) - ((B : ℝ) / (d : ℝ) - (A : ℝ) / (d : ℝ)) = (((B / d : ℕ) : ℝ) - (B : ℝ) / (d : ℝ)) - (((A / d : ℕ) : ℝ) - (A : ℝ) / (d : ℝ)) := by ring
  rw [hrewrite]; rw [abs_le]; constructor <;> linarith
private lemma rough_count_le_u9x2k (A B : ℕ) (hAB : A ≤ B) {U : ℝ} (hU : 2 ≤ U) :
    (((Finset.Ioc A B).filter (fun n => ∀ p : ℕ, p.Prime → p ≤ U → ¬ p ∣ n)).card : ℝ) ≤ 2 * ((B - A : ℕ) : ℝ) / Real.log U + U * (1 + Real.log U) ^ 3 := by
  classical
  let s : SelbergSieve := {
    support := Finset.Ioc A B
    prodPrimes := primorial (Nat.floor U)
    prodPrimes_squarefree := LeanLab.PNTSieve.Sieve.primorial_squarefree _
    weights := fun _ => 1
    weights_nonneg := fun _ => zero_le_one
    totalMass := ((Finset.Ioc A B).card : ℝ)
    nu := ((ζ : ArithmeticFunction ℝ)).pdiv ArithmeticFunction.id
    nu_mult := by arith_mult
    nu_pos_of_prime := fun p hp _ => by
      have hnu : ((ζ : ArithmeticFunction ℝ)).pdiv ArithmeticFunction.id p = 1 / (p : ℝ) := by simp [ArithmeticFunction.pdiv_apply, hp.ne_zero]
      rw [hnu]; exact one_div_pos.mpr (by exact_mod_cast hp.pos)
    nu_lt_one_of_prime := fun p hp _ => by simp only [ArithmeticFunction.pdiv_apply, ArithmeticFunction.natCoe_apply, ArithmeticFunction.zeta_apply, hp.ne_zero, ↓reduceIte, Nat.cast_one, ArithmeticFunction.id_apply, one_div]; exact inv_lt_one_of_one_lt₀ (by exact_mod_cast hp.one_lt)
    level := U
    one_le_level := by linarith
  }
  have hnu : s.nu = ((ζ : ArithmeticFunction ℝ)).pdiv .id := rfl; have hP : ∀ p : ℕ, p.Prime → (p : ℝ) ≤ s.level → p ∣ s.prodPrimes := by intro p hp hple; rw [show s.prodPrimes = primorial (Nat.floor U) from rfl]; rw [LeanLab.PNTSieve.Sieve.prime_dvd_primorial_iff (Nat.floor U) p hp]; exact Nat.le_floor (by exact_mod_cast hple)
  have hS := LeanLab.PNTSieve.Sieve.boundingSum_ge_log s hnu hP; have hlogU : 0 < Real.log U := Real.log_pos (by linarith); have hsifted := LeanLab.PNTSieve.Sieve.siftedSum_eq s (fun i hi => rfl) U (by linarith) rfl; have hbound := LeanLab.PNTSieve.SelbergSieve.selberg_bound_simple s; have hrem : ∀ d > 0, |BoundingSieve.rem (s := s.toBoundingSieve) d| ≤ 1 := by
    intro d hd; have hmult : BoundingSieve.multSum (s := s.toBoundingSieve) d = ((((Finset.Ioc A B).filter (fun n => d ∣ n)).card : ℕ) : ℝ) := by simp only [BoundingSieve.multSum, s, BoundingSieve.support, BoundingSieve.weights]; rw [← Finset.sum_filter]; simp
    have hnu_d : s.nu d = 1 / (d : ℝ) := by simp [s, ArithmeticFunction.pdiv_apply, hd.ne']
    have htot : s.totalMass = ((Finset.Ioc A B).card : ℝ) := rfl; have hcardIoc : (Finset.Ioc A B).card = B - A := by simp
    have hcard : (Finset.Ioc A B).card = B - A := by simp
    have hcardmul : (((Finset.Ioc A B).filter (fun n => d ∣ n)).card : ℕ) = B / d - A / d := card_multiples_Ioc_u9x2k A B d hAB hd; rw [BoundingSieve.rem, hmult, hnu_d, htot, hcardIoc, hcardmul]; have hrewrite : (1 / (d : ℝ)) * ((B - A : ℕ) : ℝ) = ((B - A : ℕ) : ℝ) / (d : ℝ) := by ring
    rw [hrewrite]; exact abs_multiples_sub_div_le_one_u9x2k A B d hAB hd
  have herr := LeanLab.PNTSieve.Sieve.rem_sum_le_of_const s 1 hrem; have hSpos : 0 < LeanLab.PNTSieve.SelbergSieve.selbergBoundingSum s := LeanLab.PNTSieve.SelbergSieve.selbergBoundingSum_pos s; have hmain : s.totalMass / LeanLab.PNTSieve.SelbergSieve.selbergBoundingSum s ≤ 2 * ((Finset.Ioc A B).card : ℝ) / Real.log U := by
    have hSge : Real.log U / 2 ≤ LeanLab.PNTSieve.SelbergSieve.selbergBoundingSum s := hS; have hnonneg : 0 ≤ s.totalMass := by positivity
    have h1 : s.totalMass / LeanLab.PNTSieve.SelbergSieve.selbergBoundingSum s ≤ s.totalMass / (Real.log U / 2) := by apply div_le_div_of_nonneg_left hnonneg (by positivity) hSge
    have h2 : s.totalMass / (Real.log U / 2) = 2 * ((Finset.Ioc A B).card : ℝ) / Real.log U := by rw [show s.totalMass = ((Finset.Ioc A B).card : ℝ) from rfl]; field_simp
    linarith
  have hsum := hbound.trans (add_le_add_right herr _); have hsift_eq : BoundingSieve.siftedSum (s := s.toBoundingSieve) = (((Finset.Ioc A B).filter
        (fun n => ∀ p : ℕ, p.Prime → p ≤ U → ¬ p ∣ n)).card : ℝ) := by
    rw [hsifted]
  rw [← hsift_eq]; refine hsum.trans ?_
  have hcardIoc : ((Finset.Ioc A B).card : ℝ) = ((B - A : ℕ) : ℝ) := by simp
  rw [hcardIoc] at hmain; linarith
private lemma sum_subset_smooth_le_tsum_u9x2k (Ns : ℕ) (f : ℕ → ℝ)
    (hf0 : ∀ n : ℕ, n ∈ Ns.smoothNumbers → 0 ≤ f n)
    (hsum : Summable (fun m : Ns.smoothNumbers => f m.1))
    (S : Finset ℕ) (hS : ∀ n ∈ S, n ∈ Ns.smoothNumbers) :
    ∑ n ∈ S, f n ≤ ∑' m : Ns.smoothNumbers, f m.1 := by
  classical
  let e : {x // x ∈ S} → Ns.smoothNumbers := fun x => ⟨x.1, hS x.1 x.2⟩; have hsumT : ∑ n ∈ S, f n = ∑ y ∈ S.attach.image e, f y.1 := by rw [← Finset.sum_attach S (fun n => f n)]; rw [Finset.sum_image]; intro a _ b _ h; exact Subtype.ext (congrArg (fun z : Ns.smoothNumbers => z.1) h)
  rw [hsumT]; exact hsum.sum_le_tsum (S.attach.image e) (fun y _ => hf0 y.1 y.2)
private lemma log_factor_le_u9x2k {q : ℝ} (hq0 : 0 ≤ q) (hq34 : q ≤ 3 / 4) :
    Real.log ((1 + q) / (1 - q) ^ 3) ≤ 4 * q + 2000 * q ^ 2 := by
  have hqlt1 : q < 1 := by linarith
  have hdenpos : 0 < (1 - q) ^ 3 := by
    have : 0 < 1 - q := by linarith
    positivity
  have hxpos : 0 < (1 + q) / (1 - q) ^ 3 := by positivity
  have hlog := Real.log_le_sub_one_of_pos hxpos
  by_cases hq14 : q ≤ 1 / 4
  · have hden_ge : (1 / 4 : ℝ) ^ 3 ≤ (1 - q) ^ 3 := by
      apply pow_le_pow_left₀ (by norm_num); linarith
    have hnum : (1 + q) / (1 - q) ^ 3 - 1 - 4 * q = (9 * q ^ 2 - 11 * q ^ 3 + 4 * q ^ 4) / (1 - q) ^ 3 := by field_simp; ring
    have hnum_le : 9 * q ^ 2 - 11 * q ^ 3 + 4 * q ^ 4 ≤ 9 * q ^ 2 := by
      have hq3 : 0 ≤ q ^ 3 := by positivity
      have hq4 : 0 ≤ q ^ 4 := by positivity
      have hle : 4 * q ^ 4 ≤ q ^ 3 := by
        have : 4 * q ≤ 1 := by linarith
        nlinarith [pow_nonneg hq0 3]
      nlinarith
    have hbound : (9 * q ^ 2 - 11 * q ^ 3 + 4 * q ^ 4) / (1 - q) ^ 3 ≤ 2000 * q ^ 2 := by
      calc (9 * q ^ 2 - 11 * q ^ 3 + 4 * q ^ 4) / (1 - q) ^ 3
          ≤ (9 * q ^ 2) / (1 - q) ^ 3 := div_le_div_of_nonneg_right hnum_le hdenpos.le
        _ ≤ (9 * q ^ 2) / ((1 / 4 : ℝ) ^ 3) := by apply div_le_div_of_nonneg_left (by positivity) (by positivity) hden_ge
        _ = 576 * q ^ 2 := by norm_num; ring
        _ ≤ 2000 * q ^ 2 := by have hq2 : 0 ≤ q ^ 2 := sq_nonneg q; nlinarith
    nlinarith
  · push Not at hq14
    have hq16 : (1 / 16 : ℝ) ≤ q ^ 2 := by nlinarith
    have hden_ge : (1 / 4 : ℝ) ^ 3 ≤ (1 - q) ^ 3 := by apply pow_le_pow_left₀ (by norm_num); linarith
    have hnum_le : 1 + q ≤ 7 / 4 := by linarith
    have hxle : (1 + q) / (1 - q) ^ 3 ≤ 112 := by
      calc (1 + q) / (1 - q) ^ 3 ≤ (7 / 4) / ((1 / 4 : ℝ) ^ 3) := by
            rw [div_le_div_iff₀ hdenpos (by positivity)]; nlinarith [hden_ge]
        _ = 112 := by norm_num
    nlinarith
private lemma rpow_quarter_log_error_bound_u9x2k (C1 : ℝ) (hC1 : 0 ≤ C1) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ r : ℝ, 1 ≤ r → C1 * Real.log r * r ^ (1 / 4 : ℝ) ≤ r * Real.log r / 40 + B := by
  let R0 : ℝ := (40 * C1 + 8) ^ 4; have hbase8 : 8 ≤ 40 * C1 + 8 := by linarith
  have hR0pos : 0 < R0 := by
    have : 0 < 40 * C1 + 8 := by linarith
    positivity
  have hlogR0 : 0 ≤ Real.log R0 := Real.log_nonneg (by
      have h1 : (1 : ℝ) ≤ 40 * C1 + 8 := by linarith
      have : (1 : ℝ) ≤ R0 := by have := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1) h1 4; simpa [R0] using this
      linarith)
  refine ⟨C1 * Real.log R0 * R0 ^ (1 / 4 : ℝ), by positivity, fun r hr => ?_⟩
  by_cases hlarge : R0 ≤ r
  · have hrpos : 0 < r := by linarith
    have hlogr0 : 0 ≤ Real.log r := Real.log_nonneg (by linarith); have hr14pos : 0 < r ^ (1 / 4 : ℝ) := Real.rpow_pos_of_pos hrpos _; have hR0le : 40 * C1 + 8 ≤ r ^ (3 / 4 : ℝ) := by
      have hp : (40 * C1 + 8) ^ (4 : ℕ) ≤ r ^ 3 := by
        have h0 : (0 : ℝ) ≤ 40 * C1 + 8 := by linarith
        have hb1 : (1 : ℝ) ≤ 40 * C1 + 8 := by linarith
        have hr0 : (40 * C1 + 8) ^ (4 : ℕ) ≤ r := by simpa [R0] using hlarge
        have hpow12 : (40 * C1 + 8) ^ (4 : ℕ) ≤ (40 * C1 + 8) ^ 12 := by
          calc (40 * C1 + 8) ^ (4 : ℕ) = (40 * C1 + 8) ^ 4 * 1 := by ring
            _ ≤ (40 * C1 + 8) ^ 4 * (40 * C1 + 8) ^ 8 := by apply mul_le_mul_of_nonneg_left _ (by positivity); exact one_le_pow₀ hb1
            _ = (40 * C1 + 8) ^ 12 := by ring
        have h12 : (40 * C1 + 8) ^ 12 ≤ r ^ 3 := by
          calc (40 * C1 + 8) ^ 12 = ((40 * C1 + 8) ^ 4) ^ 3 := by ring
            _ ≤ r ^ 3 := pow_le_pow_left₀ (by positivity) hr0 3
        exact hpow12.trans h12
      have h2 : ((40 * C1 + 8) ^ (4 : ℕ)) ^ (1 / 4 : ℝ) ≤ (r ^ 3) ^ (1 / 4 : ℝ) := Real.rpow_le_rpow (by positivity) hp (by norm_num); have hlhs : ((40 * C1 + 8) ^ (4 : ℕ)) ^ (1 / 4 : ℝ) = 40 * C1 + 8 := by rw [← Real.rpow_natCast (40 * C1 + 8) 4, ← Real.rpow_mul (by linarith : (0 : ℝ) ≤ 40 * C1 + 8)]; norm_num
      have hrhs : (r ^ 3) ^ (1 / 4 : ℝ) = r ^ (3 / 4 : ℝ) := by rw [← Real.rpow_natCast r 3, ← Real.rpow_mul hrpos.le]; norm_num
      rw [hlhs, hrhs] at h2; exact h2
    have hqC : C1 * r ^ (1 / 4 : ℝ) ≤ r / 40 := by
      have h1 : 40 * C1 ≤ r ^ (3 / 4 : ℝ) := by linarith
      have hmul := mul_le_mul_of_nonneg_right h1 hr14pos.le; have hprod : r ^ (3 / 4 : ℝ) * r ^ (1 / 4 : ℝ) = r := by rw [← Real.rpow_add hrpos]; norm_num
      rw [hprod] at hmul; rw [show C1 * r ^ (1 / 4 : ℝ) = (40 * C1 * r ^ (1 / 4 : ℝ)) / 40 by ring]; exact div_le_div_of_nonneg_right hmul (by norm_num)
    calc C1 * Real.log r * r ^ (1 / 4 : ℝ) = (C1 * r ^ (1 / 4 : ℝ)) * Real.log r := by ring
      _ ≤ (r / 40) * Real.log r := mul_le_mul_of_nonneg_right hqC hlogr0
      _ = r * Real.log r / 40 := by ring
      _ ≤ r * Real.log r / 40 + C1 * Real.log R0 * R0 ^ (1 / 4 : ℝ) := by
          have hB0 : 0 ≤ C1 * Real.log R0 * R0 ^ (1 / 4 : ℝ) := by positivity
          linarith
  · push Not at hlarge
    have hrpos : 0 < r := by linarith
    have hlogr_le : Real.log r ≤ Real.log R0 := Real.log_le_log hrpos hlarge.le; have hlogr_nonneg : 0 ≤ Real.log r := Real.log_nonneg (by linarith); have hr14_le : r ^ (1 / 4 : ℝ) ≤ R0 ^ (1 / 4 : ℝ) := Real.rpow_le_rpow hrpos.le hlarge.le (by norm_num); have hmul : C1 * Real.log r * r ^ (1 / 4 : ℝ) ≤ C1 * Real.log R0 * R0 ^ (1 / 4 : ℝ) := by
      have h1 : C1 * Real.log r ≤ C1 * Real.log R0 := by nlinarith [hC1, hlogr_le, hlogr_nonneg]
      have h3 : 0 ≤ R0 ^ (1 / 4 : ℝ) := Real.rpow_nonneg hR0pos.le _
      calc C1 * Real.log r * r ^ (1 / 4 : ℝ) ≤ C1 * Real.log R0 * r ^ (1 / 4 : ℝ) := mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg hrpos.le _)
        _ ≤ C1 * Real.log R0 * R0 ^ (1 / 4 : ℝ) := by apply mul_le_mul_of_nonneg_left hr14_le; nlinarith [hC1, hlogr_le, hlogr_nonneg]
    have hrhs : 0 ≤ r * Real.log r / 40 := by positivity
    linarith
private lemma rpow_nat_pow_neg_u9x2k (p e : ℕ) (d : ℝ) (hp : 0 ≤ (p : ℝ)) :
    (((p ^ e : ℕ) : ℝ) ^ (-d)) = ((p : ℝ) ^ (-d)) ^ e := by
  rw [Nat.cast_pow, ← Real.rpow_natCast (p : ℝ) e, ← Real.rpow_mul hp]; rw [show (e : ℝ) * (-d) = (-d) * (e : ℝ) by ring]; rw [Real.rpow_mul hp, Real.rpow_natCast]
private lemma rankin_smooth_sum_le_u9x2k :
    ∃ C0 : ℝ, 0 < C0 ∧ ∀ᶠ z : ℝ in atTop, ∀ r : ℕ, 1 ≤ r → (r : ℝ) ≤ Real.log z / Real.log (Real.log z) → (∑ b ∈ (Finset.Ioc (Nat.floor (Real.sqrt z)) (Nat.floor z)).filter
          (fun b => ∀ p : ℕ, p.Prime → p ∣ b → (p : ℝ) ≤ z ^ (1 / (r : ℝ))), (((b.divisors.card : ℝ)) ^ 4) / (b : ℝ)) ≤ C0 * Real.exp (16 * (∑ p ∈ (Finset.Icc 1 (Nat.floor (z ^ (1 / (r : ℝ))))).filter Nat.Prime, (1 : ℝ) / (p : ℝ)) - (1 / 10) * (r : ℝ) * Real.log (r : ℝ)) := by
  obtain ⟨Berr, hBerr0, hBerr⟩ := rpow_quarter_log_error_bound_u9x2k 32 (by norm_num); let Csq : ℝ := ∑' n : ℕ, ((n : ℝ) ^ (3 / 2 : ℝ))⁻¹; have hCsq0 : 0 ≤ Csq := by apply tsum_nonneg; intro n; positivity
  have hsummable_sq : Summable (fun n : ℕ => ((n : ℝ) ^ (3 / 2 : ℝ))⁻¹) := Real.summable_nat_rpow_inv.mpr (by norm_num : (1 : ℝ) < 3 / 2); let C0 := Real.exp (Berr + 8000 * Csq); have hC0pos : 0 < C0 := Real.exp_pos _; have hlogtop : Tendsto (fun z : ℝ => Real.log z) atTop atTop := Real.tendsto_log_atTop; have hloglogtop : Tendsto (fun z : ℝ => Real.log (Real.log z)) atTop atTop := hlogtop.comp hlogtop; have hev : ∀ᶠ z : ℝ in atTop, 2 ≤ z ∧ 256 ≤ Real.log z ∧ 1 ≤ Real.log (Real.log z) := by
    filter_upwards [eventually_ge_atTop (2 : ℝ), hlogtop.eventually_ge_atTop 256, hloglogtop.eventually_ge_atTop 1] with z hz hlogz hloglogz
    exact ⟨hz, hlogz, hloglogz⟩
  refine ⟨C0, hC0pos, ?_⟩
  filter_upwards [hev] with z ⟨hz2, hlogz256, hloglogz1⟩
  intro r hr1 hrle; set s := Real.log (Real.log z) with hsdef; have hzpos : 0 < z := by linarith
  have hlogzpos : 0 < Real.log z := by linarith
  have hspos : 0 < s := by linarith
  have hrpos : 0 < (r : ℝ) := by exact_mod_cast (by omega : 0 < r)
  have hlogr_nonneg : 0 ≤ Real.log r := Real.log_nonneg (by exact_mod_cast hr1); have hlogr_le_s : Real.log r ≤ s := by
    have hrle' : (r : ℝ) ≤ Real.log z / s := by simpa [s] using hrle
    have hvalpos : 0 < Real.log z / s := by positivity
    have : Real.log r ≤ Real.log (Real.log z / s) := by apply Real.log_le_log hrpos; exact hrle'
    have hcalc : Real.log (Real.log z / s) ≤ s := by rw [Real.log_div hlogzpos.ne' hspos.ne']; have : Real.log s ≥ 0 := Real.log_nonneg hloglogz1; linarith
    linarith
  have hrlogr_le : (r : ℝ) * Real.log r ≤ Real.log z := by
    have hrle' : (r : ℝ) ≤ Real.log z / s := by simpa [s] using hrle
    calc (r : ℝ) * Real.log r ≤ (Real.log z / s) * s := mul_le_mul hrle' hlogr_le_s hlogr_nonneg (by positivity)
      _ = Real.log z := by field_simp
  set δ := 1 - ((r : ℝ) * Real.log r) / (4 * Real.log z) with hδdef; have hδ_le1 : δ ≤ 1 := by
    rw [hδdef]; have hnonneg : 0 ≤ ((r : ℝ) * Real.log r) / (4 * Real.log z) := by positivity
    linarith
  have hδ_ge34 : 3 / 4 ≤ δ := by
    rw [hδdef]; have hdiv : ((r : ℝ) * Real.log r) / (4 * Real.log z) ≤ 1 / 4 := by rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith [hrlogr_le]
    linarith
  have hδpos : 0 < δ := by linarith
  set y := z ^ (1 / (r : ℝ)) with hydef; have hypos : 0 < y := by positivity
  set Ns := Nat.floor y + 1 with hNsdef; set S := (Finset.Ioc (Nat.floor (Real.sqrt z)) (Nat.floor z)).filter
      (fun b => ∀ p : ℕ, p.Prime → p ∣ b → (p : ℝ) ≤ y) with hSdef
  let F : ℕ → ℝ := fun n => if n = 0 then 0 else (((n.divisors.card : ℝ)) ^ 4) / ((n : ℝ) ^ δ); have hF1 : F 1 = 1 := by simp [F]
  have hFmul : ∀ {m n : ℕ}, Nat.Coprime m n → F (m * n) = F m * F n := by
    intro m n hcop
    by_cases hm : m = 0
    · subst m
      have hn : n = 1 := by simpa [Nat.Coprime] using hcop
      subst n; simp [F]
    · by_cases hn : n = 0
      · subst n
        have hm1 : m = 1 := by simpa [Nat.Coprime] using hcop
        subst m; simp [F]
      · have hmn : m * n ≠ 0 := mul_ne_zero hm hn
        have hmR : (m : ℝ) ≠ 0 := by exact_mod_cast hm
        have hnR : (n : ℝ) ≠ 0 := by exact_mod_cast hn
        simp only [F, hm, hn, hmn, ↓reduceIte]; rw [dvd_card_four_mul_u9x2k hcop, Nat.cast_mul, Real.mul_rpow (by positivity) (by positivity)]; field_simp
  have hFsum : ∀ {p : ℕ}, p.Prime → Summable (fun e : ℕ => ‖F (p ^ e)‖) := by
    intro p hp; have hp0 : p ≠ 0 := hp.ne_zero; have hp1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hp.one_lt
    let q : ℝ := (p : ℝ) ^ (-δ); have hq0 : 0 ≤ q := by positivity
    have hq1 : q < 1 := by
      have hpd : 1 < (p : ℝ) ^ δ := Real.one_lt_rpow hp1 hδpos; have hqeq : q = ((p : ℝ) ^ δ)⁻¹ := by simp only [q]; rw [Real.rpow_neg (by positivity)]
      rw [hqeq]; exact inv_lt_one_of_one_lt₀ hpd
    have hnorm : ‖q‖ < 1 := by rw [Real.norm_eq_abs, abs_of_nonneg hq0]; exact hq1
    have hA4 : Summable (fun e : ℕ => (e : ℝ) ^ 4 * q ^ e) := summable_pow_mul_geometric_of_norm_lt_one 4 hnorm; have hA3 : Summable (fun e : ℕ => (e : ℝ) ^ 3 * q ^ e) := summable_pow_mul_geometric_of_norm_lt_one 3 hnorm; have hA2 : Summable (fun e : ℕ => (e : ℝ) ^ 2 * q ^ e) := summable_pow_mul_geometric_of_norm_lt_one 2 hnorm; have hA1 : Summable (fun e : ℕ => (e : ℝ) * q ^ e) := by simpa using summable_pow_mul_geometric_of_norm_lt_one 1 hnorm
    have hA0 : Summable (fun e : ℕ => q ^ e) := summable_geometric_of_norm_lt_one hnorm; have hcomb : Summable (fun e : ℕ => (e : ℝ) ^ 4 * q ^ e + 4 * ((e : ℝ) ^ 3 * q ^ e) + 6 * ((e : ℝ) ^ 2 * q ^ e) + 4 * ((e : ℝ) * q ^ e) + q ^ e) :=
      ((((hA4.add (hA3.mul_left 4)).add (hA2.mul_left 6)).add (hA1.mul_left 4)).add hA0)
    refine hcomb.congr ?_
    intro e; have hpe : p ^ e ≠ 0 := pow_ne_zero e hp0; have hcard : ((p ^ e).divisors.card : ℝ) = (e : ℝ) + 1 := by rw [Nat.divisors_prime_pow hp, Finset.card_map, Finset.card_range]; push_cast; ring
    have hFval : F (p ^ e) = ((e : ℝ) + 1) ^ 4 * q ^ e := by
      have hFdef : F (p ^ e) = (((p ^ e).divisors.card : ℝ)) ^ 4 / (((p ^ e : ℕ) : ℝ) ^ δ) := by simp only [F]; rw [if_neg hpe]
      rw [hFdef, hcard, div_eq_mul_inv, ← Real.rpow_neg (by positivity : (0 : ℝ) ≤ ((p ^ e : ℕ) : ℝ))]; rw [rpow_nat_pow_neg_u9x2k p e δ (by positivity)]
    have hFnonneg : 0 ≤ F (p ^ e) := by rw [hFval]; positivity
    rw [Real.norm_eq_abs, abs_of_nonneg hFnonneg, hFval]; ring_nf
  have hEP := EulerProduct.summable_and_hasSum_smoothNumbers_prod_primesBelow_tsum
    (f := F) hF1 hFmul hFsum Ns
  have hTsum := hEP.2.tsum_eq; have hSsub : ∀ n ∈ S, n ∈ Ns.smoothNumbers := by intro n hn; rw [Nat.mem_smoothNumbers']; intro p hp hpn; have hple : (p : ℝ) ≤ y := (Finset.mem_filter.mp hn).2 p hp hpn; have hfloor : p ≤ Nat.floor y := Nat.le_floor hple; omega
  have hFnonnegS : ∀ b : ℕ, b ∈ Ns.smoothNumbers → 0 ≤ F b := by intro b hb; have hb0 : b ≠ 0 := Nat.ne_zero_of_mem_smoothNumbers hb; simp only [F, hb0, ↓reduceIte]; positivity
  have hSboundF : ∑ b ∈ S, F b ≤ ∏ p ∈ Ns.primesBelow, ∑' e : ℕ, F (p ^ e) := by
    have hsumF : Summable (fun m : Ns.smoothNumbers => F m.1) := by
      refine hEP.1.congr ?_
      intro m; rw [Real.norm_eq_abs, abs_of_nonneg (hFnonnegS m.1 m.2)]
    have h1 : ∑ b ∈ S, F b ≤ ∑' m : Ns.smoothNumbers, F m.1 := sum_subset_smooth_le_tsum_u9x2k Ns F hFnonnegS hsumF S hSsub
    rwa [hTsum] at h1
  have hsqrtpos : 0 < Real.sqrt z := Real.sqrt_pos.mpr hzpos; have hsum_b_before : ∑ b ∈ S, (((b.divisors.card : ℝ)) ^ 4) / (b : ℝ) ≤ (Real.sqrt z) ^ (δ - 1) * ∑ b ∈ S, F b := by
    rw [Finset.mul_sum]; apply Finset.sum_le_sum; intro b hb; have hbmem := Finset.mem_filter.mp hb; have hbne : b ≠ 0 := by have h1 : Nat.floor (Real.sqrt z) < b := (Finset.mem_Ioc.mp hbmem.1).1; have h0 : 0 ≤ Nat.floor (Real.sqrt z) := Nat.zero_le _; omega
    have hbpos : 0 < (b : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hbne
    have hbge : Real.sqrt z < (b : ℝ) := by
      have h1 : Nat.floor (Real.sqrt z) < b := (Finset.mem_Ioc.mp hbmem.1).1; have h2 : (Nat.floor (Real.sqrt z) : ℝ) + 1 ≤ (b : ℝ) := by have : Nat.floor (Real.sqrt z) + 1 ≤ b := h1; exact_mod_cast this
      have h3 : Real.sqrt z < (Nat.floor (Real.sqrt z) : ℝ) + 1 := by
        have := Nat.lt_floor_add_one (Real.sqrt z); have hcast : Real.sqrt z < ((Nat.floor (Real.sqrt z) + 1 : ℕ) : ℝ) := by exact_mod_cast this
        simpa using hcast
      linarith
    have hFval : F b = (((b.divisors.card : ℝ)) ^ 4) / ((b : ℝ) ^ δ) := by simp [F, hbne]
    have hpowb : (b : ℝ) ^ (δ - 1) ≤ (Real.sqrt z) ^ (δ - 1) := Real.rpow_le_rpow_of_nonpos hsqrtpos hbge.le (by linarith); have hbδ : (b : ℝ) ^ δ = (b : ℝ) * (b : ℝ) ^ (δ - 1) := by
      calc (b : ℝ) ^ δ = (b : ℝ) ^ ((δ - 1) + 1) := by congr 1; ring
        _ = (b : ℝ) ^ (δ - 1) * (b : ℝ) ^ (1 : ℝ) := Real.rpow_add hbpos _ _
        _ = (b : ℝ) * (b : ℝ) ^ (δ - 1) := by rw [Real.rpow_one]; ring
    have heq : (((b.divisors.card : ℝ)) ^ 4) / (b : ℝ) = F b * (b : ℝ) ^ (δ - 1) := by rw [hFval, hbδ]; have hb0R : (b : ℝ) ≠ 0 := hbpos.ne'; have hbpow : (b : ℝ) ^ (δ - 1) ≠ 0 := (Real.rpow_pos_of_pos hbpos _).ne'; field_simp [hb0R, hbpow]
    rw [heq]; have hFb0 : 0 ≤ F b := by rw [hFval]; positivity
    simpa [mul_comm] using mul_le_mul_of_nonneg_left hpowb hFb0
  have hsqrtpow : (Real.sqrt z) ^ (δ - 1) = Real.exp (-((r : ℝ) * Real.log r) / 8) := by rw [Real.rpow_def_of_pos hsqrtpos]; congr 1; rw [Real.log_sqrt hzpos.le, hδdef]; field_simp; ring
  have hTsum_eq : ∑' m : Ns.smoothNumbers, F m.1 = ∏ p ∈ Ns.primesBelow, ∑' e : ℕ, F (p ^ e) := hTsum; have hNsprimes : Ns.primesBelow = (Finset.Icc 1 (Nat.floor y)).filter Nat.Prime := by change Nat.primesLE (Nat.floor y) = _; rw [Nat.primesLE_eq_filter_Icc_one]
  have hFfactor_le : ∀ p ∈ Ns.primesBelow, ∑' e : ℕ, F (p ^ e) ≤ ((1 + (p : ℝ) ^ (-δ)) / (1 - (p : ℝ) ^ (-δ)) ^ 3) ^ 4 := by
    intro p hp; have hpp : p.Prime := Nat.prime_of_mem_primesBelow hp; have hp0 : p ≠ 0 := hpp.ne_zero; have hpeq : ∀ e : ℕ, F (p ^ e) = (((e : ℝ) + 1) ^ 4) * (((p : ℝ) ^ (-δ)) ^ e) := by
      intro e; have hpe : p ^ e ≠ 0 := pow_ne_zero e hp0; have hcard : ((p ^ e).divisors.card : ℝ) = (e : ℝ) + 1 := by rw [Nat.divisors_prime_pow hpp, Finset.card_map, Finset.card_range]; push_cast; ring
      have hFdef : F (p ^ e) = (((p ^ e).divisors.card : ℝ)) ^ 4 / (((p ^ e : ℕ) : ℝ) ^ δ) := by simp only [F]; rw [if_neg hpe]
      rw [hFdef, hcard, div_eq_mul_inv, ← Real.rpow_neg (by positivity : (0 : ℝ) ≤ ((p ^ e : ℕ) : ℝ))]; rw [rpow_nat_pow_neg_u9x2k p e δ (by positivity)]
    have hq0 : 0 ≤ (p : ℝ) ^ (-δ) := Real.rpow_nonneg (Nat.cast_nonneg p) _; have hp1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hpp.one_lt
    have hpd : 1 < (p : ℝ) ^ δ := Real.one_lt_rpow hp1 hδpos; have hq1 : (p : ℝ) ^ (-δ) < 1 := by rw [Real.rpow_neg (by positivity)]; exact inv_lt_one_of_one_lt₀ hpd
    have hq34 : (p : ℝ) ^ (-δ) ≤ 3 / 4 := by
      have hpp2 : 2 ≤ p := hpp.two_le; have hbase : (p : ℝ) ^ (-δ) ≤ (2 : ℝ) ^ (-δ) := by
        have h1 : (2 : ℝ) ^ δ ≤ (p : ℝ) ^ δ := Real.rpow_le_rpow (by norm_num) (by exact_mod_cast hpp2) hδpos.le; have h2 : ((p : ℝ) ^ δ)⁻¹ ≤ ((2 : ℝ) ^ δ)⁻¹ := inv_anti₀ (by positivity) h1; rw [Real.rpow_neg (by positivity), Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)]; exact h2
      have hexp : (2 : ℝ) ^ (-δ) ≤ (2 : ℝ) ^ (-(3 / 4 : ℝ)) := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) (by linarith); have hpow2 : ((2 : ℝ) ^ (3 / 4 : ℝ)) ^ 4 = 8 := by rw [← Real.rpow_natCast ((2 : ℝ) ^ (3 / 4 : ℝ)) 4, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]; norm_num
      have h43 : (4 / 3 : ℝ) ^ 4 ≤ 8 := by norm_num
      have hle : (4 / 3 : ℝ) ≤ (2 : ℝ) ^ (3 / 4 : ℝ) := by
        by_contra hnot; push Not at hnot; have hpos : 0 ≤ (2 : ℝ) ^ (3 / 4 : ℝ) := by positivity
        have h1 : ((2 : ℝ) ^ (3 / 4 : ℝ)) ^ 4 ≤ (4 / 3 : ℝ) ^ 4 := pow_le_pow_left₀ hpos (le_of_lt hnot) 4; rw [hpow2] at h1; linarith
      have hnum : (2 : ℝ) ^ (-(3 / 4 : ℝ)) ≤ 3 / 4 := by rw [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)]; rw [inv_eq_one_div]; rw [div_le_iff₀ (by positivity)]; nlinarith
      linarith
    have hcongr : (fun e : ℕ => F (p ^ e)) = fun e : ℕ => (((e : ℝ) + 1) ^ 4) * (((p : ℝ) ^ (-δ)) ^ e) := by funext e; exact hpeq e
    rw [hcongr]; exact quart_factor_le_u9x2k hq0 hq34
  let Loc : ℕ → ℝ := fun p => ((1 + (p : ℝ) ^ (-δ)) / (1 - (p : ℝ) ^ (-δ)) ^ 3) ^ 4; have hfactor_pos : ∀ p ∈ Ns.primesBelow, 0 < (1 + (p : ℝ) ^ (-δ)) / (1 - (p : ℝ) ^ (-δ)) ^ 3 := by
    intro p hp; have hpp : p.Prime := Nat.prime_of_mem_primesBelow hp; have hp1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hpp.one_lt
    have hpd : 1 < (p : ℝ) ^ δ := Real.one_lt_rpow hp1 hδpos; have hq1 : (p : ℝ) ^ (-δ) < 1 := by rw [Real.rpow_neg (by positivity)]; exact inv_lt_one_of_one_lt₀ hpd
    have hq0 : 0 ≤ (p : ℝ) ^ (-δ) := Real.rpow_nonneg (Nat.cast_nonneg p) _; apply div_pos (by linarith); apply pow_pos; linarith
  have hFnn : ∀ p ∈ Ns.primesBelow, ∀ e : ℕ, 0 ≤ F (p ^ e) := by
    intro p hp e; have hpp : p.Prime := Nat.prime_of_mem_primesBelow hp; have hp0 : p ≠ 0 := hpp.ne_zero; have hpe : p ^ e ≠ 0 := pow_ne_zero e hp0; have hFdef : F (p ^ e) = (((p ^ e).divisors.card : ℝ)) ^ 4 / (((p ^ e : ℕ) : ℝ) ^ δ) := by simp only [F]; rw [if_neg hpe]
    rw [hFdef]; positivity
  have hprod_le : (∏ p ∈ Ns.primesBelow, ∑' e : ℕ, F (p ^ e)) ≤ ∏ p ∈ Ns.primesBelow, Loc p := by
    apply Finset.prod_le_prod₀
    · intro p hp
      exact tsum_nonneg (hFnn p hp)
    · exact hFfactor_le
  have hprod_pos : 0 < ∏ p ∈ Ns.primesBelow, Loc p := by
    apply Finset.prod_pos; intro p hp; have hpos := hfactor_pos p hp; positivity
  have hprod_le_pos : 0 < ∏ p ∈ Ns.primesBelow, ∑' e : ℕ, F (p ^ e) := by
    apply Finset.prod_pos; intro p hp; have hpp : p.Prime := Nat.prime_of_mem_primesBelow hp; have hsum := hFsum hpp; have hnn : ∀ e : ℕ, 0 ≤ F (p ^ e) := hFnn p hp; have h0pos : 0 < F (p ^ 0) := by rw [pow_zero, hF1]; norm_num
    have hsum' : Summable (fun e : ℕ => F (p ^ e)) := hsum.congr (fun e => by rw [Real.norm_eq_abs, abs_of_nonneg (hnn e)]); exact hsum'.tsum_pos hnn 0 h0pos
  have hprod_log_bound : Real.log (∏ p ∈ Ns.primesBelow, ∑' e : ℕ, F (p ^ e)) ≤ 16 * (∑ p ∈ (Finset.Icc 1 (Nat.floor y)).filter Nat.Prime, (1 : ℝ) / (p : ℝ)) + 32 * Real.log r * (r : ℝ) ^ (1 / 4 : ℝ) + 8000 * Csq := by
    have hlog_le : Real.log (∏ p ∈ Ns.primesBelow, ∑' e : ℕ, F (p ^ e)) ≤ Real.log (∏ p ∈ Ns.primesBelow, Loc p) :=
      Real.log_le_log hprod_le_pos hprod_le
    have hlogprod : Real.log (∏ p ∈ Ns.primesBelow, Loc p) = ∑ p ∈ Ns.primesBelow, Real.log (Loc p) := by
      rw [Real.log_prod]; intro p hp; have hpos := hfactor_pos p hp; positivity
    have hterm : ∀ p ∈ Ns.primesBelow, Real.log (Loc p) ≤ 16 * (p : ℝ) ^ (-δ) + 8000 * ((p : ℝ) ^ (-δ)) ^ 2 := by
      intro p hp; have hpp : p.Prime := Nat.prime_of_mem_primesBelow hp; have hp2 : 2 ≤ p := hpp.two_le; have hp1 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hpp.one_le
      have hq0 : 0 ≤ (p : ℝ) ^ (-δ) := Real.rpow_nonneg (Nat.cast_nonneg p) _; have hposold : 0 < (1 + (p : ℝ) ^ (-δ)) / (1 - (p : ℝ) ^ (-δ)) ^ 3 := hfactor_pos p hp; have hbase := log_factor_le_u9x2k hq0 (by
        have hq34 : (p : ℝ) ^ (-δ) ≤ (2 : ℝ) ^ (-δ) := by
          have h1 : (2 : ℝ) ^ δ ≤ (p : ℝ) ^ δ := Real.rpow_le_rpow (by norm_num) (by exact_mod_cast hp2) hδpos.le; have h2 : ((p : ℝ) ^ δ)⁻¹ ≤ ((2 : ℝ) ^ δ)⁻¹ := inv_anti₀ (by positivity) h1; rw [Real.rpow_neg (by positivity), Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)]; exact h2
        have hexp : (2 : ℝ) ^ (-δ) ≤ (2 : ℝ) ^ (-(3 / 4 : ℝ)) := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) (by linarith); have hpow2 : ((2 : ℝ) ^ (3 / 4 : ℝ)) ^ 4 = 8 := by rw [← Real.rpow_natCast ((2 : ℝ) ^ (3 / 4 : ℝ)) 4, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]; norm_num
        have h43 : (4 / 3 : ℝ) ^ 4 ≤ 8 := by norm_num
        have hle : (4 / 3 : ℝ) ≤ (2 : ℝ) ^ (3 / 4 : ℝ) := by
          by_contra hnot; push Not at hnot; have hpos : 0 ≤ (2 : ℝ) ^ (3 / 4 : ℝ) := by positivity
          have h1 : ((2 : ℝ) ^ (3 / 4 : ℝ)) ^ 4 ≤ (4 / 3 : ℝ) ^ 4 := pow_le_pow_left₀ hpos (le_of_lt hnot) 4; rw [hpow2] at h1; linarith
        have hnum : (2 : ℝ) ^ (-(3 / 4 : ℝ)) ≤ 3 / 4 := by rw [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)]; rw [inv_eq_one_div]; rw [div_le_iff₀ (by positivity)]; nlinarith
        linarith)
      have hlog4 : Real.log (Loc p) = 4 * Real.log ((1 + (p : ℝ) ^ (-δ)) / (1 - (p : ℝ) ^ (-δ)) ^ 3) := by
        simp only [Loc]; rw [Real.log_pow]; norm_num
      rw [hlog4]; linarith
    have hstep1 := Finset.sum_le_sum hterm; have hsplit4 : ∑ p ∈ Ns.primesBelow, 16 * (p : ℝ) ^ (-δ) ≤ 16 * (∑ p ∈ (Finset.Icc 1 (Nat.floor y)).filter Nat.Prime, (1 : ℝ) / (p : ℝ)) + 32 * Real.log r * (r : ℝ) ^ (1 / 4 : ℝ) := by
      have hdiff : ∀ p ∈ Ns.primesBelow, (p : ℝ) ^ (-δ) ≤ (1 : ℝ) / (p : ℝ) + ((r : ℝ) * Real.log r / (4 * Real.log z)) * (r : ℝ) ^ (1 / 4 : ℝ) * (Real.log p / (p : ℝ)) := by
        intro p hp; have hpp : p.Prime := Nat.prime_of_mem_primesBelow hp; have hp0 : p ≠ 0 := hpp.ne_zero; have hp2 : 2 ≤ p := hpp.two_le; have hpRpos : 0 < (p : ℝ) := by exact_mod_cast (by omega : 0 < p)
        have hlogp : 0 ≤ Real.log p := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ p)); have hpyle : (p : ℝ) ≤ y := by
          have hpNs : p ≤ Nat.floor y := by have hmem := Nat.mem_primesBelow.mp hp; omega
          have hpNsR : (p : ℝ) ≤ (Nat.floor y : ℝ) := by exact_mod_cast hpNs
          exact hpNsR.trans (Nat.floor_le hypos.le)
        set α := ((r : ℝ) * Real.log r) / (4 * Real.log z) with hαdef; have hα0 : 0 ≤ α := by rw [hαdef]; positivity
        have hα14 : α ≤ 1 / 4 := by rw [hαdef, div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith [hrlogr_le]
        have hpδeq : (p : ℝ) ^ (-δ) = (1 : ℝ) / (p : ℝ) * (p : ℝ) ^ α := by
          have hinv : (1 : ℝ) / (p : ℝ) = (p : ℝ) ^ (-1 : ℝ) := by rw [one_div, Real.rpow_neg hpRpos.le, Real.rpow_one]
          rw [hinv, ← Real.rpow_add hpRpos]; congr 1; rw [hδdef, hαdef]; ring
        rw [hpδeq]; have hpα_le : (p : ℝ) ^ α ≤ (r : ℝ) ^ (1 / 4 : ℝ) := by
          have hlogy : Real.log y = Real.log z / (r : ℝ) := by rw [hydef, Real.log_rpow hzpos]; ring
          have hlogp_le : Real.log p ≤ Real.log y := Real.log_le_log hpRpos hpyle; have hαlog_y : α * Real.log y = Real.log r / 4 := by rw [hlogy, hαdef]; field_simp
          have hle : α * Real.log p ≤ Real.log r / 4 := by have := mul_le_mul_of_nonneg_left hlogp_le hα0; linarith
          have h1 : (p : ℝ) ^ α = Real.exp (α * Real.log p) := by rw [Real.rpow_def_of_pos hpRpos, mul_comm]
          have h2 : (r : ℝ) ^ (1 / 4 : ℝ) = Real.exp (Real.log r / 4) := by rw [Real.rpow_def_of_pos hrpos]; ring_nf
          rw [h1, h2]; apply Real.exp_le_exp.mpr; linarith
        have hdiff_bound : ((p : ℝ) ^ α - 1) ≤ α * Real.log p * (r : ℝ) ^ (1 / 4 : ℝ) := by
          have hx0 : 0 ≤ α * Real.log p := mul_nonneg hα0 hlogp; have hexp_ub : Real.exp (α * Real.log p) - 1 ≤ α * Real.log p * Real.exp (α * Real.log p) := by
            have := Real.add_one_le_exp (-(α * Real.log p)); have hpos : 0 < Real.exp (-(α * Real.log p)) := Real.exp_pos _; have h1 : 1 - Real.exp (-(α * Real.log p)) ≤ α * Real.log p := by linarith
            have h2 := mul_le_mul_of_nonneg_right h1 (Real.exp_pos (α * Real.log p)).le; have h3 : (1 - Real.exp (-(α * Real.log p))) * Real.exp (α * Real.log p) = Real.exp (α * Real.log p) - 1 := by
              rw [sub_mul, one_mul]; have hprod : Real.exp (-(α * Real.log p)) * Real.exp (α * Real.log p) = 1 := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
              rw [hprod]
            nlinarith
          have hpα_eq : (p : ℝ) ^ α = Real.exp (α * Real.log p) := by rw [Real.rpow_def_of_pos hpRpos, mul_comm]
          rw [hpα_eq]; have := mul_le_mul_of_nonneg_left hpα_le hx0; nlinarith
        have hfin : (1 : ℝ) / (p : ℝ) + ((r : ℝ) * Real.log r / (4 * Real.log z)) * (r : ℝ) ^ (1 / 4 : ℝ) * (Real.log p / (p : ℝ)) = (1 : ℝ) / (p : ℝ) * (1 + α * Real.log p * (r : ℝ) ^ (1 / 4 : ℝ)) := by rw [hαdef]; field_simp
        rw [hfin]; have hmul := mul_le_mul_of_nonneg_left hdiff_bound (by positivity : 0 ≤ (1 : ℝ) / (p : ℝ)); linarith
      have hsumdiff := Finset.sum_le_sum hdiff; have hsum1 : ∑ p ∈ Ns.primesBelow, (1 : ℝ) / (p : ℝ) = ∑ p ∈ (Finset.Icc 1 (Nat.floor y)).filter Nat.Prime, (1 : ℝ) / (p : ℝ) := by rw [hNsprimes]
      have hfloor2 : 2 ≤ Nat.floor y := by
        have hlogy1 : Real.log y ≥ 1 := by
          have hlogy : Real.log y = Real.log z / (r : ℝ) := by rw [hydef, Real.log_rpow hzpos]; ring
          have hr_le_logz : (r : ℝ) ≤ Real.log z := by
            have h1 : (r : ℝ) * s ≤ Real.log z := by
              have h2 := mul_le_mul_of_nonneg_right (by simpa [s] using hrle) hspos.le
              rwa [div_mul_cancel₀ _ hspos.ne'] at h2
            have h2 : (r : ℝ) ≤ (r : ℝ) * s := by nlinarith [hrpos, hloglogz1]
            linarith
          rw [hlogy]; have hgoal : (1 : ℝ) ≤ Real.log z / (r : ℝ) := by rw [le_div_iff₀ hrpos]; simpa using hr_le_logz
          exact hgoal
        have hye : Real.exp 1 ≤ y := by rw [← Real.le_log_iff_exp_le hypos]; exact hlogy1
        have : (2 : ℝ) ≤ y := le_trans (by linarith [Real.exp_one_gt_two]) hye; exact Nat.le_floor this
      have hsumlog : ∑ p ∈ Ns.primesBelow, Real.log p / (p : ℝ) ≤ Real.log (Nat.floor y) + 7 := by
        rw [hNsprimes]; exact sum_log_prime_div_le_u9x2k (Nat.floor y) (by omega)
      have hsum2 : ∑ p ∈ Ns.primesBelow, (p : ℝ) ^ (-δ) ≤ (∑ p ∈ (Finset.Icc 1 (Nat.floor y)).filter Nat.Prime, (1 : ℝ) / (p : ℝ)) + ((r : ℝ) * Real.log r / (4 * Real.log z)) * (r : ℝ) ^ (1 / 4 : ℝ) * (Real.log (Nat.floor y) + 7) := by
        calc ∑ p ∈ Ns.primesBelow, (p : ℝ) ^ (-δ)
            ≤ ∑ p ∈ Ns.primesBelow, ((1 : ℝ) / (p : ℝ) + ((r : ℝ) * Real.log r / (4 * Real.log z)) * (r : ℝ) ^ (1 / 4 : ℝ) * (Real.log p / (p : ℝ))) := Finset.sum_le_sum hdiff
          _ = (∑ p ∈ Ns.primesBelow, (1 : ℝ) / (p : ℝ)) + ((r : ℝ) * Real.log r / (4 * Real.log z)) * (r : ℝ) ^ (1 / 4 : ℝ) * (∑ p ∈ Ns.primesBelow, Real.log p / (p : ℝ)) := by rw [Finset.sum_add_distrib, ← Finset.mul_sum]
          _ ≤ _ := by
              rw [hsum1]; have hc0 : 0 ≤ ((r : ℝ) * Real.log r / (4 * Real.log z)) * (r : ℝ) ^ (1 / 4 : ℝ) := by positivity
              linarith [mul_le_mul_of_nonneg_left hsumlog hc0]
      have hlogy_main : Real.log y = Real.log z / (r : ℝ) := by rw [hydef, Real.log_rpow hzpos]; ring
      have hr_le_logz_main : (r : ℝ) ≤ Real.log z := by
        have h1 : (r : ℝ) * s ≤ Real.log z := by
          have h2 := mul_le_mul_of_nonneg_right (by simpa [s] using hrle) hspos.le
          rwa [div_mul_cancel₀ _ hspos.ne'] at h2
        have h2 : (r : ℝ) ≤ (r : ℝ) * s := by nlinarith [hrpos, hloglogz1]
        linarith
      have hlogy_ge1 : 1 ≤ Real.log y := by
        rw [hlogy_main]; have hgoal : (1 : ℝ) ≤ Real.log z / (r : ℝ) := by rw [le_div_iff₀ hrpos]; simpa using hr_le_logz_main
        exact hgoal
      have herror : ((r : ℝ) * Real.log r / (4 * Real.log z)) * (r : ℝ) ^ (1 / 4 : ℝ) * (Real.log (Nat.floor y) + 7) ≤ 2 * Real.log r * (r : ℝ) ^ (1 / 4 : ℝ) := by
        have hlogfloor_le : Real.log (Nat.floor y) ≤ Real.log y := by apply Real.log_le_log (by exact_mod_cast (by omega : 0 < Nat.floor y)); exact Nat.floor_le hypos.le
        have hinner : Real.log (Nat.floor y) + 7 ≤ 8 * Real.log y := by linarith
        have hcoef0 : 0 ≤ ((r : ℝ) * Real.log r / (4 * Real.log z)) * (r : ℝ) ^ (1 / 4 : ℝ) := by positivity
        calc ((r : ℝ) * Real.log r / (4 * Real.log z)) * (r : ℝ) ^ (1 / 4 : ℝ) * (Real.log (Nat.floor y) + 7)
            ≤ ((r : ℝ) * Real.log r / (4 * Real.log z)) * (r : ℝ) ^ (1 / 4 : ℝ) * (8 * Real.log y) := mul_le_mul_of_nonneg_left hinner hcoef0
          _ = 2 * Real.log r * (r : ℝ) ^ (1 / 4 : ℝ) := by rw [hlogy_main]; field_simp; ring
      calc ∑ p ∈ Ns.primesBelow, 16 * (p : ℝ) ^ (-δ)
          = 16 * ∑ p ∈ Ns.primesBelow, (p : ℝ) ^ (-δ) := by rw [Finset.mul_sum]
        _ ≤ 16 * ((∑ p ∈ (Finset.Icc 1 (Nat.floor y)).filter Nat.Prime, (1 : ℝ) / (p : ℝ)) + ((r : ℝ) * Real.log r / (4 * Real.log z)) * (r : ℝ) ^ (1 / 4 : ℝ) * (Real.log (Nat.floor y) + 7)) := mul_le_mul_of_nonneg_left hsum2 (by norm_num)
        _ ≤ 16 * (∑ p ∈ (Finset.Icc 1 (Nat.floor y)).filter Nat.Prime, (1 : ℝ) / (p : ℝ)) + 32 * Real.log r * (r : ℝ) ^ (1 / 4 : ℝ) := by nlinarith [herror]
    have hsum_q2 : ∑ p ∈ Ns.primesBelow, 8000 * ((p : ℝ) ^ (-δ)) ^ 2 ≤ 8000 * Csq := by
      have hterm2 : ∀ p ∈ Ns.primesBelow, 8000 * ((p : ℝ) ^ (-δ)) ^ 2 ≤ 8000 * ((p : ℝ) ^ (3 / 2 : ℝ))⁻¹ := by
        intro p hp; have hpp : p.Prime := Nat.prime_of_mem_primesBelow hp; have hp1 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hpp.one_le
        have hexp : (3 / 2 : ℝ) ≤ 2 * δ := by linarith
        have hq2le : ((p : ℝ) ^ (-δ)) ^ 2 ≤ ((p : ℝ) ^ (3 / 2 : ℝ))⁻¹ := by rw [← Real.rpow_natCast ((p : ℝ) ^ (-δ)) 2, ← Real.rpow_mul (by positivity : (0 : ℝ) ≤ (p : ℝ))]; rw [show (-δ) * (2 : ℕ) = -(2 * δ) by push_cast; ring]; rw [Real.rpow_neg (by positivity)]; exact inv_anti₀ (by positivity) (Real.rpow_le_rpow_of_exponent_le hp1 hexp)
        nlinarith
      calc ∑ p ∈ Ns.primesBelow, 8000 * ((p : ℝ) ^ (-δ)) ^ 2
          ≤ ∑ p ∈ Ns.primesBelow, 8000 * ((p : ℝ) ^ (3 / 2 : ℝ))⁻¹ := Finset.sum_le_sum hterm2
        _ = 8000 * ∑ p ∈ Ns.primesBelow, ((p : ℝ) ^ (3 / 2 : ℝ))⁻¹ := by rw [Finset.mul_sum]
        _ ≤ 8000 * Csq := by apply mul_le_mul_of_nonneg_left _ (by norm_num); exact hsummable_sq.sum_le_tsum (Ns.primesBelow) (fun n _ => by positivity)
    calc Real.log (∏ p ∈ Ns.primesBelow, ∑' e : ℕ, F (p ^ e))
        ≤ Real.log (∏ p ∈ Ns.primesBelow, Loc p) := hlog_le
      _ = ∑ p ∈ Ns.primesBelow, Real.log (Loc p) := hlogprod
      _ ≤ ∑ p ∈ Ns.primesBelow, (16 * (p : ℝ) ^ (-δ) + 8000 * ((p : ℝ) ^ (-δ)) ^ 2) := hstep1
      _ = (∑ p ∈ Ns.primesBelow, 16 * (p : ℝ) ^ (-δ)) + ∑ p ∈ Ns.primesBelow, 8000 * ((p : ℝ) ^ (-δ)) ^ 2 := Finset.sum_add_distrib
      _ ≤ (16 * (∑ p ∈ (Finset.Icc 1 (Nat.floor y)).filter Nat.Prime, (1 : ℝ) / (p : ℝ)) + 32 * Real.log r * (r : ℝ) ^ (1 / 4 : ℝ)) + 8000 * Csq := add_le_add hsplit4 hsum_q2
      _ = 16 * (∑ p ∈ (Finset.Icc 1 (Nat.floor y)).filter Nat.Prime, (1 : ℝ) / (p : ℝ)) + 32 * Real.log r * (r : ℝ) ^ (1 / 4 : ℝ) + 8000 * Csq := by ring
  have hsumF_le_exp : ∑ b ∈ S, F b ≤ Real.exp (Real.log (∏ p ∈ Ns.primesBelow, ∑' e : ℕ, F (p ^ e))) := by rw [Real.exp_log hprod_le_pos]; exact hSboundF
  have hfinal : ∑ b ∈ S, (((b.divisors.card : ℝ)) ^ 4) / (b : ℝ) ≤ C0 * Real.exp (16 * (∑ p ∈ (Finset.Icc 1 (Nat.floor (z ^ (1 / (r : ℝ))))).filter Nat.Prime, (1 : ℝ) / (p : ℝ)) - (1 / 10) * (r : ℝ) * Real.log (r : ℝ)) := by
    calc ∑ b ∈ S, (((b.divisors.card : ℝ)) ^ 4) / (b : ℝ)
        ≤ (Real.sqrt z) ^ (δ - 1) * ∑ b ∈ S, F b := hsum_b_before
      _ ≤ (Real.sqrt z) ^ (δ - 1) * Real.exp (Real.log (∏ p ∈ Ns.primesBelow, ∑' e : ℕ, F (p ^ e))) := mul_le_mul_of_nonneg_left hsumF_le_exp (by positivity)
      _ = Real.exp (-((r : ℝ) * Real.log r) / 8 + Real.log (∏ p ∈ Ns.primesBelow, ∑' e : ℕ, F (p ^ e))) := by rw [hsqrtpow, ← Real.exp_add]
      _ ≤ Real.exp (-((r : ℝ) * Real.log r) / 8 + (16 * (∑ p ∈ (Finset.Icc 1 (Nat.floor y)).filter Nat.Prime, (1 : ℝ) / (p : ℝ)) + 32 * Real.log r * (r : ℝ) ^ (1 / 4 : ℝ) + 8000 * Csq)) := Real.exp_le_exp.mpr (by linarith [hprod_log_bound])
      _ ≤ Real.exp (16 * (∑ p ∈ (Finset.Icc 1 (Nat.floor y)).filter Nat.Prime, (1 : ℝ) / (p : ℝ)) - (1 / 10) * (r : ℝ) * Real.log (r : ℝ) + (Berr + 8000 * Csq)) := by apply Real.exp_le_exp.mpr; have hB := hBerr (r : ℝ) (by exact_mod_cast hr1); nlinarith
      _ = Real.exp (Berr + 8000 * Csq) * Real.exp (16 * (∑ p ∈ (Finset.Icc 1 (Nat.floor y)).filter Nat.Prime, (1 : ℝ) / (p : ℝ)) - (1 / 10) * (r : ℝ) * Real.log (r : ℝ)) := by rw [← Real.exp_add]; congr 1; ring
      _ = C0 * Real.exp (16 * (∑ p ∈ (Finset.Icc 1 (Nat.floor (z ^ (1 / (r : ℝ))))).filter Nat.Prime, (1 : ℝ) / (p : ℝ)) - (1 / 10) * (r : ℝ) * Real.log (r : ℝ)) := by simp only [C0, hydef]
  exact hfinal
private lemma rankin_smooth_count_le_u9x2k :
    ∃ C : ℝ, 0 < C ∧ ∀ N U : ℕ, 1 ≤ N → 2 ≤ U → (((Finset.Icc 1 N).filter (fun n => ∀ p : ℕ, p.Prime → p ∣ n → p ≤ U)).card : ℝ)
        ≤ C * (N : ℝ) ^ (1 / 3 : ℝ) * Real.exp (5 * (∑ p ∈ (Finset.Icc 1 U).filter Nat.Prime, ((p : ℝ) ^ (1 / 3 : ℝ))⁻¹)) := by
  refine ⟨1, by norm_num, fun N U hN hU => ?_⟩
  let Ns : ℕ := U + 1; let F : ℕ → ℝ := fun n => if n = 0 then 0 else ((n : ℝ) ^ (1 / 3 : ℝ))⁻¹; have hF1 : F 1 = 1 := by simp [F]
  have hFmul : ∀ {m n : ℕ}, Nat.Coprime m n → F (m * n) = F m * F n := by
    intro m n hcop
    by_cases hm : m = 0
    · subst m
      have hn : n = 1 := by simpa [Nat.Coprime] using hcop
      subst n; simp [F]
    · by_cases hn : n = 0
      · subst n
        have hm1 : m = 1 := by simpa [Nat.Coprime] using hcop
        subst m; simp [F]
      · have hmn : m * n ≠ 0 := mul_ne_zero hm hn
        have hmR : (m : ℝ) ≠ 0 := by exact_mod_cast hm
        have hnR : (n : ℝ) ≠ 0 := by exact_mod_cast hn
        simp only [F, hm, hn, hmn, ↓reduceIte]; rw [Nat.cast_mul, Real.mul_rpow (by positivity) (by positivity), mul_inv]
  have hFsum : ∀ {p : ℕ}, p.Prime → Summable (fun e : ℕ => ‖F (p ^ e)‖) := by
    intro p hp; have hp0 : p ≠ 0 := hp.ne_zero; have hp1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hp.one_lt
    let q : ℝ := ((p : ℝ) ^ (1 / 3 : ℝ))⁻¹; have hq0 : 0 ≤ q := by positivity
    have hq1 : q < 1 := by have hroot : 1 < (p : ℝ) ^ (1 / 3 : ℝ) := Real.one_lt_rpow hp1 (by norm_num); exact inv_lt_one_of_one_lt₀ hroot
    have hnorm : ‖q‖ < 1 := by rw [Real.norm_eq_abs, abs_of_nonneg hq0]; exact hq1
    have hterm : ∀ e : ℕ, F (p ^ e) = q ^ e := by
      intro e; have hpe : p ^ e ≠ 0 := pow_ne_zero e hp0; have hbase : ((p ^ e : ℕ) : ℝ) = (p : ℝ) ^ e := by push_cast; ring
      have hroot : ((p ^ e : ℕ) : ℝ) ^ (1 / 3 : ℝ) = ((p : ℝ) ^ (1 / 3 : ℝ)) ^ e := by rw [hbase, ← Real.rpow_natCast (p : ℝ) e, ← Real.rpow_mul (by positivity : (0 : ℝ) ≤ (p : ℝ))]; rw [show (e : ℝ) * (1 / 3 : ℝ) = (1 / 3 : ℝ) * e by ring]; rw [Real.rpow_mul (by positivity : (0 : ℝ) ≤ (p : ℝ)), Real.rpow_natCast]
      simp only [F, hpe, ↓reduceIte]; rw [hroot, inv_pow]
    have hnonneg : ∀ e : ℕ, 0 ≤ F (p ^ e) := by intro e; rw [hterm e]; positivity
    have hcongr : (fun e : ℕ => ‖F (p ^ e)‖) = fun e : ℕ => q ^ e := by funext e; rw [Real.norm_eq_abs, abs_of_nonneg (hnonneg e), hterm e]
    rw [hcongr]; exact summable_geometric_of_norm_lt_one hnorm
  have hEP := EulerProduct.summable_and_hasSum_smoothNumbers_prod_primesBelow_tsum
    (f := F) hF1 hFmul hFsum Ns
  have hTsum := hEP.2.tsum_eq; set S := (Finset.Icc 1 N).filter
    (fun n => ∀ p : ℕ, p.Prime → p ∣ n → p ≤ U) with hSdef
  have hSsub : ∀ n ∈ S, n ∈ Ns.smoothNumbers := by intro n hn; rw [Nat.mem_smoothNumbers']; intro p hp hpn; have hple := (Finset.mem_filter.mp hn).2 p hp hpn; have : Ns = U + 1 := rfl; omega
  have hFnonnegS : ∀ b : ℕ, b ∈ Ns.smoothNumbers → 0 ≤ F b := by intro b hb; have hb0 : b ≠ 0 := Nat.ne_zero_of_mem_smoothNumbers hb; simp only [F, hb0, ↓reduceIte]; positivity
  have hSboundF : ∑ b ∈ S, F b ≤ ∏ p ∈ Ns.primesBelow, ∑' e : ℕ, F (p ^ e) := by
    have hsumF : Summable (fun m : Ns.smoothNumbers => F m.1) := by
      refine hEP.1.congr ?_
      intro m; rw [Real.norm_eq_abs, abs_of_nonneg (hFnonnegS m.1 m.2)]
    have h1 := sum_subset_smooth_le_tsum_u9x2k Ns F hFnonnegS hsumF S hSsub
    rwa [hTsum] at h1
  have hNsprimes : Ns.primesBelow = (Finset.Icc 1 U).filter Nat.Prime := by change Nat.primesLE U = _; rw [Nat.primesLE_eq_filter_Icc_one]
  have hgeosum : ∀ p ∈ Ns.primesBelow, ∑' e : ℕ, F (p ^ e) ≤ Real.exp (5 * ((p : ℝ) ^ (1 / 3 : ℝ))⁻¹) := by
    intro p hp; have hpp : p.Prime := Nat.prime_of_mem_primesBelow hp; have hp1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hpp.one_lt
    have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hpp.two_le
    let q : ℝ := ((p : ℝ) ^ (1 / 3 : ℝ))⁻¹; have hq0 : 0 ≤ q := by positivity
    have hq1 : q < 1 := by have hroot : 1 < (p : ℝ) ^ (1 / 3 : ℝ) := Real.one_lt_rpow hp1 (by norm_num); exact inv_lt_one_of_one_lt₀ hroot
    have hq45 : q ≤ 4 / 5 := by
      have hbase : (2 : ℝ) ^ (1 / 3 : ℝ) ≤ (p : ℝ) ^ (1 / 3 : ℝ) := Real.rpow_le_rpow (by norm_num) hp2 (by norm_num); have hinv : q ≤ ((2 : ℝ) ^ (1 / 3 : ℝ))⁻¹ := inv_anti₀ (by positivity) hbase; have hroot2 : (5 / 4 : ℝ) ≤ (2 : ℝ) ^ (1 / 3 : ℝ) := by
        by_contra hnot; push Not at hnot; have hpoweq : ((2 : ℝ) ^ (1 / 3 : ℝ)) ^ (3 : ℕ) = 2 := by rw [← Real.rpow_natCast ((2 : ℝ) ^ (1 / 3 : ℝ)) 3, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]; norm_num
        have hpos : 0 ≤ (2 : ℝ) ^ (1 / 3 : ℝ) := Real.rpow_nonneg (by norm_num) _; have h34 : ((2 : ℝ) ^ (1 / 3 : ℝ)) ^ (3 : ℕ) ≤ ((5 / 4 : ℝ)) ^ (3 : ℕ) := pow_le_pow_left₀ hpos (le_of_lt hnot) 3; rw [hpoweq] at h34; norm_num at h34
      have hinv2 : ((2 : ℝ) ^ (1 / 3 : ℝ))⁻¹ ≤ 4 / 5 := by rw [inv_eq_one_div, div_le_iff₀ (Real.rpow_pos_of_pos (by norm_num) _)]; nlinarith [hroot2]
      exact hinv.trans hinv2
    have hterm : ∀ e : ℕ, F (p ^ e) = q ^ e := by
      intro e; have hpe : p ^ e ≠ 0 := pow_ne_zero e hpp.ne_zero; have hbase : ((p ^ e : ℕ) : ℝ) = (p : ℝ) ^ e := by push_cast; ring
      have hroot : ((p ^ e : ℕ) : ℝ) ^ (1 / 3 : ℝ) = ((p : ℝ) ^ (1 / 3 : ℝ)) ^ e := by rw [hbase, ← Real.rpow_natCast (p : ℝ) e, ← Real.rpow_mul (by positivity : (0 : ℝ) ≤ (p : ℝ))]; rw [show (e : ℝ) * (1 / 3 : ℝ) = (1 / 3 : ℝ) * e by ring]; rw [Real.rpow_mul (by positivity : (0 : ℝ) ≤ (p : ℝ)), Real.rpow_natCast]
      simp only [F, hpe, ↓reduceIte]; rw [hroot, inv_pow]
    have htsum_eq : ∑' e : ℕ, F (p ^ e) = (1 - q)⁻¹ := by
      have hcongr : (fun e : ℕ => F (p ^ e)) = fun e : ℕ => q ^ e := funext hterm; rw [hcongr]; have hnorm : ‖q‖ < 1 := by rw [Real.norm_eq_abs, abs_of_nonneg hq0]; exact hq1
      simpa using tsum_geometric_of_norm_lt_one hnorm
    rw [htsum_eq]; have hposden : 0 < 1 - q := by linarith
    have hlogbound : Real.log ((1 - q)⁻¹) ≤ 5 * q := by
      have h1 : Real.log ((1 - q)⁻¹) ≤ (1 - q)⁻¹ - 1 := Real.log_le_sub_one_of_pos (inv_pos.mpr hposden); have h2 : (1 - q)⁻¹ - 1 = q / (1 - q) := by field_simp; ring
      have h3 : q / (1 - q) ≤ 5 * q := by rw [div_le_iff₀ hposden]; nlinarith [hq0]
      linarith
    calc (1 - q)⁻¹ = Real.exp (Real.log ((1 - q)⁻¹)) := (Real.exp_log (inv_pos.mpr hposden)).symm
      _ ≤ Real.exp (5 * q) := Real.exp_le_exp.mpr hlogbound
  have hprod_bound : ∏ p ∈ Ns.primesBelow, ∑' e : ℕ, F (p ^ e) ≤ Real.exp (5 * (∑ p ∈ (Finset.Icc 1 U).filter Nat.Prime, ((p : ℝ) ^ (1 / 3 : ℝ))⁻¹)) := by
    have hnonneg_tsum : ∀ p ∈ Ns.primesBelow, 0 ≤ ∑' e : ℕ, F (p ^ e) := by intro p hp; apply tsum_nonneg; intro e; have hpp : p.Prime := Nat.prime_of_mem_primesBelow hp; have hpe : p ^ e ≠ 0 := pow_ne_zero e hpp.ne_zero; simp only [F, hpe, ↓reduceIte]; positivity
    calc ∏ p ∈ Ns.primesBelow, ∑' e : ℕ, F (p ^ e)
        ≤ ∏ p ∈ Ns.primesBelow, Real.exp (5 * ((p : ℝ) ^ (1 / 3 : ℝ))⁻¹) := Finset.prod_le_prod₀ hnonneg_tsum (fun p hp => hgeosum p hp)
      _ = Real.exp (∑ p ∈ Ns.primesBelow, 5 * ((p : ℝ) ^ (1 / 3 : ℝ))⁻¹) := by rw [Real.exp_sum]
      _ = Real.exp (5 * (∑ p ∈ Ns.primesBelow, ((p : ℝ) ^ (1 / 3 : ℝ))⁻¹)) := by congr 1; rw [Finset.mul_sum]
      _ = Real.exp (5 * (∑ p ∈ (Finset.Icc 1 U).filter Nat.Prime, ((p : ℝ) ^ (1 / 3 : ℝ))⁻¹)) := by rw [hNsprimes]
  have hS_bound : ∑ n ∈ S, F n ≤ Real.exp (5 * (∑ p ∈ (Finset.Icc 1 U).filter Nat.Prime, ((p : ℝ) ^ (1 / 3 : ℝ))⁻¹)) := hSboundF.trans hprod_bound; have hpoint : ∀ n ∈ S, (1 : ℝ) ≤ (N : ℝ) ^ (1 / 3 : ℝ) * F n := by
    intro n hn; have hmem := Finset.mem_filter.mp hn; have hIcc := Finset.mem_Icc.mp hmem.1; have hn1 : 0 < n := by omega
    have hnR : (0 : ℝ) < n := by exact_mod_cast hn1
    have hle : (1 : ℝ) ≤ (N : ℝ) / (n : ℝ) := by rw [le_div_iff₀ hnR]; simpa using (show (n : ℝ) ≤ (N : ℝ) by exact_mod_cast hIcc.2)
    have hroot : (1 : ℝ) ≤ ((N : ℝ) / (n : ℝ)) ^ (1 / 3 : ℝ) := Real.one_le_rpow hle (by norm_num); have hFval : F n = ((n : ℝ) ^ (1 / 3 : ℝ))⁻¹ := by simp [F, Nat.ne_of_gt hn1]
    have hdiv : ((N : ℝ) / (n : ℝ)) ^ (1 / 3 : ℝ) = (N : ℝ) ^ (1 / 3 : ℝ) * ((n : ℝ) ^ (1 / 3 : ℝ))⁻¹ := by rw [Real.div_rpow (by positivity) (by positivity), div_eq_mul_inv]
    rw [hFval, ← hdiv]; exact hroot
  have hcardeq : (((Finset.Icc 1 N).filter
      (fun n => ∀ p : ℕ, p.Prime → p ∣ n → p ≤ U)).card : ℝ) = ∑ n ∈ S, (1 : ℝ) := by
    rw [Finset.card_eq_sum_ones, Nat.cast_sum]; simp only [Nat.cast_one]; rw [hSdef]
  rw [hcardeq]
  calc ∑ n ∈ S, (1 : ℝ) ≤ ∑ n ∈ S, (N : ℝ) ^ (1 / 3 : ℝ) * F n := Finset.sum_le_sum hpoint
    _ = (N : ℝ) ^ (1 / 3 : ℝ) * ∑ n ∈ S, F n := by rw [Finset.mul_sum]
    _ ≤ (N : ℝ) ^ (1 / 3 : ℝ) * Real.exp (5 * (∑ p ∈ (Finset.Icc 1 U).filter Nat.Prime, ((p : ℝ) ^ (1 / 3 : ℝ))⁻¹)) := mul_le_mul_of_nonneg_left hS_bound (by positivity)
    _ = 1 * (N : ℝ) ^ (1 / 3 : ℝ) * Real.exp (5 * (∑ p ∈ (Finset.Icc 1 U).filter Nat.Prime, ((p : ℝ) ^ (1 / 3 : ℝ))⁻¹)) := by ring
private lemma eventually_log_le_mul_rpow_u9x2k {r c : ℝ} (hr : 0 < r) (hc : 0 < c) :
    ∀ᶠ X : ℝ in atTop, Real.log X ≤ c * X ^ r := by
  let T : ℝ := max 1 ((2 / (r * c)) ^ (2 / r)); have hTpos : (0 : ℝ) < T := lt_of_lt_of_le (by norm_num) (le_max_left _ _); have hTnat : (0 : ℕ) < Nat.ceil T := by have : 0 < Nat.ceil T := Nat.ceil_pos.mpr hTpos; exact this
  filter_upwards [eventually_ge_atTop (Nat.ceil T : ℝ)] with X hX
  have hTle : T ≤ (Nat.ceil T : ℝ) := Nat.le_ceil T; have hXT : T ≤ X := le_trans hTle hX; have hX1 : 1 ≤ X := le_trans (le_max_left _ _) hXT; have hXpos : 0 < X := by linarith
  have hXr1pos : 0 < X ^ (r / 2) := Real.rpow_pos_of_pos hXpos _; have hlogeq : Real.log X = (2 / r) * Real.log (X ^ (r / 2)) := by rw [Real.log_rpow hXpos]; field_simp
  have hlogle : Real.log (X ^ (r / 2)) ≤ X ^ (r / 2) := by have hpos : 0 < X ^ (r / 2) := hXr1pos; have h1 := Real.log_le_sub_one_of_pos hpos; have h2 : 1 ≤ X ^ (r / 2) := Real.one_le_rpow hX1 (by positivity); linarith
  have hlog_le : Real.log X ≤ (2 / r) * X ^ (r / 2) := by rw [hlogeq]; exact mul_le_mul_of_nonneg_left hlogle (by positivity)
  have hXhalf_ge : 2 / (r * c) ≤ X ^ (r / 2) := by
    have h1 : (2 / (r * c)) ^ (2 / r) ≤ X := le_trans (le_max_right _ _) hXT; have h2 := Real.rpow_le_rpow (by positivity) h1 (by positivity : (0 : ℝ) ≤ r / 2); have h3 : ((2 / (r * c)) ^ (2 / r)) ^ (r / 2) = 2 / (r * c) := by
      rw [← Real.rpow_mul (by positivity : (0 : ℝ) ≤ 2 / (r * c))]; have h4 : (2 / r) * (r / 2) = 1 := by field_simp
      rw [h4, Real.rpow_one]
    rwa [h3] at h2
  have hgoal : (2 / r) * X ^ (r / 2) ≤ c * X ^ r := by
    have hXpow : X ^ r = X ^ (r / 2) * X ^ (r / 2) := by
      calc X ^ r = X ^ (r / 2 + r / 2) := by congr 1; ring
        _ = X ^ (r / 2) * X ^ (r / 2) := Real.rpow_add hXpos _ _
    rw [hXpow]; have hcross : (2 / r) ≤ c * X ^ (r / 2) := by rw [div_le_iff₀ hr]; have h := (div_le_iff₀ (by positivity : (0 : ℝ) < r * c)).mp hXhalf_ge; nlinarith [h]
    calc (2 / r) * X ^ (r / 2) ≤ (c * X ^ (r / 2)) * X ^ (r / 2) := mul_le_mul_of_nonneg_right hcross hXr1pos.le
      _ = c * (X ^ (r / 2) * X ^ (r / 2)) := by ring
  exact hlog_le.trans hgoal
private lemma eventually_log_pow_le_u9x2k (k : ℕ) {e : ℝ} (he : 0 < e) :
    ∀ᶠ X : ℝ in atTop, (Real.log X) ^ k ≤ X ^ e := by
  by_cases hk : k = 0
  · subst k
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with X hX
    simp only [pow_zero]; exact Real.one_le_rpow hX he.le
  · have hkpos : 0 < k := Nat.pos_of_ne_zero hk
    have hkR : (0 : ℝ) < k := by exact_mod_cast hkpos
    let r : ℝ := e / ((k : ℝ) + 1); have hr : 0 < r := by positivity
    have hlog := eventually_log_le_mul_rpow_u9x2k hr (by norm_num : (0 : ℝ) < 1)
    filter_upwards [hlog, eventually_ge_atTop (1 : ℝ)] with X hX hX1
    have hlog0 : 0 ≤ Real.log X := Real.log_nonneg hX1; have hX' : Real.log X ≤ X ^ r := by simpa using hX
    have hpow1 : (Real.log X) ^ k ≤ (X ^ r) ^ k := pow_le_pow_left₀ hlog0 hX' k; have hpow2 : (X ^ r) ^ k = X ^ (r * k) := by rw [← Real.rpow_natCast (X ^ r) k, ← Real.rpow_mul (by linarith : (0 : ℝ) ≤ X)]
    have hexp : r * (k : ℝ) ≤ e := by
      simp only [r]; have hk1 : (0 : ℝ) < (k : ℝ) + 1 := by positivity
      rw [div_mul_eq_mul_div, div_le_iff₀ hk1]; nlinarith [hkR, he]
    have hpow3 : X ^ (r * k) ≤ X ^ e := Real.rpow_le_rpow_of_exponent_le (show (1 : ℝ) ≤ X by linarith) hexp; exact (hpow1.trans_eq hpow2).trans hpow3
private lemma sum_f_div_le_u9x2k (M : ℕ) :
    (∑ n ∈ Finset.Icc 1 M, ((n.divisors.card : ℝ)) ^ 4 / (n : ℝ)) ≤ (1 + Real.log M) ^ 16 := divisor_harmonic_log_bound_u9x2k M
private lemma sum_f_Icc_le_u9x2k (M : ℕ) :
    (∑ n ∈ Finset.Icc 1 M, ((n.divisors.card : ℝ)) ^ 4) ≤ (M : ℝ) * (1 + Real.log M) ^ 16 := by
  have hM0 : (0 : ℝ) ≤ (M : ℝ) := Nat.cast_nonneg M
  calc ∑ n ∈ Finset.Icc 1 M, ((n.divisors.card : ℝ)) ^ 4
      = ∑ n ∈ Finset.Icc 1 M, (n : ℝ) * (((n.divisors.card : ℝ)) ^ 4 / (n : ℝ)) := by
        apply Finset.sum_congr rfl; intro n hn; have hn1 : (1 : ℕ) ≤ n := (Finset.mem_Icc.mp hn).1; have hnR : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
        field_simp
    _ ≤ ∑ n ∈ Finset.Icc 1 M, (M : ℝ) * (((n.divisors.card : ℝ)) ^ 4 / (n : ℝ)) := by apply Finset.sum_le_sum; intro n hn; apply mul_le_mul_of_nonneg_right _ (by positivity); exact_mod_cast (Finset.mem_Icc.mp hn).2
    _ = (M : ℝ) * (∑ n ∈ Finset.Icc 1 M, ((n.divisors.card : ℝ)) ^ 4 / (n : ℝ)) := by rw [Finset.mul_sum]
    _ ≤ (M : ℝ) * (1 + Real.log M) ^ 16 := mul_le_mul_of_nonneg_left (sum_f_div_le_u9x2k M) hM0
private lemma sum_inv_sq_tail_le_u9x2k (M N : ℕ) (hM : 1 ≤ M) :
    ∑ n ∈ Finset.Icc (M + 1) N, ((n : ℝ) ^ 2)⁻¹ ≤ 1 / (M : ℝ) := by
  have hMpos : (0 : ℝ) < M := by exact_mod_cast (by omega : 0 < M)
  have hterm : ∀ n ∈ Finset.Icc (M + 1) N, ((n : ℝ) ^ 2)⁻¹ ≤ ((n : ℝ) - 1)⁻¹ - (n : ℝ)⁻¹ := by
    intro n hn; have hn1 : M + 1 ≤ n := (Finset.mem_Icc.mp hn).1; have hnR : (2 : ℝ) ≤ n := by
      have : 2 ≤ M + 1 := by omega
      exact_mod_cast (le_trans this hn1)
    have hnm1 : (0 : ℝ) < (n : ℝ) - 1 := by linarith
    have hnpos : (0 : ℝ) < (n : ℝ) := by linarith
    have h1 : ((n : ℝ) - 1)⁻¹ - (n : ℝ)⁻¹ = 1 / ((n : ℝ) * ((n : ℝ) - 1)) := by rw [inv_eq_one_div, inv_eq_one_div, div_sub_div _ _ hnm1.ne' hnpos.ne']; field_simp; ring
    rw [h1, show ((n : ℝ) ^ 2)⁻¹ = 1 / (n : ℝ) ^ 2 by rw [inv_eq_one_div]]; apply one_div_le_one_div_of_le (by positivity); nlinarith
  calc ∑ n ∈ Finset.Icc (M + 1) N, ((n : ℝ) ^ 2)⁻¹
      ≤ ∑ n ∈ Finset.Icc (M + 1) N, (((n : ℝ) - 1)⁻¹ - (n : ℝ)⁻¹) := Finset.sum_le_sum hterm
    _ ≤ ((M : ℝ))⁻¹ := by
      by_cases hMN : N < M + 1
      · have hIcc : Finset.Icc (M + 1) N = ∅ := by
          apply Finset.eq_empty_iff_forall_notMem.mpr; intro n hn; simp only [Finset.mem_Icc] at hn; omega
        rw [hIcc]; simp only [Finset.sum_empty]; have hpos : (0 : ℝ) < (M : ℝ) := hMpos; positivity
      · push Not at hMN
        have htele : ∀ K : ℕ, M ≤ K → ∑ n ∈ Finset.Icc (M + 1) K, (((n : ℝ) - 1)⁻¹ - (n : ℝ)⁻¹) = ((M : ℝ))⁻¹ - (K : ℝ)⁻¹ := by
          intro K hK; induction K, hK using Nat.le_induction with
          | base => simp
          | succ K hK ih => rw [Finset.sum_Icc_succ_top (by omega), ih]; push_cast; rw [show ((K : ℝ) + 1 - 1) = (K : ℝ) by ring]; ring
        rw [htele N (by omega)]; have hN0 : 0 ≤ (N : ℝ)⁻¹ := by positivity
        linarith
    _ = 1 / (M : ℝ) := by rw [inv_eq_one_div]
private lemma card_dvd_window_le_u9x2k (x y b : ℕ) (hyx : y ≤ x) (hb : 0 < b) :
    (((Finset.Ioc (x - y) x).filter (fun n => b ∣ n)).card : ℝ) ≤ (y : ℝ) / (b : ℝ) + 1 := by
  have h := abs_multiples_sub_div_le_one_u9x2k (x - y) x b (by omega) hb; rw [show x - (x - y) = y by omega] at h; rw [card_multiples_Ioc_u9x2k (x - y) x b (by omega) hb]; rw [abs_le] at h; linarith [h.2]
private lemma mem_Ioc_div_iff_mul_mem_Ioc_u9x2k {x y b d : ℕ} (hb : 0 < b) :
    ((x - y) / b < d ∧ d ≤ x / b) ↔ (x - y < b * d ∧ b * d ≤ x) := by
  constructor
  · rintro ⟨h1, h2⟩
    have h1' : x - y < d * b := (Nat.div_lt_iff_lt_mul hb).mp h1; have h2' : d * b ≤ x := (Nat.le_div_iff_mul_le hb).mp h2; exact ⟨by simpa [mul_comm] using h1', by simpa [mul_comm] using h2'⟩
  · rintro ⟨h1, h2⟩
    exact ⟨(Nat.div_lt_iff_lt_mul hb).mpr (by simpa [mul_comm] using h1), (Nat.le_div_iff_mul_le hb).mpr (by simpa [mul_comm] using h2)⟩
private lemma rankin_weight_sum_le_u9x2k (A : ℝ) (hA : 0 ≤ A) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ R : ℕ, ∑ r ∈ Finset.Icc 2 R, A ^ r * ((r : ℝ) + 1) * Real.exp (-(1 / 10) * (r : ℝ) * Real.log r)
        ≤ C := by
  classical
  by_cases hA0 : A = 0
  · refine ⟨0, le_rfl, fun R => ?_⟩
    have hzero : ∀ r ∈ Finset.Icc 2 R, A ^ r * ((r : ℝ) + 1) * Real.exp (-(1 / 10) * (r : ℝ) * Real.log r) = 0 := by intro r hr; have hr2 : 2 ≤ r := (Finset.mem_Icc.mp hr).1; rw [hA0]; have : (0 : ℝ) ^ r = 0 := zero_pow (by omega); rw [this, zero_mul, zero_mul]
    rw [Finset.sum_eq_zero hzero]
  · have hApos : 0 < A := lt_of_le_of_ne hA (Ne.symm hA0)
    let R0 : ℕ := Nat.ceil (Real.exp (10 * (Real.log A + 10))) + 2; have hR0pos : 0 < R0 := by omega
    let M : ℝ := (A + 1) ^ R0 * ((R0 : ℝ) + 1); have hM0 : 0 ≤ M := by positivity
    refine ⟨(R0 : ℝ) * M + 2, by positivity, fun R => ?_⟩
    let f : ℕ → ℝ := fun r => A ^ r * ((r : ℝ) + 1) * Real.exp (-(1 / 10) * (r : ℝ) * Real.log r); have hsplit : ∑ r ∈ Finset.Icc 2 R, f r = ∑ r ∈ (Finset.Icc 2 R).filter (fun r => r < R0), f r + ∑ r ∈ (Finset.Icc 2 R).filter (fun r => ¬ r < R0), f r := by rw [Finset.sum_filter_add_sum_filter_not]
    have hinit : ∑ r ∈ (Finset.Icc 2 R).filter (fun r => r < R0), f r ≤ (R0 : ℝ) * M := by
      have hle : ∀ r ∈ (Finset.Icc 2 R).filter (fun r => r < R0), f r ≤ M := by
        intro r hr; have hrmem := Finset.mem_filter.mp hr; have hr2 : 2 ≤ r := (Finset.mem_Icc.mp hrmem.1).1; have hrR0 : r < R0 := hrmem.2; have hrle : r ≤ R0 := le_of_lt hrR0; have hAr : A ^ r ≤ (A + 1) ^ R0 := by
          calc A ^ r ≤ (A + 1) ^ r := pow_le_pow_left₀ hA (by linarith) r
            _ ≤ (A + 1) ^ R0 := pow_le_pow_right₀ (by linarith) hrle
        have hlin : (r : ℝ) + 1 ≤ (R0 : ℝ) + 1 := by have : r ≤ R0 := le_of_lt hrR0; exact_mod_cast (by omega : r + 1 ≤ R0 + 1)
        have hlogr : 0 ≤ Real.log r := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ r)); have hexp : Real.exp (-(1 / 10) * (r : ℝ) * Real.log r) ≤ 1 := by apply Real.exp_le_one_iff.mpr; nlinarith [hlogr, (show (0 : ℝ) ≤ (r : ℝ) by positivity)]
        have hcmp : f r ≤ (A + 1) ^ R0 * ((R0 : ℝ) + 1) * 1 := by unfold f; apply mul_le_mul (mul_le_mul hAr hlin (by positivity) (by positivity)) hexp (by positivity) (by positivity)
        simpa [M, mul_one] using hcmp
      calc ∑ r ∈ (Finset.Icc 2 R).filter (fun r => r < R0), f r
          ≤ ∑ r ∈ (Finset.Icc 2 R).filter (fun r => r < R0), M := Finset.sum_le_sum hle
        _ = (((Finset.Icc 2 R).filter (fun r => r < R0)).card : ℝ) * M := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (R0 : ℝ) * M := by
            apply mul_le_mul_of_nonneg_right _ hM0; have hsub : (Finset.Icc 2 R).filter (fun r => r < R0) ⊆ Finset.range R0 := by intro r hr; simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_range] at hr ⊢; omega
            have hcard : ((Finset.Icc 2 R).filter (fun r => r < R0)).card ≤ R0 := (Finset.card_le_card hsub).trans (by simp); exact_mod_cast hcard
    have hgeo : ∀ n : ℕ, ∑ r ∈ Finset.range n, ((1 : ℝ) / 2) ^ r ≤ 2 := by
      intro n; rw [geom_sum_eq (by norm_num : (1 : ℝ) / 2 ≠ 1)]; have hpow0 : 0 ≤ ((1 : ℝ) / 2) ^ n := by positivity
      have heq : (((1 : ℝ) / 2) ^ n - 1) / ((1 : ℝ) / 2 - 1) = 2 - 2 * ((1 : ℝ) / 2) ^ n := by field_simp; ring
      rw [heq]; linarith
    have htail : ∑ r ∈ (Finset.Icc 2 R).filter (fun r => ¬ r < R0), f r ≤ ∑ r ∈ Finset.range (R + 1), ((1 : ℝ) / 2) ^ r := by
      have hle : ∀ r ∈ (Finset.Icc 2 R).filter (fun r => ¬ r < R0), f r ≤ ((1 : ℝ) / 2) ^ r := by
        intro r hr; have hrmem := Finset.mem_filter.mp hr; have hrI := Finset.mem_Icc.mp hrmem.1; have hr2 : 2 ≤ r := hrI.1; have hrR0 : R0 ≤ r := by have := hrmem.2; omega
        have hceil : Real.exp (10 * (Real.log A + 10)) ≤ (R0 : ℝ) := by
          have h1 := Nat.le_ceil (Real.exp (10 * (Real.log A + 10))); have h2 : (Nat.ceil (Real.exp (10 * (Real.log A + 10))) : ℝ) ≤ (R0 : ℝ) := by
            have : (Nat.ceil (Real.exp (10 * (Real.log A + 10))) : ℕ) ≤ R0 := by omega
            exact_mod_cast this
          exact h1.trans h2
        have hrexp : Real.exp (10 * (Real.log A + 10)) ≤ (r : ℝ) := hceil.trans (by exact_mod_cast hrR0); have hlogr : 10 * (Real.log A + 10) ≤ Real.log r := by
          have hpos : 0 < Real.exp (10 * (Real.log A + 10)) := Real.exp_pos _
          calc 10 * (Real.log A + 10) = Real.log (Real.exp (10 * (Real.log A + 10))) := by
                rw [Real.log_exp]
            _ ≤ Real.log r := Real.log_le_log hpos hrexp
        have hAr : A ^ r = Real.exp ((r : ℝ) * Real.log A) := by rw [← Real.exp_log (pow_pos hApos r), Real.log_pow]
        have hexp_le : A ^ r * Real.exp (-(1 / 10) * (r : ℝ) * Real.log r) ≤ Real.exp (-10 * (r : ℝ)) := by
          rw [hAr, ← Real.exp_add]; apply Real.exp_le_exp.mpr; have hrpos : (0 : ℝ) < r := by exact_mod_cast (by omega : 0 < r)
          nlinarith [hlogr]
        have hlin : (r : ℝ) + 1 ≤ (2 : ℝ) ^ r := by
          have hnat : ∀ r : ℕ, r + 1 ≤ 2 ^ r := by
            intro r; induction r with
            | zero => norm_num
            | succ r ih =>
              calc r + 2 ≤ 2 * (r + 1) := by omega
                _ ≤ 2 * 2 ^ r := by nlinarith [show (0 : ℕ) ≤ r by omega]
                _ = 2 ^ (r + 1) := by ring
          exact_mod_cast hnat r
        have hexp10' : Real.exp (-10 * (r : ℝ)) ≤ ((1 : ℝ) / 4) ^ r := by
          have h4 : (4 : ℝ) ≤ Real.exp 10 := by have h := Real.add_one_le_exp (10 : ℝ); linarith
          have hneg : Real.exp (-10) ≤ 1 / 4 := by rw [Real.exp_neg]; have h1 : (Real.exp 10)⁻¹ ≤ (4 : ℝ)⁻¹ := inv_anti₀ (by norm_num : (0 : ℝ) < 4) h4; simpa using h1
          have harg : -10 * (r : ℝ) = (r : ℝ) * (-10) := by ring
          calc Real.exp (-10 * (r : ℝ)) = Real.exp ((r : ℝ) * (-10)) := by rw [harg]
            _ = (Real.exp (-10)) ^ r := Real.exp_nat_mul (-10) r
            _ ≤ (1 / 4) ^ r := pow_le_pow_left₀ (by positivity) hneg r
        have hprod_le : A ^ r * Real.exp (-(1 / 10) * (r : ℝ) * Real.log r) * ((r : ℝ) + 1) ≤ ((1 : ℝ) / 4) ^ r * (2 : ℝ) ^ r := by have h1 : A ^ r * Real.exp (-(1 / 10) * (r : ℝ) * Real.log r) ≤ ((1 : ℝ) / 4) ^ r := hexp_le.trans hexp10'; have h2 : (r : ℝ) + 1 ≤ (2 : ℝ) ^ r := hlin; have hmul := mul_le_mul h1 h2 (by positivity) (by positivity); simpa [mul_comm, mul_left_comm, mul_assoc] using hmul
        calc f r = A ^ r * ((r : ℝ) + 1) * Real.exp (-(1 / 10) * (r : ℝ) * Real.log r) := rfl
          _ = A ^ r * Real.exp (-(1 / 10) * (r : ℝ) * Real.log r) * ((r : ℝ) + 1) := by ring
          _ ≤ ((1 : ℝ) / 4) ^ r * (2 : ℝ) ^ r := hprod_le
          _ = ((1 : ℝ) / 2) ^ r := by rw [← mul_pow]; norm_num
      calc ∑ r ∈ (Finset.Icc 2 R).filter (fun r => ¬ r < R0), f r
          ≤ ∑ r ∈ (Finset.Icc 2 R).filter (fun r => ¬ r < R0), ((1 : ℝ) / 2) ^ r := Finset.sum_le_sum hle
        _ ≤ ∑ r ∈ Finset.range (R + 1), ((1 : ℝ) / 2) ^ r := by
            apply Finset.sum_le_sum_of_subset_of_nonneg
            · intro r hr; simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_range] at hr ⊢; have hR := hr.1.2; omega
            · intro r hr _; exact pow_nonneg (by norm_num) _
    calc ∑ r ∈ Finset.Icc 2 R, f r
        = ∑ r ∈ (Finset.Icc 2 R).filter (fun r => r < R0), f r + ∑ r ∈ (Finset.Icc 2 R).filter (fun r => ¬ r < R0), f r := hsplit
      _ ≤ (R0 : ℝ) * M + 2 := by have h1 := hinit; have h2 := htail.trans (hgeo (R + 1)); linarith
private lemma classI_bound_u9x2k
    (x y : ℕ) (z sqz : ℝ) (B D : ℕ → ℕ) (S : Finset ℕ)
    (hyx : y ≤ x)
    (hsqzdef : sqz = z ^ (1 / 2 : ℝ))
    (hz1 : 1 ≤ z) (hsqz2 : 2 ≤ sqz)
    (hlogz1 : 1 ≤ Real.log z)
    (hlogzle : Real.log z ≤ Real.log x)
    (hlogx : Real.log x ≤ 200 * Real.log z)
    (hS : ∀ n ∈ S, n ∈ Finset.Ioc (x - y) x)
    (hb1 : ∀ n ∈ S, 1 ≤ B n)
    (hbz : ∀ n ∈ S, (B n : ℝ) ≤ z)
    (hbd : ∀ n ∈ S, B n * D n = n)
    (hcop : ∀ n ∈ S, Nat.Coprime (B n) (D n))
    (hq : ∀ n ∈ S, (Nat.minFac (D n) : ℝ) > sqz)
    (hD2 : ∀ n ∈ S, 2 ≤ D n)
    (hcut : z ^ (3 / 2 : ℝ) * (1 + Real.log z) ^ 19 ≤ (y : ℝ)) :
    ∑ n ∈ S, ((n.divisors.card : ℝ)) ^ 4
      ≤ ((16 : ℝ) ^ 400 * (2 : ℝ) ^ 21) * (y : ℝ) * (Real.log x) ^ 16 := by
  classical
  have hzpos : 0 < z := by linarith
  have hsqzpos : 0 < sqz := by rw [hsqzdef]; exact Real.rpow_pos_of_pos hzpos _
  have hsqzlog : Real.log sqz = Real.log z / 2 := by rw [hsqzdef, Real.log_rpow hzpos]; norm_num; ring
  have hsqzge1 : 1 ≤ sqz := by linarith
  have hlogsqz1 : (1 : ℝ) / 2 ≤ Real.log sqz := by rw [hsqzlog]; linarith
  have hfD : ∀ n ∈ S, ((D n).divisors.card : ℝ) ^ 4 ≤ (16 : ℝ) ^ 400 := by
    intro n hn; have hqgt : sqz < (Nat.minFac (D n) : ℝ) := hq n hn; have hD2n : 2 ≤ D n := hD2 n hn; have hb1n : 1 ≤ B n := hb1 n hn; have hqprime : (Nat.minFac (D n)).Prime := Nat.minFac_prime (by have := hD2n; omega); have hq2 : 2 ≤ Nat.minFac (D n) := hqprime.two_le; have hDne : D n ≠ 0 := by omega
    have hDpos : 0 < D n := by omega
    have hDle : D n ≤ x := by have hmem := Finset.mem_Ioc.mp (hS n hn); have : D n ≤ B n * D n := Nat.le_mul_of_pos_left _ (by omega); rw [hbd n hn] at this; omega
    have hxD : (D n : ℝ) ≤ (x : ℝ) := by exact_mod_cast hDle
    have hxle : (x : ℝ) ≤ z ^ 200 := by
      have hxpos : 0 < (x : ℝ) := by
        have := Finset.mem_Ioc.mp (hS n hn); have hxn : n ≤ x := this.2; have hn1 : 1 ≤ n := by have h0 : 0 ≤ x - y := Nat.zero_le _; omega
        have : 1 ≤ x := le_trans hn1 hxn; exact_mod_cast (by omega : 0 < x)
      rw [← Real.log_le_log_iff hxpos (by positivity)]; rw [Real.log_pow]
      calc Real.log (x : ℝ) ≤ 200 * Real.log z := hlogx
        _ = 200 * Real.log z := rfl
    have hq60 : (D n : ℝ) < ((Nat.minFac (D n) : ℝ)) ^ 400 := by
      have hsqzpow : (sqz : ℝ) ^ 400 = z ^ 200 := by rw [hsqzdef, ← Real.rpow_natCast (z ^ (1 / 2 : ℝ)) 400, ← Real.rpow_mul hzpos.le, ← Real.rpow_natCast z 200]; congr 1; norm_num
      have h1 : sqz ^ 400 < ((Nat.minFac (D n) : ℝ)) ^ 400 := pow_lt_pow_left₀ hqgt hsqzpos.le (by norm_num)
      calc (D n : ℝ) ≤ z ^ 200 := hxD.trans hxle
        _ = sqz ^ 400 := hsqzpow.symm
        _ < ((Nat.minFac (D n) : ℝ)) ^ 400 := h1
    have hall : ∀ p : ℕ, p.Prime → p ∣ D n → Nat.minFac (D n) ≤ p := by intro p hp hpd; exact Nat.minFac_le_of_dvd hp.two_le hpd
    have hpowlen := factorlist_prod_ge_pow_u9x2k hq2 hDne hall; have hlenlt : (D n).primeFactorsList.length < 400 := by
      have hq1 : 1 < Nat.minFac (D n) := by omega
      by_contra hnot; have hge : 400 ≤ (D n).primeFactorsList.length := by omega
      have hqpowle : ((Nat.minFac (D n) : ℝ)) ^ 400 ≤ ((Nat.minFac (D n) : ℝ)) ^ (D n).primeFactorsList.length := by
        have hbase : (1 : ℝ) ≤ (Nat.minFac (D n) : ℝ) := by exact_mod_cast (by omega : 1 ≤ Nat.minFac (D n))
        exact pow_le_pow_right₀ hbase hge
      have hcast : ((Nat.minFac (D n) : ℝ)) ^ (D n).primeFactorsList.length ≤ (D n : ℝ) := by exact_mod_cast hpowlen
      linarith
    calc ((D n).divisors.card : ℝ) ^ 4 ≤ (16 : ℝ) ^ (D n).primeFactorsList.length := card_divisors_four_le_sixteen_pow_length_u9x2k (D n)
      _ ≤ (16 : ℝ) ^ 400 := pow_le_pow_right₀ (by norm_num) (by omega)
  have hfn : ∀ n ∈ S, ((n.divisors.card : ℝ)) ^ 4 ≤ (((B n).divisors.card : ℝ)) ^ 4 * (16 : ℝ) ^ 400 := by
    intro n hn
    calc ((n.divisors.card : ℝ)) ^ 4 = (((B n * D n).divisors.card : ℝ)) ^ 4 := by rw [hbd n hn]
      _ = (((B n).divisors.card : ℝ)) ^ 4 * (((D n).divisors.card : ℝ)) ^ 4 := dvd_card_four_mul_u9x2k (hcop n hn)
      _ ≤ (((B n).divisors.card : ℝ)) ^ 4 * (16 : ℝ) ^ 400 := by
          have hB0 : 0 ≤ (((B n).divisors.card : ℝ)) ^ 4 := by positivity
          exact mul_le_mul_of_nonneg_left (hfD n hn) hB0
  let Tfun : ℕ → Finset ℕ := fun b =>
    (Finset.Ioc ((x - y) / b) (x / b)).filter
      (fun d => ∀ p : ℕ, p.Prime → (p : ℝ) ≤ sqz → ¬ p ∣ d)
  let T : Finset (Σ _ : ℕ, ℕ) := Finset.sigma (Finset.Icc 1 (Nat.floor z)) Tfun; let e : ℕ → (Σ _ : ℕ, ℕ) := fun n => ⟨B n, D n⟩; have hmap : Set.MapsTo e (S : Set ℕ) (T : Finset (Σ _ : ℕ, ℕ)) := by
    intro n hn; have hb1n := hb1 n hn; have hbzR : (B n : ℝ) ≤ z := hbz n hn; have hbfloor : B n ≤ Nat.floor z := Nat.le_floor hbzR; have hmem := Finset.mem_Ioc.mp (hS n hn); have hbdn := hbd n hn; have hbdIoc : x - y < B n * D n ∧ B n * D n ≤ x := by
      constructor
      · rw [hbdn]; exact hmem.1
      · rw [hbdn]; exact hmem.2
    have hBpos : 0 < B n := by have := hb1 n hn; omega
    have hwin := (mem_Ioc_div_iff_mul_mem_Ioc_u9x2k (x := x) (y := y) (b := B n)
      (d := D n) hBpos).mpr hbdIoc
    refine Finset.mem_sigma.mpr ⟨?_, ?_⟩
    · exact Finset.mem_Icc.mpr ⟨hb1n, hbfloor⟩
    · refine Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr hwin, ?_⟩
      intro p hp hpsqz hpd; have hle : Nat.minFac (D n) ≤ p := Nat.minFac_le_of_dvd hp.two_le hpd; have hleR : (Nat.minFac (D n) : ℝ) ≤ (p : ℝ) := by exact_mod_cast hle
      linarith [hq n hn]
  have hmapimg : Finset.image e S ⊆ T := by intro q hq; obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp hq; exact hmap hn
  have hinj : Set.InjOn e (S : Set ℕ) := by
    intro n1 hn1 n2 hn2 heq; have hB : B n1 = B n2 := congrArg Sigma.fst heq; have hD : D n1 = D n2 := congrArg Sigma.snd heq
    calc n1 = B n1 * D n1 := (hbd n1 hn1).symm
      _ = B n2 * D n2 := by rw [hB, hD]
      _ = n2 := hbd n2 hn2
  let g : (Σ _ : ℕ, ℕ) → ℝ := fun q => (((q.1).divisors.card : ℝ)) ^ 4 * (16 : ℝ) ^ 400; have hsum1 : ∑ n ∈ S, ((n.divisors.card : ℝ)) ^ 4 ≤ ∑ q ∈ T, g q := by
    apply Finset.sum_le_sum_of_injOn e hinj hmapimg
    · intro n hn; exact hfn n hn
    · intro q hq _; positivity
  have hsigma : ∑ q ∈ T, g q = ∑ b ∈ Finset.Icc 1 (Nat.floor z), (((b.divisors.card : ℝ)) ^ 4 * (16 : ℝ) ^ 400 * (((Tfun b).card : ℕ) : ℝ)) := by
    dsimp only [T, g]; rw [Finset.sum_sigma]; apply Finset.sum_congr rfl; intro b hb; have hconst : ∀ s ∈ Tfun b, g (Sigma.mk b s) = ((b.divisors.card : ℝ)) ^ 4 * (16 : ℝ) ^ 400 := by intro s hs; dsimp only [g]
    calc ∑ x ∈ Tfun b, g (Sigma.mk b x) = ∑ x ∈ Tfun b, ((b.divisors.card : ℝ)) ^ 4 * (16 : ℝ) ^ 400 := Finset.sum_congr rfl (by intro s hs; exact hconst s hs)
      _ = ((b.divisors.card : ℝ)) ^ 4 * (16 : ℝ) ^ 400 * ((Tfun b).card : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul]; ring
  have hbound : ∑ b ∈ Finset.Icc 1 (Nat.floor z), (((b.divisors.card : ℝ)) ^ 4 * (16 : ℝ) ^ 400 * (((Tfun b).card : ℕ) : ℝ)) ≤ ∑ b ∈ Finset.Icc 1 (Nat.floor z), (((b.divisors.card : ℝ)) ^ 4 * (16 : ℝ) ^ 400 * (2 * ((y : ℝ) / (b : ℝ) + 1) / Real.log sqz + sqz * (1 + Real.log sqz) ^ 3)) := by
    apply Finset.sum_le_sum; intro b hb; have hb1b : 1 ≤ b := (Finset.mem_Icc.mp hb).1; have hbpos : 0 < b := by omega
    have hbR : (0 : ℝ) < b := by exact_mod_cast hbpos
    have hAB : (x - y) / b ≤ x / b := Nat.div_le_div_right (Nat.sub_le x y); have hroug := rough_count_le_u9x2k ((x - y) / b) (x / b) hAB hsqz2; have hcardeq : (((Finset.Ioc ((x - y) / b) (x / b)).card : ℕ) : ℝ) = (((x / b) - ((x - y) / b) : ℕ) : ℝ) := by simp
    have hleT : ((Tfun b).card : ℝ) ≤ 2 * ((((x / b) - ((x - y) / b) : ℕ)) : ℝ) / Real.log sqz + sqz * (1 + Real.log sqz) ^ 3 := by simpa only [Tfun] using hroug
    have hdiff : ((((x / b) - ((x - y) / b) : ℕ)) : ℝ) ≤ (y : ℝ) / (b : ℝ) + 1 := by
      have hmult := card_dvd_window_le_u9x2k x y b hyx hbpos; have hcardmul : (((Finset.Ioc (x - y) x).filter (fun n => b ∣ n)).card : ℝ) = (((x / b) - ((x - y) / b) : ℕ) : ℝ) := by rw [card_multiples_Ioc_u9x2k (x - y) x b (by omega) hbpos]
      rwa [← hcardmul]
    have hlogpos : 0 < Real.log sqz := by linarith
    have hle2 : 2 * ((((x / b) - ((x - y) / b) : ℕ)) : ℝ) / Real.log sqz ≤ 2 * ((y : ℝ) / (b : ℝ) + 1) / Real.log sqz := by apply div_le_div_of_nonneg_right _ hlogpos.le; linarith
    have hcardle : ((Tfun b).card : ℝ) ≤ 2 * ((y : ℝ) / (b : ℝ) + 1) / Real.log sqz + sqz * (1 + Real.log sqz) ^ 3 := by linarith
    apply mul_le_mul_of_nonneg_left hcardle; positivity
  set Zf : ℕ := Nat.floor z with hZfdef; have hZf_pos : 1 ≤ Zf := Nat.one_le_iff_ne_zero.mpr (by
    intro h0; have hz0 : z < 1 := by have := Nat.floor_eq_zero.mp h0; exact this
    linarith)
  have hZf_le : (Zf : ℝ) ≤ z := Nat.floor_le hzpos.le; have hlogZ : Real.log Zf ≤ Real.log z := Real.log_le_log (by exact_mod_cast hZf_pos) hZf_le; have hsumdiv := sum_f_div_le_u9x2k Zf; have hsumI := sum_f_Icc_le_u9x2k Zf; have hdivbound : ∑ b ∈ Finset.Icc 1 Zf, ((b.divisors.card : ℝ)) ^ 4 / (b : ℝ) ≤ (1 + Real.log z) ^ 16 := by
    refine hsumdiv.trans ?_
    have h1 : 0 ≤ 1 + Real.log Zf := by have : 0 ≤ Real.log Zf := Real.log_nonneg (by exact_mod_cast hZf_pos); linarith
    exact pow_le_pow_left₀ h1 (by linarith [hlogZ]) 16
  have hsumIbound : ∑ b ∈ Finset.Icc 1 Zf, ((b.divisors.card : ℝ)) ^ 4 ≤ z * (1 + Real.log z) ^ 16 := by
    refine hsumI.trans ?_
    have h1 : 0 ≤ 1 + Real.log Zf := by have : 0 ≤ Real.log Zf := Real.log_nonneg (by exact_mod_cast hZf_pos); linarith
    have h2 : (1 + Real.log Zf) ^ 16 ≤ (1 + Real.log z) ^ 16 := pow_le_pow_left₀ h1 (by linarith [hlogZ]) 16; exact mul_le_mul hZf_le h2 (by positivity) hzpos.le
  have hsplit : ∑ b ∈ Finset.Icc 1 Zf, (((b.divisors.card : ℝ)) ^ 4 * (16 : ℝ) ^ 400 * (2 * ((y : ℝ) / (b : ℝ) + 1) / Real.log sqz + sqz * (1 + Real.log sqz) ^ 3)) = (16 : ℝ) ^ 400 * (2 / Real.log sqz) * ((y : ℝ) * (∑ b ∈ Finset.Icc 1 Zf, ((b.divisors.card : ℝ)) ^ 4 / (b : ℝ)) + (∑ b ∈ Finset.Icc 1 Zf, ((b.divisors.card : ℝ)) ^ 4)) + (16 : ℝ) ^ 400 * (sqz * (1 + Real.log sqz) ^ 3) * (∑ b ∈ Finset.Icc 1 Zf, ((b.divisors.card : ℝ)) ^ 4) := by
    have h1 : (16 : ℝ) ^ 400 * (2 / Real.log sqz) * ((y : ℝ) * (∑ b ∈ Finset.Icc 1 Zf, ((b.divisors.card : ℝ)) ^ 4 / (b : ℝ)) + (∑ b ∈ Finset.Icc 1 Zf, ((b.divisors.card : ℝ)) ^ 4)) = ∑ b ∈ Finset.Icc 1 Zf, ((16 : ℝ) ^ 400 * (2 / Real.log sqz) * ((y : ℝ) * (((b.divisors.card : ℝ)) ^ 4 / (b : ℝ)) + ((b.divisors.card : ℝ)) ^ 4)) := by rw [mul_add, ← mul_assoc, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]; apply Finset.sum_congr rfl; intro b hb; ring
    have h2 : (16 : ℝ) ^ 400 * (sqz * (1 + Real.log sqz) ^ 3) * (∑ b ∈ Finset.Icc 1 Zf, ((b.divisors.card : ℝ)) ^ 4) = ∑ b ∈ Finset.Icc 1 Zf, ((16 : ℝ) ^ 400 * (sqz * (1 + Real.log sqz) ^ 3) * ((b.divisors.card : ℝ)) ^ 4) := by rw [Finset.mul_sum]
    rw [h1, h2, ← Finset.sum_add_distrib]; apply Finset.sum_congr rfl; intro b hb; ring
  have hlogsqz_le : Real.log sqz ≤ Real.log z := by rw [hsqzlog]; linarith
  have hA : (∑ b ∈ Finset.Icc 1 Zf, ((b.divisors.card : ℝ)) ^ 4 / (b : ℝ)) ≤ (1 + Real.log z) ^ 16 := hdivbound; have hB : (∑ b ∈ Finset.Icc 1 Zf, ((b.divisors.card : ℝ)) ^ 4) ≤ z * (1 + Real.log z) ^ 16 := hsumIbound; have hz_le_z32 : z ≤ z ^ (3 / 2 : ℝ) := by
    calc z = z ^ (1 : ℝ) := (Real.rpow_one z).symm
      _ ≤ z ^ (3 / 2 : ℝ) := Real.rpow_le_rpow_of_exponent_le hz1 (by norm_num)
  have h1logz : 1 ≤ (1 + Real.log z) ^ 19 := by
    have h0 : 1 ≤ 1 + Real.log z := by linarith
    calc (1 : ℝ) = 1 ^ 19 := by norm_num
      _ ≤ (1 + Real.log z) ^ 19 := pow_le_pow_left₀ (by norm_num) h0 19
  have hz_le_y : z ≤ (y : ℝ) := by
    have h1 : z ≤ z ^ (3 / 2 : ℝ) * (1 + Real.log z) ^ 19 := by
      calc z ≤ z ^ (3 / 2 : ℝ) := hz_le_z32
        _ = z ^ (3 / 2 : ℝ) * 1 := (mul_one _).symm
        _ ≤ z ^ (3 / 2 : ℝ) * (1 + Real.log z) ^ 19 := mul_le_mul_of_nonneg_left h1logz (by positivity)
    exact h1.trans hcut
  have hy0 : (0 : ℝ) ≤ y := Nat.cast_nonneg y; have hlogzpos : 0 < Real.log z := by linarith
  have hmain : (16 : ℝ) ^ 400 * (2 / Real.log sqz) * ((y : ℝ) * (∑ b ∈ Finset.Icc 1 Zf, ((b.divisors.card : ℝ)) ^ 4 / (b : ℝ)) + (∑ b ∈ Finset.Icc 1 Zf, ((b.divisors.card : ℝ)) ^ 4)) ≤ (16 : ℝ) ^ 400 * (2 : ℝ) ^ 20 * (y : ℝ) * (Real.log z) ^ 16 := by
    have hlogsqzpos : 0 < Real.log sqz := by linarith
    have hL : (2 : ℝ) / Real.log sqz ≤ 4 / Real.log z := by rw [div_le_div_iff₀ hlogsqzpos hlogzpos]; nlinarith [hsqzlog]
    have hlarge : (y : ℝ) * (∑ b ∈ Finset.Icc 1 Zf, ((b.divisors.card : ℝ)) ^ 4 / (b : ℝ)) + (∑ b ∈ Finset.Icc 1 Zf, ((b.divisors.card : ℝ)) ^ 4) ≤ ((y : ℝ) + z) * (1 + Real.log z) ^ 16 := by have h1 := mul_le_mul_of_nonneg_left hA hy0; nlinarith [hB, hy0]
    have hc0 : 0 ≤ (16 : ℝ) ^ 400 := by positivity
    have h12 : (2 / Real.log sqz) * ((y : ℝ) * (∑ b ∈ Finset.Icc 1 Zf, ((b.divisors.card : ℝ)) ^ 4 / (b : ℝ)) + (∑ b ∈ Finset.Icc 1 Zf, ((b.divisors.card : ℝ)) ^ 4)) ≤ (4 / Real.log z) * (((y : ℝ) + z) * (1 + Real.log z) ^ 16) := by exact mul_le_mul hL hlarge (by positivity) (by positivity)
    have h3 := mul_le_mul_of_nonneg_left h12 hc0; have h4 : (4 / Real.log z) * (((y : ℝ) + z) * (1 + Real.log z) ^ 16) ≤ (2 : ℝ) ^ 20 * (y : ℝ) * (Real.log z) ^ 16 := by
      have hlog1 : 1 ≤ Real.log z := hlogz1; have hsum_zy : (y : ℝ) + z ≤ 2 * (y : ℝ) := by linarith
      have hpower : (1 + Real.log z) ^ 16 ≤ (2 : ℝ) ^ 16 * (Real.log z) ^ 16 := by
        have h1 : 1 + Real.log z ≤ 2 * Real.log z := by linarith
        have h2 : (1 + Real.log z) ^ 16 ≤ (2 * Real.log z) ^ 16 := pow_le_pow_left₀ (by linarith) h1 16
        calc (1 + Real.log z) ^ 16 ≤ (2 * Real.log z) ^ 16 := h2
          _ = (2 : ℝ) ^ 16 * (Real.log z) ^ 16 := by rw [mul_pow]
      have hprod : ((y : ℝ) + z) * (1 + Real.log z) ^ 16 ≤ (2 : ℝ) ^ 17 * (y : ℝ) * (Real.log z) ^ 16 := by
        have h1 := mul_le_mul hsum_zy hpower (by positivity) (by positivity); have h2 : 2 * (y : ℝ) * ((2 : ℝ) ^ 16 * (Real.log z) ^ 16) = (2 : ℝ) ^ 17 * (y : ℝ) * (Real.log z) ^ 16 := by ring
        nlinarith [h1, hy0]
      calc (4 / Real.log z) * (((y : ℝ) + z) * (1 + Real.log z) ^ 16)
          ≤ (4 / Real.log z) * ((2 : ℝ) ^ 17 * (y : ℝ) * (Real.log z) ^ 16) := mul_le_mul_of_nonneg_left hprod (by positivity)
        _ = (2 : ℝ) ^ 19 * (y : ℝ) * (Real.log z) ^ 15 := by field_simp; ring
        _ ≤ (2 : ℝ) ^ 20 * (y : ℝ) * (Real.log z) ^ 16 := by
            have hlogz1' : (1 : ℝ) ≤ Real.log z := hlogz1; have hpow : (Real.log z) ^ 15 ≤ (Real.log z) ^ 16 := by
              calc (Real.log z) ^ 15 = (Real.log z) ^ 15 * 1 := by ring
                _ ≤ (Real.log z) ^ 15 * (Real.log z) := mul_le_mul_of_nonneg_left hlogz1' (by positivity)
                _ = (Real.log z) ^ 16 := by ring
            have hnonneg : 0 ≤ (y : ℝ) * (Real.log z) ^ 15 := by positivity
            have hbase : (2 : ℝ) ^ 19 * ((y : ℝ) * (Real.log z) ^ 15) ≤ (2 : ℝ) ^ 20 * ((y : ℝ) * (Real.log z) ^ 15) := by
              apply mul_le_mul_of_nonneg_right (by norm_num : (2 : ℝ) ^ 19 ≤ (2 : ℝ) ^ 20) hnonneg
            have hfinal : (2 : ℝ) ^ 20 * ((y : ℝ) * (Real.log z) ^ 15) ≤ (2 : ℝ) ^ 20 * ((y : ℝ) * (Real.log z) ^ 16) := by
              apply mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hpow hy0) (by positivity)
            nlinarith
    calc (16 : ℝ) ^ 400 * (2 / Real.log sqz) * ((y : ℝ) * (∑ b ∈ Finset.Icc 1 Zf, ((b.divisors.card : ℝ)) ^ 4 / (b : ℝ)) + (∑ b ∈ Finset.Icc 1 Zf, ((b.divisors.card : ℝ)) ^ 4))
        = (16 : ℝ) ^ 400 * ((2 / Real.log sqz) * ((y : ℝ) * (∑ b ∈ Finset.Icc 1 Zf, ((b.divisors.card : ℝ)) ^ 4 / (b : ℝ)) + (∑ b ∈ Finset.Icc 1 Zf, ((b.divisors.card : ℝ)) ^ 4))) := by ring
      _ ≤ (16 : ℝ) ^ 400 * ((4 / Real.log z) * (((y : ℝ) + z) * (1 + Real.log z) ^ 16)) := mul_le_mul_of_nonneg_left h12 hc0
      _ ≤ (16 : ℝ) ^ 400 * ((2 : ℝ) ^ 20 * (y : ℝ) * (Real.log z) ^ 16) := mul_le_mul_of_nonneg_left h4 hc0
      _ = (16 : ℝ) ^ 400 * (2 : ℝ) ^ 20 * (y : ℝ) * (Real.log z) ^ 16 := by ring
  have herr : (16 : ℝ) ^ 400 * (sqz * (1 + Real.log sqz) ^ 3) * (∑ b ∈ Finset.Icc 1 Zf, ((b.divisors.card : ℝ)) ^ 4) ≤ (16 : ℝ) ^ 400 * (y : ℝ) * (Real.log x) ^ 16 := by
    have hsqz_le_z : sqz ≤ z := by
      have h1 : sqz ^ 2 = z := by rw [hsqzdef, ← Real.rpow_natCast (z ^ (1 / 2 : ℝ)) 2, ← Real.rpow_mul hzpos.le]; norm_num
      have h2 : sqz ≤ sqz ^ 2 := by nlinarith [hsqzge1]
      linarith
    have hlogsqz_le : Real.log sqz ≤ Real.log z := by rw [hsqzlog]; linarith
    have h1sqz : 1 + Real.log sqz ≤ 1 + Real.log z := by linarith
    have hpowle : (1 + Real.log sqz) ^ 3 ≤ (1 + Real.log z) ^ 3 := pow_le_pow_left₀ (by linarith) h1sqz 3; have hprod : (sqz * (1 + Real.log sqz) ^ 3) * (∑ b ∈ Finset.Icc 1 Zf, ((b.divisors.card : ℝ)) ^ 4) ≤ z ^ (3 / 2 : ℝ) * (1 + Real.log z) ^ 19 := by
      have h1 : sqz * (1 + Real.log sqz) ^ 3 ≤ z ^ (1 / 2 : ℝ) * (1 + Real.log z) ^ 3 := by rw [← hsqzdef]; exact mul_le_mul_of_nonneg_left hpowle hsqzpos.le
      have h2 : (∑ b ∈ Finset.Icc 1 Zf, ((b.divisors.card : ℝ)) ^ 4) ≤ z * (1 + Real.log z) ^ 16 := hB
      calc (sqz * (1 + Real.log sqz) ^ 3) * (∑ b ∈ Finset.Icc 1 Zf, ((b.divisors.card : ℝ)) ^ 4)
          ≤ (z ^ (1 / 2 : ℝ) * (1 + Real.log z) ^ 3) * (z * (1 + Real.log z) ^ 16) := mul_le_mul h1 h2 (by positivity) (by positivity)
        _ = z ^ (3 / 2 : ℝ) * (1 + Real.log z) ^ 19 := by
            have hzexp : z ^ (3 / 2 : ℝ) = z ^ (1 / 2 : ℝ) * z := by rw [show (3 / 2 : ℝ) = 1 / 2 + 1 by norm_num, Real.rpow_add hzpos, Real.rpow_one]
            rw [hzexp]; ring
    have hcutL : z ^ (3 / 2 : ℝ) * (1 + Real.log z) ^ 19 ≤ (y : ℝ) := hcut; have hL1 : 1 ≤ (Real.log x) ^ 16 := by
      have : 1 ≤ Real.log x := le_trans hlogz1 hlogzle
      calc (1 : ℝ) = 1 ^ 16 := by norm_num
        _ ≤ (Real.log x) ^ 16 := pow_le_pow_left₀ (by norm_num) this 16
    calc (16 : ℝ) ^ 400 * (sqz * (1 + Real.log sqz) ^ 3) * (∑ b ∈ Finset.Icc 1 Zf, ((b.divisors.card : ℝ)) ^ 4)
        = (16 : ℝ) ^ 400 * ((sqz * (1 + Real.log sqz) ^ 3) * (∑ b ∈ Finset.Icc 1 Zf, ((b.divisors.card : ℝ)) ^ 4)) := by ring
      _ ≤ (16 : ℝ) ^ 400 * (y : ℝ) := by apply mul_le_mul_of_nonneg_left (hprod.trans hcutL) (by positivity)
      _ ≤ (16 : ℝ) ^ 400 * (y : ℝ) * (Real.log x) ^ 16 := by
            have hpos : 0 ≤ (16 : ℝ) ^ 400 * (y : ℝ) := by positivity
            have := mul_le_mul_of_nonneg_left hL1 hpos; nlinarith [this]
  have hfinal1 : (16 : ℝ) ^ 400 * (2 : ℝ) ^ 20 * (y : ℝ) * (Real.log z) ^ 16 ≤ (16 : ℝ) ^ 400 * (2 : ℝ) ^ 20 * (y : ℝ) * (Real.log x) ^ 16 := by
    have hpowle : (Real.log z) ^ 16 ≤ (Real.log x) ^ 16 := pow_le_pow_left₀ (by linarith) hlogzle 16; have hpos : 0 ≤ (16 : ℝ) ^ 400 * (2 : ℝ) ^ 20 * (y : ℝ) := by positivity
    exact mul_le_mul_of_nonneg_left hpowle hpos
  calc ∑ n ∈ S, ((n.divisors.card : ℝ)) ^ 4
      ≤ ∑ q ∈ T, g q := hsum1
    _ = ∑ b ∈ Finset.Icc 1 (Nat.floor z), (((b.divisors.card : ℝ)) ^ 4 * (16 : ℝ) ^ 400 * (((Tfun b).card : ℕ) : ℝ)) := hsigma
    _ ≤ ∑ b ∈ Finset.Icc 1 (Nat.floor z), (((b.divisors.card : ℝ)) ^ 4 * (16 : ℝ) ^ 400 * (2 * ((y : ℝ) / (b : ℝ) + 1) / Real.log sqz + sqz * (1 + Real.log sqz) ^ 3)) := hbound
    _ = (16 : ℝ) ^ 400 * (2 / Real.log sqz) * ((y : ℝ) * (∑ b ∈ Finset.Icc 1 Zf, ((b.divisors.card : ℝ)) ^ 4 / (b : ℝ)) + (∑ b ∈ Finset.Icc 1 Zf, ((b.divisors.card : ℝ)) ^ 4)) + (16 : ℝ) ^ 400 * (sqz * (1 + Real.log sqz) ^ 3) * (∑ b ∈ Finset.Icc 1 Zf, ((b.divisors.card : ℝ)) ^ 4) := hsplit
    _ ≤ (16 : ℝ) ^ 400 * (2 : ℝ) ^ 20 * (y : ℝ) * (Real.log x) ^ 16 + (16 : ℝ) ^ 400 * (y : ℝ) * (Real.log x) ^ 16 := add_le_add (hmain.trans hfinal1) herr
    _ ≤ (16 : ℝ) ^ 400 * (2 : ℝ) ^ 21 * (y : ℝ) * (Real.log x) ^ 16 := by
        have hpos : 0 ≤ (16 : ℝ) ^ 400 * (y : ℝ) * (Real.log x) ^ 16 := by positivity
        have h2p : (2 : ℝ) ^ 20 + 1 ≤ (2 : ℝ) ^ 21 := by norm_num
        nlinarith
private lemma classII_count_le_u9x2k
    (x y : ℕ) (z sqz : ℝ) (B D : ℕ → ℕ) (S : Finset ℕ)
    (hyx : y ≤ x) (hx2 : 2 ≤ x)
    (hzsqz : z = sqz ^ 2) (hsqz2 : 2 ≤ sqz)
    (hS : ∀ n ∈ S, n ∈ Finset.Ioc (x - y) x)
    (hb1 : ∀ n ∈ S, 1 ≤ B n)
    (hbz : ∀ n ∈ S, (B n : ℝ) ≤ sqz)
    (hbd : ∀ n ∈ S, B n * D n = n)
    (hqprime : ∀ n ∈ S, (Nat.minFac (D n)).Prime)
    (hqhi : ∀ n ∈ S, (Nat.minFac (D n) : ℝ) ≤ sqz)
    (hcross : ∀ n ∈ S, z < (B n : ℝ) * ((Nat.minFac (D n) : ℝ) ^ (D n).factorization (Nat.minFac (D n)))) :
    ((S.card : ℕ) : ℝ) ≤ (((Nat.log2 x + 1 : ℕ)) : ℝ) * (4 * (y : ℝ) * sqz ^ (-(1 / 2) : ℝ) + 2 * sqz) := by
  classical
  have hzpos : 0 < z := by rw [hzsqz]; positivity
  have hsqzpos : 0 < sqz := by linarith
  have hsqzsq : sqz ^ 2 = z := by rw [hzsqz]
  let Pset : Finset ℕ := (Finset.Icc 1 (Nat.floor sqz)).filter Nat.Prime; let Srange : Finset ℕ := Finset.Icc 1 (Nat.log2 x + 1); let pairF : ℕ → ℕ × ℕ := fun n =>
    (Nat.minFac (D n), (D n).factorization (Nat.minFac (D n)))
  have hMaps : (S : Set ℕ).MapsTo pairF (↑(Pset ×ˢ Srange) : Set (ℕ × ℕ)) := by
    intro n hn; have hpp : (Nat.minFac (D n)).Prime := hqprime n hn; have hpd : Nat.minFac (D n) ∣ D n := Nat.minFac_dvd (D n); have hDne : D n ≠ 0 := by
      intro h0; have hmem := Finset.mem_Ioc.mp (hS n hn); have hBpos : 0 < B n := by have := hb1 n hn; omega
      have hprod : B n * D n = n := hbd n hn; rw [h0, mul_zero] at hprod; have h0le : 0 ≤ x - y := Nat.zero_le _; omega
    have hlefloor : Nat.minFac (D n) ≤ Nat.floor sqz := Nat.le_floor (hqhi n hn); have hs1 : 1 ≤ (D n).factorization (Nat.minFac (D n)) := hpp.factorization_pos_of_dvd hDne hpd; have hDle : D n ≤ x := by have hmem := Finset.mem_Ioc.mp (hS n hn); have : D n ≤ B n * D n := Nat.le_mul_of_pos_left _ (by have := hb1 n hn; omega); rw [hbd n hn] at this; omega
    have hmem := Finset.mem_Ioc.mp (hS n hn); have hslog : (D n).factorization (Nat.minFac (D n)) ≤ Nat.log2 x := by
      have hpsle : (Nat.minFac (D n)) ^ ((D n).factorization (Nat.minFac (D n))) ≤ D n := Nat.le_of_dvd (Nat.pos_of_ne_zero hDne)
          ((hpp.pow_dvd_iff_le_factorization hDne).mpr le_rfl)
      have h2sle : 2 ^ ((D n).factorization (Nat.minFac (D n))) ≤ x := by have h1 : 2 ^ ((D n).factorization (Nat.minFac (D n))) ≤ (Nat.minFac (D n)) ^ ((D n).factorization (Nat.minFac (D n))) := Nat.pow_le_pow_left hpp.two_le _; omega
      rw [Nat.log2_eq_log_two]; have hx0 : x ≠ 0 := by omega
      exact (Nat.le_log_iff_pow_le Nat.one_lt_two hx0).mpr h2sle
    have hmemprod : pairF n ∈ (Pset ×ˢ Srange : Finset (ℕ × ℕ)) := by
      rw [Finset.mem_product]; constructor
      · exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hpp.one_le, hlefloor⟩, hpp⟩
      · dsimp only [pairF]; exact Finset.mem_Icc.mpr ⟨hs1, by omega⟩
    exact Finset.mem_coe.mpr hmemprod
  have hcardeq := Finset.card_eq_sum_card_fiberwise hMaps; have hterm : ∀ p ∈ Pset, ∀ s ∈ Srange, (((S.filter (fun n => pairF n = (p, s))).card : ℕ) : ℝ) ≤ if sqz < (p : ℝ) ^ s then (y : ℝ) / (p : ℝ) ^ s + 1 else 0 := by
    intro p hp s hs
    by_cases hcond : sqz < (p : ℝ) ^ s
    · rw [if_pos hcond]
      have hpP := Finset.mem_filter.mp hp; have hpp : p.Prime := hpP.2; have hp2 : 2 ≤ p := hpp.two_le; have hp0 : p ≠ 0 := hpp.ne_zero; have hsub : S.filter (fun n => pairF n = (p, s)) ⊆
          (Finset.Ioc (x - y) x).filter (fun n => p ^ s ∣ n) := by
        intro n hn; have hnf := Finset.mem_filter.mp hn; have hpair := hnf.2; have hp_eq : Nat.minFac (D n) = p := congrArg Prod.fst hpair; have hs_eq : (D n).factorization (Nat.minFac (D n)) = s := congrArg Prod.snd hpair; have hpD : p ∣ D n := by rw [← hp_eq]; exact Nat.minFac_dvd (D n)
        have hDne : D n ≠ 0 := by
          intro h0; have hmemS := hS n hnf.1; have hBpos : 0 < B n := by have := hb1 n hnf.1; omega
          have hbdn := hbd n hnf.1; rw [h0, mul_zero] at hbdn; have h0le : 0 ≤ x - y := Nat.zero_le _; have hI := Finset.mem_Ioc.mp hmemS; omega
        have hpsdvdD : p ^ s ∣ D n := by rw [← hp_eq, ← hs_eq]; exact ((hqprime n hnf.1).pow_dvd_iff_le_factorization hDne).mpr le_rfl
        have hdn : p ^ s ∣ n := by rw [← hbd n hnf.1]; exact dvd_mul_of_dvd_right hpsdvdD (B n)
        exact Finset.mem_filter.mpr ⟨hS n hnf.1, hdn⟩
      have hcardle : ((S.filter (fun n => pairF n = (p, s))).card : ℕ) ≤ ((Finset.Ioc (x - y) x).filter (fun n => p ^ s ∣ n)).card := Finset.card_le_card hsub; have hcastle : (((S.filter (fun n => pairF n = (p, s))).card : ℕ) : ℝ) ≤ (((Finset.Ioc (x - y) x).filter (fun n => p ^ s ∣ n)).card : ℝ) := by exact_mod_cast hcardle
      have hpspos : 0 < p ^ s := pow_pos hpp.pos s; have hbound := card_dvd_window_le_u9x2k x y (p ^ s) hyx hpspos; have hcastps : ((p ^ s : ℕ) : ℝ) = (p : ℝ) ^ s := by push_cast; ring
      rw [hcastps] at hbound; exact hcastle.trans hbound
    · rw [if_neg hcond]
      have hempty : S.filter (fun n => pairF n = (p, s)) = ∅ := by
        apply Finset.eq_empty_iff_forall_notMem.mpr; intro n hn; have hnf := Finset.mem_filter.mp hn; have hp_eq : Nat.minFac (D n) = p := congrArg Prod.fst hnf.2; have hs_eq : (D n).factorization (Nat.minFac (D n)) = s := congrArg Prod.snd hnf.2; have hcrossn := hcross n hnf.1; have hbzn := hbz n hnf.1; have hBpos : (0 : ℝ) < (B n : ℝ) := by exact_mod_cast (by have := hb1 n hnf.1; omega : 0 < B n)
        have hpsgt : sqz < (p : ℝ) ^ s := by
          have hcrossn' : z < (B n : ℝ) * (p : ℝ) ^ s := by
            have h := hcrossn; rw [hp_eq] at h; have hs_eq' : (D n).factorization p = s := by rw [← hp_eq]; exact hs_eq
            rw [hs_eq'] at h; simpa using h
          by_contra hle; push Not at hle; have hprodle : (B n : ℝ) * (p : ℝ) ^ s ≤ sqz * sqz := mul_le_mul hbzn hle (by positivity) hsqzpos.le; have hsq2 : sqz * sqz = z := by rw [hzsqz]; ring
          linarith [hcrossn', hprodle, hsq2]
        exact hcond hpsgt
      rw [hempty]; simp only [Finset.card_empty, Nat.cast_zero]; positivity
  have hsum_le : (((S.card : ℕ) : ℝ)) ≤ ∑ p ∈ Pset, ∑ s ∈ Srange, (if sqz < (p : ℝ) ^ s then (y : ℝ) / (p : ℝ) ^ s + 1 else 0) := by
    calc (((S.card : ℕ) : ℝ)) = ∑ x ∈ (Pset ×ˢ Srange : Finset (ℕ × ℕ)), (((S.filter (fun n => pairF n = x)).card : ℕ) : ℝ) := by
          have h := congrArg (fun z : ℕ => (z : ℝ)) (Finset.card_eq_sum_card_fiberwise hMaps); simpa using h
      _ = ∑ p ∈ Pset, ∑ s ∈ Srange, (((S.filter (fun n => pairF n = (p, s))).card : ℕ) : ℝ) := by rw [Finset.sum_product]
      _ ≤ _ := Finset.sum_le_sum (fun p hp => Finset.sum_le_sum (fun s hs => hterm p hp s hs))
  let Psmall : Finset ℕ := Pset.filter (fun p => (p : ℝ) ^ 2 ≤ sqz); let Plarge : Finset ℕ := Pset.filter (fun p => ¬ (p : ℝ) ^ 2 ≤ sqz); have hsplit : ∑ p ∈ Pset, ∑ s ∈ Srange, (if sqz < (p : ℝ) ^ s then (y : ℝ) / (p : ℝ) ^ s + 1 else 0) = ∑ p ∈ Psmall, ∑ s ∈ Srange, (if sqz < (p : ℝ) ^ s then (y : ℝ) / (p : ℝ) ^ s + 1 else 0) + ∑ p ∈ Plarge, ∑ s ∈ Srange, (if sqz < (p : ℝ) ^ s then (y : ℝ) / (p : ℝ) ^ s + 1 else 0) := by rw [Finset.sum_filter_add_sum_filter_not Pset (fun p => (p : ℝ) ^ 2 ≤ sqz)]
  have hlenS : (Srange.card : ℝ) = ((Nat.log2 x + 1 : ℕ) : ℝ) := by simp [Srange]
  have hPsmall : ∑ p ∈ Psmall, ∑ s ∈ Srange, (if sqz < (p : ℝ) ^ s then (y : ℝ) / (p : ℝ) ^ s + 1 else 0) ≤ ((Srange.card : ℝ)) * (sqz ^ (1 / 2 : ℝ) * ((y : ℝ) / sqz + 1)) := by
    have hinner : ∀ p ∈ Psmall, ∑ s ∈ Srange, (if sqz < (p : ℝ) ^ s then (y : ℝ) / (p : ℝ) ^ s + 1 else 0) ≤ ((Srange.card : ℝ)) * ((y : ℝ) / sqz + 1) := by
      intro p hp; have htermle : ∀ s ∈ Srange, (if sqz < (p : ℝ) ^ s then (y : ℝ) / (p : ℝ) ^ s + 1 else 0) ≤ ((y : ℝ) / sqz + 1) := by
        intro s hs
        by_cases hc : sqz < (p : ℝ) ^ s
        · rw [if_pos hc]
          have hpspos : 0 < (p : ℝ) ^ s := by have := Finset.mem_filter.mp hp; have hpp : p.Prime := (Finset.mem_filter.mp this.1).2; exact pow_pos (by exact_mod_cast hpp.pos) s
          have hinv : ((p : ℝ) ^ s)⁻¹ ≤ sqz⁻¹ := inv_anti₀ hsqzpos hc.le; have h1 : (y : ℝ) / (p : ℝ) ^ s ≤ (y : ℝ) / sqz := by rw [div_eq_mul_inv, div_eq_mul_inv]; exact mul_le_mul_of_nonneg_left hinv (Nat.cast_nonneg y)
          linarith
        · rw [if_neg hc]; have h1 : (0 : ℝ) ≤ (y : ℝ) / sqz := div_nonneg (Nat.cast_nonneg y) hsqzpos.le; linarith
      calc ∑ s ∈ Srange, (if sqz < (p : ℝ) ^ s then (y : ℝ) / (p : ℝ) ^ s + 1 else 0)
          ≤ ∑ s ∈ Srange, ((y : ℝ) / sqz + 1) := Finset.sum_le_sum htermle
        _ = ((Srange.card : ℝ)) * ((y : ℝ) / sqz + 1) := by rw [Finset.sum_const, nsmul_eq_mul]
    calc ∑ p ∈ Psmall, ∑ s ∈ Srange, _ ≤ ∑ p ∈ Psmall, ((Srange.card : ℝ) * ((y : ℝ) / sqz + 1)) := Finset.sum_le_sum hinner
      _ = (Psmall.card : ℝ) * (((Srange.card : ℝ)) * ((y : ℝ) / sqz + 1)) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (sqz ^ (1 / 2 : ℝ)) * (((Srange.card : ℝ)) * ((y : ℝ) / sqz + 1)) := by
          apply mul_le_mul_of_nonneg_right _ (by positivity); have hsub : Psmall ⊆ Finset.Icc 1 (Nat.floor (sqz ^ (1 / 2 : ℝ))) := by
            intro p hp; have hmem := Finset.mem_filter.mp hp; have hpP := Finset.mem_filter.mp hmem.1; have hsq : (p : ℝ) ≤ sqz ^ (1 / 2 : ℝ) := by have hp0 : (0 : ℝ) ≤ (p : ℝ) := Nat.cast_nonneg p; have hsqdef : sqz ^ (1 / 2 : ℝ) = Real.sqrt sqz := Real.sqrt_eq_rpow sqz ▸ rfl; rw [hsqdef, Real.le_sqrt hp0 hsqzpos.le]; exact hmem.2
            exact Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hpP.1).1, Nat.le_floor hsq⟩
          have hcard : Psmall.card ≤ Nat.floor (sqz ^ (1 / 2 : ℝ)) := by
            refine (Finset.card_le_card hsub).trans ?_
            simp
          have hcardR : (Psmall.card : ℝ) ≤ sqz ^ (1 / 2 : ℝ) := by
            have hcard' : ((Psmall.card : ℕ) : ℝ) ≤ ((Nat.floor (sqz ^ (1 / 2 : ℝ)) : ℕ) : ℝ) := by exact_mod_cast hcard
            exact hcard'.trans (Nat.floor_le (by positivity : (0 : ℝ) ≤ sqz ^ (1 / 2 : ℝ)))
          exact hcardR
      _ = ((Srange.card : ℝ)) * (sqz ^ (1 / 2 : ℝ) * ((y : ℝ) / sqz + 1)) := by ring
  have hPlarge : ∑ p ∈ Plarge, ∑ s ∈ Srange, (if sqz < (p : ℝ) ^ s then (y : ℝ) / (p : ℝ) ^ s + 1 else 0) ≤ ((Srange.card : ℝ)) * (2 * (y : ℝ) * (sqz ^ (1 / 2 : ℝ))⁻¹ + sqz) := by
    have hinner : ∀ p ∈ Plarge, ∑ s ∈ Srange, (if sqz < (p : ℝ) ^ s then (y : ℝ) / (p : ℝ) ^ s + 1 else 0) ≤ ((Srange.card : ℝ)) * ((y : ℝ) / (p : ℝ) ^ 2 + 1) := by
      intro p hp; have hpP := Finset.mem_filter.mp hp; have hpp : p.Prime := (Finset.mem_filter.mp hpP.1).2; have hp2 : 2 ≤ p := hpp.two_le; have hppos : 0 < (p : ℝ) := by exact_mod_cast hpp.pos
      have hpsqz : (p : ℝ) ≤ sqz := by have hle := (Finset.mem_Icc.mp (Finset.mem_filter.mp hpP.1).1).2; exact_mod_cast (Nat.le_floor_iff hsqzpos.le |>.mp hle)
      have hnot2 : ¬ (p : ℝ) ^ 2 ≤ sqz := hpP.2; have htermle : ∀ s ∈ Srange, (if sqz < (p : ℝ) ^ s then (y : ℝ) / (p : ℝ) ^ s + 1 else 0) ≤ ((y : ℝ) / (p : ℝ) ^ 2 + 1) := by
        intro s hs
        by_cases hc : sqz < (p : ℝ) ^ s
        · rw [if_pos hc]
          have hs2 : 2 ≤ s := by
            have hs1 : 1 ≤ s := (Finset.mem_Icc.mp hs).1; by_contra hlt; have hs_eq1 : s = 1 := by omega
            subst s; simp only [pow_one] at hc; linarith [hpsqz, hc]
          have hp1R : (1 : ℝ) ≤ (p : ℝ) := by
            have h1 : (1 : ℕ) ≤ p := by omega
            exact_mod_cast h1
          have hpowle : (p : ℝ) ^ 2 ≤ (p : ℝ) ^ s := pow_le_pow_right₀ hp1R hs2; have h1 : ((p : ℝ) ^ 2)⁻¹ ≥ ((p : ℝ) ^ s)⁻¹ := inv_anti₀ (pow_pos hppos 2) hpowle; have h2 : (y : ℝ) / (p : ℝ) ^ s ≤ (y : ℝ) / (p : ℝ) ^ 2 := by rw [div_eq_mul_inv, div_eq_mul_inv]; exact mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg y)
          linarith
        · rw [if_neg hc]; have h1 : (0 : ℝ) ≤ (y : ℝ) / (p : ℝ) ^ 2 := div_nonneg (Nat.cast_nonneg y) (pow_nonneg hppos.le 2); linarith
      calc ∑ s ∈ Srange, (if sqz < (p : ℝ) ^ s then (y : ℝ) / (p : ℝ) ^ s + 1 else 0)
          ≤ ∑ s ∈ Srange, ((y : ℝ) / (p : ℝ) ^ 2 + 1) := Finset.sum_le_sum htermle
        _ = ((Srange.card : ℝ)) * ((y : ℝ) / (p : ℝ) ^ 2 + 1) := by rw [Finset.sum_const, nsmul_eq_mul]
    calc ∑ p ∈ Plarge, ∑ s ∈ Srange, _ ≤ ∑ p ∈ Plarge, ((Srange.card : ℝ) * ((y : ℝ) / (p : ℝ) ^ 2 + 1)) := Finset.sum_le_sum hinner
      _ = ((Srange.card : ℝ)) * ((y : ℝ) * (∑ p ∈ Plarge, ((p : ℝ) ^ 2)⁻¹) + (Plarge.card : ℝ)) := by
          have hsum : ∑ p ∈ Plarge, ((y : ℝ) / (p : ℝ) ^ 2 + 1) = (y : ℝ) * (∑ p ∈ Plarge, ((p : ℝ) ^ 2)⁻¹) + (Plarge.card : ℝ) := by
            rw [Finset.sum_add_distrib]; congr 1
            · rw [show ∑ x ∈ Plarge, (y : ℝ) / (x : ℝ) ^ 2 = ∑ x ∈ Plarge, (y : ℝ) * ((x : ℝ) ^ 2)⁻¹ by
                apply Finset.sum_congr rfl; intro x hx; rw [div_eq_mul_inv]]
              rw [← Finset.mul_sum]
            · rw [Finset.sum_const, nsmul_eq_mul, mul_one]
          calc ∑ p ∈ Plarge, ((Srange.card : ℝ)) * ((y : ℝ) / (p : ℝ) ^ 2 + 1)
              = ((Srange.card : ℝ)) * ∑ p ∈ Plarge, ((y : ℝ) / (p : ℝ) ^ 2 + 1) := by rw [Finset.mul_sum]
            _ = ((Srange.card : ℝ)) * ((y : ℝ) * (∑ p ∈ Plarge, ((p : ℝ) ^ 2)⁻¹) + (Plarge.card : ℝ)) := by rw [hsum]
      _ ≤ ((Srange.card : ℝ)) * (2 * (y : ℝ) * (sqz ^ (1 / 2 : ℝ))⁻¹ + sqz) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity); set M : ℕ := Nat.floor (sqz ^ (1 / 2 : ℝ)) with hM; have hM1 : 1 ≤ M := by
            have h1 : (1 : ℝ) ≤ sqz ^ (1 / 2 : ℝ) := by
              have : (1 : ℝ) ≤ sqz := by linarith
              exact Real.one_le_rpow this (by norm_num)
            have h1' : ((1 : ℕ) : ℝ) ≤ sqz ^ (1 / 2 : ℝ) := by simpa using h1
            exact Nat.le_floor h1'
          have hsqrpos : 0 < sqz ^ (1 / 2 : ℝ) := by positivity
          have hPlarge_sub : Plarge ⊆ Finset.Icc (M + 1) (Nat.floor sqz) := by
            intro p hp; have hpP := Finset.mem_filter.mp hp; have hpIcc := Finset.mem_Icc.mp (Finset.mem_filter.mp hpP.1).1; have hpgt : (sqz ^ (1 / 2 : ℝ)) < (p : ℝ) := by
              by_contra hle; push Not at hle; have h2 : (p : ℝ) ^ 2 ≤ (sqz ^ (1 / 2 : ℝ)) ^ 2 := pow_le_pow_left₀ (by positivity) hle 2; have h3 : (sqz ^ (1 / 2 : ℝ)) ^ 2 = sqz := by rw [← Real.rpow_natCast (sqz ^ (1 / 2 : ℝ)) 2, ← Real.rpow_mul hsqzpos.le]; norm_num
              exact hpP.2 (by linarith)
            have hpgtM : M < p := by by_contra hle; push Not at hle; have hMle : (M : ℝ) ≤ sqz ^ (1 / 2 : ℝ) := Nat.floor_le hsqrpos.le; have hpR : (p : ℝ) ≤ sqz ^ (1 / 2 : ℝ) := le_trans (by exact_mod_cast hle) hMle; linarith
            exact Finset.mem_Icc.mpr ⟨by omega, hpIcc.2⟩
          have hsumtail : ∑ p ∈ Plarge, ((p : ℝ) ^ 2)⁻¹ ≤ 1 / (M : ℝ) := by
            have h1 : ∑ p ∈ Plarge, ((p : ℝ) ^ 2)⁻¹ ≤ ∑ n ∈ Finset.Icc (M + 1) (Nat.floor sqz), ((n : ℝ) ^ 2)⁻¹ := by apply Finset.sum_le_sum_of_subset_of_nonneg hPlarge_sub; intro n hn _; positivity
            exact h1.trans (sum_inv_sq_tail_le_u9x2k M (Nat.floor sqz) hM1)
          have hMge : (sqz ^ (1 / 2 : ℝ)) / 2 ≤ (M : ℝ) := by
            by_cases h2 : (2 : ℝ) ≤ sqz ^ (1 / 2 : ℝ)
            · have hlt := Nat.lt_floor_add_one (sqz ^ (1 / 2 : ℝ)); have hMcast : (sqz ^ (1 / 2 : ℝ)) < (M : ℝ) + 1 := hlt; linarith
            · push Not at h2
              have h1 : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM1
              linarith
          have hMinv : 1 / (M : ℝ) ≤ 2 * (sqz ^ (1 / 2 : ℝ))⁻¹ := by
            have hpos : 0 < (sqz ^ (1 / 2 : ℝ)) / 2 := by positivity
            have h1 := one_div_le_one_div_of_le hpos hMge; have h2 : 1 / ((sqz ^ (1 / 2 : ℝ)) / 2) = 2 * (sqz ^ (1 / 2 : ℝ))⁻¹ := by rw [one_div_div]; ring
            rwa [h2] at h1
          have hPcard : ((Plarge.card : ℕ) : ℝ) ≤ sqz := by
            have hsub : Plarge ⊆ Finset.Icc 1 (Nat.floor sqz) := by intro p hp; exact (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).1
            have hcard : Plarge.card ≤ Nat.floor sqz := by exact (Finset.card_le_card hsub).trans (by simp)
            have hcard' : ((Plarge.card : ℕ) : ℝ) ≤ ((Nat.floor sqz : ℕ) : ℝ) := by exact_mod_cast hcard
            exact hcard'.trans (Nat.floor_le hsqzpos.le)
          have hy0 : (0 : ℝ) ≤ y := Nat.cast_nonneg y; have h1 := mul_le_mul_of_nonneg_left (hsumtail.trans hMinv) hy0; have h2 : (y : ℝ) * (∑ p ∈ Plarge, ((p : ℝ) ^ 2)⁻¹) + (Plarge.card : ℝ) ≤ 2 * (y : ℝ) * (sqz ^ (1 / 2 : ℝ))⁻¹ + sqz := by linarith
          exact h2
  have hpow : (sqz : ℝ) ^ (1 / 2 : ℝ) / sqz = sqz ^ (-(1 / 2) : ℝ) := by rw [div_eq_mul_inv, ← Real.rpow_neg_one sqz, ← Real.rpow_add hsqzpos]; congr 1; norm_num
  have hPsmall' : ((Srange.card : ℝ)) * (sqz ^ (1 / 2 : ℝ) * ((y : ℝ) / sqz + 1)) = ((Srange.card : ℝ)) * ((y : ℝ) * sqz ^ (-(1 / 2) : ℝ) + sqz ^ (1 / 2 : ℝ)) := by
    congr 1
    calc sqz ^ (1 / 2 : ℝ) * ((y : ℝ) / sqz + 1)
        = sqz ^ (1 / 2 : ℝ) * (y : ℝ) / sqz + sqz ^ (1 / 2 : ℝ) := by ring
      _ = (sqz ^ (1 / 2 : ℝ) / sqz) * (y : ℝ) + sqz ^ (1 / 2 : ℝ) := by ring
      _ = sqz ^ (-(1 / 2) : ℝ) * (y : ℝ) + sqz ^ (1 / 2 : ℝ) := by rw [hpow]
      _ = (y : ℝ) * sqz ^ (-(1 / 2) : ℝ) + sqz ^ (1 / 2 : ℝ) := by ring
  have hexpand : ((Srange.card : ℝ)) * ((y : ℝ) * sqz ^ (-(1 / 2) : ℝ) + sqz ^ (1 / 2 : ℝ)) + ((Srange.card : ℝ)) * (2 * (y : ℝ) * (sqz ^ (1 / 2 : ℝ))⁻¹ + sqz) ≤ ((Srange.card : ℝ)) * (4 * (y : ℝ) * sqz ^ (-(1 / 2) : ℝ) + 2 * sqz) := by
    have hsqrt_inv : (sqz ^ (1 / 2 : ℝ))⁻¹ = sqz ^ (-(1 / 2) : ℝ) := by rw [← Real.rpow_neg hsqzpos.le]
    have hsqrt_le : sqz ^ (1 / 2 : ℝ) ≤ sqz := by
      have h1 : (1 : ℝ) ≤ sqz := by linarith
      calc sqz ^ (1 / 2 : ℝ) ≤ sqz ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le h1 (by norm_num)
        _ = sqz := Real.rpow_one sqz
    have hy0 : (0 : ℝ) ≤ y := Nat.cast_nonneg y; have hsq0 : 0 ≤ sqz ^ (-(1 / 2) : ℝ) := by positivity
    have hlen0 : (0 : ℝ) ≤ (Srange.card : ℝ) := by positivity
    rw [← mul_add]; apply mul_le_mul_of_nonneg_left _ hlen0; have hA : (y : ℝ) * sqz ^ (-(1 / 2) : ℝ) + sqz ^ (1 / 2 : ℝ) + (2 * (y : ℝ) * (sqz ^ (1 / 2 : ℝ))⁻¹ + sqz) ≤ 4 * (y : ℝ) * sqz ^ (-(1 / 2) : ℝ) + 2 * sqz := by rw [hsqrt_inv]; nlinarith [hy0, hsq0, hsqrt_le]
    exact hA
  calc (((S.card : ℕ) : ℝ)) ≤ ∑ p ∈ Pset, ∑ s ∈ Srange, (if sqz < (p : ℝ) ^ s then (y : ℝ) / (p : ℝ) ^ s + 1 else 0) := hsum_le
    _ = ∑ p ∈ Psmall, _ + ∑ p ∈ Plarge, _ := hsplit
    _ ≤ ((Srange.card : ℝ)) * (sqz ^ (1 / 2 : ℝ) * ((y : ℝ) / sqz + 1)) + ((Srange.card : ℝ)) * (2 * (y : ℝ) * (sqz ^ (1 / 2 : ℝ))⁻¹ + sqz) := add_le_add hPsmall hPlarge
    _ = ((Srange.card : ℝ)) * ((y : ℝ) * sqz ^ (-(1 / 2) : ℝ) + sqz ^ (1 / 2 : ℝ)) + ((Srange.card : ℝ)) * (2 * (y : ℝ) * (sqz ^ (1 / 2 : ℝ))⁻¹ + sqz) := by rw [hPsmall']
    _ ≤ ((Srange.card : ℝ)) * (4 * (y : ℝ) * sqz ^ (-(1 / 2) : ℝ) + 2 * sqz) := hexpand
    _ = (((Nat.log2 x + 1 : ℕ)) : ℝ) * (4 * (y : ℝ) * sqz ^ (-(1 / 2) : ℝ) + 2 * sqz) := by rw [hlenS]
private lemma sigma_rough_bound_u9x2k
    (x y : ℕ) (u : ℝ) (hu2 : 2 ≤ u) (hyx : y ≤ x)
    (Kd : ℝ) (hKd0 : 0 ≤ Kd)
    (B D : ℕ → ℕ) (S Bset : Finset ℕ)
    (hS : ∀ n ∈ S, n ∈ Finset.Ioc (x - y) x)
    (hb1 : ∀ n ∈ S, 1 ≤ B n)
    (hbB : ∀ n ∈ S, B n ∈ Bset)
    (hbB1 : ∀ b ∈ Bset, 1 ≤ b)
    (hbd : ∀ n ∈ S, B n * D n = n)
    (hcop : ∀ n ∈ S, Nat.Coprime (B n) (D n))
    (hD2 : ∀ n ∈ S, 2 ≤ D n)
    (hDrough : ∀ n ∈ S, ∀ p : ℕ, p.Prime → (p : ℝ) ≤ u → ¬ p ∣ D n)
    (hfD : ∀ n ∈ S, ((D n).divisors.card : ℝ) ^ 4 ≤ Kd) :
    ∑ n ∈ S, ((n.divisors.card : ℝ)) ^ 4 ≤ Kd * ∑ b ∈ Bset, (((b.divisors.card : ℝ)) ^ 4) * (2 * ((y : ℝ) / (b : ℝ) + 1) / Real.log u + u * (1 + Real.log u) ^ 3) := by
  classical
  have hu1 : 1 < u := by linarith
  have hlogu : 0 < Real.log u := Real.log_pos hu1; have hfn : ∀ n ∈ S, ((n.divisors.card : ℝ)) ^ 4 ≤ (((B n).divisors.card : ℝ)) ^ 4 * Kd := by
    intro n hn
    calc ((n.divisors.card : ℝ)) ^ 4 = (((B n * D n).divisors.card : ℝ)) ^ 4 := by rw [hbd n hn]
      _ = (((B n).divisors.card : ℝ)) ^ 4 * (((D n).divisors.card : ℝ)) ^ 4 := dvd_card_four_mul_u9x2k (hcop n hn)
      _ ≤ (((B n).divisors.card : ℝ)) ^ 4 * Kd := by
          have hB0 : 0 ≤ (((B n).divisors.card : ℝ)) ^ 4 := by positivity
          exact mul_le_mul_of_nonneg_left (hfD n hn) hB0
  let Tfun : ℕ → Finset ℕ := fun b =>
    (Finset.Ioc ((x - y) / b) (x / b)).filter
      (fun d => ∀ p : ℕ, p.Prime → (p : ℝ) ≤ u → ¬ p ∣ d)
  let T : Finset (Σ _ : ℕ, ℕ) := Finset.sigma Bset Tfun; let e : ℕ → (Σ _ : ℕ, ℕ) := fun n => ⟨B n, D n⟩; have hmap : Set.MapsTo e (S : Set ℕ) (T : Finset (Σ _ : ℕ, ℕ)) := by
    intro n hn; have hmem := Finset.mem_Ioc.mp (hS n hn); have hbdIoc : x - y < B n * D n ∧ B n * D n ≤ x := by
      constructor
      · rw [hbd n hn]; exact hmem.1
      · rw [hbd n hn]; exact hmem.2
    have hwin := (mem_Ioc_div_iff_mul_mem_Ioc_u9x2k (x := x) (y := y) (b := B n)
      (d := D n) (by have := hb1 n hn; omega)).mpr hbdIoc
    refine Finset.mem_sigma.mpr ⟨hbB n hn, ?_⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr hwin, hDrough n hn⟩
  have hmapimg : Finset.image e S ⊆ T := by intro q hq; obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp hq; exact hmap hn
  have hinj : Set.InjOn e (S : Set ℕ) := by
    intro n1 hn1 n2 hn2 heq; have hB : B n1 = B n2 := congrArg Sigma.fst heq; have hD : D n1 = D n2 := congrArg Sigma.snd heq
    calc n1 = B n1 * D n1 := (hbd n1 hn1).symm
      _ = B n2 * D n2 := by rw [hB, hD]
      _ = n2 := hbd n2 hn2
  let g : (Σ _ : ℕ, ℕ) → ℝ := fun q => (((q.1).divisors.card : ℝ)) ^ 4 * Kd; have hsum1 : ∑ n ∈ S, ((n.divisors.card : ℝ)) ^ 4 ≤ ∑ q ∈ T, g q := by
    apply Finset.sum_le_sum_of_injOn e hinj hmapimg
    · intro n hn; exact hfn n hn
    · intro q hq _; positivity
  have hsigma : ∑ q ∈ T, g q = ∑ b ∈ Bset, (((b.divisors.card : ℝ)) ^ 4 * (Kd * (((Tfun b).card : ℕ) : ℝ))) := by
    dsimp only [T, g]; rw [Finset.sum_sigma]; apply Finset.sum_congr rfl; intro b hb; have hconst : ∀ s ∈ Tfun b, g (Sigma.mk b s) = ((b.divisors.card : ℝ)) ^ 4 * Kd := by intro s hs; dsimp only [g]
    calc ∑ x ∈ Tfun b, g (Sigma.mk b x) = ∑ x ∈ Tfun b, ((b.divisors.card : ℝ)) ^ 4 * Kd := Finset.sum_congr rfl (by intro s hs; exact hconst s hs)
      _ = ((b.divisors.card : ℝ)) ^ 4 * Kd * ((Tfun b).card : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul]; ring
      _ = ((b.divisors.card : ℝ)) ^ 4 * (Kd * ((Tfun b).card : ℝ)) := by ring
  have hbound : ∑ b ∈ Bset, (((b.divisors.card : ℝ)) ^ 4 * (Kd * (((Tfun b).card : ℕ) : ℝ))) ≤ ∑ b ∈ Bset, (((b.divisors.card : ℝ)) ^ 4 * (Kd * (2 * ((y : ℝ) / (b : ℝ) + 1) / Real.log u + u * (1 + Real.log u) ^ 3))) := by
    apply Finset.sum_le_sum; intro b hb; have hbpos : 0 < b := by have := hbB1 b hb; omega
    have hbR : (0 : ℝ) < b := by exact_mod_cast hbpos
    have hAB : (x - y) / b ≤ x / b := Nat.div_le_div_right (Nat.sub_le x y); have hroug := rough_count_le_u9x2k ((x - y) / b) (x / b) hAB hu2; have hleT : ((Tfun b).card : ℝ) ≤ 2 * ((((x / b) - ((x - y) / b) : ℕ)) : ℝ) / Real.log u + u * (1 + Real.log u) ^ 3 := by simpa only [Tfun] using hroug
    have hdiff : ((((x / b) - ((x - y) / b) : ℕ)) : ℝ) ≤ (y : ℝ) / (b : ℝ) + 1 := by
      have hmult := card_dvd_window_le_u9x2k x y b hyx hbpos; have hcardmul : (((Finset.Ioc (x - y) x).filter (fun n => b ∣ n)).card : ℝ) = (((x / b) - ((x - y) / b) : ℕ) : ℝ) := by rw [card_multiples_Ioc_u9x2k (x - y) x b (by omega) hbpos]
      rwa [← hcardmul]
    have hle2 : 2 * ((((x / b) - ((x - y) / b) : ℕ)) : ℝ) / Real.log u ≤ 2 * ((y : ℝ) / (b : ℝ) + 1) / Real.log u := by apply div_le_div_of_nonneg_right _ hlogu.le; linarith
    have hcardle : ((Tfun b).card : ℝ) ≤ 2 * ((y : ℝ) / (b : ℝ) + 1) / Real.log u + u * (1 + Real.log u) ^ 3 := by linarith
    calc (((b.divisors.card : ℝ)) ^ 4 * (Kd * (((Tfun b).card : ℕ) : ℝ)))
        = (((b.divisors.card : ℝ)) ^ 4 * Kd) * ((Tfun b).card : ℝ) := by ring
      _ ≤ (((b.divisors.card : ℝ)) ^ 4 * Kd) * (2 * ((y : ℝ) / (b : ℝ) + 1) / Real.log u + u * (1 + Real.log u) ^ 3) := mul_le_mul_of_nonneg_left hcardle (by positivity)
      _ = (((b.divisors.card : ℝ)) ^ 4) * (Kd * (2 * ((y : ℝ) / (b : ℝ) + 1) / Real.log u + u * (1 + Real.log u) ^ 3)) := by ring
  calc ∑ n ∈ S, ((n.divisors.card : ℝ)) ^ 4
      ≤ ∑ q ∈ T, g q := hsum1
    _ = ∑ b ∈ Bset, (((b.divisors.card : ℝ)) ^ 4 * (Kd * (((Tfun b).card : ℕ) : ℝ))) := hsigma
    _ ≤ ∑ b ∈ Bset, (((b.divisors.card : ℝ)) ^ 4 * (Kd * (2 * ((y : ℝ) / (b : ℝ) + 1) / Real.log u + u * (1 + Real.log u) ^ 3))) := hbound
    _ = Kd * ∑ b ∈ Bset, (((b.divisors.card : ℝ)) ^ 4 * (2 * ((y : ℝ) / (b : ℝ) + 1) / Real.log u + u * (1 + Real.log u) ^ 3)) := by rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro b hb; ring
private lemma classIII_count_le_u9x2k
    (x y : ℕ) (z sqz w : ℝ) (B D : ℕ → ℕ) (S : Finset ℕ)
    (hyx : y ≤ x)
    (hzsqz : z = sqz ^ 2)
    (hsqz1 : 1 ≤ sqz)
    (hlogz1 : 1 ≤ Real.log z)
    (hwlog : 2 ≤ Real.log w)
    (hS : ∀ n ∈ S, n ∈ Finset.Ioc (x - y) x)
    (hb1 : ∀ n ∈ S, 1 ≤ B n)
    (hbz : ∀ n ∈ S, (B n : ℝ) ≤ z)
    (hbd : ∀ n ∈ S, B n * D n = n)
    (hbgt : ∀ n ∈ S, sqz < (B n : ℝ))
    (hqlo : ∀ n ∈ S, 1 ≤ Nat.minFac (D n))
    (hqle : ∀ n ∈ S, (Nat.minFac (D n) : ℝ) ≤ w)
    (hqprime : ∀ n ∈ S, (Nat.minFac (D n)).Prime)
    (hallpr : ∀ n ∈ S, ∀ p : ℕ, p.Prime → p ∣ B n → p < Nat.minFac (D n))
    (Csm Crp : ℝ) (hCsm0 : 0 ≤ Csm) (hCrp0 : 0 ≤ Crp)
    (hsmooth : ∀ N U : ℕ, 1 ≤ N → 2 ≤ U → (((Finset.Icc 1 N).filter (fun n => ∀ p : ℕ, p.Prime → p ∣ n → p ≤ U)).card : ℝ)
        ≤ Csm * (N : ℝ) ^ (1 / 3 : ℝ) * Real.exp (5 * (∑ p ∈ (Finset.Icc 1 U).filter Nat.Prime, ((p : ℝ) ^ (1 / 3 : ℝ))⁻¹)))
    (hrpows : ∀ N : ℕ, 2 ≤ N → ∑ p ∈ (Finset.Icc 1 N).filter Nat.Prime, ((p : ℝ) ^ (1 / 3 : ℝ))⁻¹
        ≤ Crp * (Real.log N * (N : ℝ) ^ (2 / 3 : ℝ)))
    (hfloorw2 : 2 ≤ Nat.floor w)
    (hfloorz1 : 1 ≤ Nat.floor z)
    (hsmall : 5 * Crp * (Real.log w * w ^ (2 / 3 : ℝ)) ≤ Real.log z / 24) :
    ((S.card : ℕ) : ℝ) ≤ 2 * Csm * ((y : ℝ) * z ^ (-(1 / 8) : ℝ) + z ^ (3 / 8 : ℝ)) := by
  classical
  have hzpos : 0 < z := by rw [hzsqz]; positivity
  have hsqzpos : 0 < sqz := by linarith
  have hwpos : 0 < w := by by_contra hw; push Not at hw; rw [Nat.floor_of_nonpos hw] at hfloorw2; omega
  let Bset : Finset ℕ := (Finset.Ioc (Nat.floor sqz) (Nat.floor z)).filter
    (fun b => ∀ p : ℕ, p.Prime → p ∣ b → (p : ℝ) ≤ w)
  have hBsetCard : ((Bset.card : ℕ) : ℝ) ≤ Csm * z ^ (3 / 8 : ℝ) := by
    have hsubcard : ((Bset.card : ℕ) : ℝ) ≤ (((Finset.Icc 1 (Nat.floor z)).filter
          (fun n => ∀ p : ℕ, p.Prime → p ∣ n → p ≤ Nat.floor w)).card : ℝ) := by
      have hsub : Bset ⊆ (Finset.Icc 1 (Nat.floor z)).filter
          (fun n => ∀ p : ℕ, p.Prime → p ∣ n → p ≤ Nat.floor w) := by
        intro b hb; have hmem := Finset.mem_filter.mp hb; have hI := Finset.mem_Ioc.mp hmem.1; refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, hI.2⟩, ?_⟩
        intro p hp hpb; exact Nat.le_floor (hmem.2 p hp hpb)
      exact_mod_cast Finset.card_le_card hsub
    have hs := hsmooth (Nat.floor z) (Nat.floor w) hfloorz1 hfloorw2; have hlogw_le : Real.log (Nat.floor w : ℝ) ≤ Real.log w := Real.log_le_log (by exact_mod_cast (by omega : 0 < Nat.floor w)) (Nat.floor_le hwpos.le); have hflo2 : (0 : ℝ) ≤ Real.log (Nat.floor w : ℝ) := by apply Real.log_nonneg; exact_mod_cast (by omega : 1 ≤ Nat.floor w)
    have hfl_ge2 : 2 ≤ Nat.floor w := hfloorw2; have hsum1 : ∑ p ∈ (Finset.Icc 1 (Nat.floor w)).filter Nat.Prime, ((p : ℝ) ^ (1 / 3 : ℝ))⁻¹ ≤ ∑ p ∈ (Finset.Icc 1 (Nat.floor w)).filter Nat.Prime, ((p : ℝ) ^ (1 / 3 : ℝ))⁻¹ := le_rfl; have hflpow : (Real.log (Nat.floor w : ℝ)) * ((Nat.floor w : ℝ) ^ (2 / 3 : ℝ)) ≤ Real.log w * w ^ (2 / 3 : ℝ) := by have h1 : (Real.log (Nat.floor w : ℝ)) ≤ Real.log w := hlogw_le; have h2 : ((Nat.floor w : ℝ) ^ (2 / 3 : ℝ)) ≤ w ^ (2 / 3 : ℝ) := Real.rpow_le_rpow (by positivity) (Nat.floor_le hwpos.le) (by norm_num); exact mul_le_mul h1 h2 (by positivity) (by linarith)
    have hrp := hrpows (Nat.floor w) hfloorw2; have hsumle : ∑ p ∈ (Finset.Icc 1 (Nat.floor w)).filter Nat.Prime, ((p : ℝ) ^ (1 / 3 : ℝ))⁻¹ ≤ Crp * (Real.log w * w ^ (2 / 3 : ℝ)) := hrp.trans (mul_le_mul_of_nonneg_left hflpow hCrp0); have hexp_le : Real.exp (5 * (∑ p ∈ (Finset.Icc 1 (Nat.floor w)).filter Nat.Prime, ((p : ℝ) ^ (1 / 3 : ℝ))⁻¹)) ≤ z ^ (1 / 24 : ℝ) := by
      have h1 : 5 * (∑ p ∈ (Finset.Icc 1 (Nat.floor w)).filter Nat.Prime, ((p : ℝ) ^ (1 / 3 : ℝ))⁻¹) ≤ Real.log z / 24 := by have := mul_le_mul_of_nonneg_left hsumle (by norm_num : (0 : ℝ) ≤ 5); linarith [hsmall]
      calc Real.exp (5 * ∑ p ∈ (Finset.Icc 1 (Nat.floor w)).filter Nat.Prime, ((p : ℝ) ^ (1 / 3 : ℝ))⁻¹)
          ≤ Real.exp (Real.log z / 24) := Real.exp_le_exp.mpr h1
        _ = z ^ (1 / 24 : ℝ) := by rw [Real.rpow_def_of_pos hzpos]; ring_nf
    have hN : ((Nat.floor z : ℕ) : ℝ) ≤ z := Nat.floor_le hzpos.le; have hNpow : ((Nat.floor z : ℕ) : ℝ) ^ (1 / 3 : ℝ) ≤ z ^ (1 / 3 : ℝ) := Real.rpow_le_rpow (Nat.cast_nonneg _) hN (by norm_num); have h2 : ((Finset.Icc 1 (Nat.floor z)).filter
          (fun n => ∀ p : ℕ, p.Prime → p ∣ n → p ≤ Nat.floor w)).card ≤ Csm * z ^ (3 / 8 : ℝ) := by
      refine (hs.trans ?_)
      have hposC : (0 : ℝ) ≤ Csm := hCsm0
      calc Csm * ((Nat.floor z : ℕ) : ℝ) ^ (1 / 3 : ℝ) * Real.exp (5 * (∑ p ∈ (Finset.Icc 1 (Nat.floor w)).filter Nat.Prime, ((p : ℝ) ^ (1 / 3 : ℝ))⁻¹))
          ≤ Csm * ((Nat.floor z : ℕ) : ℝ) ^ (1 / 3 : ℝ) * z ^ (1 / 24 : ℝ) := by apply mul_le_mul_of_nonneg_left hexp_le; positivity
        _ ≤ Csm * z ^ (1 / 3 : ℝ) * z ^ (1 / 24 : ℝ) := by apply mul_le_mul_of_nonneg_right _ (by positivity); exact mul_le_mul_of_nonneg_left hNpow hCsm0
        _ = Csm * z ^ (3 / 8 : ℝ) := by rw [mul_assoc, ← Real.rpow_add hzpos]; congr 2; norm_num
    exact_mod_cast hsubcard.trans (by exact_mod_cast h2)
  have hcount : ((S.card : ℕ) : ℝ) ≤ ((Bset.card : ℕ) : ℝ) * ((y : ℝ) / sqz + 1) := by
    let bmap : ℕ → ℕ := fun n => B n; have hmaps : (S : Set ℕ).MapsTo bmap Bset := by
      intro n hn; have hI := Finset.mem_Ioc.mp (hS n hn); have hbgt := hbgt n hn; have hbzR := hbz n hn; have hbfloor : B n ≤ Nat.floor z := Nat.le_floor hbzR; have hbfloor_gt : Nat.floor sqz < B n := by
        have hle : sqz < (B n : ℝ) := hbgt; by_contra hnot; push Not at hnot; have : (B n : ℝ) ≤ (Nat.floor sqz : ℝ) := by exact_mod_cast hnot
        have hfl : (Nat.floor sqz : ℝ) ≤ sqz := Nat.floor_le hsqzpos.le; linarith
      refine Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨hbfloor_gt, hbfloor⟩, ?_⟩
      intro p hp hpb; have hle := hallpr n hn p hp hpb; have hleR : (p : ℝ) ≤ (Nat.minFac (D n) : ℝ) := by exact_mod_cast (le_of_lt hle)
      exact hleR.trans (hqle n hn)
    have hcardfiber := Finset.card_eq_sum_card_fiberwise hmaps; have hcastCard : ((S.card : ℕ) : ℝ) = ∑ b ∈ Bset, ((((S.filter (fun n => bmap n = b)).card : ℕ)) : ℝ) := by rw [hcardfiber]; simp only [Nat.cast_sum]
    have hfib : ∀ b ∈ Bset, (((S.filter (fun n => bmap n = b)).card : ℕ) : ℝ) ≤ (y : ℝ) / (b : ℝ) + 1 := by
      intro b hb; have hbpos : 0 < b := by have hI := Finset.mem_Ioc.mp (Finset.mem_filter.mp hb).1; omega
      have hsub : S.filter (fun n => bmap n = b) ⊆
          (Finset.Ioc (x - y) x).filter (fun n => b ∣ n) := by
        intro n hn; have hnf := Finset.mem_filter.mp hn; have hbn : B n = b := hnf.2; refine Finset.mem_filter.mpr ⟨hS n hnf.1, ?_⟩
        rw [← hbd n hnf.1, hbn]; exact dvd_mul_right b (D n)
      have hcardle : ((S.filter (fun n => bmap n = b)).card : ℕ) ≤ ((Finset.Ioc (x - y) x).filter (fun n => b ∣ n)).card := Finset.card_le_card hsub; have hcast : (((S.filter (fun n => bmap n = b)).card : ℕ) : ℝ) ≤ (((Finset.Ioc (x - y) x).filter (fun n => b ∣ n)).card : ℝ) := by exact_mod_cast hcardle
      exact hcast.trans (card_dvd_window_le_u9x2k x y b hyx hbpos)
    calc ((S.card : ℕ) : ℝ) = ∑ b ∈ Bset, (((S.filter (fun n => bmap n = b)).card : ℕ) : ℝ) := hcastCard
      _ ≤ ∑ b ∈ Bset, ((y : ℝ) / (b : ℝ) + 1) := Finset.sum_le_sum hfib
      _ ≤ ∑ b ∈ Bset, ((y : ℝ) / sqz + 1) := by
          apply Finset.sum_le_sum; intro b hb; have hbgt : sqz < (b : ℝ) := by
            have hI := Finset.mem_Ioc.mp (Finset.mem_filter.mp hb).1; have hle : (Nat.floor sqz : ℝ) < (b : ℝ) := by exact_mod_cast hI.1
            have hle2 : (Nat.floor sqz : ℝ) + 1 ≤ (b : ℝ) := by exact_mod_cast (by omega : Nat.floor sqz + 1 ≤ b)
            have hfl : sqz < (Nat.floor sqz : ℝ) + 1 := Nat.lt_floor_add_one sqz; linarith
          have hbpos : (0 : ℝ) < b := by linarith
          have hdiv : (y : ℝ) / (b : ℝ) ≤ (y : ℝ) / sqz := by rw [div_eq_mul_inv, div_eq_mul_inv]; apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg y); exact inv_anti₀ hsqzpos hbgt.le
          linarith
      _ = ((Bset.card : ℕ) : ℝ) * ((y : ℝ) / sqz + 1) := by rw [Finset.sum_const, nsmul_eq_mul]
  have hsqeq : sqz = z ^ (1 / 2 : ℝ) := by rw [hzsqz]; rw [← Real.rpow_natCast sqz 2, ← Real.rpow_mul hsqzpos.le]; norm_num
  have hsqinv : sqz⁻¹ = z ^ (-(1 / 2) : ℝ) := by rw [hsqeq, ← Real.rpow_neg hzpos.le]
  have hpowcomb : z ^ (3 / 8 : ℝ) * sqz⁻¹ = z ^ (-(1 / 8) : ℝ) := by rw [hsqinv, ← Real.rpow_add hzpos]; congr 1; norm_num
  have hcount' : ((S.card : ℕ) : ℝ) ≤ Csm * (y : ℝ) * z ^ (-(1 / 8) : ℝ) + Csm * z ^ (3 / 8 : ℝ) := by
    have h1 := hcount; have h2 := hBsetCard; have hsqpos : 0 < sqz := hsqzpos; have hy0 : (0 : ℝ) ≤ y := Nat.cast_nonneg y; have hposB : 0 ≤ ((y : ℝ) / sqz + 1) := by positivity
    calc ((S.card : ℕ) : ℝ) ≤ ((Bset.card : ℕ) : ℝ) * ((y : ℝ) / sqz + 1) := hcount
      _ ≤ (Csm * z ^ (3 / 8 : ℝ)) * ((y : ℝ) / sqz + 1) := mul_le_mul_of_nonneg_right hBsetCard hposB
      _ = Csm * ((z ^ (3 / 8 : ℝ) * (y : ℝ)) * sqz⁻¹ + z ^ (3 / 8 : ℝ)) := by field_simp
      _ = Csm * ((y : ℝ) * (z ^ (3 / 8 : ℝ) * sqz⁻¹) + z ^ (3 / 8 : ℝ)) := by ring
      _ = Csm * ((y : ℝ) * z ^ (-(1 / 8) : ℝ) + z ^ (3 / 8 : ℝ)) := by rw [hpowcomb]
      _ = Csm * (y : ℝ) * z ^ (-(1 / 8) : ℝ) + Csm * z ^ (3 / 8 : ℝ) := by ring
  have hz38 : 0 ≤ z ^ (3 / 8 : ℝ) := by positivity
  have hz18 : 0 ≤ z ^ (-(1 / 8) : ℝ) := by positivity
  have hy0 : (0 : ℝ) ≤ y := Nat.cast_nonneg y; linarith [hcount']
private lemma eventually_const_mul_log_pow_le_rpow_u9x2k (k : ℕ) {c e : ℝ}
    (he : 0 < e) (hc : 0 < c) :
    ∀ᶠ X : ℝ in atTop, c * (1 + Real.log X) ^ k ≤ X ^ e := by
  let e1 : ℝ := e / 4; have he1 : 0 < e1 := by positivity
  have hpow := eventually_log_pow_le_u9x2k k he1; have hlog1 : ∀ᶠ X : ℝ in atTop, (1 : ℝ) ≤ Real.log X := Real.tendsto_log_atTop.eventually_ge_atTop 1; have hrge : ∀ᶠ X : ℝ in atTop, c * (2 : ℝ) ^ k ≤ X ^ (e - e1) := by have htop : Tendsto (fun X : ℝ => X ^ (e - e1)) atTop atTop := tendsto_rpow_atTop (by simp only [e1]; linarith); exact htop.eventually_ge_atTop (c * (2 : ℝ) ^ k)
  filter_upwards [hpow, hlog1, hrge, eventually_ge_atTop (1 : ℝ)] with X hX1 hX2 hX3 hX4
  have hlog0 : 0 ≤ Real.log X := by linarith
  have habs : (1 + Real.log X) ^ k ≤ (2 * Real.log X) ^ k := by apply pow_le_pow_left₀ (by linarith); linarith
  have h2 : (2 * Real.log X) ^ k = (2 : ℝ) ^ k * (Real.log X) ^ k := by rw [mul_pow]
  have hstep : c * (1 + Real.log X) ^ k ≤ c * ((2 : ℝ) ^ k * X ^ e1) := by
    have h1 : (1 + Real.log X) ^ k ≤ (2 : ℝ) ^ k * X ^ e1 := by
      calc (1 + Real.log X) ^ k ≤ (2 * Real.log X) ^ k := habs
        _ = (2 : ℝ) ^ k * (Real.log X) ^ k := h2
        _ ≤ (2 : ℝ) ^ k * X ^ e1 := by apply mul_le_mul_of_nonneg_left hX1 (by positivity)
    exact mul_le_mul_of_nonneg_left h1 hc.le
  have hXe : X ^ e = X ^ (e - e1) * X ^ e1 := by rw [← Real.rpow_add (by linarith : (0 : ℝ) < X)]; congr 1; ring
  calc c * (1 + Real.log X) ^ k ≤ c * ((2 : ℝ) ^ k * X ^ e1) := hstep
    _ = (c * (2 : ℝ) ^ k) * X ^ e1 := by ring
    _ ≤ X ^ (e - e1) * X ^ e1 := by apply mul_le_mul_of_nonneg_right hX3 (by positivity)
    _ = X ^ e := hXe.symm
private lemma eventual_wcond_u9x2k (Crp : ℝ) (hCrp0 : 0 ≤ Crp) :
    ∀ᶠ x : ℕ in atTop, let L := Real.log (x : ℝ); let w := L * Real.log L
      5 * Crp * (Real.log w * w ^ (2 / 3 : ℝ)) ≤ L / 20000 := by
  have hlognat : Tendsto (fun x : ℕ => Real.log (x : ℝ)) atTop atTop := Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop; have hlogL_le : ∀ᶠ x : ℕ in atTop, Real.log (Real.log (x : ℝ)) ≤ (Real.log (x : ℝ)) ^ (1 / 100 : ℝ) := by
    simpa only [one_mul] using
      (hlognat.eventually (eventually_log_le_mul_rpow_u9x2k (r := 1 / 100) (c := 1)
        (by norm_num) (by norm_num)))
  have hLbig : ∀ᶠ x : ℕ in atTop, 256 ≤ Real.log (x : ℝ) := hlognat.eventually_ge_atTop 256; have hlogLbig : ∀ᶠ x : ℕ in atTop, 2 ≤ Real.log (Real.log (x : ℝ)) := by have hcomp : Tendsto (fun x : ℕ => Real.log (Real.log (x : ℝ))) atTop atTop := Real.tendsto_log_atTop.comp hlognat; exact hcomp.eventually_ge_atTop 2
  have hpowbig : ∀ᶠ x : ℕ in atTop, 20000 * (5 * Crp * (101 / 100 : ℝ)) ≤ (Real.log (x : ℝ)) ^ (19 / 60 : ℝ) := by have htop : Tendsto (fun X : ℝ => X ^ (19 / 60 : ℝ)) atTop atTop := tendsto_rpow_atTop (by norm_num); exact hlognat.eventually (htop.eventually_ge_atTop (20000 * (5 * Crp * (101 / 100 : ℝ))))
  filter_upwards [hlogL_le, hLbig, hlogLbig, hpowbig, eventually_ge_atTop (2 : ℕ)] with x h1 h2 h3 h4 hx2
  have hxpos : (0 : ℝ) < x := by exact_mod_cast (by omega : 0 < x)
  have hLpos : 0 < Real.log (x : ℝ) := by linarith
  have hlogLpos : 0 < Real.log (Real.log (x : ℝ)) := by linarith
  have hL1 : 1 ≤ Real.log (x : ℝ) := by linarith
  have hpowpos : 0 < (Real.log (x : ℝ)) ^ (1 / 100 : ℝ) := Real.rpow_pos_of_pos hLpos _; set L := Real.log (x : ℝ) with hLdef; set L' := Real.log L with hL'def; set w := L * L' with hwdef; have hwpos : 0 < w := mul_pos hLpos hlogLpos; have hwle : w ≤ L ^ (101 / 100 : ℝ) := by
    have hL'le := h1; have hL1r : L ≤ L ^ (1 : ℝ) := by rw [Real.rpow_one]
    calc w = L * L' := rfl
      _ ≤ L * L ^ (1 / 100 : ℝ) := mul_le_mul_of_nonneg_left hL'le hLpos.le
      _ = L ^ (1 : ℝ) * L ^ (1 / 100 : ℝ) := by rw [Real.rpow_one]
      _ = L ^ ((1 : ℝ) + 1 / 100) := (Real.rpow_add hLpos _ _).symm
      _ = L ^ (101 / 100 : ℝ) := by norm_num
  have hwle_pos : 0 < L ^ (101 / 100 : ℝ) := Real.rpow_pos_of_pos hLpos _; have hlogw_le : Real.log w ≤ Real.log (L ^ (101 / 100 : ℝ)) := Real.log_le_log hwpos hwle; have hlogw_eq : Real.log (L ^ (101 / 100 : ℝ)) = (101 / 100 : ℝ) * L' := by rw [Real.log_rpow hLpos]
  have hw23_le : w ^ (2 / 3 : ℝ) ≤ (L ^ (101 / 100 : ℝ)) ^ (2 / 3 : ℝ) := Real.rpow_le_rpow hwpos.le hwle (by norm_num); have hw23_eq : (L ^ (101 / 100 : ℝ)) ^ (2 / 3 : ℝ) = L ^ (101 / 150 : ℝ) := by rw [← Real.rpow_mul hLpos.le]; norm_num
  have hlogw_le' : Real.log w ≤ (101 / 100 : ℝ) * L ^ (1 / 100 : ℝ) := by rw [hlogw_eq] at hlogw_le; exact hlogw_le.trans (mul_le_mul_of_nonneg_left h1 (by norm_num))
  have hprod : Real.log w * w ^ (2 / 3 : ℝ) ≤ (101 / 100 : ℝ) * L ^ (41 / 60 : ℝ) := by
    have hw1 : 1 ≤ w := by
      have : 1 ≤ L := hL1; have : 1 ≤ L' := by linarith
      rw [hwdef]; nlinarith
    have hlogw0 : 0 ≤ Real.log w := Real.log_nonneg hw1
    calc Real.log w * w ^ (2 / 3 : ℝ)
        ≤ ((101 / 100 : ℝ) * L ^ (1 / 100 : ℝ)) * (L ^ (101 / 150 : ℝ)) := by apply mul_le_mul hlogw_le' (hw23_le.trans_eq hw23_eq) (by positivity); positivity
      _ = (101 / 100 : ℝ) * (L ^ (1 / 100 : ℝ) * L ^ (101 / 150 : ℝ)) := by ring
      _ = (101 / 100 : ℝ) * L ^ ((1 / 100 : ℝ) + 101 / 150) := by rw [Real.rpow_add hLpos]
      _ = (101 / 100 : ℝ) * L ^ (41 / 60 : ℝ) := by norm_num
  have h5 : 5 * Crp * (Real.log w * w ^ (2 / 3 : ℝ)) ≤ 5 * Crp * ((101 / 100 : ℝ) * L ^ (41 / 60 : ℝ)) := by apply mul_le_mul_of_nonneg_left hprod (by positivity)
  have hLsplit : L = L ^ (41 / 60 : ℝ) * L ^ (19 / 60 : ℝ) := by
    rw [← Real.rpow_add hLpos]; have : (41 / 60 : ℝ) + 19 / 60 = 1 := by norm_num
    rw [this, Real.rpow_one]
  have hbound : 5 * Crp * ((101 / 100 : ℝ) * L ^ (41 / 60 : ℝ)) ≤ L / 20000 := by
    have h121 : 20000 * (5 * Crp * (101 / 100 : ℝ)) ≤ L ^ (19 / 60 : ℝ) := h4
    calc 5 * Crp * ((101 / 100 : ℝ) * L ^ (41 / 60 : ℝ))
        = (5 * Crp * (101 / 100 : ℝ)) * L ^ (41 / 60 : ℝ) := by ring
      _ = (1 / 20000 : ℝ) * (20000 * (5 * Crp * (101 / 100 : ℝ))) * L ^ (41 / 60 : ℝ) := by ring
      _ ≤ (1 / 20000 : ℝ) * L ^ (19 / 60 : ℝ) * L ^ (41 / 60 : ℝ) := by apply mul_le_mul_of_nonneg_right _ (by positivity); apply mul_le_mul_of_nonneg_left h121 (by norm_num)
      _ = L / 20000 := by
          rw [mul_assoc, ← Real.rpow_add hLpos]; have : (19 / 60 : ℝ) + 41 / 60 = 1 := by norm_num
          rw [this, Real.rpow_one]; ring
  exact h5.trans hbound
private lemma shiu_main_ev_u9x2k :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ x : ℕ in atTop, ∀ y : ℕ, y ≤ x → x ≤ y ^ 20 → ∑ n ∈ Finset.Ioc (x - y) x, ((n.divisors.card : ℝ)) ^ 4
        ≤ C * (y : ℝ) * (Real.log x) ^ 16 := by
  obtain ⟨K, hK0, hKf⟩ := exists_dvd_card_four_le_rpow_u9x2k; obtain ⟨Cran, hCranpos, hRanE⟩ := rankin_smooth_sum_le_u9x2k; obtain ⟨Csm, hCsmpos, hSmooth⟩ := rankin_smooth_count_le_u9x2k; obtain ⟨Crp, hCrp0, hRpow⟩ := sum_prime_rpow_neg_third_le_u9x2k; obtain ⟨Cv8, hCv80, hV8⟩ := rankin_weight_sum_le_u9x2k ((16 : ℝ) ^ 400) (by positivity); rw [Filter.eventually_atTop] at hRanE; obtain ⟨Z1, hZ1⟩ := hRanE; let cI : ℝ := (16 : ℝ) ^ 400 * (2 : ℝ) ^ 21; let cII : ℝ := (K + 1) ^ 2 * (100 / Real.log 2); let cIII : ℝ := 100 * (K + 1) * (Csm + 1); let cIV : ℝ := Cran * Real.exp 192 * (Cv8 + 1) * 1000; let cSm : ℝ := 1000; let Cmain : ℝ := cI + cII + cIII + cIV + cSm + 1; have hlog2pos : 0 < Real.log 2 := Real.log_pos (by norm_num); have hlog2le1 : Real.log 2 ≤ 1 := by have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2); linarith
  have hcI0 : 0 ≤ cI := by positivity
  have hcII0 : 0 ≤ cII := by positivity
  have hcIII0 : 0 ≤ cIII := by positivity
  have hcIV0 : 0 ≤ cIV := by positivity
  have hcSm0 : 0 ≤ cSm := by positivity
  have hCmain0 : 0 ≤ Cmain := by positivity
  refine ⟨Cmain, hCmain0, ?_⟩
  have hlognat : Tendsto (fun x : ℕ => Real.log (x : ℝ)) atTop atTop := Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop; have hloglog : Tendsto (fun x : ℕ => Real.log (Real.log (x : ℝ))) atTop atTop := Real.tendsto_log_atTop.comp hlognat; have e1 : ∀ᶠ x : ℕ in atTop, 2 ≤ x := eventually_ge_atTop 2; have e2 : ∀ᶠ x : ℕ in atTop, 4096 ≤ Real.log (x : ℝ) := hlognat.eventually_ge_atTop 4096; have e3 : ∀ᶠ x : ℕ in atTop, 2 ≤ Real.log (Real.log (x : ℝ)) := hloglog.eventually_ge_atTop 2; have e4 : ∀ᶠ x : ℕ in atTop, (1 + Real.log (x : ℝ)) ^ 19 ≤ (x : ℝ) ^ (17 / 400 : ℝ) := by
    simpa only [one_mul] using
      (tendsto_natCast_atTop_atTop.eventually
        (eventually_const_mul_log_pow_le_rpow_u9x2k (c := 1) 19
          (by norm_num : (0 : ℝ) < 17 / 400) (by norm_num)))
  have e5 : ∀ᶠ x : ℕ in atTop, (1 + Real.log (x : ℝ)) ^ 19 ≤ (x : ℝ) ^ (13 / 300 : ℝ) := by
    simpa only [one_mul] using
      (tendsto_natCast_atTop_atTop.eventually
        (eventually_const_mul_log_pow_le_rpow_u9x2k (c := 1) 19
          (by norm_num : (0 : ℝ) < 13 / 300) (by norm_num)))
  have e6 : ∀ᶠ x : ℕ in atTop, (1 + Real.log (x : ℝ)) ^ 16 ≤ (x : ℝ) ^ (9 / 200 : ℝ) := by
    simpa only [one_mul] using
      (tendsto_natCast_atTop_atTop.eventually
        (eventually_const_mul_log_pow_le_rpow_u9x2k (c := 1) 16
          (by norm_num : (0 : ℝ) < 9 / 200) (by norm_num)))
  have e7 : ∀ᶠ x : ℕ in atTop, 5 * Crp * (Real.log (Real.log (x : ℝ) * Real.log (Real.log (x : ℝ))) * (Real.log (x : ℝ) * Real.log (Real.log (x : ℝ))) ^ (2 / 3 : ℝ)) ≤ Real.log (x : ℝ) / 20000 := by simpa only using eventual_wcond_u9x2k Crp hCrp0
  have e8 : ∀ᶠ x : ℕ in atTop, max (2 : ℝ) (Z1 ^ 200) ≤ (x : ℝ) := by
    have hev := eventually_ge_atTop (Nat.ceil (max (2 : ℝ) (Z1 ^ 200)) : ℕ)
    filter_upwards [hev] with x hx
    have hceil : max (2 : ℝ) (Z1 ^ 200) ≤ (Nat.ceil (max (2 : ℝ) (Z1 ^ 200)) : ℝ) := Nat.le_ceil _; have hx' : (Nat.ceil (max (2 : ℝ) (Z1 ^ 200)) : ℝ) ≤ (x : ℝ) := by exact_mod_cast hx
    exact hceil.trans hx'
  filter_upwards [e1, e2, e3, e4, e5, e6, e7, e8] with x hx2 hL256 hLL2 hcut17 hcut13 hsmall4 hwcond hZx
  intro y hyx hxy
  classical
  have hy2 : 2 ≤ y := by
    by_contra hnot; push Not at hnot; have : y ^ 20 ≤ 1 := by have := Nat.pow_le_pow_left (by omega : y ≤ 1) 20; simpa using this
    omega
  have hx1 : 1 ≤ x := by omega
  have hy1 : 1 ≤ y := by omega
  have hxRpos : (0 : ℝ) < x := by exact_mod_cast (by omega : 0 < x)
  have hyRpos : (0 : ℝ) < y := by exact_mod_cast (by omega : 0 < y)
  have hxR2 : (2 : ℝ) ≤ x := by exact_mod_cast hx2
  have hZx2 : (2 : ℝ) ≤ x := le_trans (le_max_left _ _) hZx; have hZx30 : Z1 ^ 200 ≤ (x : ℝ) := le_trans (le_max_right _ _) hZx; set Lx : ℝ := Real.log (x : ℝ) with hLxdef; have hLxpos : 0 < Lx := by linarith
  have hlogLpos : 0 < Real.log Lx := by linarith
  have hlogL2 : 2 ≤ Real.log Lx := hLL2; set z : ℝ := (y : ℝ) ^ (1 / 10 : ℝ) with hzdef; set sqz : ℝ := z ^ (1 / 2 : ℝ) with hsqzdef; have hzpos : 0 < z := Real.rpow_pos_of_pos hyRpos _; have hsqzpos : 0 < sqz := by rw [hsqzdef]; exact Real.rpow_pos_of_pos hzpos _
  have hy_le_xR : (y : ℝ) ≤ (x : ℝ) := by exact_mod_cast hyx
  have hlogy_le : Real.log (y : ℝ) ≤ Lx := Real.log_le_log hyRpos hy_le_xR; have hlogy_ge : Lx / 20 ≤ Real.log (y : ℝ) := by
    have hxyR : (x : ℝ) ≤ (y : ℝ) ^ 20 := by exact_mod_cast hxy
    have : Real.log (x : ℝ) ≤ Real.log ((y : ℝ) ^ 20) := Real.log_le_log hxRpos hxyR; rw [Real.log_pow] at this; push_cast at this; linarith
  have hlogz_eq : Real.log z = Real.log (y : ℝ) / 10 := by rw [hzdef, Real.log_rpow hyRpos]; ring
  have hlogz_low : Lx / 200 ≤ Real.log z := by rw [hlogz_eq]; linarith
  have hlogz_high : Real.log z ≤ Lx / 10 := by rw [hlogz_eq]; linarith
  have hlogz_pos : 0 < Real.log z := by linarith
  have hlogz1 : 1 ≤ Real.log z := by linarith
  have hlogz_le : Real.log z ≤ Lx := by linarith
  have hz1 : 1 ≤ z := by
    have hexp : Real.exp 1 ≤ z := (Real.le_log_iff_exp_le hzpos).mp hlogz1; have h1 : (1 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_two]
    exact le_trans h1 hexp
  have hlogsqz_eq : Real.log sqz = Real.log z / 2 := by rw [hsqzdef, Real.log_rpow hzpos]; ring
  have hsqz2 : 2 ≤ sqz := by
    have hlogsqz_ge1 : (1 : ℝ) ≤ Real.log sqz := by rw [hlogsqz_eq]; linarith
    have hexp : Real.exp 1 ≤ sqz := (Real.le_log_iff_exp_le hsqzpos).mp hlogsqz_ge1; have h2 : (2 : ℝ) ≤ Real.exp 1 := le_of_lt Real.exp_one_gt_two; exact le_trans h2 hexp
  have hsqz1 : 1 ≤ sqz := by linarith
  have hsqz_sq : z = sqz ^ 2 := by rw [hsqzdef, ← Real.rpow_natCast (z ^ (1 / 2 : ℝ)) 2, ← Real.rpow_mul hzpos.le]; norm_num
  have hlogx30 : Lx ≤ 200 * Real.log z := by linarith
  have hy_ge : (x : ℝ) ^ (1 / 20 : ℝ) ≤ (y : ℝ) := by
    have hxyR : (x : ℝ) ≤ (y : ℝ) ^ 20 := by exact_mod_cast hxy
    calc (x : ℝ) ^ (1 / 20 : ℝ) ≤ ((y : ℝ) ^ 20) ^ (1 / 20 : ℝ) := Real.rpow_le_rpow (Nat.cast_nonneg x) hxyR (by norm_num)
      _ = (y : ℝ) := by rw [← Real.rpow_natCast (y : ℝ) 20, ← Real.rpow_mul hyRpos.le]; norm_num
  have hZ1z : Z1 ≤ z := by
    by_cases hZneg : Z1 ≤ 0
    · linarith
    push Not at hZneg; have hx200 : Z1 ≤ (x : ℝ) ^ (1 / 200 : ℝ) := by
      have h1 : (Z1 ^ 200) ^ (1 / 200 : ℝ) ≤ (x : ℝ) ^ (1 / 200 : ℝ) := Real.rpow_le_rpow (by positivity) hZx30 (by norm_num); have h2 : (Z1 ^ 200) ^ (1 / 200 : ℝ) = Z1 := by have hZpos : 0 < Z1 := hZneg; rw [← Real.rpow_natCast Z1 200, ← Real.rpow_mul hZpos.le]; norm_num
      linarith
    have hx200z : (x : ℝ) ^ (1 / 200 : ℝ) ≤ z := by
      calc (x : ℝ) ^ (1 / 200 : ℝ) ≤ ((y : ℝ) ^ 20) ^ (1 / 200 : ℝ) := by
            have hxyR : (x : ℝ) ≤ (y : ℝ) ^ 20 := by exact_mod_cast hxy
            exact Real.rpow_le_rpow (Nat.cast_nonneg x) hxyR (by norm_num)
        _ = z := by rw [hzdef, ← Real.rpow_natCast (y : ℝ) 20, ← Real.rpow_mul hyRpos.le]; congr 1; norm_num
    exact hx200.trans hx200z
  have hz_le_y : z ≤ (y : ℝ) := by have h1 : z = Real.exp (Real.log z) := (Real.exp_log hzpos).symm; have h2 : (y : ℝ) = Real.exp (Real.log (y : ℝ)) := (Real.exp_log hyRpos).symm; rw [h1, h2]; apply Real.exp_le_exp.mpr; rw [hlogz_eq]; linarith
  have hlogz_le_ly : Real.log z ≤ Real.log (y : ℝ) := by rw [hlogz_eq]; linarith
  have hz32 : z ^ (3 / 2 : ℝ) = (y : ℝ) ^ (3 / 20 : ℝ) := by rw [hzdef, ← Real.rpow_mul hyRpos.le]; congr 1; norm_num
  have hz43 : z ^ (4 / 3 : ℝ) = (y : ℝ) ^ (2 / 15 : ℝ) := by rw [hzdef, ← Real.rpow_mul hyRpos.le]; congr 1; norm_num
  have hpow17 : (1 + Real.log z) ^ 19 ≤ (y : ℝ) ^ (17 / 20 : ℝ) := by
    have h1 : (1 + Real.log z) ^ 19 ≤ (1 + Lx) ^ 19 := pow_le_pow_left₀ (by linarith) (by linarith [hlogz_le]) 19; have h2 : (1 + Lx) ^ 19 ≤ (x : ℝ) ^ (17 / 400 : ℝ) := hcut17; have h3 : (x : ℝ) ^ (17 / 400 : ℝ) ≤ (y : ℝ) ^ (17 / 20 : ℝ) := by
      have hbase : ((x : ℝ) ^ (1 / 20 : ℝ)) ^ (17 / 20 : ℝ) ≤ (y : ℝ) ^ (17 / 20 : ℝ) := Real.rpow_le_rpow (by positivity) hy_ge (by norm_num); have hxe : ((x : ℝ) ^ (1 / 20 : ℝ)) ^ (17 / 20 : ℝ) = (x : ℝ) ^ (17 / 400 : ℝ) := by rw [← Real.rpow_mul (Nat.cast_nonneg x)]; norm_num
      rwa [hxe] at hbase
    exact h1.trans (h2.trans h3)
  have hpow13 : (1 + Real.log z) ^ 19 ≤ (y : ℝ) ^ (13 / 15 : ℝ) := by
    have h1 : (1 + Real.log z) ^ 19 ≤ (1 + Lx) ^ 19 := pow_le_pow_left₀ (by linarith) (by linarith [hlogz_le]) 19; have h2 : (1 + Lx) ^ 19 ≤ (x : ℝ) ^ (13 / 300 : ℝ) := hcut13; have h3 : (x : ℝ) ^ (13 / 300 : ℝ) ≤ (y : ℝ) ^ (13 / 15 : ℝ) := by
      have hbase : ((x : ℝ) ^ (1 / 20 : ℝ)) ^ (13 / 15 : ℝ) ≤ (y : ℝ) ^ (13 / 15 : ℝ) := Real.rpow_le_rpow (by positivity) hy_ge (by norm_num); have hxe : ((x : ℝ) ^ (1 / 20 : ℝ)) ^ (13 / 15 : ℝ) = (x : ℝ) ^ (13 / 300 : ℝ) := by rw [← Real.rpow_mul (Nat.cast_nonneg x)]; norm_num
      rwa [hxe] at hbase
    exact h1.trans (h2.trans h3)
  have hcutI : z ^ (3 / 2 : ℝ) * (1 + Real.log z) ^ 19 ≤ (y : ℝ) := by
    calc z ^ (3 / 2 : ℝ) * (1 + Real.log z) ^ 19
        ≤ (y : ℝ) ^ (3 / 20 : ℝ) * (y : ℝ) ^ (17 / 20 : ℝ) := by rw [hz32]; exact mul_le_mul_of_nonneg_left hpow17 (by positivity)
      _ = (y : ℝ) := by rw [← Real.rpow_add hyRpos]; norm_num
  have hcutIV : z ^ (4 / 3 : ℝ) * (1 + Real.log z) ^ 19 ≤ (y : ℝ) := by
    calc z ^ (4 / 3 : ℝ) * (1 + Real.log z) ^ 19
        ≤ (y : ℝ) ^ (2 / 15 : ℝ) * (y : ℝ) ^ (13 / 15 : ℝ) := by rw [hz43]; exact mul_le_mul_of_nonneg_left hpow13 (by positivity)
      _ = (y : ℝ) := by rw [← Real.rpow_add hyRpos]; norm_num
  have hsmallZ : z * (1 + Real.log z) ^ 16 ≤ (y : ℝ) := by
    have h1 : (1 + Real.log z) ^ 16 ≤ (1 + Lx) ^ 16 := pow_le_pow_left₀ (by linarith) (by linarith [hlogz_le]) 16; have h2 : (1 + Lx) ^ 16 ≤ (x : ℝ) ^ (9 / 200 : ℝ) := hsmall4; have h3 : (x : ℝ) ^ (9 / 200 : ℝ) ≤ (y : ℝ) ^ (9 / 10 : ℝ) := by
      have hbase : ((x : ℝ) ^ (1 / 20 : ℝ)) ^ (9 / 10 : ℝ) ≤ (y : ℝ) ^ (9 / 10 : ℝ) := Real.rpow_le_rpow (by positivity) hy_ge (by norm_num); have hxe : ((x : ℝ) ^ (1 / 20 : ℝ)) ^ (9 / 10 : ℝ) = (x : ℝ) ^ (9 / 200 : ℝ) := by rw [← Real.rpow_mul (Nat.cast_nonneg x)]; norm_num
      rwa [hxe] at hbase
    have h4 : (1 + Real.log z) ^ 16 ≤ (y : ℝ) ^ (9 / 10 : ℝ) := h1.trans (h2.trans h3)
    calc z * (1 + Real.log z) ^ 16 ≤ (y : ℝ) ^ (1 / 10 : ℝ) * (y : ℝ) ^ (9 / 10 : ℝ) := by
          rw [hzdef]; exact mul_le_mul_of_nonneg_left h4 (by positivity)
      _ = (y : ℝ) := by rw [← Real.rpow_add hyRpos]; norm_num
  set w : ℝ := Lx * Real.log Lx with hwdef; have hw4 : 4 ≤ w := by
    have h1 : (0 : ℝ) ≤ Real.log Lx := by linarith
    dsimp only [w, hLxdef] at *
    nlinarith
  have hwpos : 0 < w := by linarith
  have hlogw_eq : Real.log w = Real.log Lx + Real.log (Real.log Lx) := by rw [hwdef, Real.log_mul (by linarith) (ne_of_gt hlogLpos)]
  have hlogw2 : 2 ≤ Real.log w := by have hloglogL0 : 0 ≤ Real.log (Real.log Lx) := Real.log_nonneg (by linarith); rw [hlogw_eq]; linarith
  have hfloorz1 : 1 ≤ Nat.floor z := Nat.le_floor (by simpa using hz1); have hfloorw2 : 2 ≤ Nat.floor w := Nat.le_floor (by simpa using le_trans (by norm_num : (2 : ℝ) ≤ 4) hw4); have hsmallClassIII : 5 * Crp * (Real.log w * w ^ (2 / 3 : ℝ)) ≤ Real.log z / 24 := by have h := hwcond; linarith [h, hlogz_low]
  set F0 : ℕ → ℝ := fun n => ((n.divisors.card : ℝ)) ^ 4 with hF0def; let Ssmall : Finset ℕ := (Finset.Ioc (x - y) x).filter (fun n => n ≤ Nat.floor z); let Slarge : Finset ℕ := (Finset.Ioc (x - y) x).filter (fun n => ¬ n ≤ Nat.floor z); have hslarge_z : ∀ n ∈ Slarge, z < (n : ℝ) := by
    intro n hn; have hmem := Finset.mem_filter.mp hn; have hgt : Nat.floor z < n := by have := hmem.2; omega
    have hlt : z < (Nat.floor z : ℝ) + 1 := Nat.lt_floor_add_one z; have hge : (Nat.floor z : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast (by omega : Nat.floor z + 1 ≤ n)
    linarith
  have hdec : ∀ n, n ∈ Slarge → ∃ b d : ℕ, b * d = n ∧ 1 ≤ b ∧ 2 ≤ d ∧ (b : ℝ) ≤ z ∧ (Nat.minFac d).Prime ∧ (∀ p : ℕ, p.Prime → p ∣ b → p < Nat.minFac d) ∧ z < (b : ℝ) * (((Nat.minFac d : ℕ) : ℝ) ^ d.factorization (Nat.minFac d)) := by
    intro n hn; have hmem := Finset.mem_filter.mp hn; have hI := Finset.mem_Ioc.mp hmem.1; have hn1 : 1 ≤ n := by omega
    exact exists_split_u9x2k n hn1 z hz1 (hslarge_z n hn)
  let B : ℕ → ℕ := fun n => if h : n ∈ Slarge then Classical.choose (hdec n h) else 1; let D : ℕ → ℕ := fun n => if h : n ∈ Slarge then Classical.choose (Classical.choose_spec (hdec n h)) else 1; have hspec : ∀ n (hn : n ∈ Slarge), B n * D n = n ∧ 1 ≤ B n ∧ 2 ≤ D n ∧ (B n : ℝ) ≤ z ∧ (Nat.minFac (D n)).Prime ∧ (∀ p : ℕ, p.Prime → p ∣ B n → p < Nat.minFac (D n)) ∧ z < (B n : ℝ) * (((Nat.minFac (D n) : ℕ) : ℝ) ^ (D n).factorization (Nat.minFac (D n))) := by intro n hn; simp only [B, D]; rw [dif_pos hn, dif_pos hn]; exact Classical.choose_spec (Classical.choose_spec (hdec n hn))
  have hcop : ∀ n (hn : n ∈ Slarge), Nat.Coprime (B n) (D n) := by
    intro n hn; by_contra hnot; have hB1 := (hspec n hn).2.1; have hD2 := (hspec n hn).2.2.1; have hg1 : Nat.gcd (B n) (D n) ≠ 1 := by intro hg; exact hnot (Nat.coprime_iff_gcd_eq_one.mpr hg)
    obtain ⟨p, hp, hpg⟩ := Nat.exists_prime_and_dvd hg1; have hpd : p ∣ D n := hpg.trans (Nat.gcd_dvd_right _ _); have hpb : p ∣ B n := hpg.trans (Nat.gcd_dvd_left _ _); have hlt := (hspec n hn).2.2.2.2.2.1 p hp hpb; have hle := Nat.minFac_le_of_dvd hp.two_le hpd; omega
  let SI : Finset ℕ := Slarge.filter (fun n => sqz < (Nat.minFac (D n) : ℝ)); let R1s : Finset ℕ := Slarge.filter (fun n => ¬ sqz < (Nat.minFac (D n) : ℝ)); let SII : Finset ℕ := R1s.filter (fun n => (B n : ℝ) ≤ sqz); let R2s : Finset ℕ := R1s.filter (fun n => ¬ (B n : ℝ) ≤ sqz); let SIII : Finset ℕ := R2s.filter (fun n => (Nat.minFac (D n) : ℝ) ≤ w); let SIV : Finset ℕ := R2s.filter (fun n => ¬ (Nat.minFac (D n) : ℝ) ≤ w); have hsubIoc : ∀ {S0 : Finset ℕ}, S0 ⊆ Slarge → ∀ n ∈ S0, n ∈ Finset.Ioc (x - y) x := by intro S0 hS0 n hn; exact (Finset.mem_filter.mp (hS0 hn)).1
  have hsubsetSI : SI ⊆ Slarge := by intro n hn; exact (Finset.mem_filter.mp hn).1
  have hsubsetSII : SII ⊆ Slarge := by intro n hn; exact (Finset.mem_filter.mp (Finset.mem_filter.mp hn).1).1
  have hsubsetSIII : SIII ⊆ Slarge := by intro n hn; exact (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hn).1).1).1
  have hsubsetSIV : SIV ⊆ Slarge := by intro n hn; exact (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hn).1).1).1
  have hBoundI : ∑ n ∈ SI, F0 n ≤ cI * (y : ℝ) * Lx ^ 16 := by
    have hBd := classI_bound_u9x2k x y z sqz B D SI hyx hsqzdef hz1 hsqz2 hlogz1 hlogz_le
      hlogx30 (hsubIoc hsubsetSI) ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · refine hBd.trans ?_
      have h1 : (16 : ℝ) ^ 400 * (2 : ℝ) ^ 21 * (y : ℝ) * (Real.log x) ^ 16 = cI * (y : ℝ) * Lx ^ 16 := by rw [hLxdef]
      exact le_of_eq h1
    · intro n hn; exact (hspec n (hsubsetSI hn)).2.1
    · intro n hn; exact (hspec n (hsubsetSI hn)).2.2.2.1
    · intro n hn; exact hspec n (hsubsetSI hn) |>.1
    · intro n hn; exact hcop n (hsubsetSI hn)
    · intro n hn; exact (Finset.mem_filter.mp hn).2
    · intro n hn; exact (hspec n (hsubsetSI hn)).2.2.1
    · exact hcutI
  have hfSmallZ : ∀ n : ℕ, n ≤ x → 1 ≤ n → F0 n ≤ (K + 1) * z ^ (1 / 8 : ℝ) := by
    intro n hnx hn1; have h1 : F0 n ≤ K * (n : ℝ) ^ (1 / 2000 : ℝ) := by rw [hF0def]; exact hKf n hn1
    have h2 : (n : ℝ) ^ (1 / 2000 : ℝ) ≤ z ^ (1 / 8 : ℝ) := by
      have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n; have hny : (n : ℝ) ≤ (y : ℝ) ^ 20 := by
        have : (n : ℝ) ≤ (x : ℝ) := by exact_mod_cast hnx
        exact this.trans (by exact_mod_cast hxy)
      have h3 : (n : ℝ) ^ (1 / 2000 : ℝ) ≤ ((y : ℝ) ^ 20) ^ (1 / 2000 : ℝ) := Real.rpow_le_rpow hn0 hny (by norm_num); have h4 : ((y : ℝ) ^ 20) ^ (1 / 2000 : ℝ) = (y : ℝ) ^ (1 / 100 : ℝ) := by rw [← Real.rpow_natCast (y : ℝ) 20, ← Real.rpow_mul hyRpos.le]; norm_num
      have h5 : (y : ℝ) ^ (1 / 100 : ℝ) ≤ (y : ℝ) ^ (1 / 80 : ℝ) := Real.rpow_le_rpow_of_exponent_le (show (1 : ℝ) ≤ y by linarith) (by norm_num); have h6 : (y : ℝ) ^ (1 / 80 : ℝ) = z ^ (1 / 8 : ℝ) := by rw [hzdef, ← Real.rpow_mul hyRpos.le]; congr 1; norm_num
      linarith
    have hK1 : (0 : ℝ) ≤ K := hK0
    calc F0 n ≤ K * (n : ℝ) ^ (1 / 2000 : ℝ) := h1
      _ ≤ K * z ^ (1 / 8 : ℝ) := mul_le_mul_of_nonneg_left h2 hK0
      _ ≤ (K + 1) * z ^ (1 / 8 : ℝ) := by
        have hKle : K ≤ K + 1 := le_add_of_nonneg_right zero_le_one; have hz0 : (0 : ℝ) ≤ z ^ (1 / 8 : ℝ) := by positivity
        exact mul_le_mul_of_nonneg_right hKle hz0
  have hBoundII : ∑ n ∈ SII, F0 n ≤ cII * (y : ℝ) * Lx ^ 16 := by
    have hcard := classII_count_le_u9x2k x y z sqz B D SII hyx hx2 hsqz_sq hsqz2
      (hsubIoc hsubsetSII)
      (fun n hn => (hspec n (hsubsetSII hn)).2.1)
      (fun n hn => (Finset.mem_filter.mp hn).2)
      (fun n hn => (hspec n (hsubsetSII hn)).1)
      (fun n hn => (hspec n (hsubsetSII hn)).2.2.2.2.1)
      (fun n hn => by have hR1 : n ∈ R1s := (Finset.mem_filter.mp hn).1; have hnot : ¬ sqz < (Nat.minFac (D n) : ℝ) := (Finset.mem_filter.mp hR1).2; exact le_of_not_gt hnot)
      (fun n hn => (hspec n (hsubsetSII hn)).2.2.2.2.2.2)
    have hsumw : ∑ n ∈ SII, F0 n ≤ (K + 1) * z ^ (1 / 8 : ℝ) * (SII.card : ℝ) := by
      calc ∑ n ∈ SII, F0 n ≤ ∑ n ∈ SII, (K + 1) * z ^ (1 / 8 : ℝ) := by
            apply Finset.sum_le_sum; intro n hn; have hI := hsubIoc hsubsetSII n hn; have hI' := Finset.mem_Ioc.mp hI; exact hfSmallZ n hI'.2 (by omega)
        _ = (K + 1) * z ^ (1 / 8 : ℝ) * (SII.card : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul]; ring
    have hlen : (((Nat.log2 x + 1 : ℕ)) : ℝ) ≤ (2 / Real.log 2) * Lx := by have := log2_add_one_le_u9x2k x (by omega); rw [hLxdef]; exact this
    have hsqinv : sqz ^ (-(1 / 2) : ℝ) = z ^ (-(1 / 4) : ℝ) := by rw [hsqzdef, ← Real.rpow_mul hzpos.le]; congr 1; norm_num
    have hcomb1 : z ^ (1 / 8 : ℝ) * sqz ^ (-(1 / 2) : ℝ) ≤ 1 := by
      rw [hsqinv, ← Real.rpow_add hzpos]; have hneg : (1 / 8 : ℝ) + -(1 / 4) = -(1 / 8) := by norm_num
      rw [hneg, Real.rpow_neg hzpos.le]; exact inv_le_one_of_one_le₀ (Real.one_le_rpow hz1 (by norm_num))
    have hcomb2 : z ^ (1 / 8 : ℝ) * sqz ≤ (y : ℝ) := by
      have h1 : z ^ (1 / 8 : ℝ) * sqz = z ^ (5 / 8 : ℝ) := by rw [hsqzdef, ← Real.rpow_add hzpos]; congr 1; norm_num
      rw [h1]; have h2 : z ^ (5 / 8 : ℝ) = (y : ℝ) ^ (1 / 16 : ℝ) := by rw [hzdef, ← Real.rpow_mul hyRpos.le]; congr 1; norm_num
      rw [h2]; have := Real.rpow_le_rpow_of_exponent_le (show (1 : ℝ) ≤ y by linarith) (by norm_num : (1 / 16 : ℝ) ≤ 1); simpa using this
    have hmainII : (K + 1) * z ^ (1 / 8 : ℝ) * (SII.card : ℝ) ≤ (K + 1) * z ^ (1 / 8 : ℝ) * ((((Nat.log2 x + 1 : ℕ)) : ℝ) * (4 * (y : ℝ) * sqz ^ (-(1 / 2) : ℝ) + 2 * sqz)) := by apply mul_le_mul_of_nonneg_left _ (by positivity); exact hcard
    have hy0 : (0 : ℝ) ≤ y := Nat.cast_nonneg y; have hLx1 : 1 ≤ Lx := by linarith
    have hLx3 : Lx ≤ Lx ^ 16 := by
      calc Lx = Lx ^ 1 := (pow_one Lx).symm
        _ ≤ Lx ^ 16 := pow_le_pow_right₀ hLx1 (by norm_num)
    have hA1 : (K + 1) * z ^ (1 / 8 : ℝ) * (4 * (y : ℝ) * sqz ^ (-(1 / 2) : ℝ) + 2 * sqz) ≤ (K + 1) * (6 * (y : ℝ)) := by
      have hp : z ^ (1 / 8 : ℝ) * (4 * (y : ℝ) * sqz ^ (-(1 / 2) : ℝ) + 2 * sqz) ≤ 4 * ((y : ℝ) * (z ^ (1 / 8 : ℝ) * sqz ^ (-(1 / 2) : ℝ))) + 2 * (z ^ (1 / 8 : ℝ) * sqz) := by ring_nf; exact le_rfl
      have hb1 : 4 * ((y : ℝ) * (z ^ (1 / 8 : ℝ) * sqz ^ (-(1 / 2) : ℝ))) ≤ 4 * (y : ℝ) := by have := mul_le_mul_of_nonneg_left hcomb1 hy0; linarith
      have hb2 : 2 * (z ^ (1 / 8 : ℝ) * sqz) ≤ 2 * (y : ℝ) := by linarith [hcomb2]
      have htot : z ^ (1 / 8 : ℝ) * (4 * (y : ℝ) * sqz ^ (-(1 / 2) : ℝ) + 2 * sqz) ≤ 6 * (y : ℝ) := by
        calc z ^ (1 / 8 : ℝ) * (4 * (y : ℝ) * sqz ^ (-(1 / 2) : ℝ) + 2 * sqz)
            = 4 * ((y : ℝ) * (z ^ (1 / 8 : ℝ) * sqz ^ (-(1 / 2) : ℝ))) + 2 * (z ^ (1 / 8 : ℝ) * sqz) := by ring
          _ ≤ 6 * (y : ℝ) := by linarith
      calc (K + 1) * z ^ (1 / 8 : ℝ) * (4 * (y : ℝ) * sqz ^ (-(1 / 2) : ℝ) + 2 * sqz)
          = (K + 1) * (z ^ (1 / 8 : ℝ) * (4 * (y : ℝ) * sqz ^ (-(1 / 2) : ℝ) + 2 * sqz)) := by ring
        _ ≤ (K + 1) * (6 * (y : ℝ)) := by apply mul_le_mul_of_nonneg_left htot (by positivity)
    have hcoef : (K + 1) * (6 * (y : ℝ)) * (((Nat.log2 x + 1 : ℕ)) : ℝ) ≤ cII * (y : ℝ) * Lx ^ 16 := by
      have hlen' := hlen; have hlen_nonneg : (0 : ℝ) ≤ (((Nat.log2 x + 1 : ℕ)) : ℝ) := by positivity
      have hstep : (K + 1) * (6 * (y : ℝ)) * (((Nat.log2 x + 1 : ℕ)) : ℝ) ≤ (K + 1) * (6 * (y : ℝ)) * ((2 / Real.log 2) * Lx) := mul_le_mul_of_nonneg_left hlen' (by positivity); have hstep2 : (K + 1) * (6 * (y : ℝ)) * ((2 / Real.log 2) * Lx) ≤ cII * (y : ℝ) * Lx ^ 16 := by
        have hc : (K + 1) * (12 / Real.log 2) ≤ cII := by
          dsimp only [cII]; have hK1ge : (1 : ℝ) ≤ K + 1 := by linarith
          have hKsq : K + 1 ≤ (K + 1) ^ 2 := by
            have h0 : (0 : ℝ) ≤ K + 1 := by linarith
            calc K + 1 = (K + 1) * 1 := (mul_one _).symm
              _ ≤ (K + 1) * (K + 1) := mul_le_mul_of_nonneg_left hK1ge h0
              _ = (K + 1) ^ 2 := by ring
          have h12 : (K + 1) * (12 / Real.log 2) ≤ (K + 1) * (100 / Real.log 2) := by apply mul_le_mul_of_nonneg_left _ (by positivity); exact div_le_div_of_nonneg_right (by norm_num : (12 : ℝ) ≤ 100) hlog2pos.le
          refine h12.trans ?_
          exact mul_le_mul_of_nonneg_right hKsq (by positivity)
        have hLx_nonneg : (0 : ℝ) ≤ Lx := by linarith
        calc (K + 1) * (6 * (y : ℝ)) * ((2 / Real.log 2) * Lx)
            = ((K + 1) * (12 / Real.log 2) * (y : ℝ)) * Lx := by ring
          _ ≤ (cII * (y : ℝ)) * Lx := by apply mul_le_mul_of_nonneg_right _ hLx_nonneg; apply mul_le_mul_of_nonneg_right hc hy0
          _ ≤ (cII * (y : ℝ)) * Lx ^ 16 := by apply mul_le_mul_of_nonneg_left (by simpa using hLx3) (by positivity)
      exact hstep.trans hstep2
    calc ∑ n ∈ SII, F0 n ≤ (K + 1) * z ^ (1 / 8 : ℝ) * (SII.card : ℝ) := hsumw
      _ ≤ (K + 1) * z ^ (1 / 8 : ℝ) * ((((Nat.log2 x + 1 : ℕ)) : ℝ) * (4 * (y : ℝ) * sqz ^ (-(1 / 2) : ℝ) + 2 * sqz)) := hmainII
      _ = (((K + 1) * z ^ (1 / 8 : ℝ) * (4 * (y : ℝ) * sqz ^ (-(1 / 2) : ℝ) + 2 * sqz)) * (((Nat.log2 x + 1 : ℕ)) : ℝ)) := by ring
      _ ≤ ((K + 1) * (6 * (y : ℝ))) * ((((Nat.log2 x + 1 : ℕ)) : ℝ)) := by apply mul_le_mul_of_nonneg_right hA1 (by positivity)
      _ ≤ cII * (y : ℝ) * Lx ^ 16 := by
          calc ((K + 1) * (6 * (y : ℝ))) * ((((Nat.log2 x + 1 : ℕ)) : ℝ)) = (K + 1) * (6 * (y : ℝ)) * (((Nat.log2 x + 1 : ℕ)) : ℝ) := by ring
            _ ≤ cII * (y : ℝ) * Lx ^ 16 := hcoef
  have hBoundIII : ∑ n ∈ SIII, F0 n ≤ cIII * (y : ℝ) * Lx ^ 16 := by
    have hcard := classIII_count_le_u9x2k x y z sqz w B D SIII hyx hsqz_sq hsqz1 hlogz1 hlogw2
      (hsubIoc hsubsetSIII)
      (fun n hn => (hspec n (hsubsetSIII hn)).2.1)
      (fun n hn => (hspec n (hsubsetSIII hn)).2.2.2.1)
      (fun n hn => (hspec n (hsubsetSIII hn)).1)
      (fun n hn => by
        have hR2 : n ∈ R2s := Finset.mem_filter.mp hn |>.1; have hnotB : ¬ (B n : ℝ) ≤ sqz := (Finset.mem_filter.mp hR2).2; exact lt_of_not_ge hnotB)
      (fun n hn => by have hq := (hspec n (hsubsetSIII hn)).2.2.2.2.1; exact hq.one_le)
      (fun n hn => (Finset.mem_filter.mp hn).2)
      (fun n hn => (hspec n (hsubsetSIII hn)).2.2.2.2.1)
      (fun n hn => (hspec n (hsubsetSIII hn)).2.2.2.2.2.1)
      Csm Crp hCsmpos.le hCrp0 hSmooth hRpow hfloorw2 hfloorz1 hsmallClassIII
    have hsumw : ∑ n ∈ SIII, F0 n ≤ (K + 1) * z ^ (1 / 8 : ℝ) * (SIII.card : ℝ) := by
      calc ∑ n ∈ SIII, F0 n ≤ ∑ n ∈ SIII, (K + 1) * z ^ (1 / 8 : ℝ) := by
            apply Finset.sum_le_sum; intro n hn; have hI := hsubIoc hsubsetSIII n hn; have hI' := Finset.mem_Ioc.mp hI; exact hfSmallZ n hI'.2 (by omega)
        _ = (K + 1) * z ^ (1 / 8 : ℝ) * (SIII.card : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul]; ring
    have hz_pow_comb : z ^ (1 / 8 : ℝ) * z ^ (3 / 8 : ℝ) ≤ (y : ℝ) := by
      rw [← Real.rpow_add hzpos]; have h1 : (1 / 8 : ℝ) + 3 / 8 = 1 / 2 := by norm_num
      rw [h1]; have h2 : z ^ (1 / 2 : ℝ) = sqz := hsqzdef.symm; rw [h2]; have h3 : sqz ≤ z := by have := Real.rpow_le_rpow_of_exponent_le (show (1 : ℝ) ≤ z by linarith) (by norm_num : (1 / 2 : ℝ) ≤ 1); simpa [hsqzdef] using this
      linarith [hz_le_y]
    have hz_inv_le1 : z ^ (-(1 / 8) : ℝ) ≤ 1 := by rw [Real.rpow_neg hzpos.le]; exact inv_le_one_of_one_le₀ (Real.one_le_rpow hz1 (by norm_num))
    have hstep : (K + 1) * z ^ (1 / 8 : ℝ) * (SIII.card : ℝ) ≤ (K + 1) * z ^ (1 / 8 : ℝ) * (2 * Csm * ((y : ℝ) * z ^ (-(1 / 8) : ℝ) + z ^ (3 / 8 : ℝ))) := by apply mul_le_mul_of_nonneg_left _ (by positivity); exact hcard
    have hy0 : (0 : ℝ) ≤ y := Nat.cast_nonneg y; have hz18pos : 0 ≤ z ^ (1 / 8 : ℝ) := by positivity
    have hz38pos : 0 ≤ z ^ (3 / 8 : ℝ) := by positivity
    have hz_inv_pos : 0 ≤ z ^ (-(1 / 8) : ℝ) := by positivity
    have hmain : z ^ (1 / 8 : ℝ) * (2 * Csm * ((y : ℝ) * z ^ (-(1 / 8) : ℝ) + z ^ (3 / 8 : ℝ))) ≤ 4 * Csm * (y : ℝ) := by
      have h1 : z ^ (1 / 8 : ℝ) * (2 * Csm * ((y : ℝ) * z ^ (-(1 / 8) : ℝ) + z ^ (3 / 8 : ℝ))) = 2 * Csm * ((y : ℝ) * (z ^ (1 / 8 : ℝ) * z ^ (-(1 / 8) : ℝ)) + z ^ (1 / 8 : ℝ) * z ^ (3 / 8 : ℝ)) := by ring
      rw [h1]; have h2 : z ^ (1 / 8 : ℝ) * z ^ (-(1 / 8) : ℝ) = 1 := by rw [← Real.rpow_add hzpos]; norm_num
      rw [h2]; have hsumle : (y : ℝ) * 1 + z ^ (1 / 8 : ℝ) * z ^ (3 / 8 : ℝ) ≤ 2 * (y : ℝ) := by have h0 := add_le_add_left hz_pow_comb (y : ℝ); simpa [two_mul] using h0
      calc 2 * Csm * ((y : ℝ) * 1 + z ^ (1 / 8 : ℝ) * z ^ (3 / 8 : ℝ))
          ≤ 2 * Csm * (2 * (y : ℝ)) := mul_le_mul_of_nonneg_left hsumle (by positivity)
        _ = 4 * Csm * (y : ℝ) := by ring
    have hLx1 : 1 ≤ Lx := by linarith
    have hLx3_ge : Lx ≤ Lx ^ 16 := by
      calc Lx = Lx ^ 1 := (pow_one Lx).symm
        _ ≤ Lx ^ 16 := pow_le_pow_right₀ hLx1 (by norm_num)
    calc ∑ n ∈ SIII, F0 n ≤ (K + 1) * z ^ (1 / 8 : ℝ) * (SIII.card : ℝ) := hsumw
      _ ≤ (K + 1) * z ^ (1 / 8 : ℝ) * (2 * Csm * ((y : ℝ) * z ^ (-(1 / 8) : ℝ) + z ^ (3 / 8 : ℝ))) := hstep
      _ = (K + 1) * (z ^ (1 / 8 : ℝ) * (2 * Csm * ((y : ℝ) * z ^ (-(1 / 8) : ℝ) + z ^ (3 / 8 : ℝ)))) := by ring
      _ ≤ (K + 1) * (4 * Csm * (y : ℝ)) := by apply mul_le_mul_of_nonneg_left hmain (by positivity)
      _ ≤ cIII * (y : ℝ) * Lx ^ 16 := by
          have hc : (K + 1) * (4 * Csm * (y : ℝ)) ≤ (K + 1) * (4 * Csm * (y : ℝ)) * Lx ^ 16 := by
            have : (1 : ℝ) ≤ Lx ^ 16 := by
              calc (1 : ℝ) = 1 ^ 16 := by norm_num
                _ ≤ Lx ^ 16 := pow_le_pow_left₀ (by norm_num) hLx1 16
            have hy1 : 0 ≤ (K + 1) * (4 * Csm * (y : ℝ)) := by positivity
            simpa using (mul_le_mul_of_nonneg_left this hy1)
          refine hc.trans ?_
          have hcoef : (K + 1) * (4 * Csm) ≤ cIII := by
            dsimp only [cIII]; have h1 : 4 * Csm ≤ 100 * (Csm + 1) := by have hb : 4 * Csm ≤ 100 * Csm := mul_le_mul_of_nonneg_right (by norm_num : (4 : ℝ) ≤ 100) hCsmpos.le; have hc : 100 * Csm ≤ 100 * (Csm + 1) := mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) (by norm_num); exact hb.trans hc
            have h2 : (K + 1) * (4 * Csm) ≤ (K + 1) * (100 * (Csm + 1)) := mul_le_mul_of_nonneg_left h1 (by linarith); simpa [mul_assoc, mul_left_comm, mul_comm] using h2
          have hy0 : (0 : ℝ) ≤ y := Nat.cast_nonneg y
          calc (K + 1) * (4 * Csm * (y : ℝ)) * Lx ^ 16
              = ((K + 1) * (4 * Csm)) * ((y : ℝ) * Lx ^ 16) := by ring
            _ ≤ cIII * ((y : ℝ) * Lx ^ 16) := mul_le_mul_of_nonneg_right hcoef (by positivity)
            _ = cIII * (y : ℝ) * Lx ^ 16 := by ring
  have hBoundIV : ∑ n ∈ SIV, F0 n ≤ cIV * (y : ℝ) * Lx ^ 16 := by
    by_cases hwle : w ≤ sqz
    · let r0 : ℕ := Nat.floor (Real.log z / Real.log w)
      let rfun : ℕ → ℕ := fun n => Nat.floor (Real.log z / Real.log (Nat.minFac (D n) : ℝ)); have hlogwpos : 0 < Real.log w := by linarith
      have hlograt1 : 1 ≤ Real.log z / Real.log w := by rw [le_div_iff₀ hlogwpos, one_mul]; have h1 : Real.log w ≤ Real.log sqz := Real.log_le_log hwpos hwle; rw [hlogsqz_eq] at h1; have h2 : Real.log z / 2 ≤ Real.log z := div_le_self hlogz_pos.le (by norm_num); exact h1.trans h2
      have hqgtw : ∀ n ∈ SIV, w < (Nat.minFac (D n) : ℝ) := by intro n hn; have hnot : ¬ (Nat.minFac (D n) : ℝ) ≤ w := (Finset.mem_filter.mp hn).2; exact lt_of_not_ge hnot
      have hqlesqz : ∀ n ∈ SIV, (Nat.minFac (D n) : ℝ) ≤ sqz := by
        intro n hn; have hR2 : n ∈ R2s := Finset.mem_filter.mp hn |>.1; have hR1 : n ∈ R1s := Finset.mem_filter.mp hR2 |>.1; have hnot : ¬ sqz < (Nat.minFac (D n) : ℝ) := (Finset.mem_filter.mp hR1).2; exact le_of_not_gt hnot
      have hlogqpos : ∀ n ∈ SIV, 0 < Real.log (Nat.minFac (D n) : ℝ) := by
        intro n hn; have hqpos : 0 < (Nat.minFac (D n) : ℝ) := by have hprime := (hspec n (hsubsetSIV hn)).2.2.2.2.1; exact_mod_cast hprime.pos
        have hgt : w < (Nat.minFac (D n) : ℝ) := hqgtw n hn; exact Real.log_pos (by linarith)
      have hrmaps : (SIV : Set ℕ).MapsTo rfun (Finset.Icc 2 r0) := by
        intro n hn; have hqpos : 0 < (Nat.minFac (D n) : ℝ) := by have hprime := (hspec n (hsubsetSIV hn)).2.2.2.2.1; exact_mod_cast hprime.pos
        have hlogq := hlogqpos n hn; have hqle := hqlesqz n hn; have hqgt := hqgtw n hn; have hlogq_le : Real.log (Nat.minFac (D n) : ℝ) ≤ Real.log sqz := Real.log_le_log hqpos hqle; have hlogq_ge : Real.log w < Real.log (Nat.minFac (D n) : ℝ) := Real.log_lt_log hwpos hqgt; have hlogq_le2 : Real.log (Nat.minFac (D n) : ℝ) ≤ Real.log z / 2 := by rw [← hlogsqz_eq]; exact hlogq_le
        have hratio2 : 2 ≤ Real.log z / Real.log (Nat.minFac (D n) : ℝ) := by
          rw [le_div_iff₀ hlogq]
          calc 2 * Real.log (Nat.minFac (D n) : ℝ) ≤ 2 * (Real.log z / 2) := mul_le_mul_of_nonneg_left hlogq_le2 (by norm_num)
            _ = Real.log z := by ring
        have hratiole : Real.log z / Real.log (Nat.minFac (D n) : ℝ) ≤ Real.log z / Real.log w := by rw [div_le_div_iff₀ hlogq hlogwpos]; have hle : Real.log w ≤ Real.log (Nat.minFac (D n) : ℝ) := le_of_lt hlogq_ge; exact mul_le_mul_of_nonneg_left hle hlogz_pos.le
        have hfl := Nat.floor_mono hratiole; exact Finset.mem_Icc.mpr ⟨Nat.le_floor (by simpa using hratio2), hfl⟩
      have hsumIVfiber : ∑ n ∈ SIV, F0 n = ∑ r ∈ Finset.Icc 2 r0, ∑ n ∈ SIV.filter (fun n => rfun n = r), F0 n := by
        let hfib := Finset.sum_fiberwise_eq_sum_filter (s := SIV) (t := Finset.Icc 2 r0)
          (g := rfun) (f := F0)
        calc ∑ n ∈ SIV, F0 n = ∑ n ∈ SIV.filter (fun n => rfun n ∈ Finset.Icc 2 r0), F0 n := by
              congr 1; ext n; simp only [Finset.mem_filter]; constructor
              · intro hn; exact ⟨hn, hrmaps hn⟩
              · intro hn; exact hn.1
          _ = ∑ r ∈ Finset.Icc 2 r0, ∑ n ∈ SIV.filter (fun n => rfun n = r), F0 n := hfib.symm
      have hfiber_bound : ∀ r ∈ Finset.Icc 2 r0, ∑ n ∈ SIV.filter (fun n => rfun n = r), F0 n ≤ (16 : ℝ) ^ (400 * r) * (Cran * Real.exp 192 * (Real.log z) ^ 16 * Real.exp (-(1 / 10) * (r : ℝ) * Real.log (r : ℝ))) * (2 * ((y : ℝ) + z) * (((r : ℝ) + 1) / Real.log z) + z ^ (4 / 3 : ℝ) * (1 + Real.log z) ^ 3) := by
        intro r hr; have hr2 : 2 ≤ r := (Finset.mem_Icc.mp hr).1; have hrle_r0 : r ≤ r0 := (Finset.mem_Icc.mp hr).2; have hrpos : (0 : ℝ) < r := by exact_mod_cast (by omega : 0 < r)
        have hrle_rat : (r : ℝ) ≤ Real.log z / Real.log w := by
          have h1 : (r : ℝ) ≤ (r0 : ℝ) := by exact_mod_cast hrle_r0
          have h2 : (r0 : ℝ) ≤ Real.log z / Real.log w := Nat.floor_le (by positivity); exact h1.trans h2
        have hrp1_cross : ((r : ℝ) + 1) * Real.log w ≤ 2 * Real.log z := by
          have h1 : (r : ℝ) + 1 ≤ (r0 : ℝ) + 1 := by exact_mod_cast (by omega : r + 1 ≤ r0 + 1)
          have h2 : (r0 : ℝ) + 1 ≤ 2 * (Real.log z / Real.log w) := by have h3 : (r0 : ℝ) ≤ Real.log z / Real.log w := Nat.floor_le (by positivity); have := add_le_add h3 hlograt1; simpa [two_mul] using this
          have h4 : (r : ℝ) + 1 ≤ 2 * (Real.log z / Real.log w) := h1.trans h2; have h5 := mul_le_mul_of_nonneg_right h4 hlogwpos.le; have h6 : 2 * (Real.log z / Real.log w) * Real.log w = 2 * Real.log z := by have hne : Real.log w ≠ 0 := hlogwpos.ne'; field_simp
          rw [h6] at h5; exact h5
        set u : ℝ := z ^ (1 / ((r : ℝ) + 1) : ℝ) with hudef; have hupos : 0 < u := Real.rpow_pos_of_pos hzpos _; have hlogu_eq : Real.log u = Real.log z / ((r : ℝ) + 1) := by rw [hudef, Real.log_rpow hzpos]; ring
        have hlogu_ge1 : 1 ≤ Real.log u := by
          rw [hlogu_eq]; have h1 : Real.log w / 2 ≤ Real.log z / ((r : ℝ) + 1) := by rw [div_le_div_iff₀ (by norm_num) (by positivity)]; simpa [mul_comm] using hrp1_cross
          linarith
        have hu2 : 2 ≤ u := by
          have hlog2u : Real.log 2 ≤ Real.log u := le_trans hlog2le1 hlogu_ge1
          calc (2 : ℝ) = Real.exp (Real.log 2) := (Real.exp_log (by norm_num)).symm
            _ ≤ Real.exp (Real.log u) := Real.exp_le_exp.mpr hlog2u
            _ = u := Real.exp_log hupos
        have hlogu_le : Real.log u ≤ Real.log z := by
          rw [hlogu_eq]; rw [div_le_iff₀ (by positivity)]; have hr1 : (1 : ℝ) ≤ (r : ℝ) + 1 := by exact_mod_cast (by omega : 1 ≤ r + 1)
          calc Real.log z = Real.log z * 1 := (mul_one _).symm
            _ ≤ Real.log z * ((r : ℝ) + 1) := mul_le_mul_of_nonneg_left hr1 hlogz_pos.le
        let Sfr : Finset ℕ := SIV.filter (fun n => rfun n = r); let Bsetr : Finset ℕ := (Finset.Ioc (Nat.floor sqz) (Nat.floor z)).filter
          (fun b => ∀ p : ℕ, p.Prime → p ∣ b → (p : ℝ) ≤ z ^ (1 / (r : ℝ)))
        have hsubsetSfr : Sfr ⊆ Slarge := by intro n hn; exact hsubsetSIV (Finset.mem_filter.mp hn).1
        have hSfr_rough : ∀ n ∈ Sfr, ∀ p : ℕ, p.Prime → (p : ℝ) ≤ u → ¬ p ∣ D n := by
          intro n hn p hp hpu hpd; have hmem := Finset.mem_filter.mp hn; have hrf : rfun n = r := hmem.2; have hnIV := hmem.1; have hqprime := (hspec n (hsubsetSIV hnIV)).2.2.2.2.1; have hminle : Nat.minFac (D n) ≤ p := Nat.minFac_le_of_dvd hp.two_le hpd; have hminleR : (Nat.minFac (D n) : ℝ) ≤ (p : ℝ) := by exact_mod_cast hminle
          have hqpos : 0 < (Nat.minFac (D n) : ℝ) := by exact_mod_cast hqprime.pos
          have hlogq := hlogqpos n hnIV; have hrat_lt : Real.log z / Real.log (Nat.minFac (D n) : ℝ) < (r : ℝ) + 1 := by
            have h1 : Real.log z / Real.log (Nat.minFac (D n) : ℝ) < (Nat.floor (Real.log z / Real.log (Nat.minFac (D n) : ℝ)) : ℝ) + 1 := Nat.lt_floor_add_one _; have hrf' : Nat.floor (Real.log z / Real.log (Nat.minFac (D n) : ℝ)) = r := hrf
            rwa [hrf'] at h1
          have hlogq_gt_u : Real.log u < Real.log (Nat.minFac (D n) : ℝ) := by rw [hlogu_eq, div_lt_iff₀ (by positivity)]; have hlt := (div_lt_iff₀ hlogq).mp hrat_lt; simpa [mul_comm] using hlt
          have hu_lt_q : u < (Nat.minFac (D n) : ℝ) := by
            have := Real.exp_lt_exp.mpr hlogq_gt_u
            rwa [Real.exp_log hupos, Real.exp_log hqpos] at this
          linarith
        have hfD : ∀ n ∈ Sfr, ((D n).divisors.card : ℝ) ^ 4 ≤ (16 : ℝ) ^ (400 * r) := by
          intro n hn; have hmem := Finset.mem_filter.mp hn; have hrf : rfun n = r := hmem.2; have hnIV := hmem.1; have hqprime := (hspec n (hsubsetSIV hnIV)).2.2.2.2.1; have hq2 : 2 ≤ Nat.minFac (D n) := hqprime.two_le; have hqgt : u < (Nat.minFac (D n) : ℝ) := by
            have hrat_lt : Real.log z / Real.log (Nat.minFac (D n) : ℝ) < (r : ℝ) + 1 := by
              have h1 := Nat.lt_floor_add_one (Real.log z / Real.log (Nat.minFac (D n) : ℝ)); have hrf' : Nat.floor (Real.log z / Real.log (Nat.minFac (D n) : ℝ)) = r := hrf
              rwa [hrf'] at h1
            have hqpos : 0 < (Nat.minFac (D n) : ℝ) := by exact_mod_cast hqprime.pos
            have hlogq := hlogqpos n hnIV; have h1 : Real.log u < Real.log (Nat.minFac (D n) : ℝ) := by rw [hlogu_eq, div_lt_iff₀ (by positivity)]; have hlt := (div_lt_iff₀ hlogq).mp hrat_lt; simpa [mul_comm] using hlt
            have h2 := Real.exp_lt_exp.mpr h1
            rwa [Real.exp_log hupos, Real.exp_log hqpos] at h2
          have hDk := hspec n (hsubsetSIV hnIV); have hDle : D n ≤ x := by have hI := hsubIoc hsubsetSIV n hnIV; have hI' := Finset.mem_Ioc.mp hI; have h1 : D n ≤ B n * D n := Nat.le_mul_of_pos_left _ (by have := hDk.2.1; omega); rw [hDk.1] at h1; omega
          have hDleR : (D n : ℝ) ≤ (x : ℝ) := by exact_mod_cast hDle
          have hz30 : z ^ 200 = (y : ℝ) ^ 20 := by rw [hzdef]; rw [← Real.rpow_natCast ((y : ℝ) ^ (1 / 10 : ℝ)) 200, ← Real.rpow_mul hyRpos.le]; norm_num
          have hqpow_gt : z ^ 200 < ((Nat.minFac (D n) : ℝ)) ^ (200 * (r + 1)) := by
            have h1 : u ^ (r + 1) = z := by
              rw [hudef, ← Real.rpow_natCast (z ^ (1 / ((r : ℝ) + 1) : ℝ)) (r + 1), ← Real.rpow_mul hzpos.le]; push_cast; have h2 : (1 / ((r : ℝ) + 1)) * ((r : ℝ) + 1) = 1 := by rw [div_mul_eq_mul_div, one_mul, div_self (by positivity)]
              rw [h2, Real.rpow_one]
            have h2 : u ^ (r + 1) < ((Nat.minFac (D n) : ℝ)) ^ (r + 1) := by exact pow_lt_pow_left₀ hqgt hupos.le (by omega)
            rw [h1] at h2; have h3 : z ^ 200 < (((Nat.minFac (D n) : ℝ)) ^ (r + 1)) ^ 200 := pow_lt_pow_left₀ h2 hzpos.le (by norm_num : 200 ≠ 0); have h5 : (((Nat.minFac (D n) : ℝ)) ^ (r + 1)) ^ 200 = ((Nat.minFac (D n) : ℝ)) ^ (200 * (r + 1)) := by rw [← pow_mul]; congr 1; ring
            exact h3.trans_eq h5
          have hDlt : D n < (Nat.minFac (D n)) ^ (400 * r) := by
            have hxyR : (x : ℝ) ≤ (y : ℝ) ^ 20 := by exact_mod_cast hxy
            have hDltR : (D n : ℝ) < ((Nat.minFac (D n) : ℝ)) ^ (400 * r) := by
              have hxle : (D n : ℝ) ≤ (y : ℝ) ^ 20 := hDleR.trans hxyR; have hpowle : ((Nat.minFac (D n) : ℝ)) ^ (200 * (r + 1)) ≤ ((Nat.minFac (D n) : ℝ)) ^ (400 * r) := by
                apply pow_le_pow_right₀
                · exact_mod_cast (by omega : 1 ≤ Nat.minFac (D n))
                · omega
              have hxle' : (D n : ℝ) ≤ z ^ 200 := by rw [hz30]; exact hxle
              linarith [hxle', hqpow_gt, hpowle]
            exact_mod_cast hDltR
          have hDne : D n ≠ 0 := by have := hDk.2.2.1; omega
          have hall : ∀ p : ℕ, p.Prime → p ∣ D n → Nat.minFac (D n) ≤ p := by intro p hp hpd; exact Nat.minFac_le_of_dvd hp.two_le hpd
          have hprodlen := factorlist_prod_ge_pow_u9x2k hq2 hDne hall; have hlenlt : (D n).primeFactorsList.length < 400 * r := by
            by_contra hnot; push Not at hnot; have hge : 400 * r ≤ (D n).primeFactorsList.length := by omega
            have h1 : (Nat.minFac (D n)) ^ (400 * r) ≤ (Nat.minFac (D n)) ^ (D n).primeFactorsList.length := Nat.pow_le_pow_right (by omega : 0 < Nat.minFac (D n)) hge; have hle := h1.trans hprodlen; omega
          calc ((D n).divisors.card : ℝ) ^ 4
              ≤ (16 : ℝ) ^ (D n).primeFactorsList.length := card_divisors_four_le_sixteen_pow_length_u9x2k (D n)
            _ ≤ (16 : ℝ) ^ (400 * r) := pow_le_pow_right₀ (by norm_num) (by omega)
        have hBset_mem : ∀ n ∈ Sfr, B n ∈ Bsetr := by
          intro n hn; have hmem := Finset.mem_filter.mp hn; have hnIV := hmem.1; have hspecn := hspec n (hsubsetSIV hnIV); have hBzR : (B n : ℝ) ≤ z := hspecn.2.2.2.1; have hBfloor : B n ≤ Nat.floor z := Nat.le_floor hBzR; have hR2 : n ∈ R2s := Finset.mem_filter.mp hnIV |>.1; have hnotB : ¬ (B n : ℝ) ≤ sqz := (Finset.mem_filter.mp hR2).2; have hBgt : sqz < (B n : ℝ) := lt_of_not_ge hnotB; have hBgtFloor : Nat.floor sqz < B n := by
            by_contra hnot; push Not at hnot; have hleR : (B n : ℝ) ≤ (Nat.floor sqz : ℝ) := by exact_mod_cast hnot
            have hfl : (Nat.floor sqz : ℝ) ≤ sqz := Nat.floor_le hsqzpos.le; linarith
          refine Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨hBgtFloor, hBfloor⟩, ?_⟩
          intro p hp hpb; have hlt := hspecn.2.2.2.2.2.1 p hp hpb; have hq_le_zir : (Nat.minFac (D n) : ℝ) ≤ z ^ (1 / (r : ℝ)) := by
            have hrf : rfun n = r := hmem.2; have hrat_ge : (r : ℝ) ≤ Real.log z / Real.log (Nat.minFac (D n) : ℝ) := by
              have h1 := Nat.floor_le (show (0 : ℝ) ≤ Real.log z / Real.log (Nat.minFac (D n) : ℝ) by positivity); have hrf' : Nat.floor (Real.log z / Real.log (Nat.minFac (D n) : ℝ)) = r := hrf
              rwa [hrf'] at h1
            have hqpos : 0 < (Nat.minFac (D n) : ℝ) := by have := hspecn.2.2.2.2.1; exact_mod_cast this.pos
            have hlogq := hlogqpos n hnIV; have hrpos2 : (0 : ℝ) < (r : ℝ) := hrpos; have h1 : (r : ℝ) * Real.log (Nat.minFac (D n) : ℝ) ≤ Real.log z := (le_div_iff₀ hlogq).mp hrat_ge; have h2 : Real.log (Nat.minFac (D n) : ℝ) ≤ Real.log z / (r : ℝ) := by rw [le_div_iff₀ hrpos2]; simpa [mul_comm] using h1
            have h3 : (Nat.minFac (D n) : ℝ) = Real.exp (Real.log (Nat.minFac (D n) : ℝ)) := (Real.exp_log hqpos).symm; have h4 : z ^ (1 / (r : ℝ)) = Real.exp (Real.log z / (r : ℝ)) := by rw [Real.rpow_def_of_pos hzpos]; ring_nf
            rw [h3, h4]; exact Real.exp_le_exp.mpr h2
          exact le_trans (by exact_mod_cast (le_of_lt hlt)) hq_le_zir
        have hbp1 : ∀ b ∈ Bsetr, 1 ≤ b := by intro b hb; have hI := Finset.mem_Ioc.mp (Finset.mem_filter.mp hb).1; have hfl : 1 ≤ Nat.floor sqz := Nat.le_floor (by simpa using hsqz1); omega
        have hsigma := sigma_rough_bound_u9x2k x y u hu2 hyx ((16 : ℝ) ^ (400 * r)) (by positivity)
          B D Sfr Bsetr (hsubIoc hsubsetSfr)
          (fun n hn => (hspec n (hsubsetSfr hn)).2.1) hBset_mem hbp1
          (fun n hn => (hspec n (hsubsetSfr hn)).1)
          (fun n hn => hcop n (hsubsetSfr hn))
          (fun n hn => (hspec n (hsubsetSfr hn)).2.2.1)
          hSfr_rough (fun n hn => hfD n hn)
        have hlogw_ge_loglogz : Real.log (Real.log z) ≤ Real.log w := by
          have h1 : Real.log (Real.log z) ≤ Real.log Lx := Real.log_le_log hlogz_pos hlogz_le; have h2 : Real.log Lx ≤ Real.log w := by rw [hlogw_eq]; have : 0 ≤ Real.log (Real.log Lx) := Real.log_nonneg (by linarith); linarith
          exact h1.trans h2
        have hloglogz_pos : 0 < Real.log (Real.log z) := by
          apply Real.log_pos; have : 8 ≤ Real.log z := by have := hlogz_low; linarith
          linarith [Real.exp_one_gt_two]
        have hrle_loglog : (r : ℝ) ≤ Real.log z / Real.log (Real.log z) := by
          have h1 : (r : ℝ) ≤ Real.log z / Real.log w := hrle_rat; have h2 : Real.log z / Real.log w ≤ Real.log z / Real.log (Real.log z) := by rw [div_le_div_iff₀ hlogwpos hloglogz_pos]; exact mul_le_mul_of_nonneg_left hlogw_ge_loglogz hlogz_pos.le
          exact h1.trans h2
        have hran_r := hZ1 z hZ1z r (by omega) hrle_loglog; have hRansum : ∑ b ∈ Bsetr, F0 b / (b : ℝ) ≤ Cran * Real.exp (16 * (∑ p ∈ (Finset.Icc 1 (Nat.floor (z ^ (1 / (r : ℝ))))).filter Nat.Prime, (1 : ℝ) / (p : ℝ)) - (1 / 10) * (r : ℝ) * Real.log (r : ℝ)) := by
          have hfilt : Bsetr = (Finset.Ioc (Nat.floor (Real.sqrt z)) (Nat.floor z)).filter
              (fun b => ∀ p : ℕ, p.Prime → p ∣ b → (p : ℝ) ≤ z ^ (1 / (r : ℝ))) := by
            dsimp only [Bsetr]; rw [show Real.sqrt z = sqz by rw [hsqzdef, Real.sqrt_eq_rpow]]
          rw [hfilt]; simpa [hF0def] using hran_r
        have hN2 : 2 ≤ Nat.floor (z ^ (1 / (r : ℝ))) := by
          have hr0ge2 : 2 ≤ r0 := le_trans hr2 hrle_r0; have hr0pos : (0 : ℕ) < r0 := by omega
          have hr0posR : (0 : ℝ) < r0 := by exact_mod_cast hr0pos
          have hr0le : (r0 : ℝ) ≤ Real.log z / Real.log w := Nat.floor_le (by positivity); have hcross : (r0 : ℝ) * Real.log w ≤ Real.log z := (le_div_iff₀ hlogwpos).mp hr0le; have hlog_ge : Real.log w ≤ Real.log z / (r0 : ℝ) := by rw [le_div_iff₀ hr0posR]; simpa [mul_comm] using hcross
          have hlogzr0_ge2 : 2 ≤ Real.log z / (r0 : ℝ) := le_trans hlogw2 hlog_ge; have hzr0_ge2 : 2 ≤ z ^ (1 / (r0 : ℝ)) := by
            have hpos : 0 < z ^ (1 / (r0 : ℝ)) := Real.rpow_pos_of_pos hzpos _
            calc (2 : ℝ) = Real.exp (Real.log 2) := (Real.exp_log (by norm_num)).symm
              _ ≤ Real.exp (Real.log z / (r0 : ℝ)) := Real.exp_le_exp.mpr (le_trans hlog2le1 (le_trans (by norm_num : (1 : ℝ) ≤ 2) hlogzr0_ge2))
              _ = z ^ (1 / (r0 : ℝ)) := by rw [Real.rpow_def_of_pos hzpos]; ring_nf
          have hzr_ge : z ^ (1 / (r0 : ℝ)) ≤ z ^ (1 / (r : ℝ)) := by
            apply Real.rpow_le_rpow_of_exponent_le hz1; have hrr : (r : ℝ) ≤ (r0 : ℝ) := by exact_mod_cast hrle_r0
            exact one_div_le_one_div_of_le hrpos hrr
          exact Nat.le_floor (le_trans hzr0_ge2 hzr_ge)
        have hsumM : ∑ p ∈ (Finset.Icc 1 (Nat.floor (z ^ (1 / (r : ℝ))))).filter Nat.Prime, (1 : ℝ) / (p : ℝ) ≤ Real.log (Real.log z) + 12 := by
          have hM := sum_inv_primes_le_u9x2k (Nat.floor (z ^ (1 / (r : ℝ)))) hN2; have hNle : ((Nat.floor (z ^ (1 / (r : ℝ)))) : ℝ) ≤ z := by
            have h1 : ((Nat.floor (z ^ (1 / (r : ℝ)))) : ℝ) ≤ z ^ (1 / (r : ℝ)) := Nat.floor_le (by positivity); have h2 : z ^ (1 / (r : ℝ)) ≤ z := by
              calc z ^ (1 / (r : ℝ)) ≤ z ^ (1 : ℝ) := by
                    apply Real.rpow_le_rpow_of_exponent_le hz1; rw [one_div]; exact inv_le_one_of_one_le₀ (by exact_mod_cast (by omega : 1 ≤ r))
                _ = z := Real.rpow_one z
            exact h1.trans h2
          have hNpos : 0 < Real.log ((Nat.floor (z ^ (1 / (r : ℝ)))) : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < Nat.floor (z ^ (1 / (r : ℝ))))); have hlogle : Real.log ((Nat.floor (z ^ (1 / (r : ℝ)))) : ℝ) ≤ Real.log z := Real.log_le_log (by positivity) hNle; have hloglogle : Real.log (Real.log ((Nat.floor (z ^ (1 / (r : ℝ)))) : ℝ)) ≤ Real.log (Real.log z) := Real.log_le_log hNpos hlogle; linarith
        have hExpM : Real.exp (16 * (∑ p ∈ (Finset.Icc 1 (Nat.floor (z ^ (1 / (r : ℝ))))).filter Nat.Prime, (1 : ℝ) / (p : ℝ))) ≤ Real.exp 192 * (Real.log z) ^ 16 := by
          have h1 : 16 * (∑ p ∈ (Finset.Icc 1 (Nat.floor (z ^ (1 / (r : ℝ))))).filter Nat.Prime, (1 : ℝ) / (p : ℝ)) ≤ 16 * (Real.log (Real.log z) + 12) := mul_le_mul_of_nonneg_left hsumM (by norm_num); have hexp16 : Real.exp (16 * Real.log (Real.log z)) = (Real.log z) ^ 16 := by rw [← Real.rpow_natCast (Real.log z) 16, Real.rpow_def_of_pos hlogz_pos]; ring_nf
          calc Real.exp (16 * (∑ p ∈ (Finset.Icc 1 (Nat.floor (z ^ (1 / (r : ℝ))))).filter Nat.Prime, (1 : ℝ) / (p : ℝ)))
              ≤ Real.exp (16 * (Real.log (Real.log z) + 12)) := Real.exp_le_exp.mpr h1
            _ = Real.exp (16 * Real.log (Real.log z) + 192) := by congr 1; ring
            _ = Real.exp (16 * Real.log (Real.log z)) * Real.exp 192 := Real.exp_add _ _
            _ = Real.exp 192 * (Real.log z) ^ 16 := by rw [hexp16]; ring
        have hSval : ∑ b ∈ Bsetr, F0 b / (b : ℝ) ≤ Cran * Real.exp 192 * (Real.log z) ^ 16 * Real.exp (-(1 / 10) * (r : ℝ) * Real.log (r : ℝ)) := by
          calc ∑ b ∈ Bsetr, F0 b / (b : ℝ)
              ≤ Cran * Real.exp (16 * (∑ p ∈ (Finset.Icc 1 (Nat.floor (z ^ (1 / (r : ℝ))))).filter Nat.Prime, (1 : ℝ) / (p : ℝ)) - (1 / 10) * (r : ℝ) * Real.log (r : ℝ)) := hRansum
            _ = Cran * Real.exp (16 * (∑ p ∈ (Finset.Icc 1 (Nat.floor (z ^ (1 / (r : ℝ))))).filter Nat.Prime, (1 : ℝ) / (p : ℝ))) * Real.exp (-(1 / 10) * (r : ℝ) * Real.log (r : ℝ)) := by
                have harg : 16 * (∑ p ∈ (Finset.Icc 1 (Nat.floor (z ^ (1 / (r : ℝ))))).filter Nat.Prime, (1 : ℝ) / (p : ℝ)) - (1 / 10) * (r : ℝ) * Real.log (r : ℝ) = 16 * (∑ p ∈ (Finset.Icc 1 (Nat.floor (z ^ (1 / (r : ℝ))))).filter Nat.Prime, (1 : ℝ) / (p : ℝ)) + (-(1 / 10) * (r : ℝ) * Real.log (r : ℝ)) := by ring
                rw [harg, Real.exp_add]; ring
            _ ≤ Cran * (Real.exp 192 * (Real.log z) ^ 16) * Real.exp (-(1 / 10) * (r : ℝ) * Real.log (r : ℝ)) := by apply mul_le_mul_of_nonneg_right _ (by positivity); exact mul_le_mul_of_nonneg_left hExpM hCranpos.le
            _ = Cran * Real.exp 192 * (Real.log z) ^ 16 * Real.exp (-(1 / 10) * (r : ℝ) * Real.log (r : ℝ)) := by ring
        have hSsum : ∑ b ∈ Bsetr, F0 b ≤ z * (Cran * Real.exp 192 * (Real.log z) ^ 16 * Real.exp (-(1 / 10) * (r : ℝ) * Real.log (r : ℝ))) := by
          have hterm : ∀ b ∈ Bsetr, F0 b ≤ z * (F0 b / (b : ℝ)) := by
            intro b hb; have hb1 : 1 ≤ b := hbp1 b hb; have hbz : (b : ℝ) ≤ z := by have hI := Finset.mem_Ioc.mp (Finset.mem_filter.mp hb).1; exact le_trans (by exact_mod_cast hI.2) (Nat.floor_le hzpos.le)
            have hF0val : F0 b = (b : ℝ) * (F0 b / (b : ℝ)) := by
              have hb0 : (b : ℝ) ≠ 0 := by exact_mod_cast (by omega : b ≠ 0)
              exact (mul_div_cancel₀ (F0 b) hb0).symm
            have hF0nn : 0 ≤ F0 b := by rw [hF0def]; exact pow_nonneg (Nat.cast_nonneg _) 4
            have hbpos : 0 < (b : ℝ) := by exact_mod_cast (by omega : 0 < b)
            calc F0 b = (b : ℝ) * (F0 b / (b : ℝ)) := hF0val
              _ ≤ z * (F0 b / (b : ℝ)) := mul_le_mul_of_nonneg_right hbz (div_nonneg hF0nn hbpos.le)
          calc ∑ b ∈ Bsetr, F0 b ≤ ∑ b ∈ Bsetr, z * (F0 b / (b : ℝ)) := Finset.sum_le_sum hterm
            _ = z * (∑ b ∈ Bsetr, F0 b / (b : ℝ)) := by rw [Finset.mul_sum]
            _ ≤ z * (Cran * Real.exp 192 * (Real.log z) ^ 16 * Real.exp (-(1 / 10) * (r : ℝ) * Real.log (r : ℝ))) := by apply mul_le_mul_of_nonneg_left hSval hzpos.le
        have hlogu_pos : 0 < Real.log u := by linarith
        have hu_le_z13 : u ≤ z ^ (1 / 3 : ℝ) := by
          rw [hudef]; apply Real.rpow_le_rpow_of_exponent_le hz1; have hr3 : (3 : ℝ) ≤ (r : ℝ) + 1 := by
            have h : (3 : ℕ) ≤ r + 1 := by omega
            exact_mod_cast h
          exact one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 3) hr3
        have hbracket : ∑ b ∈ Bsetr, F0 b * (2 * ((y : ℝ) / (b : ℝ) + 1) / Real.log u + u * (1 + Real.log u) ^ 3) ≤ (2 * ((y : ℝ) + z) * (((r : ℝ) + 1) / Real.log z) + z ^ (4 / 3 : ℝ) * (1 + Real.log z) ^ 3) * (Cran * Real.exp 192 * (Real.log z) ^ 16 * Real.exp (-(1 / 10) * (r : ℝ) * Real.log (r : ℝ))) := by
          have hexpand : ∑ b ∈ Bsetr, F0 b * (2 * ((y : ℝ) / (b : ℝ) + 1) / Real.log u + u * (1 + Real.log u) ^ 3) = (2 / Real.log u) * ((y : ℝ) * (∑ b ∈ Bsetr, F0 b / (b : ℝ)) + (∑ b ∈ Bsetr, F0 b)) + u * (1 + Real.log u) ^ 3 * (∑ b ∈ Bsetr, F0 b) := by
            symm
            rw [mul_add, ← mul_assoc, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]; apply Finset.sum_congr rfl; intro b hb; have hb0 : (b : ℝ) ≠ 0 := by have hb1 := hbp1 b hb; exact_mod_cast (by omega : b ≠ 0)
            have hlu0 : Real.log u ≠ 0 := ne_of_gt hlogu_pos; field_simp
            try ring
          rw [hexpand]; have h1 : 2 / Real.log u = 2 * (((r : ℝ) + 1) / Real.log z) := by rw [hlogu_eq]; field_simp; try ring
          have h2 : u * (1 + Real.log u) ^ 3 * (∑ b ∈ Bsetr, F0 b) ≤ z ^ (4 / 3 : ℝ) * (1 + Real.log z) ^ 3 * (Cran * Real.exp 192 * (Real.log z) ^ 16 * Real.exp (-(1 / 10) * (r : ℝ) * Real.log (r : ℝ))) := by
            have hu_le : u ≤ z ^ (1 / 3 : ℝ) := hu_le_z13; have hlogu_le' : Real.log u ≤ Real.log z := hlogu_le; have hpow : (1 + Real.log u) ^ 3 ≤ (1 + Real.log z) ^ 3 := pow_le_pow_left₀ (by linarith) (by linarith) 3; have hS := hSsum; have hz1' : (1 : ℝ) ≤ z := hz1; have hprod : u * z ≤ z ^ (4 / 3 : ℝ) := by
              have hz13 : z ^ (1 / 3 : ℝ) * z = z ^ (4 / 3 : ℝ) := by rw [show (4 / 3 : ℝ) = 1 / 3 + 1 by norm_num, Real.rpow_add hzpos, Real.rpow_one]
              rw [← hz13]; exact mul_le_mul_of_nonneg_right hu_le hzpos.le
            calc u * (1 + Real.log u) ^ 3 * (∑ b ∈ Bsetr, F0 b)
                ≤ u * (1 + Real.log z) ^ 3 * (z * (Cran * Real.exp 192 * (Real.log z) ^ 16 * Real.exp (-(1 / 10) * (r : ℝ) * Real.log (r : ℝ)))) := by
                  have hu0 : (0 : ℝ) ≤ u := le_trans (by norm_num : (0 : ℝ) ≤ 2) hu2; have hpowz0 : 0 ≤ (1 + Real.log z) ^ 3 := pow_nonneg (by linarith [hlogz_pos]) 3; have hmul1 : u * (1 + Real.log u) ^ 3 ≤ u * (1 + Real.log z) ^ 3 := mul_le_mul_of_nonneg_left hpow hu0; have hS0 : 0 ≤ ∑ b ∈ Bsetr, F0 b := by apply Finset.sum_nonneg; intro b hb; rw [hF0def]; exact pow_nonneg (Nat.cast_nonneg _) 4
                  exact mul_le_mul hmul1 hS hS0 (mul_nonneg hu0 hpowz0)
              _ = (u * z) * (1 + Real.log z) ^ 3 * (Cran * Real.exp 192 * (Real.log z) ^ 16 * Real.exp (-(1 / 10) * (r : ℝ) * Real.log (r : ℝ))) := by ring
              _ ≤ z ^ (4 / 3 : ℝ) * (1 + Real.log z) ^ 3 * (Cran * Real.exp 192 * (Real.log z) ^ 16 * Real.exp (-(1 / 10) * (r : ℝ) * Real.log (r : ℝ))) := by apply mul_le_mul_of_nonneg_right _ (by positivity); apply mul_le_mul_of_nonneg_right hprod (by positivity)
          have h3 : (2 / Real.log u) * ((y : ℝ) * (∑ b ∈ Bsetr, F0 b / (b : ℝ)) + (∑ b ∈ Bsetr, F0 b)) ≤ 2 * (((r : ℝ) + 1) / Real.log z) * (((y : ℝ) + z) * (Cran * Real.exp 192 * (Real.log z) ^ 16 * Real.exp (-(1 / 10) * (r : ℝ) * Real.log (r : ℝ)))) := by
            rw [h1]; have hsumY : (y : ℝ) * (∑ b ∈ Bsetr, F0 b / (b : ℝ)) + (∑ b ∈ Bsetr, F0 b) ≤ ((y : ℝ) + z) * (Cran * Real.exp 192 * (Real.log z) ^ 16 * Real.exp (-(1 / 10) * (r : ℝ) * Real.log (r : ℝ))) := by
              have hA : (y : ℝ) * (∑ b ∈ Bsetr, F0 b / (b : ℝ)) ≤ (y : ℝ) * (Cran * Real.exp 192 * (Real.log z) ^ 16 * Real.exp (-(1 / 10) * (r : ℝ) * Real.log (r : ℝ))) := mul_le_mul_of_nonneg_left hSval (Nat.cast_nonneg y)
              calc (y : ℝ) * (∑ b ∈ Bsetr, F0 b / (b : ℝ)) + (∑ b ∈ Bsetr, F0 b)
                  ≤ (y : ℝ) * (Cran * Real.exp 192 * (Real.log z) ^ 16 * Real.exp (-(1 / 10) * (r : ℝ) * Real.log (r : ℝ))) + z * (Cran * Real.exp 192 * (Real.log z) ^ 16 * Real.exp (-(1 / 10) * (r : ℝ) * Real.log (r : ℝ))) := add_le_add hA hSsum
                _ = ((y : ℝ) + z) * (Cran * Real.exp 192 * (Real.log z) ^ 16 * Real.exp (-(1 / 10) * (r : ℝ) * Real.log (r : ℝ))) := by ring
            have hcoefpos : 0 ≤ 2 * (((r : ℝ) + 1) / Real.log z) := by positivity
            exact mul_le_mul_of_nonneg_left hsumY hcoefpos
          have h4 := add_le_add h3 h2; exact h4.trans_eq (by ring)
        have hsig := hsigma; have hsig2 : ∑ n ∈ Sfr, F0 n ≤ (16 : ℝ) ^ (400 * r) * ∑ b ∈ Bsetr, F0 b * (2 * ((y : ℝ) / (b : ℝ) + 1) / Real.log u + u * (1 + Real.log u) ^ 3) := hsig; have hbound1 := hsig2.trans (mul_le_mul_of_nonneg_left hbracket (by positivity)); simpa [mul_assoc, mul_comm, mul_left_comm] using hbound1
      have hsumIVbound : ∑ n ∈ SIV, F0 n ≤ ∑ r ∈ Finset.Icc 2 r0, ((16 : ℝ) ^ (400 * r) * (Cran * Real.exp 192 * (Real.log z) ^ 16 * Real.exp (-(1 / 10) * (r : ℝ) * Real.log (r : ℝ))) * (2 * ((y : ℝ) + z) * (((r : ℝ) + 1) / Real.log z) + z ^ (4 / 3 : ℝ) * (1 + Real.log z) ^ 3)) := by rw [hsumIVfiber]; apply Finset.sum_le_sum; intro r hr; exact hfiber_bound r hr
      have hV8a := hV8 r0; have hV8b : ∑ r ∈ Finset.Icc 2 r0, ((16 : ℝ) ^ 400) ^ r * Real.exp (-(1 / 10) * (r : ℝ) * Real.log (r : ℝ)) ≤ Cv8 := by
        refine le_trans ?_ hV8a
        apply Finset.sum_le_sum; intro r hr; have hr2 : 2 ≤ r := (Finset.mem_Icc.mp hr).1; have hE0 : 0 ≤ Real.exp (-(1 / 10) * (r : ℝ) * Real.log (r : ℝ)) := by positivity
        have hA0 : 0 ≤ ((16 : ℝ) ^ 400) ^ r := by positivity
        have hr1 : (1 : ℝ) ≤ (r : ℝ) + 1 := by simpa using add_le_add_right (Nat.cast_nonneg r) 1
        have hA1 : ((16 : ℝ) ^ 400) ^ r ≤ ((16 : ℝ) ^ 400) ^ r * ((r : ℝ) + 1) := by simpa using mul_le_mul_of_nonneg_left hr1 hA0
        exact mul_le_mul_of_nonneg_right hA1 hE0
      have hsumIValg : ∑ r ∈ Finset.Icc 2 r0, ((16 : ℝ) ^ (400 * r) * (Cran * Real.exp 192 * (Real.log z) ^ 16 * Real.exp (-(1 / 10) * (r : ℝ) * Real.log (r : ℝ))) * (2 * ((y : ℝ) + z) * (((r : ℝ) + 1) / Real.log z) + z ^ (4 / 3 : ℝ) * (1 + Real.log z) ^ 3)) ≤ cIV * (y : ℝ) * Lx ^ 16 := by
        have hfac : ∀ r ∈ Finset.Icc 2 r0, ((16 : ℝ) ^ (400 * r) * (Cran * Real.exp 192 * (Real.log z) ^ 16 * Real.exp (-(1 / 10) * (r : ℝ) * Real.log (r : ℝ))) * (2 * ((y : ℝ) + z) * (((r : ℝ) + 1) / Real.log z) + z ^ (4 / 3 : ℝ) * (1 + Real.log z) ^ 3)) ≤ (Cran * Real.exp 192 * (Real.log z) ^ 16) * (2 * ((y : ℝ) + z) / Real.log z * (((16 : ℝ) ^ 400) ^ r * ((r : ℝ) + 1) * Real.exp (-(1 / 10) * (r : ℝ) * Real.log (r : ℝ))) + z ^ (4 / 3 : ℝ) * (1 + Real.log z) ^ 3 * (((16 : ℝ) ^ 400) ^ r * Real.exp (-(1 / 10) * (r : ℝ) * Real.log (r : ℝ)))) := by
          intro r hr; have hKdb : (16 : ℝ) ^ (400 * r) = ((16 : ℝ) ^ 400) ^ r := by rw [pow_mul]
          rw [hKdb]; ring_nf; exact le_rfl
        have hsum1 : ∑ r ∈ Finset.Icc 2 r0, (((16 : ℝ) ^ 400) ^ r * ((r : ℝ) + 1) * Real.exp (-(1 / 10) * (r : ℝ) * Real.log (r : ℝ))) ≤ Cv8 := hV8a
        calc ∑ r ∈ Finset.Icc 2 r0, ((16 : ℝ) ^ (400 * r) * (Cran * Real.exp 192 * (Real.log z) ^ 16 * Real.exp (-(1 / 10) * (r : ℝ) * Real.log (r : ℝ))) * (2 * ((y : ℝ) + z) * (((r : ℝ) + 1) / Real.log z) + z ^ (4 / 3 : ℝ) * (1 + Real.log z) ^ 3))
            ≤ ∑ r ∈ Finset.Icc 2 r0, (Cran * Real.exp 192 * (Real.log z) ^ 16) * (2 * ((y : ℝ) + z) / Real.log z * (((16 : ℝ) ^ 400) ^ r * ((r : ℝ) + 1) * Real.exp (-(1 / 10) * (r : ℝ) * Real.log (r : ℝ))) + z ^ (4 / 3 : ℝ) * (1 + Real.log z) ^ 3 * (((16 : ℝ) ^ 400) ^ r * Real.exp (-(1 / 10) * (r : ℝ) * Real.log (r : ℝ)))) := Finset.sum_le_sum hfac
          _ = (Cran * Real.exp 192 * (Real.log z) ^ 16) * (2 * ((y : ℝ) + z) / Real.log z * (∑ r ∈ Finset.Icc 2 r0, ((16 : ℝ) ^ 400) ^ r * ((r : ℝ) + 1) * Real.exp (-(1 / 10) * (r : ℝ) * Real.log (r : ℝ))) + z ^ (4 / 3 : ℝ) * (1 + Real.log z) ^ 3 * (∑ r ∈ Finset.Icc 2 r0, ((16 : ℝ) ^ 400) ^ r * Real.exp (-(1 / 10) * (r : ℝ) * Real.log (r : ℝ)))) := by
              conv_rhs => rw [mul_add, ← mul_assoc, ← mul_assoc, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
              apply Finset.sum_congr rfl; intro r hr; ring
          _ ≤ (Cran * Real.exp 192 * (Real.log z) ^ 16) * (2 * ((y : ℝ) + z) / Real.log z * Cv8 + z ^ (4 / 3 : ℝ) * (1 + Real.log z) ^ 3 * Cv8) := by
              apply mul_le_mul_of_nonneg_left _ (by positivity); have hpos1 : 0 ≤ 2 * ((y : ℝ) + z) / Real.log z := by positivity
              have hpos2 : 0 ≤ z ^ (4 / 3 : ℝ) * (1 + Real.log z) ^ 3 := by positivity
              exact add_le_add (mul_le_mul_of_nonneg_left hsum1 hpos1)
                (mul_le_mul_of_nonneg_left hV8b hpos2)
          _ ≤ cIV * (y : ℝ) * Lx ^ 16 := by
              have hlogz_pow : Real.log z ^ 16 ≤ Lx ^ 16 := pow_le_pow_left₀ hlogz_pos.le hlogz_le 16; have hy0 : (0 : ℝ) ≤ y := Nat.cast_nonneg y; have hz0 : (0 : ℝ) ≤ z := hzpos.le; have hLx1 : 1 ≤ Lx := by linarith
              have hLx3 : Lx ≤ Lx ^ 16 := by
                calc Lx = Lx ^ 1 := (pow_one Lx).symm
                  _ ≤ Lx ^ 16 := pow_le_pow_right₀ hLx1 (by norm_num)
              have hlogz15 : Real.log z ^ 15 ≤ Lx ^ 16 := by
                have h1 : Real.log z ^ 15 ≤ Lx ^ 15 := pow_le_pow_left₀ hlogz_pos.le hlogz_le 15; have h2 : Lx ^ 15 ≤ Lx ^ 16 := by
                  calc Lx ^ 15 = Lx ^ 15 * 1 := by ring
                    _ ≤ Lx ^ 15 * Lx := mul_le_mul_of_nonneg_left hLx1 (by positivity)
                    _ = Lx ^ 16 := by ring
                exact h1.trans h2
              have hpart1 : 2 * ((y : ℝ) + z) / Real.log z * Cv8 * Real.log z ^ 16 ≤ 4 * (y : ℝ) * Cv8 * Lx ^ 16 := by
                have h1 : (y : ℝ) + z ≤ 2 * (y : ℝ) := by linarith [hz_le_y]
                have h2 : 2 * ((y : ℝ) + z) / Real.log z * Real.log z ^ 16 = 2 * ((y : ℝ) + z) * Real.log z ^ 15 := by have hne : Real.log z ≠ 0 := ne_of_gt hlogz_pos; field_simp
                have h3 : 2 * ((y : ℝ) + z) ≤ 4 * (y : ℝ) := by linarith
                have h4 : 2 * ((y : ℝ) + z) * Real.log z ^ 15 ≤ 4 * (y : ℝ) * Lx ^ 16 := by apply mul_le_mul h3 hlogz15 (by positivity) (by positivity)
                calc 2 * ((y : ℝ) + z) / Real.log z * Cv8 * Real.log z ^ 16
                    = (2 * ((y : ℝ) + z) / Real.log z * Real.log z ^ 16) * Cv8 := by ring
                  _ = (2 * ((y : ℝ) + z) * Real.log z ^ 15) * Cv8 := by rw [h2]
                  _ ≤ (4 * (y : ℝ) * Lx ^ 16) * Cv8 := mul_le_mul_of_nonneg_right h4 hCv80
                  _ = 4 * (y : ℝ) * Cv8 * Lx ^ 16 := by ring
              have hpart2 : z ^ (4 / 3 : ℝ) * (1 + Real.log z) ^ 3 * Cv8 * Real.log z ^ 16 ≤ Cv8 * (y : ℝ) * Lx ^ 16 := by
                have h1 : Real.log z ^ 16 ≤ (1 + Real.log z) ^ 16 := by apply pow_le_pow_left₀ hlogz_pos.le; linarith
                have h2 : (1 + Real.log z) ^ 3 * Real.log z ^ 16 ≤ (1 + Real.log z) ^ 19 := by
                  calc (1 + Real.log z) ^ 3 * Real.log z ^ 16
                      ≤ (1 + Real.log z) ^ 3 * (1 + Real.log z) ^ 16 := mul_le_mul_of_nonneg_left h1 (by positivity)
                    _ = (1 + Real.log z) ^ 19 := by ring
                have h3 : z ^ (4 / 3 : ℝ) * (1 + Real.log z) ^ 19 ≤ (y : ℝ) := hcutIV; have h4 : z ^ (4 / 3 : ℝ) * (1 + Real.log z) ^ 3 * Real.log z ^ 16 ≤ (y : ℝ) := by
                  calc z ^ (4 / 3 : ℝ) * (1 + Real.log z) ^ 3 * Real.log z ^ 16
                      = z ^ (4 / 3 : ℝ) * ((1 + Real.log z) ^ 3 * Real.log z ^ 16) := by ring
                    _ ≤ z ^ (4 / 3 : ℝ) * (1 + Real.log z) ^ 19 := by apply mul_le_mul_of_nonneg_left h2 (by positivity)
                    _ ≤ (y : ℝ) := h3
                have h5 : 0 ≤ (y : ℝ) := hy0
                calc z ^ (4 / 3 : ℝ) * (1 + Real.log z) ^ 3 * Cv8 * Real.log z ^ 16
                    = Cv8 * (z ^ (4 / 3 : ℝ) * (1 + Real.log z) ^ 3 * Real.log z ^ 16) := by ring
                  _ ≤ Cv8 * (y : ℝ) := mul_le_mul_of_nonneg_left h4 hCv80
                  _ ≤ Cv8 * (y : ℝ) * Lx ^ 16 := by
                      have hL3 : 1 ≤ Lx ^ 16 := by
                        calc (1 : ℝ) = 1 ^ 16 := by norm_num
                          _ ≤ Lx ^ 16 := pow_le_pow_left₀ (by norm_num) hLx1 16
                      have hpos : 0 ≤ Cv8 * (y : ℝ) := mul_nonneg hCv80 hy0; simpa using mul_le_mul_of_nonneg_left hL3 hpos
              calc (Cran * Real.exp 192 * (Real.log z) ^ 16) * (2 * ((y : ℝ) + z) / Real.log z * Cv8 + z ^ (4 / 3 : ℝ) * (1 + Real.log z) ^ 3 * Cv8)
                  = Cran * Real.exp 192 * ((2 * ((y : ℝ) + z) / Real.log z * Cv8 * Real.log z ^ 16) + (z ^ (4 / 3 : ℝ) * (1 + Real.log z) ^ 3 * Cv8 * Real.log z ^ 16)) := by ring
                _ ≤ Cran * Real.exp 192 * (4 * (y : ℝ) * Cv8 * Lx ^ 16 + Cv8 * (y : ℝ) * Lx ^ 16) := by apply mul_le_mul_of_nonneg_left _ (by positivity); exact add_le_add hpart1 hpart2
                _ = 5 * Cran * Real.exp 192 * Cv8 * (y : ℝ) * Lx ^ 16 := by ring
                _ ≤ cIV * (y : ℝ) * Lx ^ 16 := by
                    have hExp48 : 0 < Real.exp 192 := Real.exp_pos 192; have hposL : (0 : ℝ) ≤ (y : ℝ) * Lx ^ 16 := by positivity
                    have hcoef : 5 * Cran * Real.exp 192 * Cv8 ≤ cIV := by
                      dsimp only [cIV]; have h1 : 5 * Cv8 ≤ 1000 * (Cv8 + 1) := by have hb : 5 * Cv8 ≤ 1000 * Cv8 := mul_le_mul_of_nonneg_right (by norm_num : (5 : ℝ) ≤ 1000) hCv80; have hc : 1000 * Cv8 ≤ 1000 * (Cv8 + 1) := mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) (by norm_num); exact hb.trans hc
                      have h2 : Cran * Real.exp 192 * (5 * Cv8) ≤ Cran * Real.exp 192 * (1000 * (Cv8 + 1)) := by apply mul_le_mul_of_nonneg_left h1 (by positivity)
                      simpa [mul_assoc, mul_left_comm, mul_comm] using h2
                    calc 5 * Cran * Real.exp 192 * Cv8 * (y : ℝ) * Lx ^ 16
                        = (5 * Cran * Real.exp 192 * Cv8) * ((y : ℝ) * Lx ^ 16) := by ring
                      _ ≤ cIV * ((y : ℝ) * Lx ^ 16) := mul_le_mul_of_nonneg_right hcoef hposL
                      _ = cIV * (y : ℝ) * Lx ^ 16 := by ring
      exact hsumIVbound.trans hsumIValg
    · push Not at hwle
      have hempty : SIV = ∅ := by apply Finset.eq_empty_iff_forall_notMem.mpr; intro n hn; have hR2 : n ∈ R2s := (Finset.mem_filter.mp hn).1; have hR1 : n ∈ R1s := (Finset.mem_filter.mp hR2).1; have hqgt : w < (Nat.minFac (D n) : ℝ) := lt_of_not_ge (Finset.mem_filter.mp hn).2; have hqle : (Nat.minFac (D n) : ℝ) ≤ sqz := le_of_not_gt (Finset.mem_filter.mp hR1).2; linarith
      rw [hempty]; simp only [Finset.sum_empty]; have hy0 : (0 : ℝ) ≤ y := Nat.cast_nonneg y; have hL3 : (0 : ℝ) ≤ Lx ^ 16 := by positivity
      exact mul_nonneg (mul_nonneg hcIV0 hy0) hL3
  have hBoundSmall : ∑ n ∈ Ssmall, F0 n ≤ cSm * (y : ℝ) * Lx ^ 16 := by
    have hsub : Ssmall ⊆ Finset.Icc 1 (Nat.floor z) := by intro n hn; have hmem := Finset.mem_filter.mp hn; have hI := Finset.mem_Ioc.mp hmem.1; exact Finset.mem_Icc.mpr ⟨by omega, hmem.2⟩
    have hsum1 : ∑ n ∈ Ssmall, F0 n ≤ ∑ n ∈ Finset.Icc 1 (Nat.floor z), F0 n := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun n _ _ => by rw [hF0def]; exact pow_nonneg (Nat.cast_nonneg _) 4); have hsum2 : ∑ n ∈ Finset.Icc 1 (Nat.floor z), F0 n ≤ (Nat.floor z : ℝ) * (1 + Real.log (Nat.floor z)) ^ 16 := by simpa [hF0def] using sum_f_Icc_le_u9x2k (Nat.floor z)
    have hfz : (Nat.floor z : ℝ) ≤ z := Nat.floor_le hzpos.le; have hflpos : 0 < (Nat.floor z : ℝ) := by exact_mod_cast (by omega : 0 < Nat.floor z)
    have hlogfl : Real.log (Nat.floor z : ℝ) ≤ Real.log z := Real.log_le_log hflpos hfz; have hflog0 : 0 ≤ Real.log (Nat.floor z : ℝ) := Real.log_nonneg (by exact_mod_cast hfloorz1); have hpow1 : (1 + Real.log (Nat.floor z : ℝ)) ^ 16 ≤ (1 + Real.log z) ^ 16 := pow_le_pow_left₀ (add_nonneg zero_le_one hflog0) (add_le_add_right hlogfl 1) 16; have hLx1 : 1 ≤ Lx := by linarith
    have hLx3 : 1 ≤ Lx ^ 16 := by
      calc (1 : ℝ) = 1 ^ 16 := by norm_num
        _ ≤ Lx ^ 16 := pow_le_pow_left₀ (by norm_num) hLx1 16
    calc ∑ n ∈ Ssmall, F0 n ≤ ∑ n ∈ Finset.Icc 1 (Nat.floor z), F0 n := hsum1
      _ ≤ (Nat.floor z : ℝ) * (1 + Real.log (Nat.floor z)) ^ 16 := hsum2
      _ ≤ z * (1 + Real.log z) ^ 16 := by apply mul_le_mul hfz hpow1 (by positivity) hzpos.le
      _ ≤ (y : ℝ) := hsmallZ
      _ ≤ cSm * (y : ℝ) * Lx ^ 16 := by
          have hy0 : (0 : ℝ) ≤ y := Nat.cast_nonneg y; have hc : (1 : ℝ) ≤ cSm := by dsimp only [cSm]; norm_num
          have h1 : (y : ℝ) ≤ cSm * (y : ℝ) := by
            calc (y : ℝ) = 1 * (y : ℝ) := (one_mul _).symm
              _ ≤ cSm * (y : ℝ) := mul_le_mul_of_nonneg_right hc hy0
          have h2 : cSm * (y : ℝ) ≤ cSm * (y : ℝ) * Lx ^ 16 := by have hpos : 0 ≤ cSm * (y : ℝ) := mul_nonneg hcSm0 hy0; simpa using mul_le_mul_of_nonneg_left hLx3 hpos
          linarith
  have hspIoc : ∑ n ∈ Finset.Ioc (x - y) x, F0 n = ∑ n ∈ Ssmall, F0 n + ∑ n ∈ Slarge, F0 n := by
    simpa only [Ssmall, Slarge] using
      (Finset.sum_filter_add_sum_filter_not (Finset.Ioc (x - y) x) (fun n => n ≤ Nat.floor z)
        (fun n => F0 n)).symm
  have hspSlarge1 : ∑ n ∈ Slarge, F0 n = ∑ n ∈ SI, F0 n + ∑ n ∈ R1s, F0 n := by
    simpa only [SI, R1s] using
      (Finset.sum_filter_add_sum_filter_not Slarge (fun n => sqz < (Nat.minFac (D n) : ℝ))
        (fun n => F0 n)).symm
  have hspR1 : ∑ n ∈ R1s, F0 n = ∑ n ∈ SII, F0 n + ∑ n ∈ R2s, F0 n := by
    simpa only [SII, R2s] using
      (Finset.sum_filter_add_sum_filter_not R1s (fun n => (B n : ℝ) ≤ sqz)
        (fun n => F0 n)).symm
  have hspR2 : ∑ n ∈ R2s, F0 n = ∑ n ∈ SIII, F0 n + ∑ n ∈ SIV, F0 n := by
    simpa only [SIII, SIV] using
      (Finset.sum_filter_add_sum_filter_not R2s (fun n => (Nat.minFac (D n) : ℝ) ≤ w)
        (fun n => F0 n)).symm
  have hsumFinal : ∑ n ∈ Finset.Ioc (x - y) x, F0 n ≤ Cmain * (y : ℝ) * Lx ^ 16 := by
    rw [hspIoc, hspSlarge1, hspR1, hspR2]; have hy0 : (0 : ℝ) ≤ y := Nat.cast_nonneg y; have hLx3n : 0 ≤ Lx ^ 16 := by positivity
    have h1 := hBoundSmall; have h2 := hBoundI; have h3 := hBoundII; have h4 := hBoundIII; have h5 := hBoundIV; have hs : cSm + cI + cII + cIII + cIV ≤ Cmain := by dsimp only [Cmain]; linarith
    have hsum := add_le_add h1 (add_le_add h2 (add_le_add h3 (add_le_add h4 h5)))
    calc ∑ n ∈ Ssmall, F0 n + (∑ n ∈ SI, F0 n + (∑ n ∈ SII, F0 n + (∑ n ∈ SIII, F0 n + ∑ n ∈ SIV, F0 n)))
        ≤ (cSm + cI + cII + cIII + cIV) * (y : ℝ) * Lx ^ 16 := by
          have eq : (cSm + cI + cII + cIII + cIV) * (y : ℝ) * Lx ^ 16 = cSm * (y : ℝ) * Lx ^ 16 + (cI * (y : ℝ) * Lx ^ 16 + (cII * (y : ℝ) * Lx ^ 16 + (cIII * (y : ℝ) * Lx ^ 16 + cIV * (y : ℝ) * Lx ^ 16))) := by ring
          rw [eq]; exact hsum
      _ ≤ Cmain * (y : ℝ) * Lx ^ 16 := by apply mul_le_mul_of_nonneg_right _ (by positivity); exact mul_le_mul_of_nonneg_right hs hy0
  simpa [hF0def, hLxdef] using hsumFinal
private theorem intervalLength561_ge_one_u9x2k (ε x : ℝ) (hε : 0 < ε) (hx : 3 ≤ x) :
    1 ≤ intervalLength561 ε x := by
  unfold intervalLength561
  apply Real.one_le_rpow
  · linarith
  · have h1 : (0 : ℝ) ≤ 2 * (1 / 16 - 1 / 10 ^ 5) := by norm_num
    exact mul_nonneg (by linarith) h1
private lemma leaf_log_lower_u9x2k (x : ℝ) (hx : 3 ≤ x) : 1 ≤ Real.log x := by
  exact _root_.LeanLab.Dudek2014.log_ge_one hx

private lemma shiu_d4_real_u9x2k :
    ∃ K X : ℝ, 0 ≤ K ∧ ∀ v y : ℝ, X ≤ v → v ^ (1 / 20 : ℝ) ≤ y → y ≤ v →
      (∑ n ∈ Finset.Ioc ⌊v - y⌋₊ ⌊v⌋₊, (n.divisors.card : ℝ) ^ 4) ≤
        K * y * (Real.log v) ^ (16 : ℕ) := by
  obtain ⟨C, hC0, hEv⟩ := shiu_main_ev_u9x2k
  rw [Filter.eventually_atTop] at hEv
  obtain ⟨X0, hX0⟩ := hEv
  have h4C : 0 ≤ 4 * C := mul_nonneg (by norm_num) hC0; refine ⟨4 * C, max (X0 : ℝ) 100, h4C, ?_⟩
  intro v y hv hylow hyv; have hv100 : 100 ≤ v := le_trans (le_max_right _ _) hv; have hvX0 : (X0 : ℝ) ≤ v := le_trans (le_max_left _ _) hv; have hvpos : 0 < v := by linarith
  let N : ℕ := ⌊v⌋₊; have hX0N : X0 ≤ N := Nat.le_floor (n := X0) hvX0; have hNpos : 1 ≤ N := Nat.le_floor (n := 1) (by exact_mod_cast (show (1 : ℝ) ≤ v by linarith)); have hNposR : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hN_le_v : (N : ℝ) ≤ v := Nat.floor_le hvpos.le; have hv_lt_N1 : v < (N : ℝ) + 1 := Nat.lt_floor_add_one v; have hlogN0 : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg (show (1 : ℝ) ≤ (N : ℝ) by exact_mod_cast hNpos); have hlogN_le_v : Real.log (N : ℝ) ≤ Real.log v := Real.log_le_log hNposR hN_le_v; have hpowlog : (Real.log (N : ℝ)) ^ 16 ≤ (Real.log v) ^ 16 := pow_le_pow_left₀ hlogN0 hlogN_le_v 16; have hEvN := hX0 N hX0N; have hylow_pos : 0 < y := lt_of_lt_of_le (Real.rpow_pos_of_pos hvpos _) hylow; have hy1 : 1 ≤ y := by
    have h1v : (1 : ℝ) ≤ v ^ (1 / 20 : ℝ) := Real.one_le_rpow (by linarith) (by norm_num); exact h1v.trans hylow
  by_cases hcase : 2 * y ≤ v
  · let Y : ℕ := ⌈y⌉₊ + 1
    have hYge : y ≤ (Y : ℝ) := by
      have hc := Nat.le_ceil y; have hcast : ((Y : ℕ) : ℝ) = (⌈y⌉₊ : ℝ) + 1 := by simp [Y]
      rw [hcast]; linarith
    have hYge' : (y : ℝ) + 1 ≤ (Y : ℝ) := by
      have hc := Nat.le_ceil y; have hcast : ((Y : ℕ) : ℝ) = (⌈y⌉₊ : ℝ) + 1 := by simp [Y]
      rw [hcast]; linarith
    have hYpos : 1 ≤ Y := by
      have : 0 ≤ ⌈y⌉₊ := Nat.zero_le _
      dsimp [Y]; omega
    have hY_le_N : Y ≤ N := by
      have hYreal : (Y : ℝ) ≤ (N : ℝ) := by
        have hc := Nat.ceil_lt_add_one hylow_pos.le; have hcast : ((Y : ℕ) : ℝ) = (⌈y⌉₊ : ℝ) + 1 := by simp [Y]
        rw [hcast]; have h3 : y + 2 ≤ v - 1 := by linarith
        have h4 : (⌈y⌉₊ : ℝ) + 1 < y + 2 := by linarith
        have hNgt : v - 1 < (N : ℝ) := by linarith
        linarith
      exact_mod_cast hYreal
    have hv_le_y20 : v ≤ y ^ 20 := by
      have hpow := pow_le_pow_left₀ (Real.rpow_nonneg hvpos.le _) hylow 20; have hv_eq : (v ^ (1 / 20 : ℝ)) ^ 20 = v := by
        rw [← Real.rpow_natCast (v ^ (1 / 20 : ℝ)) 20, ← Real.rpow_mul hvpos.le]; norm_num
      rwa [hv_eq] at hpow
    have hN_le_Y20 : N ≤ Y ^ 20 := by
      have h1 : (N : ℝ) ≤ (Y : ℝ) ^ 20 := by
        have h2 : (y : ℝ) ^ 20 ≤ (Y : ℝ) ^ 20 := pow_le_pow_left₀ hylow_pos.le hYge 20; exact le_trans hN_le_v (le_trans hv_le_y20 h2)
      exact_mod_cast h1
    have hsubset : Finset.Ioc ⌊v - y⌋₊ N ⊆ Finset.Ioc (N - Y) N := by
      intro n hn; rw [Finset.mem_Ioc] at hn ⊢
      constructor
      · have hlin : ((N - Y : ℕ) : ℝ) = (N : ℝ) - (Y : ℝ) := by rw [Nat.cast_sub hY_le_N]
        have hleR : ((N - Y : ℕ) : ℝ) ≤ v - y := by rw [hlin]; linarith
        have hfloor_le : N - Y ≤ ⌊v - y⌋₊ := Nat.le_floor hleR; omega
      · exact hn.2
    have hsum_le : (∑ n ∈ Finset.Ioc ⌊v - y⌋₊ N, (n.divisors.card : ℝ) ^ 4)
        ≤ ∑ n ∈ Finset.Ioc (N - Y) N, (n.divisors.card : ℝ) ^ 4 :=
      Finset.sum_le_sum_of_subset_of_nonneg hsubset (fun _ _ _ => by positivity)
    have hEY := hEvN Y hY_le_N hN_le_Y20; have hY_le_3y : (Y : ℝ) ≤ 3 * y := by
      have hc := Nat.ceil_lt_add_one hylow_pos.le; have hcast : ((Y : ℕ) : ℝ) = (⌈y⌉₊ : ℝ) + 1 := by simp [Y]
      rw [hcast]; linarith
    calc (∑ n ∈ Finset.Ioc ⌊v - y⌋₊ N, (n.divisors.card : ℝ) ^ 4)
        ≤ ∑ n ∈ Finset.Ioc (N - Y) N, (n.divisors.card : ℝ) ^ 4 := hsum_le
      _ ≤ C * (Y : ℝ) * (Real.log (N : ℝ)) ^ 16 := hEY
      _ ≤ C * (3 * y) * (Real.log v) ^ 16 := by
          have hYL : (Y : ℝ) * (Real.log (N : ℝ)) ^ 16 ≤ (3 * y) * (Real.log v) ^ 16 :=
            mul_le_mul hY_le_3y hpowlog (by positivity) (by positivity)
          calc C * (Y : ℝ) * (Real.log (N : ℝ)) ^ 16
              = C * ((Y : ℝ) * (Real.log (N : ℝ)) ^ 16) := by ring
            _ ≤ C * ((3 * y) * (Real.log v) ^ 16) := mul_le_mul_of_nonneg_left hYL hC0
            _ = C * (3 * y) * (Real.log v) ^ 16 := by ring
      _ ≤ (4 * C) * y * (Real.log v) ^ 16 := by
          have hL0 : 0 ≤ (Real.log v) ^ 16 := by positivity
          have hy0 : 0 ≤ y := by positivity
          have hcyL : 0 ≤ C * y * (Real.log v) ^ 16 := mul_nonneg (mul_nonneg hC0 hy0) hL0
          calc C * (3 * y) * (Real.log v) ^ 16 = 3 * (C * y * (Real.log v) ^ 16) := by ring
            _ ≤ 4 * (C * y * (Real.log v) ^ 16) := by linarith
            _ = (4 * C) * y * (Real.log v) ^ 16 := by ring
  · have hcase' : v < 2 * y := by linarith
    have hsubset : Finset.Ioc ⌊v - y⌋₊ N ⊆ Finset.Ioc 0 N := by
      intro n hn; rw [Finset.mem_Ioc] at hn ⊢; exact ⟨by omega, hn.2⟩
    have hsum_le : (∑ n ∈ Finset.Ioc ⌊v - y⌋₊ N, (n.divisors.card : ℝ) ^ 4)
        ≤ ∑ n ∈ Finset.Ioc 0 N, (n.divisors.card : ℝ) ^ 4 :=
      Finset.sum_le_sum_of_subset_of_nonneg hsubset (fun _ _ _ => by positivity)
    have hNp : N ≤ N ^ 20 := by
      have h1 : N ^ 1 ≤ N ^ 20 := Nat.pow_le_pow_right (by omega : 0 < N) (by norm_num)
      simpa using h1
    have hEN0 := hEvN N le_rfl hNp; have hEN : (∑ n ∈ Finset.Ioc 0 N, (n.divisors.card : ℝ) ^ 4)
        ≤ C * (N : ℝ) * (Real.log (N : ℝ)) ^ 16 := by simpa only [Nat.sub_self] using hEN0
    calc (∑ n ∈ Finset.Ioc ⌊v - y⌋₊ N, (n.divisors.card : ℝ) ^ 4)
        ≤ ∑ n ∈ Finset.Ioc 0 N, (n.divisors.card : ℝ) ^ 4 := hsum_le
      _ ≤ C * (N : ℝ) * (Real.log (N : ℝ)) ^ 16 := hEN
      _ ≤ C * v * (Real.log v) ^ 16 := by
          have hNL : (N : ℝ) * (Real.log (N : ℝ)) ^ 16 ≤ v * (Real.log v) ^ 16 :=
            mul_le_mul hN_le_v hpowlog (by positivity) (by positivity)
          calc C * (N : ℝ) * (Real.log (N : ℝ)) ^ 16
              = C * ((N : ℝ) * (Real.log (N : ℝ)) ^ 16) := by ring
            _ ≤ C * (v * (Real.log v) ^ 16) := mul_le_mul_of_nonneg_left hNL hC0
            _ = C * v * (Real.log v) ^ 16 := by ring
      _ ≤ (4 * C) * y * (Real.log v) ^ 16 := by
          have hL0 : 0 ≤ (Real.log v) ^ 16 := by positivity
          have hy0 : 0 ≤ y := by positivity
          have hv_le : v ≤ 2 * y := le_of_lt hcase'
          calc C * v * (Real.log v) ^ 16 ≤ C * (2 * y) * (Real.log v) ^ 16 := by
                apply mul_le_mul_of_nonneg_right _ hL0; exact mul_le_mul_of_nonneg_left hv_le hC0
            _ = 2 * (C * y * (Real.log v) ^ 16) := by ring
            _ ≤ 4 * (C * y * (Real.log v) ^ 16) := by
                have hcyL : 0 ≤ C * y * (Real.log v) ^ 16 := mul_nonneg (mul_nonneg hC0 hy0) hL0; linarith
            _ = (4 * C) * y * (Real.log v) ^ 16 := by ring

/-- LEAF: the analytic supply step. The fourth divisor moment over the even
frequencies of the short interval is at most a constant times the interval
length times the sixteenth power of the logarithm, plus one unit for each
frequency of the interval. The additive counting term is the loss the
divisor-quadruple count leaves at the short end of the range; the target
statement has to absorb it into the multiplicative factor, so this leaf is
strictly weaker than the target: any bound with a bounded additive error
qualifies, no divisibility saving between the sum and the length is assumed. -/
theorem leaf_fourth_moment_supply561 (ε : ℝ) (hε : 0 < ε) (hε' : ε < 1 / 100) :
    ∃ C : ℝ, ∀ x : ℝ, 3 ≤ x →
      (∑ N ∈ frequencies561 ε x, (N.divisors.card : ℝ) ^ 4) ≤
        C * (intervalLength561 ε x * Real.log x ^ (16 : ℝ) +
          ((frequencies561 ε x).card : ℝ)) := by
  obtain ⟨K, X, hK0, hshiu⟩ := shiu_d4_real_u9x2k
  let C : ℝ := max ((2 : ℝ) ^ 17 * K) (X ^ 4); have hC0 : 0 ≤ C := le_trans (mul_nonneg (by positivity) hK0) (le_max_left _ _); refine ⟨C, fun x hx => ?_⟩
  let H := intervalLength561 ε x; have hx0 : 0 ≤ x := by linarith
  have hlogx1 : 1 ≤ Real.log x := leaf_log_lower_u9x2k x hx; have hlogx0 : 0 < Real.log x := lt_of_lt_of_le zero_lt_one hlogx1; have hH1 : 1 ≤ H := intervalLength561_ge_one_u9x2k ε x hε hx; have hHpos : 0 < H := lt_of_lt_of_le zero_lt_one hH1; have hHlow : x ^ (1 / 20 : ℝ) ≤ H := by
    dsimp [H, intervalLength561]
    exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num; linarith)
  have hHle_x : H ≤ x := by
    dsimp [H, intervalLength561]
    calc x ^ ((11 / 20 + ε) * (2 * (1 / 16 - 1 / 10 ^ 5)))
        ≤ x ^ (1 : ℝ) := by
          apply Real.rpow_le_rpow_of_exponent_le (by linarith : (1 : ℝ) ≤ x); norm_num; nlinarith [hε', hε]
      _ = x := Real.rpow_one x
  let v := x + H; let y := 2 * H; have hbracket : 0 ≤ H * Real.log x ^ (16 : ℝ) + ((frequencies561 ε x).card : ℝ) := by
    have h1 : 0 ≤ H * Real.log x ^ (16 : ℝ) :=
      mul_nonneg hHpos.le (Real.rpow_nonneg hlogx0.le _)
    have h2 : (0 : ℝ) ≤ ((frequencies561 ε x).card : ℝ) := Nat.cast_nonneg _; linarith
  by_cases hXv : X ≤ v
  · have hxv : x ≤ v := by dsimp [v]; linarith
    have hyv : y ≤ v := by dsimp [y, v]; linarith
    have hv2 : 2 ≤ v := by linarith
    have hvx : v ≤ 2 * x := by dsimp [v]; linarith
    have hvx2 : v ≤ x ^ (2 : ℕ) := by
      dsimp [v]; nlinarith [mul_nonneg hx0 (sub_nonneg.mpr (by linarith : 2 ≤ x))]
    have hv20 : v ^ (1 / 20 : ℝ) ≤ y := by
      have h2pow : (2 : ℝ) ^ (1 / 20 : ℝ) ≤ 2 := by
        calc (2 : ℝ) ^ (1 / 20 : ℝ) ≤ (2 : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
          _ = 2 := Real.rpow_one _
      calc v ^ (1 / 20 : ℝ) ≤ (2 * x) ^ (1 / 20 : ℝ) := Real.rpow_le_rpow (by linarith) hvx (by norm_num)
        _ = (2 : ℝ) ^ (1 / 20 : ℝ) * x ^ (1 / 20 : ℝ) := Real.mul_rpow (by norm_num) hx0
        _ ≤ 2 * H := mul_le_mul h2pow hHlow (by positivity) (by norm_num)
        _ = y := by dsimp [y]
    have hlogv_le : Real.log v ≤ 2 * Real.log x := by
      have h := Real.log_le_log (by linarith : 0 < v) hvx2
      simpa only [Real.log_pow, Nat.cast_ofNat] using h
    have hlogv0 : 0 ≤ Real.log v := Real.log_nonneg (by linarith); have hsub : frequencies561 ε x ⊆ Finset.Ioc ⌊v - y⌋₊ ⌊v⌋₊ := by
      intro n hn; have hW := Finset.mem_Icc.mp (Finset.mem_of_mem_filter n hn); have hxn : x ≤ (n : ℝ) := Nat.ceil_le.mp hW.1; have hleft : 0 ≤ v - y := by dsimp [v, y]; linarith
      have hlt : v - y < (n : ℝ) := by dsimp [v, y]; linarith
      have hn' : ⌊v - y⌋₊ < n := by
        exact_mod_cast (Nat.floor_le hleft).trans_lt hlt
      have hnv : n ≤ ⌊v⌋₊ := by
        have h := hW.2; have hv_eq : v = x + H := rfl
        rwa [hv_eq]
      exact Finset.mem_Ioc.mpr ⟨hn', hnv⟩
    have hsum_le : (∑ N ∈ frequencies561 ε x, (N.divisors.card : ℝ) ^ 4)
        ≤ ∑ n ∈ Finset.Ioc ⌊v - y⌋₊ ⌊v⌋₊, (n.divisors.card : ℝ) ^ 4 :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
    have hbound := hshiu v y hXv hv20 hyv; have hstep : K * y * (Real.log v) ^ (16 : ℕ) ≤
        (2 : ℝ) ^ 17 * K * H * (Real.log x) ^ (16 : ℕ) := by
      have hpow : (Real.log v) ^ (16 : ℕ) ≤ (2 * Real.log x) ^ (16 : ℕ) :=
        pow_le_pow_left₀ hlogv0 hlogv_le 16
      have hpow2 : (2 * Real.log x) ^ (16 : ℕ) = (2 : ℝ) ^ 16 * (Real.log x) ^ (16 : ℕ) := by rw [mul_pow]
      dsimp [y]
      calc K * (2 * H) * (Real.log v) ^ (16 : ℕ)
          ≤ K * (2 * H) * (2 * Real.log x) ^ (16 : ℕ) := by
            apply mul_le_mul_of_nonneg_left hpow (by positivity)
        _ = K * (2 * H) * ((2 : ℝ) ^ 16 * (Real.log x) ^ (16 : ℕ)) := by rw [hpow2]
        _ = (2 : ℝ) ^ 17 * K * H * (Real.log x) ^ (16 : ℕ) := by ring
    have hcoef : (2 : ℝ) ^ 17 * K * H * (Real.log x) ^ (16 : ℕ) ≤ C * (H * Real.log x ^ (16 : ℝ) + ((frequencies561 ε x).card : ℝ)) := by
      have hrpow : (Real.log x) ^ (16 : ℕ) = Real.log x ^ (16 : ℝ) := (Real.rpow_natCast _ 16).symm; have hcf : (2 : ℝ) ^ 17 * K * H * (Real.log x) ^ (16 : ℕ) ≤ C * (H * Real.log x ^ (16 : ℝ)) := by
        dsimp [C]
        have h1 : (2 : ℝ) ^ 17 * K * H * (Real.log x) ^ (16 : ℕ) = ((2 : ℝ) ^ 17 * K) * (H * (Real.log x) ^ (16 : ℕ)) := by ring
        rw [h1, hrpow]; exact mul_le_mul_of_nonneg_right (le_max_left _ _) (mul_nonneg hHpos.le (Real.rpow_nonneg hlogx0.le _))
      calc (2 : ℝ) ^ 17 * K * H * (Real.log x) ^ (16 : ℕ)
          ≤ C * (H * Real.log x ^ (16 : ℝ)) := hcf
        _ ≤ C * (H * Real.log x ^ (16 : ℝ) + ((frequencies561 ε x).card : ℝ)) := by
            apply mul_le_mul_of_nonneg_left _ hC0; linarith
    calc (∑ N ∈ frequencies561 ε x, (N.divisors.card : ℝ) ^ 4)
        ≤ ∑ n ∈ Finset.Ioc ⌊v - y⌋₊ ⌊v⌋₊, (n.divisors.card : ℝ) ^ 4 := hsum_le
      _ ≤ K * y * (Real.log v) ^ (16 : ℕ) := hbound
      _ ≤ (2 : ℝ) ^ 17 * K * H * (Real.log x) ^ (16 : ℕ) := hstep
      _ ≤ C * (H * Real.log x ^ (16 : ℝ) + ((frequencies561 ε x).card : ℝ)) := hcoef
  · have hvX : v < X := lt_of_not_ge hXv
    have hvpos : 0 < v := by dsimp [v]; linarith
    have hXpos : 0 < X := lt_trans hvpos hvX; have hterm (N : ℕ) (hN : N ∈ frequencies561 ε x) :
        (N.divisors.card : ℝ) ^ 4 ≤ X ^ 4 := by
      have hW := Finset.mem_Icc.mp (Finset.mem_of_mem_filter N hN); have hxn : x ≤ (N : ℝ) := Nat.ceil_le.mp hW.1; have hNle_v : (N : ℝ) ≤ v := by
        have h := (Nat.le_floor_iff (by linarith : 0 ≤ x + H)).mp hW.2
        simpa [v, H] using h
      have hNle_X : (N : ℝ) ≤ X := hNle_v.trans hvX.le; have hNpos : 0 < N := by exact_mod_cast (lt_of_lt_of_le (by linarith : (0 : ℝ) < x) hxn)
      have htau : (N.divisors.card : ℝ) ≤ (N : ℝ) := by
        exact_mod_cast Nat.card_divisors_le_self N
      have hpow : (N.divisors.card : ℝ) ^ 4 ≤ (N : ℝ) ^ 4 :=
        pow_le_pow_left₀ (Nat.cast_nonneg _) htau 4
      have hN4 : (N : ℝ) ^ 4 ≤ X ^ 4 := pow_le_pow_left₀ (Nat.cast_nonneg N) hNle_X 4; exact hpow.trans hN4
    have hsum_le : (∑ N ∈ frequencies561 ε x, (N.divisors.card : ℝ) ^ 4) ≤
        X ^ 4 * ((frequencies561 ε x).card : ℝ) := by
      have h := Finset.sum_le_sum hterm; rw [Finset.sum_const, nsmul_eq_mul] at h
      simpa [mul_comm] using h
    calc (∑ N ∈ frequencies561 ε x, (N.divisors.card : ℝ) ^ 4)
        ≤ X ^ 4 * ((frequencies561 ε x).card : ℝ) := hsum_le
      _ ≤ C * ((frequencies561 ε x).card : ℝ) := by
          apply mul_le_mul_of_nonneg_right (le_max_right _ _) (Nat.cast_nonneg _)
      _ ≤ C * (H * Real.log x ^ (16 : ℝ) + ((frequencies561 ε x).card : ℝ)) := by
          apply mul_le_mul_of_nonneg_left _ hC0; have hprod : 0 ≤ H * Real.log x ^ (16 : ℝ) := mul_nonneg hHpos.le (Real.rpow_nonneg hlogx0.le _); linarith [hprod]


/-- LEAF: interval count. Every second integer in the closed range from the
ceiling of x to the floor of x plus the interval length is even, and the range
holds at most intervalLength561 ε x plus one integers, so the number of even
frequencies is at most twice the interval length. This is the step that lets
the additive counting term of the supply leaf be replaced by the length. -/
private theorem intervalLength561_ge_one_w6n2d (ε x : ℝ) (hε : 0 < ε) (hx : 3 ≤ x) :
    1 ≤ intervalLength561 ε x := by
  unfold intervalLength561
  apply Real.one_le_rpow
  · linarith
  · have h1 : (0 : ℝ) ≤ 2 * (1 / 16 - 1 / 10 ^ 5) := by norm_num
    exact mul_nonneg (by linarith) h1

theorem leaf_interval_card_le561 (ε x : ℝ) (hε : 0 < ε) (hx : 3 ≤ x) :
    ((frequencies561 ε x).card : ℝ) ≤ 2 * intervalLength561 ε x := by
  let H := intervalLength561 ε x
  have hH1 : 1 ≤ H := intervalLength561_ge_one_w6n2d ε x hε hx
  have hx0 : 0 ≤ x := by linarith
  have hsub : ((frequencies561 ε x).card : ℝ) ≤
      (Finset.Icc ⌈x⌉₊ ⌊x + H⌋₊).card := by
    exact_mod_cast Finset.card_filter_le _ _
  have hone : ((Finset.Icc ⌈x⌉₊ ⌊x + H⌋₊).card : ℝ) ≤ H + 1 := by
    rw [Nat.card_Icc]
    have h1 : ((⌊x + H⌋₊ : ℕ) : ℝ) ≤ x + H := Nat.floor_le (by linarith)
    have h2 : x ≤ ((⌈x⌉₊ : ℕ) : ℝ) := Nat.le_ceil x
    by_cases hc : ⌈x⌉₊ ≤ ⌊x + H⌋₊ + 1
    · rw [Nat.cast_sub hc]; push_cast; linarith
    · rw [Nat.sub_eq_zero_of_le (le_of_not_ge hc), Nat.cast_zero]; linarith
  exact hsub.trans (hone.trans (by linarith))

/-- LEAF: nondegeneracy of the interval. For x at least 3 the interval length is
the power x to a positive exponent, hence at least one, so the frequency range
never collapses to the empty set and the length can pay for the counting error. -/
theorem leaf_length_lower561 (ε x : ℝ) (hε : 0 < ε) (hx : 3 ≤ x) :
    1 ≤ intervalLength561 ε x := by
  exact intervalLength561_ge_one_w6n2d ε x hε hx

/-- LEAF: the logarithm itself is at least one on the range, so every positive
power of it is at least one as well. This is the step that converts the length
into length times the sixteenth logarithm power. -/
theorem leaf_log_lower561 (x : ℝ) (hx : 3 ≤ x) : 1 ≤ Real.log x := by
  exact _root_.LeanLab.Dudek2014.log_ge_one hx

/-- The assembly: the target statement follows from the four leaves above, with
the constant of the supply leaf enlarged by 3 to absorb the counting term into
the length times the sixteenth logarithm power. -/
theorem leaf_short_interval_divisor_fourth_moment561_split :
    ∀ ε : ℝ, 0 < ε → ε < 1 / 100 → ∃ C : ℝ, ∀ x : ℝ, C ≤ x →
      (∑ N ∈ frequencies561 ε x, (N.divisors.card : ℝ) ^ 4) ≤
        C * intervalLength561 ε x * Real.log x ^ (16 : ℝ) := by
  intro ε hε hε'
  obtain ⟨C₀, hC₀⟩ := leaf_fourth_moment_supply561 ε hε hε'
  refine ⟨3 * max C₀ 0 + 3, fun x hx => ?_⟩
  have hC₀0 : 0 ≤ max C₀ 0 := le_max_right _ _
  have hx3 : 3 ≤ x := by
    have h3 : 3 ≤ 3 * max C₀ 0 + 3 := by linarith
    exact h3.trans hx
  have hH1 : 1 ≤ intervalLength561 ε x := leaf_length_lower561 ε x hε hx3
  have hH0 : 0 ≤ intervalLength561 ε x := le_trans zero_le_one hH1
  have hL1 : 1 ≤ Real.log x ^ (16 : ℝ) :=
    Real.one_le_rpow (leaf_log_lower561 x hx3) (by norm_num)
  have hL0 : 0 ≤ Real.log x ^ (16 : ℝ) := le_trans zero_le_one hL1
  have hk0 : (0 : ℝ) ≤ ((frequencies561 ε x).card : ℝ) := Nat.cast_nonneg _
  have hcard : ((frequencies561 ε x).card : ℝ) ≤ 2 * intervalLength561 ε x :=
    leaf_interval_card_le561 ε x hε hx3
  have hHL : intervalLength561 ε x ≤ intervalLength561 ε x * Real.log x ^ (16 : ℝ) := by
    have h := mul_le_mul_of_nonneg_left hL1 hH0
    simpa using h
  have hsup := hC₀ x hx3
  calc
    (∑ N ∈ frequencies561 ε x, (N.divisors.card : ℝ) ^ 4)
        ≤ C₀ * (intervalLength561 ε x * Real.log x ^ (16 : ℝ) +
            ((frequencies561 ε x).card : ℝ)) := hsup
    _ ≤ max C₀ 0 * (intervalLength561 ε x * Real.log x ^ (16 : ℝ) +
            ((frequencies561 ε x).card : ℝ)) := by
        apply mul_le_mul_of_nonneg_right (le_max_left C₀ 0)
        linarith [hHL, hL0, hH0, hk0]
    _ ≤ max C₀ 0 * (3 * (intervalLength561 ε x * Real.log x ^ (16 : ℝ))) := by
        apply mul_le_mul_of_nonneg_left _ hC₀0
        linarith [hHL, hcard]
    _ = 3 * max C₀ 0 * (intervalLength561 ε x * Real.log x ^ (16 : ℝ)) := by ring
    _ ≤ (3 * max C₀ 0 + 3) * (intervalLength561 ε x * Real.log x ^ (16 : ℝ)) :=
        mul_le_mul_of_nonneg_right (by linarith) (mul_nonneg hH0 hL0)
    _ = (3 * max C₀ 0 + 3) * intervalLength561 ε x * Real.log x ^ (16 : ℝ) := by ring

end LeanLab.BHP1997.Decomp561b
