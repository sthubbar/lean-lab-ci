import LeanLab.AlmostPrimes.SPLIT_dudek_dunnFeed1122AnalyticLarge
import LeanLab.AlmostPrimes.Decomp1528b

open Real Finset
open LeanLab.AlmostPrimes LeanLab.AlmostPrimes.DDMain LeanLab.AlmostPrimes.DDLemma21
open LeanLab.AlmostPrimes.SPLIT_dudek_dunnFeed1122

private theorem primes_in_two_four_x7q4m9 :
    primesIn 2 (4 : ℝ) = {2, 3} := by
  ext p
  rw [DDCase2.mem_primesIn]
  simp only [Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨hp, hp2, hp4⟩
    have hp2' : 2 ≤ p := hp.two_le
    have hp4' : p < 4 := by exact_mod_cast hp4
    interval_cases p <;> norm_num at hp ⊢
  · rintro (rfl | rfl)
    · exact ⟨Nat.prime_two, by norm_num, by norm_num⟩
    · exact ⟨Nat.prime_three, by norm_num, by norm_num⟩

private theorem sc_four_four_x7q4m9 : Sc 4 4 = 0 := by
  unfold Sc
  rw [primes_in_two_four_x7q4m9]
  apply Finset.card_eq_zero.mpr
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro n hn
  rw [Finset.mem_filter] at hn
  rcases hn with ⟨hnIcc, hn⟩
  rw [Finset.mem_Icc] at hnIcc
  have hn1 : 1 ≤ n := hnIcc.1
  have hn3 : n ≤ 3 := by omega
  interval_cases n
  · have h := hn 3 (by simp)
    norm_num [Campbell2026.aSeq, show Even 4 from ⟨2, rfl⟩] at h
  · have h := hn 2 (by simp)
    norm_num [Campbell2026.aSeq, show Even 4 from ⟨2, rfl⟩] at h
  · have h := hn 3 (by simp)
    norm_num [Campbell2026.aSeq, show Even 4 from ⟨2, rfl⟩] at h

private theorem v_four_four_x7q4m9 : V 4 4 = 1 / 6 := by
  unfold V
  rw [primes_in_two_four_x7q4m9]
  norm_num [g, Finset.prod_insert, Finset.prod_singleton]

private theorem r4_of_negative_x7q4m9 (D : ℝ) (hD : D < 0) : R4 4 4 D = 0 := by
  unfold R4
  have hempty : (primesIn 2 (4 : ℝ)).powerset.filter
      (fun s : Finset ℕ => (∏ p ∈ s, ((p : ℕ) : ℝ)) < D) = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro s hs
    rw [Finset.mem_filter] at hs
    have hnonneg : 0 ≤ ∏ p ∈ s, ((p : ℕ) : ℝ) :=
      Finset.prod_nonneg fun p _ => by positivity
    linarith [hs.2]
  rw [hempty, Finset.sum_empty]

private theorem five_le_log_of_285_x7q4m9 {y : ℝ} (hy : 285 ≤ y) : 5 ≤ log y := by
  rw [Real.le_log_iff_exp_le (by linarith)]
  have h : exp 1 ^ 5 ≤ (2.7182818286 : ℝ) ^ 5 :=
    pow_le_pow_left₀ (Real.exp_pos 1).le Real.exp_one_lt_d9.le 5
  rw [← Real.exp_nat_mul] at h
  norm_num at h
  have h2 : (2.7182818286 : ℝ) ^ 5 ≤ 285 := by norm_num
  linarith

private theorem sum_primesIn_le_block_x7q4m9 {w z : ℝ} (hw : 3 ≤ w) (hwz : w ≤ z) :
    ∑ p ∈ primesIn w z, (1 : ℝ) / p ≤
      log (log z) - log (log w) + log 2 + 4 / log (w - 1) := by
  have hy2 : (2 : ℝ) ≤ w - 1 := by linarith
  have hyz : w - 1 ≤ z := by linarith
  have hsub : primesIn w z ⊆ (Ioc ⌊w - 1⌋₊ ⌊z⌋₊).filter Nat.Prime := by
    intro p hp
    rw [DDCase2.mem_primesIn] at hp
    simp only [Finset.mem_filter, Finset.mem_Ioc]
    refine ⟨⟨?_, ?_⟩, hp.1⟩
    · apply (Nat.floor_lt (by linarith : (0 : ℝ) ≤ w - 1)).mpr
      linarith [hp.2.1]
    · exact Nat.le_floor hp.2.2.le
  have hle : ∑ p ∈ primesIn w z, (1 : ℝ) / p ≤
      ∑ p ∈ (Ioc ⌊w - 1⌋₊ ⌊z⌋₊).filter Nat.Prime, (1 : ℝ) / p :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub (fun p _ _ => by positivity)
  have hb := Decomp1528b.mertens2_block (x := z) (y := w - 1) hy2 hyz
  rw [abs_le] at hb
  have hsum : ∑ p ∈ primesIn w z, (1 : ℝ) / p ≤
      log (log z) - log (log (w - 1)) + 4 / log (w - 1) := by
    linarith [hle, hb.2]
  have hwy : w ≤ (w - 1) ^ 2 := by nlinarith
  have hlogw : log w ≤ 2 * log (w - 1) := by
    have h := Real.log_le_log (by linarith : (0 : ℝ) < w) hwy
    rw [Real.log_pow] at h
    simpa using h
  have hly : 0 < log (w - 1) := Real.log_pos (by linarith)
  have hlw : 0 < log w := Real.log_pos (by linarith)
  have hll : log (log w) ≤ log 2 + log (log (w - 1)) := by
    calc
      log (log w) ≤ log (2 * log (w - 1)) := Real.log_le_log hlw hlogw
      _ = log 2 + log (log (w - 1)) := Real.log_mul (by norm_num) hly.ne'
  linarith

private theorem prod_primesIn_tail_le_x7q4m9 (N : ℕ) {w z : ℝ}
    (hw : 286 ≤ w) (hwz : w ≤ z) :
    ∏ p ∈ primesIn w z, (1 - g N p)⁻¹ ≤ 1000 * (log z / log w) ^ 2 := by
  set S := primesIn w z with hS
  change ∏ p ∈ S, (1 - g N p)⁻¹ ≤ 1000 * (log z / log w) ^ 2
  have hS286 : ∀ p ∈ S, 286 ≤ p := by
    intro p hp
    rw [hS, DDCase2.mem_primesIn] at hp
    have h : (286 : ℝ) ≤ p := le_trans hw hp.2.1
    exact_mod_cast h
  have hsum : ∑ p ∈ S, (1 : ℝ) / p ≤
      log (log z) - log (log w) + log 2 + 4 / 5 := by
    rw [hS]
    have h := sum_primesIn_le_block_x7q4m9 (by linarith : (3 : ℝ) ≤ w) hwz
    have hlog := five_le_log_of_285_x7q4m9 (show (285 : ℝ) ≤ w - 1 by linarith)
    have herr : 4 / log (w - 1) ≤ 4 / 5 :=
      div_le_div_of_nonneg_left (by norm_num) (by norm_num) hlog
    linarith
  have hfac : ∀ p ∈ S, (1 - g N p)⁻¹ ≤
      exp (2 / (p : ℝ) + 2 / ((p : ℝ) * ((p : ℝ) - 2))) := by
    intro p hp
    have h3 : 3 ≤ p := le_trans (by norm_num) (hS286 p hp)
    have hp' : (3 : ℝ) ≤ p := by exact_mod_cast h3
    obtain ⟨hpos, hle⟩ := one_sub_g_pos N p h3
    calc
      (1 - g N p)⁻¹ ≤ (1 - 2 / (p : ℝ))⁻¹ := inv_anti₀ hpos hle
      _ = exp (-log (1 - 2 / (p : ℝ))) := by rw [exp_neg, exp_log hpos]
      _ ≤ _ := exp_le_exp.mpr (neg_log_one_sub_two_div hp')
  have hprod : ∏ p ∈ S, (1 - g N p)⁻¹ ≤
      ∏ p ∈ S, exp (2 / (p : ℝ) + 2 / ((p : ℝ) * ((p : ℝ) - 2))) := by
    apply Finset.prod_le_prod₀
    · intro p hp
      have h3 : 3 ≤ p := le_trans (by norm_num) (hS286 p hp)
      obtain ⟨hpos, hle⟩ := one_sub_g_pos N p h3
      exact (inv_pos.mpr (lt_of_lt_of_le hpos hle)).le
    · exact hfac
  rw [← Real.exp_sum, Finset.sum_add_distrib] at hprod
  have hsum1 : ∑ p ∈ S, 2 / (p : ℝ) = 2 * ∑ p ∈ S, (1 : ℝ) / p := by
    rw [Finset.mul_sum]
    congr 1
    ext p
    ring
  have hsum2 : ∑ p ∈ S, 2 / ((p : ℝ) * ((p : ℝ) - 2)) =
      2 * ∑ p ∈ S, (1 : ℝ) / ((p : ℝ) * ((p : ℝ) - 2)) := by
    rw [Finset.mul_sum]
    congr 1
    ext p
    ring
  rw [hsum1, hsum2] at hprod
  have htail := tail_lt S hS286
  have hlw : 0 < log w := Real.log_pos (by linarith)
  have hlz : 0 < log z := Real.log_pos (by linarith)
  have hL : 0 < log z / log w := div_pos hlz hlw
  have hdiv : log (log z / log w) = log (log z) - log (log w) :=
    Real.log_div hlz.ne' hlw.ne'
  have hexparg : 2 * (∑ p ∈ S, (1 : ℝ) / p) +
      2 * (∑ p ∈ S, (1 : ℝ) / ((p : ℝ) * ((p : ℝ) - 2))) ≤
      2 * (log (log z) - log (log w) + log 2 + 4 / 5) + 0.146 := by
    linarith
  have hconst : 2 * (log (log z) - log (log w) + log 2 + 4 / 5) + 0.146 ≤
      2 * log (log z / log w) + 4 := by
    rw [hdiv]
    have h2 := Real.log_two_lt_d9
    linarith
  have hprod1 : ∏ p ∈ S, (1 - g N p)⁻¹ ≤ exp (2 * log (log z / log w) + 4) :=
    hprod.trans ((Real.exp_le_exp.mpr hexparg).trans (Real.exp_le_exp.mpr hconst))
  have heq : exp (2 * log (log z / log w) + 4) = exp 4 * (log z / log w) ^ 2 := by
    rw [Real.exp_add, mul_comm, ← Real.log_rpow hL, Real.exp_log (by positivity)]
    norm_num
  rw [heq] at hprod1
  have hexp4 : exp 4 ≤ 1000 := by
    have h : exp 1 ^ 4 ≤ (2.7182818286 : ℝ) ^ 4 :=
      pow_le_pow_left₀ (Real.exp_pos 1).le Real.exp_one_lt_d9.le 4
    have he : exp 4 = exp 1 ^ 4 := by rw [← Real.exp_nat_mul]; norm_num
    rw [he]
    exact h.trans (by norm_num)
  calc
    ∏ p ∈ S, (1 - g N p)⁻¹ ≤ exp 4 * (log z / log w) ^ 2 := hprod1
    _ ≤ 1000 * (log z / log w) ^ 2 :=
      mul_le_mul_of_nonneg_right hexp4 (by positivity)

private theorem prod_primesIn_ge_three_le_x7q4m9 (N : ℕ) (w : ℕ) (hw : 3 ≤ w)
    (z : ℝ) (hwz : (w : ℝ) < z) :
    ∏ p ∈ primesIn (w : ℝ) z, (1 - g N p)⁻¹ ≤
      2000 * (log z / log (w : ℝ)) ^ 2 := by
  by_cases hz : z < 286
  · have h := DDCase4.case4 N w (by omega) z hwz hz
    have hs : 0 ≤ (log z / log (w : ℝ)) ^ 2 := sq_nonneg _
    linarith
  · push Not at hz
    by_cases hw286 : 286 ≤ w
    · have h := prod_primesIn_tail_le_x7q4m9 N
        (show (286 : ℝ) ≤ (w : ℝ) by exact_mod_cast hw286) hwz.le
      have hs : 0 ≤ (log z / log (w : ℝ)) ^ 2 := sq_nonneg _
      linarith
    · push Not at hw286
      have hw285 : w ≤ 285 := by omega
      rw [DDCase2.primesIn_split (by exact_mod_cast (show w ≤ 286 by omega)) hz,
        Finset.prod_union (DDCase2.primesIn_disj (w : ℝ) z)]
      set A := ∏ r ∈ primesIn (w : ℝ) 286, (1 - g N r)⁻¹ with hA
      set B := ∏ r ∈ primesIn 286 z, (1 - g N r)⁻¹ with hB
      have hA0 : 0 ≤ A := by
        rw [hA]
        exact DDCase2.prod_nonneg' N _ _
      have hhead := DDCase2.head_bound N w hw hw285
      rw [← hA] at hhead
      have htail := prod_primesIn_tail_le_x7q4m9 N (w := 286) (z := z) le_rfl hz
      rw [← hB] at htail
      have hlw : 0 < log (w : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < w by omega))
      have hl286 : 0 < log 286 := Real.log_pos (by norm_num)
      have hlz : 0 < log z := Real.log_pos (by linarith)
      set a := log (w : ℝ) with ha
      set c := log 286 with hc
      set x := log z with hx
      change A * 1.24 * a ^ 2 ≤ 1.86 * c ^ 2 at hhead
      change B ≤ 1000 * (x / c) ^ 2 at htail
      change A * B ≤ 2000 * (x / a) ^ 2
      have hhead' : A * 1000 * a ^ 2 ≤ 2000 * c ^ 2 := by
        have hA2 : 0 ≤ A * a ^ 2 := mul_nonneg hA0 (sq_nonneg a)
        nlinarith [hhead]
      have hAB : A * B ≤ A * (1000 * (x / c) ^ 2) :=
        mul_le_mul_of_nonneg_left htail hA0
      have hfin : A * (1000 * (x / c) ^ 2) ≤ 2000 * (x / a) ^ 2 := by
        rw [div_pow, div_pow]
        have hx2 : 0 ≤ x ^ 2 := sq_nonneg x
        have ha2 : 0 < a ^ 2 := by rw [ha]; positivity
        have hc2 : 0 < c ^ 2 := by rw [hc]; positivity
        rw [show A * (1000 * (x ^ 2 / c ^ 2)) =
            (A * 1000 * a ^ 2) * x ^ 2 / (a ^ 2 * c ^ 2) by field_simp,
          show 2000 * (x ^ 2 / a ^ 2) =
            (2000 * c ^ 2) * x ^ 2 / (a ^ 2 * c ^ 2) by field_simp]
        apply div_le_div_of_nonneg_right _ (by positivity)
        exact mul_le_mul_of_nonneg_right hhead' hx2
      exact hAB.trans hfin

private theorem prod_primesIn_nat_le_x7q4m9 (N : ℕ) (w : ℕ) (hw : 2 ≤ w)
    (z : ℝ) (hwz : (w : ℝ) < z) :
    ∏ p ∈ primesIn (w : ℝ) z, (1 - g N p)⁻¹ ≤
      10000 * (log z / log (w : ℝ)) ^ 2 := by
  by_cases hw2 : w = 2
  · subst w
    norm_num only [Nat.cast_ofNat] at hwz ⊢
    rcases DDLemma21All.primesIn_two z with he | hz2
    swap
    · linarith
    have hn : 2 ∉ primesIn 3 z := by
      intro h
      have hh := (DDCase2.mem_primesIn (a := (3 : ℝ)) (b := z) 2).mp h
      norm_num at hh
    rw [he, Finset.prod_insert hn]
    have hg : (1 - g N 2)⁻¹ = 2 := by unfold g; norm_num
    rw [hg]
    by_cases hz3 : (3 : ℝ) < z
    · have h3 := prod_primesIn_ge_three_le_x7q4m9 N 3 (by norm_num) z hz3
      have hl2 : 0 < log 2 := Real.log_pos (by norm_num)
      have hl3 : 0 < log 3 := Real.log_pos (by norm_num)
      have hlz : 0 < log z := Real.log_pos (by linarith)
      have hlog23 : log 2 ≤ log 3 := Real.log_le_log (by norm_num) (by norm_num)
      have hratio : (log z / log 3) ^ 2 ≤ (log z / log 2) ^ 2 := by
        apply pow_le_pow_left₀ (div_nonneg hlz.le hl3.le)
        exact div_le_div_of_nonneg_left hlz.le hl2 hlog23
      have h3' : (∏ p ∈ primesIn 3 z, (1 - g N p)⁻¹) ≤
          2000 * (log z / log 2) ^ 2 :=
        h3.trans (mul_le_mul_of_nonneg_left hratio (by norm_num))
      have hs : 0 ≤ (log z / log 2) ^ 2 := sq_nonneg _
      nlinarith
    · push Not at hz3
      have he3 : primesIn 3 z = ∅ := by
        apply Finset.eq_empty_iff_forall_notMem.mpr
        intro p hp
        have hh := (DDCase2.mem_primesIn (a := (3 : ℝ)) (b := z) p).mp hp
        linarith [hh.2.1, hh.2.2]
      rw [he3, Finset.prod_empty]
      norm_num only [mul_one]
      have hl2 : 0 < log 2 := Real.log_pos (by norm_num)
      have hlz : log 2 < log z := Real.log_lt_log (by norm_num) (by linarith)
      have hratio : 1 ≤ log z / log 2 := by
        rw [le_div_iff₀ hl2]
        linarith
      have hs : 1 ≤ (log z / log 2) ^ 2 := by nlinarith
      nlinarith
  · have hw3 : 3 ≤ w := by omega
    have h := prod_primesIn_ge_three_le_x7q4m9 N w hw3 z hwz
    have hs : 0 ≤ (log z / log (w : ℝ)) ^ 2 := sq_nonneg _
    linarith

private theorem dimCond_10000_x7q4m9 (N : ℕ) : DimCond N 10000 := by
  intro w z hw hwz
  set m := ⌈w⌉₊ with hm
  have hwm : w ≤ (m : ℝ) := Nat.le_ceil w
  have hm2 : 2 ≤ m := by
    have h : (2 : ℝ) ≤ m := le_trans hw hwm
    exact_mod_cast h
  have hset : primesIn w z = primesIn (m : ℝ) z := by
    ext p
    simp only [primesIn, Finset.mem_filter, Finset.mem_range]
    constructor
    · rintro ⟨h1, h2, h3, h4⟩
      have hmp : m ≤ p := Nat.ceil_le.mpr h3
      exact ⟨h1, h2, by exact_mod_cast hmp, h4⟩
    · rintro ⟨h1, h2, h3, h4⟩
      exact ⟨h1, h2, le_trans hwm h3, h4⟩
  have hlw : 0 < log w := Real.log_pos (by linarith)
  have hlm : log w ≤ log (m : ℝ) := Real.log_le_log (by linarith) hwm
  have hlz : log w < log z := Real.log_lt_log (by linarith) hwz
  rw [hset]
  by_cases hmz : (m : ℝ) < z
  · have h := prod_primesIn_nat_le_x7q4m9 N m hm2 z hmz
    have hratio : (log z / log (m : ℝ)) ^ 2 ≤ (log z / log w) ^ 2 := by
      apply pow_le_pow_left₀ (div_nonneg (by linarith) (by linarith))
      exact div_le_div_of_nonneg_left (by linarith) hlw hlm
    exact h.trans (mul_le_mul_of_nonneg_left hratio (by norm_num))
  · push Not at hmz
    have he : primesIn (m : ℝ) z = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro p hp
      simp only [primesIn, Finset.mem_filter] at hp
      linarith [hp.2.2.1, hp.2.2.2]
    rw [he, Finset.prod_empty]
    have hratio : 1 ≤ log z / log w := by
      rw [le_div_iff₀ hlw]
      linarith
    have hs : 1 ≤ (log z / log w) ^ 2 := by nlinarith
    nlinarith [sq_nonneg (log z / log w)]

private theorem log_10000_le_x7q4m9 : log 10000 ≤ 10 := by
  rw [Real.log_le_iff_le_exp (by norm_num)]
  have he1 : (2.7 : ℝ) ≤ exp 1 := by linarith [Real.exp_one_gt_d9]
  have h : (2.7 : ℝ) ^ 10 ≤ exp 1 ^ 10 :=
    pow_le_pow_left₀ (by norm_num) he1 10
  have he : exp 10 = exp 1 ^ 10 := by rw [← Real.exp_nat_mul]; norm_num
  rw [he]
  exact (by norm_num : (10000 : ℝ) ≤ (2.7 : ℝ) ^ 10).trans h

private theorem fsk_103_pos_x7q4m9 : 0 < Fsk 103 (2 + log 10000) := by
  have hk0 : 0 ≤ log 10000 := Real.log_nonneg (by norm_num)
  have hk1 := log_10000_le_x7q4m9
  have hk_lower : (2 : ℝ) ≤ 2 + log 10000 := by linarith
  have hk_upper : 2 + log 10000 ≤ 12 := by linarith
  have hexpk : (10000 : ℝ) ≤ exp (2 + log 10000) := by
    rw [Real.exp_add, Real.exp_log (by norm_num : (0 : ℝ) < 10000)]
    have h2 : (1 : ℝ) ≤ exp 2 := by
      have h := Real.add_one_le_exp (2 : ℝ)
      linarith
    have hmul := mul_le_mul_of_nonneg_right h2 (by norm_num : (0 : ℝ) ≤ 10000)
    norm_num at hmul ⊢
  have he1 : exp 1 ≤ 3 := by linarith [Real.exp_one_lt_d9]
  have hprod : exp 1 * (2 + log 10000) ≤ 3 * 12 :=
    mul_le_mul he1 hk_upper (by linarith) (by norm_num)
  have hnum : 2 * exp 1 * (2 + log 10000) ≤ 100 := by nlinarith [hprod]
  have hb0 : 0 ≤ 2 * exp 1 * (2 + log 10000) / (103 - 3) := by positivity
  have hb1 : 2 * exp 1 * (2 + log 10000) / (103 - 3) ≤ 1 := by
    have hden : (103 : ℝ) - 3 = 100 := by norm_num
    rw [hden, div_le_one (by norm_num : (0 : ℝ) < 100)]
    exact hnum
  have hbpow : (2 * exp 1 * (2 + log 10000) / (103 - 3)) ^ (((103 - 3) / 2 : ℝ)) ≤ 1 :=
    Real.rpow_le_one (z := (103 - 3) / 2) hb0 hb1 (by norm_num)
  have hpre : (103 + 3) / (2 * exp (2 + log 10000)) < 1 := by
    rw [div_lt_one (by positivity)]
    nlinarith [hexpk]
  have hpre0 : 0 ≤ (103 + 3) / (2 * exp (2 + log 10000)) := by positivity
  have hsecond : (103 + 3) / (2 * exp (2 + log 10000)) *
      (2 * exp 1 * (2 + log 10000) / (103 - 3)) ^ (((103 - 3) / 2 : ℝ)) < 1 := by
    calc
      _ ≤ (103 + 3) / (2 * exp (2 + log 10000)) * 1 :=
        mul_le_mul_of_nonneg_left hbpow hpre0
      _ = (103 + 3) / (2 * exp (2 + log 10000)) := mul_one _
      _ < 1 := hpre
  unfold Fsk
  linarith

private theorem log_neg_four_pow_103_x7q4m9 :
    log (-((4 : ℝ) ^ 103)) = 103 * log 4 := by
  rw [Real.log_neg_eq_log, Real.log_pow]
  norm_num

private theorem log_neg_four_pow_103_div_x7q4m9 :
    log (-((4 : ℝ) ^ 103)) / log 4 = 103 := by
  rw [log_neg_four_pow_103_x7q4m9]
  have h4 : 0 < log 4 := Real.log_pos (by norm_num)
  field_simp [h4.ne']

theorem not_leaf_selberg_thm13 :
    ¬ (type_of% @leaf_selberg_thm13) := by
  intro h
  have hprem : 2 * (2 + log 10000) + 3 ≤ log (-((4 : ℝ) ^ 103)) / log 4 := by
    rw [log_neg_four_pow_103_div_x7q4m9]
    have hk := log_10000_le_x7q4m9
    linarith
  have hinst := h 4 (by norm_num) 4 (-((4 : ℝ) ^ 103)) 10000
    (by norm_num) (by norm_num) (dimCond_10000_x7q4m9 4) hprem
  rw [log_neg_four_pow_103_div_x7q4m9] at hinst
  have hX : Xc 4 = 3 := by unfold Xc; norm_num
  have hR : R4 4 4 (-((4 : ℝ) ^ 103)) = 0 :=
    r4_of_negative_x7q4m9 _ (neg_lt_zero.mpr (by positivity))
  rw [hX, v_four_four_x7q4m9, hR, sc_four_four_x7q4m9] at hinst
  have hfalse : 3 * (1 / 6) * Fsk 103 (2 + log 10000) ≤ 0 := by
    simpa only [Nat.cast_zero, mul_zero, sub_zero] using hinst
  have hpos : 0 < 3 * (1 / 6) * Fsk 103 (2 + log 10000) :=
    mul_pos (by norm_num) fsk_103_pos_x7q4m9
  exact (not_le_of_gt hpos) hfalse

