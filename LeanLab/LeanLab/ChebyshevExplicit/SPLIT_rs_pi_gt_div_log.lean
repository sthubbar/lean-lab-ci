/-
Split of `rs_pi_gt_div_log` in this folder: for every natural n at least 17, n / log n is
less than the prime counting function of n.

Three estimates carry the argument. The finite base covers 17 to 999 directly. Above that
height the index m = floor(n / log n) + 2 is chosen, the real inequality
m (log m + log log m) <= n holds at that index, and the m-th prime stays below
m (log m + log log m); so the m-th prime is at most n while m itself is already larger than
n / log n, which forces the prime count above n / log n. Each step is one LEAF below and
`rs_pi_gt_div_log_split` assembles them without the parent.
-/
import LeanLab.ChebyshevExplicit.Feed1122_Novelty1615_chebyshev_pi_bounds_from_96098

namespace LeanLab.ChebyshevExplicit.Novelty1615

private theorem log_lower_dyadic_rs7q (a : ℝ) (ha : 0 < a) (k : ℕ) :
    (k : ℝ) * 0.6931471803 + 1 - (2 : ℝ) ^ k / a ≤ Real.log a := by
  have hpowpos : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
  have hdivpos : 0 < a / (2 : ℝ) ^ k := div_pos ha hpowpos
  have h1 := Real.one_sub_inv_le_log_of_pos hdivpos
  have hinv : (a / (2 : ℝ) ^ k)⁻¹ = (2 : ℝ) ^ k / a := by
    field_simp [ha.ne', hpowpos.ne']
  rw [hinv] at h1
  have hlog : Real.log a = (k : ℝ) * Real.log 2 + Real.log (a / (2 : ℝ) ^ k) := by
    have hmul : (2 : ℝ) ^ k * (a / (2 : ℝ) ^ k) = a := by
      field_simp [hpowpos.ne']
    calc Real.log a = Real.log ((2 : ℝ) ^ k * (a / (2 : ℝ) ^ k)) := by rw [hmul]
      _ = Real.log ((2 : ℝ) ^ k) + Real.log (a / (2 : ℝ) ^ k) := by
            rw [Real.log_mul hpowpos.ne' hdivpos.ne']
      _ = (k : ℝ) * Real.log 2 + Real.log (a / (2 : ℝ) ^ k) := by
            rw [Real.log_pow]
  rw [hlog]
  have hlog2 : 0.6931471803 ≤ Real.log 2 := le_of_lt Real.log_two_gt_d9
  have hk0 : (0 : ℝ) ≤ (k : ℝ) := by positivity
  have := mul_le_mul_of_nonneg_left hlog2 hk0
  linarith

private theorem finite_step_rs7q {n a b k K : ℕ}
    (hn_ge : a ≤ n) (hn_le : n ≤ b) (ha : 2 ≤ a) (hk3 : 3 ≤ k)
    (hk : (2 : ℝ) ^ k ≤ (a : ℝ))
    (hK : K ≤ Nat.primeCounting a)
    (hineq : ((b : ℝ) / ((k : ℝ) * 0.6931471803 + 1 - (2 : ℝ) ^ k / (a : ℝ))) < (K : ℝ)) :
    (n : ℝ) / Real.log (n : ℝ) < (Nat.primeCounting n : ℝ) := by
  have ha0 : (0 : ℝ) < (a : ℝ) := by exact_mod_cast (by omega : 0 < a)
  have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hn1 : (1 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 1 < n)
  have hlogpos : 0 < Real.log (n : ℝ) := Real.log_pos hn1
  have hlog_ge_a : Real.log (a : ℝ) ≤ Real.log (n : ℝ) :=
    Real.log_le_log ha0 (by exact_mod_cast hn_ge)
  set Lb : ℝ := (k : ℝ) * 0.6931471803 + 1 - (2 : ℝ) ^ k / (a : ℝ) with hLbdef
  have hlog_low : Lb ≤ Real.log (n : ℝ) := by
    rw [hLbdef]
    exact le_trans (log_lower_dyadic_rs7q (a : ℝ) ha0 k) hlog_ge_a
  have hkq : (2 : ℝ) ≤ (k : ℝ) * 0.6931471803 := by
    have hk3R : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk3
    nlinarith
  have hdiv_le1 : (2 : ℝ) ^ k / (a : ℝ) ≤ 1 := by
    rw [div_le_one ha0]
    exact hk
  have hLbpos : 0 < Lb := by
    rw [hLbdef]
    linarith
  have hle_div : (n : ℝ) / Real.log (n : ℝ) ≤ (b : ℝ) / Lb := by
    apply div_le_div₀ (by positivity : (0 : ℝ) ≤ (b : ℝ)) ?_ hLbpos hlog_low
    exact_mod_cast hn_le
  have hKle : K ≤ Nat.primeCounting n := le_trans hK (Nat.monotone_primeCounting hn_ge)
  have hKleR : (K : ℝ) ≤ (Nat.primeCounting n : ℝ) := by exact_mod_cast hKle
  exact lt_of_le_of_lt hle_div (lt_of_lt_of_le hineq hKleR)
private theorem pi_ge_17_rs7q : 7 ≤ Nat.primeCounting 17 := by decide +kernel
private theorem pi_ge_20_rs7q : 8 ≤ Nat.primeCounting 20 := by decide +kernel
private theorem pi_ge_24_rs7q : 9 ≤ Nat.primeCounting 24 := by decide +kernel
private theorem pi_ge_28_rs7q : 9 ≤ Nat.primeCounting 28 := by decide +kernel
private theorem pi_ge_29_rs7q : 10 ≤ Nat.primeCounting 29 := by decide +kernel
private theorem pi_ge_33_rs7q : 11 ≤ Nat.primeCounting 33 := by decide +kernel
private theorem pi_ge_39_rs7q : 12 ≤ Nat.primeCounting 39 := by decide +kernel
private theorem pi_ge_44_rs7q : 14 ≤ Nat.primeCounting 44 := by decide +kernel
private theorem pi_ge_53_rs7q : 16 ≤ Nat.primeCounting 53 := by decide +kernel
private theorem pi_ge_62_rs7q : 18 ≤ Nat.primeCounting 62 := by decide +kernel
private theorem pi_ge_72_rs7q : 20 ≤ Nat.primeCounting 72 := by decide +kernel
private theorem pi_ge_86_rs7q : 23 ≤ Nat.primeCounting 86 := by decide +kernel
private theorem pi_ge_102_rs7q : 26 ≤ Nat.primeCounting 102 := by decide +kernel
private theorem pi_ge_118_rs7q : 30 ≤ Nat.primeCounting 118 := by decide +kernel
private theorem pi_ge_139_rs7q : 34 ≤ Nat.primeCounting 139 := by decide +kernel
private theorem pi_ge_168_rs7q : 39 ≤ Nat.primeCounting 168 := by decide +kernel
private theorem pi_ge_199_rs7q : 46 ≤ Nat.primeCounting 199 := by decide +kernel
private theorem pi_ge_240_rs7q : 52 ≤ Nat.primeCounting 240 := by decide +kernel
private theorem pi_ge_277_rs7q : 59 ≤ Nat.primeCounting 277 := by decide +kernel
private theorem pi_ge_332_rs7q : 67 ≤ Nat.primeCounting 332 := by decide +kernel
private theorem pi_ge_387_rs7q : 76 ≤ Nat.primeCounting 387 := by decide +kernel
private theorem pi_ge_448_rs7q : 86 ≤ Nat.primeCounting 448 := by decide +kernel
private theorem pi_ge_514_rs7q : 97 ≤ Nat.primeCounting 514 := by decide +kernel
private theorem pi_ge_606_rs7q : 110 ≤ Nat.primeCounting 606 := by decide +kernel
private theorem pi_ge_704_rs7q : 126 ≤ Nat.primeCounting 704 := by decide +kernel
private theorem pi_ge_821_rs7q : 142 ≤ Nat.primeCounting 821 := by decide +kernel
private theorem pi_ge_940_rs7q : 159 ≤ Nat.primeCounting 940 := by decide +kernel

private theorem finite_17_19_rs7q (n : ℕ) (hnlo : 17 ≤ n) (hnhi : n ≤ 19) :
    (n : ℝ) / Real.log (n : ℝ) < (Nat.primeCounting n : ℝ) :=
  finite_step_rs7q (a := 17) (b := 19) (k := 4) (K := 7) hnlo hnhi (by norm_num) (by norm_num) (by norm_num) pi_ge_17_rs7q (by norm_num)

private theorem finite_20_23_rs7q (n : ℕ) (hnlo : 20 ≤ n) (hnhi : n ≤ 23) :
    (n : ℝ) / Real.log (n : ℝ) < (Nat.primeCounting n : ℝ) :=
  finite_step_rs7q (a := 20) (b := 23) (k := 4) (K := 8) hnlo hnhi (by norm_num) (by norm_num) (by norm_num) pi_ge_20_rs7q (by norm_num)

private theorem finite_24_27_rs7q (n : ℕ) (hnlo : 24 ≤ n) (hnhi : n ≤ 27) :
    (n : ℝ) / Real.log (n : ℝ) < (Nat.primeCounting n : ℝ) :=
  finite_step_rs7q (a := 24) (b := 27) (k := 4) (K := 9) hnlo hnhi (by norm_num) (by norm_num) (by norm_num) pi_ge_24_rs7q (by norm_num)

private theorem finite_28_28_rs7q (n : ℕ) (hnlo : 28 ≤ n) (hnhi : n ≤ 28) :
    (n : ℝ) / Real.log (n : ℝ) < (Nat.primeCounting n : ℝ) :=
  finite_step_rs7q (a := 28) (b := 28) (k := 4) (K := 9) hnlo hnhi (by norm_num) (by norm_num) (by norm_num) pi_ge_28_rs7q (by norm_num)

private theorem finite_29_32_rs7q (n : ℕ) (hnlo : 29 ≤ n) (hnhi : n ≤ 32) :
    (n : ℝ) / Real.log (n : ℝ) < (Nat.primeCounting n : ℝ) :=
  finite_step_rs7q (a := 29) (b := 32) (k := 4) (K := 10) hnlo hnhi (by norm_num) (by norm_num) (by norm_num) pi_ge_29_rs7q (by norm_num)

private theorem finite_33_38_rs7q (n : ℕ) (hnlo : 33 ≤ n) (hnhi : n ≤ 38) :
    (n : ℝ) / Real.log (n : ℝ) < (Nat.primeCounting n : ℝ) :=
  finite_step_rs7q (a := 33) (b := 38) (k := 5) (K := 11) hnlo hnhi (by norm_num) (by norm_num) (by norm_num) pi_ge_33_rs7q (by norm_num)

private theorem finite_39_43_rs7q (n : ℕ) (hnlo : 39 ≤ n) (hnhi : n ≤ 43) :
    (n : ℝ) / Real.log (n : ℝ) < (Nat.primeCounting n : ℝ) :=
  finite_step_rs7q (a := 39) (b := 43) (k := 5) (K := 12) hnlo hnhi (by norm_num) (by norm_num) (by norm_num) pi_ge_39_rs7q (by norm_num)

private theorem finite_44_52_rs7q (n : ℕ) (hnlo : 44 ≤ n) (hnhi : n ≤ 52) :
    (n : ℝ) / Real.log (n : ℝ) < (Nat.primeCounting n : ℝ) :=
  finite_step_rs7q (a := 44) (b := 52) (k := 5) (K := 14) hnlo hnhi (by norm_num) (by norm_num) (by norm_num) pi_ge_44_rs7q (by norm_num)

private theorem finite_53_61_rs7q (n : ℕ) (hnlo : 53 ≤ n) (hnhi : n ≤ 61) :
    (n : ℝ) / Real.log (n : ℝ) < (Nat.primeCounting n : ℝ) :=
  finite_step_rs7q (a := 53) (b := 61) (k := 5) (K := 16) hnlo hnhi (by norm_num) (by norm_num) (by norm_num) pi_ge_53_rs7q (by norm_num)

private theorem finite_62_71_rs7q (n : ℕ) (hnlo : 62 ≤ n) (hnhi : n ≤ 71) :
    (n : ℝ) / Real.log (n : ℝ) < (Nat.primeCounting n : ℝ) :=
  finite_step_rs7q (a := 62) (b := 71) (k := 5) (K := 18) hnlo hnhi (by norm_num) (by norm_num) (by norm_num) pi_ge_62_rs7q (by norm_num)

private theorem finite_72_85_rs7q (n : ℕ) (hnlo : 72 ≤ n) (hnhi : n ≤ 85) :
    (n : ℝ) / Real.log (n : ℝ) < (Nat.primeCounting n : ℝ) :=
  finite_step_rs7q (a := 72) (b := 85) (k := 6) (K := 20) hnlo hnhi (by norm_num) (by norm_num) (by norm_num) pi_ge_72_rs7q (by norm_num)

private theorem finite_86_101_rs7q (n : ℕ) (hnlo : 86 ≤ n) (hnhi : n ≤ 101) :
    (n : ℝ) / Real.log (n : ℝ) < (Nat.primeCounting n : ℝ) :=
  finite_step_rs7q (a := 86) (b := 101) (k := 6) (K := 23) hnlo hnhi (by norm_num) (by norm_num) (by norm_num) pi_ge_86_rs7q (by norm_num)

private theorem finite_102_117_rs7q (n : ℕ) (hnlo : 102 ≤ n) (hnhi : n ≤ 117) :
    (n : ℝ) / Real.log (n : ℝ) < (Nat.primeCounting n : ℝ) :=
  finite_step_rs7q (a := 102) (b := 117) (k := 6) (K := 26) hnlo hnhi (by norm_num) (by norm_num) (by norm_num) pi_ge_102_rs7q (by norm_num)

private theorem finite_118_138_rs7q (n : ℕ) (hnlo : 118 ≤ n) (hnhi : n ≤ 138) :
    (n : ℝ) / Real.log (n : ℝ) < (Nat.primeCounting n : ℝ) :=
  finite_step_rs7q (a := 118) (b := 138) (k := 6) (K := 30) hnlo hnhi (by norm_num) (by norm_num) (by norm_num) pi_ge_118_rs7q (by norm_num)

private theorem finite_139_167_rs7q (n : ℕ) (hnlo : 139 ≤ n) (hnhi : n ≤ 167) :
    (n : ℝ) / Real.log (n : ℝ) < (Nat.primeCounting n : ℝ) :=
  finite_step_rs7q (a := 139) (b := 167) (k := 7) (K := 34) hnlo hnhi (by norm_num) (by norm_num) (by norm_num) pi_ge_139_rs7q (by norm_num)

private theorem finite_168_198_rs7q (n : ℕ) (hnlo : 168 ≤ n) (hnhi : n ≤ 198) :
    (n : ℝ) / Real.log (n : ℝ) < (Nat.primeCounting n : ℝ) :=
  finite_step_rs7q (a := 168) (b := 198) (k := 7) (K := 39) hnlo hnhi (by norm_num) (by norm_num) (by norm_num) pi_ge_168_rs7q (by norm_num)

private theorem finite_199_239_rs7q (n : ℕ) (hnlo : 199 ≤ n) (hnhi : n ≤ 239) :
    (n : ℝ) / Real.log (n : ℝ) < (Nat.primeCounting n : ℝ) :=
  finite_step_rs7q (a := 199) (b := 239) (k := 7) (K := 46) hnlo hnhi (by norm_num) (by norm_num) (by norm_num) pi_ge_199_rs7q (by norm_num)

private theorem finite_240_276_rs7q (n : ℕ) (hnlo : 240 ≤ n) (hnhi : n ≤ 276) :
    (n : ℝ) / Real.log (n : ℝ) < (Nat.primeCounting n : ℝ) :=
  finite_step_rs7q (a := 240) (b := 276) (k := 7) (K := 52) hnlo hnhi (by norm_num) (by norm_num) (by norm_num) pi_ge_240_rs7q (by norm_num)

private theorem finite_277_331_rs7q (n : ℕ) (hnlo : 277 ≤ n) (hnhi : n ≤ 331) :
    (n : ℝ) / Real.log (n : ℝ) < (Nat.primeCounting n : ℝ) :=
  finite_step_rs7q (a := 277) (b := 331) (k := 8) (K := 59) hnlo hnhi (by norm_num) (by norm_num) (by norm_num) pi_ge_277_rs7q (by norm_num)

private theorem finite_332_386_rs7q (n : ℕ) (hnlo : 332 ≤ n) (hnhi : n ≤ 386) :
    (n : ℝ) / Real.log (n : ℝ) < (Nat.primeCounting n : ℝ) :=
  finite_step_rs7q (a := 332) (b := 386) (k := 8) (K := 67) hnlo hnhi (by norm_num) (by norm_num) (by norm_num) pi_ge_332_rs7q (by norm_num)

private theorem finite_387_447_rs7q (n : ℕ) (hnlo : 387 ≤ n) (hnhi : n ≤ 447) :
    (n : ℝ) / Real.log (n : ℝ) < (Nat.primeCounting n : ℝ) :=
  finite_step_rs7q (a := 387) (b := 447) (k := 8) (K := 76) hnlo hnhi (by norm_num) (by norm_num) (by norm_num) pi_ge_387_rs7q (by norm_num)

private theorem finite_448_513_rs7q (n : ℕ) (hnlo : 448 ≤ n) (hnhi : n ≤ 513) :
    (n : ℝ) / Real.log (n : ℝ) < (Nat.primeCounting n : ℝ) :=
  finite_step_rs7q (a := 448) (b := 513) (k := 8) (K := 86) hnlo hnhi (by norm_num) (by norm_num) (by norm_num) pi_ge_448_rs7q (by norm_num)

private theorem finite_514_605_rs7q (n : ℕ) (hnlo : 514 ≤ n) (hnhi : n ≤ 605) :
    (n : ℝ) / Real.log (n : ℝ) < (Nat.primeCounting n : ℝ) :=
  finite_step_rs7q (a := 514) (b := 605) (k := 9) (K := 97) hnlo hnhi (by norm_num) (by norm_num) (by norm_num) pi_ge_514_rs7q (by norm_num)

private theorem finite_606_703_rs7q (n : ℕ) (hnlo : 606 ≤ n) (hnhi : n ≤ 703) :
    (n : ℝ) / Real.log (n : ℝ) < (Nat.primeCounting n : ℝ) :=
  finite_step_rs7q (a := 606) (b := 703) (k := 9) (K := 110) hnlo hnhi (by norm_num) (by norm_num) (by norm_num) pi_ge_606_rs7q (by norm_num)

private theorem finite_704_820_rs7q (n : ℕ) (hnlo : 704 ≤ n) (hnhi : n ≤ 820) :
    (n : ℝ) / Real.log (n : ℝ) < (Nat.primeCounting n : ℝ) :=
  finite_step_rs7q (a := 704) (b := 820) (k := 9) (K := 126) hnlo hnhi (by norm_num) (by norm_num) (by norm_num) pi_ge_704_rs7q (by norm_num)

private theorem finite_821_939_rs7q (n : ℕ) (hnlo : 821 ≤ n) (hnhi : n ≤ 939) :
    (n : ℝ) / Real.log (n : ℝ) < (Nat.primeCounting n : ℝ) :=
  finite_step_rs7q (a := 821) (b := 939) (k := 9) (K := 142) hnlo hnhi (by norm_num) (by norm_num) (by norm_num) pi_ge_821_rs7q (by norm_num)

private theorem finite_940_999_rs7q (n : ℕ) (hnlo : 940 ≤ n) (hnhi : n ≤ 999) :
    (n : ℝ) / Real.log (n : ℝ) < (Nat.primeCounting n : ℝ) :=
  finite_step_rs7q (a := 940) (b := 999) (k := 9) (K := 159) hnlo hnhi (by norm_num) (by norm_num) (by norm_num) pi_ge_940_rs7q (by norm_num)

/-- LEAF: the finite base. Every natural n from 17 to 999 already satisfies the target inequality, checked over a finite range. -/
theorem leaf_finite_base (n : ℕ) (hn : 17 ≤ n) (hsmall : n < 1000) :
    (n : ℝ) / Real.log n < (Nat.primeCounting n : ℝ) := by
  by_cases h0 : n ≤ 19
  · exact finite_17_19_rs7q n (by omega) h0
  ·
    by_cases h1 : n ≤ 23
    · exact finite_20_23_rs7q n (by omega) h1
    ·
      by_cases h2 : n ≤ 27
      · exact finite_24_27_rs7q n (by omega) h2
      ·
        by_cases h3 : n ≤ 28
        · exact finite_28_28_rs7q n (by omega) h3
        ·
          by_cases h4 : n ≤ 32
          · exact finite_29_32_rs7q n (by omega) h4
          ·
            by_cases h5 : n ≤ 38
            · exact finite_33_38_rs7q n (by omega) h5
            ·
              by_cases h6 : n ≤ 43
              · exact finite_39_43_rs7q n (by omega) h6
              ·
                by_cases h7 : n ≤ 52
                · exact finite_44_52_rs7q n (by omega) h7
                ·
                  by_cases h8 : n ≤ 61
                  · exact finite_53_61_rs7q n (by omega) h8
                  ·
                    by_cases h9 : n ≤ 71
                    · exact finite_62_71_rs7q n (by omega) h9
                    ·
                      by_cases h10 : n ≤ 85
                      · exact finite_72_85_rs7q n (by omega) h10
                      ·
                        by_cases h11 : n ≤ 101
                        · exact finite_86_101_rs7q n (by omega) h11
                        ·
                          by_cases h12 : n ≤ 117
                          · exact finite_102_117_rs7q n (by omega) h12
                          ·
                            by_cases h13 : n ≤ 138
                            · exact finite_118_138_rs7q n (by omega) h13
                            ·
                              by_cases h14 : n ≤ 167
                              · exact finite_139_167_rs7q n (by omega) h14
                              ·
                                by_cases h15 : n ≤ 198
                                · exact finite_168_198_rs7q n (by omega) h15
                                ·
                                  by_cases h16 : n ≤ 239
                                  · exact finite_199_239_rs7q n (by omega) h16
                                  ·
                                    by_cases h17 : n ≤ 276
                                    · exact finite_240_276_rs7q n (by omega) h17
                                    ·
                                      by_cases h18 : n ≤ 331
                                      · exact finite_277_331_rs7q n (by omega) h18
                                      ·
                                        by_cases h19 : n ≤ 386
                                        · exact finite_332_386_rs7q n (by omega) h19
                                        ·
                                          by_cases h20 : n ≤ 447
                                          · exact finite_387_447_rs7q n (by omega) h20
                                          ·
                                            by_cases h21 : n ≤ 513
                                            · exact finite_448_513_rs7q n (by omega) h21
                                            ·
                                              by_cases h22 : n ≤ 605
                                              · exact finite_514_605_rs7q n (by omega) h22
                                              ·
                                                by_cases h23 : n ≤ 703
                                                · exact finite_606_703_rs7q n (by omega) h23
                                                ·
                                                  by_cases h24 : n ≤ 820
                                                  · exact finite_704_820_rs7q n (by omega) h24
                                                  ·
                                                    by_cases h25 : n ≤ 939
                                                    · exact finite_821_939_rs7q n (by omega) h25
                                                    ·
                                                      exact finite_940_999_rs7q n (by omega) (by omega)

private theorem log_le_half_self_rs7q {x : ℝ} (hx : 0 < x) : Real.log x ≤ x / 2 := by
  have hs : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx
  have h1 : Real.log (Real.sqrt x) ≤ Real.sqrt x - 1 := Real.log_le_sub_one_of_pos hs
  have hsqrtlog : Real.log (Real.sqrt x) = Real.log x / 2 := Real.log_sqrt hx.le
  have hsq : Real.sqrt x * Real.sqrt x = x := Real.mul_self_sqrt hx.le
  have hsq2 : 0 ≤ (Real.sqrt x - 2) ^ 2 := sq_nonneg _
  rw [hsqrtlog] at h1
  nlinarith [hsq, h1, hsq2]

private theorem log_le_three_eighth_rs7q {x : ℝ} (hx : (8 / 3 : ℝ) ≤ x) :
    Real.log x ≤ (3 / 8) * x := by
  have hx0 : 0 < x := by linarith
  have hlog83 : Real.log (8 / 3 : ℝ) ≤ 1 := by
    rw [Real.log_le_iff_le_exp (by norm_num : (0 : ℝ) < 8 / 3)]
    have he : (8 / 3 : ℝ) ≤ Real.exp 1 := by
      have := Real.exp_one_gt_d9
      linarith
    exact he
  have h := Real.log_le_sub_one_of_pos (x := x / (8 / 3 : ℝ)) (by positivity)
  rw [Real.log_div hx0.ne' (by norm_num : (8 / 3 : ℝ) ≠ 0)] at h
  have h31 : x / (8 / 3 : ℝ) = (3 / 8) * x := by field_simp
  rw [h31] at h
  linarith

private theorem index_key_rs7q (n : ℕ) (hn : 1000 ≤ n) :
    (2 * (Real.log (n : ℝ)) ^ 2 + 4 * Real.log (n : ℝ)) / (n : ℝ)
      ≤ Real.log (Real.log (n : ℝ)) / Real.log (n : ℝ) := by
  have hnR : (1000 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hnpos : (0 : ℝ) < (n : ℝ) := by linarith
  have hn1 : (1 : ℝ) < (n : ℝ) := by linarith
  set L : ℝ := Real.log (n : ℝ) with hLdef
  have hlog1000 : Real.log (1000 : ℝ) = 3 * (Real.log 2 + Real.log 5) := by
    rw [show (1000 : ℝ) = 10 ^ 3 by norm_num, Real.log_pow]
    rw [Real.log_ten_eq]
    norm_num
  have hL_ge : (6.9 : ℝ) ≤ L := by
    have hle : Real.log (1000 : ℝ) ≤ L := by
      rw [hLdef]
      exact Real.log_le_log (by norm_num) hnR
    rw [hlog1000] at hle
    have h2 := Real.log_two_gt_d9
    have h5 := Real.log_five_gt_d9
    nlinarith
  have hL_pos : 0 < L := by linarith
  -- powers of n
  set t : ℝ := (n : ℝ) ^ ((1 : ℝ) / 7) with htdef
  have htpos : 0 < t := Real.rpow_pos_of_pos hnpos _
  have ht_pow : t ^ 7 = (n : ℝ) := by
    rw [htdef]
    have h := Real.rpow_inv_natCast_pow (x := (n : ℝ)) hnpos.le (by norm_num : (7 : ℕ) ≠ 0)
    norm_num at h ⊢
    exact h
  have hlogt : Real.log t = L / 7 := by
    rw [htdef, Real.log_rpow hnpos, hLdef]
    ring
  have hlog83_le : Real.log (8 / 3 : ℝ) ≤ 0.981 := by
    have hlog83 : Real.log (8 / 3 : ℝ) = 3 * Real.log 2 - Real.log 3 := by
      rw [show (8 / 3 : ℝ) = 2 ^ 3 / 3 by norm_num,
        Real.log_div (by norm_num : (2 ^ 3 : ℝ) ≠ 0) (by norm_num : (3 : ℝ) ≠ 0),
        Real.log_pow]
      norm_num
    have h2 := Real.log_two_lt_d9
    have h3 := Real.log_three_gt_d9
    rw [hlog83]
    nlinarith
  have hlog83_le7 : Real.log (8 / 3 : ℝ) ≤ (1 / 7) * L := by
    have : (0.981 : ℝ) ≤ (1 / 7) * L := by nlinarith [hL_ge]
    linarith
  have ht_ge83 : (8 / 3 : ℝ) ≤ t := by
    have htlog : Real.log (8 / 3 : ℝ) ≤ Real.log t := by
      rw [hlogt]; linarith
    exact (Real.log_le_log_iff (by norm_num : (0 : ℝ) < 8 / 3) htpos).mp htlog
  have hL_le_t : L ≤ (21 / 8) * t := by
    have hlogt_le : Real.log t ≤ (3 / 8) * t := log_le_three_eighth_rs7q ht_ge83
    have hLeq : L = 7 * Real.log t := by rw [hlogt]; ring
    nlinarith [hlogt_le]
  -- log L >= 1.8
  have hexp18 : Real.exp (1.8 : ℝ) ≤ 6.9 := by
    have h02 : Real.exp (0.2 : ℝ) ≤ 5 / 4 := by
      have h := Real.exp_bound_div_one_sub_of_interval (x := (0.2 : ℝ)) (by norm_num) (by norm_num)
      norm_num at h ⊢
      exact h
    have h08le : Real.exp (0.8 : ℝ) ≤ (5 / 4 : ℝ) ^ 4 := by
      rw [show (0.8 : ℝ) = ((4 : ℕ) : ℝ) * (0.2 : ℝ) by norm_num, Real.exp_nat_mul]
      exact pow_le_pow_left₀ (Real.exp_pos _).le h02 4
    have hpow : ((5 / 4 : ℝ) ^ 4) = 2.44140625 := by norm_num
    rw [hpow] at h08le
    have hsum : Real.exp (1.8 : ℝ) = Real.exp 1 * Real.exp 0.8 := by
      rw [← Real.exp_add]; norm_num
    have he1 := Real.exp_one_lt_d9
    rw [hsum]
    nlinarith [h08le, he1, Real.exp_pos 1, Real.exp_pos (0.8 : ℝ)]
  have hlogL_ge : (1.8 : ℝ) ≤ Real.log L := by
    exact (Real.le_log_iff_exp_le hL_pos).mpr (le_trans hexp18 hL_ge)
  -- main polynomial estimate
  have hmain_poly : (2 * L ^ 2 + 4 * L) / (n : ℝ) ≤ (24 / 35) / t := by
    have hnum : 2 * L ^ 2 + 4 * L ≤ 2 * ((21 / 8) * t) ^ 2 + 4 * ((21 / 8) * t) := by
      have hct : (0 : ℝ) ≤ (21 / 8) * t := by positivity
      have hsq : L ^ 2 ≤ ((21 / 8) * t) ^ 2 := by
        have := mul_le_mul hL_le_t hL_le_t hL_pos.le hct
        nlinarith [this]
      nlinarith [hsq, hL_le_t]
    rw [← ht_pow]
    have ht7pos : (0 : ℝ) < t ^ 7 := by positivity
    calc (2 * L ^ 2 + 4 * L) / t ^ 7
        ≤ (2 * ((21 / 8) * t) ^ 2 + 4 * ((21 / 8) * t)) / t ^ 7 := by
          exact div_le_div_of_nonneg_right hnum ht7pos.le
      _ = (441 / 32) / t ^ 5 + (21 / 2) / t ^ 6 := by
          field_simp [htpos.ne']
          ring
      _ ≤ (24 / 35) / t := by
          have ht4 : (8 / 3 : ℝ) ^ 4 ≤ t ^ 4 := by
            have hpow := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 8 / 3) ht_ge83 4
            simpa using hpow
          have ht5 : ((8 / 3 : ℝ) ^ 4) * t ≤ t ^ 5 := by
            calc ((8 / 3 : ℝ) ^ 4) * t ≤ t ^ 4 * t :=
                  mul_le_mul_of_nonneg_right ht4 htpos.le
              _ = t ^ 5 := by ring
          have hpoly : (441 / 32 : ℝ) * t + 21 / 2 ≤ (24 / 35 : ℝ) * t ^ 5 := by
            have h2 : (441 / 32 : ℝ) * t + 21 / 2 ≤ ((441 / 32 : ℝ) + 63 / 16) * t := by
              nlinarith [ht_ge83]
            have h3 : ((441 / 32 : ℝ) + 63 / 16) ≤ (24 / 35 : ℝ) * ((8 / 3 : ℝ) ^ 4) := by
              norm_num
            have h4 : ((24 / 35 : ℝ) * ((8 / 3 : ℝ) ^ 4)) * t ≤ (24 / 35 : ℝ) * t ^ 5 := by
              have := mul_le_mul_of_nonneg_left ht5 (by norm_num : (0 : ℝ) ≤ 24 / 35)
              linarith
            linarith
          have ht6pos : (0 : ℝ) < t ^ 6 := by positivity
          have ht5pos : (0 : ℝ) < t ^ 5 := by positivity
          calc (441 / 32) / t ^ 5 + (21 / 2) / t ^ 6
              = ((441 / 32 : ℝ) * t + 21 / 2) / t ^ 6 := by
                field_simp [htpos.ne']
            _ ≤ ((24 / 35 : ℝ) * t ^ 5) / t ^ 6 :=
                div_le_div_of_nonneg_right hpoly ht6pos.le
            _ = (24 / 35 : ℝ) / t := by
                field_simp [htpos.ne']
  have hkey : (2 * L ^ 2 + 4 * L) / (n : ℝ) ≤ Real.log L / L := by
    have hstep : (24 / 35 : ℝ) / t ≤ (9 / 5) / L := by
      rw [div_le_div_iff₀ htpos hL_pos]
      calc (24 / 35 : ℝ) * L ≤ (24 / 35) * ((21 / 8) * t) :=
            mul_le_mul_of_nonneg_left hL_le_t (by norm_num)
        _ = (9 / 5) * t := by ring
    calc (2 * L ^ 2 + 4 * L) / (n : ℝ) ≤ (24 / 35 : ℝ) / t := hmain_poly
      _ ≤ (9 / 5) / L := hstep
      _ ≤ Real.log L / L := by
          apply div_le_div_of_nonneg_right _ hL_pos.le
          norm_num at hlogL_ge ⊢
          linarith
  exact hkey

/-- LEAF: the real index estimate. For n at least 1000 the index m = floor(n / log n) + 2 satisfies m (log m + log log m) <= n. -/
theorem leaf_index_log_product (n : ℕ) (hn : 1000 ≤ n) :
    let m : ℕ := Nat.floor ((n : ℝ) / Real.log (n : ℝ)) + 2
    (m : ℝ) * (Real.log (m : ℝ) + Real.log (Real.log (m : ℝ))) ≤ (n : ℝ) := by
  dsimp only
  have hnR : (1000 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hnpos : (0 : ℝ) < (n : ℝ) := by linarith
  have hn1 : (1 : ℝ) < (n : ℝ) := by linarith
  set L : ℝ := Real.log (n : ℝ) with hLdef
  set y : ℝ := (n : ℝ) / L with hydef
  set m : ℕ := Nat.floor y + 2 with hmdef
  have hlog1000 : Real.log (1000 : ℝ) = 3 * (Real.log 2 + Real.log 5) := by
    rw [show (1000 : ℝ) = 10 ^ 3 by norm_num, Real.log_pow]
    rw [Real.log_ten_eq]
    norm_num
  have hL_ge : (6.9 : ℝ) ≤ L := by
    have hle : Real.log (1000 : ℝ) ≤ L := by
      rw [hLdef]
      exact Real.log_le_log (by norm_num) hnR
    rw [hlog1000] at hle
    have h2 := Real.log_two_gt_d9
    have h5 := Real.log_five_gt_d9
    nlinarith
  have hL_pos : 0 < L := by linarith
  have hlogL_le_one_sub : Real.log L ≤ L - 1 := Real.log_le_sub_one_of_pos hL_pos
  have hB_eq : Real.log y = L - Real.log L := by
    rw [hydef, Real.log_div hnpos.ne' hL_pos.ne', hLdef]
  set B : ℝ := Real.log y with hBdef
  have hB_eq2 : B = L - Real.log L := hBdef.trans hB_eq
  have hB_pos : 0 < B := by rw [hB_eq2]; linarith
  have hB_ge1 : 1 ≤ B := by rw [hB_eq2]; linarith
  have hy_pos : 0 < y := by positivity
  -- y >= 100
  have hL_le_100 : L ≤ (n : ℝ) / 100 := by
    have hxpos : (0 : ℝ) < (n : ℝ) / 1000 := by positivity
    have h := Real.log_le_sub_one_of_pos hxpos
    rw [Real.log_div hnpos.ne' (by norm_num : (1000 : ℝ) ≠ 0)] at h
    rw [← hLdef] at h
    have hlog1000_le : Real.log (1000 : ℝ) ≤ 6.91 := by
      rw [hlog1000]
      have h2 := Real.log_two_lt_d9
      have h5 := Real.log_five_lt_d9
      nlinarith
    nlinarith [h, hlog1000_le, hnR]
  have hy_ge : (100 : ℝ) ≤ y := by
    rw [hydef]
    rw [le_div_iff₀ hL_pos]
    nlinarith [hL_le_100]
  have hkey : (2 * L ^ 2 + 4 * L) / (n : ℝ) ≤ Real.log L / L := by
    have h := index_key_rs7q n hn
    rwa [← hLdef] at h
  -- margin
  have hmargin : Real.log L / L ≤ Real.log L - Real.log B := by
    have hLBpos : 0 < L / B := div_pos hL_pos hB_pos
    have h := Real.one_sub_inv_le_log_of_pos hLBpos
    rw [Real.log_div hL_pos.ne' hB_pos.ne'] at h
    have hinv : (L / B)⁻¹ = B / L := by field_simp [hL_pos.ne', hB_pos.ne']
    rw [hinv] at h
    have heq : 1 - B / L = Real.log L / L := by
      rw [hB_eq2]
      field_simp [hL_pos.ne']
      ring
    linarith
  -- small term
  set small : ℝ := 2 / y + (2 / y) / B with hsmalldef
  have hsmall_le : small ≤ 4 * L / (n : ℝ) := by
    have hyinv : (1 : ℝ) / y = L / (n : ℝ) := by
      rw [hydef]
      field_simp [hnpos.ne', hL_pos.ne']
    have h2y_pos : 0 ≤ 2 / y := by positivity
    have hBinv : (1 : ℝ) / B ≤ 1 := by
      rw [div_le_one hB_pos]
      exact hB_ge1
    have hsecond : (2 / y) / B ≤ 2 / y := by
      rw [div_eq_mul_inv]
      calc (2 / y) * B⁻¹ ≤ (2 / y) * 1 := by
            apply mul_le_mul_of_nonneg_left _ h2y_pos
            simpa [one_div] using hBinv
        _ = 2 / y := by ring
    have h2y_eq : 2 / y = 2 * L / (n : ℝ) := by
      calc 2 / y = 2 * (1 / y) := by ring
        _ = 2 * (L / (n : ℝ)) := by rw [hyinv]
        _ = 2 * L / (n : ℝ) := by ring
    rw [hsmalldef]
    calc 2 / y + (2 / y) / B ≤ 2 / y + 2 / y := by linarith [hsecond]
      _ = 4 * L / (n : ℝ) := by rw [h2y_eq]; ring
  -- D lower bound
  have hD : 2 * L ^ 2 / (n : ℝ) ≤ (Real.log L - Real.log B) - small := by
    have hsmall4 : small ≤ 4 * L / (n : ℝ) := hsmall_le
    have hkey' : (2 * L ^ 2 + 4 * L) / (n : ℝ) ≤ Real.log L / L := hkey
    have hsplit : (2 * L ^ 2 + 4 * L) / (n : ℝ) = 2 * L ^ 2 / (n : ℝ) + 4 * L / (n : ℝ) := by
      field_simp [hnpos.ne']
    have h1 : 2 * L ^ 2 / (n : ℝ) + 4 * L / (n : ℝ) ≤ Real.log L - Real.log B := by
      calc 2 * L ^ 2 / (n : ℝ) + 4 * L / (n : ℝ)
          = (2 * L ^ 2 + 4 * L) / (n : ℝ) := hsplit.symm
        _ ≤ Real.log L / L := hkey'
        _ ≤ Real.log L - Real.log B := hmargin
    rw [le_sub_iff_add_le]
    calc 2 * L ^ 2 / (n : ℝ) + small
        ≤ 2 * L ^ 2 / (n : ℝ) + 4 * L / (n : ℝ) := add_le_add le_rfl hsmall4
      _ ≤ Real.log L - Real.log B := h1
  have hDnonneg : 0 ≤ (Real.log L - Real.log B) - small :=
    le_trans (by positivity : (0 : ℝ) ≤ 2 * L ^ 2 / (n : ℝ)) hD
  have hTB_eq : B + Real.log B = L - (Real.log L - Real.log B) := by
    rw [hB_eq2]; ring
  have hsum_le_L : B + Real.log B + small ≤ L - 2 * L ^ 2 / (n : ℝ) := by
    calc B + Real.log B + small = L - ((Real.log L - Real.log B) - small) := by
          rw [hTB_eq]; ring
      _ ≤ L - 2 * L ^ 2 / (n : ℝ) := sub_le_sub_left hD L
  -- logarithmic upper bounds
  have hBpos_log : 0 < B := hB_pos
  have hlogy2 : Real.log (y + 2) ≤ B + 2 / y := by
    have hfactor : y + 2 = y * (1 + 2 / y) := by
      field_simp [hy_pos.ne']
    have h1pos : 0 < 1 + 2 / y := by positivity
    rw [hfactor, Real.log_mul hy_pos.ne' h1pos.ne', ← hBdef]
    have hl : Real.log (1 + 2 / y) ≤ 2 / y := by
      calc Real.log (1 + 2 / y) ≤ 1 + 2 / y - 1 := Real.log_le_sub_one_of_pos h1pos
        _ = 2 / y := by ring
    exact add_le_add le_rfl hl
  have hloglogy2 : Real.log (Real.log (y + 2)) ≤ Real.log B + (2 / y) / B := by
    have hle1 : Real.log (y + 2) ≤ B + 2 / y := hlogy2
    have harg_pos : 0 < B + 2 / y := by positivity
    have hlogy2pos : 0 < Real.log (y + 2) := Real.log_pos (by linarith [hy_ge])
    have hmono : Real.log (Real.log (y + 2)) ≤ Real.log (B + 2 / y) :=
      Real.log_le_log hlogy2pos hle1
    have hfact : B + 2 / y = B * (1 + (2 / y) / B) := by
      field_simp [hB_pos.ne']
    have h1pos : 0 < 1 + (2 / y) / B := by positivity
    have hsplit : Real.log (B + 2 / y) = Real.log B + Real.log (1 + (2 / y) / B) := by
      rw [hfact, Real.log_mul hB_pos.ne' h1pos.ne']
    have hl : Real.log (1 + (2 / y) / B) ≤ (2 / y) / B := by
      calc Real.log (1 + (2 / y) / B) ≤ 1 + (2 / y) / B - 1 :=
            Real.log_le_sub_one_of_pos h1pos
        _ = (2 / y) / B := by ring
    rw [hsplit] at hmono
    exact le_trans hmono (add_le_add le_rfl hl)
  -- monotonicity of m vs y+2
  have hfl : 100 ≤ Nat.floor y := Nat.le_floor (by exact_mod_cast hy_ge)
  have hm_ge : 102 ≤ m := by
    rw [hmdef]
    omega
  have hm_pos : 0 < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  have hm_le : (m : ℝ) ≤ y + 2 := by
    rw [hmdef]
    push_cast
    have hfloor : (Nat.floor y : ℝ) ≤ y := Nat.floor_le hy_pos.le
    linarith
  have hlogm_ge_one : 1 ≤ Real.log (m : ℝ) := by
    rw [Real.le_log_iff_exp_le hm_pos]
    have he1 := Real.exp_one_lt_d9
    have hm3 : (3 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (by omega : 3 ≤ m)
    linarith
  have hlogm_le : Real.log (m : ℝ) ≤ Real.log (y + 2) := by
    apply Real.log_le_log hm_pos
    linarith [hm_le]
  have hloglogm_le : Real.log (Real.log (m : ℝ)) ≤ Real.log (Real.log (y + 2)) := by
    apply Real.log_le_log (by linarith [hlogm_ge_one])
    exact hlogm_le
  have hsum_m_nonneg : 0 ≤ Real.log (m : ℝ) + Real.log (Real.log (m : ℝ)) := by
    have hnn : 0 ≤ Real.log (Real.log (m : ℝ)) := Real.log_nonneg hlogm_ge_one
    linarith
  have hsum_m_le : Real.log (m : ℝ) + Real.log (Real.log (m : ℝ)) ≤
      Real.log (y + 2) + Real.log (Real.log (y + 2)) := by linarith
  have hsum_y2_le : Real.log (y + 2) + Real.log (Real.log (y + 2)) ≤ B + Real.log B + small := by
    calc Real.log (y + 2) + Real.log (Real.log (y + 2))
        ≤ (B + 2 / y) + (Real.log B + (2 / y) / B) := add_le_add hlogy2 hloglogy2
      _ = B + Real.log B + small := by rw [hsmalldef]; ring
  have hstep_prod1 : (m : ℝ) * (Real.log (m : ℝ) + Real.log (Real.log (m : ℝ))) ≤
      (y + 2) * (Real.log (m : ℝ) + Real.log (Real.log (m : ℝ))) := by
    exact mul_le_mul_of_nonneg_right hm_le hsum_m_nonneg
  have hstep_prod2 : (y + 2) * (Real.log (m : ℝ) + Real.log (Real.log (m : ℝ))) ≤
      (y + 2) * (B + Real.log B + small) := by
    apply mul_le_mul_of_nonneg_left _ (by linarith [hy_pos])
    exact le_trans hsum_m_le hsum_y2_le
  have hy2_le : (y + 2) * (B + Real.log B + small) ≤ (n : ℝ) := by
    have h1 : (y + 2) * (B + Real.log B + small) ≤
        (y + 2) * (L - 2 * L ^ 2 / (n : ℝ)) := by
      apply mul_le_mul_of_nonneg_left hsum_le_L (by linarith [hy_pos])
    have h2 : (y + 2) * (L - 2 * L ^ 2 / (n : ℝ)) ≤ (n : ℝ) := by
      have hdiff : (n : ℝ) - (y + 2) * (L - 2 * L ^ 2 / (n : ℝ)) = 4 * L ^ 2 / (n : ℝ) := by
        rw [hydef]
        field_simp [hnpos.ne', hL_pos.ne']
        ring
      have hnn : 0 ≤ 4 * L ^ 2 / (n : ℝ) := by positivity
      linarith
    exact le_trans h1 h2
  exact le_trans hstep_prod1 (le_trans hstep_prod2 hy2_le)

/-- LEAF: the prime sequence upper bound. For every m at least 6 the m-th prime is below m (log m + log log m). -/
theorem leaf_nth_prime_upper (m : ℕ) (hm : 6 ≤ m) :
    (Nat.nth Nat.Prime (m - 1) : ℝ) <
      (m : ℝ) * (Real.log (m : ℝ) + Real.log (Real.log (m : ℝ))) := by
  sorry

/-- For n at least 1000 the logarithm stays below n / 4, so n / log n is above 4. -/
private theorem log_le_quarter (n : ℕ) (hn : 1000 ≤ n) :
    Real.log (n : ℝ) ≤ (n : ℝ) / 4 := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hx : (0 : ℝ) < (n : ℝ) / 16 := by positivity
  have hsplit : Real.log (n : ℝ) = Real.log 16 + Real.log ((n : ℝ) / 16) := by
    have h := Real.log_mul (show (16 : ℝ) ≠ 0 by norm_num) hx.ne'
    rw [show (16 : ℝ) * ((n : ℝ) / 16) = n by ring] at h
    exact h
  have h16 : Real.log (16 : ℝ) ≤ 2.8 := by
    have h2 := Real.log_two_lt_d9
    have hpow : Real.log (16 : ℝ) = 4 * Real.log 2 := by
      rw [show (16 : ℝ) = 2 ^ (4 : ℕ) by norm_num, Real.log_pow]
      norm_num
    rw [hpow]
    linarith
  have htail : Real.log ((n : ℝ) / 16) ≤ (n : ℝ) / 16 - 1 :=
    Real.log_le_sub_one_of_pos hx
  have hn1000 : (1000 : ℝ) ≤ n := by exact_mod_cast hn
  rw [hsplit]
  nlinarith

/-- Assembly of the split: the target statement of `rs_pi_gt_div_log` from the three LEAF estimates above, without the parent. -/
theorem rs_pi_gt_div_log_split (n : ℕ) (hn : 17 ≤ n) :
    (n : ℝ) / Real.log n < (Nat.primeCounting n : ℝ) := by
  by_cases hsmall : n < 1000
  · exact leaf_finite_base n hn hsmall
  · have hn1000 : 1000 ≤ n := by omega
    have hn1 : (1 : ℝ) < n := by exact_mod_cast (by omega : 1 < n)
    have hlogpos : 0 < Real.log (n : ℝ) := Real.log_pos hn1
    have hlog16 : Real.log (n : ℝ) ≤ (n : ℝ) / 4 := log_le_quarter n hn1000
    have hfour : (4 : ℝ) ≤ (n : ℝ) / Real.log (n : ℝ) := by
      rw [le_div_iff₀ hlogpos]
      nlinarith [hlog16, show (0 : ℝ) ≤ n by positivity]
    have hfloor4 : 4 ≤ Nat.floor ((n : ℝ) / Real.log (n : ℝ)) := Nat.le_floor hfour
    set m : ℕ := Nat.floor ((n : ℝ) / Real.log (n : ℝ)) + 2 with hmdef
    have hm_ge : 6 ≤ m := by
      rw [hmdef]
      omega
    have hm_gt : (n : ℝ) / Real.log (n : ℝ) < (m : ℝ) := by
      have hlt1 : (n : ℝ) / Real.log (n : ℝ) <
          ((Nat.floor ((n : ℝ) / Real.log (n : ℝ)) + 1 : ℕ) : ℝ) := by
        have h := Nat.lt_floor_add_one ((n : ℝ) / Real.log (n : ℝ))
        have hc : ((Nat.floor ((n : ℝ) / Real.log (n : ℝ)) + 1 : ℕ) : ℝ) =
            (Nat.floor ((n : ℝ) / Real.log (n : ℝ)) : ℝ) + 1 := by push_cast; ring
        rw [hc]
        exact h
      have hnat : Nat.floor ((n : ℝ) / Real.log (n : ℝ)) + 1 ≤ m := by
        rw [hmdef]
        omega
      have hle1 : ((Nat.floor ((n : ℝ) / Real.log (n : ℝ)) + 1 : ℕ) : ℝ) ≤ (m : ℝ) := by
        exact_mod_cast hnat
      linarith
    have hprod : (m : ℝ) * (Real.log (m : ℝ) + Real.log (Real.log (m : ℝ))) ≤ (n : ℝ) := by
      have h := leaf_index_log_product n hn1000
      dsimp only at h
      rwa [hmdef]
    have hp_lt : (Nat.nth Nat.Prime (m - 1) : ℝ) < (n : ℝ) :=
      lt_of_lt_of_le (leaf_nth_prime_upper m hm_ge) hprod
    have hp_le : Nat.nth Nat.Prime (m - 1) ≤ n := by
      exact_mod_cast (le_of_lt hp_lt)
    have hcount : Nat.primeCounting (Nat.nth Nat.Prime (m - 1)) = m := by
      have hb : Nat.count Nat.Prime (Nat.nth Nat.Prime (m - 1)) = m - 1 :=
        Nat.primeCounting'_nth_eq (m - 1)
      show Nat.count Nat.Prime (Nat.nth Nat.Prime (m - 1) + 1) = m
      rw [Nat.count_succ, hb]
      have hif : (if Nat.Prime (Nat.nth Nat.Prime (m - 1)) then (1 : ℕ) else 0) = 1 := by
        simp [Nat.prime_nth_prime]
      rw [hif]
      omega
    have hm_le_pi : m ≤ Nat.primeCounting n := by
      rw [← hcount]
      exact Nat.monotone_primeCounting hp_le
    have hm_le_pi_real : (m : ℝ) ≤ (Nat.primeCounting n : ℝ) := by exact_mod_cast hm_le_pi
    linarith

end LeanLab.ChebyshevExplicit.Novelty1615
