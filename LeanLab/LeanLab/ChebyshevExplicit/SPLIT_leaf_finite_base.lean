/-
Split of the finite base `leaf_finite_base` in this folder: for every natural n from 17
through 999, n / log n is less than the prime counting function of n. Four range leaves cover
the finite interval and the assembly joins them without the target.
-/
import LeanLab.ChebyshevExplicit.SPLIT_rs_pi_gt_div_log

namespace LeanLab.ChebyshevExplicit.Novelty1615

private theorem log_lower_dyadic_q8m4 (a : ℝ) (ha : 0 < a) (k : ℕ) :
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

private theorem finite_step_q8m4 {n a b k K : ℕ}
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
    exact le_trans (log_lower_dyadic_q8m4 (a : ℝ) ha0 k) hlog_ge_a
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
private theorem pi_ge_17_q8m4 : 7 ≤ Nat.primeCounting 17 := by decide +kernel
private theorem pi_ge_20_q8m4 : 8 ≤ Nat.primeCounting 20 := by decide +kernel
private theorem pi_ge_24_q8m4 : 9 ≤ Nat.primeCounting 24 := by decide +kernel
private theorem pi_ge_28_q8m4 : 9 ≤ Nat.primeCounting 28 := by decide +kernel
private theorem pi_ge_29_q8m4 : 10 ≤ Nat.primeCounting 29 := by decide +kernel
private theorem pi_ge_33_q8m4 : 11 ≤ Nat.primeCounting 33 := by decide +kernel
private theorem pi_ge_39_q8m4 : 12 ≤ Nat.primeCounting 39 := by decide +kernel
private theorem pi_ge_44_q8m4 : 14 ≤ Nat.primeCounting 44 := by decide +kernel
private theorem pi_ge_53_q8m4 : 16 ≤ Nat.primeCounting 53 := by decide +kernel
private theorem pi_ge_62_q8m4 : 18 ≤ Nat.primeCounting 62 := by decide +kernel
private theorem pi_ge_72_q8m4 : 20 ≤ Nat.primeCounting 72 := by decide +kernel
private theorem pi_ge_86_q8m4 : 23 ≤ Nat.primeCounting 86 := by decide +kernel
private theorem pi_ge_102_q8m4 : 26 ≤ Nat.primeCounting 102 := by decide +kernel
private theorem pi_ge_118_q8m4 : 30 ≤ Nat.primeCounting 118 := by decide +kernel
private theorem pi_ge_139_q8m4 : 34 ≤ Nat.primeCounting 139 := by decide +kernel
private theorem pi_ge_168_q8m4 : 39 ≤ Nat.primeCounting 168 := by decide +kernel
private theorem pi_ge_199_q8m4 : 46 ≤ Nat.primeCounting 199 := by decide +kernel
private theorem pi_ge_240_q8m4 : 52 ≤ Nat.primeCounting 240 := by decide +kernel
private theorem pi_ge_277_q8m4 : 59 ≤ Nat.primeCounting 277 := by decide +kernel
private theorem pi_ge_332_q8m4 : 67 ≤ Nat.primeCounting 332 := by decide +kernel
private theorem pi_ge_387_q8m4 : 76 ≤ Nat.primeCounting 387 := by decide +kernel
private theorem pi_ge_448_q8m4 : 86 ≤ Nat.primeCounting 448 := by decide +kernel
private theorem pi_ge_514_q8m4 : 97 ≤ Nat.primeCounting 514 := by decide +kernel
private theorem pi_ge_606_q8m4 : 110 ≤ Nat.primeCounting 606 := by decide +kernel
private theorem pi_ge_step_q8m4 {p a k : ℕ} (hp : Nat.Prime p) (hpa : p ≤ a)
    (hk : k ≤ Nat.primeCounting (p - 1)) : k + 1 ≤ Nat.primeCounting a := by
  have hc : Nat.count Nat.Prime p = Nat.primeCounting (p - 1) := by
    rw [Nat.primeCounting_sub_one]
    rfl
  have hsucc : Nat.count Nat.Prime (p + 1) = Nat.count Nat.Prime p + 1 := by
    rw [Nat.count_succ]
    simp [hp]
  have hk' : k ≤ Nat.count Nat.Prime p := by
    rw [hc]
    exact hk
  have h1 : k + 1 ≤ Nat.primeCounting p := by
    rw [show Nat.primeCounting p = Nat.count Nat.Prime (p + 1) from rfl, hsucc]
    omega
  exact le_trans h1 (Nat.monotone_primeCounting hpa)

private theorem pi_ge_704_q8m4 : 126 ≤ Nat.primeCounting 704 := by
  have h1 : 111 ≤ Nat.primeCounting 607 := pi_ge_step_q8m4 (p := 607) (a := 607) (k := 110) (by norm_num) (by omega) pi_ge_606_q8m4
  have h2 : 112 ≤ Nat.primeCounting 613 := pi_ge_step_q8m4 (p := 613) (a := 613) (k := 111) (by norm_num) (by omega) (le_trans h1 (Nat.monotone_primeCounting (by omega)))
  have h3 : 113 ≤ Nat.primeCounting 617 := pi_ge_step_q8m4 (p := 617) (a := 617) (k := 112) (by norm_num) (by omega) (le_trans h2 (Nat.monotone_primeCounting (by omega)))
  have h4 : 114 ≤ Nat.primeCounting 619 := pi_ge_step_q8m4 (p := 619) (a := 619) (k := 113) (by norm_num) (by omega) (le_trans h3 (Nat.monotone_primeCounting (by omega)))
  have h5 : 115 ≤ Nat.primeCounting 631 := pi_ge_step_q8m4 (p := 631) (a := 631) (k := 114) (by norm_num) (by omega) (le_trans h4 (Nat.monotone_primeCounting (by omega)))
  have h6 : 116 ≤ Nat.primeCounting 641 := pi_ge_step_q8m4 (p := 641) (a := 641) (k := 115) (by norm_num) (by omega) (le_trans h5 (Nat.monotone_primeCounting (by omega)))
  have h7 : 117 ≤ Nat.primeCounting 643 := pi_ge_step_q8m4 (p := 643) (a := 643) (k := 116) (by norm_num) (by omega) (le_trans h6 (Nat.monotone_primeCounting (by omega)))
  have h8 : 118 ≤ Nat.primeCounting 647 := pi_ge_step_q8m4 (p := 647) (a := 647) (k := 117) (by norm_num) (by omega) (le_trans h7 (Nat.monotone_primeCounting (by omega)))
  have h9 : 119 ≤ Nat.primeCounting 653 := pi_ge_step_q8m4 (p := 653) (a := 653) (k := 118) (by norm_num) (by omega) (le_trans h8 (Nat.monotone_primeCounting (by omega)))
  have h10 : 120 ≤ Nat.primeCounting 659 := pi_ge_step_q8m4 (p := 659) (a := 659) (k := 119) (by norm_num) (by omega) (le_trans h9 (Nat.monotone_primeCounting (by omega)))
  have h11 : 121 ≤ Nat.primeCounting 661 := pi_ge_step_q8m4 (p := 661) (a := 661) (k := 120) (by norm_num) (by omega) (le_trans h10 (Nat.monotone_primeCounting (by omega)))
  have h12 : 122 ≤ Nat.primeCounting 673 := pi_ge_step_q8m4 (p := 673) (a := 673) (k := 121) (by norm_num) (by omega) (le_trans h11 (Nat.monotone_primeCounting (by omega)))
  have h13 : 123 ≤ Nat.primeCounting 677 := pi_ge_step_q8m4 (p := 677) (a := 677) (k := 122) (by norm_num) (by omega) (le_trans h12 (Nat.monotone_primeCounting (by omega)))
  have h14 : 124 ≤ Nat.primeCounting 683 := pi_ge_step_q8m4 (p := 683) (a := 683) (k := 123) (by norm_num) (by omega) (le_trans h13 (Nat.monotone_primeCounting (by omega)))
  have h15 : 125 ≤ Nat.primeCounting 691 := pi_ge_step_q8m4 (p := 691) (a := 691) (k := 124) (by norm_num) (by omega) (le_trans h14 (Nat.monotone_primeCounting (by omega)))
  have h16 : 126 ≤ Nat.primeCounting 701 := pi_ge_step_q8m4 (p := 701) (a := 701) (k := 125) (by norm_num) (by omega) (le_trans h15 (Nat.monotone_primeCounting (by omega)))
  exact le_trans h16 (Nat.monotone_primeCounting (by omega))
private theorem pi_ge_821_q8m4 : 142 ≤ Nat.primeCounting 821 := by
  have h1 : 127 ≤ Nat.primeCounting 709 := pi_ge_step_q8m4 (p := 709) (a := 709) (k := 126) (by norm_num) (by omega) (le_trans pi_ge_704_q8m4 (Nat.monotone_primeCounting (by omega)))
  have h2 : 128 ≤ Nat.primeCounting 719 := pi_ge_step_q8m4 (p := 719) (a := 719) (k := 127) (by norm_num) (by omega) (le_trans h1 (Nat.monotone_primeCounting (by omega)))
  have h3 : 129 ≤ Nat.primeCounting 727 := pi_ge_step_q8m4 (p := 727) (a := 727) (k := 128) (by norm_num) (by omega) (le_trans h2 (Nat.monotone_primeCounting (by omega)))
  have h4 : 130 ≤ Nat.primeCounting 733 := pi_ge_step_q8m4 (p := 733) (a := 733) (k := 129) (by norm_num) (by omega) (le_trans h3 (Nat.monotone_primeCounting (by omega)))
  have h5 : 131 ≤ Nat.primeCounting 739 := pi_ge_step_q8m4 (p := 739) (a := 739) (k := 130) (by norm_num) (by omega) (le_trans h4 (Nat.monotone_primeCounting (by omega)))
  have h6 : 132 ≤ Nat.primeCounting 743 := pi_ge_step_q8m4 (p := 743) (a := 743) (k := 131) (by norm_num) (by omega) (le_trans h5 (Nat.monotone_primeCounting (by omega)))
  have h7 : 133 ≤ Nat.primeCounting 751 := pi_ge_step_q8m4 (p := 751) (a := 751) (k := 132) (by norm_num) (by omega) (le_trans h6 (Nat.monotone_primeCounting (by omega)))
  have h8 : 134 ≤ Nat.primeCounting 757 := pi_ge_step_q8m4 (p := 757) (a := 757) (k := 133) (by norm_num) (by omega) (le_trans h7 (Nat.monotone_primeCounting (by omega)))
  have h9 : 135 ≤ Nat.primeCounting 761 := pi_ge_step_q8m4 (p := 761) (a := 761) (k := 134) (by norm_num) (by omega) (le_trans h8 (Nat.monotone_primeCounting (by omega)))
  have h10 : 136 ≤ Nat.primeCounting 769 := pi_ge_step_q8m4 (p := 769) (a := 769) (k := 135) (by norm_num) (by omega) (le_trans h9 (Nat.monotone_primeCounting (by omega)))
  have h11 : 137 ≤ Nat.primeCounting 773 := pi_ge_step_q8m4 (p := 773) (a := 773) (k := 136) (by norm_num) (by omega) (le_trans h10 (Nat.monotone_primeCounting (by omega)))
  have h12 : 138 ≤ Nat.primeCounting 787 := pi_ge_step_q8m4 (p := 787) (a := 787) (k := 137) (by norm_num) (by omega) (le_trans h11 (Nat.monotone_primeCounting (by omega)))
  have h13 : 139 ≤ Nat.primeCounting 797 := pi_ge_step_q8m4 (p := 797) (a := 797) (k := 138) (by norm_num) (by omega) (le_trans h12 (Nat.monotone_primeCounting (by omega)))
  have h14 : 140 ≤ Nat.primeCounting 809 := pi_ge_step_q8m4 (p := 809) (a := 809) (k := 139) (by norm_num) (by omega) (le_trans h13 (Nat.monotone_primeCounting (by omega)))
  have h15 : 141 ≤ Nat.primeCounting 811 := pi_ge_step_q8m4 (p := 811) (a := 811) (k := 140) (by norm_num) (by omega) (le_trans h14 (Nat.monotone_primeCounting (by omega)))
  have h16 : 142 ≤ Nat.primeCounting 821 := pi_ge_step_q8m4 (p := 821) (a := 821) (k := 141) (by norm_num) (by omega) (le_trans h15 (Nat.monotone_primeCounting (by omega)))
  exact h16
private theorem pi_ge_940_q8m4 : 159 ≤ Nat.primeCounting 940 := by
  have h1 : 143 ≤ Nat.primeCounting 823 := pi_ge_step_q8m4 (p := 823) (a := 823) (k := 142) (by norm_num) (by omega) (le_trans pi_ge_821_q8m4 (Nat.monotone_primeCounting (by omega)))
  have h2 : 144 ≤ Nat.primeCounting 827 := pi_ge_step_q8m4 (p := 827) (a := 827) (k := 143) (by norm_num) (by omega) (le_trans h1 (Nat.monotone_primeCounting (by omega)))
  have h3 : 145 ≤ Nat.primeCounting 829 := pi_ge_step_q8m4 (p := 829) (a := 829) (k := 144) (by norm_num) (by omega) (le_trans h2 (Nat.monotone_primeCounting (by omega)))
  have h4 : 146 ≤ Nat.primeCounting 839 := pi_ge_step_q8m4 (p := 839) (a := 839) (k := 145) (by norm_num) (by omega) (le_trans h3 (Nat.monotone_primeCounting (by omega)))
  have h5 : 147 ≤ Nat.primeCounting 853 := pi_ge_step_q8m4 (p := 853) (a := 853) (k := 146) (by norm_num) (by omega) (le_trans h4 (Nat.monotone_primeCounting (by omega)))
  have h6 : 148 ≤ Nat.primeCounting 857 := pi_ge_step_q8m4 (p := 857) (a := 857) (k := 147) (by norm_num) (by omega) (le_trans h5 (Nat.monotone_primeCounting (by omega)))
  have h7 : 149 ≤ Nat.primeCounting 859 := pi_ge_step_q8m4 (p := 859) (a := 859) (k := 148) (by norm_num) (by omega) (le_trans h6 (Nat.monotone_primeCounting (by omega)))
  have h8 : 150 ≤ Nat.primeCounting 863 := pi_ge_step_q8m4 (p := 863) (a := 863) (k := 149) (by norm_num) (by omega) (le_trans h7 (Nat.monotone_primeCounting (by omega)))
  have h9 : 151 ≤ Nat.primeCounting 877 := pi_ge_step_q8m4 (p := 877) (a := 877) (k := 150) (by norm_num) (by omega) (le_trans h8 (Nat.monotone_primeCounting (by omega)))
  have h10 : 152 ≤ Nat.primeCounting 881 := pi_ge_step_q8m4 (p := 881) (a := 881) (k := 151) (by norm_num) (by omega) (le_trans h9 (Nat.monotone_primeCounting (by omega)))
  have h11 : 153 ≤ Nat.primeCounting 883 := pi_ge_step_q8m4 (p := 883) (a := 883) (k := 152) (by norm_num) (by omega) (le_trans h10 (Nat.monotone_primeCounting (by omega)))
  have h12 : 154 ≤ Nat.primeCounting 887 := pi_ge_step_q8m4 (p := 887) (a := 887) (k := 153) (by norm_num) (by omega) (le_trans h11 (Nat.monotone_primeCounting (by omega)))
  have h13 : 155 ≤ Nat.primeCounting 907 := pi_ge_step_q8m4 (p := 907) (a := 907) (k := 154) (by norm_num) (by omega) (le_trans h12 (Nat.monotone_primeCounting (by omega)))
  have h14 : 156 ≤ Nat.primeCounting 911 := pi_ge_step_q8m4 (p := 911) (a := 911) (k := 155) (by norm_num) (by omega) (le_trans h13 (Nat.monotone_primeCounting (by omega)))
  have h15 : 157 ≤ Nat.primeCounting 919 := pi_ge_step_q8m4 (p := 919) (a := 919) (k := 156) (by norm_num) (by omega) (le_trans h14 (Nat.monotone_primeCounting (by omega)))
  have h16 : 158 ≤ Nat.primeCounting 929 := pi_ge_step_q8m4 (p := 929) (a := 929) (k := 157) (by norm_num) (by omega) (le_trans h15 (Nat.monotone_primeCounting (by omega)))
  have h17 : 159 ≤ Nat.primeCounting 937 := pi_ge_step_q8m4 (p := 937) (a := 937) (k := 158) (by norm_num) (by omega) (le_trans h16 (Nat.monotone_primeCounting (by omega)))
  exact le_trans h17 (Nat.monotone_primeCounting (by omega))

private theorem finite_17_19_q8m4 (n : ℕ) (hnlo : 17 ≤ n) (hnhi : n ≤ 19) :
    (n : ℝ) / Real.log (n : ℝ) < (Nat.primeCounting n : ℝ) :=
  finite_step_q8m4 (a := 17) (b := 19) (k := 4) (K := 7) hnlo hnhi (by norm_num) (by norm_num) (by norm_num) pi_ge_17_q8m4 (by norm_num)

private theorem finite_20_23_q8m4 (n : ℕ) (hnlo : 20 ≤ n) (hnhi : n ≤ 23) :
    (n : ℝ) / Real.log (n : ℝ) < (Nat.primeCounting n : ℝ) :=
  finite_step_q8m4 (a := 20) (b := 23) (k := 4) (K := 8) hnlo hnhi (by norm_num) (by norm_num) (by norm_num) pi_ge_20_q8m4 (by norm_num)

private theorem finite_24_27_q8m4 (n : ℕ) (hnlo : 24 ≤ n) (hnhi : n ≤ 27) :
    (n : ℝ) / Real.log (n : ℝ) < (Nat.primeCounting n : ℝ) :=
  finite_step_q8m4 (a := 24) (b := 27) (k := 4) (K := 9) hnlo hnhi (by norm_num) (by norm_num) (by norm_num) pi_ge_24_q8m4 (by norm_num)

private theorem finite_28_28_q8m4 (n : ℕ) (hnlo : 28 ≤ n) (hnhi : n ≤ 28) :
    (n : ℝ) / Real.log (n : ℝ) < (Nat.primeCounting n : ℝ) :=
  finite_step_q8m4 (a := 28) (b := 28) (k := 4) (K := 9) hnlo hnhi (by norm_num) (by norm_num) (by norm_num) pi_ge_28_q8m4 (by norm_num)

private theorem finite_29_32_q8m4 (n : ℕ) (hnlo : 29 ≤ n) (hnhi : n ≤ 32) :
    (n : ℝ) / Real.log (n : ℝ) < (Nat.primeCounting n : ℝ) :=
  finite_step_q8m4 (a := 29) (b := 32) (k := 4) (K := 10) hnlo hnhi (by norm_num) (by norm_num) (by norm_num) pi_ge_29_q8m4 (by norm_num)

private theorem finite_33_38_q8m4 (n : ℕ) (hnlo : 33 ≤ n) (hnhi : n ≤ 38) :
    (n : ℝ) / Real.log (n : ℝ) < (Nat.primeCounting n : ℝ) :=
  finite_step_q8m4 (a := 33) (b := 38) (k := 5) (K := 11) hnlo hnhi (by norm_num) (by norm_num) (by norm_num) pi_ge_33_q8m4 (by norm_num)

private theorem finite_39_43_q8m4 (n : ℕ) (hnlo : 39 ≤ n) (hnhi : n ≤ 43) :
    (n : ℝ) / Real.log (n : ℝ) < (Nat.primeCounting n : ℝ) :=
  finite_step_q8m4 (a := 39) (b := 43) (k := 5) (K := 12) hnlo hnhi (by norm_num) (by norm_num) (by norm_num) pi_ge_39_q8m4 (by norm_num)

private theorem finite_44_52_q8m4 (n : ℕ) (hnlo : 44 ≤ n) (hnhi : n ≤ 52) :
    (n : ℝ) / Real.log (n : ℝ) < (Nat.primeCounting n : ℝ) :=
  finite_step_q8m4 (a := 44) (b := 52) (k := 5) (K := 14) hnlo hnhi (by norm_num) (by norm_num) (by norm_num) pi_ge_44_q8m4 (by norm_num)

private theorem finite_53_61_q8m4 (n : ℕ) (hnlo : 53 ≤ n) (hnhi : n ≤ 61) :
    (n : ℝ) / Real.log (n : ℝ) < (Nat.primeCounting n : ℝ) :=
  finite_step_q8m4 (a := 53) (b := 61) (k := 5) (K := 16) hnlo hnhi (by norm_num) (by norm_num) (by norm_num) pi_ge_53_q8m4 (by norm_num)

private theorem finite_62_71_q8m4 (n : ℕ) (hnlo : 62 ≤ n) (hnhi : n ≤ 71) :
    (n : ℝ) / Real.log (n : ℝ) < (Nat.primeCounting n : ℝ) :=
  finite_step_q8m4 (a := 62) (b := 71) (k := 5) (K := 18) hnlo hnhi (by norm_num) (by norm_num) (by norm_num) pi_ge_62_q8m4 (by norm_num)

private theorem finite_72_85_q8m4 (n : ℕ) (hnlo : 72 ≤ n) (hnhi : n ≤ 85) :
    (n : ℝ) / Real.log (n : ℝ) < (Nat.primeCounting n : ℝ) :=
  finite_step_q8m4 (a := 72) (b := 85) (k := 6) (K := 20) hnlo hnhi (by norm_num) (by norm_num) (by norm_num) pi_ge_72_q8m4 (by norm_num)

private theorem finite_86_101_q8m4 (n : ℕ) (hnlo : 86 ≤ n) (hnhi : n ≤ 101) :
    (n : ℝ) / Real.log (n : ℝ) < (Nat.primeCounting n : ℝ) :=
  finite_step_q8m4 (a := 86) (b := 101) (k := 6) (K := 23) hnlo hnhi (by norm_num) (by norm_num) (by norm_num) pi_ge_86_q8m4 (by norm_num)

private theorem finite_102_117_q8m4 (n : ℕ) (hnlo : 102 ≤ n) (hnhi : n ≤ 117) :
    (n : ℝ) / Real.log (n : ℝ) < (Nat.primeCounting n : ℝ) :=
  finite_step_q8m4 (a := 102) (b := 117) (k := 6) (K := 26) hnlo hnhi (by norm_num) (by norm_num) (by norm_num) pi_ge_102_q8m4 (by norm_num)

private theorem finite_118_138_q8m4 (n : ℕ) (hnlo : 118 ≤ n) (hnhi : n ≤ 138) :
    (n : ℝ) / Real.log (n : ℝ) < (Nat.primeCounting n : ℝ) :=
  finite_step_q8m4 (a := 118) (b := 138) (k := 6) (K := 30) hnlo hnhi (by norm_num) (by norm_num) (by norm_num) pi_ge_118_q8m4 (by norm_num)

private theorem finite_139_167_q8m4 (n : ℕ) (hnlo : 139 ≤ n) (hnhi : n ≤ 167) :
    (n : ℝ) / Real.log (n : ℝ) < (Nat.primeCounting n : ℝ) :=
  finite_step_q8m4 (a := 139) (b := 167) (k := 7) (K := 34) hnlo hnhi (by norm_num) (by norm_num) (by norm_num) pi_ge_139_q8m4 (by norm_num)

private theorem finite_168_198_q8m4 (n : ℕ) (hnlo : 168 ≤ n) (hnhi : n ≤ 198) :
    (n : ℝ) / Real.log (n : ℝ) < (Nat.primeCounting n : ℝ) :=
  finite_step_q8m4 (a := 168) (b := 198) (k := 7) (K := 39) hnlo hnhi (by norm_num) (by norm_num) (by norm_num) pi_ge_168_q8m4 (by norm_num)

private theorem finite_199_239_q8m4 (n : ℕ) (hnlo : 199 ≤ n) (hnhi : n ≤ 239) :
    (n : ℝ) / Real.log (n : ℝ) < (Nat.primeCounting n : ℝ) :=
  finite_step_q8m4 (a := 199) (b := 239) (k := 7) (K := 46) hnlo hnhi (by norm_num) (by norm_num) (by norm_num) pi_ge_199_q8m4 (by norm_num)

private theorem finite_240_276_q8m4 (n : ℕ) (hnlo : 240 ≤ n) (hnhi : n ≤ 276) :
    (n : ℝ) / Real.log (n : ℝ) < (Nat.primeCounting n : ℝ) :=
  finite_step_q8m4 (a := 240) (b := 276) (k := 7) (K := 52) hnlo hnhi (by norm_num) (by norm_num) (by norm_num) pi_ge_240_q8m4 (by norm_num)

private theorem finite_277_331_q8m4 (n : ℕ) (hnlo : 277 ≤ n) (hnhi : n ≤ 331) :
    (n : ℝ) / Real.log (n : ℝ) < (Nat.primeCounting n : ℝ) :=
  finite_step_q8m4 (a := 277) (b := 331) (k := 8) (K := 59) hnlo hnhi (by norm_num) (by norm_num) (by norm_num) pi_ge_277_q8m4 (by norm_num)

private theorem finite_332_386_q8m4 (n : ℕ) (hnlo : 332 ≤ n) (hnhi : n ≤ 386) :
    (n : ℝ) / Real.log (n : ℝ) < (Nat.primeCounting n : ℝ) :=
  finite_step_q8m4 (a := 332) (b := 386) (k := 8) (K := 67) hnlo hnhi (by norm_num) (by norm_num) (by norm_num) pi_ge_332_q8m4 (by norm_num)

private theorem finite_387_447_q8m4 (n : ℕ) (hnlo : 387 ≤ n) (hnhi : n ≤ 447) :
    (n : ℝ) / Real.log (n : ℝ) < (Nat.primeCounting n : ℝ) :=
  finite_step_q8m4 (a := 387) (b := 447) (k := 8) (K := 76) hnlo hnhi (by norm_num) (by norm_num) (by norm_num) pi_ge_387_q8m4 (by norm_num)

private theorem finite_448_513_q8m4 (n : ℕ) (hnlo : 448 ≤ n) (hnhi : n ≤ 513) :
    (n : ℝ) / Real.log (n : ℝ) < (Nat.primeCounting n : ℝ) :=
  finite_step_q8m4 (a := 448) (b := 513) (k := 8) (K := 86) hnlo hnhi (by norm_num) (by norm_num) (by norm_num) pi_ge_448_q8m4 (by norm_num)

private theorem finite_514_605_q8m4 (n : ℕ) (hnlo : 514 ≤ n) (hnhi : n ≤ 605) :
    (n : ℝ) / Real.log (n : ℝ) < (Nat.primeCounting n : ℝ) :=
  finite_step_q8m4 (a := 514) (b := 605) (k := 9) (K := 97) hnlo hnhi (by norm_num) (by norm_num) (by norm_num) pi_ge_514_q8m4 (by norm_num)

private theorem finite_606_703_q8m4 (n : ℕ) (hnlo : 606 ≤ n) (hnhi : n ≤ 703) :
    (n : ℝ) / Real.log (n : ℝ) < (Nat.primeCounting n : ℝ) :=
  finite_step_q8m4 (a := 606) (b := 703) (k := 9) (K := 110) hnlo hnhi (by norm_num) (by norm_num) (by norm_num) pi_ge_606_q8m4 (by norm_num)

private theorem finite_704_820_q8m4 (n : ℕ) (hnlo : 704 ≤ n) (hnhi : n ≤ 820) :
    (n : ℝ) / Real.log (n : ℝ) < (Nat.primeCounting n : ℝ) :=
  finite_step_q8m4 (a := 704) (b := 820) (k := 9) (K := 126) hnlo hnhi (by norm_num) (by norm_num) (by norm_num) pi_ge_704_q8m4 (by norm_num)

private theorem finite_821_939_q8m4 (n : ℕ) (hnlo : 821 ≤ n) (hnhi : n ≤ 939) :
    (n : ℝ) / Real.log (n : ℝ) < (Nat.primeCounting n : ℝ) :=
  finite_step_q8m4 (a := 821) (b := 939) (k := 9) (K := 142) hnlo hnhi (by norm_num) (by norm_num) (by norm_num) pi_ge_821_q8m4 (by norm_num)

private theorem finite_940_999_q8m4 (n : ℕ) (hnlo : 940 ≤ n) (hnhi : n ≤ 999) :
    (n : ℝ) / Real.log (n : ℝ) < (Nat.primeCounting n : ℝ) :=
  finite_step_q8m4 (a := 940) (b := 999) (k := 9) (K := 159) hnlo hnhi (by norm_num) (by norm_num) (by norm_num) pi_ge_940_q8m4 (by norm_num)


private theorem finite_all_q8m4 (n : ℕ) (hn : 17 ≤ n) (hsmall : n < 1000) :
    (n : ℝ) / Real.log n < (Nat.primeCounting n : ℝ) := by
  by_cases h0 : n ≤ 19
  · exact finite_17_19_q8m4 n (by omega) h0
  ·
    by_cases h1 : n ≤ 23
    · exact finite_20_23_q8m4 n (by omega) h1
    ·
      by_cases h2 : n ≤ 27
      · exact finite_24_27_q8m4 n (by omega) h2
      ·
        by_cases h3 : n ≤ 28
        · exact finite_28_28_q8m4 n (by omega) h3
        ·
          by_cases h4 : n ≤ 32
          · exact finite_29_32_q8m4 n (by omega) h4
          ·
            by_cases h5 : n ≤ 38
            · exact finite_33_38_q8m4 n (by omega) h5
            ·
              by_cases h6 : n ≤ 43
              · exact finite_39_43_q8m4 n (by omega) h6
              ·
                by_cases h7 : n ≤ 52
                · exact finite_44_52_q8m4 n (by omega) h7
                ·
                  by_cases h8 : n ≤ 61
                  · exact finite_53_61_q8m4 n (by omega) h8
                  ·
                    by_cases h9 : n ≤ 71
                    · exact finite_62_71_q8m4 n (by omega) h9
                    ·
                      by_cases h10 : n ≤ 85
                      · exact finite_72_85_q8m4 n (by omega) h10
                      ·
                        by_cases h11 : n ≤ 101
                        · exact finite_86_101_q8m4 n (by omega) h11
                        ·
                          by_cases h12 : n ≤ 117
                          · exact finite_102_117_q8m4 n (by omega) h12
                          ·
                            by_cases h13 : n ≤ 138
                            · exact finite_118_138_q8m4 n (by omega) h13
                            ·
                              by_cases h14 : n ≤ 167
                              · exact finite_139_167_q8m4 n (by omega) h14
                              ·
                                by_cases h15 : n ≤ 198
                                · exact finite_168_198_q8m4 n (by omega) h15
                                ·
                                  by_cases h16 : n ≤ 239
                                  · exact finite_199_239_q8m4 n (by omega) h16
                                  ·
                                    by_cases h17 : n ≤ 276
                                    · exact finite_240_276_q8m4 n (by omega) h17
                                    ·
                                      by_cases h18 : n ≤ 331
                                      · exact finite_277_331_q8m4 n (by omega) h18
                                      ·
                                        by_cases h19 : n ≤ 386
                                        · exact finite_332_386_q8m4 n (by omega) h19
                                        ·
                                          by_cases h20 : n ≤ 447
                                          · exact finite_387_447_q8m4 n (by omega) h20
                                          ·
                                            by_cases h21 : n ≤ 513
                                            · exact finite_448_513_q8m4 n (by omega) h21
                                            ·
                                              by_cases h22 : n ≤ 605
                                              · exact finite_514_605_q8m4 n (by omega) h22
                                              ·
                                                by_cases h23 : n ≤ 703
                                                · exact finite_606_703_q8m4 n (by omega) h23
                                                ·
                                                  by_cases h24 : n ≤ 820
                                                  · exact finite_704_820_q8m4 n (by omega) h24
                                                  ·
                                                    by_cases h25 : n ≤ 939
                                                    · exact finite_821_939_q8m4 n (by omega) h25
                                                    ·
                                                      exact finite_940_999_q8m4 n (by omega) (by omega)

/-- LEAF: the lowest range of the finite base, one inequality for every natural n from 17
through 99. -/
theorem leaf_finite_base_low (n : ℕ) (hn : 17 ≤ n) (hn99 : n ≤ 99) :
    (n : ℝ) / Real.log n < (Nat.primeCounting n : ℝ) := by
  exact finite_all_q8m4 n hn (by omega)

/-- LEAF: the second range of the finite base, one inequality for every natural n from 100
through 299. -/
theorem leaf_finite_base_mid_low (n : ℕ) (hn100 : 100 ≤ n) (hn299 : n ≤ 299) :
    (n : ℝ) / Real.log n < (Nat.primeCounting n : ℝ) := by
  exact finite_all_q8m4 n (by omega) (by omega)

/-- LEAF: the third range of the finite base, one inequality for every natural n from 300
through 599. -/
theorem leaf_finite_base_mid_high (n : ℕ) (hn300 : 300 ≤ n) (hn599 : n ≤ 599) :
    (n : ℝ) / Real.log n < (Nat.primeCounting n : ℝ) := by
  exact finite_all_q8m4 n (by omega) (by omega)

/-- LEAF: the highest range of the finite base, one inequality for every natural n from 600
through 999. -/
theorem leaf_finite_base_high (n : ℕ) (hn600 : 600 ≤ n) (hn999 : n ≤ 999) :
    (n : ℝ) / Real.log n < (Nat.primeCounting n : ℝ) := by
  exact finite_all_q8m4 n (by omega) (by omega)

/-- Assembly of the split: the target statement of `leaf_finite_base` from the four range
leaves above, without the parent. -/
theorem leaf_finite_base_split (n : ℕ) (hn : 17 ≤ n) (hsmall : n < 1000) :
    (n : ℝ) / Real.log n < (Nat.primeCounting n : ℝ) := by
  by_cases h1 : n ≤ 99
  · exact leaf_finite_base_low n hn h1
  · have h100 : 100 ≤ n := by omega
    by_cases h2 : n ≤ 299
    · exact leaf_finite_base_mid_low n h100 h2
    · have h300 : 300 ≤ n := by omega
      by_cases h3 : n ≤ 599
      · exact leaf_finite_base_mid_high n h300 h3
      · have h600 : 600 ≤ n := by omega
        exact leaf_finite_base_high n h600 (by omega)

end LeanLab.ChebyshevExplicit.Novelty1615
