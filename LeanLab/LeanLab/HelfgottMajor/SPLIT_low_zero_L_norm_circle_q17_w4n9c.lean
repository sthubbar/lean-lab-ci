import LeanLab.HelfgottMajor.SPLIT_low_zero_L_norm_circle_helpers_k7q2

/-!
# Helpers for conductor 17 grid and derivative bounds (chat tag w4n9c)
-/

namespace LeanLab.HelfgottMajor.B1129S3_LnormCircle
open Complex Metric Real Set
open MeasureTheory Filter Topology HurwitzZeta
open LeanLab.HelfgottMajor.Feed1122BandZeroFreeAux

variable {q : ℕ} [NeZero q]


lemma sqrt_two_sub_bounds_w4n9c :
    (76536685 / 100000000 : ℝ) ≤ Real.sqrt (2 - Real.sqrt 2) ∧
      Real.sqrt (2 - Real.sqrt 2) ≤ (76536687 / 100000000 : ℝ) := by
  have h2 := sqrt_two_bounds_k7q2
  have h2lt : Real.sqrt 2 ≤ 142 / 100 := by linarith [h2.2]
  have hpos : (0:ℝ) ≤ 2 - Real.sqrt 2 := by linarith [h2lt]
  constructor
  · nlinarith [Real.sqrt_nonneg (2 - Real.sqrt 2), Real.sq_sqrt hpos, h2.2]
  · nlinarith [Real.sqrt_nonneg (2 - Real.sqrt 2), Real.sq_sqrt hpos, h2.1]

lemma root16_error_w4n9c :
    ‖Complex.exp (2 * Real.pi * Complex.I / 16) -
      ((((184775906 : ℚ) / 200000000 : ℚ) : ℂ) +
        (((76536685 : ℚ) / 200000000 : ℚ) : ℂ) * Complex.I)‖ ≤ 1 / 10000000 := by
  have he : (2 * (Real.pi : ℂ) * Complex.I / 16) =
      ((Real.pi / 8 : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  have hroot : Complex.exp (2 * Real.pi * Complex.I / 16) =
      ((Real.sqrt (2 + Real.sqrt 2) / 2 : ℝ) : ℂ) +
        ((Real.sqrt (2 - Real.sqrt 2) / 2 : ℝ) : ℂ) * Complex.I := by
    rw [he, Complex.exp_ofReal_mul_I, Real.cos_pi_div_eight, Real.sin_pi_div_eight]
  rw [hroot]
  refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
  have hre : (((Real.sqrt (2 + Real.sqrt 2) / 2 : ℝ) : ℂ) +
        ((Real.sqrt (2 - Real.sqrt 2) / 2 : ℝ) : ℂ) * Complex.I -
      ((((184775906 : ℚ) / 200000000 : ℚ) : ℂ) +
        (((76536685 : ℚ) / 200000000 : ℚ) : ℂ) * Complex.I)).re =
      Real.sqrt (2 + Real.sqrt 2) / 2 - (184775906 / 200000000 : ℝ) := by
    simp
  have him : (((Real.sqrt (2 + Real.sqrt 2) / 2 : ℝ) : ℂ) +
        ((Real.sqrt (2 - Real.sqrt 2) / 2 : ℝ) : ℂ) * Complex.I -
      ((((184775906 : ℚ) / 200000000 : ℚ) : ℂ) +
        (((76536685 : ℚ) / 200000000 : ℚ) : ℂ) * Complex.I)).im =
      Real.sqrt (2 - Real.sqrt 2) / 2 - (76536685 / 200000000 : ℝ) := by
    simp
  rw [hre, him]
  have hP := sqrt_two_add_bounds_k7q2
  have hM := sqrt_two_sub_bounds_w4n9c
  have hre_le : |Real.sqrt (2 + Real.sqrt 2) / 2 - (184775906 / 200000000 : ℝ)| ≤
      1 / 20000000 := by
    rw [abs_le]; constructor <;> linarith [hP.1, hP.2]
  have him_le : |Real.sqrt (2 - Real.sqrt 2) / 2 - (76536685 / 200000000 : ℝ)| ≤
      1 / 20000000 := by
    rw [abs_le]; constructor <;> linarith [hM.1, hM.2]
  linarith

lemma rpow_neg_le_quarter_17_w4n9c {σ : ℝ} (hσ : 49 / 100 ≤ σ) :
    (17 : ℝ) ^ (-σ) ≤ 1 / 4 := by
  have hbase : (1 : ℝ) ≤ 17 := by norm_num
  have h1 : (17 : ℝ) ^ (-σ) ≤ (17 : ℝ) ^ (-(49 / 100 : ℝ)) :=
    Real.rpow_le_rpow_of_exponent_le hbase (by linarith)
  have h4 : (4 : ℝ) ≤ (17 : ℝ) ^ (49 / 100 : ℝ) := by
    have hpow : ((17 : ℝ) ^ (49 / 100 : ℝ)) ^ (100 : ℕ) = (17 : ℝ) ^ (49 : ℕ) := by
      rw [← Real.rpow_mul_natCast (by norm_num : (0 : ℝ) ≤ 17)]
      norm_num
    have hle : ((4 : ℝ) ^ (100 : ℕ)) ≤ ((17 : ℝ) ^ (49 / 100 : ℝ)) ^ (100 : ℕ) := by
      rw [hpow]; norm_num
    exact (pow_le_pow_iff_left₀ (by norm_num) (Real.rpow_nonneg (by norm_num) _)
      (by norm_num : (100 : ℕ) ≠ 0)).1 hle
  calc (17 : ℝ) ^ (-σ) ≤ (17 : ℝ) ^ (-(49 / 100 : ℝ)) := h1
    _ = ((17 : ℝ) ^ (49 / 100 : ℝ))⁻¹ := by
        rw [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 17)]
    _ ≤ (4 : ℝ)⁻¹ := inv_anti₀ (by norm_num) h4
    _ = 1 / 4 := by norm_num

lemma rpow_neg_le_half_17_w4n9c {σ : ℝ} (hσ : 3 / 10 ≤ σ) :
    (17 : ℝ) ^ (-σ) ≤ 1 / 2 := by
  have hbase : (1 : ℝ) ≤ 17 := by norm_num
  have h1 : (17 : ℝ) ^ (-σ) ≤ (17 : ℝ) ^ (-(3 / 10 : ℝ)) :=
    Real.rpow_le_rpow_of_exponent_le hbase (by linarith)
  have h2 : (2 : ℝ) ≤ (17 : ℝ) ^ (3 / 10 : ℝ) := by
    have hpow : ((17 : ℝ) ^ (3 / 10 : ℝ)) ^ (10 : ℕ) = (17 : ℝ) ^ (3 : ℕ) := by
      rw [← Real.rpow_mul_natCast (by norm_num : (0 : ℝ) ≤ 17)]
      norm_num
    have hle : ((2 : ℝ) ^ (10 : ℕ)) ≤ ((17 : ℝ) ^ (3 / 10 : ℝ)) ^ (10 : ℕ) := by
      rw [hpow]; norm_num
    exact (pow_le_pow_iff_left₀ (by norm_num) (Real.rpow_nonneg (by norm_num) _)
      (by norm_num : (10 : ℕ) ≠ 0)).1 hle
  calc (17 : ℝ) ^ (-σ) ≤ (17 : ℝ) ^ (-(3 / 10 : ℝ)) := h1
    _ = ((17 : ℝ) ^ (3 / 10 : ℝ))⁻¹ := by
        rw [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 17)]
    _ ≤ (2 : ℝ)⁻¹ := inv_anti₀ (by norm_num) h2
    _ = 1 / 2 := by norm_num

lemma rpow_neg_le_one_17_w4n9c {σ : ℝ} (hσ : 0 ≤ σ) :
    (17 : ℝ) ^ (-σ) ≤ 1 := by
  have hbase : (1 : ℝ) ≤ 17 := by norm_num
  calc (17 : ℝ) ^ (-σ) ≤ (17 : ℝ) ^ (0 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le hbase (by linarith)
    _ = 1 := Real.rpow_zero _

lemma rpow_neg_le_three_halves_17_w4n9c {σ : ℝ} (hσ : -1 / 10 ≤ σ) :
    (17 : ℝ) ^ (-σ) ≤ 3 / 2 := by
  have hbase : (1 : ℝ) ≤ 17 := by norm_num
  have h1 : (17 : ℝ) ^ (-σ) ≤ (17 : ℝ) ^ ((1 / 10 : ℝ)) :=
    Real.rpow_le_rpow_of_exponent_le hbase (by linarith)
  have h2 : (17 : ℝ) ^ ((1 / 10 : ℝ)) ≤ 3 / 2 := by
    have hpow : ((17 : ℝ) ^ ((1 / 10 : ℝ))) ^ (10 : ℕ) = (17 : ℝ) ^ (1 : ℕ) := by
      rw [← Real.rpow_mul_natCast (by norm_num : (0 : ℝ) ≤ 17)]
      norm_num
    have hle : (17 : ℝ) ^ (1 : ℕ) ≤ ((3 / 2 : ℝ) ^ (10 : ℕ)) := by norm_num
    have hle' : ((17 : ℝ) ^ ((1 / 10 : ℝ))) ^ (10 : ℕ) ≤ ((3 / 2 : ℝ)) ^ (10 : ℕ) := by
      rw [hpow]; exact hle
    exact (pow_le_pow_iff_left₀ (Real.rpow_nonneg (by norm_num) _) (by norm_num)
      (by norm_num : (10 : ℕ) ≠ 0)).1 hle'
  exact h1.trans h2

lemma rpow_neg_le_21_10_17_w4n9c {σ : ℝ} (hσ : -1 / 4 ≤ σ) :
    (17 : ℝ) ^ (-σ) ≤ 21 / 10 := by
  have hbase : (1 : ℝ) ≤ 17 := by norm_num
  have h1 : (17 : ℝ) ^ (-σ) ≤ (17 : ℝ) ^ (-( -1 / 4 : ℝ)) :=
    Real.rpow_le_rpow_of_exponent_le hbase (by linarith)
  have h2 : ((17 : ℝ) ^ ((1 / 4 : ℝ))) ≤ 21 / 10 := by
    have hpow : ((17 : ℝ) ^ (1 / 4 : ℝ)) ^ (4 : ℕ) = (17 : ℝ) ^ (1 : ℕ) := by
      rw [← Real.rpow_mul_natCast (by norm_num : (0 : ℝ) ≤ 17)]
      norm_num
    have hle : (17 : ℝ) ^ (1 : ℕ) ≤ ((21 / 10 : ℝ) ^ (4 : ℕ)) := by norm_num
    have hle' : ((17 : ℝ) ^ (1 / 4 : ℝ)) ^ (4 : ℕ) ≤ ((21 / 10 : ℝ)) ^ (4 : ℕ) := by
      rw [hpow]; exact hle
    exact (pow_le_pow_iff_left₀ (Real.rpow_nonneg (by norm_num) _) (by norm_num)
      (by norm_num : (4 : ℕ) ≠ 0)).1 hle'
  calc (17 : ℝ) ^ (-σ) ≤ (17 : ℝ) ^ (-( -1 / 4 : ℝ)) := h1
    _ = (17 : ℝ) ^ ((1 / 4 : ℝ)) := by congr 1; ring
    _ ≤ 21 / 10 := h2

lemma rpow_neg_le_nine_halves_17_w4n9c {σ : ℝ} (hσ : -53 / 100 ≤ σ) :
    (17 : ℝ) ^ (-σ) ≤ 9 / 2 := by
  have hbase : (1 : ℝ) ≤ 17 := by norm_num
  have h1 : (17 : ℝ) ^ (-σ) ≤ (17 : ℝ) ^ (-( -53 / 100 : ℝ)) :=
    Real.rpow_le_rpow_of_exponent_le hbase (by linarith)
  have h2 : ((17 : ℝ) ^ (53 / 100 : ℝ)) ≤ 9 / 2 := by
    have hpow : ((17 : ℝ) ^ (53 / 100 : ℝ)) ^ (100 : ℕ) = (17 : ℝ) ^ (53 : ℕ) := by
      rw [← Real.rpow_mul_natCast (by norm_num : (0 : ℝ) ≤ 17)]
      norm_num
    have hle : (17 : ℝ) ^ (53 : ℕ) ≤ ((9 / 2 : ℝ)) ^ (100 : ℕ) := by norm_num
    have hle' : ((17 : ℝ) ^ (53 / 100 : ℝ)) ^ (100 : ℕ) ≤ ((9 / 2 : ℝ)) ^ (100 : ℕ) := by
      rw [hpow]; exact hle
    exact (pow_le_pow_iff_left₀ (Real.rpow_nonneg (by norm_num) _) (by norm_num)
      (by norm_num : (100 : ℕ) ≠ 0)).1 hle'
  calc (17 : ℝ) ^ (-σ) ≤ (17 : ℝ) ^ (-( -53 / 100 : ℝ)) := h1
    _ = (17 : ℝ) ^ ((53 / 100 : ℝ)) := by congr 1; ring
    _ ≤ 9 / 2 := h2

lemma rpow_16_53_100_le_five_w4n9c : (16 : ℝ) ^ (53 / 100 : ℝ) ≤ 5 := by
  have hpow : ((16 : ℝ) ^ (53 / 100 : ℝ)) ^ (100 : ℕ) = (16 : ℝ) ^ (53 : ℕ) := by
    rw [← Real.rpow_mul_natCast (by norm_num : (0 : ℝ) ≤ 16)]
    norm_num
  have hle : ((16 : ℝ) ^ (53 / 100 : ℝ)) ^ (100 : ℕ) ≤ (5 : ℝ) ^ (100 : ℕ) := by
    rw [hpow]; norm_num
  exact (pow_le_pow_iff_left₀ (Real.rpow_nonneg (by norm_num) _) (by norm_num)
    (by norm_num : (100 : ℕ) ≠ 0)).1 hle

lemma rpow_33_53_100_le_seven_w4n9c : (33 : ℝ) ^ (53 / 100 : ℝ) ≤ 7 := by
  have hpow : ((33 : ℝ) ^ (53 / 100 : ℝ)) ^ (100 : ℕ) = (33 : ℝ) ^ (53 : ℕ) := by
    rw [← Real.rpow_mul_natCast (by norm_num : (0 : ℝ) ≤ 33)]
    norm_num
  have hle : ((33 : ℝ) ^ (53 / 100 : ℝ)) ^ (100 : ℕ) ≤ (7 : ℝ) ^ (100 : ℕ) := by
    rw [hpow]; norm_num
  exact (pow_le_pow_iff_left₀ (Real.rpow_nonneg (by norm_num) _) (by norm_num)
    (by norm_num : (100 : ℕ) ≠ 0)).1 hle

lemma em4_single_int17_w4n9c {a : ℕ} (ha1 : 1 ≤ a) (ha12 : a ≤ 16)
    {s : ℂ} (hs : -3 < s.re) (h1 : s ≠ 1) :
    (17 : ℂ) ^ (-s) * hurwitzZeta ((((a : ℝ) / 17 : ℝ)) : UnitAddCircle) s =
      ((a : ℂ) ^ (-s) +
        (((17 + a : ℕ) : ℂ)) ^ (-s) *
          ((((17 + a : ℕ) : ℂ) / 17) * (s - 1)⁻¹ + 1 / 2 +
            (17 : ℂ) * s / (12 * (((17 + a : ℕ) : ℂ))) -
            (4913 : ℂ) * s * (s + 1) * (s + 2) / (720 * (((17 + a : ℕ) : ℂ)) ^ 3))) -
      s * (s + 1) * (s + 2) * (s + 3) / 24 *
        ((17 : ℂ) ^ (-s) * ∫ u in Ioi (1 + (a : ℝ) / 17),
          ((((Int.fract (u - (a : ℝ) / 17)) ^ 4 - 2 * (Int.fract (u - (a : ℝ) / 17)) ^ 3 +
            (Int.fract (u - (a : ℝ) / 17)) ^ 2 - 1 / 30 : ℝ) : ℂ) * (u : ℂ) ^ (-s - 4))) := by
  have hα0 : 0 < (a : ℝ) / 17 := by positivity
  have hα1 : (a : ℝ) / 17 ≤ 1 := by
    rw [div_le_one (by norm_num)]
    have h : (a : ℝ) ≤ 16 := by exact_mod_cast ha12
    linarith
  have hEM := hurwitzZeta_EM4_eq_k7q2 (α := (a : ℝ) / 17) hα0 hα1 hs h1 1
  simp only [Finset.range_one, Finset.sum_singleton, Nat.cast_zero, zero_add,
    Nat.cast_one, Complex.ofReal_one] at hEM
  rw [hEM]
  set M : ℕ := 17 + a with hMdef
  have hMpos : 0 < M := by omega
  have h13C : (17 : ℂ) ≠ 0 := by norm_num
  have hMC : ((M : ℕ) : ℂ) ≠ 0 := by exact_mod_cast hMpos.ne'
  have hbase : (1 : ℂ) + ((((a : ℝ) / 17 : ℝ)) : ℂ) = ((M : ℕ) : ℂ) / 17 := by
    rw [hMdef]; push_cast; field_simp
  have haC : ((((a : ℝ) / 17 : ℝ)) : ℂ) = ((a : ℕ) : ℂ) / 17 := by
    push_cast; ring
  have hratio1 : (17 : ℂ) ^ (-s) / (17 : ℂ) ^ (1 - s) = 1 / 17 := by
    rw [← Complex.cpow_sub _ _ h13C]
    have he : -s - (1 - s) = (-1 : ℂ) := by push_cast; ring
    rw [he, Complex.cpow_neg_one]
    ring
  have hratio2 : (17 : ℂ) ^ (-s) / (17 : ℂ) ^ (-s - 1) = 17 := by
    rw [← Complex.cpow_sub _ _ h13C]
    have he : -s - (-s - 1) = (1 : ℂ) := by ring
    rw [he, Complex.cpow_one]
  have hratio3 : (17 : ℂ) ^ (-s) / (17 : ℂ) ^ (-s - 3) = 4913 := by
    rw [← Complex.cpow_sub _ _ h13C]
    have he : -s - (-s - 3) = (3 : ℂ) := by ring
    rw [he, Complex.cpow_ofNat]
    norm_num
  have hM1 : ((M : ℕ) : ℂ) ^ (-s - 1) = ((M : ℕ) : ℂ) ^ (-s) / ((M : ℕ) : ℂ) := by
    simpa only [Nat.cast_ofNat] using
      LeanLab.HelfgottMajor.Feed1122BandZeroFreeAux.cpow_neg_sub_one_nat_z4q7 M hMpos s
  have hM3 : ((M : ℕ) : ℂ) ^ (-s - 3) = ((M : ℕ) : ℂ) ^ (-s) / ((M : ℕ) : ℂ) ^ 3 := by
    rw [show (-s - 3 : ℂ) = (-s) - 3 by ring, Complex.cpow_sub _ _ hMC, Complex.cpow_ofNat]
  have hA : (17 : ℂ) ^ (-s) * ((((a : ℝ) / 17 : ℝ)) : ℂ) ^ (-s) = ((a : ℕ) : ℂ) ^ (-s) := by
    rw [haC]
    have h := LeanLab.HelfgottMajor.Feed1122BandZeroFreeAux.cpow_mul_div_base_nat_z4q7 17 a
      (by norm_num) (by omega) s
    simpa only [Nat.cast_ofNat] using h
  have hB : (17 : ℂ) ^ (-s) * ((((1 : ℂ) + ((((a : ℝ) / 17 : ℝ)) : ℂ)) ^ (1 - s)) / (s - 1)) =
      ((M : ℕ) : ℂ) ^ (-s) * ((((M : ℕ) : ℂ) / 17) * (s - 1)⁻¹) := by
    rw [hbase]
    have hdiv := LeanLab.HelfgottMajor.Feed1122BandZeroFreeAux.cpow_div_nat_z4q7 17 M
      (by norm_num) hMpos (1 - s)
    have hdiv' : ((((M : ℕ) : ℂ) / 17) ^ (1 - s)) = ((M : ℕ) : ℂ) ^ (1 - s) / (17 : ℂ) ^ (1 - s) := by
      simpa only [Nat.cast_ofNat] using hdiv
    have h1s := LeanLab.HelfgottMajor.Feed1122BandZeroFreeAux.cpow_one_sub_nat_z4q7 M hMpos s
    calc
      (17 : ℂ) ^ (-s) * (((((M : ℕ) : ℂ) / 17) ^ (1 - s)) / (s - 1))
          = ((17 : ℂ) ^ (-s) / (17 : ℂ) ^ (1 - s)) * ((M : ℕ) : ℂ) ^ (1 - s) / (s - 1) := by
            rw [hdiv']; ring
      _ = (1 / 17) * (((M : ℕ) : ℂ) * ((M : ℕ) : ℂ) ^ (-s)) / (s - 1) := by
            rw [hratio1, h1s]
      _ = ((M : ℕ) : ℂ) ^ (-s) * ((((M : ℕ) : ℂ) / 17) * (s - 1)⁻¹) := by
            field_simp [hMC]
  have hC : (17 : ℂ) ^ (-s) * ((((1 : ℂ) + ((((a : ℝ) / 17 : ℝ)) : ℂ)) ^ (-s)) / 2) =
      ((M : ℕ) : ℂ) ^ (-s) / 2 := by
    rw [hbase]
    have h := LeanLab.HelfgottMajor.Feed1122BandZeroFreeAux.cpow_mul_div_base_nat_z4q7 17 M
      (by norm_num) hMpos s
    have h' : (17 : ℂ) ^ (-s) * ((((M : ℕ) : ℂ) / 17) ^ (-s)) = ((M : ℕ) : ℂ) ^ (-s) := by
      simpa only [Nat.cast_ofNat] using h
    calc
      (17 : ℂ) ^ (-s) * (((((M : ℕ) : ℂ) / 17) ^ (-s)) / 2)
          = ((17 : ℂ) ^ (-s) * ((((M : ℕ) : ℂ) / 17) ^ (-s))) / 2 := by ring
      _ = ((M : ℕ) : ℂ) ^ (-s) / 2 := by rw [h']
  have hD : (17 : ℂ) ^ (-s) * (s * ((((1 : ℂ) + ((((a : ℝ) / 17 : ℝ)) : ℂ)) ^ (-s - 1)) / 12)) =
      ((M : ℕ) : ℂ) ^ (-s) * ((17 : ℂ) * s / (12 * ((M : ℕ) : ℂ))) := by
    rw [hbase]
    have hdiv := LeanLab.HelfgottMajor.Feed1122BandZeroFreeAux.cpow_div_nat_z4q7 17 M
      (by norm_num) hMpos (-s - 1)
    have hdiv' : ((((M : ℕ) : ℂ) / 17) ^ (-s - 1)) = ((M : ℕ) : ℂ) ^ (-s - 1) / (17 : ℂ) ^ (-s - 1) := by
      simpa only [Nat.cast_ofNat] using hdiv
    calc
      (17 : ℂ) ^ (-s) * (s * (((((M : ℕ) : ℂ) / 17) ^ (-s - 1)) / 12))
          = (s / 12) * (((17 : ℂ) ^ (-s) / (17 : ℂ) ^ (-s - 1)) * ((M : ℕ) : ℂ) ^ (-s - 1)) := by
            rw [hdiv']; ring
      _ = (s / 12) * (17 * (((M : ℕ) : ℂ) ^ (-s) / ((M : ℕ) : ℂ))) := by
            rw [hratio2, hM1]
      _ = ((M : ℕ) : ℂ) ^ (-s) * ((17 : ℂ) * s / (12 * ((M : ℕ) : ℂ))) := by
            field_simp [hMC]
  have hE : (17 : ℂ) ^ (-s) *
      (s * (s + 1) * (s + 2) / 720 * ((((1 : ℂ) + ((((a : ℝ) / 17 : ℝ)) : ℂ)) ^ (-s - 3)))) =
      ((M : ℕ) : ℂ) ^ (-s) * ((4913 : ℂ) * s * (s + 1) * (s + 2) / (720 * ((M : ℕ) : ℂ) ^ 3)) := by
    rw [hbase]
    have hdiv := LeanLab.HelfgottMajor.Feed1122BandZeroFreeAux.cpow_div_nat_z4q7 17 M
      (by norm_num) hMpos (-s - 3)
    have hdiv' : ((((M : ℕ) : ℂ) / 17) ^ (-s - 3)) = ((M : ℕ) : ℂ) ^ (-s - 3) / (17 : ℂ) ^ (-s - 3) := by
      simpa only [Nat.cast_ofNat] using hdiv
    calc
      (17 : ℂ) ^ (-s) * (s * (s + 1) * (s + 2) / 720 * (((((M : ℕ) : ℂ) / 17) ^ (-s - 3))))
          = (s * (s + 1) * (s + 2) / 720) *
              (((17 : ℂ) ^ (-s) / (17 : ℂ) ^ (-s - 3)) * ((M : ℕ) : ℂ) ^ (-s - 3)) := by
            rw [hdiv']; ring
      _ = (s * (s + 1) * (s + 2) / 720) * (4913 * (((M : ℕ) : ℂ) ^ (-s) / ((M : ℕ) : ℂ) ^ 3)) := by
            rw [hratio3, hM3]
      _ = ((M : ℕ) : ℂ) ^ (-s) * ((4913 : ℂ) * s * (s + 1) * (s + 2) / (720 * ((M : ℕ) : ℂ) ^ 3)) := by
            field_simp [hMC]
  have hI : (17 : ℂ) ^ (-s) *
      ∫ u in Ioi (1 + (a : ℝ) / 17),
        ((((Int.fract (u - (a : ℝ) / 17)) ^ 4 - 2 * (Int.fract (u - (a : ℝ) / 17)) ^ 3 +
          (Int.fract (u - (a : ℝ) / 17)) ^ 2 - 1 / 30 : ℝ) : ℂ) * (u : ℂ) ^ (-s - 4)) =
      (17 : ℂ) ^ (-s) *
      ∫ u in Ioi (1 + (a : ℝ) / 17),
        ((((Int.fract (u - (a : ℝ) / 17)) ^ 4 - 2 * (Int.fract (u - (a : ℝ) / 17)) ^ 3 +
          (Int.fract (u - (a : ℝ) / 17)) ^ 2 - 1 / 30 : ℝ) : ℂ) * (u : ℂ) ^ (-s - 4)) := rfl
  have hconv : (17 : ℂ) ^ (-s) *
      (((((a : ℝ) / 17 : ℝ)) : ℂ) ^ (-s) +
        (((1 : ℂ) + ((((a : ℝ) / 17 : ℝ)) : ℂ)) ^ (1 - s)) / (s - 1) +
        (((1 : ℂ) + ((((a : ℝ) / 17 : ℝ)) : ℂ)) ^ (-s)) / 2 +
        s * (((1 : ℂ) + ((((a : ℝ) / 17 : ℝ)) : ℂ)) ^ (-s - 1)) / 12 -
        s * (s + 1) * (s + 2) / 720 *
          (((1 : ℂ) + ((((a : ℝ) / 17 : ℝ)) : ℂ)) ^ (-s - 3)) -
        s * (s + 1) * (s + 2) * (s + 3) / 24 *
          ∫ u in Ioi (1 + (a : ℝ) / 17),
            ((((Int.fract (u - (a : ℝ) / 17)) ^ 4 - 2 * (Int.fract (u - (a : ℝ) / 17)) ^ 3 +
              (Int.fract (u - (a : ℝ) / 17)) ^ 2 - 1 / 30 : ℝ) : ℂ) * (u : ℂ) ^ (-s - 4))) =
      ((a : ℂ) ^ (-s) +
        ((M : ℕ) : ℂ) ^ (-s) *
          ((((M : ℕ) : ℂ) / 17) * (s - 1)⁻¹ + 1 / 2 +
            (17 : ℂ) * s / (12 * ((M : ℕ) : ℂ)) -
            (4913 : ℂ) * s * (s + 1) * (s + 2) / (720 * ((M : ℕ) : ℂ) ^ 3))) -
      s * (s + 1) * (s + 2) * (s + 3) / 24 *
        ((17 : ℂ) ^ (-s) * ∫ u in Ioi (1 + (a : ℝ) / 17),
          ((((Int.fract (u - (a : ℝ) / 17)) ^ 4 - 2 * (Int.fract (u - (a : ℝ) / 17)) ^ 3 +
            (Int.fract (u - (a : ℝ) / 17)) ^ 2 - 1 / 30 : ℝ) : ℂ) * (u : ℂ) ^ (-s - 4))) := by
    have hsplit : (17 : ℂ) ^ (-s) *
        (((((a : ℝ) / 17 : ℝ)) : ℂ) ^ (-s) +
          (((1 : ℂ) + ((((a : ℝ) / 17 : ℝ)) : ℂ)) ^ (1 - s)) / (s - 1) +
          (((1 : ℂ) + ((((a : ℝ) / 17 : ℝ)) : ℂ)) ^ (-s)) / 2 +
          s * (((1 : ℂ) + ((((a : ℝ) / 17 : ℝ)) : ℂ)) ^ (-s - 1)) / 12 -
          s * (s + 1) * (s + 2) / 720 *
            (((1 : ℂ) + ((((a : ℝ) / 17 : ℝ)) : ℂ)) ^ (-s - 3)) -
          s * (s + 1) * (s + 2) * (s + 3) / 24 *
            ∫ u in Ioi (1 + (a : ℝ) / 17),
              ((((Int.fract (u - (a : ℝ) / 17)) ^ 4 - 2 * (Int.fract (u - (a : ℝ) / 17)) ^ 3 +
                (Int.fract (u - (a : ℝ) / 17)) ^ 2 - 1 / 30 : ℝ) : ℂ) * (u : ℂ) ^ (-s - 4))) =
        (17 : ℂ) ^ (-s) * (((((a : ℝ) / 17 : ℝ)) : ℂ) ^ (-s)) +
        (17 : ℂ) ^ (-s) * ((((1 : ℂ) + ((((a : ℝ) / 17 : ℝ)) : ℂ)) ^ (1 - s)) / (s - 1)) +
        (17 : ℂ) ^ (-s) * ((((1 : ℂ) + ((((a : ℝ) / 17 : ℝ)) : ℂ)) ^ (-s)) / 2) +
        (17 : ℂ) ^ (-s) * (s * ((((1 : ℂ) + ((((a : ℝ) / 17 : ℝ)) : ℂ)) ^ (-s - 1)) / 12)) -
        (17 : ℂ) ^ (-s) * (s * (s + 1) * (s + 2) / 720 *
          (((1 : ℂ) + ((((a : ℝ) / 17 : ℝ)) : ℂ)) ^ (-s - 3))) -
        (17 : ℂ) ^ (-s) * (s * (s + 1) * (s + 2) * (s + 3) / 24 *
          ∫ u in Ioi (1 + (a : ℝ) / 17),
            ((((Int.fract (u - (a : ℝ) / 17)) ^ 4 - 2 * (Int.fract (u - (a : ℝ) / 17)) ^ 3 +
              (Int.fract (u - (a : ℝ) / 17)) ^ 2 - 1 / 30 : ℝ) : ℂ) * (u : ℂ) ^ (-s - 4))) := by
      ring
    rw [hsplit, hA, hB, hC, hD, hE]
    ring
  exact hconv




lemma em4_integral_norm_le17_w4n9c {a : ℕ} (ha1 : 1 ≤ a) (ha12 : a ≤ 16)
    {s : ℂ} (hs : -3 < s.re) :
    ‖∫ u in Ioi (1 + (a : ℝ) / 17),
      ((((Int.fract (u - (a : ℝ) / 17)) ^ 4 - 2 * (Int.fract (u - (a : ℝ) / 17)) ^ 3 +
        (Int.fract (u - (a : ℝ) / 17)) ^ 2 - 1 / 30 : ℝ) : ℂ) * (u : ℂ) ^ (-s - 4))‖ ≤
    (1 / 30) * (1 + (a : ℝ) / 17) ^ (-s.re - 3) / (s.re + 3) := by
  set α : ℝ := (a : ℝ) / 17 with hαdef
  set c : ℝ := 1 + α with hcdef
  have hα0 : 0 < α := by dsimp [α]; positivity
  have hc : 0 < c := by dsimp [c]; linarith
  have hexp : -s.re - 4 < -1 := by linarith
  set f : ℝ → ℂ := (fun u => ((((Int.fract (u - α)) ^ 4 - 2 * (Int.fract (u - α)) ^ 3 +
      (Int.fract (u - α)) ^ 2 - 1 / 30 : ℝ) : ℂ) * (u : ℂ) ^ (-s - 4))) with hf
  set g : ℝ → ℝ := fun u => (1 / 30) * u ^ (-s.re - 4) with hg
  have hdomInt : IntegrableOn g (Ioi c) :=
    (integrableOn_Ioi_rpow_of_lt hexp hc).const_mul _
  have hval : ∫ u in Ioi c, g u = (1 / 30) * c ^ (-s.re - 3) / (s.re + 3) := by
    rw [hg]; rw [integral_const_mul]
    rw [integral_Ioi_rpow_of_lt hexp hc]
    have e : -s.re - 4 + 1 = -s.re - 3 := by ring
    rw [e]
    have hne : s.re + 3 ≠ 0 := by linarith
    have hne2 : -s.re - 3 ≠ 0 := by linarith
    field_simp [hne, hne2]
    ring
  have hmeasf : AEStronglyMeasurable (fun u : ℝ => ‖f u‖) (volume.restrict (Ioi c)) := by
    have hcontB := b4fract_continuous_k7q2 α
    have hcontOn : ContinuousOn (fun u : ℝ => ‖f u‖) (Ioi c) := by
      intro u hu
      rw [mem_Ioi] at hu
      apply ContinuousAt.continuousWithinAt
      have hu0 : (u : ℝ) ≠ 0 := by linarith
      have hcne : (-s - 4 : ℂ) ≠ 0 := by
        intro hz; have hre := congrArg Complex.re hz; simp at hre; linarith
      have h2 : ContinuousAt (fun u : ℝ => (u : ℂ) ^ (-s - 4)) u :=
        (hasDerivAt_ofReal_cpow_const hu0 hcne).continuousAt
      exact (hcontB.continuousAt.mul h2).norm
    exact hcontOn.aestronglyMeasurable measurableSet_Ioi
  have hle : ∀ᵐ u ∂(volume.restrict (Ioi c)), ‖f u‖ ≤ g u := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    rw [mem_Ioi] at hu
    have hupos : 0 < u := lt_trans hc hu
    have hB := b4fract_norm_le_k7q2 (u - α)
    simp only [hf, hg]
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
      Complex.norm_cpow_eq_rpow_re_of_pos hupos]
    have hpow_nonneg : 0 ≤ u ^ (-s.re - 4) := Real.rpow_nonneg hupos.le _
    have hB' : |(Int.fract (u - α)) ^ 4 - 2 * (Int.fract (u - α)) ^ 3 +
        (Int.fract (u - α)) ^ 2 - 1 / 30| ≤ 1 / 30 := by
      simpa only [Complex.norm_real, Real.norm_eq_abs] using hB
    exact mul_le_mul_of_nonneg_right hB' hpow_nonneg
  have hint : IntegrableOn (fun u : ℝ => ‖f u‖) (Ioi c) := by
    refine hdomInt.mono' hmeasf ?_
    filter_upwards [hle] with u hu
    rwa [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg (f u))]
  have hmain : ‖∫ u in Ioi c, f u‖ ≤ ∫ u in Ioi c, g u :=
    (MeasureTheory.norm_integral_le_integral_norm f).trans (integral_mono_ae hint hdomInt hle)
  simpa only [hcdef, hαdef] using hmain.trans (le_of_eq hval)


lemma EM4_remainder_norm_le17_w4n9c (χ : DirichletCharacter ℂ 17)
    (hχ17 : χ ((17 : ℕ) : ZMod 17) = 0) {s : ℂ} (hs : -3 < s.re) (h1 : s ≠ 1) :
    ‖s * (s + 1) * (s + 2) * (s + 3) / 24 *
      ((17 : ℂ) ^ (-s) * ∑ a ∈ Finset.Icc 1 16, χ ((a : ℕ) : ZMod 17) *
        ∫ u in Ioi (1 + (a : ℝ) / 17),
          ((((Int.fract (u - (a : ℝ) / 17)) ^ 4 - 2 * (Int.fract (u - (a : ℝ) / 17)) ^ 3 +
            (Int.fract (u - (a : ℝ) / 17)) ^ 2 - 1 / 30 : ℝ) : ℂ) * (u : ℂ) ^ (-s - 4)))‖ ≤
    ‖s‖ * ‖s + 1‖ * ‖s + 2‖ * ‖s + 3‖ / 24 * (17 : ℝ) ^ (-s.re) *
      (16 * ((1 / 30) / (s.re + 3))) := by
  set αsum : ℂ := ∑ a ∈ Finset.Icc 1 16, χ ((a : ℕ) : ZMod 17) *
    ∫ u in Ioi (1 + (a : ℝ) / 17),
      ((((Int.fract (u - (a : ℝ) / 17)) ^ 4 - 2 * (Int.fract (u - (a : ℝ) / 17)) ^ 3 +
        (Int.fract (u - (a : ℝ) / 17)) ^ 2 - 1 / 30 : ℝ) : ℂ) * (u : ℂ) ^ (-s - 4))
  have hsum : ‖αsum‖ ≤ 16 * ((1 / 30) / (s.re + 3)) := by
    refine (norm_sum_le _ _).trans ?_
    calc ∑ a ∈ Finset.Icc 1 16, ‖χ ((a : ℕ) : ZMod 17) *
          ∫ u in Ioi (1 + (a : ℝ) / 17),
            ((((Int.fract (u - (a : ℝ) / 17)) ^ 4 - 2 * (Int.fract (u - (a : ℝ) / 17)) ^ 3 +
              (Int.fract (u - (a : ℝ) / 17)) ^ 2 - 1 / 30 : ℝ) : ℂ) * (u : ℂ) ^ (-s - 4))‖
        ≤ ∑ _a ∈ Finset.Icc 1 16, ((1 / 30) / (s.re + 3)) := by
          refine Finset.sum_le_sum ?_
          intro a ha
          rw [norm_mul]
          have hχn : ‖χ ((a : ℕ) : ZMod 17)‖ ≤ 1 := DirichletCharacter.norm_le_one χ _
          have ha1 : 1 ≤ a := (Finset.mem_Icc.mp ha).1
          have ha12 : a ≤ 16 := (Finset.mem_Icc.mp ha).2
          have hint := em4_integral_norm_le17_w4n9c ha1 ha12 hs
          have hc1 : 1 ≤ 1 + (a : ℝ) / 17 := by
            have hnn : (0:ℝ) ≤ (a:ℝ)/17 := by positivity
            linarith
          have hpowle : (1 + (a : ℝ) / 17) ^ (-s.re - 3) ≤ 1 := by
            have hnn : (0:ℝ) ≤ 1 + (a : ℝ) / 17 := by linarith
            have hExpNeg : -s.re - 3 ≤ 0 := by linarith
            -- base ≥1 -> rpow ≤1
            calc (1 + (a : ℝ) / 17) ^ (-s.re - 3) ≤ (1 + (a : ℝ) / 17) ^ (0 : ℝ) :=
                  Real.rpow_le_rpow_of_exponent_le hc1 hExpNeg
              _ = 1 := Real.rpow_zero _
          have h1' : ‖∫ u in Ioi (1 + (a : ℝ) / 17),
              ((((Int.fract (u - (a : ℝ) / 17)) ^ 4 - 2 * (Int.fract (u - (a : ℝ) / 17)) ^ 3 +
                (Int.fract (u - (a : ℝ) / 17)) ^ 2 - 1 / 30 : ℝ) : ℂ) * (u : ℂ) ^ (-s - 4))‖
              ≤ (1 / 30) / (s.re + 3) := by
            have hden : 0 < s.re + 3 := by linarith
            have h := hint
            have h2 : (1 / 30) * (1 + (a : ℝ) / 17) ^ (-s.re - 3) / (s.re + 3)
                ≤ (1 / 30) / (s.re + 3) := by
              rw [div_le_div_iff₀ hden hden]
              nlinarith [hpowle, hden]
            linarith
          calc ‖χ ((a : ℕ) : ZMod 17)‖ * ‖∫ u in Ioi (1 + (a : ℝ) / 17),
              ((((Int.fract (u - (a : ℝ) / 17)) ^ 4 - 2 * (Int.fract (u - (a : ℝ) / 17)) ^ 3 +
                (Int.fract (u - (a : ℝ) / 17)) ^ 2 - 1 / 30 : ℝ) : ℂ) * (u : ℂ) ^ (-s - 4))‖
              ≤ 1 * ((1 / 30) / (s.re + 3)) :=
                mul_le_mul hχn h1' (norm_nonneg _) (by norm_num)
            _ = (1 / 30) / (s.re + 3) := by ring
        _ = ((16 : ℕ) : ℝ) * ((1 / 30) / (s.re + 3)) := by
          rw [Finset.sum_const, Nat.card_Icc]; norm_num
        _ = 16 * ((1 / 30) / (s.re + 3)) := by norm_num
  dsimp only [αsum] at hsum
  have h13norm : ‖(17 : ℂ) ^ (-s)‖ = (17 : ℝ) ^ (-s.re) := by
    have h13eq : (17 : ℂ) = ((17 : ℝ) : ℂ) := by norm_num
    rw [h13eq, Complex.norm_cpow_eq_rpow_re_of_pos (by norm_num : (0:ℝ) < 17)]
    simp
  have hprod_norm : ‖s * (s + 1) * (s + 2) * (s + 3) / 24‖ =
      ‖s‖ * ‖s + 1‖ * ‖s + 2‖ * ‖s + 3‖ / 24 := by
    rw [norm_div, norm_mul, norm_mul, norm_mul]
    norm_num
  have hleft : ‖s * (s + 1) * (s + 2) * (s + 3) / 24 *
        ((17 : ℂ) ^ (-s) * αsum)‖ =
      ‖s‖ * ‖s + 1‖ * ‖s + 2‖ * ‖s + 3‖ / 24 *
        ((17 : ℝ) ^ (-s.re) * ‖αsum‖) := by
    rw [norm_mul, hprod_norm, norm_mul, h13norm]
  rw [hleft]
  have h13pos : 0 ≤ (17 : ℝ) ^ (-s.re) := Real.rpow_nonneg (by norm_num) _
  have hpn : 0 ≤ ‖s‖ * ‖s + 1‖ * ‖s + 2‖ * ‖s + 3‖ / 24 := by positivity
  have h1 := mul_le_mul_of_nonneg_left hsum h13pos
  have h2 := mul_le_mul_of_nonneg_left h1 hpn
  calc ‖s‖ * ‖s + 1‖ * ‖s + 2‖ * ‖s + 3‖ / 24 *
        ((17 : ℝ) ^ (-s.re) * ‖αsum‖)
      ≤ ‖s‖ * ‖s + 1‖ * ‖s + 2‖ * ‖s + 3‖ / 24 *
        ((17 : ℝ) ^ (-s.re) * (16 * ((1 / 30) / (s.re + 3)))) := by
          exact h2
    _ = _ := by ring



lemma LFunction_EM4_decomp17_w4n9c (χ : DirichletCharacter ℂ 17)
    (hχ17 : χ ((17 : ℕ) : ZMod 17) = 0) {s : ℂ} (hs : -3 < s.re) (h1 : s ≠ 1) :
    DirichletCharacter.LFunction χ s =
      (∑ a ∈ Finset.Icc 1 16, χ ((a : ℕ) : ZMod 17) *
        ((a : ℂ) ^ (-s) + (((17 + a : ℕ) : ℂ)) ^ (-s) *
          ((((17 + a : ℕ) : ℂ) / 17) * (s - 1)⁻¹ + 1 / 2 +
            (17 : ℂ) * s / (12 * (((17 + a : ℕ) : ℂ))) -
            (4913 : ℂ) * s * (s + 1) * (s + 2) / (720 * (((17 + a : ℕ) : ℂ)) ^ 3)))) -
      s * (s + 1) * (s + 2) * (s + 3) / 24 *
        ((17 : ℂ) ^ (-s) * ∑ a ∈ Finset.Icc 1 16, χ ((a : ℕ) : ZMod 17) *
          ∫ u in Ioi (1 + (a : ℝ) / 17),
            ((((Int.fract (u - (a : ℝ) / 17)) ^ 4 - 2 * (Int.fract (u - (a : ℝ) / 17)) ^ 3 +
              (Int.fract (u - (a : ℝ) / 17)) ^ 2 - 1 / 30 : ℝ) : ℂ) * (u : ℂ) ^ (-s - 4))) := by
  have hUr := LFunction_eq_sum_Icc_hurwitzZeta_k7q2 χ s
  rw [hUr]
  simp only [Nat.cast_ofNat]
  have hIcc : Finset.Icc 1 17 = insert 17 (Finset.Icc 1 16) := by
    ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  rw [hIcc, Finset.sum_insert (by simp [Finset.mem_Icc])]
  simp only [hχ17, zero_mul, zero_add]
  have hstep : (17 : ℂ) ^ (-s) *
      (∑ a ∈ Finset.Icc 1 16, χ ((a : ℕ) : ZMod 17) *
        hurwitzZeta ((((a : ℝ) / 17 : ℝ)) : UnitAddCircle) s) =
      ∑ a ∈ Finset.Icc 1 16, χ ((a : ℕ) : ZMod 17) *
        ((17 : ℂ) ^ (-s) * hurwitzZeta ((((a : ℝ) / 17 : ℝ)) : UnitAddCircle) s) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl ?_
    intro a ha; ring
  rw [hstep]
  have hsingle : ∀ a ∈ Finset.Icc 1 16,
      χ ((a : ℕ) : ZMod 17) *
        ((17 : ℂ) ^ (-s) * hurwitzZeta ((((a : ℝ) / 17 : ℝ)) : UnitAddCircle) s) =
      χ ((a : ℕ) : ZMod 17) *
        (((a : ℂ) ^ (-s) + (((17 + a : ℕ) : ℂ)) ^ (-s) *
          ((((17 + a : ℕ) : ℂ) / 17) * (s - 1)⁻¹ + 1 / 2 +
            (17 : ℂ) * s / (12 * (((17 + a : ℕ) : ℂ))) -
            (4913 : ℂ) * s * (s + 1) * (s + 2) / (720 * (((17 + a : ℕ) : ℂ)) ^ 3))) -
        s * (s + 1) * (s + 2) * (s + 3) / 24 *
          ((17 : ℂ) ^ (-s) * ∫ u in Ioi (1 + (a : ℝ) / 17),
            ((((Int.fract (u - (a : ℝ) / 17)) ^ 4 - 2 * (Int.fract (u - (a : ℝ) / 17)) ^ 3 +
              (Int.fract (u - (a : ℝ) / 17)) ^ 2 - 1 / 30 : ℝ) : ℂ) * (u : ℂ) ^ (-s - 4)))) := by
    intro a ha
    have ha1 : 1 ≤ a := (Finset.mem_Icc.mp ha).1
    have ha12 : a ≤ 16 := (Finset.mem_Icc.mp ha).2
    rw [em4_single_int17_w4n9c ha1 ha12 hs h1]
  calc ∑ a ∈ Finset.Icc 1 16, χ ((a : ℕ) : ZMod 17) *
        ((17 : ℂ) ^ (-s) * hurwitzZeta ((((a : ℝ) / 17 : ℝ)) : UnitAddCircle) s)
      = ∑ a ∈ Finset.Icc 1 16, χ ((a : ℕ) : ZMod 17) *
          (((a : ℂ) ^ (-s) + (((17 + a : ℕ) : ℂ)) ^ (-s) *
            ((((17 + a : ℕ) : ℂ) / 17) * (s - 1)⁻¹ + 1 / 2 +
              (17 : ℂ) * s / (12 * (((17 + a : ℕ) : ℂ))) -
              (4913 : ℂ) * s * (s + 1) * (s + 2) / (720 * (((17 + a : ℕ) : ℂ)) ^ 3))) -
          s * (s + 1) * (s + 2) * (s + 3) / 24 *
            ((17 : ℂ) ^ (-s) * ∫ u in Ioi (1 + (a : ℝ) / 17),
              ((((Int.fract (u - (a : ℝ) / 17)) ^ 4 - 2 * (Int.fract (u - (a : ℝ) / 17)) ^ 3 +
                (Int.fract (u - (a : ℝ) / 17)) ^ 2 - 1 / 30 : ℝ) : ℂ) * (u : ℂ) ^ (-s - 4)))) :=
        Finset.sum_congr rfl hsingle
    _ = _ := by
        have hsplit : ∀ a ∈ Finset.Icc 1 16,
            χ ((a : ℕ) : ZMod 17) *
              (((a : ℂ) ^ (-s) + (((17 + a : ℕ) : ℂ)) ^ (-s) *
                ((((17 + a : ℕ) : ℂ) / 17) * (s - 1)⁻¹ + 1 / 2 +
                  (17 : ℂ) * s / (12 * (((17 + a : ℕ) : ℂ))) -
                  (4913 : ℂ) * s * (s + 1) * (s + 2) / (720 * (((17 + a : ℕ) : ℂ)) ^ 3))) -
              s * (s + 1) * (s + 2) * (s + 3) / 24 *
                ((17 : ℂ) ^ (-s) * ∫ u in Ioi (1 + (a : ℝ) / 17),
                  ((((Int.fract (u - (a : ℝ) / 17)) ^ 4 - 2 * (Int.fract (u - (a : ℝ) / 17)) ^ 3 +
                    (Int.fract (u - (a : ℝ) / 17)) ^ 2 - 1 / 30 : ℝ) : ℂ) * (u : ℂ) ^ (-s - 4)))) =
            χ ((a : ℕ) : ZMod 17) *
              ((a : ℂ) ^ (-s) + (((17 + a : ℕ) : ℂ)) ^ (-s) *
                ((((17 + a : ℕ) : ℂ) / 17) * (s - 1)⁻¹ + 1 / 2 +
                  (17 : ℂ) * s / (12 * (((17 + a : ℕ) : ℂ))) -
                  (4913 : ℂ) * s * (s + 1) * (s + 2) / (720 * (((17 + a : ℕ) : ℂ)) ^ 3))) -
            (s * (s + 1) * (s + 2) * (s + 3) / 24) *
              (χ ((a : ℕ) : ZMod 17) *
                ((17 : ℂ) ^ (-s) * ∫ u in Ioi (1 + (a : ℝ) / 17),
                  ((((Int.fract (u - (a : ℝ) / 17)) ^ 4 - 2 * (Int.fract (u - (a : ℝ) / 17)) ^ 3 +
                    (Int.fract (u - (a : ℝ) / 17)) ^ 2 - 1 / 30 : ℝ) : ℂ) * (u : ℂ) ^ (-s - 4)))) := by
          intro a ha; ring
        rw [Finset.sum_congr rfl hsplit, Finset.sum_sub_distrib]
        congr 1
        have hfac : ∑ a ∈ Finset.Icc 1 16,
            χ ((a : ℕ) : ZMod 17) *
              ((17 : ℂ) ^ (-s) * ∫ u in Ioi (1 + (a : ℝ) / 17),
                ((((Int.fract (u - (a : ℝ) / 17)) ^ 4 - 2 * (Int.fract (u - (a : ℝ) / 17)) ^ 3 +
                  (Int.fract (u - (a : ℝ) / 17)) ^ 2 - 1 / 30 : ℝ) : ℂ) * (u : ℂ) ^ (-s - 4))) =
            (17 : ℂ) ^ (-s) * ∑ a ∈ Finset.Icc 1 16, χ ((a : ℕ) : ZMod 17) *
              ∫ u in Ioi (1 + (a : ℝ) / 17),
                ((((Int.fract (u - (a : ℝ) / 17)) ^ 4 - 2 * (Int.fract (u - (a : ℝ) / 17)) ^ 3 +
                  (Int.fract (u - (a : ℝ) / 17)) ^ 2 - 1 / 30 : ℝ) : ℂ) * (u : ℂ) ^ (-s - 4)) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl ?_
          intro a ha; ring
        rw [← Finset.mul_sum, hfac]



lemma R_uniform_bounds17_w4n9c (a : ℕ) (ha1 : 1 ≤ a) (ha12 : a ≤ 16)
    (z w : ℂ) (δ d Z : ℝ) (hδ0 : 0 ≤ δ) (hδ01 : δ ≤ 1 / 100) (hd : 0 < d)
    (hδ : ‖z - w‖ ≤ δ) (hdw : d ≤ ‖w - 1‖) (hdz : d ≤ ‖z - 1‖)
    (hZ : ‖w‖ ≤ Z) (hZ0 : 0 ≤ Z) :
    let M : ℕ := 17 + a
    let R : ℂ → ℂ := fun s =>
      (((M : ℕ) : ℂ) / 17) * (s - 1)⁻¹ + 1 / 2 +
        (17 : ℂ) * s / (12 * ((M : ℕ) : ℂ)) -
        (4913 : ℂ) * s * (s + 1) * (s + 2) / (720 * ((M : ℕ) : ℂ) ^ 3)
    ‖R w‖ ≤ ((33 : ℝ) / 17) / d + 1 / 2 + (1 / 12) * Z + Z * (Z + 1) * (Z + 2) / 800 ∧
      ‖R z - R w‖ ≤ δ * (((33 : ℝ) / 17) / d ^ 2 + 1 / 12 +
        (((Z + 1 / 100) ^ 2 + (Z + 1 / 100) * Z + Z ^ 2 +
          3 * ((Z + 1 / 100) + Z) + 2) / 800)) := by
  intro M R
  have hM18 : (18 : ℝ) ≤ (M : ℝ) := by dsimp [M]; exact_mod_cast (show 18 ≤ 17 + a by omega)
  have hM33 : (M : ℝ) ≤ 33 := by dsimp [M]; exact_mod_cast (show 17 + a ≤ 33 by omega)
  have hMpos : (0 : ℝ) < (M : ℝ) := by linarith
  have hMC : ((M : ℕ) : ℂ) ≠ 0 := by exact_mod_cast (show M ≠ 0 by omega)
  set A : ℂ := ((M : ℕ) : ℂ) / 17 with hAdef
  set Bc : ℂ := (17 : ℂ) / (12 * ((M : ℕ) : ℂ)) with hBcdef
  set Cc : ℂ := (4913 : ℂ) / (720 * ((M : ℕ) : ℂ) ^ 3) with hCcdef
  have hA_norm : ‖A‖ ≤ (33 : ℝ) / 17 := by
    rw [hAdef, norm_div]
    have h13 : ‖(17 : ℂ)‖ = 17 := by norm_num
    have hMnorm : ‖((M : ℕ) : ℂ)‖ = (M : ℝ) := by
      rw [show ((M : ℕ) : ℂ) = (((M : ℕ) : ℝ) : ℂ) by push_cast; rfl, Complex.norm_real,
        Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    rw [h13, hMnorm, div_le_div_iff₀ (by norm_num) (by norm_num)]
    nlinarith
  have hB_norm : ‖Bc‖ ≤ (1 : ℝ) / 12 := by
    rw [hBcdef, norm_div, norm_mul]
    have h13 : ‖(17 : ℂ)‖ = 17 := by norm_num
    have h12 : ‖(12 : ℂ)‖ = 12 := by norm_num
    have hMnorm : ‖((M : ℕ) : ℂ)‖ = (M : ℝ) := by
      rw [show ((M : ℕ) : ℂ) = (((M : ℕ) : ℝ) : ℂ) by push_cast; rfl, Complex.norm_real,
        Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    rw [h13, h12, hMnorm]
    have hpos : (0 : ℝ) < 12 * (M : ℝ) := by positivity
    rw [div_le_div_iff₀ hpos (by norm_num)]
    nlinarith
  have hC_norm : ‖Cc‖ ≤ (1 : ℝ) / 800 := by
    rw [hCcdef, norm_div, norm_mul, norm_pow]
    have h2197 : ‖(4913 : ℂ)‖ = 4913 := by norm_num
    have h720 : ‖(720 : ℂ)‖ = 720 := by norm_num
    have hMnorm : ‖((M : ℕ) : ℂ)‖ = (M : ℝ) := by
      rw [show ((M : ℕ) : ℂ) = (((M : ℕ) : ℝ) : ℂ) by push_cast; rfl, Complex.norm_real,
        Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    rw [h2197, h720, hMnorm]
    have hM3 : (18 : ℝ) ^ 3 ≤ (M : ℝ) ^ 3 := pow_le_pow_left₀ (by norm_num) hM18 3
    have hpos : (0 : ℝ) < 720 * (M : ℝ) ^ 3 := by positivity
    rw [div_le_div_iff₀ hpos (by norm_num)]
    norm_num at hM3 ⊢
    nlinarith [pow_nonneg hMpos.le 3]
  -- helper bounds
  have hw1 : 0 < ‖w - 1‖ := lt_of_lt_of_le hd hdw
  have hz1 : 0 < ‖z - 1‖ := lt_of_lt_of_le hd hdz
  have hwinv : ‖(w - 1)⁻¹‖ ≤ 1 / d := by
    rw [norm_inv, one_div]
    exact (inv_le_inv₀ hw1 hd).2 hdw
  have hzinv : ‖(z - 1)⁻¹‖ ≤ 1 / d := by
    rw [norm_inv, one_div]
    exact (inv_le_inv₀ hz1 hd).2 hdz
  have hPw : ‖w * (w + 1) * (w + 2)‖ ≤ Z * (Z + 1) * (Z + 2) := by
    have h0 : ‖w + 1‖ ≤ Z + 1 := by
      calc ‖w + 1‖ ≤ ‖w‖ + ‖(1 : ℂ)‖ := norm_add_le _ _
        _ ≤ Z + 1 := by rw [norm_one]; linarith
    have h2 : ‖w + 2‖ ≤ Z + 2 := by
      calc ‖w + 2‖ ≤ ‖w‖ + ‖(2 : ℂ)‖ := norm_add_le _ _
        _ ≤ Z + 2 := by rw [show ‖(2 : ℂ)‖ = 2 by norm_num]; linarith
    calc ‖w * (w + 1) * (w + 2)‖ = ‖w‖ * ‖w + 1‖ * ‖w + 2‖ := by
          rw [norm_mul, norm_mul]
      _ ≤ Z * (Z + 1) * (Z + 2) := by
          have h1nn : 0 ≤ Z * (Z + 1) := mul_nonneg hZ0 (by linarith)
          have h2nn : 0 ≤ Z + 2 := by linarith
          exact mul_le_mul (mul_le_mul hZ h0 (norm_nonneg _) hZ0) h2 (norm_nonneg _) h1nn
  have hRw : ‖R w‖ ≤ ((33 : ℝ) / 17) / d + 1 / 2 + (1 / 12) * Z + Z * (Z + 1) * (Z + 2) / 800 := by
    have hRwdef : R w = A * (w - 1)⁻¹ + 1 / 2 + Bc * w - Cc * (w * (w + 1) * (w + 2)) := by
      dsimp only [R, A, Bc, Cc]; ring
    rw [hRwdef]
    have h1 : ‖A * (w - 1)⁻¹ + 1 / 2 + Bc * w - Cc * (w * (w + 1) * (w + 2))‖ ≤
        ‖A * (w - 1)⁻¹‖ + ‖(1 / 2 : ℂ)‖ + ‖Bc * w‖ + ‖Cc * (w * (w + 1) * (w + 2))‖ := by
      calc ‖A * (w - 1)⁻¹ + 1 / 2 + Bc * w - Cc * (w * (w + 1) * (w + 2))‖
          ≤ ‖A * (w - 1)⁻¹ + 1 / 2 + Bc * w‖ + ‖Cc * (w * (w + 1) * (w + 2))‖ := norm_sub_le _ _
        _ ≤ (‖A * (w - 1)⁻¹ + 1 / 2‖ + ‖Bc * w‖) + ‖Cc * (w * (w + 1) * (w + 2))‖ := by
            gcongr; exact norm_add_le _ _
        _ ≤ ((‖A * (w - 1)⁻¹‖ + ‖(1 / 2 : ℂ)‖) + ‖Bc * w‖) +
            ‖Cc * (w * (w + 1) * (w + 2))‖ := by
            gcongr; exact norm_add_le _ _
    have hAterm : ‖A * (w - 1)⁻¹‖ ≤ ((33 : ℝ) / 17) / d := by
      rw [norm_mul]
      calc ‖A‖ * ‖(w - 1)⁻¹‖ ≤ ((33 : ℝ) / 17) * (1 / d) :=
            mul_le_mul hA_norm hwinv (norm_nonneg _) (by norm_num : (0:ℝ) ≤ 33/17)
        _ = ((33 : ℝ) / 17) / d := by rw [one_div, div_eq_mul_inv, div_eq_mul_inv]
    have hBterm : ‖Bc * w‖ ≤ (1 / 12) * Z := by
      rw [norm_mul]
      exact mul_le_mul hB_norm hZ (norm_nonneg _) (by norm_num)
    have hCterm : ‖Cc * (w * (w + 1) * (w + 2))‖ ≤ Z * (Z + 1) * (Z + 2) / 800 := by
      rw [norm_mul]
      have h := mul_le_mul hC_norm hPw (norm_nonneg _) (by norm_num : (0:ℝ) ≤ 1/800)
      have heq : (1/800:ℝ) * (Z * (Z + 1) * (Z + 2)) = Z * (Z + 1) * (Z + 2) / 800 := by ring
      rwa [heq] at h
    have hhalf : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by norm_num
    linarith [h1, hAterm, hBterm, hCterm, hhalf]
  have hwz : ‖z‖ ≤ Z + 1 / 100 := by
    calc ‖z‖ ≤ ‖w‖ + ‖z - w‖ := by
          have hs : z = w + (z - w) := by ring
          calc ‖z‖ = ‖w + (z - w)‖ := by rw [← hs]
            _ ≤ ‖w‖ + ‖z - w‖ := norm_add_le _ _
      _ ≤ Z + δ := add_le_add hZ hδ
      _ ≤ Z + 1 / 100 := by linarith
  have hRzw : ‖R z - R w‖ ≤ δ * (((33 : ℝ) / 17) / d ^ 2 + 1 / 12 +
        (((Z + 1 / 100) ^ 2 + (Z + 1 / 100) * Z + Z ^ 2 +
          3 * ((Z + 1 / 100) + Z) + 2) / 800)) := by
    have hRdiff : R z - R w =
        A * ((w - z) * ((z - 1)⁻¹ * (w - 1)⁻¹)) + Bc * (z - w) -
          Cc * ((z - w) * (z ^ 2 + z * w + w ^ 2 + 3 * (z + w) + 2)) := by
      dsimp only [R, A, Bc, Cc]
      have hz1' : z - 1 ≠ 0 := sub_ne_zero.mpr (by intro h; rw [h] at hz1; simp at hz1)
      have hw1' : w - 1 ≠ 0 := sub_ne_zero.mpr (by intro h; rw [h] at hw1; simp at hw1)
      field_simp [hz1', hw1']
      ring
    rw [hRdiff]
    have hinvbound : ‖A * ((w - z) * ((z - 1)⁻¹ * (w - 1)⁻¹))‖ ≤
        ((33 : ℝ) / 17) * (δ * (1 / d) * (1 / d)) := by
      rw [norm_mul, norm_mul, norm_mul]
      have hnorm1 : ‖(w - z)‖ ≤ δ := by rw [norm_sub_rev]; exact hδ
      have hprod : ‖(z - 1)⁻¹‖ * ‖(w - 1)⁻¹‖ ≤ (1 / d) * (1 / d) :=
        mul_le_mul hzinv hwinv (norm_nonneg _) (by positivity)
      calc ‖A‖ * (‖w - z‖ * (‖(z - 1)⁻¹‖ * ‖(w - 1)⁻¹‖))
          ≤ ((33 : ℝ) / 17) * (δ * ((1 / d) * (1 / d))) := by
            have hδnn : 0 ≤ δ := hδ0
            have hprod' : ‖w - z‖ * (‖(z - 1)⁻¹‖ * ‖(w - 1)⁻¹‖) ≤
                δ * ((1 / d) * (1 / d)) := by
              exact mul_le_mul hnorm1 hprod (by positivity) hδ0
            exact mul_le_mul hA_norm hprod' (by positivity) (by norm_num)
        _ = ((33 : ℝ) / 17) * (δ * (1 / d) * (1 / d)) := by ring
    have hBbound : ‖Bc * (z - w)‖ ≤ (1 / 12) * δ := by
      rw [norm_mul]
      exact mul_le_mul hB_norm hδ (norm_nonneg _) (by norm_num)
    have hpoly : ‖z ^ 2 + z * w + w ^ 2 + 3 * (z + w) + 2‖ ≤
        (Z + 1 / 100) ^ 2 + (Z + 1 / 100) * Z + Z ^ 2 +
          3 * ((Z + 1 / 100) + Z) + 2 := by
      have hz2 : ‖z ^ 2‖ ≤ (Z + 1 / 100) ^ 2 := by
        rw [norm_pow]; exact pow_le_pow_left₀ (norm_nonneg _) hwz 2
      have hzw : ‖z * w‖ ≤ (Z + 1 / 100) * Z := by
        rw [norm_mul]; exact mul_le_mul hwz hZ (norm_nonneg _) (by linarith)
      have hw2 : ‖w ^ 2‖ ≤ Z ^ 2 := by
        rw [norm_pow]; exact pow_le_pow_left₀ (norm_nonneg _) hZ 2
      have hsum : ‖z + w‖ ≤ (Z + 1 / 100) + Z := by
        calc ‖z + w‖ ≤ ‖z‖ + ‖w‖ := norm_add_le _ _
          _ ≤ (Z + 1 / 100) + Z := add_le_add hwz hZ
      have h3 : ‖(3 : ℂ) * (z + w)‖ ≤ 3 * ((Z + 1 / 100) + Z) := by
        rw [norm_mul, show ‖(3 : ℂ)‖ = 3 by norm_num]
        exact mul_le_mul_of_nonneg_left hsum (by norm_num)
      have h2 : ‖(2 : ℂ)‖ = 2 := by norm_num
      calc ‖z ^ 2 + z * w + w ^ 2 + 3 * (z + w) + 2‖
          ≤ ‖z ^ 2 + z * w + w ^ 2‖ + ‖(3 : ℂ) * (z + w)‖ + ‖(2 : ℂ)‖ := by
            have h1 := norm_add_le (z ^ 2 + z * w + w ^ 2 + 3 * (z + w)) (2 : ℂ)
            have h0 := norm_add_le (z ^ 2 + z * w + w ^ 2) ((3 : ℂ) * (z + w))
            have h00 := norm_add_le (z ^ 2 + z * w) (w ^ 2)
            have h01 := norm_add_le (z ^ 2) (z * w)
            linarith
        _ ≤ ((Z + 1 / 100) ^ 2 + (Z + 1 / 100) * Z + Z ^ 2) +
            3 * ((Z + 1 / 100) + Z) + 2 := by
            have hsum23 : ‖z ^ 2 + z * w + w ^ 2‖ ≤
                (Z + 1 / 100) ^ 2 + (Z + 1 / 100) * Z + Z ^ 2 := by
              have h00 := norm_add_le (z ^ 2 + z * w) (w ^ 2)
              have h01 := norm_add_le (z ^ 2) (z * w)
              linarith
            rw [h2]; linarith
    have hCbound : ‖Cc * ((z - w) * (z ^ 2 + z * w + w ^ 2 + 3 * (z + w) + 2))‖ ≤
        (1 / 800) * (δ * ((Z + 1 / 100) ^ 2 + (Z + 1 / 100) * Z + Z ^ 2 +
          3 * ((Z + 1 / 100) + Z) + 2)) := by
      rw [norm_mul, norm_mul]
      exact mul_le_mul hC_norm (mul_le_mul hδ hpoly (norm_nonneg _) hδ0)
        (by positivity) (by norm_num)
    have htri : ‖R z - R w‖ ≤
        ‖A * ((w - z) * ((z - 1)⁻¹ * (w - 1)⁻¹))‖ + ‖Bc * (z - w)‖ +
          ‖Cc * ((z - w) * (z ^ 2 + z * w + w ^ 2 + 3 * (z + w) + 2))‖ := by
      -- Rz - Rw = first + second - third
      have hrew : R z - R w =
          A * ((w - z) * ((z - 1)⁻¹ * (w - 1)⁻¹)) + Bc * (z - w) +
            (-(Cc * ((z - w) * (z ^ 2 + z * w + w ^ 2 + 3 * (z + w) + 2)))) := by
        rw [hRdiff]; ring
      rw [hrew]
      have h1 := norm_add_le (A * ((w - z) * ((z - 1)⁻¹ * (w - 1)⁻¹)) + Bc * (z - w))
        (-(Cc * ((z - w) * (z ^ 2 + z * w + w ^ 2 + 3 * (z + w) + 2))))
      have h2 := norm_add_le (A * ((w - z) * ((z - 1)⁻¹ * (w - 1)⁻¹))) (Bc * (z - w))
      have hneg : ‖-(Cc * ((z - w) * (z ^ 2 + z * w + w ^ 2 + 3 * (z + w) + 2)))‖ =
          ‖Cc * ((z - w) * (z ^ 2 + z * w + w ^ 2 + 3 * (z + w) + 2))‖ := norm_neg _
      linarith
    have hcoef : ((33 : ℝ) / 17) * (δ * (1 / d) * (1 / d)) + (1 / 12) * δ +
        (1 / 800) * (δ * ((Z + 1 / 100) ^ 2 + (Z + 1 / 100) * Z + Z ^ 2 +
          3 * ((Z + 1 / 100) + Z) + 2)) =
        δ * (((33 : ℝ) / 17) / d ^ 2 + 1 / 12 +
          (((Z + 1 / 100) ^ 2 + (Z + 1 / 100) * Z + Z ^ 2 +
            3 * ((Z + 1 / 100) + Z) + 2) / 800)) := by
      field_simp
    rw [hRdiff] at htri
    linarith [htri, hinvbound, hBbound, hCbound, hcoef]
  exact ⟨hRw, hRzw⟩


lemma G_diff_sum_bound17_w4n9c (χ : DirichletCharacter ℂ 17)
    (z w : ℂ) (δ d Z Rmax Rdiffc : ℝ) (wtA wtM lA lM : ℕ → ℝ)
    (hδ0 : 0 ≤ δ) (hδ01 : δ ≤ 1 / 100) (hd : 0 < d)
    (hδ : ‖z - w‖ ≤ δ) (hdz : d ≤ ‖z - 1‖) (hdw : d ≤ ‖w - 1‖) (hZ : ‖w‖ ≤ Z)
    (hwtA : ∀ a : ℕ, a ∈ Finset.Icc 1 16 → ‖(a : ℂ) ^ (-w)‖ ≤ wtA a)
    (hlA : ∀ a : ℕ, a ∈ Finset.Icc 1 16 → Real.log (a : ℝ) ≤ lA a)
    (hlA0 : ∀ a : ℕ, a ∈ Finset.Icc 1 16 → 0 ≤ lA a)
    (hlA3 : ∀ a : ℕ, a ∈ Finset.Icc 1 16 → lA a ≤ 3)
    (hwtM : ∀ a : ℕ, a ∈ Finset.Icc 1 16 → ‖(((17 + a : ℕ) : ℂ)) ^ (-w)‖ ≤ wtM a)
    (hlM : ∀ a : ℕ, a ∈ Finset.Icc 1 16 → Real.log ((17 + a : ℕ) : ℝ) ≤ lM a)
    (hlM0 : ∀ a : ℕ, a ∈ Finset.Icc 1 16 → 0 ≤ lM a)
    (hlM4 : ∀ a : ℕ, a ∈ Finset.Icc 1 16 → lM a ≤ 4)
    (hRw : ∀ a ∈ Finset.Icc 1 16,
      ‖((((17 + a : ℕ) : ℂ) / 17) * (w - 1)⁻¹ + 1 / 2 +
        (17 : ℂ) * w / (12 * (((17 + a : ℕ) : ℂ))) -
        (4913 : ℂ) * w * (w + 1) * (w + 2) / (720 * (((17 + a : ℕ) : ℂ)) ^ 3))‖ ≤ Rmax)
    (hRzw : ∀ a ∈ Finset.Icc 1 16,
      ‖(((((17 + a : ℕ) : ℂ) / 17) * (z - 1)⁻¹ + 1 / 2 +
        (17 : ℂ) * z / (12 * (((17 + a : ℕ) : ℂ))) -
        (4913 : ℂ) * z * (z + 1) * (z + 2) / (720 * (((17 + a : ℕ) : ℂ)) ^ 3)) -
      ((((17 + a : ℕ) : ℂ) / 17) * (w - 1)⁻¹ + 1 / 2 +
        (17 : ℂ) * w / (12 * (((17 + a : ℕ) : ℂ))) -
        (4913 : ℂ) * w * (w + 1) * (w + 2) / (720 * (((17 + a : ℕ) : ℂ)) ^ 3)))‖ ≤ δ * Rdiffc)
    (hRmax0 : 0 ≤ Rmax) (hRdiff0 : 0 ≤ Rdiffc) :
    let T : ℕ → ℂ → ℂ := fun a s =>
      (a : ℂ) ^ (-s) + (((17 + a : ℕ) : ℂ)) ^ (-s) *
        (((((17 + a : ℕ) : ℂ) / 17) * (s - 1)⁻¹ + 1 / 2 +
          (17 : ℂ) * s / (12 * (((17 + a : ℕ) : ℂ))) -
          (4913 : ℂ) * s * (s + 1) * (s + 2) / (720 * (((17 + a : ℕ) : ℂ)) ^ 3)))
    ‖∑ a ∈ Finset.Icc 1 16, χ ((a : ℕ) : ZMod 17) * (T a z - T a w)‖ ≤
      ∑ a ∈ Finset.Icc 1 16,
        (wtA a * (δ * lA a * (1 + δ * lA a))
         + (wtM a * (δ * lM a * (1 + δ * lM a))) * (Rmax + δ * Rdiffc)
         + wtM a * (δ * Rdiffc)) := by
  intro T
  have hchi : ∀ a ∈ Finset.Icc 1 16, ‖χ ((a : ℕ) : ZMod 17)‖ ≤ 1 :=
    fun a _ => DirichletCharacter.norm_le_one χ _
  refine (norm_sum_le _ _).trans ?_
  refine Finset.sum_le_sum ?_
  intro a ha
  rw [norm_mul]
  have hha1 : 1 ≤ a := (Finset.mem_Icc.mp ha).1
  have hha12 : a ≤ 16 := (Finset.mem_Icc.mp ha).2
  have hMpos : 1 ≤ 17 + a := by omega
  have hδA : δ * lA a ≤ 1 := by
    have := hlA0 a ha; have := hlA3 a ha
    nlinarith [hδ01]
  have hδM : δ * lM a ≤ 1 := by
    have := hlM0 a ha; have := hlM4 a ha
    nlinarith [hδ01]
  have hsimple' : ‖(a : ℂ) ^ (-z) - (a : ℂ) ^ (-w)‖ ≤
      wtA a * (δ * lA a * (1 + δ * lA a)) :=
    norm_cpow_diff_bounded_k7q2 (b := a) (z := z) (w := w) (W := wtA a)
      hha1 hδ0 (hlA0 a ha) hδ (hlA a ha) hδA ((norm_nonneg _).trans (hwtA a ha)) (hwtA a ha)
  have hpdiff' : ‖(((17 + a : ℕ) : ℂ)) ^ (-z) - (((17 + a : ℕ) : ℂ)) ^ (-w)‖ ≤
      wtM a * (δ * lM a * (1 + δ * lM a)) :=
    norm_cpow_diff_bounded_k7q2 (b := 17 + a) (z := z) (w := w) (W := wtM a)
      hMpos hδ0 (hlM0 a ha) hδ (hlM a ha) hδM ((norm_nonneg _).trans (hwtM a ha)) (hwtM a ha)
  have hRw_a := hRw a ha
  have hRzw_a := hRzw a ha
  -- decompose T a z - T a w
  let M : ℂ := ((17 + a : ℕ) : ℂ)
  let Rz : ℂ := (((17 + a : ℕ) : ℂ) / 17) * (z - 1)⁻¹ + 1 / 2 +
      (17 : ℂ) * z / (12 * (((17 + a : ℕ) : ℂ))) -
      (4913 : ℂ) * z * (z + 1) * (z + 2) / (720 * (((17 + a : ℕ) : ℂ)) ^ 3)
  let Rw : ℂ := (((17 + a : ℕ) : ℂ) / 17) * (w - 1)⁻¹ + 1 / 2 +
      (17 : ℂ) * w / (12 * (((17 + a : ℕ) : ℂ))) -
      (4913 : ℂ) * w * (w + 1) * (w + 2) / (720 * (((17 + a : ℕ) : ℂ)) ^ 3)
  have hTdiff : T a z - T a w =
      ((a : ℂ) ^ (-z) - (a : ℂ) ^ (-w)) +
        (M ^ (-z) - M ^ (-w)) * Rz + M ^ (-w) * (Rz - Rw) := by
    dsimp only [T, M, Rz, Rw]; ring
  rw [hTdiff]
  have hRz : ‖Rz‖ ≤ Rmax + δ * Rdiffc := by
    have h := hRw a ha
    have hsplit : Rz = Rw + (Rz - Rw) := by ring
    rw [hsplit]
    exact (norm_add_le _ _).trans (by
      have hRwz : Rw = ((((17 + a : ℕ) : ℂ) / 17) * (w - 1)⁻¹ + 1 / 2 +
          (17 : ℂ) * w / (12 * (((17 + a : ℕ) : ℂ))) -
          (4913 : ℂ) * w * (w + 1) * (w + 2) / (720 * (((17 + a : ℕ) : ℂ)) ^ 3)) := by
        dsimp only [Rw]
      have hRzw1 : ‖Rz - Rw‖ ≤ δ * Rdiffc := by
        have h := hRzw a ha
        have heq : Rz - Rw = (((((17 + a : ℕ) : ℂ) / 17) * (z - 1)⁻¹ + 1 / 2 +
            (17 : ℂ) * z / (12 * (((17 + a : ℕ) : ℂ))) -
            (4913 : ℂ) * z * (z + 1) * (z + 2) / (720 * (((17 + a : ℕ) : ℂ)) ^ 3)) -
          ((((17 + a : ℕ) : ℂ) / 17) * (w - 1)⁻¹ + 1 / 2 +
            (17 : ℂ) * w / (12 * (((17 + a : ℕ) : ℂ))) -
            (4913 : ℂ) * w * (w + 1) * (w + 2) / (720 * (((17 + a : ℕ) : ℂ)) ^ 3))) := by
          dsimp only [Rz, Rw]
        rw [heq]; exact h
      rw [hRwz]
      linarith [h, hRzw1])
  have htri : ‖((a : ℂ) ^ (-z) - (a : ℂ) ^ (-w)) +
        (M ^ (-z) - M ^ (-w)) * Rz + M ^ (-w) * (Rz - Rw)‖ ≤
      ‖(a : ℂ) ^ (-z) - (a : ℂ) ^ (-w)‖ +
        ‖((M ^ (-z) - M ^ (-w)) * Rz)‖ + ‖M ^ (-w) * (Rz - Rw)‖ := by
    have h1 := norm_add_le
      (((a : ℂ) ^ (-z) - (a : ℂ) ^ (-w)) + (M ^ (-z) - M ^ (-w)) * Rz)
      (M ^ (-w) * (Rz - Rw))
    have h2 := norm_add_le
      ((a : ℂ) ^ (-z) - (a : ℂ) ^ (-w))
      ((M ^ (-z) - M ^ (-w)) * Rz)
    linarith
  have hmult1 : ‖(M ^ (-z) - M ^ (-w)) * Rz‖ ≤
      (wtM a * (δ * lM a * (1 + δ * lM a))) * (Rmax + δ * Rdiffc) := by
    rw [norm_mul]
    have hpd : ‖M ^ (-z) - M ^ (-w)‖ ≤ wtM a * (δ * lM a * (1 + δ * lM a)) := by
      have h := hpdiff'
      have heqM : M ^ (-z) - M ^ (-w) =
          ((((17 + a : ℕ) : ℂ)) ^ (-z) - (((17 + a : ℕ) : ℂ)) ^ (-w)) := by
        dsimp only [M]
      rw [heqM]; exact h
    have hRmax0' : 0 ≤ Rmax + δ * Rdiffc := add_nonneg hRmax0 (mul_nonneg hδ0 hRdiff0)
    have hwt0 : 0 ≤ wtM a * (δ * lM a * (1 + δ * lM a)) := by
      have hwtM0 : 0 ≤ wtM a := (norm_nonneg _).trans (hwtM a ha)
      have hlm0 := hlM0 a ha
      have hδlm0 : 0 ≤ δ * lM a := mul_nonneg hδ0 hlm0
      have h1m : 0 ≤ 1 + δ * lM a := by linarith
      exact mul_nonneg hwtM0 (mul_nonneg hδlm0 h1m)
    exact mul_le_mul hpd hRz (norm_nonneg _) hwt0
  have hmult2 : ‖M ^ (-w) * (Rz - Rw)‖ ≤ wtM a * (δ * Rdiffc) := by
    rw [norm_mul]
    have hwt : ‖M ^ (-w)‖ ≤ wtM a := by
      have h := hwtM a ha
      have heqM : M ^ (-w) = ((((17 + a : ℕ) : ℂ)) ^ (-w)) := by dsimp only [M]
      rw [heqM]; exact h
    have hRzw1 : ‖Rz - Rw‖ ≤ δ * Rdiffc := by
      have h := hRzw a ha
      have heq : Rz - Rw = (((((17 + a : ℕ) : ℂ) / 17) * (z - 1)⁻¹ + 1 / 2 +
          (17 : ℂ) * z / (12 * (((17 + a : ℕ) : ℂ))) -
          (4913 : ℂ) * z * (z + 1) * (z + 2) / (720 * (((17 + a : ℕ) : ℂ)) ^ 3)) -
        ((((17 + a : ℕ) : ℂ) / 17) * (w - 1)⁻¹ + 1 / 2 +
          (17 : ℂ) * w / (12 * (((17 + a : ℕ) : ℂ))) -
          (4913 : ℂ) * w * (w + 1) * (w + 2) / (720 * (((17 + a : ℕ) : ℂ)) ^ 3))) := by
        dsimp only [Rz, Rw]
      rw [heq]; exact h
    exact mul_le_mul hwt hRzw1 (norm_nonneg _) ((norm_nonneg _).trans (hwtM a ha))
  -- use χ norm
  have hbound : ‖(a : ℂ) ^ (-z) - (a : ℂ) ^ (-w) +
        (M ^ (-z) - M ^ (-w)) * Rz + M ^ (-w) * (Rz - Rw)‖ ≤
      wtA a * (δ * lA a * (1 + δ * lA a))
   + (wtM a * (δ * lM a * (1 + δ * lM a))) * (Rmax + δ * Rdiffc)
   + wtM a * (δ * Rdiffc) :=
    htri.trans (by linarith [hsimple', hmult1, hmult2])
  exact (mul_le_mul (hchi a ha) hbound (norm_nonneg _) zero_le_one).trans
    (le_of_eq (by ring))


private lemma hasDerivAt_nat_cpow_sub_w4n9c (m : ℕ) (hm : 0 < m) (c : ℂ) (s : ℂ) :
    HasDerivAt (fun z : ℂ => ((m : ℂ)) ^ (c - z))
      (((m : ℂ)) ^ (c - s) * Complex.log (m : ℂ) * (-1)) s := by
  have hmc : ((m : ℂ)) ≠ 0 := by exact_mod_cast hm.ne'
  have hbase : HasDerivAt (fun z : ℂ => c - z) (-1) s := by
    have h := (hasDerivAt_const s c).sub (hasDerivAt_id s)
    convert h using 1
    · ext z; rfl
    · simp
  exact hbase.const_cpow (c := ((m : ℂ))) (Or.inl hmc)

private lemma hasDerivAt_nat_cpow_neg_w4n9c (m : ℕ) (hm : 0 < m) (s : ℂ) :
    HasDerivAt (fun z : ℂ => ((m : ℂ)) ^ (-z))
      ((Real.log m : ℂ) * (-1) * ((m : ℂ)) ^ (-s)) s := by
  have h := hasDerivAt_nat_cpow_sub_w4n9c m hm 0 s
  have h0 : (0 : ℂ) = -s + s := by ring
  have heq : (fun z : ℂ => ((m : ℂ)) ^ ((0 : ℂ) - z)) =
      (fun z : ℂ => ((m : ℂ)) ^ (-z)) := by
    ext z; congr 1; ring
  rw [← heq]
  have hlog : Complex.log (m : ℂ) = (Real.log m : ℂ) := by
    rw [← Complex.ofReal_natCast m, ← Complex.ofReal_log (Nat.cast_nonneg m)]
  simpa only [hlog, zero_sub, mul_comm, mul_left_comm, mul_assoc] using h

lemma hasDerivAt_Tfun17_w4n9c (a : ℕ) (ha1 : 1 ≤ a) {s : ℂ} (hs1 : s ≠ 1) :
    HasDerivAt (fun t : ℂ =>
      (a : ℂ) ^ (-t) +
        (((17 + a : ℕ) : ℂ)) ^ (-t) *
          ((((17 + a : ℕ) : ℂ)) / 17 * (t - 1)⁻¹ + 1 / 2 +
            17 * t / (12 * (((17 + a : ℕ) : ℂ))) -
            4913 * t * (t + 1) * (t + 2) / (720 * (((17 + a : ℕ) : ℂ)) ^ 3)))
      (-(Real.log a : ℂ) * (a : ℂ) ^ (-s) +
        ((-((Real.log (((17 + a : ℕ) : ℝ) : ℝ) : ℂ) * (((17 + a : ℕ) : ℂ)) ^ (1 - s) * (s - 1) +
            (((17 + a : ℕ) : ℂ)) ^ (1 - s)) / (17 * (s - 1) ^ 2)) -
          ((Real.log (((17 + a : ℕ) : ℝ) : ℝ) : ℂ) * (((17 + a : ℕ) : ℂ)) ^ (-s) / 2) +
          (17 * ((((17 + a : ℕ) : ℂ)) ^ (-s - 1) -
            s * ((Real.log (((17 + a : ℕ) : ℝ) : ℝ) : ℂ) * (((17 + a : ℕ) : ℂ)) ^ (-s - 1))) / 12) -
          (4913 * ((3 * s ^ 2 + 6 * s + 2) * (((17 + a : ℕ) : ℂ)) ^ (-s - 3) -
            s * (s + 1) * (s + 2) * ((Real.log (((17 + a : ℕ) : ℝ) : ℝ) : ℂ) *
              (((17 + a : ℕ) : ℂ)) ^ (-s - 3))) / 720))) s := by
  set M : ℂ := (((17 + a : ℕ) : ℂ)) with hMdef
  have hMnat : 0 < 17 + a := by omega
  have hMpos : M ≠ 0 := by
    rw [hMdef]; exact_mod_cast hMnat.ne'
  have hden : s - 1 ≠ 0 := sub_ne_zero.mpr hs1
  have hs_ne : ((17 + a : ℕ) : ℝ) = (M.re) := by
    rw [hMdef]; simp
  have hMlog : Complex.log M = (Real.log (((17 + a : ℕ) : ℝ) : ℝ) : ℂ) := by
    rw [hMdef, ← Complex.ofReal_natCast, ← Complex.ofReal_log (Nat.cast_nonneg (17 + a))]
  -- term 1
  have h1 : HasDerivAt (fun t : ℂ => (a : ℂ) ^ (-t))
      ((-(Real.log a : ℂ)) * (a : ℂ) ^ (-s)) s := by
    have h := hasDerivAt_nat_cpow_neg_w4n9c a (by omega) s
    convert h using 1
    ring
  -- M^(-t)
  have hMneg : HasDerivAt (fun t : ℂ => M ^ (-t))
      ((-(Real.log (((17 + a : ℕ) : ℝ) : ℝ) : ℂ)) * M ^ (-s)) s := by
    have h := hasDerivAt_nat_cpow_neg_w4n9c (17 + a) hMnat s
    have hlogM : Complex.log (((17 + a : ℕ) : ℝ) : ℂ) =
        (Real.log (((17 + a : ℕ) : ℝ) : ℝ) : ℂ) := by
      rw [Complex.ofReal_log (by exact_mod_cast (show 0 ≤ 17 + a by omega))]
    have h' : HasDerivAt (fun z : ℂ => (((17 + a : ℕ) : ℂ)) ^ (-z))
        (((Real.log (((17 + a : ℕ) : ℝ) : ℝ) : ℂ) * (-1)) *
          (((17 + a : ℕ) : ℂ)) ^ (-s)) s := by
      simpa only [hlogM] using h
    rw [hMdef]
    convert h' using 1
    ring
  -- inverse (t-1)^-1
  have hinv : HasDerivAt (fun t : ℂ => (t - 1)⁻¹) (-((s - 1) ^ 2)⁻¹) s := by
    have h0 : HasDerivAt (fun t : ℂ => t - 1) (1 : ℂ) s :=
      (hasDerivAt_id s).sub_const (1 : ℂ)
    have h := h0.inv hden
    convert h using 1
    ring
  -- polynomial t(t+1)(t+2)
  have hpoly : HasDerivAt (fun t : ℂ => t * (t + 1) * (t + 2))
      (3 * s ^ 2 + 6 * s + 2) s := by
    have hp1 : HasDerivAt (fun t : ℂ => t + 1) (1 : ℂ) s :=
      (hasDerivAt_id s).add_const 1
    have hp2 : HasDerivAt (fun t : ℂ => t + 2) (1 : ℂ) s :=
      (hasDerivAt_id s).add_const 2
    have h := ((hasDerivAt_id s).mul hp1).mul hp2
    convert h using 1
    · funext t; simp only [Pi.mul_apply, id_eq]
    · simp only [Pi.mul_apply, id_eq]; ring
  -- linear term
  have hlin : HasDerivAt (fun t : ℂ => 17 * t / (12 * M)) ((17 : ℂ) / (12 * M)) s := by
    have h' : HasDerivAt (fun t : ℂ => 17 * t) (17 : ℂ) s := by
      simpa using (hasDerivAt_id s).const_mul (17 : ℂ)
    exact h'.div_const (12 * M)
  have hpolyC : HasDerivAt (fun t : ℂ => 4913 * t * (t + 1) * (t + 2) / (720 * M ^ 3))
      (4913 * (3 * s ^ 2 + 6 * s + 2) / (720 * M ^ 3)) s := by
    have h := hpoly.const_mul (4913 : ℂ)
    have h' := h.div_const (720 * M ^ 3)
    have hfun : (fun t : ℂ => 4913 * t * (t + 1) * (t + 2) / (720 * M ^ 3)) =
        (fun x : ℂ => 4913 * (x * (x + 1) * (x + 2)) / (720 * M ^ 3)) := by
      funext t; ring
    rw [hfun]
    convert h' using 1
  have hR : HasDerivAt (fun t : ℂ =>
      (M / 17) * (t - 1)⁻¹ + 1 / 2 + 17 * t / (12 * M) -
        4913 * t * (t + 1) * (t + 2) / (720 * M ^ 3))
      (-(M / 17) * ((s - 1) ^ 2)⁻¹ + (17 : ℂ) / (12 * M) -
        4913 * (3 * s ^ 2 + 6 * s + 2) / (720 * M ^ 3)) s := by
    have hA := hinv.const_mul (M / 17)
    have h := ((hA.add_const (1 / 2)).add hlin).sub hpolyC
    convert h using 1
    ring
  have hprod := hMneg.mul hR
  have hsum := h1.add hprod
  have hfun : (fun t : ℂ =>
      (a : ℂ) ^ (-t) + M ^ (-t) *
        ((M / 17) * (t - 1)⁻¹ + 1 / 2 + 17 * t / (12 * M) -
          4913 * t * (t + 1) * (t + 2) / (720 * M ^ 3))) =
      (fun t : ℂ =>
      (a : ℂ) ^ (-t) +
        (((17 + a : ℕ) : ℂ)) ^ (-t) *
          ((((17 + a : ℕ) : ℂ)) / 17 * (t - 1)⁻¹ + 1 / 2 +
            17 * t / (12 * (((17 + a : ℕ) : ℂ))) -
            4913 * t * (t + 1) * (t + 2) / (720 * (((17 + a : ℕ) : ℂ)) ^ 3))) := by
    ext t; rw [hMdef]
  rw [hfun]
  convert hsum using 1
  rw [hMdef]
  have hMne' : (((17 + a : ℕ) : ℂ)) ≠ 0 := by exact_mod_cast (show 17 + a ≠ 0 by omega)
  have hM1 : (((17 + a : ℕ) : ℂ)) ^ (1 - s) =
      (((17 + a : ℕ) : ℂ)) * (((17 + a : ℕ) : ℂ)) ^ (-s) := by
    simpa only [Nat.cast_ofNat] using cpow_one_sub_nat_z4q7 (17 + a) hMnat s
  have hM_1 : (((17 + a : ℕ) : ℂ)) ^ (-s - 1) =
      (((17 + a : ℕ) : ℂ)) ^ (-s) / (((17 + a : ℕ) : ℂ)) := by
    simpa only [Nat.cast_ofNat] using cpow_neg_sub_one_nat_z4q7 (17 + a) hMnat s
  have hM_3 : (((17 + a : ℕ) : ℂ)) ^ (-s - 3) =
      (((17 + a : ℕ) : ℂ)) ^ (-s) / (((17 + a : ℕ) : ℂ)) ^ 3 := by
    rw [show (-s - 3 : ℂ) = (-s) - 3 by ring, Complex.cpow_sub _ _ hMne', Complex.cpow_ofNat]
  rw [hM1, hM_1, hM_3]
  field_simp [hden, hMne']
  ring

private lemma nat_rpow_neg_le_49_w4n9c (b : ℕ) (hb : 1 ≤ b) {σ : ℝ} (hσ : 49 / 100 ≤ σ)
    (U : ℚ) (hU0 : 0 ≤ U) (hpow : (1 : ℚ) ≤ U ^ 100 * (b : ℚ) ^ 49) :
    ((b : ℝ)) ^ (-σ) ≤ (U : ℝ) := by
  have hbpos : (0 : ℝ) < (b : ℝ) := by exact_mod_cast (show 0 < b by omega)
  have hb1 : (1 : ℝ) ≤ b := by exact_mod_cast hb
  have hU0R : (0 : ℝ) ≤ (U : ℝ) := by exact_mod_cast hU0
  have hpowR : (1 : ℝ) ≤ (U : ℝ) ^ 100 * (b : ℝ) ^ 49 := by exact_mod_cast hpow
  have hstep1 : (b : ℝ) ^ (-σ) ≤ (b : ℝ) ^ (-(49 / 100 : ℝ)) :=
    Real.rpow_le_rpow_of_exponent_le hb1 (by linarith)
  have hXpos : 0 < (b : ℝ) ^ (49 / 100 : ℝ) := Real.rpow_pos_of_pos hbpos _
  have hpowX : ((b : ℝ) ^ (49 / 100 : ℝ)) ^ 100 = (b : ℝ) ^ 49 := by
    rw [← Real.rpow_mul_natCast hbpos.le]
    norm_num
  have hUXpow : (1 : ℝ) ≤ ((U : ℝ) * (b : ℝ) ^ (49 / 100 : ℝ)) ^ 100 := by
    rw [mul_pow, hpowX]
    simpa using hpowR
  have hUX : (1 : ℝ) ≤ (U : ℝ) * (b : ℝ) ^ (49 / 100 : ℝ) := by
    have hle : ((1 : ℝ) ^ (100 : ℕ)) ≤ ((U : ℝ) * (b : ℝ) ^ (49 / 100 : ℝ)) ^ 100 := by
      rw [one_pow]; exact hUXpow
    exact (pow_le_pow_iff_left₀ zero_le_one
      (mul_nonneg hU0R hXpos.le) (by norm_num : (100 : ℕ) ≠ 0)).1 hle
  have hXinv : ((b : ℝ) ^ (49 / 100 : ℝ))⁻¹ ≤ (U : ℝ) :=
    (inv_le_iff_one_le_mul₀ hXpos).2 (by simpa only [mul_comm] using hUX)
  have hneg : (b : ℝ) ^ (-(49 / 100 : ℝ)) = ((b : ℝ) ^ (49 / 100 : ℝ))⁻¹ := by
    rw [Real.rpow_neg hbpos.le]
  exact hstep1.trans (by rwa [hneg])

private lemma nat_rpow_pos_le_51_w4n9c (b : ℕ) (hb : 1 ≤ b)
    (U : ℚ) (hU0 : 0 ≤ U) (hpow : (b : ℚ) ^ 51 ≤ U ^ 100) :
    (b : ℝ) ^ (51 / 100 : ℝ) ≤ (U : ℝ) := by
  have hbpos : (0 : ℝ) < (b : ℝ) := by exact_mod_cast (show 0 < b by omega)
  have hU0R : (0 : ℝ) ≤ (U : ℝ) := by exact_mod_cast hU0
  have hpowR : (b : ℝ) ^ 51 ≤ (U : ℝ) ^ 100 := by exact_mod_cast hpow
  have hbpow : ((b : ℝ) ^ (51 / 100 : ℝ)) ^ 100 = (b : ℝ) ^ 51 := by
    rw [← Real.rpow_mul_natCast hbpos.le]
    norm_num
  have hle : ((b : ℝ) ^ (51 / 100 : ℝ)) ^ 100 ≤ (U : ℝ) ^ 100 := by
    rw [hbpow]; exact hpowR
  exact (pow_le_pow_iff_left₀ (Real.rpow_nonneg hbpos.le _) hU0R
    (by norm_num : (100 : ℕ) ≠ 0)).1 hle

set_option maxHeartbeats 2000000 in
lemma norm_deriv_Gsum_le_w4n9c (w : ℕ → ℂ) (hw : ∀ a : ℕ, ‖w a‖ ≤ 1) {s : ℂ}
    (hs : ‖s - ⟨1 / 2, 39131 / 100000⟩‖ ≤ 1 / 100) :
    ‖deriv (fun t : ℂ =>
      ∑ a ∈ Finset.Icc 1 16, w a *
        ((a : ℂ) ^ (-t) +
        (((17 + a : ℕ) : ℂ)) ^ (-t) *
          ((((17 + a : ℕ) : ℂ)) / 17 * (t - 1)⁻¹ + 1 / 2 +
            17 * t / (12 * (((17 + a : ℕ) : ℂ))) -
            4913 * t * (t + 1) * (t + 2) / (720 * (((17 + a : ℕ) : ℂ)) ^ 3)))) s‖ ≤ 36 := by
  let ltab : ℕ → ℚ := fun n => match n with
      | 1 => ((0 : ℚ) / 131072)
      | 2 => ((90852 : ℚ) / 131072)
      | 3 => ((143997 : ℚ) / 131072)
      | 4 => ((181704 : ℚ) / 131072)
      | 5 => ((210952 : ℚ) / 131072)
      | 6 => ((234849 : ℚ) / 131072)
      | 7 => ((255054 : ℚ) / 131072)
      | 8 => ((272557 : ℚ) / 131072)
      | 9 => ((287995 : ℚ) / 131072)
      | 10 => ((301804 : ℚ) / 131072)
      | 11 => ((314297 : ℚ) / 131072)
      | 12 => ((325702 : ℚ) / 131072)
      | 13 => ((336193 : ℚ) / 131072)
      | 14 => ((345907 : ℚ) / 131072)
      | 15 => ((354950 : ℚ) / 131072)
      | 16 => ((363409 : ℚ) / 131072)
      | 17 => ((371355 : ℚ) / 131072)
      | 18 => ((378847 : ℚ) / 131072)
      | 19 => ((385934 : ℚ) / 131072)
      | 20 => ((392657 : ℚ) / 131072)
      | 21 => ((399052 : ℚ) / 131072)
      | 22 => ((405149 : ℚ) / 131072)
      | 23 => ((410975 : ℚ) / 131072)
      | 24 => ((416554 : ℚ) / 131072)
      | 25 => ((421904 : ℚ) / 131072)
      | 26 => ((427045 : ℚ) / 131072)
      | 27 => ((431992 : ℚ) / 131072)
      | 28 => ((436759 : ℚ) / 131072)
      | 29 => ((441358 : ℚ) / 131072)
      | 30 => ((445802 : ℚ) / 131072)
      | 31 => ((450100 : ℚ) / 131072)
      | 32 => ((454261 : ℚ) / 131072)
      | 33 => ((458294 : ℚ) / 131072)
      | 34 => ((462207 : ℚ) / 131072)
      | 35 => ((466007 : ℚ) / 131072)
      | 36 => ((469699 : ℚ) / 131072)
      | 37 => ((473290 : ℚ) / 131072)
      | 38 => ((476786 : ℚ) / 131072)
      | 39 => ((480190 : ℚ) / 131072)
      | 40 => ((483509 : ℚ) / 131072)
      | 41 => ((486745 : ℚ) / 131072)
      | 42 => ((489904 : ℚ) / 131072)
      | 43 => ((492988 : ℚ) / 131072)
      | 44 => ((496001 : ℚ) / 131072)
      | 45 => ((498947 : ℚ) / 131072)
      | 46 => ((501828 : ℚ) / 131072)
      | 47 => ((504647 : ℚ) / 131072)
      | 48 => ((507406 : ℚ) / 131072)
      | 49 => ((510109 : ℚ) / 131072)
      | 50 => ((512757 : ℚ) / 131072)
      | 51 => ((515352 : ℚ) / 131072)
      | _ => 0
  let lU : ℕ → ℚ := fun n => match n with
      | 1 => (1 / 10000 : ℚ)
      | 2 => (1733 / 2500 : ℚ)
      | 3 => (10987 / 10000 : ℚ)
      | 4 => (1733 / 1250 : ℚ)
      | 5 => (3219 / 2000 : ℚ)
      | 6 => (8959 / 5000 : ℚ)
      | 7 => (973 / 500 : ℚ)
      | 8 => (4159 / 2000 : ℚ)
      | 9 => (21973 / 10000 : ℚ)
      | 10 => (11513 / 5000 : ℚ)
      | 11 => (1199 / 500 : ℚ)
      | 12 => (497 / 200 : ℚ)
      | 13 => (513 / 200 : ℚ)
      | 14 => (26391 / 10000 : ℚ)
      | 15 => (27081 / 10000 : ℚ)
      | 16 => (27727 / 10000 : ℚ)
      | 17 => (28333 / 10000 : ℚ)
      | 18 => (3613 / 1250 : ℚ)
      | 19 => (5889 / 2000 : ℚ)
      | 20 => (14979 / 5000 : ℚ)
      | 21 => (15223 / 5000 : ℚ)
      | 22 => (30911 / 10000 : ℚ)
      | 23 => (7839 / 2500 : ℚ)
      | 24 => (31781 / 10000 : ℚ)
      | 25 => (32189 / 10000 : ℚ)
      | 26 => (16291 / 5000 : ℚ)
      | 27 => (32959 / 10000 : ℚ)
      | 28 => (33323 / 10000 : ℚ)
      | 29 => (16837 / 5000 : ℚ)
      | 30 => (34013 / 10000 : ℚ)
      | 31 => (34341 / 10000 : ℚ)
      | 32 => (17329 / 5000 : ℚ)
      | 33 => (17483 / 5000 : ℚ)
      | _ => 0
  let uNeg : ℕ → ℚ := fun n => match n with
      | 1 => ((1 : ℚ))
      | 2 => (713 / 1000 : ℚ)
      | 3 => (73 / 125 : ℚ)
      | 4 => (507 / 1000 : ℚ)
      | 5 => (91 / 200 : ℚ)
      | 6 => (52 / 125 : ℚ)
      | 7 => (193 / 500 : ℚ)
      | 8 => (361 / 1000 : ℚ)
      | 9 => (341 / 1000 : ℚ)
      | 10 => (81 / 250 : ℚ)
      | 11 => (309 / 1000 : ℚ)
      | 12 => (37 / 125 : ℚ)
      | 13 => (57 / 200 : ℚ)
      | 14 => (11 / 40 : ℚ)
      | 15 => (133 / 500 : ℚ)
      | 16 => (129 / 500 : ℚ)
      | 17 => (1 / 4 : ℚ)
      | 18 => (243 / 1000 : ℚ)
      | 19 => (237 / 1000 : ℚ)
      | 20 => (231 / 1000 : ℚ)
      | 21 => (9 / 40 : ℚ)
      | 22 => (11 / 50 : ℚ)
      | 23 => (27 / 125 : ℚ)
      | 24 => (211 / 1000 : ℚ)
      | 25 => (207 / 1000 : ℚ)
      | 26 => (203 / 1000 : ℚ)
      | 27 => (199 / 1000 : ℚ)
      | 28 => (49 / 250 : ℚ)
      | 29 => (193 / 1000 : ℚ)
      | 30 => (189 / 1000 : ℚ)
      | 31 => (93 / 500 : ℚ)
      | 32 => (23 / 125 : ℚ)
      | 33 => (181 / 1000 : ℚ)
      | _ => 0
  let uPos : ℕ → ℚ := fun n => match n with
      | 1 => ((1 : ℚ))
      | 2 => (57 / 40 : ℚ)
      | 3 => (219 / 125 : ℚ)
      | 4 => (507 / 250 : ℚ)
      | 5 => (2273 / 1000 : ℚ)
      | 6 => (1247 / 500 : ℚ)
      | 7 => (1349 / 500 : ℚ)
      | 8 => (361 / 125 : ℚ)
      | 9 => (3067 / 1000 : ℚ)
      | 10 => (809 / 250 : ℚ)
      | 11 => (1699 / 500 : ℚ)
      | 12 => (444 / 125 : ℚ)
      | 13 => (37 / 10 : ℚ)
      | 14 => (1921 / 500 : ℚ)
      | 15 => (199 / 50 : ℚ)
      | 16 => (4113 / 1000 : ℚ)
      | 17 => (2121 / 500 : ℚ)
      | 18 => (546 / 125 : ℚ)
      | 19 => (449 / 100 : ℚ)
      | 20 => (4609 / 1000 : ℚ)
      | 21 => (189 / 40 : ℚ)
      | 22 => (2419 / 500 : ℚ)
      | 23 => (4949 / 1000 : ℚ)
      | 24 => (2529 / 500 : ℚ)
      | 25 => (1291 / 250 : ℚ)
      | 26 => (1317 / 250 : ℚ)
      | 27 => (5371 / 1000 : ℚ)
      | 28 => (5471 / 1000 : ℚ)
      | 29 => (557 / 100 : ℚ)
      | 30 => (5667 / 1000 : ℚ)
      | 31 => (5763 / 1000 : ℚ)
      | 32 => (5857 / 1000 : ℚ)
      | 33 => (5949 / 1000 : ℚ)
      | _ => 0
  let sqU : ℕ → ℚ := fun a => match a with
      | 1 => (1301 / 1000 : ℚ)
      | 2 => (1331 / 1000 : ℚ)
      | 3 => (34 / 25 : ℚ)
      | 4 => (347 / 250 : ℚ)
      | 5 => (283 / 200 : ℚ)
      | 6 => (36 / 25 : ℚ)
      | 7 => (293 / 200 : ℚ)
      | 8 => (1489 / 1000 : ℚ)
      | 9 => (189 / 125 : ℚ)
      | 10 => (767 / 500 : ℚ)
      | 11 => (311 / 200 : ℚ)
      | 12 => (197 / 125 : ℚ)
      | 13 => (399 / 250 : ℚ)
      | 14 => (323 / 200 : ℚ)
      | 15 => (817 / 500 : ℚ)
      | 16 => (1653 / 1000 : ℚ)
      | _ => 0
  let dB : ℕ → ℚ := fun a => match a with
      | 1 => (12689 / 10000 : ℚ)
      | 2 => (18009 / 10000 : ℚ)
      | 3 => (19857 / 10000 : ℚ)
      | 4 => (10419 / 5000 : ℚ)
      | 5 => (2689 / 1250 : ℚ)
      | 6 => (5507 / 2500 : ℚ)
      | 7 => (2807 / 1250 : ℚ)
      | 8 => (22831 / 10000 : ℚ)
      | 9 => (23189 / 10000 : ℚ)
      | 10 => (941 / 400 : ℚ)
      | 11 => (23851 / 10000 : ℚ)
      | 12 => (967 / 400 : ℚ)
      | 13 => (12241 / 5000 : ℚ)
      | 14 => (24793 / 10000 : ℚ)
      | 15 => (25121 / 10000 : ℚ)
      | 16 => (25433 / 10000 : ℚ)
      | _ => 0
  have hlogtab_gen : ∀ n : ℕ, 2 ≤ n → n ≤ 51 →
      |Real.log n - (ltab n : ℝ)| ≤ 1 / 100000 := by
    intro n hn2 hn51
    have hg := logC_bound_tight_z4q7 n hn2 (by omega)
    let glog : ℚ := ((fun n : ℕ => if n = 1 then ((0:ℚ)/(1)) else if n = 2 then ((34657359:ℚ)/(50000000)) else if n = 3 then ((1098612287:ℚ)/(1000000000)) else if n = 4 then ((34657359:ℚ)/(25000000)) else if n = 5 then ((160943791:ℚ)/(100000000)) else if n = 6 then ((1791759467:ℚ)/(1000000000)) else if n = 7 then ((1945910147:ℚ)/(1000000000)) else if n = 8 then ((103972077:ℚ)/(50000000)) else if n = 9 then ((87888983:ℚ)/(40000000)) else if n = 10 then ((230258509:ℚ)/(100000000)) else if n = 11 then ((239789527:ℚ)/(100000000)) else if n = 12 then ((2484906647:ℚ)/(1000000000)) else if n = 13 then ((512989871:ℚ)/(200000000)) else if n = 14 then ((2639057327:ℚ)/(1000000000)) else if n = 15 then ((1354025099:ℚ)/(500000000)) else if n = 16 then ((34657359:ℚ)/(12500000)) else if n = 17 then ((2833213341:ℚ)/(1000000000)) else if n = 18 then ((578074351:ℚ)/(200000000)) else if n = 19 then ((46006859:ℚ)/(15625000)) else if n = 20 then ((299573227:ℚ)/(100000000)) else if n = 21 then ((1522261217:ℚ)/(500000000)) else if n = 22 then ((61820849:ℚ)/(20000000)) else if n = 23 then ((3135494213:ℚ)/(1000000000)) else if n = 24 then ((3178053827:ℚ)/(1000000000)) else if n = 25 then ((1609437911:ℚ)/(500000000)) else if n = 26 then ((651619307:ℚ)/(200000000)) else if n = 27 then ((3295836863:ℚ)/(1000000000)) else if n = 28 then ((3332204507:ℚ)/(1000000000)) else if n = 29 then ((3367295827:ℚ)/(1000000000)) else if n = 30 then ((1700598689:ℚ)/(500000000)) else if n = 31 then ((3433987201:ℚ)/(1000000000)) else if n = 32 then ((34657359:ℚ)/(10000000)) else if n = 33 then ((1748253779:ℚ)/(500000000)) else if n = 34 then ((3526360521:ℚ)/(1000000000)) else if n = 35 then ((1777674029:ℚ)/(500000000)) else if n = 36 then ((716703787:ℚ)/(200000000)) else if n = 37 then ((3610917909:ℚ)/(1000000000)) else if n = 38 then ((909396539:ℚ)/(250000000)) else if n = 39 then ((1831780821:ℚ)/(500000000)) else if n = 40 then ((73777589:ℚ)/(20000000)) else if n = 41 then ((3713572063:ℚ)/(1000000000)) else if n = 42 then ((1868834807:ℚ)/(500000000)) else if n = 43 then ((235075007:ℚ)/(62500000)) else if n = 44 then ((378418963:ℚ)/(100000000)) else if n = 45 then ((1903331243:ℚ)/(500000000)) else if n = 46 then ((3828641393:ℚ)/(1000000000)) else if n = 47 then ((1925073799:ℚ)/(500000000)) else if n = 48 then ((3871201007:ℚ)/(1000000000)) else if n = 49 then ((1945910147:ℚ)/(500000000)) else if n = 50 then ((1956011501:ℚ)/(500000000)) else if n = 51 then ((3931825629:ℚ)/(1000000000)) else if n = 52 then ((790248743:ℚ)/(200000000)) else if n = 53 then ((397029191:ℚ)/(100000000)) else if n = 54 then ((3988984043:ℚ)/(1000000000)) else if n = 55 then ((4007333181:ℚ)/(1000000000)) else if n = 56 then ((4025351687:ℚ)/(1000000000)) else if n = 57 then ((15793169:ℚ)/(3906250)) else if n = 58 then ((4060443007:ℚ)/(1000000000)) else if n = 59 then ((25484609:ℚ)/(6250000)) else if n = 60 then ((2047172279:ℚ)/(500000000)) else if n = 61 then ((205543693:ℚ)/(50000000)) else if n = 62 then ((4127134381:ℚ)/(1000000000)) else if n = 63 then ((4143134723:ℚ)/(1000000000)) else if n = 64 then ((103972077:ℚ)/(25000000)) else 0)) n
    have hg' : |Real.log n - (glog : ℝ)| ≤ 1 / 10000000 := by simpa only [glog] using hg
    have hclose_q : |glog - ltab n| ≤ (9 / 1000000 : ℚ) := by
      dsimp only [glog, ltab]
      interval_cases n <;> decide +kernel
    have hclose : |(glog : ℝ) - (ltab n : ℝ)| ≤ 9 / 1000000 := by
      have hR : ((|glog - ltab n| : ℚ) : ℝ) ≤ (((9 / 1000000 : ℚ)) : ℝ) := by exact_mod_cast hclose_q
      rw [Rat.cast_abs] at hR
      norm_num at hR
      exact hR
    have hsum := abs_sub_le (Real.log n) (glog : ℝ) (ltab n : ℝ)
    have hstep : |Real.log n - (glog : ℝ)| + |(glog : ℝ) - (ltab n : ℝ)| ≤ 1 / 100000 :=
      (add_le_add hg' hclose).trans (by norm_num)
    exact hsum.trans hstep
  have hlogtab1 : Real.log (1 : ℝ) = 0 := Real.log_one
  have hlabs_q : ∀ n : ℕ, 1 ≤ n → n ≤ 51 → |ltab n| ≤ (4 : ℚ) := by
    intro n h1 h51
    interval_cases n <;> decide +kernel
  have hlabs : ∀ n : ℕ, 1 ≤ n → n ≤ 51 → |(ltab n : ℝ)| ≤ 4 := by
    intro n h1 h51
    have hq := hlabs_q n h1 h51
    have hR : ((|ltab n| : ℚ) : ℝ) ≤ ((4 : ℚ) : ℝ) := by exact_mod_cast hq
    rw [Rat.cast_abs] at hR
    simpa using hR
  have hlpos_q : ∀ n : ℕ, 1 ≤ n → n ≤ 51 → (0 : ℚ) ≤ ltab n := by
    intro n h1 h51
    interval_cases n <;> decide +kernel
  have hlpos : ∀ n : ℕ, 1 ≤ n → n ≤ 51 → 0 ≤ (ltab n : ℝ) := by
    intro n h1 h51
    have hq := hlpos_q n h1 h51
    have hR : ((0 : ℚ) : ℝ) ≤ (ltab n : ℝ) := by exact_mod_cast hq
    simpa using hR
  have hlogtab : ∀ n : ℕ, 1 ≤ n → n ≤ 51 → |Real.log n - (ltab n : ℝ)| ≤ 1 / 100000 := by
    intro n h1 h51
    rcases eq_or_lt_of_le h1 with rfl | h2
    · rw [show ((1 : ℕ) : ℝ) = 1 by norm_num, Real.log_one]; norm_num [ltab]
    · exact hlogtab_gen n (by omega) h51
  have hlU_le : ∀ n : ℕ, 1 ≤ n → n ≤ 33 → Real.log (n : ℝ) ≤ (lU n : ℝ) := by
    intro n hn1 hn33
    rcases eq_or_lt_of_le hn1 with rfl | hn2
    · norm_num [lU]
    · have h := hlogtab n hn1 (by omega)
      have hh := abs_le.mp h
      have hcmp_q : ltab n + 1 / 100000 ≤ lU n := by
        interval_cases n <;> decide +kernel
      have hcmp : (ltab n : ℝ) + 1 / 100000 ≤ (lU n : ℝ) := by
        have hcast : ((ltab n + 1 / 100000 : ℚ) : ℝ) ≤ (lU n : ℝ) := by exact_mod_cast hcmp_q
        push_cast at hcast
        linarith
      linarith
  have htabNeg : ∀ n ∈ Finset.Icc 1 33,
      (0 : ℚ) ≤ uNeg n ∧ (1 : ℚ) ≤ (uNeg n) ^ 100 * (n : ℚ) ^ 49 := by
    intro n hn
    obtain ⟨hn1, hn33⟩ := Finset.mem_Icc.mp hn
    interval_cases n <;> decide +kernel
  have htabPos : ∀ n ∈ Finset.Icc 1 33,
      (0 : ℚ) ≤ uPos n ∧ (n : ℚ) ^ 51 ≤ (uPos n) ^ 100 := by
    intro n hn
    obtain ⟨hn1, hn33⟩ := Finset.mem_Icc.mp hn
    interval_cases n <;> decide +kernel
  have htabSq : ∀ a ∈ Finset.Icc 1 16,
      (0 : ℚ) ≤ sqU a ∧
      (421704 / 1000000 : ℚ) * (lU (17 + a)) ^ 2 - (98 / 100 : ℚ) * lU (17 + a) + 1
        ≤ (sqU a) ^ 2 := by
    intro a ha
    obtain ⟨ha1, ha16⟩ := Finset.mem_Icc.mp ha
    interval_cases a <;> decide +kernel
  have htabdB : (∑ a ∈ Finset.Icc 1 16, dB a) ≤ 36 := by
    decide +kernel
  have hlU_ge : ∀ n ∈ Finset.Icc 18 33, (5 / 2 : ℚ) ≤ lU n := by
    intro n hn
    obtain ⟨hn1, hn33⟩ := Finset.mem_Icc.mp hn
    interval_cases n <;> decide +kernel
  have hnegB : ∀ n : ℕ, 1 ≤ n → n ≤ 33 → ∀ {σ : ℝ}, 49 / 100 ≤ σ →
      (n : ℝ) ^ (-σ) ≤ (uNeg n : ℝ) := by
    intro n hn1 hn33 σ hσ
    have ht := htabNeg n (Finset.mem_Icc.mpr ⟨hn1, hn33⟩)
    exact nat_rpow_neg_le_49_w4n9c n hn1 hσ (uNeg n) ht.1 ht.2
  have hposB : ∀ n : ℕ, 1 ≤ n → n ≤ 33 →
      (n : ℝ) ^ (51 / 100 : ℝ) ≤ (uPos n : ℝ) := by
    intro n hn1 hn33
    have ht := htabPos n (Finset.mem_Icc.mpr ⟨hn1, hn33⟩)
    exact nat_rpow_pos_le_51_w4n9c n hn1 (uPos n) ht.1 ht.2
  -- basic bounds on s
  have hre_abs : |s.re - 1 / 2| ≤ 1 / 100 := by
    have h := Complex.abs_re_le_norm (s - ⟨1 / 2, 39131 / 100000⟩)
    have hre : (s - ⟨1 / 2, 39131 / 100000⟩).re = s.re - 1 / 2 := by simp
    rw [hre] at h
    exact h.trans hs
  have hre_low : (49 / 100 : ℝ) ≤ s.re := by
    have := (abs_le.mp hre_abs).1; linarith
  have hre_high : s.re ≤ 51 / 100 := by
    have := (abs_le.mp hre_abs).2; linarith
  have him_abs : |s.im| ≤ 402 / 1000 := by
    have h := Complex.abs_im_le_norm (s - ⟨1 / 2, 39131 / 100000⟩)
    have him : (s - ⟨1 / 2, 39131 / 100000⟩).im = s.im - 39131 / 100000 := by simp
    rw [him] at h
    have h' : |s.im - 39131 / 100000| ≤ 1 / 100 := h.trans hs
    have htri := abs_add_le (s.im - 39131 / 100000) (39131 / 100000)
    have h2 : |s.im| ≤ |s.im - 39131 / 100000| + |39131 / 100000| := by
      have hh : s.im = (s.im - 39131 / 100000) + 39131 / 100000 := by ring
      calc |s.im| = |(s.im - 39131 / 100000) + 39131 / 100000| := by rw [← hh]
        _ ≤ _ := abs_add_le _ _
    have h3 : |(39131 / 100000 : ℝ)| = 39131 / 100000 := abs_of_nonneg (by norm_num)
    rw [h3] at h2
    linarith
  have hc0_norm : ‖(⟨1 / 2, 39131 / 100000⟩ : ℂ)‖ ≤ 635 / 1000 := by
    have h := norm_le_of_rat_sq_k7q2 (z := ((1 / 2 : ℚ), (39131 / 100000 : ℚ))) (U := 635 / 1000)
      (by norm_num) (by norm_num)
    have heq : (((((1 / 2 : ℚ) : ℂ)) + (((39131 / 100000 : ℚ) : ℂ)) * Complex.I)) =
        (⟨1 / 2, 39131 / 100000⟩ : ℂ) := by
      apply Complex.ext <;> simp <;> norm_num
    rw [← heq]
    have hcast : ((635 / 1000 : ℚ) : ℝ) = 635 / 1000 := by norm_num
    rw [hcast] at h
    exact h
  have hc1_low0 : (634 / 1000 : ℝ) ≤ ‖(⟨1 / 2, 39131 / 100000⟩ : ℂ) - 1‖ := by
    have h := norm_ge_of_rat_sq_k7q2 (z := ((-1 / 2 : ℚ), (39131 / 100000 : ℚ))) (L := 634 / 1000)
      (by norm_num) (by norm_num)
    have heq : ((((-1 / 2 : ℚ) : ℂ) + (((39131 / 100000 : ℚ) : ℂ)) * Complex.I)) =
        (⟨1 / 2, 39131 / 100000⟩ : ℂ) - 1 := by
      apply Complex.ext <;> simp <;> norm_num
    rw [heq] at h
    push_cast at h
    exact h
  have hs_norm_le : ‖s‖ ≤ 645 / 1000 := by
    have hs1 : ‖s - ⟨1 / 2, 39131 / 100000⟩‖ ≤ 1 / 100 := hs
    calc ‖s‖ = ‖(s - ⟨1 / 2, 39131 / 100000⟩) + ⟨1 / 2, 39131 / 100000⟩‖ := by ring_nf
      _ ≤ ‖s - ⟨1 / 2, 39131 / 100000⟩‖ + ‖(⟨1 / 2, 39131 / 100000⟩ : ℂ)‖ := norm_add_le _ _
      _ ≤ 1 / 100 + 635 / 1000 := add_le_add hs1 hc0_norm
      _ = 645 / 1000 := by norm_num
  have hs1_ge : 624 / 1000 ≤ ‖s - 1‖ := by
    have htri : ‖(⟨1 / 2, 39131 / 100000⟩ : ℂ) - 1‖ ≤
        ‖s - 1‖ + ‖s - ⟨1 / 2, 39131 / 100000⟩‖ := by
      have hsx : (⟨1 / 2, 39131 / 100000⟩ : ℂ) - 1 =
          (s - 1) - (s - ⟨1 / 2, 39131 / 100000⟩) := by ring
      rw [hsx]
      exact norm_sub_le _ _
    linarith
  have hSq_bound : ∀ a ∈ Finset.Icc 1 16,
      ‖((Real.log (((17 + a : ℕ) : ℝ) : ℝ) : ℂ) * (s - 1) + 1)‖ ≤ (sqU a : ℝ) := by
    intro a ha
    obtain ⟨ha1, ha16⟩ := Finset.mem_Icc.mp ha
    have hlm0 : 0 ≤ Real.log (((17 + a : ℕ) : ℝ) : ℝ) := by
      apply Real.log_nonneg
      exact_mod_cast (show 1 ≤ 17 + a by omega)
    have hlmle : Real.log (((17 + a : ℕ) : ℝ) : ℝ) ≤ (lU (17 + a) : ℝ) :=
      hlU_le (17 + a) (by omega) (by omega)
    have hsqpos : (0 : ℝ) ≤ (sqU a : ℝ) := by
      have ht := (htabSq a ha).1
      exact_mod_cast ht
    have hLge : (5 / 2 : ℝ) ≤ (lU (17 + a) : ℝ) := by
      have h := hlU_ge (17 + a) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
      have hR : ((5 / 2 : ℚ) : ℝ) ≤ (lU (17 + a) : ℝ) := by exact_mod_cast h
      norm_num at hR
      exact hR
    have hpolyU : ((lU (17 + a) : ℝ)) ^ 2 * (421704 / 1000000 : ℝ) -
        (98 / 100 : ℝ) * (lU (17 + a) : ℝ) + 1 ≤ (sqU a : ℝ) ^ 2 := by
      have ht := (htabSq a ha).2
      have hcast : ((((421704 / 1000000 : ℚ) * (lU (17 + a)) ^ 2 -
          (98 / 100 : ℚ) * lU (17 + a) + 1 : ℚ)) : ℝ) ≤ (((sqU a) ^ 2 : ℚ) : ℝ) := by
        exact_mod_cast ht
      push_cast at hcast
      nlinarith [hcast]
    have hpoly_mono : ((Real.log (((17 + a : ℕ) : ℝ) : ℝ)) ^ 2 * (421704 / 1000000 : ℝ) -
        (98 / 100 : ℝ) * Real.log (((17 + a : ℕ) : ℝ) : ℝ) + 1) ≤
        ((lU (17 + a) : ℝ)) ^ 2 * (421704 / 1000000 : ℝ) -
        (98 / 100 : ℝ) * (lU (17 + a) : ℝ) + 1 := by
      have hdiff : ((lU (17 + a) : ℝ)) ^ 2 * (421704 / 1000000 : ℝ) -
          (98 / 100 : ℝ) * (lU (17 + a) : ℝ) + 1 -
          (((Real.log (((17 + a : ℕ) : ℝ) : ℝ)) ^ 2 * (421704 / 1000000 : ℝ) -
          (98 / 100 : ℝ) * Real.log (((17 + a : ℕ) : ℝ) : ℝ) + 1)) =
          ((lU (17 + a) : ℝ) - Real.log (((17 + a : ℕ) : ℝ) : ℝ)) *
            ((421704 / 1000000 : ℝ) * ((lU (17 + a) : ℝ) + Real.log (((17 + a : ℕ) : ℝ) : ℝ)) - 98 / 100) := by ring
      have hfac0 : 0 ≤ (lU (17 + a) : ℝ) - Real.log (((17 + a : ℕ) : ℝ) : ℝ) := by linarith
      have hfac1 : 0 ≤ (421704 / 1000000 : ℝ) * ((lU (17 + a) : ℝ) + Real.log (((17 + a : ℕ) : ℝ) : ℝ)) - 98 / 100 := by
        nlinarith [hLge, hlm0]
      have hprod : 0 ≤ ((lU (17 + a) : ℝ) - Real.log (((17 + a : ℕ) : ℝ) : ℝ)) *
          ((421704 / 1000000 : ℝ) * ((lU (17 + a) : ℝ) + Real.log (((17 + a : ℕ) : ℝ) : ℝ)) - 98 / 100) :=
        mul_nonneg hfac0 hfac1
      linarith [hdiff, hprod]
    have hlm2 : (Real.log (((17 + a : ℕ) : ℝ) : ℝ)) ^ 2 ≤ (lU (17 + a) : ℝ) ^ 2 := by
      have := pow_le_pow_left₀ hlm0 hlmle 2
      simpa only [sq] using this
    have hu_low : -(51 / 100 : ℝ) ≤ s.re - 1 := by linarith
    have hu_high : s.re - 1 ≤ -(49 / 100 : ℝ) := by linarith
    have hu2 : (s.re - 1) ^ 2 ≤ (51 / 100 : ℝ) ^ 2 := by nlinarith [hu_low, hu_high]
    have hu_neg : 2 * (Real.log (((17 + a : ℕ) : ℝ) : ℝ)) * (s.re - 1) ≤
        2 * (Real.log (((17 + a : ℕ) : ℝ) : ℝ)) * (-(49 / 100 : ℝ)) := by
      exact mul_le_mul_of_nonneg_left hu_high (by nlinarith [hlm0])
    have hstep_im : (s.im) ^ 2 ≤ (402 / 1000 : ℝ) ^ 2 := by
      have h := (abs_le.mp him_abs)
      nlinarith [h.1, h.2]
    have hsqnorm : ‖((Real.log (((17 + a : ℕ) : ℝ) : ℝ) : ℂ) * (s - 1) + 1)‖ ^ 2 ≤
        (sqU a : ℝ) ^ 2 := by
      have hcalc : ‖((Real.log (((17 + a : ℕ) : ℝ) : ℝ) : ℂ) * (s - 1) + 1)‖ ^ 2 =
          ((Real.log (((17 + a : ℕ) : ℝ) : ℝ)) * (s.re - 1) + 1) ^ 2 +
            (Real.log (((17 + a : ℕ) : ℝ) : ℝ) * s.im) ^ 2 := by
        rw [Complex.sq_norm, Complex.normSq_apply]
        simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
          Complex.sub_re, Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im,
          Complex.one_re, Complex.one_im]
        ring
      rw [hcalc]
      have hlm2x := mul_le_mul_of_nonneg_left hlm2 (by positivity : (0:ℝ) ≤ (51/100)^2 + (402/1000)^2)
      have h1 : (Real.log (((17 + a : ℕ) : ℝ) : ℝ) * (s.re - 1)) ^ 2 ≤
          (Real.log (((17 + a : ℕ) : ℝ) : ℝ)) ^ 2 * (51 / 100 : ℝ) ^ 2 := by
        nlinarith [hlm2, hu2, hlm0, sq_nonneg (s.re - 1)]
      have h2 : (Real.log (((17 + a : ℕ) : ℝ) : ℝ) * s.im) ^ 2 ≤
          (Real.log (((17 + a : ℕ) : ℝ) : ℝ)) ^ 2 * (402 / 1000 : ℝ) ^ 2 := by
        nlinarith [hlm2, hstep_im, hlm0, sq_nonneg s.im]
      nlinarith [hlm2, h1, h2, hu_neg, hu2, hlm2x, hpoly_mono, hpolyU, hlm0, sq_nonneg (s.re - 1), sq_nonneg s.im]
    exact (pow_le_pow_iff_left₀ (norm_nonneg _) hsqpos (by norm_num : (2 : ℕ) ≠ 0)).1 (by simpa [pow_two] using hsqnorm)
  -- per-a derivative bound
  have hTb : ∀ a : ℕ, a ∈ Finset.Icc 1 16 →
      ‖deriv (fun t : ℂ =>
        (a : ℂ) ^ (-t) +
          (((17 + a : ℕ) : ℂ)) ^ (-t) *
            ((((17 + a : ℕ) : ℂ)) / 17 * (t - 1)⁻¹ + 1 / 2 +
              17 * t / (12 * (((17 + a : ℕ) : ℂ))) -
              4913 * t * (t + 1) * (t + 2) / (720 * (((17 + a : ℕ) : ℂ)) ^ 3))) s‖ ≤ (dB a : ℝ) := by
    intro a ha
    obtain ⟨ha1, ha16⟩ := Finset.mem_Icc.mp ha
    have hs_ne1 : s ≠ 1 := by
      intro h1
      rw [h1] at hs1_ge
      norm_num at hs1_ge
    have hder := hasDerivAt_Tfun17_w4n9c a ha1 hs_ne1
    rw [hder.deriv]
    let M : ℂ := (((17 + a : ℕ) : ℂ))
    let la : ℝ := Real.log (a : ℝ)
    let lm : ℝ := Real.log (((17 + a : ℕ) : ℝ) : ℝ)
    have hMdef : M = (((17 + a : ℕ) : ℂ)) := rfl
    have hMne : M ≠ 0 := by
      rw [hMdef]; exact_mod_cast (show 17 + a ≠ 0 by omega)
    have hMnorm : ‖M‖ = (((17 + a : ℕ) : ℝ)) := by
      rw [hMdef]
      rw [show (((17 + a : ℕ) : ℂ)) = ((((17 + a : ℕ) : ℝ)) : ℂ) by push_cast; ring]
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    have hla_eq : (Real.log a : ℂ) = (la : ℂ) := by simp [la]
    have hlm_eq : (Real.log (((17 + a : ℕ) : ℝ) : ℝ) : ℂ) = (lm : ℂ) := by simp [lm]
    have hla0 : 0 ≤ la := Real.log_nonneg (by exact_mod_cast ha1)
    have hlm0 : 0 ≤ lm := by
      apply Real.log_nonneg; exact_mod_cast (show 1 ≤ 17 + a by omega)
    have hla_le : la ≤ (lU a : ℝ) := hlU_le a ha1 (by omega)
    have hlm_le : lm ≤ (lU (17 + a) : ℝ) := hlU_le (17 + a) (by omega) (by omega)
    have hlaU0 : 0 ≤ (lU a : ℝ) := by
      have : 0 ≤ Real.log (a : ℝ) := hla0
      linarith
    have hlmU0 : 0 ≤ (lU (17 + a) : ℝ) := by linarith
    have hnegR : (0 : ℝ) ≤ (uNeg (17 + a) : ℝ) := by
      have ht := (htabNeg (17 + a) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)).1
      exact_mod_cast ht
    have hnegAR : (0 : ℝ) ≤ (uNeg a : ℝ) := by
      have ht := (htabNeg a (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)).1
      exact_mod_cast ht
    have hposR : (0 : ℝ) ≤ (uPos (17 + a) : ℝ) := by
      have ht := (htabPos (17 + a) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)).1
      exact_mod_cast ht
    have hsqU0 : (0 : ℝ) ≤ (sqU a : ℝ) := by
      have ht := (htabSq a ha).1
      exact_mod_cast ht
    have hneg49a : (a : ℝ) ^ (-s.re) ≤ (uNeg a : ℝ) := by
      have := hnegB a ha1 (by omega) hre_low
      exact this
    have hneg49m : (((17 + a : ℕ) : ℝ)) ^ (-s.re) ≤ (uNeg (17 + a) : ℝ) :=
      hnegB (17 + a) (by omega) (by omega) hre_low
    -- norm cpow facts
    have hnormA : ‖(a : ℂ) ^ (-s)‖ = (a : ℝ) ^ (-s.re) := by
      have hpos : (0 : ℝ) < (a : ℝ) := by exact_mod_cast (show 0 < a by omega)
      rw [show (a : ℂ) = ((a : ℝ) : ℂ) by push_cast; ring,
        Complex.norm_cpow_eq_rpow_re_of_pos hpos]
      simp
    have hnormM : ‖M ^ (-s)‖ = (((17 + a : ℕ) : ℝ)) ^ (-s.re) := by
      have hpos : (0 : ℝ) < (((17 + a : ℕ) : ℝ)) := by exact_mod_cast (show 0 < 17 + a by omega)
      rw [hMdef, show (((17 + a : ℕ) : ℂ)) = ((((17 + a : ℕ) : ℝ)) : ℂ) by push_cast; ring,
        Complex.norm_cpow_eq_rpow_re_of_pos hpos]
      simp
    have hnormM1 : ‖M ^ (1 - s)‖ = (((17 + a : ℕ) : ℝ)) ^ (1 - s.re) := by
      have hpos : (0 : ℝ) < (((17 + a : ℕ) : ℝ)) := by exact_mod_cast (show 0 < 17 + a by omega)
      rw [hMdef, show (((17 + a : ℕ) : ℂ)) = ((((17 + a : ℕ) : ℝ)) : ℂ) by push_cast; ring,
        Complex.norm_cpow_eq_rpow_re_of_pos hpos]
      simp
    have hnormM1le : ‖M ^ (1 - s)‖ ≤ (uPos (17 + a) : ℝ) := by
      rw [hnormM1]
      have hbase : (1 : ℝ) ≤ (((17 + a : ℕ) : ℝ)) := by exact_mod_cast (show 1 ≤ 17 + a by omega)
      have hexp : 1 - s.re ≤ 51 / 100 := by linarith
      have h1 : (((17 + a : ℕ) : ℝ)) ^ (1 - s.re) ≤
          (((17 + a : ℕ) : ℝ)) ^ (51 / 100 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le hbase hexp
      exact h1.trans (hposB (17 + a) (by omega) (by omega))
    have hMnorms : ‖M ^ (-s)‖ ≤ (uNeg (17 + a) : ℝ) := by
      rw [hnormM]; exact hneg49m
    have hMsub1 : M ^ (-s - 1) = M ^ (-s) * M⁻¹ := by
      rw [show (-s - 1 : ℂ) = (-s) + (-1) by ring, Complex.cpow_add _ _ hMne, Complex.cpow_neg_one]
    have hMsub3 : M ^ (-s - 3) = M ^ (-s) / M ^ 3 := by
      rw [show (-s - 3 : ℂ) = (-s) - 3 by ring, Complex.cpow_sub _ _ hMne, Complex.cpow_ofNat]
    have hMnormsub1 : ‖M ^ (-s - 1)‖ ≤ (uNeg (17 + a) : ℝ) / (((17 + a : ℕ) : ℝ)) := by
      rw [hMsub1, norm_mul, norm_inv, hMnorm]
      have hpos : (0 : ℝ) < (((17 + a : ℕ) : ℝ)) := by exact_mod_cast (show 0 < 17 + a by omega)
      have hinv : (((17 + a : ℕ) : ℝ))⁻¹ = 1 / (((17 + a : ℕ) : ℝ)) := by field_simp
      rw [hinv]
      have := mul_le_mul_of_nonneg_right hMnorms (by positivity : (0:ℝ) ≤ 1 / (((17 + a : ℕ) : ℝ)))
      calc ‖M ^ (-s)‖ * (1 / (((17 + a : ℕ) : ℝ))) ≤ (uNeg (17 + a) : ℝ) * (1 / (((17 + a : ℕ) : ℝ))) := this
        _ = (uNeg (17 + a) : ℝ) / (((17 + a : ℕ) : ℝ)) := by ring
    have hMnormsub3 : ‖M ^ (-s - 3)‖ ≤ (uNeg (17 + a) : ℝ) / (((17 + a : ℕ) : ℝ)) ^ 3 := by
      rw [hMsub3, norm_div, norm_pow, hMnorm]
      have hpos : (0 : ℝ) < (((17 + a : ℕ) : ℝ)) := by exact_mod_cast (show 0 < 17 + a by omega)
      rw [div_eq_mul_inv]
      have := mul_le_mul_of_nonneg_right hMnorms (by positivity : (0:ℝ) ≤ ((((17 + a : ℕ) : ℝ)) ^ 3)⁻¹)
      calc ‖M ^ (-s)‖ * ((((17 + a : ℕ) : ℝ)) ^ 3)⁻¹ ≤
          (uNeg (17 + a) : ℝ) * ((((17 + a : ℕ) : ℝ)) ^ 3)⁻¹ := this
        _ = (uNeg (17 + a) : ℝ) / (((17 + a : ℕ) : ℝ)) ^ 3 := by rw [div_eq_mul_inv]
    have hpoly1 : ‖3 * s ^ 2 + 6 * s + 2‖ ≤
        3 * (645 / 1000 : ℝ) ^ 2 + 6 * (645 / 1000 : ℝ) + 2 := by
      have h3 : ‖(3 : ℂ) * s ^ 2‖ ≤ 3 * (645 / 1000 : ℝ) ^ 2 := by
        rw [norm_mul, show ‖(3 : ℂ)‖ = 3 by norm_num, norm_pow]
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hs_norm_le 2) (by norm_num)
      have h6 : ‖(6 : ℂ) * s‖ ≤ 6 * (645 / 1000 : ℝ) := by
        rw [norm_mul, show ‖(6 : ℂ)‖ = 6 by norm_num]
        exact mul_le_mul_of_nonneg_left hs_norm_le (by norm_num)
      have h2 : ‖(2 : ℂ)‖ = 2 := by norm_num
      have := norm_add_le ((3 : ℂ) * s ^ 2 + (6 : ℂ) * s) 2
      have h0 := norm_add_le ((3 : ℂ) * s ^ 2) ((6 : ℂ) * s)
      have heq : (3 : ℂ) * s ^ 2 + 6 * s + 2 = ((3 : ℂ) * s ^ 2 + (6 : ℂ) * s) + 2 := by ring
      rw [heq, ← h2]
      linarith [this, h0, h3, h6]
    have hp2 : ‖s + 1‖ ≤ 645 / 1000 + 1 := by
      calc ‖s + 1‖ ≤ ‖s‖ + ‖(1 : ℂ)‖ := norm_add_le _ _
        _ = ‖s‖ + 1 := by rw [show ‖(1 : ℂ)‖ = 1 by norm_num]
        _ ≤ _ := by linarith
    have hp3 : ‖s + 2‖ ≤ 645 / 1000 + 2 := by
      calc ‖s + 2‖ ≤ ‖s‖ + ‖(2 : ℂ)‖ := norm_add_le _ _
        _ = ‖s‖ + 2 := by rw [show ‖(2 : ℂ)‖ = 2 by norm_num]
        _ ≤ _ := by linarith
    have hpoly2 : ‖s * (s + 1) * (s + 2)‖ ≤
        (645 / 1000 : ℝ) * (645 / 1000 + 1) * (645 / 1000 + 2) := by
      rw [norm_mul, norm_mul]
      have h1 : ‖s‖ * ‖s + 1‖ ≤ (645 / 1000 : ℝ) * (645 / 1000 + 1) :=
        mul_le_mul hs_norm_le hp2 (norm_nonneg _) (by norm_num)
      have h2 : 0 ≤ (645 / 1000 : ℝ) * (645 / 1000 + 1) := by norm_num
      exact mul_le_mul h1 hp3 (norm_nonneg _) h2
    -- define t1..t5
    let t1 : ℂ := -(la : ℂ) * (a : ℂ) ^ (-s)
    let t2 : ℂ := -((lm : ℂ) * M ^ (1 - s) * (s - 1) + M ^ (1 - s)) / (17 * (s - 1) ^ 2)
    let t3 : ℂ := (lm : ℂ) * M ^ (-s) / 2
    let t4 : ℂ := 17 * (M ^ (-s - 1) - s * ((lm : ℂ) * M ^ (-s - 1))) / 12
    let t5 : ℂ := 4913 * ((3 * s ^ 2 + 6 * s + 2) * M ^ (-s - 3) -
      s * (s + 1) * (s + 2) * ((lm : ℂ) * M ^ (-s - 3))) / 720
    have hDsplit : (-(Real.log a : ℂ) * (a : ℂ) ^ (-s) +
        ((-((Real.log (((17 + a : ℕ) : ℝ) : ℝ) : ℂ) * (((17 + a : ℕ) : ℂ)) ^ (1 - s) * (s - 1) +
            (((17 + a : ℕ) : ℂ)) ^ (1 - s)) / (17 * (s - 1) ^ 2)) -
          ((Real.log (((17 + a : ℕ) : ℝ) : ℝ) : ℂ) * (((17 + a : ℕ) : ℂ)) ^ (-s) / 2) +
          (17 * ((((17 + a : ℕ) : ℂ)) ^ (-s - 1) -
            s * ((Real.log (((17 + a : ℕ) : ℝ) : ℝ) : ℂ) * (((17 + a : ℕ) : ℂ)) ^ (-s - 1))) / 12) -
          (4913 * ((3 * s ^ 2 + 6 * s + 2) * (((17 + a : ℕ) : ℂ)) ^ (-s - 3) -
            s * (s + 1) * (s + 2) * ((Real.log (((17 + a : ℕ) : ℝ) : ℝ) : ℂ) *
              (((17 + a : ℕ) : ℂ)) ^ (-s - 3))) / 720))) =
        t1 + t2 - t3 + t4 - t5 := by
      dsimp only [t1, t2, t3, t4, t5, M, la, lm]
      rw [hla_eq, hlm_eq]
      ring
    have htri5 : ‖t1 + t2 - t3 + t4 - t5‖ ≤ ‖t1‖ + ‖t2‖ + ‖t3‖ + ‖t4‖ + ‖t5‖ := by
      have hA := norm_sub_le (t1 + t2 - t3 + t4) t5
      have hB := norm_add_le (t1 + t2 - t3) t4
      have hC := norm_sub_le (t1 + t2) t3
      have hD := norm_add_le t1 t2
      linarith
    have hb1 : ‖t1‖ ≤ (lU a : ℝ) * (uNeg a : ℝ) := by
      dsimp only [t1]
      rw [norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hla0]
      have h : la * ‖(a : ℂ) ^ (-s)‖ ≤ (lU a : ℝ) * (uNeg a : ℝ) := by
        rw [hnormA]
        exact mul_le_mul hla_le hneg49a (by positivity) hlaU0
      simpa only [la] using h
    have hb2 : ‖t2‖ ≤ (uPos (17 + a) : ℝ) * (sqU a : ℝ) /
        (17 * (624 / 1000 : ℝ) ^ 2) := by
      dsimp only [t2]
      have hsq := hSq_bound a ha
      have hnum : ‖(lm : ℂ) * M ^ (1 - s) * (s - 1) + M ^ (1 - s)‖ =
          ‖M ^ (1 - s)‖ * ‖(lm : ℂ) * (s - 1) + 1‖ := by
        rw [show (lm : ℂ) * M ^ (1 - s) * (s - 1) + M ^ (1 - s) =
            M ^ (1 - s) * ((lm : ℂ) * (s - 1) + 1) by ring, norm_mul]
      rw [norm_div, norm_neg]
      have hden : ‖(17 : ℂ) * (s - 1) ^ 2‖ = 17 * ‖s - 1‖ ^ 2 := by
        rw [norm_mul, show ‖(17 : ℂ)‖ = 17 by norm_num, norm_pow]
      rw [hden, hnum]
      have hposd : 0 < 17 * (624 / 1000 : ℝ) ^ 2 := by norm_num
      have hden_pos : 0 < 17 * ‖s - 1‖ ^ 2 := by positivity
      rw [div_le_div_iff₀ hden_pos hposd]
      have hnum_le : ‖M ^ (1 - s)‖ * ‖(lm : ℂ) * (s - 1) + 1‖ ≤
          (uPos (17 + a) : ℝ) * (sqU a : ℝ) :=
        mul_le_mul hnormM1le hsq (norm_nonneg _) (by positivity)
      have hden_le : 17 * (624 / 1000 : ℝ) ^ 2 ≤ 17 * ‖s - 1‖ ^ 2 := by
        have := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 624 / 1000) hs1_ge 2
        nlinarith
      have hdnn : (0 : ℝ) ≤ 17 * (624 / 1000 : ℝ) ^ 2 := by norm_num
      have hcnn : (0 : ℝ) ≤ (uPos (17 + a) : ℝ) * (sqU a : ℝ) := mul_nonneg hposR hsqU0
      have h1 := mul_le_mul_of_nonneg_right hnum_le hdnn
      have h2 := mul_le_mul_of_nonneg_left hden_le hcnn
      linarith
    have hb3 : ‖t3‖ ≤ (lU (17 + a) : ℝ) * (uNeg (17 + a) : ℝ) / 2 := by
      dsimp only [t3]
      rw [norm_div, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hlm0,
        show ‖(2 : ℂ)‖ = 2 by norm_num]
      exact div_le_div_of_nonneg_right (mul_le_mul hlm_le hMnorms (norm_nonneg _) hlmU0) (by norm_num)
    have hb4 : ‖t4‖ ≤ (17 / 12 : ℝ) * ((uNeg (17 + a) : ℝ) / (((17 + a : ℕ) : ℝ))) *
        (1 + (645 / 1000 : ℝ) * (lU (17 + a) : ℝ)) := by
      dsimp only [t4]
      have hinner : ‖M ^ (-s - 1) - s * ((lm : ℂ) * M ^ (-s - 1))‖ ≤
          ‖M ^ (-s - 1)‖ * (1 + (645 / 1000 : ℝ) * lm) := by
        rw [show M ^ (-s - 1) - s * ((lm : ℂ) * M ^ (-s - 1)) =
            M ^ (-s - 1) * (1 - s * (lm : ℂ)) by ring, norm_mul]
        have h1s : ‖1 - s * (lm : ℂ)‖ ≤ 1 + (645 / 1000 : ℝ) * lm := by
          have hsm : ‖s * (lm : ℂ)‖ = ‖s‖ * lm := by
            rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hlm0]
          have h := norm_sub_le 1 (s * (lm : ℂ))
          rw [show ‖(1 : ℂ)‖ = 1 by norm_num, hsm] at h
          have h2 : ‖s‖ * lm ≤ (645 / 1000 : ℝ) * lm := mul_le_mul_of_nonneg_right hs_norm_le hlm0
          linarith
        exact mul_le_mul_of_nonneg_left h1s (norm_nonneg _)
      have hc : (0 : ℝ) ≤ 1 + (645 / 1000 : ℝ) * lm := by
        have := hlm0; nlinarith
      have h1 : ‖M ^ (-s - 1)‖ * (1 + (645 / 1000 : ℝ) * lm) ≤
          ((uNeg (17 + a) : ℝ) / (((17 + a : ℕ) : ℝ))) * (1 + (645 / 1000 : ℝ) * lm) :=
        mul_le_mul_of_nonneg_right hMnormsub1 hc
      have h2 : (1 + (645 / 1000 : ℝ) * lm) ≤ (1 + (645 / 1000 : ℝ) * (lU (17 + a) : ℝ)) := by
        have := mul_le_mul_of_nonneg_left hlm_le (by norm_num : (0:ℝ) ≤ 645 / 1000)
        linarith
      have h3 : (0 : ℝ) ≤ (uNeg (17 + a) : ℝ) / (((17 + a : ℕ) : ℝ)) := div_nonneg hnegR (by positivity)
      have h4 := mul_le_mul h1 h2 (by positivity) (by positivity)
      have hnorm : ‖(17 : ℂ) * (M ^ (-s - 1) - s * ((lm : ℂ) * M ^ (-s - 1))) / 12‖ =
          (17 / 12 : ℝ) * ‖M ^ (-s - 1) - s * ((lm : ℂ) * M ^ (-s - 1))‖ := by
        rw [norm_div, norm_mul, show ‖(17 : ℂ)‖ = 17 by norm_num,
          show ‖(12 : ℂ)‖ = 12 by norm_num]
        ring
      rw [hnorm]
      calc (17 / 12 : ℝ) * ‖M ^ (-s - 1) - s * ((lm : ℂ) * M ^ (-s - 1))‖
          ≤ (17 / 12 : ℝ) * (‖M ^ (-s - 1)‖ * (1 + (645 / 1000 : ℝ) * lm)) :=
            mul_le_mul_of_nonneg_left hinner (by norm_num)
        _ ≤ (17 / 12 : ℝ) * (((uNeg (17 + a) : ℝ) / (((17 + a : ℕ) : ℝ))) *
              (1 + (645 / 1000 : ℝ) * (lU (17 + a) : ℝ))) := by
            exact mul_le_mul_of_nonneg_left (h1.trans (by
              exact mul_le_mul le_rfl h2 (by positivity) (by positivity))) (by norm_num)
        _ = _ := by ring
    have hb5 : ‖t5‖ ≤ (4913 / 720 : ℝ) *
        ((uNeg (17 + a) : ℝ) / (((17 + a : ℕ) : ℝ)) ^ 3) *
        ((3 * (645 / 1000 : ℝ) ^ 2 + 6 * (645 / 1000 : ℝ) + 2) +
          ((645 / 1000 : ℝ) * (645 / 1000 + 1) * (645 / 1000 + 2)) * (lU (17 + a) : ℝ)) := by
      dsimp only [t5]
      have hinner : ‖(3 * s ^ 2 + 6 * s + 2) * M ^ (-s - 3) -
          s * (s + 1) * (s + 2) * ((lm : ℂ) * M ^ (-s - 3))‖ ≤
          ‖M ^ (-s - 3)‖ * ((3 * (645 / 1000 : ℝ) ^ 2 + 6 * (645 / 1000 : ℝ) + 2) +
            (645 / 1000 : ℝ) * (645 / 1000 + 1) * (645 / 1000 + 2) * lm) := by
        rw [show (3 * s ^ 2 + 6 * s + 2) * M ^ (-s - 3) -
            s * (s + 1) * (s + 2) * ((lm : ℂ) * M ^ (-s - 3)) =
            M ^ (-s - 3) * ((3 * s ^ 2 + 6 * s + 2) - s * (s + 1) * (s + 2) * (lm : ℂ)) by ring,
            norm_mul]
        have htri : ‖(3 * s ^ 2 + 6 * s + 2) - s * (s + 1) * (s + 2) * (lm : ℂ)‖ ≤
            ‖3 * s ^ 2 + 6 * s + 2‖ + ‖s * (s + 1) * (s + 2) * (lm : ℂ)‖ := norm_sub_le _ _
        have hlmC : ‖s * (s + 1) * (s + 2) * (lm : ℂ)‖ =
            ‖s * (s + 1) * (s + 2)‖ * lm := by
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hlm0]
        have hb := mul_le_mul_of_nonneg_right hpoly2 hlm0
        rw [hlmC] at htri
        have : ‖(3 * s ^ 2 + 6 * s + 2) - s * (s + 1) * (s + 2) * (lm : ℂ)‖ ≤
            (3 * (645 / 1000 : ℝ) ^ 2 + 6 * (645 / 1000 : ℝ) + 2) +
              ((645 / 1000 : ℝ) * (645 / 1000 + 1) * (645 / 1000 + 2)) * lm := by
          have := htri
          have h2bound : ‖s * (s + 1) * (s + 2)‖ * lm ≤
              ((645 / 1000 : ℝ) * (645 / 1000 + 1) * (645 / 1000 + 2)) * lm := hb
          linarith
        exact mul_le_mul_of_nonneg_left this (norm_nonneg _)
      have hnorm : ‖4913 * ((3 * s ^ 2 + 6 * s + 2) * M ^ (-s - 3) -
          s * (s + 1) * (s + 2) * ((lm : ℂ) * M ^ (-s - 3))) / 720‖ =
          (4913 / 720 : ℝ) * ‖(3 * s ^ 2 + 6 * s + 2) * M ^ (-s - 3) -
            s * (s + 1) * (s + 2) * ((lm : ℂ) * M ^ (-s - 3))‖ := by
        rw [norm_div, norm_mul, show ‖(4913 : ℂ)‖ = 4913 by norm_num,
          show ‖(720 : ℂ)‖ = 720 by norm_num]
        ring
      rw [hnorm]
      have hc : (0 : ℝ) ≤ (3 * (645 / 1000 : ℝ) ^ 2 + 6 * (645 / 1000 : ℝ) + 2) +
            (645 / 1000 : ℝ) * (645 / 1000 + 1) * (645 / 1000 + 2) * lm := by
        have h1 : (0 : ℝ) ≤ (3 * (645 / 1000 : ℝ) ^ 2 + 6 * (645 / 1000 : ℝ) + 2) := by norm_num
        have h2 : (0 : ℝ) ≤ (645 / 1000 : ℝ) * (645 / 1000 + 1) * (645 / 1000 + 2) * lm :=
          mul_nonneg (by norm_num) hlm0
        linarith
      have h2le : (3 * (645 / 1000 : ℝ) ^ 2 + 6 * (645 / 1000 : ℝ) + 2) +
            (645 / 1000 : ℝ) * (645 / 1000 + 1) * (645 / 1000 + 2) * lm ≤
          (3 * (645 / 1000 : ℝ) ^ 2 + 6 * (645 / 1000 : ℝ) + 2) +
            ((645 / 1000 : ℝ) * (645 / 1000 + 1) * (645 / 1000 + 2)) * (lU (17 + a) : ℝ) := by
        have := mul_le_mul_of_nonneg_left hlm_le (by positivity : (0:ℝ) ≤ (645 / 1000 : ℝ) * (645 / 1000 + 1) * (645 / 1000 + 2))
        linarith
      have h3 : ‖M ^ (-s - 3)‖ * ((3 * (645 / 1000 : ℝ) ^ 2 + 6 * (645 / 1000 : ℝ) + 2) +
            (645 / 1000 : ℝ) * (645 / 1000 + 1) * (645 / 1000 + 2) * lm) ≤
          ((uNeg (17 + a) : ℝ) / (((17 + a : ℕ) : ℝ)) ^ 3) *
            ((3 * (645 / 1000 : ℝ) ^ 2 + 6 * (645 / 1000 : ℝ) + 2) +
            ((645 / 1000 : ℝ) * (645 / 1000 + 1) * (645 / 1000 + 2)) * (lU (17 + a) : ℝ)) := by
        have h1 := mul_le_mul hMnormsub3 h2le hc (div_nonneg hnegR (by positivity))
        exact h1
      calc (4913 / 720 : ℝ) * ‖(3 * s ^ 2 + 6 * s + 2) * M ^ (-s - 3) -
            s * (s + 1) * (s + 2) * ((lm : ℂ) * M ^ (-s - 3))‖
          ≤ (4913 / 720 : ℝ) * (‖M ^ (-s - 3)‖ * ((3 * (645 / 1000 : ℝ) ^ 2 + 6 * (645 / 1000 : ℝ) + 2) +
            (645 / 1000 : ℝ) * (645 / 1000 + 1) * (645 / 1000 + 2) * lm)) := by
            exact mul_le_mul_of_nonneg_left hinner (by norm_num)
        _ ≤ (4913 / 720 : ℝ) * (((uNeg (17 + a) : ℝ) / (((17 + a : ℕ) : ℝ)) ^ 3) *
            ((3 * (645 / 1000 : ℝ) ^ 2 + 6 * (645 / 1000 : ℝ) + 2) +
            ((645 / 1000 : ℝ) * (645 / 1000 + 1) * (645 / 1000 + 2)) * (lU (17 + a) : ℝ))) := by
            exact mul_le_mul_of_nonneg_left h3 (by norm_num)
        _ = _ := by ring
    have hnum_bound : (lU a : ℝ) * (uNeg a : ℝ) +
        (uPos (17 + a) : ℝ) * (sqU a : ℝ) / (17 * (624 / 1000 : ℝ) ^ 2) +
        (lU (17 + a) : ℝ) * (uNeg (17 + a) : ℝ) / 2 +
        (17 / 12 : ℝ) * ((uNeg (17 + a) : ℝ) / (((17 + a : ℕ) : ℝ))) *
          (1 + (645 / 1000 : ℝ) * (lU (17 + a) : ℝ)) +
        (4913 / 720 : ℝ) * ((uNeg (17 + a) : ℝ) / (((17 + a : ℕ) : ℝ)) ^ 3) *
          ((3 * (645 / 1000 : ℝ) ^ 2 + 6 * (645 / 1000 : ℝ) + 2) +
            ((645 / 1000 : ℝ) * (645 / 1000 + 1) * (645 / 1000 + 2)) * (lU (17 + a) : ℝ))
        ≤ (dB a : ℝ) := by
      have hr : ((lU a : ℝ) * (uNeg a : ℝ) +
          (uPos (17 + a) : ℝ) * (sqU a : ℝ) / (17 * (624 / 1000) ^ 2) +
          (lU (17 + a) : ℝ) * (uNeg (17 + a) : ℝ) / 2 +
          (17 / 12 : ℝ) * ((uNeg (17 + a) : ℝ) / (((17 + a : ℕ) : ℝ))) *
            (1 + (645 / 1000 : ℝ) * (lU (17 + a) : ℝ)) +
          (4913 / 720 : ℝ) * ((uNeg (17 + a) : ℝ) / (((17 + a : ℕ) : ℝ)) ^ 3) *
            ((3 * (645 / 1000 : ℝ) ^ 2 + 6 * (645 / 1000 : ℝ) + 2) +
              ((645 / 1000 : ℝ) * (645 / 1000 + 1) * (645 / 1000 + 2)) * (lU (17 + a) : ℝ))) =
          (((lU a * uNeg a + uPos (17 + a) * sqU a / (17 * (624 / 1000) ^ 2) +
            lU (17 + a) * uNeg (17 + a) / 2 +
            (17 / 12) * (uNeg (17 + a) / ((17 + a : ℕ) : ℚ)) *
              (1 + (645 / 1000) * lU (17 + a)) +
            (4913 / 720) * (uNeg (17 + a) / (((17 + a : ℕ) : ℚ)) ^ 3) *
              ((3 * (645 / 1000) ^ 2 + 6 * (645 / 1000) + 2) +
                ((645 / 1000) * (645 / 1000 + 1) * (645 / 1000 + 2)) * lU (17 + a)) : ℚ)) : ℝ) := by
        push_cast
        ring
      rw [hr]
      have hq : ((lU a * uNeg a + uPos (17 + a) * sqU a / (17 * (624 / 1000) ^ 2) +
            lU (17 + a) * uNeg (17 + a) / 2 +
            (17 / 12) * (uNeg (17 + a) / ((17 + a : ℕ) : ℚ)) *
              (1 + (645 / 1000) * lU (17 + a)) +
            (4913 / 720) * (uNeg (17 + a) / (((17 + a : ℕ) : ℚ)) ^ 3) *
              ((3 * (645 / 1000) ^ 2 + 6 * (645 / 1000) + 2) +
                ((645 / 1000) * (645 / 1000 + 1) * (645 / 1000 + 2)) * lU (17 + a))) : ℚ) ≤ dB a := by
        interval_cases a <;> decide +kernel
      exact_mod_cast hq
    rw [hDsplit]
    calc ‖t1 + t2 - t3 + t4 - t5‖ ≤ ‖t1‖ + ‖t2‖ + ‖t3‖ + ‖t4‖ + ‖t5‖ := htri5
      _ ≤ _ := by linarith [hb1, hb2, hb3, hb4, hb5, hnum_bound]
  -- sum of derivatives
  have hGderiv_fun : ∀ a ∈ Finset.Icc 1 16,
      HasDerivAt (fun t : ℂ => w a *
        ((a : ℂ) ^ (-t) +
          (((17 + a : ℕ) : ℂ)) ^ (-t) *
            ((((17 + a : ℕ) : ℂ)) / 17 * (t - 1)⁻¹ + 1 / 2 +
              17 * t / (12 * (((17 + a : ℕ) : ℂ))) -
              4913 * t * (t + 1) * (t + 2) / (720 * (((17 + a : ℕ) : ℂ)) ^ 3))))
        (w a * deriv (fun t : ℂ =>
        (a : ℂ) ^ (-t) +
          (((17 + a : ℕ) : ℂ)) ^ (-t) *
            ((((17 + a : ℕ) : ℂ)) / 17 * (t - 1)⁻¹ + 1 / 2 +
              17 * t / (12 * (((17 + a : ℕ) : ℂ))) -
              4913 * t * (t + 1) * (t + 2) / (720 * (((17 + a : ℕ) : ℂ)) ^ 3))) s) s := by
    intro a ha
    obtain ⟨ha1, ha16⟩ := Finset.mem_Icc.mp ha
    have hs_ne1 : s ≠ 1 := by
      intro h1
      rw [h1] at hs1_ge
      norm_num at hs1_ge
    have hd := hasDerivAt_Tfun17_w4n9c a ha1 hs_ne1
    have h := hd.const_mul (w a)
    rw [hd.deriv]
    exact h
  have hsum_deriv := HasDerivAt.fun_sum hGderiv_fun
  have hderiv_eq : deriv (fun t : ℂ =>
      ∑ a ∈ Finset.Icc 1 16, w a *
        ((a : ℂ) ^ (-t) +
          (((17 + a : ℕ) : ℂ)) ^ (-t) *
            ((((17 + a : ℕ) : ℂ)) / 17 * (t - 1)⁻¹ + 1 / 2 +
              17 * t / (12 * (((17 + a : ℕ) : ℂ))) -
              4913 * t * (t + 1) * (t + 2) / (720 * (((17 + a : ℕ) : ℂ)) ^ 3)))) s =
      ∑ a ∈ Finset.Icc 1 16, w a * deriv (fun t : ℂ =>
        (a : ℂ) ^ (-t) +
          (((17 + a : ℕ) : ℂ)) ^ (-t) *
            ((((17 + a : ℕ) : ℂ)) / 17 * (t - 1)⁻¹ + 1 / 2 +
              17 * t / (12 * (((17 + a : ℕ) : ℂ))) -
              4913 * t * (t + 1) * (t + 2) / (720 * (((17 + a : ℕ) : ℂ)) ^ 3))) s := by
    simpa only [Finset.sum_apply] using hsum_deriv.deriv
  rw [hderiv_eq]
  have hnormsum : ‖∑ a ∈ Finset.Icc 1 16, w a * deriv (fun t : ℂ =>
        (a : ℂ) ^ (-t) +
          (((17 + a : ℕ) : ℂ)) ^ (-t) *
            ((((17 + a : ℕ) : ℂ)) / 17 * (t - 1)⁻¹ + 1 / 2 +
              17 * t / (12 * (((17 + a : ℕ) : ℂ))) -
              4913 * t * (t + 1) * (t + 2) / (720 * (((17 + a : ℕ) : ℂ)) ^ 3))) s‖ ≤
      ∑ a ∈ Finset.Icc 1 16, (dB a : ℝ) := by
    refine (norm_sum_le _ _).trans ?_
    refine Finset.sum_le_sum ?_
    intro a ha
    rw [norm_mul]
    have h1 : ‖w a‖ * ‖deriv (fun t : ℂ =>
        (a : ℂ) ^ (-t) +
          (((17 + a : ℕ) : ℂ)) ^ (-t) *
            ((((17 + a : ℕ) : ℂ)) / 17 * (t - 1)⁻¹ + 1 / 2 +
              17 * t / (12 * (((17 + a : ℕ) : ℂ))) -
              4913 * t * (t + 1) * (t + 2) / (720 * (((17 + a : ℕ) : ℂ)) ^ 3))) s‖ ≤ 1 * (dB a : ℝ) := by
      exact mul_le_mul (hw a) (hTb a ha) (norm_nonneg _) zero_le_one
    linarith
  have hdBsum_cast : (∑ a ∈ Finset.Icc 1 16, (dB a : ℝ)) ≤ 36 := by
    have hcast : ((∑ a ∈ Finset.Icc 1 16, dB a : ℚ) : ℝ) ≤ (36 : ℝ) := by exact_mod_cast htabdB
    push_cast at hcast
    exact hcast
  exact hnormsum.trans hdBsum_cast

end LeanLab.HelfgottMajor.B1129S3_LnormCircle
