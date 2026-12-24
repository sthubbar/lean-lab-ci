import Mathlib.NumberTheory.LSeries.DirichletContinuation
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Calculus.Deriv.Star
import Mathlib.Analysis.Complex.ExponentialBounds
namespace LeanLab.HelfgottMajor.Feed1127LowZeroEMHalf
open Complex
set_option maxRecDepth 100000
set_option maxHeartbeats 100000000
set_option Elab.async false
theorem q9_db_1_n4k9 (h s : ℂ) (d : ℕ → ℂ)
    (hR : ‖h‖ ≤ 9/8) (hsR : ‖s‖ ≤ 3/2) (hne : h ≠ 0) (hs1 : ‖(1:ℂ)+h‖ = ‖s‖)
    (hd_1 : ‖d 1‖ ≤ ‖h‖*(1/200)) (hd_10 : ‖d 10‖ ≤ ‖h‖*(1/200)) (hd_19 : ‖d 19‖ ≤ ‖h‖*(1/200)) (hd_28 : ‖d 28‖ ≤ ‖h‖*(1/200)) :
    ‖((1/(((1:ℕ):ℂ)))*d 1 + (1/(((10:ℕ):ℂ)))*d 10 + (1/(((19:ℕ):ℂ)))*d 19) + ((1/(((28:ℕ):ℂ))) * d 28) / 2 + ((9:ℂ)/12) * ((1+h) * ((1/(((( 28:ℕ):ℂ)^2))) * d 28)) + (1/9:ℂ) * (d 28 / h)‖ ≤ (1787:ℝ)/250000 := by
  have n0 : ‖(1/(((1:ℕ):ℂ))) * d 1‖ ≤ ‖h‖*(1/200)*(1/1) := by
    simp only [norm_mul, norm_div, norm_one, Complex.norm_natCast]; norm_num; nlinarith [hd_1, norm_nonneg h]
  have n1 : ‖(1/(((10:ℕ):ℂ))) * d 10‖ ≤ ‖h‖*(1/200)*(1/10) := by
    simp only [norm_mul, norm_div, norm_one, Complex.norm_natCast]; norm_num; nlinarith [hd_10, norm_nonneg h]
  have n2 : ‖(1/(((19:ℕ):ℂ))) * d 19‖ ≤ ‖h‖*(1/200)*(1/19) := by
    simp only [norm_mul, norm_div, norm_one, Complex.norm_natCast]; norm_num; nlinarith [hd_19, norm_nonneg h]
  have nhalf : ‖((1/(((28:ℕ):ℂ))) * d 28) / 2‖ ≤ ‖h‖*(1/200)*(1/56) := by
    simp only [norm_div, norm_mul, norm_one, Complex.norm_natCast, Complex.norm_ofNat]; norm_num; nlinarith [hd_28, norm_nonneg h]
  have hb : ‖((1/(((1:ℕ):ℂ)))*d 1 + (1/(((10:ℕ):ℂ)))*d 10 + (1/(((19:ℕ):ℂ)))*d 19) + ((1/(((28:ℕ):ℂ))) * d 28) / 2 + ((9:ℂ)/12) * ((1+h) * ((1/(((( 28:ℕ):ℂ)^2))) * d 28)) + (1/9:ℂ) * (d 28 / h)‖ ≤ ‖h‖ * (1/200) * (1/1 + 1/10 + 1/19 + 1/56 + (9:ℝ)/(8*28^2)) + 1/1800 := by
    have hB2 : ‖((9:ℂ)/12) * ((1+h) * ((1/(((( 28:ℕ):ℂ)^2))) * d 28))‖ ≤ ‖h‖*(1/200)*(9:ℝ)/(8*28^2) := by
      simp only [norm_mul, norm_div, norm_one, norm_pow, Complex.norm_natCast, Complex.norm_ofNat, hs1]
      norm_num
      nlinarith [hd_28, hsR, norm_nonneg h, norm_nonneg (d 28)]
    have hpole : ‖(1/9:ℂ) * (d 28 / h)‖ ≤ 1/1800 := by
      have hhpos : 0 < ‖h‖ := norm_pos_iff.mpr hne
      have hratio : ‖d 28‖ / ‖h‖ ≤ 1/200 := by rw [div_le_iff₀ hhpos]; nlinarith [hd_28]
      simp only [norm_mul, norm_div, norm_one, Complex.norm_ofNat]
      change (1/9 : ℝ) * (‖d 28‖ / ‖h‖) ≤ 1/1800
      calc (1/9 : ℝ) * (‖d 28‖ / ‖h‖) ≤ (1/9) * (1/200) := by nlinarith
        _ = 1/1800 := by norm_num
    have t1 := norm_add_le (((1/(((1:ℕ):ℂ)))*d 1 + (1/(((10:ℕ):ℂ)))*d 10 + (1/(((19:ℕ):ℂ)))*d 19) + ((1/(((28:ℕ):ℂ))) * d 28) / 2 + ((9:ℂ)/12) * ((1+h) * ((1/(((( 28:ℕ):ℂ)^2))) * d 28))) ((1/9:ℂ) * (d 28 / h))
    have t2 := norm_add_le (((1/(((1:ℕ):ℂ)))*d 1 + (1/(((10:ℕ):ℂ)))*d 10 + (1/(((19:ℕ):ℂ)))*d 19) + ((1/(((28:ℕ):ℂ))) * d 28) / 2) (((9:ℂ)/12) * ((1+h) * ((1/(((( 28:ℕ):ℂ)^2))) * d 28)))
    have t3 := norm_add_le ((1/(((1:ℕ):ℂ)))*d 1 + (1/(((10:ℕ):ℂ)))*d 10 + (1/(((19:ℕ):ℂ)))*d 19) (((1/(((28:ℕ):ℂ))) * d 28) / 2)
    have t4 := norm_add_le ((1/(((1:ℕ):ℂ)))*d 1 + (1/(((10:ℕ):ℂ)))*d 10) ((1/(((19:ℕ):ℂ)))*d 19)
    have t5 := norm_add_le ((1/(((1:ℕ):ℂ)))*d 1) ((1/(((10:ℕ):ℂ)))*d 10)
    nlinarith [t1,t2,t3,t4,t5,n0,n1,n2,nhalf,hB2,hpole,norm_nonneg h]
  have hR' := hR
  have hh := norm_nonneg h
  nlinarith [hb, hR', hh]
theorem q9_db_2_n4k9 (h s : ℂ) (d : ℕ → ℂ)
    (hR : ‖h‖ ≤ 9/8) (hsR : ‖s‖ ≤ 3/2) (hne : h ≠ 0) (hs1 : ‖(1:ℂ)+h‖ = ‖s‖)
    (hd_2 : ‖d 2‖ ≤ ‖h‖*(1/200)) (hd_11 : ‖d 11‖ ≤ ‖h‖*(1/200)) (hd_20 : ‖d 20‖ ≤ ‖h‖*(1/200)) (hd_29 : ‖d 29‖ ≤ ‖h‖*(1/200)) :
    ‖((1/(((2:ℕ):ℂ)))*d 2 + (1/(((11:ℕ):ℂ)))*d 11 + (1/(((20:ℕ):ℂ)))*d 20) + ((1/(((29:ℕ):ℂ))) * d 29) / 2 + ((9:ℂ)/12) * ((1+h) * ((1/(((( 29:ℕ):ℂ)^2))) * d 29)) + (1/9:ℂ) * (d 29 / h)‖ ≤ (2133:ℝ)/500000 := by
  have n0 : ‖(1/(((2:ℕ):ℂ))) * d 2‖ ≤ ‖h‖*(1/200)*(1/2) := by
    simp only [norm_mul, norm_div, norm_one, Complex.norm_natCast]; norm_num; nlinarith [hd_2, norm_nonneg h]
  have n1 : ‖(1/(((11:ℕ):ℂ))) * d 11‖ ≤ ‖h‖*(1/200)*(1/11) := by
    simp only [norm_mul, norm_div, norm_one, Complex.norm_natCast]; norm_num; nlinarith [hd_11, norm_nonneg h]
  have n2 : ‖(1/(((20:ℕ):ℂ))) * d 20‖ ≤ ‖h‖*(1/200)*(1/20) := by
    simp only [norm_mul, norm_div, norm_one, Complex.norm_natCast]; norm_num; nlinarith [hd_20, norm_nonneg h]
  have nhalf : ‖((1/(((29:ℕ):ℂ))) * d 29) / 2‖ ≤ ‖h‖*(1/200)*(1/58) := by
    simp only [norm_div, norm_mul, norm_one, Complex.norm_natCast, Complex.norm_ofNat]; norm_num; nlinarith [hd_29, norm_nonneg h]
  have hb : ‖((1/(((2:ℕ):ℂ)))*d 2 + (1/(((11:ℕ):ℂ)))*d 11 + (1/(((20:ℕ):ℂ)))*d 20) + ((1/(((29:ℕ):ℂ))) * d 29) / 2 + ((9:ℂ)/12) * ((1+h) * ((1/(((( 29:ℕ):ℂ)^2))) * d 29)) + (1/9:ℂ) * (d 29 / h)‖ ≤ ‖h‖ * (1/200) * (1/2 + 1/11 + 1/20 + 1/58 + (9:ℝ)/(8*29^2)) + 1/1800 := by
    have hB2 : ‖((9:ℂ)/12) * ((1+h) * ((1/(((( 29:ℕ):ℂ)^2))) * d 29))‖ ≤ ‖h‖*(1/200)*(9:ℝ)/(8*29^2) := by
      simp only [norm_mul, norm_div, norm_one, norm_pow, Complex.norm_natCast, Complex.norm_ofNat, hs1]
      norm_num
      nlinarith [hd_29, hsR, norm_nonneg h, norm_nonneg (d 29)]
    have hpole : ‖(1/9:ℂ) * (d 29 / h)‖ ≤ 1/1800 := by
      have hhpos : 0 < ‖h‖ := norm_pos_iff.mpr hne
      have hratio : ‖d 29‖ / ‖h‖ ≤ 1/200 := by rw [div_le_iff₀ hhpos]; nlinarith [hd_29]
      simp only [norm_mul, norm_div, norm_one, Complex.norm_ofNat]
      change (1/9 : ℝ) * (‖d 29‖ / ‖h‖) ≤ 1/1800
      calc (1/9 : ℝ) * (‖d 29‖ / ‖h‖) ≤ (1/9) * (1/200) := by nlinarith
        _ = 1/1800 := by norm_num
    have t1 := norm_add_le (((1/(((2:ℕ):ℂ)))*d 2 + (1/(((11:ℕ):ℂ)))*d 11 + (1/(((20:ℕ):ℂ)))*d 20) + ((1/(((29:ℕ):ℂ))) * d 29) / 2 + ((9:ℂ)/12) * ((1+h) * ((1/(((( 29:ℕ):ℂ)^2))) * d 29))) ((1/9:ℂ) * (d 29 / h))
    have t2 := norm_add_le (((1/(((2:ℕ):ℂ)))*d 2 + (1/(((11:ℕ):ℂ)))*d 11 + (1/(((20:ℕ):ℂ)))*d 20) + ((1/(((29:ℕ):ℂ))) * d 29) / 2) (((9:ℂ)/12) * ((1+h) * ((1/(((( 29:ℕ):ℂ)^2))) * d 29)))
    have t3 := norm_add_le ((1/(((2:ℕ):ℂ)))*d 2 + (1/(((11:ℕ):ℂ)))*d 11 + (1/(((20:ℕ):ℂ)))*d 20) (((1/(((29:ℕ):ℂ))) * d 29) / 2)
    have t4 := norm_add_le ((1/(((2:ℕ):ℂ)))*d 2 + (1/(((11:ℕ):ℂ)))*d 11) ((1/(((20:ℕ):ℂ)))*d 20)
    have t5 := norm_add_le ((1/(((2:ℕ):ℂ)))*d 2) ((1/(((11:ℕ):ℂ)))*d 11)
    nlinarith [t1,t2,t3,t4,t5,n0,n1,n2,nhalf,hB2,hpole,norm_nonneg h]
  have hR' := hR
  have hh := norm_nonneg h
  nlinarith [hb, hR', hh]
theorem q9_db_4_n4k9 (h s : ℂ) (d : ℕ → ℂ)
    (hR : ‖h‖ ≤ 9/8) (hsR : ‖s‖ ≤ 3/2) (hne : h ≠ 0) (hs1 : ‖(1:ℂ)+h‖ = ‖s‖)
    (hd_4 : ‖d 4‖ ≤ ‖h‖*(1/200)) (hd_13 : ‖d 13‖ ≤ ‖h‖*(1/200)) (hd_22 : ‖d 22‖ ≤ ‖h‖*(1/200)) (hd_31 : ‖d 31‖ ≤ ‖h‖*(1/200)) :
    ‖((1/(((4:ℕ):ℂ)))*d 4 + (1/(((13:ℕ):ℂ)))*d 13 + (1/(((22:ℕ):ℂ)))*d 22) + ((1/(((31:ℕ):ℂ))) * d 31) / 2 + ((9:ℂ)/12) * ((1+h) * ((1/(((( 31:ℕ):ℂ)^2))) * d 31)) + (1/9:ℂ) * (d 31 / h)‖ ≤ (687:ℝ)/250000 := by
  have n0 : ‖(1/(((4:ℕ):ℂ))) * d 4‖ ≤ ‖h‖*(1/200)*(1/4) := by
    simp only [norm_mul, norm_div, norm_one, Complex.norm_natCast]; norm_num; nlinarith [hd_4, norm_nonneg h]
  have n1 : ‖(1/(((13:ℕ):ℂ))) * d 13‖ ≤ ‖h‖*(1/200)*(1/13) := by
    simp only [norm_mul, norm_div, norm_one, Complex.norm_natCast]; norm_num; nlinarith [hd_13, norm_nonneg h]
  have n2 : ‖(1/(((22:ℕ):ℂ))) * d 22‖ ≤ ‖h‖*(1/200)*(1/22) := by
    simp only [norm_mul, norm_div, norm_one, Complex.norm_natCast]; norm_num; nlinarith [hd_22, norm_nonneg h]
  have nhalf : ‖((1/(((31:ℕ):ℂ))) * d 31) / 2‖ ≤ ‖h‖*(1/200)*(1/62) := by
    simp only [norm_div, norm_mul, norm_one, Complex.norm_natCast, Complex.norm_ofNat]; norm_num; nlinarith [hd_31, norm_nonneg h]
  have hb : ‖((1/(((4:ℕ):ℂ)))*d 4 + (1/(((13:ℕ):ℂ)))*d 13 + (1/(((22:ℕ):ℂ)))*d 22) + ((1/(((31:ℕ):ℂ))) * d 31) / 2 + ((9:ℂ)/12) * ((1+h) * ((1/(((( 31:ℕ):ℂ)^2))) * d 31)) + (1/9:ℂ) * (d 31 / h)‖ ≤ ‖h‖ * (1/200) * (1/4 + 1/13 + 1/22 + 1/62 + (9:ℝ)/(8*31^2)) + 1/1800 := by
    have hB2 : ‖((9:ℂ)/12) * ((1+h) * ((1/(((( 31:ℕ):ℂ)^2))) * d 31))‖ ≤ ‖h‖*(1/200)*(9:ℝ)/(8*31^2) := by
      simp only [norm_mul, norm_div, norm_one, norm_pow, Complex.norm_natCast, Complex.norm_ofNat, hs1]
      norm_num
      nlinarith [hd_31, hsR, norm_nonneg h, norm_nonneg (d 31)]
    have hpole : ‖(1/9:ℂ) * (d 31 / h)‖ ≤ 1/1800 := by
      have hhpos : 0 < ‖h‖ := norm_pos_iff.mpr hne
      have hratio : ‖d 31‖ / ‖h‖ ≤ 1/200 := by rw [div_le_iff₀ hhpos]; nlinarith [hd_31]
      simp only [norm_mul, norm_div, norm_one, Complex.norm_ofNat]
      change (1/9 : ℝ) * (‖d 31‖ / ‖h‖) ≤ 1/1800
      calc (1/9 : ℝ) * (‖d 31‖ / ‖h‖) ≤ (1/9) * (1/200) := by nlinarith
        _ = 1/1800 := by norm_num
    have t1 := norm_add_le (((1/(((4:ℕ):ℂ)))*d 4 + (1/(((13:ℕ):ℂ)))*d 13 + (1/(((22:ℕ):ℂ)))*d 22) + ((1/(((31:ℕ):ℂ))) * d 31) / 2 + ((9:ℂ)/12) * ((1+h) * ((1/(((( 31:ℕ):ℂ)^2))) * d 31))) ((1/9:ℂ) * (d 31 / h))
    have t2 := norm_add_le (((1/(((4:ℕ):ℂ)))*d 4 + (1/(((13:ℕ):ℂ)))*d 13 + (1/(((22:ℕ):ℂ)))*d 22) + ((1/(((31:ℕ):ℂ))) * d 31) / 2) (((9:ℂ)/12) * ((1+h) * ((1/(((( 31:ℕ):ℂ)^2))) * d 31)))
    have t3 := norm_add_le ((1/(((4:ℕ):ℂ)))*d 4 + (1/(((13:ℕ):ℂ)))*d 13 + (1/(((22:ℕ):ℂ)))*d 22) (((1/(((31:ℕ):ℂ))) * d 31) / 2)
    have t4 := norm_add_le ((1/(((4:ℕ):ℂ)))*d 4 + (1/(((13:ℕ):ℂ)))*d 13) ((1/(((22:ℕ):ℂ)))*d 22)
    have t5 := norm_add_le ((1/(((4:ℕ):ℂ)))*d 4) ((1/(((13:ℕ):ℂ)))*d 13)
    nlinarith [t1,t2,t3,t4,t5,n0,n1,n2,nhalf,hB2,hpole,norm_nonneg h]
  have hR' := hR
  have hh := norm_nonneg h
  nlinarith [hb, hR', hh]
theorem q9_db_5_n4k9 (h s : ℂ) (d : ℕ → ℂ)
    (hR : ‖h‖ ≤ 9/8) (hsR : ‖s‖ ≤ 3/2) (hne : h ≠ 0) (hs1 : ‖(1:ℂ)+h‖ = ‖s‖)
    (hd_5 : ‖d 5‖ ≤ ‖h‖*(1/200)) (hd_14 : ‖d 14‖ ≤ ‖h‖*(1/200)) (hd_23 : ‖d 23‖ ≤ ‖h‖*(1/200)) (hd_32 : ‖d 32‖ ≤ ‖h‖*(1/200)) :
    ‖((1/(((5:ℕ):ℂ)))*d 5 + (1/(((14:ℕ):ℂ)))*d 14 + (1/(((23:ℕ):ℂ)))*d 23) + ((1/(((32:ℕ):ℂ))) * d 32) / 2 + ((9:ℂ)/12) * ((1+h) * ((1/(((( 32:ℕ):ℂ)^2))) * d 32)) + (1/9:ℂ) * (d 32 / h)‖ ≤ (2421:ℝ)/1000000 := by
  have n0 : ‖(1/(((5:ℕ):ℂ))) * d 5‖ ≤ ‖h‖*(1/200)*(1/5) := by
    simp only [norm_mul, norm_div, norm_one, Complex.norm_natCast]; norm_num; nlinarith [hd_5, norm_nonneg h]
  have n1 : ‖(1/(((14:ℕ):ℂ))) * d 14‖ ≤ ‖h‖*(1/200)*(1/14) := by
    simp only [norm_mul, norm_div, norm_one, Complex.norm_natCast]; norm_num; nlinarith [hd_14, norm_nonneg h]
  have n2 : ‖(1/(((23:ℕ):ℂ))) * d 23‖ ≤ ‖h‖*(1/200)*(1/23) := by
    simp only [norm_mul, norm_div, norm_one, Complex.norm_natCast]; norm_num; nlinarith [hd_23, norm_nonneg h]
  have nhalf : ‖((1/(((32:ℕ):ℂ))) * d 32) / 2‖ ≤ ‖h‖*(1/200)*(1/64) := by
    simp only [norm_div, norm_mul, norm_one, Complex.norm_natCast, Complex.norm_ofNat]; norm_num; nlinarith [hd_32, norm_nonneg h]
  have hb : ‖((1/(((5:ℕ):ℂ)))*d 5 + (1/(((14:ℕ):ℂ)))*d 14 + (1/(((23:ℕ):ℂ)))*d 23) + ((1/(((32:ℕ):ℂ))) * d 32) / 2 + ((9:ℂ)/12) * ((1+h) * ((1/(((( 32:ℕ):ℂ)^2))) * d 32)) + (1/9:ℂ) * (d 32 / h)‖ ≤ ‖h‖ * (1/200) * (1/5 + 1/14 + 1/23 + 1/64 + (9:ℝ)/(8*32^2)) + 1/1800 := by
    have hB2 : ‖((9:ℂ)/12) * ((1+h) * ((1/(((( 32:ℕ):ℂ)^2))) * d 32))‖ ≤ ‖h‖*(1/200)*(9:ℝ)/(8*32^2) := by
      simp only [norm_mul, norm_div, norm_one, norm_pow, Complex.norm_natCast, Complex.norm_ofNat, hs1]
      norm_num
      nlinarith [hd_32, hsR, norm_nonneg h, norm_nonneg (d 32)]
    have hpole : ‖(1/9:ℂ) * (d 32 / h)‖ ≤ 1/1800 := by
      have hhpos : 0 < ‖h‖ := norm_pos_iff.mpr hne
      have hratio : ‖d 32‖ / ‖h‖ ≤ 1/200 := by rw [div_le_iff₀ hhpos]; nlinarith [hd_32]
      simp only [norm_mul, norm_div, norm_one, Complex.norm_ofNat]
      change (1/9 : ℝ) * (‖d 32‖ / ‖h‖) ≤ 1/1800
      calc (1/9 : ℝ) * (‖d 32‖ / ‖h‖) ≤ (1/9) * (1/200) := by nlinarith
        _ = 1/1800 := by norm_num
    have t1 := norm_add_le (((1/(((5:ℕ):ℂ)))*d 5 + (1/(((14:ℕ):ℂ)))*d 14 + (1/(((23:ℕ):ℂ)))*d 23) + ((1/(((32:ℕ):ℂ))) * d 32) / 2 + ((9:ℂ)/12) * ((1+h) * ((1/(((( 32:ℕ):ℂ)^2))) * d 32))) ((1/9:ℂ) * (d 32 / h))
    have t2 := norm_add_le (((1/(((5:ℕ):ℂ)))*d 5 + (1/(((14:ℕ):ℂ)))*d 14 + (1/(((23:ℕ):ℂ)))*d 23) + ((1/(((32:ℕ):ℂ))) * d 32) / 2) (((9:ℂ)/12) * ((1+h) * ((1/(((( 32:ℕ):ℂ)^2))) * d 32)))
    have t3 := norm_add_le ((1/(((5:ℕ):ℂ)))*d 5 + (1/(((14:ℕ):ℂ)))*d 14 + (1/(((23:ℕ):ℂ)))*d 23) (((1/(((32:ℕ):ℂ))) * d 32) / 2)
    have t4 := norm_add_le ((1/(((5:ℕ):ℂ)))*d 5 + (1/(((14:ℕ):ℂ)))*d 14) ((1/(((23:ℕ):ℂ)))*d 23)
    have t5 := norm_add_le ((1/(((5:ℕ):ℂ)))*d 5) ((1/(((14:ℕ):ℂ)))*d 14)
    nlinarith [t1,t2,t3,t4,t5,n0,n1,n2,nhalf,hB2,hpole,norm_nonneg h]
  have hR' := hR
  have hh := norm_nonneg h
  nlinarith [hb, hR', hh]
theorem q9_db_7_n4k9 (h s : ℂ) (d : ℕ → ℂ)
    (hR : ‖h‖ ≤ 9/8) (hsR : ‖s‖ ≤ 3/2) (hne : h ≠ 0) (hs1 : ‖(1:ℂ)+h‖ = ‖s‖)
    (hd_7 : ‖d 7‖ ≤ ‖h‖*(1/200)) (hd_16 : ‖d 16‖ ≤ ‖h‖*(1/200)) (hd_25 : ‖d 25‖ ≤ ‖h‖*(1/200)) (hd_34 : ‖d 34‖ ≤ ‖h‖*(1/200)) :
    ‖((1/(((7:ℕ):ℂ)))*d 7 + (1/(((16:ℕ):ℂ)))*d 16 + (1/(((25:ℕ):ℂ)))*d 25) + ((1/(((34:ℕ):ℂ))) * d 34) / 2 + ((9:ℂ)/12) * ((1+h) * ((1/(((( 34:ℕ):ℂ)^2))) * d 34)) + (1/9:ℂ) * (d 34 / h)‖ ≤ (253:ℝ)/125000 := by
  have n0 : ‖(1/(((7:ℕ):ℂ))) * d 7‖ ≤ ‖h‖*(1/200)*(1/7) := by
    simp only [norm_mul, norm_div, norm_one, Complex.norm_natCast]; norm_num; nlinarith [hd_7, norm_nonneg h]
  have n1 : ‖(1/(((16:ℕ):ℂ))) * d 16‖ ≤ ‖h‖*(1/200)*(1/16) := by
    simp only [norm_mul, norm_div, norm_one, Complex.norm_natCast]; norm_num; nlinarith [hd_16, norm_nonneg h]
  have n2 : ‖(1/(((25:ℕ):ℂ))) * d 25‖ ≤ ‖h‖*(1/200)*(1/25) := by
    simp only [norm_mul, norm_div, norm_one, Complex.norm_natCast]; norm_num; nlinarith [hd_25, norm_nonneg h]
  have nhalf : ‖((1/(((34:ℕ):ℂ))) * d 34) / 2‖ ≤ ‖h‖*(1/200)*(1/68) := by
    simp only [norm_div, norm_mul, norm_one, Complex.norm_natCast, Complex.norm_ofNat]; norm_num; nlinarith [hd_34, norm_nonneg h]
  have hb : ‖((1/(((7:ℕ):ℂ)))*d 7 + (1/(((16:ℕ):ℂ)))*d 16 + (1/(((25:ℕ):ℂ)))*d 25) + ((1/(((34:ℕ):ℂ))) * d 34) / 2 + ((9:ℂ)/12) * ((1+h) * ((1/(((( 34:ℕ):ℂ)^2))) * d 34)) + (1/9:ℂ) * (d 34 / h)‖ ≤ ‖h‖ * (1/200) * (1/7 + 1/16 + 1/25 + 1/68 + (9:ℝ)/(8*34^2)) + 1/1800 := by
    have hB2 : ‖((9:ℂ)/12) * ((1+h) * ((1/(((( 34:ℕ):ℂ)^2))) * d 34))‖ ≤ ‖h‖*(1/200)*(9:ℝ)/(8*34^2) := by
      simp only [norm_mul, norm_div, norm_one, norm_pow, Complex.norm_natCast, Complex.norm_ofNat, hs1]
      norm_num
      nlinarith [hd_34, hsR, norm_nonneg h, norm_nonneg (d 34)]
    have hpole : ‖(1/9:ℂ) * (d 34 / h)‖ ≤ 1/1800 := by
      have hhpos : 0 < ‖h‖ := norm_pos_iff.mpr hne
      have hratio : ‖d 34‖ / ‖h‖ ≤ 1/200 := by rw [div_le_iff₀ hhpos]; nlinarith [hd_34]
      simp only [norm_mul, norm_div, norm_one, Complex.norm_ofNat]
      change (1/9 : ℝ) * (‖d 34‖ / ‖h‖) ≤ 1/1800
      calc (1/9 : ℝ) * (‖d 34‖ / ‖h‖) ≤ (1/9) * (1/200) := by nlinarith
        _ = 1/1800 := by norm_num
    have t1 := norm_add_le (((1/(((7:ℕ):ℂ)))*d 7 + (1/(((16:ℕ):ℂ)))*d 16 + (1/(((25:ℕ):ℂ)))*d 25) + ((1/(((34:ℕ):ℂ))) * d 34) / 2 + ((9:ℂ)/12) * ((1+h) * ((1/(((( 34:ℕ):ℂ)^2))) * d 34))) ((1/9:ℂ) * (d 34 / h))
    have t2 := norm_add_le (((1/(((7:ℕ):ℂ)))*d 7 + (1/(((16:ℕ):ℂ)))*d 16 + (1/(((25:ℕ):ℂ)))*d 25) + ((1/(((34:ℕ):ℂ))) * d 34) / 2) (((9:ℂ)/12) * ((1+h) * ((1/(((( 34:ℕ):ℂ)^2))) * d 34)))
    have t3 := norm_add_le ((1/(((7:ℕ):ℂ)))*d 7 + (1/(((16:ℕ):ℂ)))*d 16 + (1/(((25:ℕ):ℂ)))*d 25) (((1/(((34:ℕ):ℂ))) * d 34) / 2)
    have t4 := norm_add_le ((1/(((7:ℕ):ℂ)))*d 7 + (1/(((16:ℕ):ℂ)))*d 16) ((1/(((25:ℕ):ℂ)))*d 25)
    have t5 := norm_add_le ((1/(((7:ℕ):ℂ)))*d 7) ((1/(((16:ℕ):ℂ)))*d 16)
    nlinarith [t1,t2,t3,t4,t5,n0,n1,n2,nhalf,hB2,hpole,norm_nonneg h]
  have hR' := hR
  have hh := norm_nonneg h
  nlinarith [hb, hR', hh]
theorem q9_db_8_n4k9 (h s : ℂ) (d : ℕ → ℂ)
    (hR : ‖h‖ ≤ 9/8) (hsR : ‖s‖ ≤ 3/2) (hne : h ≠ 0) (hs1 : ‖(1:ℂ)+h‖ = ‖s‖)
    (hd_8 : ‖d 8‖ ≤ ‖h‖*(1/200)) (hd_17 : ‖d 17‖ ≤ ‖h‖*(1/200)) (hd_26 : ‖d 26‖ ≤ ‖h‖*(1/200)) (hd_35 : ‖d 35‖ ≤ ‖h‖*(1/200)) :
    ‖((1/(((8:ℕ):ℂ)))*d 8 + (1/(((17:ℕ):ℂ)))*d 17 + (1/(((26:ℕ):ℂ)))*d 26) + ((1/(((35:ℕ):ℂ))) * d 35) / 2 + ((9:ℂ)/12) * ((1+h) * ((1/(((( 35:ℕ):ℂ)^2))) * d 35)) + (1/9:ℂ) * (d 35 / h)‖ ≤ (473:ℝ)/250000 := by
  have n0 : ‖(1/(((8:ℕ):ℂ))) * d 8‖ ≤ ‖h‖*(1/200)*(1/8) := by
    simp only [norm_mul, norm_div, norm_one, Complex.norm_natCast]; norm_num; nlinarith [hd_8, norm_nonneg h]
  have n1 : ‖(1/(((17:ℕ):ℂ))) * d 17‖ ≤ ‖h‖*(1/200)*(1/17) := by
    simp only [norm_mul, norm_div, norm_one, Complex.norm_natCast]; norm_num; nlinarith [hd_17, norm_nonneg h]
  have n2 : ‖(1/(((26:ℕ):ℂ))) * d 26‖ ≤ ‖h‖*(1/200)*(1/26) := by
    simp only [norm_mul, norm_div, norm_one, Complex.norm_natCast]; norm_num; nlinarith [hd_26, norm_nonneg h]
  have nhalf : ‖((1/(((35:ℕ):ℂ))) * d 35) / 2‖ ≤ ‖h‖*(1/200)*(1/70) := by
    simp only [norm_div, norm_mul, norm_one, Complex.norm_natCast, Complex.norm_ofNat]; norm_num; nlinarith [hd_35, norm_nonneg h]
  have hb : ‖((1/(((8:ℕ):ℂ)))*d 8 + (1/(((17:ℕ):ℂ)))*d 17 + (1/(((26:ℕ):ℂ)))*d 26) + ((1/(((35:ℕ):ℂ))) * d 35) / 2 + ((9:ℂ)/12) * ((1+h) * ((1/(((( 35:ℕ):ℂ)^2))) * d 35)) + (1/9:ℂ) * (d 35 / h)‖ ≤ ‖h‖ * (1/200) * (1/8 + 1/17 + 1/26 + 1/70 + (9:ℝ)/(8*35^2)) + 1/1800 := by
    have hB2 : ‖((9:ℂ)/12) * ((1+h) * ((1/(((( 35:ℕ):ℂ)^2))) * d 35))‖ ≤ ‖h‖*(1/200)*(9:ℝ)/(8*35^2) := by
      simp only [norm_mul, norm_div, norm_one, norm_pow, Complex.norm_natCast, Complex.norm_ofNat, hs1]
      norm_num
      nlinarith [hd_35, hsR, norm_nonneg h, norm_nonneg (d 35)]
    have hpole : ‖(1/9:ℂ) * (d 35 / h)‖ ≤ 1/1800 := by
      have hhpos : 0 < ‖h‖ := norm_pos_iff.mpr hne
      have hratio : ‖d 35‖ / ‖h‖ ≤ 1/200 := by rw [div_le_iff₀ hhpos]; nlinarith [hd_35]
      simp only [norm_mul, norm_div, norm_one, Complex.norm_ofNat]
      change (1/9 : ℝ) * (‖d 35‖ / ‖h‖) ≤ 1/1800
      calc (1/9 : ℝ) * (‖d 35‖ / ‖h‖) ≤ (1/9) * (1/200) := by nlinarith
        _ = 1/1800 := by norm_num
    have t1 := norm_add_le (((1/(((8:ℕ):ℂ)))*d 8 + (1/(((17:ℕ):ℂ)))*d 17 + (1/(((26:ℕ):ℂ)))*d 26) + ((1/(((35:ℕ):ℂ))) * d 35) / 2 + ((9:ℂ)/12) * ((1+h) * ((1/(((( 35:ℕ):ℂ)^2))) * d 35))) ((1/9:ℂ) * (d 35 / h))
    have t2 := norm_add_le (((1/(((8:ℕ):ℂ)))*d 8 + (1/(((17:ℕ):ℂ)))*d 17 + (1/(((26:ℕ):ℂ)))*d 26) + ((1/(((35:ℕ):ℂ))) * d 35) / 2) (((9:ℂ)/12) * ((1+h) * ((1/(((( 35:ℕ):ℂ)^2))) * d 35)))
    have t3 := norm_add_le ((1/(((8:ℕ):ℂ)))*d 8 + (1/(((17:ℕ):ℂ)))*d 17 + (1/(((26:ℕ):ℂ)))*d 26) (((1/(((35:ℕ):ℂ))) * d 35) / 2)
    have t4 := norm_add_le ((1/(((8:ℕ):ℂ)))*d 8 + (1/(((17:ℕ):ℂ)))*d 17) ((1/(((26:ℕ):ℂ)))*d 26)
    have t5 := norm_add_le ((1/(((8:ℕ):ℂ)))*d 8) ((1/(((17:ℕ):ℂ)))*d 17)
    nlinarith [t1,t2,t3,t4,t5,n0,n1,n2,nhalf,hB2,hpole,norm_nonneg h]
  have hR' := hR
  have hh := norm_nonneg h
  nlinarith [hb, hR', hh]
end LeanLab.HelfgottMajor.Feed1127LowZeroEMHalf
