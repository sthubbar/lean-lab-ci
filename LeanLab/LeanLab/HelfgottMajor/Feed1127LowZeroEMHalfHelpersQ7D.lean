import Mathlib.NumberTheory.LSeries.DirichletContinuation
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Calculus.Deriv.Star
import Mathlib.Analysis.Complex.ExponentialBounds
namespace LeanLab.HelfgottMajor.Feed1127LowZeroEMHalf
open Complex
set_option maxRecDepth 100000
set_option maxHeartbeats 100000000
set_option Elab.async false
theorem q7_db_1_t5w8 (h s : ℂ) (d : ℕ → ℂ)
    (hR : ‖h‖ ≤ 9/8) (hsR : ‖s‖ ≤ 3/2) (hne : h ≠ 0) (hs1 : ‖(1:ℂ)+h‖ = ‖s‖)
    (hd_1 : ‖d 1‖ ≤ ‖h‖*(1/200)) (hd_8 : ‖d 8‖ ≤ ‖h‖*(1/200)) (hd_15 : ‖d 15‖ ≤ ‖h‖*(1/200)) (hd_22 : ‖d 22‖ ≤ ‖h‖*(1/200)) :
    ‖((1/(((1:ℕ):ℂ)))*d 1 + (1/(((8:ℕ):ℂ)))*d 8 + (1/(((15:ℕ):ℂ)))*d 15) + ((1/(((22:ℕ):ℂ))) * d 22) / 2 + ((7:ℂ)/12) * ((1+h) * ((1/(((( 22:ℕ):ℂ)^2))) * d 22)) + (1/7:ℂ) * (d 22 / h)‖ ≤ (1889:ℝ)/250000 := by
  have n0 : ‖(1/(((1:ℕ):ℂ))) * d 1‖ ≤ ‖h‖*(1/200)*(1/1) := by
    simp only [norm_mul, norm_div, norm_one, Complex.norm_natCast]; norm_num; nlinarith [hd_1, norm_nonneg h]
  have n1 : ‖(1/(((8:ℕ):ℂ))) * d 8‖ ≤ ‖h‖*(1/200)*(1/8) := by
    simp only [norm_mul, norm_div, norm_one, Complex.norm_natCast]; norm_num; nlinarith [hd_8, norm_nonneg h]
  have n2 : ‖(1/(((15:ℕ):ℂ))) * d 15‖ ≤ ‖h‖*(1/200)*(1/15) := by
    simp only [norm_mul, norm_div, norm_one, Complex.norm_natCast]; norm_num; nlinarith [hd_15, norm_nonneg h]
  have nhalf : ‖((1/(((22:ℕ):ℂ))) * d 22) / 2‖ ≤ ‖h‖*(1/200)*(1/44) := by
    simp only [norm_div, norm_mul, norm_one, Complex.norm_natCast, Complex.norm_ofNat]; norm_num; nlinarith [hd_22, norm_nonneg h]
  have hb : ‖((1/(((1:ℕ):ℂ)))*d 1 + (1/(((8:ℕ):ℂ)))*d 8 + (1/(((15:ℕ):ℂ)))*d 15) + ((1/(((22:ℕ):ℂ))) * d 22) / 2 + ((7:ℂ)/12) * ((1+h) * ((1/(((( 22:ℕ):ℂ)^2))) * d 22)) + (1/7:ℂ) * (d 22 / h)‖ ≤ ‖h‖ * (1/200) * (1/1 + 1/8 + 1/15 + 1/44 + (7:ℝ)/(8*22^2)) + 1/1400 := by
    have hB2 : ‖((7:ℂ)/12) * ((1+h) * ((1/(((( 22:ℕ):ℂ)^2))) * d 22))‖ ≤ ‖h‖*(1/200)*(7:ℝ)/(8*22^2) := by
      simp only [norm_mul, norm_div, norm_one, norm_pow, Complex.norm_natCast, Complex.norm_ofNat, hs1]
      norm_num
      nlinarith [hd_22, hsR, norm_nonneg h, norm_nonneg (d 22)]
    have hpole : ‖(1/7:ℂ) * (d 22 / h)‖ ≤ 1/1400 := by
      have hhpos : 0 < ‖h‖ := norm_pos_iff.mpr hne
      have hratio : ‖d 22‖ / ‖h‖ ≤ 1/200 := by rw [div_le_iff₀ hhpos]; nlinarith [hd_22]
      simp only [norm_mul, norm_div, norm_one, Complex.norm_ofNat]
      change (1/7 : ℝ) * (‖d 22‖ / ‖h‖) ≤ 1/1400
      calc (1/7 : ℝ) * (‖d 22‖ / ‖h‖) ≤ (1/7) * (1/200) := by nlinarith
        _ = 1/1400 := by norm_num
    have t1 := norm_add_le (((1/(((1:ℕ):ℂ)))*d 1 + (1/(((8:ℕ):ℂ)))*d 8 + (1/(((15:ℕ):ℂ)))*d 15) + ((1/(((22:ℕ):ℂ))) * d 22) / 2 + ((7:ℂ)/12) * ((1+h) * ((1/(((( 22:ℕ):ℂ)^2))) * d 22))) ((1/7:ℂ) * (d 22 / h))
    have t2 := norm_add_le (((1/(((1:ℕ):ℂ)))*d 1 + (1/(((8:ℕ):ℂ)))*d 8 + (1/(((15:ℕ):ℂ)))*d 15) + ((1/(((22:ℕ):ℂ))) * d 22) / 2) (((7:ℂ)/12) * ((1+h) * ((1/(((( 22:ℕ):ℂ)^2))) * d 22)))
    have t3 := norm_add_le ((1/(((1:ℕ):ℂ)))*d 1 + (1/(((8:ℕ):ℂ)))*d 8 + (1/(((15:ℕ):ℂ)))*d 15) (((1/(((22:ℕ):ℂ))) * d 22) / 2)
    have t4 := norm_add_le ((1/(((1:ℕ):ℂ)))*d 1 + (1/(((8:ℕ):ℂ)))*d 8) ((1/(((15:ℕ):ℂ)))*d 15)
    have t5 := norm_add_le ((1/(((1:ℕ):ℂ)))*d 1) ((1/(((8:ℕ):ℂ)))*d 8)
    nlinarith [t1,t2,t3,t4,t5,n0,n1,n2,nhalf,hB2,hpole,norm_nonneg h]
  have hR' := hR
  have hh := norm_nonneg h
  nlinarith [hb, hR', hh]
theorem q7_db_2_t5w8 (h s : ℂ) (d : ℕ → ℂ)
    (hR : ‖h‖ ≤ 9/8) (hsR : ‖s‖ ≤ 3/2) (hne : h ≠ 0) (hs1 : ‖(1:ℂ)+h‖ = ‖s‖)
    (hd_2 : ‖d 2‖ ≤ ‖h‖*(1/200)) (hd_9 : ‖d 9‖ ≤ ‖h‖*(1/200)) (hd_16 : ‖d 16‖ ≤ ‖h‖*(1/200)) (hd_23 : ‖d 23‖ ≤ ‖h‖*(1/200)) :
    ‖((1/(((2:ℕ):ℂ)))*d 2 + (1/(((9:ℕ):ℂ)))*d 9 + (1/(((16:ℕ):ℂ)))*d 16) + ((1/(((23:ℕ):ℂ))) * d 23) / 2 + ((7:ℂ)/12) * ((1+h) * ((1/(((( 23:ℕ):ℂ)^2))) * d 23)) + (1/7:ℂ) * (d 23 / h)‖ ≤ (927:ℝ)/200000 := by
  have n0 : ‖(1/(((2:ℕ):ℂ))) * d 2‖ ≤ ‖h‖*(1/200)*(1/2) := by
    simp only [norm_mul, norm_div, norm_one, Complex.norm_natCast]; norm_num; nlinarith [hd_2, norm_nonneg h]
  have n1 : ‖(1/(((9:ℕ):ℂ))) * d 9‖ ≤ ‖h‖*(1/200)*(1/9) := by
    simp only [norm_mul, norm_div, norm_one, Complex.norm_natCast]; norm_num; nlinarith [hd_9, norm_nonneg h]
  have n2 : ‖(1/(((16:ℕ):ℂ))) * d 16‖ ≤ ‖h‖*(1/200)*(1/16) := by
    simp only [norm_mul, norm_div, norm_one, Complex.norm_natCast]; norm_num; nlinarith [hd_16, norm_nonneg h]
  have nhalf : ‖((1/(((23:ℕ):ℂ))) * d 23) / 2‖ ≤ ‖h‖*(1/200)*(1/46) := by
    simp only [norm_div, norm_mul, norm_one, Complex.norm_natCast, Complex.norm_ofNat]; norm_num; nlinarith [hd_23, norm_nonneg h]
  have hb : ‖((1/(((2:ℕ):ℂ)))*d 2 + (1/(((9:ℕ):ℂ)))*d 9 + (1/(((16:ℕ):ℂ)))*d 16) + ((1/(((23:ℕ):ℂ))) * d 23) / 2 + ((7:ℂ)/12) * ((1+h) * ((1/(((( 23:ℕ):ℂ)^2))) * d 23)) + (1/7:ℂ) * (d 23 / h)‖ ≤ ‖h‖ * (1/200) * (1/2 + 1/9 + 1/16 + 1/46 + (7:ℝ)/(8*23^2)) + 1/1400 := by
    have hB2 : ‖((7:ℂ)/12) * ((1+h) * ((1/(((( 23:ℕ):ℂ)^2))) * d 23))‖ ≤ ‖h‖*(1/200)*(7:ℝ)/(8*23^2) := by
      simp only [norm_mul, norm_div, norm_one, norm_pow, Complex.norm_natCast, Complex.norm_ofNat, hs1]
      norm_num
      nlinarith [hd_23, hsR, norm_nonneg h, norm_nonneg (d 23)]
    have hpole : ‖(1/7:ℂ) * (d 23 / h)‖ ≤ 1/1400 := by
      have hhpos : 0 < ‖h‖ := norm_pos_iff.mpr hne
      have hratio : ‖d 23‖ / ‖h‖ ≤ 1/200 := by rw [div_le_iff₀ hhpos]; nlinarith [hd_23]
      simp only [norm_mul, norm_div, norm_one, Complex.norm_ofNat]
      change (1/7 : ℝ) * (‖d 23‖ / ‖h‖) ≤ 1/1400
      calc (1/7 : ℝ) * (‖d 23‖ / ‖h‖) ≤ (1/7) * (1/200) := by nlinarith
        _ = 1/1400 := by norm_num
    have t1 := norm_add_le (((1/(((2:ℕ):ℂ)))*d 2 + (1/(((9:ℕ):ℂ)))*d 9 + (1/(((16:ℕ):ℂ)))*d 16) + ((1/(((23:ℕ):ℂ))) * d 23) / 2 + ((7:ℂ)/12) * ((1+h) * ((1/(((( 23:ℕ):ℂ)^2))) * d 23))) ((1/7:ℂ) * (d 23 / h))
    have t2 := norm_add_le (((1/(((2:ℕ):ℂ)))*d 2 + (1/(((9:ℕ):ℂ)))*d 9 + (1/(((16:ℕ):ℂ)))*d 16) + ((1/(((23:ℕ):ℂ))) * d 23) / 2) (((7:ℂ)/12) * ((1+h) * ((1/(((( 23:ℕ):ℂ)^2))) * d 23)))
    have t3 := norm_add_le ((1/(((2:ℕ):ℂ)))*d 2 + (1/(((9:ℕ):ℂ)))*d 9 + (1/(((16:ℕ):ℂ)))*d 16) (((1/(((23:ℕ):ℂ))) * d 23) / 2)
    have t4 := norm_add_le ((1/(((2:ℕ):ℂ)))*d 2 + (1/(((9:ℕ):ℂ)))*d 9) ((1/(((16:ℕ):ℂ)))*d 16)
    have t5 := norm_add_le ((1/(((2:ℕ):ℂ)))*d 2) ((1/(((9:ℕ):ℂ)))*d 9)
    nlinarith [t1,t2,t3,t4,t5,n0,n1,n2,nhalf,hB2,hpole,norm_nonneg h]
  have hR' := hR
  have hh := norm_nonneg h
  nlinarith [hb, hR', hh]
theorem q7_db_3_t5w8 (h s : ℂ) (d : ℕ → ℂ)
    (hR : ‖h‖ ≤ 9/8) (hsR : ‖s‖ ≤ 3/2) (hne : h ≠ 0) (hs1 : ‖(1:ℂ)+h‖ = ‖s‖)
    (hd_3 : ‖d 3‖ ≤ ‖h‖*(1/200)) (hd_10 : ‖d 10‖ ≤ ‖h‖*(1/200)) (hd_17 : ‖d 17‖ ≤ ‖h‖*(1/200)) (hd_24 : ‖d 24‖ ≤ ‖h‖*(1/200)) :
    ‖((1/(((3:ℕ):ℂ)))*d 3 + (1/(((10:ℕ):ℂ)))*d 10 + (1/(((17:ℕ):ℂ)))*d 17) + ((1/(((24:ℕ):ℂ))) * d 24) / 2 + ((7:ℂ)/12) * ((1+h) * ((1/(((( 24:ℕ):ℂ)^2))) * d 24)) + (1/7:ℂ) * (d 24 / h)‖ ≤ (3609:ℝ)/1000000 := by
  have n0 : ‖(1/(((3:ℕ):ℂ))) * d 3‖ ≤ ‖h‖*(1/200)*(1/3) := by
    simp only [norm_mul, norm_div, norm_one, Complex.norm_natCast]; norm_num; nlinarith [hd_3, norm_nonneg h]
  have n1 : ‖(1/(((10:ℕ):ℂ))) * d 10‖ ≤ ‖h‖*(1/200)*(1/10) := by
    simp only [norm_mul, norm_div, norm_one, Complex.norm_natCast]; norm_num; nlinarith [hd_10, norm_nonneg h]
  have n2 : ‖(1/(((17:ℕ):ℂ))) * d 17‖ ≤ ‖h‖*(1/200)*(1/17) := by
    simp only [norm_mul, norm_div, norm_one, Complex.norm_natCast]; norm_num; nlinarith [hd_17, norm_nonneg h]
  have nhalf : ‖((1/(((24:ℕ):ℂ))) * d 24) / 2‖ ≤ ‖h‖*(1/200)*(1/48) := by
    simp only [norm_div, norm_mul, norm_one, Complex.norm_natCast, Complex.norm_ofNat]; norm_num; nlinarith [hd_24, norm_nonneg h]
  have hb : ‖((1/(((3:ℕ):ℂ)))*d 3 + (1/(((10:ℕ):ℂ)))*d 10 + (1/(((17:ℕ):ℂ)))*d 17) + ((1/(((24:ℕ):ℂ))) * d 24) / 2 + ((7:ℂ)/12) * ((1+h) * ((1/(((( 24:ℕ):ℂ)^2))) * d 24)) + (1/7:ℂ) * (d 24 / h)‖ ≤ ‖h‖ * (1/200) * (1/3 + 1/10 + 1/17 + 1/48 + (7:ℝ)/(8*24^2)) + 1/1400 := by
    have hB2 : ‖((7:ℂ)/12) * ((1+h) * ((1/(((( 24:ℕ):ℂ)^2))) * d 24))‖ ≤ ‖h‖*(1/200)*(7:ℝ)/(8*24^2) := by
      simp only [norm_mul, norm_div, norm_one, norm_pow, Complex.norm_natCast, Complex.norm_ofNat, hs1]
      norm_num
      nlinarith [hd_24, hsR, norm_nonneg h, norm_nonneg (d 24)]
    have hpole : ‖(1/7:ℂ) * (d 24 / h)‖ ≤ 1/1400 := by
      have hhpos : 0 < ‖h‖ := norm_pos_iff.mpr hne
      have hratio : ‖d 24‖ / ‖h‖ ≤ 1/200 := by rw [div_le_iff₀ hhpos]; nlinarith [hd_24]
      simp only [norm_mul, norm_div, norm_one, Complex.norm_ofNat]
      change (1/7 : ℝ) * (‖d 24‖ / ‖h‖) ≤ 1/1400
      calc (1/7 : ℝ) * (‖d 24‖ / ‖h‖) ≤ (1/7) * (1/200) := by nlinarith
        _ = 1/1400 := by norm_num
    have t1 := norm_add_le (((1/(((3:ℕ):ℂ)))*d 3 + (1/(((10:ℕ):ℂ)))*d 10 + (1/(((17:ℕ):ℂ)))*d 17) + ((1/(((24:ℕ):ℂ))) * d 24) / 2 + ((7:ℂ)/12) * ((1+h) * ((1/(((( 24:ℕ):ℂ)^2))) * d 24))) ((1/7:ℂ) * (d 24 / h))
    have t2 := norm_add_le (((1/(((3:ℕ):ℂ)))*d 3 + (1/(((10:ℕ):ℂ)))*d 10 + (1/(((17:ℕ):ℂ)))*d 17) + ((1/(((24:ℕ):ℂ))) * d 24) / 2) (((7:ℂ)/12) * ((1+h) * ((1/(((( 24:ℕ):ℂ)^2))) * d 24)))
    have t3 := norm_add_le ((1/(((3:ℕ):ℂ)))*d 3 + (1/(((10:ℕ):ℂ)))*d 10 + (1/(((17:ℕ):ℂ)))*d 17) (((1/(((24:ℕ):ℂ))) * d 24) / 2)
    have t4 := norm_add_le ((1/(((3:ℕ):ℂ)))*d 3 + (1/(((10:ℕ):ℂ)))*d 10) ((1/(((17:ℕ):ℂ)))*d 17)
    have t5 := norm_add_le ((1/(((3:ℕ):ℂ)))*d 3) ((1/(((10:ℕ):ℂ)))*d 10)
    nlinarith [t1,t2,t3,t4,t5,n0,n1,n2,nhalf,hB2,hpole,norm_nonneg h]
  have hR' := hR
  have hh := norm_nonneg h
  nlinarith [hb, hR', hh]
theorem q7_db_4_t5w8 (h s : ℂ) (d : ℕ → ℂ)
    (hR : ‖h‖ ≤ 9/8) (hsR : ‖s‖ ≤ 3/2) (hne : h ≠ 0) (hs1 : ‖(1:ℂ)+h‖ = ‖s‖)
    (hd_4 : ‖d 4‖ ≤ ‖h‖*(1/200)) (hd_11 : ‖d 11‖ ≤ ‖h‖*(1/200)) (hd_18 : ‖d 18‖ ≤ ‖h‖*(1/200)) (hd_25 : ‖d 25‖ ≤ ‖h‖*(1/200)) :
    ‖((1/(((4:ℕ):ℂ)))*d 4 + (1/(((11:ℕ):ℂ)))*d 11 + (1/(((18:ℕ):ℂ)))*d 18) + ((1/(((25:ℕ):ℂ))) * d 25) / 2 + ((7:ℂ)/12) * ((1+h) * ((1/(((( 25:ℕ):ℂ)^2))) * d 25)) + (1/7:ℂ) * (d 25 / h)‖ ≤ (613:ℝ)/200000 := by
  have n0 : ‖(1/(((4:ℕ):ℂ))) * d 4‖ ≤ ‖h‖*(1/200)*(1/4) := by
    simp only [norm_mul, norm_div, norm_one, Complex.norm_natCast]; norm_num; nlinarith [hd_4, norm_nonneg h]
  have n1 : ‖(1/(((11:ℕ):ℂ))) * d 11‖ ≤ ‖h‖*(1/200)*(1/11) := by
    simp only [norm_mul, norm_div, norm_one, Complex.norm_natCast]; norm_num; nlinarith [hd_11, norm_nonneg h]
  have n2 : ‖(1/(((18:ℕ):ℂ))) * d 18‖ ≤ ‖h‖*(1/200)*(1/18) := by
    simp only [norm_mul, norm_div, norm_one, Complex.norm_natCast]; norm_num; nlinarith [hd_18, norm_nonneg h]
  have nhalf : ‖((1/(((25:ℕ):ℂ))) * d 25) / 2‖ ≤ ‖h‖*(1/200)*(1/50) := by
    simp only [norm_div, norm_mul, norm_one, Complex.norm_natCast, Complex.norm_ofNat]; norm_num; nlinarith [hd_25, norm_nonneg h]
  have hb : ‖((1/(((4:ℕ):ℂ)))*d 4 + (1/(((11:ℕ):ℂ)))*d 11 + (1/(((18:ℕ):ℂ)))*d 18) + ((1/(((25:ℕ):ℂ))) * d 25) / 2 + ((7:ℂ)/12) * ((1+h) * ((1/(((( 25:ℕ):ℂ)^2))) * d 25)) + (1/7:ℂ) * (d 25 / h)‖ ≤ ‖h‖ * (1/200) * (1/4 + 1/11 + 1/18 + 1/50 + (7:ℝ)/(8*25^2)) + 1/1400 := by
    have hB2 : ‖((7:ℂ)/12) * ((1+h) * ((1/(((( 25:ℕ):ℂ)^2))) * d 25))‖ ≤ ‖h‖*(1/200)*(7:ℝ)/(8*25^2) := by
      simp only [norm_mul, norm_div, norm_one, norm_pow, Complex.norm_natCast, Complex.norm_ofNat, hs1]
      norm_num
      nlinarith [hd_25, hsR, norm_nonneg h, norm_nonneg (d 25)]
    have hpole : ‖(1/7:ℂ) * (d 25 / h)‖ ≤ 1/1400 := by
      have hhpos : 0 < ‖h‖ := norm_pos_iff.mpr hne
      have hratio : ‖d 25‖ / ‖h‖ ≤ 1/200 := by rw [div_le_iff₀ hhpos]; nlinarith [hd_25]
      simp only [norm_mul, norm_div, norm_one, Complex.norm_ofNat]
      change (1/7 : ℝ) * (‖d 25‖ / ‖h‖) ≤ 1/1400
      calc (1/7 : ℝ) * (‖d 25‖ / ‖h‖) ≤ (1/7) * (1/200) := by nlinarith
        _ = 1/1400 := by norm_num
    have t1 := norm_add_le (((1/(((4:ℕ):ℂ)))*d 4 + (1/(((11:ℕ):ℂ)))*d 11 + (1/(((18:ℕ):ℂ)))*d 18) + ((1/(((25:ℕ):ℂ))) * d 25) / 2 + ((7:ℂ)/12) * ((1+h) * ((1/(((( 25:ℕ):ℂ)^2))) * d 25))) ((1/7:ℂ) * (d 25 / h))
    have t2 := norm_add_le (((1/(((4:ℕ):ℂ)))*d 4 + (1/(((11:ℕ):ℂ)))*d 11 + (1/(((18:ℕ):ℂ)))*d 18) + ((1/(((25:ℕ):ℂ))) * d 25) / 2) (((7:ℂ)/12) * ((1+h) * ((1/(((( 25:ℕ):ℂ)^2))) * d 25)))
    have t3 := norm_add_le ((1/(((4:ℕ):ℂ)))*d 4 + (1/(((11:ℕ):ℂ)))*d 11 + (1/(((18:ℕ):ℂ)))*d 18) (((1/(((25:ℕ):ℂ))) * d 25) / 2)
    have t4 := norm_add_le ((1/(((4:ℕ):ℂ)))*d 4 + (1/(((11:ℕ):ℂ)))*d 11) ((1/(((18:ℕ):ℂ)))*d 18)
    have t5 := norm_add_le ((1/(((4:ℕ):ℂ)))*d 4) ((1/(((11:ℕ):ℂ)))*d 11)
    nlinarith [t1,t2,t3,t4,t5,n0,n1,n2,nhalf,hB2,hpole,norm_nonneg h]
  have hR' := hR
  have hh := norm_nonneg h
  nlinarith [hb, hR', hh]
theorem q7_db_5_t5w8 (h s : ℂ) (d : ℕ → ℂ)
    (hR : ‖h‖ ≤ 9/8) (hsR : ‖s‖ ≤ 3/2) (hne : h ≠ 0) (hs1 : ‖(1:ℂ)+h‖ = ‖s‖)
    (hd_5 : ‖d 5‖ ≤ ‖h‖*(1/200)) (hd_12 : ‖d 12‖ ≤ ‖h‖*(1/200)) (hd_19 : ‖d 19‖ ≤ ‖h‖*(1/200)) (hd_26 : ‖d 26‖ ≤ ‖h‖*(1/200)) :
    ‖((1/(((5:ℕ):ℂ)))*d 5 + (1/(((12:ℕ):ℂ)))*d 12 + (1/(((19:ℕ):ℂ)))*d 19) + ((1/(((26:ℕ):ℂ))) * d 26) / 2 + ((7:ℂ)/12) * ((1+h) * ((1/(((( 26:ℕ):ℂ)^2))) * d 26)) + (1/7:ℂ) * (d 26 / h)‖ ≤ (17:ℝ)/6250 := by
  have n0 : ‖(1/(((5:ℕ):ℂ))) * d 5‖ ≤ ‖h‖*(1/200)*(1/5) := by
    simp only [norm_mul, norm_div, norm_one, Complex.norm_natCast]; norm_num; nlinarith [hd_5, norm_nonneg h]
  have n1 : ‖(1/(((12:ℕ):ℂ))) * d 12‖ ≤ ‖h‖*(1/200)*(1/12) := by
    simp only [norm_mul, norm_div, norm_one, Complex.norm_natCast]; norm_num; nlinarith [hd_12, norm_nonneg h]
  have n2 : ‖(1/(((19:ℕ):ℂ))) * d 19‖ ≤ ‖h‖*(1/200)*(1/19) := by
    simp only [norm_mul, norm_div, norm_one, Complex.norm_natCast]; norm_num; nlinarith [hd_19, norm_nonneg h]
  have nhalf : ‖((1/(((26:ℕ):ℂ))) * d 26) / 2‖ ≤ ‖h‖*(1/200)*(1/52) := by
    simp only [norm_div, norm_mul, norm_one, Complex.norm_natCast, Complex.norm_ofNat]; norm_num; nlinarith [hd_26, norm_nonneg h]
  have hb : ‖((1/(((5:ℕ):ℂ)))*d 5 + (1/(((12:ℕ):ℂ)))*d 12 + (1/(((19:ℕ):ℂ)))*d 19) + ((1/(((26:ℕ):ℂ))) * d 26) / 2 + ((7:ℂ)/12) * ((1+h) * ((1/(((( 26:ℕ):ℂ)^2))) * d 26)) + (1/7:ℂ) * (d 26 / h)‖ ≤ ‖h‖ * (1/200) * (1/5 + 1/12 + 1/19 + 1/52 + (7:ℝ)/(8*26^2)) + 1/1400 := by
    have hB2 : ‖((7:ℂ)/12) * ((1+h) * ((1/(((( 26:ℕ):ℂ)^2))) * d 26))‖ ≤ ‖h‖*(1/200)*(7:ℝ)/(8*26^2) := by
      simp only [norm_mul, norm_div, norm_one, norm_pow, Complex.norm_natCast, Complex.norm_ofNat, hs1]
      norm_num
      nlinarith [hd_26, hsR, norm_nonneg h, norm_nonneg (d 26)]
    have hpole : ‖(1/7:ℂ) * (d 26 / h)‖ ≤ 1/1400 := by
      have hhpos : 0 < ‖h‖ := norm_pos_iff.mpr hne
      have hratio : ‖d 26‖ / ‖h‖ ≤ 1/200 := by rw [div_le_iff₀ hhpos]; nlinarith [hd_26]
      simp only [norm_mul, norm_div, norm_one, Complex.norm_ofNat]
      change (1/7 : ℝ) * (‖d 26‖ / ‖h‖) ≤ 1/1400
      calc (1/7 : ℝ) * (‖d 26‖ / ‖h‖) ≤ (1/7) * (1/200) := by nlinarith
        _ = 1/1400 := by norm_num
    have t1 := norm_add_le (((1/(((5:ℕ):ℂ)))*d 5 + (1/(((12:ℕ):ℂ)))*d 12 + (1/(((19:ℕ):ℂ)))*d 19) + ((1/(((26:ℕ):ℂ))) * d 26) / 2 + ((7:ℂ)/12) * ((1+h) * ((1/(((( 26:ℕ):ℂ)^2))) * d 26))) ((1/7:ℂ) * (d 26 / h))
    have t2 := norm_add_le (((1/(((5:ℕ):ℂ)))*d 5 + (1/(((12:ℕ):ℂ)))*d 12 + (1/(((19:ℕ):ℂ)))*d 19) + ((1/(((26:ℕ):ℂ))) * d 26) / 2) (((7:ℂ)/12) * ((1+h) * ((1/(((( 26:ℕ):ℂ)^2))) * d 26)))
    have t3 := norm_add_le ((1/(((5:ℕ):ℂ)))*d 5 + (1/(((12:ℕ):ℂ)))*d 12 + (1/(((19:ℕ):ℂ)))*d 19) (((1/(((26:ℕ):ℂ))) * d 26) / 2)
    have t4 := norm_add_le ((1/(((5:ℕ):ℂ)))*d 5 + (1/(((12:ℕ):ℂ)))*d 12) ((1/(((19:ℕ):ℂ)))*d 19)
    have t5 := norm_add_le ((1/(((5:ℕ):ℂ)))*d 5) ((1/(((12:ℕ):ℂ)))*d 12)
    nlinarith [t1,t2,t3,t4,t5,n0,n1,n2,nhalf,hB2,hpole,norm_nonneg h]
  have hR' := hR
  have hh := norm_nonneg h
  nlinarith [hb, hR', hh]
theorem q7_db_6_t5w8 (h s : ℂ) (d : ℕ → ℂ)
    (hR : ‖h‖ ≤ 9/8) (hsR : ‖s‖ ≤ 3/2) (hne : h ≠ 0) (hs1 : ‖(1:ℂ)+h‖ = ‖s‖)
    (hd_6 : ‖d 6‖ ≤ ‖h‖*(1/200)) (hd_13 : ‖d 13‖ ≤ ‖h‖*(1/200)) (hd_20 : ‖d 20‖ ≤ ‖h‖*(1/200)) (hd_27 : ‖d 27‖ ≤ ‖h‖*(1/200)) :
    ‖((1/(((6:ℕ):ℂ)))*d 6 + (1/(((13:ℕ):ℂ)))*d 13 + (1/(((20:ℕ):ℂ)))*d 20) + ((1/(((27:ℕ):ℂ))) * d 27) / 2 + ((7:ℂ)/12) * ((1+h) * ((1/(((( 27:ℕ):ℂ)^2))) * d 27)) + (1/7:ℂ) * (d 27 / h)‖ ≤ (2477:ℝ)/1000000 := by
  have n0 : ‖(1/(((6:ℕ):ℂ))) * d 6‖ ≤ ‖h‖*(1/200)*(1/6) := by
    simp only [norm_mul, norm_div, norm_one, Complex.norm_natCast]; norm_num; nlinarith [hd_6, norm_nonneg h]
  have n1 : ‖(1/(((13:ℕ):ℂ))) * d 13‖ ≤ ‖h‖*(1/200)*(1/13) := by
    simp only [norm_mul, norm_div, norm_one, Complex.norm_natCast]; norm_num; nlinarith [hd_13, norm_nonneg h]
  have n2 : ‖(1/(((20:ℕ):ℂ))) * d 20‖ ≤ ‖h‖*(1/200)*(1/20) := by
    simp only [norm_mul, norm_div, norm_one, Complex.norm_natCast]; norm_num; nlinarith [hd_20, norm_nonneg h]
  have nhalf : ‖((1/(((27:ℕ):ℂ))) * d 27) / 2‖ ≤ ‖h‖*(1/200)*(1/54) := by
    simp only [norm_div, norm_mul, norm_one, Complex.norm_natCast, Complex.norm_ofNat]; norm_num; nlinarith [hd_27, norm_nonneg h]
  have hb : ‖((1/(((6:ℕ):ℂ)))*d 6 + (1/(((13:ℕ):ℂ)))*d 13 + (1/(((20:ℕ):ℂ)))*d 20) + ((1/(((27:ℕ):ℂ))) * d 27) / 2 + ((7:ℂ)/12) * ((1+h) * ((1/(((( 27:ℕ):ℂ)^2))) * d 27)) + (1/7:ℂ) * (d 27 / h)‖ ≤ ‖h‖ * (1/200) * (1/6 + 1/13 + 1/20 + 1/54 + (7:ℝ)/(8*27^2)) + 1/1400 := by
    have hB2 : ‖((7:ℂ)/12) * ((1+h) * ((1/(((( 27:ℕ):ℂ)^2))) * d 27))‖ ≤ ‖h‖*(1/200)*(7:ℝ)/(8*27^2) := by
      simp only [norm_mul, norm_div, norm_one, norm_pow, Complex.norm_natCast, Complex.norm_ofNat, hs1]
      norm_num
      nlinarith [hd_27, hsR, norm_nonneg h, norm_nonneg (d 27)]
    have hpole : ‖(1/7:ℂ) * (d 27 / h)‖ ≤ 1/1400 := by
      have hhpos : 0 < ‖h‖ := norm_pos_iff.mpr hne
      have hratio : ‖d 27‖ / ‖h‖ ≤ 1/200 := by rw [div_le_iff₀ hhpos]; nlinarith [hd_27]
      simp only [norm_mul, norm_div, norm_one, Complex.norm_ofNat]
      change (1/7 : ℝ) * (‖d 27‖ / ‖h‖) ≤ 1/1400
      calc (1/7 : ℝ) * (‖d 27‖ / ‖h‖) ≤ (1/7) * (1/200) := by nlinarith
        _ = 1/1400 := by norm_num
    have t1 := norm_add_le (((1/(((6:ℕ):ℂ)))*d 6 + (1/(((13:ℕ):ℂ)))*d 13 + (1/(((20:ℕ):ℂ)))*d 20) + ((1/(((27:ℕ):ℂ))) * d 27) / 2 + ((7:ℂ)/12) * ((1+h) * ((1/(((( 27:ℕ):ℂ)^2))) * d 27))) ((1/7:ℂ) * (d 27 / h))
    have t2 := norm_add_le (((1/(((6:ℕ):ℂ)))*d 6 + (1/(((13:ℕ):ℂ)))*d 13 + (1/(((20:ℕ):ℂ)))*d 20) + ((1/(((27:ℕ):ℂ))) * d 27) / 2) (((7:ℂ)/12) * ((1+h) * ((1/(((( 27:ℕ):ℂ)^2))) * d 27)))
    have t3 := norm_add_le ((1/(((6:ℕ):ℂ)))*d 6 + (1/(((13:ℕ):ℂ)))*d 13 + (1/(((20:ℕ):ℂ)))*d 20) (((1/(((27:ℕ):ℂ))) * d 27) / 2)
    have t4 := norm_add_le ((1/(((6:ℕ):ℂ)))*d 6 + (1/(((13:ℕ):ℂ)))*d 13) ((1/(((20:ℕ):ℂ)))*d 20)
    have t5 := norm_add_le ((1/(((6:ℕ):ℂ)))*d 6) ((1/(((13:ℕ):ℂ)))*d 13)
    nlinarith [t1,t2,t3,t4,t5,n0,n1,n2,nhalf,hB2,hpole,norm_nonneg h]
  have hR' := hR
  have hh := norm_nonneg h
  nlinarith [hb, hR', hh]
end LeanLab.HelfgottMajor.Feed1127LowZeroEMHalf
