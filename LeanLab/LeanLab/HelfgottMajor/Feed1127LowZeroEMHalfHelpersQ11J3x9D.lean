import Mathlib.NumberTheory.LSeries.DirichletContinuation
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Calculus.Deriv.Star
import Mathlib.Analysis.Complex.ExponentialBounds
import LeanLab.HelfgottMajor.Feed1127LowZeroEMHalfHelpersQ11J3x9Base
namespace LeanLab.HelfgottMajor.Feed1127LowZeroEMHalf
open Complex
set_option maxRecDepth 100000
set_option maxHeartbeats 100000000
set_option Elab.async false
theorem q11_db_1_j3x9 (h s : ℂ) (d : ℕ → ℂ)
    (hR : ‖h‖ ≤ 9/8) (hsR : ‖s‖ ≤ 3/2) (hne : h ≠ 0) (hs1 : ‖(1:ℂ)+h‖ = ‖s‖)
    (hd_1 : ‖d 1‖ ≤ ‖h‖*(1/200)) (hd_12 : ‖d 12‖ ≤ ‖h‖*(1/200)) (hd_23 : ‖d 23‖ ≤ ‖h‖*(1/200)) (hd_34 : ‖d 34‖ ≤ ‖h‖*(1/200)) :
    ‖((1/(((1:ℕ):ℂ)))*d 1 + (1/(((12:ℕ):ℂ)))*d 12 + (1/(((23:ℕ):ℂ)))*d 23) + ((1/(((34:ℕ):ℂ))) * d 34) / 2 + ((11:ℂ)/12) * ((1+h) * ((1/(((( 34:ℕ):ℂ)^2))) * d 34)) + (1/11:ℂ) * (d 34 / h)‖ ≤ (6883:ℝ)/1000000 := by
  have n0 : ‖(1/(((1:ℕ):ℂ))) * d 1‖ ≤ ‖h‖*(1/200)*(1/1) := by
    simp only [norm_mul, norm_div, norm_one, Complex.norm_natCast]; norm_num; nlinarith [hd_1, norm_nonneg h]
  have n1 : ‖(1/(((12:ℕ):ℂ))) * d 12‖ ≤ ‖h‖*(1/200)*(1/12) := by
    simp only [norm_mul, norm_div, norm_one, Complex.norm_natCast]; norm_num; nlinarith [hd_12, norm_nonneg h]
  have n2 : ‖(1/(((23:ℕ):ℂ))) * d 23‖ ≤ ‖h‖*(1/200)*(1/23) := by
    simp only [norm_mul, norm_div, norm_one, Complex.norm_natCast]; norm_num; nlinarith [hd_23, norm_nonneg h]
  have nhalf : ‖((1/(((34:ℕ):ℂ))) * d 34) / 2‖ ≤ ‖h‖*(1/200)*(1/68) := by
    simp only [norm_div, norm_mul, norm_one, Complex.norm_natCast, Complex.norm_ofNat]; norm_num; nlinarith [hd_34, norm_nonneg h]
  have hb : ‖((1/(((1:ℕ):ℂ)))*d 1 + (1/(((12:ℕ):ℂ)))*d 12 + (1/(((23:ℕ):ℂ)))*d 23) + ((1/(((34:ℕ):ℂ))) * d 34) / 2 + ((11:ℂ)/12) * ((1+h) * ((1/(((( 34:ℕ):ℂ)^2))) * d 34)) + (1/11:ℂ) * (d 34 / h)‖ ≤ ‖h‖ * (1/200) * (1/1 + 1/12 + 1/23 + 1/68 + (11:ℝ)/(8*34^2)) + 1/2200 := by
    have hB2 : ‖((11:ℂ)/12) * ((1+h) * ((1/(((( 34:ℕ):ℂ)^2))) * d 34))‖ ≤ ‖h‖*(1/200)*(11:ℝ)/(8*34^2) := by
      simp only [norm_mul, norm_div, norm_one, norm_pow, Complex.norm_natCast, Complex.norm_ofNat, hs1]
      norm_num
      nlinarith [hd_34, hsR, norm_nonneg h, norm_nonneg (d 34)]
    have hpole : ‖(1/11:ℂ) * (d 34 / h)‖ ≤ 1/2200 := by
      have hhpos : 0 < ‖h‖ := norm_pos_iff.mpr hne
      have hratio : ‖d 34‖ / ‖h‖ ≤ 1/200 := by rw [div_le_iff₀ hhpos]; nlinarith [hd_34]
      simp only [norm_mul, norm_div, norm_one, Complex.norm_ofNat]
      change (1/11 : ℝ) * (‖d 34‖ / ‖h‖) ≤ 1/2200
      calc (1/11 : ℝ) * (‖d 34‖ / ‖h‖) ≤ (1/11) * (1/200) := by nlinarith
        _ = 1/2200 := by norm_num
    have t1 := norm_add_le (((1/(((1:ℕ):ℂ)))*d 1 + (1/(((12:ℕ):ℂ)))*d 12 + (1/(((23:ℕ):ℂ)))*d 23) + ((1/(((34:ℕ):ℂ))) * d 34) / 2 + ((11:ℂ)/12) * ((1+h) * ((1/(((( 34:ℕ):ℂ)^2))) * d 34))) ((1/11:ℂ) * (d 34 / h))
    have t2 := norm_add_le (((1/(((1:ℕ):ℂ)))*d 1 + (1/(((12:ℕ):ℂ)))*d 12 + (1/(((23:ℕ):ℂ)))*d 23) + ((1/(((34:ℕ):ℂ))) * d 34) / 2) (((11:ℂ)/12) * ((1+h) * ((1/(((( 34:ℕ):ℂ)^2))) * d 34)))
    have t3 := norm_add_le ((1/(((1:ℕ):ℂ)))*d 1 + (1/(((12:ℕ):ℂ)))*d 12 + (1/(((23:ℕ):ℂ)))*d 23) (((1/(((34:ℕ):ℂ))) * d 34) / 2)
    have t4 := norm_add_le ((1/(((1:ℕ):ℂ)))*d 1 + (1/(((12:ℕ):ℂ)))*d 12) ((1/(((23:ℕ):ℂ)))*d 23)
    have t5 := norm_add_le ((1/(((1:ℕ):ℂ)))*d 1) ((1/(((12:ℕ):ℂ)))*d 12)
    nlinarith [t1,t2,t3,t4,t5,n0,n1,n2,nhalf,hB2,hpole,norm_nonneg h]
  have hR' := hR
  have hh := norm_nonneg h
  nlinarith [hb, hR', hh]
theorem q11_db_2_j3x9 (h s : ℂ) (d : ℕ → ℂ)
    (hR : ‖h‖ ≤ 9/8) (hsR : ‖s‖ ≤ 3/2) (hne : h ≠ 0) (hs1 : ‖(1:ℂ)+h‖ = ‖s‖)
    (hd_2 : ‖d 2‖ ≤ ‖h‖*(1/200)) (hd_13 : ‖d 13‖ ≤ ‖h‖*(1/200)) (hd_24 : ‖d 24‖ ≤ ‖h‖*(1/200)) (hd_35 : ‖d 35‖ ≤ ‖h‖*(1/200)) :
    ‖((1/(((2:ℕ):ℂ)))*d 2 + (1/(((13:ℕ):ℂ)))*d 13 + (1/(((24:ℕ):ℂ)))*d 24) + ((1/(((35:ℕ):ℂ))) * d 35) / 2 + ((11:ℂ)/12) * ((1+h) * ((1/(((( 35:ℕ):ℂ)^2))) * d 35)) + (1/11:ℂ) * (d 35 / h)‖ ≤ (4021:ℝ)/1000000 := by
  have n0 : ‖(1/(((2:ℕ):ℂ))) * d 2‖ ≤ ‖h‖*(1/200)*(1/2) := by
    simp only [norm_mul, norm_div, norm_one, Complex.norm_natCast]; norm_num; nlinarith [hd_2, norm_nonneg h]
  have n1 : ‖(1/(((13:ℕ):ℂ))) * d 13‖ ≤ ‖h‖*(1/200)*(1/13) := by
    simp only [norm_mul, norm_div, norm_one, Complex.norm_natCast]; norm_num; nlinarith [hd_13, norm_nonneg h]
  have n2 : ‖(1/(((24:ℕ):ℂ))) * d 24‖ ≤ ‖h‖*(1/200)*(1/24) := by
    simp only [norm_mul, norm_div, norm_one, Complex.norm_natCast]; norm_num; nlinarith [hd_24, norm_nonneg h]
  have nhalf : ‖((1/(((35:ℕ):ℂ))) * d 35) / 2‖ ≤ ‖h‖*(1/200)*(1/70) := by
    simp only [norm_div, norm_mul, norm_one, Complex.norm_natCast, Complex.norm_ofNat]; norm_num; nlinarith [hd_35, norm_nonneg h]
  have hb : ‖((1/(((2:ℕ):ℂ)))*d 2 + (1/(((13:ℕ):ℂ)))*d 13 + (1/(((24:ℕ):ℂ)))*d 24) + ((1/(((35:ℕ):ℂ))) * d 35) / 2 + ((11:ℂ)/12) * ((1+h) * ((1/(((( 35:ℕ):ℂ)^2))) * d 35)) + (1/11:ℂ) * (d 35 / h)‖ ≤ ‖h‖ * (1/200) * (1/2 + 1/13 + 1/24 + 1/70 + (11:ℝ)/(8*35^2)) + 1/2200 := by
    have hB2 : ‖((11:ℂ)/12) * ((1+h) * ((1/(((( 35:ℕ):ℂ)^2))) * d 35))‖ ≤ ‖h‖*(1/200)*(11:ℝ)/(8*35^2) := by
      simp only [norm_mul, norm_div, norm_one, norm_pow, Complex.norm_natCast, Complex.norm_ofNat, hs1]
      norm_num
      nlinarith [hd_35, hsR, norm_nonneg h, norm_nonneg (d 35)]
    have hpole : ‖(1/11:ℂ) * (d 35 / h)‖ ≤ 1/2200 := by
      have hhpos : 0 < ‖h‖ := norm_pos_iff.mpr hne
      have hratio : ‖d 35‖ / ‖h‖ ≤ 1/200 := by rw [div_le_iff₀ hhpos]; nlinarith [hd_35]
      simp only [norm_mul, norm_div, norm_one, Complex.norm_ofNat]
      change (1/11 : ℝ) * (‖d 35‖ / ‖h‖) ≤ 1/2200
      calc (1/11 : ℝ) * (‖d 35‖ / ‖h‖) ≤ (1/11) * (1/200) := by nlinarith
        _ = 1/2200 := by norm_num
    have t1 := norm_add_le (((1/(((2:ℕ):ℂ)))*d 2 + (1/(((13:ℕ):ℂ)))*d 13 + (1/(((24:ℕ):ℂ)))*d 24) + ((1/(((35:ℕ):ℂ))) * d 35) / 2 + ((11:ℂ)/12) * ((1+h) * ((1/(((( 35:ℕ):ℂ)^2))) * d 35))) ((1/11:ℂ) * (d 35 / h))
    have t2 := norm_add_le (((1/(((2:ℕ):ℂ)))*d 2 + (1/(((13:ℕ):ℂ)))*d 13 + (1/(((24:ℕ):ℂ)))*d 24) + ((1/(((35:ℕ):ℂ))) * d 35) / 2) (((11:ℂ)/12) * ((1+h) * ((1/(((( 35:ℕ):ℂ)^2))) * d 35)))
    have t3 := norm_add_le ((1/(((2:ℕ):ℂ)))*d 2 + (1/(((13:ℕ):ℂ)))*d 13 + (1/(((24:ℕ):ℂ)))*d 24) (((1/(((35:ℕ):ℂ))) * d 35) / 2)
    have t4 := norm_add_le ((1/(((2:ℕ):ℂ)))*d 2 + (1/(((13:ℕ):ℂ)))*d 13) ((1/(((24:ℕ):ℂ)))*d 24)
    have t5 := norm_add_le ((1/(((2:ℕ):ℂ)))*d 2) ((1/(((13:ℕ):ℂ)))*d 13)
    nlinarith [t1,t2,t3,t4,t5,n0,n1,n2,nhalf,hB2,hpole,norm_nonneg h]
  have hR' := hR
  have hh := norm_nonneg h
  nlinarith [hb, hR', hh]
theorem q11_db_3_j3x9 (h s : ℂ) (d : ℕ → ℂ)
    (hR : ‖h‖ ≤ 9/8) (hsR : ‖s‖ ≤ 3/2) (hne : h ≠ 0) (hs1 : ‖(1:ℂ)+h‖ = ‖s‖)
    (hd_3 : ‖d 3‖ ≤ ‖h‖*(1/200)) (hd_14 : ‖d 14‖ ≤ ‖h‖*(1/200)) (hd_25 : ‖d 25‖ ≤ ‖h‖*(1/200)) (hd_36 : ‖d 36‖ ≤ ‖h‖*(1/200)) :
    ‖((1/(((3:ℕ):ℂ)))*d 3 + (1/(((14:ℕ):ℂ)))*d 14 + (1/(((25:ℕ):ℂ)))*d 25) + ((1/(((36:ℕ):ℂ))) * d 36) / 2 + ((11:ℂ)/12) * ((1+h) * ((1/(((( 36:ℕ):ℂ)^2))) * d 36)) + (1/11:ℂ) * (d 36 / h)‖ ≤ (3041:ℝ)/1000000 := by
  have n0 : ‖(1/(((3:ℕ):ℂ))) * d 3‖ ≤ ‖h‖*(1/200)*(1/3) := by
    simp only [norm_mul, norm_div, norm_one, Complex.norm_natCast]; norm_num; nlinarith [hd_3, norm_nonneg h]
  have n1 : ‖(1/(((14:ℕ):ℂ))) * d 14‖ ≤ ‖h‖*(1/200)*(1/14) := by
    simp only [norm_mul, norm_div, norm_one, Complex.norm_natCast]; norm_num; nlinarith [hd_14, norm_nonneg h]
  have n2 : ‖(1/(((25:ℕ):ℂ))) * d 25‖ ≤ ‖h‖*(1/200)*(1/25) := by
    simp only [norm_mul, norm_div, norm_one, Complex.norm_natCast]; norm_num; nlinarith [hd_25, norm_nonneg h]
  have nhalf : ‖((1/(((36:ℕ):ℂ))) * d 36) / 2‖ ≤ ‖h‖*(1/200)*(1/72) := by
    simp only [norm_div, norm_mul, norm_one, Complex.norm_natCast, Complex.norm_ofNat]; norm_num; nlinarith [hd_36, norm_nonneg h]
  have hb : ‖((1/(((3:ℕ):ℂ)))*d 3 + (1/(((14:ℕ):ℂ)))*d 14 + (1/(((25:ℕ):ℂ)))*d 25) + ((1/(((36:ℕ):ℂ))) * d 36) / 2 + ((11:ℂ)/12) * ((1+h) * ((1/(((( 36:ℕ):ℂ)^2))) * d 36)) + (1/11:ℂ) * (d 36 / h)‖ ≤ ‖h‖ * (1/200) * (1/3 + 1/14 + 1/25 + 1/72 + (11:ℝ)/(8*36^2)) + 1/2200 := by
    have hB2 : ‖((11:ℂ)/12) * ((1+h) * ((1/(((( 36:ℕ):ℂ)^2))) * d 36))‖ ≤ ‖h‖*(1/200)*(11:ℝ)/(8*36^2) := by
      simp only [norm_mul, norm_div, norm_one, norm_pow, Complex.norm_natCast, Complex.norm_ofNat, hs1]
      norm_num
      nlinarith [hd_36, hsR, norm_nonneg h, norm_nonneg (d 36)]
    have hpole : ‖(1/11:ℂ) * (d 36 / h)‖ ≤ 1/2200 := by
      have hhpos : 0 < ‖h‖ := norm_pos_iff.mpr hne
      have hratio : ‖d 36‖ / ‖h‖ ≤ 1/200 := by rw [div_le_iff₀ hhpos]; nlinarith [hd_36]
      simp only [norm_mul, norm_div, norm_one, Complex.norm_ofNat]
      change (1/11 : ℝ) * (‖d 36‖ / ‖h‖) ≤ 1/2200
      calc (1/11 : ℝ) * (‖d 36‖ / ‖h‖) ≤ (1/11) * (1/200) := by nlinarith
        _ = 1/2200 := by norm_num
    have t1 := norm_add_le (((1/(((3:ℕ):ℂ)))*d 3 + (1/(((14:ℕ):ℂ)))*d 14 + (1/(((25:ℕ):ℂ)))*d 25) + ((1/(((36:ℕ):ℂ))) * d 36) / 2 + ((11:ℂ)/12) * ((1+h) * ((1/(((( 36:ℕ):ℂ)^2))) * d 36))) ((1/11:ℂ) * (d 36 / h))
    have t2 := norm_add_le (((1/(((3:ℕ):ℂ)))*d 3 + (1/(((14:ℕ):ℂ)))*d 14 + (1/(((25:ℕ):ℂ)))*d 25) + ((1/(((36:ℕ):ℂ))) * d 36) / 2) (((11:ℂ)/12) * ((1+h) * ((1/(((( 36:ℕ):ℂ)^2))) * d 36)))
    have t3 := norm_add_le ((1/(((3:ℕ):ℂ)))*d 3 + (1/(((14:ℕ):ℂ)))*d 14 + (1/(((25:ℕ):ℂ)))*d 25) (((1/(((36:ℕ):ℂ))) * d 36) / 2)
    have t4 := norm_add_le ((1/(((3:ℕ):ℂ)))*d 3 + (1/(((14:ℕ):ℂ)))*d 14) ((1/(((25:ℕ):ℂ)))*d 25)
    have t5 := norm_add_le ((1/(((3:ℕ):ℂ)))*d 3) ((1/(((14:ℕ):ℂ)))*d 14)
    nlinarith [t1,t2,t3,t4,t5,n0,n1,n2,nhalf,hB2,hpole,norm_nonneg h]
  have hR' := hR
  have hh := norm_nonneg h
  nlinarith [hb, hR', hh]
theorem q11_db_4_j3x9 (h s : ℂ) (d : ℕ → ℂ)
    (hR : ‖h‖ ≤ 9/8) (hsR : ‖s‖ ≤ 3/2) (hne : h ≠ 0) (hs1 : ‖(1:ℂ)+h‖ = ‖s‖)
    (hd_4 : ‖d 4‖ ≤ ‖h‖*(1/200)) (hd_15 : ‖d 15‖ ≤ ‖h‖*(1/200)) (hd_26 : ‖d 26‖ ≤ ‖h‖*(1/200)) (hd_37 : ‖d 37‖ ≤ ‖h‖*(1/200)) :
    ‖((1/(((4:ℕ):ℂ)))*d 4 + (1/(((15:ℕ):ℂ)))*d 15 + (1/(((26:ℕ):ℂ)))*d 26) + ((1/(((37:ℕ):ℂ))) * d 37) / 2 + ((11:ℂ)/12) * ((1+h) * ((1/(((( 37:ℕ):ℂ)^2))) * d 37)) + (1/11:ℂ) * (d 37 / h)‖ ≤ (1267:ℝ)/500000 := by
  have n0 : ‖(1/(((4:ℕ):ℂ))) * d 4‖ ≤ ‖h‖*(1/200)*(1/4) := by
    simp only [norm_mul, norm_div, norm_one, Complex.norm_natCast]; norm_num; nlinarith [hd_4, norm_nonneg h]
  have n1 : ‖(1/(((15:ℕ):ℂ))) * d 15‖ ≤ ‖h‖*(1/200)*(1/15) := by
    simp only [norm_mul, norm_div, norm_one, Complex.norm_natCast]; norm_num; nlinarith [hd_15, norm_nonneg h]
  have n2 : ‖(1/(((26:ℕ):ℂ))) * d 26‖ ≤ ‖h‖*(1/200)*(1/26) := by
    simp only [norm_mul, norm_div, norm_one, Complex.norm_natCast]; norm_num; nlinarith [hd_26, norm_nonneg h]
  have nhalf : ‖((1/(((37:ℕ):ℂ))) * d 37) / 2‖ ≤ ‖h‖*(1/200)*(1/74) := by
    simp only [norm_div, norm_mul, norm_one, Complex.norm_natCast, Complex.norm_ofNat]; norm_num; nlinarith [hd_37, norm_nonneg h]
  have hb : ‖((1/(((4:ℕ):ℂ)))*d 4 + (1/(((15:ℕ):ℂ)))*d 15 + (1/(((26:ℕ):ℂ)))*d 26) + ((1/(((37:ℕ):ℂ))) * d 37) / 2 + ((11:ℂ)/12) * ((1+h) * ((1/(((( 37:ℕ):ℂ)^2))) * d 37)) + (1/11:ℂ) * (d 37 / h)‖ ≤ ‖h‖ * (1/200) * (1/4 + 1/15 + 1/26 + 1/74 + (11:ℝ)/(8*37^2)) + 1/2200 := by
    have hB2 : ‖((11:ℂ)/12) * ((1+h) * ((1/(((( 37:ℕ):ℂ)^2))) * d 37))‖ ≤ ‖h‖*(1/200)*(11:ℝ)/(8*37^2) := by
      simp only [norm_mul, norm_div, norm_one, norm_pow, Complex.norm_natCast, Complex.norm_ofNat, hs1]
      norm_num
      nlinarith [hd_37, hsR, norm_nonneg h, norm_nonneg (d 37)]
    have hpole : ‖(1/11:ℂ) * (d 37 / h)‖ ≤ 1/2200 := by
      have hhpos : 0 < ‖h‖ := norm_pos_iff.mpr hne
      have hratio : ‖d 37‖ / ‖h‖ ≤ 1/200 := by rw [div_le_iff₀ hhpos]; nlinarith [hd_37]
      simp only [norm_mul, norm_div, norm_one, Complex.norm_ofNat]
      change (1/11 : ℝ) * (‖d 37‖ / ‖h‖) ≤ 1/2200
      calc (1/11 : ℝ) * (‖d 37‖ / ‖h‖) ≤ (1/11) * (1/200) := by nlinarith
        _ = 1/2200 := by norm_num
    have t1 := norm_add_le (((1/(((4:ℕ):ℂ)))*d 4 + (1/(((15:ℕ):ℂ)))*d 15 + (1/(((26:ℕ):ℂ)))*d 26) + ((1/(((37:ℕ):ℂ))) * d 37) / 2 + ((11:ℂ)/12) * ((1+h) * ((1/(((( 37:ℕ):ℂ)^2))) * d 37))) ((1/11:ℂ) * (d 37 / h))
    have t2 := norm_add_le (((1/(((4:ℕ):ℂ)))*d 4 + (1/(((15:ℕ):ℂ)))*d 15 + (1/(((26:ℕ):ℂ)))*d 26) + ((1/(((37:ℕ):ℂ))) * d 37) / 2) (((11:ℂ)/12) * ((1+h) * ((1/(((( 37:ℕ):ℂ)^2))) * d 37)))
    have t3 := norm_add_le ((1/(((4:ℕ):ℂ)))*d 4 + (1/(((15:ℕ):ℂ)))*d 15 + (1/(((26:ℕ):ℂ)))*d 26) (((1/(((37:ℕ):ℂ))) * d 37) / 2)
    have t4 := norm_add_le ((1/(((4:ℕ):ℂ)))*d 4 + (1/(((15:ℕ):ℂ)))*d 15) ((1/(((26:ℕ):ℂ)))*d 26)
    have t5 := norm_add_le ((1/(((4:ℕ):ℂ)))*d 4) ((1/(((15:ℕ):ℂ)))*d 15)
    nlinarith [t1,t2,t3,t4,t5,n0,n1,n2,nhalf,hB2,hpole,norm_nonneg h]
  have hR' := hR
  have hh := norm_nonneg h
  nlinarith [hb, hR', hh]
theorem q11_db_5_j3x9 (h s : ℂ) (d : ℕ → ℂ)
    (hR : ‖h‖ ≤ 9/8) (hsR : ‖s‖ ≤ 3/2) (hne : h ≠ 0) (hs1 : ‖(1:ℂ)+h‖ = ‖s‖)
    (hd_5 : ‖d 5‖ ≤ ‖h‖*(1/200)) (hd_16 : ‖d 16‖ ≤ ‖h‖*(1/200)) (hd_27 : ‖d 27‖ ≤ ‖h‖*(1/200)) (hd_38 : ‖d 38‖ ≤ ‖h‖*(1/200)) :
    ‖((1/(((5:ℕ):ℂ)))*d 5 + (1/(((16:ℕ):ℂ)))*d 16 + (1/(((27:ℕ):ℂ)))*d 27) + ((1/(((38:ℕ):ℂ))) * d 38) / 2 + ((11:ℂ)/12) * ((1+h) * ((1/(((( 38:ℕ):ℂ)^2))) * d 38)) + (1/11:ℂ) * (d 38 / h)‖ ≤ (2219:ℝ)/1000000 := by
  have n0 : ‖(1/(((5:ℕ):ℂ))) * d 5‖ ≤ ‖h‖*(1/200)*(1/5) := by
    simp only [norm_mul, norm_div, norm_one, Complex.norm_natCast]; norm_num; nlinarith [hd_5, norm_nonneg h]
  have n1 : ‖(1/(((16:ℕ):ℂ))) * d 16‖ ≤ ‖h‖*(1/200)*(1/16) := by
    simp only [norm_mul, norm_div, norm_one, Complex.norm_natCast]; norm_num; nlinarith [hd_16, norm_nonneg h]
  have n2 : ‖(1/(((27:ℕ):ℂ))) * d 27‖ ≤ ‖h‖*(1/200)*(1/27) := by
    simp only [norm_mul, norm_div, norm_one, Complex.norm_natCast]; norm_num; nlinarith [hd_27, norm_nonneg h]
  have nhalf : ‖((1/(((38:ℕ):ℂ))) * d 38) / 2‖ ≤ ‖h‖*(1/200)*(1/76) := by
    simp only [norm_div, norm_mul, norm_one, Complex.norm_natCast, Complex.norm_ofNat]; norm_num; nlinarith [hd_38, norm_nonneg h]
  have hb : ‖((1/(((5:ℕ):ℂ)))*d 5 + (1/(((16:ℕ):ℂ)))*d 16 + (1/(((27:ℕ):ℂ)))*d 27) + ((1/(((38:ℕ):ℂ))) * d 38) / 2 + ((11:ℂ)/12) * ((1+h) * ((1/(((( 38:ℕ):ℂ)^2))) * d 38)) + (1/11:ℂ) * (d 38 / h)‖ ≤ ‖h‖ * (1/200) * (1/5 + 1/16 + 1/27 + 1/76 + (11:ℝ)/(8*38^2)) + 1/2200 := by
    have hB2 : ‖((11:ℂ)/12) * ((1+h) * ((1/(((( 38:ℕ):ℂ)^2))) * d 38))‖ ≤ ‖h‖*(1/200)*(11:ℝ)/(8*38^2) := by
      simp only [norm_mul, norm_div, norm_one, norm_pow, Complex.norm_natCast, Complex.norm_ofNat, hs1]
      norm_num
      nlinarith [hd_38, hsR, norm_nonneg h, norm_nonneg (d 38)]
    have hpole : ‖(1/11:ℂ) * (d 38 / h)‖ ≤ 1/2200 := by
      have hhpos : 0 < ‖h‖ := norm_pos_iff.mpr hne
      have hratio : ‖d 38‖ / ‖h‖ ≤ 1/200 := by rw [div_le_iff₀ hhpos]; nlinarith [hd_38]
      simp only [norm_mul, norm_div, norm_one, Complex.norm_ofNat]
      change (1/11 : ℝ) * (‖d 38‖ / ‖h‖) ≤ 1/2200
      calc (1/11 : ℝ) * (‖d 38‖ / ‖h‖) ≤ (1/11) * (1/200) := by nlinarith
        _ = 1/2200 := by norm_num
    have t1 := norm_add_le (((1/(((5:ℕ):ℂ)))*d 5 + (1/(((16:ℕ):ℂ)))*d 16 + (1/(((27:ℕ):ℂ)))*d 27) + ((1/(((38:ℕ):ℂ))) * d 38) / 2 + ((11:ℂ)/12) * ((1+h) * ((1/(((( 38:ℕ):ℂ)^2))) * d 38))) ((1/11:ℂ) * (d 38 / h))
    have t2 := norm_add_le (((1/(((5:ℕ):ℂ)))*d 5 + (1/(((16:ℕ):ℂ)))*d 16 + (1/(((27:ℕ):ℂ)))*d 27) + ((1/(((38:ℕ):ℂ))) * d 38) / 2) (((11:ℂ)/12) * ((1+h) * ((1/(((( 38:ℕ):ℂ)^2))) * d 38)))
    have t3 := norm_add_le ((1/(((5:ℕ):ℂ)))*d 5 + (1/(((16:ℕ):ℂ)))*d 16 + (1/(((27:ℕ):ℂ)))*d 27) (((1/(((38:ℕ):ℂ))) * d 38) / 2)
    have t4 := norm_add_le ((1/(((5:ℕ):ℂ)))*d 5 + (1/(((16:ℕ):ℂ)))*d 16) ((1/(((27:ℕ):ℂ)))*d 27)
    have t5 := norm_add_le ((1/(((5:ℕ):ℂ)))*d 5) ((1/(((16:ℕ):ℂ)))*d 16)
    nlinarith [t1,t2,t3,t4,t5,n0,n1,n2,nhalf,hB2,hpole,norm_nonneg h]
  have hR' := hR
  have hh := norm_nonneg h
  nlinarith [hb, hR', hh]
theorem q11_db_6_j3x9 (h s : ℂ) (d : ℕ → ℂ)
    (hR : ‖h‖ ≤ 9/8) (hsR : ‖s‖ ≤ 3/2) (hne : h ≠ 0) (hs1 : ‖(1:ℂ)+h‖ = ‖s‖)
    (hd_6 : ‖d 6‖ ≤ ‖h‖*(1/200)) (hd_17 : ‖d 17‖ ≤ ‖h‖*(1/200)) (hd_28 : ‖d 28‖ ≤ ‖h‖*(1/200)) (hd_39 : ‖d 39‖ ≤ ‖h‖*(1/200)) :
    ‖((1/(((6:ℕ):ℂ)))*d 6 + (1/(((17:ℕ):ℂ)))*d 17 + (1/(((28:ℕ):ℂ)))*d 28) + ((1/(((39:ℕ):ℂ))) * d 39) / 2 + ((11:ℂ)/12) * ((1+h) * ((1/(((( 39:ℕ):ℂ)^2))) * d 39)) + (1/11:ℂ) * (d 39 / h)‖ ≤ (1001:ℝ)/500000 := by
  have n0 : ‖(1/(((6:ℕ):ℂ))) * d 6‖ ≤ ‖h‖*(1/200)*(1/6) := by
    simp only [norm_mul, norm_div, norm_one, Complex.norm_natCast]; norm_num; nlinarith [hd_6, norm_nonneg h]
  have n1 : ‖(1/(((17:ℕ):ℂ))) * d 17‖ ≤ ‖h‖*(1/200)*(1/17) := by
    simp only [norm_mul, norm_div, norm_one, Complex.norm_natCast]; norm_num; nlinarith [hd_17, norm_nonneg h]
  have n2 : ‖(1/(((28:ℕ):ℂ))) * d 28‖ ≤ ‖h‖*(1/200)*(1/28) := by
    simp only [norm_mul, norm_div, norm_one, Complex.norm_natCast]; norm_num; nlinarith [hd_28, norm_nonneg h]
  have nhalf : ‖((1/(((39:ℕ):ℂ))) * d 39) / 2‖ ≤ ‖h‖*(1/200)*(1/78) := by
    simp only [norm_div, norm_mul, norm_one, Complex.norm_natCast, Complex.norm_ofNat]; norm_num; nlinarith [hd_39, norm_nonneg h]
  have hb : ‖((1/(((6:ℕ):ℂ)))*d 6 + (1/(((17:ℕ):ℂ)))*d 17 + (1/(((28:ℕ):ℂ)))*d 28) + ((1/(((39:ℕ):ℂ))) * d 39) / 2 + ((11:ℂ)/12) * ((1+h) * ((1/(((( 39:ℕ):ℂ)^2))) * d 39)) + (1/11:ℂ) * (d 39 / h)‖ ≤ ‖h‖ * (1/200) * (1/6 + 1/17 + 1/28 + 1/78 + (11:ℝ)/(8*39^2)) + 1/2200 := by
    have hB2 : ‖((11:ℂ)/12) * ((1+h) * ((1/(((( 39:ℕ):ℂ)^2))) * d 39))‖ ≤ ‖h‖*(1/200)*(11:ℝ)/(8*39^2) := by
      simp only [norm_mul, norm_div, norm_one, norm_pow, Complex.norm_natCast, Complex.norm_ofNat, hs1]
      norm_num
      nlinarith [hd_39, hsR, norm_nonneg h, norm_nonneg (d 39)]
    have hpole : ‖(1/11:ℂ) * (d 39 / h)‖ ≤ 1/2200 := by
      have hhpos : 0 < ‖h‖ := norm_pos_iff.mpr hne
      have hratio : ‖d 39‖ / ‖h‖ ≤ 1/200 := by rw [div_le_iff₀ hhpos]; nlinarith [hd_39]
      simp only [norm_mul, norm_div, norm_one, Complex.norm_ofNat]
      change (1/11 : ℝ) * (‖d 39‖ / ‖h‖) ≤ 1/2200
      calc (1/11 : ℝ) * (‖d 39‖ / ‖h‖) ≤ (1/11) * (1/200) := by nlinarith
        _ = 1/2200 := by norm_num
    have t1 := norm_add_le (((1/(((6:ℕ):ℂ)))*d 6 + (1/(((17:ℕ):ℂ)))*d 17 + (1/(((28:ℕ):ℂ)))*d 28) + ((1/(((39:ℕ):ℂ))) * d 39) / 2 + ((11:ℂ)/12) * ((1+h) * ((1/(((( 39:ℕ):ℂ)^2))) * d 39))) ((1/11:ℂ) * (d 39 / h))
    have t2 := norm_add_le (((1/(((6:ℕ):ℂ)))*d 6 + (1/(((17:ℕ):ℂ)))*d 17 + (1/(((28:ℕ):ℂ)))*d 28) + ((1/(((39:ℕ):ℂ))) * d 39) / 2) (((11:ℂ)/12) * ((1+h) * ((1/(((( 39:ℕ):ℂ)^2))) * d 39)))
    have t3 := norm_add_le ((1/(((6:ℕ):ℂ)))*d 6 + (1/(((17:ℕ):ℂ)))*d 17 + (1/(((28:ℕ):ℂ)))*d 28) (((1/(((39:ℕ):ℂ))) * d 39) / 2)
    have t4 := norm_add_le ((1/(((6:ℕ):ℂ)))*d 6 + (1/(((17:ℕ):ℂ)))*d 17) ((1/(((28:ℕ):ℂ)))*d 28)
    have t5 := norm_add_le ((1/(((6:ℕ):ℂ)))*d 6) ((1/(((17:ℕ):ℂ)))*d 17)
    nlinarith [t1,t2,t3,t4,t5,n0,n1,n2,nhalf,hB2,hpole,norm_nonneg h]
  have hR' := hR
  have hh := norm_nonneg h
  nlinarith [hb, hR', hh]
theorem q11_db_7_j3x9 (h s : ℂ) (d : ℕ → ℂ)
    (hR : ‖h‖ ≤ 9/8) (hsR : ‖s‖ ≤ 3/2) (hne : h ≠ 0) (hs1 : ‖(1:ℂ)+h‖ = ‖s‖)
    (hd_7 : ‖d 7‖ ≤ ‖h‖*(1/200)) (hd_18 : ‖d 18‖ ≤ ‖h‖*(1/200)) (hd_29 : ‖d 29‖ ≤ ‖h‖*(1/200)) (hd_40 : ‖d 40‖ ≤ ‖h‖*(1/200)) :
    ‖((1/(((7:ℕ):ℂ)))*d 7 + (1/(((18:ℕ):ℂ)))*d 18 + (1/(((29:ℕ):ℂ)))*d 29) + ((1/(((40:ℕ):ℂ))) * d 40) / 2 + ((11:ℂ)/12) * ((1+h) * ((1/(((( 40:ℕ):ℂ)^2))) * d 40)) + (1/11:ℂ) * (d 40 / h)‖ ≤ (23:ℝ)/12500 := by
  have n0 : ‖(1/(((7:ℕ):ℂ))) * d 7‖ ≤ ‖h‖*(1/200)*(1/7) := by
    simp only [norm_mul, norm_div, norm_one, Complex.norm_natCast]; norm_num; nlinarith [hd_7, norm_nonneg h]
  have n1 : ‖(1/(((18:ℕ):ℂ))) * d 18‖ ≤ ‖h‖*(1/200)*(1/18) := by
    simp only [norm_mul, norm_div, norm_one, Complex.norm_natCast]; norm_num; nlinarith [hd_18, norm_nonneg h]
  have n2 : ‖(1/(((29:ℕ):ℂ))) * d 29‖ ≤ ‖h‖*(1/200)*(1/29) := by
    simp only [norm_mul, norm_div, norm_one, Complex.norm_natCast]; norm_num; nlinarith [hd_29, norm_nonneg h]
  have nhalf : ‖((1/(((40:ℕ):ℂ))) * d 40) / 2‖ ≤ ‖h‖*(1/200)*(1/80) := by
    simp only [norm_div, norm_mul, norm_one, Complex.norm_natCast, Complex.norm_ofNat]; norm_num; nlinarith [hd_40, norm_nonneg h]
  have hb : ‖((1/(((7:ℕ):ℂ)))*d 7 + (1/(((18:ℕ):ℂ)))*d 18 + (1/(((29:ℕ):ℂ)))*d 29) + ((1/(((40:ℕ):ℂ))) * d 40) / 2 + ((11:ℂ)/12) * ((1+h) * ((1/(((( 40:ℕ):ℂ)^2))) * d 40)) + (1/11:ℂ) * (d 40 / h)‖ ≤ ‖h‖ * (1/200) * (1/7 + 1/18 + 1/29 + 1/80 + (11:ℝ)/(8*40^2)) + 1/2200 := by
    have hB2 : ‖((11:ℂ)/12) * ((1+h) * ((1/(((( 40:ℕ):ℂ)^2))) * d 40))‖ ≤ ‖h‖*(1/200)*(11:ℝ)/(8*40^2) := by
      simp only [norm_mul, norm_div, norm_one, norm_pow, Complex.norm_natCast, Complex.norm_ofNat, hs1]
      norm_num
      nlinarith [hd_40, hsR, norm_nonneg h, norm_nonneg (d 40)]
    have hpole : ‖(1/11:ℂ) * (d 40 / h)‖ ≤ 1/2200 := by
      have hhpos : 0 < ‖h‖ := norm_pos_iff.mpr hne
      have hratio : ‖d 40‖ / ‖h‖ ≤ 1/200 := by rw [div_le_iff₀ hhpos]; nlinarith [hd_40]
      simp only [norm_mul, norm_div, norm_one, Complex.norm_ofNat]
      change (1/11 : ℝ) * (‖d 40‖ / ‖h‖) ≤ 1/2200
      calc (1/11 : ℝ) * (‖d 40‖ / ‖h‖) ≤ (1/11) * (1/200) := by nlinarith
        _ = 1/2200 := by norm_num
    have t1 := norm_add_le (((1/(((7:ℕ):ℂ)))*d 7 + (1/(((18:ℕ):ℂ)))*d 18 + (1/(((29:ℕ):ℂ)))*d 29) + ((1/(((40:ℕ):ℂ))) * d 40) / 2 + ((11:ℂ)/12) * ((1+h) * ((1/(((( 40:ℕ):ℂ)^2))) * d 40))) ((1/11:ℂ) * (d 40 / h))
    have t2 := norm_add_le (((1/(((7:ℕ):ℂ)))*d 7 + (1/(((18:ℕ):ℂ)))*d 18 + (1/(((29:ℕ):ℂ)))*d 29) + ((1/(((40:ℕ):ℂ))) * d 40) / 2) (((11:ℂ)/12) * ((1+h) * ((1/(((( 40:ℕ):ℂ)^2))) * d 40)))
    have t3 := norm_add_le ((1/(((7:ℕ):ℂ)))*d 7 + (1/(((18:ℕ):ℂ)))*d 18 + (1/(((29:ℕ):ℂ)))*d 29) (((1/(((40:ℕ):ℂ))) * d 40) / 2)
    have t4 := norm_add_le ((1/(((7:ℕ):ℂ)))*d 7 + (1/(((18:ℕ):ℂ)))*d 18) ((1/(((29:ℕ):ℂ)))*d 29)
    have t5 := norm_add_le ((1/(((7:ℕ):ℂ)))*d 7) ((1/(((18:ℕ):ℂ)))*d 18)
    nlinarith [t1,t2,t3,t4,t5,n0,n1,n2,nhalf,hB2,hpole,norm_nonneg h]
  have hR' := hR
  have hh := norm_nonneg h
  nlinarith [hb, hR', hh]
theorem q11_db_8_j3x9 (h s : ℂ) (d : ℕ → ℂ)
    (hR : ‖h‖ ≤ 9/8) (hsR : ‖s‖ ≤ 3/2) (hne : h ≠ 0) (hs1 : ‖(1:ℂ)+h‖ = ‖s‖)
    (hd_8 : ‖d 8‖ ≤ ‖h‖*(1/200)) (hd_19 : ‖d 19‖ ≤ ‖h‖*(1/200)) (hd_30 : ‖d 30‖ ≤ ‖h‖*(1/200)) (hd_41 : ‖d 41‖ ≤ ‖h‖*(1/200)) :
    ‖((1/(((8:ℕ):ℂ)))*d 8 + (1/(((19:ℕ):ℂ)))*d 19 + (1/(((30:ℕ):ℂ)))*d 30) + ((1/(((41:ℕ):ℂ))) * d 41) / 2 + ((11:ℂ)/12) * ((1+h) * ((1/(((( 41:ℕ):ℂ)^2))) * d 41)) + (1/11:ℂ) * (d 41 / h)‖ ≤ (343:ℝ)/200000 := by
  have n0 : ‖(1/(((8:ℕ):ℂ))) * d 8‖ ≤ ‖h‖*(1/200)*(1/8) := by
    simp only [norm_mul, norm_div, norm_one, Complex.norm_natCast]; norm_num; nlinarith [hd_8, norm_nonneg h]
  have n1 : ‖(1/(((19:ℕ):ℂ))) * d 19‖ ≤ ‖h‖*(1/200)*(1/19) := by
    simp only [norm_mul, norm_div, norm_one, Complex.norm_natCast]; norm_num; nlinarith [hd_19, norm_nonneg h]
  have n2 : ‖(1/(((30:ℕ):ℂ))) * d 30‖ ≤ ‖h‖*(1/200)*(1/30) := by
    simp only [norm_mul, norm_div, norm_one, Complex.norm_natCast]; norm_num; nlinarith [hd_30, norm_nonneg h]
  have nhalf : ‖((1/(((41:ℕ):ℂ))) * d 41) / 2‖ ≤ ‖h‖*(1/200)*(1/82) := by
    simp only [norm_div, norm_mul, norm_one, Complex.norm_natCast, Complex.norm_ofNat]; norm_num; nlinarith [hd_41, norm_nonneg h]
  have hb : ‖((1/(((8:ℕ):ℂ)))*d 8 + (1/(((19:ℕ):ℂ)))*d 19 + (1/(((30:ℕ):ℂ)))*d 30) + ((1/(((41:ℕ):ℂ))) * d 41) / 2 + ((11:ℂ)/12) * ((1+h) * ((1/(((( 41:ℕ):ℂ)^2))) * d 41)) + (1/11:ℂ) * (d 41 / h)‖ ≤ ‖h‖ * (1/200) * (1/8 + 1/19 + 1/30 + 1/82 + (11:ℝ)/(8*41^2)) + 1/2200 := by
    have hB2 : ‖((11:ℂ)/12) * ((1+h) * ((1/(((( 41:ℕ):ℂ)^2))) * d 41))‖ ≤ ‖h‖*(1/200)*(11:ℝ)/(8*41^2) := by
      simp only [norm_mul, norm_div, norm_one, norm_pow, Complex.norm_natCast, Complex.norm_ofNat, hs1]
      norm_num
      nlinarith [hd_41, hsR, norm_nonneg h, norm_nonneg (d 41)]
    have hpole : ‖(1/11:ℂ) * (d 41 / h)‖ ≤ 1/2200 := by
      have hhpos : 0 < ‖h‖ := norm_pos_iff.mpr hne
      have hratio : ‖d 41‖ / ‖h‖ ≤ 1/200 := by rw [div_le_iff₀ hhpos]; nlinarith [hd_41]
      simp only [norm_mul, norm_div, norm_one, Complex.norm_ofNat]
      change (1/11 : ℝ) * (‖d 41‖ / ‖h‖) ≤ 1/2200
      calc (1/11 : ℝ) * (‖d 41‖ / ‖h‖) ≤ (1/11) * (1/200) := by nlinarith
        _ = 1/2200 := by norm_num
    have t1 := norm_add_le (((1/(((8:ℕ):ℂ)))*d 8 + (1/(((19:ℕ):ℂ)))*d 19 + (1/(((30:ℕ):ℂ)))*d 30) + ((1/(((41:ℕ):ℂ))) * d 41) / 2 + ((11:ℂ)/12) * ((1+h) * ((1/(((( 41:ℕ):ℂ)^2))) * d 41))) ((1/11:ℂ) * (d 41 / h))
    have t2 := norm_add_le (((1/(((8:ℕ):ℂ)))*d 8 + (1/(((19:ℕ):ℂ)))*d 19 + (1/(((30:ℕ):ℂ)))*d 30) + ((1/(((41:ℕ):ℂ))) * d 41) / 2) (((11:ℂ)/12) * ((1+h) * ((1/(((( 41:ℕ):ℂ)^2))) * d 41)))
    have t3 := norm_add_le ((1/(((8:ℕ):ℂ)))*d 8 + (1/(((19:ℕ):ℂ)))*d 19 + (1/(((30:ℕ):ℂ)))*d 30) (((1/(((41:ℕ):ℂ))) * d 41) / 2)
    have t4 := norm_add_le ((1/(((8:ℕ):ℂ)))*d 8 + (1/(((19:ℕ):ℂ)))*d 19) ((1/(((30:ℕ):ℂ)))*d 30)
    have t5 := norm_add_le ((1/(((8:ℕ):ℂ)))*d 8) ((1/(((19:ℕ):ℂ)))*d 19)
    nlinarith [t1,t2,t3,t4,t5,n0,n1,n2,nhalf,hB2,hpole,norm_nonneg h]
  have hR' := hR
  have hh := norm_nonneg h
  nlinarith [hb, hR', hh]
theorem q11_db_9_j3x9 (h s : ℂ) (d : ℕ → ℂ)
    (hR : ‖h‖ ≤ 9/8) (hsR : ‖s‖ ≤ 3/2) (hne : h ≠ 0) (hs1 : ‖(1:ℂ)+h‖ = ‖s‖)
    (hd_9 : ‖d 9‖ ≤ ‖h‖*(1/200)) (hd_20 : ‖d 20‖ ≤ ‖h‖*(1/200)) (hd_31 : ‖d 31‖ ≤ ‖h‖*(1/200)) (hd_42 : ‖d 42‖ ≤ ‖h‖*(1/200)) :
    ‖((1/(((9:ℕ):ℂ)))*d 9 + (1/(((20:ℕ):ℂ)))*d 20 + (1/(((31:ℕ):ℂ)))*d 31) + ((1/(((42:ℕ):ℂ))) * d 42) / 2 + ((11:ℂ)/12) * ((1+h) * ((1/(((( 42:ℕ):ℂ)^2))) * d 42)) + (1/11:ℂ) * (d 42 / h)‖ ≤ (807:ℝ)/500000 := by
  have n0 : ‖(1/(((9:ℕ):ℂ))) * d 9‖ ≤ ‖h‖*(1/200)*(1/9) := by
    simp only [norm_mul, norm_div, norm_one, Complex.norm_natCast]; norm_num; nlinarith [hd_9, norm_nonneg h]
  have n1 : ‖(1/(((20:ℕ):ℂ))) * d 20‖ ≤ ‖h‖*(1/200)*(1/20) := by
    simp only [norm_mul, norm_div, norm_one, Complex.norm_natCast]; norm_num; nlinarith [hd_20, norm_nonneg h]
  have n2 : ‖(1/(((31:ℕ):ℂ))) * d 31‖ ≤ ‖h‖*(1/200)*(1/31) := by
    simp only [norm_mul, norm_div, norm_one, Complex.norm_natCast]; norm_num; nlinarith [hd_31, norm_nonneg h]
  have nhalf : ‖((1/(((42:ℕ):ℂ))) * d 42) / 2‖ ≤ ‖h‖*(1/200)*(1/84) := by
    simp only [norm_div, norm_mul, norm_one, Complex.norm_natCast, Complex.norm_ofNat]; norm_num; nlinarith [hd_42, norm_nonneg h]
  have hb : ‖((1/(((9:ℕ):ℂ)))*d 9 + (1/(((20:ℕ):ℂ)))*d 20 + (1/(((31:ℕ):ℂ)))*d 31) + ((1/(((42:ℕ):ℂ))) * d 42) / 2 + ((11:ℂ)/12) * ((1+h) * ((1/(((( 42:ℕ):ℂ)^2))) * d 42)) + (1/11:ℂ) * (d 42 / h)‖ ≤ ‖h‖ * (1/200) * (1/9 + 1/20 + 1/31 + 1/84 + (11:ℝ)/(8*42^2)) + 1/2200 := by
    have hB2 : ‖((11:ℂ)/12) * ((1+h) * ((1/(((( 42:ℕ):ℂ)^2))) * d 42))‖ ≤ ‖h‖*(1/200)*(11:ℝ)/(8*42^2) := by
      simp only [norm_mul, norm_div, norm_one, norm_pow, Complex.norm_natCast, Complex.norm_ofNat, hs1]
      norm_num
      nlinarith [hd_42, hsR, norm_nonneg h, norm_nonneg (d 42)]
    have hpole : ‖(1/11:ℂ) * (d 42 / h)‖ ≤ 1/2200 := by
      have hhpos : 0 < ‖h‖ := norm_pos_iff.mpr hne
      have hratio : ‖d 42‖ / ‖h‖ ≤ 1/200 := by rw [div_le_iff₀ hhpos]; nlinarith [hd_42]
      simp only [norm_mul, norm_div, norm_one, Complex.norm_ofNat]
      change (1/11 : ℝ) * (‖d 42‖ / ‖h‖) ≤ 1/2200
      calc (1/11 : ℝ) * (‖d 42‖ / ‖h‖) ≤ (1/11) * (1/200) := by nlinarith
        _ = 1/2200 := by norm_num
    have t1 := norm_add_le (((1/(((9:ℕ):ℂ)))*d 9 + (1/(((20:ℕ):ℂ)))*d 20 + (1/(((31:ℕ):ℂ)))*d 31) + ((1/(((42:ℕ):ℂ))) * d 42) / 2 + ((11:ℂ)/12) * ((1+h) * ((1/(((( 42:ℕ):ℂ)^2))) * d 42))) ((1/11:ℂ) * (d 42 / h))
    have t2 := norm_add_le (((1/(((9:ℕ):ℂ)))*d 9 + (1/(((20:ℕ):ℂ)))*d 20 + (1/(((31:ℕ):ℂ)))*d 31) + ((1/(((42:ℕ):ℂ))) * d 42) / 2) (((11:ℂ)/12) * ((1+h) * ((1/(((( 42:ℕ):ℂ)^2))) * d 42)))
    have t3 := norm_add_le ((1/(((9:ℕ):ℂ)))*d 9 + (1/(((20:ℕ):ℂ)))*d 20 + (1/(((31:ℕ):ℂ)))*d 31) (((1/(((42:ℕ):ℂ))) * d 42) / 2)
    have t4 := norm_add_le ((1/(((9:ℕ):ℂ)))*d 9 + (1/(((20:ℕ):ℂ)))*d 20) ((1/(((31:ℕ):ℂ)))*d 31)
    have t5 := norm_add_le ((1/(((9:ℕ):ℂ)))*d 9) ((1/(((20:ℕ):ℂ)))*d 20)
    nlinarith [t1,t2,t3,t4,t5,n0,n1,n2,nhalf,hB2,hpole,norm_nonneg h]
  have hR' := hR
  have hh := norm_nonneg h
  nlinarith [hb, hR', hh]
theorem q11_db_10_j3x9 (h s : ℂ) (d : ℕ → ℂ)
    (hR : ‖h‖ ≤ 9/8) (hsR : ‖s‖ ≤ 3/2) (hne : h ≠ 0) (hs1 : ‖(1:ℂ)+h‖ = ‖s‖)
    (hd_10 : ‖d 10‖ ≤ ‖h‖*(1/200)) (hd_21 : ‖d 21‖ ≤ ‖h‖*(1/200)) (hd_32 : ‖d 32‖ ≤ ‖h‖*(1/200)) (hd_43 : ‖d 43‖ ≤ ‖h‖*(1/200)) :
    ‖((1/(((10:ℕ):ℂ)))*d 10 + (1/(((21:ℕ):ℂ)))*d 21 + (1/(((32:ℕ):ℂ)))*d 32) + ((1/(((43:ℕ):ℂ))) * d 43) / 2 + ((11:ℂ)/12) * ((1+h) * ((1/(((( 43:ℕ):ℂ)^2))) * d 43)) + (1/11:ℂ) * (d 43 / h)‖ ≤ (1531:ℝ)/1000000 := by
  have n0 : ‖(1/(((10:ℕ):ℂ))) * d 10‖ ≤ ‖h‖*(1/200)*(1/10) := by
    simp only [norm_mul, norm_div, norm_one, Complex.norm_natCast]; norm_num; nlinarith [hd_10, norm_nonneg h]
  have n1 : ‖(1/(((21:ℕ):ℂ))) * d 21‖ ≤ ‖h‖*(1/200)*(1/21) := by
    simp only [norm_mul, norm_div, norm_one, Complex.norm_natCast]; norm_num; nlinarith [hd_21, norm_nonneg h]
  have n2 : ‖(1/(((32:ℕ):ℂ))) * d 32‖ ≤ ‖h‖*(1/200)*(1/32) := by
    simp only [norm_mul, norm_div, norm_one, Complex.norm_natCast]; norm_num; nlinarith [hd_32, norm_nonneg h]
  have nhalf : ‖((1/(((43:ℕ):ℂ))) * d 43) / 2‖ ≤ ‖h‖*(1/200)*(1/86) := by
    simp only [norm_div, norm_mul, norm_one, Complex.norm_natCast, Complex.norm_ofNat]; norm_num; nlinarith [hd_43, norm_nonneg h]
  have hb : ‖((1/(((10:ℕ):ℂ)))*d 10 + (1/(((21:ℕ):ℂ)))*d 21 + (1/(((32:ℕ):ℂ)))*d 32) + ((1/(((43:ℕ):ℂ))) * d 43) / 2 + ((11:ℂ)/12) * ((1+h) * ((1/(((( 43:ℕ):ℂ)^2))) * d 43)) + (1/11:ℂ) * (d 43 / h)‖ ≤ ‖h‖ * (1/200) * (1/10 + 1/21 + 1/32 + 1/86 + (11:ℝ)/(8*43^2)) + 1/2200 := by
    have hB2 : ‖((11:ℂ)/12) * ((1+h) * ((1/(((( 43:ℕ):ℂ)^2))) * d 43))‖ ≤ ‖h‖*(1/200)*(11:ℝ)/(8*43^2) := by
      simp only [norm_mul, norm_div, norm_one, norm_pow, Complex.norm_natCast, Complex.norm_ofNat, hs1]
      norm_num
      nlinarith [hd_43, hsR, norm_nonneg h, norm_nonneg (d 43)]
    have hpole : ‖(1/11:ℂ) * (d 43 / h)‖ ≤ 1/2200 := by
      have hhpos : 0 < ‖h‖ := norm_pos_iff.mpr hne
      have hratio : ‖d 43‖ / ‖h‖ ≤ 1/200 := by rw [div_le_iff₀ hhpos]; nlinarith [hd_43]
      simp only [norm_mul, norm_div, norm_one, Complex.norm_ofNat]
      change (1/11 : ℝ) * (‖d 43‖ / ‖h‖) ≤ 1/2200
      calc (1/11 : ℝ) * (‖d 43‖ / ‖h‖) ≤ (1/11) * (1/200) := by nlinarith
        _ = 1/2200 := by norm_num
    have t1 := norm_add_le (((1/(((10:ℕ):ℂ)))*d 10 + (1/(((21:ℕ):ℂ)))*d 21 + (1/(((32:ℕ):ℂ)))*d 32) + ((1/(((43:ℕ):ℂ))) * d 43) / 2 + ((11:ℂ)/12) * ((1+h) * ((1/(((( 43:ℕ):ℂ)^2))) * d 43))) ((1/11:ℂ) * (d 43 / h))
    have t2 := norm_add_le (((1/(((10:ℕ):ℂ)))*d 10 + (1/(((21:ℕ):ℂ)))*d 21 + (1/(((32:ℕ):ℂ)))*d 32) + ((1/(((43:ℕ):ℂ))) * d 43) / 2) (((11:ℂ)/12) * ((1+h) * ((1/(((( 43:ℕ):ℂ)^2))) * d 43)))
    have t3 := norm_add_le ((1/(((10:ℕ):ℂ)))*d 10 + (1/(((21:ℕ):ℂ)))*d 21 + (1/(((32:ℕ):ℂ)))*d 32) (((1/(((43:ℕ):ℂ))) * d 43) / 2)
    have t4 := norm_add_le ((1/(((10:ℕ):ℂ)))*d 10 + (1/(((21:ℕ):ℂ)))*d 21) ((1/(((32:ℕ):ℂ)))*d 32)
    have t5 := norm_add_le ((1/(((10:ℕ):ℂ)))*d 10) ((1/(((21:ℕ):ℂ)))*d 21)
    nlinarith [t1,t2,t3,t4,t5,n0,n1,n2,nhalf,hB2,hpole,norm_nonneg h]
  have hR' := hR
  have hh := norm_nonneg h
  nlinarith [hb, hR', hh]
end LeanLab.HelfgottMajor.Feed1127LowZeroEMHalf
