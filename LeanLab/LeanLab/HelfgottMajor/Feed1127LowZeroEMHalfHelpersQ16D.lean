import Mathlib.NumberTheory.LSeries.DirichletContinuation
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Calculus.Deriv.Star
import Mathlib.Analysis.Complex.ExponentialBounds
namespace LeanLab.HelfgottMajor.Feed1127LowZeroEMHalf
open Complex
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option Elab.async false in
theorem q16_db_1_h6p3 (h s : ℂ) (d : ℕ → ℂ)
    (hR : ‖h‖ ≤ 9/8) (hsR : ‖s‖ ≤ 3/2) (hne : h ≠ 0) (hs1 : ‖(1:ℂ)+h‖ = ‖s‖)
    (hd_1 : ‖d 1‖ ≤ ‖h‖*(1/16)) (hd_17 : ‖d 17‖ ≤ ‖h‖*(1/16)) (hd_33 : ‖d 33‖ ≤ ‖h‖*(1/16)) (hd_49 : ‖d 49‖ ≤ ‖h‖*(1/16)) :
    ‖((1/(((1:ℕ):ℂ)))*d 1 + (1/(((17:ℕ):ℂ)))*d 17 + (1/(((33:ℕ):ℂ)))*d 33) + ((1/(((49:ℕ):ℂ))) * d 49) / 2 + ((16:ℂ)/12) * ((1+h) * ((1/(((( 49:ℕ):ℂ)^2))) * d 49)) + (1/16:ℂ) * (d 49 / h)‖ ≤ (40631:ℝ)/500000 := by
  have n0 : ‖(1/(((1:ℕ):ℂ))) * d 1‖ ≤ ‖h‖*(1/16)*(1/1) := by
    simp only [norm_mul, norm_div, norm_one, Complex.norm_natCast]; norm_num; nlinarith [hd_1, norm_nonneg h]
  have n1 : ‖(1/(((17:ℕ):ℂ))) * d 17‖ ≤ ‖h‖*(1/16)*(1/17) := by
    simp only [norm_mul, norm_div, norm_one, Complex.norm_natCast]; norm_num; nlinarith [hd_17, norm_nonneg h]
  have n2 : ‖(1/(((33:ℕ):ℂ))) * d 33‖ ≤ ‖h‖*(1/16)*(1/33) := by
    simp only [norm_mul, norm_div, norm_one, Complex.norm_natCast]; norm_num; nlinarith [hd_33, norm_nonneg h]
  have nhalf : ‖((1/(((49:ℕ):ℂ))) * d 49) / 2‖ ≤ ‖h‖*(1/16)*(1/98) := by
    simp only [norm_div, norm_mul, norm_one, Complex.norm_natCast, Complex.norm_ofNat]; norm_num; nlinarith [hd_49, norm_nonneg h]
  have hb : ‖((1/(((1:ℕ):ℂ)))*d 1 + (1/(((17:ℕ):ℂ)))*d 17 + (1/(((33:ℕ):ℂ)))*d 33) + ((1/(((49:ℕ):ℂ))) * d 49) / 2 + ((16:ℂ)/12) * ((1+h) * ((1/(((( 49:ℕ):ℂ)^2))) * d 49)) + (1/16:ℂ) * (d 49 / h)‖ ≤ ‖h‖ * (1/16) * (1/1 + 1/17 + 1/33 + 1/98 + (2:ℝ)/(1*49^2)) + 1/256 := by
    have hB2 : ‖((16:ℂ)/12) * ((1+h) * ((1/(((( 49:ℕ):ℂ)^2))) * d 49))‖ ≤ ‖h‖*(1/16)*((2:ℝ)/(1*49^2)) := by
      simp only [norm_mul, norm_div, norm_one, norm_pow, Complex.norm_natCast, Complex.norm_ofNat, hs1]
      norm_num
      nlinarith [hd_49, hsR, norm_nonneg h, norm_nonneg (d 49)]
    have hpole : ‖(1/16:ℂ) * (d 49 / h)‖ ≤ 1/256 := by
      have hhpos : 0 < ‖h‖ := norm_pos_iff.mpr hne
      have hratio : ‖d 49‖ / ‖h‖ ≤ 1/16 := by rw [div_le_iff₀ hhpos]; nlinarith [hd_49]
      simp only [norm_mul, norm_div, norm_one, Complex.norm_ofNat]
      change (1/16 : ℝ) * (‖d 49‖ / ‖h‖) ≤ 1/256
      calc (1/16 : ℝ) * (‖d 49‖ / ‖h‖) ≤ (1/16) * (1/16) := by nlinarith
        _ = 1/256 := by norm_num
    have t1 := norm_add_le (((1/(((1:ℕ):ℂ)))*d 1 + (1/(((17:ℕ):ℂ)))*d 17 + (1/(((33:ℕ):ℂ)))*d 33) + ((1/(((49:ℕ):ℂ))) * d 49) / 2 + ((16:ℂ)/12) * ((1+h) * ((1/(((( 49:ℕ):ℂ)^2))) * d 49))) ((1/16:ℂ) * (d 49 / h))
    have t2 := norm_add_le (((1/(((1:ℕ):ℂ)))*d 1 + (1/(((17:ℕ):ℂ)))*d 17 + (1/(((33:ℕ):ℂ)))*d 33) + ((1/(((49:ℕ):ℂ))) * d 49) / 2) (((16:ℂ)/12) * ((1+h) * ((1/(((( 49:ℕ):ℂ)^2))) * d 49)))
    have t3 := norm_add_le ((1/(((1:ℕ):ℂ)))*d 1 + (1/(((17:ℕ):ℂ)))*d 17 + (1/(((33:ℕ):ℂ)))*d 33) (((1/(((49:ℕ):ℂ))) * d 49) / 2)
    have t4 := norm_add_le ((1/(((1:ℕ):ℂ)))*d 1 + (1/(((17:ℕ):ℂ)))*d 17) ((1/(((33:ℕ):ℂ)))*d 33)
    have t5 := norm_add_le ((1/(((1:ℕ):ℂ)))*d 1) ((1/(((17:ℕ):ℂ)))*d 17)
    nlinarith [t1,t2,t3,t4,t5,n0,n1,n2,nhalf,hB2,hpole,norm_nonneg h]
  have hR' := hR
  have hh := norm_nonneg h
  nlinarith [hb, hR', hh]
theorem q16_db_3_h6p3 (h s : ℂ) (d : ℕ → ℂ)
    (hR : ‖h‖ ≤ 9/8) (hsR : ‖s‖ ≤ 3/2) (hne : h ≠ 0) (hs1 : ‖(1:ℂ)+h‖ = ‖s‖)
    (hd_3 : ‖d 3‖ ≤ ‖h‖*(1/16)) (hd_19 : ‖d 19‖ ≤ ‖h‖*(1/16)) (hd_35 : ‖d 35‖ ≤ ‖h‖*(1/16)) (hd_51 : ‖d 51‖ ≤ ‖h‖*(1/16)) :
    ‖((1/(((3:ℕ):ℂ)))*d 3 + (1/(((19:ℕ):ℂ)))*d 19 + (1/(((35:ℕ):ℂ)))*d 35) + ((1/(((51:ℕ):ℂ))) * d 51) / 2 + ((16:ℂ)/12) * ((1+h) * ((1/(((( 51:ℕ):ℂ)^2))) * d 51)) + (1/16:ℂ) * (d 51 / h)‖ ≤ (33797:ℝ)/1000000 := by
  have n0 : ‖(1/(((3:ℕ):ℂ))) * d 3‖ ≤ ‖h‖*(1/16)*(1/3) := by
    simp only [norm_mul, norm_div, norm_one, Complex.norm_natCast]; norm_num; nlinarith [hd_3, norm_nonneg h]
  have n1 : ‖(1/(((19:ℕ):ℂ))) * d 19‖ ≤ ‖h‖*(1/16)*(1/19) := by
    simp only [norm_mul, norm_div, norm_one, Complex.norm_natCast]; norm_num; nlinarith [hd_19, norm_nonneg h]
  have n2 : ‖(1/(((35:ℕ):ℂ))) * d 35‖ ≤ ‖h‖*(1/16)*(1/35) := by
    simp only [norm_mul, norm_div, norm_one, Complex.norm_natCast]; norm_num; nlinarith [hd_35, norm_nonneg h]
  have nhalf : ‖((1/(((51:ℕ):ℂ))) * d 51) / 2‖ ≤ ‖h‖*(1/16)*(1/102) := by
    simp only [norm_div, norm_mul, norm_one, Complex.norm_natCast, Complex.norm_ofNat]; norm_num; nlinarith [hd_51, norm_nonneg h]
  have hb : ‖((1/(((3:ℕ):ℂ)))*d 3 + (1/(((19:ℕ):ℂ)))*d 19 + (1/(((35:ℕ):ℂ)))*d 35) + ((1/(((51:ℕ):ℂ))) * d 51) / 2 + ((16:ℂ)/12) * ((1+h) * ((1/(((( 51:ℕ):ℂ)^2))) * d 51)) + (1/16:ℂ) * (d 51 / h)‖ ≤ ‖h‖ * (1/16) * (1/3 + 1/19 + 1/35 + 1/102 + (2:ℝ)/(1*51^2)) + 1/256 := by
    have hB2 : ‖((16:ℂ)/12) * ((1+h) * ((1/(((( 51:ℕ):ℂ)^2))) * d 51))‖ ≤ ‖h‖*(1/16)*((2:ℝ)/(1*51^2)) := by
      simp only [norm_mul, norm_div, norm_one, norm_pow, Complex.norm_natCast, Complex.norm_ofNat, hs1]
      norm_num
      nlinarith [hd_51, hsR, norm_nonneg h, norm_nonneg (d 51)]
    have hpole : ‖(1/16:ℂ) * (d 51 / h)‖ ≤ 1/256 := by
      have hhpos : 0 < ‖h‖ := norm_pos_iff.mpr hne
      have hratio : ‖d 51‖ / ‖h‖ ≤ 1/16 := by rw [div_le_iff₀ hhpos]; nlinarith [hd_51]
      simp only [norm_mul, norm_div, norm_one, Complex.norm_ofNat]
      change (1/16 : ℝ) * (‖d 51‖ / ‖h‖) ≤ 1/256
      calc (1/16 : ℝ) * (‖d 51‖ / ‖h‖) ≤ (1/16) * (1/16) := by nlinarith
        _ = 1/256 := by norm_num
    have t1 := norm_add_le (((1/(((3:ℕ):ℂ)))*d 3 + (1/(((19:ℕ):ℂ)))*d 19 + (1/(((35:ℕ):ℂ)))*d 35) + ((1/(((51:ℕ):ℂ))) * d 51) / 2 + ((16:ℂ)/12) * ((1+h) * ((1/(((( 51:ℕ):ℂ)^2))) * d 51))) ((1/16:ℂ) * (d 51 / h))
    have t2 := norm_add_le (((1/(((3:ℕ):ℂ)))*d 3 + (1/(((19:ℕ):ℂ)))*d 19 + (1/(((35:ℕ):ℂ)))*d 35) + ((1/(((51:ℕ):ℂ))) * d 51) / 2) (((16:ℂ)/12) * ((1+h) * ((1/(((( 51:ℕ):ℂ)^2))) * d 51)))
    have t3 := norm_add_le ((1/(((3:ℕ):ℂ)))*d 3 + (1/(((19:ℕ):ℂ)))*d 19 + (1/(((35:ℕ):ℂ)))*d 35) (((1/(((51:ℕ):ℂ))) * d 51) / 2)
    have t4 := norm_add_le ((1/(((3:ℕ):ℂ)))*d 3 + (1/(((19:ℕ):ℂ)))*d 19) ((1/(((35:ℕ):ℂ)))*d 35)
    have t5 := norm_add_le ((1/(((3:ℕ):ℂ)))*d 3) ((1/(((19:ℕ):ℂ)))*d 19)
    nlinarith [t1,t2,t3,t4,t5,n0,n1,n2,nhalf,hB2,hpole,norm_nonneg h]
  have hR' := hR
  have hh := norm_nonneg h
  nlinarith [hb, hR', hh]
theorem q16_db_5_h6p3 (h s : ℂ) (d : ℕ → ℂ)
    (hR : ‖h‖ ≤ 9/8) (hsR : ‖s‖ ≤ 3/2) (hne : h ≠ 0) (hs1 : ‖(1:ℂ)+h‖ = ‖s‖)
    (hd_5 : ‖d 5‖ ≤ ‖h‖*(1/16)) (hd_21 : ‖d 21‖ ≤ ‖h‖*(1/16)) (hd_37 : ‖d 37‖ ≤ ‖h‖*(1/16)) (hd_53 : ‖d 53‖ ≤ ‖h‖*(1/16)) :
    ‖((1/(((5:ℕ):ℂ)))*d 5 + (1/(((21:ℕ):ℂ)))*d 21 + (1/(((37:ℕ):ℂ)))*d 37) + ((1/(((53:ℕ):ℂ))) * d 53) / 2 + ((16:ℂ)/12) * ((1+h) * ((1/(((( 53:ℕ):ℂ)^2))) * d 53)) + (1/16:ℂ) * (d 53 / h)‖ ≤ (23931:ℝ)/1000000 := by
  have n0 : ‖(1/(((5:ℕ):ℂ))) * d 5‖ ≤ ‖h‖*(1/16)*(1/5) := by
    simp only [norm_mul, norm_div, norm_one, Complex.norm_natCast]; norm_num; nlinarith [hd_5, norm_nonneg h]
  have n1 : ‖(1/(((21:ℕ):ℂ))) * d 21‖ ≤ ‖h‖*(1/16)*(1/21) := by
    simp only [norm_mul, norm_div, norm_one, Complex.norm_natCast]; norm_num; nlinarith [hd_21, norm_nonneg h]
  have n2 : ‖(1/(((37:ℕ):ℂ))) * d 37‖ ≤ ‖h‖*(1/16)*(1/37) := by
    simp only [norm_mul, norm_div, norm_one, Complex.norm_natCast]; norm_num; nlinarith [hd_37, norm_nonneg h]
  have nhalf : ‖((1/(((53:ℕ):ℂ))) * d 53) / 2‖ ≤ ‖h‖*(1/16)*(1/106) := by
    simp only [norm_div, norm_mul, norm_one, Complex.norm_natCast, Complex.norm_ofNat]; norm_num; nlinarith [hd_53, norm_nonneg h]
  have hb : ‖((1/(((5:ℕ):ℂ)))*d 5 + (1/(((21:ℕ):ℂ)))*d 21 + (1/(((37:ℕ):ℂ)))*d 37) + ((1/(((53:ℕ):ℂ))) * d 53) / 2 + ((16:ℂ)/12) * ((1+h) * ((1/(((( 53:ℕ):ℂ)^2))) * d 53)) + (1/16:ℂ) * (d 53 / h)‖ ≤ ‖h‖ * (1/16) * (1/5 + 1/21 + 1/37 + 1/106 + (2:ℝ)/(1*53^2)) + 1/256 := by
    have hB2 : ‖((16:ℂ)/12) * ((1+h) * ((1/(((( 53:ℕ):ℂ)^2))) * d 53))‖ ≤ ‖h‖*(1/16)*((2:ℝ)/(1*53^2)) := by
      simp only [norm_mul, norm_div, norm_one, norm_pow, Complex.norm_natCast, Complex.norm_ofNat, hs1]
      norm_num
      nlinarith [hd_53, hsR, norm_nonneg h, norm_nonneg (d 53)]
    have hpole : ‖(1/16:ℂ) * (d 53 / h)‖ ≤ 1/256 := by
      have hhpos : 0 < ‖h‖ := norm_pos_iff.mpr hne
      have hratio : ‖d 53‖ / ‖h‖ ≤ 1/16 := by rw [div_le_iff₀ hhpos]; nlinarith [hd_53]
      simp only [norm_mul, norm_div, norm_one, Complex.norm_ofNat]
      change (1/16 : ℝ) * (‖d 53‖ / ‖h‖) ≤ 1/256
      calc (1/16 : ℝ) * (‖d 53‖ / ‖h‖) ≤ (1/16) * (1/16) := by nlinarith
        _ = 1/256 := by norm_num
    have t1 := norm_add_le (((1/(((5:ℕ):ℂ)))*d 5 + (1/(((21:ℕ):ℂ)))*d 21 + (1/(((37:ℕ):ℂ)))*d 37) + ((1/(((53:ℕ):ℂ))) * d 53) / 2 + ((16:ℂ)/12) * ((1+h) * ((1/(((( 53:ℕ):ℂ)^2))) * d 53))) ((1/16:ℂ) * (d 53 / h))
    have t2 := norm_add_le (((1/(((5:ℕ):ℂ)))*d 5 + (1/(((21:ℕ):ℂ)))*d 21 + (1/(((37:ℕ):ℂ)))*d 37) + ((1/(((53:ℕ):ℂ))) * d 53) / 2) (((16:ℂ)/12) * ((1+h) * ((1/(((( 53:ℕ):ℂ)^2))) * d 53)))
    have t3 := norm_add_le ((1/(((5:ℕ):ℂ)))*d 5 + (1/(((21:ℕ):ℂ)))*d 21 + (1/(((37:ℕ):ℂ)))*d 37) (((1/(((53:ℕ):ℂ))) * d 53) / 2)
    have t4 := norm_add_le ((1/(((5:ℕ):ℂ)))*d 5 + (1/(((21:ℕ):ℂ)))*d 21) ((1/(((37:ℕ):ℂ)))*d 37)
    have t5 := norm_add_le ((1/(((5:ℕ):ℂ)))*d 5) ((1/(((21:ℕ):ℂ)))*d 21)
    nlinarith [t1,t2,t3,t4,t5,n0,n1,n2,nhalf,hB2,hpole,norm_nonneg h]
  have hR' := hR
  have hh := norm_nonneg h
  nlinarith [hb, hR', hh]
theorem q16_db_7_h6p3 (h s : ℂ) (d : ℕ → ℂ)
    (hR : ‖h‖ ≤ 9/8) (hsR : ‖s‖ ≤ 3/2) (hne : h ≠ 0) (hs1 : ‖(1:ℂ)+h‖ = ‖s‖)
    (hd_7 : ‖d 7‖ ≤ ‖h‖*(1/16)) (hd_23 : ‖d 23‖ ≤ ‖h‖*(1/16)) (hd_39 : ‖d 39‖ ≤ ‖h‖*(1/16)) (hd_55 : ‖d 55‖ ≤ ‖h‖*(1/16)) :
    ‖((1/(((7:ℕ):ℂ)))*d 7 + (1/(((23:ℕ):ℂ)))*d 23 + (1/(((39:ℕ):ℂ)))*d 39) + ((1/(((55:ℕ):ℂ))) * d 55) / 2 + ((16:ℂ)/12) * ((1+h) * ((1/(((( 55:ℕ):ℂ)^2))) * d 55)) + (1/16:ℂ) * (d 55 / h)‖ ≤ (19497:ℝ)/1000000 := by
  have n0 : ‖(1/(((7:ℕ):ℂ))) * d 7‖ ≤ ‖h‖*(1/16)*(1/7) := by
    simp only [norm_mul, norm_div, norm_one, Complex.norm_natCast]; norm_num; nlinarith [hd_7, norm_nonneg h]
  have n1 : ‖(1/(((23:ℕ):ℂ))) * d 23‖ ≤ ‖h‖*(1/16)*(1/23) := by
    simp only [norm_mul, norm_div, norm_one, Complex.norm_natCast]; norm_num; nlinarith [hd_23, norm_nonneg h]
  have n2 : ‖(1/(((39:ℕ):ℂ))) * d 39‖ ≤ ‖h‖*(1/16)*(1/39) := by
    simp only [norm_mul, norm_div, norm_one, Complex.norm_natCast]; norm_num; nlinarith [hd_39, norm_nonneg h]
  have nhalf : ‖((1/(((55:ℕ):ℂ))) * d 55) / 2‖ ≤ ‖h‖*(1/16)*(1/110) := by
    simp only [norm_div, norm_mul, norm_one, Complex.norm_natCast, Complex.norm_ofNat]; norm_num; nlinarith [hd_55, norm_nonneg h]
  have hb : ‖((1/(((7:ℕ):ℂ)))*d 7 + (1/(((23:ℕ):ℂ)))*d 23 + (1/(((39:ℕ):ℂ)))*d 39) + ((1/(((55:ℕ):ℂ))) * d 55) / 2 + ((16:ℂ)/12) * ((1+h) * ((1/(((( 55:ℕ):ℂ)^2))) * d 55)) + (1/16:ℂ) * (d 55 / h)‖ ≤ ‖h‖ * (1/16) * (1/7 + 1/23 + 1/39 + 1/110 + (2:ℝ)/(1*55^2)) + 1/256 := by
    have hB2 : ‖((16:ℂ)/12) * ((1+h) * ((1/(((( 55:ℕ):ℂ)^2))) * d 55))‖ ≤ ‖h‖*(1/16)*((2:ℝ)/(1*55^2)) := by
      simp only [norm_mul, norm_div, norm_one, norm_pow, Complex.norm_natCast, Complex.norm_ofNat, hs1]
      norm_num
      nlinarith [hd_55, hsR, norm_nonneg h, norm_nonneg (d 55)]
    have hpole : ‖(1/16:ℂ) * (d 55 / h)‖ ≤ 1/256 := by
      have hhpos : 0 < ‖h‖ := norm_pos_iff.mpr hne
      have hratio : ‖d 55‖ / ‖h‖ ≤ 1/16 := by rw [div_le_iff₀ hhpos]; nlinarith [hd_55]
      simp only [norm_mul, norm_div, norm_one, Complex.norm_ofNat]
      change (1/16 : ℝ) * (‖d 55‖ / ‖h‖) ≤ 1/256
      calc (1/16 : ℝ) * (‖d 55‖ / ‖h‖) ≤ (1/16) * (1/16) := by nlinarith
        _ = 1/256 := by norm_num
    have t1 := norm_add_le (((1/(((7:ℕ):ℂ)))*d 7 + (1/(((23:ℕ):ℂ)))*d 23 + (1/(((39:ℕ):ℂ)))*d 39) + ((1/(((55:ℕ):ℂ))) * d 55) / 2 + ((16:ℂ)/12) * ((1+h) * ((1/(((( 55:ℕ):ℂ)^2))) * d 55))) ((1/16:ℂ) * (d 55 / h))
    have t2 := norm_add_le (((1/(((7:ℕ):ℂ)))*d 7 + (1/(((23:ℕ):ℂ)))*d 23 + (1/(((39:ℕ):ℂ)))*d 39) + ((1/(((55:ℕ):ℂ))) * d 55) / 2) (((16:ℂ)/12) * ((1+h) * ((1/(((( 55:ℕ):ℂ)^2))) * d 55)))
    have t3 := norm_add_le ((1/(((7:ℕ):ℂ)))*d 7 + (1/(((23:ℕ):ℂ)))*d 23 + (1/(((39:ℕ):ℂ)))*d 39) (((1/(((55:ℕ):ℂ))) * d 55) / 2)
    have t4 := norm_add_le ((1/(((7:ℕ):ℂ)))*d 7 + (1/(((23:ℕ):ℂ)))*d 23) ((1/(((39:ℕ):ℂ)))*d 39)
    have t5 := norm_add_le ((1/(((7:ℕ):ℂ)))*d 7) ((1/(((23:ℕ):ℂ)))*d 23)
    nlinarith [t1,t2,t3,t4,t5,n0,n1,n2,nhalf,hB2,hpole,norm_nonneg h]
  have hR' := hR
  have hh := norm_nonneg h
  nlinarith [hb, hR', hh]
theorem q16_db_9_h6p3 (h s : ℂ) (d : ℕ → ℂ)
    (hR : ‖h‖ ≤ 9/8) (hsR : ‖s‖ ≤ 3/2) (hne : h ≠ 0) (hs1 : ‖(1:ℂ)+h‖ = ‖s‖)
    (hd_9 : ‖d 9‖ ≤ ‖h‖*(1/16)) (hd_25 : ‖d 25‖ ≤ ‖h‖*(1/16)) (hd_41 : ‖d 41‖ ≤ ‖h‖*(1/16)) (hd_57 : ‖d 57‖ ≤ ‖h‖*(1/16)) :
    ‖((1/(((9:ℕ):ℂ)))*d 9 + (1/(((25:ℕ):ℂ)))*d 25 + (1/(((41:ℕ):ℂ)))*d 41) + ((1/(((57:ℕ):ℂ))) * d 57) / 2 + ((16:ℂ)/12) * ((1+h) * ((1/(((( 57:ℕ):ℂ)^2))) * d 57)) + (1/16:ℂ) * (d 57 / h)‖ ≤ (16907:ℝ)/1000000 := by
  have n0 : ‖(1/(((9:ℕ):ℂ))) * d 9‖ ≤ ‖h‖*(1/16)*(1/9) := by
    simp only [norm_mul, norm_div, norm_one, Complex.norm_natCast]; norm_num; nlinarith [hd_9, norm_nonneg h]
  have n1 : ‖(1/(((25:ℕ):ℂ))) * d 25‖ ≤ ‖h‖*(1/16)*(1/25) := by
    simp only [norm_mul, norm_div, norm_one, Complex.norm_natCast]; norm_num; nlinarith [hd_25, norm_nonneg h]
  have n2 : ‖(1/(((41:ℕ):ℂ))) * d 41‖ ≤ ‖h‖*(1/16)*(1/41) := by
    simp only [norm_mul, norm_div, norm_one, Complex.norm_natCast]; norm_num; nlinarith [hd_41, norm_nonneg h]
  have nhalf : ‖((1/(((57:ℕ):ℂ))) * d 57) / 2‖ ≤ ‖h‖*(1/16)*(1/114) := by
    simp only [norm_div, norm_mul, norm_one, Complex.norm_natCast, Complex.norm_ofNat]; norm_num; nlinarith [hd_57, norm_nonneg h]
  have hb : ‖((1/(((9:ℕ):ℂ)))*d 9 + (1/(((25:ℕ):ℂ)))*d 25 + (1/(((41:ℕ):ℂ)))*d 41) + ((1/(((57:ℕ):ℂ))) * d 57) / 2 + ((16:ℂ)/12) * ((1+h) * ((1/(((( 57:ℕ):ℂ)^2))) * d 57)) + (1/16:ℂ) * (d 57 / h)‖ ≤ ‖h‖ * (1/16) * (1/9 + 1/25 + 1/41 + 1/114 + (2:ℝ)/(1*57^2)) + 1/256 := by
    have hB2 : ‖((16:ℂ)/12) * ((1+h) * ((1/(((( 57:ℕ):ℂ)^2))) * d 57))‖ ≤ ‖h‖*(1/16)*((2:ℝ)/(1*57^2)) := by
      simp only [norm_mul, norm_div, norm_one, norm_pow, Complex.norm_natCast, Complex.norm_ofNat, hs1]
      norm_num
      nlinarith [hd_57, hsR, norm_nonneg h, norm_nonneg (d 57)]
    have hpole : ‖(1/16:ℂ) * (d 57 / h)‖ ≤ 1/256 := by
      have hhpos : 0 < ‖h‖ := norm_pos_iff.mpr hne
      have hratio : ‖d 57‖ / ‖h‖ ≤ 1/16 := by rw [div_le_iff₀ hhpos]; nlinarith [hd_57]
      simp only [norm_mul, norm_div, norm_one, Complex.norm_ofNat]
      change (1/16 : ℝ) * (‖d 57‖ / ‖h‖) ≤ 1/256
      calc (1/16 : ℝ) * (‖d 57‖ / ‖h‖) ≤ (1/16) * (1/16) := by nlinarith
        _ = 1/256 := by norm_num
    have t1 := norm_add_le (((1/(((9:ℕ):ℂ)))*d 9 + (1/(((25:ℕ):ℂ)))*d 25 + (1/(((41:ℕ):ℂ)))*d 41) + ((1/(((57:ℕ):ℂ))) * d 57) / 2 + ((16:ℂ)/12) * ((1+h) * ((1/(((( 57:ℕ):ℂ)^2))) * d 57))) ((1/16:ℂ) * (d 57 / h))
    have t2 := norm_add_le (((1/(((9:ℕ):ℂ)))*d 9 + (1/(((25:ℕ):ℂ)))*d 25 + (1/(((41:ℕ):ℂ)))*d 41) + ((1/(((57:ℕ):ℂ))) * d 57) / 2) (((16:ℂ)/12) * ((1+h) * ((1/(((( 57:ℕ):ℂ)^2))) * d 57)))
    have t3 := norm_add_le ((1/(((9:ℕ):ℂ)))*d 9 + (1/(((25:ℕ):ℂ)))*d 25 + (1/(((41:ℕ):ℂ)))*d 41) (((1/(((57:ℕ):ℂ))) * d 57) / 2)
    have t4 := norm_add_le ((1/(((9:ℕ):ℂ)))*d 9 + (1/(((25:ℕ):ℂ)))*d 25) ((1/(((41:ℕ):ℂ)))*d 41)
    have t5 := norm_add_le ((1/(((9:ℕ):ℂ)))*d 9) ((1/(((25:ℕ):ℂ)))*d 25)
    nlinarith [t1,t2,t3,t4,t5,n0,n1,n2,nhalf,hB2,hpole,norm_nonneg h]
  have hR' := hR
  have hh := norm_nonneg h
  nlinarith [hb, hR', hh]
theorem q16_db_11_h6p3 (h s : ℂ) (d : ℕ → ℂ)
    (hR : ‖h‖ ≤ 9/8) (hsR : ‖s‖ ≤ 3/2) (hne : h ≠ 0) (hs1 : ‖(1:ℂ)+h‖ = ‖s‖)
    (hd_11 : ‖d 11‖ ≤ ‖h‖*(1/16)) (hd_27 : ‖d 27‖ ≤ ‖h‖*(1/16)) (hd_43 : ‖d 43‖ ≤ ‖h‖*(1/16)) (hd_59 : ‖d 59‖ ≤ ‖h‖*(1/16)) :
    ‖((1/(((11:ℕ):ℂ)))*d 11 + (1/(((27:ℕ):ℂ)))*d 27 + (1/(((43:ℕ):ℂ)))*d 43) + ((1/(((59:ℕ):ℂ))) * d 59) / 2 + ((16:ℂ)/12) * ((1+h) * ((1/(((( 59:ℕ):ℂ)^2))) * d 59)) + (1/16:ℂ) * (d 59 / h)‖ ≤ (7587:ℝ)/500000 := by
  have n0 : ‖(1/(((11:ℕ):ℂ))) * d 11‖ ≤ ‖h‖*(1/16)*(1/11) := by
    simp only [norm_mul, norm_div, norm_one, Complex.norm_natCast]; norm_num; nlinarith [hd_11, norm_nonneg h]
  have n1 : ‖(1/(((27:ℕ):ℂ))) * d 27‖ ≤ ‖h‖*(1/16)*(1/27) := by
    simp only [norm_mul, norm_div, norm_one, Complex.norm_natCast]; norm_num; nlinarith [hd_27, norm_nonneg h]
  have n2 : ‖(1/(((43:ℕ):ℂ))) * d 43‖ ≤ ‖h‖*(1/16)*(1/43) := by
    simp only [norm_mul, norm_div, norm_one, Complex.norm_natCast]; norm_num; nlinarith [hd_43, norm_nonneg h]
  have nhalf : ‖((1/(((59:ℕ):ℂ))) * d 59) / 2‖ ≤ ‖h‖*(1/16)*(1/118) := by
    simp only [norm_div, norm_mul, norm_one, Complex.norm_natCast, Complex.norm_ofNat]; norm_num; nlinarith [hd_59, norm_nonneg h]
  have hb : ‖((1/(((11:ℕ):ℂ)))*d 11 + (1/(((27:ℕ):ℂ)))*d 27 + (1/(((43:ℕ):ℂ)))*d 43) + ((1/(((59:ℕ):ℂ))) * d 59) / 2 + ((16:ℂ)/12) * ((1+h) * ((1/(((( 59:ℕ):ℂ)^2))) * d 59)) + (1/16:ℂ) * (d 59 / h)‖ ≤ ‖h‖ * (1/16) * (1/11 + 1/27 + 1/43 + 1/118 + (2:ℝ)/(1*59^2)) + 1/256 := by
    have hB2 : ‖((16:ℂ)/12) * ((1+h) * ((1/(((( 59:ℕ):ℂ)^2))) * d 59))‖ ≤ ‖h‖*(1/16)*((2:ℝ)/(1*59^2)) := by
      simp only [norm_mul, norm_div, norm_one, norm_pow, Complex.norm_natCast, Complex.norm_ofNat, hs1]
      norm_num
      nlinarith [hd_59, hsR, norm_nonneg h, norm_nonneg (d 59)]
    have hpole : ‖(1/16:ℂ) * (d 59 / h)‖ ≤ 1/256 := by
      have hhpos : 0 < ‖h‖ := norm_pos_iff.mpr hne
      have hratio : ‖d 59‖ / ‖h‖ ≤ 1/16 := by rw [div_le_iff₀ hhpos]; nlinarith [hd_59]
      simp only [norm_mul, norm_div, norm_one, Complex.norm_ofNat]
      change (1/16 : ℝ) * (‖d 59‖ / ‖h‖) ≤ 1/256
      calc (1/16 : ℝ) * (‖d 59‖ / ‖h‖) ≤ (1/16) * (1/16) := by nlinarith
        _ = 1/256 := by norm_num
    have t1 := norm_add_le (((1/(((11:ℕ):ℂ)))*d 11 + (1/(((27:ℕ):ℂ)))*d 27 + (1/(((43:ℕ):ℂ)))*d 43) + ((1/(((59:ℕ):ℂ))) * d 59) / 2 + ((16:ℂ)/12) * ((1+h) * ((1/(((( 59:ℕ):ℂ)^2))) * d 59))) ((1/16:ℂ) * (d 59 / h))
    have t2 := norm_add_le (((1/(((11:ℕ):ℂ)))*d 11 + (1/(((27:ℕ):ℂ)))*d 27 + (1/(((43:ℕ):ℂ)))*d 43) + ((1/(((59:ℕ):ℂ))) * d 59) / 2) (((16:ℂ)/12) * ((1+h) * ((1/(((( 59:ℕ):ℂ)^2))) * d 59)))
    have t3 := norm_add_le ((1/(((11:ℕ):ℂ)))*d 11 + (1/(((27:ℕ):ℂ)))*d 27 + (1/(((43:ℕ):ℂ)))*d 43) (((1/(((59:ℕ):ℂ))) * d 59) / 2)
    have t4 := norm_add_le ((1/(((11:ℕ):ℂ)))*d 11 + (1/(((27:ℕ):ℂ)))*d 27) ((1/(((43:ℕ):ℂ)))*d 43)
    have t5 := norm_add_le ((1/(((11:ℕ):ℂ)))*d 11) ((1/(((27:ℕ):ℂ)))*d 27)
    nlinarith [t1,t2,t3,t4,t5,n0,n1,n2,nhalf,hB2,hpole,norm_nonneg h]
  have hR' := hR
  have hh := norm_nonneg h
  nlinarith [hb, hR', hh]
theorem q16_db_13_h6p3 (h s : ℂ) (d : ℕ → ℂ)
    (hR : ‖h‖ ≤ 9/8) (hsR : ‖s‖ ≤ 3/2) (hne : h ≠ 0) (hs1 : ‖(1:ℂ)+h‖ = ‖s‖)
    (hd_13 : ‖d 13‖ ≤ ‖h‖*(1/16)) (hd_29 : ‖d 29‖ ≤ ‖h‖*(1/16)) (hd_45 : ‖d 45‖ ≤ ‖h‖*(1/16)) (hd_61 : ‖d 61‖ ≤ ‖h‖*(1/16)) :
    ‖((1/(((13:ℕ):ℂ)))*d 13 + (1/(((29:ℕ):ℂ)))*d 29 + (1/(((45:ℕ):ℂ)))*d 45) + ((1/(((61:ℕ):ℂ))) * d 61) / 2 + ((16:ℂ)/12) * ((1+h) * ((1/(((( 61:ℕ):ℂ)^2))) * d 61)) + (1/16:ℂ) * (d 61 / h)‖ ≤ (13917:ℝ)/1000000 := by
  have n0 : ‖(1/(((13:ℕ):ℂ))) * d 13‖ ≤ ‖h‖*(1/16)*(1/13) := by
    simp only [norm_mul, norm_div, norm_one, Complex.norm_natCast]; norm_num; nlinarith [hd_13, norm_nonneg h]
  have n1 : ‖(1/(((29:ℕ):ℂ))) * d 29‖ ≤ ‖h‖*(1/16)*(1/29) := by
    simp only [norm_mul, norm_div, norm_one, Complex.norm_natCast]; norm_num; nlinarith [hd_29, norm_nonneg h]
  have n2 : ‖(1/(((45:ℕ):ℂ))) * d 45‖ ≤ ‖h‖*(1/16)*(1/45) := by
    simp only [norm_mul, norm_div, norm_one, Complex.norm_natCast]; norm_num; nlinarith [hd_45, norm_nonneg h]
  have nhalf : ‖((1/(((61:ℕ):ℂ))) * d 61) / 2‖ ≤ ‖h‖*(1/16)*(1/122) := by
    simp only [norm_div, norm_mul, norm_one, Complex.norm_natCast, Complex.norm_ofNat]; norm_num; nlinarith [hd_61, norm_nonneg h]
  have hb : ‖((1/(((13:ℕ):ℂ)))*d 13 + (1/(((29:ℕ):ℂ)))*d 29 + (1/(((45:ℕ):ℂ)))*d 45) + ((1/(((61:ℕ):ℂ))) * d 61) / 2 + ((16:ℂ)/12) * ((1+h) * ((1/(((( 61:ℕ):ℂ)^2))) * d 61)) + (1/16:ℂ) * (d 61 / h)‖ ≤ ‖h‖ * (1/16) * (1/13 + 1/29 + 1/45 + 1/122 + (2:ℝ)/(1*61^2)) + 1/256 := by
    have hB2 : ‖((16:ℂ)/12) * ((1+h) * ((1/(((( 61:ℕ):ℂ)^2))) * d 61))‖ ≤ ‖h‖*(1/16)*((2:ℝ)/(1*61^2)) := by
      simp only [norm_mul, norm_div, norm_one, norm_pow, Complex.norm_natCast, Complex.norm_ofNat, hs1]
      norm_num
      nlinarith [hd_61, hsR, norm_nonneg h, norm_nonneg (d 61)]
    have hpole : ‖(1/16:ℂ) * (d 61 / h)‖ ≤ 1/256 := by
      have hhpos : 0 < ‖h‖ := norm_pos_iff.mpr hne
      have hratio : ‖d 61‖ / ‖h‖ ≤ 1/16 := by rw [div_le_iff₀ hhpos]; nlinarith [hd_61]
      simp only [norm_mul, norm_div, norm_one, Complex.norm_ofNat]
      change (1/16 : ℝ) * (‖d 61‖ / ‖h‖) ≤ 1/256
      calc (1/16 : ℝ) * (‖d 61‖ / ‖h‖) ≤ (1/16) * (1/16) := by nlinarith
        _ = 1/256 := by norm_num
    have t1 := norm_add_le (((1/(((13:ℕ):ℂ)))*d 13 + (1/(((29:ℕ):ℂ)))*d 29 + (1/(((45:ℕ):ℂ)))*d 45) + ((1/(((61:ℕ):ℂ))) * d 61) / 2 + ((16:ℂ)/12) * ((1+h) * ((1/(((( 61:ℕ):ℂ)^2))) * d 61))) ((1/16:ℂ) * (d 61 / h))
    have t2 := norm_add_le (((1/(((13:ℕ):ℂ)))*d 13 + (1/(((29:ℕ):ℂ)))*d 29 + (1/(((45:ℕ):ℂ)))*d 45) + ((1/(((61:ℕ):ℂ))) * d 61) / 2) (((16:ℂ)/12) * ((1+h) * ((1/(((( 61:ℕ):ℂ)^2))) * d 61)))
    have t3 := norm_add_le ((1/(((13:ℕ):ℂ)))*d 13 + (1/(((29:ℕ):ℂ)))*d 29 + (1/(((45:ℕ):ℂ)))*d 45) (((1/(((61:ℕ):ℂ))) * d 61) / 2)
    have t4 := norm_add_le ((1/(((13:ℕ):ℂ)))*d 13 + (1/(((29:ℕ):ℂ)))*d 29) ((1/(((45:ℕ):ℂ)))*d 45)
    have t5 := norm_add_le ((1/(((13:ℕ):ℂ)))*d 13) ((1/(((29:ℕ):ℂ)))*d 29)
    nlinarith [t1,t2,t3,t4,t5,n0,n1,n2,nhalf,hB2,hpole,norm_nonneg h]
  have hR' := hR
  have hh := norm_nonneg h
  nlinarith [hb, hR', hh]
theorem q16_db_15_h6p3 (h s : ℂ) (d : ℕ → ℂ)
    (hR : ‖h‖ ≤ 9/8) (hsR : ‖s‖ ≤ 3/2) (hne : h ≠ 0) (hs1 : ‖(1:ℂ)+h‖ = ‖s‖)
    (hd_15 : ‖d 15‖ ≤ ‖h‖*(1/16)) (hd_31 : ‖d 31‖ ≤ ‖h‖*(1/16)) (hd_47 : ‖d 47‖ ≤ ‖h‖*(1/16)) (hd_63 : ‖d 63‖ ≤ ‖h‖*(1/16)) :
    ‖((1/(((15:ℕ):ℂ)))*d 15 + (1/(((31:ℕ):ℂ)))*d 31 + (1/(((47:ℕ):ℂ)))*d 47) + ((1/(((63:ℕ):ℂ))) * d 63) / 2 + ((16:ℂ)/12) * ((1+h) * ((1/(((( 63:ℕ):ℂ)^2))) * d 63)) + (1/16:ℂ) * (d 63 / h)‖ ≤ (1619:ℝ)/125000 := by
  have n0 : ‖(1/(((15:ℕ):ℂ))) * d 15‖ ≤ ‖h‖*(1/16)*(1/15) := by
    simp only [norm_mul, norm_div, norm_one, Complex.norm_natCast]; norm_num; nlinarith [hd_15, norm_nonneg h]
  have n1 : ‖(1/(((31:ℕ):ℂ))) * d 31‖ ≤ ‖h‖*(1/16)*(1/31) := by
    simp only [norm_mul, norm_div, norm_one, Complex.norm_natCast]; norm_num; nlinarith [hd_31, norm_nonneg h]
  have n2 : ‖(1/(((47:ℕ):ℂ))) * d 47‖ ≤ ‖h‖*(1/16)*(1/47) := by
    simp only [norm_mul, norm_div, norm_one, Complex.norm_natCast]; norm_num; nlinarith [hd_47, norm_nonneg h]
  have nhalf : ‖((1/(((63:ℕ):ℂ))) * d 63) / 2‖ ≤ ‖h‖*(1/16)*(1/126) := by
    simp only [norm_div, norm_mul, norm_one, Complex.norm_natCast, Complex.norm_ofNat]; norm_num; nlinarith [hd_63, norm_nonneg h]
  have hb : ‖((1/(((15:ℕ):ℂ)))*d 15 + (1/(((31:ℕ):ℂ)))*d 31 + (1/(((47:ℕ):ℂ)))*d 47) + ((1/(((63:ℕ):ℂ))) * d 63) / 2 + ((16:ℂ)/12) * ((1+h) * ((1/(((( 63:ℕ):ℂ)^2))) * d 63)) + (1/16:ℂ) * (d 63 / h)‖ ≤ ‖h‖ * (1/16) * (1/15 + 1/31 + 1/47 + 1/126 + (2:ℝ)/(1*63^2)) + 1/256 := by
    have hB2 : ‖((16:ℂ)/12) * ((1+h) * ((1/(((( 63:ℕ):ℂ)^2))) * d 63))‖ ≤ ‖h‖*(1/16)*((2:ℝ)/(1*63^2)) := by
      simp only [norm_mul, norm_div, norm_one, norm_pow, Complex.norm_natCast, Complex.norm_ofNat, hs1]
      norm_num
      nlinarith [hd_63, hsR, norm_nonneg h, norm_nonneg (d 63)]
    have hpole : ‖(1/16:ℂ) * (d 63 / h)‖ ≤ 1/256 := by
      have hhpos : 0 < ‖h‖ := norm_pos_iff.mpr hne
      have hratio : ‖d 63‖ / ‖h‖ ≤ 1/16 := by rw [div_le_iff₀ hhpos]; nlinarith [hd_63]
      simp only [norm_mul, norm_div, norm_one, Complex.norm_ofNat]
      change (1/16 : ℝ) * (‖d 63‖ / ‖h‖) ≤ 1/256
      calc (1/16 : ℝ) * (‖d 63‖ / ‖h‖) ≤ (1/16) * (1/16) := by nlinarith
        _ = 1/256 := by norm_num
    have t1 := norm_add_le (((1/(((15:ℕ):ℂ)))*d 15 + (1/(((31:ℕ):ℂ)))*d 31 + (1/(((47:ℕ):ℂ)))*d 47) + ((1/(((63:ℕ):ℂ))) * d 63) / 2 + ((16:ℂ)/12) * ((1+h) * ((1/(((( 63:ℕ):ℂ)^2))) * d 63))) ((1/16:ℂ) * (d 63 / h))
    have t2 := norm_add_le (((1/(((15:ℕ):ℂ)))*d 15 + (1/(((31:ℕ):ℂ)))*d 31 + (1/(((47:ℕ):ℂ)))*d 47) + ((1/(((63:ℕ):ℂ))) * d 63) / 2) (((16:ℂ)/12) * ((1+h) * ((1/(((( 63:ℕ):ℂ)^2))) * d 63)))
    have t3 := norm_add_le ((1/(((15:ℕ):ℂ)))*d 15 + (1/(((31:ℕ):ℂ)))*d 31 + (1/(((47:ℕ):ℂ)))*d 47) (((1/(((63:ℕ):ℂ))) * d 63) / 2)
    have t4 := norm_add_le ((1/(((15:ℕ):ℂ)))*d 15 + (1/(((31:ℕ):ℂ)))*d 31) ((1/(((47:ℕ):ℂ)))*d 47)
    have t5 := norm_add_le ((1/(((15:ℕ):ℂ)))*d 15) ((1/(((31:ℕ):ℂ)))*d 31)
    nlinarith [t1,t2,t3,t4,t5,n0,n1,n2,nhalf,hB2,hpole,norm_nonneg h]
  have hR' := hR
  have hh := norm_nonneg h
  nlinarith [hb, hR', hh]
end LeanLab.HelfgottMajor.Feed1127LowZeroEMHalf
