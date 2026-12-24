import Mathlib.NumberTheory.LSeries.DirichletContinuation
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Calculus.Deriv.Star
import Mathlib.Analysis.Complex.ExponentialBounds
namespace LeanLab.HelfgottMajor.Feed1127LowZeroEMHalf
open Complex
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option Elab.async false in
theorem q15_db_1_r9x2 (h s : ℂ) (d : ℕ → ℂ)
    (hR : ‖h‖ ≤ 9/8) (hsR : ‖s‖ ≤ 3/2) (hne : h ≠ 0) (hs1 : ‖(1:ℂ)+h‖ = ‖s‖)
    (hd_1 : ‖d 1‖ ≤ ‖h‖*(1/16)) (hd_16 : ‖d 16‖ ≤ ‖h‖*(1/16)) (hd_31 : ‖d 31‖ ≤ ‖h‖*(1/16)) (hd_46 : ‖d 46‖ ≤ ‖h‖*(1/16)) :
    ‖((1/(((1:ℕ):ℂ)))*d 1 + (1/(((16:ℕ):ℂ)))*d 16 + (1/(((31:ℕ):ℂ)))*d 31) + ((1/(((46:ℕ):ℂ))) * d 46) / 2 + ((15:ℂ)/12) * ((1+h) * ((1/(((( 46:ℕ):ℂ)^2))) * d 46)) + (1/15:ℂ) * (d 46 / h)‖ ≤ (81969:ℝ)/1000000 := by
  have n0 : ‖(1/(((1:ℕ):ℂ))) * d 1‖ ≤ ‖h‖*(1/16)*(1/1) := by
    simp only [norm_mul, norm_div, norm_one, Complex.norm_natCast]; norm_num; nlinarith [hd_1, norm_nonneg h]
  have n1 : ‖(1/(((16:ℕ):ℂ))) * d 16‖ ≤ ‖h‖*(1/16)*(1/16) := by
    simp only [norm_mul, norm_div, norm_one, Complex.norm_natCast]; norm_num; nlinarith [hd_16, norm_nonneg h]
  have n2 : ‖(1/(((31:ℕ):ℂ))) * d 31‖ ≤ ‖h‖*(1/16)*(1/31) := by
    simp only [norm_mul, norm_div, norm_one, Complex.norm_natCast]; norm_num; nlinarith [hd_31, norm_nonneg h]
  have nhalf : ‖((1/(((46:ℕ):ℂ))) * d 46) / 2‖ ≤ ‖h‖*(1/16)*(1/92) := by
    simp only [norm_div, norm_mul, norm_one, Complex.norm_natCast, Complex.norm_ofNat]; norm_num; nlinarith [hd_46, norm_nonneg h]
  have hb : ‖((1/(((1:ℕ):ℂ)))*d 1 + (1/(((16:ℕ):ℂ)))*d 16 + (1/(((31:ℕ):ℂ)))*d 31) + ((1/(((46:ℕ):ℂ))) * d 46) / 2 + ((15:ℂ)/12) * ((1+h) * ((1/(((( 46:ℕ):ℂ)^2))) * d 46)) + (1/15:ℂ) * (d 46 / h)‖ ≤ ‖h‖ * (1/16) * (1/1 + 1/16 + 1/31 + 1/92 + (15:ℝ)/(8*46^2)) + 1/240 := by
    have hB2 : ‖((15:ℂ)/12) * ((1+h) * ((1/(((( 46:ℕ):ℂ)^2))) * d 46))‖ ≤ ‖h‖*(1/16)*(15:ℝ)/(8*46^2) := by
      simp only [norm_mul, norm_div, norm_one, norm_pow, Complex.norm_natCast, Complex.norm_ofNat, hs1]
      norm_num
      nlinarith [hd_46, hsR, norm_nonneg h, norm_nonneg (d 46)]
    have hpole : ‖(1/15:ℂ) * (d 46 / h)‖ ≤ 1/240 := by
      have hhpos : 0 < ‖h‖ := norm_pos_iff.mpr hne
      have hratio : ‖d 46‖ / ‖h‖ ≤ 1/16 := by rw [div_le_iff₀ hhpos]; nlinarith [hd_46]
      simp only [norm_mul, norm_div, norm_one, Complex.norm_ofNat]
      change (1/15 : ℝ) * (‖d 46‖ / ‖h‖) ≤ 1/240
      calc (1/15 : ℝ) * (‖d 46‖ / ‖h‖) ≤ (1/15) * (1/16) := by nlinarith
        _ = 1/240 := by norm_num
    have t1 := norm_add_le (((1/(((1:ℕ):ℂ)))*d 1 + (1/(((16:ℕ):ℂ)))*d 16 + (1/(((31:ℕ):ℂ)))*d 31) + ((1/(((46:ℕ):ℂ))) * d 46) / 2 + ((15:ℂ)/12) * ((1+h) * ((1/(((( 46:ℕ):ℂ)^2))) * d 46))) ((1/15:ℂ) * (d 46 / h))
    have t2 := norm_add_le (((1/(((1:ℕ):ℂ)))*d 1 + (1/(((16:ℕ):ℂ)))*d 16 + (1/(((31:ℕ):ℂ)))*d 31) + ((1/(((46:ℕ):ℂ))) * d 46) / 2) (((15:ℂ)/12) * ((1+h) * ((1/(((( 46:ℕ):ℂ)^2))) * d 46)))
    have t3 := norm_add_le ((1/(((1:ℕ):ℂ)))*d 1 + (1/(((16:ℕ):ℂ)))*d 16 + (1/(((31:ℕ):ℂ)))*d 31) (((1/(((46:ℕ):ℂ))) * d 46) / 2)
    have t4 := norm_add_le ((1/(((1:ℕ):ℂ)))*d 1 + (1/(((16:ℕ):ℂ)))*d 16) ((1/(((31:ℕ):ℂ)))*d 31)
    have t5 := norm_add_le ((1/(((1:ℕ):ℂ)))*d 1) ((1/(((16:ℕ):ℂ)))*d 16)
    nlinarith [t1,t2,t3,t4,t5,n0,n1,n2,nhalf,hB2,hpole,norm_nonneg h]
  have hR' := hR
  have hh := norm_nonneg h
  nlinarith [hb, hR', hh]
theorem q15_db_2_r9x2 (h s : ℂ) (d : ℕ → ℂ)
    (hR : ‖h‖ ≤ 9/8) (hsR : ‖s‖ ≤ 3/2) (hne : h ≠ 0) (hs1 : ‖(1:ℂ)+h‖ = ‖s‖)
    (hd_2 : ‖d 2‖ ≤ ‖h‖*(1/16)) (hd_17 : ‖d 17‖ ≤ ‖h‖*(1/16)) (hd_32 : ‖d 32‖ ≤ ‖h‖*(1/16)) (hd_47 : ‖d 47‖ ≤ ‖h‖*(1/16)) :
    ‖((1/(((2:ℕ):ℂ)))*d 2 + (1/(((17:ℕ):ℂ)))*d 17 + (1/(((32:ℕ):ℂ)))*d 32) + ((1/(((47:ℕ):ℂ))) * d 47) / 2 + ((15:ℂ)/12) * ((1+h) * ((1/(((( 47:ℕ):ℂ)^2))) * d 47)) + (1/15:ℂ) * (d 47 / h)‖ ≤ (726:ℝ)/15625 := by
  have n0 : ‖(1/(((2:ℕ):ℂ))) * d 2‖ ≤ ‖h‖*(1/16)*(1/2) := by
    simp only [norm_mul, norm_div, norm_one, Complex.norm_natCast]; norm_num; nlinarith [hd_2, norm_nonneg h]
  have n1 : ‖(1/(((17:ℕ):ℂ))) * d 17‖ ≤ ‖h‖*(1/16)*(1/17) := by
    simp only [norm_mul, norm_div, norm_one, Complex.norm_natCast]; norm_num; nlinarith [hd_17, norm_nonneg h]
  have n2 : ‖(1/(((32:ℕ):ℂ))) * d 32‖ ≤ ‖h‖*(1/16)*(1/32) := by
    simp only [norm_mul, norm_div, norm_one, Complex.norm_natCast]; norm_num; nlinarith [hd_32, norm_nonneg h]
  have nhalf : ‖((1/(((47:ℕ):ℂ))) * d 47) / 2‖ ≤ ‖h‖*(1/16)*(1/94) := by
    simp only [norm_div, norm_mul, norm_one, Complex.norm_natCast, Complex.norm_ofNat]; norm_num; nlinarith [hd_47, norm_nonneg h]
  have hb : ‖((1/(((2:ℕ):ℂ)))*d 2 + (1/(((17:ℕ):ℂ)))*d 17 + (1/(((32:ℕ):ℂ)))*d 32) + ((1/(((47:ℕ):ℂ))) * d 47) / 2 + ((15:ℂ)/12) * ((1+h) * ((1/(((( 47:ℕ):ℂ)^2))) * d 47)) + (1/15:ℂ) * (d 47 / h)‖ ≤ ‖h‖ * (1/16) * (1/2 + 1/17 + 1/32 + 1/94 + (15:ℝ)/(8*47^2)) + 1/240 := by
    have hB2 : ‖((15:ℂ)/12) * ((1+h) * ((1/(((( 47:ℕ):ℂ)^2))) * d 47))‖ ≤ ‖h‖*(1/16)*(15:ℝ)/(8*47^2) := by
      simp only [norm_mul, norm_div, norm_one, norm_pow, Complex.norm_natCast, Complex.norm_ofNat, hs1]
      norm_num
      nlinarith [hd_47, hsR, norm_nonneg h, norm_nonneg (d 47)]
    have hpole : ‖(1/15:ℂ) * (d 47 / h)‖ ≤ 1/240 := by
      have hhpos : 0 < ‖h‖ := norm_pos_iff.mpr hne
      have hratio : ‖d 47‖ / ‖h‖ ≤ 1/16 := by rw [div_le_iff₀ hhpos]; nlinarith [hd_47]
      simp only [norm_mul, norm_div, norm_one, Complex.norm_ofNat]
      change (1/15 : ℝ) * (‖d 47‖ / ‖h‖) ≤ 1/240
      calc (1/15 : ℝ) * (‖d 47‖ / ‖h‖) ≤ (1/15) * (1/16) := by nlinarith
        _ = 1/240 := by norm_num
    have t1 := norm_add_le (((1/(((2:ℕ):ℂ)))*d 2 + (1/(((17:ℕ):ℂ)))*d 17 + (1/(((32:ℕ):ℂ)))*d 32) + ((1/(((47:ℕ):ℂ))) * d 47) / 2 + ((15:ℂ)/12) * ((1+h) * ((1/(((( 47:ℕ):ℂ)^2))) * d 47))) ((1/15:ℂ) * (d 47 / h))
    have t2 := norm_add_le (((1/(((2:ℕ):ℂ)))*d 2 + (1/(((17:ℕ):ℂ)))*d 17 + (1/(((32:ℕ):ℂ)))*d 32) + ((1/(((47:ℕ):ℂ))) * d 47) / 2) (((15:ℂ)/12) * ((1+h) * ((1/(((( 47:ℕ):ℂ)^2))) * d 47)))
    have t3 := norm_add_le ((1/(((2:ℕ):ℂ)))*d 2 + (1/(((17:ℕ):ℂ)))*d 17 + (1/(((32:ℕ):ℂ)))*d 32) (((1/(((47:ℕ):ℂ))) * d 47) / 2)
    have t4 := norm_add_le ((1/(((2:ℕ):ℂ)))*d 2 + (1/(((17:ℕ):ℂ)))*d 17) ((1/(((32:ℕ):ℂ)))*d 32)
    have t5 := norm_add_le ((1/(((2:ℕ):ℂ)))*d 2) ((1/(((17:ℕ):ℂ)))*d 17)
    nlinarith [t1,t2,t3,t4,t5,n0,n1,n2,nhalf,hB2,hpole,norm_nonneg h]
  have hR' := hR
  have hh := norm_nonneg h
  nlinarith [hb, hR', hh]
theorem q15_db_4_r9x2 (h s : ℂ) (d : ℕ → ℂ)
    (hR : ‖h‖ ≤ 9/8) (hsR : ‖s‖ ≤ 3/2) (hne : h ≠ 0) (hs1 : ‖(1:ℂ)+h‖ = ‖s‖)
    (hd_4 : ‖d 4‖ ≤ ‖h‖*(1/16)) (hd_19 : ‖d 19‖ ≤ ‖h‖*(1/16)) (hd_34 : ‖d 34‖ ≤ ‖h‖*(1/16)) (hd_49 : ‖d 49‖ ≤ ‖h‖*(1/16)) :
    ‖((1/(((4:ℕ):ℂ)))*d 4 + (1/(((19:ℕ):ℂ)))*d 19 + (1/(((34:ℕ):ℂ)))*d 34) + ((1/(((49:ℕ):ℂ))) * d 49) / 2 + ((15:ℂ)/12) * ((1+h) * ((1/(((( 49:ℕ):ℂ)^2))) * d 49)) + (1/15:ℂ) * (d 49 / h)‖ ≤ (14143:ℝ)/500000 := by
  have n0 : ‖(1/(((4:ℕ):ℂ))) * d 4‖ ≤ ‖h‖*(1/16)*(1/4) := by
    simp only [norm_mul, norm_div, norm_one, Complex.norm_natCast]; norm_num; nlinarith [hd_4, norm_nonneg h]
  have n1 : ‖(1/(((19:ℕ):ℂ))) * d 19‖ ≤ ‖h‖*(1/16)*(1/19) := by
    simp only [norm_mul, norm_div, norm_one, Complex.norm_natCast]; norm_num; nlinarith [hd_19, norm_nonneg h]
  have n2 : ‖(1/(((34:ℕ):ℂ))) * d 34‖ ≤ ‖h‖*(1/16)*(1/34) := by
    simp only [norm_mul, norm_div, norm_one, Complex.norm_natCast]; norm_num; nlinarith [hd_34, norm_nonneg h]
  have nhalf : ‖((1/(((49:ℕ):ℂ))) * d 49) / 2‖ ≤ ‖h‖*(1/16)*(1/98) := by
    simp only [norm_div, norm_mul, norm_one, Complex.norm_natCast, Complex.norm_ofNat]; norm_num; nlinarith [hd_49, norm_nonneg h]
  have hb : ‖((1/(((4:ℕ):ℂ)))*d 4 + (1/(((19:ℕ):ℂ)))*d 19 + (1/(((34:ℕ):ℂ)))*d 34) + ((1/(((49:ℕ):ℂ))) * d 49) / 2 + ((15:ℂ)/12) * ((1+h) * ((1/(((( 49:ℕ):ℂ)^2))) * d 49)) + (1/15:ℂ) * (d 49 / h)‖ ≤ ‖h‖ * (1/16) * (1/4 + 1/19 + 1/34 + 1/98 + (15:ℝ)/(8*49^2)) + 1/240 := by
    have hB2 : ‖((15:ℂ)/12) * ((1+h) * ((1/(((( 49:ℕ):ℂ)^2))) * d 49))‖ ≤ ‖h‖*(1/16)*(15:ℝ)/(8*49^2) := by
      simp only [norm_mul, norm_div, norm_one, norm_pow, Complex.norm_natCast, Complex.norm_ofNat, hs1]
      norm_num
      nlinarith [hd_49, hsR, norm_nonneg h, norm_nonneg (d 49)]
    have hpole : ‖(1/15:ℂ) * (d 49 / h)‖ ≤ 1/240 := by
      have hhpos : 0 < ‖h‖ := norm_pos_iff.mpr hne
      have hratio : ‖d 49‖ / ‖h‖ ≤ 1/16 := by rw [div_le_iff₀ hhpos]; nlinarith [hd_49]
      simp only [norm_mul, norm_div, norm_one, Complex.norm_ofNat]
      change (1/15 : ℝ) * (‖d 49‖ / ‖h‖) ≤ 1/240
      calc (1/15 : ℝ) * (‖d 49‖ / ‖h‖) ≤ (1/15) * (1/16) := by nlinarith
        _ = 1/240 := by norm_num
    have t1 := norm_add_le (((1/(((4:ℕ):ℂ)))*d 4 + (1/(((19:ℕ):ℂ)))*d 19 + (1/(((34:ℕ):ℂ)))*d 34) + ((1/(((49:ℕ):ℂ))) * d 49) / 2 + ((15:ℂ)/12) * ((1+h) * ((1/(((( 49:ℕ):ℂ)^2))) * d 49))) ((1/15:ℂ) * (d 49 / h))
    have t2 := norm_add_le (((1/(((4:ℕ):ℂ)))*d 4 + (1/(((19:ℕ):ℂ)))*d 19 + (1/(((34:ℕ):ℂ)))*d 34) + ((1/(((49:ℕ):ℂ))) * d 49) / 2) (((15:ℂ)/12) * ((1+h) * ((1/(((( 49:ℕ):ℂ)^2))) * d 49)))
    have t3 := norm_add_le ((1/(((4:ℕ):ℂ)))*d 4 + (1/(((19:ℕ):ℂ)))*d 19 + (1/(((34:ℕ):ℂ)))*d 34) (((1/(((49:ℕ):ℂ))) * d 49) / 2)
    have t4 := norm_add_le ((1/(((4:ℕ):ℂ)))*d 4 + (1/(((19:ℕ):ℂ)))*d 19) ((1/(((34:ℕ):ℂ)))*d 34)
    have t5 := norm_add_le ((1/(((4:ℕ):ℂ)))*d 4) ((1/(((19:ℕ):ℂ)))*d 19)
    nlinarith [t1,t2,t3,t4,t5,n0,n1,n2,nhalf,hB2,hpole,norm_nonneg h]
  have hR' := hR
  have hh := norm_nonneg h
  nlinarith [hb, hR', hh]
theorem q15_db_7_r9x2 (h s : ℂ) (d : ℕ → ℂ)
    (hR : ‖h‖ ≤ 9/8) (hsR : ‖s‖ ≤ 3/2) (hne : h ≠ 0) (hs1 : ‖(1:ℂ)+h‖ = ‖s‖)
    (hd_7 : ‖d 7‖ ≤ ‖h‖*(1/16)) (hd_22 : ‖d 22‖ ≤ ‖h‖*(1/16)) (hd_37 : ‖d 37‖ ≤ ‖h‖*(1/16)) (hd_52 : ‖d 52‖ ≤ ‖h‖*(1/16)) :
    ‖((1/(((7:ℕ):ℂ)))*d 7 + (1/(((22:ℕ):ℂ)))*d 22 + (1/(((37:ℕ):ℂ)))*d 37) + ((1/(((52:ℕ):ℂ))) * d 52) / 2 + ((15:ℂ)/12) * ((1+h) * ((1/(((( 52:ℕ):ℂ)^2))) * d 52)) + (1/15:ℂ) * (d 52 / h)‖ ≤ (20033:ℝ)/1000000 := by
  have n0 : ‖(1/(((7:ℕ):ℂ))) * d 7‖ ≤ ‖h‖*(1/16)*(1/7) := by
    simp only [norm_mul, norm_div, norm_one, Complex.norm_natCast]; norm_num; nlinarith [hd_7, norm_nonneg h]
  have n1 : ‖(1/(((22:ℕ):ℂ))) * d 22‖ ≤ ‖h‖*(1/16)*(1/22) := by
    simp only [norm_mul, norm_div, norm_one, Complex.norm_natCast]; norm_num; nlinarith [hd_22, norm_nonneg h]
  have n2 : ‖(1/(((37:ℕ):ℂ))) * d 37‖ ≤ ‖h‖*(1/16)*(1/37) := by
    simp only [norm_mul, norm_div, norm_one, Complex.norm_natCast]; norm_num; nlinarith [hd_37, norm_nonneg h]
  have nhalf : ‖((1/(((52:ℕ):ℂ))) * d 52) / 2‖ ≤ ‖h‖*(1/16)*(1/104) := by
    simp only [norm_div, norm_mul, norm_one, Complex.norm_natCast, Complex.norm_ofNat]; norm_num; nlinarith [hd_52, norm_nonneg h]
  have hb : ‖((1/(((7:ℕ):ℂ)))*d 7 + (1/(((22:ℕ):ℂ)))*d 22 + (1/(((37:ℕ):ℂ)))*d 37) + ((1/(((52:ℕ):ℂ))) * d 52) / 2 + ((15:ℂ)/12) * ((1+h) * ((1/(((( 52:ℕ):ℂ)^2))) * d 52)) + (1/15:ℂ) * (d 52 / h)‖ ≤ ‖h‖ * (1/16) * (1/7 + 1/22 + 1/37 + 1/104 + (15:ℝ)/(8*52^2)) + 1/240 := by
    have hB2 : ‖((15:ℂ)/12) * ((1+h) * ((1/(((( 52:ℕ):ℂ)^2))) * d 52))‖ ≤ ‖h‖*(1/16)*(15:ℝ)/(8*52^2) := by
      simp only [norm_mul, norm_div, norm_one, norm_pow, Complex.norm_natCast, Complex.norm_ofNat, hs1]
      norm_num
      nlinarith [hd_52, hsR, norm_nonneg h, norm_nonneg (d 52)]
    have hpole : ‖(1/15:ℂ) * (d 52 / h)‖ ≤ 1/240 := by
      have hhpos : 0 < ‖h‖ := norm_pos_iff.mpr hne
      have hratio : ‖d 52‖ / ‖h‖ ≤ 1/16 := by rw [div_le_iff₀ hhpos]; nlinarith [hd_52]
      simp only [norm_mul, norm_div, norm_one, Complex.norm_ofNat]
      change (1/15 : ℝ) * (‖d 52‖ / ‖h‖) ≤ 1/240
      calc (1/15 : ℝ) * (‖d 52‖ / ‖h‖) ≤ (1/15) * (1/16) := by nlinarith
        _ = 1/240 := by norm_num
    have t1 := norm_add_le (((1/(((7:ℕ):ℂ)))*d 7 + (1/(((22:ℕ):ℂ)))*d 22 + (1/(((37:ℕ):ℂ)))*d 37) + ((1/(((52:ℕ):ℂ))) * d 52) / 2 + ((15:ℂ)/12) * ((1+h) * ((1/(((( 52:ℕ):ℂ)^2))) * d 52))) ((1/15:ℂ) * (d 52 / h))
    have t2 := norm_add_le (((1/(((7:ℕ):ℂ)))*d 7 + (1/(((22:ℕ):ℂ)))*d 22 + (1/(((37:ℕ):ℂ)))*d 37) + ((1/(((52:ℕ):ℂ))) * d 52) / 2) (((15:ℂ)/12) * ((1+h) * ((1/(((( 52:ℕ):ℂ)^2))) * d 52)))
    have t3 := norm_add_le ((1/(((7:ℕ):ℂ)))*d 7 + (1/(((22:ℕ):ℂ)))*d 22 + (1/(((37:ℕ):ℂ)))*d 37) (((1/(((52:ℕ):ℂ))) * d 52) / 2)
    have t4 := norm_add_le ((1/(((7:ℕ):ℂ)))*d 7 + (1/(((22:ℕ):ℂ)))*d 22) ((1/(((37:ℕ):ℂ)))*d 37)
    have t5 := norm_add_le ((1/(((7:ℕ):ℂ)))*d 7) ((1/(((22:ℕ):ℂ)))*d 22)
    nlinarith [t1,t2,t3,t4,t5,n0,n1,n2,nhalf,hB2,hpole,norm_nonneg h]
  have hR' := hR
  have hh := norm_nonneg h
  nlinarith [hb, hR', hh]
theorem q15_db_8_r9x2 (h s : ℂ) (d : ℕ → ℂ)
    (hR : ‖h‖ ≤ 9/8) (hsR : ‖s‖ ≤ 3/2) (hne : h ≠ 0) (hs1 : ‖(1:ℂ)+h‖ = ‖s‖)
    (hd_8 : ‖d 8‖ ≤ ‖h‖*(1/16)) (hd_23 : ‖d 23‖ ≤ ‖h‖*(1/16)) (hd_38 : ‖d 38‖ ≤ ‖h‖*(1/16)) (hd_53 : ‖d 53‖ ≤ ‖h‖*(1/16)) :
    ‖((1/(((8:ℕ):ℂ)))*d 8 + (1/(((23:ℕ):ℂ)))*d 23 + (1/(((38:ℕ):ℂ)))*d 38) + ((1/(((53:ℕ):ℂ))) * d 53) / 2 + ((15:ℂ)/12) * ((1+h) * ((1/(((( 53:ℕ):ℂ)^2))) * d 53)) + (1/15:ℂ) * (d 53 / h)‖ ≤ (9287:ℝ)/500000 := by
  have n0 : ‖(1/(((8:ℕ):ℂ))) * d 8‖ ≤ ‖h‖*(1/16)*(1/8) := by
    simp only [norm_mul, norm_div, norm_one, Complex.norm_natCast]; norm_num; nlinarith [hd_8, norm_nonneg h]
  have n1 : ‖(1/(((23:ℕ):ℂ))) * d 23‖ ≤ ‖h‖*(1/16)*(1/23) := by
    simp only [norm_mul, norm_div, norm_one, Complex.norm_natCast]; norm_num; nlinarith [hd_23, norm_nonneg h]
  have n2 : ‖(1/(((38:ℕ):ℂ))) * d 38‖ ≤ ‖h‖*(1/16)*(1/38) := by
    simp only [norm_mul, norm_div, norm_one, Complex.norm_natCast]; norm_num; nlinarith [hd_38, norm_nonneg h]
  have nhalf : ‖((1/(((53:ℕ):ℂ))) * d 53) / 2‖ ≤ ‖h‖*(1/16)*(1/106) := by
    simp only [norm_div, norm_mul, norm_one, Complex.norm_natCast, Complex.norm_ofNat]; norm_num; nlinarith [hd_53, norm_nonneg h]
  have hb : ‖((1/(((8:ℕ):ℂ)))*d 8 + (1/(((23:ℕ):ℂ)))*d 23 + (1/(((38:ℕ):ℂ)))*d 38) + ((1/(((53:ℕ):ℂ))) * d 53) / 2 + ((15:ℂ)/12) * ((1+h) * ((1/(((( 53:ℕ):ℂ)^2))) * d 53)) + (1/15:ℂ) * (d 53 / h)‖ ≤ ‖h‖ * (1/16) * (1/8 + 1/23 + 1/38 + 1/106 + (15:ℝ)/(8*53^2)) + 1/240 := by
    have hB2 : ‖((15:ℂ)/12) * ((1+h) * ((1/(((( 53:ℕ):ℂ)^2))) * d 53))‖ ≤ ‖h‖*(1/16)*(15:ℝ)/(8*53^2) := by
      simp only [norm_mul, norm_div, norm_one, norm_pow, Complex.norm_natCast, Complex.norm_ofNat, hs1]
      norm_num
      nlinarith [hd_53, hsR, norm_nonneg h, norm_nonneg (d 53)]
    have hpole : ‖(1/15:ℂ) * (d 53 / h)‖ ≤ 1/240 := by
      have hhpos : 0 < ‖h‖ := norm_pos_iff.mpr hne
      have hratio : ‖d 53‖ / ‖h‖ ≤ 1/16 := by rw [div_le_iff₀ hhpos]; nlinarith [hd_53]
      simp only [norm_mul, norm_div, norm_one, Complex.norm_ofNat]
      change (1/15 : ℝ) * (‖d 53‖ / ‖h‖) ≤ 1/240
      calc (1/15 : ℝ) * (‖d 53‖ / ‖h‖) ≤ (1/15) * (1/16) := by nlinarith
        _ = 1/240 := by norm_num
    have t1 := norm_add_le (((1/(((8:ℕ):ℂ)))*d 8 + (1/(((23:ℕ):ℂ)))*d 23 + (1/(((38:ℕ):ℂ)))*d 38) + ((1/(((53:ℕ):ℂ))) * d 53) / 2 + ((15:ℂ)/12) * ((1+h) * ((1/(((( 53:ℕ):ℂ)^2))) * d 53))) ((1/15:ℂ) * (d 53 / h))
    have t2 := norm_add_le (((1/(((8:ℕ):ℂ)))*d 8 + (1/(((23:ℕ):ℂ)))*d 23 + (1/(((38:ℕ):ℂ)))*d 38) + ((1/(((53:ℕ):ℂ))) * d 53) / 2) (((15:ℂ)/12) * ((1+h) * ((1/(((( 53:ℕ):ℂ)^2))) * d 53)))
    have t3 := norm_add_le ((1/(((8:ℕ):ℂ)))*d 8 + (1/(((23:ℕ):ℂ)))*d 23 + (1/(((38:ℕ):ℂ)))*d 38) (((1/(((53:ℕ):ℂ))) * d 53) / 2)
    have t4 := norm_add_le ((1/(((8:ℕ):ℂ)))*d 8 + (1/(((23:ℕ):ℂ)))*d 23) ((1/(((38:ℕ):ℂ)))*d 38)
    have t5 := norm_add_le ((1/(((8:ℕ):ℂ)))*d 8) ((1/(((23:ℕ):ℂ)))*d 23)
    nlinarith [t1,t2,t3,t4,t5,n0,n1,n2,nhalf,hB2,hpole,norm_nonneg h]
  have hR' := hR
  have hh := norm_nonneg h
  nlinarith [hb, hR', hh]
theorem q15_db_11_r9x2 (h s : ℂ) (d : ℕ → ℂ)
    (hR : ‖h‖ ≤ 9/8) (hsR : ‖s‖ ≤ 3/2) (hne : h ≠ 0) (hs1 : ‖(1:ℂ)+h‖ = ‖s‖)
    (hd_11 : ‖d 11‖ ≤ ‖h‖*(1/16)) (hd_26 : ‖d 26‖ ≤ ‖h‖*(1/16)) (hd_41 : ‖d 41‖ ≤ ‖h‖*(1/16)) (hd_56 : ‖d 56‖ ≤ ‖h‖*(1/16)) :
    ‖((1/(((11:ℕ):ℂ)))*d 11 + (1/(((26:ℕ):ℂ)))*d 26 + (1/(((41:ℕ):ℂ)))*d 41) + ((1/(((56:ℕ):ℂ))) * d 56) / 2 + ((15:ℂ)/12) * ((1+h) * ((1/(((( 56:ℕ):ℂ)^2))) * d 56)) + (1/15:ℂ) * (d 56 / h)‖ ≤ (489:ℝ)/31250 := by
  have n0 : ‖(1/(((11:ℕ):ℂ))) * d 11‖ ≤ ‖h‖*(1/16)*(1/11) := by
    simp only [norm_mul, norm_div, norm_one, Complex.norm_natCast]; norm_num; nlinarith [hd_11, norm_nonneg h]
  have n1 : ‖(1/(((26:ℕ):ℂ))) * d 26‖ ≤ ‖h‖*(1/16)*(1/26) := by
    simp only [norm_mul, norm_div, norm_one, Complex.norm_natCast]; norm_num; nlinarith [hd_26, norm_nonneg h]
  have n2 : ‖(1/(((41:ℕ):ℂ))) * d 41‖ ≤ ‖h‖*(1/16)*(1/41) := by
    simp only [norm_mul, norm_div, norm_one, Complex.norm_natCast]; norm_num; nlinarith [hd_41, norm_nonneg h]
  have nhalf : ‖((1/(((56:ℕ):ℂ))) * d 56) / 2‖ ≤ ‖h‖*(1/16)*(1/112) := by
    simp only [norm_div, norm_mul, norm_one, Complex.norm_natCast, Complex.norm_ofNat]; norm_num; nlinarith [hd_56, norm_nonneg h]
  have hb : ‖((1/(((11:ℕ):ℂ)))*d 11 + (1/(((26:ℕ):ℂ)))*d 26 + (1/(((41:ℕ):ℂ)))*d 41) + ((1/(((56:ℕ):ℂ))) * d 56) / 2 + ((15:ℂ)/12) * ((1+h) * ((1/(((( 56:ℕ):ℂ)^2))) * d 56)) + (1/15:ℂ) * (d 56 / h)‖ ≤ ‖h‖ * (1/16) * (1/11 + 1/26 + 1/41 + 1/112 + (15:ℝ)/(8*56^2)) + 1/240 := by
    have hB2 : ‖((15:ℂ)/12) * ((1+h) * ((1/(((( 56:ℕ):ℂ)^2))) * d 56))‖ ≤ ‖h‖*(1/16)*(15:ℝ)/(8*56^2) := by
      simp only [norm_mul, norm_div, norm_one, norm_pow, Complex.norm_natCast, Complex.norm_ofNat, hs1]
      norm_num
      nlinarith [hd_56, hsR, norm_nonneg h, norm_nonneg (d 56)]
    have hpole : ‖(1/15:ℂ) * (d 56 / h)‖ ≤ 1/240 := by
      have hhpos : 0 < ‖h‖ := norm_pos_iff.mpr hne
      have hratio : ‖d 56‖ / ‖h‖ ≤ 1/16 := by rw [div_le_iff₀ hhpos]; nlinarith [hd_56]
      simp only [norm_mul, norm_div, norm_one, Complex.norm_ofNat]
      change (1/15 : ℝ) * (‖d 56‖ / ‖h‖) ≤ 1/240
      calc (1/15 : ℝ) * (‖d 56‖ / ‖h‖) ≤ (1/15) * (1/16) := by nlinarith
        _ = 1/240 := by norm_num
    have t1 := norm_add_le (((1/(((11:ℕ):ℂ)))*d 11 + (1/(((26:ℕ):ℂ)))*d 26 + (1/(((41:ℕ):ℂ)))*d 41) + ((1/(((56:ℕ):ℂ))) * d 56) / 2 + ((15:ℂ)/12) * ((1+h) * ((1/(((( 56:ℕ):ℂ)^2))) * d 56))) ((1/15:ℂ) * (d 56 / h))
    have t2 := norm_add_le (((1/(((11:ℕ):ℂ)))*d 11 + (1/(((26:ℕ):ℂ)))*d 26 + (1/(((41:ℕ):ℂ)))*d 41) + ((1/(((56:ℕ):ℂ))) * d 56) / 2) (((15:ℂ)/12) * ((1+h) * ((1/(((( 56:ℕ):ℂ)^2))) * d 56)))
    have t3 := norm_add_le ((1/(((11:ℕ):ℂ)))*d 11 + (1/(((26:ℕ):ℂ)))*d 26 + (1/(((41:ℕ):ℂ)))*d 41) (((1/(((56:ℕ):ℂ))) * d 56) / 2)
    have t4 := norm_add_le ((1/(((11:ℕ):ℂ)))*d 11 + (1/(((26:ℕ):ℂ)))*d 26) ((1/(((41:ℕ):ℂ)))*d 41)
    have t5 := norm_add_le ((1/(((11:ℕ):ℂ)))*d 11) ((1/(((26:ℕ):ℂ)))*d 26)
    nlinarith [t1,t2,t3,t4,t5,n0,n1,n2,nhalf,hB2,hpole,norm_nonneg h]
  have hR' := hR
  have hh := norm_nonneg h
  nlinarith [hb, hR', hh]
theorem q15_db_13_r9x2 (h s : ℂ) (d : ℕ → ℂ)
    (hR : ‖h‖ ≤ 9/8) (hsR : ‖s‖ ≤ 3/2) (hne : h ≠ 0) (hs1 : ‖(1:ℂ)+h‖ = ‖s‖)
    (hd_13 : ‖d 13‖ ≤ ‖h‖*(1/16)) (hd_28 : ‖d 28‖ ≤ ‖h‖*(1/16)) (hd_43 : ‖d 43‖ ≤ ‖h‖*(1/16)) (hd_58 : ‖d 58‖ ≤ ‖h‖*(1/16)) :
    ‖((1/(((13:ℕ):ℂ)))*d 13 + (1/(((28:ℕ):ℂ)))*d 28 + (1/(((43:ℕ):ℂ)))*d 43) + ((1/(((58:ℕ):ℂ))) * d 58) / 2 + ((15:ℂ)/12) * ((1+h) * ((1/(((( 58:ℕ):ℂ)^2))) * d 58)) + (1/15:ℂ) * (d 58 / h)‖ ≤ (14367:ℝ)/1000000 := by
  have n0 : ‖(1/(((13:ℕ):ℂ))) * d 13‖ ≤ ‖h‖*(1/16)*(1/13) := by
    simp only [norm_mul, norm_div, norm_one, Complex.norm_natCast]; norm_num; nlinarith [hd_13, norm_nonneg h]
  have n1 : ‖(1/(((28:ℕ):ℂ))) * d 28‖ ≤ ‖h‖*(1/16)*(1/28) := by
    simp only [norm_mul, norm_div, norm_one, Complex.norm_natCast]; norm_num; nlinarith [hd_28, norm_nonneg h]
  have n2 : ‖(1/(((43:ℕ):ℂ))) * d 43‖ ≤ ‖h‖*(1/16)*(1/43) := by
    simp only [norm_mul, norm_div, norm_one, Complex.norm_natCast]; norm_num; nlinarith [hd_43, norm_nonneg h]
  have nhalf : ‖((1/(((58:ℕ):ℂ))) * d 58) / 2‖ ≤ ‖h‖*(1/16)*(1/116) := by
    simp only [norm_div, norm_mul, norm_one, Complex.norm_natCast, Complex.norm_ofNat]; norm_num; nlinarith [hd_58, norm_nonneg h]
  have hb : ‖((1/(((13:ℕ):ℂ)))*d 13 + (1/(((28:ℕ):ℂ)))*d 28 + (1/(((43:ℕ):ℂ)))*d 43) + ((1/(((58:ℕ):ℂ))) * d 58) / 2 + ((15:ℂ)/12) * ((1+h) * ((1/(((( 58:ℕ):ℂ)^2))) * d 58)) + (1/15:ℂ) * (d 58 / h)‖ ≤ ‖h‖ * (1/16) * (1/13 + 1/28 + 1/43 + 1/116 + (15:ℝ)/(8*58^2)) + 1/240 := by
    have hB2 : ‖((15:ℂ)/12) * ((1+h) * ((1/(((( 58:ℕ):ℂ)^2))) * d 58))‖ ≤ ‖h‖*(1/16)*(15:ℝ)/(8*58^2) := by
      simp only [norm_mul, norm_div, norm_one, norm_pow, Complex.norm_natCast, Complex.norm_ofNat, hs1]
      norm_num
      nlinarith [hd_58, hsR, norm_nonneg h, norm_nonneg (d 58)]
    have hpole : ‖(1/15:ℂ) * (d 58 / h)‖ ≤ 1/240 := by
      have hhpos : 0 < ‖h‖ := norm_pos_iff.mpr hne
      have hratio : ‖d 58‖ / ‖h‖ ≤ 1/16 := by rw [div_le_iff₀ hhpos]; nlinarith [hd_58]
      simp only [norm_mul, norm_div, norm_one, Complex.norm_ofNat]
      change (1/15 : ℝ) * (‖d 58‖ / ‖h‖) ≤ 1/240
      calc (1/15 : ℝ) * (‖d 58‖ / ‖h‖) ≤ (1/15) * (1/16) := by nlinarith
        _ = 1/240 := by norm_num
    have t1 := norm_add_le (((1/(((13:ℕ):ℂ)))*d 13 + (1/(((28:ℕ):ℂ)))*d 28 + (1/(((43:ℕ):ℂ)))*d 43) + ((1/(((58:ℕ):ℂ))) * d 58) / 2 + ((15:ℂ)/12) * ((1+h) * ((1/(((( 58:ℕ):ℂ)^2))) * d 58))) ((1/15:ℂ) * (d 58 / h))
    have t2 := norm_add_le (((1/(((13:ℕ):ℂ)))*d 13 + (1/(((28:ℕ):ℂ)))*d 28 + (1/(((43:ℕ):ℂ)))*d 43) + ((1/(((58:ℕ):ℂ))) * d 58) / 2) (((15:ℂ)/12) * ((1+h) * ((1/(((( 58:ℕ):ℂ)^2))) * d 58)))
    have t3 := norm_add_le ((1/(((13:ℕ):ℂ)))*d 13 + (1/(((28:ℕ):ℂ)))*d 28 + (1/(((43:ℕ):ℂ)))*d 43) (((1/(((58:ℕ):ℂ))) * d 58) / 2)
    have t4 := norm_add_le ((1/(((13:ℕ):ℂ)))*d 13 + (1/(((28:ℕ):ℂ)))*d 28) ((1/(((43:ℕ):ℂ)))*d 43)
    have t5 := norm_add_le ((1/(((13:ℕ):ℂ)))*d 13) ((1/(((28:ℕ):ℂ)))*d 28)
    nlinarith [t1,t2,t3,t4,t5,n0,n1,n2,nhalf,hB2,hpole,norm_nonneg h]
  have hR' := hR
  have hh := norm_nonneg h
  nlinarith [hb, hR', hh]
theorem q15_db_14_r9x2 (h s : ℂ) (d : ℕ → ℂ)
    (hR : ‖h‖ ≤ 9/8) (hsR : ‖s‖ ≤ 3/2) (hne : h ≠ 0) (hs1 : ‖(1:ℂ)+h‖ = ‖s‖)
    (hd_14 : ‖d 14‖ ≤ ‖h‖*(1/16)) (hd_29 : ‖d 29‖ ≤ ‖h‖*(1/16)) (hd_44 : ‖d 44‖ ≤ ‖h‖*(1/16)) (hd_59 : ‖d 59‖ ≤ ‖h‖*(1/16)) :
    ‖((1/(((14:ℕ):ℂ)))*d 14 + (1/(((29:ℕ):ℂ)))*d 29 + (1/(((44:ℕ):ℂ)))*d 44) + ((1/(((59:ℕ):ℂ))) * d 59) / 2 + ((15:ℂ)/12) * ((1+h) * ((1/(((( 59:ℕ):ℂ)^2))) * d 59)) + (1/15:ℂ) * (d 59 / h)‖ ≤ (6923:ℝ)/500000 := by
  have n0 : ‖(1/(((14:ℕ):ℂ))) * d 14‖ ≤ ‖h‖*(1/16)*(1/14) := by
    simp only [norm_mul, norm_div, norm_one, Complex.norm_natCast]; norm_num; nlinarith [hd_14, norm_nonneg h]
  have n1 : ‖(1/(((29:ℕ):ℂ))) * d 29‖ ≤ ‖h‖*(1/16)*(1/29) := by
    simp only [norm_mul, norm_div, norm_one, Complex.norm_natCast]; norm_num; nlinarith [hd_29, norm_nonneg h]
  have n2 : ‖(1/(((44:ℕ):ℂ))) * d 44‖ ≤ ‖h‖*(1/16)*(1/44) := by
    simp only [norm_mul, norm_div, norm_one, Complex.norm_natCast]; norm_num; nlinarith [hd_44, norm_nonneg h]
  have nhalf : ‖((1/(((59:ℕ):ℂ))) * d 59) / 2‖ ≤ ‖h‖*(1/16)*(1/118) := by
    simp only [norm_div, norm_mul, norm_one, Complex.norm_natCast, Complex.norm_ofNat]; norm_num; nlinarith [hd_59, norm_nonneg h]
  have hb : ‖((1/(((14:ℕ):ℂ)))*d 14 + (1/(((29:ℕ):ℂ)))*d 29 + (1/(((44:ℕ):ℂ)))*d 44) + ((1/(((59:ℕ):ℂ))) * d 59) / 2 + ((15:ℂ)/12) * ((1+h) * ((1/(((( 59:ℕ):ℂ)^2))) * d 59)) + (1/15:ℂ) * (d 59 / h)‖ ≤ ‖h‖ * (1/16) * (1/14 + 1/29 + 1/44 + 1/118 + (15:ℝ)/(8*59^2)) + 1/240 := by
    have hB2 : ‖((15:ℂ)/12) * ((1+h) * ((1/(((( 59:ℕ):ℂ)^2))) * d 59))‖ ≤ ‖h‖*(1/16)*(15:ℝ)/(8*59^2) := by
      simp only [norm_mul, norm_div, norm_one, norm_pow, Complex.norm_natCast, Complex.norm_ofNat, hs1]
      norm_num
      nlinarith [hd_59, hsR, norm_nonneg h, norm_nonneg (d 59)]
    have hpole : ‖(1/15:ℂ) * (d 59 / h)‖ ≤ 1/240 := by
      have hhpos : 0 < ‖h‖ := norm_pos_iff.mpr hne
      have hratio : ‖d 59‖ / ‖h‖ ≤ 1/16 := by rw [div_le_iff₀ hhpos]; nlinarith [hd_59]
      simp only [norm_mul, norm_div, norm_one, Complex.norm_ofNat]
      change (1/15 : ℝ) * (‖d 59‖ / ‖h‖) ≤ 1/240
      calc (1/15 : ℝ) * (‖d 59‖ / ‖h‖) ≤ (1/15) * (1/16) := by nlinarith
        _ = 1/240 := by norm_num
    have t1 := norm_add_le (((1/(((14:ℕ):ℂ)))*d 14 + (1/(((29:ℕ):ℂ)))*d 29 + (1/(((44:ℕ):ℂ)))*d 44) + ((1/(((59:ℕ):ℂ))) * d 59) / 2 + ((15:ℂ)/12) * ((1+h) * ((1/(((( 59:ℕ):ℂ)^2))) * d 59))) ((1/15:ℂ) * (d 59 / h))
    have t2 := norm_add_le (((1/(((14:ℕ):ℂ)))*d 14 + (1/(((29:ℕ):ℂ)))*d 29 + (1/(((44:ℕ):ℂ)))*d 44) + ((1/(((59:ℕ):ℂ))) * d 59) / 2) (((15:ℂ)/12) * ((1+h) * ((1/(((( 59:ℕ):ℂ)^2))) * d 59)))
    have t3 := norm_add_le ((1/(((14:ℕ):ℂ)))*d 14 + (1/(((29:ℕ):ℂ)))*d 29 + (1/(((44:ℕ):ℂ)))*d 44) (((1/(((59:ℕ):ℂ))) * d 59) / 2)
    have t4 := norm_add_le ((1/(((14:ℕ):ℂ)))*d 14 + (1/(((29:ℕ):ℂ)))*d 29) ((1/(((44:ℕ):ℂ)))*d 44)
    have t5 := norm_add_le ((1/(((14:ℕ):ℂ)))*d 14) ((1/(((29:ℕ):ℂ)))*d 29)
    nlinarith [t1,t2,t3,t4,t5,n0,n1,n2,nhalf,hB2,hpole,norm_nonneg h]
  have hR' := hR
  have hh := norm_nonneg h
  nlinarith [hb, hR', hh]
end LeanLab.HelfgottMajor.Feed1127LowZeroEMHalf
