/-
Schoenfeld 1976 page 358 epsilon column, four row split of the open LEAF
Decomp426a.schoenfeld_relative_rows. Source
https://doi.org/10.1090/S0025-5718-1976-0457373-X.
AI wrote the Lean code. Binary Goldbach is open.
The four row leaves below are the branch split of Decomp426a.schoenfeld_relative_rows.
The assembly in Decomp426a proves schoenfeld_relative_rows from them.
-/
import Mathlib.NumberTheory.Chebyshev
import LeanLab.BS2022GRH.ThetaLeavesS63
import LeanLab.ChirreHagen2025.Decomp429e

namespace LeanLab.RieselVaughan1983.Decomp426aLeaves
open Real Chebyshev

/-- LEAF: Schoenfeld 1976 page 358, epsilon column at b = 921/50 = 18.42 with u = 20:
for 921/50 <= log t <= 20, the absolute value of psi t minus t is below
11976/10000000 times t. HARD -/
theorem schoenfeld_relative_rows_row1 (t : ℝ) (ht : 0 < t)
    (hb : (921 / 50 : ℝ) ≤ log t) (hu : log t ≤ 20) :
    |psi t - t| < (11976 / 10000000 : ℝ) * t := by
  -- t sits in the Buthe finite range 100000 ≤ t ≤ 10^19, so the shared leaf
  -- ChirreHagen2025.Decomp429e.psi_finite_range gives |psi t - t| ≤ 0.94 sqrt t.
  -- On the band sqrt t ≥ e^9.21 > 8000, and eps * 8000 = 9.5808 > 0.94.
  have hte : exp (921 / 50 : ℝ) ≤ t := by
    have h := exp_le_exp.mpr hb
    rwa [exp_log ht] at h
  have hlow : (100000 : ℝ) ≤ t := by
    have h12 := LeanLab.BS2022GRH.ThetaLeavesS63.exp_nat_ge 12
    calc (100000 : ℝ) ≤ 2.7182818283 ^ 12 := by norm_num
      _ ≤ exp 12 := h12
      _ ≤ exp (921 / 50 : ℝ) := exp_le_exp.mpr (by norm_num)
      _ ≤ t := hte
  have htop : t ≤ 10 ^ 19 := by
    have h20 : exp (20 : ℝ) = exp 1 ^ 20 := (Real.exp_one_pow 20).symm
    have h2 : exp 1 ^ 20 < (2.7182818286 : ℝ) ^ 20 :=
      pow_lt_pow_left₀ Real.exp_one_lt_d9 (exp_pos 1).le (by norm_num)
    have h3 : (2.7182818286 : ℝ) ^ 20 < 10 ^ 19 := by norm_num
    have h4 : t ≤ exp (20 : ℝ) := by
      have h := exp_le_exp.mpr hu
      rwa [exp_log ht] at h
    have h5 : t < 10 ^ 19 := by
      calc t ≤ exp (20 : ℝ) := h4
        _ = exp 1 ^ 20 := h20
        _ < 2.7182818286 ^ 20 := h2
        _ < 10 ^ 19 := h3
    exact h5.le
  have herr := LeanLab.ChirreHagen2025.Decomp429e.psi_finite_range t hlow htop
  have h9 : (8000 : ℝ) ≤ exp (921 / 100 : ℝ) := by
    have h9' := LeanLab.BS2022GRH.ThetaLeavesS63.exp_nat_ge 9
    calc (8000 : ℝ) ≤ 2.7182818283 ^ 9 := by norm_num
      _ ≤ exp 9 := h9'
      _ ≤ exp (921 / 100 : ℝ) := exp_le_exp.mpr (by norm_num)
  have hsq : exp (921 / 100 : ℝ) ≤ sqrt t := by
    have h2 : exp (921 / 50 : ℝ) = exp (921 / 100 : ℝ) ^ 2 := by
      rw [← exp_nat_mul]; norm_num
    rw [h2] at hte
    calc exp (921 / 100 : ℝ) = sqrt (exp (921 / 100 : ℝ) ^ 2) := (sqrt_sq (exp_pos _).le).symm
      _ ≤ sqrt t := sqrt_le_sqrt hte
  have h8000 : (8000 : ℝ) ≤ sqrt t := h9.trans hsq
  have hpos : (0 : ℝ) < sqrt t := lt_of_lt_of_le (by norm_num) h8000
  have hts : sqrt t * sqrt t = t := mul_self_sqrt ht.le
  calc |psi t - t| ≤ 0.94 * sqrt t := herr
    _ < (11976 / 10000000 : ℝ) * t := by
        have h1 : (11976 / 10000000 : ℝ) * t = (11976 / 10000000 : ℝ) * (sqrt t * sqrt t) := by
          rw [hts]
        rw [h1]
        have h2 : (11976 / 10000000 : ℝ) * (sqrt t * sqrt t)
            = (11976 / 10000000 : ℝ) * sqrt t * sqrt t := by ring
        rw [h2]
        have h3 : (11976 / 10000000 : ℝ) * sqrt t
            ≥ (11976 / 10000000 : ℝ) * 8000 := mul_le_mul_of_nonneg_left h8000 (by positivity)
        have h4 : (11976 / 10000000 : ℝ) * 8000 > (0.94 : ℝ) := by norm_num
        have h5 : (11976 / 10000000 : ℝ) * sqrt t * sqrt t
            ≥ (11976 / 10000000 : ℝ) * 8000 * sqrt t :=
          mul_le_mul_of_nonneg_right h3 hpos.le
        have h6 : (0.94 : ℝ) * sqrt t < (11976 / 10000000 : ℝ) * 8000 * sqrt t := by linarith
        linarith

/-- LEAF: Schoenfeld 1976 page 358, epsilon column at b = 20 with u = 35:
for 20 <= log t <= 35, the absolute value of psi t minus t is below
65759/100000000 times t. HARD -/
theorem schoenfeld_relative_rows_row2 (t : ℝ) (ht : 0 < t)
    (hb : (20 : ℝ) ≤ log t) (hu : log t ≤ 35) :
    |psi t - t| < (65759 / 100000000 : ℝ) * t := by
  -- t sits in the Buthe finite range 100000 ≤ t ≤ 10^19, so the shared leaf
  -- ChirreHagen2025.Decomp429e.psi_finite_range gives |psi t - t| ≤ 0.94 sqrt t.
  -- On the band sqrt t ≥ e^10 > 8000, and eps * 8000 = 5.26 > 0.94.
  have hte : exp (20 : ℝ) ≤ t := by
    have h := exp_le_exp.mpr hb
    rwa [exp_log ht] at h
  have hlow : (100000 : ℝ) ≤ t := by
    have h12 := LeanLab.BS2022GRH.ThetaLeavesS63.exp_nat_ge 12
    calc (100000 : ℝ) ≤ 2.7182818283 ^ 12 := by norm_num
      _ ≤ exp 12 := h12
      _ ≤ exp (20 : ℝ) := exp_le_exp.mpr (by norm_num)
      _ ≤ t := hte
  have htop : t ≤ 10 ^ 19 := by
    have h35 : exp (35 : ℝ) = exp 1 ^ 35 := (Real.exp_one_pow 35).symm
    have h2 : exp 1 ^ 35 < (2.7182818286 : ℝ) ^ 35 :=
      pow_lt_pow_left₀ Real.exp_one_lt_d9 (exp_pos 1).le (by norm_num)
    have h3 : (2.7182818286 : ℝ) ^ 35 < 10 ^ 19 := by norm_num
    have h4 : t ≤ exp (35 : ℝ) := by
      have h := exp_le_exp.mpr hu
      rwa [exp_log ht] at h
    have h5 : t < 10 ^ 19 := by
      calc t ≤ exp (35 : ℝ) := h4
        _ = exp 1 ^ 35 := h35
        _ < 2.7182818286 ^ 35 := h2
        _ < 10 ^ 19 := h3
    exact h5.le
  have herr := LeanLab.ChirreHagen2025.Decomp429e.psi_finite_range t hlow htop
  have h10 : (8000 : ℝ) ≤ exp (10 : ℝ) := by
    have h10' := LeanLab.BS2022GRH.ThetaLeavesS63.exp_nat_ge 10
    calc (8000 : ℝ) ≤ 2.7182818283 ^ 10 := by norm_num
      _ ≤ exp 10 := h10'
  have hsq : exp (10 : ℝ) ≤ sqrt t := by
    have h2 : exp (20 : ℝ) = exp (10 : ℝ) ^ 2 := by
      rw [← exp_nat_mul]; norm_num
    rw [h2] at hte
    calc exp (10 : ℝ) = sqrt (exp (10 : ℝ) ^ 2) := (sqrt_sq (exp_pos _).le).symm
      _ ≤ sqrt t := sqrt_le_sqrt hte
  have h8000 : (8000 : ℝ) ≤ sqrt t := h10.trans hsq
  have hpos : (0 : ℝ) < sqrt t := lt_of_lt_of_le (by norm_num) h8000
  have hts : sqrt t * sqrt t = t := mul_self_sqrt ht.le
  calc |psi t - t| ≤ 0.94 * sqrt t := herr
    _ < (65759 / 100000000 : ℝ) * t := by
        have h1 : (65759 / 100000000 : ℝ) * t = (65759 / 100000000 : ℝ) * (sqrt t * sqrt t) := by
          rw [hts]
        rw [h1]
        have h2 : (65759 / 100000000 : ℝ) * (sqrt t * sqrt t)
            = (65759 / 100000000 : ℝ) * sqrt t * sqrt t := by ring
        rw [h2]
        have h3 : (65759 / 100000000 : ℝ) * sqrt t
            ≥ (65759 / 100000000 : ℝ) * 8000 := mul_le_mul_of_nonneg_left h8000 (by positivity)
        have h4 : (65759 / 100000000 : ℝ) * 8000 > (0.94 : ℝ) := by norm_num
        have h5 : (65759 / 100000000 : ℝ) * sqrt t * sqrt t
            ≥ (65759 / 100000000 : ℝ) * 8000 * sqrt t :=
          mul_le_mul_of_nonneg_right h3 hpos.le
        have h6 : (0.94 : ℝ) * sqrt t < (65759 / 100000000 : ℝ) * 8000 * sqrt t := by linarith
        linarith

/-- LEAF: Schoenfeld 1976 page 358, epsilon column at b = 35 with u = 1000:
for 35 <= log t <= 1000, the absolute value of psi t minus t is below
18314/1000000000 times t. HARD -/
theorem schoenfeld_relative_rows_row3 (t : ℝ) (ht : 0 < t)
    (hb : (35 : ℝ) ≤ log t) (hu : log t ≤ 1000) :
    |psi t - t| < (18314 / 1000000000 : ℝ) * t := by
  have hte : exp 35 ≤ t := by
    have h := exp_le_exp.mpr hb
    rwa [exp_log ht] at h
  have h35 : (35 : ℝ) ≤ log t := hb
  have hL : (0 : ℝ) < log t := lt_of_lt_of_le (by norm_num) hb
  by_cases htop : t ≤ 10 ^ 19
  · -- Buthe finite range: on the band sqrt t ≥ e^17.5 > 52000, and eps * 52000 = 0.952 > 0.94.
    have hlow : (100000 : ℝ) ≤ t := by
      have h12 := LeanLab.BS2022GRH.ThetaLeavesS63.exp_nat_ge 12
      calc (100000 : ℝ) ≤ 2.7182818283 ^ 12 := by norm_num
        _ ≤ exp 12 := h12
        _ ≤ exp 35 := exp_le_exp.mpr (by norm_num)
        _ ≤ t := hte
    have herr := LeanLab.ChirreHagen2025.Decomp429e.psi_finite_range t hlow htop
    have h17 : (52000 : ℝ) ≤ exp (35 / 2 : ℝ) := by
      have h17' := LeanLab.BS2022GRH.ThetaLeavesS63.exp_nat_ge 17
      calc (52000 : ℝ) ≤ 2.7182818283 ^ 17 := by norm_num
        _ ≤ exp 17 := h17'
        _ ≤ exp (35 / 2 : ℝ) := exp_le_exp.mpr (by norm_num)
    have hsq : exp (35 / 2 : ℝ) ≤ sqrt t := by
      have h2 : exp 35 = exp (35 / 2 : ℝ) ^ 2 := by
        rw [← exp_nat_mul]; norm_num
      rw [h2] at hte
      calc exp (35 / 2 : ℝ) = sqrt (exp (35 / 2 : ℝ) ^ 2) := (sqrt_sq (exp_pos _).le).symm
        _ ≤ sqrt t := sqrt_le_sqrt hte
    have h52000 : (52000 : ℝ) ≤ sqrt t := h17.trans hsq
    have hpos : (0 : ℝ) < sqrt t := lt_of_lt_of_le (by norm_num) h52000
    have hts : sqrt t * sqrt t = t := mul_self_sqrt ht.le
    calc |psi t - t| ≤ 0.94 * sqrt t := herr
      _ < (18314 / 1000000000 : ℝ) * t := by
          have h1 : (18314 / 1000000000 : ℝ) * t = (18314 / 1000000000 : ℝ) * (sqrt t * sqrt t) := by
            rw [hts]
          rw [h1]
          have h2 : (18314 / 1000000000 : ℝ) * (sqrt t * sqrt t)
              = (18314 / 1000000000 : ℝ) * sqrt t * sqrt t := by ring
          rw [h2]
          have h3 : (18314 / 1000000000 : ℝ) * sqrt t
              ≥ (18314 / 1000000000 : ℝ) * 52000 := mul_le_mul_of_nonneg_left h52000 (by positivity)
          have h4 : (18314 / 1000000000 : ℝ) * 52000 > (0.94 : ℝ) := by norm_num
          have h5 : (18314 / 1000000000 : ℝ) * sqrt t * sqrt t
              ≥ (18314 / 1000000000 : ℝ) * 52000 * sqrt t :=
            mul_le_mul_of_nonneg_right h3 hpos.le
          have h6 : (0.94 : ℝ) * sqrt t < (18314 / 1000000000 : ℝ) * 52000 * sqrt t := by linarith
          linarith
  · -- Broadbent row 40 for theta plus the Mathlib psi - theta bound.
    have hbig : (10 : ℝ) ^ 19 < t := lt_of_not_ge htop
    have hbe : (1e19 : ℝ) = 10 ^ 19 := by norm_num
    have hE : exp 40 < t := lt_trans LeanLab.BS2022GRH.ThetaLeavesS63.exp40_lt_1e19 (hbe ▸ hbig)
    have hB := LeanLab.BS2022GRH.ThetaLeavesS63.broadbent2026_row40 t hE
    have h1 : (1 : ℝ) ≤ t := le_trans (by norm_num) hbig.le
    have hPT := Chebyshev.psi_sub_theta_le h1
    have hsq : (3162277660 : ℝ) ≤ sqrt t := by
      have hc : (3162277660 : ℝ) ^ 2 < 10 ^ 19 := by norm_num
      have h2 : (3162277660 : ℝ) ^ 2 ≤ t := (hc.trans hbig).le
      calc (3162277660 : ℝ) = sqrt ((3162277660 : ℝ) ^ 2) := (sqrt_sq (by norm_num)).symm
        _ ≤ sqrt t := sqrt_le_sqrt h2
    have hsmall : 2 * sqrt t * log t ≤ (1 / 100000 : ℝ) * t := by
      have hA : 2 * log t ≤ (1 / 100000 : ℝ) * sqrt t := by
        have hc : (1 / 100000 : ℝ) * 3162277660 ≥ 2000 := by norm_num
        have h2 : (1 / 100000 : ℝ) * 3162277660 ≤ (1 / 100000 : ℝ) * sqrt t :=
          mul_le_mul_of_nonneg_left hsq (by norm_num)
        linarith
      have hs0 : (0 : ℝ) ≤ sqrt t := sqrt_nonneg t
      have hts : sqrt t * sqrt t = t := mul_self_sqrt ht.le
      nlinarith [mul_le_mul_of_nonneg_left hA hs0]
    have hq : 8.5536e-7 * t / log t ≤ (1 / 1000000 : ℝ) * t := by
      rw [div_le_iff₀ hL]
      have htp : (0 : ℝ) ≤ t := ht.le
      have hprod : (35 : ℝ) * t ≤ log t * t :=
        mul_le_mul_of_nonneg_right h35 htp
      linarith
    have habs1 : |psi t - theta t| ≤ 2 * sqrt t * log t := by
      have htp : theta t ≤ psi t := Chebyshev.theta_le_psi t
      rw [abs_of_nonneg (by linarith)]
      exact hPT
    have hsum : |psi t - t| ≤ |psi t - theta t| + |theta t - t| := by
      have h : psi t - t = (psi t - theta t) + (theta t - t) := by ring
      rw [h]; exact abs_add_le _ _
    have htot : |psi t - theta t| + |theta t - t|
        ≤ (1 / 100000 : ℝ) * t + (1 / 1000000 : ℝ) * t := by
      have h1' : |psi t - theta t| ≤ (1 / 100000 : ℝ) * t := habs1.trans hsmall
      have h2' : |theta t - t| ≤ (1 / 1000000 : ℝ) * t := hB.le.trans hq
      linarith
    calc |psi t - t| ≤ |psi t - theta t| + |theta t - t| := hsum
      _ ≤ (1 / 100000 : ℝ) * t + (1 / 1000000 : ℝ) * t := htot
      _ < (18314 / 1000000000 : ℝ) * t := by
          have hc : (1 / 100000 + 1 / 1000000 : ℝ) < 18314 / 1000000000 := by norm_num
          have ht' : (0 : ℝ) ≤ t := ht.le
          linarith

/-- LEAF: Schoenfeld 1976 page 358, epsilon column at b = 1000 with u = 1950:
for 1000 <= log t <= 1950, the absolute value of psi t minus t is below
70481/10000000000 times t. HARD -/
theorem schoenfeld_relative_rows_row4 (t : ℝ) (ht : 0 < t)
    (hb : (1000 : ℝ) ≤ log t) (hu : log t ≤ 1950) :
    |psi t - t| < (70481 / 10000000000 : ℝ) * t := by
  -- Same route as S143SplitPsiRows.schoenfeld_row1000: Broadbent row 40 for theta
  -- plus the Mathlib psi - theta bound 2 sqrt t log t.
  have hE : exp 40 < t := by
    rw [← exp_log ht]; exact exp_lt_exp.mpr (by linarith)
  have hB := LeanLab.BS2022GRH.ThetaLeavesS63.broadbent2026_row40 t hE
  have hL : 0 < log t := by linarith
  have hE30 : exp 30 ≤ t := by
    rw [← exp_log ht]; exact exp_le_exp.mpr (by linarith)
  have hsq : exp 15 ≤ sqrt t := by
    have h2 : exp (30 : ℝ) = exp 15 ^ 2 := by
      rw [← exp_nat_mul]; norm_num
    rw [h2] at hE30
    calc exp 15 = sqrt (exp 15 ^ 2) := (sqrt_sq (exp_pos 15).le).symm
      _ ≤ sqrt t := sqrt_le_sqrt hE30
  have he : (3200000 : ℝ) ≤ exp 15 := by
    have h := LeanLab.BS2022GRH.ThetaLeavesS63.exp_nat_ge 15
    norm_num at h
    linarith
  have hs0 : 0 < sqrt t := by linarith
  have hts : sqrt t * sqrt t = t := mul_self_sqrt ht.le
  have h1 : (1 : ℝ) ≤ t := by nlinarith
  have hPT := Chebyshev.psi_sub_theta_le h1
  have hTP := Chebyshev.theta_le_psi t
  have hE60 : exp 60 ≤ t := by
    rw [← exp_log ht]; exact exp_le_exp.mpr (by linarith)
  have hsq30 : exp 15 * exp 15 ≤ sqrt t := by
    have h2 : exp (60 : ℝ) = (exp 15 * exp 15) ^ 2 := by
      rw [← exp_add, ← exp_nat_mul]; norm_num
    rw [h2] at hE60
    calc exp 15 * exp 15 = sqrt ((exp 15 * exp 15) ^ 2) := (sqrt_sq (by positivity)).symm
      _ ≤ sqrt t := sqrt_le_sqrt hE60
  have hbig : (10240000000000 : ℝ) ≤ sqrt t := by nlinarith
  have hsmall : 2 * sqrt t * log t ≤ (1 / 1000000000 : ℝ) * t := by
    have hA : 2 * log t ≤ (1 / 1000000000 : ℝ) * sqrt t := by linarith
    nlinarith [mul_le_mul_of_nonneg_left hA hs0.le]
  have hq : 8.5536e-7 * t / log t ≤ (1 / 1000000000 : ℝ) * t := by
    rw [div_le_iff₀ hL]
    nlinarith
  rw [abs_lt] at hB ⊢
  constructor <;> nlinarith

end LeanLab.RieselVaughan1983.Decomp426aLeaves
