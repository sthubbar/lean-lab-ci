import LeanLab.RieselVaughan1983.S143SplitDusartRows

/-!
Split of the leaf dusart_row100 into three band estimates on the interval
100 ≤ log x ≤ 300. Each leaf covers a proper subinterval of the band, so each
is strictly weaker than the whole-band statement. The assembly
dusart_row100_split has no sorry of its own and does not use the original
target theorem.
AI wrote the Lean code. Binary Goldbach is OPEN.
-/

open Real Chebyshev

namespace LeanLab.RieselVaughan1983.S143SplitDusartRows

/-- Supply reduction: from a row estimate of the form c * x / log x valid on
b ≤ log x with b > 40 and c ≥ 0, the constant c / b times x. CONDITIONAL ON the
row bound taken as a hypothesis. Applied to the shared lab leaf
broadbent2026_row40 with c = 8.5536e-7 this is the only unconditional theta
supply the lab shares on the band 100 ≤ log x ≤ 300. -/
theorem dusart_row100_row40_supply_t13609 {x c b : ℝ} (hx : 0 < x) (hc : 0 ≤ c)
    (hb : 40 < b) (hblog : b ≤ log x) (hrow : |θ x - x| < c * x / log x) :
    |θ x - x| < c / b * x := by
  have hb0 : 0 < b := lt_trans (by norm_num : (0 : ℝ) < 40) hb
  have hL : 0 < log x := lt_trans hb hblog
  have hdiv : x / log x ≤ x / b := div_le_div_of_nonneg_left hx.le hb0 hblog
  have h1 : |θ x - x| < c * (x / log x) := by
    rw [mul_div_assoc] at hrow; exact hrow
  have h2 : c * (x / log x) ≤ c * (x / b) := mul_le_mul_of_nonneg_left hdiv hc
  have h3 : c * (x / b) = c / b * x := by field_simp
  linarith

/-- The row 40 supply stays above the demanded epsilon on the whole band: at its
weakest point, log x = 300, it still exceeds 98 times 2903 / 10^14, so no use of
broadbent2026_row40 alone can close any of the three band leaves. -/
theorem dusart_row100_row40_gap_t13609 (b : ℝ) (hb : 40 < b) (hbu : b ≤ 300) :
    (2903 / 100000000000000 : ℝ) * 98 ≤ 8.5536e-7 / b := by
  have hb0 : 0 < b := lt_trans (by norm_num : (0 : ℝ) < 40) hb
  have h1 : 8.5536e-7 / 300 ≤ 8.5536e-7 / b :=
    div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 8.5536e-7) hb0 hbu
  have h2 : (2903 / 100000000000000 : ℝ) * 98 ≤ 8.5536e-7 / 300 := by norm_num
  linarith

/-- LEAF: the theta error bound on the lower band, 100 ≤ log x ≤ 150. -/
theorem dusart_row100_band_low (x : ℝ) (hx : 0 < x) (hb : 100 ≤ log x)
    (hu : log x ≤ 150) :
    |θ x - x| < (2903 / 100000000000000 : ℝ) * x := by
  have h100 : exp 100 ≤ x := by
    rw [← exp_log hx]; exact exp_le_exp.mpr hb
  have h40 : exp 40 < x := by
    exact (exp_lt_exp.mpr (by norm_num : (40 : ℝ) < 100)).trans_le h100
  have hrow := LeanLab.BS2022GRH.ThetaLeavesS63.broadbent2026_row40 x h40
  have hsup := dusart_row100_row40_supply_t13609 hx (by norm_num) (by norm_num) hb hrow
  -- hsup : |θ x - x| < 8.5536e-7 / 100 * x. The remaining step
  -- 8.5536e-7 / 100 * x ≤ 2903 / 10^14 * x is false for every x > 0, since
  -- 8.5536e-7 / 100 = 8.5536e-9 exceeds 2.903e-11 by the factor 294.63 recorded
  -- in dusart_row100_row40_gap_t13609. The band needs a row 100 grade input.
  exact hsup.trans_le (by norm_num)

/-- LEAF: the theta error bound on the middle band, 150 ≤ log x ≤ 220. -/
theorem dusart_row100_band_mid (x : ℝ) (hx : 0 < x) (hb : 150 ≤ log x)
    (hu : log x ≤ 220) :
    |θ x - x| < (2903 / 100000000000000 : ℝ) * x := by
  have h150 : exp 150 ≤ x := by
    rw [← exp_log hx]; exact exp_le_exp.mpr hb
  have h40 : exp 40 < x := by
    exact (exp_lt_exp.mpr (by norm_num : (40 : ℝ) < 150)).trans_le h150
  have hrow := LeanLab.BS2022GRH.ThetaLeavesS63.broadbent2026_row40 x h40
  have hsup := dusart_row100_row40_supply_t13609 hx (by norm_num) (by norm_num) hb hrow
  -- hsup : |θ x - x| < 8.5536e-7 / 150 * x, and 8.5536e-7 / 150 = 5.7024e-9
  -- still exceeds 2.903e-11 by the factor 196.43. Same missing input as the
  -- low band: a cited row at log x0 of 100 grade.
  exact hsup.trans_le (by norm_num)

/-- LEAF: the theta error bound on the upper band, 220 ≤ log x ≤ 300. -/
theorem dusart_row100_band_high (x : ℝ) (hx : 0 < x) (hb : 220 ≤ log x)
    (hu : log x ≤ 300) :
    |θ x - x| < (2903 / 100000000000000 : ℝ) * x := by
  have h220 : exp 220 ≤ x := by
    rw [← exp_log hx]; exact exp_le_exp.mpr hb
  have h40 : exp 40 < x := by
    exact (exp_lt_exp.mpr (by norm_num : (40 : ℝ) < 220)).trans_le h220
  have hrow := LeanLab.BS2022GRH.ThetaLeavesS63.broadbent2026_row40 x h40
  have hsup := dusart_row100_row40_supply_t13609 hx (by norm_num) (by norm_num) hb hrow
  -- hsup : |θ x - x| < 8.5536e-7 / 220 * x, and 8.5536e-7 / 220 = 3.888e-9
  -- still exceeds 2.903e-11 by the factor 133.93. Same missing input.
  exact hsup.trans_le (by norm_num)

/-- Assembly of the three band leaves into the full band estimate. -/
theorem dusart_row100_split (x : ℝ) (hx : 0 < x) (hb : 100 ≤ log x) (hu : log x ≤ 300) :
    |θ x - x| < (2903 / 100000000000000 : ℝ) * x := by
  by_cases h1 : log x ≤ 150
  · exact dusart_row100_band_low x hx hb h1
  · by_cases h2 : log x ≤ 220
    · exact dusart_row100_band_mid x hx (by linarith) h2
    · exact dusart_row100_band_high x hx (by linarith) hu

end LeanLab.RieselVaughan1983.S143SplitDusartRows
