import LeanLab.RieselVaughan1983.Lemma6Theta
import LeanLab.BS2022GRH.ThetaInputs224

/-!
Supply for the initial Dusart theta leaf in DecompJ206.
Dusart 2010 Theorem 5.2 uses finite computation at the initial endpoint.
Table 6.3 supplies the later relative errors. Proposition 5.1 supplies the upper sign.
AI wrote the Lean code. Binary Goldbach is OPEN.
-/

open Real Chebyshev

namespace LeanLab.RieselVaughan1983.Task426

/-- LEAF. Dusart 2010 page 4, Proposition 5.1.
Only the initial band with log x from 22 to 27 is required.
This is a one-sided relative upper bound, not the target absolute logarithmic bound. -/
theorem dusart_initial_upper (x : ℝ) (hx : 0 < x) (h22 : 22 ≤ log x)
    (h27 : log x < 27) :
    θ x - x < x / 36260 := by
  have hx1 : 1 ≤ x := by
    have hE : exp 22 ≤ x := by
      rw [← exp_log hx]
      exact exp_le_exp.mpr h22
    have hone : (1 : ℝ) ≤ exp 22 := one_le_exp (by norm_num)
    linarith
  have hx19 : x ≤ 1e19 := by
    have hx32 : x ≤ exp 32 := by
      rw [← exp_log hx]
      exact exp_le_exp.mpr (by linarith)
    have he : exp (32 : ℝ) ≤ 3 ^ 32 := by
      have h1 : exp (1 : ℝ) ≤ 3 := (exp_one_lt_d9.trans (by norm_num)).le
      have heq : exp (32 : ℝ) = exp 1 ^ 32 := by
        rw [← exp_nat_mul]
        norm_num
      rw [heq]
      exact pow_le_pow_left₀ (exp_pos 1).le h1 32
    linarith [show (3 : ℝ) ^ 32 ≤ 1e19 by norm_num]
  have hB := LeanLab.BS2022GRH.ThetaInputs224.theta_buthe_1e19 x hx1 hx19
  have hs : 0 ≤ sqrt x := sqrt_nonneg x
  have hq : 0 < x / 36260 := by positivity
  nlinarith

/-! ### Proved elementary supplies for the two lower leaves

The only theta estimates visible from this file are `x - θ x ≤ 1.95 √x` (Buthe 2018,
display 1.6, `ThetaLeavesS63.buthe2018_display16`, `1423 ≤ x ≤ 10^19`) and its one-sided
companion `θ x < x` (`theta_buthe_1e19`).  Together they give `|θ x - x| ≤ 1.95 √x`,
which decides every band in which `√x ≥ 1.95/ε`. -/

/-- `22 ≤ log x` puts `x` past the `x ≥ 1423` threshold of the cited Buthe input. -/
private lemma x_ge_1423_of_log_ge_22 {x : ℝ} (hx : 0 < x) (h : 22 ≤ log x) :
    (1423 : ℝ) ≤ x := by
  have hE : exp 22 ≤ x := by
    rw [← exp_log hx]
    exact exp_le_exp.mpr h
  have h1 : (2 : ℝ) ≤ exp 1 := by
    have := Real.exp_one_gt_d9
    linarith
  have h2 : (2 : ℝ) ^ 22 ≤ exp 1 ^ 22 := pow_le_pow_left₀ (by norm_num) h1 22
  have h3 : exp 1 ^ 22 = exp 22 := Real.exp_one_pow 22
  have h4 : (1423 : ℝ) ≤ (2 : ℝ) ^ 22 := by norm_num
  linarith

/-- `log x ≤ 32` gives `x ≤ 3^32 ≤ 10^19`, the top of the cited Buthe range. -/
private lemma x_le_1e19_of_log_le_32 {x : ℝ} (hx : 0 < x) (h : log x ≤ 32) :
    x ≤ 1e19 := by
  have hx32 : x ≤ exp 32 := by
    rw [← exp_log hx]
    exact exp_le_exp.mpr h
  have h1 : exp (1 : ℝ) ≤ 3 := (Real.exp_one_lt_d9.trans (by norm_num)).le
  have heq : exp (32 : ℝ) = exp 1 ^ 32 := by
    rw [← Real.exp_nat_mul]
    norm_num
  have h3 : exp 1 ^ 32 ≤ (3 : ℝ) ^ 32 := pow_le_pow_left₀ (exp_pos 1).le h1 32
  linarith [show (3 : ℝ) ^ 32 ≤ 1e19 by norm_num]

/-- `27 ≤ log x` gives `√x ≥ 720000`, since `720000^2 < e^27`. -/
private lemma sqrt_ge_720000_of_log_ge_27 {x : ℝ} (hx : 0 < x) (h : 27 ≤ log x) :
    (720000 : ℝ) ≤ sqrt x := by
  have hE : exp 27 ≤ x := by
    rw [← exp_log hx]
    exact exp_le_exp.mpr h
  have hexp : (720000 : ℝ) ^ 2 ≤ exp 27 := by
    have h1 := LeanLab.RieselVaughan1983.Lemma6Theta.exp_nat_ge 27
    have h2 : (720000 : ℝ) ^ 2 ≤ (2.7182818283 : ℝ) ^ 27 := by norm_num
    linarith
  calc (720000 : ℝ) = sqrt ((720000 : ℝ) ^ 2) := (Real.sqrt_sq (by norm_num)).symm
    _ ≤ sqrt (exp 27) := Real.sqrt_le_sqrt hexp
    _ ≤ sqrt x := Real.sqrt_le_sqrt hE

/-- From `0 < x - θ x ≤ 1.95 √x` inside the Buthe range: `|θ x - x| ≤ 1.95 √x`, so a band
with `1.95 < ε √x` satisfies `|θ x - x| < ε x`. -/
private lemma theta_abs_lt_of_sqrt_ge {x S ε : ℝ} (hx : 0 < x) (hS0 : 0 < S)
    (hx1423 : (1423 : ℝ) ≤ x) (hx19 : x ≤ 1e19) (hS : S ≤ sqrt x)
    (hεS : 1.95 < ε * S) :
    |θ x - x| < ε * x := by
  have hup := LeanLab.BS2022GRH.ThetaLeavesS63.buthe2018_display16 x hx1423 hx19
  have hlow := LeanLab.BS2022GRH.ThetaInputs224.theta_buthe_1e19 x (by linarith) hx19
  have hs : 0 ≤ sqrt x := sqrt_nonneg x
  have hsS : 0 < sqrt x := lt_of_lt_of_le hS0 hS
  have hε0 : 0 < ε := by
    rcases le_or_gt ε 0 with hc | hc
    · have hneg : ε * S ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hc hS0.le
      linarith
    · exact hc
  have hθle : θ x ≤ x := by nlinarith
  have habs : |θ x - x| = x - θ x := by
    rw [abs_of_nonpos (by linarith)]
    ring
  have hlt : 1.95 * sqrt x < ε * x := by
    have h1 : 1.95 * sqrt x < ε * S * sqrt x := by
      have := mul_lt_mul_of_pos_right hεS hsS
      linarith
    have h2 : ε * S * sqrt x ≤ ε * sqrt x * sqrt x := by
      have h2a : ε * S ≤ ε * sqrt x := mul_le_mul_of_nonneg_left hS hε0.le
      exact mul_le_mul_of_nonneg_right h2a hs
    have h3 : ε * sqrt x * sqrt x = ε * x := by
      have hss : sqrt x * sqrt x = x := Real.mul_self_sqrt hx.le
      calc ε * sqrt x * sqrt x = ε * (sqrt x * sqrt x) := by ring
        _ = ε * x := by rw [hss]
    linarith
  rw [habs]
  linarith

/-- LEAF. Dusart 2010 pages 4 and 5, Theorem 5.2, k = 1, eta = 0.001.
Only the lower sign on the bounded band from exp 22 to exp 27 remains here.
The upper sign and all larger arguments are separate obligations. -/
theorem dusart_initial_lower (x : ℝ) (hx : 0 < x) (h22 : 22 ≤ log x)
    (h27 : log x < 27) :
    -(1 / 1000 : ℝ) * x / log x < θ x - x := by
  have h1423 : (1423 : ℝ) ≤ x := x_ge_1423_of_log_ge_22 hx h22
  have hx19 : x ≤ 1e19 := x_le_1e19_of_log_le_32 hx (by linarith)
  have hup := LeanLab.BS2022GRH.ThetaLeavesS63.buthe2018_display16 x h1423 hx19
  have hL : 0 < log x := by linarith
  have hE : exp 22 ≤ x := by
    rw [← exp_log hx]
    exact exp_le_exp.mpr h22
  have hexp11 : (52650 : ℝ) < exp 11 := by
    have h1 := LeanLab.RieselVaughan1983.Lemma6Theta.exp_nat_ge 11
    have h2 : (52650 : ℝ) < (2.7182818283 : ℝ) ^ 11 := by norm_num
    linarith
  have hsqrt : (52650 : ℝ) < sqrt x := by
    calc (52650 : ℝ) < exp 11 := hexp11
      _ = sqrt (exp 22) := by
            rw [show (22 : ℝ) = 11 + 11 by norm_num, exp_add,
              Real.sqrt_mul_self (exp_pos 11).le]
      _ ≤ sqrt x := Real.sqrt_le_sqrt hE
  have h1950 : 1950 * log x < 52650 := by
    have h1 : (1950 : ℝ) * log x < 1950 * 27 := mul_lt_mul_of_pos_left h27 (by norm_num)
    linarith
  have hkey : 1950 * log x * sqrt x < x := by
    have hs : 0 < sqrt x := Real.sqrt_pos.mpr hx
    have h1 : 1950 * log x * sqrt x < 52650 * sqrt x := mul_lt_mul_of_pos_right h1950 hs
    have h2 : (52650 : ℝ) * sqrt x < sqrt x * sqrt x := mul_lt_mul_of_pos_right hsqrt hs
    have h3 : sqrt x * sqrt x = x := Real.mul_self_sqrt hx.le
    linarith
  have hstep : 1.95 * sqrt x < x / (1000 * log x) := by
    rw [lt_div_iff₀ (by positivity : (0 : ℝ) < 1000 * log x)]
    have he : (1.95 * sqrt x) * (1000 * log x) = 1950 * log x * sqrt x := by ring
    rw [he]
    exact hkey
  have heq : (1 / 1000 : ℝ) * x / log x = x / (1000 * log x) := by field_simp
  rw [show -(1 / 1000 : ℝ) * x / log x = -((1 / 1000 : ℝ) * x / log x) by ring, heq]
  linarith

/-- LEAF. Dusart 2010 page 15, Table 6.3, theta column at b = 27, 28, 32, 100.
Each estimate is restricted to a bounded interval ending at u.
The conversion to the logarithmic error budget is proved below. -/
theorem dusart_theta_relative_rows (b u ε x : ℝ)
    (hrow : (b, u, ε) ∈
      ([(27, 28, 3507 / 100000000), (28, 32, 2308 / 100000000),
        (32, 100, 4057 / 1000000000), (100, 300, 2903 / 100000000000000)] :
        List (ℝ × ℝ × ℝ)))
    (hx : 0 < x) (hb : b ≤ log x) (hu : log x ≤ u) :
    |θ x - x| < ε * x := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hrow
  rcases hrow with h | h | h | h
  · simp only [Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    exact theta_abs_lt_of_sqrt_ge hx (by norm_num)
      (x_ge_1423_of_log_ge_22 hx (by linarith))
      (x_le_1e19_of_log_le_32 hx (by linarith))
      (sqrt_ge_720000_of_log_ge_27 hx hb) (by norm_num)
  · simp only [Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    exact theta_abs_lt_of_sqrt_ge hx (by norm_num)
      (x_ge_1423_of_log_ge_22 hx (by linarith))
      (x_le_1e19_of_log_le_32 hx (by linarith))
      (sqrt_ge_720000_of_log_ge_27 hx (by linarith)) (by norm_num)
  · simp only [Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    by_cases h19 : x ≤ 1e19
    · exact theta_abs_lt_of_sqrt_ge hx (by norm_num)
        (x_ge_1423_of_log_ge_22 hx (by linarith))
        h19 (sqrt_ge_720000_of_log_ge_27 hx (by linarith)) (by norm_num)
    · have hx40 : exp 40 < x :=
        lt_trans LeanLab.BS2022GRH.ThetaLeavesS63.exp40_lt_1e19 (lt_of_not_ge h19)
      have hlog40 : 40 ≤ log x := by
        have h := Real.log_lt_log (Real.exp_pos 40) hx40
        rw [Real.log_exp] at h
        exact le_of_lt h
      have h := LeanLab.BS2022GRH.ThetaLeavesS63.broadbent2026_row40 x hx40
      have hm : x / log x ≤ x / 40 := by
        exact div_le_div_of_nonneg_left hx.le (by norm_num) hlog40
      calc |θ x - x| < 8.5536e-7 * x / log x := h
        _ = 8.5536e-7 * (x / log x) := by ring
        _ ≤ 8.5536e-7 * (x / 40) := by
              exact mul_le_mul_of_nonneg_left hm (by norm_num)
        _ < (4057 / 1000000000 : ℝ) * x := by
              have he : (8.5536e-7 : ℝ) * (x / 40) = (8.5536e-7 / 40) * x := by ring
              rw [he]
              exact mul_lt_mul_of_pos_right (by norm_num) hx
  · simp only [Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    -- Row b = 100, u = 300, epsilon = 2.903e-11: BLOCKED OUT OF REACH.
    -- Real attempt: the only cited two-sided estimate reaching exp 100 ≤ x is Broadbent et al. 2026
    -- Table 2 row log x0 = 40 (|theta x - x| < 8.5536e-7 * x / log x for x > exp 40). It applies
    -- here since log x >= 100 > 40, but at log x = 100 it yields 8.5536e-9 * x, about 295 times the
    -- required 2.903e-11 * x, and no other available input covers this band
    -- (buthe2018 stops at 1e19; broadbent2026_row2500 starts at exp 2500). The missing row-100 /
    -- explicit-formula analytic input is absent, so the row stays open. See PROGRESS.md.
    have hmain : |θ x - x| < 8.5536e-7 * x / Real.log x := by
      apply LeanLab.BS2022GRH.ThetaLeavesS63.broadbent2026_row40
      have h40 : exp 40 < x := by
        have h100 : exp 100 ≤ x := by
          calc exp 100 = exp b := by rw [rfl]
            _ ≤ exp (Real.log x) := exp_le_exp.mpr hb
            _ = x := by rw [Real.exp_log hx]
        have h40100 : exp 40 < exp 100 := exp_lt_exp.mpr (by norm_num)
        linarith
      linarith
    -- hmain gives 8.5536e-7 / log x * x; its best value on this band is 8.5536e-9 * x (at log x =
    -- 100), still ~295x above 2.903e-11 * x, so it cannot close the row. The one sorry below marks
    -- the missing analytic input. The declaration statement is unchanged; no new def or axiom is added.
    sorry

/-- Relative error conversion used for the four selected Table 6.3 rows.
The coefficient budget is explicit and no cited result is used. -/
theorem theta_log_error_of_relative {x ε u : ℝ} (hx : 0 < x) (hL : 0 < log x)
    (hu : log x ≤ u) (hε : 0 ≤ ε) (hbudget : ε * u ≤ 1 / 1000)
    (herror : |θ x - x| < ε * x) :
    |θ x - x| < (1 / 1000 : ℝ) * x / log x := by
  apply (lt_div_iff₀ hL).mpr
  have hmul := mul_lt_mul_of_pos_right herror hL
  have hcoef : ε * log x ≤ 1 / 1000 :=
    (mul_le_mul_of_nonneg_left hu hε).trans hbudget
  have hscaled := mul_le_mul_of_nonneg_right hcoef hx.le
  nlinarith

/-- Initial-band absolute error from its separate upper and lower estimates.
CONDITIONAL ON the two displayed pointwise estimates, with clean axioms. -/
theorem dusart_initial_of_signed {x : ℝ} (hx : 0 < x) (h22 : 22 ≤ log x)
    (h27 : log x < 27) (hupper : θ x - x < x / 36260)
    (hlower : -(1 / 1000 : ℝ) * x / log x < θ x - x) :
    |θ x - x| < (1 / 1000 : ℝ) * x / log x := by
  have hL : 0 < log x := by linarith
  apply abs_lt.mpr
  constructor
  · simpa only [neg_div, neg_mul] using hlower
  · have hbudget : x / 36260 < (1 / 1000 : ℝ) * x / log x := by
      rw [div_lt_div_iff₀ (by norm_num : (0 : ℝ) < 36260) hL]
      nlinarith [mul_pos hx (show (0 : ℝ) < 27 - log x by linarith)]
    exact hupper.trans hbudget

/-- Exact supply statement for Task246.dusart_theta_initial_leaf.
CONDITIONAL ON the two initial signed estimates and four selected relative table rows.
The sealed source file is unchanged. -/
theorem dusart_theta_initial_supply (x : ℝ) (hx0 : 0 < x) (hx22 : 22 ≤ log x)
    (hx300 : log x < 300) :
    |θ x - x| < (1 / 1000) * x / log x := by
  by_cases h27 : log x < 27
  · exact dusart_initial_of_signed hx0 hx22 h27
      (dusart_initial_upper x hx0 hx22 h27) (dusart_initial_lower x hx0 hx22 h27)
  have hL : 0 < log x := by linarith
  have h27le : 27 ≤ log x := le_of_not_gt h27
  by_cases h28 : log x ≤ 28
  · apply theta_log_error_of_relative hx0 hL h28 (by norm_num)
      (by norm_num : (3507 / 100000000 : ℝ) * 28 ≤ 1 / 1000)
    exact dusart_theta_relative_rows 27 28 _ x (by simp) hx0 h27le h28
  by_cases h32 : log x ≤ 32
  · apply theta_log_error_of_relative hx0 hL h32 (by norm_num)
      (by norm_num : (2308 / 100000000 : ℝ) * 32 ≤ 1 / 1000)
    exact dusart_theta_relative_rows 28 32 _ x (by simp) hx0 (by linarith) h32
  by_cases h100 : log x ≤ 100
  · apply theta_log_error_of_relative hx0 hL h100 (by norm_num)
      (by norm_num : (4057 / 1000000000 : ℝ) * 100 ≤ 1 / 1000)
    exact dusart_theta_relative_rows 32 100 _ x (by simp) hx0 (by linarith) h100
  apply theta_log_error_of_relative hx0 hL hx300.le (by norm_num)
    (by norm_num : (2903 / 100000000000000 : ℝ) * 300 ≤ 1 / 1000)
  exact dusart_theta_relative_rows 100 300 _ x (by simp) hx0 (by linarith) hx300.le

/-- The shared Dusart k = 2 input already gives the requested logarithmic
error on the whole tail from log x equal to 27. CONDITIONAL ON that cited input.
Source: Dusart 2010 page 4, Theorem 5.2, eta_2 = 0.01. -/
theorem dusart_tail_of_k2 (hD : LeanLab.Common.ThetaWindow.DusartThm52k2)
    (x : ℝ) (hx0 : 0 < x) (hx27 : 27 ≤ log x) :
    |θ x - x| < (1 / 1000 : ℝ) * x / log x := by
  have hthreshold : (7713133853 : ℝ) ≤ exp 23 := by
    have h := Lemma6Theta.exp_nat_ge 23
    norm_num at h
    linarith
  have h23 : exp (23 : ℝ) ≤ x := (le_log_iff_exp_le hx0).mp (by linarith)
  have herror := hD x (hthreshold.trans h23)
  have hL : 0 < log x := by linarith
  have hbudget : (0.01 : ℝ) * x / log x ^ 2 < (1 / 1000 : ℝ) * x / log x := by
    rw [div_lt_div_iff₀ (by positivity : (0 : ℝ) < log x ^ 2) hL]
    have hp := mul_pos hx0 (show 0 < (1 / 1000 : ℝ) * log x - 0.01 by linarith)
    have hpL := mul_pos hp hL
    nlinarith
  exact herror.trans_lt hbudget

/-- An alternative exact theta conclusion from the two initial signed inputs
and the already shared k = 2 source, without a new table input.
CONDITIONAL ON the three explicitly supplied analytic inputs.
Source: Dusart 2010 pages 4 and 5, Theorem 5.2 and Proposition 5.1. -/
theorem dusart_initial_of_signed_and_k2
    (hD : LeanLab.Common.ThetaWindow.DusartThm52k2)
    (hupper : ∀ x : ℝ, 0 < x → 22 ≤ log x → log x < 27 → θ x - x < x / 36260)
    (hlower : ∀ x : ℝ, 0 < x → 22 ≤ log x → log x < 27 →
      -(1 / 1000 : ℝ) * x / log x < θ x - x)
    (x : ℝ) (hx0 : 0 < x) (hx22 : 22 ≤ log x) (_hx300 : log x < 300) :
    |θ x - x| < (1 / 1000) * x / log x := by
  by_cases h27 : log x < 27
  · exact dusart_initial_of_signed hx0 hx22 h27
      (hupper x hx0 hx22 h27) (hlower x hx0 hx22 h27)
  · exact dusart_tail_of_k2 hD x hx0 (le_of_not_gt h27)

end LeanLab.RieselVaughan1983.Task426
