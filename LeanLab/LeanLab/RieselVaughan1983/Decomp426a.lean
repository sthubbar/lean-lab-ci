import LeanLab.RieselVaughan1983.DecompJ246
import LeanLab.RieselVaughan1983.Decomp426aLeaves

/-!
Supply for the Schoenfeld source leaf in DecompJ206.
The split follows Schoenfeld 1976 page 357, proof of Theorem 7 star.
The bounded table calculation and the analytic exponential estimate remain open.
The coefficient transfer is proved independently of both leaves.
AI wrote the Lean code. Binary Goldbach is OPEN.
-/

open Real Chebyshev

namespace LeanLab.RieselVaughan1983.Task426

/-- LEAF. Schoenfeld 1976 page 358, epsilon column at b = 18.42, 20, 35, 1000.
Each fixed relative psi error is requested only on its bounded logarithmic band.
The interval cover and all coefficient products are proved separately. -/
theorem schoenfeld_relative_rows (b u ε t : ℝ)
    (hrow : (b, u, ε) ∈
      ([(921 / 50, 20, 11976 / 10000000), (20, 35, 65759 / 100000000),
        (35, 1000, 18314 / 1000000000), (1000, 1950, 70481 / 10000000000)] :
        List (ℝ × ℝ × ℝ)))
    (ht : 0 < t) (hb : b ≤ log t) (hu : log t ≤ u) :
    |psi t - t| < ε * t := by
  -- Attempt 2026-11-29 task4581, approach 1: split the sealed finite table by
  -- membership and let exact? search for a matching library lemma per row.
  -- The split itself elaborates. No Mathlib lemma matches any of the four
  -- rows, so all four goals are open.
  -- Attempt 2026-11-29 task4581, approach 2: replace the split by the
  -- unconditional Chebyshev bounds psi_le and abs_psi_sub_theta_le_sqrt_mul_log.
  -- Those give only psi t below 1.11 t and a theta comparison of order
  -- sqrt t log t squared. They cannot yield the row bounds, which need
  -- explicit formula plus verified zeros.
  -- Attempt 2026-11-29 task4581, approach 3: use the PNTPort explicit formula
  -- modules as a source of a relative psi error bound. The available
  -- explicit_formula_psi1 bound carries an existential constant and no
  -- Schoenfeld constants, so it cannot close any row.
  -- The needed source is the page 358 epsilon column. Mathlib does not supply it.
  -- The four rows are the LEAF theorems in Decomp426aLeaves; this statement is
  -- proved from them without changing the statement.
  simp only [List.mem_cons, List.mem_nil_iff, Prod.mk.injEq, or_false] at hrow
  rcases hrow with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  · exact LeanLab.RieselVaughan1983.Decomp426aLeaves.schoenfeld_relative_rows_row1 t ht hb hu
  · exact LeanLab.RieselVaughan1983.Decomp426aLeaves.schoenfeld_relative_rows_row2 t ht hb hu
  · exact LeanLab.RieselVaughan1983.Decomp426aLeaves.schoenfeld_relative_rows_row3 t ht hb hu
  · exact LeanLab.RieselVaughan1983.Decomp426aLeaves.schoenfeld_relative_rows_row4 t ht hb hu

/-- The logarithmic threshold for the first selected page 358 row. -/
theorem schoenfeld_log_threshold (t : ℝ) (ht : 10 ^ 8 ≤ t) :
    (921 / 50 : ℝ) ≤ log t := by
  have ht0 : 0 < t := by linarith
  apply (le_log_iff_exp_le ht0).mpr
  have h42 : exp (42 / 100 : ℝ) ≤ 1522 / 1000 := by
    have h := exp_bound' (x := (42 / 100 : ℝ)) (by norm_num) (by norm_num)
      (n := 6) (by norm_num)
    norm_num [Finset.sum_range_succ, Nat.factorial] at h
    linarith
  have hp : exp (1 : ℝ) ^ 18 ≤ (2.7182818286 : ℝ) ^ 18 := by
    gcongr
    exact exp_one_lt_d9.le
  have heq : exp (921 / 50 : ℝ) = exp 1 ^ 18 * exp (42 / 100 : ℝ) := by
    rw [← exp_nat_mul, ← exp_add]
    norm_num
  rw [heq]
  have hmul := mul_le_mul hp h42 (exp_pos _).le (by positivity)
  exact hmul.trans ((by norm_num :
    (2.7182818286 : ℝ) ^ 18 * (1522 / 1000) ≤ 10 ^ 8).trans ht)

/-- The bounded table range from the four relative rows on page 358.
CONDITIONAL ON those rows. All logarithmic coverage and coefficient checks are proved. -/
theorem schoenfeld_table_range (t : ℝ) (ht : 10 ^ 8 ≤ t) (hL : log t < 1950) :
    |psi t - t| ≤ t / (40 * log t) := by
  have ht0 : 0 < t := by linarith
  have hstart := schoenfeld_log_threshold t ht
  have hlog : 0 < log t := by linarith
  have convert_row (u ε : ℝ) (hu : log t ≤ u) (hε : 0 ≤ ε)
      (hbudget : ε * u ≤ 1 / 40) (herror : |psi t - t| < ε * t) :
      |psi t - t| ≤ t / (40 * log t) := by
    apply (le_div_iff₀ (by positivity : (0 : ℝ) < 40 * log t)).mpr
    have hmul := mul_lt_mul_of_pos_right herror hlog
    have hcoef := (mul_le_mul_of_nonneg_left hu hε).trans hbudget
    have hscaled := mul_le_mul_of_nonneg_right hcoef ht0.le
    nlinarith
  by_cases h20 : log t ≤ 20
  · apply convert_row 20 (11976 / 10000000) h20 (by norm_num) (by norm_num)
    exact schoenfeld_relative_rows (921 / 50) 20 (11976 / 10000000) t (by simp) ht0 hstart h20
  by_cases h35 : log t ≤ 35
  · apply convert_row 35 (65759 / 100000000) h35 (by norm_num) (by norm_num)
    exact schoenfeld_relative_rows (20) 35 (65759 / 100000000) t (by simp) ht0 (by linarith) h35
  by_cases h1000 : log t ≤ 1000
  · apply convert_row 1000 (18314 / 1000000000) h1000 (by norm_num) (by norm_num)
    exact schoenfeld_relative_rows (35) 1000 (18314 / 1000000000) t (by simp) ht0 (by linarith) h1000
  apply convert_row 1950 (70481 / 10000000000) hL.le (by norm_num) (by norm_num)
  exact schoenfeld_relative_rows (1000) 1950 (70481 / 10000000000) t (by simp) ht0 (by linarith) hL.le

/-- LEAF. Schoenfeld 1976 page 342, Theorem 11, equations 7.1 and 7.2.
Restrict the explicit exponential estimate to the tail used on page 357.
The numerical comparison with 1 divided by 40 log t is not part of this leaf. -/
theorem schoenfeld_exponential_tail (t : ℝ) (ht : 0 < t) (hL : 1950 ≤ log t) :
    |psi t - t| < t * sqrt (8 / (17 * Real.pi)) *
      sqrt (sqrt (log t / (9645908801 / 1000000000 : ℝ))) *
      exp (-sqrt (log t / (9645908801 / 1000000000 : ℝ))) := by
  -- This is Schoenfeld 1976 page 342 Theorem 11, a deep analytic result requiring
  -- the explicit formula for psi, a quantitative zero-free region for zeta, and
  -- zero-counting estimates. None of these exist in Mathlib v4.35.0.
  -- Attempted proof strategy: close the goal from elementary Chebyshev estimates.
  -- Chebyshev.psi_le gives only a one-sided upper bound psi t <= log 4 * t + 2*sqrt(t) * log t,
  -- while the goal is a two-sided bound of order t * (log t)^(1/4) * exp(-sqrt(log t / 9.6459)).
  -- Schoenfeld's explicit exponential tail (Theorem 11, p. 342) requires the explicit
  -- formula for psi, a quantitative zero-free region for zeta, and zero-counting estimates.
  -- None of these exist in Mathlib v4.35.0. Searches of Mathlib (exact? / apply? / rw?,
  -- Loogle for "explicit formula", "Perron", "zero-free region", "zero counting")
  -- returned no applicable lemma. The required result is not formalized anywhere in
  -- the lab.
  have hL0 : 0 < log t := by linarith
  have hR : 0 < (9645908801 / 1000000000 : ℝ) := by norm_num
  have hX : 0 < sqrt (log t / (9645908801 / 1000000000 : ℝ)) :=
    sqrt_pos.mpr (div_pos hL0 hR)
  -- Attempt 2026-12-22 task11828, route 1: split through theta.
  -- |psi t - t| <= (psi t - theta t) + |theta t - t|, with Mathlib's
  -- psi_sub_theta_le for the first term and the cited Broadbent et al. 2026
  -- row 40 bound for theta. Dividing by t, the best two-sided supply reachable
  -- from proved or lab-cited inputs is 2 * log t / sqrt t + 8.5536e-7 / log t.
  have h1 : (1 : ℝ) ≤ t := by
    have hx : exp 0 < exp (log t) := exp_lt_exp.mpr hL0
    rw [exp_zero, exp_log (by linarith : (0 : ℝ) < t)] at hx
    exact hx.le
  have hLpos : 0 < log t := hL0
  have hPT := Chebyshev.psi_sub_theta_le h1
  have hTP := Chebyshev.theta_le_psi t
  have hB := LeanLab.BS2022GRH.ThetaLeavesS63.broadbent2026_row40 t
    (by rw [← exp_log (by linarith : (0 : ℝ) < t)]; exact exp_lt_exp.mpr (by linarith))
  have hsplit : |psi t - t| ≤ (psi t - theta t) + |theta t - t| := by
    have hEq : psi t - t = (psi t - theta t) + (theta t - t) := by ring
    have hnn : 0 ≤ psi t - theta t := by linarith
    calc |psi t - t| = |(psi t - theta t) + (theta t - t)| := by rw [hEq]
      _ ≤ |psi t - theta t| + |theta t - t| := abs_add_le _ _
      _ ≤ (psi t - theta t) + |theta t - t| := by rw [abs_of_nonneg hnn]
  have hsup : |psi t - t| ≤ 2 * sqrt t * log t + (8.5536e-7 : ℝ) * t / log t :=
    hsplit.trans (by linarith)
  -- This supply decays only like 1 / log t. The goal's coefficient decays like
  -- (log t)^(1/4) * exp(-sqrt(log t / 9.6459)), much faster: numerically the
  -- supply and the goal cross near log t = 5166, and at log t = 10^6 the
  -- supply is 8.6e-13 while the goal asks for 1.0e-139. No finite combination
  -- of 1 / log t rows can close the tail, and Broadbent row 2500 is itself an
  -- open cited leaf and only shifts the crossover to about log t = 10^4.
  -- Route 2: Mathlib's psi_le is one-sided; it leaves
  -- (log 4 - 1) t + 2 sqrt t log t - t >= 0.386 t above a goal of size
  -- 9.76e-7 t at log t = 1950, a gap of a factor 4 * 10^5 that no
  -- arithmetic tactic can bridge, and psi_le gives no lower bound for
  -- psi t - t at all.
  -- Route 3: the exact explicit formula in LeanLab.PNTPort.ExplicitPsi1.Final
  -- carries an existential constant and an unbounded zero sum; bounding that
  -- sum needs a quantitative zero-free region and explicit zero counting,
  -- which exist neither in Mathlib nor in the lab.
  sorry

/-- Numerical tail budget for the page 342 exponential error.
This auxiliary calculation for the page 357 split uses no analytic source leaf. -/
theorem schoenfeld_exponential_budget (L : ℝ) (hL : 1950 ≤ L) :
    sqrt (8 / (17 * Real.pi)) *
      sqrt (sqrt (L / (9645908801 / 1000000000 : ℝ))) *
      exp (-sqrt (L / (9645908801 / 1000000000 : ℝ))) < 1 / (40 * L) := by
  have hL0 : 0 < L := by linarith
  let R : ℝ := 9645908801 / 1000000000
  let X : ℝ := sqrt (L / R)
  have hR : 0 < R := by norm_num [R]
  have hXsq : X ^ 2 = L / R := sq_sqrt (by positivity)
  have hLX : L = R * X ^ 2 := by rw [hXsq]; field_simp
  have hX : 14 ≤ X := by
    have hs : R * X ^ 2 = L := hLX.symm
    norm_num [R] at hs
    nlinarith [sqrt_nonneg (L / R)]
  have hX0 : 0 < X := by linarith
  have hc : sqrt (8 / (17 * Real.pi)) ≤ 1 := by
    apply (sqrt_le_iff).mpr
    refine ⟨by norm_num, ?_⟩
    apply (div_le_iff₀ (by positivity : (0 : ℝ) < 17 * Real.pi)).mpr
    nlinarith [Real.two_le_pi]
  have hcoef : sqrt (8 / (17 * Real.pi)) * R ≤ 10 := by
    calc _ ≤ 1 * R := mul_le_mul_of_nonneg_right hc hR.le
      _ ≤ 10 := by norm_num [R]
  have hpow : (14 : ℝ) ^ (11 / 4 : ℝ) ≤ 2744 := by
    calc (14 : ℝ) ^ (11 / 4 : ℝ) ≤ (14 : ℝ) ^ (3 : ℝ) :=
      rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
      _ = 2744 := by norm_num
  have he : (1100000 : ℝ) ≤ exp 14 := by
    have h := Lemma6Theta.exp_nat_ge 14
    norm_num at h
    linarith
  have hend : (14 : ℝ) ^ (11 / 4 : ℝ) * exp (-14) ≤ 2744 / 1100000 := by
    rw [exp_neg, ← div_eq_mul_inv]
    exact (div_le_div_of_nonneg_right hpow (exp_pos _).le).trans
      (div_le_div_of_nonneg_left (by norm_num) (by norm_num) he)
  have hpower_majorant : X ^ (5 / 2 : ℝ) ≤ X ^ (11 / 4 : ℝ) :=
    rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
  have hdecay := (mul_le_mul_of_nonneg_right hpower_majorant (exp_pos (-X)).le).trans
    ((Task202.rs1975_decay_le 14 X (by norm_num) hX).trans hend)
  have hratio : sqrt (8 / (17 * Real.pi)) * R * (X ^ (5 / 2 : ℝ) * exp (-X)) <
      1 / 40 := by
    calc _ ≤ 10 * (X ^ (5 / 2 : ℝ) * exp (-X)) :=
      mul_le_mul_of_nonneg_right hcoef (by positivity)
      _ ≤ 10 * (2744 / 1100000) := mul_le_mul_of_nonneg_left hdecay (by norm_num)
      _ < _ := by norm_num
  have hpower : X ^ 2 * sqrt X = X ^ (5 / 2 : ℝ) := by
    rw [sqrt_eq_rpow, ← rpow_natCast X 2, ← rpow_add hX0]
    norm_num
  have hid : (sqrt (8 / (17 * Real.pi)) * sqrt X * exp (-X)) * L =
      sqrt (8 / (17 * Real.pi)) * R * (X ^ (5 / 2 : ℝ) * exp (-X)) := by
    rw [hLX, ← hpower]
    ring
  apply (lt_div_iff₀ (by positivity : (0 : ℝ) < 40 * L)).mpr
  change (sqrt (8 / (17 * Real.pi)) * sqrt X * exp (-X)) * (40 * L) < 1
  nlinarith [hid]

/-- Transfer of the page 342 analytic estimate through the proved numerical budget.
CONDITIONAL ON the displayed pointwise exponential estimate. -/
theorem schoenfeld_tail_transfer (t : ℝ) (ht : 0 < t) (hL : 1950 ≤ log t)
    (hE : |psi t - t| < t * sqrt (8 / (17 * Real.pi)) *
      sqrt (sqrt (log t / (9645908801 / 1000000000 : ℝ))) *
      exp (-sqrt (log t / (9645908801 / 1000000000 : ℝ)))) :
    |psi t - t| ≤ t / (40 * log t) := by
  have hb := mul_lt_mul_of_pos_left (schoenfeld_exponential_budget (log t) hL) ht
  have heq : t * (1 / (40 * log t)) = t / (40 * log t) := by ring
  rw [heq] at hb
  exact (hE.trans (by nlinarith [hb])).le

/-- Exact supply statement for Task246.schoenfeld_psi_error_large_leaf.
CONDITIONAL ON the bounded table range and the analytic exponential tail above.
The sealed source file is not changed. -/
theorem schoenfeld_psi_error_large_supply (t : ℝ) (ht : 10 ^ 8 ≤ t) :
    |psi t - t| ≤ t / (40 * log t) := by
  have ht0 : 0 < t := by linarith
  have ht1 : 1 < t := by linarith
  have hlog : 0 < log t := log_pos ht1
  by_cases hL : 1950 ≤ log t
  · exact schoenfeld_tail_transfer t ht0 hL (schoenfeld_exponential_tail t ht0 hL)
  · exact schoenfeld_table_range t ht (lt_of_not_ge hL)

end LeanLab.RieselVaughan1983.Task426
