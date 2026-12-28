import LeanLab.ChirreHagen2025.Additional122

/-!
Chirre and Hagen pages 4 and 5, the polynomial and shared mean-value budget.
AI wrote this Lean code. Goldbach is open.
-/
namespace LeanLab.ChirreHagen2025.Decomp377a
open MeasureTheory ArithmeticFunction

/-- P0075 page 4, the Selberg weight at xy = T and log y = 2 times 1.278.
Only positive indices at most T are used in the polynomial. -/
noncomputable def selbergWeight (T : ℝ) (n : ℕ) : ℝ :=
  if (n : ℝ) ≤ T / Real.exp (2 * 1.278) then 1
  else Real.log (T / (n : ℝ)) / (2 * 1.278)

/-- P0075 page 5 display 2.9, the polynomial with the selected parameters. -/
noncomputable def polynomial (T t : ℝ) : ℂ :=
  ∑ n ∈ Finset.Icc 1 ⌊T⌋₊,
    ((vonMangoldt n * selbergWeight T n : ℝ) : ℂ) /
      (n : ℂ) ^ ((1 : ℂ) + t * Complex.I)

/-- P0075 page 5 display 2.8, continuity of the finite polynomial. -/
theorem polynomial_continuous (T : ℝ) : Continuous (polynomial T) := by
  unfold polynomial
  apply continuous_finsetSum
  intro n hn
  have hn0 : (n : ℂ) ≠ 0 := by
    have : 1 ≤ n := (Finset.mem_Icc.mp hn).1
    exact_mod_cast (show n ≠ 0 by omega)
  have he : Continuous (fun t : ℝ => (1 : ℂ) + t * Complex.I) := by fun_prop
  exact continuous_const.div
    (he.const_cpow (Or.inl hn0))
    (fun t => Complex.cpow_ne_zero_iff.mpr (Or.inl hn0))

/-- P0075 page 5 display 2.9, a safe elementary budget for the mean value input.
Even a constant six in the weighted Mangoldt square sum leaves the printed
minus 8000 term. This asserts no estimate for either arithmetic sum. -/
theorem mean_value_budget (T A B : ℝ) (hT : 10000 ≤ T)
    (hA : A ≤ 0.8053) (hB : B ≤ Real.log T ^ 2 / 2 + 6) :
    (T - 10000 + 4.133) * A + 8.265 * B ≤
      0.8053 * T + 4.1325 * Real.log T ^ 2 - 8000 := by
  have ha := mul_le_mul_of_nonneg_left hA (show 0 ≤ T - 10000 + 4.133 by linarith)
  have hb := mul_le_mul_of_nonneg_left hB (show (0 : ℝ) ≤ 8.265 by norm_num)
  nlinarith

end LeanLab.ChirreHagen2025.Decomp377a
