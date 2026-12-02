import LeanLab.HelfgottMajor.Book362Trudgian746
import LeanLab.HelfgottMajor.BookZeroWindow757

/-!
Conditional count bounds from Ismail, Explicit bounds for S of T at finite heights, page 2,
Theorem 1.1 and Table 1. https://doi.org/10.5281/zenodo.23301655
AI wrote the Lean code. Binary Goldbach is open.
-/

namespace LeanLab.HelfgottMajor.BookZeroWindow757
open ZeroCount1623 BookZeroS1127 Backlund746

/-- The positive height window from row 2 of Ismail Table 1 and the book count formula.
CONDITIONAL ON the row 2 argument estimate. -/
theorem positive_zeta_window_of_ismail (χ : DirichletCharacter ℂ 1) {T : ℝ}
    (hT : 0 < T) (hlo : 25.5 ≤ Real.log T) (hhi : Real.log T ≤ 31)
    (hS : ∀ t : ℝ, Real.exp 1 ≤ t →
      (∀ ρ : ℂ, riemannZeta ρ = 0 → 0 < ρ.re → ρ.re < 1 → ρ.im ≠ t) →
      |zetaS t| ≤ 0.134791 * Real.log t + 0.159606 * Real.log (Real.log t) + 1.505817) :
    |bookCount χ T - bookMain 1 T - 7 / 8| ≤ 6.3 + 5 / (48 * Real.pi * T) + 0.068 / T ^ 3 := by
  have h14 : 14 < T := by linarith [Real.log_le_sub_one_of_pos hT]
  have hB := continuousAt_loglog (show 1 < T by linarith) 0.134791 0.159606 1.505817
  have hc := book_count_bound_of_argument χ le_rfl h14 (lt_add_one T) _ hB
    (fun t ht _ hord => hS t (by linarith [Real.exp_one_lt_d9]) hord)
  have hm := ismail_row_two_le_window (show 1 ≤ Real.log T by linarith) hhi
  linarith

/-- The sealed HSW count conclusion from a bound on the continuous argument off the ordinates.
CONDITIONAL ON Ismail Theorem 1.1 for Table 1 rows 2 and 9. -/
theorem zeta_362_hsw_of_ismail
    (hS : ∀ t : ℝ, Real.exp 1 ≤ t →
      (∀ ρ : ℂ, riemannZeta ρ = 0 → 0 < ρ.re → ρ.re < 1 → ρ.im ≠ t) →
      |zetaS t| ≤ min
        (0.134791 * Real.log t + 0.159606 * Real.log (Real.log t) + 1.505817)
        (0.105234 * Real.log t + 0.214408 * Real.log (Real.log t) + 3.175432)) :
    type_of% @BookZeroHonest1123.zeta_362_hsw := by
  intro χ T hT
  have hB := continuousAt_loglog (show 1 < T by linarith) 0.1095 0.2042 3.0305
  have hc := book_count_bound_of_argument χ le_rfl (show 14 < T by linarith) (lt_add_one T) _ hB
    (fun t ht _ hord => by
      have hte : Real.exp 1 ≤ t := by linarith [Real.exp_one_lt_d9]
      have hlog : 1 ≤ Real.log t :=
        (Real.le_log_iff_exp_le ((Real.exp_pos 1).trans_le hte)).mpr hte
      exact (hS t hte hord).trans (ismail_rows_le_hsw hlog))
  linarith

end LeanLab.HelfgottMajor.BookZeroWindow757
