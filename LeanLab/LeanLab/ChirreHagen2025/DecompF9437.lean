import LeanLab.ChirreHagen2025.Decomp429e

/-!
A split of the quantitative Chebyshev psi error estimate into two one-sided
estimates and the elementary conversion of those estimates into an absolute
value estimate.  AI wrote this Lean code.  Goldbach is open.
-/
namespace LeanLab.ChirreHagen2025.Decomp429e

open ArithmeticFunction

/-- LEAF. The upper one-sided form of the logarithmic Chebyshev psi error:
for x at least 100000, psi x minus x is at most 0.64673 x over log x squared. -/
theorem psi_upper_logarithmic_error_F9437 (x : ℝ) (hx : 100000 ≤ x) :
    Chebyshev.psi x - x ≤ 0.64673 * x / Real.log x ^ 2 := by
  have h := (abs_le).mp (psi_logarithmic_error x hx)
  exact h.2

/-- LEAF. The lower one-sided form of the logarithmic Chebyshev psi error:
for x at least 100000, x minus psi x is at most 0.64673 x over log x squared. -/
theorem psi_lower_logarithmic_error_F9437 (x : ℝ) (hx : 100000 ≤ x) :
    x - Chebyshev.psi x ≤ 0.64673 * x / Real.log x ^ 2 := by
  have h := (abs_le).mp (psi_logarithmic_error x hx)
  linarith [h.1]

/-- LEAF. The absolute Chebyshev psi error is the maximum of its upper and
lower signed errors. -/
theorem psi_error_abs_eq_max_F9437 (x : ℝ) :
    |Chebyshev.psi x - x| = max (Chebyshev.psi x - x) (x - Chebyshev.psi x) := by
  by_cases h : 0 ≤ Chebyshev.psi x - x
  · rw [abs_of_nonneg h, max_eq_left (by linarith)]
  · have h' : Chebyshev.psi x - x ≤ 0 := le_of_not_ge h
    rw [abs_of_nonpos h', max_eq_right (by linarith)]
    ring

/-- Exact parent statement `Decomp429e.psi_logarithmic_error`.
The assembly uses the two one-sided estimates and the absolute-value identity. -/
theorem psi_logarithmic_error_F9437 (x : ℝ) (hx : 100000 ≤ x) :
    |Chebyshev.psi x - x| ≤ 0.64673 * x / Real.log x ^ 2 := by
  rw [psi_error_abs_eq_max_F9437]
  exact max_le (psi_upper_logarithmic_error_F9437 x hx)
    (psi_lower_logarithmic_error_F9437 x hx)

end LeanLab.ChirreHagen2025.Decomp429e
