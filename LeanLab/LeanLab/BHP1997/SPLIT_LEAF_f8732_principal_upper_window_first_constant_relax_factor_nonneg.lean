import LeanLab.BHP1997.SPLIT_LEAF_f8732_principal_upper_window_first_constant_relax

namespace LeanLab.BHP1997.DecompF8732
open Classical Complex Decomp132 DecompC165b LeanLab.BHP1997.DecompC165d
open scoped BigOperators
open MeasureTheory

/-- LEAF The square-factor step: the square of the real sieve factor is nonnegative for
every modulus and every real input, including zero and negative values of the factor. -/
theorem LEAF_f8732_principal_upper_window_first_constant_relax_factor_nonneg_square
    (ε x : ℝ) (q : ℕ) :
    0 ≤ ((q : ℝ) * sieveQ ε x) ^ 2 := by
  exact sq_nonneg ((q : ℝ) * sieveQ ε x)

/-- LEAF The window-power step: for `x ≥ 1`, the real power of `x` with exponent
`11 / 20 + ε` is nonnegative for every real `ε`. -/
theorem LEAF_f8732_principal_upper_window_first_constant_relax_factor_nonneg_window_rpow
    (ε x : ℝ) (hx : 1 ≤ x) :
    0 ≤ x ^ (11 / 20 + ε) := by
  exact Real.rpow_nonneg (show 0 ≤ x from by linarith) (11 / 20 + ε)

/-- LEAF The logarithm step: the real logarithm is nonnegative on the window `x ≥ 1`,
with equality at `x = 1`. -/
theorem LEAF_f8732_principal_upper_window_first_constant_relax_factor_nonneg_log
    (x : ℝ) (hx : 1 ≤ x) :
    0 ≤ Real.log x := by
  exact Real.log_nonneg (show 0 ≤ x from by linarith)

/-- LEAF The logarithmic-power step: a real power of a nonnegative logarithm is
nonnegative for every real exponent, including the zero-base cases in Lean. -/
theorem LEAF_f8732_principal_upper_window_first_constant_relax_factor_nonneg_log_rpow
    (A x : ℝ) (hlog : 0 ≤ Real.log x) :
    0 ≤ Real.log x ^ (-A) := by
  exact Real.rpow_nonneg hlog (-A)

/-- Nonnegativity of the full factor assembled from its square, window-power and
logarithmic-power steps. -/
theorem LEAF_f8732_principal_upper_window_first_constant_relax_factor_nonneg_split
    (A ε x : ℝ) (hx : 1 ≤ x) (q : ℕ) : 0 ≤ ((q : ℝ) * sieveQ ε x) ^ 2 * x ^ (11 / 20 + ε) * Real.log x ^ (-A) := by
  have hsq :=
    LEAF_f8732_principal_upper_window_first_constant_relax_factor_nonneg_square ε x q
  have hxpow :=
    LEAF_f8732_principal_upper_window_first_constant_relax_factor_nonneg_window_rpow ε x hx
  have hlog :=
    LEAF_f8732_principal_upper_window_first_constant_relax_factor_nonneg_log x hx
  have hlogpow :=
    LEAF_f8732_principal_upper_window_first_constant_relax_factor_nonneg_log_rpow A x hlog
  exact mul_nonneg (mul_nonneg hsq hxpow) hlogpow

end LeanLab.BHP1997.DecompF8732
