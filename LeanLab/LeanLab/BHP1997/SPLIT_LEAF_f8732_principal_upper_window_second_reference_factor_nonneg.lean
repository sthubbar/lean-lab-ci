import LeanLab.BHP1997.SPLIT_LEAF_f8732_principal_upper_window_second_reference_bound

namespace LeanLab.BHP1997.DecompF8732
open Classical Complex Decomp132 DecompC165b LeanLab.BHP1997.DecompC165d
open scoped BigOperators
open MeasureTheory

/-- LEAF The square-factor step: the square of the real sieve size factor is nonnegative
for every modulus `q` and every real `ε` and `x`, including a zero or negative factor, so
the square contributes no sign condition to the target product. -/
theorem LEAF_f8732_principal_upper_window_second_reference_factor_nonneg_square
    (ε x : ℝ) (q : ℕ) :
    0 ≤ ((q : ℝ) * sieveQ ε x) ^ 2 := by
    exact sq_nonneg ((q : ℝ) * sieveQ ε x)

/-- LEAF The window-power step: for `1 ≤ x` the base of the power is nonnegative, and a
nonnegative real raised to any real exponent, here `11 / 20 + ε` with arbitrary real `ε`,
is nonnegative, so the power factor contributes no sign condition. -/
theorem LEAF_f8732_principal_upper_window_second_reference_factor_nonneg_window_rpow
    (ε x : ℝ) (hx : 1 ≤ x) :
    0 ≤ x ^ (11 / 20 + ε) := by
    have h : 0 ≤ x := by linarith
    exact Real.rpow_nonneg h

/-- LEAF The logarithm step: the real logarithm is nonnegative for `1 ≤ x`, with equality
at `x = 1`; this is the base of the logarithmic power in the target product. -/
theorem LEAF_f8732_principal_upper_window_second_reference_factor_nonneg_log
    (x : ℝ) (hx : 1 ≤ x) :
    0 ≤ Real.log x := by
    exact Real.log_nonneg hx

/-- LEAF The logarithmic-power step: a nonnegative real raised to any real exponent is
nonnegative, so `Real.log x ^ (-A)` is nonnegative whenever `0 ≤ Real.log x`, covering
the degenerate zero base at `x = 1` and every sign of `A`. -/
theorem LEAF_f8732_principal_upper_window_second_reference_factor_nonneg_log_rpow
    (A x : ℝ) (hlog : 0 ≤ Real.log x) :
    0 ≤ Real.log x ^ (-A) := by
    exact Real.rpow_nonneg hlog

/-- Nonnegativity of the common size factor of the second upper-window reference bound,
assembled from its square, window-power, logarithm and logarithmic-power steps. -/
theorem LEAF_f8732_principal_upper_window_second_reference_factor_nonneg_split
    {ε : ℝ} (x : ℝ) (hx : 1 ≤ x) (q : ℕ) (A : ℝ) :
    0 ≤ ((q : ℝ) * sieveQ ε x) ^ 2 * x ^ (11 / 20 + ε) * Real.log x ^ (-A) := by
  have hsq :=
    LEAF_f8732_principal_upper_window_second_reference_factor_nonneg_square ε x q
  have hxpow :=
    LEAF_f8732_principal_upper_window_second_reference_factor_nonneg_window_rpow ε x hx
  have hlog :=
    LEAF_f8732_principal_upper_window_second_reference_factor_nonneg_log x hx
  have hlogpow :=
    LEAF_f8732_principal_upper_window_second_reference_factor_nonneg_log_rpow A x hlog
  exact mul_nonneg (mul_nonneg hsq hxpow) hlogpow

end LeanLab.BHP1997.DecompF8732
