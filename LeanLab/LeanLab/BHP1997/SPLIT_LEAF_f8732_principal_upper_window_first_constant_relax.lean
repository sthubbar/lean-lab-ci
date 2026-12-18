/-
Split of the constant-relaxation leaf of the first upper-window estimate into three
elementary steps: the common multiplicative factor is nonnegative on the window, the
scalar multiplier is bounded by its maximum with one, and the product is reassociated.
The three leaves are open; the assembly is proved from them.
-/
import LeanLab.BHP1997.SPLIT_LEAF_f8732_principal_upper_window_first

namespace LeanLab.BHP1997.DecompF8732
open Classical Complex Decomp132 DecompC165b LeanLab.BHP1997.DecompC165d
open scoped BigOperators
open MeasureTheory

/-- LEAF: Nonnegativity of the common factor `((q : ℝ) * sieveQ ε x) ^ 2 * x ^ (11 / 20 + ε) *
Real.log x ^ (-A)` for `x ≥ 1`: the square and the power of `x` are nonnegative, and the
logarithm is nonnegative, so its real power with any exponent is nonnegative. -/
theorem LEAF_f8732_principal_upper_window_first_constant_relax_factor_nonneg
    (A ε x : ℝ) (hx : 1 ≤ x) (q : ℕ) :
    0 ≤ ((q : ℝ) * sieveQ ε x) ^ 2 * x ^ (11 / 20 + ε) * Real.log x ^ (-A) := by
  have h1 : 0 ≤ ((q : ℝ) * sieveQ ε x) ^ 2 := sq_nonneg _
  have h2 : 0 ≤ x ^ (11 / 20 + ε) := Real.rpow_nonneg (zero_le_one.trans hx)
  have h3 : 0 ≤ Real.log x := Real.log_nonneg hx
  have h4 : 0 ≤ Real.log x ^ (-A) := Real.rpow_nonneg h3
  exact mul_nonneg (mul_nonneg h1 h2) h4

/-- LEAF: Order step: multiplying `C₀ ≤ max C₀ 1` by a nonnegative real factor `t` preserves
the inequality, giving `C₀ * t ≤ max C₀ 1 * t`; this covers zero, negative and large `C₀`. -/
theorem LEAF_f8732_principal_upper_window_first_constant_relax_le_max_mul
    (C₀ t : ℝ) (ht : 0 ≤ t) :
    C₀ * t ≤ max C₀ 1 * t := by
  exact mul_le_mul_of_nonneg_right (le_max_left C₀ 1) ht

/-- LEAF: Reassociation identity moving the leading constant `K` outside the common factor
`((q : ℝ) * sieveQ ε x) ^ 2 * x ^ (11 / 20 + ε) * Real.log x ^ (-A)`, valid for every real
constant and every `x`, `q`, `ε`, `A`. -/
theorem LEAF_f8732_principal_upper_window_first_constant_relax_factor_assoc
    (K A ε x : ℝ) (q : ℕ) :
    K * ((q : ℝ) * sieveQ ε x) ^ 2 * x ^ (11 / 20 + ε) * Real.log x ^ (-A) =
      K * (((q : ℝ) * sieveQ ε x) ^ 2 * x ^ (11 / 20 + ε) * Real.log x ^ (-A)) := by
  ring

/-- The constant-relaxation inequality assembled from its nonnegativity, order and
reassociation leaves. -/
theorem LEAF_f8732_principal_upper_window_first_constant_relax_split
    (C₀ A ε x : ℝ) (hx : 1 ≤ x) (q : ℕ) :
    C₀ * ((q : ℝ) * sieveQ ε x) ^ 2 * x ^ (11 / 20 + ε) * Real.log x ^ (-A) ≤
      max C₀ 1 * ((q : ℝ) * sieveQ ε x) ^ 2 * x ^ (11 / 20 + ε) * Real.log x ^ (-A) := by
  have hF := LEAF_f8732_principal_upper_window_first_constant_relax_factor_nonneg A ε x hx q
  calc
    C₀ * ((q : ℝ) * sieveQ ε x) ^ 2 * x ^ (11 / 20 + ε) * Real.log x ^ (-A)
        = C₀ * (((q : ℝ) * sieveQ ε x) ^ 2 * x ^ (11 / 20 + ε) * Real.log x ^ (-A)) :=
          LEAF_f8732_principal_upper_window_first_constant_relax_factor_assoc C₀ A ε x q
    _ ≤ max C₀ 1 * (((q : ℝ) * sieveQ ε x) ^ 2 * x ^ (11 / 20 + ε) * Real.log x ^ (-A)) :=
          LEAF_f8732_principal_upper_window_first_constant_relax_le_max_mul C₀ _ hF
    _ = max C₀ 1 * ((q : ℝ) * sieveQ ε x) ^ 2 * x ^ (11 / 20 + ε) * Real.log x ^ (-A) :=
          (LEAF_f8732_principal_upper_window_first_constant_relax_factor_assoc (max C₀ 1) A ε x q).symm

end LeanLab.BHP1997.DecompF8732
