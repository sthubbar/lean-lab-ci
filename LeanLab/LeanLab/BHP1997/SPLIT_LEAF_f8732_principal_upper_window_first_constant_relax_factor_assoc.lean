/-
Split of the reassociation leaf of the constant-relaxation estimate into two elementary
reassociation steps; both leaves are open and the assembly is proved from them.
-/
import LeanLab.BHP1997.SPLIT_LEAF_f8732_principal_upper_window_first_constant_relax

namespace LeanLab.BHP1997.DecompF8732
open Classical Complex Decomp132 DecompC165b LeanLab.BHP1997.DecompC165d
open scoped BigOperators
open MeasureTheory

/-- LEAF: Grouping step: reassociates `K * ((q : ℝ) * sieveQ ε x) ^ 2 * x ^ (11 / 20 + ε)` into
`K * (((q : ℝ) * sieveQ ε x) ^ 2 * x ^ (11 / 20 + ε))`, valid for every real constant and every
`ε`, `x`, `q`. -/
theorem LEAF_f8732_principal_upper_window_first_constant_relax_factor_assoc_group_x
    (K ε x : ℝ) (q : ℕ) :
    K * ((q : ℝ) * sieveQ ε x) ^ 2 * x ^ (11 / 20 + ε) =
      K * (((q : ℝ) * sieveQ ε x) ^ 2 * x ^ (11 / 20 + ε)) := by
  linarith

/-- LEAF: Logarithm attachment step: reassociates the four-factor product into
`K * ((((q : ℝ) * sieveQ ε x) ^ 2 * x ^ (11 / 20 + ε)) * Real.log x ^ (-A))`, valid for every
real constant and every `A`, `ε`, `x`, `q`. -/
theorem LEAF_f8732_principal_upper_window_first_constant_relax_factor_assoc_group_log
    (K A ε x : ℝ) (q : ℕ) :
    K * (((q : ℝ) * sieveQ ε x) ^ 2 * x ^ (11 / 20 + ε)) * Real.log x ^ (-A) =
      K * ((((q : ℝ) * sieveQ ε x) ^ 2 * x ^ (11 / 20 + ε)) * Real.log x ^ (-A)) := by
  linarith

/-- The reassociation identity assembled from its two grouping leaves. -/
theorem LEAF_f8732_principal_upper_window_first_constant_relax_factor_assoc_split
    (K A ε x : ℝ) (q : ℕ) : K * ((q : ℝ) * sieveQ ε x) ^ 2 * x ^ (11 / 20 + ε) * Real.log x ^ (-A) = K * (((q : ℝ) * sieveQ ε x) ^ 2 * x ^ (11 / 20 + ε) * Real.log x ^ (-A)) := by
  rw [LEAF_f8732_principal_upper_window_first_constant_relax_factor_assoc_group_x K ε x q]
  exact LEAF_f8732_principal_upper_window_first_constant_relax_factor_assoc_group_log K A ε x q

end LeanLab.BHP1997.DecompF8732
