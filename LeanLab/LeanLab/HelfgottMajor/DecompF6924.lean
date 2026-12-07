import LeanLab.HelfgottMajor.BookZeroHonest1123

/-!
# Split of the zeta window estimate

The window statement is separated into the positive-height branch, the nonpositive-height branch,
and the sign of the two truncation corrections. The correction sign is elementary. The two count
leaves retain the analytic work.

The logarithmic hypotheses alone do not force a positive height. The nonpositive branch records
that domain issue explicitly instead of hiding it in the assembly.

AI wrote this Lean code. Binary Goldbach is open.
-/

namespace LeanLab.HelfgottMajor.DecompF6924
open LeanLab.HelfgottMajor.BookZeroHonest1123
open LeanLab.HelfgottMajor.ZeroCount1623 LeanLab.HelfgottMajor.BookZeroSplit1122
open Complex Set Filter Topology
open scoped ComplexConjugate

variable {q : ℕ} [NeZero q]

/-- LEAF: The positive-height branch of the window estimate before adding the two truncation
corrections. -/
theorem zeta_window_positive_core_F6924
    (χ : DirichletCharacter ℂ 1) {T : ℝ} (hlo : 25.5 ≤ Real.log T)
    (hhi : Real.log T ≤ 31) (hT : 0 < T) :
    |bookCount χ T - bookMain 1 T - 7 / 8| ≤ 6.3 := by
  sorry

/-- LEAF: The nonpositive-height branch of the window estimate. The logarithmic hypotheses do
not exclude this branch. -/
theorem zeta_window_nonpositive_core_F6924
    (χ : DirichletCharacter ℂ 1) {T : ℝ} (hlo : 25.5 ≤ Real.log T)
    (hhi : Real.log T ≤ 31) (hT : T ≤ 0) :
    |bookCount χ T - bookMain 1 T - 7 / 8| ≤ 6.3 + 5 / (48 * Real.pi * T) + 0.068 / T ^ 3 := by
  sorry

/-- LEAF: The two truncation corrections are nonnegative at positive height. -/
theorem zeta_window_positive_correction_nonneg_F6924 {T : ℝ} (hT : 0 < T) :
    0 ≤ 5 / (48 * Real.pi * T) + 0.068 / T ^ 3 := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have hden : 0 < 48 * Real.pi * T := mul_pos (mul_pos (by norm_num) hpi) hT
  have hlinear : 0 ≤ 5 / (48 * Real.pi * T) :=
    div_nonneg (by norm_num) hden.le
  have hcube : 0 < T ^ 3 := pow_pos hT 3
  have hcubic : 0 ≤ 0.068 / T ^ 3 :=
    div_nonneg (by norm_num) hcube.le
  linarith

#eval 5.0 / (48.0 * 3.141592653589793 * 129.0) + 0.068 / (129.0 ^ 3)

/-- Assembly of the zeta window estimate from its sign branches and the correction sign. -/
theorem zeta_window_F6924 (χ : DirichletCharacter ℂ 1) {T : ℝ} (hlo : 25.5 ≤ Real.log T)
    (hhi : Real.log T ≤ 31) :
    |bookCount χ T - bookMain 1 T - 7 / 8| ≤ 6.3 + 5 / (48 * Real.pi * T) + 0.068 / T ^ 3 := by
  by_cases hT : 0 < T
  · have hcore := zeta_window_positive_core_F6924 χ hlo hhi hT
    have hcorr := zeta_window_positive_correction_nonneg_F6924 hT
    linarith
  · have hT' : T ≤ 0 := le_of_not_gt hT
    exact zeta_window_nonpositive_core_F6924 χ hlo hhi hT'

end LeanLab.HelfgottMajor.DecompF6924
