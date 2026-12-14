import LeanLab.HelfgottMajor.BookZeroS1127
import LeanLab.HelfgottMajor.SPLIT_S1_bw_S_high
import Mathlib

/-!
# Split of `bw_S_high`, FREE-nv-15 task8821

Target: `LeanLab.HelfgottMajor.BookZeroS1127.bw_S_high`, class OPEN. For T at least
30610046000 and no zeta zero in the critical strip at height T,
`|zetaS T| <= 0.112 * log T + 0.12567 * log (log T) + 2.89916`.

The argument follows the contour proof of the Bellotti-Wong Theorem 1.4 already formalized in
`SPLIT_S1_bw_S_high`: with sigma_1 = 1.0434 + (1.0434 - 1/2)^2 / 1.25045, the value pi * S(T)
is the change of argument along the vertical side up to 2 + iT and on to sigma_1 + iT, minus the
change of argument of (s - 1) zeta(s) from sigma_1 + iT to 1/2 + iT, plus the elementary pole
term. Two LEAFs below state the two analytic displays of that proof; the assembly
`bw_S_high_F8821` combines them through the proved conditional theorem
`SPLIT_S1_bw_S_high.bw_S_high_of_C3_le` with the unrounded constant 3.774159, whose arithmetic
yields exactly 2.89916, and has no sorry.

AI wrote this Lean code. Binary Goldbach is open.
-/

namespace LeanLab.HelfgottMajor.DecompF8821
open LeanLab.HelfgottMajor.BookZeroS1127
open Complex Set Filter Topology

/-- LEAF: Step one of the contour argument. The change of argument of zeta along the vertical
side from 2 to 2 + iT and the horizontal piece from 2 + iT to sigma_1 + iT, written as the
imaginary part of the difference of the two integrals of the logarithmic derivative, is bounded
in absolute value by the real part of log zeta at sigma_1, for every T at least 30610046000 that
is not the ordinate of a critical strip zero, where
sigma_1 = 1.0434 + (1.0434 - 1/2)^2 / 1.25045. -/
theorem LEAF_vertical_arg_bound {T : ℝ} (hT : 30610046000 ≤ T)
    (hord : ∀ ρ : ℂ, riemannZeta ρ = 0 → 0 < ρ.re → ρ.re < 1 → ρ.im ≠ T) :
    |((∫ t in (0 : ℝ)..T, logDeriv riemannZeta (2 + (t : ℂ) * I) * I) -
        ∫ σ in (1.0434 + (1.0434 - 1 / 2) ^ 2 / 1.25045 : ℝ)..2,
          logDeriv riemannZeta ((σ : ℂ) + (T : ℂ) * I)).im| ≤
      Real.log (riemannZeta ((1.0434 + (1.0434 - 1 / 2) ^ 2 / 1.25045 : ℝ) : ℂ)).re := by
  sorry

/-- LEAF: Step two of the contour argument. One over pi times the absolute value of the change
of argument of (s - 1) zeta(s) along the horizontal piece from 1/2 + iT to sigma_1 + iT,
written as the imaginary part of the integral of the logarithmic derivative of zeta plus
1 / (s - 1), is at most 0.112 * log T + 0.12567 * log (log T) + 3.774159 - 7/8 - 1/(50 T)
minus log zeta(sigma_1) over pi, for every T at least 30610046000 that is not the ordinate of a
critical strip zero, where sigma_1 = 1.0434 + (1.0434 - 1/2)^2 / 1.25045. -/
theorem LEAF_horizontal_arg_bound {T : ℝ} (hT : 30610046000 ≤ T)
    (hord : ∀ ρ : ℂ, riemannZeta ρ = 0 → 0 < ρ.re → ρ.re < 1 → ρ.im ≠ T) :
    |(∫ σ in (1 / 2 : ℝ)..(1.0434 + (1.0434 - 1 / 2) ^ 2 / 1.25045 : ℝ),
        (logDeriv riemannZeta ((σ : ℂ) + (T : ℂ) * I) +
          1 / ((σ : ℂ) + (T : ℂ) * I - 1))).im| / Real.pi ≤
      0.112 * Real.log T + 0.12567 * Real.log (Real.log T) + 3.774159 - 7 / 8 - 1 / (50 * T) -
        Real.log (riemannZeta ((1.0434 + (1.0434 - 1 / 2) ^ 2 / 1.25045 : ℝ) : ℂ)).re / Real.pi := by
  sorry

/-- Assembly of the split, FREE-nv-15 task8821. Statement of `bw_S_high` character for
character, proved from the two LEAFs with no sorry: the proved conditional theorem
`SPLIT_S1_bw_S_high.bw_S_high_of_C3_le` turns the two display bounds into
`|zetaS T| <= 0.112 * log T + 0.12567 * log (log T) + 2.89916` for T at least 30610046000 off
ordinates, using the unrounded constant 3.774159 and the numerical identity
3.774159 - 7/8 + 1/1000000 = 2.89916. -/
theorem bw_S_high_F8821 {T : ℝ} (hT : 30610046000 ≤ T)
    (hord : ∀ ρ : ℂ, riemannZeta ρ = 0 → 0 < ρ.re → ρ.re < 1 → ρ.im ≠ T) :
    |zetaS T| ≤ 0.112 * Real.log T + 0.12567 * Real.log (Real.log T) + 2.89916 := by
  exact LeanLab.HelfgottMajor.SPLIT_S1_bw_S_high.bw_S_high_of_C3_le hT rfl (by norm_num) hord
    (LEAF_vertical_arg_bound hT hord) (LEAF_horizontal_arg_bound hT hord)

end LeanLab.HelfgottMajor.DecompF8821
