import LeanLab.HelfgottMajor.BookZeroS1127
import Mathlib

/-!
# Split of the bound on `zetaS` in `BookZeroS1127`

The source is Hasanalizade, Shen and Wong, Journal of Number Theory 235, 2022,
pages 221 to 222, Corollary 1.4 and its preceding finite-height bound.  The
proof has two ranges.  Below the cutoff 30610046000, a verified finite bound
controls the argument of zeta.  Above the cutoff, the large-height argument
estimate gives the logarithmic envelope.

The split isolates those two estimates and the elementary comparison used in
the finite range.  The assembly theorem has the exact statement of the target.

AI wrote this Lean code.  Binary Goldbach is open.
-/

namespace LeanLab.HelfgottMajor.BookZeroS1127
open LeanLab.HelfgottMajor.ZeroCount1623 LeanLab.HelfgottMajor.BookZeroSplit1122
open LeanLab.HelfgottMajor.BookZeroHonest1123 LeanLab.HelfgottMajor.BookZeroBW1123
open Complex Set Filter Topology

/-- LEAF: The finite-height estimate for the argument term.  Up to the cutoff
30610046000, the absolute value of the argument contribution is at most 2.5167.
This is the finite range step used before the logarithmic envelope. -/
theorem hsw_S_low_F5974 {T : ℝ} (hT : 14 ≤ T) (hT1 : T ≤ 30610046000)
    (hord : ∀ ρ : ℂ, riemannZeta ρ = 0 → 0 < ρ.re → ρ.re < 1 → ρ.im ≠ T) :
    |zetaS T| ≤ 2.5167 := by
  sorry

/-- LEAF: The elementary comparison in the finite range.  For every height at
least fourteen, the logarithmic envelope is at least 2.5167.  Both logarithmic
terms are nonnegative there, and the constant 3.0305 already exceeds 2.5167. -/
theorem hsw_S_low_envelope_F5974 {T : ℝ} (hT : 14 ≤ T) :
    2.5167 ≤ 0.1095 * Real.log T + 0.2042 * Real.log (Real.log T) + 3.0305 := by
  sorry

/-- LEAF: The large-height estimate for the argument term.  At and above the
cutoff 30610046000, the absolute value of the argument contribution is bounded
by 0.1095 log T plus 0.2042 log log T plus 3.0305.  This is the analytic
large-height step of the argument. -/
theorem hsw_S_high_F5974 {T : ℝ} (hT : 30610046000 ≤ T)
    (hord : ∀ ρ : ℂ, riemannZeta ρ = 0 → 0 < ρ.re → ρ.re < 1 → ρ.im ≠ T) :
    |zetaS T| ≤ 0.1095 * Real.log T + 0.2042 * Real.log (Real.log T) + 3.0305 := by
  sorry

/-- The target, assembled from the finite-height estimate, the elementary
comparison, and the large-height estimate. -/
theorem hsw_S_F5974 {T : ℝ} (hT : 14 ≤ T)
    (hord : ∀ ρ : ℂ, riemannZeta ρ = 0 → 0 < ρ.re → ρ.re < 1 → ρ.im ≠ T) :
    |zetaS T| ≤ 0.1095 * Real.log T + 0.2042 * Real.log (Real.log T) + 3.0305 := by
  rcases le_or_gt T 30610046000 with hlo | hhi
  · have hS := hsw_S_low_F5974 hT hlo.le hord
    have hE := hsw_S_low_envelope_F5974 hT
    linarith
  · exact hsw_S_high_F5974 hhi.le hord

example : type_of% @hsw_S_F5974 = type_of% @hsw_S := rfl

end LeanLab.HelfgottMajor.BookZeroS1127

#print axioms LeanLab.HelfgottMajor.BookZeroS1127.hsw_S_F5974
