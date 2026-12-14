import LeanLab.HelfgottMajor.BookZeroS1127
import LeanLab.HelfgottMajor.BookZeroArgument756

/-!
# Split of the bound on the argument of zeta

The target estimate bounds the absolute value of `zetaS T` by
`0.17 * Real.log T + 1.998` for `T` at least fourteen and away from zeta ordinates.

The argument is split into two steps. The first step is the sharper explicit envelope for the
argument. The second step is an elementary scalar comparison between the two envelopes.

AI wrote this Lean code. Binary Goldbach is open.
-/

namespace LeanLab.HelfgottMajor.DecompF8490

open LeanLab.HelfgottMajor.BookZeroS1127
open Complex

/-- LEAF Step one: the explicit argument estimate gives the sharper envelope
`0.134791 log T + 0.159606 log log T + 1.505817` at heights at least `e`, away from zeta
ordinates. -/
theorem leaf_argument_envelope {T : ℝ} (hT : Real.exp 1 ≤ T)
    (hord : ∀ ρ : ℂ, riemannZeta ρ = 0 → 0 < ρ.re → ρ.re < 1 → ρ.im ≠ T) :
    |zetaS T| ≤
      0.134791 * Real.log T + 0.159606 * Real.log (Real.log T) + 1.505817 := by
  sorry

/-- LEAF Step two: for a height at least fourteen, the sharper envelope is at most
`0.17 log T + 1.998`. -/
theorem leaf_envelope_comparison {T : ℝ} (hT : 14 ≤ T) :
    0.134791 * Real.log T + 0.159606 * Real.log (Real.log T) + 1.505817 ≤
      0.17 * Real.log T + 1.998 := by
  have hlog_pos : 0 < Real.log T := by
    apply Real.log_pos.mpr
    linarith
  -- Ismail Theorem 1.1 row 2 is at most Trudgian's envelope for every positive log height.
  have h : 0.134791 * Real.log T + 0.159606 * Real.log (Real.log T) + 1.505817 ≤
      0.17 * Real.log T + 1.998 := by
    have hx : 0 < Real.log T := hlog_pos
    exact ismail_row_two_le_trudgian hx
  exact h

theorem tru12_S_F8490 {T : ℝ} (hT : 14 ≤ T) (hord : ∀ ρ : ℂ, riemannZeta ρ = 0 → 0 < ρ.re → ρ.re < 1 → ρ.im ≠ T) : |zetaS T| ≤ 0.17 * Real.log T + 1.998 := by
  have he : Real.exp 1 ≤ T := by linarith [Real.exp_one_lt_d9]
  exact (leaf_argument_envelope he hord).trans (leaf_envelope_comparison hT)

end LeanLab.HelfgottMajor.DecompF8490
