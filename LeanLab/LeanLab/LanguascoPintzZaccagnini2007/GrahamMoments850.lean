import Init.Grind
import Lean.Elab.Tactic.Grind

/-!
Graham 1978, An asymptotic estimate related to Selberg's sieve, pages 84 and 93.
AI wrote the Lean code. Goldbach is open.
-/

namespace LeanLab.LPZ2007

open Lean.Grind.OrderedRing
open Lean.Grind.Field.IsOrdered
open Std

variable {R : Type} [Lean.Grind.Field R] [LE R] [LT R] [Std.IsLinearOrder R]
  [Std.LawfulOrderLT R] [Lean.Grind.OrderedRing R]

/-- Graham page 93 expands the squared difference into two square moments and a mixed moment.
The original log ratio stays in the denominator after the upper cutoff is clipped. -/
theorem graham_square_bound_of_moments_task850 (N logZ1 logClipped ℓ A11 A12 A22 C : R)
    (hN : 0 ≤ N) (hℓ : 0 < ℓ) (hC : 0 ≤ C) (hClipped : logClipped - logZ1 ≤ ℓ)
    (h11 : A11 ≤ N * logZ1 + C * N) (h12 : N * logZ1 - C * N ≤ A12)
    (h22 : A22 ≤ N * logClipped + C * N) :
    (A11 + A22 - 2 * A12) / ℓ ^ 2 ≤ (1 + 4 * C) * N * (1 / ℓ + 1 / ℓ ^ 2) := by
  have hMain := mul_le_mul_of_nonneg_left hClipped hN
  have hCombined : A11 + A22 - 2 * A12 ≤ N * (ℓ + 4 * C) := by grind
  have hLogError := mul_nonneg (by grind : 0 ≤ ℓ) hC
  have hScaledError := mul_nonneg hN hLogError
  have hBound : N * (ℓ + 4 * C) ≤ (1 + 4 * C) * N * (ℓ + 1) := by grind
  have hInv : 0 ≤ (ℓ ^ 2)⁻¹ := inv_nonneg_iff.mpr sq_nonneg
  have hDiv := mul_le_mul_of_nonneg_right (le_trans hCombined hBound) hInv
  have hCancel : ℓ * (ℓ ^ 2)⁻¹ = ℓ⁻¹ := by grind
  have hNormalize : (1 + 4 * C) * N * (ℓ + 1) * (ℓ ^ 2)⁻¹ =
      (1 + 4 * C) * N * (1 / ℓ + 1 / ℓ ^ 2) := by grind
  rw [← hNormalize, Lean.Grind.Field.div_eq_mul_inv]
  exact hDiv

example : ((4 : Rat) + 6 - 2 * 4) / (1 : Rat) ^ 2 ≤
    (1 + 4 * (1 : Rat)) * 4 * (1 / 1 + 1 / 1 ^ 2) := by
  exact graham_square_bound_of_moments_task850 4 1 (3 / 2) 1 4 4 6 1
    (by grind) (by grind) (by grind) (by grind) (by grind) (by grind) (by grind)

end LeanLab.LPZ2007
