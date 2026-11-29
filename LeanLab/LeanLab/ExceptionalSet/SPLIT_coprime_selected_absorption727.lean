import Mathlib

/-!
P0082 page 363 case ii a, absorption after display 20.
Source: https://doi.org/10.5802/aif.1621
AI wrote the Lean code. Goldbach is open.
-/

namespace LeanLab.ExceptionalSet.Task727

/-- LEAF. Class EASY. P0082 page 363 case ii a after display 20.
A nonnegative height times an error at most c divided by twice A
costs at most half the positive main term. -/
theorem absorb_divisor_error727 (c A X E R : ℝ) (hA : 0 < A) (hX : 0 ≤ X)
    (hmain : c * X ≤ R + A * X * E) (hE : E ≤ c / (2 * A)) :
    c / 2 * X ≤ R := by
  have hcost := mul_le_mul_of_nonneg_left hE (mul_nonneg hA.le hX)
  have heq : A * X * (c / (2 * A)) = c / 2 * X := by field_simp
  rw [heq] at hcost
  linarith

end LeanLab.ExceptionalSet.Task727
