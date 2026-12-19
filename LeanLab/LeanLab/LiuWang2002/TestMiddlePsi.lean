import Mathlib.NumberTheory.Chebyshev
open Real

/-- Test file to capture Lean error from middle_psi proof attempt. -/
namespace LeanLab.LiuWang2002.TestMiddlePsi

theorem middle_psi_test (X : ℝ) (hSmall : 10 ^ 8 < X) (hLarge : X < exp 18.7) :
    Chebyshev.psi X - X <
      (if X < exp 18.43 then 0.00119721 else
        if X < exp 18.45 then 0.0011930 else
          if X < exp 18.5 then 0.0011839 else 0.0011615) * X := by
  have h₁ : 1 ≤ X := by norm_num at hSmall ⊢; linarith
  have h₂ : Chebyshev.psi X ≤ Real.log 4 * X + 2 * Real.sqrt X * Real.log X := by
    apply Chebyshev.psi_le
    · linarith
    · linarith
  have h₃ : Chebyshev.psi X - X <
      (if X < exp 18.43 then 0.00119721 else
        if X < exp 18.45 then 0.0011930 else
          if X < exp 18.5 then 0.0011839 else 0.0011615) * X := by
    linarith [h₂]
  exact h₃
