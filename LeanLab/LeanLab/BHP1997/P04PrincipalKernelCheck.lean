/-
P0069 page 52, display 5.21. Check the first order coefficient of a relative window.
AI wrote the Lean code. Goldbach is open.
-/
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.NormNum

namespace LeanLab.BHP1997

/-- At the real point of the Perron line and y equal to four, the derivative of the
window kernel in z equals two. The printed first order coefficient is one half. -/
theorem p04_principal_521_kernel_at_four :
    HasDerivAt (fun z : ℝ => (Real.sqrt (4 + 4 * z) - Real.sqrt 4) / (1 / 2)) 2 0 ∧
      ¬ HasDerivAt (fun z : ℝ => (Real.sqrt (4 + 4 * z) - Real.sqrt 4) / (1 / 2))
          (1 / Real.sqrt 4) 0 := by
  have hAffine : HasDerivAt (fun z : ℝ => 4 + 4 * z) 4 0 :=
    (hasDerivAt_const_add_iff 4).2 (hasDerivAt_const_mul 4)
  have hSqrt : Real.sqrt 4 = (2 : ℝ) := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hSub : HasDerivAt (fun z : ℝ => Real.sqrt (4 + 4 * z) - Real.sqrt 4) 1 0 := by
    apply (hasDerivAt_sub_const_iff (Real.sqrt 4)).2
    have h := HasDerivAt.sqrt hAffine (by norm_num)
    norm_num [hSqrt] at h
    exact h
  have hDeriv := HasDerivAt.div_const hSub (1 / 2 : ℝ)
  have hTwo : HasDerivAt (fun z : ℝ => (Real.sqrt (4 + 4 * z) - Real.sqrt 4) / (1 / 2)) 2 0 := by
    norm_num [hSqrt] at hDeriv ⊢
    exact hDeriv
  refine ⟨hTwo, fun h => ?_⟩
  have hEq := hTwo.unique h
  norm_num [hSqrt] at hEq

end LeanLab.BHP1997
