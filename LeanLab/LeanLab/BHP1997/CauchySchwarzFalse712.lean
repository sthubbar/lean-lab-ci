/-
P0069 page 24 display 4.1 and the lab mean square split. CODEX task712.
The unrestricted Cauchy Schwarz leaf omits square integrability.
This refutes that lab statement, not the paper estimate for finite Dirichlet polynomials.
AI wrote the Lean code. Goldbach is open.
-/
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

namespace LeanLab.BHP1997.Task712
open MeasureTheory intervalIntegral

/-- The unrestricted statement of leaf_section4Block_positive_large_cauchy_schwarz is false.
On zero to one use f at t equal to max t zero raised to minus one half.
Its integral is two. The square is the reciprocal and its Bochner integral is zero.
This is a lab statement audit, not a paper error claim. -/
theorem unrestricted_cauchy_schwarz_false :
    ¬ (∀ (f : ℝ → ℝ) (a b : ℝ), a ≤ b → (∀ t, 0 ≤ f t) →
      (∫ t in a..b, f t) ^ 2 ≤ (b - a) * ∫ t in a..b, f t ^ 2) := by
  let f : ℝ → ℝ := fun t => (max t 0) ^ (-1 / 2 : ℝ)
  have hf : ∀ t, 0 ≤ f t := fun t => Real.rpow_nonneg (le_max_right _ _) _
  have hI : ∫ t in (0 : ℝ)..1, f t = 2 := by
    calc
      _ = ∫ t in (0 : ℝ)..1, t ^ (-1 / 2 : ℝ) := by
        apply intervalIntegral.integral_congr
        intro t ht
        rw [Set.uIcc_of_le (by norm_num)] at ht
        simp only [f, max_eq_left ht.1]
      _ = 2 := by
        rw [integral_rpow (Or.inl (by norm_num : (-1 : ℝ) < -1 / 2))]
        norm_num [Real.zero_rpow]
  have hI2 : ∫ t in (0 : ℝ)..1, f t ^ 2 = 0 := by
    calc
      _ = ∫ t in (0 : ℝ)..1, t⁻¹ := by
        apply intervalIntegral.integral_congr
        intro t ht
        rw [Set.uIcc_of_le (by norm_num)] at ht
        dsimp [f]
        rw [max_eq_left ht.1, ← Real.rpow_natCast, ← Real.rpow_mul ht.1]
        norm_num [Real.rpow_neg_one]
      _ = 0 := intervalIntegral.integral_undef (by
        rw [intervalIntegrable_inv_iff]
        norm_num)
  intro h
  have hbad := h f 0 1 (by norm_num) hf
  rw [hI, hI2] at hbad
  norm_num at hbad

end LeanLab.BHP1997.Task712
