import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic

/-!
The first error term in the primitive character approximation used on
PPS1984 page 536 display 21.
https://www.numdam.org/item/ASNSP_1984_4_11_4_529_0/
AI wrote this Lean code. Goldbach is open.
-/

namespace LeanLab.Halupczok2012

open Real

/-- At real part one half and direct cutoff q times x the first error
factor in primitiveLFunction_sharp_afe is root q times Lavrik's factor for
the direct cutoff.
A fixed constant cannot remove that loss over all conductors.
Source for the public bound is PrimitiveApproximateFunctionalEquation.lean
at commit ee0c5f6412e1 of AnalyticNumberTheory-Lean.
https://github.com/lixiang90/AnalyticNumberTheory-Lean/blob/ee0c5f6412e1/AnalyticNumberTheory/DirichletLFunctions/PrimitiveApproximateFunctionalEquation.lean -/
theorem primitive_reflection_first_error_not_uniform :
    ¬ ∃ C : ℝ, ∀ (q : ℕ) (x : ℝ), 1 ≤ q → 2 ≤ x →
      sqrt (q : ℝ) * x ^ (-(1 / 2) : ℝ) ≤ C * x ^ (-(1 / 2) : ℝ) := by
  rintro ⟨C, hC⟩
  obtain ⟨q, hq⟩ := exists_nat_gt (max 1 ((max C 0) ^ 2))
  have hq₁ : (1 : ℝ) ≤ q := (le_max_left _ _).trans hq.le
  have hroot : max C 0 < sqrt (q : ℝ) :=
    (lt_sqrt (le_max_right _ _)).2 ((le_max_right _ _).trans_lt hq)
  have hb := (mul_le_mul_iff_of_pos_right
    (rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) (-(1 / 2)))).1
      (hC q 2 (by exact_mod_cast hq₁) le_rfl)
  exact (not_le_of_gt ((le_max_left _ _).trans_lt hroot)) hb

end LeanLab.Halupczok2012
