import LeanLab.HelfgottMajor.SPLIT_residue_bound_of_combined_value_budget

/-!
A Cauchy estimate for the residue when the character sums are small.
AI wrote the Lean code. Binary Goldbach is open.
-/

namespace LeanLab.HelfgottMajor
open Real SplitGaussian123

/-- LEAF. Class EASY. P0014 pages 36 and 37, displays 4.19 and 4.23.
If the initial character sum maximum is at most three halves and the
real part of the L value at one is at least one half, Cauchy's estimate
gives the original residue bound. -/
theorem residue_bound_of_value_and_strip_norm {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive) (hq : q ≠ 1)
    (hM : (⨆ n : ℕ, ‖∑ m ∈ Finset.Icc 1 n, χ (m : ZMod q)‖) ≤ 3 / 2)
    (hOne : 1 / 2 ≤ (DirichletCharacter.LFunction χ 1).re) :
    type_of% (SplitGaussian123.residue_log_derivative_bound χ hχ hq) := by
  have ha : √(3 : ℝ) ≤ 1.733 := sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
  have hb : √((3 : ℝ) / 2) ≤ 1.225 := sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
  have hC : √(3 : ℝ) * √((3 : ℝ) / 2) ≤ 1.733 * 1.225 := by gcongr
  exact residue_bound_of_combined_value_budget χ hχ hq (3 / 2) hM
    (by linarith only [hOne]) (by linarith only [hC, hOne])

end LeanLab.HelfgottMajor
