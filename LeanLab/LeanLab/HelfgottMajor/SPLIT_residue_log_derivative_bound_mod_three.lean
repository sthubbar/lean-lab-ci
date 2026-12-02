import LeanLab.HelfgottMajor.SPLIT_level_three_L_one_re_ge_half
import LeanLab.HelfgottMajor.SPLIT_residue_bound_of_value_and_strip_norm

/-!
The residue estimate at conductor three from the direct Abel lower bound.
AI wrote the Lean code. Binary Goldbach is open.
-/

namespace LeanLab.HelfgottMajor
open Real SplitGaussian123

/-- LEAF. Class EASY. P0014 pages 36 and 37, displays 4.18, 4.19 and 4.23.
At conductor three the direct lower bound at one and the Cauchy estimate
on the disk give the sealed residue constant. -/
theorem residue_log_derivative_bound_mod_three (χ : DirichletCharacter ℂ 3)
    (hχ : χ.IsPrimitive) :
    type_of% (SplitGaussian123.residue_log_derivative_bound χ hχ (by decide)) := by
  have hq : (3 : ℕ) ≠ 1 := by decide
  have hχ' := Residue123.ne_one_of_isPrimitive χ hχ hq
  exact residue_bound_of_value_and_strip_norm χ hχ hq
    (by simpa using Residue123.charSumMax_le_half χ hχ')
    (level_three_L_one_re_ge_half χ hχ)

end LeanLab.HelfgottMajor
