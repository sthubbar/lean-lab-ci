import LeanLab.Pintz2021.DecompJ803

/-!
The leaf `LeanLab.Pintz2021.DecompJ803.leaf_P_exists_2` is false as stated: it has no
positivity hypothesis on `ε`, so at `ε = -1` the parameter predicate `Thm1Hyp_v2 (-1) 0 0 0 4 1`
holds, while the required interval `[P0 * X ^ (-ε), P0] = [4, 1]` is empty.
-/

namespace LeanLab.Pintz2021.DecompJ803FalseP

open LeanLab.Pintz2021.State1581

private theorem neg_hyp_j4n9 : Thm1Hyp_v2 (-1) 0 0 0 4 1 := by
  refine ⟨le_rfl, ?_, by norm_num, le_rfl, ?_⟩
  · exact div_nonneg (Real.log_nonneg (by norm_num)) (by norm_num)
  · exact Real.one_le_rpow (by norm_num) (by norm_num)

private theorem neg_no_P_j4n9 :
    ¬ (∃ P : ℝ, (1 : ℝ) * 4 ^ (-(-1 : ℝ)) ≤ P ∧ P ≤ 1 ∧
      (excSet 0 (Real.sqrt 4) P 4).Finite) := by
  rintro ⟨P, hlow, hupp, _⟩
  norm_num at hlow
  linarith

/-- The negation of `leaf_P_exists_2`. -/
theorem not_leaf_P_exists_2 :
    ¬ (type_of% @LeanLab.Pintz2021.DecompJ803.leaf_P_exists_2) := by
  intro h
  exact neg_no_P_j4n9 (h neg_hyp_j4n9)

end LeanLab.Pintz2021.DecompJ803FalseP
