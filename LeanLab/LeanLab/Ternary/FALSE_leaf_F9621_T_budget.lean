import LeanLab.Ternary.DecompF9621

/-!
Refutation of the false leaf `leaf_F9621_T_budget` of `DecompF9621.lean`.
The statement asks every nonnegative real T to be at most 3.5776e-4 * x for
every x >= 4.9e26. At x = 4.9e26 and T = 1e30 the right side is below 1e30.
-/

namespace LeanLab.Ternary.Task573

/-- The negation of `leaf_F9621_T_budget`, through the type of the leaf itself. -/
theorem not_leaf_F9621_T_budget : ¬ (type_of% @leaf_F9621_T_budget) := by
  intro h
  have hc := h (x := 4.9e26) (T := 1e30) (by norm_num) (by norm_num)
  norm_num at hc

#print axioms not_leaf_F9621_T_budget

end LeanLab.Ternary.Task573
