import LeanLab.Ternary.DecompF9621

/-!
Refutation of the false leaf `leaf_F9621_M_budget` of `DecompF9621.lean`.
The statement asks every nonnegative real M to be at most 0.77962 * x for every
x >= 4.9e26. At x = 4.9e26 and M = 1e30 the right side is 3.820138e26 < 1e30.
-/

namespace LeanLab.Ternary.Task573

/-- The negation of `leaf_F9621_M_budget`, through the type of the leaf itself. -/
theorem not_leaf_F9621_M_budget : ¬ (type_of% @leaf_F9621_M_budget) := by
  intro h
  have hc := h (x := 4.9e26) (M := 1e30) (by norm_num) (by norm_num)
  norm_num at hc

#print axioms not_leaf_F9621_M_budget

end LeanLab.Ternary.Task573
