import LeanLab.KumchevLiu2007.SPLIT_leaf_case3_lemma33_removal_core
import LeanLab.KumchevLiu2007.CaseThreeBudget858

/-!
Refutation of the false leaf `leaf_case3_dyadic_log_scale`.
The unrestricted positive epsilon statement fails at X = exp 3 and epsilon = 12,
by `case3_dyadic_log_scale_counterexample`.
-/

namespace LeanLab.KumchevLiu2007.Eq33RouteD.Case3RemovalD1123

theorem not_leaf_case3_dyadic_log_scale :
    ¬ (type_of% @leaf_case3_dyadic_log_scale) := by
  intro h
  rcases h (Real.exp 3) 12 le_rfl (by norm_num) with ⟨J, hJ, hJ8⟩
  exact case3_dyadic_log_scale_counterexample ⟨J, hJ, hJ8⟩

end LeanLab.KumchevLiu2007.Eq33RouteD.Case3RemovalD1123

#print axioms LeanLab.KumchevLiu2007.Eq33RouteD.Case3RemovalD1123.not_leaf_case3_dyadic_log_scale
