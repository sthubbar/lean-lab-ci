import LeanLab.Teravainen2016.ThresholdFalsifierF2551
import LeanLab.Teravainen2016.MainInputsRestriction

open Finset
namespace LeanLab.Teravainen2016

/-- Proposition 3.2 on page 9 chooses one pair of constants.
The stronger universal statement in DecompF2551 fails. -/
theorem not_leaf_threshold_inequality_F2551 :
    ¬ (type_of% @leaf_threshold_inequality_F2551) := by
  apply not_leaf_threshold_inequality_F2551_of_upper
  obtain ⟨K, _, H⟩ := paper_prime_weight_mass_bound
  intro J w hJ hw b hb hbW hamen
  refine ⟨K, 1, fun N hN => ?_⟩
  apply le_trans _ (H J w hJ hw b hb hbW hamen N hN)
  exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
    (fun n _ _ => fW_nonneg _ _ hamen.1 N n)

#print axioms not_leaf_threshold_inequality_F2551
end LeanLab.Teravainen2016
