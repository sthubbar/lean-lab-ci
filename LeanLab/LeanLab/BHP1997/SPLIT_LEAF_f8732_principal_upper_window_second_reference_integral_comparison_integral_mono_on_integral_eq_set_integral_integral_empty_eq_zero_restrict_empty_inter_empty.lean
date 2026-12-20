import LeanLab.BHP1997.SPLIT_LEAF_f8732_principal_upper_window_second_reference_integral_comparison_integral_mono_on_integral_eq_set_integral_integral_empty_eq_zero_restrict_empty

namespace LeanLab.BHP1997.DecompF8732
open Classical Complex Decomp132 DecompC165b LeanLab.BHP1997.DecompC165d
open scoped BigOperators
open MeasureTheory

/-- LEAF Step 1: for every set `s` in `ℝ`, the intersection `s ∩ ∅` is contained in the empty
set `∅`; this is the first inclusion needed for the antisymmetry proof that `s ∩ ∅ = ∅`. -/
theorem LEAF_f8732_principal_upper_window_second_reference_integral_comparison_integral_mono_on_integral_eq_set_integral_integral_empty_eq_zero_restrict_empty_inter_empty_inter_subset_empty (s : Set ℝ) :
    s ∩ (∅ : Set ℝ) ⊆ ∅ := by
  exact Set.inter_subset_right

/-- LEAF Step 2: for every set `s` in `ℝ`, the empty set `∅` is contained in the intersection
`s ∩ ∅`; this is the second inclusion needed for the antisymmetry proof that `s ∩ ∅ = ∅`. -/
theorem LEAF_f8732_principal_upper_window_second_reference_integral_comparison_integral_mono_on_integral_eq_set_integral_integral_empty_eq_zero_restrict_empty_inter_empty_empty_subset_inter (s : Set ℝ) :
    (∅ : Set ℝ) ⊆ s ∩ (∅ : Set ℝ) := by
  exact Set.empty_subset _

/-- The intersection of any set `s` in `ℝ` with the empty set is empty, assembled by antisymmetry
from the two inclusion leaves, `s ∩ ∅ ⊆ ∅` and `∅ ⊆ s ∩ ∅`. -/
theorem LEAF_f8732_principal_upper_window_second_reference_integral_comparison_integral_mono_on_integral_eq_set_integral_integral_empty_eq_zero_restrict_empty_inter_empty_split (s : Set ℝ) :
    s ∩ (∅ : Set ℝ) = ∅ := by
  exact Set.Subset.antisymm
    (LEAF_f8732_principal_upper_window_second_reference_integral_comparison_integral_mono_on_integral_eq_set_integral_integral_empty_eq_zero_restrict_empty_inter_empty_inter_subset_empty s)
    (LEAF_f8732_principal_upper_window_second_reference_integral_comparison_integral_mono_on_integral_eq_set_integral_integral_empty_eq_zero_restrict_empty_inter_empty_empty_subset_inter s)

end LeanLab.BHP1997.DecompF8732
