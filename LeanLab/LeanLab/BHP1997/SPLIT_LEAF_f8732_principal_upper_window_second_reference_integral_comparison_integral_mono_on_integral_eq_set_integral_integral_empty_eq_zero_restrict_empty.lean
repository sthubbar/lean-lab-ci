import LeanLab.BHP1997.SPLIT_LEAF_f8732_principal_upper_window_second_reference_integral_comparison_integral_mono_on_integral_eq_set_integral_integral_empty_eq_zero

namespace LeanLab.BHP1997.DecompF8732
open Classical Complex Decomp132 DecompC165b LeanLab.BHP1997.DecompC165d
open scoped BigOperators
open MeasureTheory

/-- LEAF Step 1: evaluating a Lebesgue measure restricted to the empty set on a measurable
set `s` gives the original measure of the intersection `s ∩ ∅`. -/
theorem LEAF_f8732_principal_upper_window_second_reference_integral_comparison_integral_mono_on_integral_eq_set_integral_integral_empty_eq_zero_restrict_empty_restrict_apply (s : Set ℝ) (hs : MeasurableSet s) :
    (volume : Measure ℝ).restrict (∅ : Set ℝ) s =
      (volume : Measure ℝ) (s ∩ (∅ : Set ℝ)) := by
  exact Measure.restrict_apply hs

/-- LEAF Step 2: the intersection of any set `s` in `ℝ` with the empty set is the empty set. -/
theorem LEAF_f8732_principal_upper_window_second_reference_integral_comparison_integral_mono_on_integral_eq_set_integral_integral_empty_eq_zero_restrict_empty_inter_empty (s : Set ℝ) :
    s ∩ (∅ : Set ℝ) = ∅ := by
  exact Set.inter_empty s

/-- LEAF Step 3: the Lebesgue measure of the empty subset of `ℝ` is zero. -/
theorem LEAF_f8732_principal_upper_window_second_reference_integral_comparison_integral_mono_on_integral_eq_set_integral_integral_empty_eq_zero_restrict_empty_volume_empty :
    (volume : Measure ℝ) (∅ : Set ℝ) = 0 := by
  exact measure_empty

/-- LEAF Step 4: the zero measure on `ℝ` evaluates every set `s` to zero. -/
theorem LEAF_f8732_principal_upper_window_second_reference_integral_comparison_integral_mono_on_integral_eq_set_integral_integral_empty_eq_zero_restrict_empty_zero_measure_apply (s : Set ℝ) :
    (0 : Measure ℝ) s = 0 := by
  rfl

/-- The restricted Lebesgue measure of the empty set is the zero measure, assembled by
extensionality from the evaluation identity, the empty intersection, the vanishing measure of
the empty set, and the evaluation of the zero measure. -/
theorem LEAF_f8732_principal_upper_window_second_reference_integral_comparison_integral_mono_on_integral_eq_set_integral_integral_empty_eq_zero_restrict_empty_split :
    (volume : Measure ℝ).restrict (∅ : Set ℝ) = 0 := by
  refine Measure.ext ?_
  intro s hs
  rw [LEAF_f8732_principal_upper_window_second_reference_integral_comparison_integral_mono_on_integral_eq_set_integral_integral_empty_eq_zero_restrict_empty_restrict_apply s hs]
  rw [LEAF_f8732_principal_upper_window_second_reference_integral_comparison_integral_mono_on_integral_eq_set_integral_integral_empty_eq_zero_restrict_empty_inter_empty s]
  rw [LEAF_f8732_principal_upper_window_second_reference_integral_comparison_integral_mono_on_integral_eq_set_integral_integral_empty_eq_zero_restrict_empty_volume_empty]
  exact (LEAF_f8732_principal_upper_window_second_reference_integral_comparison_integral_mono_on_integral_eq_set_integral_integral_empty_eq_zero_restrict_empty_zero_measure_apply s).symm

end LeanLab.BHP1997.DecompF8732
