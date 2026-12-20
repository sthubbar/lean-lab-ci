import LeanLab.BHP1997.SPLIT_LEAF_f8732_principal_upper_window_second_reference_integral_comparison_integral_mono_on_integral_eq_set_integral

namespace LeanLab.BHP1997.DecompF8732
open Classical Complex Decomp132 DecompC165b LeanLab.BHP1997.DecompC165d
open scoped BigOperators
open MeasureTheory

/-- LEAF Step 1: unfolding the set-integral notation `∫ y in s, f y` as the integral of `f`
against the restricted measure `volume.restrict s`, specialized to `s = ∅`. -/
theorem LEAF_f8732_principal_upper_window_second_reference_integral_comparison_integral_mono_on_integral_eq_set_integral_integral_empty_eq_zero_unfold
    (f : ℝ → ℝ) :
    (∫ y in (∅ : Set ℝ), f y) =
      ∫ y, f y ∂((volume : Measure ℝ).restrict (∅ : Set ℝ)) := by
  rfl

/-- LEAF Step 2: the restricted Lebesgue measure of the empty set is the zero measure,
namely `(volume : Measure ℝ).restrict ∅ = 0`. -/
theorem LEAF_f8732_principal_upper_window_second_reference_integral_comparison_integral_mono_on_integral_eq_set_integral_integral_empty_eq_zero_restrict_empty :
    (volume : Measure ℝ).restrict (∅ : Set ℝ) = 0 := by
  exact Measure.restrict_empty

/-- LEAF Step 3: the integral of any real-valued function against the zero measure is zero. -/
theorem LEAF_f8732_principal_upper_window_second_reference_integral_comparison_integral_mono_on_integral_eq_set_integral_integral_empty_eq_zero_integral_zero_measure
    (f : ℝ → ℝ) : (∫ y, f y ∂(0 : Measure ℝ)) = 0 := by
  exact integral_zero_measure f

/-- The principal upper-window second reference integral comparison integral identification
statement: the set integral of any real-valued function over the empty set is zero, assembled
from the unfolding of the set-integral notation, the vanishing of the restricted measure on the
empty set, and the vanishing of the integral against the zero measure. -/
theorem LEAF_f8732_principal_upper_window_second_reference_integral_comparison_integral_mono_on_integral_eq_set_integral_integral_empty_eq_zero_split
    (f : ℝ → ℝ) : (∫ y in (∅ : Set ℝ), f y) = 0 := by
  rw [LEAF_f8732_principal_upper_window_second_reference_integral_comparison_integral_mono_on_integral_eq_set_integral_integral_empty_eq_zero_unfold
        f]
  rw [LEAF_f8732_principal_upper_window_second_reference_integral_comparison_integral_mono_on_integral_eq_set_integral_integral_empty_eq_zero_restrict_empty]
  exact LEAF_f8732_principal_upper_window_second_reference_integral_comparison_integral_mono_on_integral_eq_set_integral_integral_empty_eq_zero_integral_zero_measure
    f

end LeanLab.BHP1997.DecompF8732
