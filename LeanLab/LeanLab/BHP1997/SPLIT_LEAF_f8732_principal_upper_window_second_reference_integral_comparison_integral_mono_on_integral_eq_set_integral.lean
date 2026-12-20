import LeanLab.BHP1997.SPLIT_LEAF_f8732_principal_upper_window_second_reference_integral_comparison_integral_mono_on

namespace LeanLab.BHP1997.DecompF8732
open Classical Complex Decomp132 DecompC165b LeanLab.BHP1997.DecompC165d
open scoped BigOperators
open MeasureTheory

/-- LEAF Step 1: the reversed half-open interval `(b, a]` is empty whenever `a ≤ b`,
because no real number can satisfy both `b < x` and `x ≤ a`. -/
theorem LEAF_f8732_principal_upper_window_second_reference_integral_comparison_integral_mono_on_integral_eq_set_integral_ioc_rev_eq_empty
    {a b : ℝ} (hab : a ≤ b) : Set.Ioc b a = ∅ := by
  apply Set.eq_empty_iff_forall_not_mem.mpr
  intro x hx
  linarith

/-- LEAF Step 2: the set integral of any real function over the empty set is zero. -/
theorem LEAF_f8732_principal_upper_window_second_reference_integral_comparison_integral_mono_on_integral_eq_set_integral_integral_empty_eq_zero
    (f : ℝ → ℝ) : (∫ y in (∅ : Set ℝ), f y) = 0 := by
  rw [setIntegral_empty]

/-- LEAF Step 3: unfolding the oriented interval integral `∫ y in a..b, f y` as the
difference of the two half-open set integrals over `(a, b]` and `(b, a]`. -/
theorem LEAF_f8732_principal_upper_window_second_reference_integral_comparison_integral_mono_on_integral_eq_set_integral_interval_integral_unfold
    (f : ℝ → ℝ) (a b : ℝ) :
    (∫ y in a..b, f y) =
      (∫ y in Set.Ioc a b, f y) - ∫ y in Set.Ioc b a, f y := by
  rfl

/-- The principal upper-window second reference integral comparison integral identification
statement: when `a ≤ b`, the oriented interval integral over `a..b` equals the set integral
over the half-open interval `(a, b]`, assembled from the interval-integral unfolding, the
emptiness of the reversed half-open interval, and the vanishing of the empty-set integral. -/
theorem LEAF_f8732_principal_upper_window_second_reference_integral_comparison_integral_mono_on_integral_eq_set_integral_split
    {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b) :
    (∫ y in a..b, f y) = ∫ y in Set.Ioc a b, f y := by
  rw [LEAF_f8732_principal_upper_window_second_reference_integral_comparison_integral_mono_on_integral_eq_set_integral_interval_integral_unfold
        f a b]
  have hzero :
      (∫ y in Set.Ioc b a, f y) = 0 := by
    rw [LEAF_f8732_principal_upper_window_second_reference_integral_comparison_integral_mono_on_integral_eq_set_integral_ioc_rev_eq_empty
          hab]
    exact LEAF_f8732_principal_upper_window_second_reference_integral_comparison_integral_mono_on_integral_eq_set_integral_integral_empty_eq_zero
      f
  rw [hzero, sub_zero]

end LeanLab.BHP1997.DecompF8732
