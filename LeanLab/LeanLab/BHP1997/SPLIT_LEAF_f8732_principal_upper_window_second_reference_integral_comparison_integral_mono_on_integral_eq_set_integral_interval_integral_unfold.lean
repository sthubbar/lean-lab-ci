import LeanLab.BHP1997.SPLIT_LEAF_f8732_principal_upper_window_second_reference_integral_comparison_integral_mono_on_integral_eq_set_integral

namespace LeanLab.BHP1997.DecompF8732
open Classical Complex Decomp132 DecompC165b LeanLab.BHP1997.DecompC165d
open scoped BigOperators
open MeasureTheory

/-- LEAF Step 1: the increasing-case one-sided identity: when `a ≤ b`, the oriented interval
integral over `a..b` agrees with the set integral over the half-open interval `(a, b]`. -/
theorem LEAF_f8732_principal_upper_window_second_reference_integral_comparison_integral_mono_on_integral_eq_set_integral_interval_integral_unfold_of_le
    {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b) :
    (∫ y in a..b, f y) = ∫ y in Set.Ioc a b, f y := by
  exact intervalIntegral.integral_of_le hab

/-- LEAF Step 2: the decreasing-case one-sided identity: when `b ≤ a`, the oriented interval
integral over `a..b` equals the negative of the set integral over the half-open interval
`(b, a]`. -/
theorem LEAF_f8732_principal_upper_window_second_reference_integral_comparison_integral_mono_on_integral_eq_set_integral_interval_integral_unfold_of_ge
    {f : ℝ → ℝ} {a b : ℝ} (hab : b ≤ a) :
    (∫ y in a..b, f y) = -∫ y in Set.Ioc b a, f y := by
  exact intervalIntegral.integral_of_ge hab

/-- LEAF Step 3: the reversed half-open interval `(b, a]` is empty whenever `a ≤ b`,
since no real number is both strictly greater than `b` and at most `a`. -/
theorem LEAF_f8732_principal_upper_window_second_reference_integral_comparison_integral_mono_on_integral_eq_set_integral_interval_integral_unfold_ioc_rev_eq_empty
    {a b : ℝ} (hab : a ≤ b) : Set.Ioc b a = ∅ := by
  exact Set.Ioc_eq_empty (not_lt.mpr hab)

/-- LEAF Step 4: the half-open interval `(a, b]` is empty whenever `b ≤ a`,
since no real number is both strictly greater than `a` and at most `b`. -/
theorem LEAF_f8732_principal_upper_window_second_reference_integral_comparison_integral_mono_on_integral_eq_set_integral_interval_integral_unfold_ioc_eq_empty
    {a b : ℝ} (hab : b ≤ a) : Set.Ioc a b = ∅ := by
  exact Set.Ioc_eq_empty (not_lt.mpr hab)

/-- LEAF Step 5: the set integral of any real-valued function over the empty set is zero. -/
theorem LEAF_f8732_principal_upper_window_second_reference_integral_comparison_integral_mono_on_integral_eq_set_integral_interval_integral_unfold_empty_set_integral_eq_zero
    (f : ℝ → ℝ) : (∫ y in (∅ : Set ℝ), f y) = 0 := by
  exact setIntegral_empty

/-- The principal upper-window second reference integral comparison integral identification
statement: the oriented interval integral over `a..b` unfolds as the difference of the two
half-open set integrals over `(a, b]` and `(b, a]`, assembled by splitting on `a ≤ b` and
combining the two one-sided interval-integral identities with the vanishing of integrals over
the empty half-open interval. -/
theorem LEAF_f8732_principal_upper_window_second_reference_integral_comparison_integral_mono_on_integral_eq_set_integral_interval_integral_unfold_split
    (f : ℝ → ℝ) (a b : ℝ) :
    (∫ y in a..b, f y) =
      (∫ y in Set.Ioc a b, f y) - ∫ y in Set.Ioc b a, f y := by
  by_cases hab : a ≤ b
  · rw [LEAF_f8732_principal_upper_window_second_reference_integral_comparison_integral_mono_on_integral_eq_set_integral_interval_integral_unfold_of_le
          (f := f) hab,
        LEAF_f8732_principal_upper_window_second_reference_integral_comparison_integral_mono_on_integral_eq_set_integral_interval_integral_unfold_ioc_rev_eq_empty
          hab,
        LEAF_f8732_principal_upper_window_second_reference_integral_comparison_integral_mono_on_integral_eq_set_integral_interval_integral_unfold_empty_set_integral_eq_zero
          f,
        sub_zero]
  · have hba : b ≤ a := le_of_lt (lt_of_not_ge hab)
    rw [LEAF_f8732_principal_upper_window_second_reference_integral_comparison_integral_mono_on_integral_eq_set_integral_interval_integral_unfold_of_ge
          (f := f) hba,
        LEAF_f8732_principal_upper_window_second_reference_integral_comparison_integral_mono_on_integral_eq_set_integral_interval_integral_unfold_ioc_eq_empty
          hba,
        LEAF_f8732_principal_upper_window_second_reference_integral_comparison_integral_mono_on_integral_eq_set_integral_interval_integral_unfold_empty_set_integral_eq_zero
          f,
        zero_sub]

end LeanLab.BHP1997.DecompF8732
