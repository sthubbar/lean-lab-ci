import LeanLab.BHP1997.SPLIT_LEAF_f8732_principal_upper_window_second_reference_integral_comparison

namespace LeanLab.BHP1997.DecompF8732
open Classical Complex Decomp132 DecompC165b LeanLab.BHP1997.DecompC165d
open scoped BigOperators
open MeasureTheory

/-- LEAF The endpoint-transfer step: the half-open interval `(a, b]` is contained in the
closed interval `[a, b]`, so a pointwise inequality on the closed interval also holds on the
half-open interval. -/
theorem LEAF_f8732_principal_upper_window_second_reference_integral_comparison_integral_mono_on_ioc_subset_icc
    {a b : ℝ} : Set.Ioc a b ⊆ Set.Icc a b :=
  Set.Ioc_subset_Icc_self

/-- LEAF The interval-integral identification step: when `a ≤ b`, the oriented interval
integral over `a..b` equals the set integral over the half-open interval `(a, b]`. -/
theorem LEAF_f8732_principal_upper_window_second_reference_integral_comparison_integral_mono_on_integral_eq_set_integral
    {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b) :
    (∫ y in a..b, f y) = ∫ y in Set.Ioc a b, f y :=
  intervalIntegral.integral_eq_setIntegral_Ioc hab

/-- LEAF The integrability-unfolding step: interval integrability on `a..b` gives
integrability on the half-open interval `(a, b]`. -/
theorem LEAF_f8732_principal_upper_window_second_reference_integral_comparison_integral_mono_on_integrable_on_ioc
    {f : ℝ → ℝ} {a b : ℝ} (hf : IntervalIntegrable f volume a b) :
    IntegrableOn f (Set.Ioc a b) volume := by
  have h : IntegrableOn f (Set.Icc a b) volume := hf.integrableOn
  exact IntegrableOn.mono_set h (Set.Ioc_subset_Icc_self : Set.Ioc a b ⊆ Set.Icc a b)

/-- LEAF The measure-theoretic monotonicity step: on a measurable set, a pointwise
inequality between two integrable real functions survives integration. -/
theorem LEAF_f8732_principal_upper_window_second_reference_integral_comparison_integral_mono_on_set_integral_mono
    {f g : ℝ → ℝ} {s : Set ℝ} (hs : MeasurableSet s)
    (hf : IntegrableOn f s volume) (hg : IntegrableOn g s volume)
    (hfg : ∀ y ∈ s, f y ≤ g y) :
    (∫ y in s, f y) ≤ ∫ y in s, g y :=
  set_integral_mono_on hs hf hg hfg

/-- The principal upper-window second reference integral comparison integral monotonicity
statement, assembled from half-open interval inclusion, the interval-integral identification,
unfolding interval integrability, and measure-theoretic monotonicity on a measurable set. -/
theorem LEAF_f8732_principal_upper_window_second_reference_integral_comparison_integral_mono_on_split
    {f g : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hf : IntervalIntegrable f volume a b) (hg : IntervalIntegrable g volume a b)
    (hfg : ∀ y ∈ Set.Icc a b, f y ≤ g y) :
    (∫ y in a..b, f y) ≤ ∫ y in a..b, g y := by
  rw [LEAF_f8732_principal_upper_window_second_reference_integral_comparison_integral_mono_on_integral_eq_set_integral
        (f := f) hab,
      LEAF_f8732_principal_upper_window_second_reference_integral_comparison_integral_mono_on_integral_eq_set_integral
        (f := g) hab]
  exact LEAF_f8732_principal_upper_window_second_reference_integral_comparison_integral_mono_on_set_integral_mono
    measurableSet_Ioc
    (LEAF_f8732_principal_upper_window_second_reference_integral_comparison_integral_mono_on_integrable_on_ioc hf)
    (LEAF_f8732_principal_upper_window_second_reference_integral_comparison_integral_mono_on_integrable_on_ioc hg)
    (fun y hy =>
      hfg y
        (LEAF_f8732_principal_upper_window_second_reference_integral_comparison_integral_mono_on_ioc_subset_icc hy))

end LeanLab.BHP1997.DecompF8732
