import LeanLab.BHP1997.SPLIT_LEAF_f8732_principal_upper_window_second_reference_integral_comparison_integral_mono_on_integral_eq_set_integral

namespace LeanLab.BHP1997.DecompF8732
open Classical Complex Decomp132 DecompC165b LeanLab.BHP1997.DecompC165d
open scoped BigOperators
open MeasureTheory

/-- LEAF Step 1: combine the endpoint inequalities `a ≤ b` and `b < x` to obtain `a < x`. -/
theorem LEAF_f8732_principal_upper_window_second_reference_integral_comparison_integral_mono_on_integral_eq_set_integral_ioc_rev_eq_empty_endpoint_lt
    {a b x : ℝ} (hab : a ≤ b) (hbx : b < x) : a < x := by
  exact lt_of_le_of_lt hab hbx

/-- LEAF Step 2: rewrite the strict inequality `a < x` as the negative difference
`a - x < 0`. -/
theorem LEAF_f8732_principal_upper_window_second_reference_integral_comparison_integral_mono_on_integral_eq_set_integral_ioc_rev_eq_empty_sub_neg
    {a x : ℝ} (hax : a < x) : a - x < 0 := by
  exact sub_neg.mpr hax

/-- LEAF Step 3: a set with no members is equal to the empty set. -/
theorem LEAF_f8732_principal_upper_window_second_reference_integral_comparison_integral_mono_on_integral_eq_set_integral_ioc_rev_eq_empty_eq_empty_of_forall_not_mem
    {s : Set ℝ} (h : ∀ x, x ∉ s) : s = ∅ := by
  exact Set.eq_empty_of_forall_notMem h

/-- The reversed half-open interval is empty: endpoint transitivity and subtraction make
membership contradictory, and the empty-set criterion turns the absence of members into the
required set identity. -/
theorem LEAF_f8732_principal_upper_window_second_reference_integral_comparison_integral_mono_on_integral_eq_set_integral_ioc_rev_eq_empty_split
    {a b : ℝ} (hab : a ≤ b) : Set.Ioc b a = ∅ := by
  refine LEAF_f8732_principal_upper_window_second_reference_integral_comparison_integral_mono_on_integral_eq_set_integral_ioc_rev_eq_empty_eq_empty_of_forall_not_mem ?_
  intro x hx
  have hax : a < x :=
    LEAF_f8732_principal_upper_window_second_reference_integral_comparison_integral_mono_on_integral_eq_set_integral_ioc_rev_eq_empty_endpoint_lt hab hx.1
  have hneg : a - x < 0 :=
    LEAF_f8732_principal_upper_window_second_reference_integral_comparison_integral_mono_on_integral_eq_set_integral_ioc_rev_eq_empty_sub_neg hax
  have hxa : x ≤ a := hx.2
  linarith

end LeanLab.BHP1997.DecompF8732
