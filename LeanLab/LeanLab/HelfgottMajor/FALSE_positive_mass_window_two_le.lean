import LeanLab.HelfgottMajor.SPLIT_positive_mass_norm_sum_integral

/-!
Refutation of the leaf `positive_mass_window_two_le` of
`LeanLab.HelfgottMajor.SPLIT_positive_mass_norm_sum_integral`.

At modulus one, the trivial character, shift zero and height two, the right hand side
is one half of the strictly negative mean weight integral, while the left hand side is
a nonnegative sum of norms. The checked negation is
`LeanLab.HelfgottMajor.MeanWeightObstructions683.positive_mass_window_two_le_false`.
-/

namespace LeanLab.HelfgottMajor.Decomp431a

/-- The negation of `positive_mass_window_two_le`. -/
theorem not_positive_mass_window_two_le :
    ¬ (type_of% @positive_mass_window_two_le) := by
  exact LeanLab.HelfgottMajor.MeanWeightObstructions683.positive_mass_window_two_le_false

end LeanLab.HelfgottMajor.Decomp431a
