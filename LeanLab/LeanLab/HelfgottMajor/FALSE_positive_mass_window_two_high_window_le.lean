import LeanLab.HelfgottMajor.SPLIT_positive_mass_window_two_le

/-!
Refutation of `positive_mass_window_two_high_window_le` at modulus one, the trivial
character, zero shift and height two. The signed mean weight integral is negative,
while the zero sum is nonnegative.
-/

namespace LeanLab.HelfgottMajor.Decomp431a

/-- The negation of `positive_mass_window_two_high_window_le`. -/
theorem not_positive_mass_window_two_high_window_le :
    ¬ (type_of% @positive_mass_window_two_high_window_le) := by
  exact LeanLab.HelfgottMajor.MeanWeightObstructions683.positive_mass_window_two_high_window_le_false

end LeanLab.HelfgottMajor.Decomp431a
