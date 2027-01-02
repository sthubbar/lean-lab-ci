/-
FALSE witness for `leaf_upper_mean_square_of_distribution` of
`LeanLab.BHP1997.SPLIT_upper_short_coefficient`.

The leaf asserts that for every coefficient family `b1`, the divisor bound at exponent `B`
together with the short-interval character distribution clause at the short-weight density
`omega (1 / c4) / c4 + upperDeletedIntegral omega eps` implies the short-interval
mean-square clause at the same density for the same `b1`.

The leaf is refuted at its own sealed inputs: from the Buchstab profile there is a positive
local density `D` and a divisor-bounded coefficient family with the distribution clause at
the exact density; the oscillating-block perturbation
`Task882.short_distribution_transfer_fails_of_existing_family` turns any such family into a
second divisor-bounded family with the same distribution clause while the base and the
perturbed family cannot both satisfy the mean-square clause.

The negation is stated at the exact sealed type.  The cited inputs are supplied by
`DecompC165b.section3_mean_values` for `Thm4.Theorem4Paper` and `DecompC165a.lemma9` for
`MeanValue132.Lemma9`; the Buchstab model is `Task308.buchstab_model_exists`.  No `sorry`,
`axiom` or new definition is introduced.
AI wrote the Lean code. Goldbach is open.
-/
import LeanLab.BHP1997.SPLIT_upper_short_coefficient
import LeanLab.BHP1997.RefuteUpperBoundedTransferTask895
import LeanLab.BHP1997.DecompC165b
import LeanLab.BHP1997.DecompC165a
import LeanLab.BHP1997.Decomp308a

namespace LeanLab.BHP1997.DecompC165d
open Classical Complex Decomp132 DecompC165b

/-- Kernel-checked negation of the sealed leaf `leaf_upper_mean_square_of_distribution`. -/
theorem not_leaf_upper_mean_square_of_distribution :
    ¬ (type_of% @leaf_upper_mean_square_of_distribution) := by
  intro h
  obtain ⟨ω, hω, hz⟩ := LeanLab.BHP1997.Task308.buchstab_model_exists
  have h4 : Thm4.Theorem4Paper := LeanLab.BHP1997.DecompC165b.section3_mean_values
  have h9 : MeanValue132.Lemma9 := LeanLab.BHP1997.DecompC165a.lemma9
  have hε : (0 : ℝ) < 1 / 10 ^ 8 := by norm_num
  have hε8 : (1 / 10 ^ 8 : ℝ) ≤ 1 / 10 ^ 8 := le_rfl
  have hB : (0 : ℝ) ≤ 0 := le_rfl
  exact leaf_upper_mean_square_of_distribution_false_task895 h4 h9 hω hz hB hε hε8
    (h h4 h9 hω hz hε hε8)

end LeanLab.BHP1997.DecompC165d
