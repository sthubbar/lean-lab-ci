/-
Kernel-checked refutation of the open leaf `upper_self_scaled_mean_square_of_distribution`
in `LeanLab.BHP1997.SPLIT_upper_self_scaled_conditions`.

The leaf claims that every coefficient family `b1` satisfying the exponent-2 divisor bound
and `Task308.ShortDistribution` at the self-scaled density
`omega (1/c4)/c4 + upperDeletedIntegral omega eps` satisfies `Task308.ShortMeanSquare` at the
same density. The parameters `omega`, `eps` and `b1` are unconstrained beyond those two
hypotheses. Taking `omega = 0` collapses the density to `0`, and modifying the balanced
block family at `k = 0` to `0` preserves both the short-interval distribution and the failure
of the mean-square clause while satisfying the exponent-2 divisor bound at every `k`.

The negation itself is `upper_self_scaled_mean_square_of_distribution_false` from
`Refute_upper_self_scaled_mean_square_210.lean`, which carries the full counterexample
development `BlockRefute210` and its kernel check. This file names the negation at the exact
statement of the leaf. No new definition, structure, class, instance or axiom is introduced.
AI wrote the Lean code. Goldbach is open.
-/
import LeanLab.BHP1997.SPLIT_upper_self_scaled_conditions
import LeanLab.BHP1997.Refute_upper_self_scaled_mean_square_210

namespace LeanLab.BHP1997.Upper312Route

/-- Kernel-checked negation of `upper_self_scaled_mean_square_of_distribution`, at the exact
sealed statement. -/
theorem not_upper_self_scaled_mean_square_of_distribution :
    ¬ (type_of% @upper_self_scaled_mean_square_of_distribution) :=
  upper_self_scaled_mean_square_of_distribution_false

end LeanLab.BHP1997.Upper312Route
