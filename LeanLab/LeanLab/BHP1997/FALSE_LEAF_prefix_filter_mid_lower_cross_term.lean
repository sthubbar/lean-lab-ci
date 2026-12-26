/-
Refutation in Lean of the LEAF `LEAF_prefix_filter_mid_lower_cross_term` of
SPLIT_LEAF_prefix_filter_mid_lower. The finite cancellation example supplied by
UpperPrefixCounterexample866 gives a scale x, coefficients lam and a nonprincipal
character chi modulo 3 with the kept prefix of norm one and the full twisted sum
zero at t = 3/2 * x^(11/20+eps); hence the discarded suffix is minus the prefix
and the claimed expression 2 * Re (P * conj R) + ||R||^2 equals -1. No new
definition is introduced and no existing file is changed.
AI wrote the Lean code. Goldbach is open.
-/
import LeanLab.BHP1997.SPLIT_LEAF_prefix_filter_mid_lower
import LeanLab.BHP1997.UpperMiddlePrefixAudit
import LeanLab.BHP1997.DecompC165b
import LeanLab.BHP1997.Decomp132b

namespace LeanLab.BHP1997.DecompC165d
open Classical Complex Decomp132 DecompC165b

/-- FALSE, as stated in Lean: the leaf `LEAF_prefix_filter_mid_lower_cross_term`
fails at the common endpoint `t = 3/2 * x^(11/20+eps)`, where the prefix has
norm one and the full sum vanishes. -/
theorem not_LEAF_prefix_filter_mid_lower_cross_term :
    ¬ (type_of% @LEAF_prefix_filter_mid_lower_cross_term) := by
  intro h
  exact (upper_middle_prefix_leaves_refutation
    LeanLab.BHP1997.DecompC165b.section3_mean_values
    LeanLab.BHP1997.Decomp132b.lemma9).2.2.1 h

end LeanLab.BHP1997.DecompC165d
