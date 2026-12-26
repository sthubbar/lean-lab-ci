import LeanLab.BHP1997.SPLIT_LEAF_prefix_filter_bound
import LeanLab.BHP1997.UpperMiddlePrefixAudit
import LeanLab.BHP1997.DecompC165a
import LeanLab.BHP1997.DecompC165b

namespace LeanLab.BHP1997.DecompC165d

/-- The finite cancellation witness at the common middle endpoint refutes the upper-middle
prefix comparison: its prefix norm is one while its full-sum norm is zero. -/
theorem not_LEAF_prefix_filter_mid_upper :
    ¬ (type_of% @LEAF_prefix_filter_mid_upper) := by
  intro h
  exact (upper_middle_prefix_leaves_refutation
    LeanLab.BHP1997.DecompC165b.section3_mean_values
    LeanLab.BHP1997.DecompC165a.lemma9).2.1 h

end LeanLab.BHP1997.DecompC165d
