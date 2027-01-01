import LeanLab.BHP1997.SPLIT_leaf_slack_transfer_modulus_one_F6087_short_windows_middle
import LeanLab.BHP1997.RefuteUpperSlackShiftBandsTask895

namespace LeanLab.BHP1997.DecompC165d

/-- The spike counterexample at `ε = 9/20` refutes the right middle split leaf. -/
theorem not_leaf_slack_transfer_modulus_one_F6087_short_windows_middle_right :
    ¬ (type_of% @leaf_slack_transfer_modulus_one_F6087_short_windows_middle_right) :=
  slack_transfer_modulus_one_bands_false_task895.2.2.2.2.2.2.1

end LeanLab.BHP1997.DecompC165d
