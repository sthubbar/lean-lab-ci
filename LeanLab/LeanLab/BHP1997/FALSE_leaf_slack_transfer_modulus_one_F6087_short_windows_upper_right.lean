/-
FALSE. leaf_slack_transfer_modulus_one_F6087_short_windows_upper_right is refuted by the
modulus-one spike counterexample at epsilon = 9/20 with normalized shift multiplier 1.

The statement of the leaf is not changed and this file does not use the leaf's proof.
AI wrote the Lean code. Binary Goldbach is open.
-/
import LeanLab.BHP1997.SPLIT_leaf_slack_transfer_modulus_one_F6087_short_windows_upper
import LeanLab.BHP1997.RefuteUpperSlackShiftBandsTask895

namespace LeanLab.BHP1997.DecompC165d

/-- The spike counterexample at `ε = 9/20` and shift multiplier `1` refutes the right leaf. -/
theorem not_leaf_slack_transfer_modulus_one_F6087_short_windows_upper_right :
    ¬ (type_of% @leaf_slack_transfer_modulus_one_F6087_short_windows_upper_right) :=
  slack_transfer_modulus_one_bands_false_task895.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

end LeanLab.BHP1997.DecompC165d
