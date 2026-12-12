/-
Split of Theorem 2 for FREE-nv-13 task8321.

The assembly isolates the exponential sum estimate and the upper and lower
normalized derivative estimates used on the final page of the argument.
AI wrote this Lean code. Binary Goldbach is OPEN.
-/
import LeanLab.ExceptionalSet.State1539
import LeanLab.ExceptionalSet.Lemma9Proved1129

namespace LeanLab.ExceptionalSet.U1539

open Real MeasureTheory Filter Asymptotics Topology
open scoped FourierTransform Convolution

/-- LEAF. The exponential sum estimate for the smooth function class supplies the analytic input for the final assembly. -/
theorem leaf_karacuba_estimate_F8321 : Lemma10 := by
  exact KaracubaSplit.lemma10_proved

/-- LEAF. The upper normalized derivative estimate bounds every selected derivative from above on the test interval. -/
theorem leaf_upper_derivative_estimate_F8321 : Lemma16a := by
  exact lemma16a_of_leaves lemma15_of_leaves

/-- LEAF. The lower normalized derivative estimate bounds every selected derivative from below on the test interval. -/
theorem leaf_lower_derivative_estimate_F8321 : Lemma16b := by
  exact lemma16b_of_leaves
    (lemma14_of_leaves (lemma13_of_leaves lemma11_of_leaves lemma12_of_leaves))

/-- ASSEMBLY. The three leaf estimates give the uniform exponential sum bound. -/
theorem theorem2_F8321 : Theorem2 := by
  exact theorem2_of_leaves leaf_karacuba_estimate_F8321
    leaf_upper_derivative_estimate_F8321 leaf_lower_derivative_estimate_F8321

end LeanLab.ExceptionalSet.U1539
