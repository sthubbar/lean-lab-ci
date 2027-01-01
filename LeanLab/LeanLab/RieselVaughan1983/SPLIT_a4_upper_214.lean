import LeanLab.RieselVaughan1983.S143SplitLemma3

/-!
Split of the upper bound leaf `a4_upper_214`.
The numerical upper bound on A4 is assembled from one-sided estimates of Euler's
constant, the first Stieltjes constant, log 2 squared over 4, the constant A3
and the prime sum A2.
-/

namespace LeanLab.RieselVaughan1983.S143SplitLemma3
open Real MeasureTheory
open LeanLab.RieselVaughan1983.Lemma2 LeanLab.RieselVaughan1983.Lemma3
noncomputable section

/-- LEAF: lower bound on Euler's constant used in the negative square term. -/
theorem leaf_gamma_lower : (5772156 / 10000000 : ℝ) < eulerMascheroniConstant := by
  sorry

/-- LEAF: upper bound on Euler's constant used through the square of A3. -/
theorem leaf_gamma_upper : eulerMascheroniConstant < (5772157 / 10000000 : ℝ) := by
  sorry

/-- LEAF: lower bound on the first Stieltjes constant used in the term minus four times it. -/
theorem leaf_stieltjes1_lower : (-7281586 / 100000000 : ℝ) < stieltjes1 := by
  sorry

/-- LEAF: upper bound on log 2 squared over 4 as the constant term. -/
theorem leaf_log2_quarter_sq_upper :
    Real.log 2 ^ 2 / 4 < (1201133 / 10000000 : ℝ) := by
  sorry

/-- LEAF: lower bound on A3 to keep its square argument positive. -/
theorem leaf_A3_lower : (60234762 / 10000000 : ℝ) < A3 := by
  sorry

/-- LEAF: upper bound on A3 used to bound A3 squared over 4. -/
theorem leaf_A3_upper : A3 < (60234763 / 10000000 : ℝ) := by
  sorry

/-- LEAF: lower bound on the prime sum A2 subtracted in A4. -/
theorem leaf_A2_lower : (77015141 / 10000000 : ℝ) < A2 := by
  sorry

/-- CONDITIONAL ON the seven LEAF estimates above: upper bound A4 < 1.114074, assembled from the one-sided numeric estimates. -/
theorem a4_upper_214_split : A4 < (1114074 / 1000000 : ℝ) := by
  have hA4 : A4 = A3 ^ 2 / 4 - 2 * eulerMascheroniConstant ^ 2 -
      4 * stieltjes1 + Real.log 2 ^ 2 / 4 - A2 := rfl
  have hgl := leaf_gamma_lower
  have hgu := leaf_gamma_upper
  have hg1 := leaf_stieltjes1_lower
  have hlog := leaf_log2_quarter_sq_upper
  have hA3l := leaf_A3_lower
  have hA3u := leaf_A3_upper
  have hA2l := leaf_A2_lower
  have hA3sq : A3 ^ 2 / 4 < (60234763 / 10000000 : ℝ) ^ 2 / 4 := by
    have hmul : (60234763 / 10000000 : ℝ) ^ 2 - A3 ^ 2 =
        ((60234763 / 10000000 : ℝ) - A3) * ((60234763 / 10000000 : ℝ) + A3) := by ring
    nlinarith [hmul, mul_pos (sub_pos.mpr hA3u) (by linarith : 0 < (60234763 / 10000000 : ℝ) + A3)]
  have hgsq : (5772156 / 10000000 : ℝ) ^ 2 < eulerMascheroniConstant ^ 2 := by
    have hmul : eulerMascheroniConstant ^ 2 - (5772156 / 10000000 : ℝ) ^ 2 =
        (eulerMascheroniConstant - 5772156 / 10000000) * (eulerMascheroniConstant + 5772156 / 10000000) := by ring
    nlinarith [hmul, mul_pos (sub_pos.mpr hgl) (by linarith : 0 < eulerMascheroniConstant + (5772156 / 10000000 : ℝ))]
  rw [hA4]
  nlinarith [hA3sq, hgsq, hg1, hlog, hA2l]
