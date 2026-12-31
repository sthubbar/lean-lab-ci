import LeanLab.RieselVaughan1983.S143SplitLemma3

/-!
Split of the lower bound leaf `a4_lower_214`.
The numerical lower bound on A4 is assembled from one-sided estimates of Euler's
constant, the first Stieltjes constant, log 2 squared over 4, the constant A3
and the prime sum A2.
-/

namespace LeanLab.RieselVaughan1983.S143SplitLemma3
open Real MeasureTheory
open LeanLab.RieselVaughan1983.Lemma2 LeanLab.RieselVaughan1983.Lemma3
noncomputable section

/-- LEAF: lower bound on Euler's constant to control its sign. -/
theorem leaf_gamma_lower : (5772156 / 10000000 : ℝ) < eulerMascheroniConstant := by
  sorry

/-- LEAF: upper bound on Euler's constant used through the negative square term. -/
theorem leaf_gamma_upper : eulerMascheroniConstant < (5772157 / 10000000 : ℝ) := by
  sorry

/-- LEAF: upper bound on the first Stieltjes constant used in the term minus four times it. -/
theorem leaf_stieltjes1_upper : stieltjes1 < (-7281584 / 100000000 : ℝ) := by
  sorry

/-- LEAF: lower bound on log 2 squared over 4 as the constant term. -/
theorem leaf_log2_quarter_sq_lower :
    (12011325 / 100000000 : ℝ) < Real.log 2 ^ 2 / 4 := by
  sorry

/-- LEAF: lower bound on A3 to bound A3 squared over 4 from below. -/
theorem leaf_A3_lower : (602347628 / 100000000 : ℝ) ≤ A3 := by
  sorry

/-- LEAF: upper bound on the prime sum A2 subtracted in A4. -/
theorem leaf_A2_upper : A2 ≤ (7701514296324084 / 1000000000000000 : ℝ) := by
  sorry

/-- Lower bound A4 > 1.114073, assembled from the one-sided numeric estimates above. -/
theorem a4_lower_214_split : (1114073 / 1000000 : ℝ) < A4 := by
  have hA4 : A4 = A3 ^ 2 / 4 - 2 * eulerMascheroniConstant ^ 2 -
      4 * stieltjes1 + Real.log 2 ^ 2 / 4 - A2 := rfl
  have hgl := leaf_gamma_lower
  have hgu := leaf_gamma_upper
  have hg1 := leaf_stieltjes1_upper
  have hlog := leaf_log2_quarter_sq_lower
  have hA3l := leaf_A3_lower
  have hA2u := leaf_A2_upper
  have hA3sq : (602347628 / 100000000 : ℝ) ^ 2 / 4 ≤ A3 ^ 2 / 4 := by
    have hpos : (0 : ℝ) < (602347628 / 100000000 : ℝ) := by norm_num
    have hsq : (602347628 / 100000000 : ℝ) ^ 2 ≤ A3 ^ 2 := by
      nlinarith [hA3l, hpos]
    linarith
  have hgsq : eulerMascheroniConstant ^ 2 < (5772157 / 10000000 : ℝ) ^ 2 := by
    have hmul : (5772157 / 10000000 : ℝ) ^ 2 - eulerMascheroniConstant ^ 2 =
        ((5772157 / 10000000 : ℝ) - eulerMascheroniConstant) *
          ((5772157 / 10000000 : ℝ) + eulerMascheroniConstant) := by ring
    have hsum : 0 < (5772157 / 10000000 : ℝ) + eulerMascheroniConstant := by
      linarith
    nlinarith [hmul, mul_pos (sub_pos.mpr hgu) hsum]
  rw [hA4]
  nlinarith [hA3sq, hgsq, hg1, hlog, hA2u]
