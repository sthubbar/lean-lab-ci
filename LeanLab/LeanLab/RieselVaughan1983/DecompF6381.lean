import LeanLab.RieselVaughan1983.Decomp93
import LeanLab.RieselVaughan1983.Lemma4From393

/-! Split of the weighted lower leaf `Decomp93.weighted_lower`.
Riesel and Vaughan 1983, Ark. Mat. 21, page 53 Lemma 4 and page 54,
with the constant brackets of page 47 equations 2.20 to 2.22.
The assembly below has no sorry; it uses the leaves via `lemma4_of`.
AI wrote the Lean code. Binary Goldbach is OPEN.
-/

namespace LeanLab.RieselVaughan1983.DecompF6381
open Real
open LeanLab.RieselVaughan1983.Decomp93
open LeanLab.RieselVaughan1983.Lemma4From393
noncomputable section

/-- LEAF: the instance of Lemma 4 at lambda = 3/2 for x at least exp 24,
the page 53 equation 3.14 bound applied to sqrt(2/3*x).
This is the main analytic input, strictly easier than the target because it
is one application of `lemma4_of` with fixed parameters. -/
theorem lemma4_instance (x : ℝ) (hx : exp 24 ≤ x) :
    |8 * Ctw * Lemma3.S2 (sqrt (2 / 3 * x)) - log x ^ 2 - A6 (3 / 2) * log x - A7 (3 / 2)| <
      A8 (3 / 2) * x ^ (-(1 / 6 : ℝ)) + A9 (3 / 2) * x ^ (-(1 / 2 : ℝ)) := by
  sorry

/-- LEAF: page 47 equation 2.20, the lower bracket 8463433/1000000 ≤ A6 at lambda = 3/2.
Only the lower side is used. Strictly easier than the target: a numeric inequality
about the constant A6(3/2). -/
theorem leaf_A6_lower : (8463433 / 1000000 : ℝ) ≤ A6 (3 / 2) := by
  sorry

/-- LEAF: page 47 equation 2.21, the lower bracket -(9260623/1000000) ≤ A7 at lambda = 3/2.
Only the lower side is used. Strictly easier than the target: a numeric inequality
about the constant A7(3/2). -/
theorem leaf_A7_lower : -(9260623 / 1000000 : ℝ) ≤ A7 (3 / 2) := by
  sorry

/-- LEAF: page 47 equation 2.22, the upper bracket A8(3/2) ≤ 9310077/1000.
Only the upper side is used. Strictly easier than the target: a numeric inequality
about the constant A8(3/2). -/
theorem leaf_A8_upper : A8 (3 / 2) ≤ (9310077 / 1000 : ℝ) := by
  sorry

/-- LEAF: page 47 equation 2.22, the upper bracket A9(3/2) ≤ 2950889/100000.
Only the upper side is used. Strictly easier than the target: a numeric inequality
about the constant A9(3/2). -/
theorem leaf_A9_upper : A9 (3 / 2) ≤ (2950889 / 100000 : ℝ) := by
  sorry

/-- Assembly of `Decomp93.weighted_lower`, page 54, from the five leaves above.
The statement is copied character for character from `Decomp93.weighted_lower`.
No sorry in this proof. -/
theorem weighted_lower_F6381 (x : ℝ) (hx : exp 24 ≤ x) :
    lowerPolynomial x < 8 * Ctw * Lemma3.S2 (sqrt (2 / 3 * x)) := by
  have hx0 : 0 < x := lt_of_lt_of_le (exp_pos _) hx
  have hx25 : (25 : ℝ) ≤ x := by linarith [add_one_le_exp (24 : ℝ)]
  have hl : 0 ≤ log x := log_nonneg (by linarith)
  have h := (abs_lt.mp (lemma4_instance x hx)).1
  have h6x := mul_le_mul_of_nonneg_right leaf_A6_lower hl
  have h8x := mul_le_mul_of_nonneg_right leaf_A8_upper (rpow_nonneg hx0.le (-(1 / 6 : ℝ)))
  have h9x := mul_le_mul_of_nonneg_right leaf_A9_upper (rpow_nonneg hx0.le (-(1 / 2 : ℝ)))
  have h7neg : -A7 (3 / 2) ≤ 9260623 / 1000000 := by linarith [leaf_A7_lower]
  unfold lowerPolynomial
  linarith

end
end LeanLab.RieselVaughan1983.DecompF6381

#print axioms LeanLab.RieselVaughan1983.DecompF6381.weighted_lower_F6381
