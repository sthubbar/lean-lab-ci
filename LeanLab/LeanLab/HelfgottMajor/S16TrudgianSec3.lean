import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# The algebra of Trudgian's Lemma 2 and display 4.11, ROUTE BURST S16, unit onesided

Source: Trudgian, Math. Comp. 84, 2015, 1439 to 1450, section 3, proof of Lemma 2, journal page
1443, displays 3.2, 3.3, 3.7, 3.8 and the choice `σ1 = 1/2 + √2 (η + 1/2)`; section 4.1, journal
page 1447, the passage from the coefficient `r (1/2 + η)(1/2 - p) / (π (1 + η - p) log r)` to
display 4.11. Trudgian's Theorem 1 is the two sided count that book footnote 5 of Helfgott,
The ternary Goldbach problem, Part I page 86, halves for display 3.95.

Each lemma is one printed step, PROVED. They are the elementary inequalities behind
Backlund's trick; they do not touch the gap in the parameter constraints that Bennett, Martin,
O'Bryant and Rechnitzer report, and the lab count rests on their Corollary 1.2, not on this proof.

AI wrote this Lean code. Binary Goldbach is open.
-/

namespace LeanLab.HelfgottMajor.S16TrudgianSec3

/-- Trudgian 2015, proof of Lemma 2, the line before display 3.7: for a zero at `a` to the left
of `1 + η` whose pair `a'` satisfies display 3.2, `a' ≥ 1 - a`, the product of the distances to
`1 + η` is at most `(1 + η - a)(η + a)`. Here `a' ≤ 1 + η` holds since `a' ≤ 1/2`. Proved. -/
theorem pair_product_le {η a a' : ℝ} (ha : a ≤ 1 + η) (hpair : 1 - a ≤ a') (ha' : a' ≤ 1 + η) :
    |1 + η - a| * |1 + η - a'| ≤ (1 + η - a) * (η + a) := by
  rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]
  exact mul_le_mul_of_nonneg_left (by linarith) (by linarith)

/-- Trudgian 2015, display 3.7: `(1 + η - a)(η + a) ≤ (1/2 + η)^2`. The paper states it for
`a` in `[1/2, 1 + η]`, where the left side is decreasing; it holds for every real `a`, with
equality at `a = 1/2`. Proved. -/
theorem display_3_7 (η a : ℝ) : (1 + η - a) * (η + a) ≤ (1 / 2 + η) ^ 2 := by
  nlinarith [sq_nonneg (a - 1 / 2)]

/-- Trudgian 2015, display 3.8: for a zero at `a` to the right of `1 + η`, `a ≤ σ1`, the bound
`(a - 1 - η)(η + a)` is increasing in `a` and so at most `σ1^2 - σ1 - η (1 + η)`. Only
`1/2 ≤ a ≤ σ1` is used. Proved. -/
theorem display_3_8 {η a σ1 : ℝ} (ha : 1 / 2 ≤ a) (haσ : a ≤ σ1) :
    (a - 1 - η) * (η + a) ≤ σ1 ^ 2 - σ1 - η * (1 + η) := by
  nlinarith [mul_nonneg (sub_nonneg.mpr haσ) (by linarith : (0 : ℝ) ≤ σ1 + a - 1)]

/-- Trudgian 2015, the sentence after display 3.8: the bounds of displays 3.7 and 3.8 are equal
when `σ1 = 1/2 + √2 (η + 1/2)`. Proved. -/
theorem sigma1_balance (η : ℝ) :
    (1 / 2 + Real.sqrt 2 * (η + 1 / 2)) ^ 2 - (1 / 2 + Real.sqrt 2 * (η + 1 / 2)) - η * (1 + η) =
      (1 / 2 + η) ^ 2 := by
  have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  linear_combination (1 / 2 + η) ^ 2 * h2

/-- Trudgian 2015, displays 3.7 and 3.8 together with the choice of `σ1`: for every zero at `a`
in `[1/2, σ1]`, `σ1 = 1/2 + √2 (η + 1/2)`, both printed bounds are at most `(1/2 + η)^2`, the
quantity that enters display 3.3. Proved. -/
theorem both_le_half_add_sq {η a : ℝ} (ha : 1 / 2 ≤ a)
    (haσ : a ≤ 1 / 2 + Real.sqrt 2 * (η + 1 / 2)) :
    (1 + η - a) * (η + a) ≤ (1 / 2 + η) ^ 2 ∧ (a - 1 - η) * (η + a) ≤ (1 / 2 + η) ^ 2 := by
  refine ⟨display_3_7 η a, ?_⟩
  rw [← sigma1_balance η]
  exact display_3_8 ha haσ

/-- Trudgian 2015, section 4.1, from the coefficient of `log kT` after the altered convexity
bound to display 4.11: at `r = (1 + η - p)/(1/2 + η)` the coefficient
`r (1/2 + η)(1/2 - p) / (π (1 + η - p) log r)` equals `(1/2 - p) / (π log r)`. Proved. -/
theorem coefficient_4_11 {η p : ℝ} (hη : 0 < 1 / 2 + η) (hp : 0 < 1 + η - p) :
    (1 + η - p) / (1 / 2 + η) * (1 / 2 + η) * (1 / 2 - p) /
        (Real.pi * (1 + η - p) * Real.log ((1 + η - p) / (1 / 2 + η))) =
      (1 / 2 - p) / (Real.pi * Real.log ((1 + η - p) / (1 / 2 + η))) := by
  rw [div_mul_cancel₀ _ hη.ne']
  rw [mul_assoc Real.pi, mul_comm (1 + η - p) (Real.log _), ← mul_assoc Real.pi, mul_comm (1 + η - p),
    mul_div_mul_right _ _ hp.ne']

end LeanLab.HelfgottMajor.S16TrudgianSec3

#print axioms LeanLab.HelfgottMajor.S16TrudgianSec3.pair_product_le
#print axioms LeanLab.HelfgottMajor.S16TrudgianSec3.display_3_7
#print axioms LeanLab.HelfgottMajor.S16TrudgianSec3.display_3_8
#print axioms LeanLab.HelfgottMajor.S16TrudgianSec3.sigma1_balance
#print axioms LeanLab.HelfgottMajor.S16TrudgianSec3.both_le_half_add_sq
#print axioms LeanLab.HelfgottMajor.S16TrudgianSec3.coefficient_4_11
