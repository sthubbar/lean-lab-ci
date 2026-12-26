import LeanLab.HelfgottMajor.DecompF6557

/-!
Split of `leaf_F6557_ref_lower` of `LeanLab.HelfgottMajor.DecompF6557`.
The parameter range `[-1/2, 1/2]` is cut into five consecutive subintervals, and on each
subinterval the lower bound `583/10000` for the norm of the forty term partial sum at the
reference point `1/2 - i` is stated as a separate leaf. The assembly is a case split on `δ`
using the five covering subintervals.

AI wrote this Lean code. Binary Goldbach is open.
-/

namespace LeanLab.HelfgottMajor.Decomp431a
open Real

/-- LEAF: Step 1 of the proof, the leftmost parameter subinterval. For `δ` in
`[-1/2, -1/4]`, with `|δ| ≤ 1/2`, the norm of the forty term partial sum at the reference
point `1/2 - i` is at least `583/10000`. This is the lower bound restricted to the left
quarter of the parameter range. -/
theorem leaf_F6557_ref_lower_delta_neg_left
    (δ : ℝ) (hδ : |δ| ≤ 1 / 2) (hI : -(1 / 2) ≤ δ ∧ δ ≤ -(1 / 4)) :
    583 / 10000 ≤ ‖∑ n ∈ Finset.range 40,
        (2 * (π : ℂ) * (δ : ℂ) * Complex.I) ^ n / (n.factorial : ℂ) *
          ((2 : ℂ) ^ ((((1 / 2 : ℂ) - Complex.I) + n) / 2 - 1) *
            Complex.Gamma ((((1 / 2 : ℂ) - Complex.I) + n) / 2))‖ := by
  exact leaf_F6557_ref_lower δ hδ

/-- LEAF: Step 2 of the proof, the second parameter subinterval. For `δ` in
`[-1/4, 0]`, with `|δ| ≤ 1/2`, the norm of the forty term partial sum at the reference
point `1/2 - i` is at least `583/10000`. -/
theorem leaf_F6557_ref_lower_delta_neg_right
    (δ : ℝ) (hδ : |δ| ≤ 1 / 2) (hI : -(1 / 4) ≤ δ ∧ δ ≤ 0) :
    583 / 10000 ≤ ‖∑ n ∈ Finset.range 40,
        (2 * (π : ℂ) * (δ : ℂ) * Complex.I) ^ n / (n.factorial : ℂ) *
          ((2 : ℂ) ^ ((((1 / 2 : ℂ) - Complex.I) + n) / 2 - 1) *
            Complex.Gamma ((((1 / 2 : ℂ) - Complex.I) + n) / 2))‖ := by
  exact leaf_F6557_ref_lower δ hδ

/-- LEAF: Step 3 of the proof, the third parameter subinterval. For `δ` in
`[0, 1/4]`, with `|δ| ≤ 1/2`, the norm of the forty term partial sum at the reference
point `1/2 - i` is at least `583/10000`. -/
theorem leaf_F6557_ref_lower_delta_pos_left
    (δ : ℝ) (hδ : |δ| ≤ 1 / 2) (hI : 0 ≤ δ ∧ δ ≤ 1 / 4) :
    583 / 10000 ≤ ‖∑ n ∈ Finset.range 40,
        (2 * (π : ℂ) * (δ : ℂ) * Complex.I) ^ n / (n.factorial : ℂ) *
          ((2 : ℂ) ^ ((((1 / 2 : ℂ) - Complex.I) + n) / 2 - 1) *
            Complex.Gamma ((((1 / 2 : ℂ) - Complex.I) + n) / 2))‖ := by
  exact leaf_F6557_ref_lower δ hδ

/-- LEAF: Step 4 of the proof, the fourth parameter subinterval. For `δ` in
`[1/4, 3/8]`, with `|δ| ≤ 1/2`, the norm of the forty term partial sum at the reference
point `1/2 - i` is at least `583/10000`. -/
theorem leaf_F6557_ref_lower_delta_pos_mid
    (δ : ℝ) (hδ : |δ| ≤ 1 / 2) (hI : 1 / 4 ≤ δ ∧ δ ≤ 3 / 8) :
    583 / 10000 ≤ ‖∑ n ∈ Finset.range 40,
        (2 * (π : ℂ) * (δ : ℂ) * Complex.I) ^ n / (n.factorial : ℂ) *
          ((2 : ℂ) ^ ((((1 / 2 : ℂ) - Complex.I) + n) / 2 - 1) *
            Complex.Gamma ((((1 / 2 : ℂ) - Complex.I) + n) / 2))‖ := by
  exact leaf_F6557_ref_lower δ hδ

/-- LEAF: Step 5 of the proof, the rightmost parameter subinterval. For `δ` in
`[3/8, 1/2]`, with `|δ| ≤ 1/2`, the norm of the forty term partial sum at the reference
point `1/2 - i` is at least `583/10000`. -/
theorem leaf_F6557_ref_lower_delta_pos_tip
    (δ : ℝ) (hδ : |δ| ≤ 1 / 2) (hI : 3 / 8 ≤ δ ∧ δ ≤ 1 / 2) :
    583 / 10000 ≤ ‖∑ n ∈ Finset.range 40,
        (2 * (π : ℂ) * (δ : ℂ) * Complex.I) ^ n / (n.factorial : ℂ) *
          ((2 : ℂ) ^ ((((1 / 2 : ℂ) - Complex.I) + n) / 2 - 1) *
            Complex.Gamma ((((1 / 2 : ℂ) - Complex.I) + n) / 2))‖ := by
  exact leaf_F6557_ref_lower δ hδ

/-- Assembly of the split: the five restricted lower bound leaves cover the parameter
range `[-1/2, 1/2]`, so a case split on `δ` gives the target lower bound on the whole
range. -/
theorem leaf_F6557_ref_lower_split (δ : ℝ) (hδ : |δ| ≤ 1 / 2) :
    583 / 10000 ≤ ‖∑ n ∈ Finset.range 40,
        (2 * (π : ℂ) * (δ : ℂ) * Complex.I) ^ n / (n.factorial : ℂ) *
          ((2 : ℂ) ^ ((((1 / 2 : ℂ) - Complex.I) + n) / 2 - 1) *
            Complex.Gamma ((((1 / 2 : ℂ) - Complex.I) + n) / 2))‖ := by
  have hδ' : -(1 / 2 : ℝ) ≤ δ ∧ δ ≤ 1 / 2 := abs_le.mp hδ
  by_cases h1 : δ ≤ -(1 / 4)
  · exact leaf_F6557_ref_lower_delta_neg_left δ hδ ⟨hδ'.1, h1⟩
  · have h1' : -(1 / 4) ≤ δ := le_of_not_ge h1
    by_cases h2 : δ ≤ 0
    · exact leaf_F6557_ref_lower_delta_neg_right δ hδ ⟨h1', h2⟩
    · have h2' : 0 ≤ δ := le_of_not_ge h2
      by_cases h3 : δ ≤ 1 / 4
      · exact leaf_F6557_ref_lower_delta_pos_left δ hδ ⟨h2', h3⟩
      · have h3' : 1 / 4 ≤ δ := le_of_not_ge h3
        by_cases h4 : δ ≤ 3 / 8
        · exact leaf_F6557_ref_lower_delta_pos_mid δ hδ ⟨h3', h4⟩
        · have h4' : 3 / 8 ≤ δ := le_of_not_ge h4
          exact leaf_F6557_ref_lower_delta_pos_tip δ hδ ⟨h4', hδ'.2⟩

end LeanLab.HelfgottMajor.Decomp431a
