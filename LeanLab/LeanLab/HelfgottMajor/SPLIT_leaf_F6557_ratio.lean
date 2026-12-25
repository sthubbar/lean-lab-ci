import LeanLab.HelfgottMajor.DecompF6557

/-!
Split of `leaf_F6557_ratio` of `LeanLab.HelfgottMajor.DecompF6557`.
The ordinate window stays the same; the parameter `δ` range `[-1/2, 1/2]` is cut into five
consecutive subintervals. On each subinterval the ratio of the two forty term partial sums
is bounded by a constant no larger than `24/25`, with slack on the proper subintervals and
on the left part of the range. The assembly is a case split on `δ` followed by one
monotonicity step in the right factor, whose norm is nonnegative.

AI wrote this Lean code. Binary Goldbach is open.
-/

namespace LeanLab.HelfgottMajor.Decomp431a
open Real

/-- LEAF: Step 1 of the proof, the leftmost parameter subinterval. For `δ` in
`[-1/2, -1/4]`, `|δ| ≤ 1/2`, and `t` in the window `[-11/8, -5/4]`, the norm of the forty
term partial sum at `1/2 + i t` is at most `3/5` times the norm of the partial sum at
`1/2 - i`. This is the target ratio bound restricted to a quarter of the parameter range
with a relaxed constant. -/
theorem leaf_F6557_ratio_delta_neg_left
    (δ : ℝ) (hδ : |δ| ≤ 1 / 2) (hI : -(1 / 2) ≤ δ ∧ δ ≤ -(1 / 4)) {t : ℝ}
    (hlo : -(11 / 8) ≤ t) (hhi : t ≤ -(5 / 4)) :
    ‖∑ n ∈ Finset.range 40, (2 * (π : ℂ) * (δ : ℂ) * Complex.I) ^ n / (n.factorial : ℂ) *
        ((2 : ℂ) ^ ((((1 / 2 : ℂ) + (t : ℝ) * Complex.I) + n) / 2 - 1) *
          Complex.Gamma ((((1 / 2 : ℂ) + (t : ℝ) * Complex.I) + n) / 2))‖ ≤
      3 / 5 * ‖∑ n ∈ Finset.range 40, (2 * (π : ℂ) * (δ : ℂ) * Complex.I) ^ n /
          (n.factorial : ℂ) * ((2 : ℂ) ^ ((((1 / 2 : ℂ) - Complex.I) + n) / 2 - 1) *
            Complex.Gamma ((((1 / 2 : ℂ) - Complex.I) + n) / 2))‖ := by
  sorry

/-- LEAF: Step 2 of the proof, the second parameter subinterval. For `δ` in `[-1/4, 0]`,
`|δ| ≤ 1/2`, and `t` in the window `[-11/8, -5/4]`, the norm of the partial sum at
`1/2 + i t` is at most `4/5` times the norm of the partial sum at `1/2 - i`. -/
theorem leaf_F6557_ratio_delta_neg_right
    (δ : ℝ) (hδ : |δ| ≤ 1 / 2) (hI : -(1 / 4) ≤ δ ∧ δ ≤ 0) {t : ℝ}
    (hlo : -(11 / 8) ≤ t) (hhi : t ≤ -(5 / 4)) :
    ‖∑ n ∈ Finset.range 40, (2 * (π : ℂ) * (δ : ℂ) * Complex.I) ^ n / (n.factorial : ℂ) *
        ((2 : ℂ) ^ ((((1 / 2 : ℂ) + (t : ℝ) * Complex.I) + n) / 2 - 1) *
          Complex.Gamma ((((1 / 2 : ℂ) + (t : ℝ) * Complex.I) + n) / 2))‖ ≤
      4 / 5 * ‖∑ n ∈ Finset.range 40, (2 * (π : ℂ) * (δ : ℂ) * Complex.I) ^ n /
          (n.factorial : ℂ) * ((2 : ℂ) ^ ((((1 / 2 : ℂ) - Complex.I) + n) / 2 - 1) *
            Complex.Gamma ((((1 / 2 : ℂ) - Complex.I) + n) / 2))‖ := by
  sorry

/-- LEAF: Step 3 of the proof, the third parameter subinterval. For `δ` in `[0, 1/4]`,
`|δ| ≤ 1/2`, and `t` in the window `[-11/8, -5/4]`, the norm of the partial sum at
`1/2 + i t` is at most `9/10` times the norm of the partial sum at `1/2 - i`. -/
theorem leaf_F6557_ratio_delta_pos_left
    (δ : ℝ) (hδ : |δ| ≤ 1 / 2) (hI : 0 ≤ δ ∧ δ ≤ 1 / 4) {t : ℝ}
    (hlo : -(11 / 8) ≤ t) (hhi : t ≤ -(5 / 4)) :
    ‖∑ n ∈ Finset.range 40, (2 * (π : ℂ) * (δ : ℂ) * Complex.I) ^ n / (n.factorial : ℂ) *
        ((2 : ℂ) ^ ((((1 / 2 : ℂ) + (t : ℝ) * Complex.I) + n) / 2 - 1) *
          Complex.Gamma ((((1 / 2 : ℂ) + (t : ℝ) * Complex.I) + n) / 2))‖ ≤
      9 / 10 * ‖∑ n ∈ Finset.range 40, (2 * (π : ℂ) * (δ : ℂ) * Complex.I) ^ n /
          (n.factorial : ℂ) * ((2 : ℂ) ^ ((((1 / 2 : ℂ) - Complex.I) + n) / 2 - 1) *
            Complex.Gamma ((((1 / 2 : ℂ) - Complex.I) + n) / 2))‖ := by
  sorry

/-- LEAF: Step 4 of the proof, the fourth parameter subinterval. For `δ` in `[1/4, 3/8]`,
`|δ| ≤ 1/2`, and `t` in the window `[-11/8, -5/4]`, the norm of the partial sum at
`1/2 + i t` is at most `19/20` times the norm of the partial sum at `1/2 - i`. -/
theorem leaf_F6557_ratio_delta_pos_mid
    (δ : ℝ) (hδ : |δ| ≤ 1 / 2) (hI : 1 / 4 ≤ δ ∧ δ ≤ 3 / 8) {t : ℝ}
    (hlo : -(11 / 8) ≤ t) (hhi : t ≤ -(5 / 4)) :
    ‖∑ n ∈ Finset.range 40, (2 * (π : ℂ) * (δ : ℂ) * Complex.I) ^ n / (n.factorial : ℂ) *
        ((2 : ℂ) ^ ((((1 / 2 : ℂ) + (t : ℝ) * Complex.I) + n) / 2 - 1) *
          Complex.Gamma ((((1 / 2 : ℂ) + (t : ℝ) * Complex.I) + n) / 2))‖ ≤
      19 / 20 * ‖∑ n ∈ Finset.range 40, (2 * (π : ℂ) * (δ : ℂ) * Complex.I) ^ n /
          (n.factorial : ℂ) * ((2 : ℂ) ^ ((((1 / 2 : ℂ) - Complex.I) + n) / 2 - 1) *
            Complex.Gamma ((((1 / 2 : ℂ) - Complex.I) + n) / 2))‖ := by
  sorry

/-- LEAF: Step 5 of the proof, the rightmost parameter subinterval. For `δ` in
`[3/8, 1/2]`, `|δ| ≤ 1/2`, and `t` in the window `[-11/8, -5/4]`, the norm of the partial
sum at `1/2 + i t` is at most `24/25` times the norm of the partial sum at `1/2 - i`.
This is the target ratio bound restricted to the last eighth of the parameter range. -/
theorem leaf_F6557_ratio_delta_pos_tip
    (δ : ℝ) (hδ : |δ| ≤ 1 / 2) (hI : 3 / 8 ≤ δ ∧ δ ≤ 1 / 2) {t : ℝ}
    (hlo : -(11 / 8) ≤ t) (hhi : t ≤ -(5 / 4)) :
    ‖∑ n ∈ Finset.range 40, (2 * (π : ℂ) * (δ : ℂ) * Complex.I) ^ n / (n.factorial : ℂ) *
        ((2 : ℂ) ^ ((((1 / 2 : ℂ) + (t : ℝ) * Complex.I) + n) / 2 - 1) *
          Complex.Gamma ((((1 / 2 : ℂ) + (t : ℝ) * Complex.I) + n) / 2))‖ ≤
      24 / 25 * ‖∑ n ∈ Finset.range 40, (2 * (π : ℂ) * (δ : ℂ) * Complex.I) ^ n /
          (n.factorial : ℂ) * ((2 : ℂ) ^ ((((1 / 2 : ℂ) - Complex.I) + n) / 2 - 1) *
            Complex.Gamma ((((1 / 2 : ℂ) - Complex.I) + n) / 2))‖ := by
  sorry

/-- Helper for the assembly: multiplying a bound with a constant no larger than `24/25`
by the nonnegative reference norm preserves the inequality. -/
private lemma leaf_F6557_ratio_scale_le (r B : ℝ) (hr : r ≤ 24 / 25) (hB : 0 ≤ B) :
    r * B ≤ 24 / 25 * B :=
  mul_le_mul_of_nonneg_right hr hB

/-- Assembly of the split: the five restricted ratio leaves cover the parameter range
`[-1/2, 1/2]`, and each leaf constant is at most `24/25`, so the target inequality follows
by a case split on `δ` and one monotone scaling step. -/
theorem leaf_F6557_ratio_split
    (δ : ℝ) (hδ : |δ| ≤ 1 / 2) {t : ℝ} (hlo : -(11 / 8) ≤ t) (hhi : t ≤ -(5 / 4)) :
    ‖∑ n ∈ Finset.range 40, (2 * (π : ℂ) * (δ : ℂ) * Complex.I) ^ n / (n.factorial : ℂ) *
        ((2 : ℂ) ^ ((((1 / 2 : ℂ) + (t : ℝ) * Complex.I) + n) / 2 - 1) *
          Complex.Gamma ((((1 / 2 : ℂ) + (t : ℝ) * Complex.I) + n) / 2))‖ ≤
      24 / 25 * ‖∑ n ∈ Finset.range 40, (2 * (π : ℂ) * (δ : ℂ) * Complex.I) ^ n /
          (n.factorial : ℂ) * ((2 : ℂ) ^ ((((1 / 2 : ℂ) - Complex.I) + n) / 2 - 1) *
            Complex.Gamma ((((1 / 2 : ℂ) - Complex.I) + n) / 2))‖ := by
  have hδ' : -(1 / 2 : ℝ) ≤ δ ∧ δ ≤ 1 / 2 := abs_le.mp hδ
  have hB : 0 ≤ ‖∑ n ∈ Finset.range 40, (2 * (π : ℂ) * (δ : ℂ) * Complex.I) ^ n /
      (n.factorial : ℂ) * ((2 : ℂ) ^ ((((1 / 2 : ℂ) - Complex.I) + n) / 2 - 1) *
        Complex.Gamma ((((1 / 2 : ℂ) - Complex.I) + n) / 2))‖ := norm_nonneg _
  by_cases h1 : δ ≤ -(1 / 4)
  · have hle := leaf_F6557_ratio_delta_neg_left δ hδ ⟨hδ'.1, h1⟩ hlo hhi
    exact le_trans hle (leaf_F6557_ratio_scale_le (3 / 5) _ (by norm_num) hB)
  · have h1' : -(1 / 4) ≤ δ := le_of_not_ge h1
    by_cases h2 : δ ≤ 0
    · have hle := leaf_F6557_ratio_delta_neg_right δ hδ ⟨h1', h2⟩ hlo hhi
      exact le_trans hle (leaf_F6557_ratio_scale_le (4 / 5) _ (by norm_num) hB)
    · have h2' : 0 ≤ δ := le_of_not_ge h2
      by_cases h3 : δ ≤ 1 / 4
      · have hle := leaf_F6557_ratio_delta_pos_left δ hδ ⟨h2', h3⟩ hlo hhi
        exact le_trans hle (leaf_F6557_ratio_scale_le (9 / 10) _ (by norm_num) hB)
      · have h3' : 1 / 4 ≤ δ := le_of_not_ge h3
        by_cases h4 : δ ≤ 3 / 8
        · have hle := leaf_F6557_ratio_delta_pos_mid δ hδ ⟨h3', h4⟩ hlo hhi
          exact le_trans hle (leaf_F6557_ratio_scale_le (19 / 20) _ (by norm_num) hB)
        · have h4' : 3 / 8 ≤ δ := le_of_not_ge h4
          have hle := leaf_F6557_ratio_delta_pos_tip δ hδ ⟨h4', hδ'.2⟩ hlo hhi
          exact hle

end LeanLab.HelfgottMajor.Decomp431a
