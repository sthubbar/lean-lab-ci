import LeanLab.HelfgottMajor.SPLIT_negative_bottom_gaussian_upper_window_high_low_series_compare

/-!
Split of `negative_bottom_gaussian_upper_window_high_low_series_finite` in
`LeanLab.HelfgottMajor.SPLIT_negative_bottom_gaussian_upper_window_high_low_series_compare`,
FREE-nv-7 task6586.

Route: the finite comparison of two seventy-term truncations of the power series in the
twist parameter of the Gaussian Mellin transform, Helfgott P0014 section 4. The left side
evaluates at ordinate `t` in `[-17/16, -67/64]`; the right side at ordinate `-1`. The
numerical record (mpmath 30 digits, grid step 0.025 on delta and 1/256 on t) gives quotient
at most 1.042 against three halves, and the smallest right-side norm about 0.0494 at
`|δ| = 3/4`. The split below factors the inequality into an upper bound on the left norm,
a lower bound on the right norm, and the pure arithmetic step.

AI wrote the Lean code. Binary Goldbach is open.
-/

namespace LeanLab.HelfgottMajor.Decomp431a
open Real LeanLab.HelfgottArcs Decomp269a Decomp269b Decomp389b

/-- LEAF Upper bound for the left-hand truncation: for `|δ| ≤ 3/4` and ordinates
`t` from `-17/16` to `-67/64`, the norm of the seventy-term sum at `1/2 + t*I` is at most
`0.06`. This is the first step of the finite comparison; the numerical grid check shows the
true maximum is well below this. -/
theorem leaf_left_norm_upper_F6586 (δ : ℝ) (hδ : |δ| ≤ 3 / 4) {t : ℝ}
    (hlo : -(17 / 16) ≤ t) (hhi : t ≤ -(67 / 64)) :
    ‖∑ n ∈ Finset.range 70, (2 * (π : ℂ) * (δ : ℂ) * Complex.I) ^ n / (n.factorial : ℂ) *
          ((2 : ℂ) ^ ((((1 / 2 : ℂ) + (t : ℝ) * Complex.I) + n) / 2 - 1) *
            Complex.Gamma ((((1 / 2 : ℂ) + (t : ℝ) * Complex.I) + n) / 2))‖ ≤ 0.06 := by
  sorry

/-- LEAF Lower bound for the right-hand truncation: for `|δ| ≤ 3/4`, the norm of the
seventy-term sum at `1/2 - I` is at least `0.049`. This is the second step of the finite
comparison; the numerical grid check shows the true minimum is about `0.0494` at
`|δ| = 3/4`. -/
theorem leaf_right_norm_lower_F6586 (δ : ℝ) (hδ : |δ| ≤ 3 / 4) :
    (0.049 : ℝ) ≤ ‖∑ n ∈ Finset.range 70, (2 * (π : ℂ) * (δ : ℂ) * Complex.I) ^ n /
        (n.factorial : ℂ) * ((2 : ℂ) ^ ((((1 / 2 : ℂ) - Complex.I) + n) / 2 - 1) *
          Complex.Gamma ((((1 / 2 : ℂ) - Complex.I) + n) / 2))‖ := by
  sorry

/-- LEAF Pure arithmetic: `0.06 + 1/1000 ≤ (3/2) * (0.049 - 1/1000)`. This is the third
step, combining the two norm bounds with the tail allowances. -/
theorem leaf_arithmetic_F6586 :
    (0.06 : ℝ) + 1 / 1000 ≤ (3 / 2) * ((0.049 : ℝ) - 1 / 1000) := by
  sorry

/-- Assembly of `negative_bottom_gaussian_upper_window_high_low_series_finite`, exactly its
statement, from the three leaves above by `linarith`. -/
theorem negative_bottom_gaussian_upper_window_high_low_series_finite_F6586 (δ : ℝ)
    (hδ : |δ| ≤ 3 / 4) {t : ℝ} (hlo : -(17 / 16) ≤ t) (hhi : t ≤ -(67 / 64)) :
    ‖∑ n ∈ Finset.range 70, (2 * (π : ℂ) * (δ : ℂ) * Complex.I) ^ n / (n.factorial : ℂ) *
          ((2 : ℂ) ^ ((((1 / 2 : ℂ) + (t : ℝ) * Complex.I) + n) / 2 - 1) *
            Complex.Gamma ((((1 / 2 : ℂ) + (t : ℝ) * Complex.I) + n) / 2))‖ + 1 / 1000 ≤
      (3 / 2) * (‖∑ n ∈ Finset.range 70, (2 * (π : ℂ) * (δ : ℂ) * Complex.I) ^ n /
          (n.factorial : ℂ) * ((2 : ℂ) ^ ((((1 / 2 : ℂ) - Complex.I) + n) / 2 - 1) *
            Complex.Gamma ((((1 / 2 : ℂ) - Complex.I) + n) / 2))‖ - 1 / 1000) := by
  have hleft := leaf_left_norm_upper_F6586 δ hδ hlo hhi
  have hright := leaf_right_norm_lower_F6586 δ hδ
  have harith := leaf_arithmetic_F6586
  linarith

end LeanLab.HelfgottMajor.Decomp431a
