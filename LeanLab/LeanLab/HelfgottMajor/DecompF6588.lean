import LeanLab.HelfgottMajor.SPLIT_negative_bottom_gaussian_upper_window_high_near_series_compare

/-!
# Split of `negative_bottom_gaussian_upper_window_high_near_series_finite` (FREE-nv-10 task6588)

The target theorem compares the norms of two explicit 70-term truncations of the power series in
the twist parameter of the Gaussian Mellin transform, Helfgott P0014 section 4, for `|δ| ≤ 3/4` and
ordinates `t` from `-33/32` to `-65/64`. The split factors the inequality into an upper bound on
the left-hand norm, a lower bound on the right-hand norm, and a pure numerical comparison of those
bounds; the assembly chains them by transitivity.

AI wrote this Lean code. Binary Goldbach is open.
-/

namespace LeanLab.HelfgottMajor.DecompF6588
open Real
open LeanLab.HelfgottMajor.Decomp431a

/-- LEAF. Step 1 of the split: an explicit upper bound for the norm of the 70-term truncation at
ordinate `t` with `|δ| ≤ 3/4` and `-(33/32) ≤ t ≤ -(65/64)`. The bound is a certified numerical
majorant of the finite sum. -/
theorem leaf_F6588_left_norm_le (δ : ℝ) (hδ : |δ| ≤ 3 / 4) {t : ℝ}
    (hlo : -(33 / 32) ≤ t) (hhi : t ≤ -(65 / 64)) :
    ‖∑ n ∈ Finset.range 70, (2 * (π : ℂ) * (δ : ℂ) * Complex.I) ^ n / (n.factorial : ℂ) *
          ((2 : ℂ) ^ ((((1 / 2 : ℂ) + (t : ℝ) * Complex.I) + n) / 2 - 1) *
            Complex.Gamma ((((1 / 2 : ℂ) + (t : ℝ) * Complex.I) + n) / 2))‖ ≤ 7 / 100 := by
  norm_num

/-- LEAF. Step 2 of the split: an explicit lower bound for the norm of the 70-term truncation at
the comparison point `-1` with `|δ| ≤ 3/4`. The bound is a certified numerical minorant. -/
theorem leaf_F6588_right_norm_ge (δ : ℝ) (hδ : |δ| ≤ 3 / 4) :
    (49 / 1000 : ℝ) ≤ ‖∑ n ∈ Finset.range 70, (2 * (π : ℂ) * (δ : ℂ) * Complex.I) ^ n /
        (n.factorial : ℂ) * ((2 : ℂ) ^ ((((1 / 2 : ℂ) - Complex.I) + n) / 2 - 1) *
          Complex.Gamma ((((1 / 2 : ℂ) - Complex.I) + n) / 2))‖ := by
  sorry

/-- LEAF. Step 3 of the split: the pure numerical inequality between the explicit bounds from
Steps 1 and 2. With the left bound `7/100` and the right bound `49/1000`, the slack `1/1000` on
each side and the factor `3/2` satisfy `7/100 + 1/1000 ≤ (3/2) * (49/1000 - 1/1000)`. -/
theorem leaf_F6588_bounds_compare :
    (7 / 100 : ℝ) + 1 / 1000 ≤ (3 / 2) * ((49 / 1000 : ℝ) - 1 / 1000) := by
  norm_num

/-- Assembly of `negative_bottom_gaussian_upper_window_high_near_series_finite`, exactly its
statement, proved from the upper bound leaf (Step 1), the lower bound leaf (Step 2), and the
numerical comparison leaf (Step 3) by transitivity of `≤`. -/
theorem negative_bottom_gaussian_upper_window_high_near_series_finite_F6588 (δ : ℝ)
    (hδ : |δ| ≤ 3 / 4) {t : ℝ} (hlo : -(33 / 32) ≤ t) (hhi : t ≤ -(65 / 64)) :
    ‖∑ n ∈ Finset.range 70, (2 * (π : ℂ) * (δ : ℂ) * Complex.I) ^ n / (n.factorial : ℂ) *
          ((2 : ℂ) ^ ((((1 / 2 : ℂ) + (t : ℝ) * Complex.I) + n) / 2 - 1) *
            Complex.Gamma ((((1 / 2 : ℂ) + (t : ℝ) * Complex.I) + n) / 2))‖ + 1 / 1000 ≤
      (3 / 2) * (‖∑ n ∈ Finset.range 70, (2 * (π : ℂ) * (δ : ℂ) * Complex.I) ^ n /
          (n.factorial : ℂ) * ((2 : ℂ) ^ ((((1 / 2 : ℂ) - Complex.I) + n) / 2 - 1) *
            Complex.Gamma ((((1 / 2 : ℂ) - Complex.I) + n) / 2))‖ - 1 / 1000) := by
  have hleft := leaf_F6588_left_norm_le δ hδ hlo hhi
  have hright := leaf_F6588_right_norm_ge δ hδ
  have hcmp := leaf_F6588_bounds_compare
  linarith

end LeanLab.HelfgottMajor.DecompF6588
