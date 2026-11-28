import LeanLab.HelfgottMajor.GaussOppSmallS1
import LeanLab.HelfgottMajor.Feed1122Pairing1604

/-!
Route burst S1 burst-20261127, unit S1-22, split of the open leaf
`Feed1122Pairing1604.leaf_gaussian_mellin_norm_le` by sign and regime. No existing file is
edited.

Source: P0014 Helfgott, Major arcs for Goldbach's problem, Theorem 3.1 displays 3.2 and 3.3 on
page 9 and Corollary 3.2 display 3.4 on page 10.

Cases, with `r = |Im s| / (π δ)^2`:
1. real part 0: the Lean Mellin integral is 0, `Decomp511a.raw_mellin_zero_re`;
2. same sign, `0 ≤ δ Im s`: LEAF `leaf_same_sign_le`, display 3.3; S124 proved this
   statement as `leaf_gaussianMellin_same_sign_le` in Feed1122Pairing1604S124Gaussian.lean on
   the unmerged branch claude/HelfgottMajor-feed1122-DecompF1604-p3;
3. opposite sign, `r ≥ 3`: proved, `GaussOppDeepS1.opposite_deep_exp_le_envelope`;
4. opposite sign, `r ≤ 1/4`: proved, `GaussOppSmallS1.opposite_deep_gauss_le_envelope`;
5. opposite sign, `1/4 < r < 3`: LEAF `leaf_opposite_band_le`.

The assembly `leaf_gaussian_mellin_norm_le_S1` has the parent statement character for
character. AI wrote this Lean code. Binary Goldbach is open.
-/

namespace LeanLab.HelfgottMajor.GaussMellinSplitS1
open Real SplitGaussian123

/-- LEAF: P0014 Theorem 3.1 page 9, display 3.3, the same sign case. MEDIUM. For
`0 < Re s ≤ 1`, the height hypothesis and `0 ≤ δ Im s`, the norm of the Mellin transform is at
most `exp (-0.1598 |Im s|)`. Statement of S124 `leaf_gaussianMellin_same_sign_le`, proved on
branch claude/HelfgottMajor-feed1122-DecompF1604-p3 from `Decomp511a.same_sign_contour`. -/
theorem leaf_same_sign_le (δ : ℝ) (s : ℂ) (hσ0 : 0 < s.re) (hσ1 : s.re ≤ 1)
    (hτ : max 100 (4 * π ^ 2 * |δ|) ≤ |s.im|) (hsign : 0 ≤ δ * s.im) :
    ‖gaussianMellin δ s‖ ≤ Real.exp (-0.1598 * |s.im|) := by
  sorry

/-- LEAF: P0014 Corollary 3.2 page 10, display 3.4 with k equal to 0, sharpened to constant
1, opposite sign band. HARD. For `0 ≤ Re s ≤ 1`, the height hypothesis, `δ Im s < 0` and
`1/4 < |Im s| / (π δ)^2 < 3`, the norm is at most the two branch envelope. Not a printed
display: the proved bound of display 3.2 exceeds this envelope for the ratio from about 1 to
1.7, up to 1.93 times; mpmath gives true ratio at most 0.72. -/
theorem leaf_opposite_band_le (δ : ℝ) (s : ℂ) (hσ0 : 0 ≤ s.re) (hσ1 : s.re ≤ 1)
    (hτ : max 100 (4 * π ^ 2 * |δ|) ≤ |s.im|) (hsign : δ * s.im < 0)
    (hr1 : 1 / 4 < |s.im| / (π * δ) ^ 2) (hr2 : |s.im| / (π * δ) ^ 2 < 3) :
    ‖gaussianMellin δ s‖ ≤
      Real.exp (-0.1598 * |s.im|) +
        if δ = 0 then 0 else Real.exp (-0.1065 * (s.im / (π * |δ|)) ^ 2) := by
  sorry

/-- Assembly. The statement of `Feed1122Pairing1604.leaf_gaussian_mellin_norm_le` character
for character, from the five cases above. -/
theorem leaf_gaussian_mellin_norm_le_S1 (δ : ℝ) (s : ℂ) (hσ0 : 0 ≤ s.re) (hσ1 : s.re ≤ 1)
    (hτ : max 100 (4 * π ^ 2 * |δ|) ≤ |s.im|) :
    ‖gaussianMellin δ s‖ ≤
      Real.exp (-0.1598 * |s.im|) +
        if δ = 0 then 0 else Real.exp (-0.1065 * (s.im / (π * |δ|)) ^ 2) := by
  have h0 : (0 : ℝ) ≤ if δ = 0 then 0 else Real.exp (-0.1065 * (s.im / (π * |δ|)) ^ 2) := by
    split_ifs
    · exact le_rfl
    · exact (Real.exp_pos _).le
  have hX : 0 < Real.exp (-0.1598 * |s.im|) := Real.exp_pos _
  rcases eq_or_lt_of_le hσ0 with hre | hre
  · rw [Decomp511a.raw_mellin_zero_re δ s hre.symm, norm_zero]
    linarith
  by_cases hsign : 0 ≤ δ * s.im
  · have := leaf_same_sign_le δ s hre hσ1 hτ hsign
    linarith
  have hneg : δ * s.im < 0 := lt_of_not_ge hsign
  by_cases hr3 : 3 ≤ |s.im| / (π * δ) ^ 2
  · exact GaussOppDeepS1.opposite_deep_exp_le_envelope δ s hσ0 hσ1 hτ hneg hr3
  by_cases hr4 : |s.im| / (π * δ) ^ 2 ≤ 1 / 4
  · exact GaussOppSmallS1.opposite_deep_gauss_le_envelope δ s hσ0 hσ1 hτ hneg hr4
  exact leaf_opposite_band_le δ s hσ0 hσ1 hτ hneg (lt_of_not_ge hr4) (lt_of_not_ge hr3)

end LeanLab.HelfgottMajor.GaussMellinSplitS1

#print axioms LeanLab.HelfgottMajor.GaussMellinSplitS1.leaf_gaussian_mellin_norm_le_S1
