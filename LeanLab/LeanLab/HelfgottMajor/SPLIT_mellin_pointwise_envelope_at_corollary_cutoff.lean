import LeanLab.HelfgottMajor.Prep1122A33Uncond

namespace LeanLab.HelfgottMajor.Decomp269c

open Real LeanLab.HelfgottArcs SplitGaussian123

/-- LEAF. Class EASY. Corollary 3.2 on page 10 bounds the unweighted Mellin norm
of each zero at the relative shift cutoff. The selected branch of display 4.34
on page 41 is bounded by the sum of the two nonnegative branches. -/
theorem mellin_pointwise_envelope_at_corollary_cutoff (δ : ℝ) (s : ℂ)
    (h0 : 0 ≤ s.re) (h1 : s.re ≤ 1)
    (hτ : max 100 (4 * π ^ 2 * |δ|) ≤ |s.im|) :
    ‖gaussianMellin δ s‖ ≤
      4.226 * (exp (-0.1598 * |s.im|) +
        if δ = 0 then 0 else exp (-0.1065 * (|s.im| / (π * |δ|)) ^ 2)) := by
  have hpair := Prep1122A33Uncond.corollary_3_2_k0 δ s h0 h1 hτ
  have hpoint : ‖gaussianMellin δ s‖ ≤ 4.226 * corEnvelope δ s.im := by
    linarith only [hpair, norm_nonneg (gaussianMellin δ (1 - s))]
  exact hpoint.trans (mul_le_mul_of_nonneg_left (corEnvelope_le δ s.im) (by norm_num))

end LeanLab.HelfgottMajor.Decomp269c
