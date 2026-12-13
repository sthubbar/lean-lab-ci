import Mathlib

/-! Endpoint estimates for the zeta count in Lemma 16.9. AI wrote this Lean code. -/

namespace LeanLab.HelfgottMajor.S16OneSided
open Real

/-- LEAF. Class EASY. Book Part IV page 431, using Part I page 73, display 3.62.
At height at least 100 the first bound in display 3.63 and the two remainder
terms give the rounded error at a single endpoint. -/
theorem zeta_endpoint_error_le {x d : ℝ} (hx : 100 ≤ x)
    (hd : |d| ≤ 0.17 * log x + 1.998 + 5 / (48 * π * x) + 0.068 / x ^ 3) :
    |d| ≤ 0.17 * log x + 2 := by
  have hx0 : 0 < x := by linarith
  have hden : 48 * 3 * 100 ≤ 48 * π * x :=
    mul_le_mul (by linarith [Real.pi_gt_three]) hx (by norm_num) (by positivity)
  have hcub : (100 : ℝ) ^ 3 ≤ x ^ 3 := by gcongr
  have h₁ : 5 / (48 * π * x) ≤ 0.001 := by
    apply (div_le_iff₀ (by positivity)).2
    linarith
  have h₂ : 0.068 / x ^ 3 ≤ 0.001 := by
    apply (div_le_iff₀ (by positivity)).2
    linarith
  linarith

/-- LEAF. Class EASY. Book Part IV page 431, using Part I page 73, displays
3.62 and 3.63. Subtract the lower estimate at T from the upper estimate at u.
The shift 7/8 cancels and both logarithmic errors remain. -/
theorem zeta_increment_of_endpoint_bounds {T u nT nu mT mu : ℝ}
    (hT : 100 ≤ T) (hu : 100 ≤ u)
    (hlo : |nT - mT - 7 / 8| ≤
      0.17 * log T + 1.998 + 5 / (48 * π * T) + 0.068 / T ^ 3)
    (hhi : |nu - mu - 7 / 8| ≤
      0.17 * log u + 1.998 + 5 / (48 * π * u) + 0.068 / u ^ 3) :
    nu - nT ≤ (mu - mT) + ((0.17 * log u + 2) + (0.17 * log T + 2)) := by
  linarith only [(abs_le.mp (zeta_endpoint_error_le hT hlo)).1,
      (abs_le.mp (zeta_endpoint_error_le hu hhi)).2]

end LeanLab.HelfgottMajor.S16OneSided
