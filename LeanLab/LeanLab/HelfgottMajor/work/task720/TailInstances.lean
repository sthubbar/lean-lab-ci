import LeanLab.HelfgottMajor.GaussianTail720
open Real Finset LeanLab.HelfgottMajor.GaussianMajorant720
#print axioms LeanLab.HelfgottMajor.GaussianMajorant720.lower_window_majorant_tail
#print axioms LeanLab.HelfgottMajor.GaussianMajorant720.gaussian_majorant_step
#print axioms LeanLab.HelfgottMajor.GaussianMajorant720.gaussian_majorant_summable
#print axioms LeanLab.HelfgottMajor.GaussianMajorant720.gaussian_majorant_tail_le
#print axioms LeanLab.HelfgottMajor.GaussianMajorant720.gamma_nat_add_upper
#print axioms LeanLab.HelfgottMajor.GaussianMajorant720.gaussian_majorant_numeric_tails
example : 1 ^ (0 + 2) / ((0 + 2).factorial : ℝ) *
    ((2 : ℝ) ^ (((0 + 2 : ℕ) : ℝ) / 2 - 3 / 4) * Gamma (((0 + 2 : ℕ) : ℝ) / 2 + 1 / 4)) =
    (1 ^ 0 / ((0 : ℕ).factorial : ℝ) *
      ((2 : ℝ) ^ ((0 : ℝ) / 2 - 3 / 4) * Gamma ((0 : ℝ) / 2 + 1 / 4))) *
      (1 ^ 2 * ((0 : ℝ) + 1 / 2) / (((0 : ℝ) + 1) * ((0 : ℝ) + 2))) :=
  by simpa only [Nat.cast_zero] using gaussian_majorant_step 1 0
example : Gamma ((1 / 4 : ℝ) + 35) ≤ (1 / (1 / 4 : ℝ)) *
    ∏ j ∈ Finset.range 35, ((1 / 4 : ℝ) + j) :=
  gamma_nat_add_upper _ (by norm_num) (by norm_num) 35
example : (∑' n : ℕ, (1 : ℝ) ^ (n + 2) / ((n + 2).factorial : ℝ) *
      ((2 : ℝ) ^ (((n + 2 : ℕ) : ℝ) / 2 - 3 / 4) *
        Gamma (((n + 2 : ℕ) : ℝ) / 2 + 1 / 4))) ≤
    2 * ((1 : ℝ) ^ 2 / ((2 : ℕ).factorial : ℝ) *
      ((2 : ℝ) ^ ((2 : ℝ) / 2 - 3 / 4) * Gamma ((2 : ℝ) / 2 + 1 / 4)) +
      (1 : ℝ) ^ (2 + 1) / ((2 + 1).factorial : ℝ) *
      ((2 : ℝ) ^ (((2 + 1 : ℕ) : ℝ) / 2 - 3 / 4) *
        Gamma (((2 + 1 : ℕ) : ℝ) / 2 + 1 / 4))) :=
  gaussian_majorant_tail_le 1 (by norm_num) 2 (by norm_num)
