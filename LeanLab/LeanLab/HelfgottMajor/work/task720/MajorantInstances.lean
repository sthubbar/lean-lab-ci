import LeanLab.HelfgottMajor.GaussianMajorant720
open Real LeanLab.HelfgottMajor.GaussianMajorant720
example : Summable (fun n : ℕ => (3 * π / 2) ^ n / (n.factorial : ℝ) *
    ((2 : ℝ) ^ ((n : ℝ) / 2 - 3 / 4) * Real.Gamma ((n : ℝ) / 2 + 1 / 4))) :=
  gaussian_majorant_summable _ (by positivity)
#print axioms LeanLab.HelfgottMajor.GaussianMajorant720.gaussian_majorant_summable
