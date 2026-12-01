import LeanLab.HelfgottMajor.BandEndpointCertificate746
import LeanLab.HelfgottMajor.FALSE_feed1122_exp_branch_count_le

/-!
Exact refutations of the lab exponential tail estimates with unrestricted cutoff.
Helfgott arXiv page 41 displays 4.35 and 4.36 use the density at cutoffs at least one hundred.
The witness here is the primitive conductor one character and cutoff zero.
AI wrote the Lean code. Binary Goldbach is open.
-/

namespace LeanLab.HelfgottMajor.HardySample746

/-- The certified band contains a positive strip zero for the conductor one character. -/
private theorem band_conductor_one_positive_zero :
    ∃ ρ : ℂ, DirichletCharacter.LFunction (1 : DirichletCharacter ℂ 1) ρ = 0 ∧
      0 < ρ.re ∧ ρ.re < 1 ∧ 0 < ρ.im := by
  obtain ⟨γ, hpos, _, hzero⟩ := critical_ordinates_witness
  refine ⟨(1 / 2 : ℂ) + (γ 0 : ℂ) * Complex.I, ?_, ?_, ?_, ?_⟩
  · simpa only [DirichletCharacter.LFunction_modOne_eq] using hzero 0
  · norm_num
  · norm_num
  · simpa using hpos 0

/-- The sealed conjunction fails at cutoff zero. -/
theorem not_exp_branch_count_le_verified : ¬ (type_of% @SplitGaussian123.exp_branch_count_le) := by
  intro h
  exact Feed1122ExpBranchCount.FALSE_feed1122_exp_branch_count_le 1 1
    band_conductor_one_positive_zero (h 1 1 0)

/-- The sealed tail estimate with a summability hypothesis also fails at cutoff zero. -/
theorem not_exp_branch_tsum_le_verified : ¬ (type_of% @SplitGaussian123.exp_branch_tsum_le) := by
  intro h
  exact Feed1122ExpBranch.FALSE_feed1122_exp_branch_tsum_le 1 1
    band_conductor_one_positive_zero (h 1 1)

#print axioms band_conductor_one_positive_zero

end LeanLab.HelfgottMajor.HardySample746
