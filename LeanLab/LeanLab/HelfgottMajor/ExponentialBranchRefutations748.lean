import LeanLab.HelfgottMajor.ZetaFirstDisk748
import LeanLab.HelfgottMajor.FALSE_feed1122_exp_branch_count_le

/-! The first zeta zero refutes two exponential branch comparisons. AI wrote the Lean code. -/

namespace LeanLab.HelfgottMajor
open Complex

/-- The principal Dirichlet L function has a zero at positive height inside the open strip. -/
theorem principal_positive_strip_zero :
    ∃ z : ℂ, (1 : DirichletCharacter ℂ 1).LFunction z=0 ∧
      0 < z.re ∧ z.re < 1 ∧ 0 < z.im := by
  obtain ⟨z,hz,h0⟩ := zeta_first_disk_contains_zero
  rw [Metric.mem_ball,dist_eq_norm] at hz
  have hx := (Complex.abs_re_le_norm _).trans_lt hz
  have hi := (Complex.abs_im_le_norm _).trans_lt hz
  norm_num [sub_re,sub_im,abs_lt] at hx hi
  exact ⟨z,by simpa only [DirichletCharacter.LFunction_modOne_eq] using h0,
    by linarith [hx.1],by linarith [hx.2],by linarith [hi.1]⟩

/-- The exponential branch sum comparison fails at modulus one and cutoff zero. -/
theorem exponential_branch_sum_false : ¬ (type_of% @SplitGaussian123.exp_branch_tsum_le) := by
  intro h
  exact Feed1122ExpBranch.FALSE_feed1122_exp_branch_tsum_le 1 1 principal_positive_strip_zero (h 1 1)

/-- The exponential branch count comparison fails at modulus one and cutoff zero. -/
theorem exponential_branch_count_false : ¬ (type_of% @SplitGaussian123.exp_branch_count_le) := by
  intro h
  exact Feed1122ExpBranchCount.FALSE_feed1122_exp_branch_count_le_forall 1 1 principal_positive_strip_zero (h 1 1)

end LeanLab.HelfgottMajor
