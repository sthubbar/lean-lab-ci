import LeanLab.HelfgottMajor.FALSE_feed1122_exp_branch_count_le
import LeanLab.HelfgottMajor.Tail733HighZero

/-!
The one-sided splits of P0014 display 4.35 on page 41 omit the cutoff
restriction. Hardy's theorem supplies the positive zero for the existing
refutation at cutoff zero.
AI wrote this Lean code. Binary Goldbach is open.
-/

namespace LeanLab.HelfgottMajor.Task733

open SplitGaussian123

/-- The unrestricted one-sided exponential branch assertion fails at cutoff zero. -/
theorem exp_branch_count_le_false_unrestricted :
    ¬ (type_of% @exp_branch_count_le) := by
  intro h
  obtain ⟨t, ht, hzeta⟩ := exists_critical_line_zero_above 0
  let χ : DirichletCharacter ℂ 1 := 1
  let z : ℂ := (1 / 2 : ℂ) + (t : ℂ) * Complex.I
  have hz : DirichletCharacter.LFunction χ z = 0 :=
    DirichletCharacter.LFunction_modOne_eq.symm ▸ hzeta
  have hre : z.re = 1 / 2 := by simp [z]
  have him : z.im = t := by simp [z]
  apply Feed1122ExpBranchCount.FALSE_feed1122_exp_branch_count_le_forall 1 χ
      ⟨z, hz, by rw [hre]; norm_num, by rw [hre]; norm_num, by rwa [him]⟩
  exact h 1 χ

/-- Adding the exponential summability hypothesis leaves the same cutoff counterexample. -/
theorem exp_branch_tsum_le_false_unrestricted :
    ¬ (type_of% @exp_branch_tsum_le) := by
  intro h
  apply exp_branch_count_le_false_unrestricted
  intro q _ χ T
  have hs := exp_branch_summable q χ T
  exact ⟨hs, h q χ T hs⟩

end LeanLab.HelfgottMajor.Task733
