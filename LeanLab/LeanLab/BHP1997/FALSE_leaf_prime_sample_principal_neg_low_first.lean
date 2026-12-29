import LeanLab.BHP1997.SPLIT_leaf_prime_sample_principal
import LeanLab.BHP1997.PrimeSampleHalfWindow905
import LeanLab.BHP1997.DecompC165b

namespace LeanLab.BHP1997.LowerSupply795.Recut888

open Classical Filter
open scoped BigOperators

set_option maxHeartbeats 0

theorem not_leaf_prime_sample_principal_neg_low_first :
    ¬ (type_of% @leaf_prime_sample_principal_neg_low_first) := by
  intro hleaf
  have h4 : Thm4.Theorem4Paper := LeanLab.BHP1997.DecompC165b.section3_mean_values
  have hε : (0 : ℝ) < 1 / 20 := by norm_num
  have hεη : (1 / 20 : ℝ) < 1 / 10 := by norm_num
  have hmain := hleaf h4 (ε := (1 / 20 : ℝ)) hε hεη 2 (by norm_num)
  obtain ⟨C, X, hCX⟩ := hmain
  obtain ⟨x, hxX, hlog1, S, hS, hsep, hlt⟩ :=
    sharp_lower_half_prime_sample_saving_false C X
  have hqx : ((1 : ℕ) : ℝ) ≤ Real.log x ^ (2 : ℝ) := by
    rw [Nat.cast_one, Real.rpow_two]
    nlinarith [hlog1, sq_nonneg (Real.log x - 1)]
  have hbound := hCX x hxX 1 le_rfl hqx (1 : DirichletCharacter ℂ 1) rfl S hS hsep
  have hviol := hlt (-1) (by simp)
  simp only [neg_one_mul] at hviol
  exact not_lt_of_ge hbound hviol

end LeanLab.BHP1997.LowerSupply795.Recut888
