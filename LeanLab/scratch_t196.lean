import Mathlib
open Real
#check @Real.sin_bound
#check @Real.cos_bound
#check @Real.abs_log_sub_add_sum_range_le
#check @Real.sin_add_nat_mul_pi
#check @Real.sin_pi_sub
#check @Real.cos_sq'
#check @Real.cos_two_mul
#check @Real.log_two_gt_d9
#check @Real.pi_gt_d6
#check @Real.pi_lt_d6
#check @Real.cos_pi_div_two_sub
example : ((∑ i ∈ Finset.range 30, ((i:ℚ)+1)^3/((i:ℚ)+7)) ≤ 100000) := by decide +kernel
