import Mathlib

#check @Real.log_pos
#check @Real.rpow_le_rpow
#check @Real.rpow_le_iff_le_log
#check @Real.log_nonpos
#check @Real.rpow_le_rpow_left_iff
#check @Real.rpow_nonneg
#check @Real.rpow_pos_of_pos
example : (1 : ℝ) ^ (0.3 : ℝ) = 1 := by norm_num
