import LeanLab.HelfgottMajor.Sec45
open LeanLab.HelfgottMajor.Sec45

theorem nLog_div_four_lt_test : nLog / 4 < 0.4869 := by
  have h := nLog_le
  linarith
