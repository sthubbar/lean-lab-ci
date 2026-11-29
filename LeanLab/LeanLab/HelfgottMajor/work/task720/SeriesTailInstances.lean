import LeanLab.HelfgottMajor.GaussianSeriesTail720
open Real LeanLab.HelfgottMajor.GaussianMajorant720
#check complex_coefficient_term_le 0 0 (by norm_num) (1 / 2 : ℂ) (by norm_num) 0
#print axioms LeanLab.HelfgottMajor.GaussianMajorant720.complex_coefficient_term_le
#check upper_window_complex_tail 0 (by norm_num) (1 / 2 : ℂ) (by norm_num)
#check lower_window_complex_tail 0 (by norm_num) (S := (1 / 2 : ℂ)) (by norm_num)
#print axioms LeanLab.HelfgottMajor.GaussianMajorant720.upper_window_complex_tail
#print axioms LeanLab.HelfgottMajor.GaussianMajorant720.lower_window_complex_tail
