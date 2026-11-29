import LeanLab.HelfgottMajor.GaussianWindowLipschitz1129
import LeanLab.HelfgottMajor.SPLIT_negative_bottom_gaussian_lower_window_mid_high_main_term_norm_lipschitz
import LeanLab.HelfgottMajor.SPLIT_negative_bottom_gaussian_lower_window_mid_low_main_term_norm_lipschitz

/-!
Statement check: the two proved twins in `GaussianWindowLipschitz1129` have exactly the types of the
open leaves `negative_bottom_gaussian_lower_window_mid_high_main_term_real_lipschitz` and
`negative_bottom_gaussian_lower_window_mid_low_main_term_real_lipschitz`, P0014 page 43, proof of
display 4.43.

AI wrote this Lean code. Binary Goldbach is open.
-/

example :
    type_of% @LeanLab.HelfgottMajor.GaussianWindowLipschitz1129.negative_bottom_gaussian_lower_window_mid_high_main_term_real_lipschitz_proved =
      type_of% @LeanLab.HelfgottMajor.Decomp431a.negative_bottom_gaussian_lower_window_mid_high_main_term_real_lipschitz :=
  rfl

example :
    type_of% @LeanLab.HelfgottMajor.GaussianWindowLipschitz1129.negative_bottom_gaussian_lower_window_mid_low_main_term_real_lipschitz_proved =
      type_of% @LeanLab.HelfgottMajor.Decomp431a.negative_bottom_gaussian_lower_window_mid_low_main_term_real_lipschitz :=
  rfl
