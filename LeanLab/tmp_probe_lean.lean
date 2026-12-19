import Mathlib
open Real
#check @Chebyshev.theta_le_log4_mul_x
#check @Chebyshev.theta_le_pi_mul_log'
#check @Chebyshev.theta_le_psi
example (x : ℝ) (hx : 2 ≤ x) (hx1 : x ≤ 1e19) :
    (0.05 : ℝ) * sqrt x < x - Chebyshev.theta x := by
  exact?
