import LeanLab.HelfgottMajor.ZeroCount1623

/-!
A conductor dependent estimate for the main term of Helfgott Part I page 86,
display 3.95. AI wrote the Lean code. Binary Goldbach is open.
-/

namespace LeanLab.HelfgottMajor.BookCountBounds819

open Real ZeroCount1623

/-- The main term of display 3.95 at height `t + 1` fits the exponential half
budget when the conductor is at most `exp t`. -/
theorem book_main_le_half_exp_of_le_exp (q : ℕ) [NeZero q] (t : ℝ)
    (ht : 100 ≤ t) (hqt : (q : ℝ) ≤ exp t) :
    bookMain q (t + 1) ≤ exp (0.6 * t) / 2 := by
  have hqpos : (0 : ℝ) < q := by exact_mod_cast NeZero.pos q
  have ht0 : 0 ≤ t := by linarith only [ht]
  have htpos : 0 < t + 1 := by positivity
  have hqlog := (log_le_iff_le_exp hqpos).mpr hqt
  have htlog := log_le_sub_one_of_pos htpos
  have hlog : log ((q : ℝ) * (t + 1) / (2 * π * exp 1)) ≤ 2 * t := by
    rw [log_div (mul_ne_zero hqpos.ne' htpos.ne') (by positivity),
      log_mul hqpos.ne' htpos.ne']
    linarith only [hqlog, htlog, log_two_pi_e_ge]
  have hexp := pow_div_factorial_le_exp (0.6 * t) (by positivity) 3
  norm_num [Nat.factorial] at hexp
  calc
    bookMain q (t + 1) ≤ (t + 1) / (2 * π) * (2 * t) :=
      mul_le_mul_of_nonneg_left hlog (by positivity)
    _ ≤ (t + 1) / 6 * (2 * t) := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      exact div_le_div_of_nonneg_left htpos.le (by norm_num) (by linarith only [pi_gt_three])
    _ ≤ exp (0.6 * t) / 2 := by
      have hlinear : 0 ≤ t * (t - 1) := mul_nonneg ht0 (by linarith only [ht])
      have hquadratic : 0 ≤ t ^ 2 * (t - 100) := mul_nonneg (sq_nonneg t) (sub_nonneg.mpr ht)
      nlinarith only [hexp, hlinear, hquadratic, sq_nonneg t]

end LeanLab.HelfgottMajor.BookCountBounds819
