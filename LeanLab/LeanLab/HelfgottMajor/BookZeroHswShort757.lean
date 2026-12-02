import LeanLab.HelfgottMajor.BookZeroHonest1123
import LeanLab.HelfgottMajor.BookZeroFirst757

/-!
Helfgott Part I page 73 display 3.62 and Hasanalizade, Shen and Wong page 222.
The first zero certificate handles the low endpoint of the lab height range.
AI wrote the Lean code. Binary Goldbach is open.
-/

namespace LeanLab.HelfgottMajor.BookZeroWindow757
open ZeroCount1623 Real

/-- The HSW count conclusion through height 14.2, using the certified first zero. -/
theorem zeta_362_hsw_at_first_step (χ : DirichletCharacter ℂ 1) {T : ℝ}
    (hT : 14.13 ≤ T) (hcap : T ≤ 14.2) :
    |bookCount χ T - bookMain 1 T - 7 / 8| ≤
      0.1095 * log T + 0.2042 * log (log T) + 3.0305 +
        5 / (48 * π * T) + 0.068 / T ^ 3 := by
  obtain ⟨t, _, _, hcount⟩ := book_count_first_zero_step χ
  have hc : 0 ≤ bookCount χ T ∧ bookCount χ T ≤ 1 := by
    rw [hcount T hcap]
    split_ifs <;> norm_num
  have hT0 : 0 < T := by linarith
  have htop : T ≤ 2 * π * exp 1 := by
    have hp : 6 ≤ 2 * π := by linarith [pi_gt_three]
    have he : (2.7 : ℝ) ≤ exp 1 := by linarith [exp_one_gt_d9]
    linarith [mul_le_mul hp he (by norm_num) (by positivity)]
  have hm := BookZeroSplit1122.bookMain_one_band (show 1 ≤ T by linarith) htop
  have hx : 1 ≤ log T := (le_log_iff_exp_le hT0).2 (by linarith [exp_one_lt_d9])
  have hy : 0 ≤ log (log T) := log_nonneg hx
  have hp : 0 ≤ 5 / (48 * π * T) := by positivity
  have hq : 0 ≤ 0.068 / T ^ 3 := by positivity
  rw [abs_le]
  constructor <;> linarith [hc.1, hc.2, hm.1, hm.2]

end LeanLab.HelfgottMajor.BookZeroWindow757
