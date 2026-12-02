import LeanLab.HelfgottMajor.SPLIT_book_error_le_log
import LeanLab.HelfgottMajor.S16LargeNumeric

/-!
The cutoff term for an exponential bound on one half of the zero tail.
AI wrote the Lean code. Binary Goldbach is open.
-/

namespace LeanLab.HelfgottMajor
open Real

/-- LEAF. Class EASY. Helfgott Part IV page 431, Lemma 16.9, and P0014
page 41, display 4.36. The exponential tail integral absorbs the lower
endpoint error of the one sided book count with room for the other half. -/
theorem exp_tail_count_budget (q : ℕ) [NeZero q] (T : ℝ) (hT : 100 ≤ T) :
    TailIntegral123.expTailIntegral q T +
      2 * exp (-0.1598 * T) * ZeroCount1623.bookError q T ≤
    4.1 * TailIntegral123.expTailIntegral q T := by
  let L := log ((q : ℝ) * T / (2 * π))
  have hL : 2.7 ≤ L := (book_error_le_log hT).1
  have hB : ZeroCount1623.bookError q T ≤ 1.52 * L := (book_error_le_log hT).2
  let A := TailIntegral123.expTailIntegral q T
  let f := exp (-0.1598 * T)
  have hA : f * L ≤ (2 * π * 0.1598) * A := by
    exact (div_le_iff₀ (by positivity)).mp (S16LargeNumeric.expTail_lower q T hT) |>.trans_eq
      (mul_comm _ _)
  have hA0 : 0 ≤ A := (by positivity : 0 ≤ f * L / (2 * π * 0.1598)).trans
    (S16LargeNumeric.expTail_lower q T hT)
  have hC : (3.04 : ℝ) * (2 * π * 0.1598) ≤ 3.1 := by linarith [pi_lt_d4]
  change A + 2 * f * ZeroCount1623.bookError q T ≤ 4.1 * A
  calc
    _ ≤ A + 3.04 * (f * L) := by
      linarith only [mul_le_mul_of_nonneg_left hB (show 0 ≤ 2 * f by positivity)]
    _ ≤ A + (3.04 * (2 * π * 0.1598)) * A := by
      linarith only [mul_le_mul_of_nonneg_left hA (by norm_num : (0 : ℝ) ≤ 3.04)]
    _ ≤ _ := by linarith only [mul_le_mul_of_nonneg_right hC hA0]

end LeanLab.HelfgottMajor
