import LeanLab.HelfgottMajor.ZeroCount1623

/-!
Exact conductor ranges for the exponential budgets on the error of Helfgott
Part IV page 431, display 16.21. The budgets are auxiliary estimates.
AI wrote the Lean code. Binary Goldbach is open.
-/

namespace LeanLab.HelfgottMajor.BookError819

open Real

/-- The conductor contribution of display 16.21 meets the quarter budget exactly
up to the following conductor cutoff. -/
theorem conductor_log_le_quarter_exp_iff (q : ℕ) (t : ℝ) (hq : q ≠ 0) :
    0.15 * log q + 3.389 ≤ exp (0.6 * t) / 4 ↔
      (q : ℝ) ≤ exp ((exp (0.6 * t) / 4 - 3.389) / 0.15) := by
  have hqpos : (0 : ℝ) < q := by exact_mod_cast Nat.pos_of_ne_zero hq
  rw [← log_le_iff_le_exp hqpos, le_div_iff₀ (by norm_num : (0 : ℝ) < 0.15)]
  constructor <;> intro h <;> linarith only [h]

/-- The full error of display 16.21 at height `t + 1` meets the half budget
exactly up to the following conductor cutoff. -/
theorem book_error_le_half_exp_iff (q : ℕ) [NeZero q] (t : ℝ) (ht : 100 ≤ t) :
    ZeroCount1623.bookError q (t + 1) ≤ exp (0.6 * t) / 2 ↔
      (q : ℝ) ≤ exp ((exp (0.6 * t) / 2 - 3.389) / 0.15) / (t + 1) := by
  have hqpos : (0 : ℝ) < q := by exact_mod_cast NeZero.pos q
  have htpos : 0 < t + 1 := by linarith only [ht]
  rw [ZeroCount1623.bookError, le_div_iff₀ htpos, ← log_le_iff_le_exp (mul_pos hqpos htpos),
    le_div_iff₀ (by norm_num : (0 : ℝ) < 0.15)]
  constructor <;> intro h <;> linarith only [h]

end LeanLab.HelfgottMajor.BookError819
