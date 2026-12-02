import LeanLab.HelfgottMajor.BookTailLowRatio757
import LeanLab.HelfgottMajor.BookTailHighRatio757

/-!
The endpoint errors in Helfgott Part I displays 3.63 and 3.95,
compared with the density used in Major arcs page 41.
AI wrote the Lean code. Binary Goldbach is open.
-/

namespace LeanLab.HelfgottMajor.BookTail757
open Real S16LargeSide S16LargeNumeric

/-- The two boundary coefficients fit a common logarithmic budget above height 100. -/
theorem book_tail_boundary_error_le (q : ℕ) [NeZero q] {T : ℝ} (hT : 100 ≤ T) :
    max (2 * ZeroCount1623.bookError q T) (2 * (0.17 * log ((q : ℝ) * T) + 2)) ≤
      4.2 * log ((q : ℝ) * T / (2 * π)) := by
  have hT0 : 0 < T := by linarith
  have hq : (1 : ℝ) ≤ q := by exact_mod_cast NeZero.one_le
  have hq0 : 0 < (q : ℝ) := by linarith
  have hqT : T ≤ (q : ℝ) * T := by simpa using mul_le_mul_of_nonneg_right hq hT0.le
  have hexp : exp 2 = exp 1 * exp 1 := by
    rw [show (2 : ℝ) = 1 + 1 by norm_num, exp_add]
  have hL : 2 ≤ log ((q : ℝ) * T / (2 * π)) := by
    apply (le_log_iff_exp_le (by positivity)).2
    rw [le_div_iff₀ (by positivity)]
    have he : exp 2 ≤ 9 := by
      rw [hexp]
      exact (mul_le_mul (le_of_lt exp_one_lt_three) (le_of_lt exp_one_lt_three)
        (exp_pos _).le (by norm_num)).trans (by norm_num)
    calc
      _ ≤ 9 * (2 * π) := mul_le_mul_of_nonneg_right he (by positivity)
      _ ≤ T := by linarith [pi_lt_four]
      _ ≤ _ := hqT
  have hπ : log (2 * π) ≤ 2 := by
    apply (log_le_iff_le_exp (by positivity)).2
    rw [hexp]
    calc
      _ ≤ (2.7 : ℝ) * 2.7 := by linarith [pi_lt_d2]
      _ ≤ _ := mul_le_mul (by linarith [exp_one_gt_d9]) (by linarith [exp_one_gt_d9])
        (by norm_num) (exp_pos _).le
  have hlog : log ((q : ℝ) * T) = log ((q : ℝ) * T / (2 * π)) + log (2 * π) := by
    rw [log_div (by positivity) (by positivity)]
    ring
  rw [max_le_iff, ZeroCount1623.bookError, hlog]
  constructor <;> linarith

/-- The scalar comparison holds in both outer ratio ranges. -/
theorem large_scalar_of_outer_ratio (q : ℕ) [NeZero q] (δ T B : ℝ)
    (hδ : δ ≠ 0) (hT : max (4 * π ^ 2 * |δ|) 100 ≤ T)
    (hr : T ≤ (π * δ) ^ 2 ∨ 2 * (π * δ) ^ 2 ≤ T)
    (hB : 2 * B ≤ 4.2 * log ((q : ℝ) * T / (2 * π))) :
    let L := log ((q : ℝ) * T / (2 * π))
    let a := 0.1065 / (π * δ) ^ 2
    bookEnv δ T * (L / (2 * π * rateMain q δ T) + 1 / (4 * T * rateInv δ T)) +
      2 * bookEnv δ T * B ≤
      (4.226 - 1 / 10 ^ 6) * (exp (-0.1598 * T) * L / (2 * π * 0.1598)) +
        4.226 * (exp (-a * T ^ 2) * (L / (2 * π)) *
          ((1 - 1 / (2 * a * T ^ 2)) / (2 * a * T))) := by
  dsimp only
  have hT100 : 100 ≤ T := (le_max_right _ _).trans hT
  have hT0 : 0 < T := by linarith
  have hL : 0 ≤ log ((q : ℝ) * T / (2 * π)) := by
    apply log_nonneg
    rw [le_div_iff₀ (by positivity), one_mul]
    have hq : (1 : ℝ) ≤ q := by exact_mod_cast NeZero.one_le
    have hqT : T ≤ (q : ℝ) * T := by simpa using mul_le_mul_of_nonneg_right hq hT0.le
    linarith [pi_lt_four]
  rcases hr with hlow | hhigh
  · apply (large_scalar_gauss_of_low_ratio q δ T B hδ hT hlow hB).trans
    apply le_add_of_nonneg_left
    exact mul_nonneg (by norm_num) (by positivity)
  · apply (large_scalar_exp_of_high_ratio q δ T B hδ hT100 hhigh hB).trans
    apply le_add_of_nonneg_right
    have hR : 2 ≤ T / (π * δ) ^ 2 := (le_div_iff₀ (by positivity)).2 hhigh
    have hProd : 1 ≤ 2 * (0.1065 / (π * δ) ^ 2) * T ^ 2 := by
      have hs := mul_le_mul_of_nonneg_right hR hT0.le
      rw [show 2 * (0.1065 / (π * δ) ^ 2) * T ^ 2 = 0.213 * ((T / (π * δ) ^ 2) * T) by ring]
      linarith
    have hpart : 0 ≤ 1 - 1 / (2 * (0.1065 / (π * δ) ^ 2) * T ^ 2) := by
      rw [sub_nonneg, div_le_one (by positivity)]
      exact hProd
    positivity

end LeanLab.HelfgottMajor.BookTail757
