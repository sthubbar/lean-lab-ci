/-
P0088 page 15 display 52.
AI wrote the Lean code. Goldbach is open.
-/
import LeanLab.KumchevLiu2007.Eq33RouteD

namespace LeanLab.KumchevLiu2007.BlockSplit628

open MeasureTheory LeanLab.KumchevLiu2007 Task556a Eq33RouteD
open scoped BigOperators
attribute [local instance] Classical.propDecidable

/-- LEAF. Class EASY. P0088 page 2 display 5 and page 15 display 52.
On the interior of the upper interval, the square window includes every
term of the short sum. Restricting the nonnegative integral gives the bound
from the paper's interval with x equal to Y over two. -/
theorem upper_half_square_window_integral_le (Y H : ℝ)
    (hH : 0 ≤ H) (hhalf : H ≤ Y / 2) (c : ℕ → ℂ) :
    (∫ t in Y / 2..Y - H,
      ‖∑ m ∈ (squareWindow Y).filter
        (fun m : ℕ => t < (m : ℝ) ^ 2 ∧ (m : ℝ) ^ 2 ≤ t + H), c m‖ ^ 2) ≤
    ∫ t in Y / 2..Y,
      ‖∑ m ∈ (Finset.range (⌊Real.sqrt (3 * (Y / 2))⌋₊ + 1)).filter
        (fun m : ℕ => t < (m : ℝ) ^ 2 ∧ (m : ℝ) ^ 2 ≤ t + H), c m‖ ^ 2 := by
  let S := Finset.range (⌊Real.sqrt (3 * (Y / 2))⌋₊ + 1)
  let F (t : ℝ) := ‖∑ m ∈ S.filter
    (fun m : ℕ => t < (m : ℝ) ^ 2 ∧ (m : ℝ) ^ 2 ≤ t + H), c m‖ ^ 2
  have hab : Y / 2 ≤ Y - H := by linarith
  have he :
      (∫ t in Y / 2..Y - H,
        ‖∑ m ∈ (squareWindow Y).filter
          (fun m : ℕ => t < (m : ℝ) ^ 2 ∧ (m : ℝ) ^ 2 ≤ t + H), c m‖ ^ 2) =
        ∫ t in Y / 2..Y - H, F t := by
    refine intervalIntegral.integral_congr_Ioo_of_le hab (fun t ht => ?_)
    have hlow : Y / 2 < t := ht.1
    have hupp : t < Y - H := ht.2
    dsimp only [F, S]
    have hsets :
        (squareWindow Y).filter (fun m : ℕ => t < (m : ℝ) ^ 2 ∧ (m : ℝ) ^ 2 ≤ t + H) =
          (Finset.range (⌊Real.sqrt (3 * (Y / 2))⌋₊ + 1)).filter
            (fun m : ℕ => t < (m : ℝ) ^ 2 ∧ (m : ℝ) ^ 2 ≤ t + H) := by
      ext m
      simp only [squareWindow, Finset.mem_filter, Finset.mem_range]
      constructor
      · rintro ⟨-, hlt, hle⟩
        exact ⟨Nat.lt_succ_of_le (Nat.le_floor (Real.le_sqrt_of_sq_le (by linarith))), hlt, hle⟩
      · rintro ⟨-, hlt, hle⟩
        have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
        have hmY : (m : ℝ) < Real.sqrt Y := (Real.lt_sqrt hm0).mpr (by linarith)
        have hs : Real.sqrt Y / 2 = Real.sqrt (Y / 4) := by
          rw [Real.sqrt_div' _ (by norm_num : (0 : ℝ) ≤ 4), show Real.sqrt 4 = 2 by norm_num]
        have hmLo : Real.sqrt (Y / 4) ≤ m := by
          rw [← Real.sqrt_sq hm0]
          exact Real.sqrt_le_sqrt (by linarith)
        exact ⟨⟨Nat.lt_succ_of_le (Nat.le_floor hmY.le), hs.symm ▸ hmLo, hmY⟩, hlt, hle⟩
    rw [hsets]
  rw [he]
  exact intervalIntegral.integral_mono_interval le_rfl hab (by linarith)
    (Filter.Eventually.of_forall (fun t => by dsimp only [F, Pi.zero_apply]; positivity))
    (short_sum_sq_intervalIntegrable S c H (Y / 2) Y)

end LeanLab.KumchevLiu2007.BlockSplit628
