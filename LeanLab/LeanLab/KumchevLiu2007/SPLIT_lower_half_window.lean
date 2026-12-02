/-
Kumchev and Liu 2007, arXiv 0801.0130.
AI wrote the Lean code. Goldbach is open.
-/
import LeanLab.KumchevLiu2007.InteriorHalvesAux

namespace LeanLab.KumchevLiu2007.BlockSplit628

open Real Task556a
open scoped Classical

/-- P0088 page 11 Lemma 3.4 and page 15 display 52.
For t in the lower half and H at most Y over four, the square condition
forces the entire sum into the paper window. -/
theorem lower_half_filter_eq (Y H t : ℝ) (hY : 0 < Y) (hH : H ≤ Y / 4)
    (ht₁ : Y / 4 ≤ t) (ht₂ : t ≤ Y / 2) :
    (squareWindow Y).filter (fun n : ℕ => t < (n : ℝ) ^ 2 ∧ (n : ℝ) ^ 2 ≤ t + H) =
      (Finset.range (⌊Real.sqrt (3 * (Y / 4))⌋₊ + 1)).filter
        (fun n : ℕ => t < (n : ℝ) ^ 2 ∧ (n : ℝ) ^ 2 ≤ t + H) := by
  ext n
  simp only [Finset.mem_filter, Finset.mem_range]
  by_cases hw : t < (n : ℝ) ^ 2 ∧ (n : ℝ) ^ 2 ≤ t + H
  · simp only [hw, and_true]
    have hUpper : (n : ℝ) ≤ Real.sqrt (3 * (Y / 4)) :=
      Real.le_sqrt_of_sq_le (by linarith [hw.2])
    have hUpperY : (n : ℝ) < Real.sqrt Y := by
      apply hUpper.trans_lt
      exact Real.sqrt_lt_sqrt (by positivity) (by linarith)
    have hLowerY : Real.sqrt Y / 2 ≤ (n : ℝ) := by
      have hlo := Real.le_sqrt_of_sq_le (x := Real.sqrt Y / 2) (y := (n : ℝ) ^ 2)
        (by nlinarith [Real.sq_sqrt hY.le, hw.1])
      simpa only [Real.sqrt_sq (Nat.cast_nonneg n)] using hlo
    refine iff_of_true ?_ (Nat.lt_succ_of_le (Nat.le_floor hUpper))
    unfold squareWindow
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr
      (Nat.lt_succ_of_le (Nat.le_floor hUpperY.le)), hLowerY, hUpperY⟩
  · simp [hw]

end LeanLab.KumchevLiu2007.BlockSplit628
