import LeanLab.HelfgottMajor.ContourKernel669
import LeanLab.HelfgottMajor.S16LargeSide

/-!
Compare the two printed saddle coefficients at the right edge of the strip.
AI wrote the Lean code. Binary Goldbach is open.
-/

namespace LeanLab.HelfgottMajor
open Real

/-- LEAF. Class EASY. P0014 page 10, display 3.2, compared with
Helfgott Part IV page 380, display 15.1. At real part one, the main term
alone in the P0014 estimate exceeds the full later book envelope
throughout the height range needed by Lemma 4.5. -/
theorem book_contour_main_term_gap (δ t : ℝ) (hδ : δ ≠ 0) (ht : 100 ≤ t) :
    S16LargeSide.bookEnv δ t <
      Decomp511a.mainCoefficient 1 t δ * exp (-BookE.E (t / (π * δ) ^ 2) * t) := by
  have ht0 : 0 < t := by linarith
  let w := √t / (2 * π * |δ|)
  have hw : 0 < w := by dsimp [w]; positivity
  have hm : 0 < min 1 w := lt_min one_pos hw
  have hM : 4 * min 1 w ≤ Decomp511a.mainCoefficient 1 t δ := by
    unfold Decomp511a.mainCoefficient
    simp only [sub_self, rpow_zero, max_self, mul_one]
    rw [mul_div_assoc]
    change 4 * min 1 w ≤ min 2 (3.3 * w) * (1 + 1)
    have hL : 2 * min 1 w ≤ 2 := by linarith only [min_le_left (1 : ℝ) w]
    have hR : 2 * min 1 w ≤ 3.3 * w := by linarith only [min_le_right (1 : ℝ) w, hw]
    linarith only [le_min hL hR]
  have hF : 1 + 5.6 / t ≤ (1.056 : ℝ) := by
    have h := div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 5.6)
      (by norm_num : (0 : ℝ) < 100) ht
    linarith
  have hroot : √(2 * π) ≤ (3 : ℝ) :=
    sqrt_le_iff.mpr ⟨by norm_num, by linarith [pi_lt_four]⟩
  have hB : (1 + 5.6 / t) * √(2 * π) < 4 :=
    (mul_le_mul hF hroot (sqrt_nonneg _) (by norm_num)).trans_lt (by norm_num)
  let Z := exp (-BookE.E (t / (π * δ) ^ 2) * t)
  have hZ : 0 < Z := exp_pos _
  calc
    S16LargeSide.bookEnv δ t = ((1 + 5.6 / t) * √(2 * π)) * min 1 w * Z := by
      unfold S16LargeSide.bookEnv
      change (1 + 5.6 / t) * (√(2 * π) * min 1 w) * Z = _
      ring
    _ < (4 * min 1 w) * Z := (mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_right hB hm) hZ)
    _ ≤ _ := mul_le_mul_of_nonneg_right hM hZ.le

end LeanLab.HelfgottMajor
