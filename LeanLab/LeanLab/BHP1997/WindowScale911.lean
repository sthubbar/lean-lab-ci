import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

namespace LeanLab.BHP1997

/-- P0069 page 43, Lemma 29, and page 52, displays 5.18 and 5.23.
The paper scale bounds the lab scale with factor 36 at the lower shift cutoff. -/
theorem short_window_scale_lower_bound {Y qQ z : ℝ} (hY : 0 < Y)
    (hqQ : 0 ≤ qQ) (hz : qQ / (6 * Y) ≤ z) :
    qQ ^ 2 * Y ≤ 36 * (z ^ 2 * Y ^ 3) := by
  have hprod : qQ ≤ z * (6 * Y) :=
    (div_le_iff₀ (mul_pos (by norm_num) hY)).mp hz
  calc
    qQ ^ 2 * Y ≤ (z * (6 * Y)) ^ 2 * Y :=
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hqQ hprod 2) hY.le
    _ = 36 * (z ^ 2 * Y ^ 3) := by ring

end LeanLab.BHP1997
