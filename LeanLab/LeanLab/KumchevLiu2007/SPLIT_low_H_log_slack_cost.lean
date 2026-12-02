/- AI wrote the Lean code. Goldbach is open. -/
import Mathlib

namespace LeanLab.KumchevLiu2007.Task768
open Real

/-- LEAF. Class EASY. P0088 page 8 display 33 and page 16 display 53.
An extra fixed power K in the cutoff costs exactly four K powers of the
logarithm in an enlargement to the shortest translated block. -/
theorem low_H_log_slack_cost {L : ℝ} (hL : 0 < L) (B K : ℝ) :
    (L ^ (B + K)) ^ (-4 : ℤ) * L ^ (4 * K) = (L ^ B) ^ (-4 : ℤ) := by
  rw [← Real.rpow_intCast, ← Real.rpow_intCast, ← Real.rpow_mul hL.le,
    ← Real.rpow_mul hL.le, ← Real.rpow_add hL]
  congr 1
  push_cast
  ring

end LeanLab.KumchevLiu2007.Task768
#print axioms LeanLab.KumchevLiu2007.Task768.low_H_log_slack_cost
