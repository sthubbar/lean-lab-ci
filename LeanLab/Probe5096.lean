/- Temporary probe to capture the Lean error when attempting to close the leaf_block0 coverage goal by `decide`.
This file is not part of the task and will be deleted. -/
import Mathlib

theorem probe_decide_cannot_close : ∀ (j : ℕ), j < 125000001 → False := by
  decide
