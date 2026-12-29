
/-
AI wrote this Lean code for CODEX task933.
P0037 Section 5.2 page 212. This numerical check concerns a regenerated certificate.
Binary Goldbach is open.
-/
import Mathlib.Data.Nat.Basic

namespace LeanLab.DtRS1998.Task933

/-- A step in the default curve certificate for the offset 96087 passes the
usual fourth-root size condition but fails our stronger square-root condition. -/
theorem offset96087_default_size :
    (4813150488806562568062091 : ℕ) < 1481179 ^ 4 ∧
    (1481180 : ℕ) ^ 2 < 2295824905483 ∧
    (2295824905483 - 2 : ℕ) ^ 2 ≤ 4 * 4813150488806562568062091 := by
  decide +kernel

#print axioms offset96087_default_size

end LeanLab.DtRS1998.Task933
