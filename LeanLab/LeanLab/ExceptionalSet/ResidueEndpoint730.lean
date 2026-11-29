import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Data.Int.ModEq
import Mathlib.Algebra.Order.Archimedean.Real.Basic

/-!
P0082 page 360, the sentence before display 16.
The literal fractional part at the upper endpoint makes the interval empty for modulus one.
The floor residue lemma in Progressions465 uses the unreduced upper endpoint.
AI wrote the Lean code. Binary Goldbach is open.
-/

namespace LeanLab.ExceptionalSet.U1539

/-- P0082 page 360, before display 16. Modulus one and residue zero satisfy the congruence
and refute the interval condition with fractional parts at both endpoints. -/
theorem printed_residue_endpoint_counterexample (x : ℝ) :
    Int.ModEq 1 ⌊x⌋ 0 ∧
      ¬ (Int.fract (0 / 1 : ℝ) ≤ Int.fract (x / 1) ∧
        Int.fract (x / 1) < Int.fract ((0 + 1) / 1 : ℝ)) := by
  refine ⟨Int.modEq_one, fun h => ?_⟩
  have hlt : Int.fract (x / 1) < 0 := by simpa only [zero_add, div_one, Int.fract_one] using h.2
  exact (not_lt_of_ge (Int.fract_nonneg _)) hlt

end LeanLab.ExceptionalSet.U1539
