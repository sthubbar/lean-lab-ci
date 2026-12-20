/-
Restore the open short interval leaf at a path inside KumchevLiu2007.
AI wrote the Lean code. Goldbach is open.
-/
import LeanLab.KumchevLiu2007.PrimeShortIntervalCharacter_Leaves

namespace LeanLab.Task5823

open Real Complex MeasureTheory LeanLab.KumchevLiu2007 Task556a Task556d
open scoped BigOperators Topology
attribute [local instance] Classical.propDecidable

/-- LEAF: P0088 page 15. The short interval Siegel Walfisz theorem
for primitive nonprincipal characters of logarithmically bounded conductor.
This is the previously merged leaf from commit a742fdc5d3. -/
theorem primitive_psi_short_leaf :
    ∀ A : ℝ, 0 < A → ∀ B : ℝ, 0 < B → ∀ ε : ℝ, 0 < ε → ε ≤ 7 / 18 →
    ∃ C X0 : ℝ, 0 < C ∧ ∀ X : ℝ, X0 ≤ X →
      ∀ d : ℕ, 1 ≤ d → (d : ℝ) ≤ Real.log X ^ B →
      ∀ ψ : DirichletCharacter ℂ d, ψ.IsPrimitive → ψ ≠ 1 → ∀ u v : ℝ,
        X - windowY X ε ≤ u → u ≤ v → v ≤ X →
        ‖∑ m ∈ (Finset.range (⌊X⌋₊ + 1)).filter (fun m : ℕ => u ≤ (m : ℝ) ∧ (m : ℝ) < v),
          (((ArithmeticFunction.vonMangoldt m : ℝ) : ℂ) * ψ m)‖ ≤
          C * windowY X ε * Real.log X ^ (-A) := by
  sorry

end LeanLab.Task5823
