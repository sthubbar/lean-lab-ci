/-
Kumchev and Liu 2007, P0088 page 5 hypothesis A2.2 and page 15.
Leaf split out of SPLIT_SPLIT_leaf_block_square_semiprime_primitive_energy_leaf_block_square_semiprime_primitive_energy.lean
by the task12180 repair.
AI wrote the Lean code. Goldbach is open.
-/
import LeanLab.KumchevLiu2007.SPLIT_block_square_relative_width
import LeanLab.PNTSieve.BrunTitchmarsh

namespace LeanLab.KumchevLiu2007.BlockSplit628

open MeasureTheory Set Task556a Filter Real
open scoped BigOperators
attribute [local instance] Classical.propDecidable

/-- LEAF: P0088 page 5 hypothesis A2.2 and page 15, distinct-prime semiprime relative square energy for B at least three quarters. The full semiprime integral stays as principal model, with a primitive character of modulus from one to log X to the B. -/
theorem leaf_block_square_distinct_semiprime_primitive_energy_ge_three_quarters_t12180
    (B ε : ℝ) (hB : 0 < B) (hBig : 1 / 2 < B) (hBge : 3 / 4 ≤ B)
    (hε : 0 < ε) (hε' : ε ≤ 7 / 18) :
    ∃ C X0 : ℝ, 0 < C ∧ ∀ X : ℝ, X0 ≤ X →
      ∀ W : ℝ, windowY X ε ^ (5 / 8 : ℝ) ≤ W →
        W ≤ windowY X ε * (Real.log X ^ B) ^ (-4 : ℤ) →
      ∀ q : ℕ, 1 ≤ q → (q : ℝ) ≤ Real.log X ^ B →
      ∀ χ : DirichletCharacter ℂ q, χ.IsPrimitive →
      ∀ δ : ℝ, 0 < δ → windowY X ε ^ (3 / 5 : ℝ) ≤ δ * windowY X ε →
        δ ≤ W / windowY X ε →
        relativeSquareEnergy (windowY X ε) δ
          (fun m => ((if IsSquare m then 0 else blockSquareSemiprimeWeight X B ε m) -
            (if χ = 1 then ((f2Weight (Task506b.z0 X B ε) (m : ℝ) -
                1 / Real.log (m : ℝ) : ℝ) : ℂ) else 0)) * χ m) ≤
          C * W ^ 2 * (Real.log X ^ B) ^ (-4 : ℤ) := by
  sorry

end LeanLab.KumchevLiu2007.BlockSplit628
