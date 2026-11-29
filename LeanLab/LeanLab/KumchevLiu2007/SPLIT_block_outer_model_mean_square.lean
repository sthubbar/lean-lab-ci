/-
Kumchev and Liu 2007, arXiv 0801.0130.
AI wrote the Lean code. Goldbach is open.
-/
import LeanLab.KumchevLiu2007.BlockMajorModels628

namespace LeanLab.KumchevLiu2007.BlockSplit628

open Real Complex MeasureTheory LeanLab.KumchevLiu2007 Task556a Task556d
open scoped BigOperators Topology
attribute [local instance] Classical.propDecidable

/-- LEAF. Class MEDIUM. P0088 page 6 display 24.
Control the mean square of the square model on the major arcs outside the
inner arcs. Use the local quadratic decay and reduced Gauss moment.
The weaker saving P to the minus one half suffices. -/
theorem block_outer_model_mean_square :
    ∀ B : ℝ, 0 < B → ∀ ε : ℝ, 0 < ε → ε ≤ 7 / 18 →
      ∃ C X0 : ℝ, 0 < C ∧ ∀ X H : ℝ, X0 ≤ X →
        X ^ (7 / 18 + ε) * (Real.log X ^ B) ^ (-4 : ℤ) ≤ H →
        H ≤ windowY X ε * (Real.log X ^ B) ^ (-4 : ℤ) →
        (∫ α in Set.Ioc (0 : ℝ) 1 ∩
            (majorArcs H (Real.log X ^ B) \
              majorArcs (windowY X ε * (Real.log X ^ B) ^ (-2 : ℤ)) (Real.log X ^ B)),
          ‖S2star (windowY X ε) H (Real.log X ^ B) α‖ ^ 2) ≤
          C * (Real.log X ^ B) ^ (-(1 / 2 : ℝ)) := by
  sorry

end LeanLab.KumchevLiu2007.BlockSplit628
