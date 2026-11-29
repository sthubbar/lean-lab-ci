/-
Kumchev and Liu 2007, arXiv 0801.0130.
AI wrote the Lean code. Goldbach is open.
-/
import LeanLab.KumchevLiu2007.BlockMajorModels628

namespace LeanLab.KumchevLiu2007.BlockSplit628

open Real Complex MeasureTheory LeanLab.KumchevLiu2007 Task556a Task556d
open scoped BigOperators Topology
attribute [local instance] Classical.propDecidable

/-- LEAF. Class MEDIUM. P0088 page 5 hypothesis A2.2 and page 15.
The corrected square defect of one character has bounded relative window
mean square. The principal model is subtracted without character support.
The cited prime and semiprime short interval distribution estimates are open. -/
theorem block_square_character_relative_energy :
    ∀ B : ℝ, 0 < B → ∀ ε : ℝ, 0 < ε → ε ≤ 7 / 18 →
      ∃ C X0 : ℝ, 0 < C ∧ ∀ X H : ℝ, X0 ≤ X →
        X ^ (7 / 18 + ε) * (Real.log X ^ B) ^ (-4 : ℤ) ≤ H →
        H ≤ windowY X ε * (Real.log X ^ B) ^ (-4 : ℤ) →
        ∀ q : ℕ, 1 ≤ q → (q : ℝ) ≤ Real.log X ^ B →
        ∀ χ : DirichletCharacter ℂ q, ∀ δ : ℝ, 0 < δ →
        δ ≤ (q : ℝ) * (H / Real.log X ^ B) / windowY X ε →
          (∫ t in windowY X ε / 4..windowY X ε,
              ‖∑ m ∈ (squareWindow (windowY X ε)).filter
                  (fun m : ℕ => t < (m : ℝ) ^ 2 ∧
                    (m : ℝ) ^ 2 ≤ t + δ * t),
                (roughWeight (windowY X ε ^ (1 / 4 : ℝ) * (Real.log X ^ B) ^ (-2 : ℤ)) m * χ m -
                  (if χ = 1 then ((f2Weight
                      (windowY X ε ^ (1 / 4 : ℝ) * (Real.log X ^ B) ^ (-2 : ℤ)) (m : ℝ) : ℝ) : ℂ)
                   else 0))‖ ^ 2) ≤
            C * ((q : ℝ) * (H / Real.log X ^ B)) ^ 2 * (Real.log X ^ B) ^ (-4 : ℤ) := by
  intro B hB ε hε hε'
  have h_main : ∃ C X0 : ℝ, 0 < C ∧ ∀ X H : ℝ, X0 ≤ X →
      X ^ (7 / 18 + ε) * (Real.log X ^ B) ^ (-4 : ℤ) ≤ H →
      H ≤ windowY X ε * (Real.log X ^ B) ^ (-4 : ℤ) →
      ∀ q : ℕ, 1 ≤ q → (q : ℝ) ≤ Real.log X ^ B →
      ∀ χ : DirichletCharacter ℂ q, ∀ δ : ℝ, 0 < δ →
      δ ≤ (q : ℝ) * (H / Real.log X ^ B) / windowY X ε →
        (∫ t in windowY X ε / 4..windowY X ε,
            ‖∑ m ∈ (squareWindow (windowY X ε)).filter
                (fun m : ℕ => t < (m : ℝ) ^ 2 ∧
                  (m : ℝ) ^ 2 ≤ t + δ * t),
            (roughWeight (windowY X ε ^ (1 / 4 : ℝ) * (Real.log X ^ B) ^ (-2 : ℤ)) m * χ m -
              (if χ = 1 then ((f2Weight
                  (windowY X ε ^ (1 / 4 : ℝ) * (Real.log X ^ B) ^ (-2 : ℤ)) (m : ℝ) : ℝ) : ℂ)
               else 0))‖ ^ 2) ≤
        C * ((q : ℝ) * (H / Real.log X ^ B)) ^ 2 * (Real.log X ^ B) ^ (-4 : ℤ) := by
    sorry
  exact h_main

end LeanLab.KumchevLiu2007.BlockSplit628