import LeanLab.KumchevLiu2007.SPLIT_SPLIT_leaf_block_square_semiprime_primitive_energy_leaf_block_square_semiprime_primitive_energy

/-!
Kumchev and Liu 2007, P0088. AI wrote the Lean code. Goldbach is open.
-/

namespace LeanLab.KumchevLiu2007.BlockSplit628

open Task556a

/-- LEAF. Class MEDIUM. P0088 page 5 hypothesis A2.2 and page 15.
CITED. The semiprime defect has the relative window mean square bound for one
primitive character. Use the integral term of the page 15 model.
The short interval prime convolution estimate is cited on that page. -/
theorem leaf_block_square_semiprime_primitive_energy (B ε : ℝ)
    (hB : 0 < B) (hε : 0 < ε) (hε' : ε ≤ 7 / 18) :
    ∃ C X0 : ℝ, 0 < C ∧ ∀ X : ℝ, X0 ≤ X →
      ∀ W : ℝ, windowY X ε ^ (5 / 8 : ℝ) ≤ W →
        W ≤ windowY X ε * (Real.log X ^ B) ^ (-4 : ℤ) →
      ∀ q : ℕ, 1 ≤ q → (q : ℝ) ≤ Real.log X ^ B →
      ∀ χ : DirichletCharacter ℂ q, χ.IsPrimitive →
      ∀ δ : ℝ, 0 < δ → windowY X ε ^ (3 / 5 : ℝ) ≤ δ * windowY X ε →
        δ ≤ W / windowY X ε →
        relativeSquareEnergy (windowY X ε) δ
          (squareCharacterCoefficient χ (blockSquareSemiprimeWeight X B ε)
            (fun m => ((f2Weight (Task506b.z0 X B ε) (m : ℝ) -
                1 / Real.log (m : ℝ) : ℝ) : ℂ))) ≤ C * W ^ 2 * (Real.log X ^ B) ^ (-4 : ℤ) := by
  exact block_square_semiprime_primitive_energy_of_distinct B ε hB hε hε'
    (fun hBig => leaf_block_square_distinct_semiprime_primitive_energy B ε hB hBig hε hε')

end LeanLab.KumchevLiu2007.BlockSplit628
