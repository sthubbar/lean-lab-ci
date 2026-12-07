import LeanLab.KumchevLiu2007.SPLIT_block_square_prime_vonMangoldt_energy

/-!
Kumchev and Liu 2007, P0088. AI wrote the Lean code. Goldbach is open.
-/

namespace LeanLab.KumchevLiu2007.BlockSplit628

open Task556a

/-- LEAF. Class MEDIUM. P0088 page 5 hypothesis A2.2 and page 15.
CITED. The corrected prime defect has the fixed window mean square bound
for one primitive character. Liu and Zhan Lemma 5.1 on pages 388 and 389
is the cited estimate before removal of the von Mangoldt weight. -/
theorem leaf_block_square_prime_primitive_energy (B ε : ℝ)
    (hB : 0 < B) (hε : 0 < ε) (hε' : ε ≤ 7 / 18) :
    ∃ C X0 : ℝ, 0 < C ∧ ∀ X : ℝ, X0 ≤ X →
      ∀ W : ℝ, windowY X ε ^ (5 / 8 : ℝ) ≤ W →
        W ≤ windowY X ε * (Real.log X ^ B) ^ (-4 : ℤ) →
      ∀ q : ℕ, 1 ≤ q → (q : ℝ) ≤ Real.log X ^ B →
      ∀ χ : DirichletCharacter ℂ q, χ.IsPrimitive →
      ∀ u : ℝ, windowY X ε ^ (3 / 5 : ℝ) ≤ u → u ≤ 3 * W →
        additiveSquareEnergy (windowY X ε) u
          (squareCharacterCoefficient χ (blockSquarePrimeWeight X B ε)
            (fun m => ((1 / Real.log (m : ℝ) : ℝ) : ℂ))) ≤ C * W ^ 2 * (Real.log X ^ B) ^ (-4 : ℤ) :=
  -- Split: Liu and Zhan Lemma 5.1 leaf plus removal of the von Mangoldt weight.
  block_square_prime_primitive_energy_of_parts B ε hB hε hε'

end LeanLab.KumchevLiu2007.BlockSplit628
