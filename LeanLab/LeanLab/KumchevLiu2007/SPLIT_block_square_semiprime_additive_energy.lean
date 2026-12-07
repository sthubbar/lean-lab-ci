import LeanLab.KumchevLiu2007.SPLIT_block_square_additive_transfer

/-!
Kumchev and Liu 2007, P0088 page 5 hypothesis A2.2 and page 15, the semiprime
part of the rough weight. The relative window energy reduces to fixed window
lengths from delta Y to three delta Y, as in Liu and Zhan 1997 Lemma 5.1 on
pages 388 and 389, by relativeSquareEnergy_le_additive.
AI wrote the Lean code. Goldbach is open.
-/

namespace LeanLab.KumchevLiu2007.BlockSplit628

open Task556a

/-- LEAF: P0088 page 5 hypothesis A2.2 for the semiprime part of lambda0 on page 15. Class HARD.
CITED. Page 15 states that the methods of Huxley's theorem on primes in short
intervals establish A2.2 for lambda0 with the f2 of that page, the second term
of f2 accounting for the products p1 p2 with z0 at most p1 at most p2. Fixed window
form: for one primitive character, the semiprime defect against the integral
term of f2 has mean square over t from Y/4 to Y, with windows of length u in
m squared, at most C W^2 times the minus fourth power of log X ^ B. The fixed
length form is the one of Liu and Zhan Lemma 5.1, pages 388 and 389. -/
theorem leaf_block_square_semiprime_additive_energy (B ε : ℝ)
    (hB : 0 < B) (hε : 0 < ε) (hε' : ε ≤ 7 / 18) :
    ∃ C X0 : ℝ, 0 < C ∧ ∀ X : ℝ, X0 ≤ X →
      ∀ W : ℝ, windowY X ε ^ (5 / 8 : ℝ) ≤ W →
        W ≤ windowY X ε * (Real.log X ^ B) ^ (-4 : ℤ) →
      ∀ q : ℕ, 1 ≤ q → (q : ℝ) ≤ Real.log X ^ B →
      ∀ χ : DirichletCharacter ℂ q, χ.IsPrimitive →
      ∀ u : ℝ, windowY X ε ^ (3 / 5 : ℝ) ≤ u → u ≤ 3 * W →
        additiveSquareEnergy (windowY X ε) u
          (squareCharacterCoefficient χ (blockSquareSemiprimeWeight X B ε)
            (fun m => ((f2Weight (Task506b.z0 X B ε) (m : ℝ) -
                1 / Real.log (m : ℝ) : ℝ) : ℂ))) ≤ C * W ^ 2 * (Real.log X ^ B) ^ (-4 : ℤ) := by
  sorry

/-- P0088 page 5 hypothesis A2.2 and page 15. The relative semiprime energy
of leaf_block_square_semiprime_primitive_energy, from the fixed window leaf
and relativeSquareEnergy_le_additive. Every length from delta Y to three
delta Y lies between Y ^ (3/5) and three W. -/
theorem block_square_semiprime_primitive_energy_of_additive (B ε : ℝ)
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
  obtain ⟨C, X0, hC, h⟩ := leaf_block_square_semiprime_additive_energy B ε hB hε hε'
  refine ⟨8 * C, max X0 1, by positivity, ?_⟩
  intro X hX W hW1 hW2 q hq1 hq2 χ hχ δ hδ hδ1 hδ2
  have hX1 : 1 ≤ X := (le_max_right _ _).trans hX
  have hY : 0 < windowY X ε := by
    unfold windowY
    exact Real.rpow_pos_of_pos (by linarith) _
  have hδW : δ * windowY X ε ≤ W := (le_div_iff₀ hY).mp hδ2
  have hfix := fun u (hu : u ∈ Set.Icc (δ * windowY X ε) (3 * (δ * windowY X ε))) =>
    h X ((le_max_left _ _).trans hX) W hW1 hW2 q hq1 hq2 χ hχ u (hδ1.trans hu.1)
      (hu.2.trans (by linarith))
  have := relativeSquareEnergy_le_additive hY hδ _ hfix
  calc _ ≤ 8 * (C * W ^ 2 * (Real.log X ^ B) ^ (-4 : ℤ)) := this
    _ = 8 * C * W ^ 2 * (Real.log X ^ B) ^ (-4 : ℤ) := by ring

end LeanLab.KumchevLiu2007.BlockSplit628
