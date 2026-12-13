/-
P0088 page 5 hypothesis A2.2 and page 15, the semiprime defect for one primitive character in the
relative window form, `leaf_block_square_semiprime_primitive_energy`. The S5 step from the fixed
window energy to the relative window energy through `relativeSquareEnergy_le_additive`, fed by
the S6 theorem `semiprime_fixed_energy_of_discrete`, so that the only input left is the HARD
discrete convolution leaf `S7Semiprime.leaf_semiprime_fixed_energy_discrete`.
burst-20261211 S6 p2. AI wrote the Lean code. Goldbach is open.
-/
import LeanLab.KumchevLiu2007.SPLIT_semiprime_density_wire

namespace LeanLab.KumchevLiu2007.BlockSplit628.S6Closed

open LeanLab.KumchevLiu2007.BlockSplit628
open Task556a

/-- P0088 page 5 hypothesis A2.2, the exact statement of
`leaf_block_square_semiprime_primitive_energy`, from the fixed window energy
`S6Density.semiprime_fixed_energy_of_discrete` by `relativeSquareEnergy_le_additive`, with
constant 8 C. CONDITIONAL ON `S7Semiprime.leaf_semiprime_fixed_energy_discrete` only. -/
theorem semiprime_primitive_energy_of_discrete (B ε : ℝ)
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
  obtain ⟨C, X1, hC, h⟩ := S6Density.semiprime_fixed_energy_of_discrete B ε hB hε hε'
  refine ⟨8 * C, max X1 1, by positivity, ?_⟩
  intro X hX W hW1 hW2 q hq1 hq2 χ hχ δ hδ hδlo hδmax
  have hx1 : X1 ≤ X := (le_max_left _ _).trans hX
  have hX0 : 0 < X := lt_of_lt_of_le one_pos ((le_max_right _ _).trans hX)
  have hY0 : 0 < windowY X ε := Real.rpow_pos_of_pos hX0 _
  have hδW : δ * windowY X ε ≤ W := (le_div_iff₀ hY0).mp hδmax
  have key := relativeSquareEnergy_le_additive hY0 hδ
    (squareCharacterCoefficient χ (blockSquareSemiprimeWeight X B ε)
      (fun m => ((f2Weight (Task506b.z0 X B ε) (m : ℝ) - 1 / Real.log (m : ℝ) : ℝ) : ℂ)))
    (M := C * W ^ 2 * (Real.log X ^ B) ^ (-4 : ℤ)) (fun u hu =>
      h X hx1 W hW1 hW2 q hq1 hq2 χ hχ u (hδlo.trans hu.1)
        (hu.2.trans (mul_le_mul_of_nonneg_left hδW (by norm_num))))
  calc _ ≤ 8 * (C * W ^ 2 * (Real.log X ^ B) ^ (-4 : ℤ)) := key
    _ = 8 * C * W ^ 2 * (Real.log X ^ B) ^ (-4 : ℤ) := by ring

/-- The twin check against the S5 leaf. -/
example : type_of% @semiprime_primitive_energy_of_discrete =
    type_of% @leaf_block_square_semiprime_primitive_energy := rfl

end LeanLab.KumchevLiu2007.BlockSplit628.S6Closed

#print axioms LeanLab.KumchevLiu2007.BlockSplit628.S6Closed.semiprime_primitive_energy_of_discrete
