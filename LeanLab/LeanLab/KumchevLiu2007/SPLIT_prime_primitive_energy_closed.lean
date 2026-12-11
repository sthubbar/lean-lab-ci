/-
P0088 page 5 hypothesis A2.2 and page 15, the prime primitive energy
`leaf_block_square_prime_primitive_energy`, restated with the weight removal step closed by the
burst-20261210 S6 proof `prime_weight_removal_closed`. What remains is exactly the cited Liu and
Zhan 1997 Lemma 5.1, pages 388 and 389, `leaf_block_square_vonMangoldt_primitive_energy`, whose
proof is omitted in the source, after Saffari and Vaughan Lemma 6. This file has no sorry of its
own. burst-20261210 S6. AI wrote the Lean code. Goldbach is open.
-/
import LeanLab.KumchevLiu2007.SPLIT_prime_weight_removal_closed
import LeanLab.KumchevLiu2007.SPLIT_leaf_block_square_prime_primitive_energy

namespace LeanLab.KumchevLiu2007.BlockSplit628.S6Closed

open LeanLab.KumchevLiu2007.BlockSplit628
open Task556a

/-- P0088 page 5 hypothesis A2.2 and page 15, the exact statement of
`leaf_block_square_prime_primitive_energy`. CONDITIONAL ON the cited Liu and Zhan Lemma 5.1 leaf
`leaf_block_square_vonMangoldt_primitive_energy` only; the weight removal is no longer an input. -/
theorem prime_primitive_energy_closed (B ε : ℝ)
    (hB : 0 < B) (hε : 0 < ε) (hε' : ε ≤ 7 / 18) :
    ∃ C X0 : ℝ, 0 < C ∧ ∀ X : ℝ, X0 ≤ X →
      ∀ W : ℝ, windowY X ε ^ (5 / 8 : ℝ) ≤ W →
        W ≤ windowY X ε * (Real.log X ^ B) ^ (-4 : ℤ) →
      ∀ q : ℕ, 1 ≤ q → (q : ℝ) ≤ Real.log X ^ B →
      ∀ χ : DirichletCharacter ℂ q, χ.IsPrimitive →
      ∀ u : ℝ, windowY X ε ^ (3 / 5 : ℝ) ≤ u → u ≤ 3 * W →
        additiveSquareEnergy (windowY X ε) u
          (squareCharacterCoefficient χ (blockSquarePrimeWeight X B ε)
            (fun m => ((1 / Real.log (m : ℝ) : ℝ) : ℂ))) ≤
          C * W ^ 2 * (Real.log X ^ B) ^ (-4 : ℤ) := by
  obtain ⟨C1, X1, hC1, h1⟩ := leaf_block_square_vonMangoldt_primitive_energy B ε hB hε hε'
  obtain ⟨C2, X2, hC2, h2⟩ := prime_weight_removal_closed B ε hB hε hε'
  refine ⟨C2 * (9 * C1 + 1), max (max X1 X2) 2, by positivity, ?_⟩
  intro X hX W hW1 hW2 q hq1 hq2 χ hχ u hu1 hu2
  have hx1 : X1 ≤ X := (le_max_left _ _).trans ((le_max_left _ _).trans hX)
  have hx2 : X2 ≤ X := (le_max_right _ _).trans ((le_max_left _ _).trans hX)
  have hX2 : 2 ≤ X := (le_max_right _ _).trans hX
  have hL : 0 < Real.log X := Real.log_pos (by linarith)
  have hL2 : 0 < Real.log X ^ 2 := by positivity
  set P := (Real.log X ^ B) ^ (-4 : ℤ) with hPdef
  have hP : 0 ≤ P := zpow_nonneg (Real.rpow_nonneg hL.le _) _
  have hY0 : 0 ≤ windowY X ε := Real.rpow_nonneg (by linarith) _
  have hu0 : 0 ≤ u := (Real.rpow_nonneg hY0 _).trans hu1
  have huW : u ^ 2 ≤ 9 * W ^ 2 := by nlinarith
  have hA := h1 X hx1 W hW1 hW2 q hq1 hq2 χ hχ u hu1 hu2
  have hR := h2 X hx2 W hW1 hW2 q hq1 hq2 χ hχ u hu1 hu2
  have hdiv : additiveSquareEnergy (windowY X ε) u
      (squareCharacterCoefficient χ
        (fun m => ((ArithmeticFunction.vonMangoldt m : ℝ) : ℂ)) (fun _ => 1)) /
        Real.log X ^ 2 ≤ C1 * u ^ 2 * P := by
    rw [div_le_iff₀ hL2]
    exact hA
  calc _ ≤ C2 * (C1 * u ^ 2 * P + W ^ 2 * P) := hR.trans
        (mul_le_mul_of_nonneg_left (by linarith) hC2.le)
    _ ≤ C2 * (C1 * (9 * W ^ 2) * P + W ^ 2 * P) := by
        gcongr
    _ = C2 * (9 * C1 + 1) * W ^ 2 * P := by ring

/-- The twin check against the KG1 LEAF. -/
example : type_of% @prime_primitive_energy_closed =
    type_of% @leaf_block_square_prime_primitive_energy := rfl

end LeanLab.KumchevLiu2007.BlockSplit628.S6Closed

#print axioms LeanLab.KumchevLiu2007.BlockSplit628.S6Closed.prime_primitive_energy_closed
