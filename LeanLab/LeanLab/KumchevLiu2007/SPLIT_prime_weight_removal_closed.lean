/-
P0088 page 15, the removal of the von Mangoldt weight in the prime part of the rough weight,
`leaf_block_square_prime_weight_removal`, closed without sorry by the burst-20261210 S6 proofs of
`leaf_weight_removal_prime_powers` and `leaf_weight_removal_log_freeze` and the S5 proof of
`leaf_weight_removal_small_primes`. The assembly repeats that of
`prime_weight_removal_of_parts` and `weight_removal_remainder_of_parts` with the proved inputs.
burst-20261210 S6. AI wrote the Lean code. Goldbach is open.
-/
import LeanLab.KumchevLiu2007.SPLIT_weight_removal_prime_powers_parts
import LeanLab.KumchevLiu2007.SPLIT_weight_removal_log_freeze_parts

namespace LeanLab.KumchevLiu2007.BlockSplit628.S6Closed

open LeanLab.KumchevLiu2007.BlockSplit628
open LeanLab.KumchevLiu2007.BlockSplit628.S5WeightRemoval
open Real MeasureTheory Task556a
open scoped BigOperators
attribute [local instance] Classical.propDecidable

/-- P0088 page 15, the remainder `leaf_weight_removal_remainder`, from the S6 proof of the prime
powers term and the S5 proof of the small primes term, by `wr_pointwise` and the energy triangle
inequality. No sorry. -/
theorem weight_removal_remainder_closed (B ε : ℝ)
    (hB : 0 < B) (hε : 0 < ε) (hε' : ε ≤ 7 / 18) :
    ∃ C X0 : ℝ, 0 < C ∧ ∀ X : ℝ, X0 ≤ X →
      ∀ W : ℝ, windowY X ε ^ (5 / 8 : ℝ) ≤ W →
        W ≤ windowY X ε * (Real.log X ^ B) ^ (-4 : ℤ) →
      ∀ q : ℕ, 1 ≤ q → (q : ℝ) ≤ Real.log X ^ B →
      ∀ χ : DirichletCharacter ℂ q, χ.IsPrimitive →
      ∀ u : ℝ, windowY X ε ^ (3 / 5 : ℝ) ≤ u → u ≤ 3 * W →
        additiveSquareEnergy (windowY X ε) u
          (fun m => squareCharacterCoefficient χ (blockSquarePrimeWeight X B ε)
              (fun m => ((1 / Real.log (m : ℝ) : ℝ) : ℂ)) m -
            squareCharacterCoefficient χ
              (fun m => ((ArithmeticFunction.vonMangoldt m : ℝ) : ℂ)) (fun _ => 1) m *
            ((1 / Real.log (m : ℝ) : ℝ) : ℂ)) ≤
          C * W ^ 2 * (Real.log X ^ B) ^ (-4 : ℤ) := by
  obtain ⟨C1, X1, hC1, h1⟩ := S6PrimePowers.prime_powers_of_parts B ε hB hε hε'
  obtain ⟨C2, X2, hC2, h2⟩ := leaf_weight_removal_small_primes B ε hB hε hε'
  refine ⟨2 * C1 + 2 * C2, max (max X1 X2) 2, by positivity, ?_⟩
  intro X hX W hW1 hW2 q hq1 hq2 χ hχ u hu1 hu2
  have hx1 : X1 ≤ X := (le_max_left _ _).trans ((le_max_left _ _).trans hX)
  have hx2 : X2 ≤ X := (le_max_right _ _).trans ((le_max_left _ _).trans hX)
  have hX2 : 2 ≤ X := (le_max_right _ _).trans hX
  have hY0 : 0 ≤ windowY X ε := Real.rpow_nonneg (by linarith) _
  rw [show (fun m : ℕ => squareCharacterCoefficient χ (blockSquarePrimeWeight X B ε)
              (fun m => ((1 / Real.log (m : ℝ) : ℝ) : ℂ)) m -
            squareCharacterCoefficient χ
              (fun m => ((ArithmeticFunction.vonMangoldt m : ℝ) : ℂ)) (fun _ => 1) m *
            ((1 / Real.log (m : ℝ) : ℝ) : ℂ)) =
      fun m : ℕ => (if m.Prime then 0 else
          -(χ m * ((ArithmeticFunction.vonMangoldt m / Real.log (m : ℝ) : ℝ) : ℂ))) +
        (if m.Prime ∧ ¬ Task506b.z0 X B ε ≤ (m : ℝ) then -χ m else 0) from
      funext fun m => wr_pointwise χ X B ε m]
  have hA := h1 X hx1 W hW1 hW2 q hq1 hq2 χ hχ u hu1 hu2
  have hB' := h2 X hx2 W hW1 hW2 q hq1 hq2 χ hχ u hu1 hu2
  refine (wr_energy_add_le hY0 u _ _).trans ?_
  calc _ ≤ 2 * (C1 * W ^ 2 * (Real.log X ^ B) ^ (-4 : ℤ)) +
        2 * (C2 * W ^ 2 * (Real.log X ^ B) ^ (-4 : ℤ)) := by gcongr
    _ = (2 * C1 + 2 * C2) * W ^ 2 * (Real.log X ^ B) ^ (-4 : ℤ) := by ring

/-- P0088 page 15, the exact statement of `leaf_block_square_prime_weight_removal`, proved without
sorry from the S6 proof of the log freeze, `weight_removal_remainder_closed` and the energy
triangle inequality. The only remaining input of the prime energy bound
`block_square_prime_primitive_energy_of_parts` is then the cited Liu and Zhan Lemma 5.1. -/
theorem prime_weight_removal_closed (B ε : ℝ)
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
          C * (additiveSquareEnergy (windowY X ε) u
            (squareCharacterCoefficient χ
              (fun m => ((ArithmeticFunction.vonMangoldt m : ℝ) : ℂ)) (fun _ => 1)) /
              Real.log X ^ 2 + W ^ 2 * (Real.log X ^ B) ^ (-4 : ℤ)) := by
  obtain ⟨C1, X1, hC1, h1⟩ := S6LogFreeze.log_freeze_of_parts B ε hB hε hε'
  obtain ⟨C2, X2, hC2, h2⟩ := weight_removal_remainder_closed B ε hB hε hε'
  refine ⟨2 * C1 + 2 * C2, max (max X1 X2) 2, by positivity, ?_⟩
  intro X hX W hW1 hW2 q hq1 hq2 χ hχ u hu1 hu2
  have hx1 : X1 ≤ X := (le_max_left _ _).trans ((le_max_left _ _).trans hX)
  have hx2 : X2 ≤ X := (le_max_right _ _).trans ((le_max_left _ _).trans hX)
  have hX2 : 2 ≤ X := (le_max_right _ _).trans hX
  have hY0 : 0 ≤ windowY X ε := Real.rpow_nonneg (by linarith) _
  set Y := windowY X ε
  set P := (Real.log X ^ B) ^ (-4 : ℤ)
  set cL : ℕ → ℂ := squareCharacterCoefficient χ
    (fun m => ((ArithmeticFunction.vonMangoldt m : ℝ) : ℂ)) (fun _ => 1)
  set cP : ℕ → ℂ := squareCharacterCoefficient χ (blockSquarePrimeWeight X B ε)
    (fun m => ((1 / Real.log (m : ℝ) : ℝ) : ℂ))
  set a : ℕ → ℂ := fun m => cL m * ((1 / Real.log (m : ℝ) : ℝ) : ℂ)
  set b : ℕ → ℂ := fun m => cP m - cL m * ((1 / Real.log (m : ℝ) : ℝ) : ℂ)
  have hsplit : cP = fun m => a m + b m := by
    funext m; simp only [a, b]; ring
  have hA := h1 X hx1 W hW1 hW2 q hq1 hq2 χ hχ u hu1 hu2
  have hB' := h2 X hx2 W hW1 hW2 q hq1 hq2 χ hχ u hu1 hu2
  have hL2 : 0 ≤ Real.log X ^ 2 := sq_nonneg _
  have hEL : 0 ≤ additiveSquareEnergy Y u cL / Real.log X ^ 2 :=
    div_nonneg (wr_energy_nonneg hY0 u cL) hL2
  have hP : 0 ≤ W ^ 2 * P := mul_nonneg (sq_nonneg _)
    (zpow_nonneg (Real.rpow_nonneg (Real.log_pos (by linarith)).le _) _)
  rw [hsplit]
  calc additiveSquareEnergy Y u (fun m => a m + b m)
      ≤ 2 * additiveSquareEnergy Y u a + 2 * additiveSquareEnergy Y u b :=
        wr_energy_add_le hY0 u a b
    _ ≤ 2 * (C1 * (additiveSquareEnergy Y u cL / Real.log X ^ 2 + W ^ 2 * P)) +
        2 * (C2 * W ^ 2 * P) := by gcongr
    _ ≤ (2 * C1 + 2 * C2) * (additiveSquareEnergy Y u cL / Real.log X ^ 2 + W ^ 2 * P) := by
        nlinarith [mul_nonneg hC2.le hEL]

/-- The twin check against the KG1 LEAF. -/
example : type_of% @prime_weight_removal_closed =
    type_of% @leaf_block_square_prime_weight_removal := rfl

end LeanLab.KumchevLiu2007.BlockSplit628.S6Closed

#print axioms LeanLab.KumchevLiu2007.BlockSplit628.S6Closed.weight_removal_remainder_closed
#print axioms LeanLab.KumchevLiu2007.BlockSplit628.S6Closed.prime_weight_removal_closed
