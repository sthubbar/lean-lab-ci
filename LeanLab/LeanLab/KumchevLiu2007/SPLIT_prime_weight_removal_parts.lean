/-
P0088 page 15, the removal of the von Mangoldt weight in the prime part of the rough weight,
`leaf_block_square_prime_weight_removal` of SPLIT_block_square_prime_vonMangoldt_energy, split
at the pointwise identity prime coefficient equal to the von Mangoldt coefficient over log m plus
a remainder carried by prime powers and primes below the cutoff. burst-20261209 S5-KG1.
AI wrote the Lean code. Goldbach is open.
-/
import LeanLab.KumchevLiu2007.SPLIT_prime_weight_remainder_parts
import LeanLab.KumchevLiu2007.SPLIT_weight_removal_log_freeze_parts

namespace LeanLab.KumchevLiu2007.BlockSplit628.S5WeightRemoval

open LeanLab.KumchevLiu2007.BlockSplit628
open Real MeasureTheory Task556a
open scoped BigOperators
attribute [local instance] Classical.propDecidable

/-- LEAF: P0088 page 15, freezing log m: the energy of the von Mangoldt coefficient divided by
log m is at most a constant times its energy over log X squared, plus a negligible term. In a
window t < m^2 at most t + u with t at least Y / 4, log m varies by about u / Y and is at least
a fixed multiple of log X, since m is at least the square root of Y / 4 and Y is a power of X.
Class MEDIUM. -/
theorem leaf_weight_removal_log_freeze (B ε : ℝ)
    (hB : 0 < B) (hε : 0 < ε) (hε' : ε ≤ 7 / 18) :
    ∃ C X0 : ℝ, 0 < C ∧ ∀ X : ℝ, X0 ≤ X →
      ∀ W : ℝ, windowY X ε ^ (5 / 8 : ℝ) ≤ W →
        W ≤ windowY X ε * (Real.log X ^ B) ^ (-4 : ℤ) →
      ∀ q : ℕ, 1 ≤ q → (q : ℝ) ≤ Real.log X ^ B →
      ∀ χ : DirichletCharacter ℂ q, χ.IsPrimitive →
      ∀ u : ℝ, windowY X ε ^ (3 / 5 : ℝ) ≤ u → u ≤ 3 * W →
        additiveSquareEnergy (windowY X ε) u
          (fun m => squareCharacterCoefficient χ
              (fun m => ((ArithmeticFunction.vonMangoldt m : ℝ) : ℂ)) (fun _ => 1) m *
            ((1 / Real.log (m : ℝ) : ℝ) : ℂ)) ≤
          C * (additiveSquareEnergy (windowY X ε) u
            (squareCharacterCoefficient χ
              (fun m => ((ArithmeticFunction.vonMangoldt m : ℝ) : ℂ)) (fun _ => 1)) /
              Real.log X ^ 2 + W ^ 2 * (Real.log X ^ B) ^ (-4 : ℤ)) := by
  exact S6LogFreeze.log_freeze_of_parts B ε hB hε hε'

/-- LEAF: P0088 page 15, the remainder: the prime coefficient minus the von Mangoldt coefficient
over log m is chi m times the indicator of primes at or above the cutoff minus Lambda m over log m,
supported on prime powers with exponent at least two and on primes below the cutoff z0, which lies
below the square window for large X. At most u / Y ^ (3/4) plus a multiple of log X such m lie in a
window, so the energy is below W^2 times log X ^ B to the minus 4. Class MEDIUM. -/
theorem leaf_weight_removal_remainder (B ε : ℝ)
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
  exact weight_removal_remainder_of_parts B ε hB hε hε'

/-- P0088 page 15, the exact statement of `leaf_block_square_prime_weight_removal`, from the two
leaves above by the pointwise identity and the energy triangle inequality.
CONDITIONAL ON `leaf_weight_removal_log_freeze` and `leaf_weight_removal_remainder`. -/
theorem prime_weight_removal_of_parts (B ε : ℝ)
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
  obtain ⟨C1, X1, hC1, h1⟩ := leaf_weight_removal_log_freeze B ε hB hε hε'
  obtain ⟨C2, X2, hC2, h2⟩ := leaf_weight_removal_remainder B ε hB hε hε'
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

/-- The twin check against the original LEAF. -/
example : type_of% @prime_weight_removal_of_parts =
    type_of% @leaf_block_square_prime_weight_removal := rfl

example : type_of% @S6LogFreeze.log_freeze_of_parts = type_of% @leaf_weight_removal_log_freeze := rfl

example : type_of% @weight_removal_remainder_of_parts =
    type_of% @leaf_weight_removal_remainder := rfl

end LeanLab.KumchevLiu2007.BlockSplit628.S5WeightRemoval

#print axioms LeanLab.KumchevLiu2007.BlockSplit628.S5WeightRemoval.prime_weight_removal_of_parts
