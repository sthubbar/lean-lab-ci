/-
P0088 page 5 hypothesis A2.2 and page 15, the relative window estimate of the rough weight for
every character. The S5 assembly `block_square_relative_energy_of_parts` with its semiprime
hypothesis supplied by `S6Closed.semiprime_primitive_energy_of_discrete`, so the semiprime input
is now the HARD discrete convolution leaf of the S7 chain and nothing else.
burst-20261211 S6 p3. AI wrote the Lean code. Goldbach is open.
-/
import LeanLab.KumchevLiu2007.SPLIT_semiprime_primitive_closed
import LeanLab.KumchevLiu2007.SPLIT_block_square_relative_assembly

namespace LeanLab.KumchevLiu2007.BlockSplit628.S6Up

open LeanLab.KumchevLiu2007.BlockSplit628
open Real Task556a

/-- P0088 page 5 hypothesis A2.2 and page 15: the exact conclusion of
`block_square_relative_energy_of_parts`, with the semiprime hypothesis discharged by
`S6Closed.semiprime_primitive_energy_of_discrete`. CONDITIONAL ON the prime primitive estimate
`hPrime` and on `S7Semiprime.leaf_semiprime_fixed_energy_discrete`. -/
theorem block_square_relative_energy_of_prime
    (hPrime : type_of% @leaf_block_square_prime_primitive_energy) :
    ∀ B : ℝ, 0 < B → ∀ ε : ℝ, 0 < ε → ε ≤ 7 / 18 →
      ∃ C X0 : ℝ, 0 < C ∧ ∀ X H : ℝ, X0 ≤ X →
        X ^ (7 / 18 + ε) * (Real.log X ^ B) ^ (-4 : ℤ) ≤ H →
        H ≤ windowY X ε * (Real.log X ^ B) ^ (-4 : ℤ) →
        ∀ q : ℕ, 1 ≤ q → (q : ℝ) ≤ Real.log X ^ B →
        ∀ χ : DirichletCharacter ℂ q, ∀ δ : ℝ, 0 < δ →
        δ ≤ (q : ℝ) * (H / Real.log X ^ B) / windowY X ε →
          relativeSquareEnergy (windowY X ε) δ
            (squareCharacterCoefficient χ (roughWeight (Task506b.z0 X B ε))
              (fun m => (f2Weight (Task506b.z0 X B ε) (m : ℝ) : ℂ))) ≤
            C * ((q : ℝ) * (H / Real.log X ^ B)) ^ 2 * (Real.log X ^ B) ^ (-4 : ℤ) :=
  block_square_relative_energy_of_parts hPrime S6Closed.semiprime_primitive_energy_of_discrete

end LeanLab.KumchevLiu2007.BlockSplit628.S6Up

#print axioms LeanLab.KumchevLiu2007.BlockSplit628.S6Up.block_square_relative_energy_of_prime
