/-
Decomposition of the large value measure estimate from P0093 pages 162 to 165.
The assembly step is proved outright. The two leaves isolate the binary pattern
estimate and the conversion from dyadic scale to the printed N bound.
AI wrote the Lean code. Binary Goldbach is open.
-/
import LeanLab.Linnik1951.Lemma4Explicit1129

namespace LeanLab.Linnik1951

open MeasureTheory Set

/-- LEAF: Binary pattern estimate. For each eta and N there is a dyadic scale
M equal to Nat.log 2 N and a positive constant B such that the measure of the
large value set is at most B M squared times the exponential of M times
3 square root eta log one over eta plus 8 log two squared divided by log one over
eta, multiplied by 2 to the minus M. This is the binary pattern count and
interval cover of displays 7.13 through 7.18. -/
theorem leaf_large_value_dyadic6598 (η : ℝ) (hη : 0 < η)
    (hη1 : η < 1 / 1024) :
    ∃ B : ℝ, 0 < B ∧ ∀ N : ℕ,
      volume {α : ℝ | α ∈ Set.Icc (0 : ℝ) 1 ∧
          (1 - η) * ‖powerSeriesSplit111 N 0‖ < ‖powerSeriesSplit111 N α‖} ≤
        ENNReal.ofReal (B * (Nat.log 2 N : ℝ) ^ 2 *
          Real.exp ((Nat.log 2 N : ℝ) * (3 * Real.sqrt η * Real.log (1 / η) +
            8 * Real.log 2 ^ 2 / Real.log (1 / η))) *
            (2 : ℝ) ^ (-(Nat.log 2 N : ℝ))) := by
  sorry

/-- LEAF: Conversion from dyadic scale to N scale. When M equals Nat.log 2 N,
the dyadic estimate from the preceding leaf is at most C log N squared times N
to the power one over log two times 3 square root eta log one over eta plus
8 log two squared divided by log one over eta, minus one. This is the passage
from display 7.18 to display 7.6. -/
theorem leaf_dyadic_to_N6598 (η : ℝ) (hη : 0 < η)
    (hη1 : η < 1 / 1024) (B : ℝ) (hB : 0 < B) :
    ∃ C : ℝ, 0 < C ∧ ∃ N0 : ℕ, ∀ K : ℕ, N0 < K →
      ENNReal.ofReal (B * (Nat.log 2 K : ℝ) ^ 2 *
        Real.exp ((Nat.log 2 K : ℝ) * (3 * Real.sqrt η * Real.log (1 / η) +
          8 * Real.log 2 ^ 2 / Real.log (1 / η))) *
            (2 : ℝ) ^ (-(Nat.log 2 K : ℝ))) ≤
        ENNReal.ofReal (C * Real.log K ^ 2 * (K : ℝ) ^ (1 / Real.log 2 *
          (3 * Real.sqrt η * Real.log (1 / η) +
            8 * Real.log 2 ^ 2 / Real.log (1 / η)) - 1)) := by
  sorry

/-- P0093 pages 162 to 165, Lemma 4, displays 7.5 through 7.18, assembled from
the dyadic pattern estimate and its conversion to N scale. -/
theorem lemma4_count_measure1129_F6598 (η : ℝ) (hη : 0 < η) (hη1 : η < 1 / 1024) :
    ∃ C : ℝ, 0 < C ∧ ∃ N0 : ℕ, ∀ N : ℕ, N0 < N →
      volume {α : ℝ | α ∈ Set.Icc (0 : ℝ) 1 ∧
          (1 - η) * ‖powerSeriesSplit111 N 0‖ < ‖powerSeriesSplit111 N α‖} ≤
        ENNReal.ofReal (C * Real.log N ^ 2 * (N : ℝ) ^ (1 / Real.log 2 *
          (3 * Real.sqrt η * Real.log (1 / η) +
            8 * Real.log 2 ^ 2 / Real.log (1 / η)) - 1)) := by
  obtain ⟨B, hB, hmeasure⟩ :=
    leaf_large_value_dyadic6598 η hη hη1
  obtain ⟨C, hC, N0, hbound⟩ :=
    leaf_dyadic_to_N6598 η hη hη1 B hB
  refine ⟨C, hC, N0, ?_⟩
  intro K hK
  exact (hmeasure K).trans (hbound K hK)

end LeanLab.Linnik1951
