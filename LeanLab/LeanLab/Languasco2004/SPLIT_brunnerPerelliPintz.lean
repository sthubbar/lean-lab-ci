/-
Split of the Hardy-Littlewood exceptional count power saving at k = 2 into a dyadic
block estimate for the exceptional count and an elementary aggregation from block
bounds to the cumulative bound. AI wrote the Lean code. Goldbach is open.
-/
import LeanLab.Languasco2004.StatementsA

namespace LeanLab.Languasco2004.EncA
open Real Filter Topology Polynomial
open LeanLab.LanguascoPerelli1996 (EH)

attribute [local instance] Classical.propDecidable

/-- LEAF: dyadic block estimate. On every dyadic block from 2 to the j power up to
2 to the j plus one power minus one, the number of natural numbers that are neither
a prime plus a positive square nor a perfect square is at most a constant times the
block lower endpoint to the power one minus delta, for some fixed exponent delta
strictly between zero and one. -/
theorem leaf_brunnerPerelliPintz_dyadic_block :
    ∃ δ : ℝ, 0 < δ ∧ δ < 1 ∧
      ∃ C : ℝ, 0 < C ∧
        ∀ j : ℕ,
          (((Finset.Icc (2 ^ j : ℕ) (2 ^ (j + 1) - 1)).filter
              (fun n : ℕ => ¬ IsHL 2 n ∧ ¬ IsPow 2 n)).card : ℝ) ≤
            C * ((2 ^ j : ℕ) : ℝ) ^ (1 - δ) := by
  sorry

/-- LEAF: dyadic aggregation. If the exceptional count obeys a power saving bound on
every dyadic block with exponent delta between zero and one and constant C, then the
cumulative count up to X obeys a bound with the same exponent delta and a constant
depending on C and delta. -/
theorem leaf_brunnerPerelliPintz_dyadic_aggregation
    (δ C : ℝ) (hδpos : 0 < δ) (hδlt : δ < 1) (hC : 0 ≤ C)
    (hblock : ∀ j : ℕ,
      (((Finset.Icc (2 ^ j : ℕ) (2 ^ (j + 1) - 1)).filter
          (fun n : ℕ => ¬ IsHL 2 n ∧ ¬ IsPow 2 n)).card : ℝ) ≤
        C * ((2 ^ j : ℕ) : ℝ) ^ (1 - δ)) :
    ∃ C' : ℝ, ∀ X : ℕ, 1 ≤ X →
      (Ek 2 X : ℝ) ≤ C' * (X : ℝ) ^ (1 - δ) := by
  sorry

/-- Assembly of the Hardy-Littlewood exceptional count power saving at k = 2 from
the dyadic block estimate and the dyadic aggregation step. -/
theorem brunnerPerelliPintz_split : HLPowerSaving 2 := by
  unfold HLPowerSaving
  obtain ⟨δ, hδpos, hδlt, C, hCpos, hblock⟩ := leaf_brunnerPerelliPintz_dyadic_block
  obtain ⟨C', hC'⟩ :=
    leaf_brunnerPerelliPintz_dyadic_aggregation δ C hδpos hδlt (le_of_lt hCpos) hblock
  exact ⟨δ, hδpos, C', hC'⟩
