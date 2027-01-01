import LeanLab.ChenDoubleSieve.Decomp349cSplitFinite

/-!
Split of `pair_low_upper` into smaller leaves.
The low first prime range `p1 <= N^(1/10)` of the switched finite prime sum for
Upsilon nine, handled by the improved switched weight `36/5 / (1 - log p1/log N)`.
Each leaf below is one step of the proof. AI wrote the Lean code.
Binary Goldbach is open.
-/
noncomputable section
open Real Finset Filter Set
open scoped Classical Topology
namespace LeanLab.ChenDoubleSieve.Task349.SplitFinite
open Task275 Task348 Task349
open Wu41 (S)
open Wu04Functional (IsBuchstab)

/-- LEAF: the switch step. The sifted count on the low first prime range is
bounded by the switched prime count (prime `m` with `p1*p2*m <= N` and `N - p1*p2*m`
also prime), at the cost of an `eta * Theta N` error. One inequality. -/
theorem pair_low_switch_le :
    ∀ η : ℝ, 0 < η → ∃ N0 : ℕ, ∀ N : ℕ, Even N → N0 ≤ N →
      ∑ q ∈ (refinedPairs N).filter (fun q => (q.1 : ℝ) ≤ (N : ℝ) ^ (1 / 10 : ℝ)),
          (S (primeSequence N) (q.1 * q.2) (N * q.1) q.2 : ℝ) ≤
        ∑ q ∈ (refinedPairs N).filter (fun q => (q.1 : ℝ) ≤ (N : ℝ) ^ (1 / 10 : ℝ)),
          (((Finset.range (N + 1)).filter
            (fun m => m.Prime ∧ q.1 * q.2 * m ≤ N ∧ (N - q.1 * q.2 * m).Prime)).card : ℝ)
          + η * Θ N := by
  sorry

/-- LEAF: the switched upper bound sieve estimate on the low first prime range.
The switched prime count is at most the improved-weight main term with the
constant `36/5` and the factor `1 / (1 - log p1/log N)`, plus an `eta * Theta N`
error. One inequality. -/
theorem pair_low_sieve_upper :
    ∀ η : ℝ, 0 < η → ∃ N0 : ℕ, ∀ N : ℕ, Even N → N0 ≤ N →
      ∑ q ∈ (refinedPairs N).filter (fun q => (q.1 : ℝ) ≤ (N : ℝ) ^ (1 / 10 : ℝ)),
          (((Finset.range (N + 1)).filter
            (fun m => m.Prime ∧ q.1 * q.2 * m ≤ N ∧ (N - q.1 * q.2 * m).Prime)).card : ℝ) ≤
        (36 / 5 : ℝ) * CN N * N / log N *
          ∑ q ∈ (refinedPairs N).filter (fun q => (q.1 : ℝ) ≤ (N : ℝ) ^ (1 / 10 : ℝ)),
            (1 / (1 - log (q.1 : ℝ) / log N)) /
              (((q.1 : ℝ) * q.2) * log ((N : ℝ) / ((q.1 : ℝ) * q.2)))
          + η * Θ N := by
  sorry

/-- LEAF: the weight algebra step. On the low first prime range the improved
weight `refinedWeight N p1` unfolds to `(36/5) / (1 - log p1/log N)`, so the
`36/5`-weighted main term with the plain `1 / (1 - log p1/log N)` factor equals
`CN N * N / log N` times the `refinedWeight`-weighted sum. One identity. -/
theorem pair_low_weight_sum_eq (N : ℕ) :
    (36 / 5 : ℝ) * CN N * N / log N *
      ∑ q ∈ (refinedPairs N).filter (fun q => (q.1 : ℝ) ≤ (N : ℝ) ^ (1 / 10 : ℝ)),
        (1 / (1 - log (q.1 : ℝ) / log N)) /
          (((q.1 : ℝ) * q.2) * log ((N : ℝ) / ((q.1 : ℝ) * q.2))) =
    CN N * N / log N *
      ∑ q ∈ (refinedPairs N).filter (fun q => (q.1 : ℝ) ≤ (N : ℝ) ^ (1 / 10 : ℝ)),
        refinedWeight N q.1 /
          (((q.1 : ℝ) * q.2) * log ((N : ℝ) / ((q.1 : ℝ) * q.2))) := by
  sorry

/-! Assembly: statement identical to the split target, proved from the three
leaves above. No sorry here. -/
theorem pair_low_upper_split :
    ∀ η : ℝ, 0 < η → ∃ N0 : ℕ, ∀ N : ℕ, Even N → N0 ≤ N →
      ∑ q ∈ (refinedPairs N).filter (fun q => (q.1 : ℝ) ≤ (N : ℝ) ^ (1 / 10 : ℝ)),
          (S (primeSequence N) (q.1 * q.2) (N * q.1) q.2 : ℝ) ≤
        CN N * N / log N *
          ∑ q ∈ (refinedPairs N).filter (fun q => (q.1 : ℝ) ≤ (N : ℝ) ^ (1 / 10 : ℝ)),
            refinedWeight N q.1 / (((q.1 : ℝ) * q.2) * log ((N : ℝ) / ((q.1 : ℝ) * q.2)))
          + η * Θ N := by
  intro η hη
  have hη2 : 0 < η / 2 := by linarith
  obtain ⟨N1, h1⟩ := pair_low_switch_le (η / 2) hη2
  obtain ⟨N2, h2⟩ := pair_low_sieve_upper (η / 2) hη2
  refine ⟨max N1 N2, fun N hE hN => ?_⟩
  have hN1 : N1 ≤ N := le_trans (le_max_left _ _) hN
  have hN2 : N2 ≤ N := le_trans (le_max_right _ _) hN
  have hs := h1 N hE hN1
  have he := h2 N hE hN2
  have hid := pair_low_weight_sum_eq N
  linarith

end LeanLab.ChenDoubleSieve.Task349.SplitFinite
