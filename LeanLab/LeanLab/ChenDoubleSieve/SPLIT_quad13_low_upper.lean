import LeanLab.ChenDoubleSieve.Decomp349cSplitFinite

/-!
Split of the Upsilon 13 low first-prime upper estimate from Decomp349cSplitFinite.
The filtered refined quadruple family is cut by the first prime at the one twentieth
power of N, and the remainder is cut by the second prime at the one tenth power of N,
which yields three band estimates used to assemble the target bound from the
Buchstab weight and the switched sieve upper bound.
AI wrote the Lean code. Binary Goldbach is open.
-/
noncomputable section
open Real Finset Filter Set
open scoped Classical Topology
namespace LeanLab.ChenDoubleSieve.Task349.SplitFinite
open Task275 Task348 Task349
open Wu41 (S)
open Wu04Functional (IsBuchstab)

/-- LEAF: the first band of the proof. The estimate on the part of the filtered
refined quadruple family whose first prime is at most the one twentieth power of N,
which is the initial, narrower segment of the low first-prime branch; the switched
sieve comparison is taken at the lowered level on this initial segment before the
remainder is handled separately. -/
theorem leaf_quad13_low_p1_low (ω : ℝ → ℝ) (hω : IsBuchstab ω) :
    ∀ η : ℝ, 0 < η → ∃ N0 : ℕ, ∀ N : ℕ, Even N → N0 ≤ N →
      ∑ q ∈ (refinedQuads N 10).filter (fun q => (q.1 : ℝ) ≤ (N : ℝ) ^ (1 / 10 : ℝ))
          |>.filter (fun q => (q.1 : ℝ) ≤ (N : ℝ) ^ (1 / 20 : ℝ)),
          (S (primeSequence N) (q.1 * q.2.1 * q.2.2.1 * q.2.2.2) (N * q.1) q.2.1 : ℝ) ≤
        CN N * N / log N *
          ∑ q ∈ (refinedQuads N 10).filter (fun q => (q.1 : ℝ) ≤ (N : ℝ) ^ (1 / 10 : ℝ))
            |>.filter (fun q => (q.1 : ℝ) ≤ (N : ℝ) ^ (1 / 20 : ℝ)),
            refinedWeight N q.1 * ω (log ((N : ℝ) / quadProduct q) / log q.2.1) /
              (quadProduct q * log q.2.1)
          + η * Θ N := by
  sorry

/-- LEAF: the second band of the proof. The estimate on the part of the filtered
refined quadruple family whose first prime is above the one twentieth power of N and
whose second prime is at most the one tenth power of N; the lower-middle band of the
Buchstab range, where the second prime logarithm stays at or below the one tenth
cutoff line. -/
theorem leaf_quad13_low_p1_high_q2_low (ω : ℝ → ℝ) (hω : IsBuchstab ω) :
    ∀ η : ℝ, 0 < η → ∃ N0 : ℕ, ∀ N : ℕ, Even N → N0 ≤ N →
      ∑ q ∈ (refinedQuads N 10).filter (fun q => (q.1 : ℝ) ≤ (N : ℝ) ^ (1 / 10 : ℝ))
          |>.filter (fun q => ¬ (q.1 : ℝ) ≤ (N : ℝ) ^ (1 / 20 : ℝ))
            |>.filter (fun q => (q.2.1 : ℝ) ≤ (N : ℝ) ^ (1 / 10 : ℝ)),
          (S (primeSequence N) (q.1 * q.2.1 * q.2.2.1 * q.2.2.2) (N * q.1) q.2.1 : ℝ) ≤
        CN N * N / log N *
          ∑ q ∈ (refinedQuads N 10).filter (fun q => (q.1 : ℝ) ≤ (N : ℝ) ^ (1 / 10 : ℝ))
            |>.filter (fun q => ¬ (q.1 : ℝ) ≤ (N : ℝ) ^ (1 / 20 : ℝ))
              |>.filter (fun q => (q.2.1 : ℝ) ≤ (N : ℝ) ^ (1 / 10 : ℝ)),
            refinedWeight N q.1 * ω (log ((N : ℝ) / quadProduct q) / log q.2.1) /
              (quadProduct q * log q.2.1)
          + η * Θ N := by
  sorry

/-- LEAF: the third band of the proof. The estimate on the part of the filtered
refined quadruple family whose first prime is above the one twentieth power of N and
whose second prime is above the one tenth power of N; the top band of the Buchstab
range, where the second prime logarithm passes the one tenth cutoff line and the
switched weight is dominated by the delay side of the Buchstab equation. -/
theorem leaf_quad13_low_p1_high_q2_high (ω : ℝ → ℝ) (hω : IsBuchstab ω) :
    ∀ η : ℝ, 0 < η → ∃ N0 : ℕ, ∀ N : ℕ, Even N → N0 ≤ N →
      ∑ q ∈ (refinedQuads N 10).filter (fun q => (q.1 : ℝ) ≤ (N : ℝ) ^ (1 / 10 : ℝ))
          |>.filter (fun q => ¬ (q.1 : ℝ) ≤ (N : ℝ) ^ (1 / 20 : ℝ))
            |>.filter (fun q => ¬ (q.2.1 : ℝ) ≤ (N : ℝ) ^ (1 / 10 : ℝ)),
          (S (primeSequence N) (q.1 * q.2.1 * q.2.2.1 * q.2.2.2) (N * q.1) q.2.1 : ℝ) ≤
        CN N * N / log N *
          ∑ q ∈ (refinedQuads N 10).filter (fun q => (q.1 : ℝ) ≤ (N : ℝ) ^ (1 / 10 : ℝ))
            |>.filter (fun q => ¬ (q.1 : ℝ) ≤ (N : ℝ) ^ (1 / 20 : ℝ))
              |>.filter (fun q => ¬ (q.2.1 : ℝ) ≤ (N : ℝ) ^ (1 / 10 : ℝ)),
            refinedWeight N q.1 * ω (log ((N : ℝ) / quadProduct q) / log q.2.1) /
              (quadProduct q * log q.2.1)
          + η * Θ N := by
  sorry

/-- Assembly of the three band estimates into the low first-prime upper bound for
Upsilon 13. The family is split at the one twentieth power of N and the complement is
split at the one tenth power second-prime cutoff; the two error pieces are combined by
the half and quarter method used for the pair and quadruple bands. -/
theorem quad13_low_upper_split (ω : ℝ → ℝ) (hω : IsBuchstab ω) :
    ∀ η : ℝ, 0 < η → ∃ N0 : ℕ, ∀ N : ℕ, Even N → N0 ≤ N →
      ∑ q ∈ (refinedQuads N 10).filter (fun q => (q.1 : ℝ) ≤ (N : ℝ) ^ (1 / 10 : ℝ)),
          (S (primeSequence N) (q.1 * q.2.1 * q.2.2.1 * q.2.2.2) (N * q.1) q.2.1 : ℝ) ≤
        CN N * N / log N *
          ∑ q ∈ (refinedQuads N 10).filter (fun q => (q.1 : ℝ) ≤ (N : ℝ) ^ (1 / 10 : ℝ)),
            refinedWeight N q.1 * ω (log ((N : ℝ) / quadProduct q) / log q.2.1) /
              (quadProduct q * log q.2.1)
          + η * Θ N := by
  intro η hη
  have h2 : 0 < η / 2 := by linarith
  have h4 : 0 < η / 2 / 2 := by linarith
  obtain ⟨A1, hA1⟩ := leaf_quad13_low_p1_low ω hω (η / 2) h2
  obtain ⟨A2, hA2⟩ := leaf_quad13_low_p1_high_q2_low ω hω (η / 2 / 2) h4
  obtain ⟨A3, hA3⟩ := leaf_quad13_low_p1_high_q2_high ω hω (η / 2 / 2) h4
  refine ⟨max A1 (max A2 A3), fun N hE hN => ?_⟩
  have hN1 : A1 ≤ N := by omega
  have hN2 : A2 ≤ N := by omega
  have hN3 : A3 ≤ N := by omega
  have hhi : ∑ q ∈ (refinedQuads N 10).filter (fun q => (q.1 : ℝ) ≤ (N : ℝ) ^ (1 / 10 : ℝ))
        |>.filter (fun q => ¬ (q.1 : ℝ) ≤ (N : ℝ) ^ (1 / 20 : ℝ)),
          (S (primeSequence N) (q.1 * q.2.1 * q.2.2.1 * q.2.2.2) (N * q.1) q.2.1 : ℝ) ≤
        CN N * N / log N *
          ∑ q ∈ (refinedQuads N 10).filter (fun q => (q.1 : ℝ) ≤ (N : ℝ) ^ (1 / 10 : ℝ))
            |>.filter (fun q => ¬ (q.1 : ℝ) ≤ (N : ℝ) ^ (1 / 20 : ℝ)),
            refinedWeight N q.1 * ω (log ((N : ℝ) / quadProduct q) / log q.2.1) /
              (quadProduct q * log q.2.1)
          + (η / 2) * Θ N := by
    exact split_sum_bound _ _ _ _ _ (η / 2) _
      (hA2 N hE hN2) (hA3 N hE hN3)
  exact split_sum_bound _ _ _ _ _ η _
    (hA1 N hE hN1) hhi

end LeanLab.ChenDoubleSieve.Task349.SplitFinite
