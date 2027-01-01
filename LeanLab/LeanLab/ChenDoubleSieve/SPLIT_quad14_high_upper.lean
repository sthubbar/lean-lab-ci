import LeanLab.ChenDoubleSieve.Decomp349cSplitFinite

/-!
Split of the Upsilon 14 high first-prime upper estimate from Decomp349cSplitFinite.
The high branch where the first prime exceeds the one tenth power of N is cut at the
one ninth power of N, and the upper part is cut again at the second prime 23 over 200
power of N, yielding three band estimates assembled from the Buchstab weight and the
remaining switched sieve input.
AI wrote the Lean code. Binary Goldbach is open.
-/
noncomputable section
open Real Finset Filter Set
open scoped Classical Topology
namespace LeanLab.ChenDoubleSieve.Task349.SplitFinite
open Task275 Task348 Task349
open Wu41 (S)
open Wu04Functional (IsBuchstab)

/-- LEAF: the upper estimate on the initial band of the high first-prime branch, where after the one tenth cutoff the first prime is at most the one ninth power of N, so the switched sum comparison is confined to this narrower first-prime range. -/
theorem leaf_quad14_high_p1_low (ω : ℝ → ℝ) (hω : IsBuchstab ω) :
    ∀ η : ℝ, 0 < η → ∃ N0 : ℕ, ∀ N : ℕ, Even N → N0 ≤ N →
      ∑ q ∈ (refinedQuads N 11).filter (fun q => ¬ (q.1 : ℝ) ≤ (N : ℝ) ^ (1 / 10 : ℝ)) |>.filter (fun q => (q.1 : ℝ) ≤ (N : ℝ) ^ (1 / 9 : ℝ)),
          (S (primeSequence N) (q.1 * q.2.1 * q.2.2.1 * q.2.2.2) (N * q.1) q.2.1 : ℝ) ≤
        CN N * N / log N *
          ∑ q ∈ (refinedQuads N 11).filter (fun q => ¬ (q.1 : ℝ) ≤ (N : ℝ) ^ (1 / 10 : ℝ)) |>.filter (fun q => (q.1 : ℝ) ≤ (N : ℝ) ^ (1 / 9 : ℝ)),
            refinedWeight N q.1 * ω (log ((N : ℝ) / quadProduct q) / log q.2.1) /
              (quadProduct q * log q.2.1)
          + η * Θ N := by
  sorry

/-- LEAF: the upper estimate on the middle band of the high first-prime branch, where the first prime exceeds the one ninth power of N and the second prime is at most the 23 over 200 power of N, the shallow second-prime part of the high branch. -/
theorem leaf_quad14_high_p1_high_q2_low (ω : ℝ → ℝ) (hω : IsBuchstab ω) :
    ∀ η : ℝ, 0 < η → ∃ N0 : ℕ, ∀ N : ℕ, Even N → N0 ≤ N →
      ∑ q ∈ (refinedQuads N 11).filter (fun q => ¬ (q.1 : ℝ) ≤ (N : ℝ) ^ (1 / 10 : ℝ)) |>.filter (fun q => ¬ (q.1 : ℝ) ≤ (N : ℝ) ^ (1 / 9 : ℝ)) |>.filter (fun q => (q.2.1 : ℝ) ≤ (N : ℝ) ^ (23 / 200 : ℝ)),
          (S (primeSequence N) (q.1 * q.2.1 * q.2.2.1 * q.2.2.2) (N * q.1) q.2.1 : ℝ) ≤
        CN N * N / log N *
          ∑ q ∈ (refinedQuads N 11).filter (fun q => ¬ (q.1 : ℝ) ≤ (N : ℝ) ^ (1 / 10 : ℝ)) |>.filter (fun q => ¬ (q.1 : ℝ) ≤ (N : ℝ) ^ (1 / 9 : ℝ)) |>.filter (fun q => (q.2.1 : ℝ) ≤ (N : ℝ) ^ (23 / 200 : ℝ)),
            refinedWeight N q.1 * ω (log ((N : ℝ) / quadProduct q) / log q.2.1) /
              (quadProduct q * log q.2.1)
          + η * Θ N := by
  sorry

/-- LEAF: the upper estimate on the top band of the high first-prime branch, where the first prime exceeds the one ninth power of N and the second prime exceeds the 23 over 200 power of N, the deep second-prime part where the Buchstab weight reaches its sharp region. -/
theorem leaf_quad14_high_p1_high_q2_high (ω : ℝ → ℝ) (hω : IsBuchstab ω) :
    ∀ η : ℝ, 0 < η → ∃ N0 : ℕ, ∀ N : ℕ, Even N → N0 ≤ N →
      ∑ q ∈ (refinedQuads N 11).filter (fun q => ¬ (q.1 : ℝ) ≤ (N : ℝ) ^ (1 / 10 : ℝ)) |>.filter (fun q => ¬ (q.1 : ℝ) ≤ (N : ℝ) ^ (1 / 9 : ℝ)) |>.filter (fun q => ¬ (q.2.1 : ℝ) ≤ (N : ℝ) ^ (23 / 200 : ℝ)),
          (S (primeSequence N) (q.1 * q.2.1 * q.2.2.1 * q.2.2.2) (N * q.1) q.2.1 : ℝ) ≤
        CN N * N / log N *
          ∑ q ∈ (refinedQuads N 11).filter (fun q => ¬ (q.1 : ℝ) ≤ (N : ℝ) ^ (1 / 10 : ℝ)) |>.filter (fun q => ¬ (q.1 : ℝ) ≤ (N : ℝ) ^ (1 / 9 : ℝ)) |>.filter (fun q => ¬ (q.2.1 : ℝ) ≤ (N : ℝ) ^ (23 / 200 : ℝ)),
            refinedWeight N q.1 * ω (log ((N : ℝ) / quadProduct q) / log q.2.1) /
              (quadProduct q * log q.2.1)
          + η * Θ N := by
  sorry

theorem quad14_high_upper_split (ω : ℝ → ℝ) (hω : IsBuchstab ω) :
    ∀ η : ℝ, 0 < η → ∃ N0 : ℕ, ∀ N : ℕ, Even N → N0 ≤ N →
      ∑ q ∈ (refinedQuads N 11).filter (fun q => ¬ (q.1 : ℝ) ≤ (N : ℝ) ^ (1 / 10 : ℝ)),
          (S (primeSequence N) (q.1 * q.2.1 * q.2.2.1 * q.2.2.2) (N * q.1) q.2.1 : ℝ) ≤
        CN N * N / log N *
          ∑ q ∈ (refinedQuads N 11).filter (fun q => ¬ (q.1 : ℝ) ≤ (N : ℝ) ^ (1 / 10 : ℝ)),
            refinedWeight N q.1 * ω (log ((N : ℝ) / quadProduct q) / log q.2.1) /
              (quadProduct q * log q.2.1)
          + η * Θ N := by
  intro η hη
  have h2 : 0 < η / 2 := by linarith
  have h4 : 0 < η / 2 / 2 := by linarith
  obtain ⟨A1, hA1⟩ := leaf_quad14_high_p1_low ω hω (η / 2) h2
  obtain ⟨A2, hA2⟩ := leaf_quad14_high_p1_high_q2_low ω hω (η / 2 / 2) h4
  obtain ⟨A3, hA3⟩ := leaf_quad14_high_p1_high_q2_high ω hω (η / 2 / 2) h4
  refine ⟨max A1 (max A2 A3), fun N hE hN => ?_⟩
  have hN1 : A1 ≤ N := le_trans (le_max_left _ _) hN
  have hN2 : A2 ≤ N :=
    le_trans (le_trans (le_max_left A2 A3) (le_max_right A1 (max A2 A3))) hN
  have hN3 : A3 ≤ N :=
    le_trans (le_trans (le_max_right A2 A3) (le_max_right A1 (max A2 A3))) hN
  have hhi :
      ∑ q ∈ (refinedQuads N 11).filter (fun q => ¬ (q.1 : ℝ) ≤ (N : ℝ) ^ (1 / 10 : ℝ)) |>.filter (fun q => ¬ (q.1 : ℝ) ≤ (N : ℝ) ^ (1 / 9 : ℝ)),
          (S (primeSequence N) (q.1 * q.2.1 * q.2.2.1 * q.2.2.2) (N * q.1) q.2.1 : ℝ) ≤
        CN N * N / log N *
          ∑ q ∈ (refinedQuads N 11).filter (fun q => ¬ (q.1 : ℝ) ≤ (N : ℝ) ^ (1 / 10 : ℝ)) |>.filter (fun q => ¬ (q.1 : ℝ) ≤ (N : ℝ) ^ (1 / 9 : ℝ)),
            refinedWeight N q.1 * ω (log ((N : ℝ) / quadProduct q) / log q.2.1) /
              (quadProduct q * log q.2.1)
          + (η / 2) * Θ N := by
    exact split_sum_bound _ (fun q => (q.2.1 : ℝ) ≤ (N : ℝ) ^ (23 / 200 : ℝ)) _ _ _
      (η / 2) _ (hA2 N hE hN2) (hA3 N hE hN3)
  exact split_sum_bound _ (fun q => (q.1 : ℝ) ≤ (N : ℝ) ^ (1 / 9 : ℝ)) _ _ _
    η _ (hA1 N hE hN1) hhi

end LeanLab.ChenDoubleSieve.Task349.SplitFinite
