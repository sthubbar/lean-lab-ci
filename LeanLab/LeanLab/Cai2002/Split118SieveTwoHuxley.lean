/-
Split of leaf118Two_huxley of Split118SieveTwo.lean, P0044, Cai 2002, pages 603 to 604,
display 4.13. In the lab X is caiX118Two, the sum over e in E of Li(N/e) - Li((N - N^θ)/e),
so the Li increment of each e is bounded here directly, proved, by N^θ / (e log((N - N^θ)/e)).
What remains is the paper's integration by parts of the double prime sum over e = p1 p2 in E,
by the prime number theorem, into the integral of display 4.13; that is the LEAF
leaf118TwoH_prime_sum. The endpoint fact that (N - N^θ)/e ≥ 2 for e in E and large N is the
EASY LEAF leaf118TwoH_endpoint. The assembly leaf118Two_huxley_split derives the exact
statement of leaf118Two_huxley.
AI wrote the Lean code, Claude, burst-20261207, session S3. Binary Goldbach is open.
-/
import LeanLab.Cai2002.Split118SieveTwoHuxleyPS

open Finset Real
noncomputable section
namespace LeanLab.Cai2002

/-- LEAF: Cai 2002 page 603 to 604, display 4.13, the integration by parts step: the sum
over e = p1 p2 in E of N^θ / (e log((N - N^θ)/e)), converted by the prime number theorem
and integration by parts in p1 and p2, is at most N^θ / log N times the integral from 2.29
to 10 of log(2.29 - 3.29/(s+1))/s, with factor 1 + o(1). Apply the proved weighted prime number theorem. -/
theorem leaf118TwoH_prime_sum (δ : ℝ) (hδ : 0 < δ) :
    ∃ N0 : ℕ, ∀ N : ℕ, N0 ≤ N →
      ∑ e ∈ caiE118Two N, (N : ℝ) ^ (0.95 : ℝ) /
          ((e : ℝ) * Real.log (((N : ℝ) - (N : ℝ) ^ (0.95 : ℝ)) / e)) ≤
        ((∫ s in (2.29 : ℝ)..10, Real.log (2.29 - 3.29 / (s + 1)) / s) + δ) *
          ((N : ℝ) ^ (0.95 : ℝ) / Real.log N) := by
  exact leaf118TwoH_prime_sum_split118PS δ hδ

/-- Cai 2002 pages 603 to 604, display 4.13. Combine the endpoint, prime sum
and Li increment bounds. -/
theorem leaf118Two_huxley_split (δ : ℝ) (hδ : 0 < δ) :
    ∃ N0 : ℕ, ∀ N : ℕ, N0 ≤ N →
      caiX118Two N 0.95 ≤
        ((∫ s in (2.29 : ℝ)..10, Real.log (2.29 - 3.29 / (s + 1)) / s) + δ) *
          ((N : ℝ) ^ (0.95 : ℝ) / Real.log N) := by
  obtain ⟨N1, h1⟩ := leaf118TwoH_endpoint
  obtain ⟨N2, h2⟩ := leaf118TwoH_prime_sum δ hδ
  refine ⟨max N1 N2, fun N hN => ?_⟩
  refine le_trans ?_ (h2 N (le_of_max_le_right hN))
  unfold caiX118Two
  apply Finset.sum_le_sum
  intro e he
  obtain ⟨hep, h2e⟩ := h1 N (le_of_max_le_left hN) e he
  have heR : (0 : ℝ) < e := by exact_mod_cast hep
  have hNθ : 0 ≤ (N : ℝ) ^ (0.95 : ℝ) := Real.rpow_nonneg (Nat.cast_nonneg N) _
  have hab : ((N : ℝ) - (N : ℝ) ^ (0.95 : ℝ)) / e ≤ (N : ℝ) / e :=
    div_le_div_of_nonneg_right (by linarith) heR.le
  refine le_trans (li118_inc_le_H _ _ h2e hab) (le_of_eq ?_)
  have hl : 0 < Real.log (((N : ℝ) - (N : ℝ) ^ (0.95 : ℝ)) / e) := Real.log_pos (by linarith)
  field_simp
  ring

end LeanLab.Cai2002

#print axioms LeanLab.Cai2002.li118_inc_le_H
#print axioms LeanLab.Cai2002.leaf118TwoH_endpoint
#print axioms LeanLab.Cai2002.leaf118Two_huxley_split
