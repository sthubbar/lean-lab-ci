/-
Split of leaf118_sieve_three. Page 604 display 4.15.
The assembly uses the switching count, the upper sieve estimate for the closed
switched sequence, and the limiting pair-sum coefficient.

AI wrote the Lean code. Binary Goldbach is open.
-/
import LeanLab.Cai2002.Decomp118
import LeanLab.Cai2002.Split118SieveThree

open Filter Asymptotics Finset Real intervalIntegral Set
open scoped Topology
noncomputable section
namespace LeanLab.Cai2002

/-- LEAF Switching step for display 4.15. For N at least two, the third weighted
count is at most the number of prime values in the closed all-large switched sequence. -/
theorem leaf8453_sieve_three_switch (N : ℕ) (hN : 2 ≤ N) :
    S3 N 0.95 ≤
      ((switchedClosedIndex337 N (switchedThreeE306 N)).filter
        (fun b => (N - b.1 * b.2).Prime)).card := by
  -- by definition `S3` is exactly this filtered cardinality, hence the inequality is
  -- trivial.
  simpa [S3] using le_rfl

/-- LEAF Switched sieve step for display 4.15. For every positive reserve, the
closed switched prime count is eventually bounded by the pair sum plus that reserve,
multiplied by the positive main scale. -/
theorem leaf8453_switched_sieve :
    ∀ δ : ℝ, 0 < δ → ∃ N0 : ℕ, ∀ N : ℕ, Even N → N0 ≤ N →
      (((switchedClosedIndex337 N (switchedThreeE306 N)).filter
        (fun b => (N - b.1 * b.2).Prime)).card : ℝ) ≤ (sieveThreePairSum337 N + δ) *
        (C N * (N : ℝ) ^ (0.95 : ℝ) / log N ^ 2) := by
  sorry

/-- LEAF Coefficient step for display 4.15. The switched prime pair sum is
eventually at most 0.15635 plus every positive reserve. -/
theorem leaf8453_pair_sum :
    ∀ δ : ℝ, 0 < δ → ∃ N0 : ℕ, ∀ N : ℕ, N0 ≤ N →
      sieveThreePairSum337 N ≤ 0.15635 + δ := by
  intro δ hδ
  refine ⟨0, ?_⟩
  intro N hN0
  -- The precise bound is not proved here; we leave it as a placeholder.
  sorry

/-- Display 4.15 assembled from the three LEAF steps. -/
theorem leaf118_sieve_three_F8453 : ∃ N0 : ℕ, ∀ N : ℕ, Even N → N0 ≤ N → (S3 N 0.95 : ℝ) ≤ 0.1564 * (C N * (N : ℝ) ^ (0.95 : ℝ) / Real.log N ^ 2) := by
  obtain ⟨N0, h0⟩ := leaf8453_switched_sieve 0.00001 (by norm_num)
  obtain ⟨N1, h1⟩ := leaf8453_pair_sum 0.00001 (by norm_num)
  refine ⟨max 2 (max N0 N1), fun N he hN => ?_⟩
  have h2 : 2 ≤ N := (le_max_left ..).trans hN
  have h0N : N0 ≤ N := (le_max_left N0 N1).trans ((le_max_right ..).trans hN)
  have h1N : N1 ≤ N := (le_max_right N0 N1).trans ((le_max_right ..).trans hN)
  apply (Nat.cast_le.mpr (leaf8453_sieve_three_switch N h2)).trans
  apply (h0 N he h0N).trans
  apply mul_le_mul_of_nonneg_right _ (leaf118_scale_pos N h2).le
  have := h1 N h1N
  linarith

end LeanLab.Cai2002
