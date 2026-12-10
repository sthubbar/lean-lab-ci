/-
Split of leaf118_sieve_three for FREE-nv-14 task6894.
AI wrote the Lean code. Binary Goldbach is open.
-/
import LeanLab.Cai2002.Decomp118
import LeanLab.Cai2002.Decomp337c

open Filter Finset Real
open scoped Topology

noncomputable section
namespace LeanLab.Cai2002

/-- LEAF. Bound the all large prime pair sum by its integral coefficient plus any positive reserve. -/
theorem LEAF_pair_sum_estimate (δ : ℝ) (hδ : 0 < δ) :
    ∃ N0 : ℕ, ∀ N : ℕ, N0 ≤ N →
      sieveThreePairSum337 N ≤ sieveThreeCoefficient337 + δ := by
  exact leaf337_three_pair_sum δ hδ

/-- LEAF: Cai page 604 displays 4.8 to 4.15. Bound the closed switched prime pair count by the pair sum times the main scale. -/
theorem LEAF_switching_estimate (δ : ℝ) (hδ : 0 < δ) :
    ∃ N0 : ℕ, ∀ N : ℕ, Even N → N0 ≤ N →
      (((switchedClosedIndex337 N (switchedThreeE306 N)).filter
        (fun b => (N - b.1 * b.2).Prime)).card : ℝ) ≤
          (sieveThreePairSum337 N + δ) *
            (C N * (N : ℝ) ^ (0.95 : ℝ) / Real.log N ^ 2) := by
  sorry

/-- ASSEMBLY. Combine the closed switched count, the all large pair estimate, and the constant margin. -/
theorem leaf118_sieve_three_F6894 :
    ∃ N0 : ℕ, ∀ N : ℕ, Even N → N0 ≤ N →
      (S3 N 0.95 : ℝ) ≤
        0.1564 * (C N * (N : ℝ) ^ (0.95 : ℝ) / Real.log N ^ 2) := by
  obtain ⟨N0, h0⟩ := LEAF_switching_estimate 0.00001 (by norm_num)
  obtain ⟨N1, h1⟩ := LEAF_pair_sum_estimate 0.00001 (by norm_num)
  refine ⟨max 2 (max N0 N1), fun N he hN => ?_⟩
  have h2 : 2 ≤ N := (le_max_left ..).trans hN
  have h0N : N0 ≤ N := (le_max_left N0 N1).trans ((le_max_right ..).trans hN)
  have h1N : N1 ≤ N := (le_max_right N0 N1).trans ((le_max_right ..).trans hN)
  apply (Nat.cast_le.mpr (sieve_three_closed337 N h2)).trans
  apply (h0 N he h0N).trans
  apply mul_le_mul_of_nonneg_right _ (leaf118_scale_pos N h2).le
  have hc : sieveThreeCoefficient337 ≤ 0.15635 := eq415_margin118
  have hpair := h1 N h1N
  linarith

end LeanLab.Cai2002
