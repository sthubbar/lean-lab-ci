import LeanLab.ChenDoubleSieve.Decomp349bSwitchExceptions

/-!
Split of the summed step `leaf_switch_exceptions_sum` of `Decomp349bSwitchExceptions`,
Wu 2004 page 40, carried out of the branch `free-nv-step/task3257`: the N over p squared q
sum over the switched pairs is bounded coordinate by coordinate for the switched
coordinates 6, 7 and 9, and the three coordinate bounds are summed here.
Source: https://arxiv.org/pdf/0705.1652.
AI wrote the Lean code. Binary Goldbach is open.
-/
noncomputable section
open Real Finset Filter Set
open scoped Classical Topology
namespace LeanLab.ChenDoubleSieve.Task3257
open Task275 Task349

/-- LEAF: Wu 2004 page 40, the N over p squared q part of the switched exceptions at
coordinate 6 is at most two N to one minus kappa two times log N squared. -/
theorem switchedPairs_sum_inv_six {N : ℕ} (hN : 2 ≤ N) :
    (∑ q ∈ switchedPairs N (6 : Fin 12), (N : ℝ) / ((q.1 : ℝ) * (q.1 * q.2))) ≤
      2 * (N : ℝ) ^ (1 - kappa2) * (log N) ^ 2 := by
  sorry

/-- LEAF: Wu 2004 page 40, the N over p squared q part of the switched exceptions at
coordinate 7 is at most two N to one minus kappa two times log N squared. -/
theorem switchedPairs_sum_inv_seven {N : ℕ} (hN : 2 ≤ N) :
    (∑ q ∈ switchedPairs N (7 : Fin 12), (N : ℝ) / ((q.1 : ℝ) * (q.1 * q.2))) ≤
      2 * (N : ℝ) ^ (1 - kappa2) * (log N) ^ 2 := by
  sorry

/-- LEAF: Wu 2004 page 40, the N over p squared q part of the switched exceptions at
coordinate 9 is at most two N to one minus kappa two times log N squared. -/
theorem switchedPairs_sum_inv_nine {N : ℕ} (hN : 2 ≤ N) :
    (∑ q ∈ switchedPairs N (9 : Fin 12), (N : ℝ) / ((q.1 : ℝ) * (q.1 * q.2))) ≤
      2 * (N : ℝ) ^ (1 - kappa2) * (log N) ^ 2 := by
  sorry

/-- The N over p squared q sum of the summed step, over the three switched coordinates,
from the three coordinate leaves. CONDITIONAL ON switchedPairs_sum_inv_six,
switchedPairs_sum_inv_seven and switchedPairs_sum_inv_nine. -/
theorem switchedPairs_sum_inv_three {N : ℕ} (hN : 2 ≤ N) :
    (∑ i ∈ ({6, 7, 9} : Finset (Fin 12)),
        ∑ q ∈ switchedPairs N i, (N : ℝ) / ((q.1 : ℝ) * (q.1 * q.2))) ≤
      6 * (N : ℝ) ^ (1 - kappa2) * (log N) ^ 2 := by
  have h6 := switchedPairs_sum_inv_six hN
  have h7 := switchedPairs_sum_inv_seven hN
  have h9 := switchedPairs_sum_inv_nine hN
  have hsplit : (∑ i ∈ ({6, 7, 9} : Finset (Fin 12)),
        ∑ q ∈ switchedPairs N i, (N : ℝ) / ((q.1 : ℝ) * (q.1 * q.2)))
      = (∑ q ∈ switchedPairs N (6 : Fin 12), (N : ℝ) / ((q.1 : ℝ) * (q.1 * q.2)))
        + (∑ q ∈ switchedPairs N (7 : Fin 12), (N : ℝ) / ((q.1 : ℝ) * (q.1 * q.2)))
        + (∑ q ∈ switchedPairs N (9 : Fin 12), (N : ℝ) / ((q.1 : ℝ) * (q.1 * q.2))) := by
    rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
    ring
  rw [hsplit]
  nlinarith [h6, h7, h9]

end LeanLab.ChenDoubleSieve.Task3257
