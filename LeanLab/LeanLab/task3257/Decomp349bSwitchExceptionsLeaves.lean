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

/-- At N equal two there is no switched pair, since the product of the two coordinates of
a switched pair lies strictly between N to two kappa two and N, which is empty at N
equal two. -/
private lemma switchedPairs_two_eq_empty (i : Fin 12)
    (hi : i ∈ ({6, 7, 9} : Finset (Fin 12))) : switchedPairs 2 i = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]
  intro x hx
  obtain ⟨hp, hq, -, -, -, -⟩ := switchedPairs_properties hx
  obtain ⟨-, hlt⟩ := swp_pq_bounds (le_refl 2) hx hi
  have hp2 : (2 : ℝ) ≤ (x.1 : ℝ) := by exact_mod_cast hp.two_le
  have hq2 : (2 : ℝ) ≤ (x.2 : ℝ) := by exact_mod_cast hq.two_le
  have hmul : (2 : ℝ) * 2 ≤ (x.1 : ℝ) * (x.2 : ℝ) :=
    mul_le_mul hp2 hq2 (by norm_num) (by linarith)
  have hlt2 : (x.1 : ℝ) * (x.2 : ℝ) < 2 := by
    have h := hlt
    norm_num at h
    exact h
  linarith [hmul, hlt2]

/-- Wu 2004 page 40, the N over p squared q part of the switched exceptions, at each of the
three switched coordinates: at most two N to one minus kappa two times log N squared.
For N at least three this is the finite reciprocal bound of `sum_div_pq_le` improved by
one factor log N; at N equal two the sum is empty. -/
private lemma switchedPairs_sum_inv_le {N : ℕ} (hN : 2 ≤ N) {i : Fin 12}
    (hi : i ∈ ({6, 7, 9} : Finset (Fin 12))) :
    (∑ q ∈ switchedPairs N i, (N : ℝ) / ((q.1 : ℝ) * (q.1 * q.2))) ≤
      2 * (N : ℝ) ^ (1 - kappa2) * (log N) ^ 2 := by
  have hcast : (1 : ℝ) - kappa2 = (221 : ℝ) / 250 := by norm_num [kappa2]
  rcases Nat.lt_or_ge N 3 with h | h
  · have h2 : N = 2 := by omega
    subst h2
    rw [switchedPairs_two_eq_empty i hi, Finset.sum_empty, hcast]
    have h1 : (0 : ℝ) ≤ (2 : ℝ) ^ ((221 : ℝ) / 250) := Real.rpow_nonneg (by norm_num) _
    have h2' : (0 : ℝ) ≤ (Real.log 2) ^ 2 := sq_nonneg _
    have h3 : (0 : ℝ) ≤ (2 : ℝ) ^ ((221 : ℝ) / 250) * (Real.log 2) ^ 2 :=
      mul_nonneg h1 h2'
    nlinarith [h3]
  · have hmain := sum_div_pq_le h hi
    rw [hcast]
    refine le_trans hmain ?_
    have hlog : (1 : ℝ) ≤ log N := by
      rw [Real.le_log_iff_exp_le (by positivity)]
      have h3 : (3 : ℝ) ≤ (N : ℝ) := by exact_mod_cast h
      linarith [Real.exp_one_lt_three]
    have hpos : (0 : ℝ) ≤ 2 * (N : ℝ) ^ ((221 : ℝ) / 250) := by positivity
    have hL0 : (0 : ℝ) ≤ log N := by linarith
    have hstep : (0 : ℝ) ≤ 2 * (N : ℝ) ^ ((221 : ℝ) / 250) * (log N - 1) :=
      mul_nonneg hpos (by linarith)
    have hfin : (0 : ℝ) ≤
        (2 * (N : ℝ) ^ ((221 : ℝ) / 250) * (log N - 1)) * log N := mul_nonneg hstep hL0
    nlinarith [hfin]

/-- LEAF: Wu 2004 page 40, the N over p squared q part of the switched exceptions at
coordinate 6 is at most two N to one minus kappa two times log N squared. -/
theorem switchedPairs_sum_inv_six {N : ℕ} (hN : 2 ≤ N) :
    (∑ q ∈ switchedPairs N (6 : Fin 12), (N : ℝ) / ((q.1 : ℝ) * (q.1 * q.2))) ≤
      2 * (N : ℝ) ^ (1 - kappa2) * (log N) ^ 2 :=
  switchedPairs_sum_inv_le hN (by decide)

/-- LEAF: Wu 2004 page 40, the N over p squared q part of the switched exceptions at
coordinate 7 is at most two N to one minus kappa two times log N squared. -/
theorem switchedPairs_sum_inv_seven {N : ℕ} (hN : 2 ≤ N) :
    (∑ q ∈ switchedPairs N (7 : Fin 12), (N : ℝ) / ((q.1 : ℝ) * (q.1 * q.2))) ≤
      2 * (N : ℝ) ^ (1 - kappa2) * (log N) ^ 2 :=
  switchedPairs_sum_inv_le hN (by decide)

/-- LEAF: Wu 2004 page 40, the N over p squared q part of the switched exceptions at
coordinate 9 is at most two N to one minus kappa two times log N squared. -/
theorem switchedPairs_sum_inv_nine {N : ℕ} (hN : 2 ≤ N) :
    (∑ q ∈ switchedPairs N (9 : Fin 12), (N : ℝ) / ((q.1 : ℝ) * (q.1 * q.2))) ≤
      2 * (N : ℝ) ^ (1 - kappa2) * (log N) ^ 2 :=
  switchedPairs_sum_inv_le hN (by decide)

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
