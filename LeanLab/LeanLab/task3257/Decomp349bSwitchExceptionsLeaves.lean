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

/-- No switched pair exists at `N = 2`, since the second prime would be at least three
while the square-root cut forces it below the square root of one. -/
private lemma switchedPairs_two_empty (i : Fin 12) : switchedPairs 2 i = ∅ := by
  ext x
  constructor
  · intro hx
    obtain ⟨hp, hq, _, _, hpq, hroot⟩ := switchedPairs_properties hx
    have hp2 : 2 ≤ x.1 := hp.two_le
    have hq3 : 3 ≤ x.2 := by omega
    have hp0 : (0 : ℝ) < (x.1 : ℝ) := by exact_mod_cast hp.pos
    have hq0 : (0 : ℝ) ≤ (x.2 : ℝ) := by exact_mod_cast hq.pos
    have hsq : (x.2 : ℝ) ^ 2 < 2 / (x.1 : ℝ) := (Real.lt_sqrt hq0).mp hroot
    have hp2r : (2 : ℝ) ≤ (x.1 : ℝ) := by exact_mod_cast hp2
    have hdiv : 2 / (x.1 : ℝ) ≤ 1 := (div_le_one (by norm_num) hp2r)
    have hq3r : (3 : ℝ) ≤ (x.2 : ℝ) := by exact_mod_cast hq3
    nlinarith
  · intro hx
    simpa using hx

/-- LEAF: Wu 2004 page 40, the N over p squared q part of the switched exceptions at
coordinate 6 is at most two N to one minus kappa two times log N squared. -/
theorem switchedPairs_sum_inv_six {N : ℕ} (hN : 2 ≤ N) :
    (∑ q ∈ switchedPairs N (6 : Fin 12), (N : ℝ) / ((q.1 : ℝ) * (q.1 * q.2))) ≤
      2 * (N : ℝ) ^ (1 - kappa2) * (log N) ^ 2 := by
  rcases Nat.eq_two_or_ge_three hN with hN2 | hN3
  · subst N
    rw [switchedPairs_two_empty]
    positivity
  · have hbound := sum_div_pq_le hN3 (i := 6) (by decide)
    have hexp : (1 : ℝ) - kappa2 = (221 : ℝ) / 250 := by norm_num [kappa2]
    rw [hexp] at hbound
    have hlog : 1 ≤ Real.log N := by
      rw [Real.le_log_iff_exp_le (by positivity)]
      have h3 : (3 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN3
      have he : Real.exp 1 < 3 := Real.exp_one_lt_three
      linarith
    nlinarith [hbound]

/-- LEAF: Wu 2004 page 40, the N over p squared q part of the switched exceptions at
coordinate 7 is at most two N to one minus kappa two times log N squared. -/
theorem switchedPairs_sum_inv_seven {N : ℕ} (hN : 2 ≤ N) :
    (∑ q ∈ switchedPairs N (7 : Fin 12), (N : ℝ) / ((q.1 : ℝ) * (q.1 * q.2))) ≤
      2 * (N : ℝ) ^ (1 - kappa2) * (log N) ^ 2 := by
  rcases Nat.eq_two_or_ge_three hN with hN2 | hN3
  · subst N
    rw [switchedPairs_two_empty]
    positivity
  · have hbound := sum_div_pq_le hN3 (i := 7) (by decide)
    have hexp : (1 : ℝ) - kappa2 = (221 : ℝ) / 250 := by norm_num [kappa2]
    rw [hexp] at hbound
    have hlog : 1 ≤ Real.log N := by
      rw [Real.le_log_iff_exp_le (by positivity)]
      have h3 : (3 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN3
      have he : Real.exp 1 < 3 := Real.exp_one_lt_three
      linarith
    nlinarith [hbound]

/-- LEAF: Wu 2004 page 40, the N over p squared q part of the switched exceptions at
coordinate 9 is at most two N to one minus kappa two times log N squared. -/
theorem switchedPairs_sum_inv_nine {N : ℕ} (hN : 2 ≤ N) :
    (∑ q ∈ switchedPairs N (9 : Fin 12), (N : ℝ) / ((q.1 : ℝ) * (q.1 * q.2))) ≤
      2 * (N : ℝ) ^ (1 - kappa2) * (log N) ^ 2 := by
  rcases Nat.eq_two_or_ge_three hN with hN2 | hN3
  · subst N
    rw [switchedPairs_two_empty]
    positivity
  · have hbound := sum_div_pq_le hN3 (i := 9) (by decide)
    have hexp : (1 : ℝ) - kappa2 = (221 : ℝ) / 250 := by norm_num [kappa2]
    rw [hexp] at hbound
    have hlog : 1 ≤ Real.log N := by
      rw [Real.le_log_iff_exp_le (by positivity)]
      have h3 : (3 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN3
      have he : Real.exp 1 < 3 := Real.exp_one_lt_three
      linarith
    nlinarith [hbound]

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
