/-
Split of `kp_mean_leaf_p3` into two LEAF steps: existence of the mean value along
`2^d - 1`, and the numerical bound on that mean value.
-/
import LeanLab.LZPowersOfTwo.Burst9KP

open Real Finset Filter
noncomputable section
namespace LeanLab.LZPowersOfTwo.Burst9Table

open LeanLab.LZPowersOfTwo LeanLab.LZPowersOfTwo.Burst8P2

/-- LEAF: the first step, the normalized partial sums `kpF n / n` of the singular
series along `2^d - 1` have a finite real limit `ν`. -/
theorem kp_mean_limit_exists_leaf :
    ∃ ν : ℝ, Tendsto (fun n : ℕ => kpF n / n) atTop (nhds ν) := by
  sorry

/-- LEAF: the second step, any real limit `ν` of `kpF n / n` satisfies the strict
numerical bound `twinC0 * ν - 1 < 0.2792521041`. -/
theorem kp_mean_value_bound_leaf (ν : ℝ)
    (hν : Tendsto (fun n : ℕ => kpF n / n) atTop (nhds ν)) :
    twinC0 * ν - 1 < 0.2792521041 := by
  obtain ⟨A, hA, hAb⟩ := khalfalah_pintz_lemma1_p2
  have hc := (cesaro_p3 kpF ν hν).const_mul (2 * twinC0)
  have hc' := hc.sub_const 1
  rw [show 2 * twinC0 * (ν / 2) - 1 = twinC0 * ν - 1 by ring] at hc'
  have hseq : Tendsto (fun N : ℕ => S1 N / (2 * (N : ℝ) ^ 2) - 1) atTop (nhds (twinC0 * ν - 1)) := by
    apply hc'.congr'
    filter_upwards [eventually_ge_atTop 1] with N hN
    have hN0 : (N : ℝ) ≠ 0 := by positivity
    rw [S1_eq_p3]
    field_simp
    ring
  have hEq : twinC0 * ν - 1 = A := tendsto_nhds_unique hseq hA
  rw [hEq]
  exact hAb

/-- Assembly of the two leaves into the stated existence and bound. -/
theorem kp_mean_leaf_p3_split :
    ∃ ν : ℝ, Tendsto (fun n : ℕ => kpF n / n) atTop (nhds ν) ∧
      twinC0 * ν - 1 < 0.2792521041 := by
  obtain ⟨ν, hν⟩ := kp_mean_limit_exists_leaf
  exact ⟨ν, hν, kp_mean_value_bound_leaf ν hν⟩

end LeanLab.LZPowersOfTwo.Burst9Table
