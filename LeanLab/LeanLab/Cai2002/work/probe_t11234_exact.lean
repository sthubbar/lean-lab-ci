import LeanLab.Cai2002.SPLIT_leaf_wuHux_density_high_band

-- Probe (task11234): exhaustive search for a direct Mathlib/project proof of the goal.
open Lean Lab LeanLab.Cai2002 in
example :
    ∃ K B : ℝ, 0 < K ∧ 0 ≤ B ∧ ∀ T σ : ℝ, 2 ≤ T → 5 / 6 ≤ σ → σ ≤ 7 / 8 →
      ∑ ρ ∈ (wuHux_zeros_finite T).toFinset.filter (fun ρ => σ ≤ ρ.re),
          (analyticOrderNatAt riemannZeta ρ : ℝ) ≤
        K * T ^ (12 / 5 * (1 - σ)) * Real.log T ^ B := by
  exact?
