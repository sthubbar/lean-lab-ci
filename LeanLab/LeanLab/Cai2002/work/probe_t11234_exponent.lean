import LeanLab.Cai2002.SPLIT_leaf_wuHux_density_high_band

-- Probe (task11234): the exponent comparison that the zero-count route needs on the
-- lower half band 5/6 ≤ σ ≤ 7/8. This is the step my attempt must get past.
example (σ : ℝ) (h56 : 5 / 6 ≤ σ) (h78 : σ ≤ 7 / 8) :
    (1 : ℝ) ≤ 12 / 5 * (1 - σ) := by linarith
