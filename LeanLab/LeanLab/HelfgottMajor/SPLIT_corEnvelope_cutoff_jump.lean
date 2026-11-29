import LeanLab.HelfgottMajor.Decomp503a

namespace LeanLab.HelfgottMajor.Decomp269c

open Real Set Filter SplitGaussian123
open scoped Topology

/-- LEAF. Class EASY. At the positive switch of P0014 display 4.34 on page 41 the
left limit of the envelope is strictly above its value. The downward jump comes from
rounding the two exponents separately. -/
theorem corEnvelope_cutoff_jump (δ : ℝ) (hδ : δ ≠ 0) :
    let c := (3 / 2 : ℝ) * (π * δ) ^ 2
    Tendsto (corEnvelope δ) (𝓝[<] c) (𝓝 (exp (-0.15975 * c))) ∧
      corEnvelope δ c < exp (-0.15975 * c) := by
  dsimp only
  let c := (3 / 2 : ℝ) * (π * δ) ^ 2
  change Tendsto (corEnvelope δ) (𝓝[<] c) (𝓝 (exp (-0.15975 * c))) ∧
    corEnvelope δ c < exp (-0.15975 * c)
  have hd : π * δ ≠ 0 := mul_ne_zero pi_ne_zero hδ
  have hc : 0 < c := mul_pos (by norm_num) (sq_pos_of_ne_zero hd)
  constructor
  · let g : ℝ → ℝ := fun t => exp (-0.1065 * (t / (π * δ)) ^ 2)
    have hgc : g c = exp (-0.15975 * c) := by
      apply congrArg exp
      rw [div_pow]
      dsimp [c]
      field_simp [hd]
      ring
    have hg : Continuous g := by dsimp [g]; fun_prop
    have hlim := (hg.tendsto c).mono_left (nhdsWithin_le_nhds (s := Iio c))
    rw [hgc] at hlim
    refine hlim.congr' ?_
    filter_upwards [self_mem_nhdsWithin,
      (eventually_gt_nhds hc).filter_mono nhdsWithin_le_nhds] with t ht hpos
    have ht' : |t| < 3 / 2 * (π * δ) ^ 2 := by
      simpa [abs_of_pos hpos, ← show c = _ from rfl] using ht
    simp [corEnvelope, ht', g]
  · rw [corEnvelope, abs_of_pos hc, ite_eq_right (show ¬ c < 3 / 2 * (π * δ) ^ 2 from
      lt_irrefl c), exp_lt_exp]
    nlinarith

end LeanLab.HelfgottMajor.Decomp269c
