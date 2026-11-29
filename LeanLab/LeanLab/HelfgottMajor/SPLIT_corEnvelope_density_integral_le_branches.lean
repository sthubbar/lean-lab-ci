import LeanLab.HelfgottMajor.Prep1121TailRepair

namespace LeanLab.HelfgottMajor.Decomp269c

open Real MeasureTheory SplitGaussian123 Prep1121TailRepair

/-- LEAF. Class EASY. The integral of the exact piecewise envelope of P0014
display 4.35 on page 41 is bounded by the sum of the individual branch integrals.
The jump at the branch switch is compatible with measurability. -/
theorem corEnvelope_density_integral_le_branches (q : ℕ) [NeZero q] (δ T : ℝ)
    (hT : 100 ≤ T) :
    (∫ t in Set.Ioi T, corEnvelope δ t * TailIntegral123.countDensity q t) ≤
      TailIntegral123.expTailIntegral q T + TailIntegral123.gaussianTailIntegral q δ T := by
  have hT1 : 1 ≤ T := by linarith
  have hq : (1 : ℝ) ≤ q := by exact_mod_cast NeZero.pos q
  have hρ (t : ℝ) (ht : t ∈ Set.Ioi T) : 0 ≤ TailIntegral123.countDensity q t := by
    have ht100 : 100 < t := hT.trans_lt ht
    have hlog : 0 ≤ log ((q : ℝ) * t / (2 * π)) := by
      apply log_nonneg
      rw [le_div_iff₀ (by positivity), one_mul]
      have hqt : t ≤ (q : ℝ) * t := by
        simpa using mul_le_mul_of_nonneg_right hq (by linarith : 0 ≤ t)
      linarith [pi_lt_four]
    unfold TailIntegral123.countDensity
    have ht0 : 0 < t := by linarith
    positivity
  have hpoint (t : ℝ) (ht : t ∈ Set.Ioi T) :
      corEnvelope δ t * TailIntegral123.countDensity q t ≤
        tailEnv δ t * TailIntegral123.countDensity q t := by
    have ht0 : 0 ≤ t := (by norm_num : (0 : ℝ) ≤ 100).trans (hT.trans ht.le)
    apply mul_le_mul_of_nonneg_right _ (hρ t ht)
    simpa only [tailEnv, abs_of_nonneg ht0] using corEnvelope_le δ t
  have hM :
      Measurable fun t : ℝ => corEnvelope δ t * TailIntegral123.countDensity q t := by
    refine (Measurable.ite ?_ ?_ ?_).mul ?_
    · exact measurableSet_lt (by fun_prop) measurable_const
    · fun_prop
    · fun_prop
    · unfold TailIntegral123.countDensity
      fun_prop
  have hmajor := (integrable_env_mul δ hT1 _ (continuousOn_countDensity q hT1)
    (fun t ht => countDensity_bound q (hT1.trans ht))).1
  have hI : IntegrableOn (fun t => corEnvelope δ t * TailIntegral123.countDensity q t)
      (Set.Ioi T) := by
    refine hmajor.mono' hM.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have hcor : 0 ≤ corEnvelope δ t := by unfold corEnvelope; split_ifs <;> positivity
    rw [Real.norm_of_nonneg (mul_nonneg hcor (hρ t ht))]
    exact hpoint t ht
  exact (setIntegral_mono_on hI hmajor measurableSet_Ioi hpoint).trans_eq
    (tailEnv_integral_split q δ hT1)

end LeanLab.HelfgottMajor.Decomp269c
