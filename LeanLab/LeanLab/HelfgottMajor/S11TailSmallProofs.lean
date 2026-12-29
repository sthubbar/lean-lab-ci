import LeanLab.HelfgottMajor.S11TailSmallLayer

/-!
S11 fifth pass on the tail unit, built on S11TailSmallLayer. The exact calculus
proofs now live in the earlier module under the same declaration names. This file
retains the type checks and the assembly of P0014 Lemma 4.3, page 38.

AI wrote this Lean code. Binary Goldbach is open.
-/

namespace LeanLab.HelfgottMajor.S11TailSmallProofs
open Real MeasureTheory Filter Topology LeanLab.HelfgottArcs
open LeanLab.HelfgottMajor.SplitGaussian123 LeanLab.HelfgottMajor.S11TailSplit
open LeanLab.HelfgottMajor.S11TailSmallLayer

example : type_of% @S11TailSmallLayer.smallEnv_eq_integral = type_of% @smallEnv_eq_integral :=
  rfl

example : type_of% @S11TailSmallLayer.small_density_le = type_of% @small_density_le := rfl

example : type_of% @S11TailSmallLayer.small_ibp = type_of% @small_ibp := rfl

/-- PROVED, CONDITIONAL ONLY ON ZeroCount1623.book_zero_count through
`Prep1121TailRepair.count_increment_le`: the exact statement of the MEDIUM LEAF
`S11TailSplit.lemma_4_3_small_env`, P0014 Lemma 4.3, page 38, for the majorant of display 3.3,
both half planes, boundary term kept. The proof of
`S11TailSmallLayer.lemma_4_3_small_env_layer` with the three calculus proofs imported from that module. -/
theorem lemma_4_3_small_env_proved (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q)
    (hχ : χ.IsPrimitive) (δ T : ℝ) (hT : max (4 * π ^ 2 * |δ|) 100 ≤ T) :
    Summable (fun ρ : TailIdx χ T =>
      (ZeroCount1623.mult χ ρ.val : ℝ) * smallEnv δ |ρ.val.im|) ∧
    (∑' ρ : TailIdx χ T, (ZeroCount1623.mult χ ρ.val : ℝ) * smallEnv δ |ρ.val.im|) ≤
      smallBound q δ T := by
  exact S11TailSmallLayer.lemma_4_3_small_env_layer q χ hχ δ T hT

example : type_of% @S11TailSplit.lemma_4_3_small_env = type_of% @lemma_4_3_small_env_proved :=
  rfl

end LeanLab.HelfgottMajor.S11TailSmallProofs

#print axioms LeanLab.HelfgottMajor.S11TailSmallProofs.smallEnv_eq
#print axioms LeanLab.HelfgottMajor.S11TailSmallProofs.hasDerivAt_neg_smallEnv
#print axioms LeanLab.HelfgottMajor.S11TailSmallProofs.tendsto_neg_smallEnv
#print axioms LeanLab.HelfgottMajor.S11TailSmallProofs.smallEnv_eq_integral
#print axioms LeanLab.HelfgottMajor.S11TailSmallProofs.sqrt_le_exp
#print axioms LeanLab.HelfgottMajor.S11TailSmallProofs.smallEnv_le_tailEnv
#print axioms LeanLab.HelfgottMajor.S11TailSmallProofs.continuousOn_smallEnv
#print axioms LeanLab.HelfgottMajor.S11TailSmallProofs.integrable_smallEnv_mul
#print axioms LeanLab.HelfgottMajor.S11TailSmallProofs.small_density_le
#print axioms LeanLab.HelfgottMajor.S11TailSmallProofs.smallEnvDeriv_le
#print axioms LeanLab.HelfgottMajor.S11TailSmallProofs.continuousOn_smallEnvDeriv
#print axioms LeanLab.HelfgottMajor.S11TailSmallProofs.integrable_smallEnvDeriv_mul
#print axioms LeanLab.HelfgottMajor.S11TailSmallProofs.tendsto_smallEnv_mul
#print axioms LeanLab.HelfgottMajor.S11TailSmallProofs.small_ibp_main
#print axioms LeanLab.HelfgottMajor.S11TailSmallProofs.small_ibp_error
#print axioms LeanLab.HelfgottMajor.S11TailSmallProofs.small_ibp
#print axioms LeanLab.HelfgottMajor.S11TailSmallProofs.lemma_4_3_small_env_proved
