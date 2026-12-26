/- Job B1 unit 33: proof of leaf_upper_short_majorant_distribution. AI wrote the Lean code. -/
/-
The target statement is false under its own hypotheses. This file proves its negation, with the same
binders and hypotheses, by the exact-density obstruction `upper_raw_fixed_center_impossible` of
`UpperDeletedSlope`, as already done in `RefuteUpperExactPrefixTask895`. Goldbach is open.
-/
import LeanLab.BHP1997.UpperDeletedSlope
import LeanLab.BHP1997.SPLIT_leaf_upper_short_majorant_exists

namespace LeanLab.BHP1997.DecompC165d
open Classical Complex Decomp132 DecompC165b

/-- CONDITIONAL on the stated inputs: the negation of `leaf_upper_short_majorant_distribution`. -/
theorem leaf_upper_short_majorant_distribution_b1_false
    (h4 : Thm4.Theorem4Paper) (h9 : MeanValue132.Lemma9) {ω : ℝ → ℝ}
    (hω : LeanLab.ChenDoubleSieve.Wu04Functional.IsBuchstab ω)
    (hz : LeanLab.ChenDoubleSieve.Wu04Functional.ZeroBelowOne ω)
    {B ε : ℝ} (hB : 0 ≤ B) (hε : 0 < ε) (hε8 : ε ≤ 1 / 10 ^ 8) :
    ¬ Task308.ShortDistribution ε
      (ω (1/(1/4+(2*(1/16-1/10^5))/8-ε)) / (1/4+(2*(1/16-1/10^5))/8-ε) +
        upperDeletedIntegral ω ε)
      (fun x m => if m ∈ rightInterval ε x then
        upperG ε (x ^ (11 / 20 + ε)) m + upperJ ε (x ^ (11 / 20 + ε)) m else 0) := by
  intro hdist
  apply upper_raw_fixed_center_impossible hω hz hε hε8
  refine ⟨_, hdist, 0, fun x _ m hm => ?_⟩
  rw [ite_eq_left hm]
  exact leaf_upper_raw_weight_le_two_positive ε _ m

/-- Sanity check that the restated type is the target's type. -/
example (h4 : Thm4.Theorem4Paper) (h9 : MeanValue132.Lemma9) {ω : ℝ → ℝ}
    (hω : LeanLab.ChenDoubleSieve.Wu04Functional.IsBuchstab ω)
    (hz : LeanLab.ChenDoubleSieve.Wu04Functional.ZeroBelowOne ω)
    {B ε : ℝ} (hB : 0 ≤ B) (hε : 0 < ε) (hε8 : ε ≤ 1 / 10 ^ 8) :
    ¬ (type_of% (@leaf_upper_short_majorant_distribution h4 h9 ω hω hz B ε hB hε hε8)) :=
  leaf_upper_short_majorant_distribution_b1_false h4 h9 hω hz hB hε hε8

end LeanLab.BHP1997.DecompC165d
