/-
FALSE leaf witness for `leaf_upper_short_majorant_distribution` of
SPLIT_leaf_upper_short_majorant_exists. The leaf asks for the short-interval
character distribution of the masked two-positive-piece family at the exact
left endpoint density. That conclusion is refuted by
`upper_raw_fixed_center_impossible` in `UpperDeletedSlope`: the raw upper weight
has excess of order Y / (log x)^2 infinitely often at that density, while the
leaf's short-distribution clause would force an upper bound with saving
(log x)^(-3). The proof below provides the Buchstab model and the cited inputs
to the leaf's function type and derives the contradiction.
AI wrote the Lean code. Goldbach is open.
-/
import LeanLab.BHP1997.SPLIT_leaf_upper_short_majorant_exists
import LeanLab.BHP1997.UpperDeletedSlope
import LeanLab.BHP1997.Decomp308a
import LeanLab.BHP1997.DecompC165a
import LeanLab.BHP1997.DecompC165b

namespace LeanLab.BHP1997.DecompC165d
open Classical Complex Decomp132 DecompC165b

/-- FALSE, as written in Lean: `leaf_upper_short_majorant_distribution` fails under
its own hypotheses. The exact left endpoint density is incompatible with the
short-distribution clause for the masked two-positive-piece family, since that
family dominates the raw upper weight on the short interval while the raw upper
weight exceeds the density main term by a fixed multiple of `Y / (log x)^2`
infinitely often. -/
theorem not_leaf_upper_short_majorant_distribution :
    ¬ (type_of% @leaf_upper_short_majorant_distribution) := by
  intro h
  obtain ⟨ω, hω, hz⟩ := LeanLab.BHP1997.Task308.buchstab_model_exists
  have hε : (0 : ℝ) < 1 / 10 ^ 8 := by norm_num
  have hε8 : (1 / 10 ^ 8 : ℝ) ≤ 1 / 10 ^ 8 := le_rfl
  have hB : (0 : ℝ) ≤ 0 := le_rfl
  have hdist : Task308.ShortDistribution (1 / 10 ^ 8)
      (ω (1 / (1 / 4 + 2 * (1 / 16 - 1 / 10 ^ 5) / 8 - (1 / 10 ^ 8 : ℝ))) /
          (1 / 4 + 2 * (1 / 16 - 1 / 10 ^ 5) / 8 - (1 / 10 ^ 8 : ℝ)) +
        upperDeletedIntegral ω (1 / 10 ^ 8))
      (fun x m => if m ∈ rightInterval (1 / 10 ^ 8) x then
        upperG (1 / 10 ^ 8) (x ^ (11 / 20 + (1 / 10 ^ 8 : ℝ))) m +
          upperJ (1 / 10 ^ 8) (x ^ (11 / 20 + (1 / 10 ^ 8 : ℝ))) m else 0) :=
    h LeanLab.BHP1997.DecompC165b.section3_mean_values
      LeanLab.BHP1997.DecompC165a.lemma9 hω hz hB hε hε8
  apply upper_raw_fixed_center_impossible hω hz hε hε8
  refine ⟨fun x m => if m ∈ rightInterval (1 / 10 ^ 8) x then
      upperG (1 / 10 ^ 8) (x ^ (11 / 20 + (1 / 10 ^ 8 : ℝ))) m +
        upperJ (1 / 10 ^ 8) (x ^ (11 / 20 + (1 / 10 ^ 8 : ℝ))) m else 0,
    hdist, 0, fun x _ m hm => ?_⟩
  simp only [hm, ↓reduceIte]
  exact leaf_upper_raw_weight_le_two_positive (1 / 10 ^ 8)
    (x ^ (11 / 20 + (1 / 10 ^ 8 : ℝ))) m

end LeanLab.BHP1997.DecompC165d
