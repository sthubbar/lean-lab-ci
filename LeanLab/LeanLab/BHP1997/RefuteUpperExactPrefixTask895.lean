/-
P0069 pages 3 and 53. The exact-density rescaling fails already
at the distribution condition.
AI wrote the Lean code. Goldbach is open.
-/
import LeanLab.BHP1997.UpperDeletedSlope
import LeanLab.BHP1997.SPLIT_upper_normalized_raw_conditions
import LeanLab.BHP1997.SPLIT_leaf_upper_short_majorant_exists

namespace LeanLab.BHP1997.DecompC165d
open Decomp132 DecompC165b

/-- CONDITIONAL on the stated paper inputs. The exact-density majorant
obstruction refutes the distribution-only leaf of the lab split. -/
theorem upper_split_rescaled_short_distribution_false_task895
    (h4 : Thm4.Theorem4Paper) (h9 : MeanValue132.Lemma9) {ω : ℝ → ℝ}
    (hω : LeanLab.ChenDoubleSieve.Wu04Functional.IsBuchstab ω)
    (hz : LeanLab.ChenDoubleSieve.Wu04Functional.ZeroBelowOne ω)
    {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1 / 10 ^ 8) :
    ¬ (type_of% (@upper_split_rescaled_short_distribution h4 h9 ω hω hz ε hε hε8)) := by
  rintro ⟨lam, _, _, ⟨X, hX⟩, hdist⟩
  apply upper_raw_fixed_center_impossible hω hz hε hε8
  refine ⟨upperNormCoeff ε lam, hdist, max X 4, fun x hx m hm => ?_⟩
  have hY := upper_Y_ge_two hε ((le_max_right _ _).trans hx)
  have hraw := upper_raw_nonneg ε (by linarith : 1 ≤ x ^ (11 / 20 + ε)) m
  have hlam := hX x ((le_max_left _ _).trans hx) m hm
  simp only [upperNormCoeff, hY, hm, and_self, ↓reduceIte]
  simpa only [one_mul] using mul_le_mul_of_nonneg_right hlam hraw

/-- CONDITIONAL on the sealed paper inputs. The two positive pieces already
dominate the raw weight. Their exact-density distribution cannot therefore
hold for a majorant. -/
theorem leaf_upper_short_majorant_exists_false_task895
    (h4 : Thm4.Theorem4Paper) (h9 : MeanValue132.Lemma9) {ω : ℝ → ℝ}
    (hω : LeanLab.ChenDoubleSieve.Wu04Functional.IsBuchstab ω)
    (hz : LeanLab.ChenDoubleSieve.Wu04Functional.ZeroBelowOne ω)
    {B ε : ℝ} (hB : 0 ≤ B) (hε : 0 < ε) (hε8 : ε ≤ 1 / 10 ^ 8) :
    ¬ (type_of% (@leaf_upper_short_majorant_exists h4 h9 ω hω hz B ε hB hε hε8)) := by
  rintro ⟨b, _, hdist, X, hX⟩
  exact upper_raw_fixed_center_impossible hω hz hε hε8
    ⟨b, hdist, X, fun x hx m hm =>
      (leaf_upper_raw_weight_le_two_positive ε _ m).trans (hX x hx m hm)⟩

/-- CONDITIONAL on the sealed paper inputs. The masked sum of the positive
pieces cannot have the same exact distribution as the raw upper weight. -/
theorem leaf_upper_short_majorant_distribution_false_task895
    (h4 : Thm4.Theorem4Paper) (h9 : MeanValue132.Lemma9) {ω : ℝ → ℝ}
    (hω : LeanLab.ChenDoubleSieve.Wu04Functional.IsBuchstab ω)
    (hz : LeanLab.ChenDoubleSieve.Wu04Functional.ZeroBelowOne ω)
    {B ε : ℝ} (hB : 0 ≤ B) (hε : 0 < ε) (hε8 : ε ≤ 1 / 10 ^ 8) :
    ¬ (type_of% (@leaf_upper_short_majorant_distribution h4 h9 ω hω hz B ε hB hε hε8)) := by
  intro hdist
  apply upper_raw_fixed_center_impossible hω hz hε hε8
  refine ⟨_, hdist, 0, fun x _ m hm => ?_⟩
  rw [ite_eq_left hm]
  exact leaf_upper_raw_weight_le_two_positive ε _ m

end LeanLab.BHP1997.DecompC165d
