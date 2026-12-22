/-
P0069 pages 3 and 53. The divisor bound does not make the
distribution condition imply the moving-window moment.
AI wrote the Lean code. Goldbach is open.
-/
import LeanLab.BHP1997.SPLIT_upper_short_coefficient
import LeanLab.BHP1997.SPLIT_upslack_raw_local_density
import LeanLab.BHP1997.ShortDistributionOscillation882
import LeanLab.BHP1997.UpperShortC165Leaves

namespace LeanLab.BHP1997.DecompC165d
open Decomp132

/-- CONDITIONAL on the sealed paper inputs. The positive Buchstab profile
gives a divisor-bounded coefficient at the exact density without the
majorant constraint. The existing oscillation obstruction applies to
the universal transfer at that density. -/
theorem leaf_upper_mean_square_of_distribution_false_task895
    (h4 : Thm4.Theorem4Paper) (h9 : MeanValue132.Lemma9) {ω : ℝ → ℝ}
    (hω : LeanLab.ChenDoubleSieve.Wu04Functional.IsBuchstab ω)
    (hz : LeanLab.ChenDoubleSieve.Wu04Functional.ZeroBelowOne ω)
    {B ε : ℝ} (hB : 0 ≤ B) (hε : 0 < ε) (hε8 : ε ≤ 1 / 10 ^ 8) :
    ¬ (type_of% (@leaf_upper_mean_square_of_distribution h4 h9 ω hω hz B ε hε hε8)) := by
  intro h
  obtain ⟨D, c, K, hc, hD, hLip, _, hPre⟩ :=
    upslack_raw_local_density_from_buchstab hω hz hε hε8
  let v := ω (1 / upperC4 ε) / upperC4 ε + upperDeletedIntegral ω ε
  have hlam (x : ℝ) (m : ℕ) : |v / D x m| ≤ |v| / c := by
    rw [abs_div, abs_of_pos (hc.trans_le (hD x m))]
    exact div_le_div_of_nonneg_left (abs_nonneg v) hc (hD x m)
  apply Task882.short_distribution_transfer_fails_of_existing_family
    (show 0 < 11 / 20 + ε by linarith) hB
    (upper_slack_short_distribution_of_profile hε hε8 v hc hD hLip hPre)
    (upper_norm_coeff_divisor_bound hB hε hε8 hlam)
  intro b hb hd
  exact h hb hd

end LeanLab.BHP1997.DecompC165d
