import LeanLab.KadiriLumley2014.EnvelopeRows811
import LeanLab.KadiriLumley2014.SPLIT_envelope_sigma2_low

/-! P0059 pages 6 and 9, low Sigma2 bounds. AI wrote this Lean code. -/

namespace LeanLab.KadiriLumley2014.Task92
open Real Set MeasureTheory Finset
open scoped ComplexConjugate
open Task64 Task259

/-- P0059 pages 6 and 9, displays 2.41 and 2.58, and page 13 Table 2.
The original verified height and the Rosser zero count imply the low Sigma2 budget. -/
theorem sigma2_low_of_height_and_count {r : PrintedRow} (hr : r ∈ tableTwo) (hlow : r.logIndex ≤ 57)
    (hHeight : VerifiedHeight 30610000000) (hCount : RosserCountBound)
    (s : Finset {z : ℂ // riemannZeta z = 0 ∧ 0 < z.re ∧ z.re < 1}) :
    ∑ ρ ∈ s.filter (fun ρ => ¬ |ρ.1.im| ≤ (r.height : ℝ) ∧ |ρ.1.im| ≤ 30610000000),
        zeroSummand r.m r.deltaQ r.uQ (rowEndpointX r) ρ ≤ envelopeB2BudgetS1k r.logIndex := by
  classical
  obtain ⟨hm, -, -, -, -, -, hT0, hTH, -⟩ := tableTwo_parameters r hr
  obtain ⟨hδ, hu, -⟩ := row_reals_S10f hr
  have hX : 0 < rowEndpointX r := by
    have hth : 0 < r.threshold := by
      unfold PrintedRow.threshold
      split_ifs
      · norm_num [evenBase]
      · exact Real.exp_pos _
    unfold rowEndpointX
    have := Real.exp_pos (r.uQ : ℝ)
    positivity
  have hT0' : (1132491 : ℝ) ≤ r.height := by exact_mod_cast hT0.le
  have hTH' : (r.height : ℝ) ≤ 30610000000 := by exact_mod_cast hTH.le
  have hfil : s.filter (fun ρ => ¬ |ρ.1.im| ≤ (r.height : ℝ) ∧ |ρ.1.im| ≤ 30610000000) =
      s.filter (fun ρ => (r.height : ℝ) < |ρ.1.im| ∧ |ρ.1.im| ≤ 30610000000) :=
    Finset.filter_congr (fun ρ _ => by rw [not_le])
  rw [hfil]
  have h1 := sigma2_smoothing_sum_le hm hδ hu hX.le hT0' hTH' hHeight hCount s
  have hS2 : 0 ≤ zeroS2 r.m (r.height : ℝ) := by
    refine le_trans ?_ (Task399.power_interval_S1k hm hT0' hTH' hCount)
    unfold positiveZeroSum
    refine tsum_nonneg (fun ρ => ?_)
    by_cases hp : 0 < (ρ : ℂ).im
    · rw [ite_eq_left hp]
      refine mul_nonneg (by positivity) ?_
      dsimp only
      split_ifs
      · exact div_nonneg zero_le_one (pow_pos hp _).le
      · exact le_refl 0
    · rw [ite_eq_right hp]
  have he : 0 < Real.exp ((r.uQ : ℝ) / 2) - 1 :=
    sub_pos.mpr (Real.one_lt_exp_iff.mpr (by positivity))
  have hD : 0 < (Real.exp ((r.uQ : ℝ) / 2) - 1) * (r.deltaQ : ℝ) ^ r.m :=
    mul_pos he (pow_pos hδ _)
  have hXh : 0 ≤ rowEndpointX r ^ (-(1 / 2) : ℝ) := Real.rpow_nonneg hX.le _
  have hF : higherFactor r.m (r.deltaQ : ℝ) ≤ envelopeFLowS3 r.logIndex :=
    Envelope811.table_derivative_bounds hr hlow
  refine h1.trans (le_trans ?_ (envelope_B2_numeric_low_S3 hr hlow))
  have hstep : 2 * higherFactor r.m (r.deltaQ : ℝ) /
      ((Real.exp ((r.uQ : ℝ) / 2) - 1) * (r.deltaQ : ℝ) ^ r.m) ≤
      2 * envelopeFLowS3 r.logIndex /
      ((Real.exp ((r.uQ : ℝ) / 2) - 1) * (r.deltaQ : ℝ) ^ r.m) :=
    div_le_div_of_nonneg_right (by linarith) hD.le
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hstep hS2) hXh

end LeanLab.KadiriLumley2014.Task92
