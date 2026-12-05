/-
Decomposition of the low-row third-band zero-sum bound. The analytic envelope and the finite
per-row numeric comparison are separated so each remaining step is smaller than the original
claim. AI wrote the Lean code. Goldbach is open.
-/
import LeanLab.KadiriLumley2014.SPLIT_envelope_low_pieces

namespace LeanLab.KadiriLumley2014.Task92
open Real Set MeasureTheory Finset
open Task64

/-- LEAF Step: bound the third-band zero sum by the weighted derivative envelope from the
smoothing estimate and the reciprocal-power count in the critical strip. -/
theorem sigma2_analytic_envelope_F6245 {r : PrintedRow} (hr : r ∈ tableTwo)
    (hlow : r.logIndex ≤ 57)
    (s : Finset {z : ℂ // riemannZeta z = 0 ∧ 0 < z.re ∧ z.re < 1}) :
    ∑ ρ ∈ s.filter (fun ρ => ¬ |ρ.1.im| ≤ (r.height : ℝ) ∧ |ρ.1.im| ≤ 30610000000),
        zeroSummand r.m r.deltaQ r.uQ (rowEndpointX r) ρ ≤
      2 * higherFactor r.m r.deltaQ /
          ((Real.exp (r.uQ / 2) - 1) * (r.deltaQ : ℝ) ^ r.m) *
        zeroS2 r.m r.height * (rowEndpointX r) ^ (-(1 / 2) : ℝ) := by
  classical
  have hp := tableTwo_parameters r hr
  have hm : 2 ≤ r.m := hp.1
  have hT : (1132491 : ℝ) ≤ (r.height : ℝ) := by
    have h : 1132491 < r.height := hp.2.2.2.2.2.2.1
    exact_mod_cast h.le
  have hTH : (r.height : ℝ) ≤ 30610000000 := by
    have h : r.height < 30610000000 := hp.2.2.2.2.2.2.2.1
    exact_mod_cast h.le
  obtain ⟨hδ, hu, _⟩ := row_reals_S10f hr
  have hX : 0 ≤ rowEndpointX r := by
    unfold rowEndpointX PrintedRow.threshold
    split_ifs
    · have hbase : (0 : ℝ) ≤ evenBase := by norm_num [evenBase]
      positivity
    · positivity
  have hRH : Task259.VerifiedHeight 30610000000 := Task259.published_verified_height
  have hCount : Task259.RosserCountBound := Task259.published_zero_count
  have hfilter :
      s.filter (fun ρ => ¬ |ρ.1.im| ≤ (r.height : ℝ) ∧ |ρ.1.im| ≤ 30610000000) =
        s.filter (fun ρ => (r.height : ℝ) < |ρ.1.im| ∧ |ρ.1.im| ≤ 30610000000) := by
    apply Finset.filter_congr
    intro ρ hρ
    constructor
    · rintro ⟨hlo, hhi⟩
      exact ⟨lt_of_not_ge hlo, hhi⟩
    · rintro ⟨hlo, hhi⟩
      exact ⟨not_le_of_gt hlo, hhi⟩
  rw [hfilter]
  exact sigma2_smoothing_sum_le hm hδ hu hX hT hTH hRH hCount s

/-- LEAF Step: compare the weighted derivative envelope with the recorded third-band budget
for each low-log-index row of the printed table. -/
theorem sigma2_numeric_budget_F6245 {r : PrintedRow} (hr : r ∈ tableTwo)
    (hlow : r.logIndex ≤ 57) :
    2 * higherFactor r.m r.deltaQ /
        ((Real.exp (r.uQ / 2) - 1) * (r.deltaQ : ℝ) ^ r.m) *
      zeroS2 r.m r.height * (rowEndpointX r) ^ (-(1 / 2) : ℝ) ≤
        envelopeB2BudgetS1k r.logIndex := by
  sorry

/-- Assembly of the low-row third-band zero-sum bound from the analytic envelope and the
finite per-row numeric comparison. -/
theorem envelope_sigma2_low_S1k_F6245 {r : PrintedRow} (hr : r ∈ tableTwo) (hlow : r.logIndex ≤ 57)
    (s : Finset {z : ℂ // riemannZeta z = 0 ∧ 0 < z.re ∧ z.re < 1}) :
    ∑ ρ ∈ s.filter (fun ρ => ¬ |ρ.1.im| ≤ (r.height : ℝ) ∧ |ρ.1.im| ≤ 30610000000),
        zeroSummand r.m r.deltaQ r.uQ (rowEndpointX r) ρ ≤ envelopeB2BudgetS1k r.logIndex := by
  exact (sigma2_analytic_envelope_F6245 hr hlow s).trans
    (sigma2_numeric_budget_F6245 hr hlow)

#print axioms sigma2_analytic_envelope_F6245
#print axioms envelope_sigma2_low_S1k_F6245

end LeanLab.KadiriLumley2014.Task92
