/-
P0059 arXiv 1407.7902v1, page 9 display 2.64 and page 13 Table 2.
The endpoint inequality for the special threshold 4 times 10^18.
AI wrote this Lean code. Goldbach is open.
-/
import LeanLab.KadiriLumley2014.EndpointCauchyAudit772
import LeanLab.KadiriLumley2014.EndpointTail772

namespace LeanLab.KadiriLumley2014.Task92

open Real Set MeasureTheory Finset Task64 Task259
open scoped ComplexConjugate

/-- Above H the first row has the tail allowance used in display 2.64.
CONDITIONAL ON the verified height of Platt and Trudgian and the Rosser count. -/
private theorem first_row_above_H_le (hRH : VerifiedHeight 3000000000000) (hCount : RosserCountBound)
    (s : Finset {z : ℂ // riemannZeta z = 0 ∧ 0 < z.re ∧ z.re < 1}) :
    let r : PrintedRow := ⟨0, 5, 35800, 272519712, 92, 2129, 36082898⟩
    ∑ ρ ∈ s.filter (fun ρ => ¬ |ρ.1.im| ≤ 30610000000),
        zeroSummand r.m r.deltaQ r.uQ (rowEndpointX r) ρ ≤ 4 / 100000 := by
  dsimp only
  exact (endpoint_tail_le_of_rosser_height (by decide +kernel) hRH hCount s).trans (by norm_num)

/-- Display 2.64 at the first Table 2 endpoint with the actual zero error.
CONDITIONAL ON the verified height of Platt and Trudgian and the Rosser count. -/
theorem table_endpoint_budget_first_row_of_rosser_height (hRH : VerifiedHeight 3000000000000)
    (hCount : RosserCountBound) :
    let r : PrintedRow := ⟨0, 5, 35800, 272519712, 92, 2129, 36082898⟩
    (2.05022 * 10 ^ (-3 : ℤ)) * Real.sqrt (rowEndpointX r) +
      tailCoefficient r.deltaQ r.uQ (rowEndpointX r) * tailMass r.m ((r.aQ : ℝ) + 1 / 10000) /
        (∫ t in (0 : ℝ)..1, weight r.m t) + (r.uQ : ℝ) / (2 * rowEndpointX r) <
      (Real.exp r.uQ - 1) * rowEndpointX r *
        (1 + (r.deltaQ : ℝ) / 2 - zeroError r.m r.deltaQ r.uQ (rowEndpointX r)) := by
  classical
  let r : PrintedRow := ⟨0, 5, 35800, 272519712, 92, 2129, 36082898⟩
  dsimp only
  have hr : r ∈ tableTwo := by decide +kernel
  have hrow : r.logIndex ≤ 57 := by decide
  have hlow : VerifiedHeight 1132491 := fun z hz ha hb hc hd =>
    hRH z hz ha hb hc (hd.trans (by norm_num))
  have hmid : VerifiedHeight (r.height : ℝ) := fun z hz ha hb hc hd =>
    hRH z hz ha hb hc (hd.trans (by norm_num [r]))
  have hhigh : VerifiedHeight 30610000000 := fun z hz ha hb hc hd =>
    hRH z hz ha hb hc (hd.trans (by norm_num))
  have hZ : zeroError r.m r.deltaQ r.uQ (rowEndpointX r) ≤ lowRowEnvelopeBudgetS1k r.logIndex + 4 / 100000 := by
    unfold zeroError
    refine tsum_le_of_sum_le' (by norm_num [r, lowRowEnvelopeBudgetS1k]) (fun s => ?_)
    rw [← Finset.sum_filter_add_sum_filter_not s (fun ρ => |ρ.1.im| ≤ 30610000000)]
    have h₀ := endpoint_sigma0_le_budget hr hlow hCount s
    have h₁ := endpoint_sigma1_le_budget hr hmid hCount s
    have h₂ := endpoint_sigma2_first_row_le_budget hhigh hCount s
    rw [ite_eq_left hrow] at h₀ h₁
    have hsplit : ∑ ρ ∈ s.filter (fun ρ => |ρ.1.im| ≤ 30610000000),
        zeroSummand r.m r.deltaQ r.uQ (rowEndpointX r) ρ =
      (∑ ρ ∈ s.filter (fun ρ => |ρ.1.im| ≤ 1132491), zeroSummand r.m r.deltaQ r.uQ (rowEndpointX r) ρ) +
      (∑ ρ ∈ s.filter (fun ρ => 1132491 < |ρ.1.im| ∧ |ρ.1.im| ≤ (r.height : ℝ)),
        zeroSummand r.m r.deltaQ r.uQ (rowEndpointX r) ρ) +
      ∑ ρ ∈ s.filter (fun ρ => (r.height : ℝ) < |ρ.1.im| ∧ |ρ.1.im| ≤ 30610000000),
        zeroSummand r.m r.deltaQ r.uQ (rowEndpointX r) ρ := by
      simp only [Finset.sum_filter, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro ρ _
      by_cases h0 : |ρ.1.im| ≤ (1132491 : ℝ)
      · have hh : |ρ.1.im| ≤ (30610000000 : ℝ) := by linarith
        have h1 : ¬ (r.height : ℝ) < |ρ.1.im| := by norm_num [r]; linarith
        simp [h0, hh, h1, not_lt.mpr h0]
      · by_cases h1 : |ρ.1.im| ≤ (r.height : ℝ)
        · have hth : (r.height : ℝ) ≤ 30610000000 := by norm_num [r]
          simp [h0, h1, h1.trans hth, lt_of_not_ge h0, not_lt.mpr h1]
        · by_cases hh : |ρ.1.im| ≤ (30610000000 : ℝ)
          · simp [h0, h1, hh, lt_of_not_ge h1]
          · simp [h0, h1, hh]
    rw [hsplit]
    have h₃ := first_row_above_H_le hRH hCount s
    exact add_le_add ((add_le_add (add_le_add h₀ h₁) h₂).trans (envelope_pieces_sum_S1k hr hrow)) h₃
  obtain ⟨hδ, hu, _⟩ := row_reals_S10f hr
  have hX : 0 < rowEndpointX r := by
    unfold rowEndpointX PrintedRow.threshold
    norm_num [r, evenBase]
    positivity
  have hE : 0 ≤ Real.exp (r.uQ : ℝ) - 1 := sub_nonneg.mpr (Real.one_le_exp hu.le)
  refine (endpoint_budget_numeric_env_low_S1k hr hrow).trans_le ?_
  exact mul_le_mul_of_nonneg_left (by linarith) (mul_nonneg hE hX.le)

end LeanLab.KadiriLumley2014.Task92
