/-
Split of the all-row endpoint budget from Decomp92.lean.
The split separates the zero-sum allowance from the numerical endpoint estimate
for the low and high row groups. AI wrote this Lean code. Binary Goldbach is open.
-/
import LeanLab.KadiriLumley2014.Decomp92
import LeanLab.KadiriLumley2014.PROVE_endpoint_budget_numeric_low
import LeanLab.KadiriLumley2014.PROVE_table_numeric_env_high

namespace LeanLab.KadiriLumley2014.Task92

open Real Set MeasureTheory
open Task64

/-- LEAF. Bound the zero-sum allowance for rows whose log index is at most fifty seven.
This is the low-height zero-sum step used before the numerical endpoint estimate. -/
theorem endpoint_zero_allowance_low_F6882 {r : PrintedRow} (hr : r ∈ tableTwo)
    (hlow : r.logIndex ≤ 57) :
    zeroError r.m r.deltaQ r.uQ (rowEndpointX r) ≤
      lowZeroBudget r.logIndex + highZeroBudget r.logIndex := by
  sorry

/-- LEAF. Bound the numerical endpoint expression for rows whose log index is at most fifty seven.
The low and high zero allowances are subtracted from the smooth factor in this estimate. -/
theorem endpoint_numeric_allowance_low_F6882 {r : PrintedRow} (hr : r ∈ tableTwo)
    (hlow : r.logIndex ≤ 57) :
    (2.05022 * 10 ^ (-3 : ℤ)) * Real.sqrt (rowEndpointX r) +
      tailCoefficient r.deltaQ r.uQ (rowEndpointX r) * tailMass r.m ((r.aQ : ℝ) + 1 / 10000) /
        (∫ t in (0 : ℝ)..1, weight r.m t) + (r.uQ : ℝ) / (2 * rowEndpointX r) <
      (Real.exp r.uQ - 1) * rowEndpointX r *
        (1 + (r.deltaQ : ℝ) / 2 -
          (lowZeroBudget r.logIndex + highZeroBudget r.logIndex)) := by
  exact endpoint_budget_numeric_proved_S1k hr hlow

/-- LEAF. Bound the zero-sum allowance for rows whose log index starts at fifty eight.
This is the high-row zero-sum step used before the numerical endpoint estimate. -/
theorem endpoint_zero_allowance_high_F6882 {r : PrintedRow} (hr : r ∈ tableTwo)
    (hhigh : 58 ≤ r.logIndex) :
    zeroError r.m r.deltaQ r.uQ (rowEndpointX r) ≤
      highRowEnvelopeBudgetS10 r.logIndex + 1 / 100000 + 1 / 100000 := by
  sorry

/-- LEAF. Bound the numerical endpoint expression for rows whose log index starts at fifty eight.
The high-row zero allowance and the two small tail allowances are subtracted from the smooth factor. -/
theorem endpoint_numeric_allowance_high_F6882 {r : PrintedRow} (hr : r ∈ tableTwo)
    (hhigh : 58 ≤ r.logIndex) :
    (2.05022 * 10 ^ (-3 : ℤ)) * Real.sqrt (rowEndpointX r) +
      tailCoefficient r.deltaQ r.uQ (rowEndpointX r) * tailMass r.m ((r.aQ : ℝ) + 1 / 10000) /
        (∫ t in (0 : ℝ)..1, weight r.m t) + (r.uQ : ℝ) / (2 * rowEndpointX r) <
      (Real.exp r.uQ - 1) * rowEndpointX r *
        (1 + (r.deltaQ : ℝ) / 2 -
          (highRowEnvelopeBudgetS10 r.logIndex + 1 / 100000 + 1 / 100000)) := by
  exact endpoint_budget_numeric_env_high_S10_proved hr hhigh

/-- The assembly combines the zero-sum allowance and the numerical endpoint estimate
for the two row groups. -/
theorem table_endpoint_budget_F6882 {r : PrintedRow} (hr : r ∈ tableTwo) : (2.05022 * 10 ^ (-3 : ℤ)) * Real.sqrt (rowEndpointX r) + tailCoefficient r.deltaQ r.uQ (rowEndpointX r) * tailMass r.m ((r.aQ : ℝ) + 1 / 10000) / (∫ t in (0 : ℝ)..1, weight r.m t) + (r.uQ : ℝ) / (2 * rowEndpointX r) < (Real.exp r.uQ - 1) * rowEndpointX r * (1 + (r.deltaQ : ℝ) / 2 - zeroError r.m r.deltaQ r.uQ (rowEndpointX r)) := by
  have hs := table_small_steps r hr
  have hu : (0 : ℝ) < r.uQ := by
    have h := (Rat.cast_le (K := ℝ)).mpr hs.2.2.1
    have h2 : (0 : ℝ) < ((1 / 10 ^ 12 : ℚ) : ℝ) := by norm_num
    linarith
  have hX : 0 < rowEndpointX r := by
    unfold rowEndpointX
    have := Real.exp_pos (r.uQ : ℝ)
    positivity
  have hE : 0 < Real.exp (r.uQ : ℝ) - 1 := by
    have := Real.add_one_lt_exp hu.ne'
    linarith
  have hP : 0 < (Real.exp r.uQ - 1) * rowEndpointX r := mul_pos hE hX
  by_cases hlow : r.logIndex ≤ 57
  · have hz := endpoint_zero_allowance_low_F6882 hr hlow
    have hn := endpoint_numeric_allowance_low_F6882 hr hlow
    nlinarith
  · have hhigh : 58 ≤ r.logIndex := by omega
    have hz := endpoint_zero_allowance_high_F6882 hr hhigh
    have hn := endpoint_numeric_allowance_high_F6882 hr hhigh
    nlinarith

#print axioms endpoint_zero_allowance_low_F6882
#print axioms endpoint_numeric_allowance_low_F6882
#print axioms endpoint_zero_allowance_high_F6882
#print axioms endpoint_numeric_allowance_high_F6882
#print axioms table_endpoint_budget_F6882

end LeanLab.KadiriLumley2014.Task92
