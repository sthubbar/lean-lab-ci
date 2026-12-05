/-
SPLIT of endpoint_low_height_zero_sum_high_S10 from SPLIT_table_endpoint_budget_high.lean.
The target is reduced to the four high table rows. Each row has one budget identity and one
partial summation estimate for the zeros with absolute ordinate at most 30610000000.

AI wrote this Lean code. Goldbach is open.
-/
import LeanLab.KadiriLumley2014.SPLIT_table_endpoint_budget_high

namespace LeanLab.KadiriLumley2014.Task92
open Real Set MeasureTheory
open Task64
open scoped ComplexConjugate

/-- LEAF: The stored low zero budget for table row 58 is exactly 970 divided by 100000.
This is the exact rational value used to close the row 58 estimate. -/
theorem LEAF_low_zero_budget_58_F6246 :
    highRowLowZeroBudgetS10 58 = 970 / 100000 := by
  norm_num [highRowLowZeroBudgetS10]

/-- LEAF: The stored low zero budget for table row 59 is exactly 589 divided by 100000.
This is the exact rational value used to close the row 59 estimate. -/
theorem LEAF_low_zero_budget_59_F6246 :
    highRowLowZeroBudgetS10 59 = 589 / 100000 := by
  norm_num [highRowLowZeroBudgetS10]

/-- LEAF: The stored low zero budget for table row 60 is exactly 358 divided by 100000.
This is the exact rational value used to close the row 60 estimate. -/
theorem LEAF_low_zero_budget_60_F6246 :
    highRowLowZeroBudgetS10 60 = 358 / 100000 := by
  norm_num [highRowLowZeroBudgetS10]

/-- LEAF: The stored low zero budget for table row 150 is exactly 2 divided by 100000.
This is the exact rational value used to close the row 150 estimate. -/
theorem LEAF_low_zero_budget_150_F6246 :
    highRowLowZeroBudgetS10 150 = 2 / 100000 := by
  norm_num [highRowLowZeroBudgetS10]

/-- LEAF: On table row 58, partial summation of the absolute smoothing terms over the zeros
with absolute ordinate at most 30610000000 gives a sum at most 970 divided by 100000. -/
theorem LEAF_low_zero_sum_58_F6246 {r : PrintedRow} (hr : r ∈ tableTwo)
    (hrow : r.logIndex = 58)
    (s : Finset {z : ℂ // riemannZeta z = 0 ∧ 0 < z.re ∧ z.re < 1}) :
    ∑ ρ ∈ s.filter (fun ρ => |ρ.1.im| ≤ 30610000000),
        zeroSummand r.m r.deltaQ r.uQ (rowEndpointX r) ρ ≤ 970 / 100000 := by
  sorry

/-- LEAF: On table row 59, partial summation of the absolute smoothing terms over the zeros
with absolute ordinate at most 30610000000 gives a sum at most 589 divided by 100000. -/
theorem LEAF_low_zero_sum_59_F6246 {r : PrintedRow} (hr : r ∈ tableTwo)
    (hrow : r.logIndex = 59)
    (s : Finset {z : ℂ // riemannZeta z = 0 ∧ 0 < z.re ∧ z.re < 1}) :
    ∑ ρ ∈ s.filter (fun ρ => |ρ.1.im| ≤ 30610000000),
        zeroSummand r.m r.deltaQ r.uQ (rowEndpointX r) ρ ≤ 589 / 100000 := by
  sorry

/-- LEAF: On table row 60, partial summation of the absolute smoothing terms over the zeros
with absolute ordinate at most 30610000000 gives a sum at most 358 divided by 100000. -/
theorem LEAF_low_zero_sum_60_F6246 {r : PrintedRow} (hr : r ∈ tableTwo)
    (hrow : r.logIndex = 60)
    (s : Finset {z : ℂ // riemannZeta z = 0 ∧ 0 < z.re ∧ z.re < 1}) :
    ∑ ρ ∈ s.filter (fun ρ => |ρ.1.im| ≤ 30610000000),
        zeroSummand r.m r.deltaQ r.uQ (rowEndpointX r) ρ ≤ 358 / 100000 := by
  sorry

/-- LEAF: On table row 150, partial summation of the absolute smoothing terms over the zeros
with absolute ordinate at most 30610000000 gives a sum at most 2 divided by 100000. -/
theorem LEAF_low_zero_sum_150_F6246 {r : PrintedRow} (hr : r ∈ tableTwo)
    (hrow : r.logIndex = 150)
    (s : Finset {z : ℂ // riemannZeta z = 0 ∧ 0 < z.re ∧ z.re < 1}) :
    ∑ ρ ∈ s.filter (fun ρ => |ρ.1.im| ≤ 30610000000),
        zeroSummand r.m r.deltaQ r.uQ (rowEndpointX r) ρ ≤ 2 / 100000 := by
  sorry

/-- The four table rows whose log index is at least 58 are rows 58, 59, 60 and 150. -/
private theorem high_log_index_cases_F6246 {r : PrintedRow} (hr : r ∈ tableTwo)
    (hhigh : 58 ≤ r.logIndex) :
    r.logIndex = 58 ∨ r.logIndex = 59 ∨ r.logIndex = 60 ∨ r.logIndex = 150 := by
  simp only [tableTwo, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals simp_all

/-- Assembly of the low height zero sum estimate from the four row estimates and their exact
budget values. -/
theorem endpoint_low_height_zero_sum_high_S10_F6246
    {r : PrintedRow} (hr : r ∈ tableTwo) (hhigh : 58 ≤ r.logIndex)
    (s : Finset {z : ℂ // riemannZeta z = 0 ∧ 0 < z.re ∧ z.re < 1}) :
    ∑ ρ ∈ s.filter (fun ρ => |ρ.1.im| ≤ 30610000000),
        zeroSummand r.m r.deltaQ r.uQ (rowEndpointX r) ρ ≤ highRowLowZeroBudgetS10 r.logIndex := by
  rcases high_log_index_cases_F6246 hr hhigh with h58 | h59 | h60 | h150
  · have hz := LEAF_low_zero_sum_58_F6246 r hr h58 s
    have hb := LEAF_low_zero_budget_58_F6246
    rw [h58, hb]
    exact hz
  · have hz := LEAF_low_zero_sum_59_F6246 r hr h59 s
    have hb := LEAF_low_zero_budget_59_F6246
    rw [h59, hb]
    exact hz
  · have hz := LEAF_low_zero_sum_60_F6246 r hr h60 s
    have hb := LEAF_low_zero_budget_60_F6246
    rw [h60, hb]
    exact hz
  · have hz := LEAF_low_zero_sum_150_F6246 r hr h150 s
    have hb := LEAF_low_zero_budget_150_F6246
    rw [h150, hb]
    exact hz

end LeanLab.KadiriLumley2014.Task92
