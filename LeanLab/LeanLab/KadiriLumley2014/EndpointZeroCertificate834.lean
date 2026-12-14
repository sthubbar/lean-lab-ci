/-
P0059 arXiv 1407.7902v1, page 4 display 2.19, page 9 display 2.64 and page 13 Table 2.
The rational expenditure leaves room for the original-height zero estimates.
AI wrote the Lean code. Binary Goldbach is open.
-/
import LeanLab.KadiriLumley2014.SPLIT_Decomp92_table_endpoint_budget
import LeanLab.KadiriLumley2014.SPLIT_Decomp92_table_endpoint_budget_834
import Batteries.Tactic.OpenPrivate

namespace LeanLab.KadiriLumley2014.Task834

open Finset Task64 Task92 Task259

open private StripZero lowZeroBudgetQ smoothingTailUpperQ low_zero_budget_eq row_smoothing_tail_le
  from LeanLab.KadiriLumley2014.SPLIT_Decomp92_table_endpoint_budget

set_option maxHeartbeats 16000000 in
/-- Page 9 display 2.64 and page 13 Table 2. The sum of the original-height
allowances fits the new rational certificate on every row. -/
theorem original_height_allowance_fits (r : PrintedRow) (hr : r ∈ tableTwo) :
    lowZeroBudgetQ r.logIndex + smoothingTailUpperQ r ≤
      1 + r.deltaQ / 2 - endpointCostQ r - 1 / 10000 := by
  have h : ∀ r ∈ tableTwo,
      lowZeroBudgetQ r.logIndex + smoothingTailUpperQ r ≤
        1 + r.deltaQ / 2 - endpointCostQ r - 1 / 10000 := by
    decide +kernel
  exact h r hr

/-- Page 4 display 2.19, page 9 display 2.64 and page 13 Table 2.
CONDITIONAL ON verification through the original height, the reflected
strip bound in the intermediate band, and the Rosser count. -/
theorem endpoint_zero_sum_of_reflected_band {r : PrintedRow} (hr : r ∈ tableTwo)
    (hHeight : VerifiedHeight 30610000000)
    (hBand : ∀ ρ : StripZero, (30610000000 : ℝ) < |ρ.1.im| →
      |ρ.1.im| ≤ 91830000000 → (1 / 144 : ℝ) ≤ ρ.1.re ∧ ρ.1.re ≤ 1 - 1 / 144)
    (hCount : RosserCountBound) :
    Summable (zeroSummand r.m r.deltaQ r.uQ (rowEndpointX r)) ∧
      zeroError r.m r.deltaQ r.uQ (rowEndpointX r) ≤
        1 + (r.deltaQ : ℝ) / 2 - (endpointCostQ r : ℝ) - 1 / 10000 := by
  classical
  let B := (lowZeroBudgetQ r.logIndex : ℝ) + (smoothingTailUpperQ r : ℝ)
  have hLow (s : Finset StripZero) := endpoint_low_height_envelope_of_rosser_height hr hHeight hCount s
  have hHigh (s : Finset StripZero) := row_smoothing_tail_le hr hBand hCount s
  have hFinite (s : Finset StripZero) :
      ∑ ρ ∈ s, zeroSummand r.m r.deltaQ r.uQ (rowEndpointX r) ρ ≤ B := by
    rw [← Finset.sum_filter_add_sum_filter_not s (fun ρ => |ρ.1.im| ≤ (30610000000 : ℝ))]
    exact add_le_add (by simpa [low_zero_budget_eq hr] using hLow s) (hHigh s)
  have hNonneg : 0 ≤ rowEndpointX r := (row_endpoint_pos hr).2.le
  have hSummable := summable_of_sum_le (zeroSummand_nonneg r.m r.deltaQ r.uQ hNonneg) hFinite
  have hBudget := (Rat.cast_le (K := ℝ)).mpr (original_height_allowance_fits r hr)
  push_cast at hBudget
  exact ⟨hSummable, (hSummable.tsum_le_of_sum_le hFinite).trans hBudget⟩

/-- Page 4 display 2.19, page 9 display 2.64 and page 13 Table 2.
CONDITIONAL ON Platt's original verified height, Kadiri's zero-free
region and Rosser's count, cited in page 11 Theorem 3.2. -/
theorem endpoint_zero_sum_le_of_original_inputs {r : PrintedRow} (hr : r ∈ tableTwo)
    (hHeight : VerifiedHeight 30610000000) (hRegion : ZeroFreeRegion 5.69693)
    (hCount : RosserCountBound) :
    zeroError r.m r.deltaQ r.uQ (rowEndpointX r) ≤
      1 + (r.deltaQ : ℝ) / 2 - (endpointCostQ r : ℝ) - 1 / 10000 :=
  (endpoint_zero_sum_of_reflected_band hr hHeight
    (Task796.original_height_reflected_strip hRegion) hCount).2

end LeanLab.KadiriLumley2014.Task834
