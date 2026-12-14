/-
P0059 arXiv 1407.7902v1, page 5 display 2.24,
page 9 display 2.64 and page 13 Table 2.
Exact rational certificates for the oscillatory endpoint tail.
AI wrote the Lean code. Binary Goldbach is open.
-/
import LeanLab.KadiriLumley2014.EndpointZeroCertificate834
import Batteries.Tactic.OpenPrivate

namespace LeanLab.KadiriLumley2014.Task834

open Task64
open private lowZeroBudgetQ smoothingCoefficientQ zeroS3UpperQ
  from LeanLab.KadiriLumley2014.SPLIT_Decomp92_table_endpoint_budget

/-- Rational lower bounds for the phase square root at the original verified height. -/
private def oscillationRootLowerQ (r : PrintedRow) : ℚ :=
  match r.logIndex with
  | 0 => 547 | 43 => 512 | 44 => 356 | 45 => 249 | 46 => 173 | 47 => 123
  | 48 => 91 | 49 => 69 | 50 => 55 | 51 => 47 | 52 => 42 | 53 => 39
  | 54 => 37 | 55 => 36 | 56 => 34 | 57 => 34 | 58 => 33 | 59 => 33
  | 60 => 33 | 150 => 31.32 | _ => 1

/-- At the second cutoff only the last Table 2 row needs a sharper phase bound. -/
private def secondOscillationRootLowerQ (r : PrintedRow) : ℚ :=
  if r.logIndex = 150 then 32.33 else oscillationRootLowerQ r

/-- The smoothing coefficient without the derivative norm factor from Lemma 3.1. -/
private def oscillatoryScaleQ (r : PrintedRow) : ℚ :=
  ((2 * r.m + 1).factorial : ℚ) / r.m.factorial * 2.000001 / (r.uQ * r.deltaQ ^ r.m)

/-- The rational bound for the oscillatory contribution through three times the verified height. -/
private def oscillatoryBandAllowanceQ (r : PrintedRow) : ℚ :=
  (1 / secondOscillationRootLowerQ r + 1 / 10000) * zeroS3UpperQ r.m +
    (1 / oscillationRootLowerQ r - 1 / secondOscillationRootLowerQ r) *
      (700000000 / 30610000000 ^ (r.m + 1))

/-- The rational upper bound for the two tail bands combined. -/
private def oscillatoryTailAllowanceQ (r : PrintedRow) : ℚ :=
  oscillatoryScaleQ r * oscillatoryBandAllowanceQ r * (1 + 1 / 10 ^ 18) +
    smoothingCoefficientQ r * (zeroS3UpperQ 2 / 91830000000 ^ (r.m - 2)) * (1 + 1 / 10 ^ 18)

set_option maxHeartbeats 16000000 in
/-- Page 5 display 2.24 and page 13 Table 2. Both lower bounds for the
phase square root and the small phase error follow from exact rational comparisons. -/
theorem oscillation_row_certificates : ∀ r ∈ tableTwo,
    (0 : ℚ) < oscillationRootLowerQ r ∧
    oscillationRootLowerQ r ≤ secondOscillationRootLowerQ r ∧
    oscillationRootLowerQ r ^ 2 ≤ (30610000000 * r.deltaQ / 2) ^ 2 - (r.m : ℚ) * (r.m + 1) ∧
    secondOscillationRootLowerQ r ^ 2 ≤ (30800000000 * r.deltaQ / 2) ^ 2 - (r.m : ℚ) * (r.m + 1) ∧
    (1 + r.deltaQ) ^ (r.m + 1) - 1 + 91830000000 * r.deltaQ ^ 2 / 2 ≤ 1 / 10000 := by
  decide +kernel

set_option maxHeartbeats 16000000 in
/-- Page 9 display 2.64 and page 13 Table 2. The rational allocation with
the oscillatory tail fits all twenty rows with margin one ten-thousandth. -/
theorem oscillatory_allowance_fits : ∀ r ∈ tableTwo,
    lowZeroBudgetQ r.logIndex + oscillatoryTailAllowanceQ r ≤
      1 + r.deltaQ / 2 - endpointCostQ r - 1 / 10000 := by
  decide +kernel

/-- Page 9 display 2.64 and page 13 Table 2. The uniform first
phase bound is too weak for the last row before the intermediate count is used. -/
theorem uniform_oscillatory_allowance_exceeds_row150 :
    let r : PrintedRow := ⟨150, 64, 4685, 21029543983, 96, 4641, 2442159714⟩
    1 + r.deltaQ / 2 - endpointCostQ r - 1 / 10000 <
      lowZeroBudgetQ r.logIndex +
        oscillatoryScaleQ r * ((1 / oscillationRootLowerQ r + 1 / 10000) * zeroS3UpperQ r.m) *
          (1 + 1 / 10 ^ 18) +
        smoothingCoefficientQ r * (zeroS3UpperQ 2 / 91830000000 ^ (r.m - 2)) * (1 + 1 / 10 ^ 18) := by
  decide +kernel

end LeanLab.KadiriLumley2014.Task834
