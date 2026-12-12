/-
P0059, arXiv 1407.7902v1, page 9 display 2.64 and page 13 Table 2.
Split of table_endpoint_budget for task8399. The budget at the least
admissible endpoint of each Table 2 row follows from the reflection argument
in SPLIT_Decomp92_table_endpoint_budget once the three zero inputs of
Theorem 3.2 are supplied: the finite-height critical-line verification, the
zero-free region, and the Rosser count. AI wrote this Lean code,
FREE-nv-11 task8399, 2026-12-11.
-/
import LeanLab.KadiriLumley2014.Decomp92
import LeanLab.KadiriLumley2014.ZeroInputs259
import LeanLab.KadiriLumley2014.SPLIT_Decomp92_table_endpoint_budget

namespace LeanLab.KadiriLumley2014.Task92
open Real Set MeasureTheory
open Task64 Task259 Task796

/-- LEAF. The finite-height critical-line verification at the original
height: every zero of the zeta function in the critical strip with
nonnegative imaginary part at most 30610000000 has real part 1/2. This is
the computation behind Theorem 3.2 part a, the endpoint input of the
reflection argument. -/
theorem LEAF_verified_height_30610000000 : VerifiedHeight 30610000000 :=
  published_verified_height

/-- LEAF. The zero-free region with constant 5.69693: no zero of the zeta
function lies in the region where twice the imaginary part is at least 1 and
the real part is at least 1 - 1 / (5.69693 * log |im|). This is the
computation behind Theorem 3.2 part c and drives the reflected strip bound
between the original height and three times it. -/
theorem LEAF_zero_free_region : ZeroFreeRegion 5.69693 :=
  published_zero_free_region

/-- LEAF. The explicit zero-count error bound: for every height T at least
two, the count of positive-ordinate strip zeros below T differs from the
main term T / (2 pi) log(T / (2 pi)) - T / (2 pi) + 7 / 8 by at most
0.137 log T + 0.443 log log T + 1.588. This is the count input of
Theorem 3.2 part d used by both the low-height envelope and the tail
power sums. -/
theorem LEAF_rosser_count : RosserCountBound :=
  published_zero_count

/-- Assembly theorem: table_endpoint_budget_F8399.
The full statement copied from Decomp92.table_endpoint_budget, proved from
the LEAF lemmas above through the reflection chain in
SPLIT_Decomp92_table_endpoint_budget. -/
theorem table_endpoint_budget_F8399 {r : PrintedRow} (hr : r ∈ tableTwo) :
    (2.05022 * 10 ^ (-3 : ℤ)) * Real.sqrt (rowEndpointX r) +
      tailCoefficient r.deltaQ r.uQ (rowEndpointX r) * tailMass r.m ((r.aQ : ℝ) + 1 / 10000) /
        (∫ t in (0 : ℝ)..1, weight r.m t) + (r.uQ : ℝ) / (2 * rowEndpointX r) <
      (Real.exp r.uQ - 1) * rowEndpointX r *
        (1 + (r.deltaQ : ℝ) / 2 - zeroError r.m r.deltaQ r.uQ (rowEndpointX r)) :=
  table_endpoint_budget_of_original_verifications hr LEAF_verified_height_30610000000
    LEAF_zero_free_region LEAF_rosser_count

end LeanLab.KadiriLumley2014.Task92
