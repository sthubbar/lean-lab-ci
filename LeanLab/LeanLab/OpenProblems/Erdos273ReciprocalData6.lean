import LeanLab.OpenProblems.Erdos273Candidates
import LeanLab.OpenProblems.Erdos273Reciprocal

/-!
AI wrote this Lean code. Erdős problem 273 and binary Goldbach are open.
This batch fixes the exponents of two and three for the reciprocal certificate.
-/

namespace LeanLab.OpenProblems.Erdos273Reciprocal

open LeanLab.OpenProblems.Feed1122DecompJ1235Split

set_option maxRecDepth 20000
set_option maxHeartbeats 0

private theorem slice_0_3 : certificateSlice isCandidate 0 3 = true := by
  decide +kernel

private theorem slice_1_1 : certificateSlice isCandidate 1 1 = true := by
  decide +kernel

private theorem slice_1_9 : certificateSlice isCandidate 1 9 = true := by
  decide +kernel

private theorem slice_2_3 : certificateSlice isCandidate 2 3 = true := by
  decide +kernel

private theorem slice_3_5 : certificateSlice isCandidate 3 5 = true := by
  decide +kernel

private theorem slice_4_4 : certificateSlice isCandidate 4 4 = true := by
  decide +kernel

private theorem slice_4_6 : certificateSlice isCandidate 4 6 = true := by
  decide +kernel

private theorem slice_5_7 : certificateSlice isCandidate 5 7 = true := by
  decide +kernel

private theorem slice_5_10 : certificateSlice isCandidate 5 10 = true := by
  decide +kernel

private theorem slice_7_7 : certificateSlice isCandidate 7 7 = true := by
  decide +kernel

private theorem slice_11_1 : certificateSlice isCandidate 11 1 = true := by
  decide +kernel

private theorem slice_12_1 : certificateSlice isCandidate 12 1 = true := by
  decide +kernel

private theorem slice_13_1 : certificateSlice isCandidate 13 1 = true := by
  decide +kernel

private theorem slice_15_4 : certificateSlice isCandidate 15 4 = true := by
  decide +kernel

private theorem slice_16_1 : certificateSlice isCandidate 16 1 = true := by
  decide +kernel

private theorem slice_17_2 : certificateSlice isCandidate 17 2 = true := by
  decide +kernel

private theorem slice_18_0 : certificateSlice isCandidate 18 0 = true := by
  decide +kernel

/-- The exponent pairs checked by reciprocal batch 6. -/
def pairs6 : List (ℕ × ℕ) :=
  [(0, 3), (1, 1), (1, 9), (2, 3), (3, 5), (4, 4), (4, 6), (5, 7), (5, 10), (7, 7), (11, 1), (12, 1), (13, 1), (15, 4), (16, 1), (17, 2), (18, 0)]

/-- Each exponent pair in reciprocal batch 6 passes the kernel check. -/
theorem checked6 : pairs6.all (fun ef => certificateSlice isCandidate ef.1 ef.2) = true := by
  simp only [pairs6, List.all_cons, List.all_nil, Bool.true_and,
    slice_0_3, slice_1_1, slice_1_9, slice_2_3, slice_3_5, slice_4_4, slice_4_6, slice_5_7,
    slice_5_10, slice_7_7, slice_11_1, slice_12_1, slice_13_1, slice_15_4, slice_16_1, slice_17_2,
    slice_18_0]

end LeanLab.OpenProblems.Erdos273Reciprocal
