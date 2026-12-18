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

private theorem slice_0_11 : certificateSlice isCandidate 0 11 = true := by
  decide +kernel

private theorem slice_1_12 : certificateSlice isCandidate 1 12 = true := by
  decide +kernel

private theorem slice_2_9 : certificateSlice isCandidate 2 9 = true := by
  decide +kernel

private theorem slice_3_4 : certificateSlice isCandidate 3 4 = true := by
  decide +kernel

private theorem slice_3_8 : certificateSlice isCandidate 3 8 = true := by
  decide +kernel

private theorem slice_3_9 : certificateSlice isCandidate 3 9 = true := by
  decide +kernel

private theorem slice_3_10 : certificateSlice isCandidate 3 10 = true := by
  decide +kernel

private theorem slice_5_2 : certificateSlice isCandidate 5 2 = true := by
  decide +kernel

private theorem slice_5_6 : certificateSlice isCandidate 5 6 = true := by
  decide +kernel

private theorem slice_6_5 : certificateSlice isCandidate 6 5 = true := by
  decide +kernel

private theorem slice_7_1 : certificateSlice isCandidate 7 1 = true := by
  decide +kernel

private theorem slice_7_3 : certificateSlice isCandidate 7 3 = true := by
  decide +kernel

private theorem slice_8_3 : certificateSlice isCandidate 8 3 = true := by
  decide +kernel

private theorem slice_13_4 : certificateSlice isCandidate 13 4 = true := by
  decide +kernel

private theorem slice_13_5 : certificateSlice isCandidate 13 5 = true := by
  decide +kernel

private theorem slice_14_5 : certificateSlice isCandidate 14 5 = true := by
  decide +kernel

private theorem slice_17_3 : certificateSlice isCandidate 17 3 = true := by
  decide +kernel

private theorem slice_18_2 : certificateSlice isCandidate 18 2 = true := by
  decide +kernel

/-- The exponent pairs checked by reciprocal batch 8. -/
def pairs8 : List (ℕ × ℕ) :=
  [(0, 11), (1, 12), (2, 9), (3, 4), (3, 8), (3, 9), (3, 10), (5, 2), (5, 6), (6, 5), (7, 1), (7, 3), (8, 3), (13, 4), (13, 5), (14, 5), (17, 3), (18, 2)]

/-- Each exponent pair in reciprocal batch 8 passes the kernel check. -/
theorem checked8 : pairs8.all (fun ef => certificateSlice isCandidate ef.1 ef.2) = true := by
  simp only [pairs8, List.all_cons, List.all_nil, Bool.true_and,
    slice_0_11, slice_1_12, slice_2_9, slice_3_4, slice_3_8, slice_3_9, slice_3_10, slice_5_2,
    slice_5_6, slice_6_5, slice_7_1, slice_7_3, slice_8_3, slice_13_4, slice_13_5, slice_14_5,
    slice_17_3, slice_18_2]

end LeanLab.OpenProblems.Erdos273Reciprocal
