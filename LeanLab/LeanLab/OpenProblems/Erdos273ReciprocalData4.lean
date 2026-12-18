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

private theorem slice_0_6 : certificateSlice isCandidate 0 6 = true := by
  decide +kernel

private theorem slice_0_9 : certificateSlice isCandidate 0 9 = true := by
  decide +kernel

private theorem slice_1_0 : certificateSlice isCandidate 1 0 = true := by
  decide +kernel

private theorem slice_2_11 : certificateSlice isCandidate 2 11 = true := by
  decide +kernel

private theorem slice_3_1 : certificateSlice isCandidate 3 1 = true := by
  decide +kernel

private theorem slice_3_7 : certificateSlice isCandidate 3 7 = true := by
  decide +kernel

private theorem slice_4_9 : certificateSlice isCandidate 4 9 = true := by
  decide +kernel

private theorem slice_5_9 : certificateSlice isCandidate 5 9 = true := by
  decide +kernel

private theorem slice_6_10 : certificateSlice isCandidate 6 10 = true := by
  decide +kernel

private theorem slice_7_2 : certificateSlice isCandidate 7 2 = true := by
  decide +kernel

private theorem slice_7_6 : certificateSlice isCandidate 7 6 = true := by
  decide +kernel

private theorem slice_8_1 : certificateSlice isCandidate 8 1 = true := by
  decide +kernel

private theorem slice_8_2 : certificateSlice isCandidate 8 2 = true := by
  decide +kernel

private theorem slice_8_7 : certificateSlice isCandidate 8 7 = true := by
  decide +kernel

private theorem slice_10_2 : certificateSlice isCandidate 10 2 = true := by
  decide +kernel

private theorem slice_10_5 : certificateSlice isCandidate 10 5 = true := by
  decide +kernel

private theorem slice_11_2 : certificateSlice isCandidate 11 2 = true := by
  decide +kernel

private theorem slice_15_0 : certificateSlice isCandidate 15 0 = true := by
  decide +kernel

/-- The exponent pairs checked by reciprocal batch 4. -/
def pairs4 : List (ℕ × ℕ) :=
  [(0, 6), (0, 9), (1, 0), (2, 11), (3, 1), (3, 7), (4, 9), (5, 9), (6, 10), (7, 2), (7, 6), (8, 1), (8, 2), (8, 7), (10, 2), (10, 5), (11, 2), (15, 0)]

/-- Each exponent pair in reciprocal batch 4 passes the kernel check. -/
theorem checked4 : pairs4.all (fun ef => certificateSlice isCandidate ef.1 ef.2) = true := by
  simp only [pairs4, List.all_cons, List.all_nil, Bool.true_and,
    slice_0_6, slice_0_9, slice_1_0, slice_2_11, slice_3_1, slice_3_7, slice_4_9, slice_5_9,
    slice_6_10, slice_7_2, slice_7_6, slice_8_1, slice_8_2, slice_8_7, slice_10_2, slice_10_5,
    slice_11_2, slice_15_0]

end LeanLab.OpenProblems.Erdos273Reciprocal
