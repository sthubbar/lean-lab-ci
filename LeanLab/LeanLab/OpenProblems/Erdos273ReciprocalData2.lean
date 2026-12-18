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

private theorem slice_0_12 : certificateSlice isCandidate 0 12 = true := by
  decide +kernel

private theorem slice_1_11 : certificateSlice isCandidate 1 11 = true := by
  decide +kernel

private theorem slice_2_2 : certificateSlice isCandidate 2 2 = true := by
  decide +kernel

private theorem slice_2_8 : certificateSlice isCandidate 2 8 = true := by
  decide +kernel

private theorem slice_3_0 : certificateSlice isCandidate 3 0 = true := by
  decide +kernel

private theorem slice_4_5 : certificateSlice isCandidate 4 5 = true := by
  decide +kernel

private theorem slice_6_1 : certificateSlice isCandidate 6 1 = true := by
  decide +kernel

private theorem slice_7_8 : certificateSlice isCandidate 7 8 = true := by
  decide +kernel

private theorem slice_9_1 : certificateSlice isCandidate 9 1 = true := by
  decide +kernel

private theorem slice_9_3 : certificateSlice isCandidate 9 3 = true := by
  decide +kernel

private theorem slice_9_6 : certificateSlice isCandidate 9 6 = true := by
  decide +kernel

private theorem slice_10_3 : certificateSlice isCandidate 10 3 = true := by
  decide +kernel

private theorem slice_10_7 : certificateSlice isCandidate 10 7 = true := by
  decide +kernel

private theorem slice_11_5 : certificateSlice isCandidate 11 5 = true := by
  decide +kernel

private theorem slice_12_6 : certificateSlice isCandidate 12 6 = true := by
  decide +kernel

private theorem slice_13_2 : certificateSlice isCandidate 13 2 = true := by
  decide +kernel

private theorem slice_13_3 : certificateSlice isCandidate 13 3 = true := by
  decide +kernel

private theorem slice_20_1 : certificateSlice isCandidate 20 1 = true := by
  decide +kernel

/-- The exponent pairs checked by reciprocal batch 2. -/
def pairs2 : List (ℕ × ℕ) :=
  [(0, 12), (1, 11), (2, 2), (2, 8), (3, 0), (4, 5), (6, 1), (7, 8), (9, 1), (9, 3), (9, 6), (10, 3), (10, 7), (11, 5), (12, 6), (13, 2), (13, 3), (20, 1)]

/-- Each exponent pair in reciprocal batch 2 passes the kernel check. -/
theorem checked2 : pairs2.all (fun ef => certificateSlice isCandidate ef.1 ef.2) = true := by
  simp only [pairs2, List.all_cons, List.all_nil, Bool.true_and,
    slice_0_12, slice_1_11, slice_2_2, slice_2_8, slice_3_0, slice_4_5, slice_6_1, slice_7_8,
    slice_9_1, slice_9_3, slice_9_6, slice_10_3, slice_10_7, slice_11_5, slice_12_6, slice_13_2,
    slice_13_3, slice_20_1]

end LeanLab.OpenProblems.Erdos273Reciprocal
