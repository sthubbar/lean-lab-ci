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

private theorem slice_0_5 : certificateSlice isCandidate 0 5 = true := by
  decide +kernel

private theorem slice_1_5 : certificateSlice isCandidate 1 5 = true := by
  decide +kernel

private theorem slice_1_10 : certificateSlice isCandidate 1 10 = true := by
  decide +kernel

private theorem slice_2_6 : certificateSlice isCandidate 2 6 = true := by
  decide +kernel

private theorem slice_3_11 : certificateSlice isCandidate 3 11 = true := by
  decide +kernel

private theorem slice_4_2 : certificateSlice isCandidate 4 2 = true := by
  decide +kernel

private theorem slice_5_4 : certificateSlice isCandidate 5 4 = true := by
  decide +kernel

private theorem slice_6_8 : certificateSlice isCandidate 6 8 = true := by
  decide +kernel

private theorem slice_7_5 : certificateSlice isCandidate 7 5 = true := by
  decide +kernel

private theorem slice_8_0 : certificateSlice isCandidate 8 0 = true := by
  decide +kernel

private theorem slice_9_0 : certificateSlice isCandidate 9 0 = true := by
  decide +kernel

private theorem slice_12_2 : certificateSlice isCandidate 12 2 = true := by
  decide +kernel

private theorem slice_12_5 : certificateSlice isCandidate 12 5 = true := by
  decide +kernel

private theorem slice_14_1 : certificateSlice isCandidate 14 1 = true := by
  decide +kernel

private theorem slice_16_0 : certificateSlice isCandidate 16 0 = true := by
  decide +kernel

private theorem slice_17_1 : certificateSlice isCandidate 17 1 = true := by
  decide +kernel

/-- The exponent pairs checked by reciprocal batch 1. -/
def pairs1 : List (ℕ × ℕ) :=
  [(0, 5), (1, 5), (1, 10), (2, 6), (3, 11), (4, 2), (5, 4), (6, 8), (7, 5), (8, 0), (9, 0), (12, 2), (12, 5), (14, 1), (16, 0), (17, 1)]

/-- Each exponent pair in reciprocal batch 1 passes the kernel check. -/
theorem checked1 : pairs1.all (fun ef => certificateSlice isCandidate ef.1 ef.2) = true := by
  simp only [pairs1, List.all_cons, List.all_nil, Bool.true_and,
    slice_0_5, slice_1_5, slice_1_10, slice_2_6, slice_3_11, slice_4_2, slice_5_4, slice_6_8,
    slice_7_5, slice_8_0, slice_9_0, slice_12_2, slice_12_5, slice_14_1, slice_16_0, slice_17_1]

end LeanLab.OpenProblems.Erdos273Reciprocal
