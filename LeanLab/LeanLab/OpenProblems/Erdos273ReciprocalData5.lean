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

private theorem slice_0_2 : certificateSlice isCandidate 0 2 = true := by
  decide +kernel

private theorem slice_0_4 : certificateSlice isCandidate 0 4 = true := by
  decide +kernel

private theorem slice_0_8 : certificateSlice isCandidate 0 8 = true := by
  decide +kernel

private theorem slice_1_13 : certificateSlice isCandidate 1 13 = true := by
  decide +kernel

private theorem slice_2_1 : certificateSlice isCandidate 2 1 = true := by
  decide +kernel

private theorem slice_4_3 : certificateSlice isCandidate 4 3 = true := by
  decide +kernel

private theorem slice_5_1 : certificateSlice isCandidate 5 1 = true := by
  decide +kernel

private theorem slice_5_8 : certificateSlice isCandidate 5 8 = true := by
  decide +kernel

private theorem slice_6_6 : certificateSlice isCandidate 6 6 = true := by
  decide +kernel

private theorem slice_8_5 : certificateSlice isCandidate 8 5 = true := by
  decide +kernel

private theorem slice_8_6 : certificateSlice isCandidate 8 6 = true := by
  decide +kernel

private theorem slice_9_2 : certificateSlice isCandidate 9 2 = true := by
  decide +kernel

private theorem slice_9_7 : certificateSlice isCandidate 9 7 = true := by
  decide +kernel

private theorem slice_10_1 : certificateSlice isCandidate 10 1 = true := by
  decide +kernel

private theorem slice_10_6 : certificateSlice isCandidate 10 6 = true := by
  decide +kernel

private theorem slice_12_3 : certificateSlice isCandidate 12 3 = true := by
  decide +kernel

private theorem slice_15_3 : certificateSlice isCandidate 15 3 = true := by
  decide +kernel

private theorem slice_21_0 : certificateSlice isCandidate 21 0 = true := by
  decide +kernel

/-- The exponent pairs checked by reciprocal batch 5. -/
def pairs5 : List (ℕ × ℕ) :=
  [(0, 2), (0, 4), (0, 8), (1, 13), (2, 1), (4, 3), (5, 1), (5, 8), (6, 6), (8, 5), (8, 6), (9, 2), (9, 7), (10, 1), (10, 6), (12, 3), (15, 3), (21, 0)]

/-- Each exponent pair in reciprocal batch 5 passes the kernel check. -/
theorem checked5 : pairs5.all (fun ef => certificateSlice isCandidate ef.1 ef.2) = true := by
  simp only [pairs5, List.all_cons, List.all_nil, Bool.true_and,
    slice_0_2, slice_0_4, slice_0_8, slice_1_13, slice_2_1, slice_4_3, slice_5_1, slice_5_8,
    slice_6_6, slice_8_5, slice_8_6, slice_9_2, slice_9_7, slice_10_1, slice_10_6, slice_12_3,
    slice_15_3, slice_21_0]

end LeanLab.OpenProblems.Erdos273Reciprocal
