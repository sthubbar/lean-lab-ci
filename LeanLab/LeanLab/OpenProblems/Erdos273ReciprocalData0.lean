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

private theorem slice_0_10 : certificateSlice isCandidate 0 10 = true := by
  decide +kernel

private theorem slice_0_13 : certificateSlice isCandidate 0 13 = true := by
  decide +kernel

private theorem slice_2_0 : certificateSlice isCandidate 2 0 = true := by
  decide +kernel

private theorem slice_2_7 : certificateSlice isCandidate 2 7 = true := by
  decide +kernel

private theorem slice_3_2 : certificateSlice isCandidate 3 2 = true := by
  decide +kernel

private theorem slice_4_11 : certificateSlice isCandidate 4 11 = true := by
  decide +kernel

private theorem slice_6_0 : certificateSlice isCandidate 6 0 = true := by
  decide +kernel

private theorem slice_10_0 : certificateSlice isCandidate 10 0 = true := by
  decide +kernel

private theorem slice_11_4 : certificateSlice isCandidate 11 4 = true := by
  decide +kernel

private theorem slice_14_0 : certificateSlice isCandidate 14 0 = true := by
  decide +kernel

private theorem slice_14_2 : certificateSlice isCandidate 14 2 = true := by
  decide +kernel

private theorem slice_14_4 : certificateSlice isCandidate 14 4 = true := by
  decide +kernel

private theorem slice_15_2 : certificateSlice isCandidate 15 2 = true := by
  decide +kernel

private theorem slice_18_1 : certificateSlice isCandidate 18 1 = true := by
  decide +kernel

/-- The exponent pairs checked by reciprocal batch 0. -/
def pairs0 : List (ℕ × ℕ) :=
  [(0, 10), (0, 13), (2, 0), (2, 7), (3, 2), (4, 11), (6, 0), (10, 0), (11, 4), (14, 0), (14, 2), (14, 4), (15, 2), (18, 1)]

/-- Each exponent pair in reciprocal batch 0 passes the kernel check. -/
theorem checked0 : pairs0.all (fun ef => certificateSlice isCandidate ef.1 ef.2) = true := by
  simp only [pairs0, List.all_cons, List.all_nil, Bool.true_and,
    slice_0_10, slice_0_13, slice_2_0, slice_2_7, slice_3_2, slice_4_11, slice_6_0, slice_10_0,
    slice_11_4, slice_14_0, slice_14_2, slice_14_4, slice_15_2, slice_18_1]

end LeanLab.OpenProblems.Erdos273Reciprocal
