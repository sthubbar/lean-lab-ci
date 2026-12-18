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

private theorem slice_0_1 : certificateSlice isCandidate 0 1 = true := by
  decide +kernel

private theorem slice_0_7 : certificateSlice isCandidate 0 7 = true := by
  decide +kernel

private theorem slice_1_2 : certificateSlice isCandidate 1 2 = true := by
  decide +kernel

private theorem slice_1_3 : certificateSlice isCandidate 1 3 = true := by
  decide +kernel

private theorem slice_1_6 : certificateSlice isCandidate 1 6 = true := by
  decide +kernel

private theorem slice_1_7 : certificateSlice isCandidate 1 7 = true := by
  decide +kernel

private theorem slice_2_12 : certificateSlice isCandidate 2 12 = true := by
  decide +kernel

private theorem slice_4_0 : certificateSlice isCandidate 4 0 = true := by
  decide +kernel

private theorem slice_4_1 : certificateSlice isCandidate 4 1 = true := by
  decide +kernel

private theorem slice_4_10 : certificateSlice isCandidate 4 10 = true := by
  decide +kernel

private theorem slice_5_5 : certificateSlice isCandidate 5 5 = true := by
  decide +kernel

private theorem slice_6_4 : certificateSlice isCandidate 6 4 = true := by
  decide +kernel

private theorem slice_8_8 : certificateSlice isCandidate 8 8 = true := by
  decide +kernel

private theorem slice_9_5 : certificateSlice isCandidate 9 5 = true := by
  decide +kernel

private theorem slice_15_1 : certificateSlice isCandidate 15 1 = true := by
  decide +kernel

private theorem slice_16_3 : certificateSlice isCandidate 16 3 = true := by
  decide +kernel

private theorem slice_17_0 : certificateSlice isCandidate 17 0 = true := by
  decide +kernel

/-- The exponent pairs checked by reciprocal batch 7. -/
def pairs7 : List (ℕ × ℕ) :=
  [(0, 1), (0, 7), (1, 2), (1, 3), (1, 6), (1, 7), (2, 12), (4, 0), (4, 1), (4, 10), (5, 5), (6, 4), (8, 8), (9, 5), (15, 1), (16, 3), (17, 0)]

/-- Each exponent pair in reciprocal batch 7 passes the kernel check. -/
theorem checked7 : pairs7.all (fun ef => certificateSlice isCandidate ef.1 ef.2) = true := by
  simp only [pairs7, List.all_cons, List.all_nil, Bool.true_and,
    slice_0_1, slice_0_7, slice_1_2, slice_1_3, slice_1_6, slice_1_7, slice_2_12, slice_4_0,
    slice_4_1, slice_4_10, slice_5_5, slice_6_4, slice_8_8, slice_9_5, slice_15_1, slice_16_3,
    slice_17_0]

end LeanLab.OpenProblems.Erdos273Reciprocal
