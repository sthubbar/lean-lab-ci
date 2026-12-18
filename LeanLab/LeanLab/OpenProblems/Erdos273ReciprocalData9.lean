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

private theorem slice_0_0 : certificateSlice isCandidate 0 0 = true := by
  decide +kernel

private theorem slice_2_4 : certificateSlice isCandidate 2 4 = true := by
  decide +kernel

private theorem slice_2_5 : certificateSlice isCandidate 2 5 = true := by
  decide +kernel

private theorem slice_4_7 : certificateSlice isCandidate 4 7 = true := by
  decide +kernel

private theorem slice_4_8 : certificateSlice isCandidate 4 8 = true := by
  decide +kernel

private theorem slice_5_3 : certificateSlice isCandidate 5 3 = true := by
  decide +kernel

private theorem slice_6_2 : certificateSlice isCandidate 6 2 = true := by
  decide +kernel

private theorem slice_6_7 : certificateSlice isCandidate 6 7 = true := by
  decide +kernel

private theorem slice_6_9 : certificateSlice isCandidate 6 9 = true := by
  decide +kernel

private theorem slice_7_0 : certificateSlice isCandidate 7 0 = true := by
  decide +kernel

private theorem slice_7_4 : certificateSlice isCandidate 7 4 = true := by
  decide +kernel

private theorem slice_9_4 : certificateSlice isCandidate 9 4 = true := by
  decide +kernel

private theorem slice_9_8 : certificateSlice isCandidate 9 8 = true := by
  decide +kernel

private theorem slice_11_6 : certificateSlice isCandidate 11 6 = true := by
  decide +kernel

private theorem slice_12_0 : certificateSlice isCandidate 12 0 = true := by
  decide +kernel

private theorem slice_19_1 : certificateSlice isCandidate 19 1 = true := by
  decide +kernel

private theorem slice_20_0 : certificateSlice isCandidate 20 0 = true := by
  decide +kernel

/-- The exponent pairs checked by reciprocal batch 9. -/
def pairs9 : List (ℕ × ℕ) :=
  [(0, 0), (2, 4), (2, 5), (4, 7), (4, 8), (5, 3), (6, 2), (6, 7), (6, 9), (7, 0), (7, 4), (9, 4), (9, 8), (11, 6), (12, 0), (19, 1), (20, 0)]

/-- Each exponent pair in reciprocal batch 9 passes the kernel check. -/
theorem checked9 : pairs9.all (fun ef => certificateSlice isCandidate ef.1 ef.2) = true := by
  simp only [pairs9, List.all_cons, List.all_nil, Bool.true_and,
    slice_0_0, slice_2_4, slice_2_5, slice_4_7, slice_4_8, slice_5_3, slice_6_2, slice_6_7,
    slice_6_9, slice_7_0, slice_7_4, slice_9_4, slice_9_8, slice_11_6, slice_12_0, slice_19_1,
    slice_20_0]

end LeanLab.OpenProblems.Erdos273Reciprocal
