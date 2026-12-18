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

private theorem slice_1_4 : certificateSlice isCandidate 1 4 = true := by
  decide +kernel

private theorem slice_1_8 : certificateSlice isCandidate 1 8 = true := by
  decide +kernel

private theorem slice_2_10 : certificateSlice isCandidate 2 10 = true := by
  decide +kernel

private theorem slice_3_3 : certificateSlice isCandidate 3 3 = true := by
  decide +kernel

private theorem slice_3_6 : certificateSlice isCandidate 3 6 = true := by
  decide +kernel

private theorem slice_5_0 : certificateSlice isCandidate 5 0 = true := by
  decide +kernel

private theorem slice_6_3 : certificateSlice isCandidate 6 3 = true := by
  decide +kernel

private theorem slice_7_9 : certificateSlice isCandidate 7 9 = true := by
  decide +kernel

private theorem slice_8_4 : certificateSlice isCandidate 8 4 = true := by
  decide +kernel

private theorem slice_10_4 : certificateSlice isCandidate 10 4 = true := by
  decide +kernel

private theorem slice_11_0 : certificateSlice isCandidate 11 0 = true := by
  decide +kernel

private theorem slice_11_3 : certificateSlice isCandidate 11 3 = true := by
  decide +kernel

private theorem slice_12_4 : certificateSlice isCandidate 12 4 = true := by
  decide +kernel

private theorem slice_13_0 : certificateSlice isCandidate 13 0 = true := by
  decide +kernel

private theorem slice_14_3 : certificateSlice isCandidate 14 3 = true := by
  decide +kernel

private theorem slice_16_2 : certificateSlice isCandidate 16 2 = true := by
  decide +kernel

private theorem slice_19_0 : certificateSlice isCandidate 19 0 = true := by
  decide +kernel

/-- The exponent pairs checked by reciprocal batch 3. -/
def pairs3 : List (ℕ × ℕ) :=
  [(1, 4), (1, 8), (2, 10), (3, 3), (3, 6), (5, 0), (6, 3), (7, 9), (8, 4), (10, 4), (11, 0), (11, 3), (12, 4), (13, 0), (14, 3), (16, 2), (19, 0)]

/-- Each exponent pair in reciprocal batch 3 passes the kernel check. -/
theorem checked3 : pairs3.all (fun ef => certificateSlice isCandidate ef.1 ef.2) = true := by
  simp only [pairs3, List.all_cons, List.all_nil, Bool.true_and,
    slice_1_4, slice_1_8, slice_2_10, slice_3_3, slice_3_6, slice_5_0, slice_6_3, slice_7_9,
    slice_8_4, slice_10_4, slice_11_0, slice_11_3, slice_12_4, slice_13_0, slice_14_3, slice_16_2,
    slice_19_0]

end LeanLab.OpenProblems.Erdos273Reciprocal
