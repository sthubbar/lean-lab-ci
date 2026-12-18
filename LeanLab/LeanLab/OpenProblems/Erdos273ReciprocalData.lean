import LeanLab.OpenProblems.Erdos273ReciprocalData0
import LeanLab.OpenProblems.Erdos273ReciprocalData1
import LeanLab.OpenProblems.Erdos273ReciprocalData2
import LeanLab.OpenProblems.Erdos273ReciprocalData3
import LeanLab.OpenProblems.Erdos273ReciprocalData4
import LeanLab.OpenProblems.Erdos273ReciprocalData5
import LeanLab.OpenProblems.Erdos273ReciprocalData6
import LeanLab.OpenProblems.Erdos273ReciprocalData7
import LeanLab.OpenProblems.Erdos273ReciprocalData8
import LeanLab.OpenProblems.Erdos273ReciprocalData9

/-!
# Assembly of the kernel checks for the reciprocal classification

AI wrote this Lean code. Erdős problem 273 and binary Goldbach are open.
The fixed exponent pairs are checked in separate modules to bound kernel memory.
-/

namespace LeanLab.OpenProblems.Erdos273Reciprocal

open LeanLab.OpenProblems.Feed1122DecompJ1235Split

set_option maxRecDepth 20000
set_option maxHeartbeats 0

private def pairs : List (ℕ × ℕ) :=
  pairs0 ++ pairs1 ++ pairs2 ++ pairs3 ++ pairs4 ++ pairs5 ++ pairs6 ++ pairs7 ++ pairs8 ++ pairs9

private theorem pairs_checked : pairs.all (fun ef => certificateSlice isCandidate ef.1 ef.2) = true := by
  simp only [pairs, List.all_append, checked0, checked1, checked2, checked3, checked4, checked5, checked6, checked7, checked8, checked9, Bool.and_self]

private theorem pairs_complete : ∀ e : Fin 22, ∀ f : Fin 14,
    2 ^ e.val * 3 ^ f.val ≤ 3999999 → (e.val, f.val) ∈ pairs := by decide +kernel

/-- The 170 feasible exponent pairs pass the reciprocal certificate. -/
theorem certificate_slices (e : ℕ) (he : e < 22) (f : ℕ) (hf : f < 14) :
    certificateSlice isCandidate e f = true := by
  by_cases h : 2 ^ e * 3 ^ f ≤ 3999999
  · exact List.all_eq_true.mp pairs_checked (e, f) (pairs_complete ⟨e, he⟩ ⟨f, hf⟩ h)
  · simp [certificateSlice, h]

#print axioms certificate_slices

end LeanLab.OpenProblems.Erdos273Reciprocal
