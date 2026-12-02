import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic

/-!
Compare the later Trudgian table constants with the one sided book error.
AI wrote the Lean code. Binary Goldbach is open.
-/

namespace LeanLab.HelfgottMajor

/-- Trudgian arXiv 1206.1844 version 2, page 2, Table 1 at eta 0.20,
and Helfgott Part I page 86, display 3.95. Half the table error is
at most the book error exactly when the logarithm of q times T is
at least twenty five. -/
theorem trudgian_v2_half_fits_book_error_iff (x : ℝ) :
    (0.298 * x + 6.828) / 2 ≤ 0.15 * x + 3.389 ↔ 25 ≤ x := by
  constructor <;> intro h <;> linarith

end LeanLab.HelfgottMajor
