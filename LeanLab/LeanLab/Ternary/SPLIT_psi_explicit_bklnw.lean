/-
Regime split of LeanLab.Ternary.Feed1122Decomp580b.psi_explicit_bklnw.
BKLNW 2021 arXiv 2002.11068v2: (A.26) from Buthe 2018 eq 1.5, Corollary 15.1 and page 25,
and Table 8 rows b >= 50 with Platt and Trudgian page 3.
AI wrote the Lean code. Binary Goldbach is open.
-/
import Mathlib.NumberTheory.Chebyshev

namespace LeanLab.Ternary.SplitPsiExplicitBklnw

/-- LEAF: BKLNW 2021 arXiv 2002.11068v2 eq (A.26) from Buthe 2018 eq 1.5, explicit Chebyshev
psi bound for 100 < t <= 1e19 with constant 0.94 * sqrt t. -/
theorem psi_bklnw_small (t : ℝ) (ht : 100 < t) (hle : t ≤ (1e19 : ℝ)) :
    |Chebyshev.psi t - t| ≤ 0.94 * Real.sqrt t := by
  sorry

/-- LEAF: BKLNW 2021 arXiv 2002.11068v2 Corollary 15.1 and page 25, explicit Chebyshev psi
bound for 1e19 < t <= exp 50 with constant eps(19 log 10) = 1.93378e-8. -/
theorem psi_bklnw_mid (t : ℝ) (hgt : (1e19 : ℝ) < t) (hle : t ≤ Real.exp 50) :
    |Chebyshev.psi t - t| ≤ 1.93378e-8 * t := by
  sorry

/-- LEAF: BKLNW 2021 arXiv 2002.11068v2 Table 8 rows b >= 50 and Platt and Trudgian page 3,
explicit Chebyshev psi bound for exp 50 < t with constant 1.1199e-9. -/
theorem psi_bklnw_large (t : ℝ) (hgt : Real.exp 50 < t) :
    |Chebyshev.psi t - t| ≤ 1.1199e-9 * t := by
  sorry

end LeanLab.Ternary.SplitPsiExplicitBklnw
