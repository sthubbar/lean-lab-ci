import LeanLab.HelfgottMajor.SPLIT_S1_book395_pair

/-!
Bennett, Martin, O'Bryant and Rechnitzer, page 1456, Corollary 1.2 from Theorem 1.1.
https://doi.org/10.1090/mcom/3599
AI wrote the Lean code. Binary Goldbach is open.
-/

namespace LeanLab.HelfgottMajor.BookZeroPair757
open ZeroCount1623 BookZeroSplit1122

/-- The exact second bound of Corollary 1.2. CONDITIONAL ON Bennett et al. Theorem 1.1. -/
theorem bmor_of_theorem_one (hTheorem : type_of% @bennett_two_sided_zero_count) :
    type_of% @BookZeroHonest1123.bmor_two_sided := by
  intro q inst χ hχ hq T hT
  have hB := @hTheorem q inst χ hχ hq T hT
  have hq2 : (2 : ℝ) ≤ q := by exact_mod_cast hq
  by_cases hℓ : Real.log ((q : ℝ) * (T + 2) / (2 * Real.pi)) ≤ 1.567
  · rw [hB.1 hℓ, zero_sub, abs_neg]
    exact s1_small_main hq2 hT hℓ
  · have h := abs_le.mp (hB.2 (lt_of_not_ge hℓ))
    have hparity := abs_le.mp ((Complex.abs_re_le_norm (χ (-1))).trans (χ.norm_le_one (-1)))
    have herror := s1_cor_arith hq2 hT (lt_of_not_ge hℓ)
    rw [abs_le]
    constructor <;> linarith [h.1, h.2, hparity.1, hparity.2]

end LeanLab.HelfgottMajor.BookZeroPair757
