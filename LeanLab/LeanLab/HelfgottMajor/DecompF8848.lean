import LeanLab.HelfgottMajor.DecompF3476
import LeanLab.HelfgottMajor.S11BookBUpper

/-!
# Split of `book_395_nonreal_F3476`, FREE-nv-9 task8848

The source is Helfgott, The ternary Goldbach problem, Part I, section 3.7.3.3,
page 86, display 3.95 and footnote 5.  The reduction uses the two-sided count of
Bennett, Martin, O'Bryant and Rechnitzer where that count is strong enough.

For the upper inequality, the two-sided count leaves only the range where its error
is too large.  For the lower inequality, nonnegativity of the zero count handles
the range where the main term is at most the book error.  The two remaining
restricted one-sided inequalities are the leaves.

AI wrote this Lean code.  Binary Goldbach is open.
-/

namespace LeanLab.HelfgottMajor.BookZeroSplit1122
open LeanLab.HelfgottMajor.ZeroCount1623

variable {q : ℕ} [NeZero q]

/-- LEAF: Upper one-sided estimate in the range not settled by the two-sided count.
The height parameter exceeds `1.567`, and the book error is smaller than the main term
plus the two-sided error and the parity allowance.  This is the upper inequality of
book display 3.95 restricted to that explicit range. -/
theorem book_395_nonreal_upper_large_F8848 (χ : DirichletCharacter ℂ q)
    (hχ : χ.IsPrimitive) (hc : χ⁻¹ ≠ χ) {T : ℝ} (hT : 1 ≤ T)
    (hℓ : 1.567 < Real.log ((q : ℝ) * (T + 2) / (2 * Real.pi)))
    (hbig : bookError q T < bookMain q T +
      (0.22737 * Real.log ((q : ℝ) * (T + 2) / (2 * Real.pi)) +
        2 * Real.log (1 + Real.log ((q : ℝ) * (T + 2) / (2 * Real.pi))) - 0.5) + 1 / 4) :
    bookCount χ T - bookMain q T ≤ bookError q T := by
  sorry

/-- LEAF: Lower one-sided estimate above the error threshold.  When the main term
exceeds the book error, the one-sided zero count is at least the main term minus that
error.  This is the lower inequality of book display 3.95 on its nonvacuous range. -/
theorem book_395_nonreal_lower_above_error_F8848 (χ : DirichletCharacter ℂ q)
    (hχ : χ.IsPrimitive) (hc : χ⁻¹ ≠ χ) {T : ℝ} (hT : 1 ≤ T)
    (hbig : bookError q T < bookMain q T) :
    bookMain q T - bookCount χ T ≤ bookError q T := by
  sorry

/-- ASSEMBLY.  The two-sided count and nonnegativity settle the complementary ranges.
The statement is that of `book_395_nonreal_F3476`, and the proof has no gap of its own. -/
theorem book_395_nonreal_F3476_F8848 (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive) (hc : χ⁻¹ ≠ χ) {T : ℝ} (hT : 1 ≤ T) : |bookCount χ T - bookMain q T| ≤ bookError q T := by
  have hq2 : 2 ≤ q := S11BookBUpper.two_le_of_inv_ne χ hc
  have hadd := bookCount_add_inv_le χ T
  have hnn := bookCount_nonneg' χ⁻¹ T
  have herr := bookError_ge_agy37 (q := q) hT
  have hM1 := S11BookBUpper.bookMain_ge_neg_one (q := q) (by linarith : (0 : ℝ) < T)
  have hB := bennett_two_sided_zero_count χ hχ (by omega) (by linarith : (5 : ℝ) / 7 ≤ T)
  have hu : bookCount χ T - bookMain q T ≤ bookError q T := by
    by_cases hℓ : Real.log ((q : ℝ) * (T + 2) / (2 * Real.pi)) ≤ 1.567
    · have h0 := hB.1 hℓ
      linarith
    · have hgt : 1.567 < Real.log ((q : ℝ) * (T + 2) / (2 * Real.pi)) := not_le.mp hℓ
      by_cases hbig : bookError q T < bookMain q T +
          (0.22737 * Real.log ((q : ℝ) * (T + 2) / (2 * Real.pi)) +
            2 * Real.log (1 + Real.log ((q : ℝ) * (T + 2) / (2 * Real.pi))) - 0.5) + 1 / 4
      · exact book_395_nonreal_upper_large_F8848 χ hχ hc hT hgt hbig
      · have hsmall := not_lt.mp hbig
        have hab := (abs_le.mp (hB.2 hgt)).2
        have hre : -1 ≤ (χ (-1)).re := by
          have h1 := Complex.abs_re_le_norm (χ (-1))
          have h2 := DirichletCharacter.norm_le_one χ (-1)
          have h3 := neg_abs_le (χ (-1)).re
          linarith
        have hmainEq : T / Real.pi * Real.log ((q : ℝ) * T / (2 * Real.pi * Real.exp 1)) =
            2 * bookMain q T := by
          unfold bookMain
          ring
        rw [hmainEq] at hab
        linarith
  rw [abs_le]
  refine ⟨?_, hu⟩
  by_cases hbig : bookError q T < bookMain q T
  · exact book_395_nonreal_lower_above_error_F8848 χ hχ hc hT hbig
  · have hsmall := not_lt.mp hbig
    have hcount := bookCount_nonneg' χ T
    linarith

example : type_of% @book_395_nonreal_F3476_F8848 = type_of% @book_395_nonreal_F3476 := rfl

end LeanLab.HelfgottMajor.BookZeroSplit1122

#print axioms LeanLab.HelfgottMajor.BookZeroSplit1122.book_395_nonreal_F3476_F8848
