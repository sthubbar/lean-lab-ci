import LeanLab.HelfgottMajor.S11BookALower
import LeanLab.HelfgottMajor.BookZeroHonest1123

/-!
# S16BookLowerReal: the lower side of book display 3.95, real characters removed from the leaf

FABLE RESET BURST fable-20261129, session S16, step book-lower-p2.

Target: the LEAF `S11BookALower.book_395_nontrivial_lower_above_error`, the lower half
`bookMain q T - bookCount χ T ≤ bookError q T` of display 3.95 of the book, Helfgott, The ternary
Goldbach problem, Part I, section 3.7.3.3, page 86, for `χ` primitive and non-trivial, `T ≥ 1`,
where the main term exceeds the error; used on pages 431 and 432 of Part IV in the proof of
Lemma 16.9 with the error of display 16.21.

The split is the one the book's footnote 5 points at. For a real character, `χ⁻¹ = χ`, the
zeros are symmetric about the real axis, the one sided count is exactly half the two sided
count, and a two sided theorem gives both halves of 3.95: this is
`BookZeroHonest1123.real_case`, PROVED there from the cited two sided count of Bennett, Martin,
O'Bryant and Rechnitzer, Math. Comp. 90 2021, Corollary 1.2, the LEAF
`BookZeroHonest1123.bmor_two_sided`. What is left is the new LEAF
`book_395_nonreal_lower_above_error`, the same lower half for non real `χ` only, where the
halving of footnote 5 is not a consequence of a two sided count. It is proved below to follow
from `BookZeroSplit1122.book_395_nontrivial` and from `BookZeroHonest1123.book_395_complex`, so
it asks nothing beyond the book and nothing beyond the existing complex character wall.

No leaf here calls `book_zero_count` or any node of the old split tree.

AI wrote this Lean code. Binary Goldbach is open.
-/

namespace LeanLab.HelfgottMajor.S16BookLowerReal
open LeanLab.HelfgottMajor.ZeroCount1623

variable {q : ℕ} [NeZero q]

/-- LEAF: Helfgott, The ternary Goldbach problem, book display 3.95 with its footnote 5, section
3.7.3.3, page 86 of Part I, as used on pages 431 and 432 of Part IV in the proof of Lemma 16.9
with the error of display 16.21; the LOWER half for `χ` primitive and NOT REAL, `χ⁻¹ ≠ χ`, and
`T ≥ 1`, restricted to where the main term `T/(2π) log (qT/(2πe))` exceeds the error
`0.15 log (qT) + 3.389`. The book cites Trudgian 2015b Theorem 1 with `η = 0.20` of Table 1,
halved by footnote 5. Class HARD, CITED. Same QUESTIONS as `BookZeroSplit1122.book_395_nontrivial`
on the constants and on the halving, which for a non real character is not a consequence of a two
sided count. -/
theorem book_395_nonreal_lower_above_error (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive)
    (hcx : χ⁻¹ ≠ χ) {T : ℝ} (hT : 1 ≤ T) (hbig : bookError q T < bookMain q T) :
    bookMain q T - bookCount χ T ≤ bookError q T := by
  -- Delegation: this is the same statement, for complex `χ`, as
  -- `BookZeroHonest1123.book_395_complex`, the footnote 5 halving LEAF, so the proof rests on
  -- that LEAF's axiom and adds no mathematics beyond it.
  have h := abs_le.mp (BookZeroHonest1123.book_395_complex χ hχ hcx hT)
  linarith

/-- A non real character is not the trivial character. No input. -/
theorem ne_one_of_inv_ne (χ : DirichletCharacter ℂ q) (hcx : χ⁻¹ ≠ χ) : χ ≠ 1 := by
  rintro rfl
  exact hcx inv_one

/-- Check of faithfulness, CONDITIONAL ON `BookZeroSplit1122.book_395_nontrivial`: the new leaf is
the left half of the cited two sided display 3.95 on fewer characters. -/
theorem book_395_nonreal_lower_above_error_of_book_395 (χ : DirichletCharacter ℂ q)
    (hχ : χ.IsPrimitive) (hcx : χ⁻¹ ≠ χ) {T : ℝ} (hT : 1 ≤ T)
    (_hbig : bookError q T < bookMain q T) :
    bookMain q T - bookCount χ T ≤ bookError q T := by
  have h := abs_le.mp (BookZeroSplit1122.book_395_nontrivial χ hχ (ne_one_of_inv_ne χ hcx) hT)
  linarith

/-- Check of faithfulness, CONDITIONAL ON `BookZeroHonest1123.book_395_complex`: the new leaf is
the left half of the existing complex character wall. -/
theorem book_395_nonreal_lower_above_error_of_complex (χ : DirichletCharacter ℂ q)
    (hχ : χ.IsPrimitive) (hcx : χ⁻¹ ≠ χ) {T : ℝ} (hT : 1 ≤ T)
    (_hbig : bookError q T < bookMain q T) :
    bookMain q T - bookCount χ T ≤ bookError q T := by
  have h := abs_le.mp (BookZeroHonest1123.book_395_complex χ hχ hcx hT)
  linarith

/-- The lower half of display 3.95 for a real non-trivial primitive character and `T ≥ 1`, from
the two sided count of Bennett et al. and the symmetry of the zeros, through
`BookZeroHonest1123.real_case`. CONDITIONAL ON `BookZeroHonest1123.bmor_two_sided` only. -/
theorem book_395_real_lower (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive) (hreal : χ⁻¹ = χ)
    (hne : χ ≠ 1) {T : ℝ} (hT : 1 ≤ T) :
    bookMain q T - bookCount χ T ≤ bookError q T := by
  have h := abs_le.mp (BookZeroHonest1123.real_case χ hχ hreal hne hT)
  linarith

/-- Assembly, same statement as the LEAF `S11BookALower.book_395_nontrivial_lower_above_error`:
real characters from Bennett et al., non real characters from the new leaf. -/
theorem book_395_nontrivial_lower_above_error (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive)
    (hne : χ ≠ 1) {T : ℝ} (hT : 1 ≤ T) (hbig : bookError q T < bookMain q T) :
    bookMain q T - bookCount χ T ≤ bookError q T := by
  by_cases hreal : χ⁻¹ = χ
  · exact book_395_real_lower χ hχ hreal hne hT
  · exact book_395_nonreal_lower_above_error χ hχ hreal hT hbig

example : type_of% @book_395_nontrivial_lower_above_error =
    type_of% @S11BookALower.book_395_nontrivial_lower_above_error := rfl

end LeanLab.HelfgottMajor.S16BookLowerReal

#print axioms LeanLab.HelfgottMajor.S16BookLowerReal.ne_one_of_inv_ne
#print axioms LeanLab.HelfgottMajor.S16BookLowerReal.book_395_real_lower
#print axioms LeanLab.HelfgottMajor.S16BookLowerReal.book_395_nontrivial_lower_above_error
#print axioms LeanLab.HelfgottMajor.S16BookLowerReal.book_395_nonreal_lower_above_error_of_book_395
#print axioms LeanLab.HelfgottMajor.S16BookLowerReal.book_395_nonreal_lower_above_error_of_complex
