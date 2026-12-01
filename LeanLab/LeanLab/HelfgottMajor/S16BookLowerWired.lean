import LeanLab.HelfgottMajor.S16BookUpperWired
import LeanLab.HelfgottMajor.S16BookLowerReal

/-!
# S16BookLowerWired: the lower side and the two sided count at large height, on the remaining walls

FABLE RESET BURST fable-20261129, session S16, step book-large-wired-p8. Wiring only: no new
mathematics, no new sorry, no new definition.

Source: Helfgott, The ternary Goldbach problem, book display 3.95, Part I section 3.7.3.3 page 86,
as used on pages 431 and 432 of Part IV in the proof of Lemma 16.9 with the error of display
16.21; for the trivial character displays 3.62 and 3.63 of page 73.

* `lower_nontrivial_wired` and `lower_all_wired` repeat `S11BookALower.lower_nontrivial` and
  `S11BookALower.lower_all` word for word, with `S16BookLowerReal.book_395_nontrivial_lower_above_error`
  in place of the LEAF of `S11BookALower` and `S16BookUpperWired.zeta_case_wired` in place of
  `BookZeroSplit1122.zeta_case`.
* `book_zero_count_large_height_lower_wired` is the statement of
  `ZeroCount1623.book_zero_count_large_height_lower`, rfl type check.
* `book_zero_count_large_height_wired` joins it with `S16BookUpperWired.upper_all_wired`: the two
  sided count `|bookCount χ T - bookMain q T| ≤ bookError q T` for `T ≥ 2`, `2πe ≤ qT`, the
  statement of `book_zero_count` on its large height range.

By the Lean closure check recorded in build/CLOUD-S16-book-large-wired-p8.log the two sided
statement rests on exactly eight declarations with a sorry, one MEDIUM and seven cited walls:
`BookZeroSplit1122.zeta_first_zero`; `BookZeroS1127.tru12_S`, `bw_S_low`, `bw_S_high`, the bounds
on S of T; `ZeroCount1623.bennett_two_sided_zero_count` and `BookZeroHonest1123.bmor_two_sided`,
Theorem 1.1 and Corollary 1.2 of Bennett, Martin, O'Bryant and Rechnitzer;
`S11BookBUpper.book_395_upper_nonreal_large` and
`S16BookLowerReal.book_395_nonreal_lower_above_error`, the two halves of the one sided count for
non real characters, footnote 5 of the book.

AI wrote this Lean code. Binary Goldbach is open.
-/

namespace LeanLab.HelfgottMajor.S16BookLowerWired
open LeanLab.HelfgottMajor.ZeroCount1623

variable {q : ℕ} [NeZero q]

/-- Same statement and proof as `S11BookALower.lower_nontrivial`, with the proved split
`S16BookLowerReal.book_395_nontrivial_lower_above_error` in place of the LEAF: the lower half of
display 3.95 for a non-trivial primitive `χ` and every `T ≥ 1`. -/
theorem lower_nontrivial_wired (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive) (hne : χ ≠ 1)
    {T : ℝ} (hT : 1 ≤ T) :
    bookMain q T - bookCount χ T ≤ bookError q T := by
  rcases le_or_gt (bookMain q T) (bookError q T) with hle | hgt
  · have h := bookCount_nonneg_agy37 χ T
    linarith
  · exact S16BookLowerReal.book_395_nontrivial_lower_above_error χ hχ hne hT hgt

/-- Same statement and proof as `S11BookALower.lower_all`, with `lower_nontrivial_wired` and
`S16BookUpperWired.zeta_case_wired`: the lower half of display 3.95 for every primitive `χ` and
every `T ≥ 1`. -/
theorem lower_all_wired (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive) {T : ℝ} (hT : 1 ≤ T) :
    bookMain q T - bookCount χ T ≤ bookError q T := by
  by_cases h1 : χ = 1
  · have hq := S11BookALower.modulus_eq_one_of_eq_one χ hχ h1
    subst hq
    have h := abs_le.mp (S16BookUpperWired.zeta_case_wired χ hT)
    linarith
  · exact lower_nontrivial_wired χ hχ h1 hT

/-- Same statement as `ZeroCount1623.book_zero_count_large_height_lower`. -/
theorem book_zero_count_large_height_lower_wired (χ : DirichletCharacter ℂ q)
    (hχ : χ.IsPrimitive) {T : ℝ} (hT : 1 ≤ T) (_hT2 : 2 ≤ T)
    (_hmain : 2 * Real.pi * Real.exp 1 ≤ (q : ℝ) * T) :
    bookMain q T - bookCount χ T ≤ bookError q T :=
  lower_all_wired χ hχ hT

example : type_of% @book_zero_count_large_height_lower_wired =
    type_of% @ZeroCount1623.book_zero_count_large_height_lower := rfl

/-- Book display 3.95 as used on pages 431 and 432, the statement of
`ZeroCount1623.book_zero_count` on the large height range `T ≥ 2`, `2πe ≤ qT`, two sided, on the
eight remaining walls listed in the module doc. -/
theorem book_zero_count_large_height_wired (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive)
    {T : ℝ} (hT2 : 2 ≤ T) (hmain : 2 * Real.pi * Real.exp 1 ≤ (q : ℝ) * T) :
    |bookCount χ T - bookMain q T| ≤ bookError q T := by
  have hlo := lower_all_wired χ hχ (by linarith : (1 : ℝ) ≤ T)
  have hup := S16BookUpperWired.upper_all_wired χ hχ hT2 hmain
  rw [abs_le]
  constructor <;> linarith

end LeanLab.HelfgottMajor.S16BookLowerWired

#print axioms LeanLab.HelfgottMajor.S16BookLowerWired.lower_nontrivial_wired
#print axioms LeanLab.HelfgottMajor.S16BookLowerWired.lower_all_wired
#print axioms LeanLab.HelfgottMajor.S16BookLowerWired.book_zero_count_large_height_lower_wired
#print axioms LeanLab.HelfgottMajor.S16BookLowerWired.book_zero_count_large_height_wired
