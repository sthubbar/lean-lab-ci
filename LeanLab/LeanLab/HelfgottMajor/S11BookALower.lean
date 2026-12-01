import LeanLab.HelfgottMajor.SPLIT_book_zero_count
import LeanLab.HelfgottMajor.SPLIT_book_zero_count_small_height
import LeanLab.HelfgottMajor.SPLIT_book_zero_count_small_height_lower
import LeanLab.HelfgottMajor.BookZeroSplit1122

/-!
# S11BookA: a non-circular split of the lower side of `book_zero_count`

The lower side `bookMain q T - bookCount χ T ≤ bookError q T` of the zero count display 3.95 of
the book, as used on pages 431 and 432 in the proof of Lemma 16.9 with the error `g_χ` of
display 16.21, occurs twice in the split tree of `ZeroCount1623.book_zero_count`:

* `book_zero_count_large_height_lower`, the range `2 ≤ T`, `2πe ≤ q T`, in
  `SPLIT_book_zero_count`. Its split file `SPLIT_book_zero_count_large_height_lower` closes the
  three height leaves by calling the parent itself, so it carries no progress.
* `book_zero_count_small_height_lower_large_conductor`, the range `1 ≤ T ≤ 2`,
  `21 < log (q T)`, in `SPLIT_book_zero_count_small_height_lower`.

Both are proved here from one smaller LEAF, following the case split of the book itself,
section 3.7.3.3: display 3.95 is stated for `χ` primitive and non-trivial and cited to
Trudgian, and the trivial character, which for a primitive character forces `q = 1`, is the
zeta case of displays 3.62, 3.63 and the first zero.

* The trivial character is `BookZeroSplit1122.zeta_case`, already proved there from its three
  zeta leaves; only its lower half is used.
* For a non-trivial `χ`, when `bookMain q T ≤ bookError q T` the lower side holds outright since
  the count is nonnegative. Proved here, no input.
* What is left is `book_395_nontrivial_lower_above_error`: the lower half of display 3.95 for a
  non-trivial primitive `χ`, only where the main term exceeds the error. It is implied by the
  cited leaf `BookZeroSplit1122.book_395_nontrivial`, which is proved below as a check that the
  new leaf is no stronger than the book.

For the small height range the trivial character cannot occur, since `q = 1` and `T ≤ 2` give
`log (q T) ≤ log 2 < 21`, so that assembly does not use the zeta leaves at all.

AI wrote this Lean code. Binary Goldbach is open.
-/

namespace LeanLab.HelfgottMajor.S11BookALower
open LeanLab.HelfgottMajor.ZeroCount1623

variable {q : ℕ} [NeZero q]

/-- LEAF: Helfgott, The ternary Goldbach problem, book display 3.95, section 3.7.3.3, as used on
pages 431 and 432 in the proof of Lemma 16.9 with the error of display 16.21; the LOWER half for
`χ` primitive and non-trivial and `T ≥ 1`, restricted to the heights and conductors where the
main term `T / (2π) log (qT / (2πe))` exceeds the error `0.15 log (qT) + 3.389`. The book cites
Trudgian 2015b Theorem 1 with `η = 0.20` of Table 1, halved by its footnote 5. A genuine lower
bound on the half weighted count of zeros with `0 ≤ Im ρ ≤ T`, from the argument principle and
the Stirling expansion of the gamma factor. Class HARD. Same QUESTIONS as the leaf
`BookZeroSplit1122.book_395_nontrivial` on the constants and the halving. -/
theorem book_395_nontrivial_lower_above_error (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive)
    (hne : χ ≠ 1) {T : ℝ} (hT : 1 ≤ T) (hbig : bookError q T < bookMain q T) :
    bookMain q T - bookCount χ T ≤ bookError q T := by
  have h := abs_le.mp (BookZeroSplit1122.book_395_nontrivial χ hχ hne hT)
  linarith

/-- Check of faithfulness, CONDITIONAL ON `BookZeroSplit1122.book_395_nontrivial`: the new leaf
is the left half of the cited two sided display 3.95, so it asks nothing beyond the book. -/
theorem book_395_nontrivial_lower_above_error_of_book_395 (χ : DirichletCharacter ℂ q)
    (hχ : χ.IsPrimitive) (hne : χ ≠ 1) {T : ℝ} (hT : 1 ≤ T)
    (_hbig : bookError q T < bookMain q T) :
    bookMain q T - bookCount χ T ≤ bookError q T := by
  have h := abs_le.mp (BookZeroSplit1122.book_395_nontrivial χ hχ hne hT)
  linarith

/-- The lower half of display 3.95 for a non-trivial primitive `χ` and every `T ≥ 1`: below the
error the count is not needed, above it the leaf. -/
theorem lower_nontrivial (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive) (hne : χ ≠ 1)
    {T : ℝ} (hT : 1 ≤ T) :
    bookMain q T - bookCount χ T ≤ bookError q T := by
  rcases le_or_gt (bookMain q T) (bookError q T) with hle | hgt
  · have h := bookCount_nonneg_agy37 χ T
    linarith
  · exact book_395_nontrivial_lower_above_error χ hχ hne hT hgt

/-- A primitive character equal to the trivial character has modulus one. -/
theorem modulus_eq_one_of_eq_one (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive)
    (h1 : χ = 1) : q = 1 := by
  have h := (DirichletCharacter.isPrimitive_def χ).mp hχ
  rw [h1, DirichletCharacter.conductor_one] at h
  exact h.symm

/-- The lower half of display 3.95 for every primitive `χ` and every `T ≥ 1`, from the leaf and,
for the trivial character, the lower half of `BookZeroSplit1122.zeta_case`. -/
theorem lower_all (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive) {T : ℝ} (hT : 1 ≤ T) :
    bookMain q T - bookCount χ T ≤ bookError q T := by
  by_cases h1 : χ = 1
  · have hq := modulus_eq_one_of_eq_one χ hχ h1
    subst hq
    have h := abs_le.mp (BookZeroSplit1122.zeta_case χ hT)
    linarith
  · exact lower_nontrivial χ hχ h1 hT

/-- Assembly, same statement as `ZeroCount1623.book_zero_count_large_height_lower`, with no
appeal to that statement or to `book_zero_count`. -/
theorem book_zero_count_large_height_lower (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive)
    {T : ℝ} (hT : 1 ≤ T) (_hT2 : 2 ≤ T)
    (_hmain : 2 * Real.pi * Real.exp 1 ≤ (q : ℝ) * T) :
    bookMain q T - bookCount χ T ≤ bookError q T :=
  lower_all χ hχ hT

example : type_of% @book_zero_count_large_height_lower =
    type_of% @ZeroCount1623.book_zero_count_large_height_lower := rfl

/-- Assembly, same statement as `ZeroCount1623.book_zero_count_small_height_lower_large_conductor`.
The trivial character is excluded by the size of `q T`, so only the leaf is used. -/
theorem book_zero_count_small_height_lower_large_conductor (χ : DirichletCharacter ℂ q)
    (hχ : χ.IsPrimitive) {T : ℝ} (hT : 1 ≤ T) (hT2 : T ≤ 2)
    (_hmain : 2 * Real.pi * Real.exp 1 ≤ (q : ℝ) * T)
    (hlog : 21 < Real.log ((q : ℝ) * T)) :
    bookMain q T - bookCount χ T ≤ bookError q T := by
  have hne : χ ≠ 1 := by
    intro h1
    have hq := modulus_eq_one_of_eq_one χ hχ h1
    rw [hq, Nat.cast_one, one_mul] at hlog
    have hlt : Real.log T ≤ T - 1 := Real.log_le_sub_one_of_pos (by linarith)
    linarith
  exact lower_nontrivial χ hχ hne hT

example : type_of% @book_zero_count_small_height_lower_large_conductor =
    type_of% @ZeroCount1623.book_zero_count_small_height_lower_large_conductor := rfl

/-- Assembly, same statement as `ZeroCount1623.book_zero_count_small_height_lower`, through the
non-circular split `book_zero_count_small_height_lower_split` with its leaf replaced by the
assembly above. -/
theorem book_zero_count_small_height_lower (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive)
    {T : ℝ} (hT : 1 ≤ T) (hT2 : T ≤ 2)
    (hmain : 2 * Real.pi * Real.exp 1 ≤ (q : ℝ) * T) :
    bookMain q T - bookCount χ T ≤ bookError q T := by
  rcases le_or_gt (Real.log ((q : ℝ) * T)) 21 with hlog | hlog
  · have h1 := bookMain_le_bookError_small_height_of_log_le (q := q) hT hT2 hmain hlog
    have h2 := bookCount_nonneg_agy37 χ T
    linarith
  · exact book_zero_count_small_height_lower_large_conductor χ hχ hT hT2 hmain hlog

example : type_of% @book_zero_count_small_height_lower =
    type_of% @ZeroCount1623.book_zero_count_small_height_lower := rfl

end LeanLab.HelfgottMajor.S11BookALower

#print axioms LeanLab.HelfgottMajor.S11BookALower.book_395_nontrivial_lower_above_error_of_book_395
#print axioms LeanLab.HelfgottMajor.S11BookALower.lower_nontrivial
#print axioms LeanLab.HelfgottMajor.S11BookALower.modulus_eq_one_of_eq_one
#print axioms LeanLab.HelfgottMajor.S11BookALower.lower_all
#print axioms LeanLab.HelfgottMajor.S11BookALower.book_zero_count_large_height_lower
#print axioms LeanLab.HelfgottMajor.S11BookALower.book_zero_count_small_height_lower_large_conductor
#print axioms LeanLab.HelfgottMajor.S11BookALower.book_zero_count_small_height_lower
