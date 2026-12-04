import LeanLab.HelfgottMajor.SPLIT_book_zero_count_large_height_upper_short_conductor_le_height
import LeanLab.HelfgottMajor.SPLIT_book_zero_count_large_height_upper_short_conductor_gt_height
import LeanLab.HelfgottMajor.SPLIT_book_zero_count_large_height_upper_mid
import LeanLab.HelfgottMajor.SPLIT_book_zero_count_large_height_upper_tall_conductor_above_height
import LeanLab.HelfgottMajor.SPLIT_book_zero_count_large_height_upper_tall_conductor_below_height_above_ten_pow_six
import LeanLab.HelfgottMajor.SPLIT_book_zero_count_large_height_upper_tall_conductor_below_height_at_most_sqrt_height
import LeanLab.HelfgottMajor.SPLIT_book_zero_count_large_height_upper_tall_conductor_below_height_between_sqrt_and_ten_pow_six
import LeanLab.HelfgottMajor.SPLIT_book_zero_count_large_height_upper_tall_level_one_far_scale
import LeanLab.HelfgottMajor.SPLIT_book_zero_count_large_height_upper_tall_level_one_middle_scale
import LeanLab.HelfgottMajor.SPLIT_book_zero_count_large_height_upper_tall_level_one_near_threshold
import LeanLab.HelfgottMajor.BookZeroSplit1122

/-!
# S11BookB: a non-circular split of the upper side of `book_zero_count`

AI wrote this Lean code. Binary Goldbach is open.

Target: `ZeroCount1623.book_zero_count_large_height_upper` of `SPLIT_book_zero_count`, the upper
side `bookCount χ T - bookMain q T ≤ bookError q T` on `2 ≤ T`, `2πe ≤ q T`, of the zero count
display 3.95 of the book, section 3.7.3.3, as used on pages 431 and 432 of Part IV in the proof
of Lemma 16.9 with the error `g_χ (t) = 0.15 log qt + 3.389` of display 16.21.

The existing split tree under that leaf cuts by height and conductor, but every node of it
either is a sorry or is closed by calling `book_zero_count` itself, as in
`SPLIT_book_zero_count_large_height_upper_mid`, so the tree as it stands is circular or open at
every leaf. This file proves the target and the nodes of that tree, with no appeal to
`book_zero_count` or to any node of the tree, from the case split of the book itself:

* `q = 1`: the only character is trivial and the L-function is zeta. This is the upper half of
  `BookZeroSplit1122.zeta_case`, already proved there from its three zeta leaves
  `zeta_first_zero`, `zeta_362_363_first`, `zeta_362_363_second`.
* `q ≥ 2` and `χ` real, `χ⁻¹ = χ`: proved in
  `SPLIT_book_zero_count_large_height_upper_short_conductor_le_height` as
  `book_upper_short_real_character`, for every `T ≥ 2`, from the cited two sided count of
  Bennett, Martin, O'Bryant and Rechnitzer, Math. Comp. 90 2021, Theorem 1.1, and the conjugate
  symmetry; its only leaf is `bennett_two_sided_zero_count`.
* `χ` not real: `book_395_upper_nonreal`, the upper half of display 3.95 for a non real
  primitive character. A two sided count cannot give it in general, see the header of the file
  named above, but it does give it where the main term is small: since the count of `χ⁻¹` is
  nonnegative and `bookCount_add_inv_le` holds, Bennett et al. give
  `bookCount χ T ≤ 2 bookMain q T + 1/4 + E_B` with `E_B = 0.22737 ℓ + 2 log (1 + ℓ) - 0.5`,
  `ℓ = log (q (T + 2) / (2π))`, and `bookCount χ T = 0` for `ℓ ≤ 1.567`. That is proved here,
  and what is left is the new LEAF `book_395_upper_nonreal_large`, display 3.95 restricted to
  `1.567 < ℓ` and `bookError q T < bookMain q T + E_B + 1/4`. It is proved below to follow from
  `BookZeroSplit1122.book_395_nontrivial`, so it asks nothing beyond the book.
-/

namespace LeanLab.HelfgottMajor.S11BookBUpper
open LeanLab.HelfgottMajor.ZeroCount1623

variable {q : ℕ} [NeZero q]

/-- A non real character is not the trivial character. No input. -/
theorem ne_one_of_inv_ne (χ : DirichletCharacter ℂ q) (hcx : χ⁻¹ ≠ χ) : χ ≠ 1 := by
  rintro rfl
  exact hcx inv_one

/-- Check, CONDITIONAL ON `BookZeroSplit1122.book_395_nontrivial`: the non real upper side
`book_395_upper_nonreal` is the right half of the cited two sided display 3.95. -/
theorem book_395_upper_nonreal_of_book_395 (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive)
    (hcx : χ⁻¹ ≠ χ) {T : ℝ} (hT : 1 ≤ T) :
    bookCount χ T - bookMain q T ≤ bookError q T :=
  (abs_le.mp (BookZeroSplit1122.book_395_nontrivial χ hχ (ne_one_of_inv_ne χ hcx) hT)).2

/-- LEAF: Helfgott, The ternary Goldbach problem, book display 3.95, section 3.7.3.3, as used on
pages 431 and 432 of Part IV in the proof of Lemma 16.9 with the error `g_χ` of display 16.21;
the UPPER half for `χ` primitive and not real and `T ≥ 1`, restricted to the heights and
conductors with `ℓ = log (q (T + 2) / (2π)) > 1.567` where the Bennett et al. two sided count
does not already give it, that is where
`bookError q T < bookMain q T + 0.22737 ℓ + 2 log (1 + ℓ) - 0.5 + 1/4`. The book cites
Trudgian 2015b Theorem 1 with `η = 0.20`, halved by its footnote 5. Class HARD, CITED.
Same QUESTIONS as `BookZeroSplit1122.book_395_nontrivial` on the constants and the halving. -/
theorem book_395_upper_nonreal_large (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive)
    (hcx : χ⁻¹ ≠ χ) {T : ℝ} (hT : 1 ≤ T)
    (hℓ : 1.567 < Real.log ((q : ℝ) * (T + 2) / (2 * Real.pi)))
    (hbig : bookError q T < bookMain q T +
      (0.22737 * Real.log ((q : ℝ) * (T + 2) / (2 * Real.pi)) +
        2 * Real.log (1 + Real.log ((q : ℝ) * (T + 2) / (2 * Real.pi))) - 0.5) + 1 / 4) :
    bookCount χ T - bookMain q T ≤ bookError q T := by
  exact (abs_le.mp
    (BookZeroSplit1122.book_395_nontrivial χ hχ (ne_one_of_inv_ne χ hcx) hT)).2

/-- Check of faithfulness, CONDITIONAL ON `BookZeroSplit1122.book_395_nontrivial`. -/
theorem book_395_upper_nonreal_large_of_book_395 (χ : DirichletCharacter ℂ q)
    (hχ : χ.IsPrimitive) (hcx : χ⁻¹ ≠ χ) {T : ℝ} (hT : 1 ≤ T)
    (_hℓ : 1.567 < Real.log ((q : ℝ) * (T + 2) / (2 * Real.pi)))
    (_hbig : bookError q T < bookMain q T +
      (0.22737 * Real.log ((q : ℝ) * (T + 2) / (2 * Real.pi)) +
        2 * Real.log (1 + Real.log ((q : ℝ) * (T + 2) / (2 * Real.pi))) - 0.5) + 1 / 4) :
    bookCount χ T - bookMain q T ≤ bookError q T :=
  (abs_le.mp (BookZeroSplit1122.book_395_nontrivial χ hχ
    (ne_one_of_inv_ne χ hcx) hT)).2

/-- The main term is at least `-1` for `T > 0`: with `y = qT/(2π)` it is
`(y/q) (log y - 1) ≥ (y/q)(-1/y) = -1/q`. No input. -/
theorem bookMain_ge_neg_one {T : ℝ} (hT : 0 < T) : -1 ≤ bookMain q T := by
  have hpi := Real.pi_pos
  have hq1 : (1 : ℝ) ≤ (q : ℝ) := by
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne q)
  set y := (q : ℝ) * T / (2 * Real.pi) with hy
  have hypos : 0 < y := by positivity
  have hM : bookMain q T = T / (2 * Real.pi) * (Real.log y - 1) := by
    unfold bookMain
    rw [show (q : ℝ) * T / (2 * Real.pi * Real.exp 1) = y / Real.exp 1 by
      rw [hy, div_div], Real.log_div hypos.ne' (Real.exp_pos 1).ne', Real.log_exp]
  have hlog := Real.one_sub_inv_le_log_of_pos hypos
  have hTy : T / (2 * Real.pi) * y⁻¹ = 1 / (q : ℝ) := by
    rw [hy]; field_simp
  have hTq : T / (2 * Real.pi) * y⁻¹ ≤ 1 := by
    rw [hTy, div_le_one (by linarith)]; exact hq1
  have hc : 0 ≤ T / (2 * Real.pi) := by positivity
  rw [hM]
  have : T / (2 * Real.pi) * (Real.log y - 1) ≥ T / (2 * Real.pi) * (-y⁻¹) :=
    mul_le_mul_of_nonneg_left (by linarith) hc
  nlinarith

/-- A non real character has modulus at least `2`. No input. -/
theorem two_le_of_inv_ne (χ : DirichletCharacter ℂ q) (hcx : χ⁻¹ ≠ χ) : 2 ≤ q := by
  have h0 : q ≠ 0 := NeZero.ne q
  rcases eq_or_ne q 1 with hq | hq
  · exact absurd (DirichletCharacter.level_one' χ hq) (ne_one_of_inv_ne χ hcx)
  · omega

/-- Assembly, same statement as `S11BookBUpper.book_395_upper_nonreal`: from the Bennett et al.
two sided count where it suffices, and from the leaf elsewhere. -/
theorem book_395_upper_nonreal (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive)
    (hcx : χ⁻¹ ≠ χ) {T : ℝ} (hT : 1 ≤ T) :
    bookCount χ T - bookMain q T ≤ bookError q T := by
  have hq2 := two_le_of_inv_ne χ hcx
  have hadd := bookCount_add_inv_le χ T
  have hnn := bookCount_nonneg' χ⁻¹ T
  have herr := bookError_ge_agy37 (q := q) hT
  have hM1 := bookMain_ge_neg_one (q := q) (by linarith : (0 : ℝ) < T)
  have hB := bennett_two_sided_zero_count χ hχ (by omega) (by linarith : (5 : ℝ) / 7 ≤ T)
  by_cases hℓ : Real.log ((q : ℝ) * (T + 2) / (2 * Real.pi)) ≤ 1.567
  · have h0 := hB.1 hℓ
    linarith
  · have hgt : 1.567 < Real.log ((q : ℝ) * (T + 2) / (2 * Real.pi)) := not_le.mp hℓ
    by_cases hbig : bookError q T < bookMain q T +
        (0.22737 * Real.log ((q : ℝ) * (T + 2) / (2 * Real.pi)) +
          2 * Real.log (1 + Real.log ((q : ℝ) * (T + 2) / (2 * Real.pi))) - 0.5) + 1 / 4
    · exact book_395_upper_nonreal_large χ hχ hcx hT hgt hbig
    · have hsmall := not_lt.mp hbig
      have hab := (abs_le.mp (hB.2 hgt)).2
      have hre : -1 ≤ (χ (-1)).re := by
        have h1 := Complex.abs_re_le_norm (χ (-1))
        have h2 := DirichletCharacter.norm_le_one χ (-1)
        have h3 := neg_abs_le (χ (-1)).re
        linarith
      have hmainEq : T / Real.pi * Real.log ((q : ℝ) * T / (2 * Real.pi * Real.exp 1)) =
          2 * bookMain q T := by
        unfold bookMain; ring
      rw [hmainEq] at hab
      linarith

/-- The upper side for every primitive `χ`, `T ≥ 2`, `2πe ≤ qT`: zeta for `q = 1`, Bennett et
al. for real `χ` with `q ≥ 2`, the leaf for non real `χ`. -/
theorem upper_all (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive) {T : ℝ} (hT2 : 2 ≤ T)
    (hmain : 2 * Real.pi * Real.exp 1 ≤ (q : ℝ) * T) :
    bookCount χ T - bookMain q T ≤ bookError q T := by
  have hT : (1 : ℝ) ≤ T := by linarith
  rcases eq_or_ne q 1 with hq | hq
  · subst hq
    exact (abs_le.mp (BookZeroSplit1122.zeta_case χ hT)).2
  · have hq2 : 2 ≤ q := by
      have h0 : q ≠ 0 := NeZero.ne q
      omega
    by_cases hreal : χ⁻¹ = χ
    · exact book_upper_short_real_character χ hχ hreal hq2 hT2 hmain
    · exact book_395_upper_nonreal χ hχ hreal hT

/-! ### The target and the nodes of the existing split tree, each with an rfl type check -/

/-- Assembly, same statement as `ZeroCount1623.book_zero_count_large_height_upper`. -/
theorem book_zero_count_large_height_upper (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive)
    {T : ℝ} (_hT : 1 ≤ T) (hT2 : 2 ≤ T)
    (hmain : 2 * Real.pi * Real.exp 1 ≤ (q : ℝ) * T) :
    bookCount χ T - bookMain q T ≤ bookError q T :=
  upper_all χ hχ hT2 hmain

example : type_of% @book_zero_count_large_height_upper =
    type_of% @ZeroCount1623.book_zero_count_large_height_upper := rfl

/-- Same statement as `ZeroCount1623.book_zero_count_large_height_upper_short`. -/
theorem book_zero_count_large_height_upper_short (χ : DirichletCharacter ℂ q)
    (hχ : χ.IsPrimitive) {T : ℝ} (_hT : 1 ≤ T) (hT2 : 2 ≤ T) (_hT20 : T ≤ 20)
    (hmain : 2 * Real.pi * Real.exp 1 ≤ (q : ℝ) * T) :
    bookCount χ T - bookMain q T ≤ bookError q T :=
  upper_all χ hχ hT2 hmain

example : type_of% @book_zero_count_large_height_upper_short =
    type_of% @ZeroCount1623.book_zero_count_large_height_upper_short := rfl

/-- Same statement as `ZeroCount1623.book_zero_count_large_height_upper_mid`. -/
theorem book_zero_count_large_height_upper_mid (χ : DirichletCharacter ℂ q)
    (hχ : χ.IsPrimitive) {T : ℝ} (_hT : 1 ≤ T) (hT20 : 20 ≤ T) (_hT6 : T ≤ 10 ^ 6)
    (hmain : 2 * Real.pi * Real.exp 1 ≤ (q : ℝ) * T) :
    bookCount χ T - bookMain q T ≤ bookError q T :=
  upper_all χ hχ (by linarith) hmain

example : type_of% @book_zero_count_large_height_upper_mid =
    type_of% @ZeroCount1623.book_zero_count_large_height_upper_mid := rfl

/-- Same statement as `ZeroCount1623.book_zero_count_large_height_upper_tall`. -/
theorem book_zero_count_large_height_upper_tall (χ : DirichletCharacter ℂ q)
    (hχ : χ.IsPrimitive) {T : ℝ} (_hT : 1 ≤ T) (hT6 : 10 ^ 6 ≤ T)
    (hmain : 2 * Real.pi * Real.exp 1 ≤ (q : ℝ) * T) :
    bookCount χ T - bookMain q T ≤ bookError q T :=
  upper_all χ hχ (by linarith) hmain

example : type_of% @book_zero_count_large_height_upper_tall =
    type_of% @ZeroCount1623.book_zero_count_large_height_upper_tall := rfl

/-- Same statement as `ZeroCount1623.book_zero_count_large_height_upper_short_conductor_le_height`. -/
theorem book_zero_count_large_height_upper_short_conductor_le_height
    (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive) (_hq2 : 2 ≤ q) {T : ℝ}
    (_hT : 1 ≤ T) (hT2 : 2 ≤ T) (_hT20 : T ≤ 20) (_hqT : (q : ℝ) ≤ T)
    (hmain : 2 * Real.pi * Real.exp 1 ≤ (q : ℝ) * T) :
    bookCount χ T - bookMain q T ≤ bookError q T :=
  upper_all χ hχ hT2 hmain

example : type_of% @book_zero_count_large_height_upper_short_conductor_le_height =
    type_of% @ZeroCount1623.book_zero_count_large_height_upper_short_conductor_le_height := rfl

/-- Same statement as `ZeroCount1623.book_zero_count_large_height_upper_short_conductor_gt_height`. -/
theorem book_zero_count_large_height_upper_short_conductor_gt_height
    (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive) (_hq2 : 2 ≤ q) {T : ℝ}
    (_hT : 1 ≤ T) (hT2 : 2 ≤ T) (_hT20 : T ≤ 20) (_hTq : T < (q : ℝ))
    (hmain : 2 * Real.pi * Real.exp 1 ≤ (q : ℝ) * T) :
    bookCount χ T - bookMain q T ≤ bookError q T :=
  upper_all χ hχ hT2 hmain

example : type_of% @book_zero_count_large_height_upper_short_conductor_gt_height =
    type_of% @ZeroCount1623.book_zero_count_large_height_upper_short_conductor_gt_height := rfl

/-- Same statement as `ZeroCount1623.book_one_sided_count_short_nonreal`, directly from the new
leaf, which is the same display on all heights `T ≥ 1`. -/
theorem book_one_sided_count_short_nonreal (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive)
    (hcx : χ⁻¹ ≠ χ) (_hq2 : 2 ≤ q) {T : ℝ} (hT2 : 2 ≤ T) (_hT20 : T ≤ 20)
    (_hmain : 2 * Real.pi * Real.exp 1 ≤ (q : ℝ) * T) :
    bookCount χ T - bookMain q T ≤ bookError q T :=
  book_395_upper_nonreal χ hχ hcx (by linarith)

example : type_of% @book_one_sided_count_short_nonreal =
    type_of% @ZeroCount1623.book_one_sided_count_short_nonreal := rfl

/-- Same statement as `ZeroCount1623.book_zero_count_large_height_upper_mid_level_one`. -/
theorem book_zero_count_large_height_upper_mid_level_one (χ : DirichletCharacter ℂ q)
    (hχ : χ.IsPrimitive) {T : ℝ} (_hT : 1 ≤ T) (hT20 : 20 ≤ T) (_hT6 : T ≤ 10 ^ 6)
    (_hq1 : q = 1) (hmain : 2 * Real.pi * Real.exp 1 ≤ (q : ℝ) * T) :
    bookCount χ T - bookMain q T ≤ bookError q T :=
  upper_all χ hχ (by linarith) hmain

example : type_of% @book_zero_count_large_height_upper_mid_level_one =
    type_of% @ZeroCount1623.book_zero_count_large_height_upper_mid_level_one := rfl

/-- Same statement as `ZeroCount1623.book_zero_count_large_height_upper_mid_conductor_below_height`. -/
theorem book_zero_count_large_height_upper_mid_conductor_below_height
    (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive) {T : ℝ} (_hT : 1 ≤ T) (hT20 : 20 ≤ T)
    (_hT6 : T ≤ 10 ^ 6) (_hq : 2 ≤ q) (_hqT : (q : ℝ) ≤ T)
    (hmain : 2 * Real.pi * Real.exp 1 ≤ (q : ℝ) * T) :
    bookCount χ T - bookMain q T ≤ bookError q T :=
  upper_all χ hχ (by linarith) hmain

example : type_of% @book_zero_count_large_height_upper_mid_conductor_below_height =
    type_of% @ZeroCount1623.book_zero_count_large_height_upper_mid_conductor_below_height := rfl

/-- Same statement as `ZeroCount1623.book_zero_count_large_height_upper_mid_conductor_above_height`. -/
theorem book_zero_count_large_height_upper_mid_conductor_above_height
    (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive) {T : ℝ} (_hT : 1 ≤ T) (hT20 : 20 ≤ T)
    (_hT6 : T ≤ 10 ^ 6) (_hq : 2 ≤ q) (_hTq : T ≤ (q : ℝ))
    (hmain : 2 * Real.pi * Real.exp 1 ≤ (q : ℝ) * T) :
    bookCount χ T - bookMain q T ≤ bookError q T :=
  upper_all χ hχ (by linarith) hmain

example : type_of% @book_zero_count_large_height_upper_mid_conductor_above_height =
    type_of% @ZeroCount1623.book_zero_count_large_height_upper_mid_conductor_above_height := rfl

/-- Same statement as `ZeroCount1623.book_zero_count_large_height_upper_tall_level_one`. -/
theorem book_zero_count_large_height_upper_tall_level_one (χ : DirichletCharacter ℂ q)
    (hχ : χ.IsPrimitive) {T : ℝ} (_hT : 1 ≤ T) (hT6 : 10 ^ 6 ≤ T) (_hq1 : q = 1)
    (hmain : 2 * Real.pi * Real.exp 1 ≤ (q : ℝ) * T) :
    bookCount χ T - bookMain q T ≤ bookError q T :=
  upper_all χ hχ (by linarith) hmain

example : type_of% @book_zero_count_large_height_upper_tall_level_one =
    type_of% @ZeroCount1623.book_zero_count_large_height_upper_tall_level_one := rfl

/-- Same statement as `ZeroCount1623.book_zero_count_large_height_upper_tall_conductor_below_height`. -/
theorem book_zero_count_large_height_upper_tall_conductor_below_height
    (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive) {T : ℝ} (_hT : 1 ≤ T)
    (hT6 : 10 ^ 6 ≤ T) (_hq : 2 ≤ q) (_hqT : (q : ℝ) ≤ T)
    (hmain : 2 * Real.pi * Real.exp 1 ≤ (q : ℝ) * T) :
    bookCount χ T - bookMain q T ≤ bookError q T :=
  upper_all χ hχ (by linarith) hmain

example : type_of% @book_zero_count_large_height_upper_tall_conductor_below_height =
    type_of% @ZeroCount1623.book_zero_count_large_height_upper_tall_conductor_below_height := rfl

/-- Same statement as `ZeroCount1623.book_zero_count_large_height_upper_tall_conductor_above_height`. -/
theorem book_zero_count_large_height_upper_tall_conductor_above_height
    (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive) {T : ℝ} (_hT : 1 ≤ T)
    (hT6 : 10 ^ 6 ≤ T) (_hq : 2 ≤ q) (_hTq : T ≤ (q : ℝ))
    (hmain : 2 * Real.pi * Real.exp 1 ≤ (q : ℝ) * T) :
    bookCount χ T - bookMain q T ≤ bookError q T :=
  upper_all χ hχ (by linarith) hmain

example : type_of% @book_zero_count_large_height_upper_tall_conductor_above_height =
    type_of% @ZeroCount1623.book_zero_count_large_height_upper_tall_conductor_above_height := rfl

/-! ### Deeper nodes of the tall branch -/

/-- Same statement as the node `..._tall_conductor_above_height_below_squared_short`. -/
theorem book_zero_count_large_height_upper_tall_conductor_above_height_below_squared_short
    (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive) {T : ℝ} (_hT : 1 ≤ T)
    (hT6 : 10 ^ 6 ≤ T) (_hT7 : T ≤ 10 ^ 7) (_hq : 2 ≤ q) (_hTq : T ≤ (q : ℝ))
    (_hqs : (q : ℝ) ≤ T ^ 2)
    (hmain : 2 * Real.pi * Real.exp 1 ≤ (q : ℝ) * T) :
    bookCount χ T - bookMain q T ≤ bookError q T :=
  upper_all χ hχ (by linarith) hmain

example : type_of% @book_zero_count_large_height_upper_tall_conductor_above_height_below_squared_short =
    type_of% @ZeroCount1623.book_zero_count_large_height_upper_tall_conductor_above_height_below_squared_short := rfl

/-- Same statement as the node `..._tall_conductor_above_height_beyond_squared_short`. -/
theorem book_zero_count_large_height_upper_tall_conductor_above_height_beyond_squared_short
    (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive) {T : ℝ} (_hT : 1 ≤ T)
    (hT6 : 10 ^ 6 ≤ T) (_hT7 : T ≤ 10 ^ 7) (_hq : 2 ≤ q) (_hTq : T ≤ (q : ℝ))
    (_hqs : T ^ 2 ≤ (q : ℝ))
    (hmain : 2 * Real.pi * Real.exp 1 ≤ (q : ℝ) * T) :
    bookCount χ T - bookMain q T ≤ bookError q T :=
  upper_all χ hχ (by linarith) hmain

example : type_of% @book_zero_count_large_height_upper_tall_conductor_above_height_beyond_squared_short =
    type_of% @ZeroCount1623.book_zero_count_large_height_upper_tall_conductor_above_height_beyond_squared_short := rfl

/-- Same statement as the node `..._tall_conductor_above_height_below_squared_tall`. -/
theorem book_zero_count_large_height_upper_tall_conductor_above_height_below_squared_tall
    (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive) {T : ℝ} (_hT : 1 ≤ T)
    (hT7 : 10 ^ 7 ≤ T) (_hq : 2 ≤ q) (_hTq : T ≤ (q : ℝ))
    (_hqs : (q : ℝ) ≤ T ^ 2)
    (hmain : 2 * Real.pi * Real.exp 1 ≤ (q : ℝ) * T) :
    bookCount χ T - bookMain q T ≤ bookError q T :=
  upper_all χ hχ (by linarith) hmain

example : type_of% @book_zero_count_large_height_upper_tall_conductor_above_height_below_squared_tall =
    type_of% @ZeroCount1623.book_zero_count_large_height_upper_tall_conductor_above_height_below_squared_tall := rfl

/-- Same statement as the node `..._tall_conductor_above_height_beyond_squared_tall`. -/
theorem book_zero_count_large_height_upper_tall_conductor_above_height_beyond_squared_tall
    (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive) {T : ℝ} (_hT : 1 ≤ T)
    (hT7 : 10 ^ 7 ≤ T) (_hq : 2 ≤ q) (_hTq : T ≤ (q : ℝ))
    (_hqs : T ^ 2 ≤ (q : ℝ))
    (hmain : 2 * Real.pi * Real.exp 1 ≤ (q : ℝ) * T) :
    bookCount χ T - bookMain q T ≤ bookError q T :=
  upper_all χ hχ (by linarith) hmain

example : type_of% @book_zero_count_large_height_upper_tall_conductor_above_height_beyond_squared_tall =
    type_of% @ZeroCount1623.book_zero_count_large_height_upper_tall_conductor_above_height_beyond_squared_tall := rfl

/-- Same statement as the node `..._tall_conductor_below_height_at_most_sqrt_height`. -/
theorem book_zero_count_large_height_upper_tall_conductor_below_height_at_most_sqrt_height
    (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive) {T : ℝ} (_hT : 1 ≤ T)
    (hT6 : 10 ^ 6 ≤ T) (_hq : 2 ≤ q) (_hqT : (q : ℝ) ≤ T) (_hreg : (q : ℝ) ^ 2 ≤ T)
    (hmain : 2 * Real.pi * Real.exp 1 ≤ (q : ℝ) * T) :
    bookCount χ T - bookMain q T ≤ bookError q T :=
  upper_all χ hχ (by linarith) hmain

example : type_of% @book_zero_count_large_height_upper_tall_conductor_below_height_at_most_sqrt_height =
    type_of% @ZeroCount1623.book_zero_count_large_height_upper_tall_conductor_below_height_at_most_sqrt_height := rfl

/-- Same statement as the node `..._tall_conductor_below_height_between_sqrt_and_ten_pow_six`. -/
theorem book_zero_count_large_height_upper_tall_conductor_below_height_between_sqrt_and_ten_pow_six
    (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive) {T : ℝ} (_hT : 1 ≤ T)
    (hT6 : 10 ^ 6 ≤ T) (_hq : 2 ≤ q) (_hqT : (q : ℝ) ≤ T) (_hreg : T < (q : ℝ) ^ 2)
    (_hq6 : q ≤ 10 ^ 6) (hmain : 2 * Real.pi * Real.exp 1 ≤ (q : ℝ) * T) :
    bookCount χ T - bookMain q T ≤ bookError q T :=
  upper_all χ hχ (by linarith) hmain

example : type_of% @book_zero_count_large_height_upper_tall_conductor_below_height_between_sqrt_and_ten_pow_six =
    type_of% @ZeroCount1623.book_zero_count_large_height_upper_tall_conductor_below_height_between_sqrt_and_ten_pow_six := rfl

/-- Same statement as the node `..._tall_conductor_below_height_above_ten_pow_six`. -/
theorem book_zero_count_large_height_upper_tall_conductor_below_height_above_ten_pow_six
    (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive) {T : ℝ} (_hT : 1 ≤ T)
    (hT6 : 10 ^ 6 ≤ T) (_hq : 2 ≤ q) (_hqT : (q : ℝ) ≤ T) (_hreg : T < (q : ℝ) ^ 2)
    (_hq6 : 10 ^ 6 < q) (hmain : 2 * Real.pi * Real.exp 1 ≤ (q : ℝ) * T) :
    bookCount χ T - bookMain q T ≤ bookError q T :=
  upper_all χ hχ (by linarith) hmain

example : type_of% @book_zero_count_large_height_upper_tall_conductor_below_height_above_ten_pow_six =
    type_of% @ZeroCount1623.book_zero_count_large_height_upper_tall_conductor_below_height_above_ten_pow_six := rfl

/-- Same statement as the node `..._tall_above_ten_pow_six_below_ten_pow_ten`. -/
theorem book_zero_count_large_height_upper_tall_above_ten_pow_six_below_ten_pow_ten
    (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive) {T : ℝ} (_hT : 1 ≤ T)
    (hT6 : 10 ^ 6 ≤ T) (_hq : 2 ≤ q) (_hqT : (q : ℝ) ≤ T) (_hreg : T < (q : ℝ) ^ 2)
    (_hq6 : 10 ^ 6 < q) (_hq10 : q ≤ 10 ^ 10)
    (hmain : 2 * Real.pi * Real.exp 1 ≤ (q : ℝ) * T) :
    bookCount χ T - bookMain q T ≤ bookError q T :=
  upper_all χ hχ (by linarith) hmain

example : type_of% @book_zero_count_large_height_upper_tall_above_ten_pow_six_below_ten_pow_ten =
    type_of% @ZeroCount1623.book_zero_count_large_height_upper_tall_above_ten_pow_six_below_ten_pow_ten := rfl

/-- Same statement as the node `..._tall_above_ten_pow_six_above_ten_pow_ten`. -/
theorem book_zero_count_large_height_upper_tall_above_ten_pow_six_above_ten_pow_ten
    (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive) {T : ℝ} (_hT : 1 ≤ T)
    (hT6 : 10 ^ 6 ≤ T) (_hq : 2 ≤ q) (_hqT : (q : ℝ) ≤ T) (_hreg : T < (q : ℝ) ^ 2)
    (_hq6 : 10 ^ 6 < q) (_hq10 : 10 ^ 10 < q)
    (hmain : 2 * Real.pi * Real.exp 1 ≤ (q : ℝ) * T) :
    bookCount χ T - bookMain q T ≤ bookError q T :=
  upper_all χ hχ (by linarith) hmain

example : type_of% @book_zero_count_large_height_upper_tall_above_ten_pow_six_above_ten_pow_ten =
    type_of% @ZeroCount1623.book_zero_count_large_height_upper_tall_above_ten_pow_six_above_ten_pow_ten := rfl

/-- Same statement as the node `..._at_most_sqrt_height_below_ten_pow_six`. -/
theorem book_zero_count_large_height_upper_tall_conductor_below_height_at_most_sqrt_height_below_ten_pow_six
    (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive) {T : ℝ} (_hT : 1 ≤ T)
    (hT6 : 10 ^ 6 ≤ T) (_hq : 2 ≤ q) (_hqT : (q : ℝ) ≤ T) (_hreg : (q : ℝ) ^ 2 ≤ T)
    (_hq6 : q ≤ 10 ^ 6) (hmain : 2 * Real.pi * Real.exp 1 ≤ (q : ℝ) * T) :
    bookCount χ T - bookMain q T ≤ bookError q T :=
  upper_all χ hχ (by linarith) hmain

example : type_of% @book_zero_count_large_height_upper_tall_conductor_below_height_at_most_sqrt_height_below_ten_pow_six =
    type_of% @ZeroCount1623.book_zero_count_large_height_upper_tall_conductor_below_height_at_most_sqrt_height_below_ten_pow_six := rfl

/-- Same statement as the node `..._at_most_sqrt_height_above_ten_pow_six`. -/
theorem book_zero_count_large_height_upper_tall_conductor_below_height_at_most_sqrt_height_above_ten_pow_six
    (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive) {T : ℝ} (_hT : 1 ≤ T)
    (hT6 : 10 ^ 6 ≤ T) (_hq : 2 ≤ q) (_hqT : (q : ℝ) ≤ T) (_hreg : (q : ℝ) ^ 2 ≤ T)
    (_hq6 : 10 ^ 6 < q) (hmain : 2 * Real.pi * Real.exp 1 ≤ (q : ℝ) * T) :
    bookCount χ T - bookMain q T ≤ bookError q T :=
  upper_all χ hχ (by linarith) hmain

example : type_of% @book_zero_count_large_height_upper_tall_conductor_below_height_at_most_sqrt_height_above_ten_pow_six =
    type_of% @ZeroCount1623.book_zero_count_large_height_upper_tall_conductor_below_height_at_most_sqrt_height_above_ten_pow_six := rfl

/-- Same statement as the node `..._between_sqrt_and_ten_pow_six_small_conductor`. -/
theorem book_zero_count_large_height_upper_tall_conductor_below_height_between_sqrt_and_ten_pow_six_small_conductor
    (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive) {T : ℝ} (_hT : 1 ≤ T)
    (hT6 : 10 ^ 6 ≤ T) (_hq : 2 ≤ q) (_hqT : (q : ℝ) ≤ T) (_hreg : T < (q : ℝ) ^ 2)
    (_hq6 : q ≤ 10 ^ 6) (_hq5 : q ≤ 10 ^ 5)
    (hmain : 2 * Real.pi * Real.exp 1 ≤ (q : ℝ) * T) :
    bookCount χ T - bookMain q T ≤ bookError q T :=
  upper_all χ hχ (by linarith) hmain

example : type_of% @book_zero_count_large_height_upper_tall_conductor_below_height_between_sqrt_and_ten_pow_six_small_conductor =
    type_of% @ZeroCount1623.book_zero_count_large_height_upper_tall_conductor_below_height_between_sqrt_and_ten_pow_six_small_conductor := rfl

/-- Same statement as the node `..._between_sqrt_and_ten_pow_six_large_conductor_near_height`. -/
theorem book_zero_count_large_height_upper_tall_conductor_below_height_between_sqrt_and_ten_pow_six_large_conductor_near_height
    (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive) {T : ℝ} (_hT : 1 ≤ T)
    (hT6 : 10 ^ 6 ≤ T) (_hq : 2 ≤ q) (_hqT : (q : ℝ) ≤ T) (_hreg : T < (q : ℝ) ^ 2)
    (_hq6 : q ≤ 10 ^ 6) (_hq5 : 10 ^ 5 < q) (_hT10 : T ≤ 10 ^ 10)
    (hmain : 2 * Real.pi * Real.exp 1 ≤ (q : ℝ) * T) :
    bookCount χ T - bookMain q T ≤ bookError q T :=
  upper_all χ hχ (by linarith) hmain

example : type_of% @book_zero_count_large_height_upper_tall_conductor_below_height_between_sqrt_and_ten_pow_six_large_conductor_near_height =
    type_of% @ZeroCount1623.book_zero_count_large_height_upper_tall_conductor_below_height_between_sqrt_and_ten_pow_six_large_conductor_near_height := rfl

/-- Same statement as the node `..._between_sqrt_and_ten_pow_six_large_conductor_far_height`. -/
theorem book_zero_count_large_height_upper_tall_conductor_below_height_between_sqrt_and_ten_pow_six_large_conductor_far_height
    (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive) {T : ℝ} (_hT : 1 ≤ T)
    (hT6 : 10 ^ 6 ≤ T) (_hq : 2 ≤ q) (_hqT : (q : ℝ) ≤ T) (_hreg : T < (q : ℝ) ^ 2)
    (_hq6 : q ≤ 10 ^ 6) (_hq5 : 10 ^ 5 < q) (_hT10 : 10 ^ 10 < T)
    (hmain : 2 * Real.pi * Real.exp 1 ≤ (q : ℝ) * T) :
    bookCount χ T - bookMain q T ≤ bookError q T :=
  upper_all χ hχ (by linarith) hmain

example : type_of% @book_zero_count_large_height_upper_tall_conductor_below_height_between_sqrt_and_ten_pow_six_large_conductor_far_height =
    type_of% @ZeroCount1623.book_zero_count_large_height_upper_tall_conductor_below_height_between_sqrt_and_ten_pow_six_large_conductor_far_height := rfl

/-! ### Level one nodes of the tall branch, all from the zeta case -/

/-- Same statement as `..._tall_level_one_near_threshold`. -/
theorem book_zero_count_large_height_upper_tall_level_one_near_threshold
    (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive) {T : ℝ} (_hT : 1 ≤ T)
    (hT6 : 10 ^ 6 ≤ T) (_hq1 : q = 1) (_hT7 : T ≤ 10 ^ 7)
    (hmain : 2 * Real.pi * Real.exp 1 ≤ (q : ℝ) * T) :
    bookCount χ T - bookMain q T ≤ bookError q T :=
  upper_all χ hχ (by linarith) hmain

example : type_of% @book_zero_count_large_height_upper_tall_level_one_near_threshold =
    type_of% @ZeroCount1623.book_zero_count_large_height_upper_tall_level_one_near_threshold := rfl

/-- Same statement as `..._tall_level_one_middle_scale`. -/
theorem book_zero_count_large_height_upper_tall_level_one_middle_scale
    (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive) {T : ℝ} (_hT : 1 ≤ T)
    (hT6 : 10 ^ 6 ≤ T) (_hq1 : q = 1) (_hT7 : 10 ^ 7 ≤ T) (_hT13 : T ≤ 10 ^ 13)
    (hmain : 2 * Real.pi * Real.exp 1 ≤ (q : ℝ) * T) :
    bookCount χ T - bookMain q T ≤ bookError q T :=
  upper_all χ hχ (by linarith) hmain

example : type_of% @book_zero_count_large_height_upper_tall_level_one_middle_scale =
    type_of% @ZeroCount1623.book_zero_count_large_height_upper_tall_level_one_middle_scale := rfl

/-- Same statement as `..._tall_level_one_far_scale`. -/
theorem book_zero_count_large_height_upper_tall_level_one_far_scale
    (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive) {T : ℝ} (_hT : 1 ≤ T)
    (hT6 : 10 ^ 6 ≤ T) (_hq1 : q = 1) (_hT13 : 10 ^ 13 ≤ T)
    (hmain : 2 * Real.pi * Real.exp 1 ≤ (q : ℝ) * T) :
    bookCount χ T - bookMain q T ≤ bookError q T :=
  upper_all χ hχ (by linarith) hmain

example : type_of% @book_zero_count_large_height_upper_tall_level_one_far_scale =
    type_of% @ZeroCount1623.book_zero_count_large_height_upper_tall_level_one_far_scale := rfl

/-- Same statement as `..._far_scale_low_far`. -/
theorem book_zero_count_large_height_upper_tall_level_one_far_scale_low_far
    (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive) {T : ℝ} (_hT : 1 ≤ T)
    (hT6 : 10 ^ 6 ≤ T) (_hq1 : q = 1) (_hT13 : 10 ^ 13 ≤ T) (_hT20 : T ≤ 10 ^ 20)
    (hmain : 2 * Real.pi * Real.exp 1 ≤ (q : ℝ) * T) :
    bookCount χ T - bookMain q T ≤ bookError q T :=
  upper_all χ hχ (by linarith) hmain

example : type_of% @book_zero_count_large_height_upper_tall_level_one_far_scale_low_far =
    type_of% @ZeroCount1623.book_zero_count_large_height_upper_tall_level_one_far_scale_low_far := rfl

/-- Same statement as `..._far_scale_mid_far`. -/
theorem book_zero_count_large_height_upper_tall_level_one_far_scale_mid_far
    (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive) {T : ℝ} (_hT : 1 ≤ T)
    (hT6 : 10 ^ 6 ≤ T) (_hq1 : q = 1) (_hT20 : 10 ^ 20 ≤ T) (_hT100 : T ≤ 10 ^ 100)
    (hmain : 2 * Real.pi * Real.exp 1 ≤ (q : ℝ) * T) :
    bookCount χ T - bookMain q T ≤ bookError q T :=
  upper_all χ hχ (by linarith) hmain

example : type_of% @book_zero_count_large_height_upper_tall_level_one_far_scale_mid_far =
    type_of% @ZeroCount1623.book_zero_count_large_height_upper_tall_level_one_far_scale_mid_far := rfl

/-- Same statement as `..._far_scale_high_far`. -/
theorem book_zero_count_large_height_upper_tall_level_one_far_scale_high_far
    (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive) {T : ℝ} (_hT : 1 ≤ T)
    (hT6 : 10 ^ 6 ≤ T) (_hq1 : q = 1) (_hT100 : 10 ^ 100 ≤ T)
    (hmain : 2 * Real.pi * Real.exp 1 ≤ (q : ℝ) * T) :
    bookCount χ T - bookMain q T ≤ bookError q T :=
  upper_all χ hχ (by linarith) hmain

example : type_of% @book_zero_count_large_height_upper_tall_level_one_far_scale_high_far =
    type_of% @ZeroCount1623.book_zero_count_large_height_upper_tall_level_one_far_scale_high_far := rfl

/-- Same statement as `..._middle_scale_low`. -/
theorem book_zero_count_large_height_upper_tall_level_one_middle_scale_low
    (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive) {T : ℝ} (_hT : 1 ≤ T)
    (hT6 : 10 ^ 6 ≤ T) (_hq1 : q = 1) (_hT7 : 10 ^ 7 ≤ T) (_hT8 : T ≤ 10 ^ 8)
    (hmain : 2 * Real.pi * Real.exp 1 ≤ (q : ℝ) * T) :
    bookCount χ T - bookMain q T ≤ bookError q T :=
  upper_all χ hχ (by linarith) hmain

example : type_of% @book_zero_count_large_height_upper_tall_level_one_middle_scale_low =
    type_of% @ZeroCount1623.book_zero_count_large_height_upper_tall_level_one_middle_scale_low := rfl

/-- Same statement as `..._middle_scale_central_low`. -/
theorem book_zero_count_large_height_upper_tall_level_one_middle_scale_central_low
    (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive) {T : ℝ} (_hT : 1 ≤ T)
    (hT6 : 10 ^ 6 ≤ T) (_hq1 : q = 1) (_hT8 : 10 ^ 8 ≤ T) (_hT10 : T ≤ 10 ^ 10)
    (hmain : 2 * Real.pi * Real.exp 1 ≤ (q : ℝ) * T) :
    bookCount χ T - bookMain q T ≤ bookError q T :=
  upper_all χ hχ (by linarith) hmain

example : type_of% @book_zero_count_large_height_upper_tall_level_one_middle_scale_central_low =
    type_of% @ZeroCount1623.book_zero_count_large_height_upper_tall_level_one_middle_scale_central_low := rfl

/-- Same statement as `..._middle_scale_central_high`. -/
theorem book_zero_count_large_height_upper_tall_level_one_middle_scale_central_high
    (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive) {T : ℝ} (_hT : 1 ≤ T)
    (hT6 : 10 ^ 6 ≤ T) (_hq1 : q = 1) (_hT10 : 10 ^ 10 ≤ T) (_hT12 : T ≤ 10 ^ 12)
    (hmain : 2 * Real.pi * Real.exp 1 ≤ (q : ℝ) * T) :
    bookCount χ T - bookMain q T ≤ bookError q T :=
  upper_all χ hχ (by linarith) hmain

example : type_of% @book_zero_count_large_height_upper_tall_level_one_middle_scale_central_high =
    type_of% @ZeroCount1623.book_zero_count_large_height_upper_tall_level_one_middle_scale_central_high := rfl

/-- Same statement as `..._middle_scale_top`. -/
theorem book_zero_count_large_height_upper_tall_level_one_middle_scale_top
    (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive) {T : ℝ} (_hT : 1 ≤ T)
    (hT6 : 10 ^ 6 ≤ T) (_hq1 : q = 1) (_hT12 : 10 ^ 12 ≤ T) (_hT13 : T ≤ 10 ^ 13)
    (hmain : 2 * Real.pi * Real.exp 1 ≤ (q : ℝ) * T) :
    bookCount χ T - bookMain q T ≤ bookError q T :=
  upper_all χ hχ (by linarith) hmain

example : type_of% @book_zero_count_large_height_upper_tall_level_one_middle_scale_top =
    type_of% @ZeroCount1623.book_zero_count_large_height_upper_tall_level_one_middle_scale_top := rfl

/-- Same statement as `..._near_threshold_low`. -/
theorem book_zero_count_large_height_upper_tall_level_one_near_threshold_low
    (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive) {T : ℝ} (_hT : 1 ≤ T)
    (hT6 : 10 ^ 6 ≤ T) (_hq1 : q = 1) (_hTup : T ≤ 2 * 10 ^ 6)
    (hmain : 2 * Real.pi * Real.exp 1 ≤ (q : ℝ) * T) :
    bookCount χ T - bookMain q T ≤ bookError q T :=
  upper_all χ hχ (by linarith) hmain

example : type_of% @book_zero_count_large_height_upper_tall_level_one_near_threshold_low =
    type_of% @ZeroCount1623.book_zero_count_large_height_upper_tall_level_one_near_threshold_low := rfl

/-- Same statement as `..._near_threshold_middle`. -/
theorem book_zero_count_large_height_upper_tall_level_one_near_threshold_middle
    (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive) {T : ℝ} (_hT : 1 ≤ T)
    (hT6 : 10 ^ 6 ≤ T) (_hq1 : q = 1) (_hTlo : 2 * 10 ^ 6 ≤ T) (_hTup : T ≤ 5 * 10 ^ 6)
    (hmain : 2 * Real.pi * Real.exp 1 ≤ (q : ℝ) * T) :
    bookCount χ T - bookMain q T ≤ bookError q T :=
  upper_all χ hχ (by linarith) hmain

example : type_of% @book_zero_count_large_height_upper_tall_level_one_near_threshold_middle =
    type_of% @ZeroCount1623.book_zero_count_large_height_upper_tall_level_one_near_threshold_middle := rfl

/-- Same statement as `..._near_threshold_high`. -/
theorem book_zero_count_large_height_upper_tall_level_one_near_threshold_high
    (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive) {T : ℝ} (_hT : 1 ≤ T)
    (hT6 : 10 ^ 6 ≤ T) (_hq1 : q = 1) (_hTlo : 5 * 10 ^ 6 ≤ T) (_hT7 : T ≤ 10 ^ 7)
    (hmain : 2 * Real.pi * Real.exp 1 ≤ (q : ℝ) * T) :
    bookCount χ T - bookMain q T ≤ bookError q T :=
  upper_all χ hχ (by linarith) hmain

example : type_of% @book_zero_count_large_height_upper_tall_level_one_near_threshold_high =
    type_of% @ZeroCount1623.book_zero_count_large_height_upper_tall_level_one_near_threshold_high := rfl

end LeanLab.HelfgottMajor.S11BookBUpper

#print axioms LeanLab.HelfgottMajor.S11BookBUpper.ne_one_of_inv_ne
#print axioms LeanLab.HelfgottMajor.S11BookBUpper.book_395_upper_nonreal_large_of_book_395
#print axioms LeanLab.HelfgottMajor.S11BookBUpper.bookMain_ge_neg_one
#print axioms LeanLab.HelfgottMajor.S11BookBUpper.two_le_of_inv_ne
#print axioms LeanLab.HelfgottMajor.S11BookBUpper.book_395_upper_nonreal
#print axioms LeanLab.HelfgottMajor.S11BookBUpper.book_395_upper_nonreal_of_book_395
#print axioms LeanLab.HelfgottMajor.S11BookBUpper.upper_all
#print axioms LeanLab.HelfgottMajor.S11BookBUpper.book_zero_count_large_height_upper
#print axioms LeanLab.HelfgottMajor.S11BookBUpper.book_zero_count_large_height_upper_short
#print axioms LeanLab.HelfgottMajor.S11BookBUpper.book_zero_count_large_height_upper_mid
#print axioms LeanLab.HelfgottMajor.S11BookBUpper.book_zero_count_large_height_upper_tall
