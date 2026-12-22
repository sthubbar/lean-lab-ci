import LeanLab.HelfgottMajor.S16Book362Wired
import LeanLab.HelfgottMajor.S11BookBUpper

/-!
# S16BookUpperWired: the upper side of `book_zero_count` on its remaining walls

FABLE RESET BURST fable-20261129, session S16, step book-upper-wired-p7. Wiring only: no new
mathematics, no new sorry, no new definition.

Source: Helfgott, The ternary Goldbach problem, book display 3.95, Part I section 3.7.3.3 page 86,
as used on pages 431 and 432 of Part IV in the proof of Lemma 16.9; for the trivial character
displays 3.62 and 3.63 of page 73.

`S11BookBUpper.book_zero_count_large_height_upper` proves the upper side
`bookCount χ T - bookMain q T ≤ bookError q T` on `2 ≤ T`, `2πe ≤ q T` from five leaves, two of
them the HARD leaves `BookZeroSplit1122.zeta_362_363_first` and `zeta_362_363_second`, book
display 3.62 combined with each line of display 3.63. Display 3.62 is now PROVED with no open
input, `S16Book362Wired.book_362_weak_wired`, so those two leaves are replaced here by the bounds
on S of T alone. As session S1 did in `SPLIT_S1_theta_limit_wired`, the proofs are repeated word
for word with the proved twins in place of the LEAFs:
* `zeta_case_wired`, the proof of `BookZeroSplit1122.zeta_case`, the trivial character;
* `upper_all_wired`, the proof of `S11BookBUpper.upper_all`;
* `book_zero_count_large_height_upper_wired`, the statement of
  `ZeroCount1623.book_zero_count_large_height_upper`, rfl type check.

By the Lean closure check recorded in build/CLOUD-S16-book-upper-wired-p7.log the last one rests
on exactly these declarations with a sorry:
* `BookZeroSplit1122.zeta_first_zero`, MEDIUM, the first zero of zeta;
* `BookZeroS1127.tru12_S`, CITED, Trudgian 2012 Theorem 1, see the QUESTION tru12-a;
* `BookZeroS1127.bw_S_low` and `BookZeroS1127.bw_S_high`, CITED, Bellotti and Wong;
* `ZeroCount1623.bennett_two_sided_zero_count`, CITED, Bennett, Martin, O'Bryant, Rechnitzer;
* `S11BookBUpper.book_395_upper_nonreal_large`, CITED, the one sided count for non real
  characters, footnote 5 of the book.
Every one of them is a bound from the literature or a finite verification; nothing of the
argument principle or of Stirling's formula is left open on the upper side.

AI wrote this Lean code. Binary Goldbach is open.
-/

namespace LeanLab.HelfgottMajor.S16BookUpperWired
open LeanLab.HelfgottMajor.ZeroCount1623 LeanLab.HelfgottMajor.BookZeroSplit1122

variable {q : ℕ} [NeZero q]

/-- Same statement and proof as `BookZeroSplit1122.zeta_case`, the trivial character case of book
display 3.95, with `S16Book362Wired.zeta_362_363_first_of_tru12` and `zeta_362_363_second_of_bw`
in place of the two LEAFs built on display 3.62. CONDITIONAL ON `zeta_first_zero`, `tru12_S`,
`bw_S_low` and `bw_S_high`. -/
theorem zeta_case_wired (χ : DirichletCharacter ℂ 1) {T : ℝ} (hT : 1 ≤ T) :
    |bookCount χ T - bookMain 1 T| ≤ bookError 1 T := by
  have hpi := Real.pi_gt_three
  have he := Real.exp_one_gt_d9
  have hErr : bookError 1 T = 0.15 * Real.log T + 3.389 := by
    simp only [bookError, Nat.cast_one, one_mul]
  rw [hErr]
  rcases le_or_gt T 14.13 with hlo | hhi
  · -- No zero below 14.13, and the main term is in [-1, 0].
    have hN : bookCount χ T = 0 := by
      unfold bookCount
      refine Finset.sum_eq_zero fun ρ hρ => ?_
      rw [Finset.mem_filter, Set.Finite.mem_toFinset] at hρ
      simp only [stripZeros, Set.mem_ofPred_eq] at hρ
      obtain ⟨⟨hz, hre0, hre1, him⟩, _⟩ := hρ
      rw [DirichletCharacter.LFunction_modOne_eq] at hz
      have := zeta_first_zero hz hre0 hre1
      exfalso; linarith
    have hb : T ≤ 2 * Real.pi * Real.exp 1 := by nlinarith
    obtain ⟨m1, m2⟩ := bookMain_one_band hT hb
    have hL := Real.log_nonneg hT
    rw [hN, abs_le]
    constructor <;> linarith
  · have hT14 : (14.13 : ℝ) ≤ T := hhi.le
    have hTpos : 0 < T := by linarith
    have t1 : 5 / (48 * Real.pi * T) ≤ 0.00246 := by
      rw [div_le_iff₀ (by positivity)]
      nlinarith
    have t2 : 0.068 / T ^ 3 ≤ 0.00004 := by
      rw [div_le_iff₀ (by positivity)]
      have : (14.13 : ℝ) ^ 3 ≤ T ^ 3 := pow_le_pow_left₀ (by norm_num) hT14 3
      nlinarith
    have t1' : 0 ≤ 5 / (48 * Real.pi * T) := by positivity
    have t2' : 0 ≤ 0.068 / T ^ 3 := by positivity
    have hL0 : 0 ≤ Real.log T := Real.log_nonneg hT
    rcases le_or_gt (Real.log T) 25.5 with hs | hl
    · obtain ⟨a1, a2⟩ := abs_le.mp (S16Book362Wired.zeta_362_363_first_of_tru12 χ hT14)
      rw [abs_le]
      constructor <;> linarith
    · obtain ⟨a1, a2⟩ := abs_le.mp (S16Book362Wired.zeta_362_363_second_of_bw χ hT14)
      have hLpos : 0 < Real.log T := by linarith
      have hdiv := Real.log_le_sub_one_of_pos (x := Real.log T / 25.5) (by positivity)
      rw [Real.log_div hLpos.ne' (by norm_num)] at hdiv
      have h255 := log_25_5_le
      have h' : Real.log T / 25.5 = Real.log T * (2 / 51) := by
        rw [div_eq_mul_inv]; norm_num
      rw [h'] at hdiv
      have hlogL : Real.log (Real.log T) ≤ 2.25 + Real.log T * (2 / 51) := by linarith
      have hlogL0 : 0 ≤ Real.log (Real.log T) := Real.log_nonneg (by linarith)
      rw [abs_le]
      constructor <;> linarith

example : type_of% @zeta_case_wired =
    type_of% @LeanLab.HelfgottMajor.BookZeroSplit1122.zeta_case := rfl

/-- Same statement and proof as `S11BookBUpper.upper_all`, with `zeta_case_wired` in place of
`BookZeroSplit1122.zeta_case`: the upper side for every primitive `χ`, `T ≥ 2`, `2πe ≤ qT`. -/
theorem upper_all_wired (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive) {T : ℝ} (hT2 : 2 ≤ T)
    (hmain : 2 * Real.pi * Real.exp 1 ≤ (q : ℝ) * T) :
    bookCount χ T - bookMain q T ≤ bookError q T := by
  have hT : (1 : ℝ) ≤ T := by linarith
  rcases eq_or_ne q 1 with hq | hq
  · subst hq
    exact (abs_le.mp (zeta_case_wired χ hT)).2
  · have hq2 : 2 ≤ q := by
      have h0 : q ≠ 0 := NeZero.ne q
      omega
    by_cases hreal : χ⁻¹ = χ
    · exact book_upper_short_real_character χ hχ hreal hq2 hT2 hmain
    · exact S11BookBUpper.book_395_upper_nonreal χ hχ hreal hT

/-- Same statement as `ZeroCount1623.book_zero_count_large_height_upper`, on the six remaining
walls listed in the module doc. -/
theorem book_zero_count_large_height_upper_wired (χ : DirichletCharacter ℂ q)
    (hχ : χ.IsPrimitive) {T : ℝ} (_hT : 1 ≤ T) (hT2 : 2 ≤ T)
    (hmain : 2 * Real.pi * Real.exp 1 ≤ (q : ℝ) * T) :
    bookCount χ T - bookMain q T ≤ bookError q T :=
  upper_all_wired χ hχ hT2 hmain

example : type_of% @book_zero_count_large_height_upper_wired =
    type_of% @ZeroCount1623.book_zero_count_large_height_upper := rfl

end LeanLab.HelfgottMajor.S16BookUpperWired

#print axioms LeanLab.HelfgottMajor.S16BookUpperWired.zeta_case_wired
#print axioms LeanLab.HelfgottMajor.S16BookUpperWired.upper_all_wired
#print axioms LeanLab.HelfgottMajor.S16BookUpperWired.book_zero_count_large_height_upper_wired
