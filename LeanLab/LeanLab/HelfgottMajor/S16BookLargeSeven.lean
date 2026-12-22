import LeanLab.HelfgottMajor.S16BookLowerWired
import LeanLab.HelfgottMajor.S16BmorFromThm11

/-!
# S16BookLargeSeven: the large height range of `book_zero_count` on seven walls

FABLE RESET BURST fable-20261129, session S16, step book-large-seven-p9. Wiring only: no new
mathematics, no new sorry, no new definition.

Source: Helfgott, The ternary Goldbach problem, book display 3.95, Part I section 3.7.3.3 page 86,
as used on pages 431 and 432 of Part IV; Bennett, Martin, O'Bryant and Rechnitzer, Math. Comp. 90
2021, Theorem 1.1 and Corollary 1.2.

Step book-large-wired-p8 left eight walls, two of them from the paper of Bennett et al. Step
bmor-from-thm11 proves its Corollary 1.2, the LEAF `BookZeroHonest1123.bmor_two_sided`, from its
Theorem 1.1, the LEAF `ZeroCount1623.bennett_two_sided_zero_count`. This file repeats, word for
word with the proved twins, the proofs that call `bmor_two_sided` on the way to the lower side:
* `pair_bmor_wired` and `real_case_wired`, the proofs of `BookZeroHonest1123.pair_bmor` and
  `real_case`;
* the short assemblies of `S16BookLowerReal` and `S16BookLowerWired`.
`book_zero_count_large_height_seven` is book display 3.95 two sided for `T ≥ 2`, `2πe ≤ qT`. By
the Lean closure check recorded in build/CLOUD-S16-book-large-seven-p9.log it rests on exactly
seven declarations with a sorry: `BookZeroSplit1122.zeta_first_zero`; `BookZeroS1127.tru12_S`,
`bw_S_low`, `bw_S_high`; `ZeroCount1623.bennett_two_sided_zero_count`;
`S11BookBUpper.book_395_upper_nonreal_large`;
`S16BookLowerReal.book_395_nonreal_lower_above_error`.

AI wrote this Lean code. Binary Goldbach is open.
-/

namespace LeanLab.HelfgottMajor.S16BookLargeSeven
open LeanLab.HelfgottMajor.ZeroCount1623 LeanLab.HelfgottMajor.BookZeroSplit1122
open LeanLab.HelfgottMajor.BookZeroHonest1123
open Complex Set Filter Topology
open scoped ComplexConjugate

variable {q : ℕ} [NeZero q]

/-- Same statement and proof as `BookZeroHonest1123.pair_bmor`, with
`S16BmorFromThm11.bmor_two_sided_of_thm11` in place of the LEAF `bmor_two_sided`. -/
theorem pair_bmor_wired (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive) (hq : 1 < q) {T : ℝ}
    (hT : 1 ≤ T) :
    |bookCount χ T + bookCount χ⁻¹ T - 2 * bookMain q T| ≤
      0.298 * Real.log ((q : ℝ) * T) + 4.358 := by
  have hT0 : 0 < T := by linarith
  have hq0 : (q : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne q
  rw [pair_weight_sum χ hT0, two_bookMain]
  set F := (stripZeros_finite χ T).toFinset with hF
  set S := ∑ ρ ∈ F, (if |ρ.im| = T then (1 / 2 : ℝ) else 1) * (mult χ ρ : ℝ) with hS
  set N := ∑ ρ ∈ F, (mult χ ρ : ℝ) with hN
  set M := ∑ ρ ∈ F.filter (fun ρ => |ρ.im| < T), (mult χ ρ : ℝ) with hM
  have hSN : S ≤ N := by
    apply Finset.sum_le_sum
    intro ρ _
    have hm : (0 : ℝ) ≤ mult χ ρ := Nat.cast_nonneg _
    split_ifs <;> linarith
  have hMS : M ≤ S := by
    rw [hM, Finset.sum_filter]
    apply Finset.sum_le_sum
    intro ρ _
    have hm : (0 : ℝ) ≤ mult χ ρ := Nat.cast_nonneg _
    split_ifs with h1 h2
    · linarith
    · linarith
    · linarith
    · linarith
  have hup := (abs_le.mp (S16BmorFromThm11.bmor_two_sided_of_thm11 χ hχ hq (by linarith : (5 / 7 : ℝ) ≤ T))).2
  obtain ⟨ε, hε, hgap⟩ := left_gap χ T
  set g : ℝ → ℝ := fun t ↦ t / Real.pi * Real.log ((q : ℝ) * t / (2 * Real.pi * Real.exp 1)) -
    (0.298 * Real.log ((q : ℝ) * t) + 4.358) with hg
  have hev : ∀ᶠ t in 𝓝[<] T, g t ≤ M := by
    have hlt : max (T - ε) (5 / 7) < T := max_lt (by linarith) (by linarith)
    filter_upwards [Ioo_mem_nhdsLT hlt] with t ht
    have h57 : (5 / 7 : ℝ) ≤ t := (lt_of_le_of_lt (le_max_right _ _) ht.1).le
    have hTe : T - ε < t := lt_of_le_of_lt (le_max_left _ _) ht.1
    have he := hgap t hTe ht.2
    have hb := (abs_le.mp (S16BmorFromThm11.bmor_two_sided_of_thm11 χ hχ hq h57)).1
    rw [he] at hb
    simp only [hg]
    linarith
  have hcont : ContinuousAt g T :=
    (continuousAt_main2 hq0 hT0).sub
      ((continuousAt_const.mul (continuousAt_logqT hq0 hT0)).add continuousAt_const)
  have hlim : Tendsto g (𝓝[<] T) (𝓝 (g T)) := hcont.tendsto.mono_left nhdsWithin_le_nhds
  have hlow : g T ≤ M := le_of_tendsto hlim hev
  simp only [hg] at hlow
  rw [abs_le]
  constructor <;> linarith

/-- Same statement and proof as `BookZeroHonest1123.real_case`, with `pair_bmor_wired`: the real
character case of display 3.95, CONDITIONAL ON `bennett_two_sided_zero_count` only. -/
theorem real_case_wired (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive) (hr : χ⁻¹ = χ)
    (hne : χ ≠ 1) {T : ℝ} (hT : 1 ≤ T) :
    |bookCount χ T - bookMain q T| ≤ bookError q T := by
  have hq : 1 < q := by
    have h0 := NeZero.pos q
    by_contra h
    obtain rfl : q = 1 := by omega
    exact hne (DirichletCharacter.level_one χ)
  have h := pair_bmor_wired χ hχ hq hT
  rw [hr] at h
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast hq.le
  have hL : 0 ≤ Real.log ((q : ℝ) * T) := Real.log_nonneg (by nlinarith)
  unfold bookError
  rw [abs_le] at h ⊢
  constructor <;> linarith [h.1, h.2]

/-- Same statement as `S11BookALower.lower_nontrivial`: the lower half of display 3.95 for a
non-trivial primitive `χ` and `T ≥ 1`; real characters from `real_case_wired`, non real ones from
the LEAF `S16BookLowerReal.book_395_nonreal_lower_above_error`. -/
theorem lower_nontrivial_seven (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive) (hne : χ ≠ 1)
    {T : ℝ} (hT : 1 ≤ T) :
    bookMain q T - bookCount χ T ≤ bookError q T := by
  rcases le_or_gt (bookMain q T) (bookError q T) with hle | hgt
  · have h := bookCount_nonneg_agy37 χ T
    linarith
  · by_cases hreal : χ⁻¹ = χ
    · have h := abs_le.mp (real_case_wired χ hχ hreal hne hT)
      linarith
    · exact S16BookLowerReal.book_395_nonreal_lower_above_error χ hχ hreal hT hgt

/-- Same statement as `S11BookALower.lower_all`, with `lower_nontrivial_seven` and
`S16BookUpperWired.zeta_case_wired`. -/
theorem lower_all_seven (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive) {T : ℝ} (hT : 1 ≤ T) :
    bookMain q T - bookCount χ T ≤ bookError q T := by
  by_cases h1 : χ = 1
  · have hq := S11BookALower.modulus_eq_one_of_eq_one χ hχ h1
    subst hq
    have h := abs_le.mp (S16BookUpperWired.zeta_case_wired χ hT)
    linarith
  · exact lower_nontrivial_seven χ hχ h1 hT

/-- Book display 3.95 as used on pages 431 and 432, the statement of
`ZeroCount1623.book_zero_count` on the large height range `T ≥ 2`, `2πe ≤ qT`, two sided, on the
seven remaining walls listed in the module doc. -/
theorem book_zero_count_large_height_seven (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive)
    {T : ℝ} (hT2 : 2 ≤ T) (hmain : 2 * Real.pi * Real.exp 1 ≤ (q : ℝ) * T) :
    |bookCount χ T - bookMain q T| ≤ bookError q T := by
  have hlo := lower_all_seven χ hχ (by linarith : (1 : ℝ) ≤ T)
  have hup := S16BookUpperWired.upper_all_wired χ hχ hT2 hmain
  rw [abs_le]
  constructor <;> linarith

end LeanLab.HelfgottMajor.S16BookLargeSeven

#print axioms LeanLab.HelfgottMajor.S16BookLargeSeven.pair_bmor_wired
#print axioms LeanLab.HelfgottMajor.S16BookLargeSeven.real_case_wired
#print axioms LeanLab.HelfgottMajor.S16BookLargeSeven.lower_all_seven
#print axioms LeanLab.HelfgottMajor.S16BookLargeSeven.book_zero_count_large_height_seven
