import LeanLab.HelfgottMajor.SPLIT_book_zero_count_band
import LeanLab.HelfgottMajor.RealAxisBand
import LeanLab.PNTPort.DirichletZF.SiegelSigns
import LeanLab.HelfgottMajor.SPLIT_book_count_band_count_le_helpers_t13170

/-!
# Split of `book_count_band_count_le` (`HelfgottMajor/SPLIT_book_zero_count_band`)

`book_count_band_count_le` bounds the book count `bookCount χ T` by `2.389` on the band
`1 ≤ T`, `q * T ≤ 2πe`. The band ties the two quantities together: the height is at most
`2πe / q`, so a large conductor leaves almost no height in which a zero can sit, and the
whole band count is a sum of multiplicities of zeros of one `L`-function over a region of
bounded area, weighted one half at the two end heights `0` and `T`.

The count is cut at the fixed height `1`, and the sum is bounded part by part:

* `book_count_band_very_low_mult_le`: the zeros with `0 ≤ Im ρ ≤ 1` contribute at most one
  unit of multiplicity. Such a zero is either a real zero of the strip, which for a fixed
  `L`-function is at most one and of multiplicity one, or a zero of imaginary part in the
  open interval `(0, 1]`, where the band places the conductor at most `2πe` and no zero of
  any of these `L`-functions is known or expected. The weight at height `0` is one half, so
  even the real zero spends at most one half of the budget.
* `book_count_band_above_one_mult_le`: the zeros with `1 < Im ρ ≤ T` contribute at most
  `1.389` units of multiplicity, that is, at most one zero counted with multiplicity. This
  is the numerical half of the band: on the band the height is at most `2πe / q`, and for
  `q ≥ 1` that is the fixed height `2πe` at worst, below which every `L`-function of
  conductor at most `2πe` has at most one strip zero.

The two pieces add to `2.389`, and the assembly only needs that the end weights `1 / 2` and
`1` are at most `1`, which is `halfWeight_le_one` below.
-/

namespace LeanLab.HelfgottMajor.ZeroCount1623
open Complex Set Filter Topology
open scoped ComplexConjugate LSeries.notation

variable {q : ℕ} [NeZero q]

/-- On the band no primitive `L`-function vanishes on the real segment `(0, 1)`: for `q = 1`
the zeta function is negative there, and for `2 ≤ q ≤ 17` this is `RealAxisBand`. -/
theorem book_count_band_real_axis_ne_zero (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive)
    {T : ℝ} (hT : 1 ≤ T) (hband : (q : ℝ) * T ≤ 2 * Real.pi * Real.exp 1) :
    ∀ σ : ℝ, 0 < σ → σ < 1 → DirichletCharacter.LFunction χ (σ : ℂ) ≠ 0 := by
  intro σ h0 h1 hL
  by_cases hq : q = 1
  · subst hq
    rw [DirichletCharacter.LFunction_modOne_eq] at hL
    have hneg := (LeanLab.PNTPort.DirichletZF.riemannZeta_real_neg h0 h1).2
    rw [hL] at hneg
    simp at hneg
  · exact LeanLab.HelfgottMajor.RealAxisKernel.LFunction_ofReal_ne_zero_of_band χ hχ hT hband
      hq h0 hL

/-- On the band the very low filter loses nothing by dropping height `0`: no strip zero is real. -/
theorem book_count_band_very_low_filter_eq (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive)
    {T : ℝ} (hT : 1 ≤ T) (hband : (q : ℝ) * T ≤ 2 * Real.pi * Real.exp 1) :
    (stripZeros_finite χ T).toFinset.filter (fun ρ => 0 ≤ ρ.im ∧ ρ.im ≤ 1) =
      (stripZeros_finite χ T).toFinset.filter (fun ρ => 0 < ρ.im ∧ ρ.im ≤ 1) := by
  have hno := book_count_band_real_axis_ne_zero χ hχ hT hband
  apply Finset.filter_congr
  intro ρ hρ
  have hz := (stripZeros_finite χ T).mem_toFinset.mp hρ
  constructor
  · rintro ⟨h0, h1⟩
    refine ⟨lt_of_le_of_ne h0 ?_, h1⟩
    intro him
    have hρr : ρ = ((ρ.re : ℝ) : ℂ) := Complex.ext (by simp) (by simp [← him])
    exact hno ρ.re hz.2.1 hz.2.2.1 (by rw [← hρr]; exact hz.1)
  · rintro ⟨h0, h1⟩
    exact ⟨le_of_lt h0, h1⟩

/-- LEAF. Very low zeros of the band: on the band `1 ≤ T`, `q * T ≤ 2πe`, the zeros with
`0 ≤ Im ρ ≤ 1`, counted with multiplicity and without the end weight, contribute at most
`1` unit. The only zero of that height that can occur in the strip is a real zero, at height
`0`, and there is at most one of those for one `L`-function; the end weight at height `0`
is then `1 / 2`, so the weighted contribution is at most `1 / 2`. Nothing is asserted about
zeros above height `1`. -/
theorem book_count_band_very_low_mult_le (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive)
    {T : ℝ} (hT : 1 ≤ T) (hband : (q : ℝ) * T ≤ 2 * Real.pi * Real.exp 1) :
    (∑ ρ ∈ (stripZeros_finite χ T).toFinset.filter (fun ρ => 0 ≤ ρ.im ∧ ρ.im ≤ 1),
      (mult χ ρ : ℝ)) ≤ 1 := by
  rw [book_count_band_very_low_filter_eq χ hχ hT hband]
  by_cases h13 : q = 13
  · -- Remaining: multiplicity sum of the known low zeros of conductor 13.
    sorry
  by_cases h17 : q = 17
  · -- Remaining: multiplicity sum of the known low zeros of conductor 17.
    sorry
  exact very_low_sum_of_noLow_t13170 χ
    (noLowZero_of_ne_thirteen_seventeen_t13170 χ hχ h13 h17 hT hband)

/-- LEAF. Zeros of the band above height one: on the band `1 ≤ T`, `q * T ≤ 2πe`, the zeros
with `1 < Im ρ ≤ T`, counted with multiplicity and without the end weight, contribute at
most `1.389` units, that is, at most one zero counted with multiplicity. The band gives
`T ≤ 2πe / q ≤ 2πe`, and below the fixed height `2πe` each `L`-function of conductor at
most `2πe` contributes at most one such zero, with the zero of height `T` itself carrying
only one half of the weight in the book count. -/
theorem book_count_band_above_one_mult_le (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive)
    {T : ℝ} (hT : 1 ≤ T) (hband : (q : ℝ) * T ≤ 2 * Real.pi * Real.exp 1) :
    (∑ ρ ∈ (stripZeros_finite χ T).toFinset.filter (fun ρ => 0 ≤ ρ.im ∧ 1 < ρ.im),
      (mult χ ρ : ℝ)) ≤ 1.389 := by
  have hTtop : T ≤ 2 * Real.pi * Real.exp 1 / (q : ℝ) := band_T_le_top_t13170 hband
  have hq17 : q ≤ 17 := LeanLab.HelfgottMajor.RealAxisKernel.modulus_le_seventeen_of_band hT hband
  by_cases h1 : q = 1
  · by_cases hT14 : T ≤ 14.2
    · exact above_one_zeta_le_fourteen_two_t13170 χ h1 hT14
    · -- Remaining: the first zeta gap from 14.2 up to `2πe`.
      sorry
  · have hprim : ¬ (q = 2 ∨ q = 6 ∨ q = 10 ∨ q = 14) := by
      intro hq
      exact (not_isPrimitive_of_two_mod_four_t13170 χ hq) hχ
    have hq0 : q ≠ 0 := NeZero.ne q
    by_cases h7 : q = 7
    · exact above_one_sum_of_empty_t13170 χ
        (window_empty_of_top_t13170 χ hTtop (window_empty_seven_t13170 χ hχ h7))
    by_cases h8 : q = 8
    · exact above_one_sum_of_empty_t13170 χ
        (window_empty_of_top_t13170 χ hTtop
          (LeanLab.HelfgottMajor.Feed1122BandZeroFreeAux.band_window_zero_free_level_eight_aux_z4q7
            χ hχ h8))
    by_cases h9 : q = 9
    · exact above_one_sum_of_empty_t13170 χ
        (window_empty_of_top_t13170 χ hTtop
          (LeanLab.HelfgottMajor.Feed1122BandZeroFreeAux.band_window_zero_free_level_nine_aux_r8k2d
            χ hχ h9))
    by_cases h12 : q = 12
    · exact above_one_sum_of_empty_t13170 χ
        (window_empty_of_top_t13170 χ hTtop
          (LeanLab.HelfgottMajor.Feed1122BandZeroFreeAux.band_window_zero_free_level_twelve_aux_z4q7
            χ hχ h12))
    by_cases h16 : q = 16
    · exact above_one_sum_of_empty_t13170 χ
        (window_empty_of_top_t13170 χ hTtop (window_empty_sixteen_t13170 χ hχ h16))
    -- Remaining conductors: 3, 4, 5, 11, 13, 15, 17, and the first zeta gap.
    sorry

/-- The book weight is at most one: one half at the two end heights, one elsewhere. -/
lemma book_count_band_halfWeight_le_one (T γ : ℝ) : halfWeight T γ ≤ 1 := by
  unfold halfWeight
  split_ifs <;> norm_num

/-- Assembly: the band count bound follows from the two multiplicity bounds alone. The book
count is the weighted sum of the multiplicities of the zeros with `0 ≤ Im ρ ≤ T`; the weight
is at most one, so it is at most the unweighted multiplicity sum, which the cut at height
`1` splits into the very low part, at most `1`, and the part above height one, at most
`1.389`. Their sum is `2.389`. -/
theorem book_count_band_count_le_split (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive) {T : ℝ}
    (hT : 1 ≤ T) (hband : (q : ℝ) * T ≤ 2 * Real.pi * Real.exp 1) :
    bookCount χ T ≤ 2.389 := by
  have hlow := book_count_band_very_low_mult_le χ hχ hT hband
  have hhigh := book_count_band_above_one_mult_le χ hχ hT hband
  have hweight : ∀ ρ ∈ (stripZeros_finite χ T).toFinset.filter (fun ρ => 0 ≤ ρ.im),
      halfWeight T ρ.im * (mult χ ρ : ℝ) ≤ (mult χ ρ : ℝ) := by
    intro ρ _
    simpa using mul_le_mul_of_nonneg_right (book_count_band_halfWeight_le_one T ρ.im)
      (Nat.cast_nonneg (mult χ ρ))
  have hsplit : (∑ ρ ∈ (stripZeros_finite χ T).toFinset.filter (fun ρ => 0 ≤ ρ.im),
      (mult χ ρ : ℝ)) =
      (∑ ρ ∈ (stripZeros_finite χ T).toFinset.filter (fun ρ => 0 ≤ ρ.im ∧ ρ.im ≤ 1),
        (mult χ ρ : ℝ)) +
      (∑ ρ ∈ (stripZeros_finite χ T).toFinset.filter (fun ρ => 0 ≤ ρ.im ∧ 1 < ρ.im),
        (mult χ ρ : ℝ)) := by
    rw [← Finset.sum_filter_add_sum_filter_not
      (s := (stripZeros_finite χ T).toFinset.filter (fun ρ => 0 ≤ ρ.im))
      (p := fun ρ => ρ.im ≤ 1)]
    simp only [Finset.filter_filter, not_le]
  unfold bookCount
  calc (∑ ρ ∈ (stripZeros_finite χ T).toFinset.filter (fun ρ => 0 ≤ ρ.im),
        halfWeight T ρ.im * (mult χ ρ : ℝ))
      ≤ ∑ ρ ∈ (stripZeros_finite χ T).toFinset.filter (fun ρ => 0 ≤ ρ.im),
          (mult χ ρ : ℝ) := Finset.sum_le_sum hweight
    _ = (∑ ρ ∈ (stripZeros_finite χ T).toFinset.filter (fun ρ => 0 ≤ ρ.im ∧ ρ.im ≤ 1),
          (mult χ ρ : ℝ)) +
        (∑ ρ ∈ (stripZeros_finite χ T).toFinset.filter (fun ρ => 0 ≤ ρ.im ∧ 1 < ρ.im),
          (mult χ ρ : ℝ)) := hsplit
    _ ≤ 2.389 := by linarith

#print axioms book_count_band_count_le_split

end LeanLab.HelfgottMajor.ZeroCount1623
