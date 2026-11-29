import LeanLab.HelfgottMajor.SPLIT_zeta_em6_six_seven_half

/-!
# Backlund 1918, no zero right of the critical line up to height 200, burst fable-20261129 S3

A split of the open leaf `SplitZetaEM6.backlund_no_zero_right_of_line_seven_half_200` into the
two classical halves of Backlund's verification, cited in Helfgott arXiv 1305.2897v4
Section 4.6 page 56 through Platt.

* LEAF HARD `backlund_strip_count_le_79`: the argument principle count, at most 79 zeros of
  `ζ` in the open strip with `0 < Im < 200`.
* LEAF HARD `gram_backlund_line_zeros_79`: 79 distinct zeros on the critical line with heights
  in `(0, 200)`, from the sign changes of the Hardy function.
* PROVED from the two leaves `backlund_no_zero_right_of_line_seven_half_200_of_count`, exactly
  the statement of the open leaf: a zero off the line would be an 80th zero in the strip.

The count is the plain cardinality of an explicit set, no new definition. The reflection
`ρ ↦ 1 - conj ρ` is not needed for this half: one extra zero already contradicts the count.

AI wrote this Lean code. Binary Goldbach is open.
-/

namespace LeanLab.HelfgottMajor.BacklundRightHalf1129
open Complex

/-- LEAF: Backlund, Über die Nullstellen der Riemannschen Zetafunktion, Acta Math. 41 1918,
the count `N(200) = 79` by the argument principle, upper bound half, cited in Helfgott arXiv
1305.2897v4 Section 4.6 page 56 through Platt [Pla11]. Class HARD: the zeros of `ζ` with
`0 < Re < 1` and `0 < Im < 200` form a finite set of at most 79 points. -/
theorem backlund_strip_count_le_79 :
    {ρ : ℂ | riemannZeta ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1 ∧ 0 < ρ.im ∧ ρ.im < 200}.Finite ∧
    {ρ : ℂ | riemannZeta ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1 ∧ 0 < ρ.im ∧ ρ.im < 200}.ncard ≤ 79 := by
  sorry

/-- LEAF: Gram, Acta Math. 27 1903, and Backlund, Acta Math. 41 1918, the Hardy function changes
sign at least 79 times on `(0, 200)`, cited in Helfgott arXiv 1305.2897v4 Section 4.6 page 56
through Platt [Pla11]. Class HARD, 80 certified signs of the Hardy function plus the
intermediate value theorem: there are 79 distinct heights `0 < t < 200` with
`ζ(1/2 + it) = 0`. -/
theorem gram_backlund_line_zeros_79 :
    ∃ f : Fin 79 → ℝ, Function.Injective f ∧
      ∀ i, 0 < f i ∧ f i < 200 ∧ riemannZeta (1 / 2 + f i * I) = 0 := by
  sorry

/-- Backlund's deduction: 79 zeros on the line and at most 79 in the strip leave no room for a
zero off the line. Exactly the statement of
`SplitZetaEM6.backlund_no_zero_right_of_line_seven_half_200`. -/
theorem backlund_no_zero_right_of_line_seven_half_200_of_count {ρ : ℂ} (h0 : 1 / 2 < ρ.re)
    (h1 : ρ.re < 1) (him0 : 15 / 2 < ρ.im) (him : ρ.im < 200) :
    riemannZeta ρ ≠ 0 := by
  intro hz
  obtain ⟨hfin, hcard⟩ := backlund_strip_count_le_79
  obtain ⟨f, hinj, hf⟩ := gram_backlund_line_zeros_79
  set g : Fin 79 → ℂ := fun i => 1 / 2 + f i * I with hg
  have hgre : ∀ i, (g i).re = 1 / 2 := fun i => by simp [hg]
  have hgim : ∀ i, (g i).im = f i := fun i => by simp [hg]
  have hginj : Function.Injective g := by
    intro i j hij
    apply hinj
    have := congrArg Complex.im hij
    rwa [hgim, hgim] at this
  set T : Finset ℂ := insert ρ (Finset.univ.image g) with hT
  have hnot : ρ ∉ Finset.univ.image g := by
    intro hmem
    obtain ⟨i, -, hi⟩ := Finset.mem_image.mp hmem
    have := hgre i
    rw [hi] at this
    linarith
  have hTcard : T.card = 80 := by
    rw [hT, Finset.card_insert_of_notMem hnot, Finset.card_image_of_injective _ hginj]
    simp
  have hsub : (T : Set ℂ) ⊆
      {ρ : ℂ | riemannZeta ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1 ∧ 0 < ρ.im ∧ ρ.im < 200} := by
    intro z hzT
    rw [Finset.mem_coe, hT, Finset.mem_insert] at hzT
    rcases hzT with rfl | hzT
    · exact ⟨hz, by linarith, h1, by linarith, him⟩
    · obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hzT
      obtain ⟨a, b, c⟩ := hf i
      refine ⟨c, ?_, ?_, ?_, ?_⟩
      · rw [hgre]; norm_num
      · rw [hgre]; norm_num
      · rw [hgim]; exact a
      · rw [hgim]; exact b
  have := Set.ncard_le_ncard hsub hfin
  rw [Set.ncard_coe_finset, hTcard] at this
  omega

example : type_of% @backlund_no_zero_right_of_line_seven_half_200_of_count =
    type_of% @LeanLab.HelfgottMajor.SplitZetaEM6.backlund_no_zero_right_of_line_seven_half_200 :=
  rfl

end LeanLab.HelfgottMajor.BacklundRightHalf1129

#print axioms LeanLab.HelfgottMajor.BacklundRightHalf1129.backlund_strip_count_le_79
#print axioms LeanLab.HelfgottMajor.BacklundRightHalf1129.gram_backlund_line_zeros_79
#print axioms LeanLab.HelfgottMajor.BacklundRightHalf1129.backlund_no_zero_right_of_line_seven_half_200_of_count
