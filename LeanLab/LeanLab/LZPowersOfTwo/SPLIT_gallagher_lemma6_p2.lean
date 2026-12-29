/-
Split of `gallagher_lemma6_p2` into four leaves, one for each band of the allowed
range of `Y`, together with the assembly theorem `gallagher_lemma6_p2_split`.
-/
import LeanLab.LZPowersOfTwo.Burst8Major

open Real Finset MeasureTheory Filter Asymptotics
noncomputable section
namespace LeanLab.LZPowersOfTwo.Burst8P2

open LeanLab.LZPowersOfTwo

/-- LEAF: the first band of the `Y` range, `1 / X ≤ Y ≤ 1 / 8`: the squared norm
of the difference of the prime sum and the discrete prime sum integrated over
`(-Y)..Y` is bounded by the sum of the three main terms. -/
theorem gallagher_lemma6_p2_split_low (ε : ℝ) (hε : 0 < ε) (hε' : ε < 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ X : ℝ in atTop, ∀ Y : ℝ, 1 / X ≤ Y → Y ≤ 1 / 8 →
      (∫ α in (-Y)..Y, ‖primeSum293 ε X α - discretePrime396 ε X α‖ ^ 2) ≤
        C * (log X / Y + Y ^ 2 * X + Y ^ 2 * selbergJ ε X (1 / Y)) := by
  sorry

/-- LEAF: the second band of the `Y` range, `1 / 8 ≤ Y ≤ 1 / 4`: the same
integrated bound on that smaller interval. -/
theorem gallagher_lemma6_p2_split_midlow (ε : ℝ) (hε : 0 < ε) (hε' : ε < 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ X : ℝ in atTop, ∀ Y : ℝ, 1 / 8 ≤ Y → Y ≤ 1 / 4 →
      (∫ α in (-Y)..Y, ‖primeSum293 ε X α - discretePrime396 ε X α‖ ^ 2) ≤
        C * (log X / Y + Y ^ 2 * X + Y ^ 2 * selbergJ ε X (1 / Y)) := by
  sorry

/-- LEAF: the third band of the `Y` range, `1 / 4 ≤ Y ≤ 3 / 8`: the same
integrated bound on that smaller interval. -/
theorem gallagher_lemma6_p2_split_midhigh (ε : ℝ) (hε : 0 < ε) (hε' : ε < 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ X : ℝ in atTop, ∀ Y : ℝ, 1 / 4 ≤ Y → Y ≤ 3 / 8 →
      (∫ α in (-Y)..Y, ‖primeSum293 ε X α - discretePrime396 ε X α‖ ^ 2) ≤
        C * (log X / Y + Y ^ 2 * X + Y ^ 2 * selbergJ ε X (1 / Y)) := by
  sorry

/-- LEAF: the fourth band of the `Y` range, `3 / 8 ≤ Y ≤ 1 / 2`: the same
integrated bound on the last interval. -/
theorem gallagher_lemma6_p2_split_high (ε : ℝ) (hε : 0 < ε) (hε' : ε < 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ X : ℝ in atTop, ∀ Y : ℝ, 3 / 8 ≤ Y → Y ≤ 1 / 2 →
      (∫ α in (-Y)..Y, ‖primeSum293 ε X α - discretePrime396 ε X α‖ ^ 2) ≤
        C * (log X / Y + Y ^ 2 * X + Y ^ 2 * selbergJ ε X (1 / Y)) := by
  sorry

/-- Assembly of `gallagher_lemma6_p2` from the four band leaves. -/
theorem gallagher_lemma6_p2_split (ε : ℝ) (hε : 0 < ε) (hε' : ε < 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ X : ℝ in atTop, ∀ Y : ℝ, 1 / X ≤ Y → Y ≤ 1 / 2 →
      (∫ α in (-Y)..Y, ‖primeSum293 ε X α - discretePrime396 ε X α‖ ^ 2) ≤
        C * (log X / Y + Y ^ 2 * X + Y ^ 2 * selbergJ ε X (1 / Y)) := by
  obtain ⟨C1, hC1, H1⟩ := gallagher_lemma6_p2_split_low ε hε hε'
  obtain ⟨C2, hC2, H2⟩ := gallagher_lemma6_p2_split_midlow ε hε hε'
  obtain ⟨C3, hC3, H3⟩ := gallagher_lemma6_p2_split_midhigh ε hε hε'
  obtain ⟨C4, hC4, H4⟩ := gallagher_lemma6_p2_split_high ε hε hε'
  refine ⟨C1 + C2 + C3 + C4, by linarith, ?_⟩
  filter_upwards [H1, H2, H3, H4, eventually_ge_atTop (1 : ℝ)] with X h1 h2 h3 h4 hX1
  intro Y hY1 hY2
  have hXpos : 0 < X := by linarith
  have hinvX : 0 < 1 / X := by positivity
  have hYpos : 0 < Y := by linarith
  have hS : 0 ≤ log X / Y + Y ^ 2 * X + Y ^ 2 * selbergJ ε X (1 / Y) := by
    have hlog : 0 ≤ log X := Real.log_nonneg hX1
    have h1' : 0 ≤ log X / Y := div_nonneg hlog hYpos.le
    have h2' : 0 ≤ Y ^ 2 * X := mul_nonneg (sq_nonneg Y) hXpos.le
    have h3' : 0 ≤ Y ^ 2 * selbergJ ε X (1 / Y) := by
      apply mul_nonneg (sq_nonneg _)
      unfold selbergJ
      apply intervalIntegral.integral_nonneg
      · nlinarith [hε, hε']
      · intro x hx
        exact sq_nonneg _
    linarith
  have hC1le : C1 ≤ C1 + C2 + C3 + C4 := by linarith
  have hC2le : C2 ≤ C1 + C2 + C3 + C4 := by linarith
  have hC3le : C3 ≤ C1 + C2 + C3 + C4 := by linarith
  have hC4le : C4 ≤ C1 + C2 + C3 + C4 := by linarith
  by_cases hb1 : Y ≤ 1 / 8
  · exact (h1 Y hY1 hb1).trans (mul_le_mul_of_nonneg_right hC1le hS)
  · have hb1' : (1 / 8 : ℝ) ≤ Y := le_of_not_ge hb1
    by_cases hb2 : Y ≤ 1 / 4
    · exact (h2 Y hb1' hb2).trans (mul_le_mul_of_nonneg_right hC2le hS)
    · have hb2' : (1 / 4 : ℝ) ≤ Y := le_of_not_ge hb2
      by_cases hb3 : Y ≤ 3 / 8
      · exact (h3 Y hb2' hb3).trans (mul_le_mul_of_nonneg_right hC3le hS)
      · have hb3' : (3 / 8 : ℝ) ≤ Y := le_of_not_ge hb3
        exact (h4 Y hb3' hY2).trans (mul_le_mul_of_nonneg_right hC4le hS)

end LeanLab.LZPowersOfTwo.Burst8P2
