/-
Split of `chen_lemma3_p2` into four leaves, one for each quarter of the allowed
range of `n`, together with the assembly theorem `chen_lemma3_p2_split`.
-/
import LeanLab.LZPowersOfTwo.Burst8Lemma4

open Real Finset MeasureTheory Filter
noncomputable section
namespace LeanLab.LZPowersOfTwo.Burst8P2

open LeanLab.LZPowersOfTwo LeanLab.LZPowersOfTwo.Burst4Split

/-- LEAF: the first quarter of the `n` range, `1 ≤ n ≤ (1 - ε) * X / 8`: for
large `X` the twin sum is at most `3.9171 * singS n * X`. -/
theorem chen_lemma3_p2_split_quarter1 (ε : ℝ) (hε : 0 < ε) (hε' : ε < 1) :
    ∀ᶠ X : ℝ in atTop, ∀ n : ℕ, 1 ≤ n → (n : ℝ) ≤ (1 - ε) * X / 8 →
      twinZ ε X n ≤ 3.9171 * singS n * X := by
  sorry

/-- LEAF: the second quarter of the `n` range,
`(1 - ε) * X / 8 < n ≤ (1 - ε) * X / 4`: for large `X` the twin sum is at most
`3.9171 * singS n * X`. -/
theorem chen_lemma3_p2_split_quarter2 (ε : ℝ) (hε : 0 < ε) (hε' : ε < 1) :
    ∀ᶠ X : ℝ in atTop, ∀ n : ℕ, 1 ≤ n → (1 - ε) * X / 8 < (n : ℝ) →
      (n : ℝ) ≤ (1 - ε) * X / 4 → twinZ ε X n ≤ 3.9171 * singS n * X := by
  sorry

/-- LEAF: the third quarter of the `n` range,
`(1 - ε) * X / 4 < n ≤ 3 * (1 - ε) * X / 8`: for large `X` the twin sum is at
most `3.9171 * singS n * X`. -/
theorem chen_lemma3_p2_split_quarter3 (ε : ℝ) (hε : 0 < ε) (hε' : ε < 1) :
    ∀ᶠ X : ℝ in atTop, ∀ n : ℕ, 1 ≤ n → (1 - ε) * X / 4 < (n : ℝ) →
      (n : ℝ) ≤ 3 * (1 - ε) * X / 8 → twinZ ε X n ≤ 3.9171 * singS n * X := by
  sorry

/-- LEAF: the fourth quarter of the `n` range,
`3 * (1 - ε) * X / 8 < n ≤ (1 - ε) * X / 2`: for large `X` the twin sum is at
most `3.9171 * singS n * X`. -/
theorem chen_lemma3_p2_split_quarter4 (ε : ℝ) (hε : 0 < ε) (hε' : ε < 1) :
    ∀ᶠ X : ℝ in atTop, ∀ n : ℕ, 1 ≤ n → 3 * (1 - ε) * X / 8 < (n : ℝ) →
      (n : ℝ) ≤ (1 - ε) * X / 2 → twinZ ε X n ≤ 3.9171 * singS n * X := by
  sorry

/-- Assembly of `chen_lemma3_p2` from the four quarter leaves. -/
theorem chen_lemma3_p2_split (ε : ℝ) (hε : 0 < ε) (hε' : ε < 1) :
    ∀ᶠ X : ℝ in atTop, ∀ n : ℕ, 1 ≤ n → (n : ℝ) ≤ (1 - ε) * X / 2 →
      twinZ ε X n ≤ 3.9171 * singS n * X := by
  have h1 := chen_lemma3_p2_split_quarter1 ε hε hε'
  have h2 := chen_lemma3_p2_split_quarter2 ε hε hε'
  have h3 := chen_lemma3_p2_split_quarter3 ε hε hε'
  have h4 := chen_lemma3_p2_split_quarter4 ε hε hε'
  filter_upwards [h1, h2, h3, h4] with X H1 H2 H3 H4
  intro n hn1 hn2
  by_cases hq1 : (n : ℝ) ≤ (1 - ε) * X / 8
  · exact H1 n hn1 hq1
  · by_cases hq2 : (n : ℝ) ≤ (1 - ε) * X / 4
    · exact H2 n hn1 (lt_of_not_ge hq1) hq2
    · by_cases hq3 : (n : ℝ) ≤ 3 * (1 - ε) * X / 8
      · exact H3 n hn1 (lt_of_not_ge hq2) hq3
      · exact H4 n hn1 (lt_of_not_ge hq3) hn2

end LeanLab.LZPowersOfTwo.Burst8P2
