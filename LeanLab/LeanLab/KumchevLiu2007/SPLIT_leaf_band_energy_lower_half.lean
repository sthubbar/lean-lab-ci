import LeanLab.KumchevLiu2007.SPLIT_higher_denominator_band

namespace LeanLab.KumchevLiu2007.Task968

open Filter MeasureTheory Task556a Task556d BlockSplit628
open scoped BigOperators Topology

open private fourier_shift_memLp_top primeSum_memLp_top
  from LeanLab.KumchevLiu2007.BlockMajorModels628

/-- LEAF: the first quarter of the lower half window. Split the integer
window interval at its quarter point and bound the squared coefficient
energy contributed by the integers at or below X + H / 4. This is one
proper sub-sum of the lower half estimate. -/
theorem leaf_band_energy_first_quarter (A : ℝ) (hA : 2 ≤ A) :
    ∃ B0 : ℝ, 0 < B0 ∧ ∀ B : ℝ, B0 ≤ B → ∀ ε : ℝ,
      11 / 24 ≤ ε → ε ≤ 5 / 6 → ∃ C : ℝ, 0 < C ∧
        ∀ᶠ X : ℝ in atTop,
          let Y := windowY X ε
          let P := Real.log X ^ B
          let K := Y ^ (2 / 3 + 1 / 24 : ℝ) * P ^ (-4 : ℤ)
          ∀ H : ℝ, X ^ (1 - ε) < H → H ≤ X → H ≤ Y →
            H < X ^ (7 / 18 + ε) * (Real.log X ^ (B + A)) ^ (-4 : ℤ) → H < K →
            (∑ n ∈ (intervalNumbers X H).filter (fun n : ℕ => (n : ℝ) ≤ X + H / 4),
              ‖bandCoefficient X Y H K P (majorArcs (H / P) 1)ᶜ n‖ ^ 2) ≤
              C * H * Y / Real.log X ^ (3 * A) := by
  sorry

/-- LEAF: the second quarter of the lower half window. Split the integer
window interval at its quarter point and bound the squared coefficient
energy contributed by the integers above X + H / 4 and at or below
X + H / 2. This is the complementary proper sub-sum of the lower half
estimate. -/
theorem leaf_band_energy_second_quarter (A : ℝ) (hA : 2 ≤ A) :
    ∃ B0 : ℝ, 0 < B0 ∧ ∀ B : ℝ, B0 ≤ B → ∀ ε : ℝ,
      11 / 24 ≤ ε → ε ≤ 5 / 6 → ∃ C : ℝ, 0 < C ∧
        ∀ᶠ X : ℝ in atTop,
          let Y := windowY X ε
          let P := Real.log X ^ B
          let K := Y ^ (2 / 3 + 1 / 24 : ℝ) * P ^ (-4 : ℤ)
          ∀ H : ℝ, X ^ (1 - ε) < H → H ≤ X → H ≤ Y →
            H < X ^ (7 / 18 + ε) * (Real.log X ^ (B + A)) ^ (-4 : ℤ) → H < K →
            (∑ n ∈ (intervalNumbers X H).filter (fun n : ℕ => X + H / 4 < (n : ℝ) ∧ (n : ℝ) ≤ X + H / 2),
              ‖bandCoefficient X Y H K P (majorArcs (H / P) 1)ᶜ n‖ ^ 2) ≤
              C * H * Y / Real.log X ^ (3 * A) := by
  sorry

/-- Assembly from the two quarter sub-sums. Split the filtered integer sum
at X + H / 4 with a filter identity, take the maximum base cutoff and add
the two constants. -/
theorem leaf_band_energy_lower_half_split (A : ℝ) (hA : 2 ≤ A) :
    ∃ B0 : ℝ, 0 < B0 ∧ ∀ B : ℝ, B0 ≤ B → ∀ ε : ℝ,
      11 / 24 ≤ ε → ε ≤ 5 / 6 → ∃ C : ℝ, 0 < C ∧
        ∀ᶠ X : ℝ in atTop,
          let Y := windowY X ε
          let P := Real.log X ^ B
          let K := Y ^ (2 / 3 + 1 / 24 : ℝ) * P ^ (-4 : ℤ)
          ∀ H : ℝ, X ^ (1 - ε) < H → H ≤ X → H ≤ Y →
            H < X ^ (7 / 18 + ε) * (Real.log X ^ (B + A)) ^ (-4 : ℤ) → H < K →
            (∑ n ∈ (intervalNumbers X H).filter (fun n : ℕ => (n : ℝ) ≤ X + H / 2),
              ‖bandCoefficient X Y H K P (majorArcs (H / P) 1)ᶜ n‖ ^ 2) ≤
              C * H * Y / Real.log X ^ (3 * A) := by
  obtain ⟨B1, hB1, hq1⟩ := leaf_band_energy_first_quarter A hA
  obtain ⟨B2, hB2, hq2⟩ := leaf_band_energy_second_quarter A hA
  refine ⟨max B1 B2, lt_of_lt_of_le hB1 (le_max_left _ _), ?_⟩
  intro B hB ε hεlo hεhi
  obtain ⟨C1, hC1, hq1⟩ := hq1 B ((le_max_left _ _).trans hB) ε hεlo hεhi
  obtain ⟨C2, hC2, hq2⟩ := hq2 B ((le_max_right _ _).trans hB) ε hεlo hεhi
  refine ⟨C1 + C2, add_pos hC1 hC2, ?_⟩
  filter_upwards [hq1, hq2, Filter.eventually_ge_atTop (1 : ℝ)] with X hE1 hE2 hX1
  dsimp only at hE1 hE2 ⊢
  intro H hHlo hHX hHY hHdisc hHK
  have hq1 := hE1 H hHlo hHX hHY hHdisc hHK
  have hq2 := hE2 H hHlo hHX hHY hHdisc hHK
  have hHnonneg : 0 ≤ H := by
    have hpow1 : (1 : ℝ) ≤ X ^ (1 - ε) := Real.one_le_rpow hX1 (by linarith)
    linarith
  have hAB : ∀ n : ℕ, (n : ℝ) ≤ X + H / 4 → (n : ℝ) ≤ X + H / 2 := by
    intro n hn
    linarith
  have h1eq :
      ((intervalNumbers X H).filter (fun n : ℕ => (n : ℝ) ≤ X + H / 2)).filter
        (fun n : ℕ => (n : ℝ) ≤ X + H / 4) =
      (intervalNumbers X H).filter (fun n : ℕ => (n : ℝ) ≤ X + H / 4) := by
    ext n
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨⟨hn, _⟩, hAq⟩
      exact ⟨hn, hAq⟩
    · rintro ⟨hn, hAq⟩
      exact ⟨⟨hn, hAB n hAq⟩, hAq⟩
  have h2eq :
      ((intervalNumbers X H).filter (fun n : ℕ => (n : ℝ) ≤ X + H / 2)).filter
        (fun n : ℕ => ¬ (n : ℝ) ≤ X + H / 4) =
      (intervalNumbers X H).filter
        (fun n : ℕ => X + H / 4 < (n : ℝ) ∧ (n : ℝ) ≤ X + H / 2) := by
    ext n
    simp only [Finset.mem_filter, not_le]
    constructor
    · rintro ⟨⟨hn, hBq⟩, hAq⟩
      exact ⟨hn, hAq, hBq⟩
    · rintro ⟨hn, hAq, hBq⟩
      exact ⟨⟨hn, hBq⟩, hAq⟩
  have hsplit := Finset.sum_filter_add_sum_filter_not
    ((intervalNumbers X H).filter (fun n : ℕ => (n : ℝ) ≤ X + H / 2))
    (fun n : ℕ => (n : ℝ) ≤ X + H / 4)
    (fun n => ‖bandCoefficient X (windowY X ε) H
      ((windowY X ε) ^ (2 / 3 + 1 / 24 : ℝ) * (Real.log X ^ B) ^ (-4 : ℤ))
      (Real.log X ^ B) (majorArcs (H / (Real.log X ^ B)) 1)ᶜ n‖ ^ 2)
  rw [h1eq, h2eq] at hsplit
  calc (∑ n ∈ (intervalNumbers X H).filter (fun n : ℕ => (n : ℝ) ≤ X + H / 2),
        ‖bandCoefficient X (windowY X ε) H
          ((windowY X ε) ^ (2 / 3 + 1 / 24 : ℝ) * (Real.log X ^ B) ^ (-4 : ℤ))
          (Real.log X ^ B) (majorArcs (H / (Real.log X ^ B)) 1)ᶜ n‖ ^ 2)
      = (∑ n ∈ (intervalNumbers X H).filter (fun n : ℕ => (n : ℝ) ≤ X + H / 4),
          ‖bandCoefficient X (windowY X ε) H
            ((windowY X ε) ^ (2 / 3 + 1 / 24 : ℝ) * (Real.log X ^ B) ^ (-4 : ℤ))
            (Real.log X ^ B) (majorArcs (H / (Real.log X ^ B)) 1)ᶜ n‖ ^ 2) +
        (∑ n ∈ (intervalNumbers X H).filter
            (fun n : ℕ => X + H / 4 < (n : ℝ) ∧ (n : ℝ) ≤ X + H / 2),
          ‖bandCoefficient X (windowY X ε) H
            ((windowY X ε) ^ (2 / 3 + 1 / 24 : ℝ) * (Real.log X ^ B) ^ (-4 : ℤ))
            (Real.log X ^ B) (majorArcs (H / (Real.log X ^ B)) 1)ᶜ n‖ ^ 2) := by
        rw [← hsplit]
    _ ≤ C1 * H * (windowY X ε) / Real.log X ^ (3 * A) +
          C2 * H * (windowY X ε) / Real.log X ^ (3 * A) := add_le_add hq1 hq2
    _ = (C1 + C2) * H * (windowY X ε) / Real.log X ^ (3 * A) := by ring

end LeanLab.KumchevLiu2007.Task968
