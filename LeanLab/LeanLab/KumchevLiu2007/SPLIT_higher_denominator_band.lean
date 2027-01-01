import LeanLab.KumchevLiu2007.Recut968_SPLIT_P11_lowH_major

namespace LeanLab.KumchevLiu2007.Task968

open Filter MeasureTheory Task556a Task556d BlockSplit628
open scoped BigOperators Topology

open private fourier_shift_memLp_top primeSum_memLp_top
  from LeanLab.KumchevLiu2007.BlockMajorModels628

/-- LEAF: the lower half of the frequency block. Split the integer window
interval at its midpoint and bound the squared coefficient energy contributed
by the integers in the lower half; this is one summand piece of the target
estimate, with the same hypotheses and a strictly smaller sum. -/
theorem leaf_band_energy_lower_half (A : ℝ) (hA : 2 ≤ A) :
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
  sorry

/-- LEAF: the upper half of the frequency block. Split the integer window
interval at its midpoint and bound the squared coefficient energy contributed
by the integers above the midpoint; this is the complementary summand piece
of the target estimate, again with a strictly smaller sum. -/
theorem leaf_band_energy_upper_half (A : ℝ) (hA : 2 ≤ A) :
    ∃ B0 : ℝ, 0 < B0 ∧ ∀ B : ℝ, B0 ≤ B → ∀ ε : ℝ,
      11 / 24 ≤ ε → ε ≤ 5 / 6 → ∃ C : ℝ, 0 < C ∧
        ∀ᶠ X : ℝ in atTop,
          let Y := windowY X ε
          let P := Real.log X ^ B
          let K := Y ^ (2 / 3 + 1 / 24 : ℝ) * P ^ (-4 : ℤ)
          ∀ H : ℝ, X ^ (1 - ε) < H → H ≤ X → H ≤ Y →
            H < X ^ (7 / 18 + ε) * (Real.log X ^ (B + A)) ^ (-4 : ℤ) → H < K →
            (∑ n ∈ (intervalNumbers X H).filter (fun n : ℕ => ¬ (n : ℝ) ≤ X + H / 2),
              ‖bandCoefficient X Y H K P (majorArcs (H / P) 1)ᶜ n‖ ^ 2) ≤
              C * H * Y / Real.log X ^ (3 * A) := by
  sorry

/-- Assembly of the two half-window band estimates: split the integer window
at its midpoint with a filtered sum identity, choose the maximum base cutoff,
add the two constants, and combine the two eventual bounds. -/
theorem higher_denominator_band_split (A : ℝ) (hA : 2 ≤ A) :
    ∃ B0 : ℝ, 0 < B0 ∧ ∀ B : ℝ, B0 ≤ B → ∀ ε : ℝ,
      11 / 24 ≤ ε → ε ≤ 5 / 6 → ∃ C : ℝ, 0 < C ∧
        ∀ᶠ X : ℝ in atTop,
          let Y := windowY X ε
          let P := Real.log X ^ B
          let K := Y ^ (2 / 3 + 1 / 24 : ℝ) * P ^ (-4 : ℤ)
          ∀ H : ℝ, X ^ (1 - ε) < H → H ≤ X → H ≤ Y →
            H < X ^ (7 / 18 + ε) * (Real.log X ^ (B + A)) ^ (-4 : ℤ) → H < K →
            (∑ n ∈ intervalNumbers X H,
              ‖bandCoefficient X Y H K P (majorArcs (H / P) 1)ᶜ n‖ ^ 2) ≤
              C * H * Y / Real.log X ^ (3 * A) := by
  obtain ⟨B1, hB1, hlow⟩ := leaf_band_energy_lower_half A hA
  obtain ⟨B2, hB2, hhigh⟩ := leaf_band_energy_upper_half A hA
  refine ⟨max B1 B2, lt_of_lt_of_le hB1 (le_max_left _ _), ?_⟩
  intro B hB ε hεlo hεhi
  have hB1 : B1 ≤ B := (le_max_left _ _).trans hB
  have hB2 : B2 ≤ B := (le_max_right _ _).trans hB
  obtain ⟨C1, hC1, hlow⟩ := hlow B hB1 ε hεlo hεhi
  obtain ⟨C2, hC2, hhigh⟩ := hhigh B hB2 ε hεlo hεhi
  refine ⟨C1 + C2, add_pos hC1 hC2, ?_⟩
  filter_upwards [hlow, hhigh] with X hlow hhigh
  dsimp only at hlow hhigh ⊢
  intro H hHlo hHX hHY hHdisc hHK
  have h1 := hlow H hHlo hHX hHY hHdisc hHK
  have h2 := hhigh H hHlo hHX hHY hHdisc hHK
  have hsplit := Finset.sum_filter_add_sum_filter_not (intervalNumbers X H)
    (fun n : ℕ => (n : ℝ) ≤ X + H / 2)
    (fun n => ‖bandCoefficient X (windowY X ε) H
      ((windowY X ε) ^ (2 / 3 + 1 / 24 : ℝ) * (Real.log X ^ B) ^ (-4 : ℤ))
      (Real.log X ^ B) (majorArcs (H / (Real.log X ^ B)) 1)ᶜ n‖ ^ 2)
  calc (∑ n ∈ intervalNumbers X H,
        ‖bandCoefficient X (windowY X ε) H
          ((windowY X ε) ^ (2 / 3 + 1 / 24 : ℝ) * (Real.log X ^ B) ^ (-4 : ℤ))
          (Real.log X ^ B) (majorArcs (H / (Real.log X ^ B)) 1)ᶜ n‖ ^ 2)
      = (∑ n ∈ (intervalNumbers X H).filter (fun n : ℕ => (n : ℝ) ≤ X + H / 2),
          ‖bandCoefficient X (windowY X ε) H
            ((windowY X ε) ^ (2 / 3 + 1 / 24 : ℝ) * (Real.log X ^ B) ^ (-4 : ℤ))
            (Real.log X ^ B) (majorArcs (H / (Real.log X ^ B)) 1)ᶜ n‖ ^ 2) +
        (∑ n ∈ (intervalNumbers X H).filter (fun n : ℕ => ¬ (n : ℝ) ≤ X + H / 2),
          ‖bandCoefficient X (windowY X ε) H
            ((windowY X ε) ^ (2 / 3 + 1 / 24 : ℝ) * (Real.log X ^ B) ^ (-4 : ℤ))
            (Real.log X ^ B) (majorArcs (H / (Real.log X ^ B)) 1)ᶜ n‖ ^ 2) := by
        rw [← hsplit]
    _ ≤ C1 * H * (windowY X ε) / Real.log X ^ (3 * A) +
          C2 * H * (windowY X ε) / Real.log X ^ (3 * A) := add_le_add h1 h2
    _ = (C1 + C2) * H * (windowY X ε) / Real.log X ^ (3 * A) := by ring

end LeanLab.KumchevLiu2007.Task968
