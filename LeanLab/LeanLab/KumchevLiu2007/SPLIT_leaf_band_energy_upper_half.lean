/-
Split of the upper-half band energy leaf in
LeanLab.KumchevLiu2007.SPLIT_higher_denominator_band into four
eighth-window leaves. The filtered upper-half frequency set
intervalNumbers X H filtered by X + H / 2 < n is cut at
X + 5 * H / 8, X + 3 * H / 4 and X + 7 * H / 8. Each leaf asserts the
same estimate on one strictly smaller filtered sum and keeps every
quantifier and hypothesis of the target. The assembly combines the four
disjoint filtered sums by a filter partition identity and adds the four
constants. AI wrote the Lean code. Goldbach is open.
-/
import LeanLab.KumchevLiu2007.SPLIT_higher_denominator_band

namespace LeanLab.KumchevLiu2007.Task968

open Filter MeasureTheory Task556a Task556d BlockSplit628
open scoped BigOperators Topology

open private fourier_shift_memLp_top primeSum_memLp_top
  from LeanLab.KumchevLiu2007.BlockMajorModels628

/-- Private helper: split a filtered finite sum over the upper half into
four disjoint sums using the thresholds X + 5 * H / 8, X + 3 * H / 4 and
X + 7 * H / 8. The identity holds for all real X and H, including
degenerate orderings of the thresholds. -/
private lemma sum_filter_split_upper (s : Finset ℕ) (w : ℕ → ℝ) (X H : ℝ) :
    (∑ n ∈ s.filter (fun n : ℕ => ¬ (n : ℝ) ≤ X + H / 2), w n) =
      (∑ n ∈ s.filter (fun n : ℕ => ¬ (n : ℝ) ≤ X + H / 2 ∧ (n : ℝ) ≤ X + 5 * H / 8), w n) +
      (∑ n ∈ s.filter (fun n : ℕ => ¬ (n : ℝ) ≤ X + H / 2 ∧ ¬ (n : ℝ) ≤ X + 5 * H / 8 ∧ (n : ℝ) ≤ X + 3 * H / 4), w n) +
      (∑ n ∈ s.filter (fun n : ℕ => ¬ (n : ℝ) ≤ X + H / 2 ∧ ¬ (n : ℝ) ≤ X + 5 * H / 8 ∧ ¬ (n : ℝ) ≤ X + 3 * H / 4 ∧ (n : ℝ) ≤ X + 7 * H / 8), w n) +
      (∑ n ∈ s.filter (fun n : ℕ => ¬ (n : ℝ) ≤ X + H / 2 ∧ ¬ (n : ℝ) ≤ X + 5 * H / 8 ∧ ¬ (n : ℝ) ≤ X + 3 * H / 4 ∧ ¬ (n : ℝ) ≤ X + 7 * H / 8), w n) := by
  classical
  let p0 : ℕ → Prop := fun n => ¬ (n : ℝ) ≤ X + H / 2
  let p1 : ℕ → Prop := fun n => (n : ℝ) ≤ X + 5 * H / 8
  let p2 : ℕ → Prop := fun n => (n : ℝ) ≤ X + 3 * H / 4
  let p3 : ℕ → Prop := fun n => (n : ℝ) ≤ X + 7 * H / 8
  have h01 := Finset.sum_filter_add_sum_filter_not (s.filter p0) p1 w
  have h12 := Finset.sum_filter_add_sum_filter_not (s.filter (fun n => p0 n ∧ ¬ p1 n)) p2 w
  have h23 := Finset.sum_filter_add_sum_filter_not
    (s.filter (fun n => p0 n ∧ ¬ p1 n ∧ ¬ p2 n)) p3 w
  have e01 :
      (∑ n ∈ s.filter p0, w n) =
        (∑ n ∈ s.filter (fun n => p0 n ∧ p1 n), w n) +
        (∑ n ∈ s.filter (fun n => p0 n ∧ ¬ p1 n), w n) := by
    simpa [Finset.filter_filter, and_assoc] using h01.symm
  have e12 :
      (∑ n ∈ s.filter (fun n => p0 n ∧ ¬ p1 n), w n) =
        (∑ n ∈ s.filter (fun n => p0 n ∧ ¬ p1 n ∧ p2 n), w n) +
        (∑ n ∈ s.filter (fun n => p0 n ∧ ¬ p1 n ∧ ¬ p2 n), w n) := by
    simpa [Finset.filter_filter, and_assoc] using h12.symm
  have e23 :
      (∑ n ∈ s.filter (fun n => p0 n ∧ ¬ p1 n ∧ ¬ p2 n), w n) =
        (∑ n ∈ s.filter (fun n => p0 n ∧ ¬ p1 n ∧ ¬ p2 n ∧ p3 n), w n) +
        (∑ n ∈ s.filter (fun n => p0 n ∧ ¬ p1 n ∧ ¬ p2 n ∧ ¬ p3 n), w n) := by
    simpa [Finset.filter_filter, and_assoc] using h23.symm
  dsimp only [p0, p1, p2, p3] at e01 e12 e23 ⊢
  rw [e01, e12, e23]
  ring
/-- LEAF: first eighth of the upper half. Bound the squared coefficient energy contributed by the frequency window segment X + H / 2 < n <= X + 5 * H / 8; this is the first of four disjoint summand pieces of the upper half estimate, with the same hypotheses and a strictly smaller filtered sum. -/
theorem leaf_band_energy_upper_half_q1 (A : ℝ) (hA : 2 ≤ A) :
    ∃ B0 : ℝ, 0 < B0 ∧ ∀ B : ℝ, B0 ≤ B → ∀ ε : ℝ,
      11 / 24 ≤ ε → ε ≤ 5 / 6 → ∃ C : ℝ, 0 < C ∧
        ∀ᶠ X : ℝ in atTop,
          let Y := windowY X ε
          let P := Real.log X ^ B
          let K := Y ^ (2 / 3 + 1 / 24 : ℝ) * P ^ (-4 : ℤ)
          ∀ H : ℝ, X ^ (1 - ε) < H → H ≤ X → H ≤ Y →
            H < X ^ (7 / 18 + ε) * (Real.log X ^ (B + A)) ^ (-4 : ℤ) → H < K →
            (∑ n ∈ (intervalNumbers X H).filter
              (fun n : ℕ => ¬ (n : ℝ) ≤ X + H / 2 ∧ (n : ℝ) ≤ X + 5 * H / 8),
              ‖bandCoefficient X Y H K P (majorArcs (H / P) 1)ᶜ n‖ ^ 2) ≤
              C * H * Y / Real.log X ^ (3 * A) := by
  sorry
/-- LEAF: second eighth of the upper half. Bound the squared coefficient energy contributed by the frequency window segment X + 5 * H / 8 < n <= X + 3 * H / 4; this is the second of four disjoint summand pieces of the upper half estimate, with the same hypotheses and a strictly smaller filtered sum. -/
theorem leaf_band_energy_upper_half_q2 (A : ℝ) (hA : 2 ≤ A) :
    ∃ B0 : ℝ, 0 < B0 ∧ ∀ B : ℝ, B0 ≤ B → ∀ ε : ℝ,
      11 / 24 ≤ ε → ε ≤ 5 / 6 → ∃ C : ℝ, 0 < C ∧
        ∀ᶠ X : ℝ in atTop,
          let Y := windowY X ε
          let P := Real.log X ^ B
          let K := Y ^ (2 / 3 + 1 / 24 : ℝ) * P ^ (-4 : ℤ)
          ∀ H : ℝ, X ^ (1 - ε) < H → H ≤ X → H ≤ Y →
            H < X ^ (7 / 18 + ε) * (Real.log X ^ (B + A)) ^ (-4 : ℤ) → H < K →
            (∑ n ∈ (intervalNumbers X H).filter
              (fun n : ℕ => ¬ (n : ℝ) ≤ X + H / 2 ∧ ¬ (n : ℝ) ≤ X + 5 * H / 8 ∧
                (n : ℝ) ≤ X + 3 * H / 4),
              ‖bandCoefficient X Y H K P (majorArcs (H / P) 1)ᶜ n‖ ^ 2) ≤
              C * H * Y / Real.log X ^ (3 * A) := by
  sorry
/-- LEAF: third eighth of the upper half. Bound the squared coefficient energy contributed by the frequency window segment X + 3 * H / 4 < n <= X + 7 * H / 8; this is the third of four disjoint summand pieces of the upper half estimate, with the same hypotheses and a strictly smaller filtered sum. -/
theorem leaf_band_energy_upper_half_q3 (A : ℝ) (hA : 2 ≤ A) :
    ∃ B0 : ℝ, 0 < B0 ∧ ∀ B : ℝ, B0 ≤ B → ∀ ε : ℝ,
      11 / 24 ≤ ε → ε ≤ 5 / 6 → ∃ C : ℝ, 0 < C ∧
        ∀ᶠ X : ℝ in atTop,
          let Y := windowY X ε
          let P := Real.log X ^ B
          let K := Y ^ (2 / 3 + 1 / 24 : ℝ) * P ^ (-4 : ℤ)
          ∀ H : ℝ, X ^ (1 - ε) < H → H ≤ X → H ≤ Y →
            H < X ^ (7 / 18 + ε) * (Real.log X ^ (B + A)) ^ (-4 : ℤ) → H < K →
            (∑ n ∈ (intervalNumbers X H).filter
              (fun n : ℕ => ¬ (n : ℝ) ≤ X + H / 2 ∧ ¬ (n : ℝ) ≤ X + 5 * H / 8 ∧
                ¬ (n : ℝ) ≤ X + 3 * H / 4 ∧ (n : ℝ) ≤ X + 7 * H / 8),
              ‖bandCoefficient X Y H K P (majorArcs (H / P) 1)ᶜ n‖ ^ 2) ≤
              C * H * Y / Real.log X ^ (3 * A) := by
  sorry
/-- LEAF: fourth eighth of the upper half. Bound the squared coefficient energy contributed by the frequency window segment X + 7 * H / 8 < n <= X + H, the last of four disjoint summand pieces of the upper half estimate, with the same hypotheses and a strictly smaller filtered sum. -/
theorem leaf_band_energy_upper_half_q4 (A : ℝ) (hA : 2 ≤ A) :
    ∃ B0 : ℝ, 0 < B0 ∧ ∀ B : ℝ, B0 ≤ B → ∀ ε : ℝ,
      11 / 24 ≤ ε → ε ≤ 5 / 6 → ∃ C : ℝ, 0 < C ∧
        ∀ᶠ X : ℝ in atTop,
          let Y := windowY X ε
          let P := Real.log X ^ B
          let K := Y ^ (2 / 3 + 1 / 24 : ℝ) * P ^ (-4 : ℤ)
          ∀ H : ℝ, X ^ (1 - ε) < H → H ≤ X → H ≤ Y →
            H < X ^ (7 / 18 + ε) * (Real.log X ^ (B + A)) ^ (-4 : ℤ) → H < K →
            (∑ n ∈ (intervalNumbers X H).filter
              (fun n : ℕ => ¬ (n : ℝ) ≤ X + H / 2 ∧ ¬ (n : ℝ) ≤ X + 5 * H / 8 ∧
                ¬ (n : ℝ) ≤ X + 3 * H / 4 ∧ ¬ (n : ℝ) ≤ X + 7 * H / 8),
              ‖bandCoefficient X Y H K P (majorArcs (H / P) 1)ᶜ n‖ ^ 2) ≤
              C * H * Y / Real.log X ^ (3 * A) := by
  sorry
/-- Assembly of the four eighth-window band estimates: split the filtered
upper-half frequency sum with a disjoint filter partition identity, choose
the maximum base cutoff, add the four constants, and combine the four
eventual bounds. -/
theorem leaf_band_energy_upper_half_split (A : ℝ) (hA : 2 ≤ A) :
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
  obtain ⟨B1, hB1, h1⟩ := leaf_band_energy_upper_half_q1 A hA
  obtain ⟨B2, hB2, h2⟩ := leaf_band_energy_upper_half_q2 A hA
  obtain ⟨B3, hB3, h3⟩ := leaf_band_energy_upper_half_q3 A hA
  obtain ⟨B4, hB4, h4⟩ := leaf_band_energy_upper_half_q4 A hA
  refine ⟨max B1 (max B2 (max B3 B4)), lt_of_lt_of_le hB1 (le_max_left _ _), ?_⟩
  intro B hB ε hεlo hεhi
  have hB1' : B1 ≤ B := le_trans (le_max_left B1 (max B2 (max B3 B4))) hB
  have hB2' : B2 ≤ B := le_trans
    (le_trans (le_max_left B2 (max B3 B4)) (le_max_right B1 (max B2 (max B3 B4)))) hB
  have hB3' : B3 ≤ B := le_trans
    (le_trans (le_trans (le_max_left B3 B4) (le_max_right B2 (max B3 B4)))
      (le_max_right B1 (max B2 (max B3 B4)))) hB
  have hB4' : B4 ≤ B := le_trans
    (le_trans (le_trans (le_max_right B3 B4) (le_max_right B2 (max B3 B4)))
      (le_max_right B1 (max B2 (max B3 B4)))) hB
  obtain ⟨C1, hC1, k1⟩ := h1 B hB1' ε hεlo hεhi
  obtain ⟨C2, hC2, k2⟩ := h2 B hB2' ε hεlo hεhi
  obtain ⟨C3, hC3, k3⟩ := h3 B hB3' ε hεlo hεhi
  obtain ⟨C4, hC4, k4⟩ := h4 B hB4' ε hεlo hεhi
  refine ⟨C1 + C2 + C3 + C4, add_pos (add_pos (add_pos hC1 hC2) hC3) hC4, ?_⟩
  filter_upwards [k1, k2, k3, k4] with X k1 k2 k3 k4
  dsimp only at k1 k2 k3 k4 ⊢
  intro H hHlo hHX hHY hHdisc hHK
  have e1 := k1 H hHlo hHX hHY hHdisc hHK
  have e2 := k2 H hHlo hHX hHY hHdisc hHK
  have e3 := k3 H hHlo hHX hHY hHdisc hHK
  have e4 := k4 H hHlo hHX hHY hHdisc hHK
  let w : ℕ → ℝ := fun n =>
    ‖bandCoefficient X (windowY X ε) H
      ((windowY X ε) ^ (2 / 3 + 1 / 24 : ℝ) * (Real.log X ^ B) ^ (-4 : ℤ))
      (Real.log X ^ B) (majorArcs (H / (Real.log X ^ B)) 1)ᶜ n‖ ^ 2
  have hsplit := sum_filter_split_upper (intervalNumbers X H) w X H
  change (∑ n ∈ (intervalNumbers X H).filter
      (fun n : ℕ => ¬ (n : ℝ) ≤ X + H / 2), w n) ≤
    (C1 + C2 + C3 + C4) * H * (windowY X ε) / Real.log X ^ (3 * A)
  rw [hsplit]
  have e1' : (∑ n ∈ (intervalNumbers X H).filter
      (fun n : ℕ => ¬ (n : ℝ) ≤ X + H / 2 ∧ (n : ℝ) ≤ X + 5 * H / 8), w n) ≤
      C1 * H * (windowY X ε) / Real.log X ^ (3 * A) := by
    simpa [w] using e1
  have e2' : (∑ n ∈ (intervalNumbers X H).filter
      (fun n : ℕ => ¬ (n : ℝ) ≤ X + H / 2 ∧ ¬ (n : ℝ) ≤ X + 5 * H / 8 ∧
        (n : ℝ) ≤ X + 3 * H / 4), w n) ≤
      C2 * H * (windowY X ε) / Real.log X ^ (3 * A) := by
    simpa [w] using e2
  have e3' : (∑ n ∈ (intervalNumbers X H).filter
      (fun n : ℕ => ¬ (n : ℝ) ≤ X + H / 2 ∧ ¬ (n : ℝ) ≤ X + 5 * H / 8 ∧
        ¬ (n : ℝ) ≤ X + 3 * H / 4 ∧ (n : ℝ) ≤ X + 7 * H / 8), w n) ≤
      C3 * H * (windowY X ε) / Real.log X ^ (3 * A) := by
    simpa [w] using e3
  have e4' : (∑ n ∈ (intervalNumbers X H).filter
      (fun n : ℕ => ¬ (n : ℝ) ≤ X + H / 2 ∧ ¬ (n : ℝ) ≤ X + 5 * H / 8 ∧
        ¬ (n : ℝ) ≤ X + 3 * H / 4 ∧ ¬ (n : ℝ) ≤ X + 7 * H / 8), w n) ≤
      C4 * H * (windowY X ε) / Real.log X ^ (3 * A) := by
    simpa [w] using e4
  have hsum := add_le_add (add_le_add (add_le_add e1' e2') e3') e4'
  refine hsum.trans_eq ?_
  ring

end LeanLab.KumchevLiu2007.Task968
