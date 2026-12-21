import LeanLab.Cai2002.SPLIT_leaf118TwoF_tail
import LeanLab.Cai2002.SPLIT_leaf118TwoF_tail_card_ne_two_h4

open Finset Real

noncomputable section
namespace LeanLab.Cai2002

open Classical in
/-- LEAF: bound the rank-five part, namely the chains with four elements before the last prime is adjoined, by half of the available tail constant. -/
theorem leaf118TwoF_tail_card_four_half (K : ℝ) (hK : 0 < K) (ε : ℝ) (hε : 0 < ε) :
    ∃ D0 : ℝ, ∀ D : ℝ, D0 ≤ D → ∀ PP : Finset ℕ,
      (∀ p ∈ PP, p.Prime ∧ (p : ℝ) < Real.sqrt D) →
      ∀ g : ℕ → ℝ, (∀ p ∈ PP, 0 ≤ g p ∧ g p < 1) →
      (∀ w z' : ℝ, 2 ≤ w → w < z' → z' ≤ Real.sqrt D →
        ∏ p ∈ PP.filter (fun p : ℕ => w ≤ (p : ℝ) ∧ (p : ℝ) < z'), (1 - g p)⁻¹ ≤
          Real.log z' / Real.log w * (1 + K / Real.log w)) →
      ∑ q ∈ PP, (∏ p ∈ PP.filter (fun p => p < q), (1 - g p)) * g q *
          ∑ T ∈ (PP.filter (fun p => q < p)).powerset.filter (fun T =>
            (rosserUpper118TwoI D T ∧ Even T.card ∧
              D ≤ ((∏ p ∈ T, p : ℕ) : ℝ) * (q : ℝ) ^ 3) ∧ T ≠ ∅ ∧ T.card = 4),
            ∏ p ∈ T, g p ≤
        (∏ p ∈ PP, (1 - g p)) *
          ((Real.exp Real.eulerMascheroniConstant - 3 / 2 + ε - 1 / 8) / 2) := by
  exact l118tn_tail_card_four_half K hK ε hε

open Classical in
/-- LEAF: bound the remaining chains, whose even cardinality is six or more, by the other half of the available tail constant. -/
theorem leaf118TwoF_tail_card_six_or_more_half (K : ℝ) (hK : 0 < K) (ε : ℝ) (hε : 0 < ε) :
    ∃ D0 : ℝ, ∀ D : ℝ, D0 ≤ D → ∀ PP : Finset ℕ,
      (∀ p ∈ PP, p.Prime ∧ (p : ℝ) < Real.sqrt D) →
      ∀ g : ℕ → ℝ, (∀ p ∈ PP, 0 ≤ g p ∧ g p < 1) →
      (∀ w z' : ℝ, 2 ≤ w → w < z' → z' ≤ Real.sqrt D →
        ∏ p ∈ PP.filter (fun p : ℕ => w ≤ (p : ℝ) ∧ (p : ℝ) < z'), (1 - g p)⁻¹ ≤
          Real.log z' / Real.log w * (1 + K / Real.log w)) →
      ∑ q ∈ PP, (∏ p ∈ PP.filter (fun p => p < q), (1 - g p)) * g q *
          ∑ T ∈ (PP.filter (fun p => q < p)).powerset.filter (fun T =>
            (rosserUpper118TwoI D T ∧ Even T.card ∧
              D ≤ ((∏ p ∈ T, p : ℕ) : ℝ) * (q : ℝ) ^ 3) ∧
                T ≠ ∅ ∧ T.card ≠ 2 ∧ T.card ≠ 4),
            ∏ p ∈ T, g p ≤
        (∏ p ∈ PP, (1 - g p)) *
          ((Real.exp Real.eulerMascheroniConstant - 3 / 2 + ε - 1 / 8) / 2) := by
  sorry

open Classical in
/-- Assembly of the rank-five estimate and the estimate for chains of rank seven and higher. -/
theorem leaf118TwoF_tail_card_ne_two_split (K : ℝ) (hK : 0 < K) (ε : ℝ) (hε : 0 < ε) : ∃ D0 : ℝ, ∀ D : ℝ, D0 ≤ D → ∀ PP : Finset ℕ, (∀ p ∈ PP, p.Prime ∧ (p : ℝ) < Real.sqrt D) → ∀ g : ℕ → ℝ, (∀ p ∈ PP, 0 ≤ g p ∧ g p < 1) → (∀ w z' : ℝ, 2 ≤ w → w < z' → z' ≤ Real.sqrt D → ∏ p ∈ PP.filter (fun p : ℕ => w ≤ (p : ℝ) ∧ (p : ℝ) < z'), (1 - g p)⁻¹ ≤ Real.log z' / Real.log w * (1 + K / Real.log w)) → ∑ q ∈ PP, (∏ p ∈ PP.filter (fun p => p < q), (1 - g p)) * g q * ∑ T ∈ (PP.filter (fun p => q < p)).powerset.filter (fun T => (rosserUpper118TwoI D T ∧ Even T.card ∧ D ≤ ((∏ p ∈ T, p : ℕ) : ℝ) * (q : ℝ) ^ 3) ∧ T ≠ ∅ ∧ T.card ≠ 2), ∏ p ∈ T, g p ≤ (∏ p ∈ PP, (1 - g p)) * (Real.exp Real.eulerMascheroniConstant - 3 / 2 + ε - 1 / 8) := by
  obtain ⟨D4, h4⟩ := leaf118TwoF_tail_card_four_half K hK ε hε
  obtain ⟨D6, h6⟩ := leaf118TwoF_tail_card_six_or_more_half K hK ε hε
  refine ⟨max D4 D6, fun D hD PP hPP g hg hA => ?_⟩
  have h4' := h4 D (le_trans (le_max_left _ _) hD) PP hPP g hg hA
  have h6' := h6 D (le_trans (le_max_right _ _) hD) PP hPP g hg hA
  have hsplit : ∀ q : ℕ,
      ∑ T ∈ (PP.filter (fun p => q < p)).powerset.filter (fun T =>
          (rosserUpper118TwoI D T ∧ Even T.card ∧
            D ≤ ((∏ p ∈ T, p : ℕ) : ℝ) * (q : ℝ) ^ 3) ∧ T ≠ ∅ ∧ T.card ≠ 2),
          ∏ p ∈ T, g p
      = (∑ T ∈ (PP.filter (fun p => q < p)).powerset.filter (fun T =>
          (rosserUpper118TwoI D T ∧ Even T.card ∧
            D ≤ ((∏ p ∈ T, p : ℕ) : ℝ) * (q : ℝ) ^ 3) ∧ T ≠ ∅ ∧ T.card = 4),
          ∏ p ∈ T, g p)
        + (∑ T ∈ (PP.filter (fun p => q < p)).powerset.filter (fun T =>
          (rosserUpper118TwoI D T ∧ Even T.card ∧
            D ≤ ((∏ p ∈ T, p : ℕ) : ℝ) * (q : ℝ) ^ 3) ∧
              T ≠ ∅ ∧ T.card ≠ 2 ∧ T.card ≠ 4), ∏ p ∈ T, g p) := by
    intro q
    let S := (PP.filter (fun p => q < p)).powerset.filter (fun T =>
      (rosserUpper118TwoI D T ∧ Even T.card ∧
        D ≤ ((∏ p ∈ T, p : ℕ) : ℝ) * (q : ℝ) ^ 3) ∧ T ≠ ∅ ∧ T.card ≠ 2)
    have h1 : (∑ T ∈ (PP.filter (fun p => q < p)).powerset.filter (fun T =>
          (rosserUpper118TwoI D T ∧ Even T.card ∧
            D ≤ ((∏ p ∈ T, p : ℕ) : ℝ) * (q : ℝ) ^ 3) ∧ T ≠ ∅ ∧ T.card ≠ 2),
          ∏ p ∈ T, g p) = ∑ T ∈ S, ∏ p ∈ T, g p := rfl
    rw [h1]
    rw [show (∑ T ∈ S, ∏ p ∈ T, g p)
        = (∑ T ∈ S.filter (fun T => T.card = 4), ∏ p ∈ T, g p)
          + (∑ T ∈ S.filter (fun T => ¬ T.card = 4), ∏ p ∈ T, g p) from
      (Finset.sum_filter_add_sum_filter_not S (fun T => T.card = 4)
        (fun T => ∏ p ∈ T, g p)).symm]
    congr 1
    · apply Finset.sum_congr
      · ext T
        simp only [S, Finset.mem_filter]
        have h42 : T.card = 4 → T.card ≠ 2 := by omega
        tauto
      · intro T _
        rfl
    · apply Finset.sum_congr
      · ext T
        simp only [S, Finset.mem_filter]
        tauto
      · intro T _
        rfl
  have hsum : (∑ q ∈ PP, (∏ p ∈ PP.filter (fun p => p < q), (1 - g p)) * g q *
        ∑ T ∈ (PP.filter (fun p => q < p)).powerset.filter (fun T =>
          (rosserUpper118TwoI D T ∧ Even T.card ∧
            D ≤ ((∏ p ∈ T, p : ℕ) : ℝ) * (q : ℝ) ^ 3) ∧ T ≠ ∅ ∧ T.card ≠ 2),
          ∏ p ∈ T, g p)
      = (∑ q ∈ PP, (∏ p ∈ PP.filter (fun p => p < q), (1 - g p)) * g q *
          ∑ T ∈ (PP.filter (fun p => q < p)).powerset.filter (fun T =>
            (rosserUpper118TwoI D T ∧ Even T.card ∧
              D ≤ ((∏ p ∈ T, p : ℕ) : ℝ) * (q : ℝ) ^ 3) ∧ T ≠ ∅ ∧ T.card = 4),
            ∏ p ∈ T, g p)
        + (∑ q ∈ PP, (∏ p ∈ PP.filter (fun p => p < q), (1 - g p)) * g q *
          ∑ T ∈ (PP.filter (fun p => q < p)).powerset.filter (fun T =>
            (rosserUpper118TwoI D T ∧ Even T.card ∧
              D ≤ ((∏ p ∈ T, p : ℕ) : ℝ) * (q : ℝ) ^ 3) ∧
                T ≠ ∅ ∧ T.card ≠ 2 ∧ T.card ≠ 4), ∏ p ∈ T, g p) := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro q _
    rw [hsplit q, mul_add]
  rw [hsum]
  calc
    _ ≤ (∏ p ∈ PP, (1 - g p)) *
          ((Real.exp Real.eulerMascheroniConstant - 3 / 2 + ε - 1 / 8) / 2) +
        (∏ p ∈ PP, (1 - g p)) *
          ((Real.exp Real.eulerMascheroniConstant - 3 / 2 + ε - 1 / 8) / 2) :=
      add_le_add h4' h6'
    _ = (∏ p ∈ PP, (1 - g p)) *
          (Real.exp Real.eulerMascheroniConstant - 3 / 2 + ε - 1 / 8) := by ring

end LeanLab.Cai2002
