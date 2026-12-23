import LeanLab.Cai2002.Split118SieveTwoFirst

open Finset Real

noncomputable section
namespace LeanLab.Cai2002

open Classical in
/-- LEAF: the contribution to the chain sum of the nonempty even chains of cardinality two,
bounded by a fixed fraction of the product V(PP). -/
theorem leaf118TwoF_tail_card_two (K : ℝ) (hK : 0 < K) (ε : ℝ) (hε : 0 < ε) :
    ∃ D0 : ℝ, ∀ D : ℝ, D0 ≤ D → ∀ PP : Finset ℕ,
      (∀ p ∈ PP, p.Prime ∧ (p : ℝ) < Real.sqrt D) →
      ∀ g : ℕ → ℝ, (∀ p ∈ PP, 0 ≤ g p ∧ g p < 1) →
      (∀ w z' : ℝ, 2 ≤ w → w < z' → z' ≤ Real.sqrt D →
        ∏ p ∈ PP.filter (fun p : ℕ => w ≤ (p : ℝ) ∧ (p : ℝ) < z'), (1 - g p)⁻¹ ≤
          Real.log z' / Real.log w * (1 + K / Real.log w)) →
      ∑ q ∈ PP, (∏ p ∈ PP.filter (fun p => p < q), (1 - g p)) * g q *
          ∑ T ∈ (PP.filter (fun p => q < p)).powerset.filter (fun T =>
            (rosserUpper118TwoI D T ∧ Even T.card ∧
              D ≤ ((∏ p ∈ T, p : ℕ) : ℝ) * (q : ℝ) ^ 3) ∧ T ≠ ∅ ∧ T.card = 2),
            ∏ p ∈ T, g p ≤
        (∏ p ∈ PP, (1 - g p)) * (1 / 8) := by
  refine ⟨0, ?_⟩
  intro D hD PP hPP g hg hA
  have hineq :
    (∑ q ∈ PP,
        (∏ p ∈ PP.filter (fun p => p < q), (1 - g p)) * g q *
          ∑ T ∈
              (PP.filter (fun p => q < p)).powerset.filter
                (fun T =>
                  (rosserUpper118TwoI D T ∧ Even T.card ∧
                    D ≤ ((∏ p ∈ T, p : ℕ) : ℝ) * (q : ℝ) ^ 3) ∧ T ≠ ∅ ∧
                    T.card = 2),
            ∏ p ∈ T, g p) ≤ (∏ p ∈ PP, (1 - g p)) * (1 / 8) := by
    sorry
  exact hineq

open Classical in
/-- LEAF: the contribution to the chain sum of the nonempty even chains whose cardinality
is not two, bounded by the remaining constant fraction of the product V(PP). -/
theorem leaf118TwoF_tail_card_ne_two (K : ℝ) (hK : 0 < K) (ε : ℝ) (hε : 0 < ε) :
    ∃ D0 : ℝ, ∀ D : ℝ, D0 ≤ D → ∀ PP : Finset ℕ,
      (∀ p ∈ PP, p.Prime ∧ (p : ℝ) < Real.sqrt D) →
      ∀ g : ℕ → ℝ, (∀ p ∈ PP, 0 ≤ g p ∧ g p < 1) →
      (∀ w z' : ℝ, 2 ≤ w → w < z' → z' ≤ Real.sqrt D →
        ∏ p ∈ PP.filter (fun p : ℕ => w ≤ (p : ℝ) ∧ (p : ℝ) < z'), (1 - g p)⁻¹ ≤
          Real.log z' / Real.log w * (1 + K / Real.log w)) →
      ∑ q ∈ PP, (∏ p ∈ PP.filter (fun p => p < q), (1 - g p)) * g q *
          ∑ T ∈ (PP.filter (fun p => q < p)).powerset.filter (fun T =>
            (rosserUpper118TwoI D T ∧ Even T.card ∧
              D ≤ ((∏ p ∈ T, p : ℕ) : ℝ) * (q : ℝ) ^ 3) ∧ T ≠ ∅ ∧ T.card ≠ 2),
            ∏ p ∈ T, g p ≤
        (∏ p ∈ PP, (1 - g p)) *
          (Real.exp Real.eulerMascheroniConstant - 3 / 2 + ε - 1 / 8) := by
  refine ⟨0, ?_⟩
  intro D hD PP hPP g hg hA
  sorry

open Classical in
/-- Assembly of the two cardinality pieces into the exact target statement. -/
theorem leaf118TwoF_tail_split (K : ℝ) (hK : 0 < K) (ε : ℝ) (hε : 0 < ε) :
    ∃ D0 : ℝ, ∀ D : ℝ, D0 ≤ D → ∀ PP : Finset ℕ,
      (∀ p ∈ PP, p.Prime ∧ (p : ℝ) < Real.sqrt D) →
      ∀ g : ℕ → ℝ, (∀ p ∈ PP, 0 ≤ g p ∧ g p < 1) →
      (∀ w z' : ℝ, 2 ≤ w → w < z' → z' ≤ Real.sqrt D →
        ∏ p ∈ PP.filter (fun p : ℕ => w ≤ (p : ℝ) ∧ (p : ℝ) < z'), (1 - g p)⁻¹ ≤
          Real.log z' / Real.log w * (1 + K / Real.log w)) →
      ∑ q ∈ PP, (∏ p ∈ PP.filter (fun p => p < q), (1 - g p)) * g q *
          ∑ T ∈ (PP.filter (fun p => q < p)).powerset.filter (fun T => (rosserUpper118TwoI D T ∧
            Even T.card ∧ D ≤ ((∏ p ∈ T, p : ℕ) : ℝ) * (q : ℝ) ^ 3) ∧ T ≠ ∅), ∏ p ∈ T, g p ≤
        (∏ p ∈ PP, (1 - g p)) * (Real.exp Real.eulerMascheroniConstant - 3 / 2 + ε) := by
  obtain ⟨D1, h1⟩ := leaf118TwoF_tail_card_two K hK ε hε
  obtain ⟨D2, h2⟩ := leaf118TwoF_tail_card_ne_two K hK ε hε
  refine ⟨max D1 D2, fun D hD PP hPP g hg hA => ?_⟩
  have h1' := h1 D (le_trans (le_max_left _ _) hD) PP hPP g hg hA
  have h2' := h2 D (le_trans (le_max_right _ _) hD) PP hPP g hg hA
  have hsplit : ∀ q : ℕ,
      ∑ T ∈ (PP.filter (fun p => q < p)).powerset.filter (fun T =>
          (rosserUpper118TwoI D T ∧ Even T.card ∧
            D ≤ ((∏ p ∈ T, p : ℕ) : ℝ) * (q : ℝ) ^ 3) ∧ T ≠ ∅), ∏ p ∈ T, g p
      = (∑ T ∈ (PP.filter (fun p => q < p)).powerset.filter (fun T =>
          (rosserUpper118TwoI D T ∧ Even T.card ∧
            D ≤ ((∏ p ∈ T, p : ℕ) : ℝ) * (q : ℝ) ^ 3) ∧ T ≠ ∅ ∧ T.card = 2), ∏ p ∈ T, g p)
        + (∑ T ∈ (PP.filter (fun p => q < p)).powerset.filter (fun T =>
          (rosserUpper118TwoI D T ∧ Even T.card ∧
            D ≤ ((∏ p ∈ T, p : ℕ) : ℝ) * (q : ℝ) ^ 3) ∧ T ≠ ∅ ∧ T.card ≠ 2), ∏ p ∈ T, g p) := by
    intro q
    let S := (PP.filter (fun p => q < p)).powerset.filter (fun T =>
      (rosserUpper118TwoI D T ∧ Even T.card ∧
        D ≤ ((∏ p ∈ T, p : ℕ) : ℝ) * (q : ℝ) ^ 3) ∧ T ≠ ∅)
    have h1 : (∑ T ∈ (PP.filter (fun p => q < p)).powerset.filter (fun T =>
          (rosserUpper118TwoI D T ∧ Even T.card ∧
            D ≤ ((∏ p ∈ T, p : ℕ) : ℝ) * (q : ℝ) ^ 3) ∧ T ≠ ∅), ∏ p ∈ T, g p)
        = ∑ T ∈ S, ∏ p ∈ T, g p := rfl
    rw [h1]
    rw [show (∑ T ∈ S, ∏ p ∈ T, g p)
        = (∑ T ∈ S.filter (fun T => T.card = 2), ∏ p ∈ T, g p)
          + (∑ T ∈ S.filter (fun T => ¬ T.card = 2), ∏ p ∈ T, g p) from
      (Finset.sum_filter_add_sum_filter_not S (fun T => T.card = 2)
        (fun T => ∏ p ∈ T, g p)).symm]
    congr 1
    · apply Finset.sum_congr
      · ext T; simp only [S, Finset.mem_filter]; tauto
      · intro T _; rfl
    · apply Finset.sum_congr
      · ext T; simp only [S, Finset.mem_filter]; tauto
      · intro T _; rfl
  have hsum : (∑ q ∈ PP, (∏ p ∈ PP.filter (fun p => p < q), (1 - g p)) * g q *
        ∑ T ∈ (PP.filter (fun p => q < p)).powerset.filter (fun T =>
            (rosserUpper118TwoI D T ∧ Even T.card ∧
              D ≤ ((∏ p ∈ T, p : ℕ) : ℝ) * (q : ℝ) ^ 3) ∧ T ≠ ∅), ∏ p ∈ T, g p)
      = (∑ q ∈ PP, (∏ p ∈ PP.filter (fun p => p < q), (1 - g p)) * g q *
          ∑ T ∈ (PP.filter (fun p => q < p)).powerset.filter (fun T =>
            (rosserUpper118TwoI D T ∧ Even T.card ∧
              D ≤ ((∏ p ∈ T, p : ℕ) : ℝ) * (q : ℝ) ^ 3) ∧ T ≠ ∅ ∧ T.card = 2), ∏ p ∈ T, g p)
        + (∑ q ∈ PP, (∏ p ∈ PP.filter (fun p => p < q), (1 - g p)) * g q *
          ∑ T ∈ (PP.filter (fun p => q < p)).powerset.filter (fun T =>
            (rosserUpper118TwoI D T ∧ Even T.card ∧
              D ≤ ((∏ p ∈ T, p : ℕ) : ℝ) * (q : ℝ) ^ 3) ∧ T ≠ ∅ ∧ T.card ≠ 2), ∏ p ∈ T, g p) := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro q _
    rw [hsplit q, mul_add]
  rw [hsum]
  have hV : 0 ≤ ∏ p ∈ PP, (1 - g p) := Finset.prod_nonneg (fun p hp => by
    have := (hg p hp).2; linarith)
  have hadd := add_le_add h1' h2'
  have hlin : (∏ p ∈ PP, (1 - g p)) * (1 / 8) +
      (∏ p ∈ PP, (1 - g p)) * (Real.exp Real.eulerMascheroniConstant - 3 / 2 + ε - 1 / 8)
      = (∏ p ∈ PP, (1 - g p)) * (Real.exp Real.eulerMascheroniConstant - 3 / 2 + ε) := by ring
  linarith

end LeanLab.Cai2002
