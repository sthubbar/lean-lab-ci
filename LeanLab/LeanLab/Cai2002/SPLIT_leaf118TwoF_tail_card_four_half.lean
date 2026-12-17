import LeanLab.Cai2002.SPLIT_leaf118TwoF_tail_card_ne_two

open Finset Real

noncomputable section
namespace LeanLab.Cai2002

open Classical in
/-- LEAF: Approximate the exact rank-five chain sum by its sorted logarithmic simplex integral, reserving half of epsilon for the approximation error. -/
theorem leaf118TwoF_card_four_simplex_approx (K : ℝ) (hK : 0 < K) (ε : ℝ) (hε : 0 < ε) :
    let F : ℝ := (1 / 2) *
      (∫ t1 : ℝ, ∫ t2 : ℝ, ∫ t3 : ℝ, ∫ t4 : ℝ, ∫ t5 : ℝ,
        if 0 < t5 ∧ t5 < t4 ∧ t4 < t3 ∧ t3 < t2 ∧ t2 < t1 ∧ t1 < 1 / 2 ∧
            3 * t1 < 1 ∧ t1 + t2 + 3 * t3 < 1 ∧
            1 < t1 + t2 + t3 + t4 + 3 * t5 then
          (t1 * t2 * t3 * t4 * t5 ^ 2)⁻¹
        else 0);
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
        (∏ p ∈ PP, (1 - g p)) * (F + ε / 2) := by
  sorry

open Classical in
/-- LEAF: Estimate the sorted five-variable logarithmic simplex integral by the part of the requested constant that does not involve epsilon. -/
theorem leaf118TwoF_card_four_simplex_budget :
    let F : ℝ := (1 / 2) *
      (∫ t1 : ℝ, ∫ t2 : ℝ, ∫ t3 : ℝ, ∫ t4 : ℝ, ∫ t5 : ℝ,
        if 0 < t5 ∧ t5 < t4 ∧ t4 < t3 ∧ t3 < t2 ∧ t2 < t1 ∧ t1 < 1 / 2 ∧
            3 * t1 < 1 ∧ t1 + t2 + 3 * t3 < 1 ∧
            1 < t1 + t2 + t3 + t4 + 3 * t5 then
          (t1 * t2 * t3 * t4 * t5 ^ 2)⁻¹
        else 0);
    F ≤ (Real.exp Real.eulerMascheroniConstant - 3 / 2 - 1 / 8) / 2 := by
  sorry

open Classical in
/-- Assembly of the rank-five simplex approximation and its numerical budget. -/
theorem leaf118TwoF_tail_card_four_half_split (K : ℝ) (hK : 0 < K) (ε : ℝ) (hε : 0 < ε) : ∃ D0 : ℝ, ∀ D : ℝ, D0 ≤ D → ∀ PP : Finset ℕ, (∀ p ∈ PP, p.Prime ∧ (p : ℝ) < Real.sqrt D) → ∀ g : ℕ → ℝ, (∀ p ∈ PP, 0 ≤ g p ∧ g p < 1) → (∀ w z' : ℝ, 2 ≤ w → w < z' → z' ≤ Real.sqrt D → ∏ p ∈ PP.filter (fun p : ℕ => w ≤ (p : ℝ) ∧ (p : ℝ) < z'), (1 - g p)⁻¹ ≤ Real.log z' / Real.log w * (1 + K / Real.log w)) → ∑ q ∈ PP, (∏ p ∈ PP.filter (fun p => p < q), (1 - g p)) * g q * ∑ T ∈ (PP.filter (fun p => q < p)).powerset.filter (fun T => (rosserUpper118TwoI D T ∧ Even T.card ∧ D ≤ ((∏ p ∈ T, p : ℕ) : ℝ) * (q : ℝ) ^ 3) ∧ T ≠ ∅ ∧ T.card = 4), ∏ p ∈ T, g p ≤ (∏ p ∈ PP, (1 - g p)) * ((Real.exp Real.eulerMascheroniConstant - 3 / 2 + ε - 1 / 8) / 2) := by
  obtain ⟨D0, h0⟩ := leaf118TwoF_card_four_simplex_approx K hK ε hε
  have hnum := leaf118TwoF_card_four_simplex_budget
  refine ⟨D0, fun D hD PP hPP g hg hA => ?_⟩
  have hmain := h0 D hD PP hPP g hg hA
  have hV : 0 ≤ ∏ p ∈ PP, (1 - g p) := Finset.prod_nonneg (fun p hp => by
    have := (hg p hp).2
    linarith)
  have hmul := mul_le_mul_of_nonneg_left (add_le_add_left hnum (ε / 2)) hV
  calc
    _ ≤ (∏ p ∈ PP, (1 - g p)) *
        (((Real.exp Real.eulerMascheroniConstant - 3 / 2 - 1 / 8) / 2) + ε / 2) :=
      hmain.trans hmul
    _ = _ := by ring

end LeanLab.Cai2002
