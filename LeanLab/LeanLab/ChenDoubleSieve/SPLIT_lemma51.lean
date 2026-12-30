import LeanLab.ChenDoubleSieve.Burst8P2

noncomputable section
open Real Set MeasureTheory
namespace LeanLab.ChenDoubleSieve.Burst8P2
open Wu04Functional
open Wu04Integral (sigma0)

/-- LEAF: Step one bounds the weighted correction inequality on the lower-s regime,
with a positive approximation error left for the final limit step. -/
theorem leaf_lemma51_lower_q6 {F f ω : ℝ → ℝ} (hF : IsLinearSieve F f) (hω : IsBuchstab ω) :
    ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ δ : ℝ, 0 < δ → δ < δ₀ → ∀ H h : ℝ → ℝ,
      RepresentsCorrections F f δ H h → ∀ s sp : ℝ,
      2 ≤ s → s ≤ 5 / 2 → s ≤ 3 → 3 ≤ sp → sp ≤ 5 → 2 ≤ sp - sp / s →
      ∀ ε : ℝ, 0 < ε →
        Psi1 ω s sp + 1 / 2 * (∫ t in (1 - 1 / s)..(1 - 1 / sp), h (sp * t) / (t * (1 - t))) +
          H sp ≤ H s + ε := by
  sorry

/-- LEAF: Step two bounds the weighted correction inequality on the upper-s regime,
with the same positive approximation error left for the final limit step. -/
theorem leaf_lemma51_upper_q6 {F f ω : ℝ → ℝ} (hF : IsLinearSieve F f) (hω : IsBuchstab ω) :
    ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ δ : ℝ, 0 < δ → δ < δ₀ → ∀ H h : ℝ → ℝ,
      RepresentsCorrections F f δ H h → ∀ s sp : ℝ,
      2 ≤ s → 5 / 2 ≤ s → s ≤ 3 → 3 ≤ sp → sp ≤ 5 → 2 ≤ sp - sp / s →
      ∀ ε : ℝ, 0 < ε →
        Psi1 ω s sp + 1 / 2 * (∫ t in (1 - 1 / s)..(1 - 1 / sp), h (sp * t) / (t * (1 - t))) +
          H sp ≤ H s + ε := by
  sorry

/-- Domain coverage for the two approximation regimes. -/
private theorem lemma51_admissible_cases_q6 {s sp : ℝ} (hp : Admissible3 s sp) :
    (2 ≤ s ∧ s ≤ 5 / 2 ∧ s ≤ 3 ∧ 3 ≤ sp ∧ sp ≤ 5 ∧ 2 ≤ sp - sp / s) ∨
    (2 ≤ s ∧ 5 / 2 ≤ s ∧ s ≤ 3 ∧ 3 ≤ sp ∧ sp ≤ 5 ∧ 2 ≤ sp - sp / s) := by
  obtain ⟨hs2, hs3, hsp3, hsp5, hss⟩ := hp
  by_cases hs : s ≤ 5 / 2
  · exact Or.inl ⟨hs2, hs, hs3, hsp3, hsp5, hss⟩
  · exact Or.inr ⟨hs2, le_of_lt (lt_of_not_ge hs), hs3, hsp3, hsp5, hss⟩

private theorem le_of_forall_pos_le_add_real_q6 {a b : ℝ}
    (h : ∀ ε : ℝ, 0 < ε → a ≤ b + ε) : a ≤ b := by
  by_contra hba
  have hab : b < a := lt_of_not_ge hba
  have hpos : 0 < (a - b) / 2 := by linarith
  have hh := h ((a - b) / 2) hpos
  linarith

/-- Assembly of the two regime estimates, followed by removal of the positive error. -/
theorem lemma51_split {F f ω : ℝ → ℝ} (hF : IsLinearSieve F f) (hω : IsBuchstab ω) : ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ δ : ℝ, 0 < δ → δ < δ₀ → ∀ H h : ℝ → ℝ, RepresentsCorrections F f δ H h → ∀ s sp : ℝ, Admissible3 s sp → Psi1 ω s sp + 1 / 2 * (∫ t in (1 - 1 / s)..(1 - 1 / sp), h (sp * t) / (t * (1 - t))) + H sp ≤ H s := by
  obtain ⟨dl, hdl, hl⟩ := leaf_lemma51_lower_q6 hF hω
  obtain ⟨dh, hdh, hu⟩ := leaf_lemma51_upper_q6 hF hω
  refine ⟨min dl dh, lt_min hdl hdh, ?_⟩
  intro δ hδ hδmin H h hR s sp hp
  have hdl' : δ < dl := hδmin.trans_le (min_le_left _ _)
  have hdh' : δ < dh := hδmin.trans_le (min_le_right _ _)
  apply le_of_forall_pos_le_add_real_q6
  intro ε hε
  rcases lemma51_admissible_cases_q6 hp with hlow | hhigh
  · obtain ⟨hs2, hs25, hs3, hsp3, hsp5, hss⟩ := hlow
    exact hl δ hδ hdl' H h hR s sp hs2 hs25 hs3 hsp3 hsp5 hss ε hε
  · obtain ⟨hs2, hs25, hs3, hsp3, hsp5, hss⟩ := hhigh
    exact hu δ hδ hdh' H h hR s sp hs2 hs25 hs3 hsp3 hsp5 hss ε hε

end LeanLab.ChenDoubleSieve.Burst8P2
