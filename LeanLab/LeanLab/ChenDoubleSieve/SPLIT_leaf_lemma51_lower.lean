import LeanLab.ChenDoubleSieve.SPLIT_lemma51

/-!
# Split of `ChenDoubleSieve/SPLIT_lemma51.leaf_lemma51_lower`

The lower-regime estimate is split into four leaves according to where the
parameters `s` and `sp` fall relative to `9 / 4` and `4`. The assembly takes
the minimum of the four thresholds and performs the finite case split.
AI wrote this Lean code. Binary Goldbach is OPEN.
-/

noncomputable section
open Real Set MeasureTheory
namespace LeanLab.ChenDoubleSieve.Burst8P2
open Wu04Functional
open Wu04Integral (sigma0)

/-- LEAF: the lower-regime estimate restricted to `s ≤ 9 / 4` and `sp ≤ 4`;
this is the low-low corner of the parameter region. -/
theorem leaf_lower_s_low_sp_low {F f ω : ℝ → ℝ} (hF : IsLinearSieve F f) (hω : IsBuchstab ω) :
    ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ δ : ℝ, 0 < δ → δ < δ₀ → ∀ H h : ℝ → ℝ,
      RepresentsCorrections F f δ H h → ∀ s sp : ℝ,
      2 ≤ s → s ≤ 5 / 2 → s ≤ 3 → 3 ≤ sp → sp ≤ 5 → 2 ≤ sp - sp / s →
      s ≤ 9 / 4 → sp ≤ 4 →
      ∀ ε : ℝ, 0 < ε →
        Psi1 ω s sp + 1 / 2 * (∫ t in (1 - 1 / s)..(1 - 1 / sp), h (sp * t) / (t * (1 - t))) +
          H sp ≤ H s + ε := by
  sorry

/-- LEAF: the lower-regime estimate restricted to `s ≤ 9 / 4` and `4 ≤ sp`;
this is the low-high corner of the parameter region. -/
theorem leaf_lower_s_low_sp_high {F f ω : ℝ → ℝ} (hF : IsLinearSieve F f) (hω : IsBuchstab ω) :
    ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ δ : ℝ, 0 < δ → δ < δ₀ → ∀ H h : ℝ → ℝ,
      RepresentsCorrections F f δ H h → ∀ s sp : ℝ,
      2 ≤ s → s ≤ 5 / 2 → s ≤ 3 → 3 ≤ sp → sp ≤ 5 → 2 ≤ sp - sp / s →
      s ≤ 9 / 4 → 4 ≤ sp →
      ∀ ε : ℝ, 0 < ε →
        Psi1 ω s sp + 1 / 2 * (∫ t in (1 - 1 / s)..(1 - 1 / sp), h (sp * t) / (t * (1 - t))) +
          H sp ≤ H s + ε := by
  sorry

/-- LEAF: the lower-regime estimate restricted to `9 / 4 ≤ s` and `sp ≤ 4`;
this is the high-low corner of the parameter region. -/
theorem leaf_lower_s_high_sp_low {F f ω : ℝ → ℝ} (hF : IsLinearSieve F f) (hω : IsBuchstab ω) :
    ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ δ : ℝ, 0 < δ → δ < δ₀ → ∀ H h : ℝ → ℝ,
      RepresentsCorrections F f δ H h → ∀ s sp : ℝ,
      2 ≤ s → s ≤ 5 / 2 → s ≤ 3 → 3 ≤ sp → sp ≤ 5 → 2 ≤ sp - sp / s →
      9 / 4 ≤ s → sp ≤ 4 →
      ∀ ε : ℝ, 0 < ε →
        Psi1 ω s sp + 1 / 2 * (∫ t in (1 - 1 / s)..(1 - 1 / sp), h (sp * t) / (t * (1 - t))) +
          H sp ≤ H s + ε := by
  sorry

/-- LEAF: the lower-regime estimate restricted to `9 / 4 ≤ s` and `4 ≤ sp`;
this is the high-high corner of the parameter region. -/
theorem leaf_lower_s_high_sp_high {F f ω : ℝ → ℝ} (hF : IsLinearSieve F f) (hω : IsBuchstab ω) :
    ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ δ : ℝ, 0 < δ → δ < δ₀ → ∀ H h : ℝ → ℝ,
      RepresentsCorrections F f δ H h → ∀ s sp : ℝ,
      2 ≤ s → s ≤ 5 / 2 → s ≤ 3 → 3 ≤ sp → sp ≤ 5 → 2 ≤ sp - sp / s →
      9 / 4 ≤ s → 4 ≤ sp →
      ∀ ε : ℝ, 0 < ε →
        Psi1 ω s sp + 1 / 2 * (∫ t in (1 - 1 / s)..(1 - 1 / sp), h (sp * t) / (t * (1 - t))) +
          H sp ≤ H s + ε := by
  sorry

/-- Assembly of `ChenDoubleSieve/SPLIT_lemma51.leaf_lemma51_lower` from the four
corner leaves by a case split on `s ≤ 9 / 4` and `sp ≤ 4`. -/
theorem leaf_lemma51_lower_split {F f ω : ℝ → ℝ} (hF : IsLinearSieve F f) (hω : IsBuchstab ω) : ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ δ : ℝ, 0 < δ → δ < δ₀ → ∀ H h : ℝ → ℝ, RepresentsCorrections F f δ H h → ∀ s sp : ℝ, 2 ≤ s → s ≤ 5 / 2 → s ≤ 3 → 3 ≤ sp → sp ≤ 5 → 2 ≤ sp - sp / s → ∀ ε : ℝ, 0 < ε → Psi1 ω s sp + 1 / 2 * (∫ t in (1 - 1 / s)..(1 - 1 / sp), h (sp * t) / (t * (1 - t))) + H sp ≤ H s + ε := by
  obtain ⟨d1, hd1, h1⟩ := leaf_lower_s_low_sp_low hF hω
  obtain ⟨d2, hd2, h2⟩ := leaf_lower_s_low_sp_high hF hω
  obtain ⟨d3, hd3, h3⟩ := leaf_lower_s_high_sp_low hF hω
  obtain ⟨d4, hd4, h4⟩ := leaf_lower_s_high_sp_high hF hω
  refine ⟨min (min d1 d2) (min d3 d4),
    lt_min (lt_min hd1 hd2) (lt_min hd3 hd4), ?_⟩
  intro δ hδ hδmin H h hR s sp hs2 hs52 hs3 hsp3 hsp5 hss ε hε
  have h1' : δ < d1 := hδmin.trans_le ((min_le_left _ _).trans (min_le_left _ _))
  have h2' : δ < d2 := hδmin.trans_le ((min_le_left _ _).trans (min_le_right _ _))
  have h3' : δ < d3 := hδmin.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have h4' : δ < d4 := hδmin.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  by_cases hs : s ≤ 9 / 4
  · by_cases hsp : sp ≤ 4
    · exact h1 δ hδ h1' H h hR s sp hs2 hs52 hs3 hsp3 hsp5 hss hs hsp ε hε
    · have hsp' : 4 ≤ sp := le_of_lt (lt_of_not_ge hsp)
      exact h2 δ hδ h2' H h hR s sp hs2 hs52 hs3 hsp3 hsp5 hss hs hsp' ε hε
  · have hs' : 9 / 4 ≤ s := le_of_lt (lt_of_not_ge hs)
    by_cases hsp : sp ≤ 4
    · exact h3 δ hδ h3' H h hR s sp hs2 hs52 hs3 hsp3 hsp5 hss hs' hsp ε hε
    · have hsp' : 4 ≤ sp := le_of_lt (lt_of_not_ge hsp)
      exact h4 δ hδ h4' H h hR s sp hs2 hs52 hs3 hsp3 hsp5 hss hs' hsp' ε hε

end LeanLab.ChenDoubleSieve.Burst8P2
