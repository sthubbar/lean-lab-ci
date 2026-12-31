import LeanLab.ChenDoubleSieve.Burst8P2

noncomputable section
open Real Set MeasureTheory
namespace LeanLab.ChenDoubleSieve.Burst8P2
open Wu04Functional
open Wu04Integral (sigma0)

/-- LEAF. Step one of the domain split: the correction inequality for `h`
with parameters `s` in the interval from `2` to `3`, and `sp` from `s` up
to `10`. -/
theorem leaf_h_interval_2_p7x3q {F f : ℝ → ℝ} (hF : IsLinearSieve F f) :
    ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ δ : ℝ, 0 < δ → δ < δ₀ → ∀ H h : ℝ → ℝ,
      RepresentsCorrections F f δ H h → ∀ s sp : ℝ, 2 ≤ s → s ≤ 3 → s ≤ sp → sp ≤ 10 →
        h sp + (∫ t in (s - 1)..(sp - 1), H t / t) ≤ h s := by
  sorry

/-- LEAF. Step two of the domain split: the correction inequality for `h`
with parameters `s` in the interval from `3` to `4`, and `sp` from `s` up
to `10`. -/
theorem leaf_h_interval_3_p7x3q {F f : ℝ → ℝ} (hF : IsLinearSieve F f) :
    ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ δ : ℝ, 0 < δ → δ < δ₀ → ∀ H h : ℝ → ℝ,
      RepresentsCorrections F f δ H h → ∀ s sp : ℝ, 3 ≤ s → s ≤ 4 → s ≤ sp → sp ≤ 10 →
        h sp + (∫ t in (s - 1)..(sp - 1), H t / t) ≤ h s := by
  sorry

/-- LEAF. Step three of the domain split: the correction inequality for `h`
with parameters `s` in the interval from `4` to `5`, and `sp` from `s` up
to `10`. -/
theorem leaf_h_interval_4_p7x3q {F f : ℝ → ℝ} (hF : IsLinearSieve F f) :
    ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ δ : ℝ, 0 < δ → δ < δ₀ → ∀ H h : ℝ → ℝ,
      RepresentsCorrections F f δ H h → ∀ s sp : ℝ, 4 ≤ s → s ≤ 5 → s ≤ sp → sp ≤ 10 →
        h sp + (∫ t in (s - 1)..(sp - 1), H t / t) ≤ h s := by
  sorry

/-- LEAF. Step four of the domain split: the correction inequality for `h`
with parameters `s` in the interval from `5` to `6`, and `sp` from `s` up
to `10`. -/
theorem leaf_h_interval_5_p7x3q {F f : ℝ → ℝ} (hF : IsLinearSieve F f) :
    ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ δ : ℝ, 0 < δ → δ < δ₀ → ∀ H h : ℝ → ℝ,
      RepresentsCorrections F f δ H h → ∀ s sp : ℝ, 5 ≤ s → s ≤ 6 → s ≤ sp → sp ≤ 10 →
        h sp + (∫ t in (s - 1)..(sp - 1), H t / t) ≤ h s := by
  sorry

/-- LEAF. Step five of the domain split: the correction inequality for `h`
with parameters `s` in the interval from `6` to `7`, and `sp` from `s` up
to `10`. -/
theorem leaf_h_interval_6_p7x3q {F f : ℝ → ℝ} (hF : IsLinearSieve F f) :
    ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ δ : ℝ, 0 < δ → δ < δ₀ → ∀ H h : ℝ → ℝ,
      RepresentsCorrections F f δ H h → ∀ s sp : ℝ, 6 ≤ s → s ≤ 7 → s ≤ sp → sp ≤ 10 →
        h sp + (∫ t in (s - 1)..(sp - 1), H t / t) ≤ h s := by
  sorry

/-- LEAF. Step six of the domain split: the correction inequality for `h`
with parameters `s` in the interval from `7` to `8`, and `sp` from `s` up
to `10`. -/
theorem leaf_h_interval_7_p7x3q {F f : ℝ → ℝ} (hF : IsLinearSieve F f) :
    ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ δ : ℝ, 0 < δ → δ < δ₀ → ∀ H h : ℝ → ℝ,
      RepresentsCorrections F f δ H h → ∀ s sp : ℝ, 7 ≤ s → s ≤ 8 → s ≤ sp → sp ≤ 10 →
        h sp + (∫ t in (s - 1)..(sp - 1), H t / t) ≤ h s := by
  sorry

/-- LEAF. Step seven of the domain split: the correction inequality for `h`
with parameters `s` in the interval from `8` to `9`, and `sp` from `s` up
to `10`. -/
theorem leaf_h_interval_8_p7x3q {F f : ℝ → ℝ} (hF : IsLinearSieve F f) :
    ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ δ : ℝ, 0 < δ → δ < δ₀ → ∀ H h : ℝ → ℝ,
      RepresentsCorrections F f δ H h → ∀ s sp : ℝ, 8 ≤ s → s ≤ 9 → s ≤ sp → sp ≤ 10 →
        h sp + (∫ t in (s - 1)..(sp - 1), H t / t) ≤ h s := by
  sorry

/-- LEAF. Step eight of the domain split: the correction inequality for `h`
with parameters `s` in the interval from `9` to `10`, and `sp` from `s` up
to `10`. -/
theorem leaf_h_interval_9_p7x3q {F f : ℝ → ℝ} (hF : IsLinearSieve F f) :
    ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ δ : ℝ, 0 < δ → δ < δ₀ → ∀ H h : ℝ → ℝ,
      RepresentsCorrections F f δ H h → ∀ s sp : ℝ, 9 ≤ s → s ≤ 10 → s ≤ sp → sp ≤ 10 →
        h sp + (∫ t in (s - 1)..(sp - 1), H t / t) ≤ h s := by
  sorry

/-- Assembly of the proposition from the eight interval leaves by a common
threshold and a case split on the interval containing `s`. -/
theorem proposition2_h_split {F f : ℝ → ℝ} (hF : IsLinearSieve F f) :
    ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ δ : ℝ, 0 < δ → δ < δ₀ → ∀ H h : ℝ → ℝ,
      RepresentsCorrections F f δ H h → ∀ s sp : ℝ, 2 ≤ s → s ≤ sp → sp ≤ 10 →
        h sp + (∫ t in (s - 1)..(sp - 1), H t / t) ≤ h s := by
  obtain ⟨d2, hd2, h2⟩ := leaf_h_interval_2_p7x3q hF
  obtain ⟨d3, hd3, h3⟩ := leaf_h_interval_3_p7x3q hF
  obtain ⟨d4, hd4, h4⟩ := leaf_h_interval_4_p7x3q hF
  obtain ⟨d5, hd5, h5⟩ := leaf_h_interval_5_p7x3q hF
  obtain ⟨d6, hd6, h6⟩ := leaf_h_interval_6_p7x3q hF
  obtain ⟨d7, hd7, h7⟩ := leaf_h_interval_7_p7x3q hF
  obtain ⟨d8, hd8, h8⟩ := leaf_h_interval_8_p7x3q hF
  obtain ⟨d9, hd9, h9⟩ := leaf_h_interval_9_p7x3q hF
  refine ⟨min d2 (min d3 (min d4 (min d5 (min d6 (min d7 (min d8 d9)))))), ?_, ?_⟩
  · exact lt_min hd2 (lt_min hd3 (lt_min hd4 (lt_min hd5 (lt_min hd6 (lt_min hd7 (lt_min hd8 hd9))))))
  · intro δ hδ hδ' H h hR s sp hs hss hsp
    have hrest3 : δ < min d3 (min d4 (min d5 (min d6 (min d7 (min d8 d9))))) :=
      lt_of_lt_of_le hδ' (min_le_right _ _)
    have hrest4 : δ < min d4 (min d5 (min d6 (min d7 (min d8 d9)))) :=
      lt_of_lt_of_le hrest3 (min_le_right _ _)
    have hrest5 : δ < min d5 (min d6 (min d7 (min d8 d9))) :=
      lt_of_lt_of_le hrest4 (min_le_right _ _)
    have hrest6 : δ < min d6 (min d7 (min d8 d9)) :=
      lt_of_lt_of_le hrest5 (min_le_right _ _)
    have hrest7 : δ < min d7 (min d8 d9) :=
      lt_of_lt_of_le hrest6 (min_le_right _ _)
    have hrest8 : δ < min d8 d9 :=
      lt_of_lt_of_le hrest7 (min_le_right _ _)
    have hd2' : δ < d2 := lt_of_lt_of_le hδ' (min_le_left _ _)
    have hd3' : δ < d3 := lt_of_lt_of_le hrest3 (min_le_left _ _)
    have hd4' : δ < d4 := lt_of_lt_of_le hrest4 (min_le_left _ _)
    have hd5' : δ < d5 := lt_of_lt_of_le hrest5 (min_le_left _ _)
    have hd6' : δ < d6 := lt_of_lt_of_le hrest6 (min_le_left _ _)
    have hd7' : δ < d7 := lt_of_lt_of_le hrest7 (min_le_left _ _)
    have hd8' : δ < d8 := lt_of_lt_of_le hrest8 (min_le_left _ _)
    have hd9' : δ < d9 := lt_of_lt_of_le hrest8 (min_le_right _ _)
    by_cases hs3 : s ≤ 3
    · exact h2 δ hδ hd2' H h hR s sp hs hs3 hss hsp
    · have hs3' : 3 ≤ s := le_of_lt (lt_of_not_ge hs3)
      by_cases hs4 : s ≤ 4
      · exact h3 δ hδ hd3' H h hR s sp hs3' hs4 hss hsp
      · have hs4' : 4 ≤ s := le_of_lt (lt_of_not_ge hs4)
        by_cases hs5 : s ≤ 5
        · exact h4 δ hδ hd4' H h hR s sp hs4' hs5 hss hsp
        · have hs5' : 5 ≤ s := le_of_lt (lt_of_not_ge hs5)
          by_cases hs6 : s ≤ 6
          · exact h5 δ hδ hd5' H h hR s sp hs5' hs6 hss hsp
          · have hs6' : 6 ≤ s := le_of_lt (lt_of_not_ge hs6)
            by_cases hs7 : s ≤ 7
            · exact h6 δ hδ hd6' H h hR s sp hs6' hs7 hss hsp
            · have hs7' : 7 ≤ s := le_of_lt (lt_of_not_ge hs7)
              by_cases hs8 : s ≤ 8
              · exact h7 δ hδ hd7' H h hR s sp hs7' hs8 hss hsp
              · have hs8' : 8 ≤ s := le_of_lt (lt_of_not_ge hs8)
                by_cases hs9 : s ≤ 9
                · exact h8 δ hδ hd8' H h hR s sp hs8' hs9 hss hsp
                · have hs9' : 9 ≤ s := le_of_lt (lt_of_not_ge hs9)
                  exact h9 δ hδ hd9' H h hR s sp hs9' (hss.trans hsp) hss hsp

end LeanLab.ChenDoubleSieve.Burst8P2
