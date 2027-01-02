/-
Baker, Harman and Pintz 1997, pages 11 and 43.
AI wrote the Lean code. Goldbach is open.
-/
import LeanLab.BHP1997.SPLIT_leaf_section4Block_mean_value_positive_small_low

namespace LeanLab.BHP1997

/-- A uniform bound over well-spaced character and height samples bounds the
weighted integral after summing over the same characters. -/
theorem lemma34_sampled_mean_to_weighted_integral {q : ℕ}
    (characters : Finset (DirichletCharacter ℂ q))
    (f : DirichletCharacter ℂ q → ℝ → ℝ)
    (hcont : ∀ χ, Continuous (f χ)) (hnonneg : ∀ χ t, 0 ≤ f χ t)
    {T H M : ℝ} (hT : 0 ≤ T) (hH : 0 < H)
    (hmean : ∀ S : Finset (ℝ × DirichletCharacter ℂ q), Thm4.WellSpaced S →
      (∀ p ∈ S, p.2 ∈ characters ∧ |p.1| ≤ T) → ∑ p ∈ S, f p.2 p.1 ≤ M) :
    (∑ χ ∈ characters, ∫ t in (-T)..T, f χ t / (H ^ 2 + t ^ 2)) ≤ 2 * M / H ^ 2 := by
  classical
  choose s₁ s₂ hs₁ hs₂ hsep₁ hsep₂ hsum using fun χ =>
    Decomp528a.leaf_section4Block_integral_le_two_wellspaced_sums
      (f χ) (hcont χ) (hnonneg χ) (-T) T
  let pair (χ : DirichletCharacter ℂ q) : ℝ ↪ ℝ × DirichletCharacter ℂ q :=
    ⟨fun t => (t, χ), fun _ _ h => congrArg Prod.fst h⟩
  have hsample (s : DirichletCharacter ℂ q → Finset ℝ)
      (hinterval : ∀ χ t, t ∈ s χ → -T ≤ t ∧ t ≤ T)
      (hsep : ∀ χ t, t ∈ s χ → ∀ u ∈ s χ, t ≠ u → 1 ≤ |t - u|) :
      ∑ χ ∈ characters, ∑ t ∈ s χ, f χ t ≤ M := by
    let S := characters.biUnion fun χ => (s χ).map (pair χ)
    have hmem (p : ℝ × DirichletCharacter ℂ q) :
        p ∈ S ↔ p.2 ∈ characters ∧ p.1 ∈ s p.2 := by
      rcases p with ⟨t, χ⟩
      constructor
      · intro hp
        obtain ⟨ψ, hψ, ht⟩ := Finset.mem_biUnion.mp hp
        obtain ⟨u, hu, heq⟩ := Finset.mem_map.mp ht
        change (u, ψ) = (t, χ) at heq
        cases heq
        exact ⟨hψ, hu⟩
      · rintro ⟨hχ, ht⟩
        exact Finset.mem_biUnion.mpr ⟨χ, hχ, Finset.mem_map.mpr ⟨t, ht, rfl⟩⟩
    have hwell : Thm4.WellSpaced S := by
      rintro ⟨t, χ⟩ hp ⟨u, ψ⟩ hp' hne hχ
      change χ = ψ at hχ
      subst ψ
      exact hsep χ t ((hmem _).mp hp).2 u ((hmem _).mp hp').2
        (fun heq => hne (by cases heq; rfl))
    have hm := hmean S hwell (fun p hp => by
      obtain ⟨hχ, ht⟩ := (hmem p).mp hp
      exact ⟨hχ, abs_le.mpr (hinterval p.2 p.1 ht)⟩)
    have hdisjoint : ((characters : Set (DirichletCharacter ℂ q))).PairwiseDisjoint
        (fun χ => (s χ).map (pair χ)) := by
      intro χ _ ψ _ hne
      refine Finset.disjoint_left.mpr ?_
      intro p hp hp'
      obtain ⟨t, _, rfl⟩ := Finset.mem_map.mp hp
      obtain ⟨u, _, heq⟩ := Finset.mem_map.mp hp'
      exact hne (congrArg Prod.snd heq).symm
    simp only [S, Finset.sum_biUnion hdisjoint, Finset.sum_map] at hm
    change (∑ χ ∈ characters, ∑ t ∈ s χ, f χ t) ≤ M at hm
    exact hm
  have hb₁ := hsample s₁ hs₁ hsep₁
  have hb₂ := hsample s₂ hs₂ hsep₂
  calc
    _ ≤ ∑ χ ∈ characters, (∫ t in (-T)..T, f χ t) / H ^ 2 := by
      apply Finset.sum_le_sum
      intro χ _
      rw [← intervalIntegral.integral_div]
      have hden : Continuous fun t : ℝ => H ^ 2 + t ^ 2 := by fun_prop
      refine intervalIntegral.integral_mono_on (neg_le_self hT)
        (((hcont χ).div hden (fun t => by positivity)).intervalIntegrable _ _)
        (((hcont χ).div_const _).intervalIntegrable _ _) ?_
      intro t _
      exact div_le_div_of_nonneg_left (hnonneg χ t) (by positivity)
        (le_add_of_nonneg_right (sq_nonneg t))
    _ ≤ 2 * M / H ^ 2 := by
      rw [← Finset.sum_div]
      apply div_le_div_of_nonneg_right _ (sq_nonneg H)
      calc
        _ ≤ ∑ χ ∈ characters, ((∑ t ∈ s₁ χ, f χ t) + ∑ t ∈ s₂ χ, f χ t) :=
          Finset.sum_le_sum fun χ _ => hsum χ
        _ ≤ 2 * M := by
          rw [Finset.sum_add_distrib]
          linarith

end LeanLab.BHP1997
