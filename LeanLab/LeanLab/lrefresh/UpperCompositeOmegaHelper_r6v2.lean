import LeanLab.BHP1997.SPLIT_upper_self_scaled_deleted_squarefree_cofactor
namespace LeanLab.BHP1997.Upper312Route
open Classical Complex Decomp132 DecompC165b DecompC165d
open MeasureTheory Filter
open scoped ENNReal

private lemma omg_nat_Ioc_iff_r6v2 {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) {n : ℕ} :
    n ∈ Finset.Ioc ⌊a⌋₊ ⌊b⌋₊ ↔ a < n ∧ (n : ℝ) ≤ b := by
  rw [Finset.mem_Ioc]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨(Nat.floor_lt ha).mp h1, le_trans (by exact_mod_cast h2) (Nat.floor_le hb)⟩
  · rintro ⟨h1, h2⟩
    exact ⟨(Nat.floor_lt ha).mpr h1, Nat.le_floor h2⟩

private lemma omg_cell_iff_r6v2 {R σ : Finset ℝ} (hσR : σ ⊆ R) (hne : σ.Nonempty)
    (hne' : (R \ σ).Nonempty) {v : ℝ} :
    R.filter (fun r => r < v) = σ ↔ v ∈ Set.Ioc (σ.max' hne) ((R \ σ).min' hne') := by
  constructor
  · intro h
    refine ⟨?_, ?_⟩
    · have hm : σ.max' hne ∈ R.filter (fun r => r < v) := by
        rw [h]; exact σ.max'_mem hne
      exact (Finset.mem_filter.mp hm).2
    · by_contra hc
      have hlt : (R \ σ).min' hne' < v := not_le.mp hc
      have hb : (R \ σ).min' hne' ∈ R \ σ := (R \ σ).min'_mem hne'
      have hmem : (R \ σ).min' hne' ∈ R.filter (fun r => r < v) :=
        Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hb).1, hlt⟩
      rw [h] at hmem
      exact (Finset.mem_sdiff.mp hb).2 hmem
  · rintro ⟨h1, h2⟩
    ext r
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨hrR, hrv⟩
      by_contra hcon
      have hmem : r ∈ R \ σ := Finset.mem_sdiff.mpr ⟨hrR, hcon⟩
      have := (R \ σ).min'_le r hmem
      linarith
    · intro hrσ
      exact ⟨hσR hrσ, lt_of_le_of_lt (σ.le_max' r hrσ) h1⟩

private lemma omg_card_union2_r6v2 {A B : Finset ℝ} {nA nB : ℕ}
    (hA : A.card ≤ nA) (hB : B.card ≤ nB) : (A ∪ B).card ≤ nA + nB :=
  le_trans (Finset.card_union_le A B) (Nat.add_le_add hA hB)

private lemma omg_cell_hcell_r6v2 {R σ : Finset ℝ} {v w : ℝ} (hvR : v ∉ R) (hwR : w ∉ R)
    (hv : R.filter (fun ρ => ρ < v) = σ) (hw : R.filter (fun ρ => ρ < w) = σ) :
    ∀ ρ ∈ R, (ρ ≤ v ↔ ρ ≤ w) ∧ (v ≤ ρ ↔ w ≤ ρ) := by
  have hlt : ∀ ρ ∈ R, (ρ < v ↔ ρ < w) := by
    intro ρ hρ
    constructor
    · intro h
      have h1 : ρ ∈ R.filter (fun ρ => ρ < v) := Finset.mem_filter.mpr ⟨hρ, h⟩
      rw [hv, ← hw] at h1
      exact (Finset.mem_filter.mp h1).2
    · intro h
      have h1 : ρ ∈ R.filter (fun ρ => ρ < w) := Finset.mem_filter.mpr ⟨hρ, h⟩
      rw [hw, ← hv] at h1
      exact (Finset.mem_filter.mp h1).2
  intro ρ hρ
  constructor
  · constructor
    · intro hle
      by_contra hcon
      push_neg at hcon
      rcases lt_or_eq_of_le hle with h1 | h1
      · exact absurd ((hlt ρ hρ).mp h1) (not_lt.mpr hcon.le)
      · exact hvR (h1 ▸ hρ)
    · intro hle
      by_contra hcon
      push_neg at hcon
      rcases lt_or_eq_of_le hle with h1 | h1
      · exact absurd ((hlt ρ hρ).mpr h1) (not_lt.mpr hcon.le)
      · exact hwR (h1 ▸ hρ)
  · constructor
    · intro hle
      by_contra hcon
      push_neg at hcon
      exact absurd ((hlt ρ hρ).mpr hcon) (not_lt.mpr hle)
    · intro hle
      by_contra hcon
      push_neg at hcon
      exact absurd ((hlt ρ hρ).mp hcon) (not_lt.mpr hle)

private lemma omg_cell_count_r6v2
    {R : Finset ℝ} {G : Finset (Finset ℝ)} {a b : Finset ℝ → ℝ} {Sf : ℝ → Prop} {t : ℝ}
    (ht0 : 0 ≤ t)
    (hR2 : ∀ σ ∈ G, 2 ≤ a σ) (hab : ∀ σ ∈ G, a σ < b σ) (hbt : ∀ σ ∈ G, b σ ≤ t)
    (hS2 : ∀ v, Sf v → 2 < v)
    (hiff : ∀ v ∈ Set.Ioc (2 : ℝ) t, v ∉ (R : Set ℝ) →
      (Sf v ↔ ∃ σ ∈ G, v ∈ Set.Ioc (a σ) (b σ)))
    (huniq : ∀ σ ∈ G, ∀ τ ∈ G, ∀ v : ℝ,
      v ∈ Set.Ioc (a σ) (b σ) → v ∈ Set.Ioc (a τ) (b τ) → σ = τ) :
    |(((((Finset.range (⌊t⌋₊ + 1)).filter Nat.Prime).filter
        (fun p : ℕ => Sf (p : ℝ))).card : ℝ) -
      (∑ σ ∈ G, (((Finset.Ioc ⌊a σ⌋₊ ⌊b σ⌋₊).filter Nat.Prime).card : ℝ)))| ≤
      ((R.card + 1) * (G.card + 1) : ℝ) := by
  classical
  set Pr : Finset ℕ := (Finset.range (⌊t⌋₊ + 1)).filter Nat.Prime with hPr
  set A0 : Finset ℕ := Pr.filter (fun p : ℕ => Sf (p : ℝ)) with hA0
  set Rp : Finset ℕ := Pr.filter (fun p : ℕ => (p : ℝ) ∈ (R : Set ℝ)) with hRp
  set B : Finset ℝ → Finset ℕ := fun σ => (Finset.Ioc ⌊a σ⌋₊ ⌊b σ⌋₊).filter Nat.Prime with hB
  have hPrIff : ∀ p : ℕ, p ∈ Pr ↔ p ≤ ⌊t⌋₊ ∧ Nat.Prime p := by
    intro p
    rw [hPr, Finset.mem_filter, Finset.mem_range]
    exact ⟨fun h => ⟨Nat.lt_succ_iff.mp h.1, h.2⟩, fun h => ⟨Nat.lt_succ_of_le h.1, h.2⟩⟩
  have hA0Iff : ∀ p : ℕ, p ∈ A0 ↔ (p ≤ ⌊t⌋₊ ∧ Nat.Prime p) ∧ Sf (p : ℝ) := by
    intro p
    rw [hA0, Finset.mem_filter, hPrIff]
  have hRpIff : ∀ p : ℕ, p ∈ Rp ↔ p ∈ Pr ∧ (p : ℝ) ∈ (R : Set ℝ) := by
    intro p; rw [hRp, Finset.mem_filter]
  have hRcard : Rp.card ≤ R.card := by
    have hsub : Rp.image (fun p : ℕ => (p : ℝ)) ⊆ R := by
      intro r hr
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hr
      exact ((hRpIff p).mp hp).2
    have hc := Finset.card_le_card hsub
    rwa [Finset.card_image_of_injective _ (fun p q h => by exact_mod_cast h)] at hc
  have hBmem : ∀ (σ : Finset ℝ), σ ∈ G → ∀ p : ℕ,
      (p ∈ B σ ↔ ((a σ : ℝ) < (p : ℝ) ∧ (p : ℝ) ≤ (b σ : ℝ)) ∧ Nat.Prime p) := by
    intro σ hσG p
    have h0a : (0 : ℝ) ≤ a σ := le_trans (by norm_num) (hR2 σ hσG)
    have h0b : (0 : ℝ) ≤ b σ := le_trans h0a (le_of_lt (hab σ hσG))
    rw [hB, Finset.mem_filter, omg_nat_Ioc_iff_r6v2 h0a h0b]
  have hBPr : ∀ σ ∈ G, B σ ⊆ Pr := by
    intro σ hσG p hp
    obtain ⟨⟨h1, h2⟩, hprime⟩ := (hBmem σ hσG p).mp hp
    exact (hPrIff p).mpr ⟨Nat.le_floor (le_trans h2 (hbt σ hσG)), hprime⟩
  have hptIoc : ∀ p ∈ A0, (p : ℝ) ∈ Set.Ioc (2 : ℝ) t := by
    intro p hp
    obtain ⟨⟨hle, -⟩, hSf⟩ := (hA0Iff p).mp hp
    exact ⟨hS2 _ hSf, le_trans (by exact_mod_cast hle) (Nat.floor_le ht0)⟩
  have hfwd : ∀ p ∈ A0, (p : ℝ) ∉ (R : Set ℝ) → ∃ σ ∈ G, p ∈ B σ := by
    intro p hp hpR
    obtain ⟨⟨-, hprime⟩, hSf⟩ := (hA0Iff p).mp hp
    obtain ⟨σ, hσG, hvσ⟩ := (hiff _ (hptIoc p hp) hpR).mp hSf
    exact ⟨σ, hσG, (hBmem σ hσG p).mpr ⟨⟨hvσ.1, hvσ.2⟩, hprime⟩⟩
  have hbwd : ∀ (σ : Finset ℝ), σ ∈ G → ∀ p : ℕ, p ∈ B σ → (p : ℝ) ∉ (R : Set ℝ) → p ∈ A0 := by
    intro σ hσG p hpB hpR
    obtain ⟨⟨h1, h2⟩, hprime⟩ := (hBmem σ hσG p).mp hpB
    have hle : p ≤ ⌊t⌋₊ := Nat.le_floor (le_trans h2 (hbt σ hσG))
    have hp2 : (2 : ℝ) < p := lt_of_le_of_lt (hR2 σ hσG) h1
    have hSf : Sf (p : ℝ) := (hiff _ ⟨hp2, le_trans h2 (hbt σ hσG)⟩ hpR).mpr ⟨σ, hσG, ⟨h1, h2⟩⟩
    exact (hA0Iff p).mpr ⟨⟨hle, hprime⟩, hSf⟩
  -- the cells' primes are pairwise disjoint
  have hdisj : ∀ σ ∈ G, ∀ τ ∈ G, σ ≠ τ → Disjoint (B σ \ Rp) (B τ \ Rp) := by
    intro σ hσG τ hτG hne
    rw [Finset.disjoint_left]
    intro p hp hq
    obtain ⟨h1, h2⟩ := (hBmem σ hσG p).mp (Finset.mem_sdiff.mp hp).1 |>.1
    obtain ⟨h3, h4⟩ := (hBmem τ hτG p).mp (Finset.mem_sdiff.mp hq).1 |>.1
    exact hne (huniq σ hσG τ hτG _ ⟨h1, h2⟩ ⟨h3, h4⟩)
  have hle1n : A0.card ≤ R.card + ∑ σ ∈ G, (B σ).card := by
    have hsub : A0 ⊆ Rp ∪ G.biUnion (fun σ => B σ) := by
      intro p hp
      by_cases hpRp : p ∈ Rp
      · exact Finset.mem_union_left _ hpRp
      · have hpA0' : p ∈ A0 := hp
        have hpPr : p ∈ Pr := Finset.mem_filter.mp hp |>.1
        have hpR : (p : ℝ) ∉ (R : Set ℝ) := by
          intro hc
          exact hpRp ((hRpIff p).mpr ⟨hpPr, hc⟩)
        obtain ⟨σ, hσG, hpσ⟩ := hfwd p hp hpR
        exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨σ, hσG, hpσ⟩)
    have h1 : A0.card ≤ Rp.card + (G.biUnion (fun σ => B σ)).card :=
      le_trans (Finset.card_le_card hsub) (Finset.card_union_le _ _)
    have h2 : (G.biUnion (fun σ => B σ)).card ≤ ∑ σ ∈ G, (B σ).card := Finset.card_biUnion_le
    have h3 : A0.card ≤ Rp.card + ∑ σ ∈ G, (B σ).card := le_trans h1 (Nat.add_le_add_left h2 _)
    linarith
  have hle2n : (∑ σ ∈ G, (B σ).card) ≤ A0.card + G.card * R.card := by
    have hEach : ∀ σ ∈ G, B σ ⊆ (B σ \ Rp) ∪ Rp := by
      intro σ hσG p hp
      by_cases h : p ∈ Rp
      · exact Finset.mem_union_right _ h
      · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hp, h⟩)
    have hEach2 : ∀ σ ∈ G, (B σ).card ≤ (B σ \ Rp).card + Rp.card := by
      intro σ hσG
      have h := Finset.card_le_card (show B σ ⊆ (B σ \ Rp) ∪ Rp from hEach σ hσG)
      have h' : ((B σ \ Rp) ∪ Rp).card ≤ (B σ \ Rp).card + Rp.card := Finset.card_union_le _ _
      omega
    have hstep1 : (∑ σ ∈ G, (B σ).card) ≤ (∑ σ ∈ G, (B σ \ Rp).card) + G.card * Rp.card := by
      have h := Finset.sum_le_sum hEach2
      rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul] at h
      exact h
    have hstep2 : (∑ σ ∈ G, (B σ \ Rp).card) ≤ (A0 \ Rp).card := by
      have hdisj' : (↑G : Set (Finset ℝ)).PairwiseDisjoint (fun σ => B σ \ Rp) :=
        fun σ hσ τ hτ hne => hdisj σ hσ τ hτ hne
      have hcard : (G.biUnion (fun σ => B σ \ Rp)).card = ∑ σ ∈ G, (B σ \ Rp).card :=
        Finset.card_biUnion hdisj'
      rw [← hcard]
      refine Finset.card_le_card ?_
      intro p hp
      obtain ⟨σ, hσG, hpσ⟩ := Finset.mem_biUnion.mp hp
      have hpB : p ∈ B σ := (Finset.mem_sdiff.mp hpσ).1
      have hpRp : p ∉ Rp := (Finset.mem_sdiff.mp hpσ).2
      have hpPr : p ∈ Pr := hBPr σ hσG hpB
      have hpR : (p : ℝ) ∉ (R : Set ℝ) := by
        intro hc; exact hpRp ((hRpIff p).mpr ⟨hpPr, hc⟩)
      exact Finset.mem_sdiff.mpr ⟨hbwd σ hσG p hpB hpR, hpRp⟩
    have hstep3 : (A0 \ Rp).card ≤ A0.card := Finset.card_le_card Finset.sdiff_subset
    have hstep4 : G.card * Rp.card ≤ G.card * R.card := Nat.mul_le_mul_left _ hRcard
    calc (∑ σ ∈ G, (B σ).card) ≤ (∑ σ ∈ G, (B σ \ Rp).card) + G.card * Rp.card := hstep1
      _ ≤ A0.card + G.card * R.card := Nat.add_le_add (le_trans hstep2 hstep3) hstep4
  have hA0le : (A0.card : ℝ) ≤ (R.card : ℝ) + ∑ σ ∈ G, ((B σ).card : ℝ) := by
    exact_mod_cast hle1n
  have hSle : (∑ σ ∈ G, ((B σ).card : ℝ)) ≤ (A0.card : ℝ) + (G.card : ℝ) * (R.card : ℝ) := by
    exact_mod_cast hle2n
  have hKR : (R.card : ℝ) ≤ ((R.card + 1) * (G.card + 1) : ℝ) := by
    have h1 : (0 : ℝ) ≤ (R.card : ℝ) := by positivity
    have h2 : (0 : ℝ) ≤ (G.card : ℝ) := by positivity
    push_cast
    nlinarith
  have hKG : (G.card : ℝ) * (R.card : ℝ) ≤ ((R.card + 1) * (G.card + 1) : ℝ) := by
    have h1 : (0 : ℝ) ≤ (R.card : ℝ) := by positivity
    have h2 : (0 : ℝ) ≤ (G.card : ℝ) := by positivity
    push_cast
    nlinarith
  refine abs_le.mpr ⟨?_, ?_⟩ <;> linarith

private lemma omg_cell_integral_r6v2
    {R : Finset ℝ} {G : Finset (Finset ℝ)} {a b : Finset ℝ → ℝ} {Sf : ℝ → Prop} {t : ℝ}
    (h2t : 2 ≤ t) (h2 : ∀ σ ∈ G, 2 ≤ a σ) (hab : ∀ σ ∈ G, a σ < b σ)
    (hbt : ∀ σ ∈ G, b σ ≤ t)
    (hiff : ∀ v ∈ Set.Ioc (2 : ℝ) t, v ∉ (R : Set ℝ) →
      (Sf v ↔ ∃ σ ∈ G, v ∈ Set.Ioc (a σ) (b σ)))
    (huniq : ∀ σ ∈ G, ∀ τ ∈ G, ∀ v : ℝ,
      v ∈ Set.Ioc (a σ) (b σ) → v ∈ Set.Ioc (a τ) (b τ) → σ = τ) :
    (∫ v in (2 : ℝ)..t, if Sf v then 1 / Real.log v else 0)
      = ∑ σ ∈ G, ∫ v in (a σ)..(b σ), 1 / Real.log v := by
  classical
  have hR0 : (MeasureTheory.volume : MeasureTheory.Measure ℝ) (R : Set ℝ) = 0 :=
    (Finset.finite_toSet R).measure_zero MeasureTheory.volume
  have hae : ∀ᵐ v ∂(MeasureTheory.volume : MeasureTheory.Measure ℝ), v ∉ (R : Set ℝ) := by
    rw [← MeasureTheory.measure_eq_zero_iff_ae_notMem]
    exact hR0
  have hlogne : ∀ v ∈ Set.Ioc (2 : ℝ) t, Real.log v ≠ 0 := by
    intro v hv
    exact ne_of_gt (Real.log_pos (by linarith [hv.1]))
  have hpt : ∀ᵐ v ∂(MeasureTheory.volume : MeasureTheory.Measure ℝ), v ∈ Set.Ioc (2 : ℝ) t →
      (if Sf v then 1 / Real.log v else 0)
        = ∑ σ ∈ G, (Set.Ioc (a σ) (b σ)).indicator (fun x : ℝ => 1 / Real.log x) v := by
    filter_upwards [hae] with v hvR hv
    by_cases hS : Sf v
    · obtain ⟨σ, hσG, hvσ⟩ := (hiff v hv hvR).mp hS
      have hsum : ∑ τ ∈ G, (Set.Ioc (a τ) (b τ)).indicator (fun x : ℝ => 1 / Real.log x) v
          = (Set.Ioc (a σ) (b σ)).indicator (fun x : ℝ => 1 / Real.log x) v := by
        refine Finset.sum_eq_single σ ?_ ?_
        · intro τ hτG hτσ
          have hmem : (Set.Ioc (a τ) (b τ)).indicator (fun x : ℝ => 1 / Real.log x) v = 0 := by
            by_contra hcon
            have hvτ : v ∈ Set.Ioc (a τ) (b τ) := by
              by_contra hc
              rw [Set.indicator_of_notMem hc] at hcon
              exact hcon rfl
            exact hτσ (huniq τ hτG σ hσG v hvτ hvσ)
          exact hmem
        · intro hσ
          exact absurd hσG hσ
      rw [ite_eq_left hS, hsum, Set.indicator_of_mem hvσ (fun x : ℝ => 1 / Real.log x)]
    · have hnone : ∀ σ ∈ G, v ∉ Set.Ioc (a σ) (b σ) := by
        intro σ hσG hvσ
        exact hS ((hiff v hv hvR).mpr ⟨σ, hσG, hvσ⟩)
      rw [ite_eq_right hS]
      exact (Finset.sum_eq_zero (fun σ hσ => Set.indicator_of_notMem (hnone σ hσ) _)).symm
  have hIntOn : MeasureTheory.IntegrableOn (fun v : ℝ => 1 / Real.log v)
      (Set.Ioc (2 : ℝ) t) MeasureTheory.volume := by
    have hcont : ContinuousOn (fun v : ℝ => 1 / Real.log v) (Set.uIcc (2 : ℝ) t) := by
      rw [Set.uIcc_of_le h2t]
      refine ContinuousOn.div continuousOn_const ?_ ?_
      · refine Real.continuousOn_log.mono ?_
        intro x hx
        simp only [Set.mem_compl_iff, Set.mem_singleton_iff]
        linarith [hx.1]
      · intro x hx
        exact ne_of_gt (Real.log_pos (by linarith [hx.1]))
    exact (intervalIntegrable_iff_integrableOn_Ioc_of_le h2t).mp hcont.intervalIntegrable
  have hInt : ∀ σ ∈ G,
      MeasureTheory.Integrable ((Set.Ioc (a σ) (b σ)).indicator (fun v : ℝ => 1 / Real.log v))
        (MeasureTheory.volume.restrict (Set.Ioc (2 : ℝ) t)) := by
    intro σ hσG
    have hsub : Set.Ioc (a σ) (b σ) ⊆ Set.Ioc (2 : ℝ) t := fun x hx =>
      ⟨lt_of_le_of_lt (h2 σ hσG) hx.1, le_trans hx.2 (hbt σ hσG)⟩
    have h1 : MeasureTheory.Integrable ((Set.Ioc (a σ) (b σ)).indicator (fun v : ℝ => 1 / Real.log v))
        MeasureTheory.volume := (hIntOn.mono_set hsub).integrable_indicator measurableSet_Ioc
    exact h1.mono_measure MeasureTheory.Measure.restrict_le_self
  calc (∫ v in (2 : ℝ)..t, if Sf v then 1 / Real.log v else 0)
      = ∫ v in Set.Ioc (2 : ℝ) t, (if Sf v then 1 / Real.log v else 0) :=
        intervalIntegral.integral_of_le h2t
    _ = ∫ v in Set.Ioc (2 : ℝ) t,
          ∑ σ ∈ G, (Set.Ioc (a σ) (b σ)).indicator (fun x : ℝ => 1 / Real.log x) v := by
        refine MeasureTheory.integral_congr_ae ?_
        have h : ∀ᵐ v ∂(MeasureTheory.volume.restrict (Set.Ioc (2 : ℝ) t)),
            (if Sf v then 1 / Real.log v else 0)
              = ∑ σ ∈ G, (Set.Ioc (a σ) (b σ)).indicator (fun x : ℝ => 1 / Real.log x) v := by
          rw [MeasureTheory.ae_restrict_iff' measurableSet_Ioc]
          filter_upwards [hpt] with v hv hvt
          exact hv hvt
        exact h
    _ = ∑ σ ∈ G, ∫ v in Set.Ioc (2 : ℝ) t,
          (Set.Ioc (a σ) (b σ)).indicator (fun x : ℝ => 1 / Real.log x) v :=
        MeasureTheory.integral_finsetSum (s := G)
          (f := fun σ x => (Set.Ioc (a σ) (b σ)).indicator (fun y : ℝ => 1 / Real.log y) x) hInt
    _ = ∑ σ ∈ G, ∫ v in (a σ)..(b σ), 1 / Real.log v := by
        refine Finset.sum_congr rfl (fun σ hσ => ?_)
        rw [MeasureTheory.setIntegral_indicator measurableSet_Ioc]
        have hsub : Set.Ioc (a σ) (b σ) ⊆ Set.Ioc (2 : ℝ) t := fun x hx =>
          ⟨lt_of_le_of_lt (h2 σ hσ) hx.1, le_trans hx.2 (hbt σ hσ)⟩
        rw [Set.inter_eq_right.mpr hsub]
        exact (intervalIntegral.integral_of_le (le_of_lt (hab σ hσ))).symm

private theorem omg_cell_pnt_r6v2
    {A x t B CP : ℝ} {N : ℕ} {R : Finset ℝ} {S : ℝ → Prop}
    (hA : 0 < A) (hx : 0 < Real.log x) (ht : 2 ≤ t) (hBt : B ≤ t) (hCP : 0 ≤ CP)
    (hpnt : ∀ a b : ℝ, 2 ≤ a → a ≤ b →
      |(((Finset.Ioc ⌊a⌋₊ ⌊b⌋₊).filter Nat.Prime).card : ℝ) - ∫ z in a..b, 1 / Real.log z| ≤
        CP * b * Real.log b ^ (-A))
    (h2R : (2 : ℝ) ∈ R) (hBR : B ∈ R) (hRcard : R.card ≤ N)
    (hsupport : ∀ z, S z → 2 < z ∧ z ≤ B ∧ (11 / 200) * Real.log x ≤ Real.log z)
    (hE : (∃ z, S z) → 1 ≤ B * Real.log x ^ (-A)) (hB : 0 ≤ B)
    (hsat : ∀ v w : ℝ, 2 < v → 2 < w →
      (∀ ρ ∈ R, (ρ ≤ v ↔ ρ ≤ w) ∧ (v ≤ ρ ↔ w ≤ ρ)) → (S v ↔ S w)) :
    |((((Finset.range (⌊t⌋₊ + 1)).filter Nat.Prime).filter (fun p : ℕ => S (p : ℝ))).card : ℝ) -
       ∫ z in (2 : ℝ)..t, if S z then 1 / Real.log z else 0| ≤
      (((N : ℝ) + 1) * (2 ^ (N : ℕ) + 1) + 2 ^ (N : ℕ) * CP * (11 / 200 : ℝ) ^ (-A)) *
        (B * Real.log x ^ (-A)) := by
  classical
  have hlogpow : 0 ≤ Real.log x ^ (-A) := Real.rpow_nonneg hx.le _
  rcases Classical.em (∃ z, S z) with hne | he
  · let G : Finset (Finset ℝ) := R.powerset.filter (fun σ =>
      ∃ v : ℝ, v ∉ R ∧ S v ∧ R.filter (fun ρ => ρ < v) = σ)
    let Aa : Finset ℝ → ℝ := fun σ => if h : σ.Nonempty then σ.max' h else 0
    let Bb : Finset ℝ → ℝ := fun σ => if h : (R \ σ).Nonempty then (R \ σ).min' h else 0
    have hAeqOf (σ : Finset ℝ) (h : σ.Nonempty) : Aa σ = σ.max' h := dite_eq_left h
    have hBeqOf (σ : Finset ℝ) (h : (R \ σ).Nonempty) : Bb σ = (R \ σ).min' h := dite_eq_left h
    have hCell : ∀ σ ∈ G, σ ⊆ R ∧ σ.Nonempty ∧ (R \ σ).Nonempty ∧
        (2 ≤ Aa σ ∧ Aa σ < Bb σ ∧ Bb σ ≤ t ∧ Bb σ ≤ B ∧
          (11 / 200) * Real.log x ≤ Real.log (Bb σ)) := by
      intro σ hσG
      obtain ⟨hpow, w, hwR, hwS, hwσ⟩ := Finset.mem_filter.mp hσG
      obtain ⟨hw2, hwtM, hwlog⟩ := hsupport w hwS
      have hσR : σ ⊆ R := Finset.mem_powerset.mp hpow
      have h2in : (2 : ℝ) ∈ R.filter (fun ρ => ρ < w) := Finset.mem_filter.mpr ⟨h2R, hw2⟩
      have htMsdiff : B ∈ R \ σ := by
        refine Finset.mem_sdiff.mpr ⟨hBR, ?_⟩
        rw [← hwσ]
        exact fun hc => absurd (Finset.mem_filter.mp hc).2 (not_lt.mpr hwtM)
      have h2inσ : (2 : ℝ) ∈ σ := hwσ ▸ h2in
      have hσne : σ.Nonempty := ⟨2, h2inσ⟩
      have hσne' : (R \ σ).Nonempty := ⟨B, htMsdiff⟩
      have hAeq : Aa σ = σ.max' hσne := hAeqOf σ hσne
      have hBeq : Bb σ = (R \ σ).min' hσne' := hBeqOf σ hσne'
      have hwcell : w ∈ Set.Ioc (σ.max' hσne) ((R \ σ).min' hσne') :=
        (omg_cell_iff_r6v2 hσR hσne hσne').mp hwσ
      have h2A : 2 ≤ Aa σ := by
        rw [hAeq]
        exact σ.le_max' 2 h2inσ
      have hABlt : Aa σ < Bb σ := by
        rw [hAeq, hBeq]; exact lt_of_lt_of_le hwcell.1 hwcell.2
      have hBtM : Bb σ ≤ B := by
        rw [hBeq]
        exact (R \ σ).min'_le (B) htMsdiff
      have hBt : Bb σ ≤ t := le_trans hBtM hBt
      have hlogB : (11 / 200) * Real.log x ≤ Real.log (Bb σ) := by
        have h1 : w ≤ Bb σ := by rw [hBeq]; exact hwcell.2
        have h2 : Real.log w ≤ Real.log (Bb σ) := Real.log_le_log (by linarith) h1
        linarith
      exact ⟨hσR, hσne, hσne', h2A, hABlt, hBt, hBtM, hlogB⟩
    -- the cell of a point of `S`, and vice versa
    have hiff : ∀ v ∈ Set.Ioc (2 : ℝ) t, v ∉ (R : Set ℝ) →
        (S v ↔ ∃ σ ∈ G, v ∈ Set.Ioc (Aa σ) (Bb σ)) := by
      intro v hv hvR
      constructor
      · intro hS
        obtain ⟨hv2, hvtM, hvlog⟩ := hsupport v hS
        have hσR : R.filter (fun ρ => ρ < v) ⊆ R := Finset.filter_subset _ _
        have hσne : (R.filter (fun ρ => ρ < v)).Nonempty :=
          ⟨2, Finset.mem_filter.mpr ⟨h2R, hv2⟩⟩
        have hσne' : (R \ R.filter (fun ρ => ρ < v)).Nonempty := by
          refine ⟨B, Finset.mem_sdiff.mpr ⟨hBR, ?_⟩⟩
          exact fun hc => absurd (Finset.mem_filter.mp hc).2 (not_lt.mpr hvtM)
        have hcellmem : v ∈ Set.Ioc ((R.filter (fun ρ => ρ < v)).max' hσne)
            ((R \ R.filter (fun ρ => ρ < v)).min' hσne') :=
          (omg_cell_iff_r6v2 hσR hσne hσne').mp rfl
        refine ⟨R.filter (fun ρ => ρ < v),
          Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hσR, v, hvR, hS, rfl⟩, ?_⟩
        have hAeq : Aa (R.filter (fun ρ => ρ < v)) = (R.filter (fun ρ => ρ < v)).max' hσne :=
          hAeqOf _ hσne
        have hBeq : Bb (R.filter (fun ρ => ρ < v)) =
            (R \ R.filter (fun ρ => ρ < v)).min' hσne' := hBeqOf _ hσne'
        rwa [hAeq, hBeq]
      · rintro ⟨σ, hσG, hvcell⟩
        obtain ⟨hσR, hσne, hσne', h2A, hABlt, hBt, hBtM', hlogB⟩ := hCell σ hσG
        obtain ⟨-, w, hwR, hwS, hwσ⟩ := Finset.mem_filter.mp hσG
        have hAeq : Aa σ = σ.max' hσne := hAeqOf σ hσne
        have hBeq : Bb σ = (R \ σ).min' hσne' := hBeqOf σ hσne'
        have hvcell' : v ∈ Set.Ioc (σ.max' hσne) ((R \ σ).min' hσne') := by
          rwa [hAeq, hBeq] at hvcell
        have hrel := omg_cell_hcell_r6v2 hvR hwR
          ((omg_cell_iff_r6v2 hσR hσne hσne').mpr hvcell') hwσ
        exact (hsat v w hv.1 (hsupport w hwS).1 hrel).mpr hwS
    -- uniqueness of the cell
    have huniq : ∀ σ ∈ G, ∀ τ ∈ G, ∀ v : ℝ,
        v ∈ Set.Ioc (Aa σ) (Bb σ) → v ∈ Set.Ioc (Aa τ) (Bb τ) → σ = τ := by
      intro σ hσG τ hτG v hvσ hvτ
      obtain ⟨hσR, hσne, hσne', -⟩ := hCell σ hσG
      obtain ⟨hτR, hτne, hτne', -⟩ := hCell τ hτG
      have hvσ' : v ∈ Set.Ioc (σ.max' hσne) ((R \ σ).min' hσne') := by
        rwa [hAeqOf σ hσne, hBeqOf σ hσne'] at hvσ
      have hvτ' : v ∈ Set.Ioc (τ.max' hτne) ((R \ τ).min' hτne') := by
        rwa [hAeqOf τ hτne, hBeqOf τ hτne'] at hvτ
      rw [← (omg_cell_iff_r6v2 hσR hσne hσne').mpr hvσ',
        (omg_cell_iff_r6v2 hτR hτne hτne').mpr hvτ']
    -- the two abstract lemmas
    have hcnt := omg_cell_count_r6v2 (R := R) (G := G) (a := Aa) (b := Bb) (Sf := S) (t := t)
      (by linarith) (fun σ hσ => (hCell σ hσ).2.2.2.1)
      (fun σ hσ => (hCell σ hσ).2.2.2.2.1) (fun σ hσ => (hCell σ hσ).2.2.2.2.2.1)
      (fun v hv => (hsupport v hv).1) hiff huniq
    have hint := omg_cell_integral_r6v2 (R := R) (G := G) (a := Aa) (b := Bb) (Sf := S) (t := t)
      ht (fun σ hσ => (hCell σ hσ).2.2.2.1)
      (fun σ hσ => (hCell σ hσ).2.2.2.2.1) (fun σ hσ => (hCell σ hσ).2.2.2.2.2.1) hiff huniq

    have hpowerset : G.card ≤ 2 ^ (N : ℕ) := by
      calc G.card ≤ R.powerset.card := Finset.card_le_card (Finset.filter_subset _ _)
        _ = 2 ^ R.card := Finset.card_powerset _
        _ ≤ _ := Nat.pow_le_pow_right (by norm_num) hRcard
    have hcardR : (R.card : ℝ) ≤ (N : ℝ) := by exact_mod_cast hRcard
    have hcardG : (G.card : ℝ) ≤ 2 ^ (N : ℕ) := by exact_mod_cast hpowerset
    have hcost : ((R.card + 1) * (G.card + 1) : ℝ) ≤
        ((N : ℝ) + 1) * (2 ^ (N : ℕ) + 1) := by
      have hR1 : ((R.card : ℝ) + 1) ≤ (N : ℝ) + 1 := by linarith
      have hG1 : ((G.card : ℝ) + 1) ≤ (2 : ℝ) ^ (N : ℕ) + 1 := by linarith
      have hG0 : (0 : ℝ) ≤ (G.card : ℝ) + 1 := by
        have hh : (0 : ℝ) ≤ (G.card : ℝ) := Nat.cast_nonneg G.card
        linarith
      have hN0 : (0 : ℝ) ≤ (N : ℝ) + 1 := by
        have hh : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
        linarith
      exact mul_le_mul hR1 hG1 hG0 hN0
    have hscaled : 0 ≤ (11 / 200 : ℝ) ^ (-A) := Real.rpow_nonneg (by norm_num) _
    have herr (σ : Finset ℝ) (hσ : σ ∈ G) :
        |(((Finset.Ioc ⌊Aa σ⌋₊ ⌊Bb σ⌋₊).filter Nat.Prime).card : ℝ) -
         ∫ z in (Aa σ)..(Bb σ), 1 / Real.log z| ≤
        CP * (11 / 200 : ℝ) ^ (-A) * (B * Real.log x ^ (-A)) := by
      obtain ⟨-, -, -, h2A, hABlt, -, hBb, hlogB⟩ := hCell σ hσ
      have hpos : 0 < Real.log (Bb σ) := Real.log_pos (by linarith)
      have hlog : Real.log (Bb σ) ^ (-A) ≤ (11 / 200 : ℝ) ^ (-A) * Real.log x ^ (-A) := by
        rw [← Real.mul_rpow (by norm_num) hx.le]
        exact Real.rpow_le_rpow_of_nonpos (mul_pos (by norm_num) hx) hlogB (neg_nonpos.mpr hA.le)
      calc
        _ ≤ CP * Bb σ * Real.log (Bb σ) ^ (-A) := hpnt _ _ h2A hABlt.le
        _ ≤ CP * B * ((11 / 200 : ℝ) ^ (-A) * Real.log x ^ (-A)) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hBb hCP) hlog (Real.rpow_nonneg hpos.le _)
            (mul_nonneg hCP hB)
        _ = _ := by ring
    have hsum :
        |(∑ σ ∈ G, (((Finset.Ioc ⌊Aa σ⌋₊ ⌊Bb σ⌋₊).filter Nat.Prime).card : ℝ)) -
          ∑ σ ∈ G, ∫ z in (Aa σ)..(Bb σ), 1 / Real.log z| ≤
        (2 : ℝ) ^ (N : ℕ) * (CP * (11 / 200 : ℝ) ^ (-A) * (B * Real.log x ^ (-A))) := by
      rw [← Finset.sum_sub_distrib]
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      exact (Finset.sum_le_sum herr).trans (by
        rw [Finset.sum_const, nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right hcardG (by positivity))
    rw [hint]
    refine (abs_sub_le _ _ _).trans (add_le_add hcnt hsum |>.trans ?_)
    calc
      _ ≤ ((N : ℝ) + 1) * (2 ^ (N : ℕ) + 1) * (B * Real.log x ^ (-A)) +
          (2 : ℝ) ^ (N : ℕ) * (CP * (11 / 200 : ℝ) ^ (-A) * (B * Real.log x ^ (-A))) :=
        add_le_add_left (hcost.trans (le_mul_of_one_le_right (by positivity) (hE hne))) _
      _ = _ := by ring
  · have hn (z : ℝ) : ¬ S z := fun hz => he ⟨z, hz⟩
    simp [hn]
    positivity



private theorem omg_prime_measure_finite_r6v2 (t : ℝ) :
    IsFiniteMeasure ((∑ p ∈ ((Finset.range (⌊t⌋₊ + 1)).filter Nat.Prime), Measure.dirac (p : ℝ))) := by
  constructor
  rw [Measure.finsetSum_apply _ _ Set.univ]
  simp

private theorem omg_log_measure_finite_r6v2 (t : ℝ) :
    IsFiniteMeasure (((volume.restrict (Set.Ioc (2 : ℝ) t)).withDensity fun y => ENNReal.ofReal (1 / Real.log y))) := by
  constructor
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  have hnon : 0 ≤ (1 : ℝ) / Real.log 2 := one_div_nonneg.mpr (Real.log_nonneg (by norm_num))
  let C : NNReal := ⟨1 / Real.log 2, hnon⟩
  refine setLIntegral_lt_top_of_le_nnreal measure_Ioc_lt_top.ne ⟨C, ?_⟩
  intro u hu
  have heq : (C : ℝ≥0∞) = ENNReal.ofReal (1 / Real.log 2) :=
    (@ENNReal.ofReal_coe_nnreal C).symm
  rw [heq]
  exact ENNReal.ofReal_le_ofReal (one_div_le_one_div_of_le (Real.log_pos (by norm_num))
    (Real.log_le_log (by norm_num) hu.1.le))

private theorem omg_integral_prime_measure_r6v2 (t : ℝ) {f : ℝ → ℝ} :
    (∫ y, f y ∂(∑ p ∈ ((Finset.range (⌊t⌋₊ + 1)).filter Nat.Prime), Measure.dirac (p : ℝ))) = ∑ p ∈ ((Finset.range (⌊t⌋₊ + 1)).filter Nat.Prime), f (p : ℝ) := by
  rw [integral_finsetSum_measure]
  · simp
  · exact fun p _ => integrable_dirac (by finiteness)

private theorem omg_integral_log_measure_r6v2 {t : ℝ} (ht : 2 ≤ t) (f : ℝ → ℝ) :
    (∫ y, f y ∂((volume.restrict (Set.Ioc (2 : ℝ) t)).withDensity fun y => ENNReal.ofReal (1 / Real.log y))) = ∫ y in (2 : ℝ)..t, f y / Real.log y := by
  rw [integral_withDensity_eq_integral_toReal_smul (by fun_prop)
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top) f, intervalIntegral.integral_of_le ht]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioc : MeasurableSet (Set.Ioc (2 : ℝ) t))]
    with y hy
  have hy0 : 0 ≤ 1 / Real.log y := one_div_nonneg.mpr (Real.log_nonneg (by linarith [hy.1]))
  rw [ENNReal.toReal_ofReal hy0, smul_eq_mul]
  ring

private theorem omg_ae_prime_measure_r6v2 (t : ℝ) :
    ∀ᵐ y ∂(∑ p ∈ ((Finset.range (⌊t⌋₊ + 1)).filter Nat.Prime), Measure.dirac (p : ℝ)), 2 ≤ y := by
  rw [ae_finsetSum_measure_iff]
  intro p hp
  have hprime := (Finset.mem_filter.mp hp).2
  rw [ae_dirac_iff measurableSet_Ici]
  exact_mod_cast hprime.two_le

private theorem omg_ae_log_measure_r6v2 (t : ℝ) :
    ∀ᵐ y ∂((volume.restrict (Set.Ioc (2 : ℝ) t)).withDensity fun y => ENNReal.ofReal (1 / Real.log y)), 2 ≤ y :=
  (withDensity_absolutelyContinuous _ _).ae_le <|
    (ae_restrict_mem (μ := volume) (measurableSet_Ioc : MeasurableSet (Set.Ioc (2 : ℝ) t))).mono
      fun _ hy => hy.1.le

private theorem omg_integrable_bounded_r6v2 {α : Type*} [MeasurableSpace α]
    {μ : Measure α} [IsFiniteMeasure μ] {f : α → ℝ} (hf : Measurable f) {C : ℝ}
    (hb : ∀ x, ‖f x‖ ≤ C) : Integrable f μ :=
  ⟨hf.aestronglyMeasurable, HasFiniteIntegral.of_bounded (Eventually.of_forall hb)⟩

private theorem omg_pi_split_r6v2 {n : ℕ} (μ : Fin (n + 1) → Measure ℝ)
    [∀ i, IsFiniteMeasure (μ i)] (i : Fin (n + 1)) (f : (Fin (n + 1) → ℝ) → ℝ)
    (hf : Measurable f) {C : ℝ} (hb : ∀ x, ‖f x‖ ≤ C) :
    (∫ y, f y ∂Measure.pi μ) =
      ∫ u, ∫ z, f (i.insertNth z u) ∂μ i ∂Measure.pi (fun j => μ (i.succAbove j)) := by
  let e := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) i).symm
  have hp := (measurePreserving_piFinSuccAbove μ i).symm
  let g : ℝ × (Fin n → ℝ) → ℝ := f ∘ e
  have hg : Measurable g := hf.comp e.measurable
  rw [← hp.integral_comp']
  change (∫ z, g z ∂(μ i).prod (Measure.pi (fun j => μ (i.succAbove j)))) = _
  rw [integral_prod_symm g (omg_integrable_bounded_r6v2 hg (fun z => hb (e z)))]
  rfl

private theorem omg_integrable_inv_r6v2 {μ : Measure ℝ} [IsFiniteMeasure μ]
    (hμ : ∀ᵐ y ∂μ, 2 ≤ y) : Integrable (fun y : ℝ => y⁻¹) μ := by
  refine ⟨(by fun_prop : Measurable (fun y : ℝ => y⁻¹)).aestronglyMeasurable,
    HasFiniteIntegral.of_bounded (C := 1) ?_⟩
  filter_upwards [hμ] with y hy
  rw [Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (by linarith))]
  exact inv_le_one_of_one_le₀ (by linarith)

private theorem omg_prime_inverse_bound_r6v2 {t : ℝ} (ht : 2 ≤ t) :
    (∫ y : ℝ, y⁻¹ ∂(∑ p ∈ ((Finset.range (⌊t⌋₊ + 1)).filter Nat.Prime), Measure.dirac (p : ℝ))) ≤ 1 + Real.log t := by
  rw [omg_integral_prime_measure_r6v2]
  have hfloor : 1 ≤ ⌊t⌋₊ := Nat.le_floor (by simpa using (by linarith : 1 ≤ t))
  have hlog : Real.log (⌊t⌋₊ : ℝ) ≤ Real.log t :=
    Real.log_le_log (by exact_mod_cast hfloor) (Nat.floor_le (by linarith))
  have hh : ∑ k ∈ Finset.range (⌊t⌋₊ + 1), (k : ℝ)⁻¹ = ((harmonic ⌊t⌋₊ : ℚ) : ℝ) := by
    rw [Finset.sum_range_succ']
    simp [harmonic]
  have hh' := harmonic_le_one_add_log ⌊t⌋₊
  calc
    _ ≤ ∑ k ∈ Finset.range (⌊t⌋₊ + 1), (k : ℝ)⁻¹ :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (by intros; positivity)
    _ = _ := hh
    _ ≤ 1 + _ := hh'
    _ ≤ _ := by linarith

private theorem omg_log_inverse_bound_r6v2 {t : ℝ} (ht : 2 ≤ t) :
    (∫ y : ℝ, y⁻¹ ∂((volume.restrict (Set.Ioc (2 : ℝ) t)).withDensity fun y => ENNReal.ofReal (1 / Real.log y))) ≤ (Real.log 2)⁻¹ * Real.log t := by
  rw [omg_integral_log_measure_r6v2 ht]
  set g : ℝ → ℝ := fun u => (Real.log 2)⁻¹ * u⁻¹
  have hleft : IntervalIntegrable (fun y : ℝ => y⁻¹ / Real.log y) volume 2 t := by
    apply ContinuousOn.intervalIntegrable
    rw [Set.uIcc_of_le ht]
    have hnot : Set.Icc (2 : ℝ) t ⊆ {0}ᶜ := fun u hu => by
      simp only [Set.mem_compl_iff, Set.mem_singleton_iff]
      linarith [hu.1]
    refine (continuousOn_id.inv₀ (fun u hu => ne_of_gt (lt_of_lt_of_le (by norm_num : (0 : ℝ) < 2) hu.1))).div
      (Real.continuousOn_log.mono hnot) (fun u hu => (Real.log_pos (by linarith [hu.1])).ne')
  have hright : IntervalIntegrable g volume 2 t := by
    apply ContinuousOn.intervalIntegrable
    rw [Set.uIcc_of_le ht]
    exact continuousOn_const.mul (continuousOn_id.inv₀ (fun u hu => ne_of_gt (lt_of_lt_of_le (by norm_num : (0 : ℝ) < 2) hu.1)))
  calc
    _ ≤ ∫ y in (2 : ℝ)..t, g y := by
      refine intervalIntegral.integral_mono_on ht hleft hright fun u hu => ?_
      have hpos : 0 < Real.log 2 := Real.log_pos (by norm_num)
      have hu0 : 0 < u := by linarith [hu.1]
      have hlog := Real.log_le_log (by norm_num : (0 : ℝ) < 2) hu.1
      dsimp [g]
      rw [div_eq_mul_inv, mul_comm (Real.log 2)⁻¹]
      exact mul_le_mul_of_nonneg_left (inv_anti₀ hpos hlog) (inv_nonneg.mpr hu0.le)
    _ = (Real.log 2)⁻¹ * Real.log (t / 2) := by
      simp only [g, intervalIntegral.integral_const_mul,
        integral_inv_of_pos (by norm_num : (0 : ℝ) < 2) (by linarith : 0 < t)]
    _ ≤ _ := mul_le_mul_of_nonneg_left (Real.log_le_log (by positivity) (by linarith))
      (inv_nonneg.mpr (Real.log_nonneg (by norm_num)))

private theorem omg_inverse_bounds_r6v2 {t : ℝ} (ht : 2 ≤ t) {L : ℝ} (hL : 1 ≤ L)
    (hlogt : Real.log t ≤ 2 * L) (μ : Measure ℝ)
    (hμ : μ = (∑ p ∈ ((Finset.range (⌊t⌋₊ + 1)).filter Nat.Prime), Measure.dirac (p : ℝ)) ∨ μ = ((volume.restrict (Set.Ioc (2 : ℝ) t)).withDensity fun y => ENNReal.ofReal (1 / Real.log y))) :
    0 ≤ (∫ y : ℝ, y⁻¹ ∂μ) ∧
      (∫ y : ℝ, y⁻¹ ∂μ) ≤ (4 + 2 / Real.log 2) * L := by
  have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have ha : 0 ≤ 2 / Real.log 2 := by positivity
  refine ⟨?_, ?_⟩
  · apply integral_nonneg_of_ae
    have hμ' : ∀ᵐ y ∂μ, 2 ≤ y := by
      rcases hμ with rfl | rfl
      · exact omg_ae_prime_measure_r6v2 t
      · exact omg_ae_log_measure_r6v2 t
    exact hμ'.mono fun u hu => inv_nonneg.mpr (by linarith)
  · rcases hμ with rfl | rfl
    · exact (omg_prime_inverse_bound_r6v2 ht).trans (by nlinarith [mul_nonneg ha (by linarith : 0 ≤ L)])
    · refine (omg_log_inverse_bound_r6v2 ht).trans ?_
      have h := mul_le_mul_of_nonneg_left hlogt (inv_nonneg.mpr h2.le)
      rw [div_eq_mul_inv, add_mul]
      nlinarith [h]

private theorem omg_slice_discrepancy_r6v2
    {m N : ℕ} {A x t CP : ℝ} {S : (Fin (m + 1) → ℝ) → Prop}
    (hA : 0 < A) (hx : 1 < x) (ht : 2 ≤ t) (hCP : 0 ≤ CP)
    (hxpow : Real.log x ^ A ≤ x ^ (11 / 200 : ℝ))
    (hpnt : ∀ a b : ℝ, 2 ≤ a → a ≤ b →
      |(((Finset.Ioc ⌊a⌋₊ ⌊b⌋₊).filter Nat.Prime).card : ℝ) - ∫ z in a..b, 1 / Real.log z| ≤
        CP * b * Real.log b ^ (-A))
    (hS2 : ∀ u : Fin (m + 1) → ℝ, S u → ∀ i, 2 < u i)
    (hSupper : ∀ u : Fin (m + 1) → ℝ, ∀ i, S u →
      u i ≤ t / ∏ j ∈ Finset.univ.erase i, u j)
    (hSlow : ∀ u : Fin (m + 1) → ℝ, ∀ i, S u → x ^ (11 / 200 : ℝ) ≤ u i)
    (hRoot : ∀ i : Fin (m + 1), ∀ u : Fin m → ℝ, (∀ j, 2 ≤ u j) →
      ∃ R : Finset ℝ, R.card ≤ N ∧ (2 : ℝ) ∈ R ∧ t / (∏ j, u j) ∈ R ∧
        ∀ v w : ℝ, 2 < v → 2 < w →
          (∀ ρ ∈ R, (ρ ≤ v ↔ ρ ≤ w) ∧ (v ≤ ρ ↔ w ≤ ρ)) →
            (S (i.insertNth v u) ↔ S (i.insertNth w u)))
    (i : Fin (m + 1)) (u : Fin m → ℝ) (hu : ∀ j, 2 ≤ u j) :
    |(∫ z, (if S (i.insertNth z u) then (1 : ℝ) else 0) ∂
        (∑ p ∈ ((Finset.range (⌊t⌋₊ + 1)).filter Nat.Prime), Measure.dirac (p : ℝ))) -
      (∫ z, (if S (i.insertNth z u) then (1 : ℝ) else 0) ∂
        ((volume.restrict (Set.Ioc (2 : ℝ) t)).withDensity fun y => ENNReal.ofReal (1 / Real.log y)))| ≤
      (((((N : ℝ) + 1) * (2 ^ (N : ℕ) + 1) + 2 ^ (N : ℕ) * CP * (11 / 200 : ℝ) ^ (-A)) *
        t * Real.log x ^ (-A)) * ∏ j : Fin m, (u j)⁻¹) := by
  classical
  let M : ℝ := ∏ j : Fin m, u j
  let Sl : ℝ → Prop := fun z => S (i.insertNth z u)
  let B : ℝ := t / M
  have hMpos : 0 < M := by
    dsimp [M]
    exact Finset.prod_pos (fun j _ => lt_of_lt_of_le (by norm_num : (0:ℝ) < 2) (hu j))
  have hMge1 : 1 ≤ M := by
    dsimp [M]
    exact Finset.one_le_prod₀ (fun j _ => le_trans (by norm_num : (1:ℝ) ≤ 2) (hu j))
  have hBpos : 0 < B := div_pos (by linarith) hMpos
  have hB0 : 0 ≤ B := hBpos.le
  have hBle : B ≤ t := div_le_self (by linarith) hMge1
  have hprod_insert : ∀ z : ℝ, ∏ j : Fin (m + 1), i.insertNth z u j = z * M := by
    intro z
    dsimp [M]
    exact Fin.prod_insertNth i z u
  have herase : ∀ z : ℝ, 0 < z →
      ∏ j ∈ Finset.univ.erase i, i.insertNth z u j = M := by
    intro z hz
    have h1 := Finset.mul_prod_erase Finset.univ (fun j : Fin (m + 1) => i.insertNth z u j)
      (Finset.mem_univ i)
    have h2 : ((i.insertNth z u : Fin (m + 1) → ℝ) i) = z := by simp
    have h3 := hprod_insert z
    -- h1 : (i.insertNth z u) i * ∏ erase = ∏ univ
    rw [h2, h3] at h1
    exact mul_left_cancel₀ hz.ne' h1
  have hval_i : ∀ z : ℝ, ((i.insertNth z u : Fin (m + 1) → ℝ) i) = z := fun z => by simp
  have hsupport : ∀ z, Sl z → 2 < z ∧ z ≤ B ∧ (11 / 200) * Real.log x ≤ Real.log z := by
    intro z hz
    have hz2 : 2 < z := by
      have := hS2 (i.insertNth z u) hz i
      simpa only [hval_i] using this
    have hzB : z ≤ B := by
      have hup := hSupper (i.insertNth z u) i hz
      have her := herase z (by linarith)
      have hval : ((i.insertNth z u : Fin (m + 1) → ℝ) i) = z := hval_i z
      -- replace erase product in hup
      have hprod_eq : ∏ j ∈ Finset.univ.erase i, (i.insertNth z u) j = M := her
      dsimp [B]
      rw [hprod_eq] at hup
      simpa only [hval] using hup
    have hslow := hSlow (i.insertNth z u) i hz
    have hslowz : x ^ (11 / 200 : ℝ) ≤ z := by simpa only [hval_i] using hslow
    have hlog : (11 / 200) * Real.log x ≤ Real.log z := by
      have hx0 : 0 < x := by linarith
      have := Real.log_le_log (Real.rpow_pos_of_pos hx0 (11 / 200 : ℝ)) hslowz
      rwa [Real.log_rpow hx0] at this
    exact ⟨hz2, hzB, hlog⟩
  have herror : (∃ z, Sl z) → 1 ≤ B * Real.log x ^ (-A) := by
    rintro ⟨z, hz⟩
    obtain ⟨-, hzB, -⟩ := hsupport z hz
    have hlow := hSlow (i.insertNth z u) i hz
    have hlowz : x ^ (11 / 200 : ℝ) ≤ z := by simpa only [hval_i] using hlow
    have hx0 : 0 < x := by linarith
    have hlogx : 0 < Real.log x := Real.log_pos hx
    have hsmall : Real.log x ^ A ≤ B := le_trans hxpow (le_trans hlowz hzB)
    have hmul : Real.log x ^ A * Real.log x ^ (-A) = 1 := by
      rw [← Real.rpow_add hlogx A (-A)]
      have hzero : A + -A = 0 := by ring
      rw [hzero]
      exact Real.rpow_zero _
    have hpos : 0 ≤ Real.log x ^ (-A) := Real.rpow_nonneg hlogx.le _
    calc (1 : ℝ) = Real.log x ^ A * Real.log x ^ (-A) := hmul.symm
      _ ≤ B * Real.log x ^ (-A) := mul_le_mul_of_nonneg_right hsmall hpos
  obtain ⟨R, hRcard, h2R, hBR, hsat⟩ := hRoot i u hu
  have hsat' : ∀ v w : ℝ, 2 < v → 2 < w →
      (∀ ρ ∈ R, (ρ ≤ v ↔ ρ ≤ w) ∧ (v ≤ ρ ↔ w ≤ ρ)) → (Sl v ↔ Sl w) := by
    intro v w hv hw hc
    exact hsat v w hv hw hc
  have herr := omg_cell_pnt_r6v2 (A := A) (x := x) (t := t) (B := B) (CP := CP) (N := N)
    (R := R) (S := Sl) hA (Real.log_pos hx) ht hBle hCP hpnt h2R hBR hRcard
    hsupport herror hB0 hsat'
  rw [omg_integral_prime_measure_r6v2, omg_integral_log_measure_r6v2 ht]
  have hsum : (∑ p ∈ ((Finset.range (⌊t⌋₊ + 1)).filter Nat.Prime),
      (if Sl (p : ℝ) then (1 : ℝ) else 0)) =
      (((((Finset.range (⌊t⌋₊ + 1)).filter Nat.Prime).filter
        (fun p : ℕ => Sl (p : ℝ))).card : ℕ) : ℝ) := by
    rw [← Finset.sum_filter]
    simp
  have hlogint : (∫ z in (2 : ℝ)..t, (if Sl z then (1 : ℝ) else 0) / Real.log z) =
      ∫ z in (2 : ℝ)..t, if Sl z then 1 / Real.log z else 0 := by
    apply intervalIntegral.integral_congr
    intro z hz
    by_cases hzS : Sl z <;> simp [hzS] <;> ring
  rw [hsum, hlogint]
  have hcalc : (((N : ℝ) + 1) * (2 ^ (N : ℕ) + 1) +
      2 ^ (N : ℕ) * CP * (11 / 200 : ℝ) ^ (-A)) * (B * Real.log x ^ (-A)) =
      (((((N : ℝ) + 1) * (2 ^ (N : ℕ) + 1) +
        2 ^ (N : ℕ) * CP * (11 / 200 : ℝ) ^ (-A)) * t * Real.log x ^ (-A)) *
        ∏ j : Fin m, (u j)⁻¹) := by
    dsimp [B, M]
    rw [div_eq_mul_inv, Finset.prod_inv_distrib]
    ring
  rw [← hcalc]
  exact herr

private theorem omg_mixed_discrepancy_r6v2 {m : ℕ} {t L : ℝ} (ht : 2 ≤ t) (hL : 1 ≤ L)
    (hlogt : Real.log t ≤ 2 * L) (μ ν : Fin (m + 1) → Measure ℝ)
    [∀ j, IsFiniteMeasure (μ j)] [∀ j, IsFiniteMeasure (ν j)]
    (i : Fin (m + 1))
    (hμ : ∀ j, μ j = (∑ p ∈ ((Finset.range (⌊t⌋₊ + 1)).filter Nat.Prime),
        Measure.dirac (p : ℝ)) ∨
      μ j = ((volume.restrict (Set.Ioc (2 : ℝ) t)).withDensity fun y => ENNReal.ofReal (1 / Real.log y)))
    (hagree : ∀ j, j ≠ i → μ j = ν j)
    (f : (Fin (m + 1) → ℝ) → ℝ) (hf : Measurable f) (hf1 : ∀ u, ‖f u‖ ≤ 1)
    {E : ℝ} (hE : 0 ≤ E)
    (hslice : ∀ u : Fin m → ℝ, (∀ j, 2 ≤ u j) →
      |(∫ z, f (i.insertNth z u) ∂μ i) - ∫ z, f (i.insertNth z u) ∂ν i| ≤
        E * ∏ j, (u j)⁻¹) :
    |(∫ u, f u ∂Measure.pi μ) - ∫ u, f u ∂Measure.pi ν| ≤
      E * ((4 + 2 / Real.log 2) * L) ^ m := by
  rw [omg_pi_split_r6v2 μ i f hf hf1, omg_pi_split_r6v2 ν i f hf hf1]
  have same : (fun j : Fin m => ν (i.succAbove j)) = fun j => μ (i.succAbove j) :=
    funext fun j => (hagree _ (Fin.succAbove_ne _ _)).symm
  rw [same]
  let τ : Fin m → Measure ℝ := fun j => μ (i.succAbove j)
  have hae (j : Fin m) : ∀ᵐ v ∂τ j, 2 ≤ v := by
    dsimp [τ]
    rcases hμ (i.succAbove j) with h | h <;> rw [h]
    · exact omg_ae_prime_measure_r6v2 t
    · exact omg_ae_log_measure_r6v2 t
  have hpoint : ∀ᵐ u ∂Measure.pi τ, ∀ j, 2 ≤ u j :=
    eventually_all.2 (fun j => (Measure.tendsto_eval_ae_ae (μ := τ)).eventually (hae j))
  let f₁ : (Fin m → ℝ) → ℝ := fun u => ∫ z, f (i.insertNth z u) ∂μ i
  let f₂ : (Fin m → ℝ) → ℝ := fun u => ∫ z, f (i.insertNth z u) ∂ν i
  have hmeas : Measurable (fun p : (Fin m → ℝ) × ℝ => f (i.insertNth p.2 p.1)) := by
    exact hf.comp ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) => ℝ) i).symm.measurable.comp
      measurable_swap)
  have hInt (σ : Measure ℝ) [IsFiniteMeasure σ] :
      Integrable (fun u : Fin m → ℝ => ∫ z, f (i.insertNth z u) ∂σ) (Measure.pi τ) :=
    (omg_integrable_bounded_r6v2 (μ := (Measure.pi τ).prod σ) hmeas (fun w => hf1 _)).integral_prod_left
  change |(∫ u, f₁ u ∂Measure.pi τ) - ∫ u, f₂ u ∂Measure.pi τ| ≤ _
  rw [← integral_sub (hInt (μ i)) (hInt (ν i)), ← Real.norm_eq_abs]
  have hInv : Integrable (fun u : Fin m → ℝ => ∏ j, (u j)⁻¹) (Measure.pi τ) :=
    Integrable.fintype_prod (fun j => omg_integrable_inv_r6v2 (hae j))
  refine (norm_integral_le_of_norm_le (hInv.const_mul E) ?_).trans ?_
  · exact hpoint.mono fun u hu => by simpa only [Real.norm_eq_abs] using hslice u hu
  rw [integral_const_mul, integral_fintype_prod_eq_prod]
  refine mul_le_mul_of_nonneg_left ?_ hE
  have hproduct : ∏ _j : Fin m, ((4 + 2 / Real.log 2) * L) = ((4 + 2 / Real.log 2) * L) ^ m := by
    simp
  rw [← hproduct]
  exact Finset.prod_le_prod₀
    (fun j _ => (omg_inverse_bounds_r6v2 ht hL hlogt (τ j) (hμ _)).1)
    (fun j _ => (omg_inverse_bounds_r6v2 ht hL hlogt (τ j) (hμ _)).2)

set_option maxHeartbeats 4000000 in
theorem omg_mixed_prime_vs_log_bound_r6v2
    {m N : ℕ} {ε A : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1 / 10 ^ 8)
    (hpnt : ∀ A : ℝ, 0 < A → ∃ C : ℝ, ∀ u v : ℝ, 2 ≤ u → u ≤ v →
      |(((Finset.Ioc ⌊u⌋₊ ⌊v⌋₊).filter Nat.Prime).card : ℝ) - ∫ w in u..v, 1 / Real.log w| ≤
        C * v * Real.log v ^ (-A))
    (S : ℝ → ℝ → (Fin (m + 1) → ℝ) → Prop)
    (hSmeas : ∀ x t : ℝ, Measurable (fun u : Fin (m + 1) → ℝ => if S x t u then (1 : ℝ) else 0))
    (hS2 : ∀ x t : ℝ, ∀ u : Fin (m + 1) → ℝ, S x t u → ∀ i, 2 < u i)
    (hSupper : ∀ x t : ℝ, ∀ u : Fin (m + 1) → ℝ, ∀ i, S x t u →
      u i ≤ t / ∏ j ∈ Finset.univ.erase i, u j)
    (hSlow : ∀ x t : ℝ, ∀ u : Fin (m + 1) → ℝ, ∀ i, S x t u →
      x ^ (11 / 200 : ℝ) ≤ u i)
    (hRoot : ∀ x t : ℝ, ∀ i : Fin (m + 1), ∀ u : Fin m → ℝ, (∀ j, 2 ≤ u j) →
      ∃ R : Finset ℝ, R.card ≤ N ∧ (2 : ℝ) ∈ R ∧ t / (∏ j, u j) ∈ R ∧
        ∀ v w : ℝ, 2 < v → 2 < w →
          (∀ ρ ∈ R, (ρ ≤ v ↔ ρ ≤ w) ∧ (v ≤ ρ ↔ w ≤ ρ)) →
            (S x t (i.insertNth v u) ↔ S x t (i.insertNth w u)))
    (hA : 0 < A) :
    ∃ C : ℝ, ∀ x : ℝ, C ≤ x → ∀ t : ℝ, x ^ (11 / 20 + ε) ≤ t →
      t ≤ 2 * x ^ (11 / 20 + ε) →
      |(∫ u, (if S x t u then (1 : ℝ) else 0) ∂Measure.pi (fun _ : Fin (m + 1) =>
            (∑ p ∈ ((Finset.range (⌊t⌋₊ + 1)).filter Nat.Prime), Measure.dirac (p : ℝ)))) -
        (∫ u, (if S x t u then (1 : ℝ) else 0) ∂Measure.pi (fun _ : Fin (m + 1) =>
            ((volume.restrict (Set.Ioc (2 : ℝ) t)).withDensity fun y => ENNReal.ofReal (1 / Real.log y))))| ≤
        C * x ^ (11 / 20 + ε) * Real.log x ^ (-A) := by
  let B : ℝ := A + (m : ℝ)
  have hB : 0 < B := by dsimp [B]; positivity
  obtain ⟨CP0, hCP0⟩ := hpnt B hB
  let CP : ℝ := |CP0|
  have hCP : 0 ≤ CP := abs_nonneg CP0
  have hP : ∀ u v : ℝ, 2 ≤ u → u ≤ v →
      |(((Finset.Ioc ⌊u⌋₊ ⌊v⌋₊).filter Nat.Prime).card : ℝ) - ∫ w in u..v, 1 / Real.log w| ≤
        CP * v * Real.log v ^ (-B) := by
    intro u v hu hv
    refine (hCP0 u v hu hv).trans ?_
    have hlogv : 0 ≤ Real.log v := Real.log_nonneg (by linarith)
    have hpow : 0 ≤ Real.log v ^ (-B) := Real.rpow_nonneg hlogv _
    have hCPle : CP0 ≤ CP := le_abs_self CP0
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCPle (by linarith)) hpow
  let K : ℝ := ((N : ℝ) + 1) * (2 ^ (N : ℕ) + 1) +
    2 ^ (N : ℕ) * CP * (11 / 200 : ℝ) ^ (-B)
  have hK : 0 ≤ K := by positivity
  let D : ℝ := 4 + 2 / Real.log 2
  have hD : 0 ≤ D := by
    dsimp [D]
    have h : 0 < Real.log 2 := Real.log_pos (by norm_num)
    positivity
  have hlarge : ∀ᶠ x : ℝ in Filter.atTop, 3 ≤ x ^ (11 / 200 : ℝ) :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 11 / 200)).eventually (Filter.eventually_ge_atTop 3)
  have hpowx : ∀ᶠ x : ℝ in Filter.atTop, ‖Real.log x ^ B‖ ≤ 1 * ‖x ^ (11 / 200 : ℝ)‖ :=
    Asymptotics.isLittleO_iff.mp (isLittleO_log_rpow_rpow_atTop B (by norm_num : (0 : ℝ) < 11 / 200)) one_pos
  obtain ⟨x0, hx0⟩ := Filter.eventually_atTop.1 (hlarge.and hpowx)
  let Cbig : ℝ := max (Real.exp 1) (max x0 (2 * ((m + 1 : ℕ) : ℝ) * K * D ^ m))
  refine ⟨Cbig, fun x hx t ht1 ht2 => ?_⟩
  have hxexp : Real.exp 1 ≤ x := (le_max_left _ _).trans hx
  have hx1 : 1 < x := (Real.one_lt_exp_iff.mpr zero_lt_one).trans_le hxexp
  have hx0pos : 0 < x := by linarith
  have hlogx : 1 ≤ Real.log x := by
    simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) hxexp
  have hlogxpos : 0 < Real.log x := by linarith
  have hx0' : x0 ≤ x := (le_max_left _ _).trans ((le_max_right _ _).trans hx)
  obtain ⟨hx3, hxp⟩ := hx0 x hx0'
  have hxpow : Real.log x ^ B ≤ x ^ (11 / 200 : ℝ) := by
    have hxp' := hxp
    rw [Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_nonneg (Real.rpow_nonneg hlogxpos.le B),
      abs_of_nonneg (Real.rpow_nonneg hx0pos.le (11 / 200 : ℝ)), one_mul] at hxp'
    exact hxp' 
  have hY0 : 0 < x ^ (11 / 20 + ε) := Real.rpow_pos_of_pos hx0pos _
  have hsY : x ^ (11 / 200 : ℝ) ≤ x ^ (11 / 20 + ε) :=
    Real.rpow_le_rpow_of_exponent_le hx1.le (by linarith)
  have ht3 : 3 ≤ t := le_trans (le_trans hx3 hsY) ht1
  have ht : 2 ≤ t := by linarith
  have hlogt : Real.log t ≤ 2 * Real.log x := by
    have h := Real.log_le_log (by linarith : 0 < t) ht2
    rw [Real.log_mul (by norm_num) hY0.ne', Real.log_rpow hx0pos] at h
    nlinarith [Real.log_two_lt_d9, mul_nonneg (show 0 ≤ (1 / 10 ^ 8 : ℝ) - ε by linarith)
      (show 0 ≤ Real.log x by linarith)]
  let PM : Measure ℝ := ∑ p ∈ ((Finset.range (⌊t⌋₊ + 1)).filter Nat.Prime), Measure.dirac (p : ℝ)
  let LM : Measure ℝ := ((volume.restrict (Set.Ioc (2 : ℝ) t)).withDensity fun y => ENNReal.ofReal (1 / Real.log y))
  let f : (Fin (m + 1) → ℝ) → ℝ := fun u => if S x t u then (1 : ℝ) else 0
  have hfmeas : Measurable f := by
    dsimp [f]
    exact hSmeas x t
  have hf1 : ∀ u, ‖f u‖ ≤ 1 := by
    intro u
    dsimp [f]
    split_ifs <;> norm_num
  let μk : ℕ → Fin (m + 1) → Measure ℝ := fun k j => if j.val < k then PM else LM
  let I : ℕ → ℝ := fun k => ∫ u, f u ∂Measure.pi (μk k)
  have hfin_k : ∀ (k : ℕ) (j : Fin (m + 1)), IsFiniteMeasure (μk k j) := by
    intro k j
    dsimp [μk]
    split_ifs
    · exact omg_prime_measure_finite_r6v2 t
    · exact omg_log_measure_finite_r6v2 t
  have hμk_src : ∀ (k : ℕ) (j : Fin (m + 1)), μk k j = PM ∨ μk k j = LM := by
    intro k j
    dsimp [μk]
    split_ifs <;> simp
  have hμk_expr : ∀ (k : ℕ) (j : Fin (m + 1)),
      μk k j = (∑ p ∈ ((Finset.range (⌊t⌋₊ + 1)).filter Nat.Prime), Measure.dirac (p : ℝ)) ∨
      μk k j = ((volume.restrict (Set.Ioc (2 : ℝ) t)).withDensity fun y => ENNReal.ofReal (1 / Real.log y)) := by
    intro k j
    rcases hμk_src k j with h | h
    · left; simpa only [PM] using h
    · right; simpa only [LM] using h
  have hstep : ∀ k : ℕ, k < m + 1 → |I (k + 1) - I k| ≤
      2 * K * D ^ m * x ^ (11 / 20 + ε) * Real.log x ^ (-A) := by
    intro k hk
    let i : Fin (m + 1) := ⟨k, hk⟩
    haveI : ∀ j : Fin (m + 1), IsFiniteMeasure (μk (k + 1) j) := fun j => hfin_k (k + 1) j
    haveI : ∀ j : Fin (m + 1), IsFiniteMeasure (μk k j) := fun j => hfin_k k j
    have hsame : ∀ j : Fin (m + 1), j ≠ i → μk (k + 1) j = μk k j := by
      intro j hj
      have hne : j.val ≠ k := fun h => hj (Fin.ext h)
      have hiff : j.val < k + 1 ↔ j.val < k := by omega
      simp only [μk, hiff]
    have hval1 : μk (k + 1) i = PM := by simp [μk, i]
    have hval0 : μk k i = LM := by simp [μk, i]
    have hslice : ∀ u : Fin m → ℝ, (∀ j, 2 ≤ u j) →
        |(∫ z, f (i.insertNth z u) ∂μk (k + 1) i) - ∫ z, f (i.insertNth z u) ∂μk k i| ≤
          (K * t * Real.log x ^ (-B)) * ∏ j, (u j)⁻¹ := by
      intro u hu
      rw [hval1, hval0]
      have h := omg_slice_discrepancy_r6v2 (m := m) (N := N) (A := B) (x := x) (t := t)
        (CP := CP) (S := fun u => S x t u) hB hx1 ht hCP hxpow hP
        (fun u hu => hS2 x t u hu) (fun u i hu => hSupper x t u i hu)
        (fun u i hu => hSlow x t u i hu) (fun i u hu => hRoot x t i u hu) i u hu
      simpa only [f, K] using h
    have hE0 : 0 ≤ K * t * Real.log x ^ (-B) := by
      have h1 : 0 ≤ t := by linarith
      have h2 : 0 ≤ Real.log x ^ (-B) := Real.rpow_nonneg hlogxpos.le _
      exact mul_nonneg (mul_nonneg hK h1) h2
    have hmd := omg_mixed_discrepancy_r6v2 (m := m) (t := t) (L := Real.log x)
      ht hlogx hlogt (μk (k + 1)) (μk k) i (hμk_expr (k + 1)) hsame
      f hfmeas hf1 hE0 hslice
    change |I (k + 1) - I k| ≤ _
    refine hmd.trans ?_
    have hcancel : Real.log x ^ (-B) * Real.log x ^ (m : ℕ) = Real.log x ^ (-A) := by
      rw [← Real.rpow_natCast, ← Real.rpow_add hlogxpos]
      congr 1
      dsimp [B]
      ring
    have hnonK : 0 ≤ K := hK
    have hDpow : 0 ≤ D ^ m := pow_nonneg hD m
    calc (K * t * Real.log x ^ (-B)) * (D * Real.log x) ^ m
        = K * D ^ m * t * (Real.log x ^ (-B) * Real.log x ^ (m : ℕ)) := by
          rw [mul_pow]
          ring
      _ = K * D ^ m * t * Real.log x ^ (-A) := by rw [hcancel]
      _ ≤ K * D ^ m * (2 * x ^ (11 / 20 + ε)) * Real.log x ^ (-A) := by
          have h1 : 0 ≤ Real.log x ^ (-A) := Real.rpow_nonneg hlogxpos.le _
          have h2 : 0 ≤ K * D ^ m := mul_nonneg hnonK hDpow
          gcongr
      _ = 2 * K * D ^ m * x ^ (11 / 20 + ε) * Real.log x ^ (-A) := by ring
  let Cterm : ℝ := 2 * K * D ^ m * x ^ (11 / 20 + ε) * Real.log x ^ (-A)
  have htel : ∀ n : ℕ, n ≤ m + 1 → I n - I 0 = ∑ k ∈ Finset.range n, (I (k + 1) - I k) := by
    intro n hn
    induction n with
    | zero => simp
    | succ n ih =>
      have hn' : n ≤ m + 1 := by omega
      have hih := ih hn'
      rw [Finset.sum_range_succ, ← hih]
      ring
  have hdiff : |I (m + 1) - I 0| ≤ ((m + 1 : ℕ) : ℝ) * Cterm := by
    rw [htel (m + 1) le_rfl]
    refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
    calc ∑ k ∈ Finset.range (m + 1), |I (k + 1) - I k|
        ≤ ∑ k ∈ Finset.range (m + 1), Cterm := by
          refine Finset.sum_le_sum (fun k hk => ?_)
          have hk' : k < m + 1 := Finset.mem_range.mp hk
          simpa only [Cterm] using hstep k hk'
      _ = ((m + 1 : ℕ) : ℝ) * Cterm := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have hI0 : I 0 = ∫ u, (if S x t u then (1 : ℝ) else 0) ∂Measure.pi (fun _ : Fin (m + 1) => LM) := by
    dsimp [I, f]
    have hf0 : μk 0 = fun _ : Fin (m + 1) => LM := by
      funext j
      dsimp [μk]
    rw [hf0]
  have hIm : I (m + 1) = ∫ u, (if S x t u then (1 : ℝ) else 0) ∂Measure.pi (fun _ : Fin (m + 1) => PM) := by
    dsimp [I, f]
    have hfm : μk (m + 1) = fun _ : Fin (m + 1) => PM := by
      funext j
      dsimp [μk]
      have hj : j.val < m + 1 := j.isLt
      simp [hj]
    rw [hfm]
  rw [← hIm, ← hI0]
  refine hdiff.trans ?_
  have hYL0 : 0 ≤ x ^ (11 / 20 + ε) * Real.log x ^ (-A) :=
    mul_nonneg (Real.rpow_nonneg hx0pos.le _) (Real.rpow_nonneg hlogxpos.le _)
  have hCge : ((m + 1 : ℕ) : ℝ) * (2 * K * D ^ m) ≤ Cbig := by
    have h1 : 2 * ((m + 1 : ℕ) : ℝ) * K * D ^ m ≤ Cbig :=
      (le_max_right _ _).trans (le_max_right _ _)
    calc ((m + 1 : ℕ) : ℝ) * (2 * K * D ^ m)
        = 2 * ((m + 1 : ℕ) : ℝ) * K * D ^ m := by ring
      _ ≤ Cbig := h1
  calc ((m + 1 : ℕ) : ℝ) * Cterm
      = (((m + 1 : ℕ) : ℝ) * (2 * K * D ^ m)) *
        (x ^ (11 / 20 + ε) * Real.log x ^ (-A)) := by
        dsimp [Cterm]; ring
    _ ≤ Cbig * (x ^ (11 / 20 + ε) * Real.log x ^ (-A)) :=
        mul_le_mul_of_nonneg_right hCge hYL0
    _ = Cbig * x ^ (11 / 20 + ε) * Real.log x ^ (-A) := by ring


private theorem omg_form_compare_r6v2 (q : ℝ × ℝ) {v w : ℝ} (hv : 0 < v) (hw : 0 < w)
    (h : (Real.exp (-q.2 / q.1) ≤ v ↔ Real.exp (-q.2 / q.1) ≤ w) ∧
      (v ≤ Real.exp (-q.2 / q.1) ↔ w ≤ Real.exp (-q.2 / q.1))) :
    (q.1 * Real.log v + q.2 ≤ 0 ↔ q.1 * Real.log w + q.2 ≤ 0) ∧
      (q.1 * Real.log v + q.2 < 0 ↔ q.1 * Real.log w + q.2 < 0) := by
  have root_pos : 0 < Real.exp (-q.2 / q.1) := Real.exp_pos _
  have log_root : Real.log (Real.exp (-q.2 / q.1)) = -q.2 / q.1 := Real.log_exp _
  have hlog₁ : (Real.log (Real.exp (-q.2 / q.1)) ≤ Real.log v ↔
      Real.log (Real.exp (-q.2 / q.1)) ≤ Real.log w) := by
    simpa only [Real.log_le_log_iff root_pos hv, Real.log_le_log_iff root_pos hw] using h.1
  have hlog₂ : (Real.log v ≤ Real.log (Real.exp (-q.2 / q.1)) ↔
      Real.log w ≤ Real.log (Real.exp (-q.2 / q.1))) := by
    simpa only [Real.log_le_log_iff hv root_pos, Real.log_le_log_iff hw root_pos] using h.2
  rw [log_root] at hlog₁ hlog₂
  rcases lt_trichotomy q.1 0 with hneg | hzero | hpos
  · have hle (u : ℝ) : q.1 * u + q.2 ≤ 0 ↔ -q.2 / q.1 ≤ u := by
      rw [div_le_iff_of_neg hneg]
      constructor <;> intro hh <;> linarith
    have hlt (u : ℝ) : q.1 * u + q.2 < 0 ↔ -q.2 / q.1 < u := by
      rw [div_lt_iff_of_neg hneg]
      constructor <;> intro hh <;> linarith
    simp only [hle, hlt]
    exact ⟨hlog₁, by simpa only [not_le] using not_congr hlog₂⟩
  · simp [hzero]
  · have hle (u : ℝ) : q.1 * u + q.2 ≤ 0 ↔ u ≤ -q.2 / q.1 := by
      rw [le_div_iff₀ hpos]
      constructor <;> intro hh <;> linarith
    have hlt (u : ℝ) : q.1 * u + q.2 < 0 ↔ u < -q.2 / q.1 := by
      rw [lt_div_iff₀ hpos]
      constructor <;> intro hh <;> linarith
    simp only [hle, hlt]
    exact ⟨hlog₂, by simpa only [not_le] using not_congr hlog₁⟩

private theorem omg_pair_region_eval_r6v2 (ε z : ℝ) (L m n : ℝ × ℝ)
    (hL : 0 < L.1 * z + L.2) :
    let ev : (ℝ × ℝ) → ℝ := fun q => q.1 * z + q.2
    upperPairRegion ε (ev m / ev L) (ev n / ev L) ↔
      ev (n - m) ≤ 0 ∧
      ev (m - (1 / 2 : ℝ) • L) ≤ 0 ∧
      ev (((1 + 7 * (2 * (1 / 16 - 1 / 10 ^ 5))) / 15 - ε) • L - n) ≤ 0 ∧
      ev (n - ((36 * (2 * (1 / 16 - 1 / 10 ^ 5)) - 2) / 11 - ε) • L) ≤ 0 ∧
      ((ev ((2 : ℝ) • n - m - (2 * (1 / 16 - 1 / 10 ^ 5) - ε) • L) ≤ 0 ∧
        ev (m - ((36 * (2 * (1 / 16 - 1 / 10 ^ 5)) - 2) / 11 - ε) • L) ≤ 0) ∨
       (ev ((4 : ℝ) • m + (3 : ℝ) • n - (2 + (2 * (1 / 16 - 1 / 10 ^ 5) - ε)) • L) ≤ 0 ∧
        ev ((2 - (2 * (1 / 16 - 1 / 10 ^ 5) - ε)) • L - ((4 : ℝ) • m + (3 : ℝ) • n)) ≤ 0) ∨
       (ev ((4 : ℝ) • m + n - (2 + (2 * (1 / 16 - 1 / 10 ^ 5) - ε)) • L) ≤ 0 ∧
        ev ((2 - (2 * (1 / 16 - 1 / 10 ^ 5) - ε)) • L - ((4 : ℝ) • m + n)) ≤ 0)) := by
  dsimp only
  have eadd : ∀ a b : ℝ × ℝ, (a + b).1 * z + (a + b).2 =
      (a.1 * z + a.2) + (b.1 * z + b.2) := by
    intro a b; simp only [Prod.fst_add, Prod.snd_add]; ring
  have esub : ∀ a b : ℝ × ℝ, (a - b).1 * z + (a - b).2 =
      (a.1 * z + a.2) - (b.1 * z + b.2) := by
    intro a b; simp only [Prod.fst_sub, Prod.snd_sub]; ring
  have esmul : ∀ (c : ℝ) (a : ℝ × ℝ), (c • a).1 * z + (c • a).2 = c * (a.1 * z + a.2) := by
    intro c a; simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring
  simp only [eadd, esub, esmul]
  set d := L.1 * z + L.2
  have hdpos : 0 < d := by dsimp [d]; exact hL
  have hd : d ≠ 0 := hdpos.ne'
  set u := m.1 * z + m.2
  set v := n.1 * z + n.2
  set c : ℝ := 2 * (1 / 16 - 1 / 10 ^ 5) - ε
  have hfirst : 2 * (v / d) - 2 * (1 / 16 - 1 / 10 ^ 5) + ε = (2 * v - c * d) / d := by
    dsimp only [c]; field_simp [hd] <;> ring
  have hsecond : 4 * (u / d) + 3 * (v / d) - 2 = (4 * u + 3 * v - 2 * d) / d := by
    field_simp [hd] <;> ring
  have hthird : 4 * (u / d) + v / d - 2 = (4 * u + v - 2 * d) / d := by
    field_simp [hd] <;> ring
  unfold upperPairRegion
  rw [hfirst, hsecond, hthird]
  simp only [abs_le, div_le_div_iff_of_pos_right hdpos,
    div_le_iff₀ hdpos, le_div_iff₀ hdpos]
  have e1 : 2 * v - c * d ≤ u ↔ 2 * v - u ≤ c * d := by
    constructor <;> intro hh <;> linarith
  have e2 (b : ℝ) : b - 2 * d ≤ c * d ↔ b ≤ (2 + c) * d := by
    rw [add_mul]; constructor <;> intro hh <;> linarith
  have e3 (b : ℝ) : -c * d ≤ b - 2 * d ↔ (2 - c) * d ≤ b := by
    rw [sub_mul, neg_mul]; constructor <;> intro hh <;> linarith
  rw [e1, e2, e2, e3, e3]
  simp only [sub_nonpos]
  tauto

private theorem omg_pair_region_sat_r6v2 (ε : ℝ) (L m n : ℝ × ℝ) {v w : ℝ}
    (hv0 : 0 < L.1 * v + L.2) (hw0 : 0 < L.1 * w + L.2)
    (h : ∀ q ∈ (let c := 2 * (1 / 16 - 1 / 10 ^ 5) - ε
      let k := (36 * (2 * (1 / 16 - 1 / 10 ^ 5)) - 2) / 11 - ε
      [n - m, m - (1 / 2 : ℝ) • L,
        ((1 + 7 * (2 * (1 / 16 - 1 / 10 ^ 5))) / 15 - ε) • L - n,
        n - k • L, (2 : ℝ) • n - m - c • L, m - k • L,
        (4 : ℝ) • m + (3 : ℝ) • n - (2 + c) • L,
        (2 - c) • L - ((4 : ℝ) • m + (3 : ℝ) • n),
        (4 : ℝ) • m + n - (2 + c) • L,
        (2 - c) • L - ((4 : ℝ) • m + n)] : List (ℝ × ℝ)),
      q.1 * v + q.2 ≤ 0 ↔ q.1 * w + q.2 ≤ 0) :
    upperPairRegion ε ((m.1 * v + m.2) / (L.1 * v + L.2))
        ((n.1 * v + n.2) / (L.1 * v + L.2)) ↔
      upperPairRegion ε ((m.1 * w + m.2) / (L.1 * w + L.2))
        ((n.1 * w + n.2) / (L.1 * w + L.2)) := by
  have hv := omg_pair_region_eval_r6v2 ε v L m n hv0
  have hw := omg_pair_region_eval_r6v2 ε w L m n hw0
  dsimp only at hv hw
  rw [hv, hw]
  simp only [h (n - m) (by simp), h (m - (1 / 2 : ℝ) • L) (by simp),
    h (((1 + 7 * (2 * (1 / 16 - 1 / 10 ^ 5))) / 15 - ε) • L - n) (by simp),
    h (n - ((36 * (2 * (1 / 16 - 1 / 10 ^ 5)) - 2) / 11 - ε) • L) (by simp),
    h ((2 : ℝ) • n - m - (2 * (1 / 16 - 1 / 10 ^ 5) - ε) • L) (by simp),
    h (m - ((36 * (2 * (1 / 16 - 1 / 10 ^ 5)) - 2) / 11 - ε) • L) (by simp),
    h ((4 : ℝ) • m + (3 : ℝ) • n - (2 + (2 * (1 / 16 - 1 / 10 ^ 5) - ε)) • L) (by simp),
    h ((2 - (2 * (1 / 16 - 1 / 10 ^ 5) - ε)) • L - ((4 : ℝ) • m + (3 : ℝ) • n)) (by simp),
    h ((4 : ℝ) • m + n - (2 + (2 * (1 / 16 - 1 / 10 ^ 5) - ε)) • L) (by simp),
    h ((2 - (2 * (1 / 16 - 1 / 10 ^ 5) - ε)) • L - ((4 : ℝ) • m + n)) (by simp)]


theorem omg_region_root_r6v2
    {m : ℕ} (hm3 : 3 ≤ m) (hm7 : m ≤ 7) {ε : ℝ} (hε8 : ε ≤ 1 / 10 ^ 8)
    (x t : ℝ) (i : Fin (m + 1)) (u : Fin m → ℝ) (hu : ∀ j, 2 ≤ u j)
    (Reg : (Fin (m + 1) → ℝ) → Prop)
    (hReg : ∀ w, Reg w ↔
      (∀ j, 2 < w j) ∧
      Real.log (x ^ (11 / 20 + ε)) < Real.log (∏ j, w j) ∧
      Real.log (∏ j, w j) ≤ Real.log t ∧
      upperC1 ε * Real.log (∏ j, w j) ≤ Real.log (w ⟨2, by omega⟩) ∧
      Real.log (w ⟨2, by omega⟩) < Real.log (w ⟨1, by omega⟩) ∧
      Real.log (w ⟨1, by omega⟩) < Real.log (w ⟨0, by omega⟩) ∧
      Real.log (w ⟨0, by omega⟩) < upperC4 ε * Real.log (∏ j, w j) ∧
      (∀ j : Fin (m + 1), 3 ≤ j.val →
        Real.log (w ⟨2, by omega⟩) < Real.log (w j)) ∧
      (∀ j : Fin (m + 1), 3 ≤ j.val → ∀ hj : j.val + 1 < m + 1,
        Real.log (w j) < Real.log (w ⟨j.val + 1, hj⟩)) ∧
      (∀ j k : Fin (m + 1), j ≠ k → Real.log (w j) ≠ Real.log (w k)) ∧
      ¬ upperPrimeCovered ε
        (Real.log (w ⟨0, by omega⟩) / Real.log (∏ j, w j))
        (Real.log (w ⟨1, by omega⟩) / Real.log (∏ j, w j))
        (Real.log (w ⟨2, by omega⟩) / Real.log (∏ j, w j))) :
    ∃ R : Finset ℝ, R.card ≤ 220 ∧ (2 : ℝ) ∈ R ∧ t / (∏ j, u j) ∈ R ∧
      ∀ v w : ℝ, 2 < v → 2 < w →
        (∀ ρ ∈ R, (ρ ≤ v ↔ ρ ≤ w) ∧ (v ≤ ρ ↔ w ≤ ρ)) →
          (Reg (i.insertNth v u) ↔ Reg (i.insertNth w u)) := by
  classical
  let j0 : Fin (m + 1) := ⟨0, by omega⟩
  let j1 : Fin (m + 1) := ⟨1, by omega⟩
  let j2 : Fin (m + 1) := ⟨2, by omega⟩
  let K : Fin (m + 1) → ℝ := i.insertNth 2 u
  let f : Fin (m + 1) → ℝ × ℝ := fun j => if j = i then (1, 0) else (0, Real.log (K j))
  let Lp : ℝ × ℝ := ∑ j : Fin (m + 1), f j
  let cpair : ℝ := 2 * (1 / 16 - 1 / 10 ^ 5) - ε
  let kpair : ℝ := (36 * (2 * (1 / 16 - 1 / 10 ^ 5)) - 2) / 11 - ε
  let PF : (ℝ × ℝ) → (ℝ × ℝ) → List (ℝ × ℝ) := fun a b =>
    [b - a, a - (1 / 2 : ℝ) • Lp,
      ((1 + 7 * (2 * (1 / 16 - 1 / 10 ^ 5))) / 15 - ε) • Lp - b,
      b - kpair • Lp, (2 : ℝ) • b - a - cpair • Lp, a - kpair • Lp,
      (4 : ℝ) • a + (3 : ℝ) • b - (2 + cpair) • Lp,
      (2 - cpair) • Lp - ((4 : ℝ) • a + (3 : ℝ) • b),
      (4 : ℝ) • a + b - (2 + cpair) • Lp,
      (2 - cpair) • Lp - ((4 : ℝ) • a + b)]
  let f0 := f j0
  let f1 := f j1
  let f2 := f j2
  let baseForms : List (ℝ × ℝ) :=
    [(0, Real.log (x ^ (11 / 20 + ε))) - Lp, Lp - (0, Real.log t),
      upperC1 ε • Lp - f2, f2 - f1, f1 - f0, f0 - upperC4 ε • Lp]
  let pairFormsAll : List (ℝ × ℝ) :=
    ((Finset.univ : Finset (Fin (m + 1) × Fin (m + 1))).toList).map
      (fun p => f p.1 - f p.2)
  let qForms : List (ℝ × ℝ) :=
    ((Finset.univ : Finset (Fin (m + 1))).toList).map
      (fun j => if 3 ≤ j.val then f2 - f j else 0)
  let coveredPairs : List ((ℝ × ℝ) × (ℝ × ℝ)) :=
    [(f0, f1), (f1, f0), (f0, f2), (f2, f0), (f1, f2), (f2, f1),
      (f0 + f1, f2), (f2, f0 + f1), (f0 + f2, f1), (f1, f0 + f2),
      (f1 + f2, f0), (f0, f1 + f2)]
  let coveredForms : List (ℝ × ℝ) := coveredPairs.flatMap (fun p => PF p.1 p.2)
  let forms : List (ℝ × ℝ) := baseForms ++ pairFormsAll ++ qForms ++ coveredForms
  let M : ℝ := ∏ j : Fin m, u j
  let B : ℝ := t / M
  let R : Finset ℝ := ({2, B} : Finset ℝ) ∪ (forms.map (fun q => Real.exp (-q.2 / q.1))).toFinset
  -- length/card bound
  have hbase_len : baseForms.length = 6 := by simp [baseForms]
  have hpair_len : pairFormsAll.length = (m + 1) * (m + 1) := by
    dsimp [pairFormsAll]
    rw [List.length_map, Finset.length_toList]
    simp [Fintype.card_prod]
  have hq_len : qForms.length = m + 1 := by
    dsimp [qForms]
    rw [List.length_map, Finset.length_toList]
    simp
  have hcov_len : coveredForms.length = 120 := by
    dsimp [coveredForms, coveredPairs]
    simp [PF]
  have hforms_len_le : forms.length ≤ 200 := by
    dsimp [forms]
    rw [List.length_append, List.length_append, List.length_append, hbase_len, hpair_len,
      hq_len, hcov_len]
    have hm1 : m + 1 ≤ 8 := by omega
    have hsq : (m + 1) * (m + 1) ≤ 64 := Nat.mul_le_mul hm1 hm1
    omega
  have hRcard : R.card ≤ 220 := by
    dsimp [R]
    have h1 : (({2, B} : Finset ℝ) ∪ (forms.map (fun q => Real.exp (-q.2 / q.1))).toFinset).card ≤
        ({2, B} : Finset ℝ).card + (forms.map (fun q => Real.exp (-q.2 / q.1))).toFinset.card :=
      Finset.card_union_le _ _
    have h2 : ({2, B} : Finset ℝ).card ≤ 2 := by
      have hcl := Finset.card_insert_le (2 : ℝ) ({B} : Finset ℝ)
      simp only [Finset.card_singleton] at hcl
      simpa using hcl
    have h3 : (forms.map (fun q => Real.exp (-q.2 / q.1))).toFinset.card ≤ forms.length := by
      refine le_trans (List.toFinset_card_le _) ?_
      simp
    omega
  have h2mem : (2 : ℝ) ∈ R := by
    dsimp [R]
    exact Finset.mem_union_left _ (by simp)
  have hBmem : B ∈ R := by
    dsimp [R]
    exact Finset.mem_union_left _ (by simp [B])
  refine ⟨R, hRcard, h2mem, hBmem, fun v w hv hw hcell => ?_⟩
  have hv0 : 0 < v := by linarith
  have hw0 : 0 < w := by linarith
  have hsign : ∀ q ∈ forms,
      ((q.1 * Real.log v + q.2 ≤ 0 ↔ q.1 * Real.log w + q.2 ≤ 0) ∧
       (q.1 * Real.log v + q.2 < 0 ↔ q.1 * Real.log w + q.2 < 0)) := by
    intro q hq
    have hroot_in : Real.exp (-q.2 / q.1) ∈ R := by
      dsimp [R]
      refine Finset.mem_union_right _ ?_
      rw [List.mem_toFinset]
      exact List.mem_map.mpr ⟨q, hq, rfl⟩
    exact omg_form_compare_r6v2 q hv0 hw0 (hcell _ hroot_in)
  have hle := fun q hq => (hsign q hq).1
  have hlt := fun q hq => (hsign q hq).2
  have hupd (z : ℝ) : Function.update K i z = i.insertNth z u := by
    funext j
    by_cases hj : j = i
    · subst j
      simp [K]
    · rw [Function.update_of_ne hj]
      obtain ⟨k, hk⟩ := Fin.exists_succAbove_eq (x := j) (y := i) hj
      rw [← hk]
      simp [K]
  have hprod (z : ℝ) : ∏ j : Fin (m + 1), Function.update K i z j = z * M := by
    rw [hupd z]
    dsimp [M]
    exact Fin.prod_insertNth i z u
  have hK_pos (j : Fin (m + 1)) : 0 < K j := by
    by_cases hj : j = i
    · subst j; simp [K]
    · obtain ⟨k, hk⟩ := Fin.exists_succAbove_eq (x := j) (y := i) hj
      rw [← hk]
      simp only [K, Fin.insertNth_apply_succAbove]
      have := hu k
      linarith
  have hupd_pos (z : ℝ) (hz : 0 < z) (j : Fin (m + 1)) :
      0 < Function.update K i z j := by
    by_cases hj : j = i
    · subst j; simpa using hz
    · rw [Function.update_of_ne hj]; exact hK_pos j
  have hprod_pos (z : ℝ) (hz : 0 < z) :
      0 < ∏ j : Fin (m + 1), Function.update K i z j := by
    exact Finset.prod_pos (fun j _ => hupd_pos z hz j)
  have heval_f (z : ℝ) (j : Fin (m + 1)) :
      (f j).1 * Real.log z + (f j).2 = Real.log (Function.update K i z j) := by
    by_cases hj : j = i
    · subst j; simp [f]
    · rw [Function.update_of_ne hj]
      simp [f, hj]
  have heval_L (z : ℝ) (hz : 0 < z) :
      Lp.1 * Real.log z + Lp.2 = Real.log (∏ j : Fin (m + 1), Function.update K i z j) := by
    have hsum : Lp.1 * Real.log z + Lp.2 =
        ∑ j : Fin (m + 1), ((f j).1 * Real.log z + (f j).2) := by
      dsimp [Lp]
      rw [Prod.fst_sum, Prod.snd_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
    rw [hsum]
    simp_rw [heval_f z]
    rw [Real.log_prod]
    intro j _
    exact (hupd_pos z hz j).ne'
  have hL_pos (z : ℝ) (hz : 2 < z) : 0 < Lp.1 * Real.log z + Lp.2 := by
    rw [heval_L z (by linarith)]
    apply Real.log_pos
    rw [hprod z]
    dsimp [M]
    have hz2 : (2 : ℝ) < z := hz
    have hMge1 : (1 : ℝ) ≤ ∏ j : Fin m, u j := by
      refine Finset.one_le_prod₀ ?_
      intro j _
      exact le_trans (by norm_num : (1:ℝ) ≤ 2) (hu j)
    have hz1 : (1 : ℝ) < z := by linarith
    have hzM : 1 < z * ∏ j : Fin m, u j := by
      calc (1 : ℝ) < z := hz1
        _ = z * 1 := by ring
        _ ≤ z * ∏ j : Fin m, u j := mul_le_mul_of_nonneg_left hMge1 (by linarith)
    exact hzM
  -- evaluate the base forms
  have hbase_ev (q : ℝ × ℝ) (hq : q ∈ baseForms) : True := trivial
  have eY : (Real.log (x ^ (11 / 20 + ε)) < Real.log (∏ j, Function.update K i v j)) ↔
      (Real.log (x ^ (11 / 20 + ε)) < Real.log (∏ j, Function.update K i w j)) := by
    let q := (0, Real.log (x ^ (11 / 20 + ε))) - Lp
    have hqmem : q ∈ forms := by simp [forms, baseForms, q, f0, f1, f2, j0, j1, j2]
    have hq := hlt q hqmem
    have ev (z : ℝ) (hz : 0 < z) : q.1 * Real.log z + q.2 =
        Real.log (x ^ (11 / 20 + ε)) - Real.log (∏ j, Function.update K i z j) := by
      dsimp [q]
      have := heval_L z hz
      linarith
    have hsub (z : ℝ) (hz : 0 < z) :
        (Real.log (x ^ (11 / 20 + ε)) < Real.log (∏ j, Function.update K i z j)) ↔
          q.1 * Real.log z + q.2 < 0 := by
      rw [ev z hz]; constructor <;> intro hh <;> linarith
    rw [hsub v hv0, hsub w hw0]
    exact hq
  have et : (Real.log (∏ j, Function.update K i v j) ≤ Real.log t) ↔
      (Real.log (∏ j, Function.update K i w j) ≤ Real.log t) := by
    let q := Lp - (0, Real.log t)
    have hqmem : q ∈ forms := by simp [forms, baseForms, q, f0, f1, f2, j0, j1, j2]
    have hq := hle q hqmem
    have ev (z : ℝ) (hz : 0 < z) : q.1 * Real.log z + q.2 =
        Real.log (∏ j, Function.update K i z j) - Real.log t := by
      dsimp [q]
      have := heval_L z hz
      linarith
    have hsub (z : ℝ) (hz : 0 < z) :
        (Real.log (∏ j, Function.update K i z j) ≤ Real.log t) ↔
          q.1 * Real.log z + q.2 ≤ 0 := by
      rw [ev z hz]; constructor <;> intro hh <;> linarith
    rw [hsub v hv0, hsub w hw0]
    exact hq
  have ec1 : (upperC1 ε * Real.log (∏ j, Function.update K i v j) ≤
        Real.log (Function.update K i v j2)) ↔
      (upperC1 ε * Real.log (∏ j, Function.update K i w j) ≤
        Real.log (Function.update K i w j2)) := by
    let q := upperC1 ε • Lp - f j2
    have hqmem : q ∈ forms := by simp [forms, baseForms, q, j2, f2]
    have hq := hle q hqmem
    have ev (z : ℝ) (hz : 0 < z) : q.1 * Real.log z + q.2 =
        upperC1 ε * Real.log (∏ j, Function.update K i z j) -
          Real.log (Function.update K i z j2) := by
      have h1 := heval_L z hz
      have h2 := heval_f z j2
      calc q.1 * Real.log z + q.2
          = upperC1 ε * (Lp.1 * Real.log z + Lp.2) -
              ((f j2).1 * Real.log z + (f j2).2) := by dsimp [q]; ring
        _ = upperC1 ε * Real.log (∏ j, Function.update K i z j) -
              Real.log (Function.update K i z j2) := by rw [h1, h2]
    have hsub (z : ℝ) (hz : 2 < z) :
        (upperC1 ε * Real.log (∏ j, Function.update K i z j) ≤
          Real.log (Function.update K i z j2)) ↔ q.1 * Real.log z + q.2 ≤ 0 := by
      rw [ev z (by linarith)]; constructor <;> intro hh <;> linarith
    rw [hsub v hv, hsub w hw]
    exact hq
  have eord1 : (Real.log (Function.update K i v j2) < Real.log (Function.update K i v j1)) ↔
      (Real.log (Function.update K i w j2) < Real.log (Function.update K i w j1)) := by
    let q := f j2 - f j1
    have hqmem : q ∈ forms := by simp [forms, baseForms, q, j0, j1, j2, f0, f1, f2]
    have hq := hlt q hqmem
    have ev (z : ℝ) : q.1 * Real.log z + q.2 =
        Real.log (Function.update K i z j2) - Real.log (Function.update K i z j1) := by
      dsimp [q]
      have h1 := heval_f z j2
      have h2 := heval_f z j1
      linarith
    rw [show (Real.log (Function.update K i v j2) < Real.log (Function.update K i v j1)) ↔
        q.1 * Real.log v + q.2 < 0 from by rw [ev v]; constructor <;> intro hh <;> linarith,
      show (Real.log (Function.update K i w j2) < Real.log (Function.update K i w j1)) ↔
        q.1 * Real.log w + q.2 < 0 from by rw [ev w]; constructor <;> intro hh <;> linarith]
    exact hq
  have eord2 : (Real.log (Function.update K i v j1) < Real.log (Function.update K i v j0)) ↔
      (Real.log (Function.update K i w j1) < Real.log (Function.update K i w j0)) := by
    let q := f j1 - f j0
    have hqmem : q ∈ forms := by simp [forms, baseForms, q, j0, j1, f0, f1]
    have hq := hlt q hqmem
    have ev (z : ℝ) : q.1 * Real.log z + q.2 =
        Real.log (Function.update K i z j1) - Real.log (Function.update K i z j0) := by
      dsimp [q]
      have h1 := heval_f z j1
      have h2 := heval_f z j0
      linarith
    rw [show (Real.log (Function.update K i v j1) < Real.log (Function.update K i v j0)) ↔
        q.1 * Real.log v + q.2 < 0 from by rw [ev v]; constructor <;> intro hh <;> linarith,
      show (Real.log (Function.update K i w j1) < Real.log (Function.update K i w j0)) ↔
        q.1 * Real.log w + q.2 < 0 from by rw [ev w]; constructor <;> intro hh <;> linarith]
    exact hq
  have ec4 : (Real.log (Function.update K i v j0) <
        upperC4 ε * Real.log (∏ j, Function.update K i v j)) ↔
      (Real.log (Function.update K i w j0) <
        upperC4 ε * Real.log (∏ j, Function.update K i w j)) := by
    let q := f j0 - upperC4 ε • Lp
    have hqmem : q ∈ forms := by simp [forms, baseForms, q, j0, f0]
    have hq := hlt q hqmem
    have ev (z : ℝ) (hz : 0 < z) : q.1 * Real.log z + q.2 =
        Real.log (Function.update K i z j0) -
          upperC4 ε * Real.log (∏ j, Function.update K i z j) := by
      have h1 := heval_L z hz
      have h2 := heval_f z j0
      calc q.1 * Real.log z + q.2
          = ((f j0).1 * Real.log z + (f j0).2) -
              upperC4 ε * (Lp.1 * Real.log z + Lp.2) := by dsimp [q]; ring
        _ = Real.log (Function.update K i z j0) -
              upperC4 ε * Real.log (∏ j, Function.update K i z j) := by rw [h1, h2]
    have hsub (z : ℝ) (hz : 2 < z) :
        (Real.log (Function.update K i z j0) <
          upperC4 ε * Real.log (∏ j, Function.update K i z j)) ↔
          q.1 * Real.log z + q.2 < 0 := by
      rw [ev z (by linarith)]; constructor <;> intro hh <;> linarith
    rw [hsub v hv, hsub w hw]
    exact hq
  have eQj : ∀ j : Fin (m + 1), 3 ≤ j.val →
      ((Real.log (Function.update K i v j2) < Real.log (Function.update K i v j)) ↔
      (Real.log (Function.update K i w j2) < Real.log (Function.update K i w j))) := by
    intro j hj3
    let q := f j2 - f j
    have hqforms : q ∈ qForms := by
      dsimp [qForms]
      rw [List.mem_map]
      refine ⟨j, ?_, ?_⟩
      · simp
      · simp [hj3, q, f2]
    have hqmem : q ∈ forms := by
      change q ∈ (((baseForms ++ pairFormsAll) ++ qForms) ++ coveredForms)
      exact List.mem_append_left _ (List.mem_append_right _ hqforms)
    have hq := hlt q hqmem
    have ev (z : ℝ) : q.1 * Real.log z + q.2 =
        Real.log (Function.update K i z j2) - Real.log (Function.update K i z j) := by
      dsimp [q]
      have h1 := heval_f z j2
      have h2 := heval_f z j
      linarith
    rw [show (Real.log (Function.update K i v j2) < Real.log (Function.update K i v j)) ↔
        q.1 * Real.log v + q.2 < 0 from by rw [ev v]; constructor <;> intro hh <;> linarith,
      show (Real.log (Function.update K i w j2) < Real.log (Function.update K i w j)) ↔
        q.1 * Real.log w + q.2 < 0 from by rw [ev w]; constructor <;> intro hh <;> linarith]
    exact hq
  have eQall : (∀ j : Fin (m + 1), 3 ≤ j.val →
        Real.log (Function.update K i v j2) < Real.log (Function.update K i v j)) ↔
      (∀ j : Fin (m + 1), 3 ≤ j.val →
        Real.log (Function.update K i w j2) < Real.log (Function.update K i w j)) := by
    constructor
    · intro h j hj3; exact (eQj j hj3).mp (h j hj3)
    · intro h j hj3; exact (eQj j hj3).mpr (h j hj3)
  have eQord_one : ∀ (j : Fin (m + 1)), 3 ≤ j.val → ∀ (hj : j.val + 1 < m + 1),
      ((Real.log (Function.update K i v j) <
        Real.log (Function.update K i v ⟨j.val + 1, hj⟩)) ↔
      (Real.log (Function.update K i w j) <
        Real.log (Function.update K i w ⟨j.val + 1, hj⟩))) := by
    intro j hj3 hjlt
    let k : Fin (m + 1) := ⟨j.val + 1, hjlt⟩
    let q := f j - f k
    have hqpair : q ∈ pairFormsAll := by
      dsimp [pairFormsAll]
      rw [List.mem_map]
      refine ⟨(j, k), ?_, ?_⟩
      · simp
      · simp [q]
    have hqmem : q ∈ forms := by
      change q ∈ (((baseForms ++ pairFormsAll) ++ qForms) ++ coveredForms)
      exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ hqpair))
    have hq := hlt q hqmem
    have ev (z : ℝ) : q.1 * Real.log z + q.2 =
        Real.log (Function.update K i z j) - Real.log (Function.update K i z k) := by
      dsimp [q]
      have h1 := heval_f z j
      have h2 := heval_f z k
      linarith
    rw [show (Real.log (Function.update K i v j) < Real.log (Function.update K i v k)) ↔
        q.1 * Real.log v + q.2 < 0 from by rw [ev v]; constructor <;> intro hh <;> linarith,
      show (Real.log (Function.update K i w j) < Real.log (Function.update K i w k)) ↔
        q.1 * Real.log w + q.2 < 0 from by rw [ev w]; constructor <;> intro hh <;> linarith]
    exact hq
  have eQord : (∀ (j : Fin (m + 1)), 3 ≤ j.val → ∀ (hj : j.val + 1 < m + 1),
        Real.log (Function.update K i v j) <
          Real.log (Function.update K i v ⟨j.val + 1, hj⟩)) ↔
      (∀ (j : Fin (m + 1)), 3 ≤ j.val → ∀ (hj : j.val + 1 < m + 1),
        Real.log (Function.update K i w j) <
          Real.log (Function.update K i w ⟨j.val + 1, hj⟩)) := by
    constructor
    · intro h j hj3 hjlt
      exact (eQord_one j hj3 hjlt).mp (h j hj3 hjlt)
    · intro h j hj3 hjlt
      exact (eQord_one j hj3 hjlt).mpr (h j hj3 hjlt)
  have eDist : ∀ j k : Fin (m + 1), j ≠ k →
      ((Real.log (Function.update K i v j) ≠ Real.log (Function.update K i v k)) ↔
      (Real.log (Function.update K i w j) ≠ Real.log (Function.update K i w k))) := by
    intro j k hjk
    let q := f j - f k
    have hqpair : q ∈ pairFormsAll := by
      dsimp [pairFormsAll]
      rw [List.mem_map]
      refine ⟨(j, k), ?_, ?_⟩
      · simp
      · simp [q]
    have hqmem : q ∈ forms := by
      change q ∈ (((baseForms ++ pairFormsAll) ++ qForms) ++ coveredForms)
      exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ hqpair))
    have hqle := hle q hqmem
    have hqlt := hlt q hqmem
    have ev (z : ℝ) : q.1 * Real.log z + q.2 =
        Real.log (Function.update K i z j) - Real.log (Function.update K i z k) := by
      dsimp [q]
      have h1 := heval_f z j
      have h2 := heval_f z k
      linarith
    have hzero : (q.1 * Real.log v + q.2 = 0) ↔ (q.1 * Real.log w + q.2 = 0) := by
      constructor
      · intro hz
        have h1 : q.1 * Real.log w + q.2 ≤ 0 := hqle.mp (le_of_eq hz)
        have h2 : ¬ (q.1 * Real.log w + q.2 < 0) := by
          intro hltw
          have hvlt : q.1 * Real.log v + q.2 < 0 := hqlt.mpr hltw
          linarith
        exact le_antisymm h1 (not_lt.mp h2)
      · intro hz
        have h1 : q.1 * Real.log v + q.2 ≤ 0 := hqle.mpr (le_of_eq hz)
        have h2 : ¬ (q.1 * Real.log v + q.2 < 0) := by
          intro hltv
          have hwlt : q.1 * Real.log w + q.2 < 0 := hqlt.mp hltv
          linarith
        exact le_antisymm h1 (not_lt.mp h2)
    have hZ (z : ℝ) : (Real.log (Function.update K i z j) = Real.log (Function.update K i z k)) ↔
        (q.1 * Real.log z + q.2 = 0) := by
      rw [ev z]; constructor <;> intro hh <;> linarith
    rw [show (Real.log (Function.update K i v j) ≠ Real.log (Function.update K i v k)) ↔
        (q.1 * Real.log v + q.2 ≠ 0) from not_congr (hZ v),
      show (Real.log (Function.update K i w j) ≠ Real.log (Function.update K i w k)) ↔
        (q.1 * Real.log w + q.2 ≠ 0) from not_congr (hZ w)]
    exact not_congr hzero
  -- covered equivalence
  have hpair_sat : ∀ a b : ℝ × ℝ, (a, b) ∈ coveredPairs →
      (upperPairRegion ε (((a.1 * Real.log v + a.2) / (Lp.1 * Real.log v + Lp.2)))
          (((b.1 * Real.log v + b.2) / (Lp.1 * Real.log v + Lp.2))) ↔
        upperPairRegion ε (((a.1 * Real.log w + a.2) / (Lp.1 * Real.log w + Lp.2)))
          (((b.1 * Real.log w + b.2) / (Lp.1 * Real.log w + Lp.2)))) := by
    intro a b hab
    refine omg_pair_region_sat_r6v2 ε Lp a b (hL_pos v hv) (hL_pos w hw) ?_
    intro q hq
    have hqcov : q ∈ coveredForms := by
      dsimp [coveredForms]
      exact List.mem_flatMap.mpr ⟨(a, b), hab, hq⟩
    have hqforms : q ∈ forms := by
      change q ∈ (((baseForms ++ pairFormsAll) ++ qForms) ++ coveredForms)
      exact List.mem_append_right _ hqcov
    exact hle q hqforms
  have hcov : upperPrimeCovered ε
        (Real.log (Function.update K i v j0) / Real.log (∏ j, Function.update K i v j))
        (Real.log (Function.update K i v j1) / Real.log (∏ j, Function.update K i v j))
        (Real.log (Function.update K i v j2) / Real.log (∏ j, Function.update K i v j)) ↔
      upperPrimeCovered ε
        (Real.log (Function.update K i w j0) / Real.log (∏ j, Function.update K i w j))
        (Real.log (Function.update K i w j1) / Real.log (∏ j, Function.update K i w j))
        (Real.log (Function.update K i w j2) / Real.log (∏ j, Function.update K i w j)) := by
    have hplus : ∀ (a b : ℝ × ℝ) (z : ℝ),
        ((a + b).1 * Real.log z + (a + b).2) =
          (a.1 * Real.log z + a.2) + (b.1 * Real.log z + b.2) := by
      intro a b z; rw [Prod.fst_add, Prod.snd_add]; ring
    have h0v : (f0).1 * Real.log v + (f0).2 = Real.log (Function.update K i v j0) := heval_f v j0
    have h1v : (f1).1 * Real.log v + (f1).2 = Real.log (Function.update K i v j1) := heval_f v j1
    have h2v : (f2).1 * Real.log v + (f2).2 = Real.log (Function.update K i v j2) := heval_f v j2
    have h0w : (f0).1 * Real.log w + (f0).2 = Real.log (Function.update K i w j0) := heval_f w j0
    have h1w : (f1).1 * Real.log w + (f1).2 = Real.log (Function.update K i w j1) := heval_f w j1
    have h2w : (f2).1 * Real.log w + (f2).2 = Real.log (Function.update K i w j2) := heval_f w j2
    have Lv : Lp.1 * Real.log v + Lp.2 = Real.log (∏ j, Function.update K i v j) :=
      heval_L v hv0
    have Lw : Lp.1 * Real.log w + Lp.2 = Real.log (∏ j, Function.update K i w j) :=
      heval_L w hw0
    unfold upperPrimeCovered
    simp only [← add_div]
    rw [← h0v, ← h1v, ← h2v, ← Lv, ← h0w, ← h1w, ← h2w, ← Lw]
    rw [← hplus f0 f1 v, ← hplus f0 f1 w, ← hplus f0 f2 v, ← hplus f0 f2 w,
      ← hplus f1 f2 v, ← hplus f1 f2 w]
    have ps := hpair_sat
    rw [ps f0 f1 (by simp [coveredPairs]), ps f1 f0 (by simp [coveredPairs]),
      ps f0 f2 (by simp [coveredPairs]), ps f2 f0 (by simp [coveredPairs]),
      ps f1 f2 (by simp [coveredPairs]), ps f2 f1 (by simp [coveredPairs]),
      ps (f0 + f1) f2 (by simp [coveredPairs]), ps f2 (f0 + f1) (by simp [coveredPairs]),
      ps (f0 + f2) f1 (by simp [coveredPairs]), ps f1 (f0 + f2) (by simp [coveredPairs]),
      ps (f1 + f2) f0 (by simp [coveredPairs]), ps f0 (f1 + f2) (by simp [coveredPairs])]
  -- assemble the region equivalence
  have hpv : i.insertNth v u = Function.update K i v := (hupd v).symm
  have hpw : i.insertNth w u = Function.update K i w := (hupd w).symm
  rw [hpv, hpw, hReg, hReg]
  have e2pos : (∀ j, 2 < Function.update K i v j) ↔ (∀ j, 2 < Function.update K i w j) := by
    constructor
    · intro h j
      by_cases hj : j = i
      · subst j; simpa [Function.update_self] using hw
      · rw [Function.update_of_ne hj]
        have := h j
        rwa [Function.update_of_ne hj] at this
    · intro h j
      by_cases hj : j = i
      · subst j; simpa [Function.update_self] using hv
      · rw [Function.update_of_ne hj]
        have := h j
        rwa [Function.update_of_ne hj] at this
  have e2dist : (∀ j k : Fin (m + 1), j ≠ k →
        Real.log (Function.update K i v j) ≠ Real.log (Function.update K i v k)) ↔
      (∀ j k : Fin (m + 1), j ≠ k →
        Real.log (Function.update K i w j) ≠ Real.log (Function.update K i w k)) := by
    constructor
    · intro h j k hjk; exact (eDist j k hjk).mp (h j k hjk)
    · intro h j k hjk; exact (eDist j k hjk).mpr (h j k hjk)
  refine and_congr e2pos (and_congr eY (and_congr et (and_congr ec1 (and_congr eord1
    (and_congr eord2 (and_congr ec4 (and_congr eQall (and_congr eQord
      (and_congr e2dist (not_congr hcov))))))))))


private theorem omg_integral_dirac_finset_r6v2 (P : Finset ℕ) (g : ℝ → ℝ) :
    (∫ z, g z ∂(∑ p ∈ P, Measure.dirac (p : ℝ))) = ∑ p ∈ P, g (p : ℝ) := by
  rw [integral_finsetSum_measure]
  · simp
  · exact fun p _ => integrable_dirac (by finiteness)

theorem omg_measurable_snoc_r6v2 {n : ℕ} (z : ℝ) :
    Measurable (fun u : Fin n → ℝ => (Fin.snoc u z : Fin (n + 1) → ℝ)) := by
  rw [measurable_pi_iff]
  intro i
  cases i using Fin.lastCases with
  | cast j => simpa using measurable_pi_apply j
  | last => simpa using measurable_const

theorem omg_integral_pi_zero_r6v2 {μ : Fin 0 → Measure ℝ}
    (G : (Fin 0 → ℝ) → ℝ) :
    (∫ u, G u ∂Measure.pi μ) = G (fun i => i.elim0) := by
  rw [Measure.pi_of_empty, integral_dirac]
  congr 1

theorem omg_pi_prime_peel_last_r6v2 {n : ℕ} {t : ℝ}
    {F : (Fin (n + 1) → ℝ) → ℝ} (hF : Measurable F) {C : ℝ} (hb : ∀ u, ‖F u‖ ≤ C) :
    (∫ u, F u ∂Measure.pi (fun _ : Fin (n + 1) =>
        (∑ p ∈ ((Finset.range (⌊t⌋₊ + 1)).filter Nat.Prime), Measure.dirac (p : ℝ)))) =
      ∑ p ∈ ((Finset.range (⌊t⌋₊ + 1)).filter Nat.Prime),
        ∫ u : Fin n → ℝ, F (Fin.snoc u (p : ℝ) : Fin (n + 1) → ℝ) ∂Measure.pi
          (fun _ : Fin n => (∑ p ∈ ((Finset.range (⌊t⌋₊ + 1)).filter Nat.Prime),
            Measure.dirac (p : ℝ))) := by
  haveI hfin : ∀ i : Fin (n + 1), IsFiniteMeasure ((fun _ : Fin (n + 1) => (∑ p ∈ ((Finset.range (⌊t⌋₊ + 1)).filter Nat.Prime), Measure.dirac (p : ℝ))) i) :=
    fun _ => omg_prime_measure_finite_r6v2 t
  haveI hfinn : ∀ i : Fin n, IsFiniteMeasure ((fun _ : Fin n => (∑ p ∈ ((Finset.range (⌊t⌋₊ + 1)).filter Nat.Prime), Measure.dirac (p : ℝ))) i) :=
    fun _ => omg_prime_measure_finite_r6v2 t
  rw [omg_pi_split_r6v2 (fun _ : Fin (n + 1) =>
      (∑ p ∈ ((Finset.range (⌊t⌋₊ + 1)).filter Nat.Prime), Measure.dirac (p : ℝ)))
      (Fin.last n) F hF hb]
  have hcongr : (∫ u : Fin n → ℝ,
      (∫ z, F ((Fin.last n).insertNth z u) ∂
        (∑ p ∈ ((Finset.range (⌊t⌋₊ + 1)).filter Nat.Prime), Measure.dirac (p : ℝ)))
        ∂Measure.pi (fun _ : Fin n =>
          (∑ p ∈ ((Finset.range (⌊t⌋₊ + 1)).filter Nat.Prime), Measure.dirac (p : ℝ)))) =
      ∫ u : Fin n → ℝ,
        (∑ p ∈ ((Finset.range (⌊t⌋₊ + 1)).filter Nat.Prime),
          F (Fin.snoc u (p : ℝ) : Fin (n + 1) → ℝ)) ∂Measure.pi (fun _ : Fin n =>
          (∑ p ∈ ((Finset.range (⌊t⌋₊ + 1)).filter Nat.Prime), Measure.dirac (p : ℝ))) := by
    apply MeasureTheory.integral_congr_ae
    filter_upwards with u
    rw [show (∫ z, F ((Fin.last n).insertNth z u) ∂
        (∑ p ∈ ((Finset.range (⌊t⌋₊ + 1)).filter Nat.Prime), Measure.dirac (p : ℝ))) =
        ∫ z, F (Fin.snoc u z : Fin (n + 1) → ℝ) ∂
        (∑ p ∈ ((Finset.range (⌊t⌋₊ + 1)).filter Nat.Prime), Measure.dirac (p : ℝ)) from by
      apply MeasureTheory.integral_congr_ae
      filter_upwards with z
      simp]
    rw [omg_integral_dirac_finset_r6v2]
  rw [hcongr, MeasureTheory.integral_finsetSum]
  intro p hp
  exact omg_integrable_bounded_r6v2 (μ := Measure.pi (fun _ : Fin n =>
      (∑ p ∈ ((Finset.range (⌊t⌋₊ + 1)).filter Nat.Prime), Measure.dirac (p : ℝ))))
    (hF.comp (omg_measurable_snoc_r6v2 (p : ℝ))) (fun u => hb _)

theorem omg_pi_log_peel_last_r6v2 {n : ℕ} {t : ℝ} (ht : 2 ≤ t)
    {F : (Fin (n + 1) → ℝ) → ℝ} (hF : Measurable F) {C : ℝ} (hb : ∀ u, ‖F u‖ ≤ C) :
    (∫ u, F u ∂Measure.pi (fun _ : Fin (n + 1) =>
        ((volume.restrict (Set.Ioc (2 : ℝ) t)).withDensity fun y =>
          ENNReal.ofReal (1 / Real.log y)))) =
      ∫ u : Fin n → ℝ,
        (∫ z in (2 : ℝ)..t, F (Fin.snoc u z : Fin (n + 1) → ℝ) / Real.log z) ∂Measure.pi
          (fun _ : Fin n => ((volume.restrict (Set.Ioc (2 : ℝ) t)).withDensity fun y =>
            ENNReal.ofReal (1 / Real.log y))) := by
  have hfin : ∀ i : Fin (n + 1), IsFiniteMeasure
      ((volume.restrict (Set.Ioc (2 : ℝ) t)).withDensity fun y =>
        ENNReal.ofReal (1 / Real.log y)) :=
    fun _ => omg_log_measure_finite_r6v2 t
  have hfinn : ∀ i : Fin n, IsFiniteMeasure
      ((volume.restrict (Set.Ioc (2 : ℝ) t)).withDensity fun y =>
        ENNReal.ofReal (1 / Real.log y)) :=
    fun _ => omg_log_measure_finite_r6v2 t
  rw [@omg_pi_split_r6v2 n (fun _ : Fin (n + 1) =>
      ((volume.restrict (Set.Ioc (2 : ℝ) t)).withDensity fun y =>
        ENNReal.ofReal (1 / Real.log y))) hfin (Fin.last n) F hF C hb]
  apply MeasureTheory.integral_congr_ae
  filter_upwards with u
  rw [show (∫ z, F ((Fin.last n).insertNth z u) ∂
      ((volume.restrict (Set.Ioc (2 : ℝ) t)).withDensity fun y =>
        ENNReal.ofReal (1 / Real.log y))) =
      ∫ z in (2 : ℝ)..t, F (Fin.snoc u z : Fin (n + 1) → ℝ) / Real.log z from by
    rw [omg_integral_log_measure_r6v2 ht]
    apply intervalIntegral.integral_congr
    intro z hz
    simp]

private theorem omg_measurable_snoc_pair_r6v2 {n : ℕ} :
    Measurable (fun p : (Fin n → ℝ) × ℝ => (Fin.snoc p.1 p.2 : Fin (n + 1) → ℝ)) := by
  rw [measurable_pi_iff]
  intro i
  cases i using Fin.lastCases with
  | cast j => simpa [Function.comp_def] using (measurable_pi_apply j).comp measurable_fst
  | last => simpa using measurable_snd

theorem omg_interval_step_r6v2 {n : ℕ} {t : ℝ} (ht : 2 ≤ t)
    {G : (Fin (n + 1) → ℝ) → ℝ} (hG : Measurable G) {C : ℝ} (hC : 0 ≤ C)
    (hb : ∀ u, ‖G u‖ ≤ C) :
    Measurable (fun u : Fin n → ℝ =>
      ∫ z in (2 : ℝ)..t, G (Fin.snoc u z : Fin (n + 1) → ℝ) / Real.log z) ∧
    ∃ C' : ℝ, 0 ≤ C' ∧ ∀ u : Fin n → ℝ,
      ‖∫ z in (2 : ℝ)..t, G (Fin.snoc u z : Fin (n + 1) → ℝ) / Real.log z‖ ≤ C' := by
  have hjoint : Measurable (fun p : (Fin n → ℝ) × ℝ =>
      (if p.2 ∈ Set.Ioc (2 : ℝ) t then G (Fin.snoc p.1 p.2 : Fin (n + 1) → ℝ) / Real.log p.2 else 0)) := by
    have hGsnoc : Measurable (fun p : (Fin n → ℝ) × ℝ => G (Fin.snoc p.1 p.2 : Fin (n + 1) → ℝ)) :=
      hG.comp omg_measurable_snoc_pair_r6v2
    have hlog : Measurable (fun p : (Fin n → ℝ) × ℝ => Real.log p.2) :=
      Real.measurable_log.comp measurable_snd
    have hdiv : Measurable (fun p : (Fin n → ℝ) × ℝ => G (Fin.snoc p.1 p.2 : Fin (n + 1) → ℝ) / Real.log p.2) :=
      hGsnoc.div hlog
    exact Measurable.ite (measurableSet_Ioc.preimage measurable_snd) hdiv measurable_const
  have hsm : StronglyMeasurable (fun u : Fin n → ℝ =>
      ∫ z, (if z ∈ Set.Ioc (2 : ℝ) t then G (Fin.snoc u z : Fin (n + 1) → ℝ) / Real.log z else 0) ∂volume) :=
    hjoint.stronglyMeasurable.integral_prod_right
  have hmeas : Measurable (fun u : Fin n → ℝ =>
      ∫ z in (2 : ℝ)..t, G (Fin.snoc u z : Fin (n + 1) → ℝ) / Real.log z) := by
    have heq : (fun u : Fin n → ℝ =>
        ∫ z in (2 : ℝ)..t, G (Fin.snoc u z : Fin (n + 1) → ℝ) / Real.log z) =
        fun u => ∫ z, (if z ∈ Set.Ioc (2 : ℝ) t then G (Fin.snoc u z : Fin (n + 1) → ℝ) / Real.log z else 0) ∂volume := by
      funext u
      rw [intervalIntegral.integral_of_le ht]
      rw [← MeasureTheory.integral_indicator measurableSet_Ioc]
      apply MeasureTheory.integral_congr_ae
      filter_upwards with z
      by_cases hz : z ∈ Set.Ioc (2 : ℝ) t <;> simp [Set.indicator, hz]
    rw [heq]
    exact hsm.measurable
  refine ⟨hmeas, ⟨2 * C * t, by positivity, fun u => ?_⟩⟩
  have hbound : ∀ z ∈ Set.Ioc (2 : ℝ) t,
      ‖G (Fin.snoc u z : Fin (n + 1) → ℝ) / Real.log z‖ ≤ 2 * C := by
    intro z hz
    have hlog2 : (1 / 2 : ℝ) ≤ Real.log z := by
      have h := Real.log_le_log (by norm_num : (0:ℝ) < 2) hz.1.le
      have h2 := Real.log_two_gt_d9
      linarith
    have hlogpos : 0 < Real.log z := by linarith
    rw [Real.norm_eq_abs, abs_div, abs_of_pos hlogpos]
    have h1 : |G (Fin.snoc u z)| ≤ C := by
      simpa only [Real.norm_eq_abs] using hb (Fin.snoc u z)
    have h2 : (Real.log z)⁻¹ ≤ 2 := by
      have h := inv_anti₀ (by norm_num : (0 : ℝ) < 1 / 2) hlog2
      simpa using h
    calc |G (Fin.snoc u z)| / Real.log z = |G (Fin.snoc u z)| * (Real.log z)⁻¹ := by ring
      _ ≤ C * 2 := mul_le_mul h1 h2 (inv_nonneg.mpr hlogpos.le) hC
      _ = 2 * C := by ring
  have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const (a := (2:ℝ)) (b := t)
    (C := 2 * C) (f := fun z => G (Fin.snoc u z : Fin (n + 1) → ℝ) / Real.log z) ?_
  · have ht2 : |t - 2| = t - 2 := abs_of_nonneg (by linarith)
    calc ‖∫ z in (2 : ℝ)..t, G (Fin.snoc u z : Fin (n + 1) → ℝ) / Real.log z‖
        ≤ (2 * C) * |t - 2| := hnorm
      _ ≤ (2 * C) * t := by
          rw [ht2]
          nlinarith [hC, ht]
      _ = 2 * C * t := by ring
  · intro z hz
    rw [Set.uIoc_of_le ht] at hz
    exact hbound z ⟨hz.1, hz.2⟩

private lemma lref_cardFactors_two_r6v2 {n : ℕ} (hn0 : n ≠ 0)
    (h : ArithmeticFunction.cardFactors n = 2) :
    ∃ q1 q2 : ℕ, q1.Prime ∧ q2.Prime ∧ n = q1 * q2 := by
  have hlen : n.primeFactorsList.length = 2 := by
    rw [← ArithmeticFunction.cardFactors_apply]; exact h
  obtain ⟨q1, q2, hlist⟩ := List.length_eq_two.mp hlen
  refine ⟨q1, q2, ?_, ?_, ?_⟩
  · exact Nat.prime_of_mem_primeFactorsList (by rw [hlist]; simp)
  · exact Nat.prime_of_mem_primeFactorsList (by rw [hlist]; simp)
  · have hprod := Nat.prod_primeFactorsList hn0
    rw [hlist] at hprod
    simpa [List.prod] using hprod.symm

private lemma lref_prod_recover_r6v2 {m p1 p2 p3 : ℕ} (h1 : p1 ∣ m) (h2 : p2 ∣ m / p1)
    (h3 : p3 ∣ m / p1 / p2) : p1 * p2 * p3 * (m / p1 / p2 / p3) = m := by
  have hdvd : p1 * p2 * p3 ∣ m := by
    refine ⟨m / p1 / p2 / p3, ?_⟩
    calc m = m / p1 * p1 := (Nat.div_mul_cancel h1).symm
      _ = (m / p1 / p2 * p2) * p1 := by rw [Nat.div_mul_cancel h2]
      _ = ((m / p1 / p2 / p3 * p3) * p2) * p1 := by rw [Nat.div_mul_cancel h3]
      _ = p1 * p2 * p3 * (m / p1 / p2 / p3) := by ring
  rw [Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul, ← mul_assoc]
  exact Nat.mul_div_cancel' hdvd

private lemma lref_m_c1_gt_two_r6v2 {ε x m : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1 / 10 ^ 8) (hx : Real.exp 30 ≤ x)
    (hm : x ^ (11 / 20 + ε) < m) : (2 : ℝ) < m ^ upperC1 ε := by
  have hx0 : 0 < x := lt_of_lt_of_le (Real.exp_pos 30) hx
  have hY0 : 0 < x ^ (11 / 20 + ε) := Real.rpow_pos_of_pos hx0 _
  have hlogx : (30 : ℝ) ≤ Real.log x := by
    simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos 30) hx
  have hlogY : (33 / 2 : ℝ) ≤ Real.log (x ^ (11 / 20 + ε)) := by
    rw [Real.log_rpow hx0]; nlinarith [Real.log_two_lt_d9]
  have hc1ge : (1 / 10 : ℝ) ≤ upperC1 ε := by unfold upperC1; norm_num; linarith
  have hm0 : 0 < m := lt_trans hY0 hm
  have h1 : Real.log (x ^ (11 / 20 + ε)) < Real.log m := Real.log_lt_log hY0 hm
  have hlogm : (33 / 2 : ℝ) ≤ Real.log m := le_trans hlogY h1.le
  have hmul : (1 / 10 : ℝ) * (33 / 2) ≤ upperC1 ε * Real.log m := by
    have := mul_le_mul hc1ge hlogm (by norm_num : (0 : ℝ) ≤ 33 / 2)
      (le_trans (by norm_num) hc1ge)
    linarith
  have hlt : Real.log (2 : ℝ) < Real.log (m ^ upperC1 ε) := by
    rw [Real.log_rpow hm0]
    linarith [Real.log_two_lt_d9]
  exact (Real.log_lt_log_iff (by norm_num : (0 : ℝ) < 2)
    (Real.rpow_pos_of_pos hm0 _)).mp hlt

private lemma lref_mem_Pr_r6v2 {t : ℝ} (ht0 : 0 ≤ t) {m p : ℕ} (hm0 : m ≠ 0)
    (hp : p.Prime) (hdvd : p ∣ m) (hmt : (m : ℝ) ≤ t) :
    p ∈ ((Finset.range (⌊t⌋₊ + 1)).filter Nat.Prime) := by
  rw [Finset.mem_filter, Finset.mem_range]
  refine ⟨?_, hp⟩
  have hle : p ≤ m := Nat.le_of_dvd (Nat.pos_of_ne_zero hm0) hdvd
  have hleR : (p : ℝ) ≤ t := le_trans (by exact_mod_cast hle) hmt
  have hfl : p ≤ ⌊t⌋₊ := (Nat.le_floor_iff ht0).mpr hleR
  omega

private lemma lref_prime_dvd_prod_five_r6v2 {p a b c d e : ℕ}
    (hp : p.Prime) (ha : a.Prime) (hb : b.Prime) (hc : c.Prime) (hd : d.Prime) (he : e.Prime)
    (h : p ∣ a * b * c * d * e) :
    p = a ∨ p = b ∨ p = c ∨ p = d ∨ p = e := by
  have key : ∀ {x y : ℕ}, x.Prime → y.Prime → x ∣ y → x = y := fun hx hy hxy => by
    rcases (Nat.dvd_prime hy).mp hxy with h1 | h1
    · exact absurd h1 (Nat.Prime.ne_one hx)
    · exact h1
  have h' : p ∣ a * (b * (c * (d * e))) := by
    have hh := h
    rw [show a * b * c * d * e = a * (b * (c * (d * e))) from by ring] at hh
    exact hh
  rcases hp.dvd_mul.mp h' with h1 | h1
  · exact Or.inl (key hp ha h1)
  rcases hp.dvd_mul.mp h1 with h2 | h2
  · exact Or.inr (Or.inl (key hp hb h2))
  rcases hp.dvd_mul.mp h2 with h3 | h3
  · exact Or.inr (Or.inr (Or.inl (key hp hc h3)))
  rcases hp.dvd_mul.mp h3 with h4 | h4
  · exact Or.inr (Or.inr (Or.inr (Or.inl (key hp hd h4))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (key hp he h4))))

private lemma lref_prime_dvd_prod_four_r6v2 {p a b c d : ℕ}
    (hp : p.Prime) (ha : a.Prime) (hb : b.Prime) (hc : c.Prime) (hd : d.Prime)
    (h : p ∣ a * b * c * d) :
    p = a ∨ p = b ∨ p = c ∨ p = d := by
  have key : ∀ {x y : ℕ}, x.Prime → y.Prime → x ∣ y → x = y := fun hx hy hxy => by
    rcases (Nat.dvd_prime hy).mp hxy with h1 | h1
    · exact absurd h1 (Nat.Prime.ne_one hx)
    · exact h1
  have h' : p ∣ a * (b * (c * d)) := by
    have hh := h
    rw [show a * b * c * d = a * (b * (c * d)) from by ring] at hh
    exact hh
  rcases hp.dvd_mul.mp h' with h1 | h1
  · exact Or.inl (key hp ha h1)
  rcases hp.dvd_mul.mp h1 with h2 | h2
  · exact Or.inr (Or.inl (key hp hb h2))
  rcases hp.dvd_mul.mp h2 with h3 | h3
  · exact Or.inr (Or.inr (Or.inl (key hp hc h3)))
  · exact Or.inr (Or.inr (Or.inr (key hp hd h3)))

private lemma lref_sq_case_r6v2 {p q1 q2 q3 q4 : ℕ}
    (hp : p.Prime) (h1 : q1.Prime) (h2 : q2.Prime) (h3 : q3.Prime) (h4 : q4.Prime)
    (h1p : q1 ≠ p) (h2p : q2 ≠ p) (h3p : q3 ≠ p) (h4p : q4 ≠ p) :
    ¬ (p * p ∣ p * (q1 * q2 * q3 * q4)) := by
  intro hsq'
  rw [Nat.mul_dvd_mul_iff_left hp.pos] at hsq'
  rcases lref_prime_dvd_prod_four_r6v2 hp h1 h2 h3 h4 hsq' with h | h | h | h
  · exact h1p h.symm
  · exact h2p h.symm
  · exact h3p h.symm
  · exact h4p h.symm

private lemma lref_sq_not_dvd_prod_five_r6v2 {p a b c d e : ℕ}
    (hp : p.Prime) (ha : a.Prime) (hb : b.Prime) (hc : c.Prime) (hd : d.Prime) (he : e.Prime)
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hae : a ≠ e)
    (hbc : b ≠ c) (hbd : b ≠ d) (hbe : b ≠ e)
    (hcd : c ≠ d) (hce : c ≠ e) (hde : d ≠ e) :
    ¬ (p ^ 2 ∣ a * b * c * d * e) := by
  intro h2
  have hp2 : p ^ 2 = p * p := by ring
  rw [hp2] at h2
  have h1 : p ∣ a * b * c * d * e := dvd_trans (dvd_mul_right p p) h2
  rcases lref_prime_dvd_prod_five_r6v2 hp ha hb hc hd he h1 with rfl | rfl | rfl | rfl | rfl
  · have hrep : p * b * c * d * e = p * (b * c * d * e) := by ring
    rw [hrep] at h2
    exact lref_sq_case_r6v2 hp hb hc hd he hab.symm hac.symm had.symm hae.symm h2
  · have hrep : a * p * c * d * e = p * (a * c * d * e) := by ring
    rw [hrep] at h2
    exact lref_sq_case_r6v2 hp ha hc hd he hab hbc.symm hbd.symm hbe.symm h2
  · have hrep : a * b * p * d * e = p * (a * b * d * e) := by ring
    rw [hrep] at h2
    exact lref_sq_case_r6v2 hp ha hb hd he hac hbc hcd.symm hce.symm h2
  · have hrep : a * b * c * p * e = p * (a * b * c * e) := by ring
    rw [hrep] at h2
    exact lref_sq_case_r6v2 hp ha hb hc he had hbd hcd hde.symm h2
  · have hrep : a * b * c * d * p = p * (a * b * c * d) := by ring
    rw [hrep] at h2
    exact lref_sq_case_r6v2 hp ha hb hc hd hae hbe hce hde h2

private lemma lref_pair_unique_r6v2 {q q' a b : ℕ} (hq : q.Prime) (hq' : q'.Prime)
    (ha : a.Prime) (hb : b.Prime) (hqlt : q < q') (halt : a < b)
    (hprod : q * q' = a * b) : q = a ∧ q' = b := by
  have hqab : q ∣ a * b := by rw [← hprod]; exact dvd_mul_right q q'
  have hqa : q = a ∨ q = b := by
    rcases hq.dvd_mul.mp hqab with h1 | h1
    · left; rcases (Nat.dvd_prime ha).mp h1 with h | h
      · exact absurd h (Nat.Prime.ne_one hq)
      · exact h
    · right; rcases (Nat.dvd_prime hb).mp h1 with h | h
      · exact absurd h (Nat.Prime.ne_one hq)
      · exact h
  rcases hqa with h | h
  · rw [h] at hprod ⊢
    exact ⟨rfl, Nat.mul_left_cancel ha.pos hprod⟩
  · exfalso
    rw [h] at hprod hqlt
    have h1 : b * q' = b * a := by rw [hprod]; ring
    have hq'eq : q' = a := Nat.mul_left_cancel hb.pos h1
    omega

private lemma lref_cardFactors_mul_two_r6v2 {q1 q2 : ℕ} (h1 : q1.Prime) (h2 : q2.Prime) :
    ArithmeticFunction.cardFactors (q1 * q2) = 2 := by
  rw [ArithmeticFunction.cardFactors_mul (Nat.Prime.ne_zero h1) (Nat.Prime.ne_zero h2),
    ArithmeticFunction.cardFactors_apply_prime h1, ArithmeticFunction.cardFactors_apply_prime h2]
private lemma lref_reverse5_r6v2 (P : Finset ℕ) (f : ℕ → ℕ → ℕ → ℕ → ℕ → ℝ) :
    ∑ a ∈ P, ∑ b ∈ P, ∑ c ∈ P, ∑ d ∈ P, ∑ e ∈ P, f a b c d e =
    ∑ e ∈ P, ∑ d ∈ P, ∑ c ∈ P, ∑ b ∈ P, ∑ a ∈ P, f a b c d e := by
  calc
    ∑ a ∈ P, ∑ b ∈ P, ∑ c ∈ P, ∑ d ∈ P, ∑ e ∈ P, f a b c d e
    _ = ∑ a ∈ P, ∑ b ∈ P, ∑ c ∈ P, ∑ e ∈ P, ∑ d ∈ P, f a b c d e := by
        exact Finset.sum_congr rfl (fun a _ => Finset.sum_congr rfl (fun b _ => Finset.sum_congr rfl (fun c _ => Finset.sum_comm)))
    _ = ∑ a ∈ P, ∑ b ∈ P, ∑ e ∈ P, ∑ c ∈ P, ∑ d ∈ P, f a b c d e := by
        exact Finset.sum_congr rfl (fun a _ => Finset.sum_congr rfl (fun b _ => Finset.sum_comm))
    _ = ∑ a ∈ P, ∑ e ∈ P, ∑ b ∈ P, ∑ c ∈ P, ∑ d ∈ P, f a b c d e := by
        exact Finset.sum_congr rfl (fun a _ => Finset.sum_comm)
    _ = ∑ e ∈ P, ∑ a ∈ P, ∑ b ∈ P, ∑ c ∈ P, ∑ d ∈ P, f a b c d e := by
        exact Finset.sum_comm
    _ = ∑ e ∈ P, ∑ a ∈ P, ∑ b ∈ P, ∑ d ∈ P, ∑ c ∈ P, f a b c d e := by
        exact Finset.sum_congr rfl (fun e _ => Finset.sum_congr rfl (fun a _ => Finset.sum_congr rfl (fun b _ => Finset.sum_comm)))
    _ = ∑ e ∈ P, ∑ a ∈ P, ∑ d ∈ P, ∑ b ∈ P, ∑ c ∈ P, f a b c d e := by
        exact Finset.sum_congr rfl (fun e _ => Finset.sum_congr rfl (fun a _ => Finset.sum_comm))
    _ = ∑ e ∈ P, ∑ d ∈ P, ∑ a ∈ P, ∑ b ∈ P, ∑ c ∈ P, f a b c d e := by
        exact Finset.sum_congr rfl (fun e _ => Finset.sum_comm)
    _ = ∑ e ∈ P, ∑ d ∈ P, ∑ a ∈ P, ∑ c ∈ P, ∑ b ∈ P, f a b c d e := by
        exact Finset.sum_congr rfl (fun e _ => Finset.sum_congr rfl (fun d _ => Finset.sum_congr rfl (fun a _ => Finset.sum_comm)))
    _ = ∑ e ∈ P, ∑ d ∈ P, ∑ c ∈ P, ∑ a ∈ P, ∑ b ∈ P, f a b c d e := by
        exact Finset.sum_congr rfl (fun e _ => Finset.sum_congr rfl (fun d _ => Finset.sum_comm))
    _ = ∑ e ∈ P, ∑ d ∈ P, ∑ c ∈ P, ∑ b ∈ P, ∑ a ∈ P, f a b c d e := by
        exact Finset.sum_congr rfl (fun e _ => Finset.sum_congr rfl (fun d _ => Finset.sum_congr rfl (fun c _ => Finset.sum_comm)))

private lemma lref_move5_r6v2 (R P : Finset ℕ)
    (H : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℝ) :
    ∑ m ∈ R, ∑ a ∈ P, ∑ b ∈ P, ∑ c ∈ P, ∑ d ∈ P, ∑ e ∈ P, H m a b c d e
      = ∑ a ∈ P, ∑ b ∈ P, ∑ c ∈ P, ∑ d ∈ P, ∑ e ∈ P, ∑ m ∈ R, H m a b c d e := by
  calc ∑ m ∈ R, ∑ a ∈ P, ∑ b ∈ P, ∑ c ∈ P, ∑ d ∈ P, ∑ e ∈ P, H m a b c d e
    _ = ∑ a ∈ P, ∑ m ∈ R, ∑ b ∈ P, ∑ c ∈ P, ∑ d ∈ P, ∑ e ∈ P, H m a b c d e :=
        Finset.sum_comm
    _ = ∑ a ∈ P, ∑ b ∈ P, ∑ m ∈ R, ∑ c ∈ P, ∑ d ∈ P, ∑ e ∈ P, H m a b c d e := by
        refine Finset.sum_congr rfl (fun a _ => ?_)
        exact Finset.sum_comm
    _ = ∑ a ∈ P, ∑ b ∈ P, ∑ c ∈ P, ∑ m ∈ R, ∑ d ∈ P, ∑ e ∈ P, H m a b c d e := by
        refine Finset.sum_congr rfl (fun a _ => Finset.sum_congr rfl (fun b _ => ?_))
        exact Finset.sum_comm
    _ = ∑ a ∈ P, ∑ b ∈ P, ∑ c ∈ P, ∑ d ∈ P, ∑ m ∈ R, ∑ e ∈ P, H m a b c d e := by
        refine Finset.sum_congr rfl (fun a _ => Finset.sum_congr rfl (fun b _ =>
          Finset.sum_congr rfl (fun c _ => ?_)))
        exact Finset.sum_comm
    _ = ∑ a ∈ P, ∑ b ∈ P, ∑ c ∈ P, ∑ d ∈ P, ∑ e ∈ P, ∑ m ∈ R, H m a b c d e := by
        refine Finset.sum_congr rfl (fun a _ => Finset.sum_congr rfl (fun b _ =>
          Finset.sum_congr rfl (fun c _ => Finset.sum_congr rfl (fun d _ => ?_))))
        exact Finset.sum_comm

set_option maxHeartbeats 4000000 in
theorem lref_sum_eq_five_r6v2 {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1 / 10 ^ 8)
    (x t : ℝ) (hx : Real.exp 30 ≤ x) (ht1 : x ^ (11 / 20 + ε) ≤ t)
    (ht2 : t ≤ 2 * x ^ (11 / 20 + ε))
    (Reg : (Fin 5 → ℝ) → Prop)
    (hReg : ∀ w : Fin 5 → ℝ, Reg w ↔
      (∀ j, 2 < w j) ∧
      Real.log (x ^ (11 / 20 + ε)) < Real.log (∏ j, w j) ∧
      Real.log (∏ j, w j) ≤ Real.log t ∧
      upperC1 ε * Real.log (∏ j, w j) ≤ Real.log (w 2) ∧
      Real.log (w 2) < Real.log (w 1) ∧ Real.log (w 1) < Real.log (w 0) ∧
      Real.log (w 0) < upperC4 ε * Real.log (∏ j, w j) ∧
      Real.log (w 2) < Real.log (w 3) ∧ Real.log (w 3) < Real.log (w 4) ∧
      (∀ j k : Fin 5, j ≠ k → Real.log (w j) ≠ Real.log (w k)) ∧
      ¬ upperPrimeCovered ε (Real.log (w 0) / Real.log (∏ j, w j))
        (Real.log (w 1) / Real.log (∏ j, w j)) (Real.log (w 2) / Real.log (∏ j, w j))) :
    ∑ m ∈ (rightInterval ε x).filter (fun m : ℕ => (m : ℝ) ≤ t),
      ((∑ p1 ∈ m.primeFactors.filter
          (fun p : ℕ => (m : ℝ) ^ upperC1 ε ≤ (p : ℝ) ∧ (p : ℝ) < (m : ℝ) ^ upperC4 ε),
        ∑ p2 ∈ (m / p1 : ℕ).primeFactors.filter
            (fun p : ℕ => (m : ℝ) ^ upperC1 ε ≤ (p : ℝ) ∧ (p : ℝ) < (p1 : ℝ)),
          ∑ p3 ∈ (m / p1 / p2 : ℕ).primeFactors.filter
              (fun p : ℕ => (m : ℝ) ^ upperC1 ε ≤ (p : ℝ) ∧ (p : ℝ) < (p2 : ℝ)),
            if ¬ upperPrimeCovered ε (Real.log p1 / Real.log (m : ℝ))
                (Real.log p2 / Real.log (m : ℝ)) (Real.log p3 / Real.log (m : ℝ)) ∧
                ArithmeticFunction.cardFactors (m / p1 / p2 / p3 : ℕ) = 2
              then upperRough (m / p1 / p2 / p3 : ℕ) (p3 : ℝ) else 0) *
        (if ∀ p ∈ m.primeFactors, p ^ 2 ∣ m → (p : ℝ) < (m : ℝ) ^ upperC1 ε
          then 1 else 0)) =
    ∑ p4 ∈ ((Finset.range (⌊t⌋₊ + 1)).filter Nat.Prime),
      ∑ p3 ∈ ((Finset.range (⌊t⌋₊ + 1)).filter Nat.Prime),
        ∑ p2 ∈ ((Finset.range (⌊t⌋₊ + 1)).filter Nat.Prime),
          ∑ p1 ∈ ((Finset.range (⌊t⌋₊ + 1)).filter Nat.Prime),
            ∑ p0 ∈ ((Finset.range (⌊t⌋₊ + 1)).filter Nat.Prime),
              if Reg ![p0, p1, p2, p3, p4] then (1 : ℝ) else 0 := by
  classical
  let c1 : ℝ := upperC1 ε
  let c4 : ℝ := upperC4 ε
  let Y : ℝ := x ^ (11 / 20 + ε)
  let Pr : Finset ℕ := (Finset.range (⌊t⌋₊ + 1)).filter Nat.Prime
  let R : Finset ℕ := (rightInterval ε x).filter (fun m : ℕ => (m : ℝ) ≤ t)
  have hReg' : ∀ w : Fin 5 → ℝ, Reg w ↔
      (∀ j, 2 < w j) ∧
      Real.log Y < Real.log (∏ j, w j) ∧
      Real.log (∏ j, w j) ≤ Real.log t ∧
      c1 * Real.log (∏ j, w j) ≤ Real.log (w 2) ∧
      Real.log (w 2) < Real.log (w 1) ∧ Real.log (w 1) < Real.log (w 0) ∧
      Real.log (w 0) < c4 * Real.log (∏ j, w j) ∧
      Real.log (w 2) < Real.log (w 3) ∧ Real.log (w 3) < Real.log (w 4) ∧
      (∀ j k : Fin 5, j ≠ k → Real.log (w j) ≠ Real.log (w k)) ∧
      ¬ upperPrimeCovered ε (Real.log (w 0) / Real.log (∏ j, w j))
        (Real.log (w 1) / Real.log (∏ j, w j)) (Real.log (w 2) / Real.log (∏ j, w j)) := by
    intro w; rw [hReg w]
  have hx0 : 0 < x := lt_of_lt_of_le (Real.exp_pos 30) hx
  have hY0 : 0 < Y := Real.rpow_pos_of_pos hx0 _
  have ht0 : 0 ≤ t := le_trans hY0.le ht1
  have ht2pos : 0 < t := lt_of_lt_of_le hY0 ht1
  have hc1pos : 0 < c1 := by unfold c1 upperC1; norm_num; linarith
  have hc4pos : 0 < c4 := by unfold c4 upperC4; norm_num; linarith
  have hRmem : ∀ m ∈ R, ⌊Y⌋₊ < m ∧ (m : ℝ) ≤ t := by
    intro m hm
    simp only [R, rightInterval, Finset.mem_filter, Finset.mem_Ioc] at hm
    exact ⟨hm.1.1, hm.2⟩
  have hRle : ∀ m ∈ R, (m : ℝ) ≤ t := fun m hm => (hRmem m hm).2
  have hRgt : ∀ m ∈ R, Y < (m : ℝ) := by
    intro m hm
    exact (Nat.floor_lt hY0.le).mp (hRmem m hm).1
  have hRpos : ∀ m ∈ R, 0 < m := by
    intro m hm
    have h := hRgt m hm
    have : (0 : ℝ) < (m : ℝ) := lt_trans hY0 h
    exact_mod_cast this
  let A1 : ℕ → Finset ℕ := fun m =>
    m.primeFactors.filter (fun p : ℕ => (m : ℝ) ^ c1 ≤ (p : ℝ) ∧ (p : ℝ) < (m : ℝ) ^ c4)
  let A2 : ℕ → ℕ → Finset ℕ := fun m p1 =>
    (m / p1).primeFactors.filter
      (fun p : ℕ => (m : ℝ) ^ c1 ≤ (p : ℝ) ∧ (p : ℝ) < (p1 : ℝ))
  let A3 : ℕ → ℕ → ℕ → Finset ℕ := fun m p1 p2 =>
    (m / p1 / p2).primeFactors.filter
      (fun p : ℕ => (m : ℝ) ^ c1 ≤ (p : ℝ) ∧ (p : ℝ) < (p2 : ℝ))
  let g : ℕ → ℕ → ℕ → ℕ → ℝ := fun m p1 p2 p3 =>
    if ¬ upperPrimeCovered ε (Real.log p1 / Real.log (m : ℝ))
        (Real.log p2 / Real.log (m : ℝ))
        (Real.log p3 / Real.log (m : ℝ)) ∧
        ArithmeticFunction.cardFactors (m / p1 / p2 / p3 : ℕ) = 2
      then upperRough (m / p1 / p2 / p3 : ℕ) (p3 : ℝ) else 0
  let hcond : ℕ → Prop := fun m =>
    ∀ p ∈ m.primeFactors, p ^ 2 ∣ m → (p : ℝ) < (m : ℝ) ^ c1
  let ind : ℕ → ℝ := fun m => if hcond m then 1 else 0
  let Qp : ℕ → ℕ → ℕ → ℕ → Finset (ℕ × ℕ) := fun m p1 p2 p3 =>
    (Pr ×ˢ Pr).filter (fun q : ℕ × ℕ =>
      q.1 < q.2 ∧ p3 < q.1 ∧ q.1 * q.2 = m / p1 / p2 / p3 ∧
      q.1 ≠ p1 ∧ q.1 ≠ p2 ∧ q.2 ≠ p1 ∧ q.2 ≠ p2 ∧
      ¬ upperPrimeCovered ε (Real.log p1 / Real.log (m : ℝ))
          (Real.log p2 / Real.log (m : ℝ))
          (Real.log p3 / Real.log (m : ℝ)) ∧
      hcond m)
  have hpf_sub : ∀ m ∈ R, m.primeFactors ⊆ Pr := by
    intro m hm p hp
    obtain ⟨hp', hdvd, hmne⟩ := Nat.mem_primeFactors.mp hp
    exact lref_mem_Pr_r6v2 ht0 hmne hp' hdvd (hRle m hm)
  have hA1_dvd : ∀ m ∈ R, ∀ p1 ∈ A1 m, p1 ∣ m ∧ p1.Prime := by
    intro m hm p1 hp1
    have hp1' := Finset.mem_filter.mp hp1
    obtain ⟨hp1p, hp1dvd, _⟩ := Nat.mem_primeFactors.mp hp1'.1
    exact ⟨hp1dvd, hp1p⟩
  have hA2_dvd : ∀ m ∈ R, ∀ p1 ∈ A1 m, ∀ p2 ∈ A2 m p1, p2 ∣ m / p1 ∧ p2.Prime := by
    intro m hm p1 hp1 p2 hp2
    have hp2' := Finset.mem_filter.mp hp2
    obtain ⟨hp2p, hp2dvd, _⟩ := Nat.mem_primeFactors.mp hp2'.1
    exact ⟨hp2dvd, hp2p⟩
  have hA3_dvd : ∀ m ∈ R, ∀ p1 ∈ A1 m, ∀ p2 ∈ A2 m p1, ∀ p3 ∈ A3 m p1 p2,
      p3 ∣ m / p1 / p2 ∧ p3.Prime := by
    intro m hm p1 hp1 p2 hp2 p3 hp3
    have hp3' := Finset.mem_filter.mp hp3
    obtain ⟨hp3p, hp3dvd, _⟩ := Nat.mem_primeFactors.mp hp3'.1
    exact ⟨hp3dvd, hp3p⟩
  have hA1_sub : ∀ m ∈ R, A1 m ⊆ Pr := by
    intro m hm p hp
    exact hpf_sub m hm (Finset.mem_filter.mp hp).1
  have hA2_sub : ∀ m ∈ R, ∀ p1 ∈ A1 m, A2 m p1 ⊆ Pr := by
    intro m hm p1 hp1 p2 hp2
    have hd1 := hA1_dvd m hm p1 hp1
    have hmpos : 0 < m := hRpos m hm
    have hqpos : 0 < m / p1 := Nat.div_pos (Nat.le_of_dvd hmpos hd1.1) hd1.2.pos
    have hp2' := Finset.mem_filter.mp hp2
    obtain ⟨hp2p, hp2dvd, _⟩ := Nat.mem_primeFactors.mp hp2'.1
    have hle : ((m / p1 : ℕ) : ℝ) ≤ t :=
      le_trans (by exact_mod_cast Nat.div_le_self m p1) (hRle m hm)
    exact lref_mem_Pr_r6v2 ht0 hqpos.ne' hp2p hp2dvd hle
  have hA3_sub : ∀ m ∈ R, ∀ p1 ∈ A1 m, ∀ p2 ∈ A2 m p1, A3 m p1 p2 ⊆ Pr := by
    intro m hm p1 hp1 p2 hp2 p3 hp3
    have hd1 := hA1_dvd m hm p1 hp1
    have hd2 := hA2_dvd m hm p1 hp1 p2 hp2
    have hmpos : 0 < m := hRpos m hm
    have hq1pos : 0 < m / p1 := Nat.div_pos (Nat.le_of_dvd hmpos hd1.1) hd1.2.pos
    have hq2pos : 0 < m / p1 / p2 := Nat.div_pos (Nat.le_of_dvd hq1pos hd2.1) hd2.2.pos
    have hp3' := Finset.mem_filter.mp hp3
    obtain ⟨hp3p, hp3dvd, _⟩ := Nat.mem_primeFactors.mp hp3'.1
    have hle : ((m / p1 / p2 : ℕ) : ℝ) ≤ t :=
      le_trans (by exact_mod_cast le_trans (Nat.div_le_self (m / p1) p2) (Nat.div_le_self m p1))
        (hRle m hm)
    exact lref_mem_Pr_r6v2 ht0 hq2pos.ne' hp3p hp3dvd hle
  have hQp_card : ∀ m, m ∈ R → ∀ p1 p2 p3,
      p1 ∈ A1 m → p2 ∈ A2 m p1 → p3 ∈ A3 m p1 p2 →
      ((Qp m p1 p2 p3).card : ℝ) = g m p1 p2 p3 * ind m := by
    intro m hm p1 p2 p3 hp1 hp2 hp3
    have hmpos : 0 < m := hRpos m hm
    have hmt : (m : ℝ) ≤ t := hRle m hm
    obtain ⟨hp1mem, hp1lc, hp1uc⟩ := Finset.mem_filter.mp hp1
    obtain ⟨hp2mem, hp2lc, hp2uc⟩ := Finset.mem_filter.mp hp2
    obtain ⟨hp3mem, hp3lc, hp3uc⟩ := Finset.mem_filter.mp hp3
    obtain ⟨hp1p, hp1dvd, _⟩ := Nat.mem_primeFactors.mp hp1mem
    obtain ⟨hp2p, hp2dvd, _⟩ := Nat.mem_primeFactors.mp hp2mem
    obtain ⟨hp3p, hp3dvd, _⟩ := Nat.mem_primeFactors.mp hp3mem
    have hn4pos : 0 < m / p1 / p2 / p3 := by
      have hq1 : 0 < m / p1 := Nat.div_pos (Nat.le_of_dvd hmpos hp1dvd) hp1p.pos
      have hq2 : 0 < m / p1 / p2 := Nat.div_pos (Nat.le_of_dvd hq1 hp2dvd) hp2p.pos
      exact Nat.div_pos (Nat.le_of_dvd hq2 hp3dvd) hp3p.pos
    have hprod : p1 * p2 * p3 * (m / p1 / p2 / p3) = m :=
      lref_prod_recover_r6v2 hp1dvd hp2dvd hp3dvd
    have hsplit_g : g m p1 p2 p3 =
        if ¬ upperPrimeCovered ε (Real.log p1 / Real.log (m : ℝ))
            (Real.log p2 / Real.log (m : ℝ))
            (Real.log p3 / Real.log (m : ℝ)) ∧
            ArithmeticFunction.cardFactors (m / p1 / p2 / p3 : ℕ) = 2
          then upperRough (m / p1 / p2 / p3 : ℕ) (p3 : ℝ) else 0 := by
      simp only [g]
    by_cases hcondm : hcond m
    · have hind1 : ind m = 1 := by simp only [ind, if_pos hcondm]
      rw [hind1, mul_one, hsplit_g]
      by_cases hcov : upperPrimeCovered ε (Real.log p1 / Real.log (m : ℝ))
          (Real.log p2 / Real.log (m : ℝ)) (Real.log p3 / Real.log (m : ℝ))
      · rw [if_neg (by intro h; exact h.1 hcov)]
        have hempty : Qp m p1 p2 p3 = ∅ := by
          apply Finset.eq_empty_of_forall_notMem
          intro q hq
          dsimp only [Qp] at hq; rw [Finset.mem_filter] at hq
          obtain ⟨-, -, -, -, -, -, -, -, hncov, -⟩ := hq
          exact hncov hcov
        rw [hempty]; simp
      · by_cases hcf : ArithmeticFunction.cardFactors (m / p1 / p2 / p3 : ℕ) = 2
        · rw [if_pos ⟨hcov, hcf⟩]
          by_cases hrough : ∀ p ∈ (m / p1 / p2 / p3 : ℕ).primeFactors, (p3 : ℝ) ≤ (p : ℝ)
          · have hR1 : upperRough (m / p1 / p2 / p3 : ℕ) (p3 : ℝ) = 1 := by
              simp only [upperRough, if_pos hrough]
            rw [hR1]
            obtain ⟨q1, q2, hq1p, hq2p, hqprod⟩ :=
              lref_cardFactors_two_r6v2 hn4pos.ne' hcf
            have hq1dvd : q1 ∣ m / p1 / p2 / p3 := ⟨q2, hqprod⟩
            have hq2dvd : q2 ∣ m / p1 / p2 / p3 := ⟨q1, by rw [hqprod]; ring⟩
            have hq1ge : (p3 : ℝ) ≤ (q1 : ℝ) := by
              apply hrough; exact Nat.mem_primeFactors.mpr ⟨hq1p, hq1dvd, hn4pos.ne'⟩
            have hq2ge : (p3 : ℝ) ≤ (q2 : ℝ) := by
              apply hrough; exact Nat.mem_primeFactors.mpr ⟨hq2p, hq2dvd, hn4pos.ne'⟩
            have hq_ne_p3 : ∀ q, q.Prime → q ∣ m / p1 / p2 / p3 → q ≠ p3 := by
              intro q hq hdvd hqp
              have hsq : p3 ^ 2 ∣ m := by
                rw [hqp] at hdvd
                rw [← hprod]
                obtain ⟨k, hk⟩ := hdvd
                rw [hk]
                exact ⟨p1 * p2 * k, by ring⟩
              have hp3dvdm : p3 ∣ m := by
                rw [← hprod]
                exact ⟨p1 * p2 * (m / p1 / p2 / p3), by ring⟩
              have hlt := hcondm p3 (Nat.mem_primeFactors.mpr ⟨hp3p, hp3dvdm, hmpos.ne'⟩) hsq
              linarith
            have hq1_ne_p3 : q1 ≠ p3 := hq_ne_p3 q1 hq1p hq1dvd
            have hq2_ne_p3 : q2 ≠ p3 := hq_ne_p3 q2 hq2p hq2dvd
            have hq_ne_p1p2 : ∀ q, q.Prime → q ∣ m / p1 / p2 / p3 → q ≠ p1 ∧ q ≠ p2 := by
              intro q hq hdvd
              constructor
              · intro hqp
                have hsq : p1 ^ 2 ∣ m := by
                  rw [hqp] at hdvd
                  rw [← hprod]
                  obtain ⟨k, hk⟩ := hdvd
                  rw [hk]
                  exact ⟨p2 * p3 * k, by ring⟩
                have hp1dvdm : p1 ∣ m := by
                  rw [← hprod]
                  exact ⟨p2 * p3 * (m / p1 / p2 / p3), by ring⟩
                have hlt := hcondm p1 (Nat.mem_primeFactors.mpr ⟨hp1p, hp1dvdm, hmpos.ne'⟩) hsq
                linarith
              · intro hqp
                have hsq : p2 ^ 2 ∣ m := by
                  rw [hqp] at hdvd
                  rw [← hprod]
                  obtain ⟨k, hk⟩ := hdvd
                  rw [hk]
                  exact ⟨p1 * p3 * k, by ring⟩
                have hp2dvdm : p2 ∣ m := by
                  rw [← hprod]
                  exact ⟨p1 * p3 * (m / p1 / p2 / p3), by ring⟩
                have hlt := hcondm p2 (Nat.mem_primeFactors.mpr ⟨hp2p, hp2dvdm, hmpos.ne'⟩) hsq
                linarith
            have hq12 : q1 ≠ q2 := by
              intro heq
              have hsq : q2 ^ 2 ∣ m := by
                rw [← hprod, hqprod, heq]
                exact ⟨p1 * p2 * p3, by ring⟩
              have hq2dvdm : q2 ∣ m := by
                rw [← hprod, hqprod, heq]
                exact ⟨q2 * (p1 * p2 * p3), by ring⟩
              have hlt := hcondm q2 (Nat.mem_primeFactors.mpr ⟨hq2p, hq2dvdm, hmpos.ne'⟩) hsq
              have hge : (m : ℝ) ^ c1 ≤ (q2 : ℝ) := le_trans hp3lc hq2ge
              linarith
            let a : ℕ := min q1 q2
            let b : ℕ := max q1 q2
            have ha_cases : a = q1 ∨ a = q2 := by
              rcases le_total q1 q2 with h | h
              · left; simp [a, min_eq_left h]
              · right; simp [a, min_eq_right h]
            have hb_cases : b = q1 ∨ b = q2 := by
              rcases le_total q1 q2 with h | h
              · right; simp [b, max_eq_right h]
              · left; simp [b, max_eq_left h]
            have hap : a.Prime := by
              rcases ha_cases with h | h <;> rw [h] <;> assumption
            have hbp : b.Prime := by
              rcases hb_cases with h | h <;> rw [h] <;> assumption
            have hab : a < b := by
              rcases lt_or_gt_of_ne hq12 with h | h
              · have h1 : a = q1 := by simp [a, min_eq_left h.le]
                have h2 : b = q2 := by simp [b, max_eq_right h.le]
                rw [h1, h2]; exact h
              · have h1 : a = q2 := by simp [a, min_eq_right h.le]
                have h2 : b = q1 := by simp [b, max_eq_left h.le]
                rw [h1, h2]; exact h
            have haprod : a * b = m / p1 / p2 / p3 := by
              have h1 : a * b = q1 * q2 := by
                rcases le_total q1 q2 with h | h
                · have hae : a = q1 := by simp [a, min_eq_left h]
                  have hbe : b = q2 := by simp [b, max_eq_right h]
                  rw [hae, hbe]
                · have hae : a = q2 := by simp [a, min_eq_right h]
                  have hbe : b = q1 := by simp [b, max_eq_left h]
                  rw [hae, hbe, mul_comm]
              rw [h1, ← hqprod]
            have hap3 : p3 < a := by
              have hleR : (p3 : ℝ) ≤ (a : ℝ) := by
                rcases ha_cases with h | h
                · rw [h]; exact hq1ge
                · rw [h]; exact hq2ge
              have hle : p3 ≤ a := by exact_mod_cast hleR
              have hne : p3 ≠ a := by
                rcases ha_cases with h | h
                · rw [h]; exact Ne.symm hq1_ne_p3
                · rw [h]; exact Ne.symm hq2_ne_p3
              exact lt_of_le_of_ne hle hne
            have ha_ne : a ≠ p1 ∧ a ≠ p2 := by
              rcases ha_cases with h | h
              · rw [h]; exact hq_ne_p1p2 q1 hq1p hq1dvd
              · rw [h]; exact hq_ne_p1p2 q2 hq2p hq2dvd
            have hb_ne : b ≠ p1 ∧ b ≠ p2 := by
              rcases hb_cases with h | h
              · rw [h]; exact hq_ne_p1p2 q1 hq1p hq1dvd
              · rw [h]; exact hq_ne_p1p2 q2 hq2p hq2dvd
            have hq_dvd_m : ∀ q, q.Prime → q ∣ m / p1 / p2 / p3 → q ∈ Pr := by
              intro q hq hdvd
              have hqm : q ∣ m := by
                rw [← hprod]
                obtain ⟨k, hk⟩ := hdvd
                exact ⟨p1 * p2 * p3 * k, by rw [hk]; ring⟩
              exact lref_mem_Pr_r6v2 ht0 hmpos.ne' hq hqm hmt
            have haPr : a ∈ Pr := by
              rcases ha_cases with h | h
              · rw [h]; exact hq_dvd_m q1 hq1p hq1dvd
              · rw [h]; exact hq_dvd_m q2 hq2p hq2dvd
            have hbPr : b ∈ Pr := by
              rcases hb_cases with h | h
              · rw [h]; exact hq_dvd_m q1 hq1p hq1dvd
              · rw [h]; exact hq_dvd_m q2 hq2p hq2dvd
            have hmem_ab : (a, b) ∈ Qp m p1 p2 p3 := by
              dsimp only [Qp]; rw [Finset.mem_filter, Finset.mem_product]
              exact ⟨⟨haPr, hbPr⟩, hab, hap3, haprod, ha_ne.1, ha_ne.2, hb_ne.1, hb_ne.2,
                hcov, hcondm⟩
            have hQeq : Qp m p1 p2 p3 = {(a, b)} := by
              ext q
              rcases q with ⟨u, v⟩
              dsimp only [Qp]
              simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_singleton,
                Prod.mk.injEq]
              constructor
              · rintro ⟨⟨huPr, hvPr⟩, huv, hp3u, huvprod, hu1, hu2, hv1, hv2, hnc, hc⟩
                have hup : u.Prime := (Finset.mem_filter.mp huPr).2
                have hvp : v.Prime := (Finset.mem_filter.mp hvPr).2
                have hprodab : u * v = a * b := by rw [huvprod, haprod]
                exact lref_pair_unique_r6v2 hup hvp hap hbp huv hab hprodab
              · rintro ⟨rfl, rfl⟩
                have h2 := hmem_ab
                dsimp only [Qp] at h2
                rw [Finset.mem_filter, Finset.mem_product] at h2
                exact h2
            rw [hQeq]; simp
          · have hR0 : upperRough (m / p1 / p2 / p3 : ℕ) (p3 : ℝ) = 0 := by
              simp only [upperRough, if_neg hrough]
            rw [hR0]
            have hempty : Qp m p1 p2 p3 = ∅ := by
              apply Finset.eq_empty_of_forall_notMem
              intro q hq
              dsimp only [Qp] at hq; rw [Finset.mem_filter] at hq
              obtain ⟨hqmem, hord, hp3q1, hqprod', hne1, hne2, hne3, hne4, hncov', hcond'⟩ := hq
              have hq1p : q.1.Prime :=
                (Finset.mem_filter.mp (Finset.mem_product.mp hqmem).1).2
              have hq2p : q.2.Prime :=
                (Finset.mem_filter.mp (Finset.mem_product.mp hqmem).2).2
              have hrough' := hrough
              push Not at hrough'
              obtain ⟨p, hp_mem, hp_ltR⟩ := hrough'
              have hpp : p.Prime := (Nat.mem_primeFactors.mp hp_mem).1
              have hpdvd : p ∣ m / p1 / p2 / p3 := Nat.dvd_of_mem_primeFactors hp_mem
              have hpdvd2 : p ∣ q.1 * q.2 := by rw [hqprod']; exact hpdvd
              rcases hpp.dvd_mul.mp hpdvd2 with h | h
              · have heq : p = q.1 := by
                  rcases (Nat.dvd_prime hq1p).mp h with h1 | h1
                  · exact absurd h1 (Nat.Prime.ne_one hpp)
                  · exact h1
                have hq1gt : (p3 : ℝ) < (q.1 : ℝ) := by exact_mod_cast hp3q1
                rw [heq] at hp_ltR
                linarith
              · have heq : p = q.2 := by
                  rcases (Nat.dvd_prime hq2p).mp h with h1 | h1
                  · exact absurd h1 (Nat.Prime.ne_one hpp)
                  · exact h1
                have hq1gt : (p3 : ℝ) < (q.1 : ℝ) := by exact_mod_cast hp3q1
                have hq2gt : (q.1 : ℝ) < (q.2 : ℝ) := by exact_mod_cast hord
                rw [heq] at hp_ltR
                linarith
            rw [hempty]; simp
        · rw [if_neg (by intro h; exact hcf h.2)]
          have hempty : Qp m p1 p2 p3 = ∅ := by
            apply Finset.eq_empty_of_forall_notMem
            intro q hq
            dsimp only [Qp] at hq; rw [Finset.mem_filter] at hq
            obtain ⟨hqmem, hord, hp3q1, hqprod', hne1, hne2, hne3, hne4, hncov', hcond'⟩ := hq
            have hq1p : q.1.Prime :=
              (Finset.mem_filter.mp (Finset.mem_product.mp hqmem).1).2
            have hq2p : q.2.Prime :=
              (Finset.mem_filter.mp (Finset.mem_product.mp hqmem).2).2
            have hcf2 : ArithmeticFunction.cardFactors (m / p1 / p2 / p3 : ℕ) = 2 := by
              rw [← hqprod']
              exact lref_cardFactors_mul_two_r6v2 hq1p hq2p
            exact hcf hcf2
          rw [hempty]; simp
    · have hind0 : ind m = 0 := by simp only [ind, if_neg hcondm]
      rw [hind0, mul_zero]
      have hempty : Qp m p1 p2 p3 = ∅ := by
        apply Finset.eq_empty_of_forall_notMem
        intro q hq
        dsimp only [Qp] at hq; rw [Finset.mem_filter] at hq
        obtain ⟨-, -, -, -, -, -, -, -, -, hcond'⟩ := hq
        exact hcondm hcond'
      rw [hempty]; simp
  let H : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℝ := fun m a b c d e =>
    if (a ∈ A1 m ∧ b ∈ A2 m a ∧ c ∈ A3 m a b ∧ (d, e) ∈ Qp m a b c) then 1 else 0
  have hlog_ne_nat : ∀ x y : ℕ, (0 : ℝ) < (x : ℝ) → (0 : ℝ) < (y : ℝ) → x ≠ y →
      Real.log (x : ℝ) ≠ Real.log (y : ℝ) := by
    intro x y hx hy hne heq
    apply hne
    have h := congrArg Real.exp heq
    rw [Real.exp_log hx, Real.exp_log hy] at h
    exact_mod_cast h
  have hstep1 : ∑ m ∈ R, (∑ p1 ∈ A1 m, ∑ p2 ∈ A2 m p1, ∑ p3 ∈ A3 m p1 p2, g m p1 p2 p3) * ind m
      = ∑ m ∈ R, ∑ p1 ∈ A1 m, ∑ p2 ∈ A2 m p1, ∑ p3 ∈ A3 m p1 p2,
          (ind m * g m p1 p2 p3) := by
    simp_rw [Finset.sum_mul]
    apply Finset.sum_congr rfl; intro m hm
    apply Finset.sum_congr rfl; intro p1 _
    apply Finset.sum_congr rfl; intro p2 _
    apply Finset.sum_congr rfl; intro p3 _
    ring
  have hstep2 : ∑ m ∈ R, ∑ p1 ∈ A1 m, ∑ p2 ∈ A2 m p1, ∑ p3 ∈ A3 m p1 p2,
        (ind m * g m p1 p2 p3)
      = ∑ m ∈ R, ∑ p1 ∈ A1 m, ∑ p2 ∈ A2 m p1, ∑ p3 ∈ A3 m p1 p2,
          ∑ q ∈ Pr ×ˢ Pr, (if q ∈ Qp m p1 p2 p3 then (1 : ℝ) else 0) := by
    apply Finset.sum_congr rfl; intro m hm
    apply Finset.sum_congr rfl; intro p1 hp1
    apply Finset.sum_congr rfl; intro p2 hp2
    apply Finset.sum_congr rfl; intro p3 hp3
    have hc := hQp_card m hm p1 p2 p3 hp1 hp2 hp3
    rw [mul_comm, ← hc]
    have hcard : ((Qp m p1 p2 p3).card : ℝ) = ∑ q ∈ Qp m p1 p2 p3, (1 : ℝ) := by
      rw [Finset.sum_const, nsmul_eq_mul, mul_one]
    rw [hcard]
    have hsum : (∑ q ∈ Pr ×ˢ Pr, if q ∈ Qp m p1 p2 p3 then (1 : ℝ) else 0)
        = ∑ q ∈ Qp m p1 p2 p3, (1 : ℝ) := by
      rw [← Finset.sum_filter]
      congr 1
      ext q
      dsimp only [Qp]
      rw [Finset.mem_filter, Finset.mem_filter]
      tauto
    exact hsum.symm
  have hstep3 : ∑ m ∈ R, ∑ p1 ∈ A1 m, ∑ p2 ∈ A2 m p1, ∑ p3 ∈ A3 m p1 p2,
        ∑ q ∈ Pr ×ˢ Pr, (if q ∈ Qp m p1 p2 p3 then (1 : ℝ) else 0)
      = ∑ m ∈ R, ∑ p1 ∈ Pr, ∑ p2 ∈ Pr, ∑ p3 ∈ Pr, ∑ q ∈ Pr ×ˢ Pr,
          (if (p1 ∈ A1 m ∧ p2 ∈ A2 m p1 ∧ p3 ∈ A3 m p1 p2 ∧ q ∈ Qp m p1 p2 p3)
            then (1 : ℝ) else 0) := by
    apply Finset.sum_congr rfl
    intro m hm
    have hsub1 := hA1_sub m hm
    have hf1 : A1 m = Pr.filter (fun p => p ∈ A1 m) := by
      ext p; simp only [Finset.mem_filter]
      exact ⟨fun h => ⟨hsub1 h, h⟩, fun h => h.2⟩
    rw [hf1, Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro p1 hp1Pr
    by_cases hp1 : p1 ∈ A1 m
    · rw [if_pos hp1]
      have hsub2 := hA2_sub m hm p1 hp1
      have hf2 : A2 m p1 = Pr.filter (fun p => p ∈ A2 m p1) := by
        ext p; simp only [Finset.mem_filter]
        exact ⟨fun h => ⟨hsub2 h, h⟩, fun h => h.2⟩
      rw [hf2, Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro p2 hp2Pr
      by_cases hp2 : p2 ∈ A2 m p1
      · rw [if_pos hp2]
        have hsub3 := hA3_sub m hm p1 hp1 p2 hp2
        have hf3 : A3 m p1 p2 = Pr.filter (fun p => p ∈ A3 m p1 p2) := by
          ext p; simp only [Finset.mem_filter]
          exact ⟨fun h => ⟨hsub3 h, h⟩, fun h => h.2⟩
        rw [hf3, Finset.sum_filter]
        apply Finset.sum_congr rfl
        intro p3 hp3Pr
        by_cases hp3 : p3 ∈ A3 m p1 p2
        · rw [if_pos hp3]
          apply Finset.sum_congr rfl
          intro q _
          simp [hp1, hp2, hp3, hp1Pr, hp2Pr, hp3Pr]
        · rw [if_neg hp3]
          simp [hp1, hp2, hp3, hp1Pr, hp2Pr, hp3Pr]
      · rw [if_neg hp2]
        simp [hp1, hp2, hp1Pr, hp2Pr]
    · rw [if_neg hp1]
      simp [hp1, hp1Pr]
  have hstep4a : ∑ m ∈ R, ∑ p1 ∈ Pr, ∑ p2 ∈ Pr, ∑ p3 ∈ Pr, ∑ q ∈ Pr ×ˢ Pr,
        (if (p1 ∈ A1 m ∧ p2 ∈ A2 m p1 ∧ p3 ∈ A3 m p1 p2 ∧ q ∈ Qp m p1 p2 p3)
          then (1 : ℝ) else 0)
      = ∑ m ∈ R, ∑ a ∈ Pr, ∑ b ∈ Pr, ∑ c ∈ Pr, ∑ d ∈ Pr, ∑ e ∈ Pr, H m a b c d e := by
    simp_rw [Finset.sum_product]
    rfl
  have hstep4b : ∑ m ∈ R, ∑ a ∈ Pr, ∑ b ∈ Pr, ∑ c ∈ Pr, ∑ d ∈ Pr, ∑ e ∈ Pr, H m a b c d e
      = ∑ a ∈ Pr, ∑ b ∈ Pr, ∑ c ∈ Pr, ∑ d ∈ Pr, ∑ e ∈ Pr, ∑ m ∈ R, H m a b c d e :=
    lref_move5_r6v2 R Pr H
  have hFiber : ∀ a b c d e : ℕ,
      a ∈ Pr → b ∈ Pr → c ∈ Pr → d ∈ Pr → e ∈ Pr →
      ∑ m ∈ R, H m a b c d e = if Reg ![a, b, c, d, e] then (1 : ℝ) else 0 := by
    intro a b c d e ha hb hc hd he
    have hap : a.Prime := (Finset.mem_filter.mp ha).2
    have hbp : b.Prime := (Finset.mem_filter.mp hb).2
    have hcp : c.Prime := (Finset.mem_filter.mp hc).2
    have hdp : d.Prime := (Finset.mem_filter.mp hd).2
    have hep : e.Prime := (Finset.mem_filter.mp he).2
    have hapos : 0 < a := hap.pos
    have hbpos : 0 < b := hbp.pos
    have hcpos : 0 < c := hcp.pos
    have hdpos : 0 < d := hdp.pos
    have hepos : 0 < e := hep.pos
    have hC1 : ∀ m ∈ R,
        (a ∈ A1 m ∧ b ∈ A2 m a ∧ c ∈ A3 m a b ∧ (d, e) ∈ Qp m a b c) →
        m = a * b * c * d * e ∧ Reg ![a, b, c, d, e] := by
      intro m hm hcondt
      obtain ⟨haA1, hbA2, hcA3, hdeQp⟩ := hcondt
      have hmpos : 0 < m := hRpos m hm
      have hYlt : Y < (m : ℝ) := hRgt m hm
      have hmle : (m : ℝ) ≤ t := hRle m hm
      obtain ⟨hamem, halc, hauc⟩ := Finset.mem_filter.mp haA1
      obtain ⟨hbmem, hblc, hbuc⟩ := Finset.mem_filter.mp hbA2
      obtain ⟨hcmem, hclc, hcuc⟩ := Finset.mem_filter.mp hcA3
      obtain ⟨hap', hadvd, _⟩ := Nat.mem_primeFactors.mp hamem
      obtain ⟨hbp', hbdvd, _⟩ := Nat.mem_primeFactors.mp hbmem
      obtain ⟨hcp', hcdvd, _⟩ := Nat.mem_primeFactors.mp hcmem
      have hprod : a * b * c * (m / a / b / c) = m := lref_prod_recover_r6v2 hadvd hbdvd hcdvd
      have hde := hdeQp
      dsimp only [Qp] at hde
      rw [Finset.mem_filter, Finset.mem_product] at hde
      rcases hde with ⟨⟨-, -⟩, hdel, hdep, hdeprod, hneda, hnedb, heneqa, heneqb, hdecov, hdehc⟩
      simp only [Prod.fst, Prod.snd] at hdel hdep hdeprod hneda hnedb heneqa heneqb
      have hm_eq : m = a * b * c * d * e := by
        have h1 : m = a * b * c * (m / a / b / c) := hprod.symm
        rw [h1, ← hdeprod]
        ring
      have hwprodeq : ∏ j : Fin 5, (![a, b, c, d, e] : Fin 5 → ℝ) j =
          (a : ℝ) * (b : ℝ) * (c : ℝ) * (d : ℝ) * (e : ℝ) := by
        rw [Fin.prod_univ_five]; simp
      have hcast5 : ((a * b * c * d * e : ℕ) : ℝ) =
          (a : ℝ) * (b : ℝ) * (c : ℝ) * (d : ℝ) * (e : ℝ) := by
        push_cast
        ring
      have hprodm : ∏ j : Fin 5, (![a, b, c, d, e] : Fin 5 → ℝ) j = (m : ℝ) := by
        rw [hwprodeq, ← hcast5]
        exact congrArg (fun n : ℕ => (n : ℝ)) hm_eq.symm
      have h2c1 : (2 : ℝ) < (m : ℝ) ^ c1 := lref_m_c1_gt_two_r6v2 hε hε8 hx hYlt
      have h2a : (2 : ℝ) < (a : ℝ) := lt_of_lt_of_le h2c1 halc
      have h2b : (2 : ℝ) < (b : ℝ) := lt_of_lt_of_le h2c1 hblc
      have h2c : (2 : ℝ) < (c : ℝ) := lt_of_lt_of_le h2c1 hclc
      have hct : (c : ℝ) < (d : ℝ) := by exact_mod_cast hdep
      have hdt : (d : ℝ) < (e : ℝ) := by exact_mod_cast hdel
      have h2d : (2 : ℝ) < (d : ℝ) := lt_trans h2c hct
      have h2e : (2 : ℝ) < (e : ℝ) := lt_trans h2d hdt
      have hgt2 : ∀ j : Fin 5, (2 : ℝ) < (![a, b, c, d, e] : Fin 5 → ℝ) j := by
        intro j
        fin_cases j <;> simp [h2a, h2b, h2c, h2d, h2e]
      have hlogYlt : Real.log Y <
          Real.log (∏ j : Fin 5, (![a, b, c, d, e] : Fin 5 → ℝ) j) := by
        rw [hprodm]; exact Real.log_lt_log hY0 hYlt
      have hlogle : Real.log (∏ j : Fin 5, (![a, b, c, d, e] : Fin 5 → ℝ) j) ≤
          Real.log t := by
        rw [hprodm]; exact Real.log_le_log (by exact_mod_cast hmpos) hmle
      have h4 : c1 * Real.log (∏ j : Fin 5, (![a, b, c, d, e] : Fin 5 → ℝ) j) ≤
          Real.log ((![a, b, c, d, e] : Fin 5 → ℝ) 2) := by
        rw [hprodm]
        have hw2 : (![a, b, c, d, e] : Fin 5 → ℝ) 2 = (c : ℝ) := by simp
        rw [hw2, ← Real.log_rpow (by exact_mod_cast hmpos : (0 : ℝ) < (m : ℝ))]
        exact Real.log_le_log (Real.rpow_pos_of_pos (by exact_mod_cast hmpos) _)
          (by exact_mod_cast hclc)
      have h5 : Real.log ((![a, b, c, d, e] : Fin 5 → ℝ) 2) <
          Real.log ((![a, b, c, d, e] : Fin 5 → ℝ) 1) := by
        simpa using Real.log_lt_log (x := (c : ℝ)) (y := (b : ℝ))
          (by linarith) hcuc
      have h6 : Real.log ((![a, b, c, d, e] : Fin 5 → ℝ) 1) <
          Real.log ((![a, b, c, d, e] : Fin 5 → ℝ) 0) := by
        simpa using Real.log_lt_log (x := (b : ℝ)) (y := (a : ℝ))
          (by linarith) hbuc
      have h7 : Real.log ((![a, b, c, d, e] : Fin 5 → ℝ) 0) <
          c4 * Real.log (∏ j : Fin 5, (![a, b, c, d, e] : Fin 5 → ℝ) j) := by
        rw [hprodm]
        have hw0 : (![a, b, c, d, e] : Fin 5 → ℝ) 0 = (a : ℝ) := by simp
        rw [hw0, ← Real.log_rpow (by exact_mod_cast hmpos : (0 : ℝ) < (m : ℝ))]
        exact Real.log_lt_log (by linarith) hauc
      have h8 : Real.log ((![a, b, c, d, e] : Fin 5 → ℝ) 2) <
          Real.log ((![a, b, c, d, e] : Fin 5 → ℝ) 3) := by
        simpa using Real.log_lt_log (x := (c : ℝ)) (y := (d : ℝ)) (by linarith) hct
      have h9 : Real.log ((![a, b, c, d, e] : Fin 5 → ℝ) 3) <
          Real.log ((![a, b, c, d, e] : Fin 5 → ℝ) 4) := by
        simpa using Real.log_lt_log (x := (d : ℝ)) (y := (e : ℝ)) (by linarith) hdt
      have hbaN : b < a := by exact_mod_cast hbuc
      have hcbN : c < b := by exact_mod_cast hcuc
      have hcdN : c < d := hdep
      have hdeN : d < e := hdel
      have hab : a ≠ b := ne_of_gt hbaN
      have hac : a ≠ c := (ne_of_lt (lt_trans hcbN hbaN)).symm
      have hbc : b ≠ c := (ne_of_gt hcbN)
      have hcd' : c ≠ d := ne_of_lt hcdN
      have hce : c ≠ e := ne_of_lt (lt_trans hcdN hdeN)
      have hde'' : d ≠ e := ne_of_lt hdeN
      have had : a ≠ d := fun h => hneda h.symm
      have hae : a ≠ e := fun h => heneqa h.symm
      have hbd : b ≠ d := fun h => hnedb h.symm
      have hbe : b ≠ e := fun h => heneqb h.symm
      have h10 : ∀ j k : Fin 5, j ≠ k →
          Real.log ((![a, b, c, d, e] : Fin 5 → ℝ) j) ≠
            Real.log ((![a, b, c, d, e] : Fin 5 → ℝ) k) := by
        intro j k hjk
        have hpa : (0 : ℝ) < (a : ℝ) := by linarith [h2a]
        have hpb : (0 : ℝ) < (b : ℝ) := by linarith [h2b]
        have hpc : (0 : ℝ) < (c : ℝ) := by linarith [h2c]
        have hpd : (0 : ℝ) < (d : ℝ) := by linarith [h2d]
        have hpe : (0 : ℝ) < (e : ℝ) := by linarith [h2e]
        fin_cases j <;> fin_cases k <;> simp at hjk ⊢
        all_goals first
          | exact hlog_ne_nat a b hpa hpb hab
          | exact hlog_ne_nat a c hpa hpc hac
          | exact hlog_ne_nat a d hpa hpd had
          | exact hlog_ne_nat a e hpa hpe hae
          | exact hlog_ne_nat b a hpb hpa hab.symm
          | exact hlog_ne_nat b c hpb hpc hbc
          | exact hlog_ne_nat b d hpb hpd hbd
          | exact hlog_ne_nat b e hpb hpe hbe
          | exact hlog_ne_nat c a hpc hpa hac.symm
          | exact hlog_ne_nat c b hpc hpb hbc.symm
          | exact hlog_ne_nat c d hpc hpd hcd'
          | exact hlog_ne_nat c e hpc hpe hce
          | exact hlog_ne_nat d a hpd hpa hneda
          | exact hlog_ne_nat d b hpd hpb hnedb
          | exact hlog_ne_nat d c hpd hpc hcd'.symm
          | exact hlog_ne_nat d e hpd hpe hde''
          | exact hlog_ne_nat e a hpe hpa heneqa
          | exact hlog_ne_nat e b hpe hpb heneqb
          | exact hlog_ne_nat e c hpe hpc hce.symm
          | exact hlog_ne_nat e d hpe hpd hde''.symm
      have h11 : ¬ upperPrimeCovered ε
          (Real.log ((![a, b, c, d, e] : Fin 5 → ℝ) 0) /
            Real.log (∏ j : Fin 5, (![a, b, c, d, e] : Fin 5 → ℝ) j))
          (Real.log ((![a, b, c, d, e] : Fin 5 → ℝ) 1) /
            Real.log (∏ j : Fin 5, (![a, b, c, d, e] : Fin 5 → ℝ) j))
          (Real.log ((![a, b, c, d, e] : Fin 5 → ℝ) 2) /
            Real.log (∏ j : Fin 5, (![a, b, c, d, e] : Fin 5 → ℝ) j)) := by
        rw [hprodm]
        simpa using hdecov
      refine ⟨hm_eq, ?_⟩
      rw [hReg']
      exact ⟨hgt2, hlogYlt, hlogle, h4, h5, h6, h7, h8, h9, h10, h11⟩
    have hC2 : Reg ![a, b, c, d, e] →
        a * b * c * d * e ∈ R ∧
        (a ∈ A1 (a * b * c * d * e) ∧ b ∈ A2 (a * b * c * d * e) a ∧
          c ∈ A3 (a * b * c * d * e) a b ∧
          (d, e) ∈ Qp (a * b * c * d * e) a b c) := by
      intro hReg0
      have hstd := (hReg' ![a, b, c, d, e]).mp hReg0
      obtain ⟨hgt2, hlogYlt, hlogle, h4, h5, h6, h7, h8, h9, h10, h11⟩ := hstd
      have h2a : (2 : ℝ) < (a : ℝ) := by simpa using hgt2 0
      have h2b : (2 : ℝ) < (b : ℝ) := by simpa using hgt2 1
      have h2c : (2 : ℝ) < (c : ℝ) := by simpa using hgt2 2
      have h2d : (2 : ℝ) < (d : ℝ) := by simpa using hgt2 3
      have h2e : (2 : ℝ) < (e : ℝ) := by simpa using hgt2 4
      let P : ℕ := a * b * c * d * e
      have hPpos : 0 < P := by
        dsimp only [P]
        exact Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos hapos hbpos) hcpos) hdpos) hepos
      have hP0R : (0 : ℝ) < (P : ℝ) := by exact_mod_cast hPpos
      have hPprod : ∏ j : Fin 5, (![a, b, c, d, e] : Fin 5 → ℝ) j = (P : ℝ) := by
        rw [Fin.prod_univ_five]
        simp
        dsimp only [P]
        push_cast
        ring
      have h4' : c1 * Real.log (P : ℝ) ≤ Real.log (c : ℝ) := by simpa [hPprod] using h4
      have h5' : Real.log (c : ℝ) < Real.log (b : ℝ) := by simpa using h5
      have h6' : Real.log (b : ℝ) < Real.log (a : ℝ) := by simpa using h6
      have h7' : Real.log (a : ℝ) < c4 * Real.log (P : ℝ) := by simpa [hPprod] using h7
      have h8' : Real.log (c : ℝ) < Real.log (d : ℝ) := by simpa using h8
      have h9' : Real.log (d : ℝ) < Real.log (e : ℝ) := by simpa using h9
      have h11' : ¬ upperPrimeCovered ε (Real.log (a : ℝ) / Real.log (P : ℝ))
          (Real.log (b : ℝ) / Real.log (P : ℝ)) (Real.log (c : ℝ) / Real.log (P : ℝ)) := by
        simpa [hPprod] using h11
      have hcbR : (c : ℝ) < (b : ℝ) :=
        (Real.log_lt_log_iff (by linarith [h2c]) (by linarith [h2b])).mp h5'
      have hbaR : (b : ℝ) < (a : ℝ) :=
        (Real.log_lt_log_iff (by linarith [h2b]) (by linarith [h2a])).mp h6'
      have hcdR : (c : ℝ) < (d : ℝ) :=
        (Real.log_lt_log_iff (by linarith [h2c]) (by linarith [h2d])).mp h8'
      have hdeR : (d : ℝ) < (e : ℝ) :=
        (Real.log_lt_log_iff (by linarith [h2d]) (by linarith [h2e])).mp h9'
      have hPle : (P : ℝ) ≤ t := by
        have h := hlogle
        rw [hPprod] at h
        exact (Real.log_le_log_iff hP0R ht2pos).mp h
      have hYltP : Y < (P : ℝ) := by
        have h := hlogYlt
        rw [hPprod] at h
        exact (Real.log_lt_log_iff hY0 hP0R).mp h
      have hPmemR : P ∈ R := by
        dsimp only [R, rightInterval]
        rw [Finset.mem_filter, Finset.mem_Ioc]
        refine ⟨⟨?_, ?_⟩, hPle⟩
        · exact (Nat.floor_lt hY0.le).mpr hYltP
        · exact (Nat.le_floor_iff (by linarith)).mpr (le_trans hPle ht2)
      have hPdiva : P / a = b * c * d * e := by
        have hPeq : P = a * (b * c * d * e) := by dsimp only [P]; ring
        rw [hPeq, Nat.mul_div_right _ hapos]
      have hPdivb : P / a / b = c * d * e := by
        rw [hPdiva]
        have h1 : b * c * d * e = b * (c * d * e) := by ring
        rw [h1, Nat.mul_div_right _ hbpos]
      have hPdivc : P / a / b / c = d * e := by
        rw [hPdivb]
        have h1 : c * d * e = c * (d * e) := by ring
        rw [h1, Nat.mul_div_right _ hcpos]
      have haA1 : a ∈ A1 P := by
        dsimp only [A1]
        rw [Finset.mem_filter]
        refine ⟨Nat.mem_primeFactors.mpr ⟨hap, ?_, hPpos.ne'⟩, ?_, ?_⟩
        · exact ⟨b * c * d * e, by dsimp only [P]; ring⟩
        · have hlog : Real.log ((P : ℝ) ^ c1) ≤ Real.log (a : ℝ) := by
            rw [Real.log_rpow hP0R]
            linarith [h4', h5', h6']
          exact (Real.log_le_log_iff (Real.rpow_pos_of_pos hP0R _)
            (by linarith [h2a])).mp hlog
        · have hlog : Real.log (a : ℝ) < Real.log ((P : ℝ) ^ c4) := by
            rw [Real.log_rpow hP0R]
            linarith [h7']
          exact (Real.log_lt_log_iff (by linarith [h2a])
            (Real.rpow_pos_of_pos hP0R _)).mp hlog
      have hbA2 : b ∈ A2 P a := by
        dsimp only [A2]
        rw [Finset.mem_filter]
        refine ⟨?_, ?_, hbaR⟩
        · rw [hPdiva]
          exact Nat.mem_primeFactors.mpr ⟨hbp, ⟨c * d * e, by ring⟩,
            (by positivity)⟩
        · have hlog : Real.log ((P : ℝ) ^ c1) ≤ Real.log (b : ℝ) := by
            rw [Real.log_rpow hP0R]
            linarith [h4', h5']
          exact (Real.log_le_log_iff (Real.rpow_pos_of_pos hP0R _)
            (by linarith [h2b])).mp hlog
      have hcA3 : c ∈ A3 P a b := by
        dsimp only [A3]
        rw [Finset.mem_filter]
        refine ⟨?_, ?_, hcbR⟩
        · rw [hPdivb]
          exact Nat.mem_primeFactors.mpr ⟨hcp, ⟨d * e, by ring⟩,
            (by positivity)⟩
        · have hlog : Real.log ((P : ℝ) ^ c1) ≤ Real.log (c : ℝ) := by
            rw [Real.log_rpow hP0R]
            linarith [h4']
          exact (Real.log_le_log_iff (Real.rpow_pos_of_pos hP0R _)
            (by linarith [h2c])).mp hlog
      have hda : d ≠ a := by
        intro h
        have hw3 : (![a, b, c, d, e] : Fin 5 → ℝ) 3 = (d : ℝ) := by simp
        have hw0 : (![a, b, c, d, e] : Fin 5 → ℝ) 0 = (a : ℝ) := by simp
        refine h10 3 0 (by decide) ?_
        rw [hw3, hw0, h]
      have hdb : d ≠ b := by
        intro h
        have hw3 : (![a, b, c, d, e] : Fin 5 → ℝ) 3 = (d : ℝ) := by simp
        have hw1 : (![a, b, c, d, e] : Fin 5 → ℝ) 1 = (b : ℝ) := by simp
        refine h10 3 1 (by decide) ?_
        rw [hw3, hw1, h]
      have hea : e ≠ a := by
        intro h
        have hw4 : (![a, b, c, d, e] : Fin 5 → ℝ) 4 = (e : ℝ) := by simp
        have hw0 : (![a, b, c, d, e] : Fin 5 → ℝ) 0 = (a : ℝ) := by simp
        refine h10 4 0 (by decide) ?_
        rw [hw4, hw0, h]
      have heb : e ≠ b := by
        intro h
        have hw4 : (![a, b, c, d, e] : Fin 5 → ℝ) 4 = (e : ℝ) := by simp
        have hw1 : (![a, b, c, d, e] : Fin 5 → ℝ) 1 = (b : ℝ) := by simp
        refine h10 4 1 (by decide) ?_
        rw [hw4, hw1, h]
      have hbaN : b < a := by exact_mod_cast hbaR
      have hcbN : c < b := by exact_mod_cast hcbR
      have hcdN : c < d := by exact_mod_cast hcdR
      have hdeN : d < e := by exact_mod_cast hdeR
      have hab : a ≠ b := ne_of_gt hbaN
      have hac : a ≠ c := (ne_of_lt (lt_trans hcbN hbaN)).symm
      have hbc : b ≠ c := (ne_of_lt hcbN).symm
      have hcd' : c ≠ d := ne_of_lt hcdN
      have hce : c ≠ e := ne_of_lt (lt_trans hcdN hdeN)
      have hde'' : d ≠ e := ne_of_lt hdeN
      have had : a ≠ d := fun h => hda h.symm
      have hae : a ≠ e := fun h => hea h.symm
      have hbd : b ≠ d := fun h => hdb h.symm
      have hbe : b ≠ e := fun h => heb h.symm
      have hdeQp : (d, e) ∈ Qp P a b c := by
        dsimp only [Qp]
        rw [Finset.mem_filter, Finset.mem_product]
        refine ⟨⟨hd, he⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · exact_mod_cast hdeR
        · exact_mod_cast hcdR
        · rw [hPdivc]
        · exact hda
        · exact hdb
        · exact hea
        · exact heb
        · exact h11'
        · intro p hp hp2
          exfalso
          have hpp : p.Prime := (Nat.mem_primeFactors.mp hp).1
          exact lref_sq_not_dvd_prod_five_r6v2 hpp hap hbp hcp hdp hep
            hab hac had hae hbc hbd hbe hcd' hce hde'' hp2
      exact ⟨hPmemR, haA1, hbA2, hcA3, hdeQp⟩
    have hiff : ∀ m ∈ R,
        (a ∈ A1 m ∧ b ∈ A2 m a ∧ c ∈ A3 m a b ∧ (d, e) ∈ Qp m a b c) ↔
          m = a * b * c * d * e ∧ Reg ![a, b, c, d, e] := by
      intro m hm
      constructor
      · exact hC1 m hm
      · intro h
        have hP := hC2 h.2
        rw [h.1]
        exact hP.2
    by_cases hReg : Reg ![a, b, c, d, e]
    · rw [if_pos hReg]
      have hP := hC2 hReg
      have hPmem : a * b * c * d * e ∈ R := hP.1
      have hsum_eq : ∑ m ∈ R, H m a b c d e =
          ∑ m ∈ R, (if m = a * b * c * d * e then (1 : ℝ) else 0) := by
        apply Finset.sum_congr rfl; intro m hm
        dsimp only [H]
        have hi := hiff m hm
        by_cases hmP : m = a * b * c * d * e
        · rw [if_pos (hi.mpr ⟨hmP, hReg⟩), if_pos hmP]
        · rw [if_neg (by intro hc; exact hmP (hi.mp hc).1), if_neg hmP]
      rw [hsum_eq, ← Finset.sum_filter]
      have hset : R.filter (fun m => m = a * b * c * d * e) = {a * b * c * d * e} := by
        ext m
        simp only [Finset.mem_filter, Finset.mem_singleton]
        constructor
        · intro h; exact h.2
        · intro h; exact ⟨by rw [h]; exact hPmem, h⟩
      rw [hset]; simp
    · rw [if_neg hReg]
      apply Finset.sum_eq_zero
      intro m hm
      dsimp only [H]
      rw [if_neg]
      intro hc
      exact hReg ((hiff m hm).mp hc).2
  have hstep5 : ∑ a ∈ Pr, ∑ b ∈ Pr, ∑ c ∈ Pr, ∑ d ∈ Pr, ∑ e ∈ Pr, ∑ m ∈ R, H m a b c d e
      = ∑ a ∈ Pr, ∑ b ∈ Pr, ∑ c ∈ Pr, ∑ d ∈ Pr, ∑ e ∈ Pr,
          (if Reg ![a, b, c, d, e] then (1 : ℝ) else 0) := by
    apply Finset.sum_congr rfl; intro a ha
    apply Finset.sum_congr rfl; intro b hb
    apply Finset.sum_congr rfl; intro c hc
    apply Finset.sum_congr rfl; intro d hd
    apply Finset.sum_congr rfl; intro e he
    exact hFiber a b c d e ha hb hc hd he
  have hstep6 : ∑ a ∈ Pr, ∑ b ∈ Pr, ∑ c ∈ Pr, ∑ d ∈ Pr, ∑ e ∈ Pr,
        (if Reg ![a, b, c, d, e] then (1 : ℝ) else 0)
      = ∑ p4 ∈ Pr, ∑ p3 ∈ Pr, ∑ p2 ∈ Pr, ∑ p1 ∈ Pr, ∑ p0 ∈ Pr,
          if Reg ![p0, p1, p2, p3, p4] then (1 : ℝ) else 0 := by
    exact lref_reverse5_r6v2 Pr (fun a b c d e =>
      if Reg ![a, b, c, d, e] then (1 : ℝ) else 0)
  exact hstep1.trans (hstep2.trans (hstep3.trans (hstep4a.trans (hstep4b.trans
    (hstep5.trans hstep6)))))

