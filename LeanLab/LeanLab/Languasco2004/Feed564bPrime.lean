/-
Jia 1996 Lemma 27, pages 280 to 282, with Lemma 11 on pages 231 to 233,
Lemma 18 display 32 on page 253 and its page 260 exceptional set argument.
Source https://doi.org/10.4064/aa-77-3-207-287.
AI wrote the Lean code. Goldbach is open.
Split of Decomp564b.prime_to_rough11 into cited LEAF steps, burst-20261122.
The parent statement is proved below from the leaves, CONDITIONAL ON the open leaves.
-/
import LeanLab.Languasco2004.Model564

namespace LeanLab.Languasco2004.Feed564bPrime
open Finset Real Decomp279a Decomp316c Model564
noncomputable section
attribute [local instance] Classical.propDecidable

/-- Jia page 280: the prime sum S of A_pq and q over a finite family of source regions,
indexed by the same unclipped finite set of prime pairs as the arithmetic B model roughModel. -/
def pairModel (labels : Finset ℕ) (N Y : ℝ) (n : ℕ) : ℝ :=
  ∑ p ∈ range (⌊2 * Y⌋₊ + 1), ∑ q ∈ range (⌊2 * Y⌋₊ + 1),
    if p.Prime ∧ q.Prime ∧ regionIndex Y p q ∈ labels then (sifted N Y n (p * q) q : ℝ) else 0

/-- Page 280: disjoint source region families have additive prime sums. -/
theorem pairModel_union (s t : Finset ℕ) (h : Disjoint s t) (N Y : ℝ) (n : ℕ) :
    pairModel (s ∪ t) N Y n = pairModel s N Y n + pairModel t N Y n := by
  unfold pairModel
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro p hp
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro q hq
  have hn : ¬ (regionIndex Y p q ∈ s ∧ regionIndex Y p q ∈ t) :=
    fun hh => (disjoint_left.mp h) hh.1 hh.2
  by_cases hs : regionIndex Y p q ∈ s <;>
    by_cases ht : regionIndex Y p q ∈ t <;>
    by_cases hp' : p.Prime <;> by_cases hq' : q.Prime <;> simp_all

/-- Page 280: the transfer for a union of two disjoint region families follows from the
transfers for each family, splitting the reserve delta in two halves. -/
theorem transfer_union (s t : Finset ℕ) (hst : Disjoint s t)
    (hs : ∀ δ : ℝ, 0 < δ →
      ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε B : ℝ, 0 < ε → ε < ε₀ → 0 < B →
      ∃ C N₀ : ℝ, ∀ N : ℝ, N₀ ≤ N →
        (((window N ε).filter (fun n =>
          pairModel s N (localization N ε) n + δ * scale N (localization N ε) n <
            singular n / Real.log N * roughModel s (localization N ε))).card : ℝ) ≤
        C * windowLength N ε / Real.log N ^ B)
    (ht : ∀ δ : ℝ, 0 < δ →
      ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε B : ℝ, 0 < ε → ε < ε₀ → 0 < B →
      ∃ C N₀ : ℝ, ∀ N : ℝ, N₀ ≤ N →
        (((window N ε).filter (fun n =>
          pairModel t N (localization N ε) n + δ * scale N (localization N ε) n <
            singular n / Real.log N * roughModel t (localization N ε))).card : ℝ) ≤
        C * windowLength N ε / Real.log N ^ B) :
    ∀ δ : ℝ, 0 < δ →
      ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε B : ℝ, 0 < ε → ε < ε₀ → 0 < B →
      ∃ C N₀ : ℝ, ∀ N : ℝ, N₀ ≤ N →
        (((window N ε).filter (fun n =>
          pairModel (s ∪ t) N (localization N ε) n + δ * scale N (localization N ε) n <
            singular n / Real.log N * roughModel (s ∪ t) (localization N ε))).card : ℝ) ≤
        C * windowLength N ε / Real.log N ^ B := by
  intro δ hδ
  obtain ⟨e1, he1, h1⟩ := hs (δ / 2) (by linarith)
  obtain ⟨e2, he2, h2⟩ := ht (δ / 2) (by linarith)
  refine ⟨min e1 e2, lt_min he1 he2, ?_⟩
  intro ε B hε he hB
  obtain ⟨C1, N1, hC1⟩ := h1 ε B hε (he.trans_le (min_le_left _ _)) hB
  obtain ⟨C2, N2, hC2⟩ := h2 ε B hε (he.trans_le (min_le_right _ _)) hB
  refine ⟨C1 + C2, max N1 N2, ?_⟩
  intro N hN
  set Y := localization N ε
  have hsub : (window N ε).filter (fun n =>
      pairModel (s ∪ t) N Y n + δ * scale N Y n <
        singular n / Real.log N * roughModel (s ∪ t) Y) ⊆
      (window N ε).filter (fun n => pairModel s N Y n + δ / 2 * scale N Y n <
        singular n / Real.log N * roughModel s Y) ∪
      (window N ε).filter (fun n => pairModel t N Y n + δ / 2 * scale N Y n <
        singular n / Real.log N * roughModel t Y) := by
    intro n hn
    obtain ⟨hw, hlt⟩ := mem_filter.mp hn
    rw [pairModel_union s t hst, roughModel_union s t hst] at hlt
    rw [mem_union, mem_filter, mem_filter]
    by_contra hc
    push_neg at hc
    have a := hc.1 hw
    have b := hc.2 hw
    nlinarith
  have hc : (((window N ε).filter (fun n =>
      pairModel (s ∪ t) N Y n + δ * scale N Y n <
        singular n / Real.log N * roughModel (s ∪ t) Y)).card : ℝ) ≤
      (((window N ε).filter (fun n => pairModel s N Y n + δ / 2 * scale N Y n <
        singular n / Real.log N * roughModel s Y)).card : ℝ) +
      (((window N ε).filter (fun n => pairModel t N Y n + δ / 2 * scale N Y n <
        singular n / Real.log N * roughModel t Y)).card : ℝ) := by
    exact_mod_cast (card_le_card hsub).trans (card_union_le _ _)
  have := add_le_add (hC1 N ((le_max_left _ _).trans hN)) (hC2 N ((le_max_right _ _).trans hN))
  calc _ ≤ _ := hc
    _ ≤ _ := this
    _ = _ := by ring

/-- Page 280: generic assembly over a nonempty finite family of source regions.
The transfer for the family follows from the transfer for each single region. -/
theorem transfer_of_regions (labels : Finset ℕ) (hne : labels.Nonempty)
    (hreg : ∀ i ∈ labels, ∀ δ : ℝ, 0 < δ →
      ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε B : ℝ, 0 < ε → ε < ε₀ → 0 < B →
      ∃ C N₀ : ℝ, ∀ N : ℝ, N₀ ≤ N →
        (((window N ε).filter (fun n =>
          pairModel {i} N (localization N ε) n + δ * scale N (localization N ε) n <
            singular n / Real.log N * roughModel {i} (localization N ε))).card : ℝ) ≤
        C * windowLength N ε / Real.log N ^ B) :
    ∀ δ : ℝ, 0 < δ →
      ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε B : ℝ, 0 < ε → ε < ε₀ → 0 < B →
      ∃ C N₀ : ℝ, ∀ N : ℝ, N₀ ≤ N →
        (((window N ε).filter (fun n =>
          pairModel labels N (localization N ε) n + δ * scale N (localization N ε) n <
            singular n / Real.log N * roughModel labels (localization N ε))).card : ℝ) ≤
        C * windowLength N ε / Real.log N ^ B := by
  induction hne using Finset.Nonempty.cons_induction with
  | singleton a => exact hreg a (mem_singleton_self a)
  | cons a s ha hs ih =>
    have hd : Disjoint {a} s := disjoint_singleton_left.mpr ha
    have he : s.cons a ha = {a} ∪ s := by rw [cons_eq_insert, insert_eq]
    rw [he]
    exact transfer_union {a} s hd (hreg a (by simp))
      (ih fun i hi => hreg i (by simp [hi]))

/-- Page 280: the prime model exceeds the unclipped prime sum once the clipping holds. -/
theorem prime_transfer_of_pair (labels : Finset ℕ)
    (hclip : ∃ ε₁ : ℝ, 0 < ε₁ ∧ ∀ ε : ℝ, 0 < ε → ε < ε₁ → ∃ N₀ : ℝ, ∀ N : ℝ, N₀ ≤ N →
      ∀ n ∈ window N ε,
        pairModel labels N (localization N ε) n ≤ primeModel labels N (localization N ε) n)
    (hpair : ∀ δ : ℝ, 0 < δ →
      ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε B : ℝ, 0 < ε → ε < ε₀ → 0 < B →
      ∃ C N₀ : ℝ, ∀ N : ℝ, N₀ ≤ N →
        (((window N ε).filter (fun n =>
          pairModel labels N (localization N ε) n + δ * scale N (localization N ε) n <
            singular n / Real.log N * roughModel labels (localization N ε))).card : ℝ) ≤
        C * windowLength N ε / Real.log N ^ B)
    (δ : ℝ) (hδ : 0 < δ) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε B : ℝ, 0 < ε → ε < ε₀ → 0 < B →
    ∃ C N₀ : ℝ, ∀ N : ℝ, N₀ ≤ N →
      (((window N ε).filter (fun n =>
        primeModel labels N (localization N ε) n + δ * scale N (localization N ε) n <
          singular n / Real.log N * roughModel labels (localization N ε))).card : ℝ) ≤
      C * windowLength N ε / Real.log N ^ B := by
  obtain ⟨e1, he1, h1⟩ := hclip
  obtain ⟨e2, he2, h2⟩ := hpair δ hδ
  refine ⟨min e1 e2, lt_min he1 he2, ?_⟩
  intro ε B hε he hB
  obtain ⟨M, hM⟩ := h1 ε hε (he.trans_le (min_le_left _ _))
  obtain ⟨C, N2, hC⟩ := h2 ε B hε (he.trans_le (min_le_right _ _)) hB
  refine ⟨C, max M N2, ?_⟩
  intro N hN
  have hsub : (window N ε).filter (fun n =>
      primeModel labels N (localization N ε) n + δ * scale N (localization N ε) n <
        singular n / Real.log N * roughModel labels (localization N ε)) ⊆
      (window N ε).filter (fun n =>
        pairModel labels N (localization N ε) n + δ * scale N (localization N ε) n <
          singular n / Real.log N * roughModel labels (localization N ε)) := by
    intro n hn
    obtain ⟨hw, hlt⟩ := mem_filter.mp hn
    exact mem_filter.mpr ⟨hw, by linarith [hM N ((le_max_left _ _).trans hN) n hw]⟩
  have hc : (((window N ε).filter (fun n =>
      primeModel labels N (localization N ε) n + δ * scale N (localization N ε) n <
        singular n / Real.log N * roughModel labels (localization N ε))).card : ℝ) ≤
      (((window N ε).filter (fun n =>
        pairModel labels N (localization N ε) n + δ * scale N (localization N ε) n <
          singular n / Real.log N * roughModel labels (localization N ε))).card : ℝ) := by
    exact_mod_cast card_le_card hsub
  exact hc.trans (hC N ((le_max_right _ _).trans hN))

/-- Pages 208 and 283: sufficiently large window integers exceed twice the localized
model length, and the localized length exceeds every fixed threshold. -/
theorem localization_pair_domain (ε T : ℝ) (hε : 0 < ε) (he : ε < 1 / 100) :
    ∃ N₀ : ℝ, ∀ N : ℝ, N₀ ≤ N →
      1 ≤ N ∧ 1 ≤ localization N ε ∧ T ≤ localization N ε ∧
        ∀ n ∈ window N ε, 2 * localization N ε ≤ (n : ℝ) := by
  have hp : 0 < 7 / 12 + ε := by linarith
  have hq : 0 < 1 - (7 / 12 + ε) := by linarith
  obtain ⟨N1, h1⟩ := Filter.eventually_atTop.mp
    ((Real.tendsto_rpow_atTop hp).eventually (Filter.eventually_ge_atTop T))
  obtain ⟨N2, h2⟩ := Filter.eventually_atTop.mp
    ((Real.tendsto_rpow_atTop hq).eventually (Filter.eventually_ge_atTop (2 : ℝ)))
  refine ⟨max 2 (max N1 N2), ?_⟩
  intro N hN
  have hN2 : 2 ≤ N := (le_max_left _ _).trans hN
  have hN1 : 1 ≤ N := by linarith
  have hY : 1 ≤ localization N ε := Real.one_le_rpow hN1 hp.le
  refine ⟨hN1, hY, h1 N ((le_max_left _ _).trans ((le_max_right _ _).trans hN)), ?_⟩
  have hcap := mul_le_mul_of_nonneg_right
    (h2 N ((le_max_right _ _).trans ((le_max_right _ _).trans hN)))
    (Real.rpow_nonneg (by linarith : 0 ≤ N) (7 / 12 + ε))
  have hid : N ^ (1 - (7 / 12 + ε)) * N ^ (7 / 12 + ε) = N := by
    rw [← Real.rpow_add (by linarith : 0 < N)]
    have heq : (1 - (7 / 12 + ε)) + (7 / 12 + ε) = 1 := by ring
    rw [heq, Real.rpow_one]
  rw [hid] at hcap
  intro n hn
  have hnN : N < (n : ℝ) := Nat.lt_of_floor_lt (mem_Ioc.mp (mem_filter.mp hn).1).1
  exact hcap.trans hnN.le

/-- For a prime pair assigned to one of the labels11 regions, the region inequalities
force the primeModel clipping bounds. -/
theorem clip_bounds_of_labels11 {Y : ℝ} (hY : 1 < Y) {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (h : regionIndex Y p q ∈ labels11) :
    Y ^ (16 / 135 : ℝ) < (p : ℝ) ∧ (p : ℝ) ≤ Real.sqrt (2 * Y) ∧
    Y ^ (16 / 135 : ℝ) < (q : ℝ) ∧ (q : ℝ) < min (p : ℝ) (Real.sqrt (2 * Y / (p : ℝ))) := by
  have hp0 : 0 < p := hp.pos
  have hq0 : 0 < q := hq.pos
  have clip (i : Fin 69) (hi : regionIndex Y p q = i.val + 1) :
      Y ^ (16 / 135 : ℝ) < (p : ℝ) ∧ (p : ℝ) ≤ Real.sqrt (2 * Y) ∧
      Y ^ (16 / 135 : ℝ) < (q : ℝ) ∧
        (q : ℝ) < min (p : ℝ) (Real.sqrt (2 * Y / (p : ℝ))) := by
    apply Geometry316.power_recovery_containment i Y p q hY
      (by exact_mod_cast hp0) (by exact_mod_cast hq0)
    exact (GroupSplit548.regionIndex_eq_iff i Y p q hY hp0 hq0).mp hi
  simp only [labels11, mem_insert, mem_singleton] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact clip ⟨32, by norm_num⟩ rfl
  · exact clip ⟨35, by norm_num⟩ rfl
  · exact clip ⟨37, by norm_num⟩ rfl
  · exact clip ⟨39, by norm_num⟩ rfl
  · exact clip ⟨41, by norm_num⟩ rfl
  · exact clip ⟨45, by norm_num⟩ rfl
  · exact clip ⟨48, by norm_num⟩ rfl

/-- LEAF: Jia page 280 clipping, for n in the basic interval every prime pair of regions 33,
36, 38, 40, 42, 46 and 49 satisfies Y^(16/135) < q < min p (sqrt (2Y/p)) and p ≤ sqrt (2Y),
so the unclipped prime sum is a subsum of the clipped prime model. MEDIUM -/
theorem pairModel11_le_primeModel :
    ∃ ε₁ : ℝ, 0 < ε₁ ∧ ∀ ε : ℝ, 0 < ε → ε < ε₁ → ∃ N₀ : ℝ, ∀ N : ℝ, N₀ ≤ N →
      ∀ n ∈ window N ε,
        pairModel labels11 N (localization N ε) n ≤ primeModel labels11 N (localization N ε) n := by
  refine ⟨1 / 100, by norm_num, ?_⟩
  intro ε hε hε1
  obtain ⟨N₀, hN₀⟩ := localization_pair_domain ε 2 hε hε1
  refine ⟨N₀, ?_⟩
  intro N hN n hn
  obtain ⟨hN1, hY1, hY2, hcap⟩ := hN₀ N hN
  have hY : 1 < localization N ε := by linarith
  have hcapn : ⌊2 * localization N ε⌋₊ ≤ n := by
    have hf : (⌊2 * localization N ε⌋₊ : ℝ) ≤ 2 * localization N ε :=
      Nat.floor_le (by positivity)
    exact_mod_cast hf.trans (hcap n hn)
  have hpair : pairModel labels11 N (localization N ε) n =
      ∑ p ∈ (range (⌊2 * localization N ε⌋₊ + 1)).filter (fun p : ℕ => p.Prime ∧
        (localization N ε) ^ (16 / 135 : ℝ) < (p : ℝ) ∧
        (p : ℝ) ≤ Real.sqrt (2 * localization N ε)),
      ∑ q ∈ (range (⌊2 * localization N ε⌋₊ + 1)).filter (fun q : ℕ => q.Prime ∧
        (localization N ε) ^ (16 / 135 : ℝ) < (q : ℝ) ∧
        (q : ℝ) < min (p : ℝ) (Real.sqrt (2 * localization N ε / (p : ℝ)))),
      if regionIndex (localization N ε) p q ∈ labels11
        then (sifted N (localization N ε) n (p * q) q : ℝ) else 0 := by
    unfold pairModel
    simp only [Finset.sum_filter]
    apply sum_congr rfl
    intro p hp
    by_cases hpp : p.Prime ∧ (localization N ε) ^ (16 / 135 : ℝ) < (p : ℝ) ∧
        (p : ℝ) ≤ Real.sqrt (2 * localization N ε)
    · simp only [hpp, if_true]
      apply sum_congr rfl
      intro q hq
      by_cases h : p.Prime ∧ q.Prime ∧ regionIndex (localization N ε) p q ∈ labels11
      · have hc := clip_bounds_of_labels11 hY h.1 h.2.1 h.2.2
        have hqq : q.Prime ∧ (localization N ε) ^ (16 / 135 : ℝ) < (q : ℝ) ∧
            (q : ℝ) < min (p : ℝ) (Real.sqrt (2 * localization N ε / (p : ℝ))) :=
          ⟨h.2.1, hc.2.2.1, hc.2.2.2⟩
        rw [if_pos h, if_pos hqq, if_pos h.2.2]
      · by_cases hqq : q.Prime ∧ (localization N ε) ^ (16 / 135 : ℝ) < (q : ℝ) ∧
          (q : ℝ) < min (p : ℝ) (Real.sqrt (2 * localization N ε / (p : ℝ)))
        · have hr : ¬ regionIndex (localization N ε) p q ∈ labels11 :=
            fun hr => h ⟨hpp.1, hqq.1, hr⟩
          rw [if_neg h, if_pos hqq, if_neg hr]
        · rw [if_neg h, if_neg hqq]
    · simp only [hpp, if_false]
      apply sum_eq_zero
      intro q hq
      by_cases h : p.Prime ∧ q.Prime ∧ regionIndex (localization N ε) p q ∈ labels11
      · exfalso
        apply hpp
        have hc := clip_bounds_of_labels11 hY h.1 h.2.1 h.2.2
        exact ⟨h.1, hc.1, hc.2.1⟩
      · rw [if_neg h]
  rw [hpair]
  unfold primeModel
  calc
    _ ≤ ∑ p ∈ (range (⌊2 * localization N ε⌋₊ + 1)).filter (fun p : ℕ => p.Prime ∧
          (localization N ε) ^ (16 / 135 : ℝ) < (p : ℝ) ∧
          (p : ℝ) ≤ Real.sqrt (2 * localization N ε)),
        ∑ q ∈ (range (n + 1)).filter (fun q : ℕ => q.Prime ∧
          (localization N ε) ^ (16 / 135 : ℝ) < (q : ℝ) ∧
          (q : ℝ) < min (p : ℝ) (Real.sqrt (2 * localization N ε / (p : ℝ)))),
        if regionIndex (localization N ε) p q ∈ labels11
          then (sifted N (localization N ε) n (p * q) q : ℝ) else 0 := by
      apply sum_le_sum
      intro p hp
      apply sum_le_sum_of_subset_of_nonneg
      · intro q hq
        obtain ⟨hqR, hqQ⟩ := mem_filter.mp hq
        apply mem_filter.mpr ⟨?_, hqQ⟩
        exact mem_range.mpr (Nat.lt_succ_of_le
          ((Nat.le_of_lt_succ (mem_range.mp hqR)).trans hcapn))
      · intro q hq hqnot
        split_ifs <;> positivity
    _ ≤ ∑ p ∈ (range (n + 1)).filter (fun p : ℕ => p.Prime ∧
          (localization N ε) ^ (16 / 135 : ℝ) < (p : ℝ) ∧
          (p : ℝ) ≤ Real.sqrt (2 * localization N ε)),
        ∑ q ∈ (range (n + 1)).filter (fun q : ℕ => q.Prime ∧
          (localization N ε) ^ (16 / 135 : ℝ) < (q : ℝ) ∧
          (q : ℝ) < min (p : ℝ) (Real.sqrt (2 * localization N ε / (p : ℝ)))),
        if regionIndex (localization N ε) p q ∈ labels11
          then (sifted N (localization N ε) n (p * q) q : ℝ) else 0 := by
      apply sum_le_sum_of_subset_of_nonneg
      · intro p hp
        obtain ⟨hpR, hpP⟩ := mem_filter.mp hp
        apply mem_filter.mpr ⟨?_, hpP⟩
        exact mem_range.mpr (Nat.lt_succ_of_le
          ((Nat.le_of_lt_succ (mem_range.mp hpR)).trans hcapn))
      · intro p hp hpnot
        apply sum_nonneg
        intro q hq
        split_ifs <;> positivity

/-- LEAF: Jia Lemma 11 pages 231 to 233 with Lemma 18 display 32 on page 253 and the page 260
exceptional set argument, applied to one source region D_i, i in 33, 36, 38, 40, 42, 46, 49:
outside an exceptional set the prime sum S of A_pq and q over D_i is at least the singular
factor over log N times the arithmetic B model of D_i, minus delta times the main term. HARD -/
theorem region_transfer11 (i : ℕ) (hi : i ∈ labels11) (δ : ℝ) (hδ : 0 < δ) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε B : ℝ, 0 < ε → ε < ε₀ → 0 < B →
    ∃ C N₀ : ℝ, ∀ N : ℝ, N₀ ≤ N →
      (((window N ε).filter (fun n =>
        pairModel {i} N (localization N ε) n + δ * scale N (localization N ε) n <
          singular n / Real.log N * roughModel {i} (localization N ε))).card : ℝ) ≤
      C * windowLength N ε / Real.log N ^ B := by sorry

/-- Jia Lemma 27 pages 280 and 281: Decomp564b.prime_to_rough11 from the leaves.
CONDITIONAL ON pairModel11_le_primeModel and region_transfer11. Same type as the parent. -/
theorem prime_to_rough11_from_leaves (δ : ℝ) (hδ : 0 < δ) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε B : ℝ, 0 < ε → ε < ε₀ → 0 < B →
    ∃ C N₀ : ℝ, ∀ N : ℝ, N₀ ≤ N →
      (((window N ε).filter (fun n =>
        primeModel labels11 N (localization N ε) n + δ * scale N (localization N ε) n <
          singular n / Real.log N * roughModel labels11 (localization N ε))).card : ℝ) ≤
      C * windowLength N ε / Real.log N ^ B :=
  prime_transfer_of_pair labels11 pairModel11_le_primeModel
    (transfer_of_regions labels11 ⟨33, by simp [labels11]⟩ region_transfer11) δ hδ

#print axioms pairModel_union
#print axioms transfer_union
#print axioms transfer_of_regions
#print axioms prime_transfer_of_pair
#print axioms pairModel11_le_primeModel
#print axioms region_transfer11
#print axioms prime_to_rough11_from_leaves
end
end LeanLab.Languasco2004.Feed564bPrime
