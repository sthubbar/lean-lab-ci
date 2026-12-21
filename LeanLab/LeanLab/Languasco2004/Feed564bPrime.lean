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

/-- Pages 267 to 269: from the two source inequalities of a region row, with the six
exponent comparisons that hold for the rows of labels11, the region point satisfies the
full recovery clipping. Elementary rpow monotonicity. The middle comparison is allowed
to be an equality: rows 40 and 42 sit exactly on the clip constant 16/135, and the
strict lower bound for q comes from the source inequality q > p^c Y^d itself. -/
private theorem clip_of_exponents (Y p q a b c d e f : ℝ)
    (hY : 1 ≤ Y) (hp : 2 ≤ p) (hq : 2 ≤ q)
    (ha : 16 / 135 < a) (hbc : 16 / 135 ≤ b * c + d) (hc : c ≤ 0) (hb : b < 1 / 2)
    (hf : f ≤ a * (1 - e)) (he : e < 1) (he2 : 1 + 2 * e ≤ 0)
    (ht : a * (1 + 2 * e) + 2 * f ≤ 1)
    (hp1 : Y ^ a < p) (hp2 : p ≤ Y ^ b) (hq1 : p ^ c * Y ^ d < q)
    (hq2 : q < p ^ e * Y ^ f) :
    Y ^ (16 / 135 : ℝ) < p ∧ p ≤ Real.sqrt (2 * Y) ∧ Y ^ (16 / 135 : ℝ) < q ∧
      q < min p (Real.sqrt (2 * Y / p)) := by
  have hY0 : 0 < Y := lt_of_lt_of_le zero_lt_one hY
  have hp0 : 0 < p := by linarith
  have hq0 : 0 < q := by linarith
  have hYa : 0 < Y ^ a := Real.rpow_pos_of_pos hY0 a
  refine ⟨?_, ?_, ?_, ?_⟩
  · calc Y ^ (16 / 135 : ℝ) ≤ Y ^ a := Real.rpow_le_rpow_of_exponent_le hY ha.le
      _ < p := hp1
  · have h1 : Y ^ b ≤ Y ^ (1 / 2 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hY (by linarith)
    have h2 : Y ^ (1 / 2 : ℝ) = Real.sqrt Y := (Real.sqrt_eq_rpow Y).symm
    have h3 : Real.sqrt Y ≤ Real.sqrt (2 * Y) := Real.sqrt_le_sqrt (by linarith)
    calc p ≤ Y ^ b := hp2
      _ ≤ Y ^ (1 / 2 : ℝ) := h1
      _ = Real.sqrt Y := h2
      _ ≤ Real.sqrt (2 * Y) := h3
  · have h1 : (Y ^ b) ^ c ≤ p ^ c := Real.rpow_le_rpow_of_nonpos hp0 hp2 hc
    have h2 : (Y ^ b) ^ c = Y ^ (b * c) := (Real.rpow_mul hY0.le b c).symm
    have h4 : Y ^ (b * c) * Y ^ d ≤ p ^ c * Y ^ d :=
      mul_le_mul_of_nonneg_right (h2 ▸ h1) (Real.rpow_nonneg hY0.le d)
    have h5 : Y ^ (b * c) * Y ^ d = Y ^ (b * c + d) := by
      rw [← Real.rpow_add hY0]
    have h6 : Y ^ (16 / 135 : ℝ) ≤ Y ^ (b * c + d) :=
      Real.rpow_le_rpow_of_exponent_le hY hbc
    linarith
  · have hqp : q < p := by
      have h1 : Y ^ f ≤ Y ^ (a * (1 - e)) := Real.rpow_le_rpow_of_exponent_le hY hf
      have h2 : Y ^ (a * (1 - e)) ≤ p ^ (1 - e) := by
        have h3 : (Y ^ a) ^ (1 - e) ≤ p ^ (1 - e) :=
          Real.rpow_le_rpow hYa.le hp1.le (by linarith)
        rwa [← Real.rpow_mul hY0.le a (1 - e)] at h3
      have h4 : Y ^ f ≤ p ^ (1 - e) := h1.trans h2
      have h5 : p ^ e * Y ^ f ≤ p ^ e * p ^ (1 - e) :=
        mul_le_mul_of_nonneg_left h4 (Real.rpow_nonneg hp0.le e)
      have h6 : p ^ e * p ^ (1 - e) = p := by
        rw [← Real.rpow_add hp0, show e + (1 - e) = 1 by ring, Real.rpow_one]
      linarith
    have hsq : q ^ 2 < 2 * Y / p := by
      have h1 : q ^ 2 ≤ (p ^ e * Y ^ f) ^ 2 := pow_le_pow_left₀ hq0.le hq2.le 2
      have h2 : (p ^ e * Y ^ f) ^ 2 = p ^ (2 * e) * Y ^ (2 * f) := by
        rw [mul_pow, ← Real.rpow_two (p ^ e), ← Real.rpow_two (Y ^ f),
          ← Real.rpow_mul hp0.le e 2, ← Real.rpow_mul hY0.le f 2, mul_comm e 2, mul_comm f 2]
      have h3 : p * q ^ 2 ≤ p ^ (1 + 2 * e) * Y ^ (2 * f) := by
        have h4 := mul_le_mul_of_nonneg_left h1 hp0.le
        rw [h2] at h4
        refine h4.trans_eq ?_
        rw [show p ^ (1 + 2 * e) = p * p ^ (2 * e) by
          rw [Real.rpow_add hp0, Real.rpow_one], mul_assoc]
      have h5 : p ^ (1 + 2 * e) ≤ (Y ^ a) ^ (1 + 2 * e) :=
        Real.rpow_le_rpow_of_nonpos hYa hp1.le he2
      have h6 : p ^ (1 + 2 * e) ≤ Y ^ (a * (1 + 2 * e)) := by
        rw [Real.rpow_mul hY0.le a (1 + 2 * e)]
        exact h5
      have h7 : Y ^ (a * (1 + 2 * e)) * Y ^ (2 * f) ≤ Y ^ (1 : ℝ) := by
        rw [← Real.rpow_add hY0]
        exact Real.rpow_le_rpow_of_exponent_le hY ht
      have h8 : p * q ^ 2 < 2 * Y := by
        have h9 : p ^ (1 + 2 * e) * Y ^ (2 * f) ≤ Y := by
          refine (mul_le_mul_of_nonneg_right h6 (Real.rpow_nonneg hY0.le (2 * f))).trans ?_
          simpa using h7
        linarith
      rw [lt_div_iff₀ hp0, mul_comm]
      exact h8
    exact lt_min hqp ((Real.lt_sqrt hq0.le).mpr hsq)

/-- Pages 267 to 269, row 33: the source inequalities of region D_33 put every
prime pair assigned to that region inside the sealed recovery clipping. -/
private theorem clip_row33 (Y : ℝ) (hYgt : 1 < Y) (p q : ℕ) (hp : 2 ≤ (p : ℝ))
    (hq : 2 ≤ (q : ℝ)) (hp0 : 0 < p) (hq0 : 0 < q)
    (h : regionIndex Y p q = 33) :
    Y ^ (16 / 135 : ℝ) < (p : ℝ) ∧ (p : ℝ) ≤ Real.sqrt (2 * Y) ∧
      Y ^ (16 / 135 : ℝ) < (q : ℝ) ∧
      (q : ℝ) < min (p : ℝ) (Real.sqrt (2 * Y / (p : ℝ))) := by
  have hrow := (GroupSplit548.regionIndex_eq_iff ⟨32, by decide⟩ Y p q hYgt hp0 hq0).mp h
  obtain ⟨h1, h2, h3, h4⟩ := hrow
  rw [show (regionData 33 0 : ℝ) = 1649 / 4752 from by norm_num [regionData]] at h1
  rw [show (regionData 33 1 : ℝ) = 25 / 72 from by norm_num [regionData]] at h2
  rw [show (regionData 33 2 : ℝ) = -70 / 59 from by norm_num [regionData]] at h3
  rw [show (regionData 33 3 : ℝ) = 34 / 59 from by norm_num [regionData]] at h3
  rw [show (regionData 33 4 : ℝ) = -58 / 49 from by norm_num [regionData]] at h4
  rw [show (regionData 33 5 : ℝ) = 85 / 147 from by norm_num [regionData]] at h4
  exact clip_of_exponents Y _ _ (1649 / 4752) (25 / 72) (-70 / 59) (34 / 59) (-58 / 49) (85 / 147) hYgt.le hp hq
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1 h2 h3 h4

/-- Pages 267 to 269, row 36: the source inequalities of region D_36 put every
prime pair assigned to that region inside the sealed recovery clipping. -/
private theorem clip_row36 (Y : ℝ) (hYgt : 1 < Y) (p q : ℕ) (hp : 2 ≤ (p : ℝ))
    (hq : 2 ≤ (q : ℝ)) (hp0 : 0 < p) (hq0 : 0 < q)
    (h : regionIndex Y p q = 36) :
    Y ^ (16 / 135 : ℝ) < (p : ℝ) ∧ (p : ℝ) ≤ Real.sqrt (2 * Y) ∧
      Y ^ (16 / 135 : ℝ) < (q : ℝ) ∧
      (q : ℝ) < min (p : ℝ) (Real.sqrt (2 * Y / (p : ℝ))) := by
  have hrow := (GroupSplit548.regionIndex_eq_iff ⟨35, by decide⟩ Y p q hYgt hp0 hq0).mp h
  obtain ⟨h1, h2, h3, h4⟩ := hrow
  rw [show (regionData 36 0 : ℝ) = 25 / 72 from by norm_num [regionData]] at h1
  rw [show (regionData 36 1 : ℝ) = 10 / 27 from by norm_num [regionData]] at h2
  rw [show (regionData 36 2 : ℝ) = -70 / 59 from by norm_num [regionData]] at h3
  rw [show (regionData 36 3 : ℝ) = 34 / 59 from by norm_num [regionData]] at h3
  rw [show (regionData 36 4 : ℝ) = -58 / 49 from by norm_num [regionData]] at h4
  rw [show (regionData 36 5 : ℝ) = 85 / 147 from by norm_num [regionData]] at h4
  exact clip_of_exponents Y _ _ (25 / 72) (10 / 27) (-70 / 59) (34 / 59) (-58 / 49) (85 / 147) hYgt.le hp hq
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1 h2 h3 h4

/-- Pages 267 to 269, row 38: the source inequalities of region D_38 put every
prime pair assigned to that region inside the sealed recovery clipping. -/
private theorem clip_row38 (Y : ℝ) (hYgt : 1 < Y) (p q : ℕ) (hp : 2 ≤ (p : ℝ))
    (hq : 2 ≤ (q : ℝ)) (hp0 : 0 < p) (hq0 : 0 < q)
    (h : regionIndex Y p q = 38) :
    Y ^ (16 / 135 : ℝ) < (p : ℝ) ∧ (p : ℝ) ≤ Real.sqrt (2 * Y) ∧
      Y ^ (16 / 135 : ℝ) < (q : ℝ) ∧
      (q : ℝ) < min (p : ℝ) (Real.sqrt (2 * Y / (p : ℝ))) := by
  have hrow := (GroupSplit548.regionIndex_eq_iff ⟨37, by decide⟩ Y p q hYgt hp0 hq0).mp h
  obtain ⟨h1, h2, h3, h4⟩ := hrow
  rw [show (regionData 38 0 : ℝ) = 10 / 27 from by norm_num [regionData]] at h1
  rw [show (regionData 38 1 : ℝ) = 617 / 1620 from by norm_num [regionData]] at h2
  rw [show (regionData 38 2 : ℝ) = -70 / 59 from by norm_num [regionData]] at h3
  rw [show (regionData 38 3 : ℝ) = 34 / 59 from by norm_num [regionData]] at h3
  rw [show (regionData 38 4 : ℝ) = -58 / 49 from by norm_num [regionData]] at h4
  rw [show (regionData 38 5 : ℝ) = 85 / 147 from by norm_num [regionData]] at h4
  exact clip_of_exponents Y _ _ (10 / 27) (617 / 1620) (-70 / 59) (34 / 59) (-58 / 49) (85 / 147) hYgt.le hp hq
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1 h2 h3 h4

/-- Pages 267 to 269, row 40: the source inequalities of region D_40 put every
prime pair assigned to that region inside the sealed recovery clipping. -/
private theorem clip_row40 (Y : ℝ) (hYgt : 1 < Y) (p q : ℕ) (hp : 2 ≤ (p : ℝ))
    (hq : 2 ≤ (q : ℝ)) (hp0 : 0 < p) (hq0 : 0 < q)
    (h : regionIndex Y p q = 40) :
    Y ^ (16 / 135 : ℝ) < (p : ℝ) ∧ (p : ℝ) ≤ Real.sqrt (2 * Y) ∧
      Y ^ (16 / 135 : ℝ) < (q : ℝ) ∧
      (q : ℝ) < min (p : ℝ) (Real.sqrt (2 * Y / (p : ℝ))) := by
  have hrow := (GroupSplit548.regionIndex_eq_iff ⟨39, by decide⟩ Y p q hYgt hp0 hq0).mp h
  obtain ⟨h1, h2, h3, h4⟩ := hrow
  rw [show (regionData 40 0 : ℝ) = 617 / 1620 from by norm_num [regionData]] at h1
  rw [show (regionData 40 1 : ℝ) = 1823 / 4725 from by norm_num [regionData]] at h2
  rw [show (regionData 40 2 : ℝ) = -70 / 59 from by norm_num [regionData]] at h3
  rw [show (regionData 40 3 : ℝ) = 34 / 59 from by norm_num [regionData]] at h3
  rw [show (regionData 40 4 : ℝ) = -58 / 49 from by norm_num [regionData]] at h4
  rw [show (regionData 40 5 : ℝ) = 85 / 147 from by norm_num [regionData]] at h4
  exact clip_of_exponents Y _ _ (617 / 1620) (1823 / 4725) (-70 / 59) (34 / 59) (-58 / 49) (85 / 147) hYgt.le hp hq
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1 h2 h3 h4

/-- Pages 267 to 269, row 42: the source inequalities of region D_42 put every
prime pair assigned to that region inside the sealed recovery clipping. -/
private theorem clip_row42 (Y : ℝ) (hYgt : 1 < Y) (p q : ℕ) (hp : 2 ≤ (p : ℝ))
    (hq : 2 ≤ (q : ℝ)) (hp0 : 0 < p) (hq0 : 0 < q)
    (h : regionIndex Y p q = 42) :
    Y ^ (16 / 135 : ℝ) < (p : ℝ) ∧ (p : ℝ) ≤ Real.sqrt (2 * Y) ∧
      Y ^ (16 / 135 : ℝ) < (q : ℝ) ∧
      (q : ℝ) < min (p : ℝ) (Real.sqrt (2 * Y / (p : ℝ))) := by
  have hrow := (GroupSplit548.regionIndex_eq_iff ⟨41, by decide⟩ Y p q hYgt hp0 hq0).mp h
  obtain ⟨h1, h2, h3, h4⟩ := hrow
  rw [show (regionData 42 0 : ℝ) = 1823 / 4725 from by norm_num [regionData]] at h1
  rw [show (regionData 42 1 : ℝ) = 3041 / 7830 from by norm_num [regionData]] at h2
  rw [show (regionData 42 2 : ℝ) = 0 from by norm_num [regionData]] at h3
  rw [show (regionData 42 3 : ℝ) = 16 / 135 from by norm_num [regionData]] at h3
  rw [show (regionData 42 4 : ℝ) = -58 / 49 from by norm_num [regionData]] at h4
  rw [show (regionData 42 5 : ℝ) = 85 / 147 from by norm_num [regionData]] at h4
  exact clip_of_exponents Y _ _ (1823 / 4725) (3041 / 7830) (0) (16 / 135) (-58 / 49) (85 / 147) hYgt.le hp hq
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1 h2 h3 h4

/-- Pages 267 to 269, row 46: the source inequalities of region D_46 put every
prime pair assigned to that region inside the sealed recovery clipping. -/
private theorem clip_row46 (Y : ℝ) (hYgt : 1 < Y) (p q : ℕ) (hp : 2 ≤ (p : ℝ))
    (hq : 2 ≤ (q : ℝ)) (hp0 : 0 < p) (hq0 : 0 < q)
    (h : regionIndex Y p q = 46) :
    Y ^ (16 / 135 : ℝ) < (p : ℝ) ∧ (p : ℝ) ≤ Real.sqrt (2 * Y) ∧
      Y ^ (16 / 135 : ℝ) < (q : ℝ) ∧
      (q : ℝ) < min (p : ℝ) (Real.sqrt (2 * Y / (p : ℝ))) := by
  have hrow := (GroupSplit548.regionIndex_eq_iff ⟨45, by decide⟩ Y p q hYgt hp0 hq0).mp h
  obtain ⟨h1, h2, h3, h4⟩ := hrow
  rw [show (regionData 46 0 : ℝ) = 11 / 27 from by norm_num [regionData]] at h1
  rw [show (regionData 46 1 : ℝ) = 34 / 81 from by norm_num [regionData]] at h2
  rw [show (regionData 46 2 : ℝ) = -29 / 19 from by norm_num [regionData]] at h3
  rw [show (regionData 46 3 : ℝ) = 89 / 114 from by norm_num [regionData]] at h3
  rw [show (regionData 46 4 : ℝ) = -35 / 23 from by norm_num [regionData]] at h4
  rw [show (regionData 46 5 : ℝ) = 18 / 23 from by norm_num [regionData]] at h4
  exact clip_of_exponents Y _ _ (11 / 27) (34 / 81) (-29 / 19) (89 / 114) (-35 / 23) (18 / 23) hYgt.le hp hq
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1 h2 h3 h4

/-- Pages 267 to 269, row 49: the source inequalities of region D_49 put every
prime pair assigned to that region inside the sealed recovery clipping. -/
private theorem clip_row49 (Y : ℝ) (hYgt : 1 < Y) (p q : ℕ) (hp : 2 ≤ (p : ℝ))
    (hq : 2 ≤ (q : ℝ)) (hp0 : 0 < p) (hq0 : 0 < q)
    (h : regionIndex Y p q = 49) :
    Y ^ (16 / 135 : ℝ) < (p : ℝ) ∧ (p : ℝ) ≤ Real.sqrt (2 * Y) ∧
      Y ^ (16 / 135 : ℝ) < (q : ℝ) ∧
      (q : ℝ) < min (p : ℝ) (Real.sqrt (2 * Y / (p : ℝ))) := by
  have hrow := (GroupSplit548.regionIndex_eq_iff ⟨48, by decide⟩ Y p q hYgt hp0 hq0).mp h
  obtain ⟨h1, h2, h3, h4⟩ := hrow
  rw [show (regionData 49 0 : ℝ) = 34 / 81 from by norm_num [regionData]] at h1
  rw [show (regionData 49 1 : ℝ) = 49 / 114 from by norm_num [regionData]] at h2
  rw [show (regionData 49 2 : ℝ) = -29 / 19 from by norm_num [regionData]] at h3
  rw [show (regionData 49 3 : ℝ) = 89 / 114 from by norm_num [regionData]] at h3
  rw [show (regionData 49 4 : ℝ) = -35 / 23 from by norm_num [regionData]] at h4
  rw [show (regionData 49 5 : ℝ) = 18 / 23 from by norm_num [regionData]] at h4
  exact clip_of_exponents Y _ _ (34 / 81) (49 / 114) (-29 / 19) (89 / 114) (-35 / 23) (18 / 23) hYgt.le hp hq
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1 h2 h3 h4

/-- Pages 267 to 269, rows 33, 36, 38, 40, 42, 46 and 49: every prime pair assigned to a
Lemma 11 region lies in the sealed recovery clipping. -/
private theorem clip_of_labels11 (Y : ℝ) (hYgt : 1 < Y) (p q : ℕ) (hp : 2 ≤ (p : ℝ))
    (hq : 2 ≤ (q : ℝ)) (hp0 : 0 < p) (hq0 : 0 < q)
    (hmem : regionIndex Y p q ∈ labels11) :
    Y ^ (16 / 135 : ℝ) < (p : ℝ) ∧ (p : ℝ) ≤ Real.sqrt (2 * Y) ∧
      Y ^ (16 / 135 : ℝ) < (q : ℝ) ∧
      (q : ℝ) < min (p : ℝ) (Real.sqrt (2 * Y / (p : ℝ))) := by
  have hm : regionIndex Y p q = 33 ∨ regionIndex Y p q = 36 ∨ regionIndex Y p q = 38 ∨
      regionIndex Y p q = 40 ∨ regionIndex Y p q = 42 ∨ regionIndex Y p q = 46 ∨
      regionIndex Y p q = 49 := by
    simpa only [labels11, mem_insert, mem_singleton] using hmem
  rcases hm with h | h | h | h | h | h | h
  · exact clip_row33 Y hYgt p q hp hq hp0 hq0 h
  · exact clip_row36 Y hYgt p q hp hq hp0 hq0 h
  · exact clip_row38 Y hYgt p q hp hq hp0 hq0 h
  · exact clip_row40 Y hYgt p q hp hq hp0 hq0 h
  · exact clip_row42 Y hYgt p q hp hq hp0 hq0 h
  · exact clip_row46 Y hYgt p q hp hq hp0 hq0 h
  · exact clip_row49 Y hYgt p q hp hq hp0 hq0 h

/-- LEAF: Jia page 280 clipping, for n in the basic interval every prime pair of regions 33,
36, 38, 40, 42, 46 and 49 satisfies Y^(16/135) < q < min p (sqrt (2Y/p)) and p ≤ sqrt (2Y),
so the unclipped prime sum is a subsum of the clipped prime model. MEDIUM -/
theorem pairModel11_le_primeModel :
    ∃ ε₁ : ℝ, 0 < ε₁ ∧ ∀ ε : ℝ, 0 < ε → ε < ε₁ → ∃ N₀ : ℝ, ∀ N : ℝ, N₀ ≤ N →
      ∀ n ∈ window N ε,
        pairModel labels11 N (localization N ε) n ≤ primeModel labels11 N (localization N ε) n := by
  refine ⟨1 / 4, by norm_num, ?_⟩
  intro ε hε hε4
  refine ⟨64, ?_⟩
  intro N hN n hn
  set Y := localization N ε with hYdef
  have hN1 : (1 : ℝ) ≤ N := by linarith
  have hxpos : (0 : ℝ) < 7 / 12 + ε := by linarith
  have hxle : 7 / 12 + ε ≤ 5 / 6 := by linarith
  have hYgt : 1 < Y := by
    rw [hYdef]
    exact Real.one_lt_rpow (by linarith : (1 : ℝ) < N) hxpos
  have hY1 : 1 ≤ Y := hYgt.le
  have hY0 : 0 < Y := by linarith
  have hYle : Y ≤ N ^ (5 / 6 : ℝ) := by
    rw [hYdef]
    exact Real.rpow_le_rpow_of_exponent_le hN1 hxle
  have h2Y : 2 * Y ≤ N := by
    have hN16 : (2 : ℝ) ≤ N ^ (1 / 6 : ℝ) := by
      have h26 : (2 : ℝ) ^ (6 : ℝ) ≤ N := by
        rw [show (6 : ℝ) = ((6 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
        nlinarith [hN]
      have h := Real.rpow_le_rpow (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ (6 : ℝ)) h26
        (by norm_num : (0 : ℝ) ≤ 1 / 6)
      rwa [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
        show (6 : ℝ) * (1 / 6) = 1 by norm_num, Real.rpow_one] at h
    have hsplit : N ^ (1 / 6 : ℝ) * N ^ (5 / 6 : ℝ) = N := by
      rw [← Real.rpow_add (by linarith : (0 : ℝ) < N),
        show (1 : ℝ) / 6 + 5 / 6 = 1 by norm_num, Real.rpow_one]
    have hnn : 0 ≤ N ^ (5 / 6 : ℝ) := Real.rpow_nonneg (by linarith) _
    nlinarith [mul_le_mul_of_nonneg_right hN16 hnn]
  have hNn : N < (n : ℝ) := by
    have hk : ⌊N⌋₊ < n := (mem_Ioc.mp (mem_filter.mp hn).1).1
    have h2 := Nat.lt_floor_add_one N
    have h3 : ((⌊N⌋₊ : ℝ) + 1) ≤ (n : ℝ) := by
      exact_mod_cast Nat.succ_le_of_lt hk
    linarith
  have hfloor : ⌊2 * Y⌋₊ ≤ n := by
    have h : (⌊2 * Y⌋₊ : ℝ) ≤ 2 * Y := Nat.floor_le (by linarith)
    have h2 : (⌊2 * Y⌋₊ : ℝ) ≤ (n : ℝ) := by linarith
    exact_mod_cast h2
  have hsub : range (⌊2 * Y⌋₊ + 1) ⊆ range (n + 1) := by
    intro k hk
    simp only [mem_range] at hk ⊢
    omega
  set F : ℕ → ℕ → ℝ := fun p q =>
    if p.Prime ∧ q.Prime ∧ regionIndex Y p q ∈ labels11
      then (sifted N Y n (p * q) q : ℝ) else 0 with hF
  set G : ℕ → ℕ → ℝ := fun p q =>
    if p.Prime ∧ Y ^ (16 / 135 : ℝ) < (p : ℝ) ∧ (p : ℝ) ≤ Real.sqrt (2 * Y) then
      (if q.Prime ∧ Y ^ (16 / 135 : ℝ) < (q : ℝ) ∧
          (q : ℝ) < min (p : ℝ) (Real.sqrt (2 * Y / (p : ℝ))) then
        (if regionIndex Y p q ∈ labels11 then (sifted N Y n (p * q) q : ℝ) else 0) else 0)
      else 0 with hG
  have hFnn : ∀ p q, 0 ≤ F p q := by
    intro p q
    simp only [hF]
    split_ifs <;> positivity
  have hGnn : ∀ p q, 0 ≤ G p q := by
    intro p q
    simp only [hG]
    split_ifs <;> positivity
  have hFG : ∀ p q, F p q ≤ G p q := by
    intro p q
    by_cases hP : p.Prime ∧ q.Prime ∧ regionIndex Y p q ∈ labels11
    · have hP' := hP
      obtain ⟨hpp, hqq, hmem⟩ := hP
      have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hpp.two_le
      have hq2 : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hqq.two_le
      obtain ⟨c1, c2, c3, c4⟩ := clip_of_labels11 Y hYgt p q hp2 hq2 hpp.pos hqq.pos hmem
      simp only [hF, hG, if_pos hP', if_pos (show p.Prime ∧ Y ^ (16 / 135 : ℝ) < (p : ℝ) ∧
          (p : ℝ) ≤ Real.sqrt (2 * Y) from ⟨hpp, c1, c2⟩),
        if_pos (show q.Prime ∧ Y ^ (16 / 135 : ℝ) < (q : ℝ) ∧
          (q : ℝ) < min (p : ℝ) (Real.sqrt (2 * Y / (p : ℝ))) from ⟨hqq, c3, c4⟩),
        if_pos hmem]
      exact le_rfl
    · simp only [hF, hG, if_neg hP]
      split_ifs <;> positivity
  have h1 : pairModel labels11 N Y n ≤ ∑ p ∈ range (n + 1), ∑ q ∈ range (n + 1), F p q := by
    have hbase : pairModel labels11 N Y n
        = ∑ p ∈ range (⌊2 * Y⌋₊ + 1), ∑ q ∈ range (⌊2 * Y⌋₊ + 1), F p q := by
      unfold pairModel
      simp only [hF]
    rw [hbase]
    refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg hsub ?_) ?_
    · intro p _ _
      exact Finset.sum_nonneg (fun q _ => hFnn p q)
    · refine Finset.sum_le_sum (fun p _ => ?_)
      exact Finset.sum_le_sum_of_subset_of_nonneg hsub (fun q _ _ => hFnn p q)
  have h2 : (∑ p ∈ range (n + 1), ∑ q ∈ range (n + 1), F p q)
      ≤ ∑ p ∈ range (n + 1), ∑ q ∈ range (n + 1), G p q :=
    Finset.sum_le_sum (fun p _ => Finset.sum_le_sum (fun q _ => hFG p q))
  have h3 : (∑ p ∈ range (n + 1), ∑ q ∈ range (n + 1), G p q)
      = ∑ p ∈ range (n + 1),
          (if p.Prime ∧ Y ^ (16 / 135 : ℝ) < (p : ℝ) ∧ (p : ℝ) ≤ Real.sqrt (2 * Y) then
            (∑ q ∈ range (n + 1),
              (if q.Prime ∧ Y ^ (16 / 135 : ℝ) < (q : ℝ) ∧
                  (q : ℝ) < min (p : ℝ) (Real.sqrt (2 * Y / (p : ℝ))) then
                (if regionIndex Y p q ∈ labels11 then (sifted N Y n (p * q) q : ℝ) else 0)
                else 0))
            else 0) := by
    refine Finset.sum_congr rfl (fun p _ => ?_)
    by_cases hP : p.Prime ∧ Y ^ (16 / 135 : ℝ) < (p : ℝ) ∧ (p : ℝ) ≤ Real.sqrt (2 * Y)
    · simp only [hG, if_pos hP]
    · simp only [hG, if_neg hP, Finset.sum_const_zero]
  have h4 : (∑ p ∈ range (n + 1),
          (if p.Prime ∧ Y ^ (16 / 135 : ℝ) < (p : ℝ) ∧ (p : ℝ) ≤ Real.sqrt (2 * Y) then
            (∑ q ∈ range (n + 1),
              (if q.Prime ∧ Y ^ (16 / 135 : ℝ) < (q : ℝ) ∧
                  (q : ℝ) < min (p : ℝ) (Real.sqrt (2 * Y / (p : ℝ))) then
                (if regionIndex Y p q ∈ labels11 then (sifted N Y n (p * q) q : ℝ) else 0)
                else 0))
            else 0)) = primeModel labels11 N Y n := by
    unfold primeModel
    simp only [Finset.sum_filter]
  exact h1.trans (h2.trans (h3.trans h4).le)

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
      C * windowLength N ε / Real.log N ^ B := by
  have hi_row : i = 33 ∨ i = 36 ∨ i = 38 ∨ i = 40 ∨ i = 42 ∨ i = 46 ∨ i = 49 := by
    simpa only [labels11, Finset.mem_insert, Finset.mem_singleton] using hi
  -- Jia Lemma 11 must be applied one source row at a time: regions 33, 36, 38, 40,
  -- 42, 46 and 49. For each row the required estimate is the per-region exceptional-set
  -- transfer (Jia 1996, Lemma 11 pp. 231 to 233 with Lemma 18 display 32 p. 253 and the
  -- page 260 argument): outside an exceptional set of cardinality O(windowLength /
  -- log^B N),
  --   pairModel {i} N Y n + delta * scale N Y n >= singular n / log N * roughModel {i} Y .
  -- That analytic estimate is not formalized in this branch: every sibling sieve leaf is
  -- still open (initial_bound, subtraction_bound, recovery_bound in Decomp279a;
  -- region_transfer12_row53 and region_transfer12_row66 in Feed564cPrimeLeaves), and no
  -- single-region transfer lemma for labels11 exists in Mathlib or this repo. The row
  -- split above is the formalizable part of the attempt; the per-row estimate is left
  -- as the open sorry below.
  sorry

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
