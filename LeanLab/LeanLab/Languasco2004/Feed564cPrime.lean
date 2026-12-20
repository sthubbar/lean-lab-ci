/-
Jia 1996 Lemma 27, pages 281 and 282, with Lemma 12 on pages 233 to 235,
Lemma 18 display 32 on page 253 and its page 260 exceptional set argument.
Source https://doi.org/10.4064/aa-77-3-207-287.
AI wrote the Lean code. Goldbach is open.
Split of Decomp564c.prime_to_rough12 into cited LEAF steps, burst-20261122.
The generic assembly and pairModel are shared from Feed564bPrime.
The parent statement is proved below from the leaves, CONDITIONAL ON the open leaves.
-/
import LeanLab.Languasco2004.Feed564bPrime
import LeanLab.Languasco2004.Feed564cPrimeLeaves

namespace LeanLab.Languasco2004.Feed564cPrime
open Finset Real Decomp279a Decomp316c Model564 Feed564bPrime
noncomputable section
attribute [local instance] Classical.propDecidable

/-- Pages 267 to 269: from the two source inequalities of a region row, with the six
exponent comparisons that hold for rows 53 and 66, the region point satisfies the full
recovery clipping. Elementary rpow monotonicity. -/
private theorem clip_of_exponents (Y p q a b c d e f : ℝ)
    (hY : 1 ≤ Y) (hp : 2 ≤ p) (hq : 2 ≤ q)
    (ha : 16 / 135 < a) (hbc : 16 / 135 < b * c + d) (hc : c ≤ 0) (hb : b < 1 / 2)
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
  have hYb : 0 < Y ^ b := Real.rpow_pos_of_pos hY0 b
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
      Real.rpow_le_rpow_of_exponent_le hY hbc.le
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
      have hbase : 0 ≤ p ^ e * Y ^ f := mul_nonneg (Real.rpow_nonneg hp0.le e)
        (Real.rpow_nonneg hY0.le f)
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

/-- Pages 267 to 269, rows 53 and 66: every prime pair assigned to the two Lemma 12
regions lies in the sealed recovery clipping. -/
private theorem clip_of_labels12 (Y : ℝ) (hYgt : 1 < Y) (p q : ℕ) (hp : 2 ≤ (p : ℝ))
    (hq : 2 ≤ (q : ℝ)) (hp0 : 0 < p) (hq0 : 0 < q)
    (hmem : regionIndex Y p q ∈ labels12) :
    Y ^ (16 / 135 : ℝ) < (p : ℝ) ∧ (p : ℝ) ≤ Real.sqrt (2 * Y) ∧
      Y ^ (16 / 135 : ℝ) < (q : ℝ) ∧
      (q : ℝ) < min (p : ℝ) (Real.sqrt (2 * Y / (p : ℝ))) := by
  have hY1 : 1 ≤ Y := hYgt.le
  have hp0' : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp0
  have hq0' : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq0
  have hm : regionIndex Y p q = 53 ∨ regionIndex Y p q = 66 := by
    simpa only [labels12, mem_insert, mem_singleton] using hmem
  rcases hm with h | h
  · have hrow := (GroupSplit548.regionIndex_eq_iff ⟨52, by decide⟩ Y p q hYgt hp0 hq0).mp h
    obtain ⟨h1, h2, h3, h4⟩ := hrow
    rw [show (regionData 53 0 : ℝ) = 3397 / 7830 from by norm_num [regionData]] at h1
    rw [show (regionData 53 1 : ℝ) = 4 / 9 from by norm_num [regionData]] at h2
    rw [show (regionData 53 2 : ℝ) = -35 / 12 from by norm_num [regionData]] at h3
    rw [show (regionData 53 3 : ℝ) = 17 / 12 from by norm_num [regionData]] at h3
    rw [show (regionData 53 4 : ℝ) = -29 / 10 from by norm_num [regionData]] at h4
    rw [show (regionData 53 5 : ℝ) = 17 / 12 from by norm_num [regionData]] at h4
    exact clip_of_exponents Y _ _ (3397 / 7830) (4 / 9) (-35 / 12) (17 / 12) (-29 / 10)
      (17 / 12) hY1 hp hq (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1 h2 h3 h4
  · have hrow := (GroupSplit548.regionIndex_eq_iff ⟨65, by decide⟩ Y p q hYgt hp0 hq0).mp h
    obtain ⟨h1, h2, h3, h4⟩ := hrow
    rw [show (regionData 66 0 : ℝ) = 211 / 432 from by norm_num [regionData]] at h1
    rw [show (regionData 66 1 : ℝ) = 281 / 570 from by norm_num [regionData]] at h2
    rw [show (regionData 66 2 : ℝ) = -58 / 9 from by norm_num [regionData]] at h3
    rw [show (regionData 66 3 : ℝ) = 89 / 27 from by norm_num [regionData]] at h3
    rw [show (regionData 66 4 : ℝ) = -70 / 11 from by norm_num [regionData]] at h4
    rw [show (regionData 66 5 : ℝ) = 36 / 11 from by norm_num [regionData]] at h4
    exact clip_of_exponents Y _ _ (211 / 432) (281 / 570) (-58 / 9) (89 / 27) (-70 / 11)
      (36 / 11) hY1 hp hq (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1 h2 h3 h4

/-- LEAF: Jia page 282 clipping, for n in the basic interval every prime pair of regions 53
and 66 satisfies Y^(16/135) < q < min p (sqrt (2Y/p)) and p ≤ sqrt (2Y), so the unclipped
prime sum is a subsum of the clipped prime model. MEDIUM -/
theorem pairModel12_le_primeModel :
    ∃ ε₁ : ℝ, 0 < ε₁ ∧ ∀ ε : ℝ, 0 < ε → ε < ε₁ → ∃ N₀ : ℝ, ∀ N : ℝ, N₀ ≤ N →
      ∀ n ∈ window N ε,
        pairModel labels12 N (localization N ε) n ≤ primeModel labels12 N (localization N ε) n := by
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
    if p.Prime ∧ q.Prime ∧ regionIndex Y p q ∈ labels12
      then (sifted N Y n (p * q) q : ℝ) else 0 with hF
  set G : ℕ → ℕ → ℝ := fun p q =>
    if p.Prime ∧ Y ^ (16 / 135 : ℝ) < (p : ℝ) ∧ (p : ℝ) ≤ Real.sqrt (2 * Y) then
      (if q.Prime ∧ Y ^ (16 / 135 : ℝ) < (q : ℝ) ∧
          (q : ℝ) < min (p : ℝ) (Real.sqrt (2 * Y / (p : ℝ))) then
        (if regionIndex Y p q ∈ labels12 then (sifted N Y n (p * q) q : ℝ) else 0) else 0)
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
    by_cases hP : p.Prime ∧ q.Prime ∧ regionIndex Y p q ∈ labels12
    · have hP' := hP
      obtain ⟨hpp, hqq, hmem⟩ := hP
      have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hpp.two_le
      have hq2 : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hqq.two_le
      obtain ⟨c1, c2, c3, c4⟩ := clip_of_labels12 Y hYgt p q hp2 hq2 hpp.pos hqq.pos hmem
      simp only [hF, hG, if_pos hP', if_pos (show p.Prime ∧ Y ^ (16 / 135 : ℝ) < (p : ℝ) ∧
          (p : ℝ) ≤ Real.sqrt (2 * Y) from ⟨hpp, c1, c2⟩),
        if_pos (show q.Prime ∧ Y ^ (16 / 135 : ℝ) < (q : ℝ) ∧
          (q : ℝ) < min (p : ℝ) (Real.sqrt (2 * Y / (p : ℝ))) from ⟨hqq, c3, c4⟩),
        if_pos hmem]
      exact le_rfl
    · simp only [hF, hG, if_neg hP]
      split_ifs <;> positivity
  have h1 : pairModel labels12 N Y n ≤ ∑ p ∈ range (n + 1), ∑ q ∈ range (n + 1), F p q := by
    have hbase : pairModel labels12 N Y n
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
                (if regionIndex Y p q ∈ labels12 then (sifted N Y n (p * q) q : ℝ) else 0)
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
                (if regionIndex Y p q ∈ labels12 then (sifted N Y n (p * q) q : ℝ) else 0)
                else 0))
            else 0)) = primeModel labels12 N Y n := by
    unfold primeModel
    simp only [Finset.sum_filter]
  exact h1.trans (h2.trans (h3.trans h4).le)

/-- LEAF: Jia Lemma 12 pages 233 to 235 with Lemma 18 display 32 on page 253 and the page 260
exceptional set argument, applied to one source region D_i, i in 53, 66: outside an
exceptional set the prime sum S of A_pq and q over D_i is at least the singular factor over
log N times the arithmetic B model of D_i, minus delta times the main term. HARD -/
theorem region_transfer12 (i : ℕ) (hi : i ∈ labels12) (δ : ℝ) (hδ : 0 < δ) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε B : ℝ, 0 < ε → ε < ε₀ → 0 < B →
    ∃ C N₀ : ℝ, ∀ N : ℝ, N₀ ≤ N →
      (((window N ε).filter (fun n =>
        pairModel {i} N (localization N ε) n + δ * scale N (localization N ε) n <
          singular n / Real.log N * roughModel {i} (localization N ε))).card : ℝ) ≤
      C * windowLength N ε / Real.log N ^ B := by
  refine ⟨1 / 4, by norm_num, ?_⟩
  intro ε B hε hε4 hB
  have hi' : i = 53 ∨ i = 66 := by
    simpa only [labels12, mem_insert, mem_singleton] using hi
  rcases hi' with h | h
  · subst h
    exact Feed564cPrimeLeaves.region_transfer12_row53 δ hδ ε B hε hε4 hB
  · subst h
    exact Feed564cPrimeLeaves.region_transfer12_row66 δ hδ ε B hε hε4 hB

/-- Jia Lemma 27 pages 281 and 282: Decomp564c.prime_to_rough12 from the leaves.
CONDITIONAL ON pairModel12_le_primeModel and region_transfer12. Same type as the parent. -/
theorem prime_to_rough12_from_leaves (δ : ℝ) (hδ : 0 < δ) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε B : ℝ, 0 < ε → ε < ε₀ → 0 < B →
    ∃ C N₀ : ℝ, ∀ N : ℝ, N₀ ≤ N →
      (((window N ε).filter (fun n =>
        primeModel labels12 N (localization N ε) n + δ * scale N (localization N ε) n <
          singular n / Real.log N * roughModel labels12 (localization N ε))).card : ℝ) ≤
      C * windowLength N ε / Real.log N ^ B :=
  prime_transfer_of_pair labels12 pairModel12_le_primeModel
    (transfer_of_regions labels12 ⟨53, by simp [labels12]⟩ region_transfer12) δ hδ

#print axioms pairModel12_le_primeModel
#print axioms region_transfer12
#print axioms prime_to_rough12_from_leaves
end
end LeanLab.Languasco2004.Feed564cPrime
