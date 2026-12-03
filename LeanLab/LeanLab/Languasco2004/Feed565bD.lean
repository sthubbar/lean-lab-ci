/-
Jia 1996 pages 261, 262 and 284 to 285.
Source https://doi.org/10.4064/aa-77-3-207-287.
Split of Decomp565b.model_triple_upper, the remaining regions of Lemma 28 group five.
The rough integer comparison and the prime triple summation are separate leaves.
Analytic leaves stay OPEN. The assembly is CONDITIONAL.
AI wrote the Lean code. Goldbach is open.
-/
import LeanLab.Languasco2004.Decomp578c

namespace LeanLab.Languasco2004.Feed565bD
open Real Finset intervalIntegral Decomp279a Decomp316a Source565 Numeric565 Reserve578 Decomp578c
open Sieve565
noncomputable section
attribute [local instance] Classical.propDecidable

/-- Page 285: on the unselected part of group five the region label is one of
two, three, five, seven, nine, twelve and fifteen. -/
private lemma rest_group_five {i : ℕ} (h : Decomp316c.groupOf i = 5) :
    i ∈ ({1, 2, 3, 5, 7, 9, 12, 15} : Finset ℕ) := by
  unfold Decomp316c.groupOf at h
  split_ifs at h with h1 h2 h3 h4 h5
  all_goals first | exact h5 | (exfalso; omega)

/-- Pages 269 and 285: every row of group five except the selected one has the same
upper boundary for `q`, so `log q` is bounded by `-(29/48) log p + (89/288) log Y`. -/
private lemma rest_caps_of_raw {Y : ℝ} {p q : ℕ} (hY : 1 < Y) (hp : 0 < p) (hq : 0 < q)
    (hraw : (q : ℝ) < (p : ℝ) ^ (-(29 / 48) : ℝ) * Y ^ ((89 / 288) : ℝ)) :
    (q : ℝ) < Y ^ (17 / 54 : ℝ) ∧
      Real.log (q : ℝ) < -(29 / 48) * Real.log (p : ℝ) + (89 / 288) * Real.log Y := by
  have hY0 : (0 : ℝ) < Y := by linarith
  have hp0 : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp
  have hppos : (0 : ℝ) < (p : ℝ) ^ (-(29 / 48) : ℝ) := Real.rpow_pos_of_pos hp0 _
  have hYpos : (0 : ℝ) < Y ^ ((89 / 288) : ℝ) := Real.rpow_pos_of_pos hY0 _
  have hp1 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
  have hple : (p : ℝ) ^ (-(29 / 48) : ℝ) ≤ 1 := by
    have h := Real.rpow_le_rpow_of_exponent_le hp1 (by norm_num : (-(29 / 48) : ℝ) ≤ 0)
    rwa [Real.rpow_zero] at h
  constructor
  · calc (q : ℝ) < (p : ℝ) ^ (-(29 / 48) : ℝ) * Y ^ ((89 / 288) : ℝ) := hraw
      _ ≤ 1 * Y ^ ((89 / 288) : ℝ) := mul_le_mul_of_nonneg_right hple hYpos.le
      _ ≤ Y ^ (17 / 54 : ℝ) := by
          rw [one_mul]
          exact Real.rpow_le_rpow_of_exponent_le hY.le (by norm_num)
  · have hlog := Real.log_lt_log (by exact_mod_cast hq) hraw
    rw [Real.log_mul hppos.ne' hYpos.ne', Real.log_rpow hp0, Real.log_rpow hY0] at hlog
    linarith

/-- Page 285: the unselected part of group five carries `p` at most `Y^(17/54)` and the
upper `q` boundary of the shared row. -/
private lemma rest_domain_caps {Y : ℝ} {p q : ℕ} (hY : 1 < Y)
    (hgrp : Decomp316c.groupOf (Decomp316c.regionIndex Y p q) = 5)
    (hne : Decomp316c.regionIndex Y p q ≠ 1) (hp : p.Prime) (hq : q.Prime) :
    (p : ℝ) ≤ Y ^ (17 / 54 : ℝ) ∧ (q : ℝ) < Y ^ (17 / 54 : ℝ) ∧
      Real.log (q : ℝ) < -(29 / 48) * Real.log (p : ℝ) + (89 / 288) * Real.log Y := by
  have hmem5 := rest_group_five hgrp
  simp only [Finset.mem_insert, Finset.mem_singleton] at hmem5
  rcases hmem5 with h1 | h2 | h3 | h5 | h7 | h9 | h12 | h15
  · exact absurd h1 hne
  · have hi := (GroupSplit548.regionIndex_eq_iff (⟨1, by decide⟩ : Fin 69) Y p q hY hp.pos hq.pos).mp h2
    norm_num [Decomp316c.regionData] at hi
    obtain ⟨hc1, hc2⟩ := rest_caps_of_raw hY hp.pos hq.pos hi.2.2.2
    exact ⟨hi.2.1.trans (Real.rpow_le_rpow_of_exponent_le hY.le (by norm_num)), hc1, hc2⟩
  · have hi := (GroupSplit548.regionIndex_eq_iff (⟨2, by decide⟩ : Fin 69) Y p q hY hp.pos hq.pos).mp h3
    norm_num [Decomp316c.regionData] at hi
    obtain ⟨hc1, hc2⟩ := rest_caps_of_raw hY hp.pos hq.pos hi.2.2.2
    exact ⟨hi.2.1.trans (Real.rpow_le_rpow_of_exponent_le hY.le (by norm_num)), hc1, hc2⟩
  · have hi := (GroupSplit548.regionIndex_eq_iff (⟨4, by decide⟩ : Fin 69) Y p q hY hp.pos hq.pos).mp h5
    norm_num [Decomp316c.regionData] at hi
    obtain ⟨hc1, hc2⟩ := rest_caps_of_raw hY hp.pos hq.pos hi.2.2.2
    exact ⟨hi.2.1.trans (Real.rpow_le_rpow_of_exponent_le hY.le (by norm_num)), hc1, hc2⟩
  · have hi := (GroupSplit548.regionIndex_eq_iff (⟨6, by decide⟩ : Fin 69) Y p q hY hp.pos hq.pos).mp h7
    norm_num [Decomp316c.regionData] at hi
    obtain ⟨hc1, hc2⟩ := rest_caps_of_raw hY hp.pos hq.pos hi.2.2.2
    exact ⟨hi.2.1.trans (Real.rpow_le_rpow_of_exponent_le hY.le (by norm_num)), hc1, hc2⟩
  · have hi := (GroupSplit548.regionIndex_eq_iff (⟨8, by decide⟩ : Fin 69) Y p q hY hp.pos hq.pos).mp h9
    norm_num [Decomp316c.regionData] at hi
    obtain ⟨hc1, hc2⟩ := rest_caps_of_raw hY hp.pos hq.pos hi.2.2.2
    exact ⟨hi.2.1.trans (Real.rpow_le_rpow_of_exponent_le hY.le (by norm_num)), hc1, hc2⟩
  · have hi := (GroupSplit548.regionIndex_eq_iff (⟨11, by decide⟩ : Fin 69) Y p q hY hp.pos hq.pos).mp h12
    norm_num [Decomp316c.regionData] at hi
    obtain ⟨hc1, hc2⟩ := rest_caps_of_raw hY hp.pos hq.pos hi.2.2.2
    exact ⟨hi.2.1.trans (Real.rpow_le_rpow_of_exponent_le hY.le (by norm_num)), hc1, hc2⟩
  · have hi := (GroupSplit548.regionIndex_eq_iff (⟨14, by decide⟩ : Fin 69) Y p q hY hp.pos hq.pos).mp h15
    norm_num [Decomp316c.regionData] at hi
    obtain ⟨hc1, hc2⟩ := rest_caps_of_raw hY hp.pos hq.pos hi.2.2.2
    exact ⟨hi.2.1.trans (Real.rpow_le_rpow_of_exponent_le hY.le (by norm_num)), hc1, hc2⟩

/-- Pages 284 and 285 remaining region formula: the weighted reciprocal triple prime sum
over the unselected pair domain. Below the middle boundary Lemma 20 gives 0.5617,
above it 0.5644, the same weights as Decomp578d.triplePrimeModel. -/
def triplePrimeModelRest (Y : ℝ) (n : ℕ) : ℝ :=
  (135 / 16) * ∑ pq ∈ pairDomain false Y n,
    ∑ r ∈ (range (n + 1)).filter (fun r : ℕ => r.Prime ∧
      Y ^ (16 / 135 : ℝ) ≤ (r : ℝ) ∧ (r : ℝ) < (pq.2 : ℝ)),
      (if (pq.1 : ℝ) * (pq.2 : ℝ) ^ (2 : ℕ) ≤ Y ^ (71 / 135 : ℝ)
        then 0.5617 else 0.5644) / ((pq.1 : ℝ) * (pq.2 : ℝ) * (r : ℝ))

/-- Jia page 262 Lemma 20 part ii on the upper branch of the triple sum. -/
private lemma rest_weight_le_high (h20 : type_of% lemma20_global_bounds) (w : ℝ → ℝ)
    (hw : ContinuousOn w (Set.Ici 1))
    (hi : ∀ u : ℝ, 1 ≤ u → u ≤ 2 → w u = 1 / u)
    (hr : ∀ u : ℝ, 2 ≤ u → u * w u = 1 + ∫ t in (1 : ℝ)..(u - 1), w t)
    {u : ℝ} (hu : 3 ≤ u) : w u ≤ 0.5644 :=
  (h20 w hw hi hr).1 u hu

/-- Jia page 262 Lemma 20 part iii on the lower branch of the triple sum. -/
private lemma rest_weight_le_sharp (h20 : type_of% lemma20_global_bounds) (w : ℝ → ℝ)
    (hw : ContinuousOn w (Set.Ici 1))
    (hi : ∀ u : ℝ, 1 ≤ u → u ≤ 2 → w u = 1 / u)
    (hr : ∀ u : ℝ, 2 ≤ u → u * w u = 1 + ∫ t in (1 : ℝ)..(u - 1), w t)
    {u : ℝ} (hu : 4 ≤ u) : w u ≤ 0.5617 :=
  (h20 w hw hi hr).2 u hu |>.2

/-- Jia page 284: below the middle boundary `p q ^ 2 ≤ Y^(71/135)` the argument is at
least four, so Lemma 20 part iii gives the sharper `0.5617` bound. -/
private lemma rest_argument_ge_four {Y p q r : ℝ} (hY : 1 < Y) (hp : 0 < p) (hq : 0 < q)
    (hr : 0 < r) (hrq : r < q) (hsmall : p * q ^ 2 ≤ Y ^ (71 / 135 : ℝ)) :
    4 ≤ Real.log (Y / (p * q * r)) / Real.log (Y ^ (16 / 135 : ℝ)) := by
  have hY0 : 0 < Y := by linarith
  have hlogY : 0 < Real.log Y := Real.log_pos hY
  have hgrowth : p * q * r < p * q ^ 2 := by
    calc p * q * r < p * q * q := by
          exact mul_lt_mul_of_pos_left hrq (by positivity)
      _ = p * q ^ 2 := by ring
  have hlt : Real.log (p * q * r) < Real.log (p * q ^ 2) :=
    Real.log_lt_log (by positivity) hgrowth
  have hsmall' : Real.log (p * q ^ 2) ≤ (71 / 135) * Real.log Y := by
    calc Real.log (p * q ^ 2) ≤ Real.log (Y ^ (71 / 135 : ℝ)) :=
          Real.log_le_log (by positivity) hsmall
      _ = (71 / 135) * Real.log Y := Real.log_rpow hY0 _
  have hlogpqr : Real.log (p * q * r) < (71 / 135) * Real.log Y := lt_of_lt_of_le hlt hsmall'
  have hsplit : Real.log (Y / (p * q * r)) = Real.log Y - Real.log (p * q * r) :=
    Real.log_div hY0.ne' (by positivity)
  have hlogα : Real.log (Y ^ (16 / 135 : ℝ)) = (16 / 135) * Real.log Y := Real.log_rpow hY0 _
  rw [hsplit, hlogα, le_div_iff₀ (by nlinarith)]
  nlinarith

/-- Page 285: on the unselected part of group five the source triple stays below
`Y^(769/1296)`, which is what puts the Buchstab argument above three. -/
private lemma rest_log_product_lt {Y p q r : ℝ} (hY : 1 < Y) (hp : 0 < p) (hq : 0 < q)
    (hr : 0 < r) (hrq : r < q) (hplow : (16 / 135) * Real.log Y < Real.log p)
    (hqhigh : Real.log q < -(29 / 48) * Real.log p + (89 / 288) * Real.log Y) :
    Real.log (p * q * r) < (769 / 1296) * Real.log Y := by
  have hlogr : Real.log r < Real.log q := Real.log_lt_log hr hrq
  have hlogpqr : Real.log (p * q * r) = Real.log p + (Real.log q + Real.log r) := by
    rw [Real.log_mul (mul_ne_zero hp.ne' hq.ne') hr.ne', Real.log_mul hp.ne' hq.ne']
    ring
  rw [hlogpqr]
  nlinarith

/-- Page 285: the triple `p q r` is below `Y^(769/1296)`. -/
private lemma rest_product_lt {Y p q r : ℝ} (hY : 1 < Y) (hp : 0 < p) (hq : 0 < q)
    (hr : 0 < r) (hrq : r < q) (hplow : (16 / 135) * Real.log Y < Real.log p)
    (hqhigh : Real.log q < -(29 / 48) * Real.log p + (89 / 288) * Real.log Y) :
    p * q * r < Y ^ (769 / 1296 : ℝ) := by
  have hY0 : (0 : ℝ) < Y := by linarith
  have hpos : (0 : ℝ) < p * q * r := by positivity
  have hYpos : (0 : ℝ) < Y ^ (769 / 1296 : ℝ) := Real.rpow_pos_of_pos hY0 _
  have hlog := rest_log_product_lt hY hp hq hr hrq hplow hqhigh
  have h3 : Real.log (p * q * r) < Real.log (Y ^ (769 / 1296 : ℝ)) := by
    rw [Real.log_rpow hY0]
    exact hlog
  have := Real.exp_lt_exp.mpr h3
  rwa [Real.exp_log hpos, Real.exp_log hYpos] at this

/-- Page 285: the Buchstab argument `log (Y/(p q r)) / log α` is strictly above three on
the unselected part of group five, so Lemma 20 part ii gives the `0.5644` bound. -/
private lemma rest_argument_gt_three {Y p q r : ℝ} (hY : 1 < Y) (hp : 0 < p) (hq : 0 < q)
    (hr : 0 < r) (hrq : r < q) (hplow : (16 / 135) * Real.log Y < Real.log p)
    (hqhigh : Real.log q < -(29 / 48) * Real.log p + (89 / 288) * Real.log Y) :
    3 < Real.log (Y / (p * q * r)) / Real.log (Y ^ (16 / 135 : ℝ)) := by
  have hY0 : 0 < Y := by linarith
  have hlogY : 0 < Real.log Y := Real.log_pos hY
  have hlog := rest_log_product_lt hY hp hq hr hrq hplow hqhigh
  have hkey : (769 / 1296 : ℝ) < 87 / 135 := by norm_num
  have hlt : Real.log (p * q * r) < (87 / 135) * Real.log Y := by
    have := mul_lt_mul_of_pos_right hkey hlogY
    linarith
  have hsplit : Real.log (Y / (p * q * r)) = Real.log Y - Real.log (p * q * r) :=
    Real.log_div hY0.ne' (by positivity)
  have hlogα : Real.log (Y ^ (16 / 135 : ℝ)) = (16 / 135) * Real.log Y := Real.log_rpow hY0 _
  rw [hsplit, hlogα, lt_div_iff₀ (by nlinarith)]
  nlinarith

/-- `tripleMass` on the unselected domain as the double sum of rescaled sieved counts,
with the vacuous `¬ r ∣ 1` condition removed. -/
private lemma rest_mass_eq_double_sum (Y : ℝ) (n : ℕ) :
    tripleMass true false 0 Y n (Y ^ (16 / 135 : ℝ)) (Y ^ (16 / 135 : ℝ))
      = ∑ pq ∈ pairDomain false Y n,
          ∑ r ∈ (range (n + 1)).filter (fun r : ℕ => r.Prime ∧
            Y ^ (16 / 135 : ℝ) ≤ (r : ℝ) ∧ (r : ℝ) < (pq.2 : ℝ)),
          ((sieved ((sourceSet true 0 Y n (pq.1 * pq.2)).filter (fun a => r ∣ a)) 1
            (Y ^ (16 / 135 : ℝ))).card : ℝ) := by
  simp only [tripleMass, tripleSieved, if_true]
  refine Finset.sum_congr rfl (fun pq _ => ?_)
  refine Finset.sum_congr ?_ (fun r _ => rfl)
  ext r
  simp only [mem_filter]
  constructor
  · intro ⟨hm, h1, h2, h3⟩
    exact ⟨hm, h1, h2, h3.1⟩
  · intro ⟨hm, h1, h2, h3⟩
    exact ⟨hm, h1, h2, h3, fun hd => by
      have h := Nat.dvd_one.mp hd
      have := h1.two_le
      omega⟩

/-- Rescaling by `d = p*q*r`: the count of source integers divisible by `d` and free of
prime factors below `α` is at most the sieved count at `t = Y/d`. -/
private lemma rest_rescale_card_le (Y : ℝ) (n : ℕ) {p q r : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hr : r.Prime) (hrq : r < q) (hqp : q < p) (hY : 0 < Y) :
    (sieved ((sourceSet true 0 Y n (p * q)).filter (fun a => r ∣ a)) 1 (Y ^ (16 / 135 : ℝ))).card
      ≤ (sieved (Ioc ⌊Y / ((p * q * r : ℕ) : ℝ)⌋₊
          ⌊2 * (Y / ((p * q * r : ℕ) : ℝ))⌋₊) 1 (Y ^ (16 / 135 : ℝ))).card := by
  set d : ℕ := p * q * r with hd
  set z : ℝ := Y ^ (16 / 135 : ℝ) with hz
  set s : Finset ℕ := sieved ((sourceSet true 0 Y n (p * q)).filter (fun a => r ∣ a)) 1 z with hs
  set t : Finset ℕ := sieved (Ioc ⌊Y / (d : ℝ)⌋₊ ⌊2 * (Y / (d : ℝ))⌋₊) 1 z with ht
  have hdpos : 0 < d := by
    rw [hd]
    exact Nat.mul_pos (Nat.mul_pos hp.pos hq.pos) hr.pos
  have hdR : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hdpos
  have hcop : Nat.Coprime (p * q) r := by
    rw [Nat.coprime_mul_iff_left]
    exact ⟨(Nat.coprime_primes hp hr).mpr (by omega), (Nat.coprime_primes hq hr).mpr (by omega)⟩
  have hdata : ∀ a ∈ s, (p * q) ∣ a ∧ r ∣ a ∧ Y < (a : ℝ) ∧ (a : ℝ) ≤ 2 * Y ∧
      (∀ p' : ℕ, p'.Prime → (p' : ℝ) < z → ¬ p' ∣ 1 → ¬ p' ∣ a) := by
    intro a ha
    rw [hs] at ha
    have h1 := mem_filter.mp ha
    have h2 := mem_filter.mp h1.1
    have h3 := mem_filter.mp h2.1
    have hwin : Y < (a : ℝ) ∧ (a : ℝ) ≤ 2 * Y := by simpa using h3.2.2
    exact ⟨h3.2.1, h2.2, hwin.1, hwin.2, h1.2⟩
  have hdvdD : ∀ a ∈ s, d ∣ a := by
    intro a ha
    obtain ⟨h1, h2, -, -, -⟩ := hdata a ha
    have := hcop.mul_dvd_of_dvd_of_dvd h1 h2
    simpa [hd] using this
  have hsub : s.image (fun a => a / d) ⊆ t := by
    intro m hm
    obtain ⟨a, ha, rfl⟩ := mem_image.mp hm
    obtain ⟨-, -, hlow, hhigh, hsieve⟩ := hdata a ha
    have hda := hdvdD a ha
    have hkey : (a / d) * d = a := Nat.div_mul_cancel hda
    have hkeyR : ((a / d : ℕ) : ℝ) * (d : ℝ) = (a : ℝ) := by exact_mod_cast hkey
    have hlowR : Y / (d : ℝ) < ((a / d : ℕ) : ℝ) := by
      rw [div_lt_iff₀ hdR, hkeyR]
      exact hlow
    have hfloor : ⌊Y / (d : ℝ)⌋₊ < a / d := by
      have h1 : ((⌊Y / (d : ℝ)⌋₊ : ℕ) : ℝ) ≤ Y / (d : ℝ) := Nat.floor_le (by positivity)
      have h2 : ((⌊Y / (d : ℝ)⌋₊ : ℕ) : ℝ) < ((a / d : ℕ) : ℝ) := lt_of_le_of_lt h1 hlowR
      exact_mod_cast h2
    have hhiR : ((a / d : ℕ) : ℝ) ≤ 2 * (Y / (d : ℝ)) := by
      have h2 : ((a / d : ℕ) : ℝ) * (d : ℝ) ≤ 2 * Y := by
        rw [hkeyR]
        exact hhigh
      have h3 : ((a / d : ℕ) : ℝ) ≤ 2 * Y / (d : ℝ) := (le_div_iff₀ hdR).mpr h2
      calc ((a / d : ℕ) : ℝ) ≤ 2 * Y / (d : ℝ) := h3
        _ = 2 * (Y / (d : ℝ)) := by ring
    have hlefloor : a / d ≤ ⌊2 * (Y / (d : ℝ))⌋₊ := Nat.le_floor hhiR
    rw [ht]
    refine mem_filter.mpr ⟨mem_Ioc.mpr ⟨hfloor, hlefloor⟩, ?_⟩
    intro p' hp' hlt hnot1 hpd
    exact hsieve p' hp' hlt hnot1 (hkey ▸ dvd_mul_of_dvd_left hpd d)
  have hinj : Set.InjOn (fun a => a / d) ↑s := by
    intro a ha b hb hab
    have hda := hdvdD a ha
    have hdb := hdvdD b hb
    calc a = (a / d) * d := (Nat.div_mul_cancel hda).symm
      _ = (b / d) * d := by rw [show a / d = b / d from hab]
      _ = b := Nat.div_mul_cancel hdb
  have hcard : s.card ≤ t.card := by
    calc s.card = (s.image (fun a => a / d)).card := (Finset.card_image_of_injOn hinj).symm
      _ ≤ t.card := Finset.card_le_card hsub
  simpa only [← hs, ← ht, ← hz] using hcard

/-- Page 285: the source pairs of the unselected part of group five all live in the two
prime windows `(Y^(16/135), Y^(17/54)]`. -/
private lemma rest_domain_facts {Y : ℝ} {n p q : ℕ} (hY : 1 < Y)
    (hmem : (p, q) ∈ pairDomain false Y n) :
    p.Prime ∧ Y ^ (16 / 135 : ℝ) < (p : ℝ) ∧ q.Prime ∧
      Y ^ (16 / 135 : ℝ) < (q : ℝ) ∧ (q : ℝ) < (p : ℝ) ∧
      (p : ℝ) ≤ Y ^ (17 / 54 : ℝ) ∧ (q : ℝ) < Y ^ (17 / 54 : ℝ) ∧
      Real.log (q : ℝ) < -(29 / 48) * Real.log (p : ℝ) + (89 / 288) * Real.log Y := by
  rw [pairDomain, mem_filter] at hmem
  simp only [Prod.fst, Prod.snd] at hmem
  obtain ⟨hpr, hαp, hsp, hqr, hαq, hqmin, hgrp, hdec, -⟩ := hmem.2
  have hne : Decomp316c.regionIndex Y p q ≠ 1 := by simpa using hdec
  obtain ⟨hpc, hqcap, hlogq⟩ := rest_domain_caps hY hgrp hne hpr hqr
  exact ⟨hpr, hαp, hqr, hαq, lt_of_lt_of_le hqmin (min_le_left _ _), hpc, hqcap, hlogq⟩

/-- Page 285 support: the window `(Y^(16/135), Y^(17/54)]` splits into two blocks whose
logarithms are within a factor two. -/
private lemma rest_window_split {Y : ℝ} (hY : 1 < Y) :
    Decomp588b.powerPrimes Y (16 / 135 - 0.0000001) (17 / 54) =
      Decomp588b.powerPrimes Y (16 / 135 - 0.0000001) (31 / 135) ∪
        Decomp588b.powerPrimes Y (31 / 135) (17 / 54) := by
  have h1 : ⌊Y ^ (16 / 135 - 0.0000001 : ℝ)⌋₊ ≤ ⌊Y ^ (31 / 135 : ℝ)⌋₊ :=
    Nat.floor_mono (Real.rpow_le_rpow_of_exponent_le hY.le (by norm_num))
  have h2 : ⌊Y ^ (31 / 135 : ℝ)⌋₊ ≤ ⌊Y ^ (17 / 54 : ℝ)⌋₊ :=
    Nat.floor_mono (Real.rpow_le_rpow_of_exponent_le hY.le (by norm_num))
  unfold Decomp588b.powerPrimes
  rw [← Finset.filter_union, Finset.Ioc_union_Ioc_eq_Ioc h1 h2]

/-- Page 285 support: the reciprocal prime sum over that window is at most twelve. -/
private lemma rest_window_bound {Y : ℝ} (hY : 1 < Y)
    (hlog1 : 28 ≤ (16 / 135 - 0.0000001) * Real.log Y)
    (hlog2 : 28 ≤ (31 / 135) * Real.log Y) :
    ∑ p ∈ Decomp588b.powerPrimes Y (16 / 135 - 0.0000001) (17 / 54), (1 : ℝ) / p ≤ 12 := by
  have hdisj : Disjoint (Decomp588b.powerPrimes Y (16 / 135 - 0.0000001) (31 / 135))
      (Decomp588b.powerPrimes Y (31 / 135) (17 / 54)) := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    simp only [Decomp588b.powerPrimes, mem_filter, mem_Ioc] at hx1 hx2
    omega
  rw [rest_window_split hY, Finset.sum_union hdisj]
  have hb1 : ∑ p ∈ Decomp588b.powerPrimes Y (16 / 135 - 0.0000001) (31 / 135),
      (1 : ℝ) / p ≤ 6 :=
    Decomp588c.power_prime_sum_le_six (Y := Y) (a := 16 / 135 - 0.0000001)
      (b := 31 / 135) hY (by norm_num) (by norm_num) hlog1
  have hb2 : ∑ p ∈ Decomp588b.powerPrimes Y (31 / 135) (17 / 54), (1 : ℝ) / p ≤ 6 :=
    Decomp588c.power_prime_sum_le_six (Y := Y) (a := 31 / 135) (b := 17 / 54) hY
      (by norm_num) (by norm_num) hlog2
  linarith

/-- Page 285 support: the reciprocal triple sum over the unselected domain is bounded by
an absolute constant. -/
private lemma rest_domain_recip_le {Y : ℝ} {n : ℕ} (hY : 1 < Y)
    (hW : ∑ p ∈ Decomp588b.powerPrimes Y (16 / 135 - 0.0000001) (17 / 54),
      (1 : ℝ) / p ≤ 12) :
    ∑ pq ∈ pairDomain false Y n,
        ∑ r ∈ (range (n + 1)).filter (fun r : ℕ => r.Prime ∧
          Y ^ (16 / 135 : ℝ) ≤ (r : ℝ) ∧ (r : ℝ) < (pq.2 : ℝ)),
        1 / ((pq.1 : ℝ) * (pq.2 : ℝ) * (r : ℝ)) ≤ 1728 := by
  have hY0 : (0 : ℝ) < Y := by linarith
  have hlow : Y ^ (16 / 135 - 0.0000001 : ℝ) < Y ^ (16 / 135 : ℝ) :=
    Real.rpow_lt_rpow_of_exponent_lt hY (by norm_num)
  have hpmem : ∀ pq ∈ pairDomain false Y n,
      pq.1 ∈ Decomp588b.powerPrimes Y (16 / 135 - 0.0000001) (17 / 54) ∧
        pq.2 ∈ Decomp588b.powerPrimes Y (16 / 135 - 0.0000001) (17 / 54) := by
    intro pq hpq
    obtain ⟨hpr, hαp, hqr, hαq, hqp, hpc, hqcap, hlogq⟩ := rest_domain_facts hY hpq
    refine ⟨(Decomp588b.mem_powerPrimes (by linarith) pq.1).mpr
        ⟨hpr, lt_trans hlow hαp, hpc⟩,
      (Decomp588b.mem_powerPrimes (by linarith) pq.2).mpr
        ⟨hqr, lt_trans hlow hαq, le_of_lt hqcap⟩⟩
  have hsub_r : ∀ pq ∈ pairDomain false Y n,
      (range (n + 1)).filter (fun r : ℕ => r.Prime ∧ Y ^ (16 / 135 : ℝ) ≤ (r : ℝ) ∧
        (r : ℝ) < (pq.2 : ℝ)) ⊆
        Decomp588b.powerPrimes Y (16 / 135 - 0.0000001) (17 / 54) := by
    intro pq hpq r hr
    obtain ⟨-, -, -, -, -, -, hqcap, -⟩ := rest_domain_facts hY hpq
    obtain ⟨-, hrr, hαr, hrq⟩ := mem_filter.mp hr
    have hup : (r : ℝ) < Y ^ (17 / 54 : ℝ) := lt_trans hrq hqcap
    exact (Decomp588b.mem_powerPrimes (by linarith) r).mpr
      ⟨hrr, lt_of_lt_of_le hlow hαr, le_of_lt hup⟩
  have hstepA : ∀ pq ∈ pairDomain false Y n,
      ∑ r ∈ (range (n + 1)).filter (fun r : ℕ => r.Prime ∧
        Y ^ (16 / 135 : ℝ) ≤ (r : ℝ) ∧ (r : ℝ) < (pq.2 : ℝ)), (1 : ℝ) / (r : ℝ) ≤ 12 := by
    intro pq hpq
    exact le_trans (Finset.sum_le_sum_of_subset_of_nonneg (hsub_r pq hpq)
      (fun x _ _ => by positivity)) hW
  have hstepB : ∑ pq ∈ pairDomain false Y n,
        ∑ r ∈ (range (n + 1)).filter (fun r : ℕ => r.Prime ∧
          Y ^ (16 / 135 : ℝ) ≤ (r : ℝ) ∧ (r : ℝ) < (pq.2 : ℝ)),
        1 / ((pq.1 : ℝ) * (pq.2 : ℝ) * (r : ℝ))
      = ∑ pq ∈ pairDomain false Y n, (1 / ((pq.1 : ℝ) * (pq.2 : ℝ))) *
          ∑ r ∈ (range (n + 1)).filter (fun r : ℕ => r.Prime ∧
            Y ^ (16 / 135 : ℝ) ≤ (r : ℝ) ∧ (r : ℝ) < (pq.2 : ℝ)), (1 : ℝ) / (r : ℝ) := by
    refine Finset.sum_congr rfl (fun pq _ => ?_)
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun r _ => ?_)
    field_simp
    try ring
  have hstepC : ∑ pq ∈ pairDomain false Y n, (1 / ((pq.1 : ℝ) * (pq.2 : ℝ))) *
        ∑ r ∈ (range (n + 1)).filter (fun r : ℕ => r.Prime ∧
          Y ^ (16 / 135 : ℝ) ≤ (r : ℝ) ∧ (r : ℝ) < (pq.2 : ℝ)), (1 : ℝ) / (r : ℝ)
      ≤ ∑ pq ∈ pairDomain false Y n, (1 / ((pq.1 : ℝ) * (pq.2 : ℝ))) * 12 := by
    refine Finset.sum_le_sum (fun pq hpq => ?_)
    obtain ⟨hpr, -, hqr, -, -, -, -, -⟩ := rest_domain_facts hY hpq
    have h1 : (0 : ℝ) < (pq.1 : ℝ) := by exact_mod_cast hpr.pos
    have h2 : (0 : ℝ) < (pq.2 : ℝ) := by exact_mod_cast hqr.pos
    exact mul_le_mul_of_nonneg_left (hstepA pq hpq) (by positivity)
  have hpair : ∑ pq ∈ pairDomain false Y n, (1 / ((pq.1 : ℝ) * (pq.2 : ℝ))) ≤ 12 * 12 := by
    have hsubp : pairDomain false Y n ⊆
        Decomp588b.powerPrimes Y (16 / 135 - 0.0000001) (17 / 54) ×ˢ
          Decomp588b.powerPrimes Y (16 / 135 - 0.0000001) (17 / 54) := by
      intro pq hpq
      exact mem_product.mpr (hpmem pq hpq)
    have h1 : ∑ pq ∈ pairDomain false Y n, (1 / ((pq.1 : ℝ) * (pq.2 : ℝ)))
        ≤ ∑ pq ∈ Decomp588b.powerPrimes Y (16 / 135 - 0.0000001) (17 / 54) ×ˢ
            Decomp588b.powerPrimes Y (16 / 135 - 0.0000001) (17 / 54),
            (1 / ((pq.1 : ℝ) * (pq.2 : ℝ))) :=
      Finset.sum_le_sum_of_subset_of_nonneg hsubp (fun x _ _ => by positivity)
    have h2 : ∑ pq ∈ Decomp588b.powerPrimes Y (16 / 135 - 0.0000001) (17 / 54) ×ˢ
            Decomp588b.powerPrimes Y (16 / 135 - 0.0000001) (17 / 54),
            (1 / ((pq.1 : ℝ) * (pq.2 : ℝ)))
        = (∑ p ∈ Decomp588b.powerPrimes Y (16 / 135 - 0.0000001) (17 / 54), (1 : ℝ) / p) *
          ∑ q ∈ Decomp588b.powerPrimes Y (16 / 135 - 0.0000001) (17 / 54), (1 : ℝ) / q := by
      rw [Finset.sum_product]
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl (fun p _ => ?_)
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun q _ => ?_)
      simp only [Prod.fst, Prod.snd]
      field_simp
      try ring
    calc ∑ pq ∈ pairDomain false Y n, (1 / ((pq.1 : ℝ) * (pq.2 : ℝ)))
        ≤ ∑ pq ∈ Decomp588b.powerPrimes Y (16 / 135 - 0.0000001) (17 / 54) ×ˢ
            Decomp588b.powerPrimes Y (16 / 135 - 0.0000001) (17 / 54),
            (1 / ((pq.1 : ℝ) * (pq.2 : ℝ))) := h1
      _ = _ := h2
      _ ≤ 12 * 12 := by
          have h0 : (0 : ℝ) ≤ ∑ p ∈ Decomp588b.powerPrimes Y (16 / 135 - 0.0000001) (17 / 54),
              (1 : ℝ) / p := Finset.sum_nonneg (fun p _ => by positivity)
          nlinarith [hW, h0]
  calc ∑ pq ∈ pairDomain false Y n,
        ∑ r ∈ (range (n + 1)).filter (fun r : ℕ => r.Prime ∧
          Y ^ (16 / 135 : ℝ) ≤ (r : ℝ) ∧ (r : ℝ) < (pq.2 : ℝ)),
        1 / ((pq.1 : ℝ) * (pq.2 : ℝ) * (r : ℝ))
      = _ := hstepB
    _ ≤ ∑ pq ∈ pairDomain false Y n, (1 / ((pq.1 : ℝ) * (pq.2 : ℝ))) * 12 := hstepC
    _ = 12 * ∑ pq ∈ pairDomain false Y n, (1 / ((pq.1 : ℝ) * (pq.2 : ℝ))) := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl (fun pq _ => by ring)
    _ ≤ 12 * (12 * 12) := mul_le_mul_of_nonneg_left hpair (by norm_num)
    _ ≤ 1728 := by norm_num

/-- Jia page 284: the per-term bound on one source triple over the unselected domain.
Lemma 21 at `t = Y/(p q r)`, `z = α`, with the Lemma 20 constant branch. -/
private lemma rest_term_le {Y : ℝ} {n p q r : ℕ} {w : ℝ → ℝ} {T0 Z0 η₁ : ℝ}
    (h20 : type_of% lemma20_global_bounds) (hw : ContinuousOn w (Set.Ici 1))
    (hi : ∀ u : ℝ, 1 ≤ u → u ≤ 2 → w u = 1 / u)
    (hrec : ∀ u : ℝ, 2 ≤ u → u * w u = 1 + ∫ t in (1 : ℝ)..(u - 1), w t)
    (h21 : ∀ t z : ℝ, T0 ≤ t → Z0 ≤ z → z ≤ t →
      |((sieved (Ioc ⌊t⌋₊ ⌊2 * t⌋₊) 1 z).card : ℝ) -
          w (Real.log t / Real.log z) * (t / Real.log z)| ≤ η₁ * (t / Real.log z))
    (hη : 0 < η₁)
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (hrq : r < q) (hqp : q < p) (hY : 1 < Y)
    (hplow : (16 / 135) * Real.log Y < Real.log (p : ℝ))
    (hqhigh : Real.log (q : ℝ) < -(29 / 48) * Real.log (p : ℝ) + (89 / 288) * Real.log Y)
    (hT : T0 ≤ Y / ((p * q * r : ℕ) : ℝ))
    (hZ : Z0 ≤ Y ^ (16 / 135 : ℝ))
    (hzt : Y ^ (16 / 135 : ℝ) ≤ Y / ((p * q * r : ℕ) : ℝ)) :
    ((sieved ((sourceSet true 0 Y n (p * q)).filter (fun a => r ∣ a)) 1
        (Y ^ (16 / 135 : ℝ))).card : ℝ)
      ≤ (if (p : ℝ) * (q : ℝ) ^ 2 ≤ Y ^ (71 / 135 : ℝ) then (0.5617 : ℝ) else 0.5644) *
          (Y / ((p * q * r : ℕ) : ℝ) / Real.log (Y ^ (16 / 135 : ℝ)))
        + η₁ * (Y / ((p * q * r : ℕ) : ℝ) / Real.log (Y ^ (16 / 135 : ℝ))) := by
  have hY0 : 0 < Y := by linarith
  have hlogY : 0 < Real.log Y := Real.log_pos hY
  have hαpos : (0 : ℝ) < Y ^ (16 / 135 : ℝ) := Real.rpow_pos_of_pos hY0 _
  have hz0 : (0 : ℝ) < Real.log (Y ^ (16 / 135 : ℝ)) := by
    rw [Real.log_rpow hY0]
    positivity
  have hTnn : (0 : ℝ) ≤ Y / ((p * q * r : ℕ) : ℝ) / Real.log (Y ^ (16 / 135 : ℝ)) := by
    apply div_nonneg
    · positivity
    · exact hz0.le
  have hres := rest_rescale_card_le Y n hp hq hr hrq hqp hY0
  have h21' := h21 (Y / ((p * q * r : ℕ) : ℝ)) (Y ^ (16 / 135 : ℝ)) hT hZ hzt
  have hkey : ((sieved (Ioc ⌊Y / ((p * q * r : ℕ) : ℝ)⌋₊
        ⌊2 * (Y / ((p * q * r : ℕ) : ℝ))⌋₊) 1 (Y ^ (16 / 135 : ℝ))).card : ℝ)
      ≤ w (Real.log (Y / ((p * q * r : ℕ) : ℝ)) / Real.log (Y ^ (16 / 135 : ℝ))) *
          (Y / ((p * q * r : ℕ) : ℝ) / Real.log (Y ^ (16 / 135 : ℝ)))
        + η₁ * (Y / ((p * q * r : ℕ) : ℝ) / Real.log (Y ^ (16 / 135 : ℝ))) := by
    have h := (abs_le.mp h21').2
    linarith
  have hcast : ((p * q * r : ℕ) : ℝ) = (p : ℝ) * (q : ℝ) * (r : ℝ) := by push_cast; ring
  have hpq' : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.pos
  have hqq' : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq.pos
  have hrr' : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hr.pos
  have hqrlt : (r : ℝ) < (q : ℝ) := by exact_mod_cast hrq
  have hqplt : (q : ℝ) < (p : ℝ) := by exact_mod_cast hqp
  have hc : w (Real.log (Y / ((p * q * r : ℕ) : ℝ)) / Real.log (Y ^ (16 / 135 : ℝ))) ≤
      (if (p : ℝ) * (q : ℝ) ^ 2 ≤ Y ^ (71 / 135 : ℝ) then (0.5617 : ℝ) else 0.5644) := by
    split_ifs with hsmall
    · rw [hcast]
      exact rest_weight_le_sharp h20 w hw hi hrec
        (rest_argument_ge_four hY hpq' hqq' hrr' hqrlt hsmall)
    · rw [hcast]
      exact rest_weight_le_high h20 w hw hi hrec
        (le_of_lt (rest_argument_gt_three hY hpq' hqq' hrr' hqrlt hplow hqhigh))
  calc ((sieved ((sourceSet true 0 Y n (p * q)).filter (fun a => r ∣ a)) 1
        (Y ^ (16 / 135 : ℝ))).card : ℝ)
      ≤ ((sieved (Ioc ⌊Y / ((p * q * r : ℕ) : ℝ)⌋₊
          ⌊2 * (Y / ((p * q * r : ℕ) : ℝ))⌋₊) 1 (Y ^ (16 / 135 : ℝ))).card : ℝ) := by
        exact_mod_cast hres
    _ ≤ w (Real.log (Y / ((p * q * r : ℕ) : ℝ)) / Real.log (Y ^ (16 / 135 : ℝ))) *
          (Y / ((p * q * r : ℕ) : ℝ) / Real.log (Y ^ (16 / 135 : ℝ)))
        + η₁ * (Y / ((p * q * r : ℕ) : ℝ) / Real.log (Y ^ (16 / 135 : ℝ))) := hkey
    _ ≤ (if (p : ℝ) * (q : ℝ) ^ 2 ≤ Y ^ (71 / 135 : ℝ) then (0.5617 : ℝ) else 0.5644) *
          (Y / ((p * q * r : ℕ) : ℝ) / Real.log (Y ^ (16 / 135 : ℝ)))
        + η₁ * (Y / ((p * q * r : ℕ) : ℝ) / Real.log (Y ^ (16 / 135 : ℝ))) := by
        have := mul_le_mul_of_nonneg_right hc hTnn
        linarith

/-- Jia page 284: on the source domain the triple `p q r` sits below `Y^(769/1296)`, so
the rescaled variable `t = Y/(p q r)` exceeds `Y^(527/1296)` and `α`. -/
private lemma rest_log_low {Y : ℝ} {p : ℕ} (hY : 1 < Y) (h : Y ^ (16 / 135 : ℝ) < (p : ℝ)) :
    (16 / 135) * Real.log Y < Real.log (p : ℝ) := by
  have hY0 : (0 : ℝ) < Y := by linarith
  have hl := Real.log_lt_log (Real.rpow_pos_of_pos hY0 _) h
  rwa [Real.log_rpow hY0] at hl

/-- Jia pages 284 and 285: the model triple comparison on the unselected domain,
assembled from Lemma 21, the Lemma 20 constant branch and the uniform reciprocal bound. -/
private lemma rest_mass_le_model {Y : ℝ} {n : ℕ} {w : ℝ → ℝ} {T0 Z0 η₁ C η : ℝ}
    (h20 : type_of% lemma20_global_bounds) (hw : ContinuousOn w (Set.Ici 1))
    (hi : ∀ u : ℝ, 1 ≤ u → u ≤ 2 → w u = 1 / u)
    (hrec : ∀ u : ℝ, 2 ≤ u → u * w u = 1 + ∫ t in (1 : ℝ)..(u - 1), w t)
    (h21 : ∀ t z : ℝ, T0 ≤ t → Z0 ≤ z → z ≤ t →
      |((sieved (Ioc ⌊t⌋₊ ⌊2 * t⌋₊) 1 z).card : ℝ) -
          w (Real.log t / Real.log z) * (t / Real.log z)| ≤ η₁ * (t / Real.log z))
    (hη₁ : 0 < η₁) (hη : 0 < η)
    (hbudget : η₁ * (135 / 16) * C ≤ η)
    (hC : ∑ pq ∈ pairDomain false Y n,
        ∑ r ∈ (range (n + 1)).filter (fun r : ℕ => r.Prime ∧
          Y ^ (16 / 135 : ℝ) ≤ (r : ℝ) ∧ (r : ℝ) < (pq.2 : ℝ)),
        1 / ((pq.1 : ℝ) * (pq.2 : ℝ) * (r : ℝ)) ≤ C)
    (hY : 1 < Y) (hT : T0 ≤ Y ^ (527 / 1296 : ℝ)) (hZ : Z0 ≤ Y ^ (16 / 135 : ℝ)) :
    tripleMass true false 0 Y n (Y ^ (16 / 135 : ℝ)) (Y ^ (16 / 135 : ℝ))
      ≤ (triplePrimeModelRest Y n + η) * (Y / Real.log Y) := by
  have hY0 : (0 : ℝ) < Y := by linarith
  have hlogY : 0 < Real.log Y := Real.log_pos hY
  rw [rest_mass_eq_double_sum]
  set α : ℝ := Y ^ (16 / 135 : ℝ) with hαdef
  have hYα0 : (0 : ℝ) ≤ Y / Real.log α := by
    have hlogα : Real.log α = (16 / 135) * Real.log Y := by rw [hαdef, Real.log_rpow hY0]
    have : 0 < Real.log α := by rw [hlogα]; positivity
    positivity
  have hbig : ∀ pq ∈ pairDomain false Y n,
      ∀ r ∈ (range (n + 1)).filter (fun r : ℕ => r.Prime ∧
        α ≤ (r : ℝ) ∧ (r : ℝ) < (pq.2 : ℝ)),
      Y ^ (527 / 1296 : ℝ) < Y / ((pq.1 * pq.2 * r : ℕ) : ℝ) := by
    intro pq hpq r hr
    obtain ⟨hpr, hαp, hqr, hαq, hqp, hpc, hqcap, hlogq⟩ := rest_domain_facts hY hpq
    obtain ⟨-, hrr, hαr, hrq⟩ := mem_filter.mp hr
    have hdlt := rest_product_lt (p := (pq.1 : ℝ)) (q := (pq.2 : ℝ)) (r := (r : ℝ))
      hY (by exact_mod_cast hpr.pos) (by exact_mod_cast hqr.pos)
      (by exact_mod_cast hrr.pos) (by exact_mod_cast hrq) (rest_log_low hY hαp) hlogq
    have hdpos : (0 : ℝ) < ((pq.1 * pq.2 * r : ℕ) : ℝ) := by
      have h0 : 0 < pq.1 * pq.2 * r := Nat.mul_pos (Nat.mul_pos hpr.pos hqr.pos) hrr.pos
      exact_mod_cast h0
    have hαpos : (0 : ℝ) < Y ^ (527 / 1296 : ℝ) := Real.rpow_pos_of_pos hY0 _
    rw [lt_div_iff₀ hdpos]
    have hcast : ((pq.1 * pq.2 * r : ℕ) : ℝ) = (pq.1 : ℝ) * (pq.2 : ℝ) * (r : ℝ) := by
      push_cast; ring
    rw [hcast]
    have hsplit : Y = Y ^ (527 / 1296 : ℝ) * Y ^ (769 / 1296 : ℝ) := by
      rw [← Real.rpow_add hY0]
      norm_num
    conv_rhs => rw [hsplit]
    exact mul_lt_mul_of_pos_left hdlt hαpos
  have hterm : ∀ pq ∈ pairDomain false Y n,
      ∀ r ∈ (range (n + 1)).filter (fun r : ℕ => r.Prime ∧
        α ≤ (r : ℝ) ∧ (r : ℝ) < (pq.2 : ℝ)),
      ((sieved ((sourceSet true 0 Y n (pq.1 * pq.2)).filter (fun a => r ∣ a)) 1 α).card : ℝ)
        ≤ (if (pq.1 : ℝ) * (pq.2 : ℝ) ^ 2 ≤ Y ^ (71 / 135 : ℝ) then (0.5617 : ℝ) else 0.5644) *
            (Y / ((pq.1 * pq.2 * r : ℕ) : ℝ) / Real.log α)
          + η₁ * (Y / ((pq.1 * pq.2 * r : ℕ) : ℝ) / Real.log α) := by
    intro pq hpq r hr
    obtain ⟨hpr, hαp, hqr, hαq, hqp, hpc, hqcap, hlogq⟩ := rest_domain_facts hY hpq
    obtain ⟨-, hrr, hαr, hrq⟩ := mem_filter.mp hr
    have hpα : Y ^ (16 / 135 : ℝ) < (pq.1 : ℝ) := hαp
    have hbig' := hbig pq hpq r hr
    have hzt : α ≤ Y / ((pq.1 * pq.2 * r : ℕ) : ℝ) := by
      refine le_trans ?_ hbig'.le
      rw [hαdef]
      exact Real.rpow_le_rpow_of_exponent_le hY.le (by norm_num)
    exact rest_term_le h20 hw hi hrec h21 hη₁ hpr hqr hrr (by exact_mod_cast hrq)
      (by exact_mod_cast hqp) hY (rest_log_low hY hpα) hlogq
      (le_trans hT hbig'.le) hZ hzt
  have hstep1 : ∑ pq ∈ pairDomain false Y n,
        ∑ r ∈ (range (n + 1)).filter (fun r : ℕ => r.Prime ∧
          α ≤ (r : ℝ) ∧ (r : ℝ) < (pq.2 : ℝ)),
          ((sieved ((sourceSet true 0 Y n (pq.1 * pq.2)).filter (fun a => r ∣ a)) 1 α).card : ℝ)
      ≤ ∑ pq ∈ pairDomain false Y n,
        ∑ r ∈ (range (n + 1)).filter (fun r : ℕ => r.Prime ∧
          α ≤ (r : ℝ) ∧ (r : ℝ) < (pq.2 : ℝ)),
          ((if (pq.1 : ℝ) * (pq.2 : ℝ) ^ 2 ≤ Y ^ (71 / 135 : ℝ) then (0.5617 : ℝ) else 0.5644) *
              (Y / ((pq.1 * pq.2 * r : ℕ) : ℝ) / Real.log α)
            + η₁ * (Y / ((pq.1 * pq.2 * r : ℕ) : ℝ) / Real.log α)) :=
    Finset.sum_le_sum (fun pq hpq => Finset.sum_le_sum (fun r hr => hterm pq hpq r hr))
  have hstep2 : ∑ pq ∈ pairDomain false Y n,
        ∑ r ∈ (range (n + 1)).filter (fun r : ℕ => r.Prime ∧
          α ≤ (r : ℝ) ∧ (r : ℝ) < (pq.2 : ℝ)),
          ((if (pq.1 : ℝ) * (pq.2 : ℝ) ^ 2 ≤ Y ^ (71 / 135 : ℝ) then (0.5617 : ℝ) else 0.5644) *
              (Y / ((pq.1 * pq.2 * r : ℕ) : ℝ) / Real.log α)
            + η₁ * (Y / ((pq.1 * pq.2 * r : ℕ) : ℝ) / Real.log α))
      = (Y / Real.log α) * ∑ pq ∈ pairDomain false Y n,
        ∑ r ∈ (range (n + 1)).filter (fun r : ℕ => r.Prime ∧
          α ≤ (r : ℝ) ∧ (r : ℝ) < (pq.2 : ℝ)),
          ((if (pq.1 : ℝ) * (pq.2 : ℝ) ^ 2 ≤ Y ^ (71 / 135 : ℝ) then (0.5617 : ℝ) else 0.5644) + η₁) /
            ((pq.1 : ℝ) * (pq.2 : ℝ) * (r : ℝ)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun pq _ => ?_)
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun r _ => ?_)
    have hcast : ((pq.1 * pq.2 * r : ℕ) : ℝ) = (pq.1 : ℝ) * (pq.2 : ℝ) * (r : ℝ) := by
      push_cast; ring
    rw [hcast]
    field_simp
    try ring
  have hstep3 : ∑ pq ∈ pairDomain false Y n,
        ∑ r ∈ (range (n + 1)).filter (fun r : ℕ => r.Prime ∧
          α ≤ (r : ℝ) ∧ (r : ℝ) < (pq.2 : ℝ)),
          ((if (pq.1 : ℝ) * (pq.2 : ℝ) ^ 2 ≤ Y ^ (71 / 135 : ℝ) then (0.5617 : ℝ) else 0.5644) + η₁) /
            ((pq.1 : ℝ) * (pq.2 : ℝ) * (r : ℝ))
      = (∑ pq ∈ pairDomain false Y n,
            ∑ r ∈ (range (n + 1)).filter (fun r : ℕ => r.Prime ∧
              α ≤ (r : ℝ) ∧ (r : ℝ) < (pq.2 : ℝ)),
              (if (pq.1 : ℝ) * (pq.2 : ℝ) ^ 2 ≤ Y ^ (71 / 135 : ℝ) then (0.5617 : ℝ) else 0.5644) /
                ((pq.1 : ℝ) * (pq.2 : ℝ) * (r : ℝ)))
        + η₁ * (∑ pq ∈ pairDomain false Y n,
            ∑ r ∈ (range (n + 1)).filter (fun r : ℕ => r.Prime ∧
              α ≤ (r : ℝ) ∧ (r : ℝ) < (pq.2 : ℝ)),
              1 / ((pq.1 : ℝ) * (pq.2 : ℝ) * (r : ℝ))) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun pq _ => ?_)
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun r _ => ?_)
    field_simp
    try ring
  have hmodel : (∑ pq ∈ pairDomain false Y n,
        ∑ r ∈ (range (n + 1)).filter (fun r : ℕ => r.Prime ∧
          α ≤ (r : ℝ) ∧ (r : ℝ) < (pq.2 : ℝ)),
          (if (pq.1 : ℝ) * (pq.2 : ℝ) ^ 2 ≤ Y ^ (71 / 135 : ℝ) then (0.5617 : ℝ) else 0.5644) /
            ((pq.1 : ℝ) * (pq.2 : ℝ) * (r : ℝ)))
      = triplePrimeModelRest Y n * (16 / 135) := by
    have hdef : triplePrimeModelRest Y n = (135 / 16) * ∑ pq ∈ pairDomain false Y n,
        ∑ r ∈ (range (n + 1)).filter (fun r : ℕ => r.Prime ∧
          α ≤ (r : ℝ) ∧ (r : ℝ) < (pq.2 : ℝ)),
          (if (pq.1 : ℝ) * (pq.2 : ℝ) ^ 2 ≤ Y ^ (71 / 135 : ℝ) then (0.5617 : ℝ) else 0.5644) /
            ((pq.1 : ℝ) * (pq.2 : ℝ) * (r : ℝ)) := rfl
    rw [hdef]
    ring
  have hYα : Y / Real.log α = (135 / 16) * (Y / Real.log Y) := by
    have hlogα : Real.log α = (16 / 135) * Real.log Y := by rw [hαdef, Real.log_rpow hY0]
    rw [hlogα]
    field_simp
    try ring
  have hYY : (0 : ℝ) ≤ Y / Real.log Y := by positivity
  calc ∑ pq ∈ pairDomain false Y n,
          ∑ r ∈ (range (n + 1)).filter (fun r : ℕ => r.Prime ∧
            α ≤ (r : ℝ) ∧ (r : ℝ) < (pq.2 : ℝ)),
            ((sieved ((sourceSet true 0 Y n (pq.1 * pq.2)).filter (fun a => r ∣ a)) 1 α).card : ℝ)
      ≤ ∑ pq ∈ pairDomain false Y n,
        ∑ r ∈ (range (n + 1)).filter (fun r : ℕ => r.Prime ∧
          α ≤ (r : ℝ) ∧ (r : ℝ) < (pq.2 : ℝ)),
          ((if (pq.1 : ℝ) * (pq.2 : ℝ) ^ 2 ≤ Y ^ (71 / 135 : ℝ) then (0.5617 : ℝ) else 0.5644) *
              (Y / ((pq.1 * pq.2 * r : ℕ) : ℝ) / Real.log α)
            + η₁ * (Y / ((pq.1 * pq.2 * r : ℕ) : ℝ) / Real.log α)) := hstep1
    _ = (Y / Real.log α) * ∑ pq ∈ pairDomain false Y n,
          ∑ r ∈ (range (n + 1)).filter (fun r : ℕ => r.Prime ∧
            α ≤ (r : ℝ) ∧ (r : ℝ) < (pq.2 : ℝ)),
            ((if (pq.1 : ℝ) * (pq.2 : ℝ) ^ 2 ≤ Y ^ (71 / 135 : ℝ) then (0.5617 : ℝ) else 0.5644) + η₁) /
              ((pq.1 : ℝ) * (pq.2 : ℝ) * (r : ℝ)) := hstep2
    _ = (Y / Real.log α) * ((∑ pq ∈ pairDomain false Y n,
            ∑ r ∈ (range (n + 1)).filter (fun r : ℕ => r.Prime ∧
              α ≤ (r : ℝ) ∧ (r : ℝ) < (pq.2 : ℝ)),
              (if (pq.1 : ℝ) * (pq.2 : ℝ) ^ 2 ≤ Y ^ (71 / 135 : ℝ) then (0.5617 : ℝ) else 0.5644) /
                ((pq.1 : ℝ) * (pq.2 : ℝ) * (r : ℝ)))
        + η₁ * (∑ pq ∈ pairDomain false Y n,
            ∑ r ∈ (range (n + 1)).filter (fun r : ℕ => r.Prime ∧
              α ≤ (r : ℝ) ∧ (r : ℝ) < (pq.2 : ℝ)),
              1 / ((pq.1 : ℝ) * (pq.2 : ℝ) * (r : ℝ)))) := by rw [hstep3]
    _ ≤ (Y / Real.log α) * (triplePrimeModelRest Y n * (16 / 135) + η₁ * C) := by
        refine mul_le_mul_of_nonneg_left ?_ hYα0
        rw [hmodel]
        have hml := mul_le_mul_of_nonneg_left hC hη₁.le
        linarith
    _ ≤ (triplePrimeModelRest Y n + η) * (Y / Real.log Y) := by
        rw [hYα]
        have heq : (135 / 16) * (Y / Real.log Y) *
              (triplePrimeModelRest Y n * (16 / 135) + η₁ * C)
            = triplePrimeModelRest Y n * (Y / Real.log Y) +
              η₁ * (135 / 16) * C * (Y / Real.log Y) := by
          ring
        rw [heq]
        have hb : η₁ * (135 / 16) * C * (Y / Real.log Y) ≤ η * (Y / Real.log Y) :=
          mul_le_mul_of_nonneg_right hbudget hYY
        have hfin : triplePrimeModelRest Y n * (Y / Real.log Y) + η * (Y / Real.log Y)
            = (triplePrimeModelRest Y n + η) * (Y / Real.log Y) := by ring
        linarith

/-- LEAF: Jia page 284 after display 63 transferred to the page 285 remaining regions, the model triple count to prime sum comparison. MEDIUM.
CONDITIONAL ON the explicit Buchstab existence, Lemma 20 and Lemma 21 inputs.
The argument ranges are Geometry565.triple_four_argument and
Geometry565.triple_three_remainder_argument. Only individual rough counts are replaced. -/
theorem triple_rough_upper_rest
    (hex : type_of% buchstab_solution)
    (h20 : type_of% lemma20_global_bounds)
    (h21 : type_of% lemma21_rough_asymptotic) :
    ∀ η : ℝ, 0 < η → ∃ Y₀ : ℝ, ∀ Y : ℝ, Y₀ ≤ Y →
      ∀ n : ℕ, 2 * Y ≤ (n : ℝ) →
        tripleMass true false 0 Y n (Y ^ (16 / 135 : ℝ)) (Y ^ (16 / 135 : ℝ)) ≤
          (triplePrimeModelRest Y n + η) * (Y / log Y) := by
  intro η hη
  obtain ⟨w, hw, hi, hrec⟩ := hex
  set η₁ : ℝ := η / ((135 / 16) * (1729 : ℝ)) with hη₁def
  have hη₁ : 0 < η₁ := by rw [hη₁def]; positivity
  obtain ⟨T0, Z0, hT0, hZ0, h21'⟩ := h21 w hw hi hrec η₁ hη₁
  have hbudget : η₁ * (135 / 16) * 1728 ≤ η := by
    have h1 : η₁ * (135 / 16) = η / 1729 := by
      rw [hη₁def]
      field_simp
    rw [h1, div_mul_eq_mul_div, div_le_iff₀ (by norm_num : (0 : ℝ) < 1729)]
    nlinarith
  refine ⟨max 4 (max (Real.exp 300) (max (T0 ^ (1296 / 527 : ℝ) + 1)
    (Z0 ^ (135 / 16 : ℝ) + 1))), ?_⟩
  intro Y hYle n hn
  have hY : 1 < Y := by
    have h4 : (4 : ℝ) ≤ Y := le_trans (le_max_left _ _) hYle
    linarith
  have hY0 : (0 : ℝ) < Y := by linarith
  have hexp_le : Real.exp 300 ≤ Y :=
    le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hYle)
  have hT0le : T0 ^ (1296 / 527 : ℝ) + 1 ≤ Y :=
    le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hYle))
  have hZ0le : Z0 ^ (135 / 16 : ℝ) + 1 ≤ Y :=
    le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hYle))
  have hT : T0 ≤ Y ^ (527 / 1296 : ℝ) := by
    have hT0pos : (0 : ℝ) < T0 := by linarith
    have h1 : T0 ^ (1296 / 527 : ℝ) ≤ Y := by linarith [hT0le]
    have h2 : (T0 ^ (1296 / 527 : ℝ)) ^ (527 / 1296 : ℝ) ≤ Y ^ (527 / 1296 : ℝ) :=
      Real.rpow_le_rpow (Real.rpow_nonneg hT0pos.le _) h1 (by norm_num)
    rw [← Real.rpow_mul hT0pos.le, show (1296 / 527 : ℝ) * (527 / 1296) = 1 by norm_num,
      Real.rpow_one] at h2
    exact h2
  have hZ : Z0 ≤ Y ^ (16 / 135 : ℝ) := by
    have hZ0pos : (0 : ℝ) < Z0 := by linarith
    have h1 : Z0 ^ (135 / 16 : ℝ) ≤ Y := by linarith [hZ0le]
    have h2 : (Z0 ^ (135 / 16 : ℝ)) ^ (16 / 135 : ℝ) ≤ Y ^ (16 / 135 : ℝ) :=
      Real.rpow_le_rpow (Real.rpow_nonneg hZ0pos.le _) h1 (by norm_num)
    rw [← Real.rpow_mul hZ0pos.le, show (135 / 16 : ℝ) * (16 / 135) = 1 by norm_num,
      Real.rpow_one] at h2
    exact h2
  have hlogY : 300 ≤ Real.log Y := by
    have h3 := Real.log_le_log (Real.exp_pos 300) hexp_le
    rwa [Real.log_exp] at h3
  have hlog1 : 28 ≤ (16 / 135 - 0.0000001) * Real.log Y := by nlinarith
  have hlog2 : 28 ≤ (31 / 135) * Real.log Y := by nlinarith
  have hW := rest_window_bound hY hlog1 hlog2
  have hC := rest_domain_recip_le (Y := Y) (n := n) hY hW
  exact rest_mass_le_model (w := w) (T0 := T0) (Z0 := Z0) (η₁ := η₁) (C := 1728) (η := η)
    h20 hw hi hrec h21' hη₁ hη hbudget hC hY hT hZ

/-- LEAF: Jia page 285 remaining region formula, the triple prime sum to the three reduced logarithmic integrals restOne, restTwo and restThree. HARD.
Only the weighted reciprocal triple prime sum over the unselected domain is estimated. -/
theorem triple_prime_sum_upper_rest :
    ∀ η : ℝ, 0 < η → ∃ Y₀ : ℝ, ∀ Y : ℝ, Y₀ ≤ Y →
      ∀ n : ℕ, 2 * Y ≤ (n : ℝ) →
        triplePrimeModelRest Y n ≤ restOne + restTwo + restThree + η := by
  exact (by sorry)

/-- Page 285 support: the B triple mass has no dependence on the ambient prime location N. -/
theorem triple_model_independent_rest (N Y : ℝ) (n : ℕ) (α z : ℝ) :
    tripleMass true false N Y n α z = tripleMass true false 0 Y n α z := by rfl

/-- Jia pages 284 and 285: exact type of Decomp565b.model_triple_upper.
CONDITIONAL ON the two leaves above and the Buchstab inputs of Decomp578c.
The model estimate is pointwise for large N, so its exceptional set is empty. -/
theorem model_triple_upper_from_leaves :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε B : ℝ, 0 < ε → ε < ε₀ → 0 < B →
    ∃ C N₀ : ℝ, ∀ N : ℝ, N₀ ≤ N →
      (((window N ε).filter (fun n =>
        (restOne + restTwo + restThree + 0.0000001) * scale N (localization N ε) n < modelTriple false N (localization N ε) n)).card : ℝ) ≤
      C * windowLength N ε / Real.log N ^ B := by
  obtain ⟨Y1, h1⟩ := triple_rough_upper_rest buchstab_solution lemma20_global_bounds
    lemma21_rough_asymptotic 0.00000005 (by norm_num)
  obtain ⟨Y2, h2⟩ := triple_prime_sum_upper_rest 0.00000005 (by norm_num)
  refine ⟨1 / 100, by norm_num, ?_⟩
  intro ε B hε he hB
  obtain ⟨N₀, hN₀⟩ := localization_model_domain ε (max Y1 Y2) hε he
  refine ⟨0, N₀, ?_⟩
  intro N hN
  have hd := hN₀ N hN
  have hY1 := (le_max_left Y1 Y2).trans hd.2.2.1
  have hY2 := (le_max_right Y1 Y2).trans hd.2.2.1
  have hempty : (window N ε).filter (fun n =>
      (restOne + restTwo + restThree + 0.0000001) * scale N (localization N ε) n <
        modelTriple false N (localization N ε) n) = ∅ := by
    apply filter_eq_empty_iff.mpr
    intro n hn hbad
    have hc := h2 _ hY2 n (hd.2.2.2 n hn)
    have hr := h1 _ hY1 n (hd.2.2.2 n hn)
    have hnorm := normalize_upper N (localization N ε)
      (triplePrimeModelRest (localization N ε) n + 0.00000005)
      (tripleMass true false 0 (localization N ε) n
        ((localization N ε) ^ (16 / 135 : ℝ)) ((localization N ε) ^ (16 / 135 : ℝ))) n hd.1 hr
    have hs := scale_nonneg n hd.1 hd.2.1
    have hcoef : triplePrimeModelRest (localization N ε) n + 0.00000005 ≤
        restOne + restTwo + restThree + 0.0000001 := by linarith
    have hmul := mul_le_mul_of_nonneg_right hcoef hs
    rw [← triple_model_independent_rest N] at hnorm
    change modelTriple false N (localization N ε) n ≤
      (triplePrimeModelRest (localization N ε) n + 0.00000005) * scale N (localization N ε) n at hnorm
    linarith
  simp only [hempty, card_empty, Nat.cast_zero, zero_mul, zero_div, le_refl]

#print axioms triplePrimeModelRest
#print axioms triple_rough_upper_rest
#print axioms triple_prime_sum_upper_rest
#print axioms triple_model_independent_rest
#print axioms model_triple_upper_from_leaves
end
end LeanLab.Languasco2004.Feed565bD
