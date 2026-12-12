/-
Jia 1996 pages 261, 262 and 284 to 285.
Source https://doi.org/10.4064/aa-77-3-207-287.
Split of Decomp565b.model_triple_upper, the remaining regions of Lemma 28 group five.
The rough integer comparison and the prime triple summation are separate leaves.
Analytic leaves stay OPEN. The assembly is CONDITIONAL.
AI wrote the Lean code. Goldbach is open.
-/
import LeanLab.Languasco2004.Decomp578c
import LeanLab.AlmostPrimes.Decomp1528b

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

/-! #### Support for the triple prime sum comparison (private helpers) -/

/-- Elementary two-sided logarithm bound on a narrow multiplicative range. -/
private lemma abs_log_le_one {u a : ℝ} (ha : 0 < a) (h1 : a ≤ u) (h2 : u ≤ 2 * a) :
    |Real.log (u / a)| ≤ 1 := by
  have hr : 0 < u / a := by
    apply div_pos _ ha; linarith
  have h3 : u / a ≤ 2 := by rw [div_le_iff₀ ha]; linarith
  have h4 : 1 ≤ u / a := by rw [le_div_iff₀ ha]; linarith
  rcases le_or_gt 1 (u / a) with h | h
  · rw [abs_of_nonneg (Real.log_nonneg h)]
    exact (Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith)
  · rw [abs_of_neg (Real.log_neg (by linarith) (by linarith))]
    have h5 := Real.one_sub_inv_le_log_of_pos (x := u / a) (by linarith)
    have h6 : 1 / (u / a) ≤ 2 := by rw [div_le_iff₀ hr]; linarith
    linarith

/-- **Abel summation with a weight.** For real `2 ≤ y ≤ x`, if the reciprocal prime
partial sums differ from `log log t + M` by at most `ε` on `[y,x]`, then the weighted prime
sum differs from the exact integral `∫_y^x F t/(t log t)` by at most
`ε (|F x| + |F y| + ∫_y^x |F'|)`. -/
private lemma abel_recip_weight {y x M ε K : ℝ} (hy2 : 2 ≤ y) (hyx : y ≤ x) (hK : 0 ≤ K)
    (hA : ∀ t ∈ Set.Icc y x,
      |(∑ p ∈ Nat.primesLE ⌊t⌋₊, (1 : ℝ) / p) - Real.log (Real.log t) - M| ≤ ε)
    (hC : ∀ t ∈ Set.Icc y x, |Real.log (Real.log t) + M| ≤ K)
    {F F' : ℝ → ℝ} (hF : ∀ t ∈ Set.Icc y x, HasDerivAt F (F' t) t)
    (hFi : MeasureTheory.IntegrableOn F' (Set.Icc y x)) :
    |(∑ p ∈ (Finset.Ioc ⌊y⌋₊ ⌊x⌋₊).filter Nat.Prime, F (p : ℝ) / (p : ℝ)) -
      ∫ t in y..x, F t / (t * Real.log t)| ≤
      ε * (|F x| + |F y| + ∫ t in y..x, |F' t|) := by
  classical
  have hy0 : (0 : ℝ) ≤ y := by linarith
  set c : ℕ → ℝ := fun n => if n.Prime then 1 / (n : ℝ) else 0 with hc
  set v : ℝ → ℝ := fun t => Real.log (Real.log t) + M with hv
  set A : ℝ → ℝ := fun t => ∑ k ∈ Finset.Icc 0 ⌊t⌋₊, c k with hAdef
  have hFdiff : ∀ t ∈ Set.Icc y x, DifferentiableAt ℝ F t := fun t ht => (hF t ht).differentiableAt
  have hderiv : ∀ t ∈ Set.Icc y x, deriv F t = F' t := fun t ht => (hF t ht).deriv
  have hFint : MeasureTheory.IntegrableOn (deriv F) (Set.Icc y x) :=
    hFi.congr_fun (fun t ht => (hderiv t ht).symm) measurableSet_Icc
  have habel := sum_mul_eq_sub_sub_integral_mul (f := F) c hy0 hyx hFdiff hFint
  have hsum : (∑ p ∈ (Finset.Ioc ⌊y⌋₊ ⌊x⌋₊).filter Nat.Prime, F (p : ℝ) / (p : ℝ))
      = ∑ k ∈ Finset.Ioc ⌊y⌋₊ ⌊x⌋₊, F (k : ℝ) * c k := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    by_cases hk : k.Prime
    · simp only [hc, hk, if_true]
      rw [mul_one_div]
    · simp only [hc, hk, if_false, mul_zero]
  have habelA : (∑ k ∈ Finset.Ioc ⌊y⌋₊ ⌊x⌋₊, F (k : ℝ) * c k)
      = F x * A x - F y * A y - ∫ t in y..x, deriv F t * A t := by
    rw [habel, intervalIntegral.integral_of_le hyx]
  -- integration by parts for v
  have hcontF : ContinuousOn F (Set.uIcc y x) := by
    rw [Set.uIcc_of_le hyx]
    exact fun t ht => (hF t ht).continuousAt.continuousWithinAt
  have hvv : ContinuousOn v (Set.uIcc y x) := by
    rw [Set.uIcc_of_le hyx, hv]
    apply ContinuousOn.add
    · apply ContinuousOn.log
      · apply ContinuousOn.log continuousOn_id
        intro t ht
        have h0 : (0 : ℝ) < t := by linarith [ht.1]
        exact h0.ne'
      · intro t ht
        exact (Real.log_pos (by linarith [ht.1])).ne'
    · exact continuousOn_const
  have hFderiv : ∀ t ∈ Set.Ioo (min y x) (max y x), HasDerivAt F (F' t) t := by
    intro t ht
    rw [min_eq_left hyx, max_eq_right hyx] at ht
    exact hF t ⟨le_of_lt ht.1, le_of_lt ht.2⟩
  have hvderiv : ∀ t ∈ Set.Ioo (min y x) (max y x),
      HasDerivAt v (1 / (t * Real.log t)) t := by
    intro t ht
    rw [min_eq_left hyx, max_eq_right hyx] at ht
    have ht1 : (1 : ℝ) < t := by linarith [ht.1]
    have hl : 0 < Real.log t := Real.log_pos ht1
    have h1 : HasDerivAt Real.log t⁻¹ t := Real.hasDerivAt_log (by positivity)
    have h2 : HasDerivAt Real.log (Real.log t)⁻¹ (Real.log t) := Real.hasDerivAt_log hl.ne'
    have h3 : HasDerivAt (fun u => Real.log (Real.log u)) ((Real.log t)⁻¹ * t⁻¹) t :=
      h2.comp t h1
    have heq : (Real.log t)⁻¹ * t⁻¹ = 1 / (t * Real.log t) := by
      rw [one_div, mul_inv, mul_comm]
    have h4 : HasDerivAt (fun u => Real.log (Real.log u) + M) ((Real.log t)⁻¹ * t⁻¹) t :=
      h3.add_const M
    rw [hv]
    exact h4.congr_deriv heq
  have hcontw : ContinuousOn (fun t : ℝ => 1 / (t * Real.log t)) (Set.Icc y x) := by
    refine ContinuousOn.div continuousOn_const ?_ ?_
    · refine ContinuousOn.mul continuousOn_id (ContinuousOn.log continuousOn_id ?_)
      intro t ht
      have h0 : (0 : ℝ) < t := by linarith [ht.1]
      exact h0.ne'
    · intro t ht
      have hl : 0 < Real.log t := Real.log_pos (by linarith [ht.1])
      exact mul_ne_zero (by linarith [ht.1]) hl.ne'
  have hintw : IntervalIntegrable (fun t : ℝ => 1 / (t * Real.log t)) MeasureTheory.volume y x :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hyx).mpr hcontw.integrableOn_Icc
  have hintF' : IntervalIntegrable F' MeasureTheory.volume y x :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hyx).mpr hFi
  have hIBP := integral_mul_deriv_eq_deriv_mul_of_hasDerivAt (u := F) (v := v)
    (u' := F') (v' := fun t : ℝ => 1 / (t * Real.log t)) hcontF hvv hFderiv hvderiv
    hintF' hintw
  -- integrability of the pieces
  have hIntA : MeasureTheory.IntegrableOn (fun t => deriv F t * A t) (Set.Icc y x) :=
    integrableOn_mul_sum_Icc c (m := 0) (a := y) (b := x) hy0 (g := deriv F) hFint
  have hcontvIcc : ContinuousOn v (Set.Icc y x) := by
    rw [← Set.uIcc_of_le hyx]; exact hvv
  have hmeasv : MeasureTheory.AEStronglyMeasurable v
      (MeasureTheory.volume.restrict (Set.Icc y x)) :=
    hcontvIcc.aestronglyMeasurable measurableSet_Icc
  have hIntv : MeasureTheory.IntegrableOn (fun t => deriv F t * v t) (Set.Icc y x) := by
    have hmeas : MeasureTheory.AEStronglyMeasurable (fun t => deriv F t * v t)
        (MeasureTheory.volume.restrict (Set.Icc y x)) :=
      hFint.aestronglyMeasurable.mul hmeasv
    refine MeasureTheory.Integrable.mono' (g := fun t => K * ‖deriv F t‖) ?_ hmeas ?_
    · exact hFint.norm.const_mul K
    · filter_upwards [MeasureTheory.self_mem_ae_restrict measurableSet_Icc] with t ht
      rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
      nlinarith [hC t ht, abs_nonneg (deriv F t)]
  have hIntE : MeasureTheory.IntegrableOn (fun t => deriv F t * (A t - v t)) (Set.Icc y x) := by
    have h1 : MeasureTheory.IntegrableOn (fun t => deriv F t * A t - deriv F t * v t)
        (Set.Icc y x) := hIntA.sub hIntv
    refine h1.congr_fun (fun t _ => ?_) measurableSet_Icc
    ring
  have hintE : IntervalIntegrable (fun t => deriv F t * (A t - v t)) MeasureTheory.volume y x :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hyx).mpr hIntE
  have hintA : IntervalIntegrable (fun t => deriv F t * A t) MeasureTheory.volume y x :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hyx).mpr hIntA
  have hintv : IntervalIntegrable (fun t => deriv F t * v t) MeasureTheory.volume y x :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hyx).mpr hIntv
  have hfirst : (∑ p ∈ (Finset.Ioc ⌊y⌋₊ ⌊x⌋₊).filter Nat.Prime, F (p : ℝ) / (p : ℝ))
      = F x * A x - F y * A y - ∫ t in y..x, deriv F t * A t := by
    rw [hsum, habelA]
  have hIBP' : ∫ t in y..x, F t / (t * Real.log t)
      = F x * v x - F y * v y - ∫ t in y..x, deriv F t * v t := by
    have h1 : ∫ t in y..x, F t / (t * Real.log t)
        = ∫ t in y..x, F t * (1 / (t * Real.log t)) :=
      intervalIntegral.integral_congr (fun t _ => by rw [div_eq_mul_one_div])
    have h2 : ∫ t in y..x, F' t * v t = ∫ t in y..x, deriv F t * v t := by
      refine intervalIntegral.integral_congr (fun t ht => ?_)
      rw [Set.uIcc_of_le hyx] at ht
      rw [← hderiv t ht]
    rw [h1, hIBP, h2]
  have hsplit : ∫ t in y..x, deriv F t * (A t - v t)
      = (∫ t in y..x, deriv F t * A t) - (∫ t in y..x, deriv F t * v t) := by
    have key := intervalIntegral.integral_sub (f := fun t => deriv F t * A t)
      (g := fun t => deriv F t * v t) hintA hintv
    simpa only [mul_sub] using key
  have hkey : (∑ p ∈ (Finset.Ioc ⌊y⌋₊ ⌊x⌋₊).filter Nat.Prime, F (p : ℝ) / (p : ℝ)) -
      ∫ t in y..x, F t / (t * Real.log t) = F x * (A x - v x) - F y * (A y - v y) -
        ∫ t in y..x, deriv F t * (A t - v t) := by
    have e1 : (∑ p ∈ (Finset.Ioc ⌊y⌋₊ ⌊x⌋₊).filter Nat.Prime, F (p : ℝ) / (p : ℝ))
        = F x * A x - F y * A y - ∫ t in y..x, deriv F t * A t := hfirst
    have e2 : (∫ t in y..x, F t / (t * Real.log t))
        = F x * v x - F y * v y - ∫ t in y..x, deriv F t * v t := hIBP'
    have e3 : (∫ t in y..x, deriv F t * (A t - v t))
        = (∫ t in y..x, deriv F t * A t) - (∫ t in y..x, deriv F t * v t) := hsplit
    rw [e1, e2, e3]
    ring
  -- pointwise control of the error
  have hAeq : ∀ t : ℝ, A t = ∑ p ∈ Nat.primesLE ⌊t⌋₊, (1 : ℝ) / p := by
    intro t
    show (∑ k ∈ Finset.Icc 0 ⌊t⌋₊, c k) = ∑ p ∈ Nat.primesLE ⌊t⌋₊, (1 : ℝ) / p
    rw [Nat.primesLE_eq_filter_Icc_zero, Finset.sum_filter]
  have hvE : ∀ t : ℝ, v t = Real.log (Real.log t) + M := fun t => by simp only [hv]
  have hEbound : ∀ t ∈ Set.Icc y x, |A t - v t| ≤ ε := by
    intro t ht
    have h := hA t ht
    rw [hAeq t, hvE t, ← sub_sub]
    exact h
  have h1 : |F x * (A x - v x)| ≤ |F x| * ε := by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (hEbound x ⟨hyx, le_rfl⟩) (abs_nonneg _)
  have h2 : |F y * (A y - v y)| ≤ |F y| * ε := by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (hEbound y ⟨le_rfl, hyx⟩) (abs_nonneg _)
  have hIntAbs : MeasureTheory.IntegrableOn (fun t => |F' t|) (Set.Icc y x) := hFi.norm
  have hintAbs : IntervalIntegrable (fun t => |F' t|) MeasureTheory.volume y x :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hyx).mpr hIntAbs
  have hIntAbs' : MeasureTheory.IntegrableOn (fun t => |F' t| * ε) (Set.Icc y x) :=
    hIntAbs.mul_const ε
  have h3 : |∫ t in y..x, deriv F t * (A t - v t)| ≤ ε * ∫ t in y..x, |F' t| := by
    refine le_trans (intervalIntegral.abs_integral_le_integral_abs hyx) ?_
    have hstep : (∫ t in y..x, |deriv F t * (A t - v t)|) ≤ ∫ t in y..x, |F' t| * ε := by
      refine intervalIntegral.integral_mono_on hyx hintE.abs ?_ (fun t ht => ?_)
      · exact (intervalIntegrable_iff_integrableOn_Icc_of_le hyx).mpr hIntAbs'
      · rw [abs_mul, hderiv t ht]
        exact mul_le_mul_of_nonneg_left (hEbound t ht) (abs_nonneg _)
    have heq : (∫ t in y..x, |F' t| * ε) = ε * ∫ t in y..x, |F' t| := by
      rw [intervalIntegral.integral_mul_const]
      ring
    linarith
  calc |(∑ p ∈ (Finset.Ioc ⌊y⌋₊ ⌊x⌋₊).filter Nat.Prime, F (p : ℝ) / (p : ℝ)) -
      ∫ t in y..x, F t / (t * Real.log t)|
      = |F x * (A x - v x) - F y * (A y - v y) - ∫ t in y..x, deriv F t * (A t - v t)| := by
        rw [hkey]
    _ ≤ |F x * (A x - v x)| + |F y * (A y - v y)| +
          |∫ t in y..x, deriv F t * (A t - v t)| := by
        have h := abs_sub (F x * (A x - v x) - F y * (A y - v y))
          (∫ t in y..x, deriv F t * (A t - v t))
        have h' := abs_sub (F x * (A x - v x)) (F y * (A y - v y))
        linarith
    _ ≤ |F x| * ε + |F y| * ε + ε * ∫ t in y..x, |F' t| := by linarith
    _ = ε * (|F x| + |F y| + ∫ t in y..x, |F' t|) := by ring

/-- Splitting a reciprocal prime sum at an intermediate bound. -/
private lemma primesLE_sum_split {m n : ℕ} (hmn : m ≤ n) :
    (∑ p ∈ Nat.primesLE n, (1 : ℝ) / p) =
      (∑ p ∈ Nat.primesLE m, (1 : ℝ) / p) +
        ∑ p ∈ (Finset.Ioc m n).filter Nat.Prime, (1 : ℝ) / p := by
  have h : (Finset.Icc 0 n).filter Nat.Prime =
      (Finset.Icc 0 m).filter Nat.Prime ∪ (Finset.Ioc m n).filter Nat.Prime := by
    ext p
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ioc, Finset.mem_union]
    constructor
    · rintro ⟨⟨-, hp2⟩, hpp⟩
      by_cases hle : p ≤ m
      · exact Or.inl ⟨⟨Nat.zero_le p, hle⟩, hpp⟩
      · exact Or.inr ⟨⟨not_le.mp hle, hp2⟩, hpp⟩
    · rintro (⟨⟨-, h1⟩, hpp⟩ | ⟨⟨-, h2⟩, hpp⟩)
      · exact ⟨⟨Nat.zero_le p, h1.trans hmn⟩, hpp⟩
      · exact ⟨⟨Nat.zero_le p, h2⟩, hpp⟩
  rw [Nat.primesLE_eq_filter_Icc_zero, Nat.primesLE_eq_filter_Icc_zero, h,
    Finset.sum_union (Finset.disjoint_left.mpr (fun x hx hx' => by
      simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ioc] at hx hx'
      omega))]

/-- `2 ≤ Y^c` for `c ≥ 16/135` once `log Y ≥ 300`. -/
private lemma two_le_rpow {Y c : ℝ} (hY : 1 < Y) (hc : (16 : ℝ) / 135 ≤ c)
    (hL : 300 ≤ Real.log Y) : (2 : ℝ) ≤ Y ^ c := by
  have hY0 : (0 : ℝ) < Y := by linarith
  have hlog : Real.log (Y ^ c) = c * Real.log Y := Real.log_rpow hY0 c
  have h2 : Real.log (2 : ℝ) ≤ Real.log (Y ^ c) := by
    rw [hlog]
    have hl2 : Real.log 2 < 0.7 := by linarith [Real.log_two_lt_d9]
    have h300 : (16 / 135 : ℝ) * 300 ≤ c * Real.log Y := by
      apply mul_le_mul hc hL (by norm_num) (by linarith)
    nlinarith
  exact (Real.log_le_log_iff (by norm_num) (Real.rpow_pos_of_pos hY0 c)).mp h2

/-- Mertens' second theorem in the form used at every level: below `t` the reciprocal
prime sum differs from `log log t + M` by at most `4/((16/135) log Y)`, uniformly on
`[Y^(16/135), Y^(17/54)]`, where `M` is the value at the base point `Y^(16/135)`. -/
private lemma mertens2_pointwise {Y M t : ℝ} (hY : 1 < Y) (hL : 300 ≤ Real.log Y)
    (hM : M = (∑ p ∈ Nat.primesLE ⌊Y ^ (16 / 135 : ℝ)⌋₊, (1 : ℝ) / p) -
      Real.log (Real.log (Y ^ (16 / 135 : ℝ))))
    (ht : Y ^ (16 / 135 : ℝ) ≤ t) (ht2 : t ≤ Y ^ (17 / 54 : ℝ)) :
    |(∑ p ∈ Nat.primesLE ⌊t⌋₊, (1 : ℝ) / p) - Real.log (Real.log t) - M| ≤
      4 / ((16 / 135) * Real.log Y) := by
  have hY0 : (0 : ℝ) < Y := by linarith
  have hlogy : Real.log (Y ^ (16 / 135 : ℝ)) = (16 / 135) * Real.log Y :=
    Real.log_rpow hY0 _
  have hy2 : 2 ≤ Y ^ (16 / 135 : ℝ) := two_le_rpow hY le_rfl hL
  have hfl : ⌊Y ^ (16 / 135 : ℝ)⌋₊ ≤ ⌊t⌋₊ := Nat.floor_mono ht
  have hblk := LeanLab.AlmostPrimes.Decomp1528b.mertens2_block hy2 ht
  have hsplit := primesLE_sum_split hfl
  have hkey : (∑ p ∈ Nat.primesLE ⌊t⌋₊, (1 : ℝ) / p) - Real.log (Real.log t) - M =
      (∑ p ∈ (Finset.Ioc ⌊Y ^ (16 / 135 : ℝ)⌋₊ ⌊t⌋₊).filter Nat.Prime, (1 : ℝ) / p) -
        (Real.log (Real.log t) - Real.log (Real.log (Y ^ (16 / 135 : ℝ)))) := by
    rw [hM, hsplit]; ring
  have h4 : 4 / Real.log (Y ^ (16 / 135 : ℝ)) = 4 / ((16 / 135) * Real.log Y) := by
    rw [hlogy]
  rw [hkey, ← h4]
  exact hblk

/-! #### Support 2: sharp two-variable Abel summation for `triple_prime_sum_upper_rest` -/

/-- The elementary antiderivative `(1/2) log(u/a)^2` of `log(u/a)/u`. -/
private lemma integral_log_div_self {a A B : ℝ} (ha : 0 < a) (hA : 0 < A) (hAB : A ≤ B) :
    (∫ u in A..B, Real.log (u / a) / u) =
      (1 / 2) * (Real.log (B / a)) ^ 2 - (1 / 2) * (Real.log (A / a)) ^ 2 := by
  have hderiv : ∀ u ∈ Set.uIcc A B,
      HasDerivAt (fun v : ℝ => (1 / 2) * Real.log (v / a) ^ 2) (Real.log (u / a) / u) u := by
    intro u hu
    rw [Set.uIcc_of_le hAB] at hu
    have hu0 : (0 : ℝ) < u := lt_of_lt_of_le hA hu.1
    have h1 : HasDerivAt (fun v : ℝ => v / a) (1 / a) u := by
      simpa using (hasDerivAt_id u).div_const a
    have h2 : HasDerivAt (fun v : ℝ => Real.log (v / a)) ((1 / a) / (u / a)) u :=
      h1.log (ne_of_gt (by positivity : (0 : ℝ) < u / a))
    have h3 : HasDerivAt (fun v : ℝ => Real.log (v / a) ^ 2)
        (2 * Real.log (u / a) ^ (2 - 1) * ((1 / a) / (u / a))) u := h2.pow 2
    have h4 := h3.const_mul (1 / 2)
    have h5 : (1 / 2) * (2 * Real.log (u / a) ^ (2 - 1) * ((1 / a) / (u / a)))
        = Real.log (u / a) / u := by
      field_simp
      ring
    rw [← h5]
    exact h4
  have hcont : ContinuousOn (fun u : ℝ => Real.log (u / a) / u) (Set.Icc A B) := by
    have h1 : ContinuousOn (fun u : ℝ => Real.log (u / a)) (Set.Icc A B) :=
      ContinuousOn.log (continuousOn_id.div_const a) (fun u hu => by
        have h2 : (0 : ℝ) < u := lt_of_lt_of_le hA hu.1
        positivity)
    exact h1.div continuousOn_id (fun u hu => ne_of_gt (lt_of_lt_of_le hA hu.1))
  have hint : IntervalIntegrable (fun u : ℝ => Real.log (u / a) / u) MeasureTheory.volume A B :=
    hcont.intervalIntegrable_of_Icc hAB
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]

/-- Substitution `t = Y^u` in `∫ G (log t / log Y) / (t log t)`. -/
private lemma integral_subst_log_rpow {Y : ℝ} (hY : 1 < Y) {A B : ℝ} (hA : 0 < A) (hAB : A ≤ B)
    {G : ℝ → ℝ} (hG : ContinuousOn G (Set.Icc A B)) :
    (∫ u in A..B, G u / u) =
      ∫ t in Y ^ A..Y ^ B, G (Real.log t / Real.log Y) / (t * Real.log t) := by
  have hY0 : (0 : ℝ) < Y := by linarith
  have hlY : (0 : ℝ) < Real.log Y := Real.log_pos hY
  have hfun : (fun v : ℝ => Y ^ v) = fun v : ℝ => Real.exp (v * Real.log Y) := by
    funext v
    rw [Real.rpow_def_of_pos hY0]
    ring_nf
  have hcontY : Continuous (fun u : ℝ => Y ^ u) := by
    rw [hfun]
    exact Real.continuous_exp.comp (continuous_id.mul_const _)
  have hderiv : ∀ u ∈ Set.uIcc A B, HasDerivAt (fun v : ℝ => Y ^ v) (Y ^ u * Real.log Y) u := by
    intro u _
    have h1 : HasDerivAt (fun v : ℝ => v * Real.log Y) (Real.log Y) u := by
      simpa using (hasDerivAt_id u).mul_const (Real.log Y)
    have h2 : HasDerivAt (fun v : ℝ => Real.exp (v * Real.log Y))
        (Real.exp (u * Real.log Y) * Real.log Y) u := h1.exp
    have h3 : HasDerivAt (fun v : ℝ => Y ^ v) (Y ^ u * Real.log Y) u := by
      rw [hfun]
      convert h2 using 1
      rw [Real.rpow_def_of_pos hY0]
      ring_nf
    exact h3
  have himage : (fun v : ℝ => Y ^ v) '' Set.uIcc A B ⊆ Set.Ioi (1 : ℝ) := by
    rintro t ⟨u, hu, rfl⟩
    rw [Set.uIcc_of_le hAB] at hu
    exact Real.one_lt_rpow hY (lt_of_lt_of_le hA hu.1)
  have himage_pos : ∀ t ∈ (fun v : ℝ => Y ^ v) '' Set.uIcc A B, (0 : ℝ) < t := by
    intro t ht
    have h1 : (1 : ℝ) < t := himage ht
    linarith
  have hmap : Set.MapsTo (fun t : ℝ => Real.log t / Real.log Y)
      ((fun v : ℝ => Y ^ v) '' Set.uIcc A B) (Set.Icc A B) := by
    rintro x ⟨u, hu, rfl⟩
    have hlog : Real.log (Y ^ u) = u * Real.log Y := Real.log_rpow hY0 u
    show Real.log (Y ^ u) / Real.log Y ∈ Set.Icc A B
    rw [hlog, mul_div_cancel_right₀ u hlY.ne']
    rw [Set.uIcc_of_le hAB] at hu
    exact hu
  have hphi : ContinuousOn (fun t : ℝ => Real.log t / Real.log Y)
      ((fun v : ℝ => Y ^ v) '' Set.uIcc A B) := by
    refine ContinuousOn.div_const (ContinuousOn.log continuousOn_id ?_) _
    intro t ht
    exact (himage_pos t ht).ne'
  have hcomp : ContinuousOn (fun t : ℝ => G (Real.log t / Real.log Y))
      ((fun v : ℝ => Y ^ v) '' Set.uIcc A B) := hG.comp hphi hmap
  have hden : ContinuousOn (fun t : ℝ => t * Real.log t)
      ((fun v : ℝ => Y ^ v) '' Set.uIcc A B) := by
    refine ContinuousOn.mul continuousOn_id (ContinuousOn.log continuousOn_id ?_)
    exact fun t ht => (himage_pos t ht).ne'
  have hg : ContinuousOn (fun t : ℝ => G (Real.log t / Real.log Y) / (t * Real.log t))
      ((fun v : ℝ => Y ^ v) '' Set.uIcc A B) := by
    refine hcomp.div hden ?_
    intro t ht
    have h1 : (1 : ℝ) < t := himage ht
    have h2 : 0 < Real.log t := Real.log_pos h1
    exact mul_ne_zero (by linarith) h2.ne'
  have key := intervalIntegral.integral_comp_mul_deriv' (a := A) (b := B)
    (f := fun v : ℝ => Y ^ v) (f' := fun u : ℝ => Y ^ u * Real.log Y)
    (g := fun t : ℝ => G (Real.log t / Real.log Y) / (t * Real.log t)) hderiv
    (hcontY.mul continuous_const).continuousOn hg
  simp only [Function.comp] at key
  have hpt : ∀ u ∈ Set.uIcc A B,
      G (Real.log (Y ^ u) / Real.log Y) / (Y ^ u * Real.log (Y ^ u)) * (Y ^ u * Real.log Y)
        = G u / u := by
    intro u hu
    rw [Set.uIcc_of_le hAB] at hu
    have hu0 : (0 : ℝ) < u := lt_of_lt_of_le hA hu.1
    have hlog : Real.log (Y ^ u) = u * Real.log Y := Real.log_rpow hY0 u
    rw [hlog, mul_div_cancel_right₀ u hlY.ne']
    field_simp
  calc (∫ u in A..B, G u / u)
      = ∫ u in A..B, G (Real.log (Y ^ u) / Real.log Y) / (Y ^ u * Real.log (Y ^ u)) *
          (Y ^ u * Real.log Y) := by
        refine intervalIntegral.integral_congr (fun u hu => ?_)
        exact (hpt u hu).symm
    _ = ∫ t in (fun v : ℝ => Y ^ v) A..(fun v : ℝ => Y ^ v) B,
          G (Real.log t / Real.log Y) / (t * Real.log t) := key

/-- `∫_y^x dt/(t log t) = log log x - log log y` for `1 < y ≤ x`. -/
private lemma integral_inv_log {y x : ℝ} (hy : 1 < y) (hyx : y ≤ x) :
    (∫ t in y..x, 1 / (t * Real.log t)) = Real.log (Real.log x) - Real.log (Real.log y) := by
  have hderiv : ∀ t ∈ Set.uIcc y x,
      HasDerivAt (fun v : ℝ => Real.log (Real.log v)) (1 / (t * Real.log t)) t := by
    intro t ht
    rw [Set.uIcc_of_le hyx] at ht
    have ht1 : (1 : ℝ) < t := lt_of_lt_of_le hy ht.1
    have hl : 0 < Real.log t := Real.log_pos ht1
    have h1 : HasDerivAt Real.log t⁻¹ t := Real.hasDerivAt_log (by positivity)
    have h2 : HasDerivAt Real.log (Real.log t)⁻¹ (Real.log t) := Real.hasDerivAt_log hl.ne'
    have h3 : HasDerivAt (fun u => Real.log (Real.log u)) ((Real.log t)⁻¹ * t⁻¹) t :=
      h2.comp t h1
    have heq : (Real.log t)⁻¹ * t⁻¹ = 1 / (t * Real.log t) := by
      rw [one_div, mul_inv, mul_comm]
    exact h3.congr_deriv heq
  have hcont : ContinuousOn (fun t : ℝ => 1 / (t * Real.log t)) (Set.Icc y x) := by
    refine ContinuousOn.div continuousOn_const ?_ ?_
    · refine ContinuousOn.mul continuousOn_id (ContinuousOn.log continuousOn_id ?_)
      intro t ht
      have h0 : (0 : ℝ) < t := by linarith [lt_of_lt_of_le hy ht.1]
      exact h0.ne'
    · intro t ht
      have ht1 : (1 : ℝ) < t := lt_of_lt_of_le hy ht.1
      exact mul_ne_zero (by linarith) (Real.log_pos ht1).ne'
  have hint : IntervalIntegrable (fun t : ℝ => 1 / (t * Real.log t)) MeasureTheory.volume y x :=
    hcont.intervalIntegrable_of_Icc hyx
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]

/-- `|log (u/a)| ≤ 2` on the source window `a ≤ u ≤ 89/462`, `a = 16/135`. -/
private lemma abs_log_div_base {u : ℝ} (h1 : (16 : ℝ) / 135 ≤ u) (h2 : u ≤ 89 / 462) :
    |Real.log (u / (16 / 135))| ≤ 2 := by
  have hpos : (0 : ℝ) < u / (16 / 135) := by
    apply div_pos _ (by norm_num)
    linarith
  have hge : 1 ≤ u / (16 / 135) := by
    rw [le_div_iff₀ (by norm_num)]
    linarith
  rw [abs_of_nonneg (Real.log_nonneg hge)]
  have h2' : u / (16 / 135) ≤ 2.7 := by
    rw [div_le_iff₀ (by norm_num)]
    linarith
  have := Real.log_le_sub_one_of_pos hpos
  linarith

/-- The Mertens constant of `mertens2_pointwise` is bounded by `8` in absolute value. -/
private lemma mertens_M_abs {Y M : ℝ} (hY : 1 < Y) (hL : 300 ≤ Real.log Y)
    (hM : M = (∑ p ∈ Nat.primesLE ⌊Y ^ (16 / 135 : ℝ)⌋₊, (1 : ℝ) / p) -
      Real.log (Real.log (Y ^ (16 / 135 : ℝ)))) : |M| ≤ 8 := by
  have hY0 : (0 : ℝ) < Y := by linarith
  have ha2 : (2 : ℝ) ≤ Y ^ (16 / 135 : ℝ) := two_le_rpow hY le_rfl hL
  have hfloor : 2 ≤ ⌊Y ^ (16 / 135 : ℝ)⌋₊ := Nat.le_floor (by push_cast; linarith)
  have hsplit := primesLE_sum_split (m := 2) (n := ⌊Y ^ (16 / 135 : ℝ)⌋₊) hfloor
  have hlog2pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hS2 : (∑ p ∈ Nat.primesLE 2, (1 : ℝ) / p) = 1 / 2 := by
    have h : Nat.primesLE 2 = {2} := by decide
    rw [h]
    norm_num
  set B0 : ℝ := ∑ p ∈ (Finset.Ioc ⌊(2 : ℝ)⌋₊ ⌊Y ^ (16 / 135 : ℝ)⌋₊).filter Nat.Prime,
    (1 : ℝ) / p with hB0
  have hblock : |B0 - (Real.log (Real.log (Y ^ (16 / 135 : ℝ))) - Real.log (Real.log 2))| ≤
      4 / Real.log 2 := by
    rw [hB0]
    exact LeanLab.AlmostPrimes.Decomp1528b.mertens2_block (y := (2 : ℝ))
      (x := Y ^ (16 / 135 : ℝ)) (by norm_num) ha2
  have hkey : M = 1 / 2 + (B0 - (Real.log (Real.log (Y ^ (16 / 135 : ℝ))) - Real.log (Real.log 2)))
      - Real.log (Real.log 2) := by
    rw [hM, hsplit, hS2, hB0]
    ring
  have h4 : 4 / Real.log 2 ≤ 6 := by
    rw [div_le_iff₀ hlog2pos]
    nlinarith [Real.log_two_gt_d9]
  have hlogl2 : |Real.log (Real.log 2)| ≤ 1 := by
    have h3 : Real.log (Real.log 2) ≤ 0 :=
      Real.log_nonpos (by positivity) (by linarith [Real.log_two_lt_d9])
    have h2 : 0.69 ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
    have hinv : (0.69 : ℝ)⁻¹ ≤ 2 := by norm_num
    have h6 : Real.log 0.69 ≤ Real.log (Real.log 2) := Real.log_le_log (by norm_num) h2
    have h7 : (-1 : ℝ) ≤ Real.log 0.69 := by
      have h8 := Real.one_sub_inv_le_log_of_pos (show (0 : ℝ) < 0.69 by norm_num)
      linarith
    rw [abs_of_nonpos h3]
    linarith
  have hb := abs_le.mp hblock
  have hl := abs_le.mp hlogl2
  rw [hkey, abs_le]
  constructor <;> linarith [hb.1, hb.2, hl.1, hl.2, h4]

/-- The shifted logarithmic Mertens main term is bounded on the source window. -/
private lemma mertens_shift_le {Y M t : ℝ} (hY : 1 < Y) (hL : 300 ≤ Real.log Y)
    (hM : M = (∑ p ∈ Nat.primesLE ⌊Y ^ (16 / 135 : ℝ)⌋₊, (1 : ℝ) / p) -
      Real.log (Real.log (Y ^ (16 / 135 : ℝ))))
    (ht : Y ^ (16 / 135 : ℝ) ≤ t) (ht2 : t ≤ Y ^ (17 / 54 : ℝ)) :
    |Real.log (Real.log t) + M| ≤ Real.log (Real.log Y) + 10 := by
  have hY0 : (0 : ℝ) < Y := by linarith
  have hM8 := mertens_M_abs hY hL hM
  have hlY : 0 < Real.log Y := Real.log_pos hY
  have ht1 : (1 : ℝ) < t := lt_of_lt_of_le (Real.one_lt_rpow hY (by norm_num)) ht
  have htbig : (16 / 135 : ℝ) * Real.log Y ≤ Real.log t := by
    have h := Real.log_le_log (Real.rpow_pos_of_pos hY0 (16 / 135 : ℝ)) ht
    rwa [Real.log_rpow hY0] at h
  have htle : Real.log t ≤ (17 / 54 : ℝ) * Real.log Y := by
    have htpos : (0 : ℝ) < t := lt_of_lt_of_le (Real.rpow_pos_of_pos hY0 (16 / 135 : ℝ)) ht
    have h := Real.log_le_log htpos ht2
    rwa [Real.log_rpow hY0] at h
  have hll0 : 0 ≤ Real.log (Real.log t) := by
    apply Real.log_nonneg
    nlinarith
  have hll1 : Real.log (Real.log t) ≤ Real.log (Real.log Y) := by
    have hpos : 0 < Real.log t := by nlinarith
    have hle2 : Real.log t ≤ Real.log Y := by nlinarith
    exact Real.log_le_log hpos hle2
  have := abs_le.mp hM8
  rw [abs_le]
  constructor <;> linarith [this.1, this.2, hll0, hll1]

/-- `t ↦ 1/(t log t)` is continuous on `[y,x]` for `1 < y ≤ x`. -/
private lemma continuousOn_inv_log {y x : ℝ} (hy : 1 < y) (hyx : y ≤ x) :
    ContinuousOn (fun t : ℝ => 1 / (t * Real.log t)) (Set.Icc y x) := by
  refine ContinuousOn.div continuousOn_const ?_ ?_
  · refine ContinuousOn.mul continuousOn_id (ContinuousOn.log continuousOn_id ?_)
    intro t ht
    have h0 : (0 : ℝ) < t := by linarith [lt_of_lt_of_le hy ht.1]
    exact h0.ne'
  · intro t ht
    have ht1 : (1 : ℝ) < t := lt_of_lt_of_le hy ht.1
    exact mul_ne_zero (by linarith) (Real.log_pos ht1).ne'

/-- Window reciprocal prime sum, weight one: sharp two-sided Mertens in window form. -/
private lemma abel_recip_one {Y M A B : ℝ} (hY : 1 < Y) (hL : 300 ≤ Real.log Y)
    (hM : M = (∑ p ∈ Nat.primesLE ⌊Y ^ (16 / 135 : ℝ)⌋₊, (1 : ℝ) / p) -
      Real.log (Real.log (Y ^ (16 / 135 : ℝ))))
    (hA : (16 : ℝ) / 135 ≤ A) (hAB : A ≤ B) (hB : B ≤ 89 / 462) :
    |(∑ q ∈ (Finset.Ioc ⌊Y ^ A⌋₊ ⌊Y ^ B⌋₊).filter Nat.Prime, (1 : ℝ) / q) -
        (Real.log (Real.log (Y ^ B)) - Real.log (Real.log (Y ^ A)))| ≤
      (4 / ((16 / 135) * Real.log Y)) * 3 := by
  have hY0 : (0 : ℝ) < Y := by linarith
  have hy2 : (2 : ℝ) ≤ Y ^ A := two_le_rpow hY hA hL
  have hyx : Y ^ A ≤ Y ^ B := Real.rpow_le_rpow_of_exponent_le hY.le hAB
  have hA1 : Y ^ (16 / 135 : ℝ) ≤ Y ^ A := Real.rpow_le_rpow_of_exponent_le hY.le hA
  have hB17 : Y ^ B ≤ Y ^ (17 / 54 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hY.le (by linarith)
  have hA2 : ∀ t ∈ Set.Icc (Y ^ A) (Y ^ B),
      |(∑ p ∈ Nat.primesLE ⌊t⌋₊, (1 : ℝ) / p) - Real.log (Real.log t) - M| ≤
        4 / ((16 / 135) * Real.log Y) := by
    intro t ht
    exact mertens2_pointwise hY hL hM (le_trans hA1 ht.1) (le_trans ht.2 hB17)
  have hC2 : ∀ t ∈ Set.Icc (Y ^ A) (Y ^ B),
      |Real.log (Real.log t) + M| ≤ Real.log (Real.log Y) + 10 := by
    intro t ht
    exact mertens_shift_le hY hL hM (le_trans hA1 ht.1) (le_trans ht.2 hB17)
  have hF : ∀ t ∈ Set.Icc (Y ^ A) (Y ^ B), HasDerivAt (fun _ : ℝ => (1 : ℝ)) (0 : ℝ) t := by
    intro t _
    exact hasDerivAt_const t 1
  have hFi : MeasureTheory.IntegrableOn (fun _ : ℝ => (0 : ℝ)) (Set.Icc (Y ^ A) (Y ^ B)) :=
    (continuousOn_const (c := (0 : ℝ))).integrableOn_Icc
  have hK0 : (0 : ℝ) ≤ Real.log (Real.log Y) + 10 := by
    have hlY : (0 : ℝ) < Real.log Y := Real.log_pos hY
    have h1 : (0 : ℝ) ≤ Real.log (Real.log Y) := Real.log_nonneg (by linarith)
    linarith
  have hABEL := abel_recip_weight (y := Y ^ A) (x := Y ^ B) (M := M)
    (ε := 4 / ((16 / 135) * Real.log Y)) (K := Real.log (Real.log Y) + 10)
    hy2 hyx hK0 hA2 hC2 hF hFi
  have hYA1 : (1 : ℝ) < Y ^ A := lt_of_lt_of_le (by norm_num) hy2
  have hInt : (∫ t in (Y ^ A)..(Y ^ B), (fun _ : ℝ => (1 : ℝ)) t / (t * Real.log t)) =
      Real.log (Real.log (Y ^ B)) - Real.log (Real.log (Y ^ A)) := by
    have h2 : (∫ t in (Y ^ A)..(Y ^ B), 1 / (t * Real.log t)) =
        Real.log (Real.log (Y ^ B)) - Real.log (Real.log (Y ^ A)) :=
      integral_inv_log hYA1 hyx
    simpa using h2
  rw [hInt] at hABEL
  have hzero : (∫ (t : ℝ) in (Y ^ A)..(Y ^ B), |(0 : ℝ)|) = 0 := by simp
  rw [hzero] at hABEL
  simp only [abs_one, abs_zero, add_zero] at hABEL
  have hε0 : (0 : ℝ) ≤ 4 / ((16 / 135) * Real.log Y) := by
    have hlY : (0 : ℝ) < Real.log Y := Real.log_pos hY
    positivity
  have hfin : (4 / ((16 / 135) * Real.log Y)) * (1 + 1 + 0) ≤
      (4 / ((16 / 135) * Real.log Y)) * 3 := by
    apply mul_le_mul_of_nonneg_left (by norm_num) hε0
  have hb := abs_le.mp hABEL
  rw [abs_le]
  constructor <;> linarith [hb.1, hb.2, hfin]

/-- Continuity of the logarithmic weight `t ↦ log (log t / (a log Y))` on the source window. -/
private lemma continuousOn_log_shift {Y A B : ℝ} (hY : 1 < Y) (hYA1 : 1 < Y ^ A)
    (hyx : Y ^ A ≤ Y ^ B) :
    ContinuousOn (fun t : ℝ => Real.log (Real.log t / ((16 / 135) * Real.log Y)))
      (Set.Icc (Y ^ A) (Y ^ B)) := by
  have hlY : (0 : ℝ) < Real.log Y := Real.log_pos hY
  refine ContinuousOn.log (ContinuousOn.div_const (ContinuousOn.log continuousOn_id ?_) _) ?_
  · intro t ht
    exact (by linarith [lt_of_lt_of_le hYA1 ht.1] : (0 : ℝ) < t).ne'
  · intro t ht
    have ht1 : (1 : ℝ) < t := lt_of_lt_of_le hYA1 ht.1
    exact (div_pos (Real.log_pos ht1) (by positivity)).ne'

/-- Window reciprocal prime sum with the logarithmic weight: sharp form. -/
private lemma abel_recip_log {Y M A B : ℝ} (hY : 1 < Y) (hL : 300 ≤ Real.log Y)
    (hM : M = (∑ p ∈ Nat.primesLE ⌊Y ^ (16 / 135 : ℝ)⌋₊, (1 : ℝ) / p) -
      Real.log (Real.log (Y ^ (16 / 135 : ℝ))))
    (hA : (16 : ℝ) / 135 ≤ A) (hAB : A ≤ B) (hB : B ≤ 89 / 462) :
    |(∑ q ∈ (Finset.Ioc ⌊Y ^ A⌋₊ ⌊Y ^ B⌋₊).filter Nat.Prime,
        Real.log (Real.log q / ((16 / 135) * Real.log Y)) / q) -
        ((1 / 2) * (Real.log (B / (16 / 135))) ^ 2 -
          (1 / 2) * (Real.log (A / (16 / 135))) ^ 2)| ≤
      (4 / ((16 / 135) * Real.log Y)) * 6 := by
  have hY0 : (0 : ℝ) < Y := by linarith
  have hlY : (0 : ℝ) < Real.log Y := Real.log_pos hY
  have hy2 : (2 : ℝ) ≤ Y ^ A := two_le_rpow hY hA hL
  have hyx : Y ^ A ≤ Y ^ B := Real.rpow_le_rpow_of_exponent_le hY.le hAB
  have hYA1 : (1 : ℝ) < Y ^ A := lt_of_lt_of_le (by norm_num) hy2
  have hA1 : Y ^ (16 / 135 : ℝ) ≤ Y ^ A := Real.rpow_le_rpow_of_exponent_le hY.le hA
  have hB17 : Y ^ B ≤ Y ^ (17 / 54 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hY.le (by linarith)
  have hBH : Y ^ B ≤ Y ^ (89 / 462 : ℝ) := Real.rpow_le_rpow_of_exponent_le hY.le hB
  have hA2 : ∀ t ∈ Set.Icc (Y ^ A) (Y ^ B),
      |(∑ p ∈ Nat.primesLE ⌊t⌋₊, (1 : ℝ) / p) - Real.log (Real.log t) - M| ≤
        4 / ((16 / 135) * Real.log Y) := by
    intro t ht
    exact mertens2_pointwise hY hL hM (le_trans hA1 ht.1) (le_trans ht.2 hB17)
  have hC2 : ∀ t ∈ Set.Icc (Y ^ A) (Y ^ B),
      |Real.log (Real.log t) + M| ≤ Real.log (Real.log Y) + 10 := by
    intro t ht
    exact mertens_shift_le hY hL hM (le_trans hA1 ht.1) (le_trans ht.2 hB17)
  have hK0 : (0 : ℝ) ≤ Real.log (Real.log Y) + 10 := by
    have h1 : (0 : ℝ) ≤ Real.log (Real.log Y) := Real.log_nonneg (by linarith)
    linarith
  have hderivF : ∀ t ∈ Set.Icc (Y ^ A) (Y ^ B),
      HasDerivAt (fun t : ℝ => Real.log (Real.log t / ((16 / 135) * Real.log Y)))
        (1 / (t * Real.log t)) t := by
    intro t ht
    have ht1 : (1 : ℝ) < t := lt_of_lt_of_le hYA1 ht.1
    have ht0 : (0 : ℝ) < t := by linarith
    have hl : (0 : ℝ) < Real.log t := Real.log_pos ht1
    have hc : (0 : ℝ) < (16 / 135) * Real.log Y := by positivity
    have h0 : HasDerivAt (fun t : ℝ => Real.log t) (t⁻¹) t := Real.hasDerivAt_log ht0.ne'
    have h1 : HasDerivAt (fun t : ℝ => Real.log t / ((16 / 135) * Real.log Y))
        (t⁻¹ / ((16 / 135) * Real.log Y)) t := h0.div_const _
    have h2 : HasDerivAt (fun t : ℝ => Real.log (Real.log t / ((16 / 135) * Real.log Y)))
        ((t⁻¹ / ((16 / 135) * Real.log Y)) / (Real.log t / ((16 / 135) * Real.log Y))) t :=
      h1.log (ne_of_gt (div_pos hl hc))
    have h3 : (t⁻¹ / ((16 / 135) * Real.log Y)) / (Real.log t / ((16 / 135) * Real.log Y))
        = 1 / (t * Real.log t) := by
      field_simp
    rw [h3] at h2
    exact h2
  have hnum : ContinuousOn (fun t : ℝ => Real.log (Real.log t / ((16 / 135) * Real.log Y)))
      (Set.Icc (Y ^ A) (Y ^ B)) := continuousOn_log_shift hY hYA1 hyx
  have hFi : MeasureTheory.IntegrableOn (fun t : ℝ => 1 / (t * Real.log t))
      (Set.Icc (Y ^ A) (Y ^ B)) := (continuousOn_inv_log hYA1 hyx).integrableOn_Icc
  have hABEL := abel_recip_weight (y := Y ^ A) (x := Y ^ B) (M := M)
    (ε := 4 / ((16 / 135) * Real.log Y)) (K := Real.log (Real.log Y) + 10)
    hy2 hyx hK0 hA2 hC2 hderivF hFi
  -- the antiderivative `(1/2) F^2` of `F/(t log t)`
  have hcontDiv : ContinuousOn
      (fun t : ℝ => Real.log (Real.log t / ((16 / 135) * Real.log Y)) / (t * Real.log t))
      (Set.Icc (Y ^ A) (Y ^ B)) := by
    refine hnum.div (ContinuousOn.mul continuousOn_id (ContinuousOn.log continuousOn_id ?_)) ?_
    · intro t ht
      exact (by linarith [lt_of_lt_of_le hYA1 ht.1] : (0 : ℝ) < t).ne'
    · intro t ht
      have ht1 : (1 : ℝ) < t := lt_of_lt_of_le hYA1 ht.1
      exact mul_ne_zero (by linarith) (Real.log_pos ht1).ne'
  have hInt : (∫ t in (Y ^ A)..(Y ^ B),
        Real.log (Real.log t / ((16 / 135) * Real.log Y)) / (t * Real.log t)) =
      (1 / 2) * (Real.log (B / (16 / 135))) ^ 2 -
        (1 / 2) * (Real.log (A / (16 / 135))) ^ 2 := by
    have hderiv : ∀ t ∈ Set.uIcc (Y ^ A) (Y ^ B),
        HasDerivAt (fun t : ℝ => (1 / 2) *
            Real.log (Real.log t / ((16 / 135) * Real.log Y)) ^ 2)
          (Real.log (Real.log t / ((16 / 135) * Real.log Y)) / (t * Real.log t)) t := by
      intro t ht
      rw [Set.uIcc_of_le hyx] at ht
      have ht1 : (1 : ℝ) < t := lt_of_lt_of_le hYA1 ht.1
      have ht0 : (0 : ℝ) < t := by linarith
      have hl : (0 : ℝ) < Real.log t := Real.log_pos ht1
      have hne : t * Real.log t ≠ 0 := mul_ne_zero ht0.ne' hl.ne'
      have h2 := (hderivF t ht).pow 2
      have h3 := h2.const_mul (1 / 2)
      have hL : Real.log (Real.log t / ((16 / 135) * Real.log Y)) ^ (2 - 1)
          = Real.log (Real.log t / ((16 / 135) * Real.log Y)) := by norm_num
      have h4 : (1 / 2) * (↑(2 : ℕ) * Real.log (Real.log t / ((16 / 135) * Real.log Y)) ^ (2 - 1) *
            (1 / (t * Real.log t))) =
          Real.log (Real.log t / ((16 / 135) * Real.log Y)) / (t * Real.log t) := by
        rw [hL]
        field_simp
        ring
      rw [h4] at h3
      exact h3
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      (hcontDiv.intervalIntegrable_of_Icc hyx)]
    have hB' : Real.log (Real.log (Y ^ B) / ((16 / 135) * Real.log Y)) =
        Real.log (B / (16 / 135)) := by
      rw [Real.log_rpow hY0]
      field_simp
    have hA' : Real.log (Real.log (Y ^ A) / ((16 / 135) * Real.log Y)) =
        Real.log (A / (16 / 135)) := by
      rw [Real.log_rpow hY0]
      field_simp
    rw [hB', hA']
  rw [hInt] at hABEL
  -- bound the error factor
  have hlogB : Real.log (Real.log (Y ^ B) / ((16 / 135) * Real.log Y)) =
      Real.log (B / (16 / 135)) := by
    rw [Real.log_rpow hY0]
    field_simp
  have hlogA : Real.log (Real.log (Y ^ A) / ((16 / 135) * Real.log Y)) =
      Real.log (A / (16 / 135)) := by
    rw [Real.log_rpow hY0]
    field_simp
  have hFB : |Real.log (Real.log (Y ^ B) / ((16 / 135) * Real.log Y))| ≤ 2 := by
    rw [hlogB]
    exact abs_log_div_base (le_trans hA hAB) hB
  have hFA : |Real.log (Real.log (Y ^ A) / ((16 / 135) * Real.log Y))| ≤ 2 := by
    rw [hlogA]
    exact abs_log_div_base hA (le_trans hAB hB)
  have hIntAbs : (∫ t in (Y ^ A)..(Y ^ B), |1 / (t * Real.log t)|) =
      Real.log (Real.log (Y ^ B)) - Real.log (Real.log (Y ^ A)) := by
    have h1 : (∫ t in (Y ^ A)..(Y ^ B), 1 / (t * Real.log t)) =
        Real.log (Real.log (Y ^ B)) - Real.log (Real.log (Y ^ A)) :=
      integral_inv_log hYA1 hyx
    rw [← h1]
    apply intervalIntegral.integral_congr
    intro t ht
    rw [Set.uIcc_of_le hyx] at ht
    have ht1 : (1 : ℝ) < t := lt_of_lt_of_le hYA1 ht.1
    have hpos : 0 < 1 / (t * Real.log t) := by
      apply div_pos (by norm_num)
      exact mul_pos (by linarith) (Real.log_pos ht1)
    exact abs_of_pos hpos
  rw [hIntAbs] at hABEL
  have hlogDiff : Real.log (Real.log (Y ^ B)) - Real.log (Real.log (Y ^ A)) ≤ 2 := by
    have h1 : Real.log (Real.log (Y ^ B)) - Real.log (Real.log (Y ^ A)) = Real.log (B / A) := by
      rw [Real.log_rpow hY0, Real.log_rpow hY0]
      have hA0 : (0 : ℝ) < A := by linarith
      have hB0 : (0 : ℝ) < B := by linarith
      rw [← Real.log_div (by positivity) (by positivity)]
      congr 1
      field_simp
    rw [h1]
    have hBA : B / A ≤ (89 / 462) / (16 / 135) := by
      have h1' : B / A ≤ (89 / 462) / A := div_le_div_of_nonneg_right hB (by linarith)
      have h2' : (89 / 462) / A ≤ (89 / 462) / (16 / 135) :=
        div_le_div_of_nonneg_left (by norm_num) (by norm_num) hA
      linarith
    have hposx : 0 < B / A := div_pos (by linarith) (by linarith)
    have hle : Real.log (B / A) ≤ B / A - 1 := Real.log_le_sub_one_of_pos hposx
    have h27 : (89 / 462 : ℝ) / (16 / 135) ≤ 2.7 := by norm_num
    linarith
  have hε0 : (0 : ℝ) ≤ 4 / ((16 / 135) * Real.log Y) := by positivity
  have hb := abs_le.mp hABEL
  have h1 := mul_le_mul_of_nonneg_left hFB hε0
  have h2 := mul_le_mul_of_nonneg_left hFA hε0
  have h3 := mul_le_mul_of_nonneg_left hlogDiff hε0
  have hfin : (4 / ((16 / 135) * Real.log Y)) * (2 + 2 + 2) ≤
      (4 / ((16 / 135) * Real.log Y)) * 6 := by norm_num
  rw [abs_le]
  constructor <;> linarith [hb.1, hb.2, h1, h2, h3]

/-- The source pair domain has `p` above the strict bottom `Y^(89/462)` of the unselected
group five: below it the first region label always fires. -/
private lemma rest_p_low {Y : ℝ} {n p q : ℕ} (hY : 1 < Y)
    (hmem : (p, q) ∈ pairDomain false Y n) : Y ^ (89 / 462 : ℝ) < (p : ℝ) := by
  rw [pairDomain, mem_filter] at hmem
  simp only [Prod.fst, Prod.snd] at hmem
  obtain ⟨hpr, hαp, -, hqr, hαq, hqmin, -, hdec, -⟩ := hmem.2
  have hne : Decomp316c.regionIndex Y p q ≠ 1 := by simpa using hdec
  by_contra hcon
  push_neg at hcon
  have hqp : (q : ℝ) < (p : ℝ) := lt_of_lt_of_le hqmin (min_le_left _ _)
  have hdata : Y ^ (Decomp316c.regionData 1 0 : ℝ) < (p : ℝ) ∧
      (p : ℝ) ≤ Y ^ (Decomp316c.regionData 1 1 : ℝ) ∧
      (p : ℝ) ^ (Decomp316c.regionData 1 2 : ℝ) * Y ^ (Decomp316c.regionData 1 3 : ℝ) <
        (q : ℝ) ∧
      (q : ℝ) < (p : ℝ) ^ (Decomp316c.regionData 1 4 : ℝ) *
        Y ^ (Decomp316c.regionData 1 5 : ℝ) := by
    norm_num [Decomp316c.regionData]
    exact ⟨hαp, hcon, hαq, by exact_mod_cast hqp⟩
  have hrow1 : Decomp316c.regionIndex Y p q = 1 :=
    (GroupSplit548.regionIndex_eq_iff (⟨0, by decide⟩ : Fin 69) Y p q hY hpr.pos hqr.pos).mpr
      hdata
  exact absurd hrow1 hne

/-- `89/462 < 13/45`. -/
private lemma rest_start_lt_c : (89 / 462 : ℝ) < 13 / 45 := by norm_num
/-- `13/45 < 17/54`. -/
private lemma rest_c_lt_end : (13 / 45 : ℝ) < 17 / 54 := by norm_num
/-- The `q` cap passes through the pinch point `(89/462, 89/462)`. -/
private lemma rest_cap_at_start : (89 / 288 : ℝ) - (29 / 48) * (89 / 462) = 89 / 462 := by
  norm_num
/-- The weight switch reaches the base `16/135` exactly at `x = 13/45`. -/
private lemma rest_switch_at_c : ((71 / 135 : ℝ) - 13 / 45) / 2 = 16 / 135 := by norm_num
/-- The `q` cap stays strictly above the base on the whole exponent window. -/
private lemma rest_cap_gt_base {x : ℝ} (h1 : (89 / 462 : ℝ) ≤ x) (h2 : x ≤ 17 / 54) :
    (16 : ℝ) / 135 < 89 / 288 - (29 / 48) * x := by nlinarith
/-- The weight switch stays strictly below the `q` cap on the whole exponent window. -/
private lemma rest_switch_lt_cap {x : ℝ} (h1 : (89 / 462 : ℝ) ≤ x) (h2 : x ≤ 17 / 54) :
    (71 / 135 - x) / 2 < 89 / 288 - (29 / 48) * x := by nlinarith
/-- Below `13/45` the weight switch is above the base. -/
private lemma rest_base_le_switch {x : ℝ} (h : x ≤ (13 : ℝ) / 45) :
    (16 : ℝ) / 135 ≤ (71 / 135 - x) / 2 := by nlinarith
/-- Above `13/45` the weight switch is below the base. -/
private lemma rest_switch_le_base {x : ℝ} (h : (13 : ℝ) / 45 ≤ x) :
    (71 / 135 - x) / 2 ≤ (16 : ℝ) / 135 := by nlinarith
/-- The `q` cap is at most the pinch value `89/462` on the exponent window. -/
private lemma rest_cap_le_start {x : ℝ} (h1 : (89 / 462 : ℝ) ≤ x) :
    89 / 288 - (29 / 48) * x ≤ 89 / 462 := by nlinarith
/-- The weight switch is at most the pinch value `89/462` on the exponent window. -/
private lemma rest_switch_le_start {x : ℝ} (h1 : (89 / 462 : ℝ) ≤ x) :
    (71 / 135 - x) / 2 ≤ 89 / 462 := by nlinarith

/-- The `r` window of one source pair: the reciprocal prime sum below `q` above the base
`Y^(16/135)` is `log (log q / log Y / (16/135))` up to `O(1/log Y)` and the floor slack. -/
private lemma inner_recip_le {Y M : ℝ} {n p q : ℕ} (hY : 1 < Y) (hL : 300 ≤ Real.log Y)
    (hM : M = (∑ p ∈ Nat.primesLE ⌊Y ^ (16 / 135 : ℝ)⌋₊, (1 : ℝ) / p) -
      Real.log (Real.log (Y ^ (16 / 135 : ℝ))))
    (hmem : (p, q) ∈ pairDomain false Y n) :
    (∑ r ∈ (range (n + 1)).filter (fun r : ℕ => r.Prime ∧
        Y ^ (16 / 135 : ℝ) ≤ (r : ℝ) ∧ (r : ℝ) < (q : ℝ)), (1 : ℝ) / r)
      ≤ Real.log (Real.log (q : ℝ) / Real.log Y / (16 / 135)) +
        4 * (4 / ((16 / 135) * Real.log Y)) + 2 / (Y ^ (16 / 135 : ℝ)) := by
  have hY0 : (0 : ℝ) < Y := by linarith
  have hlY : (0 : ℝ) < Real.log Y := Real.log_pos hY
  obtain ⟨-, hαp, hqr, hαq, hqp, -, -, hqcap⟩ := rest_domain_facts hY hmem
  have hq0 : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hqr.pos
  have hYapos : (0 : ℝ) < Y ^ (16 / 135 : ℝ) := Real.rpow_pos_of_pos hY0 _
  set y : ℝ := Real.log (q : ℝ) / Real.log Y with hy
  have hqeq : (q : ℝ) = Y ^ y := by
    rw [hy, Real.rpow_def_of_pos hY0]
    have h1 : Real.log Y * (Real.log (q : ℝ) / Real.log Y) = Real.log (q : ℝ) := by
      rw [mul_comm]
      exact div_mul_cancel₀ _ hlY.ne'
    rw [h1, Real.exp_log hq0]
  have hya : (16 / 135 : ℝ) ≤ y := by
    rw [hy, le_div_iff₀ hlY]
    have h := Real.log_le_log (Real.rpow_pos_of_pos hY0 (16 / 135 : ℝ)) (le_of_lt hαq)
    rwa [Real.log_rpow hY0] at h
  have hyH : y ≤ 89 / 462 := by
    have hplow : Y ^ (89 / 462 : ℝ) < (p : ℝ) := rest_p_low hY hmem
    have hlogp : (89 / 462 : ℝ) * Real.log Y < Real.log (p : ℝ) := by
      have h := Real.log_lt_log (Real.rpow_pos_of_pos hY0 (89 / 462 : ℝ)) hplow
      rwa [Real.log_rpow hY0] at h
    rw [hy, div_le_iff₀ hlY]
    nlinarith [hqcap, hlogp]
  have hya1 : (1 : ℝ) < Y ^ (16 / 135 : ℝ) := Real.one_lt_rpow hY (by norm_num)
  -- the sharp window estimate
  have hwin := abel_recip_one (Y := Y) (M := M) (A := 16 / 135) (B := y) hY hL hM
    (le_refl _) hya hyH
  rw [← hqeq] at hwin
  -- the window contains every prime of the source `r` window but possibly the floor point
  have hnotin : ⌊Y ^ (16 / 135 : ℝ)⌋₊ ∉
      (Finset.Ioc ⌊Y ^ (16 / 135 : ℝ)⌋₊ ⌊(q : ℝ)⌋₊).filter Nat.Prime := by
    simp
  have hsub : (range (n + 1)).filter (fun r : ℕ => r.Prime ∧
      Y ^ (16 / 135 : ℝ) ≤ (r : ℝ) ∧ (r : ℝ) < (q : ℝ)) ⊆
      insert ⌊Y ^ (16 / 135 : ℝ)⌋₊
        ((Finset.Ioc ⌊Y ^ (16 / 135 : ℝ)⌋₊ ⌊(q : ℝ)⌋₊).filter Nat.Prime) := by
    intro r hr
    obtain ⟨-, hrp, hrlo, hrhi⟩ := mem_filter.mp hr
    by_cases hle : r ≤ ⌊Y ^ (16 / 135 : ℝ)⌋₊
    · have h1 : (r : ℝ) ≤ (⌊Y ^ (16 / 135 : ℝ)⌋₊ : ℝ) := by exact_mod_cast hle
      have h2 : (⌊Y ^ (16 / 135 : ℝ)⌋₊ : ℝ) ≤ Y ^ (16 / 135 : ℝ) := Nat.floor_le hYapos.le
      have h3 : (r : ℝ) = (⌊Y ^ (16 / 135 : ℝ)⌋₊ : ℝ) := le_antisymm h1 (h2.trans hrlo)
      have h5 : r = ⌊Y ^ (16 / 135 : ℝ)⌋₊ := by exact_mod_cast h3
      rw [h5]
      exact Finset.mem_insert_self _ _
    · push_neg at hle
      exact Finset.mem_insert_of_mem
        (mem_filter.mpr ⟨mem_Ioc.mpr ⟨hle, Nat.le_floor (le_of_lt hrhi)⟩, hrp⟩)
  have hstep : (∑ r ∈ (range (n + 1)).filter (fun r : ℕ => r.Prime ∧
      Y ^ (16 / 135 : ℝ) ≤ (r : ℝ) ∧ (r : ℝ) < (q : ℝ)), (1 : ℝ) / r)
      ≤ (∑ r ∈ (Finset.Ioc ⌊Y ^ (16 / 135 : ℝ)⌋₊ ⌊(q : ℝ)⌋₊).filter Nat.Prime, (1 : ℝ) / r) +
        2 / (Y ^ (16 / 135 : ℝ)) := by
    have h1 : (∑ r ∈ (range (n + 1)).filter (fun r : ℕ => r.Prime ∧
        Y ^ (16 / 135 : ℝ) ≤ (r : ℝ) ∧ (r : ℝ) < (q : ℝ)), (1 : ℝ) / r)
        ≤ ∑ r ∈ insert ⌊Y ^ (16 / 135 : ℝ)⌋₊
          ((Finset.Ioc ⌊Y ^ (16 / 135 : ℝ)⌋₊ ⌊(q : ℝ)⌋₊).filter Nat.Prime), (1 : ℝ) / r :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub (fun x _ _ => by positivity)
    rw [Finset.sum_insert hnotin] at h1
    have h2 : (1 : ℝ) / (⌊Y ^ (16 / 135 : ℝ)⌋₊ : ℝ) ≤ 2 / Y ^ (16 / 135 : ℝ) := by
      have hpos : (0 : ℝ) < (⌊Y ^ (16 / 135 : ℝ)⌋₊ : ℝ) := by
        have h3 : (2 : ℝ) ≤ Y ^ (16 / 135 : ℝ) := two_le_rpow hY (le_refl _) hL
        have h4 : 2 ≤ ⌊Y ^ (16 / 135 : ℝ)⌋₊ := Nat.le_floor (by push_cast; linarith)
        have : (0 : ℝ) < (2 : ℕ) := by norm_num
        exact_mod_cast (by omega : 0 < ⌊Y ^ (16 / 135 : ℝ)⌋₊)
      rw [div_le_div_iff₀ hpos hYapos]
      have h5 : (⌊Y ^ (16 / 135 : ℝ)⌋₊ : ℝ) ≤ Y ^ (16 / 135 : ℝ) := Nat.floor_le hYapos.le
      have h6 : Y ^ (16 / 135 : ℝ) ≤ 2 * (⌊Y ^ (16 / 135 : ℝ)⌋₊ : ℝ) := by
        have h7 : (2 : ℝ) ≤ Y ^ (16 / 135 : ℝ) := two_le_rpow hY (le_refl _) hL
        have h8 : Y ^ (16 / 135 : ℝ) - 1 ≤ (⌊Y ^ (16 / 135 : ℝ)⌋₊ : ℝ) :=
          le_of_lt (Nat.sub_one_lt_floor _)
        linarith
      nlinarith
    linarith
  -- assemble
  have hkey : Real.log (Real.log (q : ℝ)) - Real.log (Real.log (Y ^ (16 / 135 : ℝ))) =
      Real.log (Real.log (q : ℝ) / Real.log Y / (16 / 135)) := by
    have hq1 : (1 : ℝ) < (q : ℝ) := by exact_mod_cast hqr.one_lt
    rw [Real.log_rpow hY0,
      ← Real.log_div (ne_of_gt (Real.log_pos hq1)) (mul_ne_zero (by norm_num) hlY.ne')]
    congr 1
    rw [div_div, mul_comm]
  rw [hkey] at hwin
  have hb := abs_le.mp hwin
  linarith [hb.1, hb.2, hstep]

/-- `t ↦ log t / log Y` is continuous on the source window. -/
private lemma continuousOn_log_div {Y A B : ℝ} (hY : 1 < Y) (hYA1 : 1 < Y ^ A) :
    ContinuousOn (fun t : ℝ => Real.log t / Real.log Y) (Set.Icc (Y ^ A) (Y ^ B)) := by
  refine ContinuousOn.div_const (ContinuousOn.log continuousOn_id ?_) _
  intro t ht
  exact (by linarith [lt_of_lt_of_le hYA1 ht.1] : (0 : ℝ) < t).ne'

/-- Weighted Abel summation at the level of the `p` window: for a smooth weight `Φ` with
`|Φ| ≤ 2` and `|Φ'| ≤ 12`, the weighted reciprocal prime sum is at most the exact integral
plus `6 ε`. -/
private lemma outer_abel {Y M A B : ℝ} (hY : 1 < Y) (hL : 300 ≤ Real.log Y)
    (hM : M = (∑ p ∈ Nat.primesLE ⌊Y ^ (16 / 135 : ℝ)⌋₊, (1 : ℝ) / p) -
      Real.log (Real.log (Y ^ (16 / 135 : ℝ))))
    (hA : (89 / 462 : ℝ) ≤ A) (hAB : A ≤ B) (hB : B ≤ 17 / 54)
    {Φ Φ' : ℝ → ℝ} (hderiv : ∀ u ∈ Set.Icc A B, HasDerivAt Φ (Φ' u) u)
    (hcont : ContinuousOn Φ' (Set.Icc A B))
    (hΦb : ∀ u ∈ Set.Icc A B, |Φ u| ≤ 2)
    (hΦ'b : ∀ u ∈ Set.Icc A B, |Φ' u| ≤ 12) :
    (∑ p ∈ (Finset.Ioc ⌊Y ^ A⌋₊ ⌊Y ^ B⌋₊).filter Nat.Prime, Φ (Real.log p / Real.log Y) / p)
      ≤ (∫ u in A..B, Φ u / u) + (4 / ((16 / 135) * Real.log Y)) * 6 := by
  have hY0 : (0 : ℝ) < Y := by linarith
  have hlY : (0 : ℝ) < Real.log Y := Real.log_pos hY
  have hApos : (0 : ℝ) < A := by linarith
  have hBpos : (0 : ℝ) < B := by linarith
  have hy2 : (2 : ℝ) ≤ Y ^ A := two_le_rpow hY (by linarith) hL
  have hyx : Y ^ A ≤ Y ^ B := Real.rpow_le_rpow_of_exponent_le hY.le hAB
  have hYA1 : (1 : ℝ) < Y ^ A := lt_of_lt_of_le (by norm_num) hy2
  have hA1 : Y ^ (16 / 135 : ℝ) ≤ Y ^ A := Real.rpow_le_rpow_of_exponent_le hY.le (by linarith)
  have hB17 : Y ^ B ≤ Y ^ (17 / 54 : ℝ) := Real.rpow_le_rpow_of_exponent_le hY.le hB
  have hA2 : ∀ t ∈ Set.Icc (Y ^ A) (Y ^ B),
      |(∑ p ∈ Nat.primesLE ⌊t⌋₊, (1 : ℝ) / p) - Real.log (Real.log t) - M| ≤
        4 / ((16 / 135) * Real.log Y) := by
    intro t ht
    exact mertens2_pointwise hY hL hM (le_trans hA1 ht.1) (le_trans ht.2 hB17)
  have hC2 : ∀ t ∈ Set.Icc (Y ^ A) (Y ^ B),
      |Real.log (Real.log t) + M| ≤ Real.log (Real.log Y) + 10 := by
    intro t ht
    exact mertens_shift_le hY hL hM (le_trans hA1 ht.1) (le_trans ht.2 hB17)
  have hK0 : (0 : ℝ) ≤ Real.log (Real.log Y) + 10 := by
    have h1 : (0 : ℝ) ≤ Real.log (Real.log Y) := Real.log_nonneg (by linarith)
    linarith
  -- the composite weight and its derivative
  have hmemm : ∀ t ∈ Set.Icc (Y ^ A) (Y ^ B), Real.log t / Real.log Y ∈ Set.Icc A B := by
    intro t ht
    constructor
    · rw [le_div_iff₀ hlY]
      have h := Real.log_le_log (Real.rpow_pos_of_pos hY0 A) ht.1
      rwa [Real.log_rpow hY0] at h
    · rw [div_le_iff₀ hlY]
      have htpos : (0 : ℝ) < t := by linarith [lt_of_lt_of_le hYA1 ht.1]
      have h := Real.log_le_log htpos ht.2
      rwa [Real.log_rpow hY0] at h
  have hF : ∀ t ∈ Set.Icc (Y ^ A) (Y ^ B),
      HasDerivAt (fun t : ℝ => Φ (Real.log t / Real.log Y))
        (Φ' (Real.log t / Real.log Y) * (1 / (t * Real.log Y))) t := by
    intro t ht
    have ht1 : (1 : ℝ) < t := lt_of_lt_of_le hYA1 ht.1
    have ht0 : (0 : ℝ) < t := by linarith
    have h0 : HasDerivAt (fun t : ℝ => Real.log t / Real.log Y) (t⁻¹ / Real.log Y) t :=
      (Real.hasDerivAt_log ht0.ne').div_const _
    have h1 := (hderiv (Real.log t / Real.log Y) (hmemm t ht)).comp t h0
    have h2 : Φ' (Real.log t / Real.log Y) * (t⁻¹ / Real.log Y)
        = Φ' (Real.log t / Real.log Y) * (1 / (t * Real.log Y)) := by
      field_simp
    rw [← h2]
    exact h1
  have hFcont : ContinuousOn (fun t : ℝ => Φ' (Real.log t / Real.log Y) * (1 / (t * Real.log Y)))
      (Set.Icc (Y ^ A) (Y ^ B)) := by
    have hc1 : ContinuousOn (fun t : ℝ => Φ' (Real.log t / Real.log Y)) (Set.Icc (Y ^ A) (Y ^ B)) :=
      hcont.comp (continuousOn_log_div hY hYA1) (fun t ht => hmemm t ht)
    have hc2 : ContinuousOn (fun t : ℝ => 1 / (t * Real.log Y)) (Set.Icc (Y ^ A) (Y ^ B)) := by
      refine ContinuousOn.div continuousOn_const ?_ ?_
      · exact ContinuousOn.mul continuousOn_id continuousOn_const
      · intro t ht
        have ht1 : (1 : ℝ) < t := lt_of_lt_of_le hYA1 ht.1
        exact mul_ne_zero (by linarith) hlY.ne'
    exact hc1.mul hc2
  have hABEL := abel_recip_weight (y := Y ^ A) (x := Y ^ B) (M := M)
    (ε := 4 / ((16 / 135) * Real.log Y)) (K := Real.log (Real.log Y) + 10)
    hy2 hyx hK0 hA2 hC2 hF (hFcont.integrableOn_Icc)
  -- the integral equals the exponent integral
  have hcontΦ : ContinuousOn Φ (Set.Icc A B) :=
    fun u hu => (hderiv u hu).continuousAt.continuousWithinAt
  have hIntEq : (∫ t in (Y ^ A)..(Y ^ B), Φ (Real.log t / Real.log Y) / (t * Real.log t)) =
      ∫ u in A..B, Φ u / u :=
    (integral_subst_log_rpow hY hApos hAB hcontΦ).symm
  rw [hIntEq] at hABEL
  -- the error factor
  have hFB : |Φ (Real.log (Y ^ B) / Real.log Y)| ≤ 2 := by
    have hx : Real.log (Y ^ B) / Real.log Y = B := by
      rw [Real.log_rpow hY0, mul_div_cancel_right₀ B hlY.ne']
    rw [hx]
    exact hΦb B ⟨hAB, le_refl B⟩
  have hFA : |Φ (Real.log (Y ^ A) / Real.log Y)| ≤ 2 := by
    have hx : Real.log (Y ^ A) / Real.log Y = A := by
      rw [Real.log_rpow hY0, mul_div_cancel_right₀ A hlY.ne']
    rw [hx]
    exact hΦb A ⟨le_refl A, hAB⟩
  have hF'bound : (∫ t in (Y ^ A)..(Y ^ B),
      |Φ' (Real.log t / Real.log Y) * (1 / (t * Real.log Y))|) ≤ 2 := by
    have hpt : ∀ t ∈ Set.Icc (Y ^ A) (Y ^ B),
        |Φ' (Real.log t / Real.log Y) * (1 / (t * Real.log Y))| ≤ 12 / (t * Real.log Y) := by
      intro t ht
      have ht1 : (1 : ℝ) < t := lt_of_lt_of_le hYA1 ht.1
      rw [abs_mul]
      have h1 : |1 / (t * Real.log Y)| = 1 / (t * Real.log Y) := by
        rw [abs_of_pos (by positivity : (0 : ℝ) < 1 / (t * Real.log Y))]
      rw [h1]
      have h2 : |Φ' (Real.log t / Real.log Y)| ≤ 12 := hΦ'b _ (hmemm t ht)
      calc |Φ' (Real.log t / Real.log Y)| * (1 / (t * Real.log Y)) ≤ 12 * (1 / (t * Real.log Y)) := by
            apply mul_le_mul_of_nonneg_right h2 (by positivity)
        _ = 12 / (t * Real.log Y) := by rw [mul_one_div]
    have hint1 : IntervalIntegrable (fun t : ℝ => |Φ' (Real.log t / Real.log Y) * (1 / (t * Real.log Y))|)
        MeasureTheory.volume (Y ^ A) (Y ^ B) := by
      apply ContinuousOn.intervalIntegrable_of_Icc hyx
      exact hFcont.abs
    have hint2 : IntervalIntegrable (fun t : ℝ => 12 / (t * Real.log Y))
        MeasureTheory.volume (Y ^ A) (Y ^ B) := by
      apply ContinuousOn.intervalIntegrable_of_Icc hyx
      refine ContinuousOn.div continuousOn_const (ContinuousOn.mul continuousOn_id continuousOn_const) ?_
      intro t ht
      have h1 : (0 : ℝ) < t := by linarith [ht.1, lt_of_lt_of_le hYA1 ht.1]
      exact mul_ne_zero h1.ne' hlY.ne'
    have hmono := intervalIntegral.integral_mono_on hyx hint1 hint2 hpt
    have hval : (∫ t in (Y ^ A)..(Y ^ B), 12 / (t * Real.log Y)) = 12 * (B - A) := by
      have hfun : (fun t : ℝ => 12 / (t * Real.log Y)) = fun t : ℝ => (12 / Real.log Y) * t⁻¹ := by
        funext t
        field_simp
      rw [hfun, intervalIntegral.integral_const_mul,
        integral_inv_of_pos (Real.rpow_pos_of_pos hY0 A) (Real.rpow_pos_of_pos hY0 B)]
      have h1 : Real.log (Y ^ B / Y ^ A) = (B - A) * Real.log Y := by
        rw [Real.log_div (by positivity) (by positivity), Real.log_rpow hY0, Real.log_rpow hY0]
        ring
      rw [h1]
      field_simp
    have hBA : B - A ≤ 17 / 54 - 89 / 462 := by linarith
    nlinarith [hmono, hval, hBA]
  have hb := abs_le.mp hABEL
  have hε0 : (0 : ℝ) ≤ 4 / ((16 / 135) * Real.log Y) := by positivity
  have h1 := mul_le_mul_of_nonneg_left hFB hε0
  have h2 := mul_le_mul_of_nonneg_left hFA hε0
  have h3 := mul_le_mul_of_nonneg_left hF'bound hε0
  linarith [hb.2, h1, h2, h3]

/-- The `q`-integrand identity: `log (τ(x)/a) = log (71/32 - 135/32 x)`. -/
private lemma rest_log_switch_eq {x : ℝ} :
    Real.log (((71 / 135 - x) / 2) / (16 / 135)) = Real.log (71 / 32 + (-135 / 32) * x) := by
  congr 1
  field_simp
  ring

/-- The `q`-integrand identity: `log (s(x)/a) = log (1335/512 - 1305/256 x)`. -/
private lemma rest_log_cap_eq {x : ℝ} :
    Real.log ((89 / 288 - (29 / 48) * x) / (16 / 135)) =
      Real.log (1335 / 512 + (-1305 / 256) * x) := by
  congr 1
  field_simp
  ring

/-- The three reduced source integrals `restOne`, `restTwo`, `restThree` are `135/16` times
the difference of the two exponent-space integrals of the model. -/
private lemma rest_integral_identity :
    restOne + restTwo + restThree =
      (135 / 16) * (0.5644 * (∫ x in (89 / 462 : ℝ)..(17 / 54 : ℝ),
            (1 / 2) * Real.log ((89 / 288 - (29 / 48) * x) / (16 / 135)) ^ 2 / x)
        - 0.0027 * (∫ x in (89 / 462 : ℝ)..(13 / 45 : ℝ),
            (1 / 2) * Real.log (((71 / 135 - x) / 2) / (16 / 135)) ^ 2 / x)) := by
  -- split the cap integral at the switch point
  have hcapfun : ∀ (A B : ℝ), (89 / 462 : ℝ) ≤ A → B ≤ 17 / 54 →
      ContinuousOn (fun x : ℝ => (1 / 2) * Real.log ((89 / 288 - (29 / 48) * x) / (16 / 135)) ^ 2 / x)
        (Set.Icc A B) := by
    intro A B hA hB
    refine ContinuousOn.div ?_ continuousOn_id ?_
    · refine ContinuousOn.mul continuousOn_const ?_
      refine ContinuousOn.pow ?_ 2
      refine ContinuousOn.log ?_ ?_
      · exact (continuousOn_const.sub (continuousOn_id.const_mul _)).div_const _
      · intro x hx
        have hl : (0 : ℝ) < 89 / 288 - (29 / 48) * x := by
          have h1 : (89 / 462 : ℝ) ≤ x := le_trans hA hx.1
          have h2 : x ≤ 17 / 54 := le_trans hx.2 hB
          nlinarith
        positivity
    · intro x hx
      have h1 : (89 / 462 : ℝ) ≤ x := le_trans hA hx.1
      have : (0 : ℝ) < x := by linarith
      exact this.ne'
  have hcap : (∫ x in (89 / 462 : ℝ)..(17 / 54 : ℝ),
        (1 / 2) * Real.log ((89 / 288 - (29 / 48) * x) / (16 / 135)) ^ 2 / x) =
      (∫ x in (89 / 462 : ℝ)..(13 / 45 : ℝ),
        (1 / 2) * Real.log ((89 / 288 - (29 / 48) * x) / (16 / 135)) ^ 2 / x) +
      (∫ x in (13 / 45 : ℝ)..(17 / 54 : ℝ),
        (1 / 2) * Real.log ((89 / 288 - (29 / 48) * x) / (16 / 135)) ^ 2 / x) := by
    have i1 : IntervalIntegrable
        (fun x : ℝ => (1 / 2) * Real.log ((89 / 288 - (29 / 48) * x) / (16 / 135)) ^ 2 / x)
        MeasureTheory.volume (89 / 462 : ℝ) (13 / 45) :=
      (hcapfun (89 / 462) (13 / 45) le_rfl (by norm_num)).intervalIntegrable_of_Icc
        (by norm_num : (89 / 462 : ℝ) ≤ 13 / 45)
    have i2 : IntervalIntegrable
        (fun x : ℝ => (1 / 2) * Real.log ((89 / 288 - (29 / 48) * x) / (16 / 135)) ^ 2 / x)
        MeasureTheory.volume (13 / 45 : ℝ) (17 / 54) :=
      (hcapfun (13 / 45) (17 / 54) (by norm_num) le_rfl).intervalIntegrable_of_Icc
        (by norm_num : (13 / 45 : ℝ) ≤ 17 / 54)
    exact (intervalIntegral.integral_add_adjacent_intervals i1 i2).symm
  -- the three definitions
  have e1 : (∫ x in (89 / 462 : ℝ)..(13 / 45 : ℝ),
        (1 / 2) * Real.log (((71 / 135 - x) / 2) / (16 / 135)) ^ 2 / x) =
      (1 / 2) * ∫ x in (89 / 462 : ℝ)..(13 / 45 : ℝ),
        Real.log (71 / 32 + (-135 / 32) * x) ^ 2 / x := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr (fun x _ => ?_)
    rw [rest_log_switch_eq]
    ring
  have e2 : (∫ x in (89 / 462 : ℝ)..(13 / 45 : ℝ),
        (1 / 2) * Real.log ((89 / 288 - (29 / 48) * x) / (16 / 135)) ^ 2 / x) =
      (1 / 2) * ∫ x in (89 / 462 : ℝ)..(13 / 45 : ℝ),
        Real.log (1335 / 512 + (-1305 / 256) * x) ^ 2 / x := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr (fun x _ => ?_)
    rw [rest_log_cap_eq]
    ring
  have e3 : (∫ x in (13 / 45 : ℝ)..(17 / 54 : ℝ),
        (1 / 2) * Real.log ((89 / 288 - (29 / 48) * x) / (16 / 135)) ^ 2 / x) =
      (1 / 2) * ∫ x in (13 / 45 : ℝ)..(17 / 54 : ℝ),
        Real.log (1335 / 512 + (-1305 / 256) * x) ^ 2 / x := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr (fun x _ => ?_)
    rw [rest_log_cap_eq]
    ring
  rw [Numeric565.restOne, Numeric565.restTwo, Numeric565.restThree, hcap, e1, e2, e3]
  ring

/-- In exponent coordinates, the lower weight branch is exactly `y ≤ (71/135 - x)/2`. -/
private lemma rest_low_iff {Y p q x y : ℝ} (hY : 1 < Y) (hp : 0 < p) (hq : 0 < q)
    (hx : x = Real.log p / Real.log Y) (hy : y = Real.log q / Real.log Y) :
    p * q ^ 2 ≤ Y ^ (71 / 135 : ℝ) ↔ y ≤ (71 / 135 - x) / 2 := by
  have hY0 : (0 : ℝ) < Y := by linarith
  have hlY : (0 : ℝ) < Real.log Y := Real.log_pos hY
  have hpx : Real.log p = x * Real.log Y := by
    rw [hx, div_mul_cancel₀ _ hlY.ne']
  have hqy : Real.log q = y * Real.log Y := by
    rw [hy, div_mul_cancel₀ _ hlY.ne']
  have hlog : Real.log (p * q ^ 2) = (x + 2 * y) * Real.log Y := by
    rw [Real.log_mul hp.ne' (pow_ne_zero 2 hq.ne'), Real.log_pow, hpx, hqy]
    push_cast
    ring
  constructor
  · intro h
    have h1 := Real.log_le_log (by positivity : (0 : ℝ) < p * q ^ 2) h
    rw [hlog, Real.log_rpow hY0] at h1
    nlinarith
  · intro h
    apply (Real.log_le_log_iff (by positivity : (0 : ℝ) < p * q ^ 2)
      (Real.rpow_pos_of_pos hY0 _)).mp
    rw [hlog, Real.log_rpow hY0]
    nlinarith

/-- Exponent-space bounds of a source pair in the unselected domain. -/
private lemma rest_pair_exponent {Y : ℝ} {n p q : ℕ} (hY : 1 < Y)
    (hmem : (p, q) ∈ pairDomain false Y n) :
    (89 / 462 : ℝ) < Real.log p / Real.log Y ∧
      Real.log p / Real.log Y ≤ 17 / 54 ∧
      (16 / 135 : ℝ) < Real.log q / Real.log Y ∧
      Real.log q / Real.log Y < 89 / 288 - (29 / 48) * (Real.log p / Real.log Y) := by
  have hY0 : (0 : ℝ) < Y := by linarith
  have hlY : (0 : ℝ) < Real.log Y := Real.log_pos hY
  obtain ⟨hp, hαp, hq, hαq, hqp, hpc, hqcap, hlogq⟩ := rest_domain_facts hY hmem
  have hplow := rest_p_low hY hmem
  have hpl : (89 / 462 : ℝ) * Real.log Y < Real.log p := by
    have h := Real.log_lt_log (Real.rpow_pos_of_pos hY0 _) hplow
    rwa [Real.log_rpow hY0] at h
  have hpu : Real.log p ≤ (17 / 54 : ℝ) * Real.log Y := by
    have hp0 : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.pos
    have h := Real.log_le_log hp0 hpc
    rwa [Real.log_rpow hY0] at h
  have hql : (16 / 135 : ℝ) * Real.log Y < Real.log q := by
    have h := Real.log_lt_log (Real.rpow_pos_of_pos hY0 _) hαq
    rwa [Real.log_rpow hY0] at h
  refine ⟨(lt_div_iff₀ hlY).2 hpl, (div_le_iff₀ hlY).2 hpu,
    (lt_div_iff₀ hlY).2 hql, (div_lt_iff₀ hlY).2 ?_⟩
  have hpdiv : Real.log (p : ℝ) / Real.log Y * Real.log Y = Real.log p :=
    div_mul_cancel₀ _ hlY.ne'
  nlinarith

/-- A positive real is the corresponding power of `Y` at its logarithmic exponent. -/
private lemma rest_rpow_log {Y t : ℝ} (hY : 1 < Y) (ht : 0 < t) :
    Y ^ (Real.log t / Real.log Y : ℝ) = t := by
  have hY0 : (0 : ℝ) < Y := by linarith
  have hlY : (0 : ℝ) < Real.log Y := Real.log_pos hY
  rw [Real.rpow_def_of_pos hY0, mul_comm, div_mul_cancel₀ _ hlY.ne', Real.exp_log ht]

/-- The logarithmic `q`-weight is nonnegative above the base power. -/
private lemma rest_log_weight_nonneg {Y : ℝ} {q : ℕ} (hY : 1 < Y)
    (hq : Y ^ (16 / 135 : ℝ) < (q : ℝ)) :
    0 ≤ Real.log (Real.log q / Real.log Y / (16 / 135)) := by
  have hY0 : (0 : ℝ) < Y := by linarith
  have hlY : (0 : ℝ) < Real.log Y := Real.log_pos hY
  have hlog : (16 / 135 : ℝ) * Real.log Y < Real.log q := by
    have h := Real.log_lt_log (Real.rpow_pos_of_pos hY0 _) hq
    rwa [Real.log_rpow hY0] at h
  have hy : (16 / 135 : ℝ) < Real.log q / Real.log Y := (lt_div_iff₀ hlY).2 hlog
  apply Real.log_nonneg
  exact (le_div_iff₀ (by norm_num : (0 : ℝ) < 16 / 135)).2 (by nlinarith)

/-- Above the switch point, a source fiber is dominated by its full logarithmic prime
window, with weight `0.5644`. -/
private lemma rest_q_sum_le_high {Y M : ℝ} {n p : ℕ} (hY : 1 < Y)
    (hL : 300 ≤ Real.log Y)
    (hM : M = (∑ p ∈ Nat.primesLE ⌊Y ^ (16 / 135 : ℝ)⌋₊, (1 : ℝ) / p) -
      Real.log (Real.log (Y ^ (16 / 135 : ℝ))))
    (hp : p ∈ (Finset.Ioc ⌊Y ^ (89 / 462 : ℝ)⌋₊ ⌊Y ^ (17 / 54 : ℝ)⌋₊).filter Nat.Prime)
    (hc : (13 / 45 : ℝ) ≤ Real.log p / Real.log Y) :
    (∑ q ∈ range (n + 1), if (p, q) ∈ pairDomain false Y n then
      (if (p : ℝ) * (q : ℝ) ^ 2 ≤ Y ^ (71 / 135 : ℝ) then (0.5617 : ℝ) else 0.5644) *
        Real.log (Real.log q / Real.log Y / (16 / 135)) / q else 0) ≤
      0.5644 * ((1 / 2) * Real.log ((89 / 288 - (29 / 48) *
        (Real.log p / Real.log Y)) / (16 / 135)) ^ 2) +
        4 * (4 / ((16 / 135) * Real.log Y)) := by
  have hY0 : (0 : ℝ) < Y := by linarith
  have hlY : (0 : ℝ) < Real.log Y := Real.log_pos hY
  have hp' := Finset.mem_filter.mp hp
  have hpI := Finset.mem_Ioc.mp hp'.1
  have hp0 : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp'.2.pos
  have hpl : Y ^ (89 / 462 : ℝ) < (p : ℝ) := by
    have h := (Nat.floor_lt (Real.rpow_nonneg hY0.le _)).mp hpI.1
    exact h
  have hpu : (p : ℝ) ≤ Y ^ (17 / 54 : ℝ) := by
    exact (Nat.floor_le (Real.rpow_nonneg hY0.le _)).trans' (by exact_mod_cast hpI.2)
  have hx1 : (89 / 462 : ℝ) ≤ Real.log p / Real.log Y := by
    apply (le_div_iff₀ hlY).2
    have h := Real.log_lt_log (Real.rpow_pos_of_pos hY0 _) hpl
    rw [Real.log_rpow hY0] at h
    exact h.le
  have hx2 : Real.log p / Real.log Y ≤ 17 / 54 := by
    apply (div_le_iff₀ hlY).2
    have h := Real.log_le_log hp0 hpu
    rwa [Real.log_rpow hY0] at h
  have hcap0 : (16 / 135 : ℝ) < 89 / 288 - (29 / 48) * (Real.log p / Real.log Y) :=
    rest_cap_gt_base hx1 hx2
  have hcap1 : 89 / 288 - (29 / 48) * (Real.log p / Real.log Y) ≤ 89 / 462 :=
    rest_cap_le_start hx1
  have hfull := abel_recip_log (Y := Y) (M := M) (A := 16 / 135)
    (B := 89 / 288 - (29 / 48) * (Real.log p / Real.log Y)) hY hL hM le_rfl
    hcap0.le hcap1
  have hbase : (1 / 2 : ℝ) * Real.log ((16 / 135) / (16 / 135)) ^ 2 = 0 := by norm_num
  rw [hbase, sub_zero] at hfull
  have hlogform (q : ℕ) : Real.log (Real.log q / ((16 / 135) * Real.log Y)) =
      Real.log (Real.log q / Real.log Y / (16 / 135)) := by
    congr 1
    rw [div_div, mul_comm]
  simp_rw [hlogform] at hfull
  have hpoint : ∀ q ∈ range (n + 1),
      (if (p, q) ∈ pairDomain false Y n then
        (if (p : ℝ) * (q : ℝ) ^ 2 ≤ Y ^ (71 / 135 : ℝ) then (0.5617 : ℝ) else 0.5644) *
          Real.log (Real.log q / Real.log Y / (16 / 135)) / q else 0) ≤
      0.5644 * (if q ∈ (Finset.Ioc ⌊Y ^ (16 / 135 : ℝ)⌋₊
          ⌊Y ^ (89 / 288 - (29 / 48) * (Real.log p / Real.log Y) : ℝ)⌋₊).filter Nat.Prime then
        Real.log (Real.log q / Real.log Y / (16 / 135)) / q else 0) := by
    intro q hq
    by_cases hm : (p, q) ∈ pairDomain false Y n
    · obtain ⟨hpP, hap, hqP, haq, hqp, hpc, hqcap0, hlogq⟩ := rest_domain_facts hY hm
      have he := rest_pair_exponent hY hm
      have hq0 : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hqP.pos
      have hbranch : ¬(p : ℝ) * (q : ℝ) ^ 2 ≤ Y ^ (71 / 135 : ℝ) := by
        intro hb
        have hy := (rest_low_iff hY hp0 hq0 rfl rfl).1 hb
        have hs := rest_switch_le_base hc
        nlinarith [he.2.2.1]
      have hqcap : (q : ℝ) < Y ^ (89 / 288 - (29 / 48) *
          (Real.log p / Real.log Y) : ℝ) := by
        have hqeq : (q : ℝ) = Y ^ (Real.log q / Real.log Y : ℝ) :=
          (rest_rpow_log hY hq0).symm
        rw [hqeq]
        exact Real.rpow_lt_rpow_of_exponent_lt hY he.2.2.2
      have hw : q ∈ (Finset.Ioc ⌊Y ^ (16 / 135 : ℝ)⌋₊
          ⌊Y ^ (89 / 288 - (29 / 48) * (Real.log p / Real.log Y) : ℝ)⌋₊).filter Nat.Prime := by
        apply Finset.mem_filter.mpr
        exact ⟨Finset.mem_Ioc.mpr ⟨(Nat.floor_lt (Real.rpow_nonneg hY0.le _)).mpr haq,
          Nat.le_floor hqcap.le⟩, hqP⟩
      simp [hm, hbranch, hw]
      ring_nf
      exact le_rfl
    · by_cases hw : q ∈ (Finset.Ioc ⌊Y ^ (16 / 135 : ℝ)⌋₊
          ⌊Y ^ (89 / 288 - (29 / 48) * (Real.log p / Real.log Y) : ℝ)⌋₊).filter Nat.Prime
      · have hw' := Finset.mem_filter.mp hw
        have hwI := Finset.mem_Ioc.mp hw'.1
        have haq : Y ^ (16 / 135 : ℝ) < (q : ℝ) :=
          (Nat.floor_lt (Real.rpow_nonneg hY0.le _)).mp hwI.1
        have hq0 : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hw'.2.pos
        have hnonneg := rest_log_weight_nonneg hY haq
        simp [hm, hw]
        positivity
      · simp [hm, hw]
  have hsum := Finset.sum_le_sum hpoint
  simp only [← Finset.mul_sum] at hsum
  have htail : (∑ q ∈ range (n + 1), if q ∈ (Finset.Ioc ⌊Y ^ (16 / 135 : ℝ)⌋₊
        ⌊Y ^ (89 / 288 - (29 / 48) * (Real.log p / Real.log Y) : ℝ)⌋₊).filter Nat.Prime then
      Real.log (Real.log q / Real.log Y / (16 / 135)) / q else 0) ≤
      ∑ q ∈ (Finset.Ioc ⌊Y ^ (16 / 135 : ℝ)⌋₊
        ⌊Y ^ (89 / 288 - (29 / 48) * (Real.log p / Real.log Y) : ℝ)⌋₊).filter Nat.Prime,
      Real.log (Real.log q / Real.log Y / (16 / 135)) / q := by
    rw [← Finset.sum_filter]
    refine Finset.sum_le_sum_of_subset_of_nonneg
      (fun q hq => (Finset.mem_filter.mp hq).2) ?_
    intro q hq _
    have hw' := Finset.mem_filter.mp hq
    have hwI := Finset.mem_Ioc.mp hw'.1
    have haq : Y ^ (16 / 135 : ℝ) < (q : ℝ) :=
      (Nat.floor_lt (Real.rpow_nonneg hY0.le _)).mp hwI.1
    have hq0 : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hw'.2.pos
    exact div_nonneg (rest_log_weight_nonneg hY haq) hq0.le
  have hsum' := hsum.trans (mul_le_mul_of_nonneg_left htail (by norm_num : (0 : ℝ) ≤ 0.5644))
  have hb := abs_le.mp hfull
  have hδ0 : (0 : ℝ) ≤ 4 / ((16 / 135) * Real.log Y) := by positivity
  calc
    _ ≤ 0.5644 * ∑ q ∈ (Finset.Ioc ⌊Y ^ (16 / 135 : ℝ)⌋₊
          ⌊Y ^ (89 / 288 - (29 / 48) * (Real.log p / Real.log Y) : ℝ)⌋₊).filter Nat.Prime,
        Real.log (Real.log q / Real.log Y / (16 / 135)) / q := hsum'
    _ ≤ 0.5644 * ((1 / 2) * Real.log ((89 / 288 - (29 / 48) *
          (Real.log p / Real.log Y)) / (16 / 135)) ^ 2 +
        (4 / ((16 / 135) * Real.log Y)) * 6) := by
      apply mul_le_mul_of_nonneg_left _ (by norm_num : (0 : ℝ) ≤ 0.5644)
      linarith [hb.2]
    _ ≤ _ := by nlinarith

/-- Extending a logarithmic prime window beyond the source range only adds nonnegative terms. -/
private lemma rest_range_window_le {Y A B : ℝ} {n : ℕ} (hY : 1 < Y)
    (hA : (16 / 135 : ℝ) ≤ A) :
    (∑ q ∈ range (n + 1), if q ∈ (Finset.Ioc ⌊Y ^ A⌋₊ ⌊Y ^ B⌋₊).filter Nat.Prime then
      Real.log (Real.log q / Real.log Y / (16 / 135)) / q else 0) ≤
      ∑ q ∈ (Finset.Ioc ⌊Y ^ A⌋₊ ⌊Y ^ B⌋₊).filter Nat.Prime,
      Real.log (Real.log q / Real.log Y / (16 / 135)) / q := by
  have hY0 : (0 : ℝ) < Y := by linarith
  rw [← Finset.sum_filter]
  refine Finset.sum_le_sum_of_subset_of_nonneg
    (fun q hq => (Finset.mem_filter.mp hq).2) ?_
  intro q hq _
  have hw' := Finset.mem_filter.mp hq
  have hwI := Finset.mem_Ioc.mp hw'.1
  have haq : Y ^ (16 / 135 : ℝ) < (q : ℝ) := by
    have hpow : Y ^ A < (q : ℝ) := (Nat.floor_lt (Real.rpow_nonneg hY0.le _)).mp hwI.1
    exact (Real.rpow_le_rpow_of_exponent_le hY.le hA).trans_lt hpow
  have hq0 : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hw'.2.pos
  exact div_nonneg (rest_log_weight_nonneg hY haq) hq0.le

/-- The two-window estimate also survives extension beyond the source range. -/
private lemma rest_range_two_window_le {Y A T B : ℝ} {n : ℕ} (hY : 1 < Y)
    (hA : (16 / 135 : ℝ) ≤ A) (hAT : A ≤ T) (hTB : T ≤ B) :
    (∑ q ∈ range (n + 1), (0.5644 * (if q ∈ (Finset.Ioc ⌊Y ^ A⌋₊ ⌊Y ^ B⌋₊).filter Nat.Prime then
          Real.log (Real.log q / Real.log Y / (16 / 135)) / q else 0) -
        0.0027 * (if q ∈ (Finset.Ioc ⌊Y ^ A⌋₊ ⌊Y ^ T⌋₊).filter Nat.Prime then
          Real.log (Real.log q / Real.log Y / (16 / 135)) / q else 0))) ≤
      0.5644 * (∑ q ∈ (Finset.Ioc ⌊Y ^ A⌋₊ ⌊Y ^ B⌋₊).filter Nat.Prime,
          Real.log (Real.log q / Real.log Y / (16 / 135)) / q) -
        0.0027 * (∑ q ∈ (Finset.Ioc ⌊Y ^ A⌋₊ ⌊Y ^ T⌋₊).filter Nat.Prime,
          Real.log (Real.log q / Real.log Y / (16 / 135)) / q) := by
  have hY0 : (0 : ℝ) < Y := by linarith
  have hpowAT : Y ^ A ≤ Y ^ T := Real.rpow_le_rpow_of_exponent_le hY.le hAT
  have hpowTB : Y ^ T ≤ Y ^ B := Real.rpow_le_rpow_of_exponent_le hY.le hTB
  have hsub : (Finset.Ioc ⌊Y ^ A⌋₊ ⌊Y ^ T⌋₊).filter Nat.Prime ⊆
      (Finset.Ioc ⌊Y ^ A⌋₊ ⌊Y ^ B⌋₊).filter Nat.Prime := by
    intro q hq
    have h1 := Finset.mem_filter.mp hq
    have h2 := Finset.mem_Ioc.mp h1.1
    exact Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨h2.1,
      h2.2.trans (Nat.floor_mono hpowTB)⟩, h1.2⟩
  have heq : (∑ q ∈ range (n + 1), (0.5644 * (if q ∈ (Finset.Ioc ⌊Y ^ A⌋₊ ⌊Y ^ B⌋₊).filter Nat.Prime then
          Real.log (Real.log q / Real.log Y / (16 / 135)) / q else 0) -
        0.0027 * (if q ∈ (Finset.Ioc ⌊Y ^ A⌋₊ ⌊Y ^ T⌋₊).filter Nat.Prime then
          Real.log (Real.log q / Real.log Y / (16 / 135)) / q else 0))) =
      ∑ q ∈ range (n + 1), if q ∈ (Finset.Ioc ⌊Y ^ A⌋₊ ⌊Y ^ B⌋₊).filter Nat.Prime then
        0.5644 * (Real.log (Real.log q / Real.log Y / (16 / 135)) / q) -
          0.0027 * (if q ∈ (Finset.Ioc ⌊Y ^ A⌋₊ ⌊Y ^ T⌋₊).filter Nat.Prime then
            Real.log (Real.log q / Real.log Y / (16 / 135)) / q else 0) else 0 := by
    apply Finset.sum_congr rfl
    intro q hq
    by_cases hBmem : q ∈ (Finset.Ioc ⌊Y ^ A⌋₊ ⌊Y ^ B⌋₊).filter Nat.Prime
    · simp [hBmem]
    · have hTmem : q ∉ (Finset.Ioc ⌊Y ^ A⌋₊ ⌊Y ^ T⌋₊).filter Nat.Prime :=
        fun h => hBmem (hsub h)
      simp [hBmem, hTmem]
  rw [heq, ← Finset.sum_filter]
  have hnonneg : ∀ q ∈ (Finset.Ioc ⌊Y ^ A⌋₊ ⌊Y ^ B⌋₊).filter Nat.Prime,
      q ∉ (range (n + 1)).filter (fun q =>
        q ∈ (Finset.Ioc ⌊Y ^ A⌋₊ ⌊Y ^ B⌋₊).filter Nat.Prime) →
      0 ≤ 0.5644 * (Real.log (Real.log q / Real.log Y / (16 / 135)) / q) -
        0.0027 * (if q ∈ (Finset.Ioc ⌊Y ^ A⌋₊ ⌊Y ^ T⌋₊).filter Nat.Prime then
          Real.log (Real.log q / Real.log Y / (16 / 135)) / q else 0) := by
    intro q hq _
    have hF := Finset.mem_filter.mp hq
    have hI := Finset.mem_Ioc.mp hF.1
    have haqA : Y ^ A < (q : ℝ) := (Nat.floor_lt (Real.rpow_nonneg hY0.le _)).mp hI.1
    have haq : Y ^ (16 / 135 : ℝ) < (q : ℝ) :=
      (Real.rpow_le_rpow_of_exponent_le hY.le hA).trans_lt haqA
    have hq0 : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hF.2.pos
    have hnonneg : 0 ≤ Real.log (Real.log q / Real.log Y / (16 / 135)) / q :=
      div_nonneg (rest_log_weight_nonneg hY haq) hq0.le
    by_cases hTmem : q ∈ (Finset.Ioc ⌊Y ^ A⌋₊ ⌊Y ^ T⌋₊).filter Nat.Prime
    · simp [hTmem]
      nlinarith
    · simp [hTmem]
      positivity
  have hbound := Finset.sum_le_sum_of_subset_of_nonneg
    (fun q hq => (Finset.mem_filter.mp hq).2) hnonneg
  simp only [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_filter,
    Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr hsub] at hbound
  simpa only [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_filter,
    Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr hsub] using hbound

/-- Below the switch point, a source fiber is the full window minus its low-window
correction, with weights `0.5644` and `0.0027`. -/
private lemma rest_q_sum_le_low {Y M : ℝ} {n p : ℕ} (hY : 1 < Y)
    (hL : 300 ≤ Real.log Y)
    (hM : M = (∑ p ∈ Nat.primesLE ⌊Y ^ (16 / 135 : ℝ)⌋₊, (1 : ℝ) / p) -
      Real.log (Real.log (Y ^ (16 / 135 : ℝ))))
    (hp : p ∈ (Finset.Ioc ⌊Y ^ (89 / 462 : ℝ)⌋₊ ⌊Y ^ (17 / 54 : ℝ)⌋₊).filter Nat.Prime)
    (hc : Real.log p / Real.log Y ≤ (13 / 45 : ℝ)) :
    (∑ q ∈ range (n + 1), if (p, q) ∈ pairDomain false Y n then
      (if (p : ℝ) * (q : ℝ) ^ 2 ≤ Y ^ (71 / 135 : ℝ) then (0.5617 : ℝ) else 0.5644) *
        Real.log (Real.log q / Real.log Y / (16 / 135)) / q else 0) ≤
      0.5644 * ((1 / 2) * Real.log ((89 / 288 - (29 / 48) *
        (Real.log p / Real.log Y)) / (16 / 135)) ^ 2) -
        0.0027 * ((1 / 2) * Real.log (((71 / 135 -
          (Real.log p / Real.log Y)) / 2) / (16 / 135)) ^ 2) +
        4 * (4 / ((16 / 135) * Real.log Y)) := by
  have hY0 : (0 : ℝ) < Y := by linarith
  have hlY : (0 : ℝ) < Real.log Y := Real.log_pos hY
  have hp' := Finset.mem_filter.mp hp
  have hpI := Finset.mem_Ioc.mp hp'.1
  have hp0 : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp'.2.pos
  have hpl : Y ^ (89 / 462 : ℝ) < (p : ℝ) :=
    (Nat.floor_lt (Real.rpow_nonneg hY0.le _)).mp hpI.1
  have hpu : (p : ℝ) ≤ Y ^ (17 / 54 : ℝ) :=
    (Nat.floor_le (Real.rpow_nonneg hY0.le _)).trans' (by exact_mod_cast hpI.2)
  have hx1 : (89 / 462 : ℝ) ≤ Real.log p / Real.log Y := by
    apply (le_div_iff₀ hlY).2
    have h := Real.log_lt_log (Real.rpow_pos_of_pos hY0 _) hpl
    rw [Real.log_rpow hY0] at h
    exact h.le
  have hx2 : Real.log p / Real.log Y ≤ 17 / 54 := by
    apply (div_le_iff₀ hlY).2
    have h := Real.log_le_log hp0 hpu
    rwa [Real.log_rpow hY0] at h
  have hcap0 := rest_cap_gt_base hx1 hx2
  have hcap1 := rest_cap_le_start hx1
  have hswitch0 := rest_base_le_switch hc
  have hswitch1 := rest_switch_le_start hx1
  have hswitchcap := rest_switch_lt_cap hx1 hx2
  have hfull := abel_recip_log (Y := Y) (M := M) (A := 16 / 135)
    (B := 89 / 288 - (29 / 48) * (Real.log p / Real.log Y)) hY hL hM le_rfl
    hcap0.le hcap1
  have hlow := abel_recip_log (Y := Y) (M := M) (A := 16 / 135)
    (B := (71 / 135 - Real.log p / Real.log Y) / 2) hY hL hM le_rfl
    hswitch0 hswitch1
  have hbase : (1 / 2 : ℝ) * Real.log ((16 / 135) / (16 / 135)) ^ 2 = 0 := by norm_num
  rw [hbase, sub_zero] at hfull hlow
  have hlogform (q : ℕ) : Real.log (Real.log q / ((16 / 135) * Real.log Y)) =
      Real.log (Real.log q / Real.log Y / (16 / 135)) := by
    congr 1
    rw [div_div, mul_comm]
  simp_rw [hlogform] at hfull hlow
  have hsub : (Finset.Ioc ⌊Y ^ (16 / 135 : ℝ)⌋₊
      ⌊Y ^ ((71 / 135 - Real.log p / Real.log Y) / 2 : ℝ)⌋₊).filter Nat.Prime ⊆
      (Finset.Ioc ⌊Y ^ (16 / 135 : ℝ)⌋₊
      ⌊Y ^ (89 / 288 - (29 / 48) * (Real.log p / Real.log Y) : ℝ)⌋₊).filter Nat.Prime := by
    intro q hq
    have h1 := Finset.mem_filter.mp hq
    have h2 := Finset.mem_Ioc.mp h1.1
    refine Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨h2.1, h2.2.trans ?_⟩, h1.2⟩
    exact Nat.floor_mono (Real.rpow_le_rpow_of_exponent_le hY.le hswitchcap.le)
  have hpoint : ∀ q ∈ range (n + 1),
      (if (p, q) ∈ pairDomain false Y n then
        (if (p : ℝ) * (q : ℝ) ^ 2 ≤ Y ^ (71 / 135 : ℝ) then (0.5617 : ℝ) else 0.5644) *
          Real.log (Real.log q / Real.log Y / (16 / 135)) / q else 0) ≤
      (0.5644 * (if q ∈ (Finset.Ioc ⌊Y ^ (16 / 135 : ℝ)⌋₊
          ⌊Y ^ (89 / 288 - (29 / 48) * (Real.log p / Real.log Y) : ℝ)⌋₊).filter Nat.Prime then
          Real.log (Real.log q / Real.log Y / (16 / 135)) / q else 0) -
        0.0027 * (if q ∈ (Finset.Ioc ⌊Y ^ (16 / 135 : ℝ)⌋₊
          ⌊Y ^ ((71 / 135 - Real.log p / Real.log Y) / 2 : ℝ)⌋₊).filter Nat.Prime then
          Real.log (Real.log q / Real.log Y / (16 / 135)) / q else 0)) := by
    intro q hq
    by_cases hm : (p, q) ∈ pairDomain false Y n
    · obtain ⟨hpP, hap, hqP, haq, hqp, hpc, hqcap0, hlogq⟩ := rest_domain_facts hY hm
      have he := rest_pair_exponent hY hm
      have hq0 : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hqP.pos
      have hqcap : (q : ℝ) < Y ^ (89 / 288 - (29 / 48) *
          (Real.log p / Real.log Y) : ℝ) := by
        have hqeq : (q : ℝ) = Y ^ (Real.log q / Real.log Y : ℝ) :=
          (rest_rpow_log hY hq0).symm
        rw [hqeq]
        exact Real.rpow_lt_rpow_of_exponent_lt hY he.2.2.2
      have hf : q ∈ (Finset.Ioc ⌊Y ^ (16 / 135 : ℝ)⌋₊
          ⌊Y ^ (89 / 288 - (29 / 48) * (Real.log p / Real.log Y) : ℝ)⌋₊).filter Nat.Prime := by
        exact Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr
          ⟨(Nat.floor_lt (Real.rpow_nonneg hY0.le _)).mpr haq, Nat.le_floor hqcap.le⟩, hqP⟩
      by_cases hb : (p : ℝ) * (q : ℝ) ^ 2 ≤ Y ^ (71 / 135 : ℝ)
      · have hy := (rest_low_iff hY hp0 hq0 rfl rfl).1 hb
        have hqT : (q : ℝ) ≤ Y ^ ((71 / 135 - Real.log p / Real.log Y) / 2 : ℝ) := by
          have hqeq : (q : ℝ) = Y ^ (Real.log q / Real.log Y : ℝ) :=
            (rest_rpow_log hY hq0).symm
          rw [hqeq]
          exact Real.rpow_le_rpow_of_exponent_le hY.le hy
        have hl : q ∈ (Finset.Ioc ⌊Y ^ (16 / 135 : ℝ)⌋₊
            ⌊Y ^ ((71 / 135 - Real.log p / Real.log Y) / 2 : ℝ)⌋₊).filter Nat.Prime := by
          exact Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr
            ⟨(Nat.floor_lt (Real.rpow_nonneg hY0.le _)).mpr haq, Nat.le_floor hqT⟩, hqP⟩
        simp [hm, hb, hf, hl]
        ring_nf
        exact le_rfl
      · have hy : (71 / 135 - Real.log p / Real.log Y) / 2 < Real.log q / Real.log Y := by
          apply lt_of_not_ge
          intro hnot
          exact hb ((rest_low_iff hY hp0 hq0 rfl rfl).2 hnot)
        have hqT : Y ^ ((71 / 135 - Real.log p / Real.log Y) / 2 : ℝ) < (q : ℝ) := by
          have hqeq : (q : ℝ) = Y ^ (Real.log q / Real.log Y : ℝ) :=
            (rest_rpow_log hY hq0).symm
          rw [hqeq]
          exact Real.rpow_lt_rpow_of_exponent_lt hY hy
        have hl : q ∉ (Finset.Ioc ⌊Y ^ (16 / 135 : ℝ)⌋₊
            ⌊Y ^ ((71 / 135 - Real.log p / Real.log Y) / 2 : ℝ)⌋₊).filter Nat.Prime := by
          intro h
          have hI := Finset.mem_Ioc.mp (Finset.mem_filter.mp h).1
          have hle : (q : ℝ) ≤ Y ^ ((71 / 135 - Real.log p / Real.log Y) / 2 : ℝ) := by
            have h1 : (q : ℝ) ≤ (⌊Y ^ ((71 / 135 - Real.log p / Real.log Y) / 2 : ℝ)⌋₊ : ℝ) := by
              exact_mod_cast hI.2
            exact h1.trans (Nat.floor_le (Real.rpow_nonneg hY0.le _))
          linarith
        simp [hm, hb, hf, hl]
        ring_nf
        exact le_rfl
    · by_cases hl : q ∈ (Finset.Ioc ⌊Y ^ (16 / 135 : ℝ)⌋₊
          ⌊Y ^ ((71 / 135 - Real.log p / Real.log Y) / 2 : ℝ)⌋₊).filter Nat.Prime
      · have hf := hsub hl
        have hI := Finset.mem_Ioc.mp (Finset.mem_filter.mp hl).1
        have haq : Y ^ (16 / 135 : ℝ) < (q : ℝ) :=
          (Nat.floor_lt (Real.rpow_nonneg hY0.le _)).mp hI.1
        have hq0 : (0 : ℝ) < (q : ℝ) := by
          exact_mod_cast (Finset.mem_filter.mp hl).2.pos
        have hnonneg : 0 ≤ Real.log (Real.log q / Real.log Y / (16 / 135)) / q :=
          div_nonneg (rest_log_weight_nonneg hY haq) hq0.le
        simp [hm, hf, hl]
        nlinarith
      · by_cases hf : q ∈ (Finset.Ioc ⌊Y ^ (16 / 135 : ℝ)⌋₊
            ⌊Y ^ (89 / 288 - (29 / 48) * (Real.log p / Real.log Y) : ℝ)⌋₊).filter Nat.Prime
        · have hI := Finset.mem_Ioc.mp (Finset.mem_filter.mp hf).1
          have haq : Y ^ (16 / 135 : ℝ) < (q : ℝ) :=
            (Nat.floor_lt (Real.rpow_nonneg hY0.le _)).mp hI.1
          have hq0 : (0 : ℝ) < (q : ℝ) := by
            exact_mod_cast (Finset.mem_filter.mp hf).2.pos
          have hnonneg := rest_log_weight_nonneg hY haq
          simp [hm, hf, hl]
          positivity
        · simp [hm, hf, hl]
  have hsum := Finset.sum_le_sum hpoint
  simp only [Finset.sum_sub_distrib, ← Finset.mul_sum] at hsum
  have htail := rest_range_two_window_le (Y := Y) (n := n) (A := 16 / 135)
    (T := (71 / 135 - Real.log p / Real.log Y) / 2)
    (B := 89 / 288 - (29 / 48) * (Real.log p / Real.log Y)) hY le_rfl hswitch0 hswitchcap.le
  simp only [Finset.sum_sub_distrib, ← Finset.mul_sum] at htail
  have hsum' := hsum.trans htail
  have hbF := abs_le.mp hfull
  have hbL := abs_le.mp hlow
  have hδ0 : (0 : ℝ) ≤ 4 / ((16 / 135) * Real.log Y) := by positivity
  calc
    _ ≤ 0.5644 * (∑ q ∈ (Finset.Ioc ⌊Y ^ (16 / 135 : ℝ)⌋₊
          ⌊Y ^ (89 / 288 - (29 / 48) * (Real.log p / Real.log Y) : ℝ)⌋₊).filter Nat.Prime,
          Real.log (Real.log q / Real.log Y / (16 / 135)) / q) -
        0.0027 * (∑ q ∈ (Finset.Ioc ⌊Y ^ (16 / 135 : ℝ)⌋₊
          ⌊Y ^ ((71 / 135 - Real.log p / Real.log Y) / 2 : ℝ)⌋₊).filter Nat.Prime,
          Real.log (Real.log q / Real.log Y / (16 / 135)) / q) := hsum'
    _ ≤ 0.5644 * ((1 / 2) * Real.log ((89 / 288 - (29 / 48) *
          (Real.log p / Real.log Y)) / (16 / 135)) ^ 2 +
          (4 / ((16 / 135) * Real.log Y)) * 6) -
        0.0027 * ((1 / 2) * Real.log (((71 / 135 -
          (Real.log p / Real.log Y)) / 2) / (16 / 135)) ^ 2 -
          (4 / ((16 / 135) * Real.log Y)) * 6) := by
      have hFu : (∑ q ∈ (Finset.Ioc ⌊Y ^ (16 / 135 : ℝ)⌋₊
          ⌊Y ^ (89 / 288 - (29 / 48) * (Real.log p / Real.log Y) : ℝ)⌋₊).filter Nat.Prime,
          Real.log (Real.log q / Real.log Y / (16 / 135)) / q) ≤
          (1 / 2) * Real.log ((89 / 288 - (29 / 48) *
            (Real.log p / Real.log Y)) / (16 / 135)) ^ 2 +
            (4 / ((16 / 135) * Real.log Y)) * 6 := by linarith [hbF.2]
      have hLl : (1 / 2) * Real.log (((71 / 135 -
          (Real.log p / Real.log Y)) / 2) / (16 / 135)) ^ 2 -
          (4 / ((16 / 135) * Real.log Y)) * 6 ≤
          ∑ q ∈ (Finset.Ioc ⌊Y ^ (16 / 135 : ℝ)⌋₊
          ⌊Y ^ ((71 / 135 - Real.log p / Real.log Y) / 2 : ℝ)⌋₊).filter Nat.Prime,
          Real.log (Real.log q / Real.log Y / (16 / 135)) / q := by linarith [hbL.1]
      nlinarith
    _ ≤ _ := by nlinarith

/-- Outer Abel summation for the cap weight. -/
private lemma rest_cap_outer_le {Y M : ℝ} (hY : 1 < Y) (hL : 300 ≤ Real.log Y)
    (hM : M = (∑ p ∈ Nat.primesLE ⌊Y ^ (16 / 135 : ℝ)⌋₊, (1 : ℝ) / p) -
      Real.log (Real.log (Y ^ (16 / 135 : ℝ)))) :
    (∑ p ∈ (Finset.Ioc ⌊Y ^ (89 / 462 : ℝ)⌋₊ ⌊Y ^ (17 / 54 : ℝ)⌋₊).filter Nat.Prime,
      ((1 / 2) * Real.log ((89 / 288 - (29 / 48) *
        (Real.log p / Real.log Y)) / (16 / 135)) ^ 2) / p) ≤
      (∫ x in (89 / 462 : ℝ)..(17 / 54 : ℝ),
        (1 / 2) * Real.log ((89 / 288 - (29 / 48) * x) / (16 / 135)) ^ 2 / x) +
        (4 / ((16 / 135) * Real.log Y)) * 6 := by
  apply outer_abel hY hL hM le_rfl (by norm_num) (by norm_num)
    (Φ := fun x : ℝ => (1 / 2) * Real.log ((89 / 288 - (29 / 48) * x) / (16 / 135)) ^ 2)
    (Φ' := fun x : ℝ => Real.log ((89 / 288 - (29 / 48) * x) / (16 / 135)) *
      (-(29 / 48)) / (89 / 288 - (29 / 48) * x))
  · intro x hx
    have hs : (0 : ℝ) < 89 / 288 - (29 / 48) * x := by
      have hs0 := rest_cap_gt_base hx.1 hx.2
      norm_num at hs0 ⊢
      linarith
    have hm : HasDerivAt (fun u : ℝ => u * (29 / 48)) (29 / 48) x := by
      simpa using (hasDerivAt_id x).mul_const (29 / 48 : ℝ)
    have hlin : HasDerivAt (fun u : ℝ => 89 / 288 - (29 / 48) * u) (-(29 / 48)) x := by
      simpa [mul_comm] using hm.const_sub (89 / 288 : ℝ)
    have hlog := (hlin.div_const (16 / 135)).log (by positivity)
    have hpow := hlog.pow 2
    have hconst := hpow.const_mul (1 / 2)
    convert hconst using 1 <;> field_simp <;> ring
  · apply ContinuousOn.div
    · apply ContinuousOn.mul _ continuousOn_const
      apply ContinuousOn.log
      · exact (continuousOn_const.sub (continuousOn_id.const_mul _)).div_const _
      · intro x hx
        have hs0 := rest_cap_gt_base hx.1 hx.2
        positivity
    · exact continuousOn_const.sub (continuousOn_id.const_mul _)
    · intro x hx
      have hs0 := rest_cap_gt_base hx.1 hx.2
      positivity
  · intro x hx
    have hs0 := rest_cap_gt_base hx.1 hx.2
    have hs1 := rest_cap_le_start hx.1
    have hl := abs_log_div_base hs0.le hs1
    calc |(1 / 2 : ℝ) * Real.log ((89 / 288 - (29 / 48) * x) / (16 / 135)) ^ 2|
        = (1 / 2) * |Real.log ((89 / 288 - (29 / 48) * x) / (16 / 135))| ^ 2 := by
          rw [abs_mul, abs_pow]
          norm_num
      _ ≤ 2 := by nlinarith [abs_nonneg (Real.log ((89 / 288 - (29 / 48) * x) / (16 / 135)))]
  · intro x hx
    have hs0 := rest_cap_gt_base hx.1 hx.2
    have hs1 := rest_cap_le_start hx.1
    have hs : (0 : ℝ) < 89 / 288 - (29 / 48) * x := by
      norm_num at hs0 ⊢
      linarith
    have hl := abs_log_div_base hs0.le hs1
    rw [abs_div, abs_mul, abs_of_pos hs]
    have hconst : |(-(29 / 48) : ℝ)| = 29 / 48 := by norm_num
    rw [hconst, div_le_iff₀ hs]
    nlinarith [abs_nonneg (Real.log ((89 / 288 - (29 / 48) * x) / (16 / 135)))]

/-- Outer Abel summation for the switch weight. -/
private lemma rest_switch_outer_le {Y M : ℝ} (hY : 1 < Y) (hL : 300 ≤ Real.log Y)
    (hM : M = (∑ p ∈ Nat.primesLE ⌊Y ^ (16 / 135 : ℝ)⌋₊, (1 : ℝ) / p) -
      Real.log (Real.log (Y ^ (16 / 135 : ℝ)))) :
    (∑ p ∈ (Finset.Ioc ⌊Y ^ (89 / 462 : ℝ)⌋₊ ⌊Y ^ (13 / 45 : ℝ)⌋₊).filter Nat.Prime,
      ((1 / 2) * Real.log (((71 / 135 -
        (Real.log p / Real.log Y)) / 2) / (16 / 135)) ^ 2) / p) ≤
      (∫ x in (89 / 462 : ℝ)..(13 / 45 : ℝ),
        (1 / 2) * Real.log (((71 / 135 - x) / 2) / (16 / 135)) ^ 2 / x) +
        (4 / ((16 / 135) * Real.log Y)) * 6 := by
  apply outer_abel hY hL hM le_rfl (by norm_num) (by norm_num)
    (Φ := fun x : ℝ => (1 / 2) * Real.log (((71 / 135 - x) / 2) / (16 / 135)) ^ 2)
    (Φ' := fun x : ℝ => Real.log (((71 / 135 - x) / 2) / (16 / 135)) *
      (-(1 / 2)) / ((71 / 135 - x) / 2))
  · intro x hx
    have hm : HasDerivAt (fun u : ℝ => 71 / 135 - u) (-1) x := by
      simpa using (hasDerivAt_id x).const_sub (71 / 135 : ℝ)
    have hlin := hm.div_const 2
    have hs : (0 : ℝ) < (71 / 135 - x) / 2 := by
      have hs0 := rest_base_le_switch hx.2
      positivity
    have hlog := (hlin.div_const (16 / 135)).log (by positivity)
    have hpow := hlog.pow 2
    have hconst := hpow.const_mul (1 / 2)
    convert hconst using 1 <;> field_simp <;> ring
  · apply ContinuousOn.div
    · apply ContinuousOn.mul _ continuousOn_const
      apply ContinuousOn.log
      · exact ((continuousOn_const.sub continuousOn_id).div_const _).div_const _
      · intro x hx
        have hs0 := rest_base_le_switch hx.2
        positivity
    · exact (continuousOn_const.sub continuousOn_id).div_const _
    · intro x hx
      have hs0 := rest_base_le_switch hx.2
      positivity
  · intro x hx
    have hs0 := rest_base_le_switch hx.2
    have hs1 := rest_switch_le_start hx.1
    have hl := abs_log_div_base hs0 hs1
    calc |(1 / 2 : ℝ) * Real.log (((71 / 135 - x) / 2) / (16 / 135)) ^ 2|
        = (1 / 2) * |Real.log (((71 / 135 - x) / 2) / (16 / 135))| ^ 2 := by
          rw [abs_mul, abs_pow]
          norm_num
      _ ≤ 2 := by nlinarith [abs_nonneg (Real.log (((71 / 135 - x) / 2) / (16 / 135)))]
  · intro x hx
    have hs0 := rest_base_le_switch hx.2
    have hs1 := rest_switch_le_start hx.1
    have hs : (0 : ℝ) < (71 / 135 - x) / 2 := by positivity
    have hl := abs_log_div_base hs0 hs1
    rw [abs_div, abs_mul, abs_of_pos hs]
    have hconst : |(-(1 / 2) : ℝ)| = 1 / 2 := by norm_num
    rw [hconst, div_le_iff₀ hs]
    nlinarith [abs_nonneg (Real.log (((71 / 135 - x) / 2) / (16 / 135)))]

/-- The matching lower outer-Abel bound for the switch weight. -/
private lemma rest_switch_outer_ge {Y M : ℝ} (hY : 1 < Y) (hL : 300 ≤ Real.log Y)
    (hM : M = (∑ p ∈ Nat.primesLE ⌊Y ^ (16 / 135 : ℝ)⌋₊, (1 : ℝ) / p) -
      Real.log (Real.log (Y ^ (16 / 135 : ℝ)))) :
    (∫ x in (89 / 462 : ℝ)..(13 / 45 : ℝ),
        (1 / 2) * Real.log (((71 / 135 - x) / 2) / (16 / 135)) ^ 2 / x) -
        (4 / ((16 / 135) * Real.log Y)) * 6 ≤
      ∑ p ∈ (Finset.Ioc ⌊Y ^ (89 / 462 : ℝ)⌋₊ ⌊Y ^ (13 / 45 : ℝ)⌋₊).filter Nat.Prime,
        ((1 / 2) * Real.log (((71 / 135 -
          (Real.log p / Real.log Y)) / 2) / (16 / 135)) ^ 2) / p := by
  have hneg : (∑ p ∈ (Finset.Ioc ⌊Y ^ (89 / 462 : ℝ)⌋₊ ⌊Y ^ (13 / 45 : ℝ)⌋₊).filter Nat.Prime,
      (-((1 / 2) * Real.log (((71 / 135 -
        (Real.log p / Real.log Y)) / 2) / (16 / 135)) ^ 2)) / p) ≤
      (∫ x in (89 / 462 : ℝ)..(13 / 45 : ℝ),
        -((1 / 2) * Real.log (((71 / 135 - x) / 2) / (16 / 135)) ^ 2) / x) +
        (4 / ((16 / 135) * Real.log Y)) * 6 := by
    apply outer_abel hY hL hM le_rfl (by norm_num) (by norm_num)
      (Φ := fun x : ℝ => -((1 / 2) * Real.log (((71 / 135 - x) / 2) / (16 / 135)) ^ 2))
      (Φ' := fun x : ℝ => -(Real.log (((71 / 135 - x) / 2) / (16 / 135)) *
        (-(1 / 2)) / ((71 / 135 - x) / 2)))
    · intro x hx
      have hm : HasDerivAt (fun u : ℝ => 71 / 135 - u) (-1) x := by
        simpa using (hasDerivAt_id x).const_sub (71 / 135 : ℝ)
      have hlin := hm.div_const 2
      have hs : (0 : ℝ) < (71 / 135 - x) / 2 := by
        have hs0 := rest_base_le_switch hx.2
        positivity
      have hlog := (hlin.div_const (16 / 135)).log (by positivity)
      have hpow := hlog.pow 2
      have hconst := hpow.const_mul (1 / 2)
      have hn := hconst.neg
      convert hn using 1 <;> field_simp <;> ring
    · apply ContinuousOn.neg
      apply ContinuousOn.div
      · apply ContinuousOn.mul _ continuousOn_const
        apply ContinuousOn.log
        · exact ((continuousOn_const.sub continuousOn_id).div_const _).div_const _
        · intro x hx
          have hs0 := rest_base_le_switch hx.2
          positivity
      · exact (continuousOn_const.sub continuousOn_id).div_const _
      · intro x hx
        have hs0 := rest_base_le_switch hx.2
        positivity
    · intro x hx
      have hs0 := rest_base_le_switch hx.2
      have hs1 := rest_switch_le_start hx.1
      have hl := abs_log_div_base hs0 hs1
      rw [abs_neg]
      calc |(1 / 2 : ℝ) * Real.log (((71 / 135 - x) / 2) / (16 / 135)) ^ 2|
          = (1 / 2) * |Real.log (((71 / 135 - x) / 2) / (16 / 135))| ^ 2 := by
            rw [abs_mul, abs_pow]
            norm_num
        _ ≤ 2 := by nlinarith [abs_nonneg (Real.log (((71 / 135 - x) / 2) / (16 / 135)))]
    · intro x hx
      have hs0 := rest_base_le_switch hx.2
      have hs1 := rest_switch_le_start hx.1
      have hs : (0 : ℝ) < (71 / 135 - x) / 2 := by positivity
      have hl := abs_log_div_base hs0 hs1
      rw [abs_neg, abs_div, abs_mul, abs_of_pos hs]
      have hconst : |(-(1 / 2) : ℝ)| = 1 / 2 := by norm_num
      rw [hconst, div_le_iff₀ hs]
      nlinarith [abs_nonneg (Real.log (((71 / 135 - x) / 2) / (16 / 135)))]
  simp only [neg_div, Finset.sum_neg_distrib, intervalIntegral.integral_neg] at hneg
  linarith

/-- The full weighted logarithmic pair sum, before the final integral identity. -/
private lemma rest_pair_log_sum_le {Y M : ℝ} {n : ℕ} (hY : 1 < Y)
    (hL : 300 ≤ Real.log Y)
    (hM : M = (∑ p ∈ Nat.primesLE ⌊Y ^ (16 / 135 : ℝ)⌋₊, (1 : ℝ) / p) -
      Real.log (Real.log (Y ^ (16 / 135 : ℝ))))
    (hW : ∑ p ∈ Decomp588b.powerPrimes Y (16 / 135 - 0.0000001) (17 / 54),
      (1 : ℝ) / p ≤ 12) :
    (∑ pq ∈ pairDomain false Y n,
      (if (pq.1 : ℝ) * (pq.2 : ℝ) ^ 2 ≤ Y ^ (71 / 135 : ℝ) then (0.5617 : ℝ) else 0.5644) *
        Real.log (Real.log pq.2 / Real.log Y / (16 / 135)) /
          ((pq.1 : ℝ) * (pq.2 : ℝ))) ≤
      0.5644 * (∫ x in (89 / 462 : ℝ)..(17 / 54 : ℝ),
          (1 / 2) * Real.log ((89 / 288 - (29 / 48) * x) / (16 / 135)) ^ 2 / x) -
        0.0027 * (∫ x in (89 / 462 : ℝ)..(13 / 45 : ℝ),
          (1 / 2) * Real.log (((71 / 135 - x) / 2) / (16 / 135)) ^ 2 / x) +
        52 * (4 / ((16 / 135) * Real.log Y)) := by
  have hY0 : (0 : ℝ) < Y := by linarith
  have hlY : (0 : ℝ) < Real.log Y := Real.log_pos hY
  let P : Finset ℕ := (Finset.Ioc ⌊Y ^ (89 / 462 : ℝ)⌋₊
    ⌊Y ^ (17 / 54 : ℝ)⌋₊).filter Nat.Prime
  let P₀ : Finset ℕ := (Finset.Ioc ⌊Y ^ (89 / 462 : ℝ)⌋₊
    ⌊Y ^ (13 / 45 : ℝ)⌋₊).filter Nat.Prime
  have hsubpair : pairDomain false Y n ⊆ P ×ˢ range (n + 1) := by
    intro pq hpq
    obtain ⟨hp, hap, hq, haq, hqp, hpc, hqcap, hlogq⟩ := rest_domain_facts hY hpq
    have hpl := rest_p_low hY hpq
    have hP : pq.1 ∈ P := by
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_Ioc.mpr ⟨?_, ?_⟩, hp⟩
      · exact (Nat.floor_lt (Real.rpow_nonneg hY0.le _)).mpr hpl
      · exact Nat.le_floor hpc
    rw [pairDomain, Finset.mem_filter] at hpq
    exact Finset.mem_product.mpr ⟨hP, Finset.mem_product.mp hpq.1 |>.2⟩
  have hfiber : (∑ pq ∈ pairDomain false Y n,
      (if (pq.1 : ℝ) * (pq.2 : ℝ) ^ 2 ≤ Y ^ (71 / 135 : ℝ) then (0.5617 : ℝ) else 0.5644) *
        Real.log (Real.log pq.2 / Real.log Y / (16 / 135)) /
          ((pq.1 : ℝ) * (pq.2 : ℝ))) =
      ∑ p ∈ P, (1 / (p : ℝ)) * ∑ q ∈ range (n + 1),
        if (p, q) ∈ pairDomain false Y n then
          (if (p : ℝ) * (q : ℝ) ^ 2 ≤ Y ^ (71 / 135 : ℝ) then (0.5617 : ℝ) else 0.5644) *
            Real.log (Real.log q / Real.log Y / (16 / 135)) / q else 0 := by
    calc
      _ = ∑ pq ∈ P ×ˢ range (n + 1), if pq ∈ pairDomain false Y n then
          (if (pq.1 : ℝ) * (pq.2 : ℝ) ^ 2 ≤ Y ^ (71 / 135 : ℝ) then (0.5617 : ℝ) else 0.5644) *
            Real.log (Real.log pq.2 / Real.log Y / (16 / 135)) /
              ((pq.1 : ℝ) * (pq.2 : ℝ)) else 0 := by
        symm
        have h := Finset.sum_subset hsubpair
          (f := fun pq : ℕ × ℕ => if pq ∈ pairDomain false Y n then
            (if (pq.1 : ℝ) * (pq.2 : ℝ) ^ 2 ≤ Y ^ (71 / 135 : ℝ) then (0.5617 : ℝ) else 0.5644) *
              Real.log (Real.log pq.2 / Real.log Y / (16 / 135)) /
                ((pq.1 : ℝ) * (pq.2 : ℝ)) else 0)
          (by intro x _ hx; simp [hx])
        simpa [Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr hsubpair] using h.symm
      _ = ∑ p ∈ P, ∑ q ∈ range (n + 1), if (p, q) ∈ pairDomain false Y n then
          (if (p : ℝ) * (q : ℝ) ^ 2 ≤ Y ^ (71 / 135 : ℝ) then (0.5617 : ℝ) else 0.5644) *
            Real.log (Real.log q / Real.log Y / (16 / 135)) /
              ((p : ℝ) * (q : ℝ)) else 0 := by rw [Finset.sum_product]
      _ = _ := by
        apply Finset.sum_congr rfl
        intro p hp
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro q hq
        by_cases hm : (p, q) ∈ pairDomain false Y n
        · have hp0 : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (Finset.mem_filter.mp hp).2.pos
          simp only [hm, if_true]
          field_simp
        · simp [hm]
  have hpoint : ∀ p ∈ P, (1 / (p : ℝ)) * ∑ q ∈ range (n + 1),
      (if (p, q) ∈ pairDomain false Y n then
        (if (p : ℝ) * (q : ℝ) ^ 2 ≤ Y ^ (71 / 135 : ℝ) then (0.5617 : ℝ) else 0.5644) *
          Real.log (Real.log q / Real.log Y / (16 / 135)) / q else 0) ≤
      (1 / (p : ℝ)) * (0.5644 * ((1 / 2) * Real.log ((89 / 288 - (29 / 48) *
        (Real.log p / Real.log Y)) / (16 / 135)) ^ 2) -
        (if Real.log p / Real.log Y ≤ (13 / 45 : ℝ) then
          0.0027 * ((1 / 2) * Real.log (((71 / 135 -
            (Real.log p / Real.log Y)) / 2) / (16 / 135)) ^ 2) else 0) +
        4 * (4 / ((16 / 135) * Real.log Y))) := by
    intro p hp
    by_cases hc : Real.log p / Real.log Y ≤ (13 / 45 : ℝ)
    · have h := rest_q_sum_le_low (n := n) hY hL hM hp hc
      simp only [hc, if_true]
      exact mul_le_mul_of_nonneg_left h (by positivity)
    · have hc' : (13 / 45 : ℝ) ≤ Real.log p / Real.log Y := le_of_not_ge hc
      have h := rest_q_sum_le_high (n := n) hY hL hM hp hc'
      simp only [hc, if_false, sub_zero]
      exact mul_le_mul_of_nonneg_left h (by positivity)
  have hsum := hfiber.le.trans (Finset.sum_le_sum hpoint)
  have hIf : (∑ p ∈ P, if Real.log p / Real.log Y ≤ (13 / 45 : ℝ) then
        0.0027 * ((1 / 2) * Real.log (((71 / 135 -
          (Real.log p / Real.log Y)) / 2) / (16 / 135)) ^ 2) / p else 0) =
      ∑ p ∈ P₀, 0.0027 * ((1 / 2) * Real.log (((71 / 135 -
        (Real.log p / Real.log Y)) / 2) / (16 / 135)) ^ 2) / p := by
    have hsub : P₀ ⊆ P := by
      intro p hp
      have hP := Finset.mem_filter.mp hp
      have hI := Finset.mem_Ioc.mp hP.1
      exact Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨hI.1,
        hI.2.trans (Nat.floor_mono (Real.rpow_le_rpow_of_exponent_le hY.le (by norm_num)))⟩,
        hP.2⟩
    have hz (p : ℕ) (hp : p ∈ P₀) : Real.log p / Real.log Y ≤ (13 / 45 : ℝ) := by
      have hP := Finset.mem_filter.mp hp
      have hI := Finset.mem_Ioc.mp hP.1
      have hp0 : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hP.2.pos
      have hpu : (p : ℝ) ≤ Y ^ (13 / 45 : ℝ) :=
        (Nat.floor_le (Real.rpow_nonneg hY0.le _)).trans' (by exact_mod_cast hI.2)
      have hlog := Real.log_le_log hp0 hpu
      rw [Real.log_rpow hY0] at hlog
      exact (div_le_iff₀ hlY).2 hlog
    symm
    have h := Finset.sum_subset hsub
      (f := fun p : ℕ => if Real.log p / Real.log Y ≤ (13 / 45 : ℝ) then
        0.0027 * ((1 / 2) * Real.log (((71 / 135 -
          (Real.log p / Real.log Y)) / 2) / (16 / 135)) ^ 2) / p else 0)
      (by
        intro p hp hnp
        simp only [ite_eq_right_iff]
        intro hc
        exfalso
        apply hnp
        have hP := Finset.mem_filter.mp hp
        have hI := Finset.mem_Ioc.mp hP.1
        apply Finset.mem_filter.mpr
        refine ⟨Finset.mem_Ioc.mpr ⟨hI.1, ?_⟩, hP.2⟩
        apply Nat.le_floor
        have hp0 : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hP.2.pos
        have hpow : (p : ℝ) = Y ^ (Real.log p / Real.log Y : ℝ) := (rest_rpow_log hY hp0).symm
        rw [hpow]
        exact Real.rpow_le_rpow_of_exponent_le hY.le hc)
    have h0 : (∑ p ∈ P₀, if Real.log p / Real.log Y ≤ (13 / 45 : ℝ) then
        0.0027 * ((1 / 2) * Real.log (((71 / 135 -
          (Real.log p / Real.log Y)) / 2) / (16 / 135)) ^ 2) / p else 0) =
        ∑ p ∈ P₀, 0.0027 * ((1 / 2) * Real.log (((71 / 135 -
          (Real.log p / Real.log Y)) / 2) / (16 / 135)) ^ 2) / p := by
      apply Finset.sum_congr rfl
      intro p hp
      rw [if_pos (hz p hp)]
    exact h0.symm.trans h
  have hEq : (∑ p ∈ P, (1 / (p : ℝ)) * (0.5644 * ((1 / 2) * Real.log ((89 / 288 - (29 / 48) *
        (Real.log p / Real.log Y)) / (16 / 135)) ^ 2) -
        (if Real.log p / Real.log Y ≤ (13 / 45 : ℝ) then
          0.0027 * ((1 / 2) * Real.log (((71 / 135 -
            (Real.log p / Real.log Y)) / 2) / (16 / 135)) ^ 2) else 0) +
        4 * (4 / ((16 / 135) * Real.log Y)))) =
      0.5644 * (∑ p ∈ P, ((1 / 2) * Real.log ((89 / 288 - (29 / 48) *
        (Real.log p / Real.log Y)) / (16 / 135)) ^ 2) / p) -
        (∑ p ∈ P, if Real.log p / Real.log Y ≤ (13 / 45 : ℝ) then
          0.0027 * ((1 / 2) * Real.log (((71 / 135 -
            (Real.log p / Real.log Y)) / 2) / (16 / 135)) ^ 2) / p else 0) +
        4 * (4 / ((16 / 135) * Real.log Y)) * (∑ p ∈ P, (1 : ℝ) / p) := by
    simp only [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro p hp
    by_cases hc : Real.log p / Real.log Y ≤ (13 / 45 : ℝ) <;> simp [hc] <;> ring
  rw [hEq, hIf] at hsum
  have hPsum : (∑ p ∈ P, (1 : ℝ) / p) ≤ 12 := by
    have hsub : P ⊆ Decomp588b.powerPrimes Y (16 / 135 - 0.0000001) (17 / 54) := by
      intro p hp
      dsimp only [P] at hp
      have hP := Finset.mem_filter.mp hp
      have hI := Finset.mem_Ioc.mp hP.1
      have hpl : Y ^ (89 / 462 : ℝ) < (p : ℝ) :=
        (Nat.floor_lt (Real.rpow_nonneg hY0.le _)).mp hI.1
      have hpu : (p : ℝ) ≤ Y ^ (17 / 54 : ℝ) :=
        (Nat.floor_le (Real.rpow_nonneg hY0.le _)).trans' (by exact_mod_cast hI.2)
      apply (Decomp588b.mem_powerPrimes (by linarith) p).mpr
      refine ⟨hP.2, lt_trans ?_ hpl, hpu⟩
      exact Real.rpow_lt_rpow_of_exponent_lt hY (by norm_num)
    exact (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun x _ _ => by positivity)).trans hW
  have hcapOuter := rest_cap_outer_le hY hL hM
  have hswitchLower := rest_switch_outer_ge hY hL hM
  have hδ0 : (0 : ℝ) ≤ 4 / ((16 / 135) * Real.log Y) := by positivity
  change _ ≤ _ at hsum hcapOuter
  dsimp only [P, P₀] at hsum hcapOuter hswitchLower hPsum
  have hc := mul_le_mul_of_nonneg_left hcapOuter (by norm_num : (0 : ℝ) ≤ 0.5644)
  have hp := mul_le_mul_of_nonneg_left hPsum
    (show (0 : ℝ) ≤ 4 * (4 / ((16 / 135) * Real.log Y)) by positivity)
  calc
    _ ≤ 0.5644 * ((∫ x in (89 / 462 : ℝ)..(17 / 54 : ℝ),
          (1 / 2) * Real.log ((89 / 288 - (29 / 48) * x) / (16 / 135)) ^ 2 / x) +
          (4 / ((16 / 135) * Real.log Y)) * 6) -
        (∑ p ∈ (Finset.Ioc ⌊Y ^ (89 / 462 : ℝ)⌋₊ ⌊Y ^ (13 / 45 : ℝ)⌋₊).filter Nat.Prime,
          0.0027 * ((1 / 2) * Real.log (((71 / 135 -
            (Real.log p / Real.log Y)) / 2) / (16 / 135)) ^ 2) / p) +
        4 * (4 / ((16 / 135) * Real.log Y)) *
          (∑ p ∈ (Finset.Ioc ⌊Y ^ (89 / 462 : ℝ)⌋₊ ⌊Y ^ (17 / 54 : ℝ)⌋₊).filter Nat.Prime,
            (1 : ℝ) / p) := by linarith
    _ ≤ 0.5644 * ((∫ x in (89 / 462 : ℝ)..(17 / 54 : ℝ),
          (1 / 2) * Real.log ((89 / 288 - (29 / 48) * x) / (16 / 135)) ^ 2 / x) +
          (4 / ((16 / 135) * Real.log Y)) * 6) -
        0.0027 * ((∫ x in (89 / 462 : ℝ)..(13 / 45 : ℝ),
          (1 / 2) * Real.log (((71 / 135 - x) / 2) / (16 / 135)) ^ 2 / x) -
          (4 / ((16 / 135) * Real.log Y)) * 6) +
        4 * (4 / ((16 / 135) * Real.log Y)) * 12 := by
      have hs := mul_le_mul_of_nonneg_left hswitchLower (by norm_num : (0 : ℝ) ≤ 0.0027)
      rw [Finset.mul_sum] at hs
      have hd := sub_le_sub hp hs
      have hadd := add_le_add_left hd (0.5644 * ((∫ x in (89 / 462 : ℝ)..(17 / 54 : ℝ),
        (1 / 2) * Real.log ((89 / 288 - (29 / 48) * x) / (16 / 135)) ^ 2 / x) +
        (4 / ((16 / 135) * Real.log Y)) * 6))
      convert hadd using 1 <;> ring
    _ ≤ _ := by
      ring_nf
      have hi : 0 < (Real.log Y)⁻¹ := inv_pos.mpr hlY
      linarith [hi]

/-- A crude bound for the weighted reciprocal pair sum, used only on the error term. -/
private lemma rest_weight_recip_le {Y : ℝ} {n : ℕ} (hY : 1 < Y)
    (hW : ∑ p ∈ Decomp588b.powerPrimes Y (16 / 135 - 0.0000001) (17 / 54),
      (1 : ℝ) / p ≤ 12) :
    (∑ pq ∈ pairDomain false Y n,
      (if (pq.1 : ℝ) * (pq.2 : ℝ) ^ 2 ≤ Y ^ (71 / 135 : ℝ) then (0.5617 : ℝ) else 0.5644) /
        ((pq.1 : ℝ) * (pq.2 : ℝ))) ≤ 82 := by
  have hY0 : (0 : ℝ) < Y := by linarith
  have hpair : ∑ pq ∈ pairDomain false Y n, (1 / ((pq.1 : ℝ) * (pq.2 : ℝ))) ≤ 12 * 12 := by
    have hpmem : ∀ pq ∈ pairDomain false Y n,
        pq.1 ∈ Decomp588b.powerPrimes Y (16 / 135 - 0.0000001) (17 / 54) ∧
          pq.2 ∈ Decomp588b.powerPrimes Y (16 / 135 - 0.0000001) (17 / 54) := by
      intro pq hpq
      obtain ⟨hpr, hαp, hqr, hαq, hqp, hpc, hqcap, hlogq⟩ := rest_domain_facts hY hpq
      have hlow : Y ^ (16 / 135 - 0.0000001 : ℝ) < Y ^ (16 / 135 : ℝ) :=
        Real.rpow_lt_rpow_of_exponent_lt hY (by norm_num)
      exact ⟨(Decomp588b.mem_powerPrimes (by linarith) pq.1).mpr
          ⟨hpr, lt_trans hlow hαp, hpc⟩,
        (Decomp588b.mem_powerPrimes (by linarith) pq.2).mpr
          ⟨hqr, lt_trans hlow hαq, le_of_lt hqcap⟩⟩
    have hsubp : pairDomain false Y n ⊆
        Decomp588b.powerPrimes Y (16 / 135 - 0.0000001) (17 / 54) ×ˢ
          Decomp588b.powerPrimes Y (16 / 135 - 0.0000001) (17 / 54) := by
      intro pq hpq
      exact Finset.mem_product.mpr (hpmem pq hpq)
    have h1 : ∑ pq ∈ pairDomain false Y n, (1 / ((pq.1 : ℝ) * (pq.2 : ℝ)))
        ≤ ∑ pq ∈ Decomp588b.powerPrimes Y (16 / 135 - 0.0000001) (17 / 54) ×ˢ
            Decomp588b.powerPrimes Y (16 / 135 - 0.0000001) (17 / 54),
            (1 / ((pq.1 : ℝ) * (pq.2 : ℝ))) :=
      Finset.sum_le_sum_of_subset_of_nonneg hsubp (fun x _ _ => by positivity)
    have h2 : ∑ pq ∈ Decomp588b.powerPrimes Y (16 / 135 - 0.0000001) (17 / 54) ×ˢ
            Decomp588b.powerPrimes Y (16 / 135 - 0.0000001) (17 / 54),
            (1 / ((pq.1 : ℝ) * (pq.2 : ℝ))) =
        (∑ p ∈ Decomp588b.powerPrimes Y (16 / 135 - 0.0000001) (17 / 54), (1 : ℝ) / p) *
          ∑ q ∈ Decomp588b.powerPrimes Y (16 / 135 - 0.0000001) (17 / 54), (1 : ℝ) / q := by
      rw [Finset.sum_product, Finset.sum_mul]
      refine Finset.sum_congr rfl (fun p _ => ?_)
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun q _ => by field_simp)
    calc ∑ pq ∈ pairDomain false Y n, (1 / ((pq.1 : ℝ) * (pq.2 : ℝ)))
        ≤ _ := h1
      _ = _ := h2
      _ ≤ 12 * 12 := by
        have h0 : (0 : ℝ) ≤ ∑ p ∈ Decomp588b.powerPrimes Y
            (16 / 135 - 0.0000001) (17 / 54), (1 : ℝ) / p :=
          Finset.sum_nonneg (fun p _ => by positivity)
        nlinarith
  calc
    _ ≤ ∑ pq ∈ pairDomain false Y n,
        0.5644 * (1 / ((pq.1 : ℝ) * (pq.2 : ℝ))) := by
      apply Finset.sum_le_sum
      intro pq hpq
      obtain ⟨hp, hap, hq, haq, hqp, hpc, hqcap, hlogq⟩ := rest_domain_facts hY hpq
      have hp0 : (0 : ℝ) < (pq.1 : ℝ) := by exact_mod_cast hp.pos
      have hq0 : (0 : ℝ) < (pq.2 : ℝ) := by exact_mod_cast hq.pos
      have hd : (0 : ℝ) < (pq.1 : ℝ) * (pq.2 : ℝ) := mul_pos hp0 hq0
      have hr : 0.5644 * (1 / ((pq.1 : ℝ) * (pq.2 : ℝ))) =
          0.5644 / ((pq.1 : ℝ) * (pq.2 : ℝ)) := by ring
      rw [hr]
      split_ifs
      · exact div_le_div_of_nonneg_right (by norm_num) hd.le
      · exact le_rfl
    _ = 0.5644 * ∑ pq ∈ pairDomain false Y n,
        (1 / ((pq.1 : ℝ) * (pq.2 : ℝ))) := by rw [Finset.mul_sum]
    _ ≤ 82 := by nlinarith

/-- The pointwise model estimate at a large fixed `Y`. -/
private lemma rest_model_le_of_large {Y M : ℝ} {n : ℕ} (hY : 1 < Y)
    (hL : 300 ≤ Real.log Y)
    (hM : M = (∑ p ∈ Nat.primesLE ⌊Y ^ (16 / 135 : ℝ)⌋₊, (1 : ℝ) / p) -
      Real.log (Real.log (Y ^ (16 / 135 : ℝ))))
    (hW : ∑ p ∈ Decomp588b.powerPrimes Y (16 / 135 - 0.0000001) (17 / 54),
      (1 : ℝ) / p ≤ 12) :
    triplePrimeModelRest Y n ≤ restOne + restTwo + restThree +
      (135 / 16) * (400 * (4 / ((16 / 135) * Real.log Y)) +
        200 / (Y ^ (16 / 135 : ℝ))) := by
  have hY0 : (0 : ℝ) < Y := by linarith
  have hYa0 : (0 : ℝ) < Y ^ (16 / 135 : ℝ) := Real.rpow_pos_of_pos hY0 _
  have hδ0 : (0 : ℝ) ≤ 4 / ((16 / 135) * Real.log Y) := by positivity
  have hlog := rest_pair_log_sum_le (Y := Y) (M := M) (n := n) hY hL hM hW
  have hT := rest_weight_recip_le (Y := Y) (n := n) hY hW
  have hpoint : ∀ pq ∈ pairDomain false Y n,
      (if (pq.1 : ℝ) * (pq.2 : ℝ) ^ 2 ≤ Y ^ (71 / 135 : ℝ) then (0.5617 : ℝ) else 0.5644) /
          ((pq.1 : ℝ) * (pq.2 : ℝ)) *
        (∑ r ∈ (range (n + 1)).filter (fun r : ℕ => r.Prime ∧
            Y ^ (16 / 135 : ℝ) ≤ (r : ℝ) ∧ (r : ℝ) < (pq.2 : ℝ)), (1 : ℝ) / r) ≤
      (if (pq.1 : ℝ) * (pq.2 : ℝ) ^ 2 ≤ Y ^ (71 / 135 : ℝ) then (0.5617 : ℝ) else 0.5644) *
          Real.log (Real.log pq.2 / Real.log Y / (16 / 135)) /
            ((pq.1 : ℝ) * (pq.2 : ℝ)) +
        (4 * (4 / ((16 / 135) * Real.log Y)) + 2 / (Y ^ (16 / 135 : ℝ))) *
          ((if (pq.1 : ℝ) * (pq.2 : ℝ) ^ 2 ≤ Y ^ (71 / 135 : ℝ) then (0.5617 : ℝ) else 0.5644) /
            ((pq.1 : ℝ) * (pq.2 : ℝ))) := by
    intro pq hpq
    have hi := inner_recip_le hY hL hM hpq
    obtain ⟨hp, hap, hq, haq, hqp, hpc, hqcap, hlogq⟩ := rest_domain_facts hY hpq
    have hp0 : (0 : ℝ) < (pq.1 : ℝ) := by exact_mod_cast hp.pos
    have hq0 : (0 : ℝ) < (pq.2 : ℝ) := by exact_mod_cast hq.pos
    have hc : (0 : ℝ) ≤
        (if (pq.1 : ℝ) * (pq.2 : ℝ) ^ 2 ≤ Y ^ (71 / 135 : ℝ) then (0.5617 : ℝ) else 0.5644) /
          ((pq.1 : ℝ) * (pq.2 : ℝ)) := by
      split_ifs <;> positivity
    calc
      _ ≤ (if (pq.1 : ℝ) * (pq.2 : ℝ) ^ 2 ≤ Y ^ (71 / 135 : ℝ) then (0.5617 : ℝ) else 0.5644) /
          ((pq.1 : ℝ) * (pq.2 : ℝ)) *
        (Real.log (Real.log pq.2 / Real.log Y / (16 / 135)) +
          4 * (4 / ((16 / 135) * Real.log Y)) + 2 / (Y ^ (16 / 135 : ℝ))) :=
        mul_le_mul_of_nonneg_left hi hc
      _ = _ := by ring
  have hsum := Finset.sum_le_sum hpoint
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at hsum
  have hmodel : triplePrimeModelRest Y n = (135 / 16) *
      ∑ pq ∈ pairDomain false Y n,
        (if (pq.1 : ℝ) * (pq.2 : ℝ) ^ 2 ≤ Y ^ (71 / 135 : ℝ) then (0.5617 : ℝ) else 0.5644) /
          ((pq.1 : ℝ) * (pq.2 : ℝ)) *
        (∑ r ∈ (range (n + 1)).filter (fun r : ℕ => r.Prime ∧
            Y ^ (16 / 135 : ℝ) ≤ (r : ℝ) ∧ (r : ℝ) < (pq.2 : ℝ)), (1 : ℝ) / r) := by
    unfold triplePrimeModelRest
    congr 1
    apply Finset.sum_congr rfl
    intro pq hpq
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro r hr
    field_simp
  have hE : (4 * (4 / ((16 / 135) * Real.log Y)) + 2 / (Y ^ (16 / 135 : ℝ))) *
      (∑ pq ∈ pairDomain false Y n,
        (if (pq.1 : ℝ) * (pq.2 : ℝ) ^ 2 ≤ Y ^ (71 / 135 : ℝ) then (0.5617 : ℝ) else 0.5644) /
          ((pq.1 : ℝ) * (pq.2 : ℝ))) ≤
      (4 * (4 / ((16 / 135) * Real.log Y)) + 2 / (Y ^ (16 / 135 : ℝ))) * 82 := by
    apply mul_le_mul_of_nonneg_left hT
    positivity
  have hactual : (∑ pq ∈ pairDomain false Y n,
      (if (pq.1 : ℝ) * (pq.2 : ℝ) ^ 2 ≤ Y ^ (71 / 135 : ℝ) then (0.5617 : ℝ) else 0.5644) /
          ((pq.1 : ℝ) * (pq.2 : ℝ)) *
        (∑ r ∈ (range (n + 1)).filter (fun r : ℕ => r.Prime ∧
            Y ^ (16 / 135 : ℝ) ≤ (r : ℝ) ∧ (r : ℝ) < (pq.2 : ℝ)), (1 : ℝ) / r)) ≤
      (0.5644 * (∫ x in (89 / 462 : ℝ)..(17 / 54 : ℝ),
          (1 / 2) * Real.log ((89 / 288 - (29 / 48) * x) / (16 / 135)) ^ 2 / x) -
        0.0027 * (∫ x in (89 / 462 : ℝ)..(13 / 45 : ℝ),
          (1 / 2) * Real.log (((71 / 135 - x) / 2) / (16 / 135)) ^ 2 / x)) +
        400 * (4 / ((16 / 135) * Real.log Y)) + 200 / (Y ^ (16 / 135 : ℝ)) := by
    calc
      _ ≤ _ := hsum
      _ ≤ (0.5644 * (∫ x in (89 / 462 : ℝ)..(17 / 54 : ℝ),
            (1 / 2) * Real.log ((89 / 288 - (29 / 48) * x) / (16 / 135)) ^ 2 / x) -
          0.0027 * (∫ x in (89 / 462 : ℝ)..(13 / 45 : ℝ),
            (1 / 2) * Real.log (((71 / 135 - x) / 2) / (16 / 135)) ^ 2 / x) +
          52 * (4 / ((16 / 135) * Real.log Y))) +
          (4 * (4 / ((16 / 135) * Real.log Y)) + 2 / (Y ^ (16 / 135 : ℝ))) * 82 :=
        add_le_add hlog hE
      _ ≤ _ := by
        have hd : 52 * (4 / ((16 / 135) * Real.log Y)) +
            328 * (4 / ((16 / 135) * Real.log Y)) ≤
            400 * (4 / ((16 / 135) * Real.log Y)) := by linarith [hδ0]
        have hy : 164 / (Y ^ (16 / 135 : ℝ)) ≤ 200 / (Y ^ (16 / 135 : ℝ)) :=
          div_le_div_of_nonneg_right (by norm_num) hYa0.le
        have hr : ((0.5644 * (∫ x in (89 / 462 : ℝ)..(17 / 54 : ℝ),
              (1 / 2) * Real.log ((89 / 288 - (29 / 48) * x) / (16 / 135)) ^ 2 / x) -
            0.0027 * (∫ x in (89 / 462 : ℝ)..(13 / 45 : ℝ),
              (1 / 2) * Real.log (((71 / 135 - x) / 2) / (16 / 135)) ^ 2 / x)) +
            52 * (4 / ((16 / 135) * Real.log Y))) +
            (4 * (4 / ((16 / 135) * Real.log Y)) + 2 / (Y ^ (16 / 135 : ℝ))) * 82 =
          ((0.5644 * (∫ x in (89 / 462 : ℝ)..(17 / 54 : ℝ),
              (1 / 2) * Real.log ((89 / 288 - (29 / 48) * x) / (16 / 135)) ^ 2 / x) -
            0.0027 * (∫ x in (89 / 462 : ℝ)..(13 / 45 : ℝ),
              (1 / 2) * Real.log (((71 / 135 - x) / 2) / (16 / 135)) ^ 2 / x)) +
            380 * (4 / ((16 / 135) * Real.log Y)) + 164 / (Y ^ (16 / 135 : ℝ))) := by ring
        rw [hr]
        linarith [hd, hy]
  rw [hmodel]
  calc
    _ ≤ (135 / 16) * ((0.5644 * (∫ x in (89 / 462 : ℝ)..(17 / 54 : ℝ),
          (1 / 2) * Real.log ((89 / 288 - (29 / 48) * x) / (16 / 135)) ^ 2 / x) -
        0.0027 * (∫ x in (89 / 462 : ℝ)..(13 / 45 : ℝ),
          (1 / 2) * Real.log (((71 / 135 - x) / 2) / (16 / 135)) ^ 2 / x)) +
        400 * (4 / ((16 / 135) * Real.log Y)) + 200 / (Y ^ (16 / 135 : ℝ))) :=
      mul_le_mul_of_nonneg_left hactual (by norm_num)
    _ = _ := by rw [rest_integral_identity]; ring

/-- LEAF: Jia page 285 remaining region formula, the triple prime sum to the three reduced logarithmic integrals restOne, restTwo and restThree. HARD.
Only the weighted reciprocal triple prime sum over the unselected domain is estimated. -/
theorem triple_prime_sum_upper_rest :
    ∀ η : ℝ, 0 < η → ∃ Y₀ : ℝ, ∀ Y : ℝ, Y₀ ≤ Y →
      ∀ n : ℕ, 2 * Y ≤ (n : ℝ) →
        triplePrimeModelRest Y n ≤ restOne + restTwo + restThree + η := by
  intro η hη
  let K : ℝ := 3375 / η
  refine ⟨Real.exp (max 300 (max (227813 / η) ((135 / 16) * Real.log K))), ?_⟩
  intro Y hY n hn
  have hY0 : (0 : ℝ) < Y := lt_of_lt_of_le (Real.exp_pos _) hY
  have hC : max 300 (max (227813 / η) ((135 / 16) * Real.log K)) ≤ Real.log Y := by
    have h := Real.log_le_log (Real.exp_pos _) hY
    rwa [Real.log_exp] at h
  have hL : 300 ≤ Real.log Y := (le_max_left _ _).trans hC
  have hlogpos : (0 : ℝ) < Real.log Y := by linarith
  have hY1 : 1 < Y := (Real.log_pos_iff hY0.le).mp hlogpos
  have hlog1 : 28 ≤ (16 / 135 - 0.0000001) * Real.log Y := by nlinarith
  have hlog2 : 28 ≤ (31 / 135) * Real.log Y := by nlinarith
  have hW := rest_window_bound hY1 hlog1 hlog2
  let M : ℝ := (∑ p ∈ Nat.primesLE ⌊Y ^ (16 / 135 : ℝ)⌋₊, (1 : ℝ) / p) -
    Real.log (Real.log (Y ^ (16 / 135 : ℝ)))
  have hM : M = (∑ p ∈ Nat.primesLE ⌊Y ^ (16 / 135 : ℝ)⌋₊, (1 : ℝ) / p) -
    Real.log (Real.log (Y ^ (16 / 135 : ℝ))) := rfl
  have hmodel := rest_model_le_of_large (Y := Y) (M := M) (n := n) hY1 hL hM hW
  have hLbig : 227813 / η ≤ Real.log Y :=
    (le_max_left _ _).trans (le_max_right 300 _ ) |>.trans hC
  have hKbig : (135 / 16) * Real.log K ≤ Real.log Y :=
    (le_max_right _ _).trans (le_max_right 300 _ ) |>.trans hC
  have hKpos : 0 < K := by dsimp only [K]; positivity
  have hK : K ≤ Y ^ (16 / 135 : ℝ) := by
    rw [Real.rpow_def_of_pos hY0]
    calc K = Real.exp (Real.log K) := (Real.exp_log hKpos).symm
      _ ≤ Real.exp (Real.log Y * (16 / 135)) := by
        apply Real.exp_le_exp.mpr
        have hkl : Real.log K ≤ (16 / 135) * Real.log Y := by nlinarith
        simpa [mul_comm] using hkl
  have hYa0 : (0 : ℝ) < Y ^ (16 / 135 : ℝ) := Real.rpow_pos_of_pos hY0 _
  have he1 : (135 / 16) * (400 * (4 / ((16 / 135) * Real.log Y))) ≤ η / 2 := by
    have hc : (135 / 16) * (400 * (4 / ((16 / 135) * Real.log Y))) =
        113906.25 / Real.log Y := by field_simp; norm_num
    have hc' : 113906.25 / Real.log Y ≤ (227813 / 2) / Real.log Y :=
      div_le_div_of_nonneg_right (by norm_num) hlogpos.le
    have hb : (227813 / 2) / Real.log Y ≤ η / 2 := by
      rw [div_le_iff₀ hlogpos]
      calc 227813 / 2 = (227813 / η) * (η / 2) := by field_simp
        _ ≤ Real.log Y * (η / 2) := mul_le_mul_of_nonneg_right hLbig (by positivity)
        _ = η / 2 * Real.log Y := by ring
    rw [hc]
    exact hc'.trans hb
  have he2 : (135 / 16) * (200 / (Y ^ (16 / 135 : ℝ))) ≤ η / 2 := by
    have hc : (135 / 16) * (200 / (Y ^ (16 / 135 : ℝ))) =
        (3375 / 2) / (Y ^ (16 / 135 : ℝ)) := by field_simp; norm_num
    have hb : (3375 / 2) / (Y ^ (16 / 135 : ℝ)) ≤ η / 2 := by
      rw [div_le_iff₀ hYa0]
      calc 3375 / 2 = K * (η / 2) := by dsimp only [K]; field_simp
        _ ≤ Y ^ (16 / 135 : ℝ) * (η / 2) := mul_le_mul_of_nonneg_right hK (by positivity)
        _ = η / 2 * Y ^ (16 / 135 : ℝ) := by ring
    rw [hc]
    exact hb
  have hsplit : (135 / 16) * (400 * (4 / ((16 / 135) * Real.log Y)) +
      200 / (Y ^ (16 / 135 : ℝ))) =
      (135 / 16) * (400 * (4 / ((16 / 135) * Real.log Y))) +
        (135 / 16) * (200 / (Y ^ (16 / 135 : ℝ))) := by ring
  rw [hsplit] at hmodel
  linarith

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
