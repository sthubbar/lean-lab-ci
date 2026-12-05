/-
Jia 1996 pages 261, 262 and 283 to 285.
Source https://doi.org/10.4064/aa-77-3-207-287.
Split of Decomp565b.model_pair_lower, the remaining regions of Lemma 28 group five.
The rough integer comparison and the prime pair summation are separate leaves.
Analytic leaves stay OPEN. The assembly is CONDITIONAL.
AI wrote the Lean code. Goldbach is open.
-/
import LeanLab.Languasco2004.Decomp578c

namespace LeanLab.Languasco2004.Feed565bC
open Real Finset intervalIntegral Decomp279a Decomp316a Source565 Numeric565 Reserve578 Decomp578c
noncomputable section
attribute [local instance] Classical.propDecidable

/-- Page 285 remaining region formula with page 283 display 60: the constant lower
approximation to the reciprocal pair prime sum over the unselected pair domain.
Lemma 20 part iii gives the weight 0.5612, as for Decomp578c.pairPrimeModel. -/
def pairPrimeModelRest (Y : ℝ) (n : ℕ) : ℝ :=
  (0.5612 * (135 / 16)) *
    ∑ pq ∈ pairDomain false Y n, 1 / ((pq.1 : ℝ) * (pq.2 : ℝ))

set_option maxHeartbeats 2000000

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

/-- Page 285: the unselected pair product stays below `Y^(71/135)`, so the cofactor
argument of the sieve estimate is at least four. -/
private lemma rest_log_product_lt {Y : ℝ} {p q : ℕ} (hY : 1 < Y) (hp : 0 < p) (hq : 0 < q)
    (hplog : Real.log (p : ℝ) ≤ (17 / 54) * Real.log Y)
    (hqhigh : Real.log (q : ℝ) < -(29 / 48) * Real.log (p : ℝ) + (89 / 288) * Real.log Y) :
    Real.log ((p : ℝ) * (q : ℝ)) < (71 / 135) * Real.log Y := by
  have hpne : ((p : ℝ)) ≠ 0 := ne_of_gt (by exact_mod_cast hp)
  have hqne : ((q : ℝ)) ≠ 0 := ne_of_gt (by exact_mod_cast hq)
  rw [Real.log_mul hpne hqne]
  nlinarith [Real.log_pos hY]

/-- Page 285: the unselected pair product is below `Y^(71/135)`. -/
private lemma rest_product_lt {Y : ℝ} {p q : ℕ} (hY : 1 < Y) (hp : 0 < p) (hq : 0 < q)
    (hplog : Real.log (p : ℝ) ≤ (17 / 54) * Real.log Y)
    (hqhigh : Real.log (q : ℝ) < -(29 / 48) * Real.log (p : ℝ) + (89 / 288) * Real.log Y) :
    (p : ℝ) * (q : ℝ) < Y ^ (71 / 135 : ℝ) := by
  have hY0 : (0 : ℝ) < Y := by linarith
  have hpos : (0 : ℝ) < (p : ℝ) * (q : ℝ) := by positivity
  have hlog := rest_log_product_lt hY hp hq hplog hqhigh
  have h3 : Real.log ((p : ℝ) * (q : ℝ)) < Real.log (Y ^ (71 / 135 : ℝ)) := by
    rw [Real.log_rpow hY0]
    exact hlog
  have := Real.exp_lt_exp.mpr h3
  rwa [Real.exp_log hpos, Real.exp_log (Real.rpow_pos_of_pos hY0 _)] at this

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

/-- Page 285 support: the reciprocal pair sum over the unselected domain is bounded by
an absolute constant. -/
private lemma rest_domain_recip_le {Y : ℝ} {n : ℕ} (hY : 1 < Y)
    (hW : ∑ p ∈ Decomp588b.powerPrimes Y (16 / 135 - 0.0000001) (17 / 54),
      (1 : ℝ) / p ≤ 12) :
    ∑ pq ∈ pairDomain false Y n, 1 / ((pq.1 : ℝ) * (pq.2 : ℝ)) ≤ 144 := by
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
        (∑ p ∈ Decomp588b.powerPrimes Y (16 / 135 - 0.0000001) (17 / 54), (1 : ℝ) / p) := by
    rw [Finset.sum_product, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl (fun p _ => Finset.sum_congr rfl (fun q _ => ?_))
    field_simp
    try ring
  have hW0 : (0 : ℝ) ≤ ∑ p ∈ Decomp588b.powerPrimes Y (16 / 135 - 0.0000001) (17 / 54),
      (1 : ℝ) / p := Finset.sum_nonneg (fun p _ => by positivity)
  have h3 : (∑ p ∈ Decomp588b.powerPrimes Y (16 / 135 - 0.0000001) (17 / 54), (1 : ℝ) / p) *
      (∑ p ∈ Decomp588b.powerPrimes Y (16 / 135 - 0.0000001) (17 / 54), (1 : ℝ) / p) ≤ 12 * 12 :=
    mul_le_mul hW hW hW0 (by norm_num)
  linarith

/-- LEAF: Jia page 283 display 60 transferred to the page 285 remaining regions, first model equality and application of Lemma 20. MEDIUM.
CONDITIONAL ON the explicit Buchstab existence, global bounds and Lemma 21 inputs.
The Buchstab argument is at least four by Geometry565.mainRest_argument.
Only the individual rough integer counts are replaced by the reciprocal prime sum. -/
theorem pair_rough_lower_rest
    (hex : type_of% buchstab_solution)
    (h20 : type_of% lemma20_global_bounds)
    (h21 : type_of% lemma21_rough_asymptotic) :
    ∀ η : ℝ, 0 < η → ∃ Y₀ : ℝ, ∀ Y : ℝ, Y₀ ≤ Y →
      ∀ n : ℕ, 2 * Y ≤ (n : ℝ) →
        (pairPrimeModelRest Y n - η) * (Y / log Y) ≤
          pairMass true false 0 Y n (Y ^ (16 / 135 : ℝ)) := by
  intro η hη
  let ξ : ℝ := η / 1215
  have hξ : 0 < ξ := by dsimp [ξ]; positivity
  obtain ⟨w, hw, hi, hr⟩ := hex
  obtain ⟨T, Z, hT, hZ, hcount⟩ := h21 w hw hi hr ξ hξ
  obtain ⟨Y1, h1⟩ := Filter.eventually_atTop.mp
    ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 64 / 135)).eventually
      (Filter.eventually_ge_atTop T))
  obtain ⟨Y2, h2⟩ := Filter.eventually_atTop.mp
    ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 16 / 135)).eventually
      (Filter.eventually_ge_atTop Z))
  obtain ⟨Y3, h3⟩ := Filter.eventually_atTop.mp
    (Real.tendsto_log_atTop.eventually
      (Filter.eventually_ge_atTop (28 / (16 / 135 - 0.0000001 : ℝ))))
  obtain ⟨Y4, h4⟩ := Filter.eventually_atTop.mp
    (Real.tendsto_log_atTop.eventually
      (Filter.eventually_ge_atTop (28 / (31 / 135 : ℝ))))
  refine ⟨max 2 (max Y1 (max Y2 (max Y3 Y4))), ?_⟩
  intro Y hY n hn
  have hY2 : 2 ≤ Y := (le_max_left _ _).trans hY
  have hY1 : 1 < Y := by linarith
  have hY0 : (0 : ℝ) < Y := by linarith
  have hYa : Y1 ≤ Y :=
    ((le_max_left Y1 _).trans (le_max_right 2 _)).trans hY
  have hYb : Y2 ≤ Y :=
    (((le_max_left Y2 _).trans (le_max_right Y1 _)).trans (le_max_right 2 _)).trans hY
  have hYc : Y3 ≤ Y :=
    ((((le_max_left Y3 Y4).trans (le_max_right Y2 _)).trans (le_max_right Y1 _)).trans
      (le_max_right 2 _)).trans hY
  have hYd : Y4 ≤ Y :=
    ((((le_max_right Y3 Y4).trans (le_max_right Y2 _)).trans (le_max_right Y1 _)).trans
      (le_max_right 2 _)).trans hY
  have hlY : 0 < Real.log Y := Real.log_pos hY1
  have hlog1 : 28 ≤ (16 / 135 - 0.0000001) * Real.log Y := by
    have h := h3 Y hYc
    have hc : (0 : ℝ) < 16 / 135 - 0.0000001 := by norm_num
    have hm := mul_le_mul_of_nonneg_left h hc.le
    have he : (16 / 135 - 0.0000001 : ℝ) * (28 / (16 / 135 - 0.0000001 : ℝ)) = 28 :=
      mul_div_cancel₀ 28 hc.ne'
    linarith
  have hlog2 : 28 ≤ (31 / 135) * Real.log Y := by
    have h := h4 Y hYd
    have hc : (0 : ℝ) < 31 / 135 := by norm_num
    have hm := mul_le_mul_of_nonneg_left h hc.le
    have he : (31 / 135 : ℝ) * (28 / (31 / 135 : ℝ)) = 28 := mul_div_cancel₀ 28 hc.ne'
    linarith
  have hW := rest_window_bound hY1 hlog1 hlog2
  have hsum : ∑ pq ∈ pairDomain false Y n, 1 / ((pq.1 : ℝ) * (pq.2 : ℝ)) ≤ 144 :=
    rest_domain_recip_le hY1 hW
  have hsum0 : (0 : ℝ) ≤ ∑ pq ∈ pairDomain false Y n, 1 / ((pq.1 : ℝ) * (pq.2 : ℝ)) :=
    Finset.sum_nonneg (fun pq _ => by positivity)
  have herr : (ξ * (135 / 16)) *
      (∑ pq ∈ pairDomain false Y n, 1 / ((pq.1 : ℝ) * (pq.2 : ℝ))) ≤ η := by
    have hm := mul_le_mul_of_nonneg_left hsum (by positivity : (0 : ℝ) ≤ ξ * (135 / 16))
    have he : (ξ * (135 / 16)) * 144 = η := by dsimp [ξ]; ring_nf
    linarith
  have hterms : ∀ pq ∈ pairDomain false Y n,
      (0.5612 - ξ) * ((Y / ((pq.1 : ℝ) * (pq.2 : ℝ))) / Real.log (Y ^ (16 / 135 : ℝ))) ≤
        ((Sieve565.sieved (sourceSet true 0 Y n (pq.1 * pq.2)) 1
          (Y ^ (16 / 135 : ℝ))).card : ℝ) := by
    intro pq hpq
    obtain ⟨hpr, hαp, hqr, hαq, hqp, hpc, hqcap, hlogq⟩ := rest_domain_facts hY1 hpq
    have hp0 : (0 : ℝ) < (pq.1 : ℝ) := by exact_mod_cast hpr.pos
    have hq0 : (0 : ℝ) < (pq.2 : ℝ) := by exact_mod_cast hqr.pos
    have hplog : Real.log (pq.1 : ℝ) ≤ (17 / 54) * Real.log Y := by
      have h := Real.log_le_log hp0 hpc
      rwa [Real.log_rpow hY0] at h
    have hpqR : (pq.1 : ℝ) * (pq.2 : ℝ) < Y ^ (71 / 135 : ℝ) :=
      rest_product_lt hY1 hpr.pos hqr.pos hplog hlogq
    have hcast : ((pq.1 * pq.2 : ℕ) : ℝ) = (pq.1 : ℝ) * (pq.2 : ℝ) := by push_cast; ring
    set t : ℝ := Y / ((pq.1 * pq.2 : ℕ) : ℝ) with ht
    have htR : t = Y / ((pq.1 : ℝ) * (pq.2 : ℝ)) := by rw [ht, hcast]
    have hcof : Y ^ (64 / 135 : ℝ) ≤ t := by
      rw [htR, le_div_iff₀ (by positivity)]
      refine le_of_lt ?_
      calc Y ^ (64 / 135 : ℝ) * ((pq.1 : ℝ) * (pq.2 : ℝ))
          < Y ^ (64 / 135 : ℝ) * Y ^ (71 / 135 : ℝ) :=
            mul_lt_mul_of_pos_left hpqR (Real.rpow_pos_of_pos hY0 _)
        _ = Y := by
            rw [← Real.rpow_add hY0]
            norm_num
    have hzlog : 0 < Real.log (Y ^ (16 / 135 : ℝ)) := by
      rw [Real.log_rpow hY0]
      positivity
    have htT : T ≤ t := (h1 Y hYa).trans hcof
    have hzt : Y ^ (16 / 135 : ℝ) ≤ t :=
      (Real.rpow_le_rpow_of_exponent_le hY1.le
        (by norm_num : (16 / 135 : ℝ) ≤ 64 / 135)).trans hcof
    have hZn : Z ≤ Y ^ (16 / 135 : ℝ) := h2 Y hYb
    have harg : 4 ≤ Real.log t / Real.log (Y ^ (16 / 135 : ℝ)) := by
      have h64 : Real.log (Y ^ (64 / 135 : ℝ)) ≤ Real.log t :=
        Real.log_le_log (Real.rpow_pos_of_pos hY0 _) hcof
      rw [Real.log_rpow hY0] at h64
      have hd : Real.log (Y ^ (16 / 135 : ℝ)) = (16 / 135) * Real.log Y :=
        Real.log_rpow hY0 _
      rw [hd, le_div_iff₀ (by positivity : (0 : ℝ) < (16 / 135) * Real.log Y)]
      nlinarith
    have hs : 0 ≤ t / Real.log (Y ^ (16 / 135 : ℝ)) := by
      rw [Real.log_rpow hY0]
      positivity
    have hres := Decomp588c.pair_rescale_card_ge (Y := Y) (z := Y ^ (16 / 135 : ℝ))
      (n := n) (p := pq.1) (q := pq.2) hY0 hn hpr hqr hαp hαq
    have hc' := hcount t (Y ^ (16 / 135 : ℝ)) htT hZn hzt
    have hwlow := (h20 w hw hi hr).2 _ harg
    have hInt : (w (Real.log t / Real.log (Y ^ (16 / 135 : ℝ))) - ξ) *
        (t / Real.log (Y ^ (16 / 135 : ℝ))) ≤
        ((Sieve565.sieved (Ioc ⌊t⌋₊ ⌊2 * t⌋₊) 1 (Y ^ (16 / 135 : ℝ))).card : ℝ) := by
      have heq3 : (w (Real.log t / Real.log (Y ^ (16 / 135 : ℝ))) - ξ) *
          (t / Real.log (Y ^ (16 / 135 : ℝ))) =
          w (Real.log t / Real.log (Y ^ (16 / 135 : ℝ))) *
            (t / Real.log (Y ^ (16 / 135 : ℝ))) - ξ *
              (t / Real.log (Y ^ (16 / 135 : ℝ))) := by ring
      rw [heq3]
      linarith [(abs_le.mp hc').1]
    have hcard : (0.5612 - ξ) * (t / Real.log (Y ^ (16 / 135 : ℝ))) ≤
        ((Sieve565.sieved (Ioc ⌊t⌋₊ ⌊2 * t⌋₊) 1 (Y ^ (16 / 135 : ℝ))).card : ℝ) := by
      refine (mul_le_mul_of_nonneg_right ?_ hs).trans hInt
      linarith [hwlow.1]
    calc (0.5612 - ξ) * ((Y / ((pq.1 : ℝ) * (pq.2 : ℝ))) / Real.log (Y ^ (16 / 135 : ℝ)))
        = (0.5612 - ξ) * (t / Real.log (Y ^ (16 / 135 : ℝ))) := by rw [htR]
      _ ≤ ((Sieve565.sieved (Ioc ⌊t⌋₊ ⌊2 * t⌋₊) 1 (Y ^ (16 / 135 : ℝ))).card : ℝ) := hcard
      _ ≤ ((Sieve565.sieved (sourceSet true 0 Y n (pq.1 * pq.2)) 1
            (Y ^ (16 / 135 : ℝ))).card : ℝ) := by exact_mod_cast hres
  have hsumterms := Finset.sum_le_sum hterms
  have heq : (∑ pq ∈ pairDomain false Y n,
      (0.5612 - ξ) * ((Y / ((pq.1 : ℝ) * (pq.2 : ℝ))) / log (Y ^ (16 / 135 : ℝ)))) =
      ((0.5612 * (135 / 16)) * (∑ pq ∈ pairDomain false Y n,
          1 / ((pq.1 : ℝ) * (pq.2 : ℝ))) -
        (ξ * (135 / 16)) * (∑ pq ∈ pairDomain false Y n,
          1 / ((pq.1 : ℝ) * (pq.2 : ℝ)))) * (Y / log Y) := by
    calc _ = ((0.5612 - ξ) * (135 / 16) * (Y / log Y)) *
        (∑ pq ∈ pairDomain false Y n, 1 / ((pq.1 : ℝ) * (pq.2 : ℝ))) := by
          rw [mul_sum]
          apply sum_congr rfl
          intro pq hpq
          obtain ⟨hpr, -, hqr, -, -, -, -, -⟩ := rest_domain_facts hY1 hpq
          have hp0 : (0 : ℝ) < (pq.1 : ℝ) := by exact_mod_cast hpr.pos
          have hq0 : (0 : ℝ) < (pq.2 : ℝ) := by exact_mod_cast hqr.pos
          rw [Decomp588c.cofactor_normalization hY1 (mul_pos hp0 hq0)]
          ring
      _ = _ := by ring
  rw [heq] at hsumterms
  have hscale : 0 ≤ Y / log Y := div_nonneg (by linarith) hlY.le
  change (pairPrimeModelRest Y n - η) * (Y / log Y) ≤
    ∑ pq ∈ pairDomain false Y n,
      ((Sieve565.sieved (sourceSet true 0 Y n (pq.1 * pq.2)) 1
        (Y ^ (16 / 135 : ℝ))).card : ℝ)
  refine (mul_le_mul_of_nonneg_right ?_ hscale).trans hsumterms
  dsimp [pairPrimeModelRest]
  linarith

/-- Page 285: a later staircase grid point is at least the next one. -/
private lemma rest_grid_mono_succ {M : ℕ} {k k' : ℕ} (h : k + 1 ≤ k') :
    (89 / 462 : ℝ) + ((k : ℝ) + 1) * ((254 / 2079) / M) ≤
      (89 / 462 : ℝ) + (k' : ℝ) * ((254 / 2079) / M) := by
  have hstep : (0 : ℝ) ≤ (254 / 2079) / M := by positivity
  have hkk : ((k : ℝ) + 1) ≤ (k' : ℝ) := by
    have hcast : ((k + 1 : ℕ) : ℝ) = (k : ℝ) + 1 := by push_cast; ring
    rw [← hcast]
    exact_mod_cast h
  nlinarith

/-- Page 285: the seven unselected labels of group five lie in group five. -/
private lemma rest_group_vals {i : ℕ} (hi : i ∈ ({2, 3, 5, 7, 9, 12, 15} : Finset ℕ)) :
    Decomp316c.groupOf i = 5 ∧ i ≠ 1 := by
  have hg5 : Decomp316c.groupOf i = 5 := by
    unfold Decomp316c.groupOf
    split_ifs with h1 h2 h3 h4 h5
    · exfalso
      simp only [Finset.mem_insert, Finset.mem_singleton] at h1 hi
      omega
    · exfalso
      simp only [Finset.mem_insert, Finset.mem_singleton] at h2 hi
      omega
    · exfalso
      simp only [Finset.mem_insert, Finset.mem_singleton] at h3 hi
      omega
    · exfalso
      simp only [Finset.mem_insert, Finset.mem_singleton] at h4 hi
      omega
    · rfl
    · exfalso
      simp only [Finset.mem_insert, Finset.mem_singleton] at h5 hi
      omega
  refine ⟨hg5, ?_⟩
  rintro rfl
  simp only [Finset.mem_insert, Finset.mem_singleton] at hi
  omega

/-- Page 285: the staircase grid points increase. -/
private lemma rest_grid_mono {M : ℕ} {k k' : ℕ} (h : k ≤ k') :
    (89 / 462 : ℝ) + (k : ℝ) * ((254 / 2079) / M) ≤
      (89 / 462 : ℝ) + (k' : ℝ) * ((254 / 2079) / M) := by
  have hstep : (0 : ℝ) ≤ (254 / 2079) / M := by positivity
  have hkk : (k : ℝ) ≤ (k' : ℝ) := by exact_mod_cast h
  nlinarith

/-- Page 285: the staircase grid points increase strictly. -/
private lemma rest_grid_lt {M : ℕ} (hM : 0 < M) (k : ℕ) :
    (89 / 462 : ℝ) + (k : ℝ) * ((254 / 2079) / M) <
      (89 / 462 : ℝ) + ((k : ℝ) + 1) * ((254 / 2079) / M) := by
  have hstep : (0 : ℝ) < (254 / 2079) / M := by
    have h1 : (0 : ℝ) < (254 / 2079) := by norm_num
    positivity
  have hk : ((k : ℝ)) * ((254 / 2079) / M) < ((k : ℝ) + 1) * ((254 / 2079) / M) := by
    nlinarith
  linarith

/-- Page 285: the last grid point is the right endpoint of the region. -/
private lemma rest_grid_last {M : ℕ} (hM : 0 < M) :
    (89 / 462 : ℝ) + (M : ℝ) * ((254 / 2079) / M) = 17 / 54 := by
  have hM0 : (M : ℝ) ≠ 0 := by
    have : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM
    exact ne_of_gt this
  field_simp
  norm_num

/-- Page 285: every staircase grid point is at most the right endpoint of the region. -/
private lemma rest_grid_le_b {M : ℕ} (hM : 0 < M) {k : ℕ} (hk : k + 1 ≤ M) :
    (89 / 462 : ℝ) + ((k : ℝ) + 1) * ((254 / 2079) / M) ≤ 17 / 54 := by
  have hMposR : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM
  have hkR : ((k : ℝ) + 1) ≤ (M : ℝ) := by exact_mod_cast hk
  have hkey : ((k : ℝ) + 1) * ((254 / 2079) / M) ≤ 254 / 2079 := by
    rw [show ((k : ℝ) + 1) * ((254 / 2079) / M) =
      (((k : ℝ) + 1) / M) * (254 / 2079) by field_simp]
    have hratio : ((k : ℝ) + 1) / M ≤ 1 := by
      rw [div_le_one hMposR]
      exact hkR
    nlinarith [show (0 : ℝ) < 254 / 2079 by norm_num]
  linarith [show (89 / 462 : ℝ) + 254 / 2079 = 17 / 54 by norm_num]

/-- Page 285: the `q` exponent of the staircase stays above `16/135` once `M` is at least 500. -/
private lemma rest_t_ge_d {M : ℕ} (hM : 500 ≤ M) {k : ℕ} (hk : k + 1 ≤ M) :
    (16 / 135 : ℝ) ≤ (89 / 288 : ℝ) - (29 / 48) *
      ((89 / 462 : ℝ) + ((k : ℝ) + 1) * ((254 / 2079) / M)) - (254 / 2079) / M := by
  have hMposR : (0 : ℝ) < (M : ℝ) := by
    have : 0 < M := by omega
    exact_mod_cast this
  have hkR : ((k : ℝ) + 1) ≤ (M : ℝ) := by exact_mod_cast hk
  have hstep0 : (0 : ℝ) ≤ (254 / 2079) / M := le_of_lt (div_pos (by norm_num) hMposR)
  have hkey : ((k : ℝ) + 1) * ((254 / 2079) / M) ≤ 254 / 2079 := by
    have h1 : ((k : ℝ) + 1) * ((254 / 2079) / M) ≤ (M : ℝ) * ((254 / 2079) / M) :=
      mul_le_mul_of_nonneg_right hkR hstep0
    have h2 : (M : ℝ) * ((254 / 2079) / M) = 254 / 2079 := by field_simp
    linarith
  have h500 : (254 / 2079 : ℝ) / M ≤ (254 / 2079 : ℝ) / 500 :=
    div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by exact_mod_cast hM)
  have hconst : (16 / 135 : ℝ) ≤ 89 / 288 - (29 / 48) * (89 / 462) -
      (29 / 48) * (254 / 2079) - (254 / 2079) / 500 := by norm_num
  nlinarith [hkey, h500, hconst, hstep0]

/-- Page 285: the staircase rectangles of the unselected group five wedge lie in the
unselected source pair domain. The row labels two, three, five, seven, nine, twelve and
fifteen share the same `q` boundary, so the strip only has to clear that boundary. -/
private lemma rest_rect_mem {Y : ℝ} {n : ℕ} {sa sb tb : ℝ}
    (hY : 2 ≤ Y) (hn : 2 * Y ≤ (n : ℝ))
    (hsa : (89 / 462 : ℝ) ≤ sa) (hsb : sb ≤ 17 / 54) (hsab : sa < sb)
    (htb : tb ≤ 89 / 288 - (29 / 48) * sb - (sb - sa))
    (htd : (16 / 135 : ℝ) ≤ tb)
    {p q : ℕ} (hpA : p ∈ Decomp588b.powerPrimes Y sa sb)
    (hqB : q ∈ Decomp588b.powerPrimes Y (16 / 135) tb) :
    (p, q) ∈ pairDomain false Y n := by
  have hY1 : 1 < Y := by linarith
  have hY0 : (0 : ℝ) < Y := by linarith
  have hlY : 0 < Real.log Y := Real.log_pos hY1
  obtain ⟨hp, hpa, hpbb⟩ := (Decomp588b.mem_powerPrimes (by linarith) p).mp hpA
  obtain ⟨hq, hqa, hqbb⟩ := (Decomp588b.mem_powerPrimes (by linarith) q).mp hqB
  have hp0 : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.pos
  have hq0 : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq.pos
  have hp1 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.one_lt.le
  have hpd : Y ^ (16 / 135 : ℝ) < (p : ℝ) :=
    lt_of_le_of_lt (Real.rpow_le_rpow_of_exponent_le hY1.le
      (show (16 / 135 : ℝ) ≤ sa by linarith)) hpa
  have hpb : (p : ℝ) ≤ Y ^ (17 / 54 : ℝ) :=
    hpbb.trans (Real.rpow_le_rpow_of_exponent_le hY1.le hsb)
  have hqb : (q : ℝ) < (p : ℝ) ^ (-(29 / 48) : ℝ) * Y ^ (89 / 288 : ℝ) := by
    set sp : ℝ := Real.log (p : ℝ) / Real.log Y with hsp
    have hspY : sp * Real.log Y = Real.log (p : ℝ) := by
      rw [hsp, div_mul_cancel₀ _ hlY.ne']
    have hsp_le : sp ≤ sb := by
      have h := Real.log_le_log hp0 hpbb
      rw [Real.log_rpow hY0] at h
      rw [hsp, div_le_iff₀ hlY]
      linarith
    have hS : tb < 89 / 288 - (29 / 48) * sp := by
      have h1 : (29 / 48) * sp ≤ (29 / 48) * sb := by linarith
      linarith
    have hqlog : Real.log (q : ℝ) ≤ tb * Real.log Y := by
      have h := Real.log_le_log hq0 hqbb
      rwa [Real.log_rpow hY0] at h
    have hcast : (p : ℝ) ^ (-(29 / 48) : ℝ) * Y ^ (89 / 288 : ℝ) =
        Y ^ (89 / 288 - (29 / 48) * sp : ℝ) := by
      have h1 : Y ^ (89 / 288 - (29 / 48) * sp : ℝ) =
          Y ^ (89 / 288 : ℝ) * Y ^ (-(29 / 48) * sp : ℝ) := by
        rw [show (89 / 288 - (29 / 48) * sp : ℝ) = 89 / 288 + (-(29 / 48) * sp) by ring,
          Real.rpow_add hY0]
      have hYsp : Y ^ sp = (p : ℝ) := by
        rw [Real.rpow_def_of_pos hY0, mul_comm (Real.log Y) sp, hspY, Real.exp_log hp0]
      have h2 : Y ^ (-(29 / 48) * sp : ℝ) = (p : ℝ) ^ (-(29 / 48) : ℝ) := by
        rw [show (-(29 / 48) * sp : ℝ) = sp * (-(29 / 48)) by ring,
          Real.rpow_mul hY0.le, hYsp]
      rw [h1, h2, mul_comm]
    have hlt : Real.log (q : ℝ) <
        Real.log ((p : ℝ) ^ (-(29 / 48) : ℝ) * Y ^ (89 / 288 : ℝ)) := by
      rw [hcast, Real.log_rpow hY0]
      nlinarith
    exact (Real.log_lt_log_iff hq0 (by positivity)).mp hlt
  have hqd : (q : ℝ) < Y ^ (17 / 54 : ℝ) := by
    have hone : (p : ℝ) ^ (-(29 / 48) : ℝ) ≤ 1 := by
      have h := Real.rpow_le_rpow_of_exponent_le hp1 (by norm_num : (-(29 / 48) : ℝ) ≤ 0)
      rwa [Real.rpow_zero] at h
    have hYp : (0 : ℝ) < Y ^ (89 / 288 : ℝ) := Real.rpow_pos_of_pos hY0 _
    have hle : (p : ℝ) ^ (-(29 / 48) : ℝ) * Y ^ (89 / 288 : ℝ) ≤ Y ^ (89 / 288 : ℝ) := by
      simpa using mul_le_mul_of_nonneg_right hone hYp.le
    have h2 : Y ^ (89 / 288 : ℝ) ≤ Y ^ (17 / 54 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hY1.le (by norm_num)
    linarith
  have hqp : (q : ℝ) < (p : ℝ) := by
    have htble : tb < sa := by
      have h3 : (89 / 288 : ℝ) - (29 / 48) * sb ≤ 89 / 288 - (29 / 48) * sa := by
        nlinarith [hsab, hsa]
      nlinarith [htb, h3]
    calc (q : ℝ) ≤ Y ^ tb := hqbb
      _ < Y ^ sa := Real.rpow_lt_rpow_of_exponent_lt hY1 htble
      _ < (p : ℝ) := hpa
  have hpS : (p : ℝ) ≤ Real.sqrt (2 * Y) := by
    have hp17 : Y ^ (17 / 27 : ℝ) = Y ^ (17 / 54 : ℝ) * Y ^ (17 / 54 : ℝ) := by
      rw [← Real.rpow_add hY0]
      norm_num
    have hsq : (p : ℝ) * (p : ℝ) ≤ Y ^ (17 / 27 : ℝ) := by
      rw [hp17]
      exact mul_self_le_mul_self hp0.le hpb
    have h2Y : Y ^ (17 / 27 : ℝ) ≤ 2 * Y := by
      have hle1 : Y ^ (17 / 27 : ℝ) ≤ Y ^ (1 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le hY1.le (by norm_num)
      rw [Real.rpow_one] at hle1
      linarith
    rw [show (p : ℝ) * (p : ℝ) = (p : ℝ) ^ 2 by ring] at hsq
    exact (Real.le_sqrt (by positivity) (by linarith)).mpr (by linarith)
  have hqsqrt : (q : ℝ) < Real.sqrt (2 * Y / (p : ℝ)) := by
    have hlogq : 2 * Real.log (q : ℝ) < 2 * ((17 / 54 : ℝ) * Real.log Y) := by
      have h := Real.log_lt_log hq0 hqd
      rw [Real.log_rpow hY0] at h
      linarith
    have hlogp : Real.log (p : ℝ) ≤ (17 / 54 : ℝ) * Real.log Y := by
      have h := Real.log_le_log hp0 hpb
      rwa [Real.log_rpow hY0] at h
    have hlogpq : Real.log ((p : ℝ) * (q : ℝ) ^ 2) < Real.log (2 * Y) := by
      have h3 : Real.log ((p : ℝ) * (q : ℝ) ^ 2) < (17 / 18) * Real.log Y := by
        rw [Real.log_mul hp0.ne' (by positivity), Real.log_pow]
        nlinarith
      have h4 : (17 / 18) * Real.log Y < Real.log (2 * Y) := by
        rw [Real.log_mul (by norm_num) hY0.ne']
        have h2pos : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
        nlinarith
      linarith
    have hpq2 : (p : ℝ) * (q : ℝ) ^ 2 < 2 * Y :=
      (Real.log_lt_log_iff (by positivity) (by positivity)).mp hlogpq
    have hq2 : (q : ℝ) ^ 2 < 2 * Y / (p : ℝ) := by
      rw [lt_div_iff₀ hp0]
      nlinarith
    exact (Real.lt_sqrt (by positivity)).mpr hq2
  have hregion : Decomp316c.groupOf (Decomp316c.regionIndex Y p q) = 5 ∧
      Decomp316c.regionIndex Y p q ≠ 1 := by
    have hp89 : Y ^ (89 / 462 : ℝ) < (p : ℝ) :=
      lt_of_le_of_lt (Real.rpow_le_rpow_of_exponent_le hY1.le hsa) hpa
    have row2 : (p : ℝ) ≤ Y ^ (41 / 180 : ℝ) →
        Decomp316c.regionIndex Y p q = 2 := by
      intro h2
      refine (GroupSplit548.regionIndex_eq_iff (⟨1, by decide⟩ : Fin 69) Y p q hY1
        hp.pos hq.pos).mpr ?_
      norm_num [Decomp316c.regionData]
      exact ⟨hp89, h2, hqa, hqb⟩
    have row3 : (p : ℝ) ≤ Y ^ (8 / 33 : ℝ) → Y ^ (41 / 180 : ℝ) < (p : ℝ) →
        Decomp316c.regionIndex Y p q = 3 := by
      intro h3 h2
      refine (GroupSplit548.regionIndex_eq_iff (⟨2, by decide⟩ : Fin 69) Y p q hY1
        hp.pos hq.pos).mpr ?_
      norm_num [Decomp316c.regionData]
      exact ⟨h2, h3, hqa, hqb⟩
    have row5 : (p : ℝ) ≤ Y ^ (37 / 150 : ℝ) → Y ^ (8 / 33 : ℝ) < (p : ℝ) →
        Decomp316c.regionIndex Y p q = 5 := by
      intro h5 h3
      refine (GroupSplit548.regionIndex_eq_iff (⟨4, by decide⟩ : Fin 69) Y p q hY1
        hp.pos hq.pos).mpr ?_
      norm_num [Decomp316c.regionData]
      exact ⟨h3, h5, hqa, hqb⟩
    have row7 : (p : ℝ) ≤ Y ^ (17 / 63 : ℝ) → Y ^ (37 / 150 : ℝ) < (p : ℝ) →
        Decomp316c.regionIndex Y p q = 7 := by
      intro h7 h5
      refine (GroupSplit548.regionIndex_eq_iff (⟨6, by decide⟩ : Fin 69) Y p q hY1
        hp.pos hq.pos).mpr ?_
      norm_num [Decomp316c.regionData]
      exact ⟨h5, h7, hqa, hqb⟩
    have row9 : (p : ℝ) ≤ Y ^ (17 / 57 : ℝ) → Y ^ (17 / 63 : ℝ) < (p : ℝ) →
        Decomp316c.regionIndex Y p q = 9 := by
      intro h9 h7
      refine (GroupSplit548.regionIndex_eq_iff (⟨8, by decide⟩ : Fin 69) Y p q hY1
        hp.pos hq.pos).mpr ?_
      norm_num [Decomp316c.regionData]
      exact ⟨h7, h9, hqa, hqb⟩
    have row12 : (p : ℝ) ≤ Y ^ (31 / 99 : ℝ) → Y ^ (17 / 57 : ℝ) < (p : ℝ) →
        Decomp316c.regionIndex Y p q = 12 := by
      intro h12 h9
      refine (GroupSplit548.regionIndex_eq_iff (⟨11, by decide⟩ : Fin 69) Y p q hY1
        hp.pos hq.pos).mpr ?_
      norm_num [Decomp316c.regionData]
      exact ⟨h9, h12, hqa, hqb⟩
    have row15 : Y ^ (31 / 99 : ℝ) < (p : ℝ) →
        Decomp316c.regionIndex Y p q = 15 := by
      intro h12
      refine (GroupSplit548.regionIndex_eq_iff (⟨14, by decide⟩ : Fin 69) Y p q hY1
        hp.pos hq.pos).mpr ?_
      norm_num [Decomp316c.regionData]
      exact ⟨h12, hpb, hqa, hqb⟩
    by_cases h2 : (p : ℝ) ≤ Y ^ (41 / 180 : ℝ)
    · rw [row2 h2]
      exact rest_group_vals (i := 2) (by simp)
    · by_cases h3 : (p : ℝ) ≤ Y ^ (8 / 33 : ℝ)
      · rw [row3 h3 (not_le.mp h2)]
        exact rest_group_vals (i := 3) (by simp)
      · by_cases h5 : (p : ℝ) ≤ Y ^ (37 / 150 : ℝ)
        · rw [row5 h5 (not_le.mp h3)]
          exact rest_group_vals (i := 5) (by simp)
        · by_cases h7 : (p : ℝ) ≤ Y ^ (17 / 63 : ℝ)
          · rw [row7 h7 (not_le.mp h5)]
            exact rest_group_vals (i := 7) (by simp)
          · by_cases h9 : (p : ℝ) ≤ Y ^ (17 / 57 : ℝ)
            · rw [row9 h9 (not_le.mp h7)]
              exact rest_group_vals (i := 9) (by simp)
            · by_cases h12 : (p : ℝ) ≤ Y ^ (31 / 99 : ℝ)
              · rw [row12 h12 (not_le.mp h9)]
                exact rest_group_vals (i := 12) (by simp)
              · rw [row15 (not_le.mp h12)]
                exact rest_group_vals (i := 15) (by simp)
  rw [pairDomain, mem_filter]
  simp only [Prod.fst, Prod.snd]
  have hpY : (p : ℝ) ≤ Y := by
    have h := hpbb.trans (Real.rpow_le_rpow_of_exponent_le hY1.le
      (show sb ≤ (1 : ℝ) from hsb.trans (by norm_num)))
    rwa [Real.rpow_one] at h
  have hpN : p < n + 1 := by
    have : (p : ℝ) ≤ (n : ℝ) := le_trans hpY (by linarith)
    exact Nat.lt_succ_of_le (by exact_mod_cast this)
  have hqN : q < n + 1 := by
    have hle : Y ^ (17 / 54 : ℝ) ≤ Y := by
      simpa using Real.rpow_le_rpow_of_exponent_le hY1.le
        (show (17 / 54 : ℝ) ≤ 1 by norm_num)
    have hqY : (q : ℝ) < Y := hqd.trans_le hle
    have : (q : ℝ) ≤ (n : ℝ) := by linarith
    exact Nat.lt_succ_of_le (by exact_mod_cast this)
  refine ⟨mem_product.mpr ⟨mem_range.mpr hpN, mem_range.mpr hqN⟩, hp, hpd, hpS, hq, hqa,
    lt_min hqp hqsqrt, hregion.1, ?_, ?_⟩
  · rw [decide_eq_false_iff_not]
    exact hregion.2
  · intro h
    exact absurd h Bool.false_ne_true

/-- Page 285: a staircase rectangle contributes the product of two reciprocal prime sums,
whose limit is the product of the two exponent logarithms. -/
private lemma rest_rect_tendsto {sa sb tb : ℝ} (hsa0 : 0 < sa) (hsab : sa ≤ sb)
    (htb : (16 / 135 : ℝ) ≤ tb) :
    Filter.Tendsto (fun Y : ℝ =>
      (∑ p ∈ Decomp588b.powerPrimes Y sa sb, (1 : ℝ) / p) *
        (∑ q ∈ Decomp588b.powerPrimes Y (16 / 135) tb, (1 : ℝ) / q))
      Filter.atTop (nhds (Real.log (sb / sa) * Real.log (tb / (16 / 135)))) :=
  (Decomp588b.reciprocal_prime_power_limit sa sb hsa0 hsab).mul
    (Decomp588b.reciprocal_prime_power_limit (16 / 135) tb (by norm_num) htb)

/-- Page 285: on one staircase strip the exponent integrand is at most its lower
endpoint value plus the strip slack. -/
private lemma rest_log_strip_le {M : ℕ} (hM : 500 ≤ M) {k : ℕ} (hk : k + 1 ≤ M) {t : ℝ}
    (ht1 : (89 / 462 : ℝ) + (k : ℝ) * ((254 / 2079) / M) ≤ t)
    (ht2 : t ≤ (89 / 462 : ℝ) + ((k : ℝ) + 1) * ((254 / 2079) / M)) :
    Real.log (1335 / 512 + (-1305 / 256) * t) ≤
      Real.log (((89 / 288 : ℝ) - (29 / 48) *
          ((89 / 462 : ℝ) + ((k : ℝ) + 1) * ((254 / 2079) / M)) - (254 / 2079) / M) /
          (16 / 135)) + (135 / 16) * (77 / 48) * ((254 / 2079) / M) := by
  have hMpos : 0 < M := by omega
  have hMposR : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hMpos
  have hst0 : (0 : ℝ) < (254 / 2079) / M := div_pos (by norm_num) hMposR
  set sb : ℝ := (89 / 462 : ℝ) + ((k : ℝ) + 1) * ((254 / 2079) / M) with hsb
  set st : ℝ := (254 / 2079) / M with hst
  set tk : ℝ := (89 / 288 : ℝ) - (29 / 48) * sb - st with htk
  have htkd : (16 / 135 : ℝ) ≤ tk := rest_t_ge_d hM hk
  have htk0 : (0 : ℝ) < tk := lt_of_lt_of_le (by norm_num) htkd
  have hd0 : (0 : ℝ) < 16 / 135 := by norm_num
  have ht2' : t ≤ sb := by rw [hsb]; exact ht2
  have ht1' : (89 / 462 : ℝ) + (k : ℝ) * st ≤ t := by rw [hst]; exact ht1
  have hSb : sb = (89 / 462 : ℝ) + st * ((k : ℝ) + 1) := by rw [hsb, hst]; ring
  have hSt : (89 / 288 : ℝ) - (29 / 48) * t ≤ tk + (77 / 48) * st := by
    have h1 : sb - t ≤ st := by nlinarith [ht1', ht2', hSb]
    nlinarith [h1, htk]
  have ht54 : t ≤ 17 / 54 := by
    have h1 : sb ≤ 17 / 54 := rest_grid_le_b hMpos hk
    linarith
  have hS0 : (0 : ℝ) < (89 / 288 : ℝ) - (29 / 48) * t := by nlinarith
  have hratio : ((89 / 288 : ℝ) - (29 / 48) * t) / (16 / 135) ≤
      (tk / (16 / 135)) * (1 + (77 / 48) * st / tk) := by
    have heq : (tk / (16 / 135)) * (1 + (77 / 48) * st / tk) =
        (tk + (77 / 48) * st) / (16 / 135) := by
      field_simp
    rw [heq]
    apply div_le_div_of_nonneg_right _ hd0.le
    linarith
  have hseq : (1335 / 512 : ℝ) + (-1305 / 256) * t =
      ((89 / 288 : ℝ) - (29 / 48) * t) / (16 / 135) := by
    field_simp
    ring
  calc Real.log (1335 / 512 + (-1305 / 256) * t)
      = Real.log (((89 / 288 : ℝ) - (29 / 48) * t) / (16 / 135)) := by rw [hseq]
    _ ≤ Real.log ((tk / (16 / 135)) * (1 + (77 / 48) * st / tk)) := by
        apply Real.log_le_log (div_pos hS0 hd0) hratio
    _ = Real.log (tk / (16 / 135)) + Real.log (1 + (77 / 48) * st / tk) :=
        Real.log_mul (ne_of_gt (div_pos htk0 hd0)) (by positivity)
    _ ≤ Real.log (tk / (16 / 135)) + (77 / 48) * st / tk := by
        have h := Real.log_le_sub_one_of_pos
          (show (0 : ℝ) < 1 + (77 / 48) * st / tk by positivity)
        linarith
    _ ≤ Real.log (tk / (16 / 135)) + (135 / 16) * (77 / 48) * st := by
        have hle : (77 / 48) * st / tk ≤ (77 / 48) * st / (16 / 135) :=
          div_le_div_of_nonneg_left (by positivity) hd0 htkd
        have he : (77 / 48) * st / (16 / 135) = (135 / 16) * (77 / 48) * st := by
          field_simp
        linarith

/-- Page 285: the staircase sum of exponent logarithms dominates the untruncated
integral of the remaining region up to one strip of slack. -/
private lemma rest_staircase_le {M : ℕ} (hM : 500 ≤ M) :
    (∫ t in (89 / 462 : ℝ)..(17 / 54 : ℝ),
        Real.log (1335 / 512 + (-1305 / 256) * t) / t) ≤
      ∑ k ∈ Finset.range M,
        Real.log (((89 / 288 : ℝ) - (29 / 48) *
            ((89 / 462 : ℝ) + ((k : ℝ) + 1) * ((254 / 2079) / M)) - (254 / 2079) / M) /
          (16 / 135)) *
          (Real.log ((89 / 462 : ℝ) + ((k : ℝ) + 1) * ((254 / 2079) / M)) -
            Real.log ((89 / 462 : ℝ) + (k : ℝ) * ((254 / 2079) / M)))
      + (135 / 16) * (77 / 48) * ((254 / 2079) / M) *
          (Real.log (17 / 54) - Real.log (89 / 462)) := by
  have hMpos : 0 < M := by omega
  have hMposR : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hMpos
  have hstep0 : (0 : ℝ) < (254 / 2079) / M := div_pos (by norm_num) hMposR
  set g : ℕ → ℝ := fun k => (89 / 462 : ℝ) + (k : ℝ) * ((254 / 2079) / M) with hg
  set F : ℝ → ℝ := fun t => Real.log (1335 / 512 + (-1305 / 256) * t) / t with hF
  set c : ℝ := (135 / 16) * (77 / 48) * ((254 / 2079) / M) with hc
  have hg0 : g 0 = 89 / 462 := by rw [hg]; norm_num
  have hgM : g M = 17 / 54 := by rw [hg]; exact rest_grid_last hMpos
  have hgsucc : ∀ k, g (k + 1) = (89 / 462 : ℝ) + ((k : ℝ) + 1) * ((254 / 2079) / M) := by
    intro k
    rw [hg]
    push_cast
    ring
  have hgext : ∀ k, g k = (89 / 462 : ℝ) + (k : ℝ) * ((254 / 2079) / M) := by
    intro k; rw [hg]
  have hgmono : ∀ k, g k ≤ g (k + 1) := by
    intro k
    rw [hgsucc k, hgext k]
    nlinarith [hstep0]
  have hgk0 : ∀ k, (0 : ℝ) < g k := by
    intro k
    rw [hgext k]
    have h2 : (0 : ℝ) ≤ (k : ℝ) * ((254 / 2079) / M) := by positivity
    linarith
  have hlin : ∀ t : ℝ, (89 / 462 : ℝ) ≤ t → t ≤ 17 / 54 →
      (0 : ℝ) < 1335 / 512 + (-1305 / 256) * t := by
    intro t h1 h2
    nlinarith
  have hint : ∀ k < M, IntervalIntegrable F MeasureTheory.volume (g k) (g (k + 1)) := by
    intro k hk
    apply ContinuousOn.intervalIntegrable_of_Icc (hgmono k)
    intro t ht
    have ht1 : (89 / 462 : ℝ) ≤ t := by
      have hgk : (89 / 462 : ℝ) ≤ g k := by
        rw [hgext k]
        have h2 : (0 : ℝ) ≤ (k : ℝ) * ((254 / 2079) / M) := by positivity
        linarith
      linarith [ht.1]
    have ht2 : t ≤ 17 / 54 := by
      have hgk : g (k + 1) ≤ 17 / 54 := by
        rw [hgsucc k]
        exact rest_grid_le_b hMpos (by omega)
      linarith [ht.2]
    have hnum : ContinuousAt (fun t : ℝ => 1335 / 512 + (-1305 / 256) * t) t := by fun_prop
    rw [hF]
    exact ((hnum.log (ne_of_gt (hlin t ht1 ht2))).div continuousAt_id
      (ne_of_gt (lt_of_lt_of_le (by norm_num) ht1))).continuousWithinAt
  have hpart := intervalIntegral.sum_integral_adjacent_intervals (a := g) (n := M) (f := F) hint
  rw [hg0, hgM] at hpart
  rw [← hpart]
  have hstrip : ∀ k ∈ Finset.range M,
      (∫ t in (g k)..(g (k + 1)), F t) ≤
        Real.log (((89 / 288 : ℝ) - (29 / 48) * (g (k + 1)) - (254 / 2079) / M) /
            (16 / 135)) * (Real.log (g (k + 1)) - Real.log (g k)) +
          c * (Real.log (g (k + 1)) - Real.log (g k)) := by
    intro k hk
    have hkM : k + 1 ≤ M := by
      have := Finset.mem_range.mp hk
      omega
    have hle : g k ≤ g (k + 1) := hgmono k
    have hpt : ∀ t ∈ Set.Icc (g k) (g (k + 1)), F t ≤
        (Real.log (((89 / 288 : ℝ) - (29 / 48) * (g (k + 1)) - (254 / 2079) / M) /
          (16 / 135)) + c) / t := by
      intro t ht
      have ht0 : (0 : ℝ) < t := lt_of_lt_of_le (hgk0 k) ht.1
      have hb := rest_log_strip_le (M := M) hM hkM ht.1 (by rw [← hgsucc k]; exact ht.2)
      rw [hgsucc k, hF, hc]
      exact div_le_div_of_nonneg_right hb ht0.le
    have hi2 : IntervalIntegrable (fun t : ℝ =>
        (Real.log (((89 / 288 : ℝ) - (29 / 48) * (g (k + 1)) - (254 / 2079) / M) /
          (16 / 135)) + c) / t) MeasureTheory.volume (g k) (g (k + 1)) := by
      apply ContinuousOn.intervalIntegrable_of_Icc hle
      intro t ht
      have ht0 : t ≠ 0 := ne_of_gt (lt_of_lt_of_le (hgk0 k) ht.1)
      exact (continuousAt_const.mul (continuousAt_id.inv₀ ht0)).continuousWithinAt
    have hmono := intervalIntegral.integral_mono_on hle (hint k (by omega)) hi2 hpt
    have hInt : (∫ t in (g k)..(g (k + 1)),
        (Real.log (((89 / 288 : ℝ) - (29 / 48) * (g (k + 1)) - (254 / 2079) / M) /
          (16 / 135)) + c) / t) =
        (Real.log (((89 / 288 : ℝ) - (29 / 48) * (g (k + 1)) - (254 / 2079) / M) /
          (16 / 135)) + c) * (Real.log (g (k + 1)) - Real.log (g k)) := by
      have h1 : (∫ t in (g k)..(g (k + 1)),
          (Real.log (((89 / 288 : ℝ) - (29 / 48) * (g (k + 1)) - (254 / 2079) / M) /
            (16 / 135)) + c) / t) =
          ∫ t in (g k)..(g (k + 1)),
            (Real.log (((89 / 288 : ℝ) - (29 / 48) * (g (k + 1)) - (254 / 2079) / M) /
              (16 / 135)) + c) * t⁻¹ := by
        simp_rw [div_eq_mul_inv]
      rw [h1, intervalIntegral.integral_const_mul,
        integral_inv_of_pos (hgk0 k) (hgk0 (k + 1))]
      congr 1
      rw [Real.log_div (ne_of_gt (hgk0 (k + 1))) (ne_of_gt (hgk0 k))]
    rw [hInt] at hmono
    refine hmono.trans_eq ?_
    ring
  have hsum := Finset.sum_le_sum hstrip
  rw [hc] at hsum
  have htel : ∑ k ∈ Finset.range M, (Real.log (g (k + 1)) - Real.log (g k)) =
      Real.log (17 / 54) - Real.log (89 / 462) := by
    rw [Finset.sum_range_sub (fun k => Real.log (g k)) M, hgM, hg0]
  have hgoaleq : (∑ k ∈ Finset.range M,
        Real.log (((89 / 288 : ℝ) - (29 / 48) *
            ((89 / 462 : ℝ) + ((k : ℝ) + 1) * ((254 / 2079) / M)) - (254 / 2079) / M) /
          (16 / 135)) *
          (Real.log ((89 / 462 : ℝ) + ((k : ℝ) + 1) * ((254 / 2079) / M)) -
            Real.log ((89 / 462 : ℝ) + (k : ℝ) * ((254 / 2079) / M)))) =
      ∑ k ∈ Finset.range M,
        Real.log (((89 / 288 : ℝ) - (29 / 48) * (g (k + 1)) - (254 / 2079) / M) /
          (16 / 135)) * (Real.log (g (k + 1)) - Real.log (g k)) := by
    apply Finset.sum_congr rfl
    intro k hk
    rw [← hgsucc k, ← hgext k]
  rw [hgoaleq]
  refine hsum.trans_eq ?_
  rw [Finset.sum_add_distrib, ← htel, Finset.mul_sum]

/-- LEAF: Jia page 285 remaining region formula, the pair prime sum to double integral step behind mainRest. HARD.
Only the reciprocal pair prime sum over the unselected domain is estimated.
The untruncated integral is mainRest plus its source reserve 0.000001. -/
theorem pair_prime_sum_lower_rest :
    ∀ η : ℝ, 0 < η → ∃ Y₀ : ℝ, ∀ Y : ℝ, Y₀ ≤ Y →
      ∀ n : ℕ, 2 * Y ≤ (n : ℝ) → mainRest + 0.000001 - η ≤ pairPrimeModelRest Y n := by
  intro η hη
  obtain ⟨M, hM500, hMbig⟩ : ∃ M : ℕ, 500 ≤ M ∧ 60 / η ≤ (M : ℝ) := by
    refine ⟨max 500 ⌈60 / η⌉₊, le_max_left _ _, ?_⟩
    have h1 : 60 / η ≤ ((⌈60 / η⌉₊ : ℕ) : ℝ) := Nat.le_ceil (60 / η)
    have h2 : ((⌈60 / η⌉₊ : ℕ) : ℝ) ≤ ((max 500 ⌈60 / η⌉₊ : ℕ) : ℝ) := by
      have : ⌈60 / η⌉₊ ≤ max 500 ⌈60 / η⌉₊ := le_max_right _ _
      exact_mod_cast this
    linarith
  have hMpos : 0 < M := by omega
  have hMR : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hMpos
  have hstep0 : (0 : ℝ) < (254 / 2079) / M := div_pos (by norm_num) hMR
  set c : ℝ := 0.5612 * (135 / 16) with hcdef
  have hc0 : 0 < c := by rw [hcdef]; norm_num
  set δ : ℝ := η / (2 * c) with hδ
  have hδ0 : 0 < δ := by rw [hδ]; positivity
  have hcδ : c * δ = η / 2 := by rw [hδ]; field_simp
  have hposR : ∀ r : ℝ, 0 ≤ r → (0 : ℝ) < (89 / 462) + r * ((254 / 2079) / M) := by
    intro r hr
    have h2 : (0 : ℝ) ≤ r * ((254 / 2079) / M) := mul_nonneg hr hstep0.le
    linarith
  have hmonoR : ∀ r r' : ℝ, r ≤ r' →
      (89 / 462 : ℝ) + r * ((254 / 2079) / M) ≤
        (89 / 462 : ℝ) + r' * ((254 / 2079) / M) := by
    intro r r' h
    nlinarith [hstep0]
  have hlim : Filter.Tendsto (fun Y : ℝ => ∑ k ∈ Finset.range M,
      ((∑ p ∈ Decomp588b.powerPrimes Y ((89 / 462 : ℝ) + (k : ℝ) * ((254 / 2079) / M))
            ((89 / 462 : ℝ) + ((k : ℝ) + 1) * ((254 / 2079) / M)), (1 : ℝ) / p) *
        (∑ q ∈ Decomp588b.powerPrimes Y (16 / 135)
            ((89 / 288 : ℝ) - (29 / 48) * ((89 / 462 : ℝ) + ((k : ℝ) + 1) *
              ((254 / 2079) / M)) - (254 / 2079) / M), (1 : ℝ) / q)))
      Filter.atTop
      (nhds (∑ k ∈ Finset.range M,
        Real.log (((89 / 288 : ℝ) - (29 / 48) * ((89 / 462 : ℝ) + ((k : ℝ) + 1) *
              ((254 / 2079) / M)) - (254 / 2079) / M) / (16 / 135)) *
          (Real.log ((89 / 462 : ℝ) + ((k : ℝ) + 1) * ((254 / 2079) / M)) -
            Real.log ((89 / 462 : ℝ) + (k : ℝ) * ((254 / 2079) / M))))) := by
    apply tendsto_finset_sum
    intro k hk
    have hkM : k + 1 ≤ M := by
      have := Finset.mem_range.mp hk
      omega
    have h := rest_rect_tendsto
      (sa := (89 / 462 : ℝ) + (k : ℝ) * ((254 / 2079) / M))
      (sb := (89 / 462 : ℝ) + ((k : ℝ) + 1) * ((254 / 2079) / M))
      (tb := (89 / 288 : ℝ) - (29 / 48) * ((89 / 462 : ℝ) + ((k : ℝ) + 1) *
        ((254 / 2079) / M)) - (254 / 2079) / M)
      (hposR (k : ℝ) (by positivity))
      (hmonoR (k : ℝ) ((k : ℝ) + 1) (by linarith))
      (rest_t_ge_d hM500 hkM)
    rw [Real.log_div (ne_of_gt (hposR ((k : ℝ) + 1) (by linarith)))
      (ne_of_gt (hposR (k : ℝ) (by positivity)))] at h
    rw [mul_comm (Real.log (((89 / 288 : ℝ) - (29 / 48) * ((89 / 462 : ℝ) + ((k : ℝ) + 1) *
      ((254 / 2079) / M)) - (254 / 2079) / M) / (16 / 135)))]
    exact h
  have hevlim : ∀ᶠ Y : ℝ in Filter.atTop,
      (∑ k ∈ Finset.range M,
        Real.log (((89 / 288 : ℝ) - (29 / 48) * ((89 / 462 : ℝ) + ((k : ℝ) + 1) *
              ((254 / 2079) / M)) - (254 / 2079) / M) / (16 / 135)) *
          (Real.log ((89 / 462 : ℝ) + ((k : ℝ) + 1) * ((254 / 2079) / M)) -
            Real.log ((89 / 462 : ℝ) + (k : ℝ) * ((254 / 2079) / M)))) - δ ≤
      ∑ k ∈ Finset.range M,
        ((∑ p ∈ Decomp588b.powerPrimes Y ((89 / 462 : ℝ) + (k : ℝ) * ((254 / 2079) / M))
              ((89 / 462 : ℝ) + ((k : ℝ) + 1) * ((254 / 2079) / M)), (1 : ℝ) / p) *
          (∑ q ∈ Decomp588b.powerPrimes Y (16 / 135)
              ((89 / 288 : ℝ) - (29 / 48) * ((89 / 462 : ℝ) + ((k : ℝ) + 1) *
                ((254 / 2079) / M)) - (254 / 2079) / M), (1 : ℝ) / q)) :=
    hlim.eventually_const_le (by linarith)
  obtain ⟨Y₀, hY₀⟩ := Filter.eventually_atTop.mp
    (hevlim.and (Filter.eventually_ge_atTop (2 : ℝ)))
  refine ⟨Y₀, ?_⟩
  intro Y hY n hn
  obtain ⟨hYlim, hY2⟩ := hY₀ Y hY
  have hY1 : 1 < Y := by linarith
  have hY0 : (0 : ℝ) < Y := by linarith
  -- the staircase rectangles are disjoint and lie in the domain
  have hsub : ∀ k ∈ Finset.range M,
      (Decomp588b.powerPrimes Y ((89 / 462 : ℝ) + (k : ℝ) * ((254 / 2079) / M))
          ((89 / 462 : ℝ) + ((k : ℝ) + 1) * ((254 / 2079) / M)) ×ˢ
        Decomp588b.powerPrimes Y (16 / 135)
          ((89 / 288 : ℝ) - (29 / 48) * ((89 / 462 : ℝ) + ((k : ℝ) + 1) *
            ((254 / 2079) / M)) - (254 / 2079) / M)) ⊆
      pairDomain false Y n := by
    intro k hk pq hpq
    have hkM : k + 1 ≤ M := by
      have := Finset.mem_range.mp hk
      omega
    obtain ⟨hpA, hqB⟩ := mem_product.mp hpq
    refine rest_rect_mem hY2 hn ?_ ?_ ?_ ?_ (rest_t_ge_d hM500 hkM) hpA hqB
    · have h2 : (0 : ℝ) ≤ (k : ℝ) * ((254 / 2079) / M) := by positivity
      linarith
    · exact rest_grid_le_b hMpos hkM
    · have hm := hmonoR (k : ℝ) ((k : ℝ) + 1) (by linarith)
      have h2 : (89 / 462 : ℝ) + ((k : ℝ) + 1) * ((254 / 2079) / M) -
          ((89 / 462 : ℝ) + (k : ℝ) * ((254 / 2079) / M)) = (254 / 2079) / M := by ring
      nlinarith [hm, h2, hstep0]
    · have h1 : ((89 / 462 : ℝ) + ((k : ℝ) + 1) * ((254 / 2079) / M)) -
          ((89 / 462 : ℝ) + (k : ℝ) * ((254 / 2079) / M)) = (254 / 2079) / M := by ring
      linarith [h1]
  have hdisj : ((Finset.range M : Finset ℕ) : Set ℕ).PairwiseDisjoint (fun k =>
      Decomp588b.powerPrimes Y ((89 / 462 : ℝ) + (k : ℝ) * ((254 / 2079) / M))
          ((89 / 462 : ℝ) + ((k : ℝ) + 1) * ((254 / 2079) / M)) ×ˢ
        Decomp588b.powerPrimes Y (16 / 135)
          ((89 / 288 : ℝ) - (29 / 48) * ((89 / 462 : ℝ) + ((k : ℝ) + 1) *
            ((254 / 2079) / M)) - (254 / 2079) / M)) := by
    intro k hk k' hk' hne
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · have hmm : (89 / 462 : ℝ) + ((k : ℝ) + 1) * ((254 / 2079) / M) ≤
          (89 / 462 : ℝ) + (k' : ℝ) * ((254 / 2079) / M) :=
        rest_grid_mono_succ (M := M) (by omega : k + 1 ≤ k')
      refine Finset.disjoint_left.mpr ?_
      intro pq hpq1 hpq2
      obtain ⟨hp1, -⟩ := mem_product.mp hpq1
      obtain ⟨hp2, -⟩ := mem_product.mp hpq2
      obtain ⟨-, -, hb1⟩ := (Decomp588b.mem_powerPrimes (by linarith) pq.1).mp hp1
      obtain ⟨-, ha2, -⟩ := (Decomp588b.mem_powerPrimes (by linarith) pq.1).mp hp2
      have hle := Real.rpow_le_rpow_of_exponent_le hY1.le hmm
      linarith
    · have hmm : (89 / 462 : ℝ) + ((k' : ℝ) + 1) * ((254 / 2079) / M) ≤
          (89 / 462 : ℝ) + (k : ℝ) * ((254 / 2079) / M) :=
        rest_grid_mono_succ (M := M) (by omega : k' + 1 ≤ k)
      refine Finset.disjoint_left.mpr ?_
      intro pq hpq1 hpq2
      obtain ⟨hp1, -⟩ := mem_product.mp hpq1
      obtain ⟨hp2, -⟩ := mem_product.mp hpq2
      obtain ⟨-, ha1, -⟩ := (Decomp588b.mem_powerPrimes (by linarith) pq.1).mp hp1
      obtain ⟨-, -, hb2⟩ := (Decomp588b.mem_powerPrimes (by linarith) pq.1).mp hp2
      have hle := Real.rpow_le_rpow_of_exponent_le hY1.le hmm
      linarith
  have hprod : ∀ k ∈ Finset.range M,
      (∑ pq ∈ (Decomp588b.powerPrimes Y ((89 / 462 : ℝ) + (k : ℝ) * ((254 / 2079) / M))
          ((89 / 462 : ℝ) + ((k : ℝ) + 1) * ((254 / 2079) / M)) ×ˢ
        Decomp588b.powerPrimes Y (16 / 135)
          ((89 / 288 : ℝ) - (29 / 48) * ((89 / 462 : ℝ) + ((k : ℝ) + 1) *
            ((254 / 2079) / M)) - (254 / 2079) / M)),
        1 / ((pq.1 : ℝ) * (pq.2 : ℝ))) =
      (∑ p ∈ Decomp588b.powerPrimes Y ((89 / 462 : ℝ) + (k : ℝ) * ((254 / 2079) / M))
          ((89 / 462 : ℝ) + ((k : ℝ) + 1) * ((254 / 2079) / M)), (1 : ℝ) / p) *
        (∑ q ∈ Decomp588b.powerPrimes Y (16 / 135)
          ((89 / 288 : ℝ) - (29 / 48) * ((89 / 462 : ℝ) + ((k : ℝ) + 1) *
            ((254 / 2079) / M)) - (254 / 2079) / M), (1 : ℝ) / q) := by
    intro k hk
    rw [Finset.sum_product, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl (fun p _ => Finset.sum_congr rfl (fun q _ => ?_))
    field_simp
  have hdom : ∑ k ∈ Finset.range M,
      ((∑ p ∈ Decomp588b.powerPrimes Y ((89 / 462 : ℝ) + (k : ℝ) * ((254 / 2079) / M))
            ((89 / 462 : ℝ) + ((k : ℝ) + 1) * ((254 / 2079) / M)), (1 : ℝ) / p) *
        (∑ q ∈ Decomp588b.powerPrimes Y (16 / 135)
          ((89 / 288 : ℝ) - (29 / 48) * ((89 / 462 : ℝ) + ((k : ℝ) + 1) *
            ((254 / 2079) / M)) - (254 / 2079) / M), (1 : ℝ) / q)) ≤
      ∑ pq ∈ pairDomain false Y n, 1 / ((pq.1 : ℝ) * (pq.2 : ℝ)) := by
    have h1 : ∑ k ∈ Finset.range M,
        ((∑ p ∈ Decomp588b.powerPrimes Y ((89 / 462 : ℝ) + (k : ℝ) * ((254 / 2079) / M))
              ((89 / 462 : ℝ) + ((k : ℝ) + 1) * ((254 / 2079) / M)), (1 : ℝ) / p) *
          (∑ q ∈ Decomp588b.powerPrimes Y (16 / 135)
            ((89 / 288 : ℝ) - (29 / 48) * ((89 / 462 : ℝ) + ((k : ℝ) + 1) *
              ((254 / 2079) / M)) - (254 / 2079) / M), (1 : ℝ) / q)) =
        ∑ k ∈ Finset.range M, ∑ pq ∈
          (Decomp588b.powerPrimes Y ((89 / 462 : ℝ) + (k : ℝ) * ((254 / 2079) / M))
              ((89 / 462 : ℝ) + ((k : ℝ) + 1) * ((254 / 2079) / M)) ×ˢ
            Decomp588b.powerPrimes Y (16 / 135)
              ((89 / 288 : ℝ) - (29 / 48) * ((89 / 462 : ℝ) + ((k : ℝ) + 1) *
                ((254 / 2079) / M)) - (254 / 2079) / M)),
            1 / ((pq.1 : ℝ) * (pq.2 : ℝ)) := by
      refine Finset.sum_congr rfl (fun k hk => ?_)
      exact (hprod k hk).symm
    rw [h1]
    have hEq : (∑ k ∈ Finset.range M, ∑ pq ∈
          (Decomp588b.powerPrimes Y ((89 / 462 : ℝ) + (k : ℝ) * ((254 / 2079) / M))
              ((89 / 462 : ℝ) + ((k : ℝ) + 1) * ((254 / 2079) / M)) ×ˢ
            Decomp588b.powerPrimes Y (16 / 135)
              ((89 / 288 : ℝ) - (29 / 48) * ((89 / 462 : ℝ) + ((k : ℝ) + 1) *
                ((254 / 2079) / M)) - (254 / 2079) / M)),
            1 / ((pq.1 : ℝ) * (pq.2 : ℝ))) =
        ∑ pq ∈ (Finset.range M).biUnion (fun k =>
          Decomp588b.powerPrimes Y ((89 / 462 : ℝ) + (k : ℝ) * ((254 / 2079) / M))
              ((89 / 462 : ℝ) + ((k : ℝ) + 1) * ((254 / 2079) / M)) ×ˢ
            Decomp588b.powerPrimes Y (16 / 135)
              ((89 / 288 : ℝ) - (29 / 48) * ((89 / 462 : ℝ) + ((k : ℝ) + 1) *
                ((254 / 2079) / M)) - (254 / 2079) / M)),
            1 / ((pq.1 : ℝ) * (pq.2 : ℝ)) :=
      (Finset.sum_biUnion hdisj).symm
    rw [hEq]
    exact Finset.sum_le_sum_of_subset_of_nonneg (fun x hx => by
      obtain ⟨a, ha, hx'⟩ := Finset.mem_biUnion.mp hx
      exact hsub a ha hx') (fun x _ _ => by positivity)
  -- the staircase integral bound and its slack
  have hK := rest_staircase_le (M := M) hM500
  have hloss : (135 / 16) * (77 / 48) * ((254 / 2079) / M) *
      (Real.log (17 / 54) - Real.log (89 / 462)) ≤ δ := by
    have hlogba : Real.log (17 / 54) - Real.log (89 / 462) ≤ 1 := by
      rw [← Real.log_div (by norm_num) (by norm_num)]
      have h1 : (17 / 54 : ℝ) / (89 / 462) ≤ 2 := by norm_num
      have h2 : Real.log (2 : ℝ) ≤ 1 := by
        have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)
        linarith
      exact le_trans (Real.log_le_log (by norm_num) h1) h2
    have hlog0 : (0 : ℝ) ≤ Real.log (17 / 54) - Real.log (89 / 462) := by
      rw [← Real.log_div (by norm_num) (by norm_num)]
      exact Real.log_nonneg (by norm_num)
    have hstep5 : (254 / 2079 : ℝ) / M ≤ (1 / 8) * (η / 60) := by
      have h1 : (254 / 2079 : ℝ) / M ≤ (254 / 2079 : ℝ) / (60 / η) :=
        div_le_div_of_nonneg_left (by norm_num) (by positivity) hMbig
      have h2 : (254 / 2079 : ℝ) / (60 / η) = (254 / 2079) * (η / 60) := by
        field_simp
      have h3 : (254 / 2079 : ℝ) ≤ 1 / 8 := by norm_num
      have h4 : (0 : ℝ) ≤ (254 / 2079) * (η / 60) := by positivity
      have h5 : (254 / 2079) * (η / 60) ≤ (1 / 8) * (η / 60) := by
        apply mul_le_mul_of_nonneg_right h3 (by positivity)
      linarith
    have hcoef : ((135 : ℝ) / 16) * (77 / 48) ≤ 14 := by norm_num
    have hcoef0 : (0 : ℝ) ≤ ((135 : ℝ) / 16) * (77 / 48) := by norm_num
    have h14 : (0 : ℝ) ≤ 14 := by norm_num
    have hstep5' : (0 : ℝ) ≤ (254 / 2079 : ℝ) / M := by positivity
    have hmul1 : ((135 : ℝ) / 16) * (77 / 48) * ((254 / 2079) / M) ≤
        14 * ((1 / 8) * (η / 60)) :=
      mul_le_mul hcoef hstep5 hstep5' h14
    have hη0 : (0 : ℝ) ≤ η := le_of_lt hη
    have hmul2 : ((135 : ℝ) / 16) * (77 / 48) * ((254 / 2079) / M) *
        (Real.log (17 / 54) - Real.log (89 / 462)) ≤ 14 * ((1 / 8) * (η / 60)) * 1 :=
      mul_le_mul hmul1 hlogba hlog0 (by positivity)
    have hfin : 14 * ((1 / 8) * (η / 60)) * 1 ≤ δ := by
      rw [hδ]
      nlinarith [hη, hc0]
    linarith
  -- conclusion
  have hdomR : pairPrimeModelRest Y n = c *
      ∑ pq ∈ pairDomain false Y n, 1 / ((pq.1 : ℝ) * (pq.2 : ℝ)) := by
    rw [pairPrimeModelRest, hcdef]
    try ring
  have hmainR : mainRest + 0.000001 = c *
      (∫ t in (89 / 462 : ℝ)..(17 / 54 : ℝ),
        Real.log (1335 / 512 + (-1305 / 256) * t) / t) := by
    rw [Numeric565.mainRest, hcdef]
    try ring
  have hstep : ∑ k ∈ Finset.range M,
        Real.log (((89 / 288 : ℝ) - (29 / 48) * ((89 / 462 : ℝ) + ((k : ℝ) + 1) *
              ((254 / 2079) / M)) - (254 / 2079) / M) / (16 / 135)) *
          (Real.log ((89 / 462 : ℝ) + ((k : ℝ) + 1) * ((254 / 2079) / M)) -
            Real.log ((89 / 462 : ℝ) + (k : ℝ) * ((254 / 2079) / M))) - δ ≤
      ∑ pq ∈ pairDomain false Y n, 1 / ((pq.1 : ℝ) * (pq.2 : ℝ)) :=
    le_trans hYlim hdom
  have hkey1 : c * (∫ t in (89 / 462 : ℝ)..(17 / 54 : ℝ),
      Real.log (1335 / 512 + (-1305 / 256) * t) / t) ≤ c *
      ((∑ k ∈ Finset.range M,
        Real.log (((89 / 288 : ℝ) - (29 / 48) * ((89 / 462 : ℝ) + ((k : ℝ) + 1) *
              ((254 / 2079) / M)) - (254 / 2079) / M) / (16 / 135)) *
          (Real.log ((89 / 462 : ℝ) + ((k : ℝ) + 1) * ((254 / 2079) / M)) -
            Real.log ((89 / 462 : ℝ) + (k : ℝ) * ((254 / 2079) / M)))) +
        (135 / 16) * (77 / 48) * ((254 / 2079) / M) *
          (Real.log (17 / 54) - Real.log (89 / 462))) :=
    mul_le_mul_of_nonneg_left hK hc0.le
  have hkey2 : c * (∑ k ∈ Finset.range M,
        Real.log (((89 / 288 : ℝ) - (29 / 48) * ((89 / 462 : ℝ) + ((k : ℝ) + 1) *
              ((254 / 2079) / M)) - (254 / 2079) / M) / (16 / 135)) *
          (Real.log ((89 / 462 : ℝ) + ((k : ℝ) + 1) * ((254 / 2079) / M)) -
            Real.log ((89 / 462 : ℝ) + (k : ℝ) * ((254 / 2079) / M)))) ≤
      c * (∑ pq ∈ pairDomain false Y n, 1 / ((pq.1 : ℝ) * (pq.2 : ℝ))) + c * δ := by
    have h := mul_le_mul_of_nonneg_left hstep hc0.le
    nlinarith [h]
  have hkey3 : c * ((135 / 16) * (77 / 48) * ((254 / 2079) / M) *
      (Real.log (17 / 54) - Real.log (89 / 462))) ≤ c * δ :=
    mul_le_mul_of_nonneg_left hloss hc0.le
  rw [hmainR, hdomR]
  nlinarith [hkey1, hkey2, hkey3, hcδ]


/-- Page 285 support: the B pair mass has no dependence on the ambient prime location N. -/
theorem pair_model_independent_rest (N Y : ℝ) (n : ℕ) (z : ℝ) :
    pairMass true false N Y n z = pairMass true false 0 Y n z := by rfl

/-- Jia page 285 with display 60: exact type of Decomp565b.model_pair_lower.
CONDITIONAL ON the two leaves above and the Buchstab inputs of Decomp578c.
The model estimate is pointwise for large N, so its exceptional set is empty. -/
theorem model_pair_lower_from_leaves :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε B : ℝ, 0 < ε → ε < ε₀ → 0 < B →
    ∃ C N₀ : ℝ, ∀ N : ℝ, N₀ ≤ N →
      (((window N ε).filter (fun n =>
        modelPair false N (localization N ε) n < (mainRest + 0.0000004) * scale N (localization N ε) n)).card : ℝ) ≤
      C * windowLength N ε / Real.log N ^ B := by
  obtain ⟨Y1, h1⟩ := pair_rough_lower_rest buchstab_solution lemma20_global_bounds
    lemma21_rough_asymptotic 0.0000003 (by norm_num)
  obtain ⟨Y2, h2⟩ := pair_prime_sum_lower_rest 0.0000003 (by norm_num)
  refine ⟨1 / 100, by norm_num, ?_⟩
  intro ε B hε he hB
  obtain ⟨N₀, hN₀⟩ := localization_model_domain ε (max Y1 Y2) hε he
  refine ⟨0, N₀, ?_⟩
  intro N hN
  have hd := hN₀ N hN
  have hY1 := (le_max_left Y1 Y2).trans hd.2.2.1
  have hY2 := (le_max_right Y1 Y2).trans hd.2.2.1
  have hempty : (window N ε).filter (fun n =>
      modelPair false N (localization N ε) n <
        (mainRest + 0.0000004) * scale N (localization N ε) n) = ∅ := by
    apply filter_eq_empty_iff.mpr
    intro n hn hbad
    have hc := h2 _ hY2 n (hd.2.2.2 n hn)
    have hr := h1 _ hY1 n (hd.2.2.2 n hn)
    have hnorm := normalize_lower N (localization N ε)
      (pairPrimeModelRest (localization N ε) n - 0.0000003)
      (pairMass true false 0 (localization N ε) n ((localization N ε) ^ (16 / 135 : ℝ))) n hd.1 hr
    have hs := scale_nonneg n hd.1 hd.2.1
    have hcoef : mainRest + 0.0000004 ≤ pairPrimeModelRest (localization N ε) n - 0.0000003 := by
      linarith
    have hmul := mul_le_mul_of_nonneg_right hcoef hs
    rw [← pair_model_independent_rest N] at hnorm
    change (pairPrimeModelRest (localization N ε) n - 0.0000003) * scale N (localization N ε) n ≤
      modelPair false N (localization N ε) n at hnorm
    linarith
  simp only [hempty, card_empty, Nat.cast_zero, zero_mul, zero_div, le_refl]

#print axioms pairPrimeModelRest
#print axioms pair_rough_lower_rest
#print axioms pair_prime_sum_lower_rest
#print axioms pair_model_independent_rest
#print axioms model_pair_lower_from_leaves
end
end LeanLab.Languasco2004.Feed565bC
