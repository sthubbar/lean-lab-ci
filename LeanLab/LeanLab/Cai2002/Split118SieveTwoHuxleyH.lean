/-
Split118SieveTwoHuxleyH: the MEDIUM LEAF leaf118TwoHF_riemann of Split118SieveTwoHuxleyF.lean PROVED,
and with it the whole of leaf118TwoH_prime_sum of Split118SieveTwoHuxley.lean, Cai 2002, P0044,
pages 603 to 604, display 4.13, with no sorry on its path. ROUTE BURST S9 burst-20261210, KEEP GOING.
* huxH_riem_cell, huxH_riem_core and huxF_riemann, PROVED: the Riemann sum lemma, one cell at a time
  on the grid min (b0 + n h) β' by induction on n, with uniform continuity and a bound of F on the
  compact set. A subagent wrote this proof; it was built and checked here.
* huxH_unif_final, huxH_outer_final, huxH_inner_final, huxH_pair_sum_final, huxH_prime_sum_final:
  the assembly proofs of Split118SieveTwoHuxleyF, E, C and B re-run with the PROVED pieces
  huxF_riemann, huxF_cell, huxB_mertens_window in place of the LEAFs; each has the type of the LEAF
  it closes, checked by type_of%. huxH_prime_sum_final is the exact statement of
  leaf118TwoH_prime_sum, PROVED, and huxH_huxley_final is the exact statement of leaf118Two_huxley
  of Split118SieveTwo.lean, PROVED.
No new definition, no new LEAF. AI wrote the Lean code. Binary Goldbach is open.
-/
import LeanLab.Cai2002.Split118SieveTwoHuxleyG
import LeanLab.Cai2002.Split118SieveTwoHuxleyD

open Finset Real
noncomputable section
namespace LeanLab.Cai2002

theorem huxH_riem_cell (S : Finset ℕ) (t w : ℕ → ℝ) (f : ℝ → ℝ) (u v B ε η : ℝ) (hu : 0 < u)
    (huv : u ≤ v) (hf : ContinuousOn f (Set.Icc u v))
    (hclose : ∀ s, u ≤ s → s ≤ v → |f s - f u| ≤ ε)
    (hB : |f u| ≤ B) (hε1 : ε ≤ 1) (hw : ∀ p ∈ S, 0 ≤ w p)
    (hmass : |∑ p ∈ S.filter (fun p => u ≤ t p ∧ t p < v), w p - Real.log (v / u)| ≤ η) :
    ∑ p ∈ S.filter (fun p => u ≤ t p ∧ t p < v), w p * f (t p) ≤
      (∫ b in u..v, f b / b) + 2 * ε * Real.log (v / u) + (B + 1) * η := by
  set m := ∑ p ∈ S.filter (fun p => u ≤ t p ∧ t p < v), w p with hm_def
  set ℓ := Real.log (v / u) with hℓ
  have hε0 : 0 ≤ ε := by have := hclose u le_rfl huv; simpa using this
  have h1 : ∑ p ∈ S.filter (fun p => u ≤ t p ∧ t p < v), w p * f (t p) ≤
      ∑ p ∈ S.filter (fun p => u ≤ t p ∧ t p < v), w p * (f u + ε) := by
    apply sum_le_sum
    intro p hp
    rw [mem_filter] at hp
    have := hclose (t p) hp.2.1 hp.2.2.le
    exact mul_le_mul_of_nonneg_left (by linarith [(abs_le.mp this).2]) (hw p hp.1)
  have h2 : ∑ p ∈ S.filter (fun p => u ≤ t p ∧ t p < v), w p * (f u + ε) = m * (f u + ε) := by
    rw [← sum_mul]
  have hint : (f u - ε) * ℓ ≤ ∫ b in u..v, f b / b := by
    have e : ∫ b in u..v, (f u - ε) * b⁻¹ = (f u - ε) * ℓ := by
      rw [intervalIntegral.integral_const_mul, integral_inv_of_pos hu (by linarith)]
    rw [← e]
    apply intervalIntegral.integral_mono_on huv
    · apply ContinuousOn.intervalIntegrable
      rw [Set.uIcc_of_le huv]
      exact continuousOn_const.mul (continuousOn_id.inv₀ (fun x hx => by
        exact ne_of_gt (show (0:ℝ) < x by linarith [hx.1])))
    · apply ContinuousOn.intervalIntegrable
      rw [Set.uIcc_of_le huv]
      exact hf.div continuousOn_id (fun x hx => by exact ne_of_gt (show (0:ℝ) < x by linarith [hx.1]))
    · intro x hx
      have hx0 : 0 < x := by linarith [hx.1]
      rw [div_eq_mul_inv]
      apply mul_le_mul_of_nonneg_right _ (inv_nonneg.2 hx0.le)
      linarith [(abs_le.mp (hclose x hx.1 hx.2)).1]
  have hfe : |f u + ε| ≤ B + 1 := by
    calc |f u + ε| ≤ |f u| + |ε| := abs_add_le _ _
      _ ≤ B + 1 := by rw [abs_of_nonneg hε0]; linarith
  have h3 : (m - ℓ) * (f u + ε) ≤ (B + 1) * η := by
    calc (m - ℓ) * (f u + ε) ≤ |(m - ℓ) * (f u + ε)| := le_abs_self _
      _ = |m - ℓ| * |f u + ε| := abs_mul _ _
      _ ≤ η * (B + 1) := mul_le_mul hmass hfe (abs_nonneg _) (le_trans (abs_nonneg _) hmass)
      _ = (B + 1) * η := by ring
  have h4 : m * (f u + ε) = (f u - ε) * ℓ + 2 * ε * ℓ + (m - ℓ) * (f u + ε) := by ring
  linarith

theorem huxH_riem_core (S : Finset ℕ) (t w : ℕ → ℝ) (f : ℝ → ℝ) (b0 b1 β' B ε η h : ℝ) (M : ℕ)
    (hb0 : 0 < b0) (hβ0 : b0 ≤ β') (hβ1 : β' ≤ b1) (hf : ContinuousOn f (Set.Icc b0 b1))
    (hB : ∀ s ∈ Set.Icc b0 b1, |f s| ≤ B) (hε1 : ε ≤ 1) (hh : 0 ≤ h) (hM : b1 ≤ b0 + M * h)
    (hclose : ∀ s s', s ∈ Set.Icc b0 b1 → s' ∈ Set.Icc b0 b1 → |s - s'| ≤ h → |f s - f s'| ≤ ε)
    (ht : ∀ p ∈ S, b0 ≤ t p ∧ t p < b1) (hw : ∀ p ∈ S, 0 ≤ w p)
    (hmass : ∀ u v : ℝ, b0 ≤ u → u ≤ v → v ≤ b1 →
      |∑ p ∈ S.filter (fun p => u ≤ t p ∧ t p < v), w p - Real.log (v / u)| ≤ η) :
    ∑ p ∈ S.filter (fun p => t p < β'), w p * f (t p) ≤
      (∫ b in b0..β', f b / b) + 2 * ε * Real.log (β' / b0) + M * ((B + 1) * η) := by
  set c : ℕ → ℝ := fun n => min (b0 + n * h) β' with hc
  have hc0 : c 0 = b0 := by simp [c, hβ0]
  have hcM : c M = β' := min_eq_right (by linarith)
  have hcge : ∀ n, b0 ≤ c n := fun n =>
    le_min (by have : 0 ≤ (n:ℝ) * h := by positivity
               linarith) hβ0
  have hcle : ∀ n, c n ≤ β' := fun n => min_le_right _ _
  have hmono : ∀ n, c n ≤ c (n+1) := fun n =>
    min_le_min (by push_cast; nlinarith) le_rfl
  have hstep : ∀ n, c (n+1) - c n ≤ h := by
    intro n
    rcases le_total (b0 + n * h) β' with h1 | h1
    · have e : c n = b0 + n * h := min_eq_left h1
      have : c (n+1) ≤ b0 + ((n+1 : ℕ) : ℝ) * h := min_le_left _ _
      push_cast at this
      linarith
    · have e : c n = β' := min_eq_right h1
      linarith [hcle (n+1)]
  have hII : ∀ x y, b0 ≤ x → x ≤ y → y ≤ b1 →
      IntervalIntegrable (fun b => f b / b) MeasureTheory.volume x y := by
    intro x y hx hxy hy
    apply ContinuousOn.intervalIntegrable
    rw [Set.uIcc_of_le hxy]
    exact (hf.mono (Set.Icc_subset_Icc hx hy)).div continuousOn_id
      (fun z hz => by exact ne_of_gt (show (0:ℝ) < z by linarith [hz.1]))
  have key : ∀ n : ℕ, ∑ p ∈ S.filter (fun p => t p < c n), w p * f (t p) ≤
      (∫ b in b0..c n, f b / b) + 2 * ε * Real.log (c n / b0) + n * ((B + 1) * η) := by
    intro n
    induction n with
    | zero =>
      rw [hc0]
      have : S.filter (fun p => t p < b0) = ∅ :=
        filter_eq_empty_iff.2 (fun p hp => not_lt.2 (ht p hp).1)
      rw [this]
      simp [div_self hb0.ne']
    | succ n ih =>
      have hsplit : ∑ p ∈ S.filter (fun p => t p < c (n+1)), w p * f (t p) =
          ∑ p ∈ S.filter (fun p => t p < c n), w p * f (t p) +
          ∑ p ∈ S.filter (fun p => c n ≤ t p ∧ t p < c (n+1)), w p * f (t p) := by
        rw [sum_filter, sum_filter, sum_filter, ← sum_add_distrib]
        apply sum_congr rfl
        intro p _
        by_cases h1 : t p < c n
        · have h2 : t p < c (n+1) := lt_of_lt_of_le h1 (hmono n)
          simp [h1, h2, not_le.2 h1]
        · by_cases h2 : t p < c (n+1)
          · simp [h1, h2, not_lt.1 h1]
          · simp [h1, h2]
      have hcn0 : 0 < c n := lt_of_lt_of_le hb0 (hcge n)
      have hcell := huxH_riem_cell S t w f (c n) (c (n+1)) B ε η hcn0 (hmono n)
        (hf.mono (Set.Icc_subset_Icc (hcge n) (le_trans (hcle _) hβ1)))
        (fun s hs1 hs2 => hclose s (c n)
          ⟨le_trans (hcge n) hs1, le_trans hs2 (le_trans (hcle _) hβ1)⟩
          ⟨hcge n, le_trans (hcle _) hβ1⟩
          (by rw [abs_of_nonneg (by linarith)]; linarith [hstep n]))
        (hB _ ⟨hcge n, le_trans (hcle _) hβ1⟩) hε1 hw
        (hmass _ _ (hcge n) (hmono n) (le_trans (hcle _) hβ1))
      have hsplitI : (∫ b in b0..c (n+1), f b / b) =
          (∫ b in b0..c n, f b / b) + ∫ b in c n..c (n+1), f b / b :=
        (intervalIntegral.integral_add_adjacent_intervals
          (hII _ _ le_rfl (hcge n) (le_trans (hcle _) hβ1))
          (hII _ _ (hcge n) (hmono n) (le_trans (hcle _) hβ1))).symm
      have hlog : Real.log (c (n+1) / b0) = Real.log (c n / b0) + Real.log (c (n+1) / c n) := by
        have hcn1 : 0 < c (n+1) := lt_of_lt_of_le hb0 (hcge _)
        rw [← Real.log_mul (by positivity) (by positivity)]
        congr 1
        field_simp
      rw [hsplit, hsplitI, hlog]
      push_cast
      nlinarith [ih, hcell]
  have := key M
  rw [hcM] at this
  exact this

theorem huxF_riemann (F : ℝ × ℝ → ℝ) (a0 a1 b0 b1 : ℝ) (hb0 : 0 < b0) (hb01 : b0 < b1)
    (hF : ContinuousOn F (Set.Icc a0 a1 ×ˢ Set.Icc b0 b1)) (δ : ℝ) (hδ : 0 < δ) :
    ∃ η : ℝ, 0 < η ∧ ∀ (S : Finset ℕ) (t w : ℕ → ℝ),
      (∀ p ∈ S, b0 ≤ t p ∧ t p < b1) → (∀ p ∈ S, 0 ≤ w p) →
      (∀ u v : ℝ, b0 ≤ u → u ≤ v → v ≤ b1 →
        |∑ p ∈ S.filter (fun p => u ≤ t p ∧ t p < v), w p - Real.log (v / u)| ≤ η) →
      ∀ a ∈ Set.Icc a0 a1, ∀ β' ∈ Set.Icc b0 b1,
        ∑ p ∈ S.filter (fun p => t p < β'), w p * F (a, t p) ≤
          (∫ b in b0..β', F (a, b) / b) + δ := by
  have hK : IsCompact (Set.Icc a0 a1 ×ˢ Set.Icc b0 b1) := isCompact_Icc.prod isCompact_Icc
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hF
  have hUC := (Metric.uniformContinuousOn_iff.mp (hK.uniformContinuousOn_of_continuous hF))
  set L := Real.log (b1 / b0) with hL
  have hL0 : 0 ≤ L := Real.log_nonneg (by rw [le_div_iff₀ hb0]; linarith)
  set ε := min 1 (δ / (4 * (L + 1))) with hε
  have hεpos : 0 < ε := lt_min one_pos (by positivity)
  obtain ⟨ρ, hρ, hρF⟩ := hUC ε hεpos
  obtain ⟨M, hM⟩ := exists_nat_gt ((b1 - b0) / ρ)
  have hMpos : (0:ℝ) < M := lt_trans (div_pos (by linarith) hρ) hM
  set h := (b1 - b0) / M with hh
  have hhρ : h < ρ := by
    rw [hh, div_lt_iff₀ hMpos]
    rw [div_lt_iff₀ hρ] at hM
    linarith
  have hMh : (M:ℝ) * h = b1 - b0 := by rw [hh]; field_simp
  set B := max C 0 with hB
  have hBpos : 0 < B + 1 := by have := le_max_right C 0; linarith
  refine ⟨δ / (4 * M * (B + 1)), by positivity, ?_⟩
  intro S t w ht hw hmass a ha β' hβ
  have hcore := huxH_riem_core S t w (fun b => F (a, b)) b0 b1 β' B ε (δ / (4 * M * (B + 1))) h M
    hb0 hβ.1 hβ.2
    (hF.comp (continuous_const.prodMk continuous_id).continuousOn (fun b hb => ⟨ha, hb⟩))
    (fun s hs => by
      have := hC (a, s) ⟨ha, hs⟩
      rw [Real.norm_eq_abs] at this
      exact le_trans this (le_max_left _ _))
    (min_le_left _ _) (by positivity) (by linarith)
    (fun s s' hs hs' hss' => by
      have hd : dist (a, s) (a, s') < ρ := by
        rw [Prod.dist_eq, dist_self, Real.dist_eq]
        rw [max_eq_right (abs_nonneg _)]
        linarith
      have := hρF (a, s) ⟨ha, hs⟩ (a, s') ⟨ha, hs'⟩ hd
      rw [Real.dist_eq] at this
      exact this.le)
    ht hw hmass
  have hlogβ : Real.log (β' / b0) ≤ L := by
    apply Real.log_le_log (div_pos (by linarith [hβ.1]) hb0)
    exact div_le_div_of_nonneg_right hβ.2 hb0.le
  have hlogβ0 : 0 ≤ Real.log (β' / b0) := Real.log_nonneg (by rw [le_div_iff₀ hb0]; linarith [hβ.1])
  have hεδ : ε ≤ δ / (4 * (L + 1)) := min_le_right _ _
  have hεL : ε * L ≤ δ / 4 := by
    calc ε * L ≤ δ / (4 * (L + 1)) * L := mul_le_mul_of_nonneg_right hεδ hL0
      _ ≤ δ / (4 * (L + 1)) * (L + 1) := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ = δ / 4 := by field_simp
  have hεβ : ε * Real.log (β' / b0) ≤ ε * L := mul_le_mul_of_nonneg_left hlogβ hεpos.le
  have hlast : (M:ℝ) * ((B + 1) * (δ / (4 * M * (B + 1)))) = δ / 4 := by field_simp

  linarith

/-- Check, not a new statement: same type as the LEAF of Split118SieveTwoHuxleyF.lean. -/
example : (type_of% @leaf118TwoHF_riemann) = (type_of% @huxF_riemann) := rfl

/-- The exact statement of leaf118TwoHB_mertens_riemann_unif with no sorry on its path. PROVED. -/
theorem huxH_unif_final (F : ℝ × ℝ → ℝ) (a0 a1 b0 b1 : ℝ)
    (hb0 : 0 < b0) (hb01 : b0 < b1) (hb1 : b1 < 1)
    (hF : ContinuousOn F (Set.Icc a0 a1 ×ˢ Set.Icc b0 b1)) (δ : ℝ) (hδ : 0 < δ) :
    ∃ N0 : ℕ, ∀ N : ℕ, N0 ≤ N → ∀ a ∈ Set.Icc a0 a1, ∀ β' ∈ Set.Icc b0 b1,
      ∑ p ∈ (range (N + 1)).filter (fun p : ℕ => p.Prime ∧ (N : ℝ) ^ b0 ≤ (p : ℝ) ∧
          (p : ℝ) < (N : ℝ) ^ β'),
        (1 / (p : ℝ)) * F (a, Real.log p / Real.log N) ≤ (∫ b in b0..β', F (a, b) / b) + δ := by
  obtain ⟨η, hη, hR⟩ := huxF_riemann F a0 a1 b0 b1 hb0 hb01 hF δ hδ
  obtain ⟨N1, hC⟩ := huxF_cell b0 b1 hb0 hb1 η hη
  refine ⟨max N1 2, fun N hN a ha β' hβ' => ?_⟩
  have hN1 : N1 ≤ N := le_trans (le_max_left _ _) hN
  have hN2 : 2 ≤ N := le_trans (le_max_right _ _) hN
  set S := (range (N + 1)).filter (fun p : ℕ => p.Prime ∧ (N : ℝ) ^ b0 ≤ (p : ℝ) ∧
    (p : ℝ) < (N : ℝ) ^ b1) with hS
  set t : ℕ → ℝ := fun p => Real.log p / Real.log N with ht
  have hcell : ∀ u v : ℝ, b0 ≤ u → u ≤ v → v ≤ b1 →
      S.filter (fun p => u ≤ t p ∧ t p < v) =
        (range (N + 1)).filter (fun p : ℕ => p.Prime ∧ (N : ℝ) ^ u ≤ (p : ℝ) ∧
          (p : ℝ) < (N : ℝ) ^ v) := by
    intro u v hu huv hv
    ext p
    simp only [hS, ht, Finset.mem_filter, Finset.mem_range]
    constructor
    · rintro ⟨⟨hr, hpr, h0, h1⟩, hu', hv'⟩
      exact ⟨hr, hpr, (huxF_rpow_le_iff N p hN2 hpr.pos u).mpr hu',
        (huxF_lt_rpow_iff N p hN2 hpr.pos v).mpr hv'⟩
    · rintro ⟨hr, hpr, hu', hv'⟩
      have hu'' := (huxF_rpow_le_iff N p hN2 hpr.pos u).mp hu'
      have hv'' := (huxF_lt_rpow_iff N p hN2 hpr.pos v).mp hv'
      exact ⟨⟨hr, hpr, (huxF_rpow_le_iff N p hN2 hpr.pos b0).mpr (le_trans hu hu''),
        (huxF_lt_rpow_iff N p hN2 hpr.pos b1).mpr (lt_of_lt_of_le hv'' hv)⟩, hu'', hv''⟩
  have hpts : ∀ p ∈ S, b0 ≤ t p ∧ t p < b1 := by
    intro p hp
    obtain ⟨_, hpr, h0, h1⟩ := Finset.mem_filter.mp hp
    exact ⟨(huxF_rpow_le_iff N p hN2 hpr.pos b0).mp h0, (huxF_lt_rpow_iff N p hN2 hpr.pos b1).mp h1⟩
  have hw : ∀ p ∈ S, 0 ≤ (fun p : ℕ => 1 / (p : ℝ)) p := fun p _ => by positivity
  have hmass : ∀ u v : ℝ, b0 ≤ u → u ≤ v → v ≤ b1 →
      |∑ p ∈ S.filter (fun p => u ≤ t p ∧ t p < v), (fun p : ℕ => 1 / (p : ℝ)) p -
        Real.log (v / u)| ≤ η := by
    intro u v hu huv hv
    rw [hcell u v hu huv hv]
    exact hC N hN1 u v hu huv hv
  have key := hR S t (fun p => 1 / (p : ℝ)) hpts hw hmass a ha β' hβ'
  have hfil : S.filter (fun p => t p < β') =
      (range (N + 1)).filter (fun p : ℕ => p.Prime ∧ (N : ℝ) ^ b0 ≤ (p : ℝ) ∧
        (p : ℝ) < (N : ℝ) ^ β') := by
    have := hcell b0 β' le_rfl hβ'.1 hβ'.2
    rw [← this]
    apply Finset.filter_congr
    intro p hp
    exact ⟨fun h => ⟨(hpts p hp).1, h⟩, fun h => h.2⟩
  rw [← hfil]
  exact key

example : (type_of% @leaf118TwoHB_mertens_riemann_unif) = (type_of% @huxH_unif_final) := rfl

/-- The exact statement of leaf118TwoHB_outer with no sorry on its path. PROVED. -/
theorem huxH_outer_final (δ : ℝ) (hδ : 0 < δ) :
    ∃ N0 : ℕ, ∀ N : ℕ, N0 ≤ N →
      ∑ p1 ∈ (range (N + 1)).filter (fun p1 : ℕ => p1.Prime ∧ z1 N ≤ (p1 : ℝ) ∧ (p1 : ℝ) < z2 N),
        (1 / (p1 : ℝ)) * (Real.log (2.29 - 3.29 * (Real.log p1 / Real.log N)) /
          (1 - Real.log p1 / Real.log N)) ≤
      (∫ a in (1 / 11 : ℝ)..(1 / 3.29), Real.log (2.29 - 3.29 * a) / (a * (1 - a))) + δ := by
  obtain ⟨N0, h⟩ := huxH_unif_final
    (fun x : ℝ × ℝ => Real.log (2.29 - 3.29 * x.2) / (1 - x.2)) 0 0 (1 / 11) (1 / 3.29)
    (by norm_num) (by norm_num) (by norm_num)
    (huxB_weight_cont.comp continuousOn_snd (fun x hx => (Set.mem_prod.mp hx).2)) δ hδ
  refine ⟨N0, fun N hN => ?_⟩
  have hint : (∫ a in (1 / 11 : ℝ)..(1 / 3.29),
      (fun a : ℝ => Real.log (2.29 - 3.29 * a) / (1 - a)) a / a) =
      ∫ a in (1 / 11 : ℝ)..(1 / 3.29), Real.log (2.29 - 3.29 * a) / (a * (1 - a)) := by
    apply intervalIntegral.integral_congr
    intro a _
    simp only
    rw [div_div, mul_comm (1 - a) a]
  rw [← hint]
  exact h N hN 0 ⟨le_rfl, le_rfl⟩ (1 / 3.29) ⟨by norm_num, le_rfl⟩

example : (type_of% @leaf118TwoHB_outer) = (type_of% @huxH_outer_final) := rfl

/-- The exact statement of leaf118TwoHB_inner with no sorry on its path. PROVED. -/
theorem huxH_inner_final (δ : ℝ) (hδ : 0 < δ) :
    ∃ N0 : ℕ, ∀ N : ℕ, N0 ≤ N → ∀ p1 : ℕ, p1.Prime → z1 N ≤ (p1 : ℝ) → (p1 : ℝ) < z2 N →
      ∑ p2 ∈ (range (N + 1)).filter (fun p2 : ℕ => p2.Prime ∧ z2 N ≤ (p2 : ℝ) ∧
          (p2 : ℝ) < ((N : ℝ) / p1) ^ (1 / 2 : ℝ)),
        1 / ((p2 : ℝ) * Real.log ((N : ℝ) / ((p1 : ℝ) * p2))) ≤
      (Real.log (2.29 - 3.29 * (Real.log p1 / Real.log N)) / (1 - Real.log p1 / Real.log N) + δ) /
        Real.log N := by
  obtain ⟨N0, h⟩ := huxH_unif_final (fun x : ℝ × ℝ => 1 / (1 - x.1 - x.2))
    (1 / 11) (1 / 3.29) (1 / 3.29) (5 / 11) (by norm_num) (by norm_num) (by norm_num)
    huxB_inner_weight_cont δ hδ
  refine ⟨max N0 2, fun N hN p1 hp1 hz1 hz2 => ?_⟩
  have hN0' : N0 ≤ N := le_trans (le_max_left _ _) hN
  have hN2 : 2 ≤ N := le_trans (le_max_right _ _) hN
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hL : 0 < Real.log N := Real.log_pos (by exact_mod_cast (show 1 < N by omega))
  have hp0 : (0 : ℝ) < p1 := by exact_mod_cast hp1.pos
  set a := Real.log p1 / Real.log N with ha
  have ha1 : 1 / 11 ≤ a := by
    have : Real.log ((N : ℝ) ^ (1 / 11 : ℝ)) ≤ Real.log p1 :=
      Real.log_le_log (by positivity) hz1
    rw [Real.log_rpow hNpos] at this
    rw [ha, le_div_iff₀ hL]; linarith
  have ha2 : a ≤ 1 / 3.29 := by
    have : Real.log p1 < Real.log ((N : ℝ) ^ (1 / 3.29 : ℝ)) :=
      Real.log_lt_log hp0 hz2
    rw [Real.log_rpow hNpos] at this
    rw [ha, div_le_iff₀ hL]; linarith
  have haI : a ∈ Set.Icc (1 / 11 : ℝ) (1 / 3.29) := ⟨ha1, ha2⟩
  have hβI : (1 - a) / 2 ∈ Set.Icc (1 / 3.29 : ℝ) (5 / 11) := by
    have : (1 / 3.29 : ℝ) < 0.31 := by norm_num
    constructor <;> linarith
  have hmain := h N hN0' a haI ((1 - a) / 2) hβI
  rw [huxB_b_integral a haI] at hmain
  rw [huxB_half_window N p1 hN2 hp1.pos]
  have hterm : ∀ p2 ∈ (range (N + 1)).filter (fun p2 : ℕ => p2.Prime ∧ z2 N ≤ (p2 : ℝ) ∧
      (p2 : ℝ) < (N : ℝ) ^ ((1 - a) / 2)),
      1 / ((p2 : ℝ) * Real.log ((N : ℝ) / ((p1 : ℝ) * p2))) =
        (1 / Real.log N) * ((1 / (p2 : ℝ)) *
          (fun x : ℝ × ℝ => 1 / (1 - x.1 - x.2)) (a, Real.log p2 / Real.log N)) := by
    intro p2 hp2
    have hp2pos : (0 : ℝ) < p2 := by exact_mod_cast (Finset.mem_filter.mp hp2).2.1.pos
    have hlog : Real.log ((N : ℝ) / ((p1 : ℝ) * p2)) =
        Real.log N * (1 - a - Real.log p2 / Real.log N) := by
      rw [Real.log_div hNpos.ne' (by positivity), Real.log_mul hp0.ne' hp2pos.ne', ha]
      field_simp
      ring
    rw [hlog]
    simp only
    rw [one_div, one_div, one_div, one_div, mul_inv, mul_inv]
    ring
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
  calc (1 / Real.log N) * ∑ p2 ∈ (range (N + 1)).filter (fun p2 : ℕ => p2.Prime ∧
        z2 N ≤ (p2 : ℝ) ∧ (p2 : ℝ) < (N : ℝ) ^ ((1 - a) / 2)),
        (1 / (p2 : ℝ)) * (fun x : ℝ × ℝ => 1 / (1 - x.1 - x.2)) (a, Real.log p2 / Real.log N)
      ≤ (1 / Real.log N) * (Real.log (2.29 - 3.29 * a) / (1 - a) + δ) :=
        mul_le_mul_of_nonneg_left hmain (by positivity)
    _ = _ := by ring

example : (type_of% @leaf118TwoHB_inner) = (type_of% @huxH_inner_final) := rfl

/-- The exact statement of leaf118TwoHB_pair_sum with no sorry on its path. PROVED. -/
theorem huxH_pair_sum_final (δ : ℝ) (hδ : 0 < δ) :
    ∃ N0 : ℕ, ∀ N : ℕ, N0 ≤ N →
      ∑ e ∈ caiE118Two N, 1 / ((e : ℝ) * Real.log ((N : ℝ) / e)) ≤
        ((∫ a in (1 / 11 : ℝ)..(1 / 3.29), Real.log (2.29 - 3.29 * a) / (a * (1 - a))) + δ) /
          Real.log N := by
  obtain ⟨N1, h1⟩ := huxH_inner_final (δ / 4) (by positivity)
  obtain ⟨N2, h2⟩ := huxH_outer_final (δ / 2) (by positivity)
  obtain ⟨N3, h3⟩ := huxB_mertens_window
  refine ⟨max (max N1 N2) (max N3 1), fun N hN => ?_⟩
  have hN1 : N1 ≤ N := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hN
  have hN2 : N2 ≤ N := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hN
  have hN3 : N3 ≤ N := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hN
  have hNone : 1 ≤ N := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hN
  have hlogN : 0 ≤ Real.log N := Real.log_nonneg (by exact_mod_cast hNone)
  set J := ∫ a in (1 / 11 : ℝ)..(1 / 3.29), Real.log (2.29 - 3.29 * a) / (a * (1 - a))
  set P1 := (range (N + 1)).filter (fun p1 : ℕ => p1.Prime ∧ z1 N ≤ (p1 : ℝ) ∧ (p1 : ℝ) < z2 N)
  set G : ℕ → ℝ := fun p1 => Real.log (2.29 - 3.29 * (Real.log p1 / Real.log N)) /
    (1 - Real.log p1 / Real.log N)
  have hstep : ∀ p1 ∈ P1,
      ∑ p2 ∈ (range (N + 1)).filter (fun p2 : ℕ => p2.Prime ∧ z2 N ≤ (p2 : ℝ) ∧
          (p2 : ℝ) < ((N : ℝ) / p1) ^ (1 / 2 : ℝ)),
        1 / (((p1 * p2 : ℕ) : ℝ) * Real.log ((N : ℝ) / ((p1 * p2 : ℕ) : ℝ))) ≤
      (1 / (p1 : ℝ)) * G p1 / Real.log N + (δ / 4) * (1 / (p1 : ℝ)) / Real.log N := by
    intro p1 hp1
    obtain ⟨_, hpr, hz1, hz2⟩ := Finset.mem_filter.mp hp1
    have hp1pos : (0 : ℝ) < p1 := by exact_mod_cast hpr.pos
    have heq : ∀ p2 : ℕ, 1 / (((p1 * p2 : ℕ) : ℝ) * Real.log ((N : ℝ) / ((p1 * p2 : ℕ) : ℝ))) =
        (1 / (p1 : ℝ)) * (1 / ((p2 : ℝ) * Real.log ((N : ℝ) / ((p1 : ℝ) * p2)))) := by
      intro p2
      push_cast
      rw [one_div, one_div, one_div, mul_assoc, mul_inv]
    rw [Finset.sum_congr rfl (fun p2 _ => heq p2), ← Finset.mul_sum]
    have hin := h1 N hN1 p1 hpr hz1 hz2
    have := mul_le_mul_of_nonneg_left hin (one_div_nonneg.mpr hp1pos.le)
    calc _ ≤ _ := this
      _ = _ := by simp only [G]; ring
  have hm := h3 N hN3
  have ho := h2 N hN2
  calc ∑ e ∈ caiE118Two N, 1 / ((e : ℝ) * Real.log ((N : ℝ) / e))
      ≤ _ := huxB_sum_le_pairs N
    _ ≤ ∑ p1 ∈ P1, ((1 / (p1 : ℝ)) * G p1 / Real.log N +
          (δ / 4) * (1 / (p1 : ℝ)) / Real.log N) := Finset.sum_le_sum hstep
    _ = ((∑ p1 ∈ P1, (1 / (p1 : ℝ)) * G p1) +
          (δ / 4) * ∑ p1 ∈ P1, 1 / (p1 : ℝ)) / Real.log N := by
        rw [Finset.sum_add_distrib, ← Finset.sum_div, ← Finset.sum_div, ← Finset.mul_sum,
          add_div]
    _ ≤ (J + δ) / Real.log N := by
        apply div_le_div_of_nonneg_right _ hlogN
        have : (δ / 4) * ∑ p1 ∈ P1, 1 / (p1 : ℝ) ≤ (δ / 4) * 2 :=
          mul_le_mul_of_nonneg_left hm (by positivity)
        have ho' : ∑ p1 ∈ P1, (1 / (p1 : ℝ)) * G p1 ≤ J + δ / 2 := ho
        linarith

example : (type_of% @leaf118TwoHB_pair_sum) = (type_of% @huxH_pair_sum_final) := rfl

/-- The exact statement of leaf118TwoH_prime_sum of Split118SieveTwoHuxley.lean, Cai display 4.13,
with no sorry on its path. PROVED. -/
theorem huxH_prime_sum_final (δ : ℝ) (hδ : 0 < δ) :
    ∃ N0 : ℕ, ∀ N : ℕ, N0 ≤ N →
      ∑ e ∈ caiE118Two N, (N : ℝ) ^ (0.95 : ℝ) /
          ((e : ℝ) * Real.log (((N : ℝ) - (N : ℝ) ^ (0.95 : ℝ)) / e)) ≤
        ((∫ s in (2.29 : ℝ)..10, Real.log (2.29 - 3.29 / (s + 1)) / s) + δ) *
          ((N : ℝ) ^ (0.95 : ℝ) / Real.log N) := by
  set I := ∫ s in (2.29 : ℝ)..10, Real.log (2.29 - 3.29 / (s + 1)) / s with hIdef
  have hI : 0 ≤ I := huxB_integral_nonneg
  set η := δ / (2 * (I + δ)) with hηdef
  have hIδ : 0 < I + δ := by linarith
  have hη0 : 0 < η := by positivity
  have hη1 : η < 1 := by
    rw [hηdef, div_lt_one (by positivity)]; linarith
  have hkey : (I + δ / 2) = (I + δ) * (1 - η) := by
    rw [hηdef]; field_simp; ring
  obtain ⟨N1, h1⟩ := huxB_log_compare η hη0 hη1
  obtain ⟨N2, h2⟩ := huxH_pair_sum_final (δ / 2) (by positivity)
  refine ⟨max (max N1 N2) 1, fun N hN => ?_⟩
  have hN1 : N1 ≤ N := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hN
  have hN2 : N2 ≤ N := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hN
  have hNone : 1 ≤ N := le_trans (le_max_right _ _) hN
  have hlogN : 0 ≤ Real.log N := Real.log_nonneg (by exact_mod_cast hNone)
  have hNθ : 0 ≤ (N : ℝ) ^ (0.95 : ℝ) := Real.rpow_nonneg (Nat.cast_nonneg N) _
  have hepos : ∀ e ∈ caiE118Two N, (0 : ℝ) < e := fun e he => by
    have := h1 N hN1 e he
    by_contra hcon
    have he0 : (e : ℝ) = 0 := le_antisymm (not_lt.mp hcon) (Nat.cast_nonneg e)
    rw [he0, div_zero, Real.log_zero] at this
    exact lt_irrefl 0 this.1
  have hterm : ∀ e ∈ caiE118Two N, (N : ℝ) ^ (0.95 : ℝ) /
      ((e : ℝ) * Real.log (((N : ℝ) - (N : ℝ) ^ (0.95 : ℝ)) / e)) ≤
      (N : ℝ) ^ (0.95 : ℝ) / (1 - η) * (1 / ((e : ℝ) * Real.log ((N : ℝ) / e))) := by
    intro e he
    obtain ⟨hl, hc⟩ := h1 N hN1 e he
    have he := hepos e he
    have hd1 : 0 < (e : ℝ) * ((1 - η) * Real.log ((N : ℝ) / e)) := by
      have : 0 < 1 - η := by linarith
      positivity
    have hle : (e : ℝ) * ((1 - η) * Real.log ((N : ℝ) / e)) ≤
        (e : ℝ) * Real.log (((N : ℝ) - (N : ℝ) ^ (0.95 : ℝ)) / e) :=
      mul_le_mul_of_nonneg_left hc he.le
    calc (N : ℝ) ^ (0.95 : ℝ) / ((e : ℝ) * Real.log (((N : ℝ) - (N : ℝ) ^ (0.95 : ℝ)) / e))
        ≤ (N : ℝ) ^ (0.95 : ℝ) / ((e : ℝ) * ((1 - η) * Real.log ((N : ℝ) / e))) :=
          div_le_div_of_nonneg_left hNθ hd1 hle
      _ = (N : ℝ) ^ (0.95 : ℝ) / (1 - η) * (1 / ((e : ℝ) * Real.log ((N : ℝ) / e))) := by
          have : (1 - η) ≠ 0 := by linarith
          field_simp
  have hsum := h2 N hN2
  rw [huxB_subst, ← hIdef] at hsum
  have hfac : 0 ≤ (N : ℝ) ^ (0.95 : ℝ) / (1 - η) := div_nonneg hNθ (by linarith)
  calc ∑ e ∈ caiE118Two N, (N : ℝ) ^ (0.95 : ℝ) /
          ((e : ℝ) * Real.log (((N : ℝ) - (N : ℝ) ^ (0.95 : ℝ)) / e))
      ≤ ∑ e ∈ caiE118Two N,
          (N : ℝ) ^ (0.95 : ℝ) / (1 - η) * (1 / ((e : ℝ) * Real.log ((N : ℝ) / e))) :=
        Finset.sum_le_sum hterm
    _ = (N : ℝ) ^ (0.95 : ℝ) / (1 - η) *
          ∑ e ∈ caiE118Two N, 1 / ((e : ℝ) * Real.log ((N : ℝ) / e)) := by
        rw [Finset.mul_sum]
    _ ≤ (N : ℝ) ^ (0.95 : ℝ) / (1 - η) * ((I + δ / 2) / Real.log N) :=
        mul_le_mul_of_nonneg_left hsum hfac
    _ = (I + δ) * ((N : ℝ) ^ (0.95 : ℝ) / Real.log N) := by
        rw [hkey]
        have : (1 - η) ≠ 0 := by linarith
        rcases eq_or_lt_of_le hlogN with h0 | hpos
        · rw [← h0]; simp
        · field_simp

example : (type_of% @leaf118TwoH_prime_sum) = (type_of% @huxH_prime_sum_final) := rfl

/-- The exact statement of leaf118Two_huxley of Split118SieveTwo.lean, Cai display 4.13: the proof of
leaf118Two_huxley_split of Split118SieveTwoHuxley.lean with huxH_prime_sum_final in place of the
LEAF. PROVED. -/
theorem huxH_huxley_final (δ : ℝ) (hδ : 0 < δ) :
    ∃ N0 : ℕ, ∀ N : ℕ, N0 ≤ N →
      caiX118Two N 0.95 ≤
        ((∫ s in (2.29 : ℝ)..10, Real.log (2.29 - 3.29 / (s + 1)) / s) + δ) *
          ((N : ℝ) ^ (0.95 : ℝ) / Real.log N) := by
  obtain ⟨N1, h1⟩ := leaf118TwoH_endpoint
  obtain ⟨N2, h2⟩ := huxH_prime_sum_final δ hδ
  refine ⟨max N1 N2, fun N hN => ?_⟩
  refine le_trans ?_ (h2 N (le_of_max_le_right hN))
  unfold caiX118Two
  apply Finset.sum_le_sum
  intro e he
  obtain ⟨hep, h2e⟩ := h1 N (le_of_max_le_left hN) e he
  have heR : (0 : ℝ) < e := by exact_mod_cast hep
  have hNθ : 0 ≤ (N : ℝ) ^ (0.95 : ℝ) := Real.rpow_nonneg (Nat.cast_nonneg N) _
  have hab : ((N : ℝ) - (N : ℝ) ^ (0.95 : ℝ)) / e ≤ (N : ℝ) / e :=
    div_le_div_of_nonneg_right (by linarith) heR.le
  refine le_trans (li118_inc_le_H _ _ h2e hab) (le_of_eq ?_)
  have hl : 0 < Real.log (((N : ℝ) - (N : ℝ) ^ (0.95 : ℝ)) / e) := Real.log_pos (by linarith)
  field_simp
  ring

example : (type_of% @leaf118Two_huxley) = (type_of% @huxH_huxley_final) := rfl

end LeanLab.Cai2002

#print axioms LeanLab.Cai2002.huxF_riemann
#print axioms LeanLab.Cai2002.huxH_unif_final
#print axioms LeanLab.Cai2002.huxH_outer_final
#print axioms LeanLab.Cai2002.huxH_inner_final
#print axioms LeanLab.Cai2002.huxH_pair_sum_final
#print axioms LeanLab.Cai2002.huxH_prime_sum_final
#print axioms LeanLab.Cai2002.huxH_huxley_final
