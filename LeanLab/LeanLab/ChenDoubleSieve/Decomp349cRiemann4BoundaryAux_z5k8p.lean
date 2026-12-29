import LeanLab.ChenDoubleSieve.Decomp349PrimeRiemann2
import LeanLab.ChenDoubleSieve.Decomp349cRiemann4Aux_z5k8p

/-!
Auxiliary four variable prime Riemann boundary estimate for `Decomp349c`.
Transplanted from the boundary proof of `Decomp349cQuadRiemannSplit`
with no new definition; the closed and open region sets are written out inline
and all helper names carry the `_z5k8p` tag. AI wrote the Lean code.
Binary Goldbach is open.
-/
noncomputable section
open Real Finset Filter Set
open scoped Classical Topology
namespace LeanLab.ChenDoubleSieve.Task349
open PrimeRiemannCore

/-! ## Auxiliary bounds for the boundary leaf -/

/-- The prime reciprocal sum up to N is at most 1 plus log N. -/
private theorem qd_prime_recip_le_z5k8p (N : ℕ) :
    ∑ q ∈ (Finset.range (N + 1)).filter Nat.Prime, (1 : ℝ) / q ≤ 1 + log N := by
  have h1 : ∑ q ∈ (Finset.range (N + 1)).filter Nat.Prime, (1 : ℝ) / q ≤
      ∑ q ∈ Finset.range (N + 1), (1 : ℝ) / q :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      (fun _ _ _ => by positivity)
  have h2 : ∑ q ∈ Finset.range (N + 1), (1 : ℝ) / q = ((harmonic N : ℚ) : ℝ) := by
    rw [Finset.sum_range_succ', harmonic]
    push_cast
    simp [one_div]
  have h3 : ((harmonic N : ℚ) : ℝ) ≤ 1 + log N := harmonic_le_one_add_log N
  linarith

/-- N has at most log N over log 2 prime factors. -/
private theorem qd_card_primeFactors_le_z5k8p (N : ℕ) (hN : 1 ≤ N) :
    (N.primeFactors.card : ℝ) ≤ log N / log 2 := by
  have h2 : 2 ^ N.primeFactors.card ≤ ∏ p ∈ N.primeFactors, p :=
    Finset.pow_card_le_prod _ _ _ (fun p hp => (Nat.prime_of_mem_primeFactors hp).two_le)
  have hle : ∏ p ∈ N.primeFactors, p ≤ N :=
    Nat.le_of_dvd (by omega) (Nat.prod_primeFactors_dvd N)
  have hR : (2 : ℝ) ^ N.primeFactors.card ≤ N := by exact_mod_cast h2.trans hle
  have hl2 : 0 < log 2 := log_pos (by norm_num)
  rw [le_div_iff₀ hl2]
  have := Real.log_le_log (by positivity) hR
  rwa [Real.log_pow] at this

/-- For a positive real x, the naturals n with log n over L equal to x number at most
one. -/
private theorem qd_card_level_le_z5k8p (s : Finset ℕ) (L x : ℝ) (hL : 0 < L) :
    (s.filter (fun n : ℕ => 0 < n ∧ log (n : ℝ) / L = x)).card ≤ 1 := by
  rw [Finset.card_le_one]
  intro m hm n hn
  simp only [Finset.mem_filter] at hm hn
  have h : log (m : ℝ) = log (n : ℝ) := by
    have := hm.2.2.trans hn.2.2.symm
    field_simp at this
    linarith
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm.2.1
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn.2.1
  exact_mod_cast Real.log_injOn_pos hm0 hn0 h

/-- A level bound c at most log n over log N gives N to c at most n. -/
private theorem qd_rpow_le_of_level_z5k8p {N n : ℕ} (hN : 2 ≤ N) (hn : 0 < n) {c : ℝ}
    (h : c ≤ log (n : ℝ) / log N) : (N : ℝ) ^ c ≤ n := by
  have hL : 0 < log (N : ℝ) := log_pos (by exact_mod_cast (by omega : 1 < N))
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  rw [le_div_iff₀ hL] at h
  rw [Real.rpow_def_of_pos hN0]
  calc rexp (log N * c) ≤ rexp (log n) := Real.exp_le_exp.mpr (by linarith)
    _ = n := Real.exp_log hn0

/-- K log N to the fourth over N to the c tends to 0 for c positive. -/
private theorem qd_decay_tendsto_z5k8p {c : ℝ} (hc : 0 < c) (K : ℝ) :
    Tendsto (fun N : ℕ => K * (log (N : ℝ) ^ (4 : ℝ)) / (N : ℝ) ^ c) atTop (𝓝 0) := by
  have h := (isLittleO_log_rpow_rpow_atTop (4 : ℝ) hc).tendsto_div_nhds_zero
  have h' : Tendsto (fun x : ℝ => K * (log x ^ (4 : ℝ) / x ^ c)) atTop (𝓝 0) := by
    simpa using h.const_mul K
  have := h'.comp tendsto_natCast_atTop_atTop
  refine this.congr' (Eventually.of_forall fun N => ?_)
  simp only [Function.comp, mul_div_assoc]

/-- Primes of s that divide N or lie at one of two levels number at most the prime
factor count of N plus 2. -/
private theorem qd_card_bad_le_z5k8p (N : ℕ) (hN : 1 ≤ N) (s : Finset ℕ) (hs : ∀ n ∈ s, n.Prime)
    (L x y : ℝ) (hL : 0 < L) (R : ℕ → Prop) [DecidablePred R]
    (hR : ∀ n ∈ s, R n → (n ∣ N ∨ log (n : ℝ) / L = x ∨ log (n : ℝ) / L = y)) :
    ((s.filter R).card : ℝ) ≤ N.primeFactors.card + 2 := by
  have hsub : s.filter R ⊆
      (N.primeFactors ∪ s.filter (fun n : ℕ => 0 < n ∧ log (n : ℝ) / L = x)) ∪
        s.filter (fun n : ℕ => 0 < n ∧ log (n : ℝ) / L = y) := by
    intro n hn
    rw [Finset.mem_filter] at hn
    have hp := hs n hn.1
    rcases hR n hn.1 hn.2 with h | h | h
    · exact Finset.mem_union_left _ (Finset.mem_union_left _
        (Nat.mem_primeFactors.mpr ⟨hp, h, by omega⟩))
    · exact Finset.mem_union_left _ (Finset.mem_union_right _
        (Finset.mem_filter.mpr ⟨hn.1, hp.pos, h⟩))
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hn.1, hp.pos, h⟩)
  have h1 := qd_card_level_le_z5k8p s L x hL
  have h2 := qd_card_level_le_z5k8p s L y hL
  have hc := Finset.card_le_card hsub
  have hu1 := Finset.card_union_le
    (N.primeFactors ∪ s.filter (fun n : ℕ => 0 < n ∧ log (n : ℝ) / L = x))
    (s.filter (fun n : ℕ => 0 < n ∧ log (n : ℝ) / L = y))
  have hu2 := Finset.card_union_le N.primeFactors
    (s.filter (fun n : ℕ => 0 < n ∧ log (n : ℝ) / L = x))
  have : (s.filter R).card ≤ N.primeFactors.card + 2 := by omega
  exact_mod_cast this


/-! ## The nested region is compact, and the lower curves have positive minima -/

/-- The four variable nested region is compact. -/
private theorem qd_compact_region_z5k8p {a b : ℝ} {l2 h2 l3 h3 l4 h4 : ℝ → ℝ}
    (hl2 : Continuous l2) (hh2 : Continuous h2) (hl3 : Continuous l3) (hh3 : Continuous h3)
    (hl4 : Continuous l4) (hh4 : Continuous h4)
    (hL2 : ∀ t ∈ Icc a b, 0 ≤ l2 t) (hH2 : ∀ t ∈ Icc a b, h2 t ≤ 1)
    (hL3 : ∀ t1 ∈ Icc a b, ∀ t2 ∈ Icc (l2 t1) (h2 t1), 0 ≤ l3 t2)
    (hH3 : ∀ t1 ∈ Icc a b, ∀ t2 ∈ Icc (l2 t1) (h2 t1), h3 t2 ≤ 1)
    (hL4 : ∀ t1 ∈ Icc a b, ∀ t2 ∈ Icc (l2 t1) (h2 t1), ∀ t3 ∈ Icc (l3 t2) (h3 t2),
      0 ≤ l4 t3)
    (hH4 : ∀ t1 ∈ Icc a b, ∀ t2 ∈ Icc (l2 t1) (h2 t1), ∀ t3 ∈ Icc (l3 t2) (h3 t2),
      h4 t3 ≤ 1) :
    IsCompact {x : ℝ × ℝ × ℝ × ℝ | x.1 ∈ Icc a b ∧ x.2.1 ∈ Icc (l2 x.1) (h2 x.1) ∧
      x.2.2.1 ∈ Icc (l3 x.2.1) (h3 x.2.1) ∧ x.2.2.2 ∈ Icc (l4 x.2.2.1) (h4 x.2.2.1)} := by
  have hbox : IsCompact
      (Icc a b ×ˢ (Icc (0 : ℝ) 1 ×ˢ (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1))) :=
    isCompact_Icc.prod (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc))
  refine IsCompact.of_isClosed_subset hbox ?_ ?_
  · have hc1 : IsClosed {x : ℝ × ℝ × ℝ × ℝ | x.1 ∈ Icc a b} :=
      isClosed_Icc.preimage (by fun_prop)
    have hc2 : IsClosed {x : ℝ × ℝ × ℝ × ℝ | x.2.1 ∈ Icc (l2 x.1) (h2 x.1)} := by
      have e : {x : ℝ × ℝ × ℝ × ℝ | x.2.1 ∈ Icc (l2 x.1) (h2 x.1)} =
          {x : ℝ × ℝ × ℝ × ℝ | 0 ≤ x.2.1 - l2 x.1} ∩
            {x : ℝ × ℝ × ℝ × ℝ | 0 ≤ h2 x.1 - x.2.1} := by
        ext x
        simp only [Set.mem_setOf_eq, Set.mem_Icc, Set.mem_inter_iff]
        constructor
        · rintro ⟨h1', h2'⟩
          exact ⟨by linarith, by linarith⟩
        · rintro ⟨h1', h2'⟩
          exact ⟨by linarith, by linarith⟩
      rw [e]
      exact (IsClosed.preimage
        (by fun_prop : Continuous fun x : ℝ × ℝ × ℝ × ℝ => x.2.1 - l2 x.1) isClosed_Ici).inter
        (IsClosed.preimage
          (by fun_prop : Continuous fun x : ℝ × ℝ × ℝ × ℝ => h2 x.1 - x.2.1) isClosed_Ici)
    have hc3 : IsClosed {x : ℝ × ℝ × ℝ × ℝ | x.2.2.1 ∈ Icc (l3 x.2.1) (h3 x.2.1)} := by
      have e : {x : ℝ × ℝ × ℝ × ℝ | x.2.2.1 ∈ Icc (l3 x.2.1) (h3 x.2.1)} =
          {x : ℝ × ℝ × ℝ × ℝ | 0 ≤ x.2.2.1 - l3 x.2.1} ∩
            {x : ℝ × ℝ × ℝ × ℝ | 0 ≤ h3 x.2.1 - x.2.2.1} := by
        ext x
        simp only [Set.mem_setOf_eq, Set.mem_Icc, Set.mem_inter_iff]
        constructor
        · rintro ⟨h1', h2'⟩
          exact ⟨by linarith, by linarith⟩
        · rintro ⟨h1', h2'⟩
          exact ⟨by linarith, by linarith⟩
      rw [e]
      exact (IsClosed.preimage
        (by fun_prop : Continuous fun x : ℝ × ℝ × ℝ × ℝ => x.2.2.1 - l3 x.2.1) isClosed_Ici).inter
        (IsClosed.preimage
          (by fun_prop : Continuous fun x : ℝ × ℝ × ℝ × ℝ => h3 x.2.1 - x.2.2.1) isClosed_Ici)
    have hc4 : IsClosed {x : ℝ × ℝ × ℝ × ℝ | x.2.2.2 ∈ Icc (l4 x.2.2.1) (h4 x.2.2.1)} := by
      have e : {x : ℝ × ℝ × ℝ × ℝ | x.2.2.2 ∈ Icc (l4 x.2.2.1) (h4 x.2.2.1)} =
          {x : ℝ × ℝ × ℝ × ℝ | 0 ≤ x.2.2.2 - l4 x.2.2.1} ∩
            {x : ℝ × ℝ × ℝ × ℝ | 0 ≤ h4 x.2.2.1 - x.2.2.2} := by
        ext x
        simp only [Set.mem_setOf_eq, Set.mem_Icc, Set.mem_inter_iff]
        constructor
        · rintro ⟨h1', h2'⟩
          exact ⟨by linarith, by linarith⟩
        · rintro ⟨h1', h2'⟩
          exact ⟨by linarith, by linarith⟩
      rw [e]
      exact (IsClosed.preimage
        (by fun_prop : Continuous fun x : ℝ × ℝ × ℝ × ℝ => x.2.2.2 - l4 x.2.2.1) isClosed_Ici).inter
        (IsClosed.preimage
          (by fun_prop : Continuous fun x : ℝ × ℝ × ℝ × ℝ => h4 x.2.2.1 - x.2.2.2) isClosed_Ici)
    have hK : {x : ℝ × ℝ × ℝ × ℝ | x.1 ∈ Icc a b ∧ x.2.1 ∈ Icc (l2 x.1) (h2 x.1) ∧
        x.2.2.1 ∈ Icc (l3 x.2.1) (h3 x.2.1) ∧ x.2.2.2 ∈ Icc (l4 x.2.2.1) (h4 x.2.2.1)} =
        {x : ℝ × ℝ × ℝ × ℝ | x.1 ∈ Icc a b} ∩
          {x : ℝ × ℝ × ℝ × ℝ | x.2.1 ∈ Icc (l2 x.1) (h2 x.1)} ∩
          {x : ℝ × ℝ × ℝ × ℝ | x.2.2.1 ∈ Icc (l3 x.2.1) (h3 x.2.1)} ∩
          {x : ℝ × ℝ × ℝ × ℝ | x.2.2.2 ∈ Icc (l4 x.2.2.1) (h4 x.2.2.1)} := by
      ext x
      simp only [Set.mem_setOf_eq, Set.mem_inter_iff]
      tauto
    rw [hK]
    exact ((hc1.inter hc2).inter hc3).inter hc4
  · rintro ⟨u, v, w, z⟩ ⟨h1', h2', h3', h4'⟩
    have hv0 : l2 u ≤ v := h2'.1
    have hv1 : v ≤ h2 u := h2'.2
    have hw0 : l3 v ≤ w := h3'.1
    have hw1 : w ≤ h3 v := h3'.2
    have hz0 : l4 w ≤ z := h4'.1
    have hz1 : z ≤ h4 w := h4'.2
    refine Set.mem_prod.mpr ⟨h1', Set.mem_prod.mpr
      ⟨Set.mem_Icc.mpr ⟨?_, ?_⟩, Set.mem_prod.mpr
        ⟨Set.mem_Icc.mpr ⟨?_, ?_⟩, Set.mem_Icc.mpr ⟨?_, ?_⟩⟩⟩⟩
    · exact (hL2 u h1').trans hv0
    · exact hv1.trans (hH2 u h1')
    · exact (hL3 u h1' v ⟨hv0, hv1⟩).trans hw0
    · exact hw1.trans (hH3 u h1' v ⟨hv0, hv1⟩)
    · exact (hL4 u h1' v ⟨hv0, hv1⟩ w ⟨hw0, hw1⟩).trans hz0
    · exact hz1.trans (hH4 u h1' v ⟨hv0, hv1⟩ w ⟨hw0, hw1⟩)

/-- The lower curves have positive minima over the nested region: there are real
`m2 m3 m4`, each positive, with `m2 ≤ l2 t1`, `m3 ≤ l3 t2` and `m4 ≤ l4 t3` on the
region. -/
private theorem qd_minima_z5k8p {a b : ℝ} {l2 h2 l3 h3 l4 h4 : ℝ → ℝ}
    (ha : 0 < a) (hab : a ≤ b)
    (hl2 : Continuous l2) (hh2 : Continuous h2) (hl3 : Continuous l3) (hh3 : Continuous h3)
    (hl4 : Continuous l4) (hh4 : Continuous h4)
    (hr2 : ∀ t1 ∈ Icc a b, 0 < l2 t1 ∧ l2 t1 ≤ h2 t1 ∧ h2 t1 ≤ 1)
    (hr3 : ∀ t1 ∈ Icc a b, ∀ t2 ∈ Icc (l2 t1) (h2 t1),
      0 < l3 t2 ∧ l3 t2 ≤ h3 t2 ∧ h3 t2 ≤ 1)
    (hr4 : ∀ t1 ∈ Icc a b, ∀ t2 ∈ Icc (l2 t1) (h2 t1), ∀ t3 ∈ Icc (l3 t2) (h3 t2),
      0 < l4 t3 ∧ l4 t3 ≤ h4 t3 ∧ h4 t3 ≤ 1) :
    ∃ m2 m3 m4 : ℝ, 0 < m2 ∧ 0 < m3 ∧ 0 < m4 ∧
      (∀ t1 ∈ Icc a b, ∀ t2 ∈ Icc (l2 t1) (h2 t1), ∀ t3 ∈ Icc (l3 t2) (h3 t2),
        ∀ t4 ∈ Icc (l4 t3) (h4 t3), m2 ≤ l2 t1 ∧ m3 ≤ l3 t2 ∧ m4 ≤ l4 t3) := by
  have hKc := qd_compact_region_z5k8p hl2 hh2 hl3 hh3 hl4 hh4
    (fun t ht => (hr2 t ht).1.le) (fun t ht => (hr2 t ht).2.2)
    (fun t1 ht1 t2 ht2 => (hr3 t1 ht1 t2 ht2).1.le)
    (fun t1 ht1 t2 ht2 => (hr3 t1 ht1 t2 ht2).2.2)
    (fun t1 ht1 t2 ht2 t3 ht3 => (hr4 t1 ht1 t2 ht2 t3 ht3).1.le)
    (fun t1 ht1 t2 ht2 t3 ht3 => (hr4 t1 ht1 t2 ht2 t3 ht3).2.2)
  have hne : ({x : ℝ × ℝ × ℝ × ℝ | x.1 ∈ Icc a b ∧ x.2.1 ∈ Icc (l2 x.1) (h2 x.1) ∧
      x.2.2.1 ∈ Icc (l3 x.2.1) (h3 x.2.1) ∧
      x.2.2.2 ∈ Icc (l4 x.2.2.1) (h4 x.2.2.1)}).Nonempty := by
    refine ⟨(a, l2 a, l3 (l2 a), l4 (l3 (l2 a))), ?_⟩
    have h2a : l2 a ∈ Icc (l2 a) (h2 a) := ⟨le_refl _, (hr2 a ⟨le_refl a, hab⟩).2.1⟩
    have h3a : l3 (l2 a) ∈ Icc (l3 (l2 a)) (h3 (l2 a)) :=
      ⟨le_refl _, (hr3 a ⟨le_refl a, hab⟩ _ h2a).2.1⟩
    exact ⟨⟨le_refl a, hab⟩, h2a, h3a, ⟨le_refl _, (hr4 a ⟨le_refl a, hab⟩ _ h2a _ h3a).2.1⟩⟩
  obtain ⟨x2, hx2, hmin2⟩ := hKc.exists_isMinOn hne
    (by fun_prop : Continuous fun x : ℝ × ℝ × ℝ × ℝ => l2 x.1).continuousOn
  obtain ⟨x3, hx3, hmin3⟩ := hKc.exists_isMinOn hne
    (by fun_prop : Continuous fun x : ℝ × ℝ × ℝ × ℝ => l3 x.2.1).continuousOn
  obtain ⟨x4, hx4, hmin4⟩ := hKc.exists_isMinOn hne
    (by fun_prop : Continuous fun x : ℝ × ℝ × ℝ × ℝ => l4 x.2.2.1).continuousOn
  obtain ⟨h21, h22, h23, h24⟩ := hx2
  obtain ⟨h31, h32, h33, h34⟩ := hx3
  obtain ⟨h41, h42, h43, h44⟩ := hx4
  refine ⟨l2 x2.1, l3 x3.2.1, l4 x4.2.2.1,
    (hr2 x2.1 h21).1, (hr3 x3.1 h31 x3.2.1 h32).1, (hr4 x4.1 h41 x4.2.1 h42 x4.2.2.1 h43).1,
    ?_⟩
  intro t1 ht1 t2 ht2 t3 ht3 t4 ht4
  have hmem : (t1, t2, t3, t4) ∈ {x : ℝ × ℝ × ℝ × ℝ | x.1 ∈ Icc a b ∧
      x.2.1 ∈ Icc (l2 x.1) (h2 x.1) ∧ x.2.2.1 ∈ Icc (l3 x.2.1) (h3 x.2.1) ∧
      x.2.2.2 ∈ Icc (l4 x.2.2.1) (h4 x.2.2.1)} := ⟨ht1, ht2, ht3, ht4⟩
  exact ⟨hmin2 hmem, hmin3 hmem, hmin4 hmem⟩

/-! ## Membership forms and the inclusion of the closed region outside the open one -/

/-- Membership in the closed four variable region, in usable form. -/
private theorem qd_mem_closed_z5k8p {a b : ℝ} {l2 h2 l3 h3 l4 h4 : ℝ → ℝ} {N : ℕ}
    {q : ℕ × ℕ × ℕ × ℕ} :
    q ∈ ((Finset.range (N + 1) ×ˢ Finset.range (N + 1) ×ˢ Finset.range (N + 1) ×ˢ
      Finset.range (N + 1)).filter (fun q : ℕ × ℕ × ℕ × ℕ =>
      q.1.Prime ∧ q.2.1.Prime ∧ q.2.2.1.Prime ∧ q.2.2.2.Prime ∧
      log (q.1 : ℝ) / log N ∈ Icc a b ∧
      log (q.2.1 : ℝ) / log N ∈
        Icc (l2 (log (q.1 : ℝ) / log N)) (h2 (log (q.1 : ℝ) / log N)) ∧
      log (q.2.2.1 : ℝ) / log N ∈
        Icc (l3 (log (q.2.1 : ℝ) / log N)) (h3 (log (q.2.1 : ℝ) / log N)) ∧
      log (q.2.2.2 : ℝ) / log N ∈
        Icc (l4 (log (q.2.2.1 : ℝ) / log N)) (h4 (log (q.2.2.1 : ℝ) / log N)))) ↔
      ((q.1 ≤ N ∧ q.2.1 ≤ N ∧ q.2.2.1 ≤ N ∧ q.2.2.2 ≤ N) ∧
        (q.1.Prime ∧ q.2.1.Prime ∧ q.2.2.1.Prime ∧ q.2.2.2.Prime)) ∧
      (log (q.1 : ℝ) / log N ∈ Icc a b ∧
       log (q.2.1 : ℝ) / log N ∈
         Icc (l2 (log (q.1 : ℝ) / log N)) (h2 (log (q.1 : ℝ) / log N)) ∧
       log (q.2.2.1 : ℝ) / log N ∈
         Icc (l3 (log (q.2.1 : ℝ) / log N)) (h3 (log (q.2.1 : ℝ) / log N)) ∧
       log (q.2.2.2 : ℝ) / log N ∈
         Icc (l4 (log (q.2.2.1 : ℝ) / log N)) (h4 (log (q.2.2.1 : ℝ) / log N))) := by
  simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range,
    Nat.lt_succ_iff]
  tauto

/-- Membership in the open four variable region, in usable form. -/
private theorem qd_mem_open_z5k8p {a b : ℝ} {l2 h2 l3 h3 l4 h4 : ℝ → ℝ} {N : ℕ}
    {q : ℕ × ℕ × ℕ × ℕ} :
    q ∈ ((Finset.range N ×ˢ Finset.range N ×ˢ Finset.range N ×ˢ
      Finset.range N).filter (fun q : ℕ × ℕ × ℕ × ℕ =>
      q.1.Prime ∧ q.2.1.Prime ∧ q.2.2.1.Prime ∧ q.2.2.2.Prime ∧
      q.1.Coprime N ∧ q.2.1.Coprime N ∧ q.2.2.1.Coprime N ∧ q.2.2.2.Coprime N ∧
      log (q.1 : ℝ) / log N ∈ Ioo a b ∧
      log (q.2.1 : ℝ) / log N ∈
        Ioo (l2 (log (q.1 : ℝ) / log N)) (h2 (log (q.1 : ℝ) / log N)) ∧
      log (q.2.2.1 : ℝ) / log N ∈
        Ioo (l3 (log (q.2.1 : ℝ) / log N)) (h3 (log (q.2.1 : ℝ) / log N)) ∧
      log (q.2.2.2 : ℝ) / log N ∈
        Ioo (l4 (log (q.2.2.1 : ℝ) / log N)) (h4 (log (q.2.2.1 : ℝ) / log N)))) ↔
      ((q.1 < N ∧ q.2.1 < N ∧ q.2.2.1 < N ∧ q.2.2.2 < N) ∧
        (q.1.Prime ∧ q.2.1.Prime ∧ q.2.2.1.Prime ∧ q.2.2.2.Prime) ∧
        (q.1.Coprime N ∧ q.2.1.Coprime N ∧ q.2.2.1.Coprime N ∧ q.2.2.2.Coprime N)) ∧
      (log (q.1 : ℝ) / log N ∈ Ioo a b ∧
       log (q.2.1 : ℝ) / log N ∈
         Ioo (l2 (log (q.1 : ℝ) / log N)) (h2 (log (q.1 : ℝ) / log N)) ∧
       log (q.2.2.1 : ℝ) / log N ∈
         Ioo (l3 (log (q.2.1 : ℝ) / log N)) (h3 (log (q.2.1 : ℝ) / log N)) ∧
       log (q.2.2.2 : ℝ) / log N ∈
         Ioo (l4 (log (q.2.2.1 : ℝ) / log N)) (h4 (log (q.2.2.1 : ℝ) / log N))) := by
  simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range]
  tauto

/-- A quadruple of the closed region outside the open region has a prime dividing `N`
or a level on one of the closed endpoints of its interval. -/
private theorem qd_sdiff_subset_z5k8p {a b : ℝ} {l2 h2 l3 h3 l4 h4 : ℝ → ℝ} {N : ℕ}
    {q : ℕ × ℕ × ℕ × ℕ}
    (hq : q ∈ ((Finset.range (N + 1) ×ˢ Finset.range (N + 1) ×ˢ Finset.range (N + 1) ×ˢ
      Finset.range (N + 1)).filter (fun q : ℕ × ℕ × ℕ × ℕ =>
      q.1.Prime ∧ q.2.1.Prime ∧ q.2.2.1.Prime ∧ q.2.2.2.Prime ∧
      log (q.1 : ℝ) / log N ∈ Icc a b ∧
      log (q.2.1 : ℝ) / log N ∈
        Icc (l2 (log (q.1 : ℝ) / log N)) (h2 (log (q.1 : ℝ) / log N)) ∧
      log (q.2.2.1 : ℝ) / log N ∈
        Icc (l3 (log (q.2.1 : ℝ) / log N)) (h3 (log (q.2.1 : ℝ) / log N)) ∧
      log (q.2.2.2 : ℝ) / log N ∈
        Icc (l4 (log (q.2.2.1 : ℝ) / log N)) (h4 (log (q.2.2.1 : ℝ) / log N)))) \ ((Finset.range N ×ˢ Finset.range N ×ˢ Finset.range N ×ˢ
      Finset.range N).filter (fun q : ℕ × ℕ × ℕ × ℕ =>
      q.1.Prime ∧ q.2.1.Prime ∧ q.2.2.1.Prime ∧ q.2.2.2.Prime ∧
      q.1.Coprime N ∧ q.2.1.Coprime N ∧ q.2.2.1.Coprime N ∧ q.2.2.2.Coprime N ∧
      log (q.1 : ℝ) / log N ∈ Ioo a b ∧
      log (q.2.1 : ℝ) / log N ∈
        Ioo (l2 (log (q.1 : ℝ) / log N)) (h2 (log (q.1 : ℝ) / log N)) ∧
      log (q.2.2.1 : ℝ) / log N ∈
        Ioo (l3 (log (q.2.1 : ℝ) / log N)) (h3 (log (q.2.1 : ℝ) / log N)) ∧
      log (q.2.2.2 : ℝ) / log N ∈
        Ioo (l4 (log (q.2.2.1 : ℝ) / log N)) (h4 (log (q.2.2.1 : ℝ) / log N))))) :
    (q.1 ∣ N ∨ log (q.1 : ℝ) / log N = a ∨ log (q.1 : ℝ) / log N = b) ∨
    (q.2.1 ∣ N ∨ log (q.2.1 : ℝ) / log N = l2 (log (q.1 : ℝ) / log N) ∨
      log (q.2.1 : ℝ) / log N = h2 (log (q.1 : ℝ) / log N)) ∨
    (q.2.2.1 ∣ N ∨ log (q.2.2.1 : ℝ) / log N = l3 (log (q.2.1 : ℝ) / log N) ∨
      log (q.2.2.1 : ℝ) / log N = h3 (log (q.2.1 : ℝ) / log N)) ∨
    (q.2.2.2 ∣ N ∨ log (q.2.2.2 : ℝ) / log N = l4 (log (q.2.2.1 : ℝ) / log N) ∨
      log (q.2.2.2 : ℝ) / log N = h4 (log (q.2.2.1 : ℝ) / log N)) := by
  by_contra h
  have hb1 : ¬ (q.1 ∣ N ∨ log (q.1 : ℝ) / log N = a ∨ log (q.1 : ℝ) / log N = b) :=
    fun hh => h (Or.inl hh)
  have hb2 : ¬ (q.2.1 ∣ N ∨ log (q.2.1 : ℝ) / log N = l2 (log (q.1 : ℝ) / log N) ∨
      log (q.2.1 : ℝ) / log N = h2 (log (q.1 : ℝ) / log N)) :=
    fun hh => h (Or.inr (Or.inl hh))
  have hb3 : ¬ (q.2.2.1 ∣ N ∨ log (q.2.2.1 : ℝ) / log N = l3 (log (q.2.1 : ℝ) / log N) ∨
      log (q.2.2.1 : ℝ) / log N = h3 (log (q.2.1 : ℝ) / log N)) :=
    fun hh => h (Or.inr (Or.inr (Or.inl hh)))
  have hb4 : ¬ (q.2.2.2 ∣ N ∨ log (q.2.2.2 : ℝ) / log N = l4 (log (q.2.2.1 : ℝ) / log N) ∨
      log (q.2.2.2 : ℝ) / log N = h4 (log (q.2.2.1 : ℝ) / log N)) :=
    fun hh => h (Or.inr (Or.inr (Or.inr hh)))
  have hnd1 : ¬ (q.1 ∣ N) := fun hh => hb1 (Or.inl hh)
  have hne1a : log (q.1 : ℝ) / log N ≠ a := fun hh => hb1 (Or.inr (Or.inl hh))
  have hne1b : log (q.1 : ℝ) / log N ≠ b := fun hh => hb1 (Or.inr (Or.inr hh))
  have hnd2 : ¬ (q.2.1 ∣ N) := fun hh => hb2 (Or.inl hh)
  have hne2l : log (q.2.1 : ℝ) / log N ≠ l2 (log (q.1 : ℝ) / log N) :=
    fun hh => hb2 (Or.inr (Or.inl hh))
  have hne2h : log (q.2.1 : ℝ) / log N ≠ h2 (log (q.1 : ℝ) / log N) :=
    fun hh => hb2 (Or.inr (Or.inr hh))
  have hnd3 : ¬ (q.2.2.1 ∣ N) := fun hh => hb3 (Or.inl hh)
  have hne3l : log (q.2.2.1 : ℝ) / log N ≠ l3 (log (q.2.1 : ℝ) / log N) :=
    fun hh => hb3 (Or.inr (Or.inl hh))
  have hne3h : log (q.2.2.1 : ℝ) / log N ≠ h3 (log (q.2.1 : ℝ) / log N) :=
    fun hh => hb3 (Or.inr (Or.inr hh))
  have hnd4 : ¬ (q.2.2.2 ∣ N) := fun hh => hb4 (Or.inl hh)
  have hne4l : log (q.2.2.2 : ℝ) / log N ≠ l4 (log (q.2.2.1 : ℝ) / log N) :=
    fun hh => hb4 (Or.inr (Or.inl hh))
  have hne4h : log (q.2.2.2 : ℝ) / log N ≠ h4 (log (q.2.2.1 : ℝ) / log N) :=
    fun hh => hb4 (Or.inr (Or.inr hh))
  rw [Finset.mem_sdiff] at hq
  obtain ⟨hc, ho⟩ := hq
  rw [qd_mem_closed_z5k8p] at hc
  obtain ⟨⟨hle, hpr⟩, ht⟩ := hc
  apply ho
  rw [qd_mem_open_z5k8p]
  have c1 : q.1 < N := lt_of_le_of_ne hle.1 (fun h => hnd1 (h ▸ dvd_refl N))
  have c2 : q.2.1 < N := lt_of_le_of_ne hle.2.1 (fun h => hnd2 (h ▸ dvd_refl N))
  have c3 : q.2.2.1 < N := lt_of_le_of_ne hle.2.2.1 (fun h => hnd3 (h ▸ dvd_refl N))
  have c4 : q.2.2.2 < N := lt_of_le_of_ne hle.2.2.2 (fun h => hnd4 (h ▸ dvd_refl N))
  refine ⟨⟨⟨c1, c2, c3, c4⟩, hpr,
    ⟨(hpr.1).coprime_iff_not_dvd.mpr hnd1, (hpr.2.1).coprime_iff_not_dvd.mpr hnd2,
      (hpr.2.2.1).coprime_iff_not_dvd.mpr hnd3, (hpr.2.2.2).coprime_iff_not_dvd.mpr hnd4⟩⟩,
    ⟨⟨lt_of_le_of_ne ht.1.1 (Ne.symm hne1a), lt_of_le_of_ne ht.1.2 hne1b⟩,
      ⟨lt_of_le_of_ne ht.2.1.1 (Ne.symm hne2l), lt_of_le_of_ne ht.2.1.2 hne2h⟩,
      ⟨lt_of_le_of_ne ht.2.2.1.1 (Ne.symm hne3l), lt_of_le_of_ne ht.2.2.1.2 hne3h⟩,
      ⟨lt_of_le_of_ne ht.2.2.2.1 (Ne.symm hne4l), lt_of_le_of_ne ht.2.2.2.2 hne4h⟩⟩⟩

/-! ## Factorising the four variable sums -/

/-- A four variable sum over a box is an iterated sum. -/
private theorem qd_sum4_z5k8p (Q : Finset ℕ) (F : ℕ → ℕ → ℕ → ℕ → ℝ) :
    ∑ q ∈ Q ×ˢ Q ×ˢ Q ×ˢ Q, F q.1 q.2.1 q.2.2.1 q.2.2.2
      = ∑ p1 ∈ Q, ∑ p2 ∈ Q, ∑ p3 ∈ Q, ∑ p4 ∈ Q, F p1 p2 p3 p4 := by
  simp only [Finset.sum_product]

/-- A product of four one dimensional sums is the four variable sum of the product. -/
private theorem qd_fact4_z5k8p (s1 s2 s3 s4 : Finset ℕ) (f1 f2 f3 f4 : ℕ → ℝ) :
    (∑ a ∈ s1, f1 a) * (∑ b ∈ s2, f2 b) * (∑ c ∈ s3, f3 c) * (∑ d ∈ s4, f4 d)
      = ∑ a ∈ s1, ∑ b ∈ s2, ∑ c ∈ s3, ∑ d ∈ s4, f1 a * f2 b * f3 c * f4 d := by
  have h34 : (∑ c ∈ s3, f3 c) * (∑ d ∈ s4, f4 d)
      = ∑ c ∈ s3, ∑ d ∈ s4, f3 c * f4 d :=
    Finset.sum_mul_sum (s := s3) (t := s4) (f := f3) (g := f4)
  have h234 : (∑ b ∈ s2, f2 b) * (∑ c ∈ s3, f3 c) * (∑ d ∈ s4, f4 d)
      = ∑ b ∈ s2, ∑ c ∈ s3, ∑ d ∈ s4, f2 b * (f3 c * f4 d) := by
    rw [mul_assoc, h34, Finset.sum_mul_sum (s := s2) (t := s3) (f := f2)
      (g := fun c => ∑ d ∈ s4, f3 c * f4 d)]
    refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun c _ => ?_
    rw [Finset.mul_sum]
  calc (∑ a ∈ s1, f1 a) * (∑ b ∈ s2, f2 b) * (∑ c ∈ s3, f3 c) * (∑ d ∈ s4, f4 d)
      = (∑ a ∈ s1, f1 a) *
          ((∑ b ∈ s2, f2 b) * (∑ c ∈ s3, f3 c) * (∑ d ∈ s4, f4 d)) := by ring
    _ = (∑ a ∈ s1, f1 a) *
          (∑ b ∈ s2, ∑ c ∈ s3, ∑ d ∈ s4, f2 b * (f3 c * f4 d)) := by rw [h234]
    _ = ∑ a ∈ s1, ∑ b ∈ s2, ∑ c ∈ s3, ∑ d ∈ s4, f1 a * (f2 b * (f3 c * f4 d)) := by
        rw [Finset.sum_mul_sum (s := s1) (t := s2) (f := f1)
          (g := fun b => ∑ c ∈ s3, ∑ d ∈ s4, f2 b * (f3 c * f4 d))]
        refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun c _ => ?_
        rw [Finset.mul_sum]
    _ = ∑ a ∈ s1, ∑ b ∈ s2, ∑ c ∈ s3, ∑ d ∈ s4, f1 a * f2 b * f3 c * f4 d := by
        refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
          Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ => ?_
        ring

/-- A four variable sum with a pair on the first two coordinates factorises. -/
private theorem qd_fact12_z5k8p (s1 s2 s3 s4 : Finset ℕ) (X : ℕ → ℕ → ℝ) (g h : ℕ → ℝ) :
    (∑ a ∈ s1, ∑ b ∈ s2, X a b) * (∑ c ∈ s3, g c) * (∑ d ∈ s4, h d)
      = ∑ a ∈ s1, ∑ b ∈ s2, ∑ c ∈ s3, ∑ d ∈ s4, X a b * g c * h d := by
  have hgh : (∑ c ∈ s3, g c) * (∑ d ∈ s4, h d)
      = ∑ c ∈ s3, ∑ d ∈ s4, g c * h d :=
    Finset.sum_mul_sum (s := s3) (t := s4) (f := g) (g := h)
  calc (∑ a ∈ s1, ∑ b ∈ s2, X a b) * (∑ c ∈ s3, g c) * (∑ d ∈ s4, h d)
      = (∑ a ∈ s1, ∑ b ∈ s2, X a b) * ((∑ c ∈ s3, g c) * (∑ d ∈ s4, h d)) := by ring
    _ = (∑ a ∈ s1, ∑ b ∈ s2, X a b) * (∑ c ∈ s3, ∑ d ∈ s4, g c * h d) := by rw [hgh]
    _ = ∑ a ∈ s1, ∑ b ∈ s2, ∑ c ∈ s3, ∑ d ∈ s4, X a b * (g c * h d) := by
        rw [Finset.sum_mul (s := s1) (f := fun a => ∑ b ∈ s2, X a b)
          (a := ∑ c ∈ s3, ∑ d ∈ s4, g c * h d)]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.sum_mul (s := s2) (f := fun b => X a b)
          (a := ∑ c ∈ s3, ∑ d ∈ s4, g c * h d)]
        refine Finset.sum_congr rfl fun b _ => ?_
        simp only [Finset.mul_sum]
    _ = ∑ a ∈ s1, ∑ b ∈ s2, ∑ c ∈ s3, ∑ d ∈ s4, X a b * g c * h d := by
        refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
          Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ => ?_
        ring

/-- A four variable sum with a pair on the middle two coordinates factorises. -/
private theorem qd_fact23_z5k8p (s1 s2 s3 s4 : Finset ℕ) (w : ℕ → ℝ) (X : ℕ → ℕ → ℝ)
    (z : ℕ → ℝ) :
    (∑ a ∈ s1, w a) * (∑ b ∈ s2, ∑ c ∈ s3, X b c) * (∑ d ∈ s4, z d)
      = ∑ a ∈ s1, ∑ b ∈ s2, ∑ c ∈ s3, ∑ d ∈ s4, w a * X b c * z d := by
  have h : (∑ b ∈ s2, ∑ c ∈ s3, X b c) * (∑ d ∈ s4, z d)
      = ∑ b ∈ s2, ∑ c ∈ s3, ∑ d ∈ s4, X b c * z d := by
    rw [Finset.sum_mul (s := s2) (f := fun b => ∑ c ∈ s3, X b c) (a := ∑ d ∈ s4, z d)]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Finset.sum_mul (s := s3) (f := fun c => X b c) (a := ∑ d ∈ s4, z d)]
    simp only [Finset.mul_sum]
  calc (∑ a ∈ s1, w a) * (∑ b ∈ s2, ∑ c ∈ s3, X b c) * (∑ d ∈ s4, z d)
      = (∑ a ∈ s1, w a) * ((∑ b ∈ s2, ∑ c ∈ s3, X b c) * (∑ d ∈ s4, z d)) := by ring
    _ = (∑ a ∈ s1, w a) * (∑ b ∈ s2, ∑ c ∈ s3, ∑ d ∈ s4, X b c * z d) := by rw [h]
    _ = ∑ a ∈ s1, ∑ b ∈ s2, ∑ c ∈ s3, ∑ d ∈ s4, w a * (X b c * z d) := by
        rw [Finset.sum_mul_sum (s := s1) (t := s2) (f := w)
          (g := fun b => ∑ c ∈ s3, ∑ d ∈ s4, X b c * z d)]
        refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun c _ => ?_
        rw [Finset.mul_sum]
    _ = ∑ a ∈ s1, ∑ b ∈ s2, ∑ c ∈ s3, ∑ d ∈ s4, w a * X b c * z d := by
        refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
          Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ => ?_
        ring

/-- A four variable sum with a pair on the last two coordinates factorises. -/
private theorem qd_fact34_z5k8p (s1 s2 s3 s4 : Finset ℕ) (w z : ℕ → ℝ) (X : ℕ → ℕ → ℝ) :
    (∑ a ∈ s1, w a) * (∑ b ∈ s2, z b) * (∑ c ∈ s3, ∑ d ∈ s4, X c d)
      = ∑ a ∈ s1, ∑ b ∈ s2, ∑ c ∈ s3, ∑ d ∈ s4, w a * z b * X c d := by
  have h : (∑ a ∈ s1, w a) * (∑ b ∈ s2, z b) = ∑ a ∈ s1, ∑ b ∈ s2, w a * z b :=
    Finset.sum_mul_sum (s := s1) (t := s2) (f := w) (g := z)
  calc (∑ a ∈ s1, w a) * (∑ b ∈ s2, z b) * (∑ c ∈ s3, ∑ d ∈ s4, X c d)
      = (∑ a ∈ s1, ∑ b ∈ s2, w a * z b) * (∑ c ∈ s3, ∑ d ∈ s4, X c d) := by rw [h]
    _ = ∑ a ∈ s1, ∑ b ∈ s2, ∑ c ∈ s3, ∑ d ∈ s4, (w a * z b) * X c d := by
        rw [Finset.sum_mul (s := s1) (f := fun a => ∑ b ∈ s2, w a * z b)
          (a := ∑ c ∈ s3, ∑ d ∈ s4, X c d)]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.sum_mul (s := s2) (f := fun b => w a * z b)
          (a := ∑ c ∈ s3, ∑ d ∈ s4, X c d)]
        refine Finset.sum_congr rfl fun b _ => ?_
        simp only [Finset.mul_sum]
    _ = ∑ a ∈ s1, ∑ b ∈ s2, ∑ c ∈ s3, ∑ d ∈ s4, w a * z b * X c d := by
        refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
          Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ => ?_
        ring

/-! ## The four bad coordinate cases -/

/-- A sum of `M` over the bad primes is at most `M` times the bound on their count. -/
private theorem qd_bad_sum_z5k8p (Q : Finset ℕ) (bad : ℕ → Prop) [DecidablePred bad] (M Nc : ℝ)
    (hM : 0 ≤ M) (hNc : 0 < Nc) (B : ℝ) (hB : 0 ≤ B)
    (hcard : ((Q.filter bad).card : ℝ) ≤ B) :
    ∑ p ∈ Q, (if bad p then (1 : ℝ) else 0) * (M / Nc) ≤ M * B / Nc := by
  have e : ∑ p ∈ Q, (if bad p then (1 : ℝ) else 0) * (M / Nc)
      = ∑ p ∈ Q, (if bad p then (1 : ℝ) * (M / Nc) else 0) := by
    refine Finset.sum_congr rfl fun p _ => ?_
    by_cases h : bad p <;> simp [h]
  rw [e, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, one_mul]
  calc ((Q.filter bad).card : ℝ) * (M / Nc) ≤ B * (M / Nc) :=
      mul_le_mul_of_nonneg_right hcard (by positivity)
    _ = M * B / Nc := by ring

/-- A sum over a bad pair, with the second coordinate at most once per level, is at
most `K` times the level count times the prime reciprocal sum. -/
private theorem qd_pair_sum_z5k8p (Q : Finset ℕ) (bad : ℕ → ℕ → Prop) [DecidableRel bad]
    (K Nc B S : ℝ) (hK : 0 ≤ K) (hNc : 0 < Nc) (hB : 0 ≤ B)
    (hS : S = ∑ p ∈ Q, (1 : ℝ) / p)
    (hcard : ∀ p1 ∈ Q, ((Q.filter (fun p2 => bad p1 p2)).card : ℝ) ≤ B) :
    ∑ p ∈ Q, ∑ p' ∈ Q, (if bad p p' then (1 : ℝ) else 0) * (K * (1 / (p : ℝ)) / Nc)
      ≤ K * B / Nc * S := by
  have hstep : ∀ p ∈ Q, ∑ p' ∈ Q, (if bad p p' then (1 : ℝ) else 0) * (K * (1 / (p : ℝ)) / Nc)
      ≤ B * (K * (1 / (p : ℝ)) / Nc) := by
    intro p hp
    have e : ∑ p' ∈ Q, (if bad p p' then (1 : ℝ) else 0) * (K * (1 / (p : ℝ)) / Nc)
        = ∑ p' ∈ Q, (if bad p p' then (1 : ℝ) * (K * (1 / (p : ℝ)) / Nc) else 0) := by
      refine Finset.sum_congr rfl fun p' _ => ?_
      by_cases h : bad p p' <;> simp [h]
    rw [e, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, one_mul]
    exact mul_le_mul_of_nonneg_right (hcard p hp) (by positivity)
  have e2 : ∑ p ∈ Q, B * (K * (1 / (p : ℝ)) / Nc)
      = (B * K / Nc) * (∑ p ∈ Q, (1 : ℝ) / p) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    ring
  calc ∑ p ∈ Q, ∑ p' ∈ Q, (if bad p p' then (1 : ℝ) else 0) * (K * (1 / (p : ℝ)) / Nc)
      ≤ ∑ p ∈ Q, B * (K * (1 / (p : ℝ)) / Nc) := Finset.sum_le_sum hstep
    _ = (B * K / Nc) * S := by rw [e2, hS]
    _ = K * B / Nc * S := by ring


/-! ## The four case bounds -/

/-- The boundary mass with the bad coordinate first. -/
private theorem qd_case1_z5k8p (Q : Finset ℕ) (bad : ℕ → Prop) [DecidablePred bad]
    (M Nc B S : ℝ) (hM : 0 ≤ M) (hB : 0 ≤ B) (hNc : 0 < Nc)
    (hS : S = ∑ p ∈ Q, (1 : ℝ) / p) (hcard : ((Q.filter bad).card : ℝ) ≤ B) :
    ∑ q ∈ Q ×ˢ Q ×ˢ Q ×ˢ Q, (if bad q.1 then (1 : ℝ) else 0) * (M / Nc) *
        (1 / (q.2.1 : ℝ)) * (1 / (q.2.2.1 : ℝ)) * (1 / (q.2.2.2 : ℝ))
      ≤ M * B / Nc * S * S * S := by
  have h1 : ∑ p ∈ Q, (if bad p then (1 : ℝ) else 0) * (M / Nc) ≤ M * B / Nc :=
    qd_bad_sum_z5k8p Q bad M Nc hM hNc B hB hcard
  have hS0 : (0 : ℝ) ≤ ∑ p ∈ Q, (1 : ℝ) / p := Finset.sum_nonneg fun _ _ => by positivity
  rw [qd_sum4_z5k8p Q (fun a b c d => (if bad a then (1 : ℝ) else 0) * (M / Nc) *
    (1 / (b : ℝ)) * (1 / (c : ℝ)) * (1 / (d : ℝ)))]
  rw [← qd_fact4_z5k8p Q Q Q Q (fun p => (if bad p then (1 : ℝ) else 0) * (M / Nc))
    (fun p => (1 : ℝ) / p) (fun p => (1 : ℝ) / p) (fun p => (1 : ℝ) / p)]
  rw [hS]
  have h3 : (∑ p ∈ Q, (if bad p then (1 : ℝ) else 0) * (M / Nc)) * (∑ p ∈ Q, (1 : ℝ) / p)
      ≤ (M * B / Nc) * (∑ p ∈ Q, (1 : ℝ) / p) := mul_le_mul_of_nonneg_right h1 hS0
  have h4 : (∑ p ∈ Q, (if bad p then (1 : ℝ) else 0) * (M / Nc)) * (∑ p ∈ Q, (1 : ℝ) / p) *
        (∑ p ∈ Q, (1 : ℝ) / p)
      ≤ ((M * B / Nc) * (∑ p ∈ Q, (1 : ℝ) / p)) * (∑ p ∈ Q, (1 : ℝ) / p) :=
    mul_le_mul_of_nonneg_right h3 hS0
  calc (∑ p ∈ Q, (if bad p then (1 : ℝ) else 0) * (M / Nc)) * (∑ p ∈ Q, (1 : ℝ) / p) *
        (∑ p ∈ Q, (1 : ℝ) / p) * (∑ p ∈ Q, (1 : ℝ) / p)
      ≤ (((M * B / Nc) * (∑ p ∈ Q, (1 : ℝ) / p)) * (∑ p ∈ Q, (1 : ℝ) / p)) *
          (∑ p ∈ Q, (1 : ℝ) / p) := mul_le_mul_of_nonneg_right h4 hS0
    _ = M * B / Nc * (∑ p ∈ Q, (1 : ℝ) / p) * (∑ p ∈ Q, (1 : ℝ) / p) *
          (∑ p ∈ Q, (1 : ℝ) / p) := by ring

/-- The boundary mass with the bad coordinate second. -/
private theorem qd_case2_z5k8p (Q : Finset ℕ) (bad : ℕ → ℕ → Prop) [DecidableRel bad]
    (M Nc B S : ℝ) (hM : 0 ≤ M) (hB : 0 ≤ B) (hNc : 0 < Nc)
    (hS : S = ∑ p ∈ Q, (1 : ℝ) / p)
    (hcard : ∀ p1 ∈ Q, ((Q.filter (fun p2 => bad p1 p2)).card : ℝ) ≤ B) :
    ∑ q ∈ Q ×ˢ Q ×ˢ Q ×ˢ Q, (if bad q.1 q.2.1 then (1 : ℝ) else 0) *
        (M * (1 / (q.1 : ℝ)) / Nc) * (1 / (q.2.2.1 : ℝ)) * (1 / (q.2.2.2 : ℝ))
      ≤ M * B / Nc * S * S * S := by
  have h1 : ∑ p ∈ Q, ∑ p' ∈ Q, (if bad p p' then (1 : ℝ) else 0) * (M * (1 / (p : ℝ)) / Nc)
      ≤ M * B / Nc * S := qd_pair_sum_z5k8p Q bad M Nc B S hM hNc hB hS hcard
  rw [hS] at h1
  have hS0 : (0 : ℝ) ≤ ∑ p ∈ Q, (1 : ℝ) / p := Finset.sum_nonneg fun _ _ => by positivity
  rw [qd_sum4_z5k8p Q (fun a b c d => (if bad a b then (1 : ℝ) else 0) *
    (M * (1 / (a : ℝ)) / Nc) * (1 / (c : ℝ)) * (1 / (d : ℝ)))]
  rw [← qd_fact12_z5k8p Q Q Q Q (fun p1 p2 => (if bad p1 p2 then (1 : ℝ) else 0) *
    (M * (1 / (p1 : ℝ)) / Nc)) (fun p => (1 : ℝ) / p) (fun p => (1 : ℝ) / p)]
  rw [hS]
  have h3 : (∑ p ∈ Q, ∑ p' ∈ Q, (if bad p p' then (1 : ℝ) else 0) *
        (M * (1 / (p : ℝ)) / Nc)) * (∑ p ∈ Q, (1 : ℝ) / p)
      ≤ (M * B / Nc * (∑ p ∈ Q, (1 : ℝ) / p)) * (∑ p ∈ Q, (1 : ℝ) / p) :=
    mul_le_mul_of_nonneg_right h1 hS0
  calc (∑ p ∈ Q, ∑ p' ∈ Q, (if bad p p' then (1 : ℝ) else 0) *
        (M * (1 / (p : ℝ)) / Nc)) * (∑ p ∈ Q, (1 : ℝ) / p) * (∑ p ∈ Q, (1 : ℝ) / p)
      ≤ ((M * B / Nc * (∑ p ∈ Q, (1 : ℝ) / p)) * (∑ p ∈ Q, (1 : ℝ) / p)) *
          (∑ p ∈ Q, (1 : ℝ) / p) := mul_le_mul_of_nonneg_right h3 hS0
    _ = M * B / Nc * (∑ p ∈ Q, (1 : ℝ) / p) * (∑ p ∈ Q, (1 : ℝ) / p) *
          (∑ p ∈ Q, (1 : ℝ) / p) := by ring

/-- The boundary mass with the bad coordinate third. -/
private theorem qd_case3_z5k8p (Q : Finset ℕ) (bad : ℕ → ℕ → Prop) [DecidableRel bad]
    (M Nc B S : ℝ) (hM : 0 ≤ M) (hB : 0 ≤ B) (hNc : 0 < Nc)
    (hS : S = ∑ p ∈ Q, (1 : ℝ) / p)
    (hcard : ∀ p2 ∈ Q, ((Q.filter (fun p3 => bad p2 p3)).card : ℝ) ≤ B) :
    ∑ q ∈ Q ×ˢ Q ×ˢ Q ×ˢ Q, (if bad q.2.1 q.2.2.1 then (1 : ℝ) else 0) * (M / Nc) *
        (1 / (q.1 : ℝ)) * (1 / (q.2.1 : ℝ)) * (1 / (q.2.2.2 : ℝ))
      ≤ M * B / Nc * S * S * S := by
  have h1 : ∑ p ∈ Q, ∑ p' ∈ Q, (if bad p p' then (1 : ℝ) else 0) * (M * (1 / (p : ℝ)) / Nc)
      ≤ M * B / Nc * S := qd_pair_sum_z5k8p Q bad M Nc B S hM hNc hB hS hcard
  rw [hS] at h1
  have hS0 : (0 : ℝ) ≤ ∑ p ∈ Q, (1 : ℝ) / p := Finset.sum_nonneg fun _ _ => by positivity
  have e : ∑ q ∈ Q ×ˢ Q ×ˢ Q ×ˢ Q, (if bad q.2.1 q.2.2.1 then (1 : ℝ) else 0) * (M / Nc) *
        (1 / (q.1 : ℝ)) * (1 / (q.2.1 : ℝ)) * (1 / (q.2.2.2 : ℝ))
      = ∑ q ∈ Q ×ˢ Q ×ˢ Q ×ˢ Q, (1 / (q.1 : ℝ)) *
          ((if bad q.2.1 q.2.2.1 then (1 : ℝ) else 0) * (M * (1 / (q.2.1 : ℝ)) / Nc)) *
            (1 / (q.2.2.2 : ℝ)) :=
    Finset.sum_congr rfl fun q _ => by ring
  rw [e, qd_sum4_z5k8p Q (fun a b c d => (1 / (a : ℝ)) *
    ((if bad b c then (1 : ℝ) else 0) * (M * (1 / (b : ℝ)) / Nc)) * (1 / (d : ℝ)))]
  rw [← qd_fact23_z5k8p Q Q Q Q (fun p => (1 : ℝ) / p)
    (fun p2 p3 => (if bad p2 p3 then (1 : ℝ) else 0) * (M * (1 / (p2 : ℝ)) / Nc))
    (fun p => (1 : ℝ) / p)]
  rw [hS]
  have h3 : (∑ p ∈ Q, (1 : ℝ) / p) * (∑ p ∈ Q, ∑ p' ∈ Q, (if bad p p' then (1 : ℝ) else 0) *
        (M * (1 / (p : ℝ)) / Nc))
      ≤ (∑ p ∈ Q, (1 : ℝ) / p) * (M * B / Nc * (∑ p ∈ Q, (1 : ℝ) / p)) :=
    mul_le_mul_of_nonneg_left h1 hS0
  calc (∑ p ∈ Q, (1 : ℝ) / p) * (∑ p ∈ Q, ∑ p' ∈ Q, (if bad p p' then (1 : ℝ) else 0) *
        (M * (1 / (p : ℝ)) / Nc)) * (∑ p ∈ Q, (1 : ℝ) / p)
      ≤ ((∑ p ∈ Q, (1 : ℝ) / p) * (M * B / Nc * (∑ p ∈ Q, (1 : ℝ) / p))) *
          (∑ p ∈ Q, (1 : ℝ) / p) := mul_le_mul_of_nonneg_right h3 hS0
    _ = M * B / Nc * (∑ p ∈ Q, (1 : ℝ) / p) * (∑ p ∈ Q, (1 : ℝ) / p) *
          (∑ p ∈ Q, (1 : ℝ) / p) := by ring

/-- The boundary mass with the bad coordinate fourth. -/
private theorem qd_case4_z5k8p (Q : Finset ℕ) (bad : ℕ → ℕ → Prop) [DecidableRel bad]
    (M Nc B S : ℝ) (hM : 0 ≤ M) (hB : 0 ≤ B) (hNc : 0 < Nc)
    (hS : S = ∑ p ∈ Q, (1 : ℝ) / p)
    (hcard : ∀ p3 ∈ Q, ((Q.filter (fun p4 => bad p3 p4)).card : ℝ) ≤ B) :
    ∑ q ∈ Q ×ˢ Q ×ˢ Q ×ˢ Q, (if bad q.2.2.1 q.2.2.2 then (1 : ℝ) else 0) * (M / Nc) *
        (1 / (q.1 : ℝ)) * (1 / (q.2.1 : ℝ)) * (1 / (q.2.2.1 : ℝ))
      ≤ M * B / Nc * S * S * S := by
  have h1 : ∑ p ∈ Q, ∑ p' ∈ Q, (if bad p p' then (1 : ℝ) else 0) * (M * (1 / (p : ℝ)) / Nc)
      ≤ M * B / Nc * S := qd_pair_sum_z5k8p Q bad M Nc B S hM hNc hB hS hcard
  rw [hS] at h1
  have hS0 : (0 : ℝ) ≤ ∑ p ∈ Q, (1 : ℝ) / p := Finset.sum_nonneg fun _ _ => by positivity
  have e : ∑ q ∈ Q ×ˢ Q ×ˢ Q ×ˢ Q, (if bad q.2.2.1 q.2.2.2 then (1 : ℝ) else 0) * (M / Nc) *
        (1 / (q.1 : ℝ)) * (1 / (q.2.1 : ℝ)) * (1 / (q.2.2.1 : ℝ))
      = ∑ q ∈ Q ×ˢ Q ×ˢ Q ×ˢ Q, (1 / (q.1 : ℝ)) * (1 / (q.2.1 : ℝ)) *
          ((if bad q.2.2.1 q.2.2.2 then (1 : ℝ) else 0) * (M * (1 / (q.2.2.1 : ℝ)) / Nc)) :=
    Finset.sum_congr rfl fun q _ => by ring
  rw [e, qd_sum4_z5k8p Q (fun a b c d => (1 / (a : ℝ)) * (1 / (b : ℝ)) *
    ((if bad c d then (1 : ℝ) else 0) * (M * (1 / (c : ℝ)) / Nc)))]
  rw [← qd_fact34_z5k8p Q Q Q Q (fun p => (1 : ℝ) / p) (fun p => (1 : ℝ) / p)
    (fun p3 p4 => (if bad p3 p4 then (1 : ℝ) else 0) * (M * (1 / (p3 : ℝ)) / Nc))]
  rw [hS]
  have h3 : (∑ p ∈ Q, (1 : ℝ) / p) * (∑ p ∈ Q, (1 : ℝ) / p) *
        (∑ p ∈ Q, ∑ p' ∈ Q, (if bad p p' then (1 : ℝ) else 0) * (M * (1 / (p : ℝ)) / Nc))
      ≤ (∑ p ∈ Q, (1 : ℝ) / p) * (∑ p ∈ Q, (1 : ℝ) / p) *
          (M * B / Nc * (∑ p ∈ Q, (1 : ℝ) / p)) :=
    mul_le_mul_of_nonneg_left h1 (by positivity)
  calc (∑ p ∈ Q, (1 : ℝ) / p) * (∑ p ∈ Q, (1 : ℝ) / p) *
        (∑ p ∈ Q, ∑ p' ∈ Q, (if bad p p' then (1 : ℝ) else 0) * (M * (1 / (p : ℝ)) / Nc))
      ≤ (∑ p ∈ Q, (1 : ℝ) / p) * (∑ p ∈ Q, (1 : ℝ) / p) *
          (M * B / Nc * (∑ p ∈ Q, (1 : ℝ) / p)) := h3
    _ = M * B / Nc * (∑ p ∈ Q, (1 : ℝ) / p) * (∑ p ∈ Q, (1 : ℝ) / p) *
          (∑ p ∈ Q, (1 : ℝ) / p) := by ring


/-- Wu 2004 page 39 equation 10.5, the boundary mass of the four variable region at a
fixed `N`: quadruples in the closed region outside the open one carry mass at most
`4 M (log N) (log N)^3 / N^c`, with `M` the bound on `|g|`, `c` the smallest of `a` and
the minima of the lower curves. -/
private theorem qd_boundary_step_z5k8p {a b : ℝ} {l2 h2 l3 h3 l4 h4 : ℝ → ℝ}
    {g : ℝ × ℝ × ℝ × ℝ → ℝ} {M m2 m3 m4 c : ℝ}
    (hgM : ∀ x ∈ {x : ℝ × ℝ × ℝ × ℝ | x.1 ∈ Icc a b ∧
      x.2.1 ∈ Icc (l2 x.1) (h2 x.1) ∧ x.2.2.1 ∈ Icc (l3 x.2.1) (h3 x.2.1) ∧
      x.2.2.2 ∈ Icc (l4 x.2.2.1) (h4 x.2.2.1)}, |g x| ≤ M)
    (hM0 : 0 ≤ M) (hca : c ≤ a) (hcm2 : c ≤ m2) (hcm3 : c ≤ m3) (hcm4 : c ≤ m4)
    (hc0 : 0 < c)
    (hr2 : ∀ t1 ∈ Icc a b, 0 < l2 t1 ∧ l2 t1 ≤ h2 t1 ∧ h2 t1 ≤ 1)
    (hr3 : ∀ t1 ∈ Icc a b, ∀ t2 ∈ Icc (l2 t1) (h2 t1), 0 < l3 t2 ∧ l3 t2 ≤ h3 t2 ∧ h3 t2 ≤ 1)
    (hr4 : ∀ t1 ∈ Icc a b, ∀ t2 ∈ Icc (l2 t1) (h2 t1), ∀ t3 ∈ Icc (l3 t2) (h3 t2),
      0 < l4 t3 ∧ l4 t3 ≤ h4 t3 ∧ h4 t3 ≤ 1)
    (hmin : ∀ t1 ∈ Icc a b, ∀ t2 ∈ Icc (l2 t1) (h2 t1), ∀ t3 ∈ Icc (l3 t2) (h3 t2),
      ∀ t4 ∈ Icc (l4 t3) (h4 t3), m2 ≤ l2 t1 ∧ m3 ≤ l3 t2 ∧ m4 ≤ l4 t3)
    {N : ℕ} (hN : 3 ≤ N) :
    ∑ q ∈ ((Finset.range (N + 1) ×ˢ Finset.range (N + 1) ×ˢ Finset.range (N + 1) ×ˢ
      Finset.range (N + 1)).filter (fun q : ℕ × ℕ × ℕ × ℕ =>
      q.1.Prime ∧ q.2.1.Prime ∧ q.2.2.1.Prime ∧ q.2.2.2.Prime ∧
      log (q.1 : ℝ) / log N ∈ Icc a b ∧
      log (q.2.1 : ℝ) / log N ∈
        Icc (l2 (log (q.1 : ℝ) / log N)) (h2 (log (q.1 : ℝ) / log N)) ∧
      log (q.2.2.1 : ℝ) / log N ∈
        Icc (l3 (log (q.2.1 : ℝ) / log N)) (h3 (log (q.2.1 : ℝ) / log N)) ∧
      log (q.2.2.2 : ℝ) / log N ∈
        Icc (l4 (log (q.2.2.1 : ℝ) / log N)) (h4 (log (q.2.2.1 : ℝ) / log N)))) \ ((Finset.range N ×ˢ Finset.range N ×ˢ Finset.range N ×ˢ
      Finset.range N).filter (fun q : ℕ × ℕ × ℕ × ℕ =>
      q.1.Prime ∧ q.2.1.Prime ∧ q.2.2.1.Prime ∧ q.2.2.2.Prime ∧
      q.1.Coprime N ∧ q.2.1.Coprime N ∧ q.2.2.1.Coprime N ∧ q.2.2.2.Coprime N ∧
      log (q.1 : ℝ) / log N ∈ Ioo a b ∧
      log (q.2.1 : ℝ) / log N ∈
        Ioo (l2 (log (q.1 : ℝ) / log N)) (h2 (log (q.1 : ℝ) / log N)) ∧
      log (q.2.2.1 : ℝ) / log N ∈
        Ioo (l3 (log (q.2.1 : ℝ) / log N)) (h3 (log (q.2.1 : ℝ) / log N)) ∧
      log (q.2.2.2 : ℝ) / log N ∈
        Ioo (l4 (log (q.2.2.1 : ℝ) / log N)) (h4 (log (q.2.2.1 : ℝ) / log N)))),
        |g (log (q.1 : ℝ) / log N, log (q.2.1 : ℝ) / log N,
            log (q.2.2.1 : ℝ) / log N, log (q.2.2.2 : ℝ) / log N) / ((q.1 : ℝ) * q.2.1 * q.2.2.1 * q.2.2.2)|
      ≤ 4 * M * ((N.primeFactors.card : ℝ) + 2) * (1 + log N) ^ 3 / (N : ℝ) ^ c := by
  have hN2 : 2 ≤ N := by omega
  have hNr : (3 : ℝ) ≤ N := by exact_mod_cast hN
  have hN0 : (0 : ℝ) < N := by linarith
  have hL : 0 < log (N : ℝ) := log_pos (by linarith)
  have hNc : 0 < (N : ℝ) ^ c := Real.rpow_pos_of_pos hN0 c
  set Q : Finset ℕ := (Finset.range (N + 1)).filter Nat.Prime with hQdef
  set S : ℝ := ∑ p ∈ Q, (1 : ℝ) / p with hSdef
  have hSle : S ≤ 1 + log N := qd_prime_recip_le_z5k8p N
  have hcp0 : (0 : ℝ) ≤ (N.primeFactors.card : ℝ) + 2 := by positivity
  have hQp : ∀ n ∈ Q, n.Prime := fun n hn => (Finset.mem_filter.mp hn).2
  have hQle : ∀ n ∈ Q, n ≤ N := by
    intro n hn
    have h := (Finset.mem_filter.mp hn).1
    simp only [Finset.mem_range] at h
    omega
  -- the bad predicates, with the lower bound on the bad coordinate
  set bad1 : ℕ → Prop := fun p : ℕ =>
    (p ∣ N ∨ log (p : ℝ) / log N = a ∨ log (p : ℝ) / log N = b) ∧ (N : ℝ) ^ c ≤ (p : ℝ)
    with hbad1
  set bad2 : ℕ → ℕ → Prop := fun p1 p2 : ℕ =>
    (p2 ∣ N ∨ log (p2 : ℝ) / log N = l2 (log (p1 : ℝ) / log N) ∨
      log (p2 : ℝ) / log N = h2 (log (p1 : ℝ) / log N)) ∧ (N : ℝ) ^ c ≤ (p2 : ℝ)
    with hbad2
  set bad3 : ℕ → ℕ → Prop := fun p2 p3 : ℕ =>
    (p3 ∣ N ∨ log (p3 : ℝ) / log N = l3 (log (p2 : ℝ) / log N) ∨
      log (p3 : ℝ) / log N = h3 (log (p2 : ℝ) / log N)) ∧ (N : ℝ) ^ c ≤ (p3 : ℝ)
    with hbad3
  set bad4 : ℕ → ℕ → Prop := fun p3 p4 : ℕ =>
    (p4 ∣ N ∨ log (p4 : ℝ) / log N = l4 (log (p3 : ℝ) / log N) ∨
      log (p4 : ℝ) / log N = h4 (log (p3 : ℝ) / log N)) ∧ (N : ℝ) ^ c ≤ (p4 : ℝ)
    with hbad4
  -- lower bounds on the coordinates of a closed region quadruple
  have hlb : ∀ q ∈ ((Finset.range (N + 1) ×ˢ Finset.range (N + 1) ×ˢ Finset.range (N + 1) ×ˢ
      Finset.range (N + 1)).filter (fun q : ℕ × ℕ × ℕ × ℕ =>
      q.1.Prime ∧ q.2.1.Prime ∧ q.2.2.1.Prime ∧ q.2.2.2.Prime ∧
      log (q.1 : ℝ) / log N ∈ Icc a b ∧
      log (q.2.1 : ℝ) / log N ∈
        Icc (l2 (log (q.1 : ℝ) / log N)) (h2 (log (q.1 : ℝ) / log N)) ∧
      log (q.2.2.1 : ℝ) / log N ∈
        Icc (l3 (log (q.2.1 : ℝ) / log N)) (h3 (log (q.2.1 : ℝ) / log N)) ∧
      log (q.2.2.2 : ℝ) / log N ∈
        Icc (l4 (log (q.2.2.1 : ℝ) / log N)) (h4 (log (q.2.2.1 : ℝ) / log N)))),
      (N : ℝ) ^ c ≤ (q.1 : ℝ) ∧ (N : ℝ) ^ c ≤ (q.2.1 : ℝ) ∧
        (N : ℝ) ^ c ≤ (q.2.2.1 : ℝ) ∧ (N : ℝ) ^ c ≤ (q.2.2.2 : ℝ) := by
    intro q hq
    rw [qd_mem_closed_z5k8p] at hq
    obtain ⟨⟨hle, hpr⟩, ht⟩ := hq
    have hb := hmin (log (q.1 : ℝ) / log N) ht.1 (log (q.2.1 : ℝ) / log N) ht.2.1
      (log (q.2.2.1 : ℝ) / log N) ht.2.2.1 (log (q.2.2.2 : ℝ) / log N) ht.2.2.2
    exact ⟨qd_rpow_le_of_level_z5k8p hN2 (hpr.1).pos (hca.trans ht.1.1),
      qd_rpow_le_of_level_z5k8p hN2 (hpr.2.1).pos (hcm2.trans (hb.1.trans ht.2.1.1)),
      qd_rpow_le_of_level_z5k8p hN2 (hpr.2.2.1).pos (hcm3.trans (hb.2.1.trans ht.2.2.1.1)),
      qd_rpow_le_of_level_z5k8p hN2 (hpr.2.2.2).pos (hcm4.trans (hb.2.2.trans ht.2.2.2.1))⟩
  -- membership of everything in the prime box
  have hsubQ : ((Finset.range (N + 1) ×ˢ Finset.range (N + 1) ×ˢ Finset.range (N + 1) ×ˢ
      Finset.range (N + 1)).filter (fun q : ℕ × ℕ × ℕ × ℕ =>
      q.1.Prime ∧ q.2.1.Prime ∧ q.2.2.1.Prime ∧ q.2.2.2.Prime ∧
      log (q.1 : ℝ) / log N ∈ Icc a b ∧
      log (q.2.1 : ℝ) / log N ∈
        Icc (l2 (log (q.1 : ℝ) / log N)) (h2 (log (q.1 : ℝ) / log N)) ∧
      log (q.2.2.1 : ℝ) / log N ∈
        Icc (l3 (log (q.2.1 : ℝ) / log N)) (h3 (log (q.2.1 : ℝ) / log N)) ∧
      log (q.2.2.2 : ℝ) / log N ∈
        Icc (l4 (log (q.2.2.1 : ℝ) / log N)) (h4 (log (q.2.2.1 : ℝ) / log N)))) \ ((Finset.range N ×ˢ Finset.range N ×ˢ Finset.range N ×ˢ
      Finset.range N).filter (fun q : ℕ × ℕ × ℕ × ℕ =>
      q.1.Prime ∧ q.2.1.Prime ∧ q.2.2.1.Prime ∧ q.2.2.2.Prime ∧
      q.1.Coprime N ∧ q.2.1.Coprime N ∧ q.2.2.1.Coprime N ∧ q.2.2.2.Coprime N ∧
      log (q.1 : ℝ) / log N ∈ Ioo a b ∧
      log (q.2.1 : ℝ) / log N ∈
        Ioo (l2 (log (q.1 : ℝ) / log N)) (h2 (log (q.1 : ℝ) / log N)) ∧
      log (q.2.2.1 : ℝ) / log N ∈
        Ioo (l3 (log (q.2.1 : ℝ) / log N)) (h3 (log (q.2.1 : ℝ) / log N)) ∧
      log (q.2.2.2 : ℝ) / log N ∈
        Ioo (l4 (log (q.2.2.1 : ℝ) / log N)) (h4 (log (q.2.2.1 : ℝ) / log N)))) ⊆
      Q ×ˢ Q ×ˢ Q ×ˢ Q := by
    intro q hq
    have hqc := (Finset.mem_sdiff.mp hq).1
    rw [qd_mem_closed_z5k8p] at hqc
    obtain ⟨⟨hle, hpr⟩, -⟩ := hqc
    refine Finset.mem_product.mpr ⟨?_, Finset.mem_product.mpr ⟨?_, Finset.mem_product.mpr
      ⟨?_, ?_⟩⟩⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hpr.1⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hpr.2.1⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hpr.2.2.1⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hpr.2.2.2⟩
  -- the pointwise bound by the weight M over the product
  have hpt : ∀ q ∈ ((Finset.range (N + 1) ×ˢ Finset.range (N + 1) ×ˢ Finset.range (N + 1) ×ˢ
      Finset.range (N + 1)).filter (fun q : ℕ × ℕ × ℕ × ℕ =>
      q.1.Prime ∧ q.2.1.Prime ∧ q.2.2.1.Prime ∧ q.2.2.2.Prime ∧
      log (q.1 : ℝ) / log N ∈ Icc a b ∧
      log (q.2.1 : ℝ) / log N ∈
        Icc (l2 (log (q.1 : ℝ) / log N)) (h2 (log (q.1 : ℝ) / log N)) ∧
      log (q.2.2.1 : ℝ) / log N ∈
        Icc (l3 (log (q.2.1 : ℝ) / log N)) (h3 (log (q.2.1 : ℝ) / log N)) ∧
      log (q.2.2.2 : ℝ) / log N ∈
        Icc (l4 (log (q.2.2.1 : ℝ) / log N)) (h4 (log (q.2.2.1 : ℝ) / log N)))) \ ((Finset.range N ×ˢ Finset.range N ×ˢ Finset.range N ×ˢ
      Finset.range N).filter (fun q : ℕ × ℕ × ℕ × ℕ =>
      q.1.Prime ∧ q.2.1.Prime ∧ q.2.2.1.Prime ∧ q.2.2.2.Prime ∧
      q.1.Coprime N ∧ q.2.1.Coprime N ∧ q.2.2.1.Coprime N ∧ q.2.2.2.Coprime N ∧
      log (q.1 : ℝ) / log N ∈ Ioo a b ∧
      log (q.2.1 : ℝ) / log N ∈
        Ioo (l2 (log (q.1 : ℝ) / log N)) (h2 (log (q.1 : ℝ) / log N)) ∧
      log (q.2.2.1 : ℝ) / log N ∈
        Ioo (l3 (log (q.2.1 : ℝ) / log N)) (h3 (log (q.2.1 : ℝ) / log N)) ∧
      log (q.2.2.2 : ℝ) / log N ∈
        Ioo (l4 (log (q.2.2.1 : ℝ) / log N)) (h4 (log (q.2.2.1 : ℝ) / log N)))),
      |g (log (q.1 : ℝ) / log N, log (q.2.1 : ℝ) / log N,
          log (q.2.2.1 : ℝ) / log N, log (q.2.2.2 : ℝ) / log N) / ((q.1 : ℝ) * q.2.1 * q.2.2.1 * q.2.2.2)|
        ≤ M * (1 / (q.1 : ℝ)) * (1 / (q.2.1 : ℝ)) * (1 / (q.2.2.1 : ℝ)) *
          (1 / (q.2.2.2 : ℝ)) := by
    intro q hq
    have hqc := (Finset.mem_sdiff.mp hq).1
    rw [qd_mem_closed_z5k8p] at hqc
    obtain ⟨⟨hle, hpr⟩, ht⟩ := hqc
    have hmem : (log (q.1 : ℝ) / log N, log (q.2.1 : ℝ) / log N,
        log (q.2.2.1 : ℝ) / log N, log (q.2.2.2 : ℝ) / log N) ∈
        {x : ℝ × ℝ × ℝ × ℝ | x.1 ∈ Icc a b ∧ x.2.1 ∈ Icc (l2 x.1) (h2 x.1) ∧
          x.2.2.1 ∈ Icc (l3 x.2.1) (h3 x.2.1) ∧
          x.2.2.2 ∈ Icc (l4 x.2.2.1) (h4 x.2.2.1)} := ⟨ht.1, ht.2.1, ht.2.2.1, ht.2.2.2⟩
    have hMq := hgM _ hmem
    have hp1 : (0 : ℝ) < q.1 := by exact_mod_cast (hpr.1).pos
    have hp2 : (0 : ℝ) < q.2.1 := by exact_mod_cast (hpr.2.1).pos
    have hp3 : (0 : ℝ) < q.2.2.1 := by exact_mod_cast (hpr.2.2.1).pos
    have hp4 : (0 : ℝ) < q.2.2.2 := by exact_mod_cast (hpr.2.2.2).pos
    have hqpos : (0 : ℝ) < ((q.1 : ℝ) * q.2.1 * q.2.2.1 * q.2.2.2) := by
      positivity
    rw [abs_div, abs_of_pos hqpos]
    refine (div_le_div_of_nonneg_right hMq hqpos.le).trans_eq ?_
    
    field_simp
  -- the cover: every closed quadruple outside the open one is bad somewhere
  have hcover : ∀ q ∈ ((Finset.range (N + 1) ×ˢ Finset.range (N + 1) ×ˢ Finset.range (N + 1) ×ˢ
      Finset.range (N + 1)).filter (fun q : ℕ × ℕ × ℕ × ℕ =>
      q.1.Prime ∧ q.2.1.Prime ∧ q.2.2.1.Prime ∧ q.2.2.2.Prime ∧
      log (q.1 : ℝ) / log N ∈ Icc a b ∧
      log (q.2.1 : ℝ) / log N ∈
        Icc (l2 (log (q.1 : ℝ) / log N)) (h2 (log (q.1 : ℝ) / log N)) ∧
      log (q.2.2.1 : ℝ) / log N ∈
        Icc (l3 (log (q.2.1 : ℝ) / log N)) (h3 (log (q.2.1 : ℝ) / log N)) ∧
      log (q.2.2.2 : ℝ) / log N ∈
        Icc (l4 (log (q.2.2.1 : ℝ) / log N)) (h4 (log (q.2.2.1 : ℝ) / log N)))) \ ((Finset.range N ×ˢ Finset.range N ×ˢ Finset.range N ×ˢ
      Finset.range N).filter (fun q : ℕ × ℕ × ℕ × ℕ =>
      q.1.Prime ∧ q.2.1.Prime ∧ q.2.2.1.Prime ∧ q.2.2.2.Prime ∧
      q.1.Coprime N ∧ q.2.1.Coprime N ∧ q.2.2.1.Coprime N ∧ q.2.2.2.Coprime N ∧
      log (q.1 : ℝ) / log N ∈ Ioo a b ∧
      log (q.2.1 : ℝ) / log N ∈
        Ioo (l2 (log (q.1 : ℝ) / log N)) (h2 (log (q.1 : ℝ) / log N)) ∧
      log (q.2.2.1 : ℝ) / log N ∈
        Ioo (l3 (log (q.2.1 : ℝ) / log N)) (h3 (log (q.2.1 : ℝ) / log N)) ∧
      log (q.2.2.2 : ℝ) / log N ∈
        Ioo (l4 (log (q.2.2.1 : ℝ) / log N)) (h4 (log (q.2.2.1 : ℝ) / log N)))),
      1 ≤ (if bad1 q.1 then (1 : ℝ) else 0) + (if bad2 q.1 q.2.1 then (1 : ℝ) else 0) +
        (if bad3 q.2.1 q.2.2.1 then (1 : ℝ) else 0) +
          (if bad4 q.2.2.1 q.2.2.2 then (1 : ℝ) else 0) := by
    intro q hq
    have hlbq := hlb q (Finset.mem_sdiff.mp hq).1
    rcases qd_sdiff_subset_z5k8p hq with h | h | h | h
    · have hb : bad1 q.1 := ⟨h, hlbq.1⟩
      simp only [hb, if_true]
      split_ifs <;> norm_num
    · have hb : bad2 q.1 q.2.1 := ⟨h, hlbq.2.1⟩
      simp only [hb, if_true]
      split_ifs <;> norm_num
    · have hb : bad3 q.2.1 q.2.2.1 := ⟨h, hlbq.2.2.1⟩
      simp only [hb, if_true]
      split_ifs <;> norm_num
    · have hb : bad4 q.2.2.1 q.2.2.2 := ⟨h, hlbq.2.2.2⟩
      simp only [hb, if_true]
      split_ifs <;> norm_num
  -- cardinality bounds for the bad levels
  have hcard1 : ((Q.filter bad1).card : ℝ) ≤ (N.primeFactors.card : ℝ) + 2 :=
    qd_card_bad_le_z5k8p N (by omega) Q hQp (log N) a b hL bad1 (fun n _ h => h.1)
  have hcard2 : ∀ p1 ∈ Q, ((Q.filter (fun p2 => bad2 p1 p2)).card : ℝ) ≤
      (N.primeFactors.card : ℝ) + 2 := by
    intro p1 _
    exact qd_card_bad_le_z5k8p N (by omega) Q hQp (log N) (l2 (log (p1 : ℝ) / log N))
      (h2 (log (p1 : ℝ) / log N)) hL (fun p2 => bad2 p1 p2) (fun n _ h => h.1)
  have hcard3 : ∀ p2 ∈ Q, ((Q.filter (fun p3 => bad3 p2 p3)).card : ℝ) ≤
      (N.primeFactors.card : ℝ) + 2 := by
    intro p2 _
    exact qd_card_bad_le_z5k8p N (by omega) Q hQp (log N) (l3 (log (p2 : ℝ) / log N))
      (h3 (log (p2 : ℝ) / log N)) hL (fun p3 => bad3 p2 p3) (fun n _ h => h.1)
  have hcard4 : ∀ p3 ∈ Q, ((Q.filter (fun p4 => bad4 p3 p4)).card : ℝ) ≤
      (N.primeFactors.card : ℝ) + 2 := by
    intro p3 _
    exact qd_card_bad_le_z5k8p N (by omega) Q hQp (log N) (l4 (log (p3 : ℝ) / log N))
      (h4 (log (p3 : ℝ) / log N)) hL (fun p4 => bad4 p3 p4) (fun n _ h => h.1)
  -- the four case bounds
  have hc1 := qd_case1_z5k8p Q bad1 M ((N : ℝ) ^ c) ((N.primeFactors.card : ℝ) + 2) S hM0 hcp0 hNc
    hSdef hcard1
  have hc2 := qd_case2_z5k8p Q bad2 M ((N : ℝ) ^ c) ((N.primeFactors.card : ℝ) + 2) S hM0 hcp0 hNc
    hSdef hcard2
  have hc3 := qd_case3_z5k8p Q bad3 M ((N : ℝ) ^ c) ((N.primeFactors.card : ℝ) + 2) S hM0 hcp0 hNc
    hSdef hcard3
  have hc4 := qd_case4_z5k8p Q bad4 M ((N : ℝ) ^ c) ((N.primeFactors.card : ℝ) + 2) S hM0 hcp0 hNc
    hSdef hcard4
  -- assemble
  have hfilter : (Q ×ˢ Q ×ˢ Q ×ˢ Q).filter
      (fun q => q ∈ ((Finset.range (N + 1) ×ˢ Finset.range (N + 1) ×ˢ Finset.range (N + 1) ×ˢ
      Finset.range (N + 1)).filter (fun q : ℕ × ℕ × ℕ × ℕ =>
      q.1.Prime ∧ q.2.1.Prime ∧ q.2.2.1.Prime ∧ q.2.2.2.Prime ∧
      log (q.1 : ℝ) / log N ∈ Icc a b ∧
      log (q.2.1 : ℝ) / log N ∈
        Icc (l2 (log (q.1 : ℝ) / log N)) (h2 (log (q.1 : ℝ) / log N)) ∧
      log (q.2.2.1 : ℝ) / log N ∈
        Icc (l3 (log (q.2.1 : ℝ) / log N)) (h3 (log (q.2.1 : ℝ) / log N)) ∧
      log (q.2.2.2 : ℝ) / log N ∈
        Icc (l4 (log (q.2.2.1 : ℝ) / log N)) (h4 (log (q.2.2.1 : ℝ) / log N)))) \ ((Finset.range N ×ˢ Finset.range N ×ˢ Finset.range N ×ˢ
      Finset.range N).filter (fun q : ℕ × ℕ × ℕ × ℕ =>
      q.1.Prime ∧ q.2.1.Prime ∧ q.2.2.1.Prime ∧ q.2.2.2.Prime ∧
      q.1.Coprime N ∧ q.2.1.Coprime N ∧ q.2.2.1.Coprime N ∧ q.2.2.2.Coprime N ∧
      log (q.1 : ℝ) / log N ∈ Ioo a b ∧
      log (q.2.1 : ℝ) / log N ∈
        Ioo (l2 (log (q.1 : ℝ) / log N)) (h2 (log (q.1 : ℝ) / log N)) ∧
      log (q.2.2.1 : ℝ) / log N ∈
        Ioo (l3 (log (q.2.1 : ℝ) / log N)) (h3 (log (q.2.1 : ℝ) / log N)) ∧
      log (q.2.2.2 : ℝ) / log N ∈
        Ioo (l4 (log (q.2.2.1 : ℝ) / log N)) (h4 (log (q.2.2.1 : ℝ) / log N))))) =
      ((Finset.range (N + 1) ×ˢ Finset.range (N + 1) ×ˢ Finset.range (N + 1) ×ˢ
      Finset.range (N + 1)).filter (fun q : ℕ × ℕ × ℕ × ℕ =>
      q.1.Prime ∧ q.2.1.Prime ∧ q.2.2.1.Prime ∧ q.2.2.2.Prime ∧
      log (q.1 : ℝ) / log N ∈ Icc a b ∧
      log (q.2.1 : ℝ) / log N ∈
        Icc (l2 (log (q.1 : ℝ) / log N)) (h2 (log (q.1 : ℝ) / log N)) ∧
      log (q.2.2.1 : ℝ) / log N ∈
        Icc (l3 (log (q.2.1 : ℝ) / log N)) (h3 (log (q.2.1 : ℝ) / log N)) ∧
      log (q.2.2.2 : ℝ) / log N ∈
        Icc (l4 (log (q.2.2.1 : ℝ) / log N)) (h4 (log (q.2.2.1 : ℝ) / log N)))) \ ((Finset.range N ×ˢ Finset.range N ×ˢ Finset.range N ×ˢ
      Finset.range N).filter (fun q : ℕ × ℕ × ℕ × ℕ =>
      q.1.Prime ∧ q.2.1.Prime ∧ q.2.2.1.Prime ∧ q.2.2.2.Prime ∧
      q.1.Coprime N ∧ q.2.1.Coprime N ∧ q.2.2.1.Coprime N ∧ q.2.2.2.Coprime N ∧
      log (q.1 : ℝ) / log N ∈ Ioo a b ∧
      log (q.2.1 : ℝ) / log N ∈
        Ioo (l2 (log (q.1 : ℝ) / log N)) (h2 (log (q.1 : ℝ) / log N)) ∧
      log (q.2.2.1 : ℝ) / log N ∈
        Ioo (l3 (log (q.2.1 : ℝ) / log N)) (h3 (log (q.2.1 : ℝ) / log N)) ∧
      log (q.2.2.2 : ℝ) / log N ∈
        Ioo (l4 (log (q.2.2.1 : ℝ) / log N)) (h4 (log (q.2.2.1 : ℝ) / log N)))) := by
    rw [Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr hsubQ]
  have hstep1 : ∑ q ∈ ((Finset.range (N + 1) ×ˢ Finset.range (N + 1) ×ˢ Finset.range (N + 1) ×ˢ
      Finset.range (N + 1)).filter (fun q : ℕ × ℕ × ℕ × ℕ =>
      q.1.Prime ∧ q.2.1.Prime ∧ q.2.2.1.Prime ∧ q.2.2.2.Prime ∧
      log (q.1 : ℝ) / log N ∈ Icc a b ∧
      log (q.2.1 : ℝ) / log N ∈
        Icc (l2 (log (q.1 : ℝ) / log N)) (h2 (log (q.1 : ℝ) / log N)) ∧
      log (q.2.2.1 : ℝ) / log N ∈
        Icc (l3 (log (q.2.1 : ℝ) / log N)) (h3 (log (q.2.1 : ℝ) / log N)) ∧
      log (q.2.2.2 : ℝ) / log N ∈
        Icc (l4 (log (q.2.2.1 : ℝ) / log N)) (h4 (log (q.2.2.1 : ℝ) / log N)))) \ ((Finset.range N ×ˢ Finset.range N ×ˢ Finset.range N ×ˢ
      Finset.range N).filter (fun q : ℕ × ℕ × ℕ × ℕ =>
      q.1.Prime ∧ q.2.1.Prime ∧ q.2.2.1.Prime ∧ q.2.2.2.Prime ∧
      q.1.Coprime N ∧ q.2.1.Coprime N ∧ q.2.2.1.Coprime N ∧ q.2.2.2.Coprime N ∧
      log (q.1 : ℝ) / log N ∈ Ioo a b ∧
      log (q.2.1 : ℝ) / log N ∈
        Ioo (l2 (log (q.1 : ℝ) / log N)) (h2 (log (q.1 : ℝ) / log N)) ∧
      log (q.2.2.1 : ℝ) / log N ∈
        Ioo (l3 (log (q.2.1 : ℝ) / log N)) (h3 (log (q.2.1 : ℝ) / log N)) ∧
      log (q.2.2.2 : ℝ) / log N ∈
        Ioo (l4 (log (q.2.2.1 : ℝ) / log N)) (h4 (log (q.2.2.1 : ℝ) / log N)))),
      |g (log (q.1 : ℝ) / log N, log (q.2.1 : ℝ) / log N,
          log (q.2.2.1 : ℝ) / log N, log (q.2.2.2 : ℝ) / log N) / ((q.1 : ℝ) * q.2.1 * q.2.2.1 * q.2.2.2)|
      ≤ ∑ q ∈ ((Finset.range (N + 1) ×ˢ Finset.range (N + 1) ×ˢ Finset.range (N + 1) ×ˢ
      Finset.range (N + 1)).filter (fun q : ℕ × ℕ × ℕ × ℕ =>
      q.1.Prime ∧ q.2.1.Prime ∧ q.2.2.1.Prime ∧ q.2.2.2.Prime ∧
      log (q.1 : ℝ) / log N ∈ Icc a b ∧
      log (q.2.1 : ℝ) / log N ∈
        Icc (l2 (log (q.1 : ℝ) / log N)) (h2 (log (q.1 : ℝ) / log N)) ∧
      log (q.2.2.1 : ℝ) / log N ∈
        Icc (l3 (log (q.2.1 : ℝ) / log N)) (h3 (log (q.2.1 : ℝ) / log N)) ∧
      log (q.2.2.2 : ℝ) / log N ∈
        Icc (l4 (log (q.2.2.1 : ℝ) / log N)) (h4 (log (q.2.2.1 : ℝ) / log N)))) \ ((Finset.range N ×ˢ Finset.range N ×ˢ Finset.range N ×ˢ
      Finset.range N).filter (fun q : ℕ × ℕ × ℕ × ℕ =>
      q.1.Prime ∧ q.2.1.Prime ∧ q.2.2.1.Prime ∧ q.2.2.2.Prime ∧
      q.1.Coprime N ∧ q.2.1.Coprime N ∧ q.2.2.1.Coprime N ∧ q.2.2.2.Coprime N ∧
      log (q.1 : ℝ) / log N ∈ Ioo a b ∧
      log (q.2.1 : ℝ) / log N ∈
        Ioo (l2 (log (q.1 : ℝ) / log N)) (h2 (log (q.1 : ℝ) / log N)) ∧
      log (q.2.2.1 : ℝ) / log N ∈
        Ioo (l3 (log (q.2.1 : ℝ) / log N)) (h3 (log (q.2.1 : ℝ) / log N)) ∧
      log (q.2.2.2 : ℝ) / log N ∈
        Ioo (l4 (log (q.2.2.1 : ℝ) / log N)) (h4 (log (q.2.2.1 : ℝ) / log N)))),
        M * (1 / (q.1 : ℝ)) * (1 / (q.2.1 : ℝ)) * (1 / (q.2.2.1 : ℝ)) *
          (1 / (q.2.2.2 : ℝ)) := Finset.sum_le_sum hpt
  have hstep2 : ∑ q ∈ ((Finset.range (N + 1) ×ˢ Finset.range (N + 1) ×ˢ Finset.range (N + 1) ×ˢ
      Finset.range (N + 1)).filter (fun q : ℕ × ℕ × ℕ × ℕ =>
      q.1.Prime ∧ q.2.1.Prime ∧ q.2.2.1.Prime ∧ q.2.2.2.Prime ∧
      log (q.1 : ℝ) / log N ∈ Icc a b ∧
      log (q.2.1 : ℝ) / log N ∈
        Icc (l2 (log (q.1 : ℝ) / log N)) (h2 (log (q.1 : ℝ) / log N)) ∧
      log (q.2.2.1 : ℝ) / log N ∈
        Icc (l3 (log (q.2.1 : ℝ) / log N)) (h3 (log (q.2.1 : ℝ) / log N)) ∧
      log (q.2.2.2 : ℝ) / log N ∈
        Icc (l4 (log (q.2.2.1 : ℝ) / log N)) (h4 (log (q.2.2.1 : ℝ) / log N)))) \ ((Finset.range N ×ˢ Finset.range N ×ˢ Finset.range N ×ˢ
      Finset.range N).filter (fun q : ℕ × ℕ × ℕ × ℕ =>
      q.1.Prime ∧ q.2.1.Prime ∧ q.2.2.1.Prime ∧ q.2.2.2.Prime ∧
      q.1.Coprime N ∧ q.2.1.Coprime N ∧ q.2.2.1.Coprime N ∧ q.2.2.2.Coprime N ∧
      log (q.1 : ℝ) / log N ∈ Ioo a b ∧
      log (q.2.1 : ℝ) / log N ∈
        Ioo (l2 (log (q.1 : ℝ) / log N)) (h2 (log (q.1 : ℝ) / log N)) ∧
      log (q.2.2.1 : ℝ) / log N ∈
        Ioo (l3 (log (q.2.1 : ℝ) / log N)) (h3 (log (q.2.1 : ℝ) / log N)) ∧
      log (q.2.2.2 : ℝ) / log N ∈
        Ioo (l4 (log (q.2.2.1 : ℝ) / log N)) (h4 (log (q.2.2.1 : ℝ) / log N)))),
        M * (1 / (q.1 : ℝ)) * (1 / (q.2.1 : ℝ)) * (1 / (q.2.2.1 : ℝ)) * (1 / (q.2.2.2 : ℝ))
      = ∑ q ∈ Q ×ˢ Q ×ˢ Q ×ˢ Q, (if q ∈ ((Finset.range (N + 1) ×ˢ Finset.range (N + 1) ×ˢ Finset.range (N + 1) ×ˢ
      Finset.range (N + 1)).filter (fun q : ℕ × ℕ × ℕ × ℕ =>
      q.1.Prime ∧ q.2.1.Prime ∧ q.2.2.1.Prime ∧ q.2.2.2.Prime ∧
      log (q.1 : ℝ) / log N ∈ Icc a b ∧
      log (q.2.1 : ℝ) / log N ∈
        Icc (l2 (log (q.1 : ℝ) / log N)) (h2 (log (q.1 : ℝ) / log N)) ∧
      log (q.2.2.1 : ℝ) / log N ∈
        Icc (l3 (log (q.2.1 : ℝ) / log N)) (h3 (log (q.2.1 : ℝ) / log N)) ∧
      log (q.2.2.2 : ℝ) / log N ∈
        Icc (l4 (log (q.2.2.1 : ℝ) / log N)) (h4 (log (q.2.2.1 : ℝ) / log N)))) \
          ((Finset.range N ×ˢ Finset.range N ×ˢ Finset.range N ×ˢ
      Finset.range N).filter (fun q : ℕ × ℕ × ℕ × ℕ =>
      q.1.Prime ∧ q.2.1.Prime ∧ q.2.2.1.Prime ∧ q.2.2.2.Prime ∧
      q.1.Coprime N ∧ q.2.1.Coprime N ∧ q.2.2.1.Coprime N ∧ q.2.2.2.Coprime N ∧
      log (q.1 : ℝ) / log N ∈ Ioo a b ∧
      log (q.2.1 : ℝ) / log N ∈
        Ioo (l2 (log (q.1 : ℝ) / log N)) (h2 (log (q.1 : ℝ) / log N)) ∧
      log (q.2.2.1 : ℝ) / log N ∈
        Ioo (l3 (log (q.2.1 : ℝ) / log N)) (h3 (log (q.2.1 : ℝ) / log N)) ∧
      log (q.2.2.2 : ℝ) / log N ∈
        Ioo (l4 (log (q.2.2.1 : ℝ) / log N)) (h4 (log (q.2.2.1 : ℝ) / log N)))) then
          M * (1 / (q.1 : ℝ)) * (1 / (q.2.1 : ℝ)) * (1 / (q.2.2.1 : ℝ)) *
            (1 / (q.2.2.2 : ℝ)) else 0) := by
    rw [← Finset.sum_filter, hfilter]
  have hstep3 : ∑ q ∈ Q ×ˢ Q ×ˢ Q ×ˢ Q, (if q ∈ ((Finset.range (N + 1) ×ˢ Finset.range (N + 1) ×ˢ Finset.range (N + 1) ×ˢ
      Finset.range (N + 1)).filter (fun q : ℕ × ℕ × ℕ × ℕ =>
      q.1.Prime ∧ q.2.1.Prime ∧ q.2.2.1.Prime ∧ q.2.2.2.Prime ∧
      log (q.1 : ℝ) / log N ∈ Icc a b ∧
      log (q.2.1 : ℝ) / log N ∈
        Icc (l2 (log (q.1 : ℝ) / log N)) (h2 (log (q.1 : ℝ) / log N)) ∧
      log (q.2.2.1 : ℝ) / log N ∈
        Icc (l3 (log (q.2.1 : ℝ) / log N)) (h3 (log (q.2.1 : ℝ) / log N)) ∧
      log (q.2.2.2 : ℝ) / log N ∈
        Icc (l4 (log (q.2.2.1 : ℝ) / log N)) (h4 (log (q.2.2.1 : ℝ) / log N)))) \
        ((Finset.range N ×ˢ Finset.range N ×ˢ Finset.range N ×ˢ
      Finset.range N).filter (fun q : ℕ × ℕ × ℕ × ℕ =>
      q.1.Prime ∧ q.2.1.Prime ∧ q.2.2.1.Prime ∧ q.2.2.2.Prime ∧
      q.1.Coprime N ∧ q.2.1.Coprime N ∧ q.2.2.1.Coprime N ∧ q.2.2.2.Coprime N ∧
      log (q.1 : ℝ) / log N ∈ Ioo a b ∧
      log (q.2.1 : ℝ) / log N ∈
        Ioo (l2 (log (q.1 : ℝ) / log N)) (h2 (log (q.1 : ℝ) / log N)) ∧
      log (q.2.2.1 : ℝ) / log N ∈
        Ioo (l3 (log (q.2.1 : ℝ) / log N)) (h3 (log (q.2.1 : ℝ) / log N)) ∧
      log (q.2.2.2 : ℝ) / log N ∈
        Ioo (l4 (log (q.2.2.1 : ℝ) / log N)) (h4 (log (q.2.2.1 : ℝ) / log N)))) then
        M * (1 / (q.1 : ℝ)) * (1 / (q.2.1 : ℝ)) * (1 / (q.2.2.1 : ℝ)) * (1 / (q.2.2.2 : ℝ))
        else 0)
      ≤ ∑ q ∈ Q ×ˢ Q ×ˢ Q ×ˢ Q, ((if bad1 q.1 then (1 : ℝ) else 0) +
          (if bad2 q.1 q.2.1 then (1 : ℝ) else 0) +
          (if bad3 q.2.1 q.2.2.1 then (1 : ℝ) else 0) +
          (if bad4 q.2.2.1 q.2.2.2 then (1 : ℝ) else 0)) *
        (M * (1 / (q.1 : ℝ)) * (1 / (q.2.1 : ℝ)) * (1 / (q.2.2.1 : ℝ)) *
          (1 / (q.2.2.2 : ℝ))) := by
    refine Finset.sum_le_sum fun q _ => ?_
    by_cases hq : q ∈ ((Finset.range (N + 1) ×ˢ Finset.range (N + 1) ×ˢ Finset.range (N + 1) ×ˢ
      Finset.range (N + 1)).filter (fun q : ℕ × ℕ × ℕ × ℕ =>
      q.1.Prime ∧ q.2.1.Prime ∧ q.2.2.1.Prime ∧ q.2.2.2.Prime ∧
      log (q.1 : ℝ) / log N ∈ Icc a b ∧
      log (q.2.1 : ℝ) / log N ∈
        Icc (l2 (log (q.1 : ℝ) / log N)) (h2 (log (q.1 : ℝ) / log N)) ∧
      log (q.2.2.1 : ℝ) / log N ∈
        Icc (l3 (log (q.2.1 : ℝ) / log N)) (h3 (log (q.2.1 : ℝ) / log N)) ∧
      log (q.2.2.2 : ℝ) / log N ∈
        Icc (l4 (log (q.2.2.1 : ℝ) / log N)) (h4 (log (q.2.2.1 : ℝ) / log N)))) \ ((Finset.range N ×ˢ Finset.range N ×ˢ Finset.range N ×ˢ
      Finset.range N).filter (fun q : ℕ × ℕ × ℕ × ℕ =>
      q.1.Prime ∧ q.2.1.Prime ∧ q.2.2.1.Prime ∧ q.2.2.2.Prime ∧
      q.1.Coprime N ∧ q.2.1.Coprime N ∧ q.2.2.1.Coprime N ∧ q.2.2.2.Coprime N ∧
      log (q.1 : ℝ) / log N ∈ Ioo a b ∧
      log (q.2.1 : ℝ) / log N ∈
        Ioo (l2 (log (q.1 : ℝ) / log N)) (h2 (log (q.1 : ℝ) / log N)) ∧
      log (q.2.2.1 : ℝ) / log N ∈
        Ioo (l3 (log (q.2.1 : ℝ) / log N)) (h3 (log (q.2.1 : ℝ) / log N)) ∧
      log (q.2.2.2 : ℝ) / log N ∈
        Ioo (l4 (log (q.2.2.1 : ℝ) / log N)) (h4 (log (q.2.2.1 : ℝ) / log N))))
    · rw [if_pos hq]
      have hc := hcover q hq
      have hF0 : 0 ≤ (1 / (q.1 : ℝ)) * (1 / (q.2.1 : ℝ)) * (1 / (q.2.2.1 : ℝ)) *
          (1 / (q.2.2.2 : ℝ)) := by positivity
      have h1 : M * (1 / (q.1 : ℝ)) * (1 / (q.2.1 : ℝ)) * (1 / (q.2.2.1 : ℝ)) *
          (1 / (q.2.2.2 : ℝ)) ≤ 1 * (M * (1 / (q.1 : ℝ)) * (1 / (q.2.1 : ℝ)) *
          (1 / (q.2.2.1 : ℝ)) * (1 / (q.2.2.2 : ℝ))) := by
        rw [one_mul]
      calc M * (1 / (q.1 : ℝ)) * (1 / (q.2.1 : ℝ)) * (1 / (q.2.2.1 : ℝ)) *
            (1 / (q.2.2.2 : ℝ))
          = 1 * (M * (1 / (q.1 : ℝ)) * (1 / (q.2.1 : ℝ)) * (1 / (q.2.2.1 : ℝ)) *
            (1 / (q.2.2.2 : ℝ))) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right hc (by positivity)
    · rw [if_neg hq]
      have : 0 ≤ ((if bad1 q.1 then (1 : ℝ) else 0) + (if bad2 q.1 q.2.1 then (1 : ℝ) else 0) +
          (if bad3 q.2.1 q.2.2.1 then (1 : ℝ) else 0) +
          (if bad4 q.2.2.1 q.2.2.2 then (1 : ℝ) else 0)) *
        (M * (1 / (q.1 : ℝ)) * (1 / (q.2.1 : ℝ)) * (1 / (q.2.2.1 : ℝ)) *
          (1 / (q.2.2.2 : ℝ))) := by
        have : (0 : ℝ) ≤ M * (1 / (q.1 : ℝ)) * (1 / (q.2.1 : ℝ)) * (1 / (q.2.2.1 : ℝ)) *
            (1 / (q.2.2.2 : ℝ)) := by positivity
        exact mul_nonneg (by positivity) this
      linarith
  -- split into the four cases and bound, replacing the bad coordinate factor
  have hsplit4 : ∑ q ∈ Q ×ˢ Q ×ˢ Q ×ˢ Q, ((if bad1 q.1 then (1 : ℝ) else 0) +
        (if bad2 q.1 q.2.1 then (1 : ℝ) else 0) +
        (if bad3 q.2.1 q.2.2.1 then (1 : ℝ) else 0) +
        (if bad4 q.2.2.1 q.2.2.2 then (1 : ℝ) else 0)) *
      (M * (1 / (q.1 : ℝ)) * (1 / (q.2.1 : ℝ)) * (1 / (q.2.2.1 : ℝ)) * (1 / (q.2.2.2 : ℝ)))
      = (∑ q ∈ Q ×ˢ Q ×ˢ Q ×ˢ Q, (if bad1 q.1 then (1 : ℝ) else 0) *
          (M * (1 / (q.1 : ℝ)) * (1 / (q.2.1 : ℝ)) * (1 / (q.2.2.1 : ℝ)) *
            (1 / (q.2.2.2 : ℝ))))
        + (∑ q ∈ Q ×ˢ Q ×ˢ Q ×ˢ Q, (if bad2 q.1 q.2.1 then (1 : ℝ) else 0) *
          (M * (1 / (q.1 : ℝ)) * (1 / (q.2.1 : ℝ)) * (1 / (q.2.2.1 : ℝ)) *
            (1 / (q.2.2.2 : ℝ))))
        + (∑ q ∈ Q ×ˢ Q ×ˢ Q ×ˢ Q, (if bad3 q.2.1 q.2.2.1 then (1 : ℝ) else 0) *
          (M * (1 / (q.1 : ℝ)) * (1 / (q.2.1 : ℝ)) * (1 / (q.2.2.1 : ℝ)) *
            (1 / (q.2.2.2 : ℝ))))
        + (∑ q ∈ Q ×ˢ Q ×ˢ Q ×ˢ Q, (if bad4 q.2.2.1 q.2.2.2 then (1 : ℝ) else 0) *
          (M * (1 / (q.1 : ℝ)) * (1 / (q.2.1 : ℝ)) * (1 / (q.2.2.1 : ℝ)) *
            (1 / (q.2.2.2 : ℝ)))) := by
    have : ∀ q : ℕ × ℕ × ℕ × ℕ, ((if bad1 q.1 then (1 : ℝ) else 0) +
        (if bad2 q.1 q.2.1 then (1 : ℝ) else 0) +
        (if bad3 q.2.1 q.2.2.1 then (1 : ℝ) else 0) +
        (if bad4 q.2.2.1 q.2.2.2 then (1 : ℝ) else 0)) *
      (M * (1 / (q.1 : ℝ)) * (1 / (q.2.1 : ℝ)) * (1 / (q.2.2.1 : ℝ)) *
        (1 / (q.2.2.2 : ℝ))) =
      (if bad1 q.1 then (1 : ℝ) else 0) * (M * (1 / (q.1 : ℝ)) * (1 / (q.2.1 : ℝ)) *
          (1 / (q.2.2.1 : ℝ)) * (1 / (q.2.2.2 : ℝ))) +
      (if bad2 q.1 q.2.1 then (1 : ℝ) else 0) * (M * (1 / (q.1 : ℝ)) * (1 / (q.2.1 : ℝ)) *
          (1 / (q.2.2.1 : ℝ)) * (1 / (q.2.2.2 : ℝ))) +
      (if bad3 q.2.1 q.2.2.1 then (1 : ℝ) else 0) * (M * (1 / (q.1 : ℝ)) * (1 / (q.2.1 : ℝ)) *
          (1 / (q.2.2.1 : ℝ)) * (1 / (q.2.2.2 : ℝ))) +
      (if bad4 q.2.2.1 q.2.2.2 then (1 : ℝ) else 0) * (M * (1 / (q.1 : ℝ)) * (1 / (q.2.1 : ℝ)) *
          (1 / (q.2.2.1 : ℝ)) * (1 / (q.2.2.2 : ℝ))) := fun q => by ring
    simp only [this, Finset.sum_add_distrib]
  -- each of the four is at most its case bound
  have e1 : ∑ q ∈ Q ×ˢ Q ×ˢ Q ×ˢ Q, (if bad1 q.1 then (1 : ℝ) else 0) *
        (M * (1 / (q.1 : ℝ)) * (1 / (q.2.1 : ℝ)) * (1 / (q.2.2.1 : ℝ)) * (1 / (q.2.2.2 : ℝ)))
      ≤ M * ((N.primeFactors.card : ℝ) + 2) / (N : ℝ) ^ c * S * S * S := by
    refine le_trans (Finset.sum_le_sum fun q _ => ?_) hc1
    by_cases h : bad1 q.1
    · simp only [if_pos h]
      have hl := h.2
      have hle : 1 / (q.1 : ℝ) ≤ 1 / (N : ℝ) ^ c := one_div_le_one_div_of_le hNc hl
      have h0 : (0 : ℝ) ≤ M := hM0
      have h0' : (0 : ℝ) ≤ (1 / (q.2.1 : ℝ)) * (1 / (q.2.2.1 : ℝ)) * (1 / (q.2.2.2 : ℝ)) := by
        positivity
      calc 1 * (M * (1 / (q.1 : ℝ)) * (1 / (q.2.1 : ℝ)) * (1 / (q.2.2.1 : ℝ)) *
            (1 / (q.2.2.2 : ℝ)))
          = (M * (1 / (q.1 : ℝ))) * ((1 / (q.2.1 : ℝ)) * (1 / (q.2.2.1 : ℝ)) *
            (1 / (q.2.2.2 : ℝ))) := by ring
        _ ≤ (M * (1 / (N : ℝ) ^ c)) * ((1 / (q.2.1 : ℝ)) * (1 / (q.2.2.1 : ℝ)) *
            (1 / (q.2.2.2 : ℝ))) := by
            apply mul_le_mul_of_nonneg_right _ h0'
            exact mul_le_mul_of_nonneg_left hle h0
        _ = 1 * (M / (N : ℝ) ^ c) * (1 / (q.2.1 : ℝ)) *
            (1 / (q.2.2.1 : ℝ)) * (1 / (q.2.2.2 : ℝ)) := by ring
    · simp only [if_neg h, zero_mul]
      exact le_refl 0
  have e2 : ∑ q ∈ Q ×ˢ Q ×ˢ Q ×ˢ Q, (if bad2 q.1 q.2.1 then (1 : ℝ) else 0) *
        (M * (1 / (q.1 : ℝ)) * (1 / (q.2.1 : ℝ)) * (1 / (q.2.2.1 : ℝ)) * (1 / (q.2.2.2 : ℝ)))
      ≤ M * ((N.primeFactors.card : ℝ) + 2) / (N : ℝ) ^ c * S * S * S := by
    refine le_trans (Finset.sum_le_sum fun q _ => ?_) hc2
    by_cases h : bad2 q.1 q.2.1
    · simp only [if_pos h]
      have hl := h.2
      have hle : 1 / (q.2.1 : ℝ) ≤ 1 / (N : ℝ) ^ c := one_div_le_one_div_of_le hNc hl
      have h0 : (0 : ℝ) ≤ M * (1 / (q.1 : ℝ)) := by positivity
      have h0' : (0 : ℝ) ≤ (1 / (q.2.2.1 : ℝ)) * (1 / (q.2.2.2 : ℝ)) := by positivity
      calc 1 * (M * (1 / (q.1 : ℝ)) * (1 / (q.2.1 : ℝ)) * (1 / (q.2.2.1 : ℝ)) *
            (1 / (q.2.2.2 : ℝ)))
          = (M * (1 / (q.1 : ℝ)) * (1 / (q.2.1 : ℝ))) *
            ((1 / (q.2.2.1 : ℝ)) * (1 / (q.2.2.2 : ℝ))) := by ring
        _ ≤ (M * (1 / (q.1 : ℝ)) * (1 / (N : ℝ) ^ c)) *
            ((1 / (q.2.2.1 : ℝ)) * (1 / (q.2.2.2 : ℝ))) := by
            apply mul_le_mul_of_nonneg_right _ h0'
            exact mul_le_mul_of_nonneg_left hle h0
        _ = 1 * (M * (1 / (q.1 : ℝ)) / (N : ℝ) ^ c) *
            (1 / (q.2.2.1 : ℝ)) * (1 / (q.2.2.2 : ℝ)) := by ring
    · simp only [if_neg h, zero_mul]
      exact le_refl 0
  have e3 : ∑ q ∈ Q ×ˢ Q ×ˢ Q ×ˢ Q, (if bad3 q.2.1 q.2.2.1 then (1 : ℝ) else 0) *
        (M * (1 / (q.1 : ℝ)) * (1 / (q.2.1 : ℝ)) * (1 / (q.2.2.1 : ℝ)) * (1 / (q.2.2.2 : ℝ)))
      ≤ M * ((N.primeFactors.card : ℝ) + 2) / (N : ℝ) ^ c * S * S * S := by
    refine le_trans (Finset.sum_le_sum fun q _ => ?_) hc3
    by_cases h : bad3 q.2.1 q.2.2.1
    · simp only [if_pos h]
      have hl := h.2
      have hle : 1 / (q.2.2.1 : ℝ) ≤ 1 / (N : ℝ) ^ c := one_div_le_one_div_of_le hNc hl
      have h0 : (0 : ℝ) ≤ M := hM0
      have h0' : (0 : ℝ) ≤ (1 / (q.1 : ℝ)) * (1 / (q.2.1 : ℝ)) * (1 / (q.2.2.2 : ℝ)) := by
        positivity
      calc 1 * (M * (1 / (q.1 : ℝ)) * (1 / (q.2.1 : ℝ)) * (1 / (q.2.2.1 : ℝ)) *
            (1 / (q.2.2.2 : ℝ)))
          = (M * (1 / (q.2.2.1 : ℝ))) * ((1 / (q.1 : ℝ)) * (1 / (q.2.1 : ℝ)) *
            (1 / (q.2.2.2 : ℝ))) := by ring
        _ ≤ (M * (1 / (N : ℝ) ^ c)) * ((1 / (q.1 : ℝ)) * (1 / (q.2.1 : ℝ)) *
            (1 / (q.2.2.2 : ℝ))) := by
            apply mul_le_mul_of_nonneg_right _ h0'
            exact mul_le_mul_of_nonneg_left hle h0
        _ = 1 * (M / (N : ℝ) ^ c) *
            (1 / (q.1 : ℝ)) * (1 / (q.2.1 : ℝ)) * (1 / (q.2.2.2 : ℝ)) := by ring
    · simp only [if_neg h, zero_mul]
      exact le_refl 0
  have e4 : ∑ q ∈ Q ×ˢ Q ×ˢ Q ×ˢ Q, (if bad4 q.2.2.1 q.2.2.2 then (1 : ℝ) else 0) *
        (M * (1 / (q.1 : ℝ)) * (1 / (q.2.1 : ℝ)) * (1 / (q.2.2.1 : ℝ)) * (1 / (q.2.2.2 : ℝ)))
      ≤ M * ((N.primeFactors.card : ℝ) + 2) / (N : ℝ) ^ c * S * S * S := by
    refine le_trans (Finset.sum_le_sum fun q _ => ?_) hc4
    by_cases h : bad4 q.2.2.1 q.2.2.2
    · simp only [if_pos h]
      have hl := h.2
      have hle : 1 / (q.2.2.2 : ℝ) ≤ 1 / (N : ℝ) ^ c := one_div_le_one_div_of_le hNc hl
      have h0 : (0 : ℝ) ≤ M := hM0
      have h0' : (0 : ℝ) ≤ (1 / (q.1 : ℝ)) * (1 / (q.2.1 : ℝ)) * (1 / (q.2.2.1 : ℝ)) := by
        positivity
      calc 1 * (M * (1 / (q.1 : ℝ)) * (1 / (q.2.1 : ℝ)) * (1 / (q.2.2.1 : ℝ)) *
            (1 / (q.2.2.2 : ℝ)))
          = (M * (1 / (q.2.2.2 : ℝ))) * ((1 / (q.1 : ℝ)) * (1 / (q.2.1 : ℝ)) *
            (1 / (q.2.2.1 : ℝ))) := by ring
        _ ≤ (M * (1 / (N : ℝ) ^ c)) * ((1 / (q.1 : ℝ)) * (1 / (q.2.1 : ℝ)) *
            (1 / (q.2.2.1 : ℝ))) := by
            apply mul_le_mul_of_nonneg_right _ h0'
            exact mul_le_mul_of_nonneg_left hle h0
        _ = 1 * (M / (N : ℝ) ^ c) *
            (1 / (q.1 : ℝ)) * (1 / (q.2.1 : ℝ)) * (1 / (q.2.2.1 : ℝ)) := by ring
    · simp only [if_neg h, zero_mul]
      exact le_refl 0
  -- combine
  have hS0 : (0 : ℝ) ≤ S := by rw [hSdef]; exact Finset.sum_nonneg fun _ _ => by positivity
  rw [hsplit4] at hstep3
  have hsum4 : M * ((N.primeFactors.card : ℝ) + 2) / (N : ℝ) ^ c * S * S * S +
      M * ((N.primeFactors.card : ℝ) + 2) / (N : ℝ) ^ c * S * S * S +
      M * ((N.primeFactors.card : ℝ) + 2) / (N : ℝ) ^ c * S * S * S +
      M * ((N.primeFactors.card : ℝ) + 2) / (N : ℝ) ^ c * S * S * S
      = 4 * (M * ((N.primeFactors.card : ℝ) + 2) / (N : ℝ) ^ c * S * S * S) := by ring
  have hS3 : S * S * S ≤ (1 + log N) ^ 3 := by
    have h0 : 0 ≤ S := hS0
    have h1 : 0 ≤ 1 + log N := by linarith
    calc S * S * S ≤ (1 + log N) * (1 + log N) * (1 + log N) := by
          apply mul_le_mul
          · exact mul_le_mul hSle hSle h0 h1
          · exact hSle
          · exact h0
          · exact mul_nonneg h1 h1
      _ = (1 + log N) ^ 3 := by ring
  have hcoef : 0 ≤ M * ((N.primeFactors.card : ℝ) + 2) / (N : ℝ) ^ c := by positivity
  calc _ ≤ (M * ((N.primeFactors.card : ℝ) + 2) / (N : ℝ) ^ c * S * S * S) +
        (M * ((N.primeFactors.card : ℝ) + 2) / (N : ℝ) ^ c * S * S * S) +
        (M * ((N.primeFactors.card : ℝ) + 2) / (N : ℝ) ^ c * S * S * S) +
        (M * ((N.primeFactors.card : ℝ) + 2) / (N : ℝ) ^ c * S * S * S) := by linarith
    _ = 4 * (M * ((N.primeFactors.card : ℝ) + 2) / (N : ℝ) ^ c * S * S * S) := hsum4
    _ ≤ 4 * (M * ((N.primeFactors.card : ℝ) + 2) / (N : ℝ) ^ c * (1 + log N) ^ 3) := by
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        calc M * ((N.primeFactors.card : ℝ) + 2) / (N : ℝ) ^ c * S * S * S
            = (M * ((N.primeFactors.card : ℝ) + 2) / (N : ℝ) ^ c) * (S * S * S) := by ring
          _ ≤ (M * ((N.primeFactors.card : ℝ) + 2) / (N : ℝ) ^ c) * (1 + log N) ^ 3 :=
              mul_le_mul_of_nonneg_left hS3 hcoef
    _ = 4 * M * ((N.primeFactors.card : ℝ) + 2) * (1 + log N) ^ 3 / (N : ℝ) ^ c := by ring

/-- LEAF: Wu 2004 page 39 equation 10.5 and page 41 equation 10.12, the four variable
boundary step: given the one dimensional Mertens limit, the weighted mass of the
quadruples in the closed region set but not in the open region set tends to zero. These
lie on a boundary surface of the nested region, or have a prime dividing N or equal to N;
g is bounded on the compact region. Class MEDIUM. -/
theorem qc_boundary4_z5k8p {a b : ℝ} {l2 h2 l3 h3 l4 h4 : ℝ → ℝ}
    {g : ℝ × ℝ × ℝ × ℝ → ℝ}
    (ha : 0 < a) (hab : a ≤ b) (hb1 : b ≤ 1)
    (hl2 : Continuous l2) (hh2 : Continuous h2) (hl3 : Continuous l3)
    (hh3 : Continuous h3) (hl4 : Continuous l4) (hh4 : Continuous h4)
    (hr2 : ∀ t1 ∈ Icc a b, 0 < l2 t1 ∧ l2 t1 ≤ h2 t1 ∧ h2 t1 ≤ 1)
    (hr3 : ∀ t1 ∈ Icc a b, ∀ t2 ∈ Icc (l2 t1) (h2 t1), 0 < l3 t2 ∧ l3 t2 ≤ h3 t2 ∧ h3 t2 ≤ 1)
    (hr4 : ∀ t1 ∈ Icc a b, ∀ t2 ∈ Icc (l2 t1) (h2 t1), ∀ t3 ∈ Icc (l3 t2) (h3 t2),
      0 < l4 t3 ∧ l4 t3 ≤ h4 t3 ∧ h4 t3 ≤ 1)
    (hg : ContinuousOn g {x : ℝ × ℝ × ℝ × ℝ | x.1 ∈ Icc a b ∧
      x.2.1 ∈ Icc (l2 x.1) (h2 x.1) ∧ x.2.2.1 ∈ Icc (l3 x.2.1) (h3 x.2.1) ∧
      x.2.2.2 ∈ Icc (l4 x.2.2.1) (h4 x.2.2.1)})
    (hM : ∀ a' b' : ℝ, 0 < a' → a' ≤ b' → b' ≤ 1 →
      Tendsto (fun N : ℕ => prcMertens a' b' N) atTop (𝓝 (log b' - log a'))) :
    Tendsto (fun N : ℕ => ∑ q ∈ ((Finset.range (N + 1) ×ˢ Finset.range (N + 1) ×ˢ Finset.range (N + 1) ×ˢ
      Finset.range (N + 1)).filter (fun q : ℕ × ℕ × ℕ × ℕ =>
      q.1.Prime ∧ q.2.1.Prime ∧ q.2.2.1.Prime ∧ q.2.2.2.Prime ∧
      log (q.1 : ℝ) / log N ∈ Icc a b ∧
      log (q.2.1 : ℝ) / log N ∈
        Icc (l2 (log (q.1 : ℝ) / log N)) (h2 (log (q.1 : ℝ) / log N)) ∧
      log (q.2.2.1 : ℝ) / log N ∈
        Icc (l3 (log (q.2.1 : ℝ) / log N)) (h3 (log (q.2.1 : ℝ) / log N)) ∧
      log (q.2.2.2 : ℝ) / log N ∈
        Icc (l4 (log (q.2.2.1 : ℝ) / log N)) (h4 (log (q.2.2.1 : ℝ) / log N)))) \ ((Finset.range N ×ˢ Finset.range N ×ˢ Finset.range N ×ˢ
      Finset.range N).filter (fun q : ℕ × ℕ × ℕ × ℕ =>
      q.1.Prime ∧ q.2.1.Prime ∧ q.2.2.1.Prime ∧ q.2.2.2.Prime ∧
      q.1.Coprime N ∧ q.2.1.Coprime N ∧ q.2.2.1.Coprime N ∧ q.2.2.2.Coprime N ∧
      log (q.1 : ℝ) / log N ∈ Ioo a b ∧
      log (q.2.1 : ℝ) / log N ∈
        Ioo (l2 (log (q.1 : ℝ) / log N)) (h2 (log (q.1 : ℝ) / log N)) ∧
      log (q.2.2.1 : ℝ) / log N ∈
        Ioo (l3 (log (q.2.1 : ℝ) / log N)) (h3 (log (q.2.1 : ℝ) / log N)) ∧
      log (q.2.2.2 : ℝ) / log N ∈
        Ioo (l4 (log (q.2.2.1 : ℝ) / log N)) (h4 (log (q.2.2.1 : ℝ) / log N)))),
      |g (log (q.1 : ℝ) / log N, log (q.2.1 : ℝ) / log N, log (q.2.2.1 : ℝ) / log N,
        log (q.2.2.2 : ℝ) / log N) / ((q.1 : ℝ) * q.2.1 * q.2.2.1 * q.2.2.2)|) atTop (𝓝 0) := by
  -- `g` is bounded on the compact region
  have hKc := qd_compact_region_z5k8p hl2 hh2 hl3 hh3 hl4 hh4
    (fun t ht => (hr2 t ht).1.le) (fun t ht => (hr2 t ht).2.2)
    (fun t1 ht1 t2 ht2 => (hr3 t1 ht1 t2 ht2).1.le)
    (fun t1 ht1 t2 ht2 => (hr3 t1 ht1 t2 ht2).2.2)
    (fun t1 ht1 t2 ht2 t3 ht3 => (hr4 t1 ht1 t2 ht2 t3 ht3).1.le)
    (fun t1 ht1 t2 ht2 t3 ht3 => (hr4 t1 ht1 t2 ht2 t3 ht3).2.2)
  have hne : ({x : ℝ × ℝ × ℝ × ℝ | x.1 ∈ Icc a b ∧ x.2.1 ∈ Icc (l2 x.1) (h2 x.1) ∧
      x.2.2.1 ∈ Icc (l3 x.2.1) (h3 x.2.1) ∧
      x.2.2.2 ∈ Icc (l4 x.2.2.1) (h4 x.2.2.1)}).Nonempty := by
    refine ⟨(a, l2 a, l3 (l2 a), l4 (l3 (l2 a))), ?_⟩
    have h2a : l2 a ∈ Icc (l2 a) (h2 a) := ⟨le_refl _, (hr2 a ⟨le_refl a, hab⟩).2.1⟩
    have h3a : l3 (l2 a) ∈ Icc (l3 (l2 a)) (h3 (l2 a)) :=
      ⟨le_refl _, (hr3 a ⟨le_refl a, hab⟩ _ h2a).2.1⟩
    exact ⟨⟨le_refl a, hab⟩, h2a, h3a, ⟨le_refl _, (hr4 a ⟨le_refl a, hab⟩ _ h2a _ h3a).2.1⟩⟩
  obtain ⟨x0, hx0, hmax⟩ := hKc.exists_isMaxOn hne hg.norm
  -- the minima of the lower curves
  obtain ⟨m2, m3, m4, hm2, hm3, hm4, hmin⟩ :=
    qd_minima_z5k8p ha hab hl2 hh2 hl3 hh3 hl4 hh4 hr2 hr3 hr4
  set c : ℝ := min (min a m2) (min m3 m4) with hcdef
  have hc0 : 0 < c := lt_min (lt_min ha hm2) (lt_min hm3 hm4)
  have hca : c ≤ a := (min_le_left _ _).trans (min_le_left _ _)
  have hcm2 : c ≤ m2 := (min_le_left _ _).trans (min_le_right _ _)
  have hcm3 : c ≤ m3 := (min_le_right _ _).trans (min_le_left _ _)
  have hcm4 : c ≤ m4 := (min_le_right _ _).trans (min_le_right _ _)
  have hNc0 : (0 : ℝ) < 1 / log 2 + 2 := by positivity
  -- squeeze between the explicit bound and its decay
  refine squeeze_zero' (Eventually.of_forall fun N => Finset.sum_nonneg fun x _ => abs_nonneg _)
    ?_ (qd_decay_tendsto_z5k8p hc0 (32 * ‖g x0‖ * (1 / log 2 + 2)))
  filter_upwards [eventually_ge_atTop 3] with N hN
  have hNr : (3 : ℝ) ≤ N := by exact_mod_cast hN
  have hN0 : (0 : ℝ) < N := by linarith
  refine (qd_boundary_step_z5k8p (M := ‖g x0‖) (m2 := m2) (m3 := m3) (m4 := m4) (c := c)
    (fun x hx => by simpa using hmax hx) (norm_nonneg _) hca hcm2 hcm3 hcm4 hc0
    hr2 hr3 hr4 hmin hN).trans ?_
  -- the remaining estimate is elementary in `log N`
  set x : ℝ := log (N : ℝ) with hxdef
  have hx1 : 1 ≤ x := by
    have he : Real.exp 1 ≤ (N : ℝ) := by linarith [Real.exp_one_lt_d9]
    rw [hxdef, ← Real.log_exp 1]
    exact Real.log_le_log (Real.exp_pos 1) he
  have hlog2 : 0 < log 2 := log_pos (by norm_num)
  have hpf : (N.primeFactors.card : ℝ) ≤ x / log 2 := by
    rw [hxdef]; exact qd_card_primeFactors_le_z5k8p N (by omega)
  have hcpb : (N.primeFactors.card : ℝ) + 2 ≤ (1 / log 2 + 2) * x := by
    have h1 : x / log 2 = (1 / log 2) * x := by field_simp
    have h2 : (2 : ℝ) ≤ 2 * x := by linarith
    nlinarith [hpf, h1, h2]
  have hp3 : (1 + x) ^ 3 ≤ 8 * x ^ 3 := by
    have h0 : (0 : ℝ) ≤ 1 + x := by linarith
    have h1 : 1 + x ≤ 2 * x := by linarith
    calc (1 + x) ^ 3 ≤ (2 * x) ^ 3 := pow_le_pow_left₀ h0 h1 3
      _ = 8 * x ^ 3 := by ring
  have hnum : 4 * ‖g x0‖ * ((N.primeFactors.card : ℝ) + 2) * (1 + x) ^ 3 ≤
      32 * ‖g x0‖ * (1 / log 2 + 2) * x ^ (4 : ℝ) := by
    have hM0 : (0 : ℝ) ≤ ‖g x0‖ := norm_nonneg _
    have s1 : 4 * ‖g x0‖ * ((N.primeFactors.card : ℝ) + 2) * (1 + x) ^ 3 ≤
        4 * ‖g x0‖ * ((N.primeFactors.card : ℝ) + 2) * (8 * x ^ 3) :=
      mul_le_mul_of_nonneg_left hp3 (by positivity)
    have s2 : 4 * ‖g x0‖ * ((N.primeFactors.card : ℝ) + 2) * (8 * x ^ 3) ≤
        4 * ‖g x0‖ * ((1 / log 2 + 2) * x) * (8 * x ^ 3) := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      exact mul_le_mul_of_nonneg_left hcpb (by positivity)
    calc 4 * ‖g x0‖ * ((N.primeFactors.card : ℝ) + 2) * (1 + x) ^ 3
        ≤ 4 * ‖g x0‖ * ((N.primeFactors.card : ℝ) + 2) * (8 * x ^ 3) := s1
      _ ≤ 4 * ‖g x0‖ * ((1 / log 2 + 2) * x) * (8 * x ^ 3) := s2
      _ = 32 * ‖g x0‖ * (1 / log 2 + 2) * x ^ (4 : ℝ) := by
          rw [show x ^ (4 : ℝ) = x ^ 4 from by simp]; ring
  rw [hxdef] at hnum ⊢
  rw [div_le_div_iff_of_pos_right (Real.rpow_pos_of_pos hN0 c)]
  exact hnum


end LeanLab.ChenDoubleSieve.Task349
