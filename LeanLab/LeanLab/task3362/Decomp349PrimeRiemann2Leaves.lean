import LeanLab.ChenDoubleSieve.Decomp349PrimeRiemann2

/-!
Helpers drafted on the branch free-nv-glm4/task3362 for the open LEAF `prc_closed_riemann`
of `LeanLab/ChenDoubleSieve/Decomp349PrimeRiemann2.lean`, Wu 2004 arXiv 0705.1652 page 39
equation 10.5. The branch had put them inside that existing file, where a new sorry is not
allowed, so the Open Math OS repair moves them here, statements unchanged, each on a theorem
whose doc comment starts LEAF. Nothing in the tree uses them yet: main's own route to
`prc_closed_riemann` is a different decomposition, through the private `prc_pv_*` helpers
already in that file.
AI wrote the Lean code. Binary Goldbach is open.
-/
noncomputable section
open Real Finset Filter Set
open scoped Classical Topology
namespace LeanLab.ChenDoubleSieve.PrimeRiemannCore

/-! Lower bound on lo, outer Riemann sum, G continuity, and iterated sum factorization. -/

/-- LEAF: Wu 2004 page 39 equation 10.5, the compactness step of the closed region Riemann sum: a continuous positive function on the closed interval a to b has a positive uniform lower bound delta. Class EASY. -/
theorem prc_exists_delta {a b : ℝ} {lo : ℝ → ℝ} (ha : 0 < a) (hab : a ≤ b)
    (hlo : ContinuousOn lo (Icc a b)) (hlo0 : ∀ t ∈ Icc a b, 0 < lo t) :
    ∃ δ, 0 < δ ∧ ∀ t ∈ Icc a b, δ ≤ lo t := by
  obtain ⟨t0, ht0, hmin⟩ := isCompact_Icc.exists_isMinOn (Set.nonempty_Icc.2 hab) hlo
  exact ⟨lo t0, hlo0 t0 ht0, fun t ht => hmin ht⟩

/-! ### Helpers for the outer Riemann sum `prc_outer_riemann`

Wu 2004 page 39 equation 10.5: the reciprocal prime mass at the level `log p / log N` is a
Riemann--Stieltjes sum for `dt / t`.  The grid below cuts `a` to `b` into `m` equal pieces,
every level in `(a, b]` falls in exactly one piece, the mass of a piece is the difference of
two `prcMertens` sums, and a continuous `H` is within epsilon of the right endpoint of its
piece.  The single prime possibly sitting exactly at the level `a` is treated separately. -/

/-- Two primes with the same level `log p / log N` are equal. -/
private lemma prc_level_unique {N p q : ℕ} (hN : 2 ≤ N) (hp : p.Prime) (hq : q.Prime)
    (h : log (p : ℝ) / log N = log (q : ℝ) / log N) : p = q := by
  have hL : log (N : ℝ) ≠ 0 := (log_pos (by exact_mod_cast (by omega : 1 < N))).ne'
  have hpq : log (p : ℝ) = log (q : ℝ) := (div_left_inj' hL).mp h
  have := Real.log_injOn_pos (Set.mem_Ioi.2 (by exact_mod_cast hp.pos))
    (Set.mem_Ioi.2 (by exact_mod_cast hq.pos)) hpq
  exact_mod_cast this

/-- The grid `a + (b - a) * j / m` is monotone in `j`. -/
private lemma prc_grid_mono {a b : ℝ} (hab : a ≤ b) {m j k : ℕ} (hjk : j ≤ k) :
    a + (b - a) * (j : ℝ) / (m : ℝ) ≤ a + (b - a) * (k : ℝ) / (m : ℝ) := by
  have h1 : (0 : ℝ) ≤ b - a := by linarith
  have h2 : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
  have hjk' : (j : ℝ) ≤ (k : ℝ) := by exact_mod_cast hjk
  have : (b - a) * (j : ℝ) / (m : ℝ) ≤ (b - a) * (k : ℝ) / (m : ℝ) := by
    apply div_le_div_of_nonneg_right _ h2
    exact mul_le_mul_of_nonneg_left hjk' h1
  linarith

/-- Every level `t` with `a < t ≤ b` lies in exactly one block `(x j, x (j+1)]` of the equal
grid on `a` to `b` with `m ≥ 1` blocks. -/
private lemma prc_grid_cover {a b : ℝ} (hab : a < b) {m : ℕ} (hm : 0 < m) :
    ∀ t : ℝ, a < t → t ≤ b → ∃ j, j < m ∧
      a + (b - a) * (j : ℝ) / (m : ℝ) < t ∧
      t ≤ a + (b - a) * ((j : ℝ) + 1) / (m : ℝ) := by
  intro t hat htb
  have hm0 : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have hb0 : 0 < b - a := by linarith
  set u : ℝ := (t - a) * (m : ℝ) / (b - a) with hu
  have hu0 : 0 < u := by rw [hu]; positivity
  have hum : u ≤ (m : ℝ) := by
    rw [hu, div_le_iff₀ hb0]; nlinarith
  set k : ℕ := ⌈u⌉₊ with hk
  have hk1 : 1 ≤ k := by
    rw [hk]
    have : (0 : ℕ) < ⌈u⌉₊ := Nat.lt_ceil.2 (by simpa using hu0)
    omega
  have hkm : k ≤ m := by rw [hk]; exact Nat.ceil_le.2 hum
  have hcast : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by
    rw [Nat.cast_sub hk1]; norm_num
  have hlt : ((k - 1 : ℕ) : ℝ) < u := by
    have h : k - 1 < ⌈u⌉₊ := by rw [← hk]; omega
    exact Nat.lt_ceil.1 h
  have hge : u ≤ (k : ℝ) := by rw [hk]; exact Nat.le_ceil u
  have A : ((k - 1 : ℕ) : ℝ) * (b - a) < (t - a) * (m : ℝ) := by
    rw [hu, lt_div_iff₀ hb0] at hlt
    exact hlt
  have B : (t - a) * (m : ℝ) ≤ (b - a) * (k : ℝ) := by
    rw [hu, div_le_iff₀ hb0] at hge
    linarith
  refine ⟨k - 1, by omega, ?_, ?_⟩
  · have h1 : (b - a) * ((k - 1 : ℕ) : ℝ) / (m : ℝ) < t - a := by
      rw [div_lt_iff₀ hm0]
      linarith
    linarith
  · have h2 : ((k - 1 : ℕ) : ℝ) + 1 = (k : ℝ) := by rw [hcast]; ring
    have h1 : t - a ≤ (b - a) * (k : ℝ) / (m : ℝ) := by
      rw [le_div_iff₀ hm0]
      linarith
    rw [h2]
    linarith

/-- Splitting a finite sum over a monotone grid: every index whose level lies in
`(x 0, x m]` lies in exactly one block `(x j, x (j+1)]`, so the total is the sum over blocks. -/
private lemma prc_sum_blocks {ι : Type*} (s : Finset ι) (f X : ι → ℝ) (x : ℕ → ℝ) (m : ℕ)
    (hmono : ∀ j k : ℕ, j ≤ k → x j ≤ x k)
    (hX : ∀ i ∈ s, x 0 < X i ∧ X i ≤ x m)
    (hcover : ∀ t : ℝ, x 0 < t → t ≤ x m → ∃ j, j < m ∧ x j < t ∧ t ≤ x (j + 1)) :
    ∑ i ∈ s, f i
      = ∑ j ∈ Finset.range m,
          ∑ i ∈ s.filter (fun i => x j < X i ∧ X i ≤ x (j + 1)), f i := by
  have hstep : ∀ i ∈ s,
      (∑ j ∈ Finset.range m, if x j < X i ∧ X i ≤ x (j + 1) then f i else 0) = f i := by
    intro i hi
    obtain ⟨hlt, hle⟩ := hX i hi
    obtain ⟨j0, hj0m, hj0a, hj0b⟩ := hcover (X i) hlt hle
    have huniq : ∀ j ∈ Finset.range m, x j < X i → X i ≤ x (j + 1) → j = j0 := by
      intro j _ hja hjb
      rcases lt_trichotomy j j0 with h | h | h
      · have h1 : x (j + 1) ≤ x j0 := hmono (j + 1) j0 h
        linarith
      · exact h
      · have h1 : x (j0 + 1) ≤ x j := hmono (j0 + 1) j h
        linarith
    have hset : (Finset.range m).filter (fun j => x j < X i ∧ X i ≤ x (j + 1)) = {j0} := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_singleton]
      exact ⟨fun h => huniq j (Finset.mem_range.2 h.1) h.2.1 h.2.2,
        fun h => by subst h; exact ⟨hj0m, hj0a, hj0b⟩⟩
    rw [← Finset.sum_filter, hset, Finset.sum_singleton]
  calc ∑ i ∈ s, f i
      = ∑ i ∈ s, ∑ j ∈ Finset.range m,
          (if x j < X i ∧ X i ≤ x (j + 1) then f i else 0) :=
        (Finset.sum_congr rfl hstep).symm
    _ = ∑ j ∈ Finset.range m, ∑ i ∈ s,
          (if x j < X i ∧ X i ≤ x (j + 1) then f i else 0) := Finset.sum_comm
    _ = ∑ j ∈ Finset.range m,
          ∑ i ∈ s.filter (fun i => x j < X i ∧ X i ≤ x (j + 1)), f i := by
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Finset.sum_filter]

/-- The reciprocal prime mass of a block of levels `(y, z]` is a difference of two Mertens
sums, for `a ≤ y ≤ z`. -/
private lemma prc_mertens_diff {a y z : ℝ} (hay : a ≤ y) (hyz : y ≤ z) (N : ℕ) :
    prcMertens a z N
      = prcMertens a y N
        + ∑ p ∈ (Finset.range (N + 1)).filter
            (fun p : ℕ => p.Prime ∧ log (p : ℝ) / log N ∈ Ioc y z), 1 / (p : ℝ) := by
  have hunion : (Finset.range (N + 1)).filter
        (fun p : ℕ => p.Prime ∧ log (p : ℝ) / log N ∈ Icc a z)
      = (Finset.range (N + 1)).filter
          (fun p : ℕ => p.Prime ∧ log (p : ℝ) / log N ∈ Icc a y)
        ∪ (Finset.range (N + 1)).filter
            (fun p : ℕ => p.Prime ∧ log (p : ℝ) / log N ∈ Ioc y z) := by
    ext p
    simp only [Finset.mem_filter, Finset.mem_union, Set.mem_Icc, Set.mem_Ioc]
    constructor
    · rintro ⟨h1, h2, h3, h4⟩
      rcases lt_or_ge y (log (p : ℝ) / log N) with h | h
      · exact Or.inr ⟨h1, h2, h, h4⟩
      · exact Or.inl ⟨h1, h2, h3, h⟩
    · rintro (⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩)
      · exact ⟨h1, h2, h3, h4.trans hyz⟩
      · exact ⟨h1, h2, hay.trans h3.le, h4⟩
  have hdisj : Disjoint ((Finset.range (N + 1)).filter
        (fun p : ℕ => p.Prime ∧ log (p : ℝ) / log N ∈ Icc a y))
      ((Finset.range (N + 1)).filter
        (fun p : ℕ => p.Prime ∧ log (p : ℝ) / log N ∈ Ioc y z)) := by
    refine Finset.disjoint_left.2 fun p hp1 hp2 => ?_
    simp only [Finset.mem_filter, Set.mem_Icc, Set.mem_Ioc] at hp1 hp2
    linarith [hp1.2.2, hp2.2.1]
  rw [prcMertens, prcMertens, hunion, Finset.sum_union hdisj]

/-- The reciprocal mass of a set of primes all sitting at the level `a` is at most `N` to the
`-a`: at most one prime has that level, and every such prime is at least `N` to the `a`. -/
private lemma prc_atom_mass_le {a : ℝ} (ha : 0 < a) {N : ℕ} (hN : 2 ≤ N) (s : Finset ℕ)
    (hs : ∀ p ∈ s, p.Prime ∧ log (p : ℝ) / log N = a) :
    ∑ p ∈ s, 1 / (p : ℝ) ≤ ((N : ℝ) ^ a)⁻¹ := by
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hcard : s.card ≤ 1 := by
    refine Finset.card_le_one.2 ?_
    intro p hp q hq
    exact prc_level_unique hN (hs p hp).1 (hs q hq).1 (by rw [(hs p hp).2, (hs q hq).2])
  have hterm : ∀ p ∈ s, 1 / (p : ℝ) ≤ ((N : ℝ) ^ a)⁻¹ := by
    intro p hp
    have hp1 := (hs p hp).1
    have hpa : (N : ℝ) ^ a ≤ (p : ℝ) := (prc_rpow_le_iff hN hp1.pos a).2 (le_of_eq (hs p hp).2.symm)
    simpa only [one_div] using one_div_le_one_div_of_le (rpow_pos_of_pos hN0 a) hpa
  calc ∑ p ∈ s, 1 / (p : ℝ) ≤ ∑ _p ∈ s, ((N : ℝ) ^ a)⁻¹ := Finset.sum_le_sum hterm
    _ = (s.card : ℝ) * ((N : ℝ) ^ a)⁻¹ := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ 1 * ((N : ℝ) ^ a)⁻¹ := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        exact_mod_cast hcard
    _ = ((N : ℝ) ^ a)⁻¹ := one_mul _

/-- The weighted reciprocal mass of the primes at the single level `a` vanishes: at most one
prime sits there and its weight is at most `|H a| N` to the `-a`. -/
private lemma prc_level_a_tendsto {a : ℝ} (ha : 0 < a) (H : ℝ → ℝ) :
    Tendsto (fun N : ℕ => ∑ p ∈ (Finset.range (N + 1)).filter
        (fun p : ℕ => p.Prime ∧ log (p : ℝ) / log N = a), H (log (p : ℝ) / log N) / (p : ℝ))
      atTop (𝓝 0) := by
  have hpow : Tendsto (fun N : ℕ => |H a| * ((N : ℝ) ^ a)⁻¹) atTop (𝓝 0) := by
    have h := ((tendsto_rpow_atTop ha).comp tendsto_natCast_atTop_atTop).inv_tendsto_atTop
    simpa using h.const_mul |H a|
  refine squeeze_zero_norm' ?_ hpow
  filter_upwards [eventually_ge_atTop 2] with N hN
  set s := (Finset.range (N + 1)).filter (fun p : ℕ => p.Prime ∧ log (p : ℝ) / log N = a) with hsdef
  have hsp : ∀ p ∈ s, p.Prime ∧ log (p : ℝ) / log N = a := by
    intro p hp
    rw [hsdef] at hp
    exact (Finset.mem_filter.1 hp).2
  calc ‖∑ p ∈ s, H (log (p : ℝ) / log N) / (p : ℝ)‖
      ≤ ∑ p ∈ s, ‖H (log (p : ℝ) / log N) / (p : ℝ)‖ := norm_sum_le _ _
    _ = ∑ p ∈ s, |H a| * (1 / (p : ℝ)) := by
        refine Finset.sum_congr rfl fun p hp => ?_
        have hp0 : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (hsp p hp).1.pos
        rw [(hsp p hp).2, Real.norm_eq_abs, abs_div, abs_of_pos hp0]
        ring
    _ = |H a| * ∑ p ∈ s, 1 / (p : ℝ) := (Finset.mul_sum _ _ _).symm
    _ ≤ |H a| * ((N : ℝ) ^ a)⁻¹ :=
        mul_le_mul_of_nonneg_left (prc_atom_mass_le ha hN s hsp) (abs_nonneg _)

/-- Wu 2004 page 39 equation 10.5, the outer Riemann sum with `a < b`: given the Mertens
interval limit, the reciprocal prime mass at the level `log p / log N` is a Riemann sum for
`dt / t`, so the sum of `H` over the primes converges to the integral of `H t / t`. -/
private lemma prc_outer_riemann_lt {a b : ℝ} (ha : 0 < a) (hab : a < b) (hb1 : b ≤ 1)
    (H : ℝ → ℝ) (hH : ContinuousOn H (Icc a b))
    (hM : ∀ a' b' : ℝ, 0 < a' → a' ≤ b' → b' ≤ 1 →
      Tendsto (fun N : ℕ => prcMertens a' b' N) atTop (𝓝 (log b' - log a'))) :
    Tendsto (fun N : ℕ => ∑ p ∈ (Finset.range (N + 1)).filter (fun p : ℕ => p.Prime ∧
        log (p : ℝ) / log N ∈ Icc a b), H (log (p : ℝ) / log N) / (p : ℝ)) atTop
      (𝓝 (∫ t in a..b, H t / t)) := by
  have hE0 : 0 ≤ log b - log a := sub_nonneg.2 (log_le_log ha hab.le)
  rw [Metric.tendsto_atTop]
  intro ε hε
  set E : ℝ := log b - log a with hEdef
  set η : ℝ := ε / (2 * E + 3) with hηdef
  have hηpos : 0 < η := by
    rw [hηdef]; exact div_pos hε (by linarith)
  have hηε : η * (2 * E + 2) < ε := by
    rw [hηdef, div_mul_eq_mul_div, div_lt_iff₀ (by linarith : (0:ℝ) < 2 * E + 3)]
    nlinarith
  -- Heine-Cantor: `H` is uniformly continuous on the closed interval
  obtain ⟨δ, hδ0, hδ⟩ : ∃ δ > 0, ∀ s ∈ Icc a b, ∀ t ∈ Icc a b, |s - t| < δ → |H s - H t| < η := by
    have hunif := (isCompact_Icc (a := a) (b := b)).uniformContinuousOn_of_continuous hH
    rw [Metric.uniformContinuousOn_iff] at hunif
    obtain ⟨δ, hδ0, hδ⟩ := hunif η hηpos
    exact ⟨δ, hδ0, fun s hs t ht hst => by
      have h := hδ s hs t ht (by rwa [Real.dist_eq])
      rwa [Real.dist_eq] at h⟩
  -- the grid is fine enough
  obtain ⟨m, hm0, hmδ⟩ : ∃ m : ℕ, 0 < m ∧ (b - a) / (m : ℝ) < δ := by
    have hb0 : 0 < b - a := by linarith
    obtain ⟨n, hn⟩ := exists_nat_gt ((b - a) / δ)
    have hn' : (b - a) < (n : ℝ) * δ := by
      rw [div_lt_iff₀ hδ0] at hn
      linarith
    have hpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    refine ⟨n + 1, Nat.succ_pos n, ?_⟩
    push_cast
    rw [div_lt_iff₀ hpos]
    nlinarith [hn', hδ0]
  have hmR : ((m : ℝ)) ≠ 0 := by exact_mod_cast hm0.ne'
  -- the grid
  set w : ℕ → ℝ := fun j => a + (b - a) * (j : ℝ) / (m : ℝ) with hxdef
  have hx0 : w 0 = a := by simp [hxdef]
  have hxm : w m = b := by
    simp only [hxdef]
    rw [mul_div_assoc, div_self hmR, mul_one]
    ring
  have hxmono : ∀ j k : ℕ, j ≤ k → w j ≤ w k := fun j k h => by
    rw [hxdef]; exact prc_grid_mono hab.le h
  have hxa : ∀ j, a ≤ w j := fun j => by rw [← hx0]; exact hxmono 0 j (Nat.zero_le j)
  have hxb : ∀ j, j ≤ m → w j ≤ b := fun j hj => by rw [← hxm]; exact hxmono j m hj
  have hxpos : ∀ j, 0 < w j := fun j => ha.trans_le (hxa j)
  have hxstep : ∀ j, w (j + 1) - w j = (b - a) / (m : ℝ) := by
    intro j
    simp only [hxdef]
    push_cast
    ring
  have hxlt : ∀ j, j < m → w j < w (j + 1) := by
    intro j hj
    have h2 : 0 < (b - a) / (m : ℝ) := div_pos (by linarith) (by exact_mod_cast hm0)
    linarith [hxstep j]
  -- the Mertens mass of one block
  have hmass : ∀ j < m, Tendsto (fun N : ℕ =>
      prcMertens a (w (j + 1)) N - prcMertens a (w j) N) atTop
      (𝓝 (log (w (j + 1)) - log (w j))) := by
    intro j hj
    have h1 : Tendsto (fun N : ℕ => prcMertens a (w (j + 1)) N) atTop
        (𝓝 (log (w (j + 1)) - log a)) :=
      hM a (w (j + 1)) ha (hxa (j + 1)) ((hxb (j + 1) (by omega)).trans hb1)
    have h2 : Tendsto (fun N : ℕ => prcMertens a (w j) N) atTop (𝓝 (log (w j) - log a)) :=
      hM a (w j) ha (hxa j) ((hxb j hj.le).trans hb1)
    have h3 := h1.sub h2
    convert h3 using 1
    ring
  have hstepsum : Tendsto (fun N : ℕ => ∑ j ∈ Finset.range m,
      H (w (j + 1)) * (prcMertens a (w (j + 1)) N - prcMertens a (w j) N)) atTop
      (𝓝 (∑ j ∈ Finset.range m, H (w (j + 1)) * (log (w (j + 1)) - log (w j)))) := by
    refine tendsto_finsetSum _ fun j hj => ?_
    exact Tendsto.const_mul _ (hmass j (Finset.mem_range.1 hj))
  have hmasssum : Tendsto (fun N : ℕ => ∑ j ∈ Finset.range m,
      (prcMertens a (w (j + 1)) N - prcMertens a (w j) N)) atTop (𝓝 E) := by
    have hlim : Tendsto (fun N : ℕ => ∑ j ∈ Finset.range m,
        (prcMertens a (w (j + 1)) N - prcMertens a (w j) N)) atTop
        (𝓝 (∑ j ∈ Finset.range m, (log (w (j + 1)) - log (w j)))) :=
      tendsto_finsetSum _ fun j hj => hmass j (Finset.mem_range.1 hj)
    have htel : (∑ j ∈ Finset.range m, (log (w (j + 1)) - log (w j))) = E := by
      rw [Finset.sum_range_sub (fun j => log (w j)) m, hx0, hxm, hEdef]
    rwa [htel] at hlim
  have hmass_le : ∀ᶠ N : ℕ in atTop,
      (∑ j ∈ Finset.range m, (prcMertens a (w (j + 1)) N - prcMertens a (w j) N)) ≤ E + 1 := by
    obtain ⟨N₀, hN₀⟩ := Metric.tendsto_atTop.1 hmasssum 1 one_pos
    filter_upwards [eventually_ge_atTop N₀] with N hN
    have h := hN₀ N hN
    rw [Real.dist_eq] at h
    linarith [(abs_lt.1 h).2]
  -- one block: the weighted sum is the right endpoint weight times the mass, up to `η` times it
  have hblk : ∀ j ∈ Finset.range m,
      |H (w (j + 1)) * (log (w (j + 1)) - log (w j)) - ∫ t in w j..w (j + 1), H t / t|
        ≤ η * (log (w (j + 1)) - log (w j)) := by
    intro j hj
    have hjm : j < m := Finset.mem_range.1 hj
    have hle : w j ≤ w (j + 1) := (hxlt j hjm).le
    have hp0 : 0 < w j := hxpos j
    have hq0 : 0 < w (j + 1) := hxpos (j + 1)
    have hIcc : w (j + 1) ∈ Icc a b := ⟨hxa _, hxb (j + 1) (by omega)⟩
    have hHc : ∀ t ∈ Icc (w j) (w (j + 1)), |H (w (j + 1)) - H t| ≤ η := by
      intro t ht
      have htI : t ∈ Icc a b := ⟨(hxa j).trans ht.1, ht.2.trans (hxb (j + 1) (by omega))⟩
      have hdist : |w (j + 1) - t| < δ := by
        rw [abs_of_nonneg (by linarith [ht.2])]
        calc w (j + 1) - t ≤ w (j + 1) - w j := by linarith [ht.1]
          _ = (b - a) / (m : ℝ) := hxstep j
          _ < δ := hmδ
      exact (hδ _ hIcc t htI hdist).le
    have hcont : ∀ t ∈ Icc (w j) (w (j + 1)), 0 < t := fun t ht => hp0.trans_le ht.1
    have hHcont : ContinuousOn H (Icc (w j) (w (j + 1))) :=
      hH.mono fun t ht => ⟨(hxa j).trans ht.1, ht.2.trans (hxb (j + 1) (by omega))⟩
    have hInt1 : IntervalIntegrable (fun t : ℝ => H t / t) MeasureTheory.volume (w j) (w (j + 1)) := by
      refine ContinuousOn.intervalIntegrable ?_
      rw [Set.uIcc_of_le hle]
      exact hHcont.div continuousOn_id (fun t ht => (hcont t ht).ne')
    have hInt2 : IntervalIntegrable (fun t : ℝ => η / t) MeasureTheory.volume (w j) (w (j + 1)) := by
      refine ContinuousOn.intervalIntegrable ?_
      rw [Set.uIcc_of_le hle]
      exact continuousOn_const.div continuousOn_id (fun t ht => (hcont t ht).ne')
    have hInt3 : IntervalIntegrable (fun t : ℝ => H (w (j + 1)) / t) MeasureTheory.volume
        (w j) (w (j + 1)) := by
      refine ContinuousOn.intervalIntegrable ?_
      rw [Set.uIcc_of_le hle]
      exact continuousOn_const.div continuousOn_id (fun t ht => (hcont t ht).ne')
    have hInt4 : IntervalIntegrable (fun t : ℝ => |H (w (j + 1)) - H t| / t) MeasureTheory.volume
        (w j) (w (j + 1)) := by
      refine ContinuousOn.intervalIntegrable ?_
      rw [Set.uIcc_of_le hle]
      exact (continuousOn_const.sub hHcont).abs.div continuousOn_id
        (fun t ht => (hcont t ht).ne')
    have hmono : ∫ t in w j..w (j + 1), |H (w (j + 1)) - H t| / t
        ≤ ∫ t in w j..w (j + 1), η / t := by
      refine intervalIntegral.integral_mono_on hle hInt4 hInt2 ?_
      intro t ht
      rw [div_le_div_iff_of_pos_right (hcont t ht)]
      exact hHc t ht
    have hrw : log (w (j + 1)) - log (w j) = ∫ t in w j..w (j + 1), 1 / t := by
      rw [integral_one_div_of_pos hp0 hq0, Real.log_div hq0.ne' hp0.ne']
    have hlog : ∫ t in w j..w (j + 1), η / t = η * (log (w (j + 1)) - log (w j)) := by
      rw [hrw, ← intervalIntegral.integral_const_mul]
      exact intervalIntegral.integral_congr fun t _ => by ring_nf
    have hc : H (w (j + 1)) * (log (w (j + 1)) - log (w j))
        = ∫ t in w j..w (j + 1), H (w (j + 1)) / t := by
      rw [hrw, ← intervalIntegral.integral_const_mul]
      exact intervalIntegral.integral_congr fun t _ => by ring_nf
    have hsub : (∫ t in w j..w (j + 1), H t / t)
        - H (w (j + 1)) * (log (w (j + 1)) - log (w j))
        = ∫ t in w j..w (j + 1), (H t - H (w (j + 1))) / t := by
      rw [hc]
      have hsubst : (∫ t in w j..w (j + 1), H t / t)
            - (∫ t in w j..w (j + 1), H (w (j + 1)) / t)
          = ∫ t in w j..w (j + 1), (H t / t - H (w (j + 1)) / t) :=
        (intervalIntegral.integral_sub hInt1 hInt3).symm
      rw [hsubst]
      exact intervalIntegral.integral_congr fun t _ => by rw [div_sub_div_same]
    rw [abs_sub_comm, hsub]
    calc |∫ t in w j..w (j + 1), (H t - H (w (j + 1))) / t|
        ≤ ∫ t in w j..w (j + 1), |(H t - H (w (j + 1))) / t| :=
          intervalIntegral.abs_integral_le_integral_abs hle
      _ = ∫ t in w j..w (j + 1), |H (w (j + 1)) - H t| / t := by
          refine intervalIntegral.integral_congr fun t ht => ?_
          rw [Set.uIcc_of_le hle] at ht
          rw [abs_div, abs_sub_comm (H t) (H (w (j + 1))),
            abs_of_pos (hcont t ⟨ht.1, ht.2⟩)]
      _ ≤ ∫ t in w j..w (j + 1), η / t := hmono
      _ = η * (log (w (j + 1)) - log (w j)) := hlog
  -- the step sum is within `η E` of the integral
  have hR : |(∑ j ∈ Finset.range m, H (w (j + 1)) * (log (w (j + 1)) - log (w j)))
      - ∫ t in a..b, H t / t| ≤ η * E := by
    have hInt : ∀ j < m, IntervalIntegrable (fun t : ℝ => H t / t) MeasureTheory.volume
        (w j) (w (j + 1)) := by
      intro j hj
      have hle : w j ≤ w (j + 1) := (hxlt j hj).le
      have hcont : ∀ t ∈ Icc (w j) (w (j + 1)), 0 < t := fun t ht => (hxpos j).trans_le ht.1
      refine ContinuousOn.intervalIntegrable ?_
      rw [Set.uIcc_of_le hle]
      exact (hH.mono fun t ht => ⟨(hxa j).trans ht.1, ht.2.trans (hxb (j + 1) (by omega))⟩).div
        continuousOn_id (fun t ht => (hcont t ht).ne')
    have hsum : (∑ j ∈ Finset.range m, H (w (j + 1)) * (log (w (j + 1)) - log (w j)))
        - ∫ t in a..b, H t / t
        = ∑ j ∈ Finset.range m, (H (w (j + 1)) * (log (w (j + 1)) - log (w j))
          - ∫ t in w j..w (j + 1), H t / t) := by
      have h := intervalIntegral.sum_integral_adjacent_intervals (f := fun t : ℝ => H t / t)
        (a := w) (n := m) hInt
      rw [hx0, hxm] at h
      rw [← h, Finset.sum_sub_distrib]
    rw [hsum]
    calc |∑ j ∈ Finset.range m, (H (w (j + 1)) * (log (w (j + 1)) - log (w j))
          - ∫ t in w j..w (j + 1), H t / t)|
        ≤ ∑ j ∈ Finset.range m, |H (w (j + 1)) * (log (w (j + 1)) - log (w j))
          - ∫ t in w j..w (j + 1), H t / t| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ j ∈ Finset.range m, η * (log (w (j + 1)) - log (w j)) := Finset.sum_le_sum hblk
      _ = η * E := by
          rw [← Finset.mul_sum, Finset.sum_range_sub (fun j => log (w j)) m, hx0, hxm, hEdef]
  -- the main bound for each large `N`
  have hdiff : ∀ᶠ N : ℕ in atTop,
      ‖(∑ p ∈ (Finset.range (N + 1)).filter (fun p : ℕ => p.Prime ∧
          log (p : ℝ) / log N ∈ Icc a b), H (log (p : ℝ) / log N) / (p : ℝ))
        - ∑ j ∈ Finset.range m,
            H (w (j + 1)) * (prcMertens a (w (j + 1)) N - prcMertens a (w j) N)‖
        ≤ |H a| * ((N : ℝ) ^ a)⁻¹ + η * (E + 1) := by
    filter_upwards [eventually_ge_atTop 2, hmass_le] with N hN hmassN
    set P := (Finset.range (N + 1)).filter (fun p : ℕ => p.Prime ∧
      log (p : ℝ) / log N ∈ Icc a b) with hPdef
    set Pr := P.filter (fun p : ℕ => log (p : ℝ) / log N ≠ a) with hPrdef
    -- the single level `a` carries a vanishing mass
    have hatom : ‖∑ p ∈ P.filter (fun p : ℕ => log (p : ℝ) / log N = a),
        H (log (p : ℝ) / log N) / (p : ℝ)‖ ≤ |H a| * ((N : ℝ) ^ a)⁻¹ := by
      have hsp : ∀ p ∈ P.filter (fun p : ℕ => log (p : ℝ) / log N = a),
          p.Prime ∧ log (p : ℝ) / log N = a := by
        intro p hp
        have h1 : p ∈ P := (Finset.mem_filter.1 hp).1
        exact ⟨(Finset.mem_filter.1 h1).2.1, (Finset.mem_filter.1 hp).2⟩
      calc ‖∑ p ∈ P.filter (fun p : ℕ => log (p : ℝ) / log N = a),
            H (log (p : ℝ) / log N) / (p : ℝ)‖
          ≤ ∑ p ∈ P.filter (fun p : ℕ => log (p : ℝ) / log N = a),
            ‖H (log (p : ℝ) / log N) / (p : ℝ)‖ := norm_sum_le _ _
        _ = ∑ p ∈ P.filter (fun p : ℕ => log (p : ℝ) / log N = a),
            |H a| * (1 / (p : ℝ)) := by
            refine Finset.sum_congr rfl fun p hp => ?_
            have hp0 : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (hsp p hp).1.pos
            rw [(hsp p hp).2, Real.norm_eq_abs, abs_div, abs_of_pos hp0]
            ring
        _ = |H a| * ∑ p ∈ P.filter (fun p : ℕ => log (p : ℝ) / log N = a), 1 / (p : ℝ) :=
            (Finset.mul_sum _ _ _).symm
        _ ≤ |H a| * ((N : ℝ) ^ a)⁻¹ :=
            mul_le_mul_of_nonneg_left (prc_atom_mass_le ha hN _ hsp) (abs_nonneg _)
    -- the levels above `a` split into the blocks
    have hblocks : ∑ p ∈ Pr, H (log (p : ℝ) / log N) / (p : ℝ)
        = ∑ j ∈ Finset.range m,
            ∑ p ∈ Pr.filter (fun p : ℕ => w j < log (p : ℝ) / log N ∧
              log (p : ℝ) / log N ≤ w (j + 1)), H (log (p : ℝ) / log N) / (p : ℝ) := by
      refine prc_sum_blocks Pr (fun p : ℕ => H (log (p : ℝ) / log N) / (p : ℝ))
        (fun p : ℕ => log (p : ℝ) / log N) w m (fun j k h => hxmono j k h) ?_ ?_
      · intro p hp
        have h1 : p ∈ P := (Finset.mem_filter.1 hp).1
        have h2 : log (p : ℝ) / log N ≠ a := (Finset.mem_filter.1 hp).2
        have hin : log (p : ℝ) / log N ∈ Icc a b := (Finset.mem_filter.1 h1).2.2
        exact ⟨by rw [hx0]; exact lt_of_le_of_ne hin.1 (Ne.symm h2),
          by rw [hxm]; exact hin.2⟩
      · intro t ht1 ht2
        have h1 : a < t := by rw [← hx0]; exact ht1
        have h2 : t ≤ b := by rw [← hxm]; exact ht2
        obtain ⟨j, hj, hlt, hle⟩ := prc_grid_cover hab hm0 t h1 h2
        exact ⟨j, hj, by simpa only [hxdef] using hlt,
          by simpa only [hxdef, Nat.cast_add, Nat.cast_one] using hle⟩
    -- each block is a filter set of one interval
    have hblockset : ∀ j < m, Pr.filter (fun p : ℕ => w j < log (p : ℝ) / log N ∧
          log (p : ℝ) / log N ≤ w (j + 1))
        = (Finset.range (N + 1)).filter (fun p : ℕ => p.Prime ∧
          log (p : ℝ) / log N ∈ Ioc (w j) (w (j + 1))) := by
      intro j hj
      ext p
      constructor
      · intro hp
        have h2 := (Finset.mem_filter.1 hp).2
        have h3 : p ∈ Pr := (Finset.mem_filter.1 hp).1
        have h4 := Finset.mem_filter.1 ((Finset.mem_filter.1 h3).1)
        exact Finset.mem_filter.2 ⟨h4.1, h4.2.1, h2.1, h2.2⟩
      · intro hp
        have h4 := Finset.mem_filter.1 hp
        have h2 : w j < log (p : ℝ) / log N := h4.2.2.1
        have h3 : log (p : ℝ) / log N ≤ w (j + 1) := h4.2.2.2
        refine Finset.mem_filter.2 ⟨Finset.mem_filter.2 ⟨?_, ?_⟩, h2, h3⟩
        · exact Finset.mem_filter.2 ⟨h4.1, h4.2.1, (hxa j).trans h2.le, h3.trans (hxb (j + 1) hj)⟩
        · exact ne_of_gt ((hxa j).trans_lt h2)
    -- and its reciprocal mass is the Mertens difference
    have hblockmass : ∀ j < m,
        (∑ p ∈ (Finset.range (N + 1)).filter (fun p : ℕ => p.Prime ∧
          log (p : ℝ) / log N ∈ Ioc (w j) (w (j + 1))), 1 / (p : ℝ))
        = prcMertens a (w (j + 1)) N - prcMertens a (w j) N := by
      intro j hj
      have h := prc_mertens_diff (a := a) (y := w j) (z := w (j + 1))
        (hxa j) (hxmono j (j + 1) (Nat.le_succ j)) N
      linarith [h]
    have hblockmass' : ∀ j < m,
        (∑ p ∈ Pr.filter (fun p : ℕ => w j < log (p : ℝ) / log N ∧
          log (p : ℝ) / log N ≤ w (j + 1)), 1 / (p : ℝ))
        = prcMertens a (w (j + 1)) N - prcMertens a (w j) N := by
      intro j hj
      rw [hblockset j hj]
      exact hblockmass j hj
    -- the weighted difference inside one block
    have hperblock : ∀ j < m,
        ‖(∑ p ∈ Pr.filter (fun p : ℕ => w j < log (p : ℝ) / log N ∧
            log (p : ℝ) / log N ≤ w (j + 1)), H (log (p : ℝ) / log N) / (p : ℝ))
          - H (w (j + 1)) * (prcMertens a (w (j + 1)) N - prcMertens a (w j) N)‖
          ≤ η * (prcMertens a (w (j + 1)) N - prcMertens a (w j) N) := by
      intro j hj
      have hpt : ∀ p ∈ Pr.filter (fun p : ℕ => w j < log (p : ℝ) / log N ∧
            log (p : ℝ) / log N ≤ w (j + 1)), |H (log (p : ℝ) / log N) - H (w (j + 1))| ≤ η := by
        intro p hp
        have h2 := (Finset.mem_filter.1 hp).2
        have h3 : p ∈ Pr := (Finset.mem_filter.1 hp).1
        have h4 := Finset.mem_filter.1 ((Finset.mem_filter.1 h3).1)
        have hin : log (p : ℝ) / log N ∈ Icc a b := h4.2.2
        have hdist : |log (p : ℝ) / log N - w (j + 1)| < δ := by
          rw [abs_of_nonpos (by linarith [h2.2]), neg_sub]
          calc w (j + 1) - log (p : ℝ) / log N ≤ w (j + 1) - w j := by linarith [h2.1]
            _ = (b - a) / (m : ℝ) := hxstep j
            _ < δ := hmδ
        exact (hδ _ hin _ ⟨hxa _, hxb (j + 1) (by omega)⟩ hdist).le
      have hstep : (∑ p ∈ Pr.filter (fun p : ℕ => w j < log (p : ℝ) / log N ∧
            log (p : ℝ) / log N ≤ w (j + 1)), H (log (p : ℝ) / log N) / (p : ℝ))
          - H (w (j + 1)) * (prcMertens a (w (j + 1)) N - prcMertens a (w j) N)
          = ∑ p ∈ Pr.filter (fun p : ℕ => w j < log (p : ℝ) / log N ∧
              log (p : ℝ) / log N ≤ w (j + 1)),
              (H (log (p : ℝ) / log N) - H (w (j + 1))) / (p : ℝ) := by
        rw [← hblockmass' j hj, Finset.mul_sum, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun p _ => ?_
        rw [mul_one_div, div_sub_div_same]
      rw [hstep]
      refine (norm_sum_le _ _).trans ?_
      have hterm : ∀ p ∈ Pr.filter (fun p : ℕ => w j < log (p : ℝ) / log N ∧
            log (p : ℝ) / log N ≤ w (j + 1)),
          ‖(H (log (p : ℝ) / log N) - H (w (j + 1))) / (p : ℝ)‖ ≤ η * (1 / (p : ℝ)) := by
        intro p hp
        have hp1 : p ∈ Pr := (Finset.mem_filter.1 hp).1
        have hpP : p ∈ P := (Finset.mem_filter.1 hp1).1
        have hpp : p.Prime := (Finset.mem_filter.1 hpP).2.1
        have hp0 : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hpp.pos
        rw [Real.norm_eq_abs, abs_div, abs_of_pos hp0, mul_one_div, div_le_iff₀ hp0,
          div_mul_cancel₀ _ hp0.ne']
        exact hpt p hp
      calc ∑ p ∈ Pr.filter (fun p : ℕ => w j < log (p : ℝ) / log N ∧
              log (p : ℝ) / log N ≤ w (j + 1)),
            ‖(H (log (p : ℝ) / log N) - H (w (j + 1))) / (p : ℝ)‖
          ≤ ∑ p ∈ Pr.filter (fun p : ℕ => w j < log (p : ℝ) / log N ∧
              log (p : ℝ) / log N ≤ w (j + 1)), η * (1 / (p : ℝ)) :=
            Finset.sum_le_sum hterm
        _ = η * ∑ p ∈ Pr.filter (fun p : ℕ => w j < log (p : ℝ) / log N ∧
              log (p : ℝ) / log N ≤ w (j + 1)), 1 / (p : ℝ) := (Finset.mul_sum _ _ _).symm
        _ = η * (prcMertens a (w (j + 1)) N - prcMertens a (w j) N) := by
            rw [hblockmass' j hj]
    -- assemble
    have hsplit := Finset.sum_filter_add_sum_filter_not (s := P)
      (f := fun p : ℕ => H (log (p : ℝ) / log N) / (p : ℝ))
      (p := fun p : ℕ => log (p : ℝ) / log N = a)
    rw [← hsplit]
    have e1 : (∑ p ∈ P.filter (fun p : ℕ => log (p : ℝ) / log N = a),
          H (log (p : ℝ) / log N) / (p : ℝ))
        + ∑ p ∈ P.filter (fun p : ℕ => log (p : ℝ) / log N ≠ a),
            H (log (p : ℝ) / log N) / (p : ℝ)
        - ∑ j ∈ Finset.range m,
            H (w (j + 1)) * (prcMertens a (w (j + 1)) N - prcMertens a (w j) N)
        = (∑ p ∈ P.filter (fun p : ℕ => log (p : ℝ) / log N = a),
            H (log (p : ℝ) / log N) / (p : ℝ))
          + ∑ j ∈ Finset.range m,
              ((∑ p ∈ Pr.filter (fun p : ℕ => w j < log (p : ℝ) / log N ∧
                  log (p : ℝ) / log N ≤ w (j + 1)), H (log (p : ℝ) / log N) / (p : ℝ))
                - H (w (j + 1)) * (prcMertens a (w (j + 1)) N - prcMertens a (w j) N)) := by
      rw [← hPrdef, hblocks, add_sub_assoc, ← Finset.sum_sub_distrib]
    rw [e1]
    refine (norm_add_le _ _).trans ?_
    have h2 : ‖∑ j ∈ Finset.range m,
        ((∑ p ∈ Pr.filter (fun p : ℕ => w j < log (p : ℝ) / log N ∧
            log (p : ℝ) / log N ≤ w (j + 1)), H (log (p : ℝ) / log N) / (p : ℝ))
          - H (w (j + 1)) * (prcMertens a (w (j + 1)) N - prcMertens a (w j) N))‖
        ≤ η * (∑ j ∈ Finset.range m,
            (prcMertens a (w (j + 1)) N - prcMertens a (w j) N)) := by
      refine (norm_sum_le _ _).trans ?_
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun j hj => hperblock j (Finset.mem_range.1 hj)
    have h3 : η * (∑ j ∈ Finset.range m,
        (prcMertens a (w (j + 1)) N - prcMertens a (w j) N)) ≤ η * (E + 1) :=
      mul_le_mul_of_nonneg_left hmassN (le_of_lt hηpos)
    linarith [hatom, h2, h3]
  -- the closing estimate
  have hstep_close : ∀ᶠ N : ℕ in atTop,
      dist (∑ j ∈ Finset.range m,
        H (w (j + 1)) * (prcMertens a (w (j + 1)) N - prcMertens a (w j) N))
        (∑ j ∈ Finset.range m, H (w (j + 1)) * (log (w (j + 1)) - log (w j))) < η := by
    obtain ⟨N₀, hN₀⟩ := Metric.tendsto_atTop.1 hstepsum η hηpos
    exact eventually_atTop.2 ⟨N₀, hN₀⟩
  have hroom : 0 < ε - η * (2 * E + 2) := by linarith
  have hatom_ev : ∀ᶠ N : ℕ in atTop, |H a| * ((N : ℝ) ^ a)⁻¹ < ε - η * (2 * E + 2) := by
    have hpow : Tendsto (fun N : ℕ => |H a| * ((N : ℝ) ^ a)⁻¹) atTop (𝓝 0) := by
      have h := ((tendsto_rpow_atTop ha).comp tendsto_natCast_atTop_atTop).inv_tendsto_atTop
      simpa using h.const_mul |H a|
    obtain ⟨N₀, hN₀⟩ := Metric.tendsto_atTop.1 hpow _ hroom
    refine eventually_atTop.2 ⟨N₀, fun N hN => ?_⟩
    have h := hN₀ N hN
    rwa [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at h
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.1 hdiff
  obtain ⟨N₂, hN₂⟩ := eventually_atTop.1 hstep_close
  obtain ⟨N₃, hN₃⟩ := eventually_atTop.1 hatom_ev
  refine ⟨max N₁ (max N₂ N₃), fun N hN => ?_⟩
  have hN1 : N₁ ≤ N := le_trans (le_max_left _ _) hN
  have hN2 : N₂ ≤ N := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hN)
  have hN3 : N₃ ≤ N := le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hN)
  have h1 := hN₁ N hN1
  have h2 := hN₂ N hN2
  have h3 := hN₃ N hN3
  have h1' : dist (∑ p ∈ (Finset.range (N + 1)).filter (fun p : ℕ => p.Prime ∧
        log (p : ℝ) / log N ∈ Icc a b), H (log (p : ℝ) / log N) / (p : ℝ))
      (∑ j ∈ Finset.range m,
        H (w (j + 1)) * (prcMertens a (w (j + 1)) N - prcMertens a (w j) N))
      ≤ |H a| * ((N : ℝ) ^ a)⁻¹ + η * (E + 1) := by
    rwa [dist_eq_norm]
  have hR' : dist (∑ j ∈ Finset.range m,
      H (w (j + 1)) * (log (w (j + 1)) - log (w j))) (∫ t in a..b, H t / t) ≤ η * E := by
    rw [dist_eq_norm, Real.norm_eq_abs]
    exact hR
  have ht1 : dist (∑ p ∈ (Finset.range (N + 1)).filter (fun p : ℕ => p.Prime ∧
        log (p : ℝ) / log N ∈ Icc a b), H (log (p : ℝ) / log N) / (p : ℝ))
      (∫ t in a..b, H t / t)
      ≤ dist (∑ p ∈ (Finset.range (N + 1)).filter (fun p : ℕ => p.Prime ∧
        log (p : ℝ) / log N ∈ Icc a b), H (log (p : ℝ) / log N) / (p : ℝ))
        (∑ j ∈ Finset.range m,
          H (w (j + 1)) * (prcMertens a (w (j + 1)) N - prcMertens a (w j) N))
        + dist (∑ j ∈ Finset.range m,
          H (w (j + 1)) * (prcMertens a (w (j + 1)) N - prcMertens a (w j) N))
          (∫ t in a..b, H t / t) := dist_triangle _ _ _
  have ht2 : dist (∑ j ∈ Finset.range m,
        H (w (j + 1)) * (prcMertens a (w (j + 1)) N - prcMertens a (w j) N))
      (∫ t in a..b, H t / t)
      ≤ dist (∑ j ∈ Finset.range m,
          H (w (j + 1)) * (prcMertens a (w (j + 1)) N - prcMertens a (w j) N))
        (∑ j ∈ Finset.range m, H (w (j + 1)) * (log (w (j + 1)) - log (w j)))
        + dist (∑ j ∈ Finset.range m,
          H (w (j + 1)) * (log (w (j + 1)) - log (w j))) (∫ t in a..b, H t / t) :=
    dist_triangle _ _ _
  linarith [ht1, ht2, h1', h2, hR', h3]

/-- LEAF: Wu 2004 page 39 equation 10.5, the outer one dimensional Riemann sum of the closed region step: for H continuous on a to b, the sum over primes p of H of t p over p tends to the integral of H t over t from a to b, given the Mertens interval limit. Class HARD. -/
theorem prc_outer_riemann {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) (hb1 : b ≤ 1)
    (H : ℝ → ℝ) (hH : ContinuousOn H (Icc a b))
    (hM : ∀ a' b' : ℝ, 0 < a' → a' ≤ b' → b' ≤ 1 →
      Tendsto (fun N : ℕ => prcMertens a' b' N) atTop (𝓝 (log b' - log a'))) :
    Tendsto (fun N : ℕ => ∑ p ∈ (Finset.range (N + 1)).filter (fun p : ℕ => p.Prime ∧
        log (p : ℝ) / log N ∈ Icc a b), H (log (p : ℝ) / log N) / (p : ℝ)) atTop
      (𝓝 (∫ t in a..b, H t / t)) := by
  rcases eq_or_lt_of_le hab with h | h
  · -- the degenerate case `a = b`: only the single level `a` carries any prime
    subst h
    rw [intervalIntegral.integral_same]
    have hgoal : (fun N : ℕ => ∑ p ∈ (Finset.range (N + 1)).filter
        (fun p : ℕ => p.Prime ∧ log (p : ℝ) / log N ∈ Icc a a),
        H (log (p : ℝ) / log N) / (p : ℝ))
        = fun N : ℕ => ∑ p ∈ (Finset.range (N + 1)).filter
        (fun p : ℕ => p.Prime ∧ log (p : ℝ) / log N = a),
        H (log (p : ℝ) / log N) / (p : ℝ) := by
      funext N
      congr 1
      ext p
      simp only [Finset.mem_filter, Set.Icc_self, Set.mem_singleton_iff]
    rw [hgoal]
    exact prc_level_a_tendsto ha H
  · exact prc_outer_riemann_lt ha h hb1 H hH hM

/-- A parametric integral over the fixed interval 0 to 1 of a function jointly continuous on
a compact rectangle depending on the parameter only through the first coordinate is
continuous: Heine-Cantor on the product, then the mean value bound for the difference. -/
private lemma prc_param_integral_continuous {s : Set ℝ} (hs : IsCompact s) {Φ : ℝ → ℝ → ℝ}
    (hΦ : ContinuousOn (fun p : ℝ × ℝ => Φ p.1 p.2) (s ×ˢ Icc (0:ℝ) 1)) :
    ContinuousOn (fun t : ℝ => ∫ v in (0:ℝ)..1, Φ t v) s := by
  have hK : IsCompact (s ×ˢ Icc (0:ℝ) 1) := hs.prod isCompact_Icc
  have hunif := hK.uniformContinuousOn_of_continuous hΦ
  rw [Metric.uniformContinuousOn_iff] at hunif
  intro t0 ht0
  rw [Metric.continuousWithinAt_iff]
  intro ε hε
  obtain ⟨δ, hδ0, hδ⟩ := hunif (ε / 2) (by linarith)
  refine ⟨δ, hδ0, fun t ht hdist => ?_⟩
  have hint : ∀ u ∈ s, IntervalIntegrable (fun v : ℝ => Φ u v) MeasureTheory.volume (0:ℝ) 1 := by
    intro u hu
    have hc : ContinuousOn (fun v : ℝ => Φ u v) (uIcc (0:ℝ) 1) := by
      rw [Set.uIcc_of_le zero_le_one]
      exact hΦ.comp ((continuousOn_const (c := u)).prodMk continuousOn_id)
        (fun v hv => ⟨hu, hv⟩)
    exact hc.intervalIntegrable
  have hsub : ∫ v in (0:ℝ)..1, (Φ t v - Φ t0 v)
      = (∫ v in (0:ℝ)..1, Φ t v) - ∫ v in (0:ℝ)..1, Φ t0 v :=
    intervalIntegral.integral_sub (hint t ht) (hint t0 ht0)
  have hbound : ∀ x ∈ Set.uIoc (0:ℝ) 1, ‖Φ t x - Φ t0 x‖ ≤ ε / 2 := by
    intro x hx
    rw [Set.uIoc_of_le zero_le_one] at hx
    have hxmem : x ∈ Icc (0:ℝ) 1 := ⟨le_of_lt hx.1, hx.2⟩
    have hd : dist (t, x) (t0, x) < δ := by
      rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg]
      exact hdist
    have hh := hδ (t, x) ⟨ht, hxmem⟩ (t0, x) ⟨ht0, hxmem⟩ hd
    rw [dist_eq_norm] at hh
    exact le_of_lt hh
  have hnorm : |∫ v in (0:ℝ)..1, (Φ t v - Φ t0 v)| ≤ ε / 2 := by
    rw [← Real.norm_eq_abs]
    calc ‖∫ v in (0:ℝ)..1, (Φ t v - Φ t0 v)‖ ≤ ε / 2 * |1 - 0| :=
          intervalIntegral.norm_integral_le_of_norm_le_const hbound
      _ = ε / 2 := by norm_num
  rw [dist_eq_norm, ← hsub, Real.norm_eq_abs]
  exact lt_of_le_of_lt hnorm (by linarith)

/-- Affine reparametrisation of an interval integral: the integral over l to h of f is h - l
times the integral over 0 to 1 of f composed with the affine map onto the interval. -/
private lemma prc_interval_integral_affine (f : ℝ → ℝ) (l h : ℝ) :
    ∫ u in l..h, f u = (h - l) * ∫ v in (0:ℝ)..1, f (l + (h - l) * v) := by
  have key := intervalIntegral.smul_integral_comp_add_mul (a := (0:ℝ)) (b := 1) f (h - l) l
  rw [smul_eq_mul] at key
  simp only [mul_zero, add_zero, mul_one] at key
  rw [show l + (h - l) = h by ring] at key
  rw [← key]

/-- LEAF: Wu 2004 page 39 equation 10.5, the uniform continuity step of the closed region Riemann sum: G of t equal the integral of g of t and u over u over t times u from lo t to hi t is continuous on a to b. Class MEDIUM. -/
theorem prc_G_continuous {a b : ℝ} {lo hi : ℝ → ℝ} {g : ℝ × ℝ → ℝ}
    (ha : 0 < a) (hab : a ≤ b) (hb1 : b ≤ 1)
    (hlo : ContinuousOn lo (Icc a b)) (hhi : ContinuousOn hi (Icc a b))
    (hlo0 : ∀ t ∈ Icc a b, 0 < lo t) (hlohi : ∀ t ∈ Icc a b, lo t ≤ hi t)
    (hhi1 : ∀ t ∈ Icc a b, hi t ≤ 1)
    (hg : ContinuousOn g {x : ℝ × ℝ | x.1 ∈ Icc a b ∧ x.2 ∈ Icc (lo x.1) (hi x.1)}) :
    ContinuousOn (fun t : ℝ => ∫ u in lo t..hi t, g (t, u) / (t * u)) (Icc a b) := by
  set ψ : ℝ × ℝ → ℝ := fun p => lo p.1 + p.2 * (hi p.1 - lo p.1) with hψ
  have hψval : ∀ p : ℝ × ℝ, ψ p = lo p.1 + p.2 * (hi p.1 - lo p.1) := fun p => by simp [hψ]
  have hlo' : ContinuousOn (fun p : ℝ × ℝ => lo p.1) (Icc a b ×ˢ Icc (0:ℝ) 1) :=
    hlo.comp continuousOn_fst (fun p hp => hp.1)
  have hhi' : ContinuousOn (fun p : ℝ × ℝ => hi p.1) (Icc a b ×ˢ Icc (0:ℝ) 1) :=
    hhi.comp continuousOn_fst (fun p hp => hp.1)
  have hψc : ContinuousOn ψ (Icc a b ×ˢ Icc (0:ℝ) 1) :=
    hlo'.add (continuousOn_snd.mul (hhi'.sub hlo'))
  have hψmem : ∀ p ∈ Icc a b ×ˢ Icc (0:ℝ) 1, ψ p ∈ Icc (lo p.1) (hi p.1) := by
    intro p hp
    obtain ⟨hp1, hp2⟩ := hp
    have h3 : lo p.1 ≤ hi p.1 := hlohi p.1 hp1
    constructor
    · rw [hψval]; nlinarith [hp2.1, hp2.2]
    · rw [hψval]; nlinarith [hp2.1, hp2.2]
  have hpair : ContinuousOn (fun p : ℝ × ℝ => (p.1, ψ p)) (Icc a b ×ˢ Icc (0:ℝ) 1) :=
    continuousOn_fst.prodMk hψc
  have hmap : MapsTo (fun p : ℝ × ℝ => (p.1, ψ p)) (Icc a b ×ˢ Icc (0:ℝ) 1)
      {x : ℝ × ℝ | x.1 ∈ Icc a b ∧ x.2 ∈ Icc (lo x.1) (hi x.1)} := by
    intro p hp
    exact ⟨hp.1, hψmem p hp⟩
  have hnum : ContinuousOn (fun p : ℝ × ℝ => g (p.1, ψ p)) (Icc a b ×ˢ Icc (0:ℝ) 1) :=
    hg.comp hpair hmap
  have hdenc : ContinuousOn (fun p : ℝ × ℝ => p.1 * ψ p) (Icc a b ×ˢ Icc (0:ℝ) 1) :=
    continuousOn_fst.mul hψc
  have hden : ∀ p ∈ Icc a b ×ˢ Icc (0:ℝ) 1, p.1 * ψ p ≠ 0 := by
    intro p hp
    have h1 : 0 < p.1 := ha.trans_le hp.1.1
    have h2 : 0 < ψ p := lt_of_lt_of_le (hlo0 p.1 hp.1) (hψmem p hp).1
    positivity
  have hΦ : ContinuousOn (fun p : ℝ × ℝ => g (p.1, ψ p) / (p.1 * ψ p))
      (Icc a b ×ˢ Icc (0:ℝ) 1) := hnum.div hdenc hden
  have hint : ContinuousOn
      (fun t : ℝ => ∫ v in (0:ℝ)..1, g (t, ψ (t, v)) / (t * ψ (t, v))) (Icc a b) :=
    prc_param_integral_continuous isCompact_Icc hΦ
  refine (hint.mul (hhi.sub hlo)).congr fun t ht => ?_
  rw [mul_comm]
  rw [prc_interval_integral_affine (f := fun u => g (t, u) / (t * u)) (l := lo t) (h := hi t)]
  congr 1
  refine intervalIntegral.integral_congr fun v _ => ?_
  simp only [hψval]
  rw [mul_comm v (hi t - lo t)]

/-- LEAF: Wu 2004 page 39 equation 10.5, the summation rearrangement of the closed region step: the double sum over the closed region set of g of t and u over p q equals the iterated sum over p in the band and then q in the inner band. Class MEDIUM. -/
theorem prc_sum_iter {a b : ℝ} {lo hi : ℝ → ℝ} {g : ℝ × ℝ → ℝ}
    (ha : 0 < a) (hab : a ≤ b) (hb1 : b ≤ 1)
    (hlo : ContinuousOn lo (Icc a b)) (hhi : ContinuousOn hi (Icc a b))
    (hlo0 : ∀ t ∈ Icc a b, 0 < lo t) (hlohi : ∀ t ∈ Icc a b, lo t ≤ hi t)
    (hhi1 : ∀ t ∈ Icc a b, hi t ≤ 1)
    (hg : ContinuousOn g {x : ℝ × ℝ | x.1 ∈ Icc a b ∧ x.2 ∈ Icc (lo x.1) (hi x.1)})
    (N : ℕ) (hN : 2 ≤ N) :
    ∑ q ∈ prcClosed a b lo hi N, g (log (q.1 : ℝ) / log N, log (q.2 : ℝ) / log N) /
      ((q.1 : ℝ) * q.2)
    = ∑ p ∈ (Finset.range (N + 1)).filter
      (fun p : ℕ => p.Prime ∧ log (p : ℝ) / log N ∈ Icc a b),
      (1 / (p : ℝ)) * (∑ q ∈ (Finset.range (N + 1)).filter
        (fun q : ℕ => q.Prime ∧ log (q : ℝ) / log N ∈ Icc (lo (log (p : ℝ) / log N)) (hi (log (p : ℝ) / log N))),
        g (log (p : ℝ) / log N, log (q : ℝ) / log N) / (q : ℝ)) := by
  simp only [prcClosed, Finset.sum_filter, Finset.sum_product]
  refine Finset.sum_congr rfl fun p _ => ?_
  by_cases hA : p.Prime ∧ log (p : ℝ) / log N ∈ Icc a b
  · rw [if_pos hA]
    have hmul : (∑ y ∈ Finset.range (N + 1),
        (if y.Prime ∧ log (y : ℝ) / log N ∈ Icc (lo (log (p : ℝ) / log N)) (hi (log (p : ℝ) / log N))
          then (1 / (p : ℝ)) * (g (log (p : ℝ) / log N, log (y : ℝ) / log N) / (y : ℝ)) else 0))
        = (1 / (p : ℝ)) * ∑ y ∈ Finset.range (N + 1),
        (if y.Prime ∧ log (y : ℝ) / log N ∈ Icc (lo (log (p : ℝ) / log N)) (hi (log (p : ℝ) / log N))
          then g (log (p : ℝ) / log N, log (y : ℝ) / log N) / (y : ℝ) else 0) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun y _ => ?_
      by_cases hB : y.Prime ∧ log (y : ℝ) / log N ∈ Icc (lo (log (p : ℝ) / log N)) (hi (log (p : ℝ) / log N))
      · simp only [if_pos hB]
      · simp only [if_neg hB, mul_zero]
    rw [← hmul]
    refine Finset.sum_congr rfl fun y _ => ?_
    by_cases hB : y.Prime ∧ log (y : ℝ) / log N ∈ Icc (lo (log (p : ℝ) / log N)) (hi (log (p : ℝ) / log N))
    · rw [if_pos ⟨hA.1, hB.1, hA.2, hB.2⟩, if_pos hB]
      have hp0 : (p : ℝ) ≠ 0 := by exact_mod_cast hA.1.ne_zero
      have hy0 : (y : ℝ) ≠ 0 := by exact_mod_cast hB.1.ne_zero
      field_simp
    · rw [if_neg (fun h => hB ⟨h.2.1, h.2.2.2⟩), if_neg hB]
  · rw [if_neg hA]
    refine Finset.sum_eq_zero fun y _ => ?_
    rw [if_neg (fun h => hA ⟨h.1, h.2.2.1⟩)]

end LeanLab.ChenDoubleSieve.PrimeRiemannCore
