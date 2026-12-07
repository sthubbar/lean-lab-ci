import LeanLab.ChenDoubleSieve.Decomp349PrimeRiemannCore

/-!
Two variable prime Riemann sums, Wu 2004 arXiv 0705.1652, page 39 equation 10.5 and
page 41 equations 10.9 to 10.11. Source: https://arxiv.org/pdf/0705.1652.
The closed region set and the open region set of prime pairs, and two LEAFs: the
Riemann sum limit over the closed region set, given the one dimensional Mertens
interval limit, and the vanishing of the weighted mass between the two sets.
AI wrote the Lean code. Binary Goldbach is open.
-/
noncomputable section
open Real Finset Filter Set
open scoped Classical Topology
namespace LeanLab.ChenDoubleSieve.PrimeRiemannCore

/-- Wu 2004 page 39 equation 10.5, the closed summation region: prime pairs p, q at most N
with t equal log p / log N in the closed interval a to b and u equal log q / log N in the
closed interval lo t to hi t. -/
def prcClosed (a b : ℝ) (lo hi : ℝ → ℝ) (N : ℕ) : Finset (ℕ × ℕ) :=
  (Finset.range (N + 1) ×ˢ Finset.range (N + 1)).filter fun q =>
    q.1.Prime ∧ q.2.Prime ∧
      log (q.1 : ℝ) / log N ∈ Icc a b ∧
      log (q.2 : ℝ) / log N ∈ Icc (lo (log (q.1 : ℝ) / log N)) (hi (log (q.1 : ℝ) / log N))

/-- Wu 2004 page 39 equation 10.5, the open summation region: prime pairs below N and
coprime to N with t in the open interval a to b and u strictly between lo t and hi t. -/
def prcOpen (a b : ℝ) (lo hi : ℝ → ℝ) (N : ℕ) : Finset (ℕ × ℕ) :=
  (Finset.range N ×ˢ Finset.range N).filter fun q =>
    q.1.Prime ∧ q.2.Prime ∧ q.1.Coprime N ∧ q.2.Coprime N ∧
      log (q.1 : ℝ) / log N ∈ Ioo a b ∧
      log (q.2 : ℝ) / log N ∈ Ioo (lo (log (q.1 : ℝ) / log N)) (hi (log (q.1 : ℝ) / log N))


/-! ## The two variable prime Riemann staircase, Wu 2004 page 39 equation 10.5.

Private helpers for the LEAF `prc_closed_riemann` below: the uniform staircase engine `qs_*`
and the two stage reduction `prc_closed_riemann_aux`. The statements and proofs are
transplanted unchanged, apart from this module and the name of the last one, from the proved
in-tree module `LeanLab.ChenDoubleSieve.Decomp349cPrimeRegionRiemann`, where the same engine
closes `pt_open_region_riemann`; nothing new is defined and no import is added, since the
engine's only inputs are Mathlib and the core file's Mertens machinery
(`LeanLab.AlmostPrimes.Decomp1528b.mertens2_block`). -/


section PrcTransplant
open _root_.LeanLab.ChenDoubleSieve.PrimeRiemannCore

-- BEGIN OMOS DeepSeek V4.1 Flash Low: uniform 4-variable Riemann staircase helpers
-- (private; used by the proof of `prc_closed_riemann_aux` and `prc_closed_riemann` below)
private theorem qs_card_level_le (s : Finset ℕ) (L x : ℝ) (hL : 0 < L) :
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
private theorem qs_rpow_le_of_level {N n : ℕ} (hN : 2 ≤ N) (hn : 0 < n) {c : ℝ}
    (h : c ≤ log (n : ℝ) / log N) : (N : ℝ) ^ c ≤ n := by
  have hL : 0 < log (N : ℝ) := log_pos (by exact_mod_cast (by omega : 1 < N))
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  rw [le_div_iff₀ hL] at h
  rw [Real.rpow_def_of_pos hN0]
  calc rexp (log N * c) ≤ rexp (log n) := Real.exp_le_exp.mpr (by linarith)
    _ = n := Real.exp_log hn0

/-- K log N to the fourth over N to the c tends to 0 for c positive. -/
private theorem qs_mass_Ioc (Q : Finset ℕ) (lev : ℕ → ℝ) (f : ℕ → ℝ) {a b : ℝ}
    (hab : a ≤ b) :
    ∑ p ∈ Q.filter (fun p => lev p ∈ Ioc a b), f p
      = (∑ p ∈ Q.filter (fun p => lev p ≤ b), f p)
        - ∑ p ∈ Q.filter (fun p => lev p ≤ a), f p := by
  have hsub : Q.filter (fun p => lev p ≤ a) ⊆ Q.filter (fun p => lev p ≤ b) := by
    intro p hp
    simp only [Finset.mem_filter] at hp ⊢
    exact ⟨hp.1, hp.2.trans hab⟩
  have hsd : Q.filter (fun p => lev p ≤ b) \ Q.filter (fun p => lev p ≤ a)
      = Q.filter (fun p => lev p ∈ Ioc a b) := by
    ext p
    simp only [Finset.mem_sdiff, Finset.mem_filter, Set.mem_Ioc]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩
      refine ⟨h1, lt_of_not_ge ?_, h2⟩
      intro hle
      exact h3 ⟨h1, hle⟩
    · rintro ⟨h1, h2, h3⟩
      exact ⟨⟨h1, h3⟩, fun hh => absurd hh.2 (not_le.mpr h2)⟩
  have hsum := Finset.sum_sdiff (f := f) hsub
  rw [hsd] at hsum
  linarith

/-- The cumulative prime mass up to the last mesh point is the cumulative mass up to the
first mesh point plus the sum of the cell masses, for a monotone mesh. -/
private theorem qs_cumulative (Q : Finset ℕ) (lev : ℕ → ℝ) (f : ℕ → ℝ) (u : ℕ → ℝ)
    (hu : ∀ k, u k ≤ u (k + 1)) (m : ℕ) :
    ∑ p ∈ Q.filter (fun p => lev p ≤ u m), f p
      = (∑ p ∈ Q.filter (fun p => lev p ≤ u 0), f p)
        + ∑ k ∈ Finset.range m,
            ∑ p ∈ Q.filter (fun p => lev p ∈ Ioc (u k) (u (k + 1))), f p := by
  induction m with
  | zero => simp
  | succ m ih =>
      have hstep := qs_mass_Ioc Q lev f (hu m)
      calc ∑ p ∈ Q.filter (fun p => lev p ≤ u (m + 1)), f p
          = ∑ p ∈ Q.filter (fun p => lev p ≤ u m), f p
              + ∑ p ∈ Q.filter (fun p => lev p ∈ Ioc (u m) (u (m + 1))), f p := by
            rw [hstep]; ring
        _ = ((∑ p ∈ Q.filter (fun p => lev p ≤ u 0), f p)
              + ∑ k ∈ Finset.range m,
                  ∑ p ∈ Q.filter (fun p => lev p ∈ Ioc (u k) (u (k + 1))), f p)
              + ∑ p ∈ Q.filter (fun p => lev p ∈ Ioc (u m) (u (m + 1))), f p := by
            rw [ih]
        _ = (∑ p ∈ Q.filter (fun p => lev p ≤ u 0), f p)
              + ∑ k ∈ Finset.range (m + 1),
                  ∑ p ∈ Q.filter (fun p => lev p ∈ Ioc (u k) (u (k + 1))), f p := by
            rw [Finset.sum_range_succ]; ring

/-- Splitting off the left endpoint: the mass at levels in `[a, b]` is the mass in `(a, b]`
plus the mass at level `a` exactly. -/
private theorem qs_mass_bridge (Q : Finset ℕ) (lev : ℕ → ℝ) (f : ℕ → ℝ) {a b : ℝ}
    (hab : a ≤ b) :
    ∑ p ∈ Q.filter (fun p => lev p ∈ Icc a b), f p
      = (∑ p ∈ Q.filter (fun p => lev p ∈ Ioc a b), f p)
        + ∑ p ∈ Q.filter (fun p => lev p = a), f p := by
  have hdisj : Disjoint (Q.filter (fun p => lev p ∈ Ioc a b))
      (Q.filter (fun p => lev p = a)) := by
    rw [Finset.disjoint_left]
    intro p hp hq
    simp only [Finset.mem_filter, Set.mem_Ioc] at hp hq
    rw [hq.2] at hp
    exact absurd hp.2.1 (lt_irrefl a)
  have hunion : Q.filter (fun p => lev p ∈ Ioc a b) ∪ Q.filter (fun p => lev p = a)
      = Q.filter (fun p => lev p ∈ Icc a b) := by
    ext p
    simp only [Finset.mem_union, Finset.mem_filter, Set.mem_Ioc, Set.mem_Icc]
    constructor
    · rintro (⟨h1, h2, h3⟩ | ⟨h1, h2⟩)
      · exact ⟨h1, h2.le, h3⟩
      · exact ⟨h1, h2.ge, h2.le.trans hab⟩
    · rintro ⟨h1, h2, h3⟩
      rcases eq_or_lt_of_le h2 with heq | hlt
      · exact Or.inr ⟨h1, heq.symm⟩
      · exact Or.inl ⟨h1, hlt, h3⟩
  rw [← hunion, Finset.sum_union hdisj]

/-- At most one prime sits at a given level, and it is at least `N` to that level, so the
mass at a single level is at most `N` to minus that level. -/
private theorem qs_level_mass_le {N : ℕ} (hN : 2 ≤ N) {a : ℝ} (ha : 0 < a)
    (ha1 : a ≤ 1) : ∑ p ∈ ((Finset.range (N + 1)).filter Nat.Prime).filter
        (fun p : ℕ => log (p : ℝ) / log N = a), 1 / (p : ℝ) ≤ 1 / (N : ℝ) ^ a := by
  have hL : 0 < log (N : ℝ) := log_pos (by exact_mod_cast (by omega : 1 < N))
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hne : 0 < (N : ℝ) ^ a := Real.rpow_pos_of_pos hN0 a
  have hcard : ((((Finset.range (N + 1)).filter Nat.Prime).filter
      (fun p : ℕ => log (p : ℝ) / log N = a)).card : ℝ) ≤ 1 := by
    have := qs_card_level_le ((Finset.range (N + 1)).filter Nat.Prime) (log N) a hL
    have h2 : ((((Finset.range (N + 1)).filter Nat.Prime).filter
        (fun p : ℕ => 0 < p ∧ log (p : ℝ) / log N = a)).card : ℝ) ≤ 1 := by
      exact_mod_cast this
    have h3 : ((Finset.range (N + 1)).filter Nat.Prime).filter
        (fun p : ℕ => log (p : ℝ) / log N = a)
        = ((Finset.range (N + 1)).filter Nat.Prime).filter
          (fun p : ℕ => 0 < p ∧ log (p : ℝ) / log N = a) := by
      refine Finset.filter_congr fun p hp => ?_
      have hpP : p.Prime := (Finset.mem_filter.mp hp).2
      constructor
      · intro h
        exact ⟨hpP.pos, h⟩
      · rintro ⟨-, h⟩
        exact h
    rw [h3]; exact h2
  calc ∑ p ∈ ((Finset.range (N + 1)).filter Nat.Prime).filter
        (fun p : ℕ => log (p : ℝ) / log N = a), 1 / (p : ℝ)
      ≤ (((Finset.range (N + 1)).filter Nat.Prime).filter
          (fun p : ℕ => log (p : ℝ) / log N = a)).card • (1 / (N : ℝ) ^ a) := by
        refine Finset.sum_le_card_nsmul _ _ _ fun p hp => ?_
        obtain ⟨hpQ, hpv⟩ := Finset.mem_filter.mp hp
        have hpP : p.Prime := (Finset.mem_filter.mp hpQ).2
        have := qs_rpow_le_of_level hN hpP.pos (le_of_eq hpv.symm)
        exact one_div_le_one_div_of_le hne this
    _ = ((((Finset.range (N + 1)).filter Nat.Prime).filter
          (fun p : ℕ => log (p : ℝ) / log N = a)).card : ℝ) * (1 / (N : ℝ) ^ a) := by
        rw [nsmul_eq_mul]
    _ ≤ 1 * (1 / (N : ℝ) ^ a) := by
        apply mul_le_mul_of_nonneg_right hcard (by positivity)
    _ = 1 / (N : ℝ) ^ a := by ring

/-- On a mesh cell the weight varies by at most `e`, so the cell sum differs from the
sampled mass by at most `e` times the cell mass. -/
private theorem qs_cell_osc {F : ℝ → ℝ} {c d δ e : ℝ} {Q : Finset ℕ} {lev : ℕ → ℝ}
    (hosc : ∀ x ∈ Icc c d, ∀ y ∈ Icc c d, |x - y| ≤ δ → |F x - F y| ≤ e)
    (he : 0 ≤ e) {u : ℕ → ℝ} {k : ℕ}
    (hcl : u k ∈ Icc c d) (hcr : u (k + 1) ∈ Icc c d)
    (hmesh : u (k + 1) - u k ≤ δ)
    (hpr : ∀ p ∈ Q.filter (fun p => lev p ∈ Ioc (u k) (u (k + 1))), p.Prime) :
    |(∑ p ∈ Q.filter (fun p => lev p ∈ Ioc (u k) (u (k + 1))), F (lev p) / (p : ℝ))
        - F (u (k + 1)) *
          ∑ p ∈ Q.filter (fun p => lev p ∈ Ioc (u k) (u (k + 1))), 1 / (p : ℝ)|
      ≤ e * ∑ p ∈ Q.filter (fun p => lev p ∈ Ioc (u k) (u (k + 1))), 1 / (p : ℝ) := by
  set S := Q.filter (fun p => lev p ∈ Ioc (u k) (u (k + 1))) with hS
  have h1 : (∑ p ∈ S, F (lev p) / (p : ℝ)) - F (u (k + 1)) * ∑ p ∈ S, 1 / (p : ℝ)
      = ∑ p ∈ S, (F (lev p) - F (u (k + 1))) / (p : ℝ) := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun p _ => ?_
    ring
  rw [h1]
  calc |∑ p ∈ S, (F (lev p) - F (u (k + 1))) / (p : ℝ)|
      ≤ ∑ p ∈ S, |(F (lev p) - F (u (k + 1))) / (p : ℝ)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ p ∈ S, e * (1 / (p : ℝ)) := by
        refine Finset.sum_le_sum fun p hp => ?_
        have hpP := hpr p hp
        have hpos : (0 : ℝ) < p := by exact_mod_cast hpP.pos
        have hmem := (Finset.mem_filter.mp hp).2
        have hlev : lev p ∈ Icc c d :=
          ⟨hcl.1.trans hmem.1.le, hmem.2.trans hcr.2⟩
        have hdist : |lev p - u (k + 1)| ≤ δ := by
          have h1 : u k < lev p := hmem.1
          have h2 : lev p ≤ u (k + 1) := hmem.2
          rw [abs_of_nonpos (by linarith)]
          linarith
        have hb := hosc _ hlev _ hcr hdist
        rw [abs_div, abs_of_pos hpos]
        calc |F (lev p) - F (u (k + 1))| / (p : ℝ) ≤ e / (p : ℝ) :=
              div_le_div_of_nonneg_right hb hpos.le
          _ = e * (1 / (p : ℝ)) := by ring
    _ = e * ∑ p ∈ S, (1 / (p : ℝ)) := by rw [Finset.mul_sum]

/-- On a fixed mesh with positive first point, every cell mass converges to the
logarithmic measure of the cell, uniformly over the finitely many cells. -/
private theorem qs_cell_mass_tendsto {u : ℕ → ℝ} (hu0 : 0 < u 0)
    (hmono : ∀ k, u k ≤ u (k + 1)) {m : ℕ} (hum : u m ≤ 1) {e : ℝ} (he : 0 < e) :
    ∀ᶠ N : ℕ in atTop, ∀ k ∈ Finset.range m,
      |(∑ p ∈ ((Finset.range (N + 1)).filter Nat.Prime).filter
          (fun p : ℕ => log (p : ℝ) / log N ∈ Ioc (u k) (u (k + 1))), 1 / (p : ℝ))
        - (log (u (k + 1)) - log (u k))| ≤ e := by
  have hu : Monotone u := monotone_nat_of_le_succ hmono
  have hkey : ∀ k ∈ Finset.range m, ∀ᶠ N : ℕ in atTop,
      |(∑ p ∈ ((Finset.range (N + 1)).filter Nat.Prime).filter
          (fun p : ℕ => log (p : ℝ) / log N ∈ Ioc (u k) (u (k + 1))), 1 / (p : ℝ))
        - (log (u (k + 1)) - log (u k))| ≤ e := by
    intro k hk
    have hk1 : u k ≤ u (k + 1) := hmono k
    have huk0 : 0 < u k := lt_of_lt_of_le hu0 (hu (Nat.zero_le k))
    have huk1 : u (k + 1) ≤ 1 :=
      (hu (Nat.succ_le_of_lt (Finset.mem_range.mp hk))).trans hum
    obtain ⟨N0, hN0⟩ := Metric.tendsto_atTop.mp (prc_mertens_interval huk0 hk1 huk1)
      (e / 2) (by linarith)
    have hlim : ∀ᶠ x : ℝ in atTop, (x ^ (u k))⁻¹ ≤ e / 2 :=
      ((tendsto_rpow_atTop huk0).inv_tendsto_atTop).eventually
        (eventually_le_nhds (by linarith : (0 : ℝ) < e / 2))
    filter_upwards [eventually_ge_atTop N0, eventually_ge_atTop 2,
      tendsto_natCast_atTop_atTop.eventually hlim] with N hN1 hN2 hNlvl
    have hbr : (∑ p ∈ ((Finset.range (N + 1)).filter Nat.Prime).filter
          (fun p : ℕ => log (p : ℝ) / log N ∈ Ioc (u k) (u (k + 1))), 1 / (p : ℝ))
        = (∑ p ∈ ((Finset.range (N + 1)).filter Nat.Prime).filter
            (fun p : ℕ => log (p : ℝ) / log N ∈ Icc (u k) (u (k + 1))), 1 / (p : ℝ))
          - ∑ p ∈ ((Finset.range (N + 1)).filter Nat.Prime).filter
            (fun p : ℕ => log (p : ℝ) / log N = u k), 1 / (p : ℝ) := by
      have h := qs_mass_bridge ((Finset.range (N + 1)).filter Nat.Prime)
        (fun p => log (p : ℝ) / log N) (fun p => 1 / (p : ℝ)) hk1
      linarith
    have hicc : (∑ p ∈ ((Finset.range (N + 1)).filter Nat.Prime).filter
            (fun p : ℕ => log (p : ℝ) / log N ∈ Icc (u k) (u (k + 1))), 1 / (p : ℝ))
        = prcMertens (u k) (u (k + 1)) N := by
      simp only [prcMertens, Finset.filter_filter]
    have huk1' : u k ≤ 1 := hk1.trans huk1
    have hlvl := qs_level_mass_le hN2 huk0 huk1'
    have hP : |prcMertens (u k) (u (k + 1)) N - (log (u (k + 1)) - log (u k))| ≤ e / 2 := by
      have h := hN0 N hN1
      rw [Real.dist_eq] at h
      linarith
    have hC : |∑ p ∈ ((Finset.range (N + 1)).filter Nat.Prime).filter
          (fun p : ℕ => log (p : ℝ) / log N = u k), 1 / (p : ℝ)| ≤ e / 2 := by
      rw [abs_of_nonneg (Finset.sum_nonneg fun i _ => by positivity)]
      refine hlvl.trans ?_
      have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
      have hpos : (0 : ℝ) < (N : ℝ) ^ (u k) := Real.rpow_pos_of_pos hNpos _
      calc 1 / (N : ℝ) ^ (u k) = ((N : ℝ) ^ (u k))⁻¹ := by rw [one_div]
        _ ≤ e / 2 := hNlvl
    rw [hbr, hicc]
    set P := prcMertens (u k) (u (k + 1)) N with hPdef
    set C := ∑ p ∈ ((Finset.range (N + 1)).filter Nat.Prime).filter
      (fun p : ℕ => log (p : ℝ) / log N = u k), 1 / (p : ℝ) with hCdef
    set L := log (u (k + 1)) - log (u k) with hLdef
    have hP' : |P - L| ≤ e / 2 := hP
    have hC' : |C| ≤ e / 2 := hC
    have habs : |P - C - L| ≤ |P - L| + |C| := by
      have h1 : P - C - L = (P - L) + (-C) := by ring
      calc |P - C - L| = |(P - L) + (-C)| := by rw [h1]
        _ ≤ |P - L| + |(-C)| := abs_add_le _ _
        _ = |P - L| + |C| := by rw [abs_neg]
    calc |P - C - L| ≤ |P - L| + |C| := habs
      _ ≤ e / 2 + e / 2 := add_le_add hP' hC'
      _ = e := by ring
  exact (Finset.eventually_all (Finset.range m)).mpr hkey

/-- A continuous weight on a compact interval has a uniform modulus: it moves by at most
`e` on any two points of the interval at distance at most `δ`. -/
private theorem qs_uniform_osc {F : ℝ → ℝ} {c d : ℝ} (hcd : c ≤ d)
    (hF : ContinuousOn F (Icc c d)) {e : ℝ} (he : 0 < e) :
    ∃ δ > 0, ∀ x ∈ Icc c d, ∀ y ∈ Icc c d, |x - y| ≤ δ → |F x - F y| ≤ e := by
  have huc : UniformContinuousOn F (Icc c d) :=
    isCompact_Icc.uniformContinuousOn_of_continuous hF
  rw [Metric.uniformContinuousOn_iff] at huc
  obtain ⟨δ, hδ, h⟩ := huc e he
  refine ⟨δ / 2, by linarith, fun x hx y hy hxy => ?_⟩
  have hlt : dist x y < δ := by
    rw [Real.dist_eq]; linarith
  have h2 := h x hx y hy hlt
  rw [Real.dist_eq] at h2
  linarith

/-- A mesh fine enough for a given modulus exists: for `c < d` and `δ > 0` there is a
positive number of cells whose width is at most `δ`. -/
private theorem qs_mesh_exists {c d : ℝ} (hcd : c < d) {δ : ℝ} (hδ : 0 < δ) :
    ∃ m : ℕ, 0 < m ∧ (d - c) / m ≤ δ := by
  obtain ⟨m, hm⟩ := exists_nat_gt ((d - c) / δ)
  refine ⟨max m 1, ?_, ?_⟩
  · exact lt_of_lt_of_le (by norm_num : 0 < 1) (le_max_right m 1)
  · have hm1 : (1 : ℕ) ≤ max m 1 := le_max_right m 1
    have hm0 : (0 : ℝ) < ((max m 1 : ℕ) : ℝ) := by exact_mod_cast lt_of_lt_of_le (by norm_num : 0 < 1) hm1
    rw [div_le_iff₀ hm0]
    have h1 : (d - c) / δ ≤ ((max m 1 : ℕ) : ℝ) :=
      (le_of_lt hm).trans (by exact_mod_cast le_max_left m 1)
    calc d - c = ((d - c) / δ) * δ := by field_simp
      _ ≤ ((max m 1 : ℕ) : ℝ) * δ := mul_le_mul_of_nonneg_right h1 hδ.le
      _ = δ * ((max m 1 : ℕ) : ℝ) := by ring

/-- On a mesh cell the integral of the weight against `dt / t` differs from the sampled
value times the logarithmic width of the cell by at most `e` times that width. -/
private theorem qs_cell_integral {F : ℝ → ℝ} {c d δ e : ℝ}
    (hFc : ContinuousOn F (Icc c d))
    (hosc : ∀ x ∈ Icc c d, ∀ y ∈ Icc c d, |x - y| ≤ δ → |F x - F y| ≤ e)
    (he : 0 ≤ e) {u : ℕ → ℝ} {k : ℕ}
    (hcl : u k ∈ Icc c d) (hcr : u (k + 1) ∈ Icc c d)
    (hmesh : u (k + 1) - u k ≤ δ) (hku : u k ≤ u (k + 1))
    (hpos : 0 < u k) :
    |(∫ t in u k..u (k + 1), F t / t)
        - F (u (k + 1)) * (log (u (k + 1)) - log (u k))|
      ≤ e * (log (u (k + 1)) - log (u k)) := by
  have hposr : 0 < u (k + 1) := lt_of_lt_of_le hpos hku
  have hsub : Icc (u k) (u (k + 1)) ⊆ Icc c d := fun t ht =>
    ⟨hcl.1.trans ht.1, ht.2.trans hcr.2⟩
  have hne : ∀ t ∈ Icc (u k) (u (k + 1)), t ≠ 0 := fun t ht =>
    (lt_of_lt_of_le hpos ht.1).ne'
  have hc1 : ContinuousOn (fun t => F t / t) (Icc (u k) (u (k + 1))) :=
    (hFc.mono hsub).div continuousOn_id hne
  have hcs : ContinuousOn (fun t => (F t - F (u (k + 1))) / t)
      (Icc (u k) (u (k + 1))) :=
    ((hFc.mono hsub).sub continuousOn_const).div continuousOn_id hne
  have hi1 : IntervalIntegrable (fun t => F t / t) MeasureTheory.volume (u k) (u (k + 1)) :=
    hc1.intervalIntegrable_of_Icc hku
  have hmem : ∀ t ∈ Icc (u k) (u (k + 1)), t ∈ ({0}ᶜ : Set ℝ) := fun t ht =>
    (lt_of_lt_of_le hpos ht.1).ne'
  have hciv : ContinuousOn (fun t : ℝ => F (u (k + 1)) * t⁻¹) (Icc (u k) (u (k + 1))) :=
    (continuousOn_const (c := F (u (k + 1)))).mul continuousOn_inv₀ |>.mono hmem
  have hciv2 : ContinuousOn (fun t : ℝ => e * t⁻¹) (Icc (u k) (u (k + 1))) :=
    (continuousOn_const (c := e)).mul continuousOn_inv₀ |>.mono hmem
  have hic : IntervalIntegrable (fun t => F (u (k + 1)) * t⁻¹) MeasureTheory.volume (u k) (u (k + 1)) :=
    hciv.intervalIntegrable_of_Icc hku
  have hkey : (∫ t in u k..u (k + 1), F t / t)
      - F (u (k + 1)) * (log (u (k + 1)) - log (u k))
      = ∫ t in u k..u (k + 1), (F t - F (u (k + 1))) / t := by
    have hinv : ∫ t in u k..u (k + 1), t⁻¹ = log (u (k + 1) / u k) :=
      integral_inv_of_pos hpos hposr
    have hlog : log (u (k + 1) / u k) = log (u (k + 1)) - log (u k) :=
      log_div hposr.ne' hpos.ne'
    have hstep : F (u (k + 1)) * (log (u (k + 1)) - log (u k))
        = ∫ t in u k..u (k + 1), F (u (k + 1)) * t⁻¹ := by
      rw [← hlog, ← hinv, intervalIntegral.integral_const_mul]
    rw [hstep, ← intervalIntegral.integral_sub hi1 hic]
    exact intervalIntegral.integral_congr fun t _ => by ring
  rw [hkey]
  have hcsI : IntervalIntegrable (fun t => |(F t - F (u (k + 1))) / t|) MeasureTheory.volume (u k) (u (k + 1)) :=
    hcs.abs.intervalIntegrable_of_Icc hku
  have hceI : IntervalIntegrable (fun t => e * t⁻¹) MeasureTheory.volume (u k) (u (k + 1)) :=
    hciv2.intervalIntegrable_of_Icc hku
  have hfin : (∫ t in u k..u (k + 1), e * t⁻¹) = e * (log (u (k + 1)) - log (u k)) := by
    rw [intervalIntegral.integral_const_mul, integral_inv_of_pos hpos hposr,
      log_div hposr.ne' hpos.ne']
  refine (intervalIntegral.abs_integral_le_integral_abs (μ := MeasureTheory.volume) hku).trans ?_
  rw [← hfin]
  refine intervalIntegral.integral_mono_on hku hcsI hceI (fun t ht => ?_)
  have ht0 : 0 < t := lt_of_lt_of_le hpos ht.1
  have h1 : |F t - F (u (k + 1))| ≤ e := by
    refine hosc t (hsub ht) (u (k + 1)) hcr ?_
    have ht1 : u k ≤ t := ht.1
    have ht2 : t ≤ u (k + 1) := ht.2
    rw [abs_of_nonpos (by linarith : t - u (k + 1) ≤ 0)]
    linarith
  rw [abs_div, abs_of_pos ht0]
  calc |F t - F (u (k + 1))| / t ≤ e / t := div_le_div_of_nonneg_right h1 ht0.le
    _ = e * t⁻¹ := by ring

/-- The left endpoint term of the mesh decomposition: primes whose level is exactly the
left endpoint `c` of the interval carry mass at most `M / N^c`. -/
private theorem qs_endpoint_mass {c d M : ℝ} (hc : 0 < c) (hcd : c ≤ d) (hd1 : d ≤ 1)
    {F : ℝ → ℝ} (hFb : ∀ t ∈ Icc c d, |F t| ≤ M) (hM0 : 0 ≤ M)
    {N : ℕ} (hN : 2 ≤ N) :
    |∑ p ∈ ((((Finset.range (N + 1)).filter Nat.Prime).filter
        (fun p : ℕ => log (p : ℝ) / log N ∈ Icc c d)).filter
        (fun p : ℕ => log (p : ℝ) / log N ≤ c)),
        F (log (p : ℝ) / log N) / (p : ℝ)| ≤ M / (N : ℝ) ^ c := by
  set QN : Finset ℕ := (Finset.range (N + 1)).filter Nat.Prime with hQN
  set lv : ℕ → ℝ := fun p => log (p : ℝ) / log N with hlv
  set S : Finset ℕ := (QN.filter (fun p => lv p ∈ Icc c d)).filter (fun p => lv p ≤ c)
    with hS
  have hmem : ∀ p ∈ S, p ∈ QN ∧ lv p ∈ Icc c d ∧ lv p ≤ c := by
    intro p hp
    simp only [hS, Finset.mem_filter] at hp
    exact ⟨hp.1.1, hp.1.2, hp.2⟩
  have hmass : S ⊆ QN.filter (fun p => lv p = c) := by
    intro p hp
    obtain ⟨hQ, hIcc, hle⟩ := hmem p hp
    exact Finset.mem_filter.mpr ⟨hQ, le_antisymm hle hIcc.1⟩
  have hbound : ∀ p ∈ S, |F (lv p) / (p : ℝ)| ≤ M * (1 / (p : ℝ)) := by
    intro p hp
    obtain ⟨hQ, hIcc, hle⟩ := hmem p hp
    have hpP : p.Prime := (Finset.mem_filter.mp hQ).2
    have hpos : (0 : ℝ) < p := by exact_mod_cast hpP.pos
    have h1 : |F (lv p)| ≤ M := hFb (lv p) hIcc
    rw [abs_div, abs_of_pos hpos]
    calc |F (lv p)| / (p : ℝ) ≤ M / (p : ℝ) := div_le_div_of_nonneg_right h1 hpos.le
      _ = M * (1 / (p : ℝ)) := by ring
  calc |∑ p ∈ S, F (lv p) / (p : ℝ)|
      ≤ ∑ p ∈ S, |F (lv p) / (p : ℝ)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ p ∈ S, M * (1 / (p : ℝ)) := Finset.sum_le_sum hbound
    _ = M * ∑ p ∈ S, (1 / (p : ℝ)) := by rw [Finset.mul_sum]
    _ ≤ M * ∑ p ∈ QN.filter (fun p => lv p = c), (1 / (p : ℝ)) := by
        refine mul_le_mul_of_nonneg_left ?_ hM0
        exact Finset.sum_le_sum_of_subset_of_nonneg hmass (fun p _ _ => by positivity)
    _ ≤ M * (1 / (N : ℝ) ^ c) := by
        refine mul_le_mul_of_nonneg_left ?_ hM0
        have h := qs_level_mass_le (N := N) hN hc (hcd.trans hd1)
        simpa [hQN, hlv] using h
    _ = M / (N : ℝ) ^ c := by ring

/-- Per cell: the cell sum differs from the sampled value times the logarithmic width by at
most `e1` times the cell mass plus `M` times the mass error. -/
private theorem qs_cell_error {F : ℝ → ℝ} {c d M e1 e δ : ℝ} {Q : Finset ℕ} {lv : ℕ → ℝ}
    {u : ℕ → ℝ} {k : ℕ}
    (hFb : ∀ t ∈ Icc c d, |F t| ≤ M)
    (hosc : ∀ x ∈ Icc c d, ∀ y ∈ Icc c d, |x - y| ≤ δ → |F x - F y| ≤ e1) (he1 : 0 ≤ e1)
    (hcl : u k ∈ Icc c d) (hcr : u (k + 1) ∈ Icc c d) (hmesh : u (k + 1) - u k ≤ δ)
    (hpr : ∀ p ∈ Q.filter (fun p => lv p ∈ Ioc (u k) (u (k + 1))), p.Prime)
    (hmasse : |(∑ p ∈ Q.filter (fun p => lv p ∈ Ioc (u k) (u (k + 1))), 1 / (p : ℝ))
        - (log (u (k + 1)) - log (u k))| ≤ e) :
    |(∑ p ∈ Q.filter (fun p => lv p ∈ Ioc (u k) (u (k + 1))), F (lv p) / (p : ℝ))
        - F (u (k + 1)) * (log (u (k + 1)) - log (u k))|
      ≤ e1 * (∑ p ∈ Q.filter (fun p => lv p ∈ Ioc (u k) (u (k + 1))), 1 / (p : ℝ)) + M * e := by
  set S := Q.filter (fun p => lv p ∈ Ioc (u k) (u (k + 1))) with hS
  set ms : ℝ := ∑ p ∈ S, 1 / (p : ℝ) with hms
  set cell : ℝ := ∑ p ∈ S, F (lv p) / (p : ℝ) with hcell
  set lg : ℝ := log (u (k + 1)) - log (u k) with hlg
  have h1 : |cell - F (u (k + 1)) * ms| ≤ e1 * ms := by
    have := qs_cell_osc (F := F) (c := c) (d := d) (δ := δ) (e := e1) (Q := Q) (lev := lv)
      hosc he1 hcl hcr hmesh hpr
    simpa [hS, hms, hcell] using this
  have h2 : |F (u (k + 1)) * ms - F (u (k + 1)) * lg| ≤ M * e := by
    have hFv : |F (u (k + 1))| ≤ M := hFb (u (k + 1)) hcr
    have hm : |ms - lg| ≤ e := by simpa [hms, hlg] using hmasse
    have h3 : F (u (k + 1)) * ms - F (u (k + 1)) * lg = F (u (k + 1)) * (ms - lg) := by ring
    rw [h3, abs_mul]
    exact mul_le_mul hFv hm (abs_nonneg _) (le_trans (abs_nonneg _) hFv)
  have h4 : |cell - F (u (k + 1)) * lg|
      ≤ |cell - F (u (k + 1)) * ms| + |F (u (k + 1)) * ms - F (u (k + 1)) * lg| := by
    have h5 : cell - F (u (k + 1)) * lg
        = (cell - F (u (k + 1)) * ms) + (F (u (k + 1)) * ms - F (u (k + 1)) * lg) := by ring
    rw [h5]
    exact abs_add_le _ _
  calc |cell - F (u (k + 1)) * lg|
      ≤ |cell - F (u (k + 1)) * ms| + |F (u (k + 1)) * ms - F (u (k + 1)) * lg| := h4
    _ ≤ e1 * ms + M * e := add_le_add h1 h2

/-- The widths of the mesh cells add up to the whole interval, in logarithms. -/
private theorem qs_width_telescope (u : ℕ → ℝ) (m : ℕ) :
    ∑ k ∈ Finset.range m, (log (u (k + 1)) - log (u k)) = log (u m) - log (u 0) := by
  have h := Finset.sum_range_sub' (fun k => log (u k)) m
  calc ∑ k ∈ Finset.range m, (log (u (k + 1)) - log (u k))
      = -∑ k ∈ Finset.range m, (log (u k) - log (u (k + 1))) := by
        rw [← Finset.sum_neg_distrib]
        exact Finset.sum_congr rfl (fun k _ => by ring)
    _ = -(log (u 0) - log (u m)) := by rw [h]
    _ = log (u m) - log (u 0) := by ring

/-- If every cell mass is within `e` of the logarithmic width of its cell, the cell masses
add up to at most the total width plus `m` times `e`. -/
private theorem qs_mass_sum_le {u w : ℕ → ℝ} {m : ℕ} {e : ℝ}
    (h : ∀ k < m, |w k - (log (u (k + 1)) - log (u k))| ≤ e) :
    ∑ k ∈ Finset.range m, w k ≤ (log (u m) - log (u 0)) + m * e := by
  have h1 : ∀ k ∈ Finset.range m, w k ≤ (log (u (k + 1)) - log (u k)) + e := by
    intro k hk
    have := h k (Finset.mem_range.mp hk)
    linarith [(abs_le.mp this).2]
  calc ∑ k ∈ Finset.range m, w k
      ≤ ∑ k ∈ Finset.range m, ((log (u (k + 1)) - log (u k)) + e) := Finset.sum_le_sum h1
    _ = (∑ k ∈ Finset.range m, (log (u (k + 1)) - log (u k))) + m * e := by
        rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    _ = (log (u m) - log (u 0)) + m * e := by rw [qs_width_telescope]

/-! ## One dimensional Riemann sum with a continuous weight -/

/-- A continuous function on a compact interval is bounded there. -/
private theorem qs_bound {F : ℝ → ℝ} {c d : ℝ} (hcd : c ≤ d) (hF : ContinuousOn F (Icc c d)) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ t ∈ Icc c d, |F t| ≤ M := by
  obtain ⟨x, hx, hxm⟩ := isCompact_Icc.exists_isMaxOn (Set.nonempty_Icc.mpr hcd) hF.abs
  exact ⟨|F x|, abs_nonneg _, fun t ht => hxm ht⟩

/-- The sum over `Icc c d` splits into the cells of a mesh plus the mass at the level `c`. -/
private theorem qs_cell_split (Q : Finset ℕ) (lev : ℕ → ℝ) (f : ℕ → ℝ) (u : ℕ → ℝ)
    (hmono : ∀ k, u k ≤ u (k + 1)) (m : ℕ) {a b : ℝ} (ha : a = u 0) (hb : b = u m) :
    ∑ p ∈ Q.filter (fun p => lev p ∈ Icc a b), f p
      = (∑ p ∈ Q.filter (fun p => lev p = a), f p)
        + ∑ k ∈ Finset.range m,
            ∑ p ∈ Q.filter (fun p => lev p ∈ Ioc (u k) (u (k + 1))), f p := by
  subst ha hb
  have hle : u 0 ≤ u m := monotone_nat_of_le_succ hmono (Nat.zero_le m)
  have hcum := qs_cumulative Q lev f u hmono m
  have hIoc := qs_mass_Ioc Q lev f hle
  have hbridge := qs_mass_bridge Q lev f hle
  have hcell : ∑ p ∈ Q.filter (fun p => lev p ∈ Ioc (u 0) (u m)), f p
      = ∑ k ∈ Finset.range m,
          ∑ p ∈ Q.filter (fun p => lev p ∈ Ioc (u k) (u (k + 1))), f p := by
    rw [hIoc, hcum]
    ring
  rw [hbridge, hcell]
  ring



/-! ## Quantitative Mertens, uniform over the interval -/

/-- Quantitative Mertens: the reciprocal mass over a closed level interval `[a,b]` is within
`4 / (a log N) + 2 / N^a` of the log length. -/
private theorem qs_mertens_bound {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) (hb1 : b ≤ 1)
    {N : ℕ} (hN : 2 ≤ N) (hNa : 2 ≤ (N : ℝ) ^ a) :
    |prcMertens a b N - (log b - log a)| ≤ 4 / (a * log (N : ℝ)) + 2 / (N : ℝ) ^ a := by
  have hL : 0 < log (N : ℝ) := log_pos (by exact_mod_cast (by omega : 1 < N))
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast (by omega : 1 ≤ N)
  have hlya : log ((N : ℝ) ^ a) = a * log N := log_rpow hN0 a
  have hlyb : log ((N : ℝ) ^ b) = b * log N := log_rpow hN0 b
  have hyx : (N : ℝ) ^ a ≤ (N : ℝ) ^ b := rpow_le_rpow_of_exponent_le hN1 hab
  have hxN : (N : ℝ) ^ b ≤ N := by
    calc (N : ℝ) ^ b ≤ (N : ℝ) ^ (1 : ℝ) := rpow_le_rpow_of_exponent_le hN1 hb1
      _ = N := rpow_one _
  have hMB := LeanLab.AlmostPrimes.Decomp1528b.mertens2_block hNa hyx
  have hlogdiff : log (log ((N : ℝ) ^ b)) - log (log ((N : ℝ) ^ a)) = log b - log a := by
    rw [hlyb, hlya, log_mul (ha.trans_le hab).ne' hL.ne', log_mul ha.ne' hL.ne']; ring
  rw [hlogdiff, hlya] at hMB
  set y : ℝ := (N : ℝ) ^ a with hy
  set x : ℝ := (N : ℝ) ^ b with hx
  set G := (Finset.Ioc ⌊y⌋₊ ⌊x⌋₊).filter Nat.Prime with hG
  set F := (Finset.range (N + 1)).filter
      (fun p : ℕ => p.Prime ∧ log (p : ℝ) / log N ∈ Icc a b) with hF
  have hGF : G ⊆ F := by
    intro p hp
    simp only [G, F, Finset.mem_filter, Finset.mem_Ioc, Finset.mem_range, Set.mem_Icc] at hp ⊢
    obtain ⟨⟨h1, h2⟩, hpp⟩ := hp
    have hp1 : y < p := (Nat.floor_lt (by linarith)).mp h1
    have hp2 : (p : ℝ) ≤ x := (Nat.le_floor_iff (by linarith)).mp h2
    have hpN : (p : ℝ) ≤ N := hp2.trans hxN
    exact ⟨Nat.lt_succ_of_le (by exact_mod_cast hpN), hpp,
      (prc_rpow_le_iff hN hpp.pos a).mp hp1.le,
      (prc_le_rpow_iff hN hpp.pos b).mp hp2⟩
  have hFG : F \ G ⊆ {⌈y⌉₊} := by
    intro p hp
    rw [Finset.mem_sdiff] at hp
    obtain ⟨hpF, hpG⟩ := hp
    simp only [G, F, Finset.mem_filter, Finset.mem_Ioc, Finset.mem_range,
      Set.mem_Icc] at hpF hpG
    obtain ⟨-, hpp, h1, h2⟩ := hpF
    have hp1 : y ≤ p := (prc_rpow_le_iff hN hpp.pos a).mpr h1
    have hp2 : (p : ℝ) ≤ x := (prc_le_rpow_iff hN hpp.pos b).mpr h2
    have h2' : p ≤ ⌊x⌋₊ := Nat.le_floor hp2
    have h3 : ¬ ⌊y⌋₊ < p := fun h => hpG ⟨⟨h, h2'⟩, hpp⟩
    have h4 : (p : ℝ) ≤ y := (Nat.le_floor_iff (by linarith)).mp (not_lt.mp h3)
    have hpy : (p : ℝ) = y := le_antisymm h4 hp1
    rw [Finset.mem_singleton, ← hpy, Nat.ceil_natCast]
  have hsum : prcMertens a b N = ∑ p ∈ G, 1 / (p : ℝ) + ∑ p ∈ F \ G, 1 / (p : ℝ) := by
    rw [add_comm, Finset.sum_sdiff hGF]; rfl
  have hE0 : 0 ≤ ∑ p ∈ F \ G, 1 / (p : ℝ) := Finset.sum_nonneg fun _ _ => by positivity
  have hE1 : ∑ p ∈ F \ G, 1 / (p : ℝ) ≤ 1 / y := by
    calc ∑ p ∈ F \ G, 1 / (p : ℝ) ≤ ∑ p ∈ ({⌈y⌉₊} : Finset ℕ), 1 / (p : ℝ) :=
          Finset.sum_le_sum_of_subset_of_nonneg hFG (fun _ _ _ => by positivity)
      _ = 1 / (⌈y⌉₊ : ℝ) := Finset.sum_singleton _ _
      _ ≤ 1 / y := one_div_le_one_div_of_le (by linarith) (Nat.le_ceil y)
  have hrec : prcMertens a b N - (log b - log a)
      = (∑ p ∈ G, 1 / (p : ℝ) - (log b - log a)) + ∑ p ∈ F \ G, 1 / (p : ℝ) := by
    rw [hsum]; ring
  rw [hrec]
  have h1 : |∑ p ∈ G, 1 / (p : ℝ) - (log b - log a)| ≤ 4 / (a * log (N : ℝ)) := hMB
  have h2 : |∑ p ∈ F \ G, 1 / (p : ℝ)| ≤ 1 / y := by
    rw [abs_of_nonneg hE0]; exact hE1
  have h3 : 4 / (a * log (N : ℝ)) + 1 / y ≤ 4 / (a * log (N : ℝ)) + 2 / (N : ℝ) ^ a := by
    have hyv : y = (N : ℝ) ^ a := rfl
    rw [hyv]
    have hk : (0 : ℝ) < 1 / (N : ℝ) ^ a := by positivity
    have e1 : (1 : ℝ) / (N : ℝ) ^ a = 1 * (1 / (N : ℝ) ^ a) := by ring
    have e2 : (2 : ℝ) / (N : ℝ) ^ a = 2 * (1 / (N : ℝ) ^ a) := by ring
    linarith
  calc |(∑ p ∈ G, 1 / (p : ℝ) - (log b - log a)) + ∑ p ∈ F \ G, 1 / (p : ℝ)|
      ≤ |∑ p ∈ G, 1 / (p : ℝ) - (log b - log a)| + |∑ p ∈ F \ G, 1 / (p : ℝ)| :=
        abs_add_le _ _
    _ ≤ 4 / (a * log (N : ℝ)) + 1 / y := add_le_add h1 h2
    _ ≤ 4 / (a * log (N : ℝ)) + 2 / (N : ℝ) ^ a := h3

/-- The mass at a single level is at most `N` to minus that level. -/
private theorem qs_atom_le {N : ℕ} (hN : 2 ≤ N) {a : ℝ} (ha : 0 < a) (ha1 : a ≤ 1) :
    ∑ p ∈ ((Finset.range (N + 1)).filter Nat.Prime).filter
        (fun p : ℕ => log (p : ℝ) / log N = a), 1 / (p : ℝ) ≤ 1 / (N : ℝ) ^ a :=
  qs_level_mass_le hN ha ha1

/-- Uniform quantitative mass bound: for every interval of levels `[a,b]` inside `[m,1]` the
half open reciprocal mass is within `e` of the log length, once `N` is large. -/
private theorem qs_mass_uniform {m : ℝ} (hm : 0 < m) {e : ℝ} (he : 0 < e) :
    ∀ᶠ N : ℕ in atTop, ∀ a b : ℝ, m ≤ a → a ≤ b → b ≤ 1 →
      |(∑ p ∈ ((Finset.range (N + 1)).filter Nat.Prime).filter
          (fun p : ℕ => log (p : ℝ) / log N ∈ Ioc a b), 1 / (p : ℝ))
        - (log b - log a)| ≤ e := by
  have hN2 : ∀ᶠ N : ℕ in atTop, 2 ≤ N := eventually_ge_atTop 2
  have hNa : ∀ᶠ N : ℕ in atTop, 2 ≤ (N : ℝ) ^ m :=
    ((tendsto_rpow_atTop hm).comp tendsto_natCast_atTop_atTop).eventually
      (eventually_ge_atTop 2)
  have hsmall : ∀ᶠ N : ℕ in atTop, 4 / (m * log (N : ℝ)) + 3 / (N : ℝ) ^ m ≤ e := by
    have hLt : Tendsto (fun N : ℕ => log (N : ℝ)) atTop atTop :=
      Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
    have h1 : Tendsto (fun N : ℕ => 4 / (m * log (N : ℝ))) atTop (𝓝 0) := by
      have h0 : Tendsto (fun N : ℕ => m * log (N : ℝ)) atTop atTop :=
        hLt.const_mul_atTop hm
      have h := (h0.inv_tendsto_atTop).const_mul 4
      simpa [div_eq_mul_inv] using h
    have h2 : Tendsto (fun N : ℕ => 3 / (N : ℝ) ^ m) atTop (𝓝 0) := by
      have h0 : Tendsto (fun N : ℕ => ((N : ℝ) ^ m)⁻¹) atTop (𝓝 0) :=
        ((tendsto_rpow_atTop hm).comp tendsto_natCast_atTop_atTop).inv_tendsto_atTop
      have h := h0.const_mul 3
      simpa [div_eq_mul_inv] using h
    have h3 : Tendsto (fun N : ℕ => 4 / (m * log (N : ℝ)) + 3 / (N : ℝ) ^ m) atTop (𝓝 0) := by
      simpa using h1.add h2
    exact h3.eventually (eventually_le_nhds (by linarith))
  filter_upwards [hN2, hNa, hsmall] with N hN hNa' hsm
  intro a b hma hab hb1
  have ha : 0 < a := lt_of_lt_of_le hm hma
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast (by omega : 1 ≤ N)
  have ha1 : a ≤ 1 := hab.trans hb1
  have hNaN : 2 ≤ (N : ℝ) ^ a := le_trans hNa' (rpow_le_rpow_of_exponent_le hN1 hma)
  have hpe := qs_mertens_bound ha hab hb1 hN hNaN
  have hbridge := qs_mass_bridge ((Finset.range (N + 1)).filter Nat.Prime)
    (fun p => log (p : ℝ) / log N) (fun p => 1 / (p : ℝ)) hab
  have hsplit : prcMertens a b N
      = (∑ p ∈ ((Finset.range (N + 1)).filter Nat.Prime).filter
          (fun p : ℕ => log (p : ℝ) / log N ∈ Ioc a b), 1 / (p : ℝ))
        + ∑ p ∈ ((Finset.range (N + 1)).filter Nat.Prime).filter
          (fun p : ℕ => log (p : ℝ) / log N = a), 1 / (p : ℝ) := by
    rw [prcMertens, ← Finset.filter_filter]
    exact hbridge
  have hatom : ∑ p ∈ ((Finset.range (N + 1)).filter Nat.Prime).filter
      (fun p : ℕ => log (p : ℝ) / log N = a), 1 / (p : ℝ) ≤ 1 / (N : ℝ) ^ m := by
    refine (qs_atom_le hN ha ha1).trans ?_
    have hpm : (0 : ℝ) < (N : ℝ) ^ m := Real.rpow_pos_of_pos hN0 m
    have hle : (N : ℝ) ^ m ≤ (N : ℝ) ^ a := rpow_le_rpow_of_exponent_le hN1 hma
    exact one_div_le_one_div_of_le hpm hle
  have hatom0 : 0 ≤ ∑ p ∈ ((Finset.range (N + 1)).filter Nat.Prime).filter
      (fun p : ℕ => log (p : ℝ) / log N = a), 1 / (p : ℝ) :=
    Finset.sum_nonneg fun _ _ => by positivity
  have hpe' : |(∑ p ∈ ((Finset.range (N + 1)).filter Nat.Prime).filter
        (fun p : ℕ => log (p : ℝ) / log N ∈ Ioc a b), 1 / (p : ℝ))
      + (∑ p ∈ ((Finset.range (N + 1)).filter Nat.Prime).filter
          (fun p : ℕ => log (p : ℝ) / log N = a), 1 / (p : ℝ)) - (log b - log a)|
      ≤ 4 / (a * log (N : ℝ)) + 2 / (N : ℝ) ^ a := by
    rw [← hsplit]; exact hpe
  have hdist : (∑ p ∈ ((Finset.range (N + 1)).filter Nat.Prime).filter
        (fun p : ℕ => log (p : ℝ) / log N ∈ Ioc a b), 1 / (p : ℝ))
      - (log b - log a)
      = ((∑ p ∈ ((Finset.range (N + 1)).filter Nat.Prime).filter
        (fun p : ℕ => log (p : ℝ) / log N ∈ Ioc a b), 1 / (p : ℝ))
      + (∑ p ∈ ((Finset.range (N + 1)).filter Nat.Prime).filter
          (fun p : ℕ => log (p : ℝ) / log N = a), 1 / (p : ℝ)) - (log b - log a))
      - ∑ p ∈ ((Finset.range (N + 1)).filter Nat.Prime).filter
          (fun p : ℕ => log (p : ℝ) / log N = a), 1 / (p : ℝ) := by ring
  have h4 : |(∑ p ∈ ((Finset.range (N + 1)).filter Nat.Prime).filter
        (fun p : ℕ => log (p : ℝ) / log N ∈ Ioc a b), 1 / (p : ℝ))
      - (log b - log a)| ≤ 4 / (a * log (N : ℝ)) + 2 / (N : ℝ) ^ a + 1 / (N : ℝ) ^ m := by
    rw [hdist]
    have hsp := abs_sub_le ((∑ p ∈ ((Finset.range (N + 1)).filter Nat.Prime).filter
        (fun p : ℕ => log (p : ℝ) / log N ∈ Ioc a b), 1 / (p : ℝ))
      + (∑ p ∈ ((Finset.range (N + 1)).filter Nat.Prime).filter
          (fun p : ℕ => log (p : ℝ) / log N = a), 1 / (p : ℝ)) - (log b - log a)) 0
      (∑ p ∈ ((Finset.range (N + 1)).filter Nat.Prime).filter
          (fun p : ℕ => log (p : ℝ) / log N = a), 1 / (p : ℝ))
    simp only [sub_zero, zero_sub, abs_neg] at hsp
    have hS : |(∑ p ∈ ((Finset.range (N + 1)).filter Nat.Prime).filter
        (fun p : ℕ => log (p : ℝ) / log N = a), 1 / (p : ℝ))| ≤ 1 / (N : ℝ) ^ m := by
      rw [abs_of_nonneg hatom0]; exact hatom
    linarith [hsp, hpe', hS]
  have h5 : 4 / (a * log (N : ℝ)) ≤ 4 / (m * log (N : ℝ)) := by
    have hL : 0 < log (N : ℝ) := log_pos (by exact_mod_cast (by omega : 1 < N))
    have hb : (0 : ℝ) < m * log (N : ℝ) := mul_pos hm hL
    have hc : m * log (N : ℝ) ≤ a * log (N : ℝ) := by nlinarith [hL, hm, hma]
    exact div_le_div_of_nonneg_left (by norm_num) hb hc
  have h6 : 2 / (N : ℝ) ^ a ≤ 2 / (N : ℝ) ^ m := by
    have hpm : (0 : ℝ) < (N : ℝ) ^ m := Real.rpow_pos_of_pos hN0 m
    have hle : (N : ℝ) ^ m ≤ (N : ℝ) ^ a := rpow_le_rpow_of_exponent_le hN1 hma
    exact div_le_div_of_nonneg_left (by norm_num) hpm hle
  have h7 : 2 / (N : ℝ) ^ a + 1 / (N : ℝ) ^ m ≤ 3 / (N : ℝ) ^ m := by
    have hkey := h6
    have e : (3 : ℝ) / (N : ℝ) ^ m = 2 / (N : ℝ) ^ m + 1 / (N : ℝ) ^ m := by ring
    linarith
  linarith [h4, h5, h7, hsm]


/-! ## The tube over a compact parameter set -/

/-- The tube over a compact parameter set, cut out by continuous curves, is compact. -/
private theorem qs_tube_compact {K : Set (ℝ × ℝ × ℝ × ℝ)}
    {lo hi : ℝ × ℝ × ℝ × ℝ → ℝ}
    (hK : IsCompact K) (hlo : ContinuousOn lo K) (hhi : ContinuousOn hi K)
    (hr : ∀ θ ∈ K, 0 ≤ lo θ ∧ lo θ ≤ hi θ ∧ hi θ ≤ 1) :
    IsCompact {p : (ℝ × ℝ × ℝ × ℝ) × ℝ | p.1 ∈ K ∧ p.2 ∈ Icc (lo p.1) (hi p.1)} := by
  have hs : IsClosed (K ×ˢ (univ : Set ℝ)) := hK.isClosed.prod isClosed_univ
  have hf : ContinuousOn (fun p : (ℝ × ℝ × ℝ × ℝ) × ℝ => (lo p.1, p.2, hi p.1))
      (K ×ˢ univ) := by
    have h1 : ContinuousOn (fun p : (ℝ × ℝ × ℝ × ℝ) × ℝ => lo p.1) (K ×ˢ univ) :=
      hlo.comp continuousOn_fst (fun p hp => hp.1)
    have h2 : ContinuousOn (fun p : (ℝ × ℝ × ℝ × ℝ) × ℝ => hi p.1) (K ×ˢ univ) :=
      hhi.comp continuousOn_fst (fun p hp => hp.1)
    exact h1.prodMk (continuousOn_snd.prodMk h2)
  have ht : IsClosed {y : ℝ × ℝ × ℝ | y.1 ≤ y.2.1 ∧ y.2.1 ≤ y.2.2} :=
    (isClosed_le continuous_fst (continuous_fst.comp continuous_snd)).inter
      (isClosed_le (continuous_fst.comp continuous_snd) (continuous_snd.comp continuous_snd))
  have hcl := hf.preimage_isClosed_of_isClosed hs ht
  refine (hK.prod (isCompact_Icc (a := (0 : ℝ)) (b := 1))).of_isClosed_subset ?_ ?_
  · convert hcl using 1
    ext p
    simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_prod, Set.mem_univ, and_true,
      Set.mem_preimage, Set.mem_Icc]
  · rintro ⟨θ, u⟩ ⟨hθ, hu⟩
    exact ⟨hθ, (hr θ hθ).1.trans hu.1, hu.2.trans (hr θ hθ).2.2⟩

/-- One modulus in the integrated variable, uniform over the whole compact parameter set: on
the tube the weight moves by at most `e` when the last coordinate moves by at most `δ`. -/
private theorem qs_tube_osc {K : Set (ℝ × ℝ × ℝ × ℝ)} {lo hi : ℝ × ℝ × ℝ × ℝ → ℝ}
    {Φ : (ℝ × ℝ × ℝ × ℝ) × ℝ → ℝ}
    (hK : IsCompact K) (hlo : ContinuousOn lo K) (hhi : ContinuousOn hi K)
    (hr : ∀ θ ∈ K, 0 ≤ lo θ ∧ lo θ ≤ hi θ ∧ hi θ ≤ 1)
    (hΦ : ContinuousOn Φ {p : (ℝ × ℝ × ℝ × ℝ) × ℝ | p.1 ∈ K ∧ p.2 ∈ Icc (lo p.1) (hi p.1)})
    {e : ℝ} (he : 0 < e) :
    ∃ δ > 0, ∀ θ ∈ K, ∀ x ∈ Icc (lo θ) (hi θ), ∀ y ∈ Icc (lo θ) (hi θ),
      |x - y| ≤ δ → |Φ (θ, x) - Φ (θ, y)| ≤ e := by
  have hc := qs_tube_compact hK hlo hhi hr
  have huc : UniformContinuousOn Φ
      {p : (ℝ × ℝ × ℝ × ℝ) × ℝ | p.1 ∈ K ∧ p.2 ∈ Icc (lo p.1) (hi p.1)} :=
    hc.uniformContinuousOn_of_continuous hΦ
  rw [Metric.uniformContinuousOn_iff] at huc
  obtain ⟨δ, hδ, h⟩ := huc e he
  refine ⟨δ / 2, by linarith, fun θ hθ x hx y hy hxy => ?_⟩
  have h1 : (θ, x) ∈ {p : (ℝ × ℝ × ℝ × ℝ) × ℝ | p.1 ∈ K ∧ p.2 ∈ Icc (lo p.1) (hi p.1)} :=
    ⟨hθ, hx⟩
  have h2 : (θ, y) ∈ {p : (ℝ × ℝ × ℝ × ℝ) × ℝ | p.1 ∈ K ∧ p.2 ∈ Icc (lo p.1) (hi p.1)} :=
    ⟨hθ, hy⟩
  have hd : dist (θ, x) (θ, y) = |x - y| := by
    simp [Prod.dist_eq, Real.dist_eq]
  have hlt : dist (θ, x) (θ, y) < δ := by rw [hd]; linarith
  have hstep := h (θ, x) h1 (θ, y) h2 hlt
  rw [Real.dist_eq] at hstep
  exact hstep.le

/-- A continuous weight on the compact tube is uniformly bounded there. -/
private theorem qs_tube_bound {K : Set (ℝ × ℝ × ℝ × ℝ)} {lo hi : ℝ × ℝ × ℝ × ℝ → ℝ}
    {Φ : (ℝ × ℝ × ℝ × ℝ) × ℝ → ℝ}
    (hK : IsCompact K) (hlo : ContinuousOn lo K) (hhi : ContinuousOn hi K)
    (hr : ∀ θ ∈ K, 0 ≤ lo θ ∧ lo θ ≤ hi θ ∧ hi θ ≤ 1)
    (hΦ : ContinuousOn Φ {p : (ℝ × ℝ × ℝ × ℝ) × ℝ | p.1 ∈ K ∧ p.2 ∈ Icc (lo p.1) (hi p.1)}) :
    ∃ Mb : ℝ, 0 ≤ Mb ∧
      ∀ p ∈ {p : (ℝ × ℝ × ℝ × ℝ) × ℝ | p.1 ∈ K ∧ p.2 ∈ Icc (lo p.1) (hi p.1)},
        |Φ p| ≤ Mb := by
  have hc := qs_tube_compact hK hlo hhi hr
  obtain ⟨C, hC⟩ := hc.exists_bound_of_continuousOn hΦ
  refine ⟨max C 0, le_max_right _ _, fun p hp => ?_⟩
  have h1 : ‖Φ p‖ ≤ C := hC p hp
  calc |Φ p| = ‖Φ p‖ := (Real.norm_eq_abs _).symm
    _ ≤ C := h1
    _ ≤ max C 0 := le_max_left _ _

/-! ## Unfolding the four variable closed region as an iterated sum -/

/-- The filtered four fold product is the iterated filtered sum over the chained
predicates. -/
private theorem qs_nest4 (S : Finset ℕ) (P1 : ℕ → Prop) (P2 P3 P4 : ℕ → ℕ → Prop)
    [DecidablePred P1] [DecidableRel P2] [DecidableRel P3] [DecidableRel P4]
    (G : ℕ → ℕ → ℕ → ℕ → ℝ) :
    ∑ q ∈ (S ×ˢ S ×ˢ S ×ˢ S).filter (fun q => P1 q.1 ∧ P2 q.1 q.2.1 ∧
        P3 q.2.1 q.2.2.1 ∧ P4 q.2.2.1 q.2.2.2), G q.1 q.2.1 q.2.2.1 q.2.2.2
      = ∑ p1 ∈ S.filter P1, ∑ p2 ∈ S.filter (P2 p1), ∑ p3 ∈ S.filter (P3 p2),
          ∑ p4 ∈ S.filter (P4 p3), G p1 p2 p3 p4 := by
  classical
  -- pull one condition out of a sum: `X` does not involve the summation variable
  have cell : ∀ (R : ℕ → ℕ → Prop) [DecidableRel R] (X : Prop) [Decidable X] (q : ℕ)
      (Z : ℕ → ℝ),
      (∑ y ∈ S, (if (X ∧ R q y) then Z y else 0))
        = if X then ∑ y ∈ S.filter (R q), Z y else 0 := by
    intro R _ X _ q Z
    by_cases hX : X
    · rw [if_pos hX, Finset.sum_filter]
      refine Finset.sum_congr rfl fun y _ => ?_
      by_cases hR : R q y
      · rw [if_pos (by exact ⟨hX, hR⟩), if_pos hR]
      · rw [if_neg (fun h => hR h.2), if_neg hR]
    · rw [if_neg hX]
      exact Finset.sum_eq_zero fun y _ => if_neg (fun h => hX h.1)
  -- the flat form
  have hL : (∑ q ∈ (S ×ˢ S ×ˢ S ×ˢ S).filter (fun q => P1 q.1 ∧ P2 q.1 q.2.1 ∧
        P3 q.2.1 q.2.2.1 ∧ P4 q.2.2.1 q.2.2.2), G q.1 q.2.1 q.2.2.1 q.2.2.2)
      = ∑ p1 ∈ S, ∑ p2 ∈ S, ∑ p3 ∈ S, ∑ p4 ∈ S,
          (if (((P1 p1 ∧ P2 p1 p2) ∧ P3 p2 p3) ∧ P4 p3 p4) then G p1 p2 p3 p4 else 0) := by
    rw [Finset.sum_filter]
    simp only [Finset.sum_product]
    refine Finset.sum_congr rfl fun p1 _ => Finset.sum_congr rfl fun p2 _ =>
      Finset.sum_congr rfl fun p3 _ => Finset.sum_congr rfl fun p4 _ => ?_
    exact if_congr ⟨fun h => ⟨⟨⟨h.1, h.2.1⟩, h.2.2.1⟩, h.2.2.2⟩,
      fun h => ⟨h.1.1.1, h.1.1.2, h.1.2, h.2⟩⟩ rfl rfl
  -- peel the four levels from the inside out
  have h4 : ∀ p1 p2 p3, (∑ p4 ∈ S,
        (if (((P1 p1 ∧ P2 p1 p2) ∧ P3 p2 p3) ∧ P4 p3 p4) then G p1 p2 p3 p4 else 0))
      = if ((P1 p1 ∧ P2 p1 p2) ∧ P3 p2 p3) then
          ∑ p4 ∈ S.filter (P4 p3), G p1 p2 p3 p4 else 0 := by
    intro p1 p2 p3
    exact cell P4 ((P1 p1 ∧ P2 p1 p2) ∧ P3 p2 p3) p3 (fun p4 => G p1 p2 p3 p4)
  have h3 : ∀ p1 p2, (∑ p3 ∈ S, ∑ p4 ∈ S,
        (if (((P1 p1 ∧ P2 p1 p2) ∧ P3 p2 p3) ∧ P4 p3 p4) then G p1 p2 p3 p4 else 0))
      = if (P1 p1 ∧ P2 p1 p2) then
          ∑ p3 ∈ S.filter (P3 p2), ∑ p4 ∈ S.filter (P4 p3), G p1 p2 p3 p4 else 0 := by
    intro p1 p2
    rw [show (∑ p3 ∈ S, ∑ p4 ∈ S,
        (if (((P1 p1 ∧ P2 p1 p2) ∧ P3 p2 p3) ∧ P4 p3 p4) then G p1 p2 p3 p4 else 0))
        = ∑ p3 ∈ S, (if ((P1 p1 ∧ P2 p1 p2) ∧ P3 p2 p3) then
            ∑ p4 ∈ S.filter (P4 p3), G p1 p2 p3 p4 else 0) from
      Finset.sum_congr rfl fun p3 _ => h4 p1 p2 p3]
    exact cell P3 (P1 p1 ∧ P2 p1 p2) p2
      (fun p3 => ∑ p4 ∈ S.filter (P4 p3), G p1 p2 p3 p4)
  have h2 : ∀ p1, (∑ p2 ∈ S, ∑ p3 ∈ S, ∑ p4 ∈ S,
        (if (((P1 p1 ∧ P2 p1 p2) ∧ P3 p2 p3) ∧ P4 p3 p4) then G p1 p2 p3 p4 else 0))
      = if P1 p1 then
          ∑ p2 ∈ S.filter (P2 p1), ∑ p3 ∈ S.filter (P3 p2),
            ∑ p4 ∈ S.filter (P4 p3), G p1 p2 p3 p4 else 0 := by
    intro p1
    rw [show (∑ p2 ∈ S, ∑ p3 ∈ S, ∑ p4 ∈ S,
        (if (((P1 p1 ∧ P2 p1 p2) ∧ P3 p2 p3) ∧ P4 p3 p4) then G p1 p2 p3 p4 else 0))
        = ∑ p2 ∈ S, (if (P1 p1 ∧ P2 p1 p2) then
            ∑ p3 ∈ S.filter (P3 p2), ∑ p4 ∈ S.filter (P4 p3), G p1 p2 p3 p4 else 0) from
      Finset.sum_congr rfl fun p2 _ => h3 p1 p2]
    exact cell P2 (P1 p1) p1
      (fun p2 => ∑ p3 ∈ S.filter (P3 p2), ∑ p4 ∈ S.filter (P4 p3), G p1 p2 p3 p4)
  have hR : (∑ p1 ∈ S, ∑ p2 ∈ S, ∑ p3 ∈ S, ∑ p4 ∈ S,
        (if (((P1 p1 ∧ P2 p1 p2) ∧ P3 p2 p3) ∧ P4 p3 p4) then G p1 p2 p3 p4 else 0))
      = ∑ p1 ∈ S.filter P1, ∑ p2 ∈ S.filter (P2 p1), ∑ p3 ∈ S.filter (P3 p2),
          ∑ p4 ∈ S.filter (P4 p3), G p1 p2 p3 p4 := by
    rw [show (∑ p1 ∈ S, ∑ p2 ∈ S, ∑ p3 ∈ S, ∑ p4 ∈ S,
        (if (((P1 p1 ∧ P2 p1 p2) ∧ P3 p2 p3) ∧ P4 p3 p4) then G p1 p2 p3 p4 else 0))
        = ∑ p1 ∈ S, (if P1 p1 then
            ∑ p2 ∈ S.filter (P2 p1), ∑ p3 ∈ S.filter (P3 p2),
              ∑ p4 ∈ S.filter (P4 p3), G p1 p2 p3 p4 else 0) from
      Finset.sum_congr rfl fun p1 _ => h2 p1]
    rw [Finset.sum_filter]
  rw [hL, hR]


/-! ## The one stage of the four variable Riemann sum, uniform over the parameter set -/

/-- The per point staircase: for one parameter `θ`, the prime reciprocal sum of the weighted
levels against the length measure is within the explicit uniform error of the integral. -/
private theorem qs_stage_pt {K : Set (ℝ × ℝ × ℝ × ℝ)} {lo hi : ℝ × ℝ × ℝ × ℝ → ℝ}
    {m Lb M e1 δ emass εA : ℝ} {M0 : ℕ} {N : ℕ}
    {A : (ℝ × ℝ × ℝ × ℝ) × ℝ → ℝ} {Ψ : (ℝ × ℝ × ℝ × ℝ) × ℝ → ℝ}
    {θ : ℝ × ℝ × ℝ × ℝ}
    (hm0 : 0 < m) (hMnn : 0 ≤ M) (hloθ : m ≤ lo θ) (hlh : lo θ ≤ hi θ) (hhi1 : hi θ ≤ 1)
    (hLbθ : log (hi θ) - log (lo θ) ≤ Lb)
    (hM0pos : 0 < M0) (hM0w : (1 - m) / (M0 : ℝ) ≤ δ) (hδ0 : 0 < δ)
    (he1nn : 0 ≤ e1) (hemasspos : 0 < emass) (hN : 2 ≤ N) (hεA : 0 ≤ εA)
    (hcont : ContinuousOn (fun u : ℝ => Ψ (θ, u)) (Icc (lo θ) (hi θ)))
    (hosc : ∀ x ∈ Icc (lo θ) (hi θ), ∀ y ∈ Icc (lo θ) (hi θ),
      |x - y| ≤ δ → |Ψ (θ, x) - Ψ (θ, y)| ≤ e1)
    (hMΨ : ∀ x ∈ Icc (lo θ) (hi θ), |Ψ (θ, x)| ≤ M)
    (hAconv : ∀ x ∈ Icc (lo θ) (hi θ), |A (θ, x) - Ψ (θ, x)| ≤ εA)
    (hmass : ∀ x y : ℝ, m ≤ x → x ≤ y → y ≤ 1 →
      |(∑ p ∈ ((Finset.range (N + 1)).filter Nat.Prime).filter
          (fun p : ℕ => log (p : ℝ) / log N ∈ Ioc x y), 1 / (p : ℝ))
        - (log y - log x)| ≤ emass) :
    |(∑ p ∈ ((Finset.range (N + 1)).filter Nat.Prime).filter
        (fun p : ℕ => log (p : ℝ) / log N ∈ Icc (lo θ) (hi θ)),
        A (θ, log (p : ℝ) / log N) / (p : ℝ))
      - ∫ u in lo θ..hi θ, Ψ (θ, u) / u|
      ≤ εA * (Lb + emass + 1) + M / (N : ℝ) ^ m + e1 * (Lb + (M0 : ℝ) * emass)
        + (M0 : ℝ) * (M * emass) + e1 * Lb := by
  classical
  set c : ℝ := lo θ with hcdef
  set d : ℝ := hi θ with hddef
  set Q : Finset ℕ := (Finset.range (N + 1)).filter Nat.Prime with hQdef
  set lev : ℕ → ℝ := fun p => log (p : ℝ) / log N with hlevdef
  have hc0 : 0 < c := lt_of_lt_of_le hm0 hloθ
  have hL : 0 < log (N : ℝ) := log_pos (by exact_mod_cast (by omega : 1 < N))
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hNm1 : (1 : ℝ) ≤ (N : ℝ) ^ m :=
    Real.one_le_rpow (by exact_mod_cast (by omega : 0 < N)) hm0.le
  -- the prime reciprocal mass of the whole level interval
  have hIccmass : (∑ p ∈ Q.filter (fun p => lev p ∈ Icc c d), 1 / (p : ℝ))
      ≤ Lb + emass + 1 := by
    have hb := qs_mass_bridge Q lev (fun p => 1 / (p : ℝ)) hlh
    have hioc := hmass c d hloθ hlh hhi1
    have hatom : (∑ p ∈ Q.filter (fun p => lev p = c), 1 / (p : ℝ)) ≤ 1 / (N : ℝ) ^ m := by
      have h1 : (∑ p ∈ Q.filter (fun p => lev p = c), 1 / (p : ℝ)) ≤ 1 / (N : ℝ) ^ c :=
        qs_level_mass_le hN hc0 (hlh.trans hhi1)
      refine h1.trans ?_
      exact one_div_le_one_div_of_le (Real.rpow_pos_of_pos hN0 m)
        (rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ N)) hloθ)
    have h2 : (∑ p ∈ Q.filter (fun p => lev p ∈ Ioc c d), 1 / (p : ℝ))
        ≤ (log d - log c) + emass := by
      linarith [(abs_le.mp hioc).2]
    have h3 : log d - log c ≤ Lb := hLbθ
    have h4 : 1 / (N : ℝ) ^ m ≤ 1 := by
      rw [div_le_one (Real.rpow_pos_of_pos hN0 m)]; exact hNm1
    linarith
  -- the difference between `A` and `Ψ` on the whole level interval
  have hAdiff : |(∑ p ∈ Q.filter (fun p => lev p ∈ Icc c d), A (θ, lev p) / (p : ℝ))
      - ∑ p ∈ Q.filter (fun p => lev p ∈ Icc c d), Ψ (θ, lev p) / (p : ℝ)|
      ≤ εA * (Lb + emass + 1) := by
    have hsub : (∑ p ∈ Q.filter (fun p => lev p ∈ Icc c d), A (θ, lev p) / (p : ℝ))
        - ∑ p ∈ Q.filter (fun p => lev p ∈ Icc c d), Ψ (θ, lev p) / (p : ℝ)
        = ∑ p ∈ Q.filter (fun p => lev p ∈ Icc c d),
            (A (θ, lev p) - Ψ (θ, lev p)) / (p : ℝ) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun p _ => ?_
      ring
    rw [hsub]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have hterm : ∀ p ∈ Q.filter (fun p => lev p ∈ Icc c d),
        |(A (θ, lev p) - Ψ (θ, lev p)) / (p : ℝ)| ≤ εA * (1 / (p : ℝ)) := by
      intro p hp
      obtain ⟨hpQ, hpv⟩ := Finset.mem_filter.mp hp
      have hpP : p.Prime := (Finset.mem_filter.mp hpQ).2
      have hp0 : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hpP.pos
      have h1 : |A (θ, lev p) - Ψ (θ, lev p)| ≤ εA := hAconv (lev p) hpv
      rw [abs_div, abs_of_pos hp0]
      calc |A (θ, lev p) - Ψ (θ, lev p)| / (p : ℝ) ≤ εA / (p : ℝ) :=
            div_le_div_of_nonneg_right h1 hp0.le
        _ = εA * (1 / (p : ℝ)) := by ring
    calc ∑ p ∈ Q.filter (fun p => lev p ∈ Icc c d),
          |(A (θ, lev p) - Ψ (θ, lev p)) / (p : ℝ)|
        ≤ ∑ p ∈ Q.filter (fun p => lev p ∈ Icc c d), εA * (1 / (p : ℝ)) :=
          Finset.sum_le_sum hterm
      _ = εA * ∑ p ∈ Q.filter (fun p => lev p ∈ Icc c d), 1 / (p : ℝ) := by
          rw [Finset.mul_sum]
      _ ≤ εA * (Lb + emass + 1) :=
          mul_le_mul_of_nonneg_left hIccmass hεA
  -- the staircase of `Ψ`
  set ratio : ℝ := (d - c) / (M0 : ℝ) with hratiodef
  have hM0R : (0 : ℝ) < (M0 : ℝ) := by exact_mod_cast hM0pos
  have hratio0 : 0 ≤ ratio := div_nonneg (by linarith) hM0R.le
  set u : ℕ → ℝ := fun k => c + (k : ℝ) * ratio with hudef
  have hu0 : u 0 = c := by simp [hudef]
  have huM : u M0 = d := by
    simp only [hudef, hratiodef]
    field_simp
    ring
  have hmono : ∀ k, u k ≤ u (k + 1) := by
    intro k
    simp only [hudef]
    have hkk : (((k + 1 : ℕ)) : ℝ) = (k : ℝ) + 1 := by push_cast; ring
    rw [hkk]
    nlinarith [hratio0]
  have huIcc : ∀ k ≤ M0, u k ∈ Icc c d := by
    intro k hk
    constructor
    · simp only [hudef]
      have : (0 : ℝ) ≤ (k : ℝ) * ratio := mul_nonneg (by positivity) hratio0
      linarith
    · simp only [hudef]
      have h1 : (k : ℝ) ≤ (M0 : ℝ) := by exact_mod_cast hk
      have h3 : (k : ℝ) * ratio ≤ (M0 : ℝ) * ratio :=
        mul_le_mul_of_nonneg_right h1 hratio0
      have h4 : (M0 : ℝ) * ratio = d - c := by
        rw [hratiodef]; field_simp
      linarith
  have hcellw : ∀ k, u (k + 1) - u k ≤ δ := by
    intro k
    have hmm : u (k + 1) - u k = ratio := by simp only [hudef]; push_cast; ring
    rw [hmm, hratiodef, div_le_iff₀ hM0R]
    have h1 : d - c ≤ 1 - m := by linarith
    have h2 : (M0 : ℝ) * ((1 - m) / (M0 : ℝ)) = 1 - m := by field_simp
    calc d - c ≤ 1 - m := h1
      _ = (M0 : ℝ) * ((1 - m) / (M0 : ℝ)) := h2.symm
      _ ≤ (M0 : ℝ) * δ := mul_le_mul_of_nonneg_left hM0w hM0R.le
      _ = δ * (M0 : ℝ) := by ring
  set cs : ℕ → ℝ := fun k => ∑ p ∈ Q.filter (fun p => lev p ∈ Ioc (u k) (u (k + 1))),
    Ψ (θ, lev p) / (p : ℝ) with hcsdef
  set ms : ℕ → ℝ := fun k => ∑ p ∈ Q.filter (fun p => lev p ∈ Ioc (u k) (u (k + 1))),
    1 / (p : ℝ) with hmsdef
  set lg : ℕ → ℝ := fun k => log (u (k + 1)) - log (u k) with hlgdef
  set ci : ℕ → ℝ := fun k => ∫ t in u k..u (k + 1), Ψ (θ, t) / t with hcidef
  have hmasse : ∀ k, k < M0 → |ms k - lg k| ≤ emass := by
    intro k hk
    have h1 : m ≤ u k := le_trans hloθ (huIcc k (le_of_lt hk)).1
    have h2 : u k ≤ u (k + 1) := hmono k
    have h3 : u (k + 1) ≤ 1 := (huIcc (k + 1) (Nat.succ_le_of_lt hk)).2.trans hhi1
    exact hmass (u k) (u (k + 1)) h1 h2 h3
  have hmsum : ∑ k ∈ Finset.range M0, ms k ≤ Lb + (M0 : ℝ) * emass := by
    have h := qs_mass_sum_le (u := u) (w := ms) (m := M0) (e := emass) (fun k hk => hmasse k hk)
    rw [hu0, huM] at h
    linarith
  have hlgsum : ∑ k ∈ Finset.range M0, lg k ≤ Lb := by
    have h := qs_width_telescope u M0
    rw [hu0, huM] at h
    simp only [hlgdef]
    linarith
  have hcellerr : ∀ k, k < M0 → |cs k - Ψ (θ, u (k + 1)) * lg k| ≤ e1 * ms k + M * emass := by
    intro k hk
    have hcl : u k ∈ Icc c d := huIcc k (le_of_lt hk)
    have hcr : u (k + 1) ∈ Icc c d := huIcc (k + 1) (Nat.succ_le_of_lt hk)
    have hpr : ∀ p ∈ Q.filter (fun p => lev p ∈ Ioc (u k) (u (k + 1))), p.Prime :=
      fun p hp => (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2
    exact qs_cell_error (F := fun t => Ψ (θ, t)) (c := c) (d := d) (M := M) (e1 := e1)
      (e := emass) (δ := δ) (Q := Q) (lv := lev) (u := u) (k := k) hMΨ hosc he1nn hcl hcr
      (hcellw k) hpr (hmasse k hk)
  have hcontFt : ContinuousOn (fun t => Ψ (θ, t) / t) (Icc c d) := by
    refine hcont.div continuousOn_id ?_
    intro t ht
    exact (lt_of_lt_of_le hc0 ht.1).ne'
  have hcelint : ∀ k, k < M0 → |ci k - Ψ (θ, u (k + 1)) * lg k| ≤ e1 * lg k := by
    intro k hk
    have hcl : u k ∈ Icc c d := huIcc k (le_of_lt hk)
    have hcr : u (k + 1) ∈ Icc c d := huIcc (k + 1) (Nat.succ_le_of_lt hk)
    have hpos : 0 < u k := lt_of_lt_of_le hc0 hcl.1
    exact qs_cell_integral (F := fun t => Ψ (θ, t)) (c := c) (d := d) (δ := δ) (e := e1)
      hcont hosc he1nn hcl hcr (hcellw k) (hmono k) hpos
  have hcellsum : |∑ k ∈ Finset.range M0, cs k - ∑ k ∈ Finset.range M0, ci k|
      ≤ e1 * (∑ k ∈ Finset.range M0, ms k) + ((M0 : ℝ) * (M * emass))
        + e1 * (∑ k ∈ Finset.range M0, lg k) := by
    have hstep : ∑ k ∈ Finset.range M0, cs k - ∑ k ∈ Finset.range M0, ci k
        = ∑ k ∈ Finset.range M0, (cs k - ci k) := by rw [Finset.sum_sub_distrib]
    have hb : ∀ k ∈ Finset.range M0, |cs k - ci k| ≤ e1 * ms k + M * emass + e1 * lg k := by
      intro k hk
      have hk' : k < M0 := Finset.mem_range.mp hk
      have h1 := hcellerr k hk'
      have h2 := hcelint k hk'
      have h2' : |Ψ (θ, u (k + 1)) * lg k - ci k| ≤ e1 * lg k := by
        rw [abs_sub_comm]; exact h2
      have h3 : cs k - ci k
          = (cs k - Ψ (θ, u (k + 1)) * lg k) + (Ψ (θ, u (k + 1)) * lg k - ci k) := by
        abel
      rw [h3]
      have h4 := abs_add_le (cs k - Ψ (θ, u (k + 1)) * lg k)
        (Ψ (θ, u (k + 1)) * lg k - ci k)
      linarith
    have hsum' : ∑ k ∈ Finset.range M0, (e1 * ms k + M * emass + e1 * lg k)
        = e1 * (∑ k ∈ Finset.range M0, ms k) + ((M0 : ℝ) * (M * emass))
          + e1 * (∑ k ∈ Finset.range M0, lg k) := by
      simp only [Finset.sum_add_distrib, Finset.mul_sum, Finset.sum_const, Finset.card_range,
        nsmul_eq_mul]
    calc |∑ k ∈ Finset.range M0, cs k - ∑ k ∈ Finset.range M0, ci k|
        = |∑ k ∈ Finset.range M0, (cs k - ci k)| := by rw [hstep]
      _ ≤ ∑ k ∈ Finset.range M0, |cs k - ci k| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ k ∈ Finset.range M0, (e1 * ms k + M * emass + e1 * lg k) := Finset.sum_le_sum hb
      _ = e1 * (∑ k ∈ Finset.range M0, ms k) + ((M0 : ℝ) * (M * emass))
            + e1 * (∑ k ∈ Finset.range M0, lg k) := hsum'
  have hsplit := qs_cell_split Q lev (fun p => Ψ (θ, lev p) / (p : ℝ)) u hmono M0
    (a := c) (b := d) hu0.symm huM.symm
  have hatomsum : |∑ p ∈ Q.filter (fun p => lev p = c), Ψ (θ, lev p) / (p : ℝ)|
      ≤ M / (N : ℝ) ^ m := by
    have hlev : ∀ p ∈ Q.filter (fun p => lev p = c), lev p = c :=
      fun p hp => (Finset.mem_filter.mp hp).2
    have hbound : ∀ p ∈ Q.filter (fun p => lev p = c),
        |Ψ (θ, lev p) / (p : ℝ)| ≤ M * (1 / (p : ℝ)) := by
      intro p hp
      have hpQ : p ∈ Q := (Finset.mem_filter.mp hp).1
      have hpP : p.Prime := (Finset.mem_filter.mp hpQ).2
      have hp0 : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hpP.pos
      have hmem : lev p ∈ Icc c d := by
        rw [hlev p hp]; exact ⟨le_refl c, hlh⟩
      rw [abs_div, abs_of_pos hp0]
      calc |Ψ (θ, lev p)| / (p : ℝ) ≤ M / (p : ℝ) :=
            div_le_div_of_nonneg_right (hMΨ (lev p) hmem) hp0.le
        _ = M * (1 / (p : ℝ)) := by ring
    have hmassatom : (∑ p ∈ Q.filter (fun p => lev p = c), 1 / (p : ℝ)) ≤ 1 / (N : ℝ) ^ c :=
      qs_level_mass_le hN hc0 (hlh.trans hhi1)
    calc |∑ p ∈ Q.filter (fun p => lev p = c), Ψ (θ, lev p) / (p : ℝ)|
        ≤ ∑ p ∈ Q.filter (fun p => lev p = c), |Ψ (θ, lev p) / (p : ℝ)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ p ∈ Q.filter (fun p => lev p = c), M * (1 / (p : ℝ)) := Finset.sum_le_sum hbound
      _ = M * ∑ p ∈ Q.filter (fun p => lev p = c), 1 / (p : ℝ) := by rw [Finset.mul_sum]
      _ ≤ M * (1 / (N : ℝ) ^ c) := mul_le_mul_of_nonneg_left hmassatom hMnn
      _ ≤ M * (1 / (N : ℝ) ^ m) := by
          have hle : (N : ℝ) ^ m ≤ (N : ℝ) ^ c :=
            rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ N)) hloθ
          have h1 : 1 / (N : ℝ) ^ c ≤ 1 / (N : ℝ) ^ m :=
            one_div_le_one_div_of_le (Real.rpow_pos_of_pos hN0 m) hle
          exact mul_le_mul_of_nonneg_left h1 hMnn
      _ = M / (N : ℝ) ^ m := by ring
  have hcellint : ∀ k, k < M0 → IntervalIntegrable (fun t => Ψ (θ, t) / t) MeasureTheory.volume
      (u k) (u (k + 1)) := by
    intro k hk
    have hcl : u k ∈ Icc c d := huIcc k (le_of_lt hk)
    have hcr : u (k + 1) ∈ Icc c d := huIcc (k + 1) (Nat.succ_le_of_lt hk)
    have hsub : Icc (u k) (u (k + 1)) ⊆ Icc c d := fun t ht =>
      ⟨hcl.1.trans ht.1, ht.2.trans hcr.2⟩
    exact (hcontFt.mono hsub).intervalIntegrable_of_Icc (hmono k)
  have hacc : ∀ n, n ≤ M0 → IntervalIntegrable (fun t => Ψ (θ, t) / t) MeasureTheory.volume
      (u 0) (u n) := by
    intro n hn
    have hsub : Icc (u 0) (u n) ⊆ Icc c d := fun t ht =>
      ⟨(huIcc 0 (Nat.zero_le M0)).1.trans ht.1, ht.2.trans (huIcc n hn).2⟩
    exact (hcontFt.mono hsub).intervalIntegrable_of_Icc
      (monotone_nat_of_le_succ hmono (Nat.zero_le n))
  have htele : ∑ k ∈ Finset.range M0, ci k = ∫ t in c..d, Ψ (θ, t) / t := by
    have key : ∀ n, n ≤ M0 → ∑ k ∈ Finset.range n, ci k
        = ∫ t in u 0..u n, Ψ (θ, t) / t := by
      intro n
      induction n with
      | zero => intro _; simp [hcidef]
      | succ n ih =>
          intro hn
          have hn' : n ≤ M0 := le_trans (Nat.le_succ n) hn
          rw [Finset.sum_range_succ, ih hn']
          exact intervalIntegral.integral_add_adjacent_intervals (hacc n hn')
            (hcellint n (lt_of_lt_of_le (Nat.lt_succ_self n) hn))
    have h := key M0 le_rfl
    rw [hu0, huM] at h
    exact h
  have hfin : (∑ p ∈ Q.filter (fun p => lev p ∈ Icc c d), Ψ (θ, lev p) / (p : ℝ))
      - ∫ t in c..d, Ψ (θ, t) / t
      = (∑ p ∈ Q.filter (fun p => lev p = c), Ψ (θ, lev p) / (p : ℝ))
        + (∑ k ∈ Finset.range M0, cs k - ∑ k ∈ Finset.range M0, ci k) := by
    rw [hsplit, htele]
    ring
  -- the mass sitting exactly at the level `c`
  have hatomsum : |∑ p ∈ Q.filter (fun p => lev p = c), Ψ (θ, lev p) / (p : ℝ)|
      ≤ M / (N : ℝ) ^ c := by
    have hset : Q.filter (fun p => lev p = c)
        = (Q.filter (fun p => lev p ∈ Icc c d)).filter (fun p => lev p ≤ c) := by
      ext p
      simp only [Finset.mem_filter, Set.mem_Icc]
      constructor
      · rintro ⟨hp, h⟩
        exact ⟨⟨hp, le_of_eq h.symm, by rw [h]; exact hlh⟩, le_of_eq h⟩
      · rintro ⟨⟨hp, h1, h2⟩, hle⟩
        exact ⟨hp, le_antisymm hle h1⟩
    rw [hset]
    exact qs_endpoint_mass (c := c) (d := d) (M := M) hc0 hlh hhi1 hMΨ (by linarith) hN
      (F := fun t => Ψ (θ, t)) (N := N)
  have hatomm : |∑ p ∈ Q.filter (fun p => lev p = c), Ψ (θ, lev p) / (p : ℝ)|
      ≤ M / (N : ℝ) ^ m := by
    refine hatomsum.trans ?_
    have hle : (N : ℝ) ^ m ≤ (N : ℝ) ^ c :=
      rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ N)) hloθ
    have h1 : 1 / (N : ℝ) ^ c ≤ 1 / (N : ℝ) ^ m :=
      one_div_le_one_div_of_le (Real.rpow_pos_of_pos hN0 m) hle
    have h2 : M / (N : ℝ) ^ c = M * (1 / (N : ℝ) ^ c) := by ring
    have h3 : M / (N : ℝ) ^ m = M * (1 / (N : ℝ) ^ m) := by ring
    rw [h2, h3]
    exact mul_le_mul_of_nonneg_left h1 (by linarith)
  -- assembling the two halves
  -- assemble the two halves
  set AA : ℝ := ∑ p ∈ Q.filter (fun p => lev p ∈ Icc c d), A (θ, lev p) / (p : ℝ) with hAA
  set BB : ℝ := ∑ p ∈ Q.filter (fun p => lev p ∈ Icc c d), Ψ (θ, lev p) / (p : ℝ) with hBB
  set SS : ℝ := ∑ p ∈ Q.filter (fun p => lev p = c), Ψ (θ, lev p) / (p : ℝ) with hSS
  set CC : ℝ := ∑ k ∈ Finset.range M0, cs k - ∑ k ∈ Finset.range M0, ci k with hCC
  have hAdiff' : |AA - BB| ≤ εA * (Lb + emass + 1) := by
    rw [hAA, hBB]; exact hAdiff
  have hatom' : |SS| ≤ M / (N : ℝ) ^ m := by
    rw [hSS]; exact hatomm
  have hcell' : |CC| ≤ e1 * (∑ k ∈ Finset.range M0, ms k) + ((M0 : ℝ) * (M * emass))
      + e1 * (∑ k ∈ Finset.range M0, lg k) := by
    rw [hCC]; exact hcellsum
  have hfin2 : AA - (∫ u in lo θ..hi θ, Ψ (θ, u) / u) = (AA - BB) + (SS + CC) := by
    have hBB' : BB - (∫ u in lo θ..hi θ, Ψ (θ, u) / u) = SS + CC := by
      rw [hBB, hSS, hCC]; exact hfin
    linarith
  have htri : |AA - (∫ u in lo θ..hi θ, Ψ (θ, u) / u)|
      ≤ εA * (Lb + emass + 1) + M / (N : ℝ) ^ m + e1 * (Lb + (M0 : ℝ) * emass)
        + (M0 : ℝ) * (M * emass) + e1 * Lb := by
    rw [hfin2]
    have hA1 : |(AA - BB) + (SS + CC)| ≤ |AA - BB| + |SS + CC| := abs_add_le _ _
    have hA2 : |SS + CC| ≤ |SS| + |CC| := abs_add_le _ _
    have hcell2 : |CC| ≤ e1 * (Lb + (M0 : ℝ) * emass) + ((M0 : ℝ) * (M * emass)) + e1 * Lb := by
      refine hcell'.trans ?_
      have hb1 : e1 * (∑ k ∈ Finset.range M0, ms k) ≤ e1 * (Lb + (M0 : ℝ) * emass) :=
        mul_le_mul_of_nonneg_left hmsum he1nn
      have hb2 : e1 * (∑ k ∈ Finset.range M0, lg k) ≤ e1 * Lb :=
        mul_le_mul_of_nonneg_left hlgsum he1nn
      linarith
    linarith [hA1, hA2, hAdiff', hatom', hcell2]
  rw [hAA] at htri
  exact htri


/-- The one stage of the four variable Riemann sum: uniformly over the compact parameter set,
the weighted prime reciprocal sum converges to the iterated integral. -/
private theorem qs_stage {K : Set (ℝ × ℝ × ℝ × ℝ)} {lo hi : ℝ × ℝ × ℝ × ℝ → ℝ} {m : ℝ}
    (hK : IsCompact K) (hm : 0 < m)
    (hlo : ContinuousOn lo K) (hhi : ContinuousOn hi K)
    (hr : ∀ θ ∈ K, m ≤ lo θ ∧ lo θ ≤ hi θ ∧ hi θ ≤ 1)
    {A : ℕ → (ℝ × ℝ × ℝ × ℝ) × ℝ → ℝ} {Ψ : (ℝ × ℝ × ℝ × ℝ) × ℝ → ℝ}
    (hΨ : ContinuousOn Ψ {p : (ℝ × ℝ × ℝ × ℝ) × ℝ | p.1 ∈ K ∧ p.2 ∈ Icc (lo p.1) (hi p.1)})
    (hconv : ∀ e > 0, ∃ N₀, ∀ N ≥ N₀,
      ∀ p ∈ {p : (ℝ × ℝ × ℝ × ℝ) × ℝ | p.1 ∈ K ∧ p.2 ∈ Icc (lo p.1) (hi p.1)},
      |A N p - Ψ p| ≤ e) :
    ∀ ε > 0, ∃ N₀, ∀ N ≥ N₀, ∀ θ ∈ K,
      |(∑ p ∈ (Finset.range (N + 1)).filter
          (fun p : ℕ => p.Prime ∧ log (p : ℝ) / log N ∈ Icc (lo θ) (hi θ)),
          A N (θ, log (p : ℝ) / log N) / (p : ℝ))
        - ∫ u in lo θ..hi θ, Ψ (θ, u) / u| ≤ ε := by
  classical
  intro ε hε
  have htube : ∀ θ ∈ K, 0 ≤ lo θ ∧ lo θ ≤ hi θ ∧ hi θ ≤ 1 :=
    fun θ hθ => ⟨hm.le.trans (hr θ hθ).1, (hr θ hθ).2.1, (hr θ hθ).2.2⟩
  obtain ⟨MbΨ, hMbΨ0, hMbΨ⟩ := qs_tube_bound hK hlo hhi htube hΨ
  set M : ℝ := MbΨ with hMdef
  have hM0 : 0 ≤ M := hMbΨ0
  have hMΨb : ∀ p ∈ {p : (ℝ × ℝ × ℝ × ℝ) × ℝ | p.1 ∈ K ∧ p.2 ∈ Icc (lo p.1) (hi p.1)},
      |Ψ p| ≤ M := fun p hp => hMbΨ p hp
  by_cases hKne : K.Nonempty
  · obtain ⟨θ0, hθ0⟩ := hKne
    have hm1 : m ≤ 1 := ((hr θ0 hθ0).1.trans (hr θ0 hθ0).2.1).trans (hr θ0 hθ0).2.2
    set Lb : ℝ := log (1 / m) with hLbdef
    have hLb0 : 0 ≤ Lb := by
      rw [hLbdef]
      have h1 : (1 : ℝ) ≤ 1 / m := by
        rw [le_div_iff₀ hm]; linarith
      exact log_nonneg h1
    set ε' : ℝ := min (ε / 2) (1 / 2) with hε'def
    have hε'pos : 0 < ε' := lt_min (by linarith) (by norm_num)
    have hε'le : ε' < ε := lt_of_le_of_lt (min_le_left _ _) (by linarith)
    have hε'nn : 0 ≤ ε' := hε'pos.le
    have hε'1 : ε' ≤ 1 / 2 := min_le_right _ _
    set e1 : ℝ := ε' / (32 * (Lb + 1)) with he1def
    have he1pos : 0 < e1 := by rw [he1def]; positivity
    have he1nn : 0 ≤ e1 := he1pos.le
    -- the oscillation tolerance
    obtain ⟨δ, hδ0, hosc⟩ := qs_tube_osc hK hlo hhi htube hΨ he1pos
    -- the mesh card, uniform over the parameter set
    set M0 : ℕ := max 1 ⌈(1 - m) / δ⌉₊ with hM0def
    have hM0pos : 0 < M0 := lt_of_lt_of_le (by norm_num) (le_max_left 1 _)
    have hM0R : (0 : ℝ) < (M0 : ℝ) := by exact_mod_cast hM0pos
    have hM0w : (1 - m) / (M0 : ℝ) ≤ δ := by
      have hceil : (1 - m) / δ ≤ (⌈(1 - m) / δ⌉₊ : ℝ) := Nat.le_ceil _
      have hle : (⌈(1 - m) / δ⌉₊ : ℝ) ≤ (M0 : ℝ) := by
        have := le_max_right (1 : ℕ) ⌈(1 - m) / δ⌉₊
        exact_mod_cast this
      have h1 : (1 - m) / δ ≤ (M0 : ℝ) := hceil.trans hle
      have h1' : 1 - m ≤ (M0 : ℝ) * δ := by
        rw [div_le_iff₀ hδ0] at h1; exact h1
      rw [div_le_iff₀ hM0R]
      calc 1 - m ≤ (M0 : ℝ) * δ := h1'
        _ = δ * (M0 : ℝ) := by ring
    -- the mass error
    set emass : ℝ := ε' / (32 * ((M0 : ℝ) * (M + 1) + 1)) with hemassdef
    have hemasspos : 0 < emass := by rw [hemassdef]; positivity
    have hemass1 : emass ≤ 1 := by
      rw [hemassdef, div_le_iff₀ (by positivity)]
      nlinarith [hε'nn, hε'1, hM0R, hM0]
    -- the convergence tolerance of the inner sum
    set εA : ℝ := ε' / (8 * (Lb + 2)) with hεAdef
    have hεApos : 0 < εA := by rw [hεAdef]; positivity
    have hεAnn : 0 ≤ εA := hεApos.le
    -- the three eventual statements
    have hmass_ev := qs_mass_uniform hm hemasspos
    obtain ⟨N1, hN1⟩ := eventually_atTop.1 hmass_ev
    obtain ⟨N2, hN2⟩ := hconv εA hεApos
    have hend_ev : ∀ᶠ N : ℕ in atTop, M / (N : ℝ) ^ m ≤ ε' / 8 := by
      have h0 : Tendsto (fun N : ℕ => ((N : ℝ) ^ m)⁻¹) atTop (𝓝 0) :=
        ((tendsto_rpow_atTop hm).comp tendsto_natCast_atTop_atTop).inv_tendsto_atTop
      have h1 : Tendsto (fun N : ℕ => M * ((N : ℝ) ^ m)⁻¹) atTop (𝓝 0) := by
        have := h0.const_mul M
        simpa using this
      have h2 : Tendsto (fun N : ℕ => M / (N : ℝ) ^ m) atTop (𝓝 0) := by
        simpa [div_eq_mul_inv] using h1
      exact h2.eventually (eventually_le_nhds (by linarith : (0 : ℝ) < ε' / 8))
    obtain ⟨N3, hN3⟩ := eventually_atTop.1 hend_ev
    refine ⟨max (max (max N1 N2) N3) 2, fun N hN θ hθ => ?_⟩
    have hN1' : N1 ≤ N := le_trans (le_trans (le_trans (le_max_left N1 N2)
      (le_max_left (max N1 N2) N3)) (le_max_left _ 2)) hN
    have hN2' : N2 ≤ N := le_trans (le_trans (le_trans (le_max_right N1 N2)
      (le_max_left (max N1 N2) N3)) (le_max_left _ 2)) hN
    have hN3' : N3 ≤ N := le_trans (le_trans (le_max_right (max N1 N2) N3)
      (le_max_left _ 2)) hN
    have hN4 : 2 ≤ N := le_trans (le_max_right _ 2) hN
    have hrr := hr θ hθ
    have hLbθ : log (hi θ) - log (lo θ) ≤ Lb := by
      rw [hLbdef]
      have h1 : log (hi θ) ≤ 0 := by
        have h0 : (0 : ℝ) < hi θ := lt_of_lt_of_le hm (hrr.1.trans hrr.2.1)
        have := log_le_log h0 hrr.2.2
        simpa using this
      have h2 : log m ≤ log (lo θ) := log_le_log hm hrr.1
      have h3 : log (1 / m) = -log m := by
        rw [log_div one_ne_zero hm.ne', log_one]; ring
      rw [h3]; linarith
    have hcont : ContinuousOn (fun u : ℝ => Ψ (θ, u)) (Icc (lo θ) (hi θ)) := by
      refine hΨ.comp ?_ ?_
      · exact continuousOn_const.prodMk continuousOn_id
      · intro u hu; exact ⟨hθ, hu⟩
    have hpt := qs_stage_pt (K := K) (lo := lo) (hi := hi) (m := m) (Lb := Lb) (M := M)
      (e1 := e1) (δ := δ) (emass := emass) (εA := εA) (M0 := M0) (N := N)
      (A := A N) (Ψ := Ψ) (θ := θ) hm hM0 hrr.1 hrr.2.1 hrr.2.2 hLbθ hM0pos hM0w hδ0 he1nn
      hemasspos hN4 hεAnn hcont (hosc θ hθ)
      (fun x hx => hMΨb (θ, x) ⟨hθ, hx⟩)
      (fun x hx => hN2 N hN2' (θ, x) ⟨hθ, hx⟩)
      (fun x y hx hxy hy => hN1 N hN1' x y hx hxy hy)
    -- the three budget terms
    have bA : εA * (Lb + emass + 1) ≤ ε' / 8 := by
      have h2 : (0 : ℝ) < Lb + 2 := by linarith
      have he : εA * (Lb + 2) = ε' / 8 := by
        rw [hεAdef]; field_simp
      have hle : Lb + emass + 1 ≤ Lb + 2 := by linarith
      calc εA * (Lb + emass + 1) ≤ εA * (Lb + 2) := mul_le_mul_of_nonneg_left hle hεAnn
        _ = ε' / 8 := he
    have bE : M / (N : ℝ) ^ m ≤ ε' / 8 := hN3 N hN3'
    have hden : (0 : ℝ) < 32 * ((M0 : ℝ) * (M + 1) + 1) := by nlinarith [hM0R, hM0]
    have bC : e1 * (Lb + (M0 : ℝ) * emass) + (M0 : ℝ) * (M * emass) + e1 * Lb ≤ ε' / 8 := by
      have hMe : (M0 : ℝ) * emass ≤ 1 := by
        have e : (M0 : ℝ) * emass
            = ε' * (M0 : ℝ) / (32 * ((M0 : ℝ) * (M + 1) + 1)) := by
          rw [hemassdef]; ring
        rw [e, div_le_iff₀ hden]
        nlinarith [hε'nn, hε'1, hM0R, hM0]
      have hMm : (M0 : ℝ) * (M * emass) ≤ ε' / 32 := by
        have e : (M0 : ℝ) * (M * emass)
            = ε' * ((M0 : ℝ) * M) / (32 * ((M0 : ℝ) * (M + 1) + 1)) := by
          rw [hemassdef]; ring
        rw [e, div_le_iff₀ hden]
        nlinarith [hε'nn, hε'1, hM0R, hM0]
      have hLb2 : e1 * (Lb + (M0 : ℝ) * emass) ≤ ε' / 32 := by
        have hle : Lb + (M0 : ℝ) * emass ≤ Lb + 1 := by linarith
        calc e1 * (Lb + (M0 : ℝ) * emass) ≤ e1 * (Lb + 1) :=
              mul_le_mul_of_nonneg_left hle he1nn
          _ = ε' / 32 := by rw [he1def]; field_simp
      have hLb1 : e1 * Lb ≤ ε' / 32 := by
        have h1 : e1 * (Lb + 1) = ε' / 32 := by rw [he1def]; field_simp
        nlinarith [hLb0, he1nn, h1]
      linarith
    have hconv2 : (∑ p ∈ (Finset.range (N + 1)).filter
          (fun p : ℕ => p.Prime ∧ log (p : ℝ) / log N ∈ Icc (lo θ) (hi θ)),
          A N (θ, log (p : ℝ) / log N) / (p : ℝ))
        = ∑ p ∈ ((Finset.range (N + 1)).filter Nat.Prime).filter
          (fun p : ℕ => log (p : ℝ) / log N ∈ Icc (lo θ) (hi θ)),
          A N (θ, log (p : ℝ) / log N) / (p : ℝ) := by
      rw [Finset.filter_filter]
    rw [hconv2]
    linarith [hpt, bA, bE, bC, hε'le, hε'pos]
  · refine ⟨0, fun N _ θ hθ => ?_⟩
    exact absurd ⟨θ, hθ⟩ hKne


/-! ## Continuity of the iterated integral in the parameter -/

/-- The integral of a bounded continuous weight over a subinterval is at most the bound times
the length of the subinterval. -/
private theorem qs_int_abs_le {f : ℝ → ℝ} {B P Q : ℝ} (hPQ : P ≤ Q)
    (hf : ContinuousOn f (Icc P Q)) (hB : ∀ x ∈ Icc P Q, |f x| ≤ B)
    {p q : ℝ} (hp : p ∈ Icc P Q) (hq : q ∈ Icc P Q) (hpq : p ≤ q) :
    |∫ x in p..q, f x| ≤ B * (q - p) := by
  have hsub : Icc p q ⊆ Icc P Q := fun t ht => ⟨hp.1.trans ht.1, ht.2.trans hq.2⟩
  have hfi : IntervalIntegrable (fun x => |f x|) MeasureTheory.volume p q :=
    ((hf.mono hsub).abs).intervalIntegrable_of_Icc hpq
  have hgi : IntervalIntegrable (fun _ : ℝ => B) MeasureTheory.volume p q :=
    intervalIntegrable_const
  have hmono : (∫ x in p..q, |f x|) ≤ ∫ x in p..q, B :=
    intervalIntegral.integral_mono_on (μ := MeasureTheory.volume) (a := p) (b := q)
      (f := fun x => |f x|) (g := fun _ : ℝ => B) hpq hfi hgi (fun x hx => hB x (hsub hx))
  calc |∫ x in p..q, f x| ≤ ∫ x in p..q, |f x| := by
        simpa using intervalIntegral.abs_integral_le_integral_abs
          (f := f) (μ := MeasureTheory.volume) (a := p) (b := q) hpq
    _ ≤ ∫ x in p..q, B := hmono
    _ = B * (q - p) := by simp [mul_comm]

/-- Shifting the endpoints of an interval integral of one bounded continuous weight, all
within a containing interval. -/
private theorem qs_int_shift {f : ℝ → ℝ} {B P Q : ℝ} (hPQ : P ≤ Q)
    (hf : ContinuousOn f (Icc P Q)) (hB : ∀ x ∈ Icc P Q, |f x| ≤ B)
    {a b c d : ℝ} (ha : a ∈ Icc P Q) (hb : b ∈ Icc P Q) (hc : c ∈ Icc P Q)
    (hd : d ∈ Icc P Q) (hab : a ≤ b) (hcd : c ≤ d) :
    |(∫ x in a..b, f x) - ∫ x in c..d, f x| ≤ B * (|a - c| + |b - d|) := by
  have hII : ∀ p ∈ Icc P Q, ∀ q ∈ Icc P Q, IntervalIntegrable f MeasureTheory.volume p q := by
    intro p hp q hq
    rcases le_total p q with hpq | hqp
    · have hsub : Icc p q ⊆ Icc P Q := fun t ht => ⟨hp.1.trans ht.1, ht.2.trans hq.2⟩
      exact (hf.mono hsub).intervalIntegrable_of_Icc hpq
    · have hsub : Icc q p ⊆ Icc P Q := fun t ht => ⟨hq.1.trans ht.1, ht.2.trans hp.2⟩
      exact ((hf.mono hsub).intervalIntegrable_of_Icc hqp).symm
  set F : ℝ → ℝ := fun x => ∫ t in P..x, f t with hF
  have hlip : ∀ x ∈ Icc P Q, ∀ y ∈ Icc P Q, |F x - F y| ≤ B * |x - y| := by
    intro x hx y hy
    rcases le_total x y with hxy | hyx
    · have h1 : (∫ t in P..x, f t) + (∫ t in x..y, f t) = ∫ t in P..y, f t :=
        intervalIntegral.integral_add_adjacent_intervals (hII P ⟨le_refl P, hPQ⟩ x hx)
          (hII x hx y hy)
      have hFy : F y = ∫ t in P..y, f t := by rw [hF]
      have hFx : F x = ∫ t in P..x, f t := by rw [hF]
      have h2 : F y - F x = ∫ t in x..y, f t := by rw [hFy, hFx]; linarith
      have h3 := qs_int_abs_le hPQ hf hB hx hy hxy
      have h4 : |F x - F y| = |∫ t in x..y, f t| := by rw [← h2, abs_sub_comm]
      rw [h4]
      refine h3.trans (le_of_eq ?_)
      rw [abs_of_nonpos (sub_nonpos.mpr hxy)]
      ring
    · have h1 : (∫ t in P..y, f t) + (∫ t in y..x, f t) = ∫ t in P..x, f t :=
        intervalIntegral.integral_add_adjacent_intervals (hII P ⟨le_refl P, hPQ⟩ y hy)
          (hII y hy x hx)
      have hFy : F y = ∫ t in P..y, f t := by rw [hF]
      have hFx : F x = ∫ t in P..x, f t := by rw [hF]
      have h2 : F x - F y = ∫ t in y..x, f t := by rw [hFx, hFy]; linarith
      have h3 := qs_int_abs_le hPQ hf hB hy hx hyx
      rw [h2]
      refine h3.trans (le_of_eq ?_)
      rw [abs_of_nonneg (sub_nonneg.mpr hyx)]
  have hsub1 : ∫ x in a..b, f x = F b - F a := by
    have h1 : (∫ t in P..a, f t) + (∫ t in a..b, f t) = ∫ t in P..b, f t :=
      intervalIntegral.integral_add_adjacent_intervals (hII P ⟨le_refl P, hPQ⟩ a ha)
        (hII a ha b hb)
    rw [show F b = ∫ t in P..b, f t from by rw [hF],
      show F a = ∫ t in P..a, f t from by rw [hF]]
    linarith
  have hsub2 : ∫ x in c..d, f x = F d - F c := by
    have h1 : (∫ t in P..c, f t) + (∫ t in c..d, f t) = ∫ t in P..d, f t :=
      intervalIntegral.integral_add_adjacent_intervals (hII P ⟨le_refl P, hPQ⟩ c hc)
        (hII c hc d hd)
    rw [show F d = ∫ t in P..d, f t from by rw [hF],
      show F c = ∫ t in P..c, f t from by rw [hF]]
    linarith
  rw [hsub1, hsub2]
  have ha1 := hlip b hb d hd
  have ha2 := hlip c hc a ha
  have ha2' : |F c - F a| ≤ B * |a - c| := by
    have h4 : |c - a| = |a - c| := abs_sub_comm c a
    rw [← h4]; exact ha2
  have hrew : (F b - F a) - (F d - F c) = (F b - F d) + (F c - F a) := by ring
  rw [hrew]
  have h3 := abs_add_le (F b - F d) (F c - F a)
  have h5 : B * (|a - c| + |b - d|) = B * |a - c| + B * |b - d| := by ring
  linarith [h3, ha1, ha2', h5]

/-- The iterated integral over the tube is continuous in the parameter. -/
private theorem qs_cont_iter {K : Set (ℝ × ℝ × ℝ × ℝ)} {lo hi : ℝ × ℝ × ℝ × ℝ → ℝ}
    {mm : ℝ} (hmm : 0 < mm)
    (hK : IsCompact K) (hlo : ContinuousOn lo K) (hhi : ContinuousOn hi K)
    (hr : ∀ θ ∈ K, mm ≤ lo θ ∧ lo θ ≤ hi θ ∧ hi θ ≤ 1)
    {Φ : (ℝ × ℝ × ℝ × ℝ) × ℝ → ℝ}
    (hΦ : ContinuousOn Φ {p : (ℝ × ℝ × ℝ × ℝ) × ℝ | p.1 ∈ K ∧ p.2 ∈ Icc (lo p.1) (hi p.1)}) :
    ContinuousOn (fun θ => ∫ u in lo θ..hi θ, Φ (θ, u) / u) K := by
  classical
  by_cases hK0 : K = ∅
  · rw [hK0]; exact continuousOn_empty _
  · obtain ⟨w0, hw0⟩ := Set.nonempty_iff_ne_empty.mpr hK0
    have hmm1 : mm ≤ 1 := ((hr w0 hw0).1.trans (hr w0 hw0).2.1).trans (hr w0 hw0).2.2
    obtain ⟨Mb, hMb0, hMb⟩ := qs_tube_bound hK hlo hhi
      (fun θ hθ => ⟨hmm.le.trans (hr θ hθ).1, (hr θ hθ).2.1, (hr θ hθ).2.2⟩) hΦ
    set Bg : ℝ := Mb / mm with hBgdef
    have hBg0 : 0 ≤ Bg := by positivity
    set Lb : ℝ := log (1 / mm) with hLbdef
    have hLb0 : 0 ≤ Lb := by
      rw [hLbdef]
      have h1 : (1 : ℝ) ≤ 1 / mm := by rw [le_div_iff₀ hmm]; linarith
      exact log_nonneg h1
    -- the pointwise bound of the normalised weight, and the segment bound
    have hpw : ∀ σ ∈ K, ∀ u ∈ Icc (lo σ) (hi σ), |Φ (σ, u) / u| ≤ Bg := by
      intro σ hσ u hu
      have h1 : |Φ (σ, u)| ≤ Mb := hMb (σ, u) ⟨hσ, hu⟩
      have hmmu : mm ≤ u := (hr σ hσ).1.trans hu.1
      have hu0 : (0 : ℝ) < u := lt_of_lt_of_le hmm hmmu
      have e : |Φ (σ, u)| / u ≤ Mb / mm := by
        rw [div_le_div_iff₀ hu0 hmm]
        calc |Φ (σ, u)| * mm ≤ Mb * mm := mul_le_mul_of_nonneg_right h1 hmm.le
          _ ≤ Mb * u := by nlinarith [hMb0, hmmu]
      calc |Φ (σ, u) / u| = |Φ (σ, u)| / u := by rw [abs_div, abs_of_pos hu0]
        _ ≤ Mb / mm := e
        _ = Bg := by rw [hBgdef]
    have hcontI : ∀ σ ∈ K, ContinuousOn (fun u => Φ (σ, u) / u) (Icc (lo σ) (hi σ)) := by
      intro σ hσ
      refine (hΦ.comp ?_ ?_).div continuousOn_id ?_
      · exact continuousOn_const.prodMk continuousOn_id
      · intro u hu; exact ⟨hσ, hu⟩
      · intro u hu; exact (lt_of_lt_of_le hmm ((hr σ hσ).1.trans hu.1)).ne'
    have hseg : ∀ σ ∈ K, |∫ u in lo σ..hi σ, Φ (σ, u) / u| ≤ Bg * (hi σ - lo σ) := by
      intro σ hσ
      have hσ' := hr σ hσ
      have hfi : IntervalIntegrable (fun u => |Φ (σ, u) / u|) MeasureTheory.volume
          (lo σ) (hi σ) := ((hcontI σ hσ).abs).intervalIntegrable_of_Icc hσ'.2.1
      have hgi : IntervalIntegrable (fun _ : ℝ => Bg) MeasureTheory.volume (lo σ) (hi σ) :=
        intervalIntegrable_const
      calc |∫ u in lo σ..hi σ, Φ (σ, u) / u|
          ≤ ∫ u in lo σ..hi σ, |Φ (σ, u) / u| := by
            simpa using intervalIntegral.abs_integral_le_integral_abs
              (f := fun u => Φ (σ, u) / u) (μ := MeasureTheory.volume)
              (a := lo σ) (b := hi σ) hσ'.2.1
        _ ≤ ∫ u in lo σ..hi σ, Bg :=
            intervalIntegral.integral_mono_on (μ := MeasureTheory.volume) (a := lo σ) (b := hi σ)
              (f := fun u => |Φ (σ, u) / u|) (g := fun _ : ℝ => Bg) hσ'.2.1 hfi hgi
              (fun u hu => hpw σ hσ u hu)
        _ = Bg * (hi σ - lo σ) := by simp [mul_comm]
    intro x0 hx0
    rw [Metric.continuousWithinAt_iff]
    intro ε hε
    set η : ℝ := ε / (8 * (Lb + 1)) with hηdef
    have hηpos : 0 < η := by rw [hηdef]; positivity
    have hηLb : η * Lb ≤ ε / 8 := by
      have h1 : η * (Lb + 1) = ε / 8 := by rw [hηdef]; field_simp
      nlinarith [hLb0, hηpos, h1]
    set δe : ℝ := ε * mm / (32 * (Bg + 1)) with hδedef
    have hδepos : 0 < δe := by rw [hδedef]; positivity
    have hδe4 : Bg * (4 * δe) ≤ ε / 2 := by
      have hBg1 : (0 : ℝ) < Bg + 1 := by linarith
      have hstep : Bg * (4 * δe) ≤ (Bg + 1) * (4 * δe) := by nlinarith [hδepos.le]
      have h2 : (Bg + 1) * (4 * δe) = ε * mm / 8 := by
        rw [hδedef]; field_simp; ring
      have h3 : ε * mm / 8 ≤ ε / 2 := by
        rw [div_le_div_iff₀ (by norm_num) (by norm_num)]
        nlinarith [hε.le, hmm1]
      linarith
    have hc := qs_tube_compact hK hlo hhi
      (fun θ hθ => ⟨hmm.le.trans (hr θ hθ).1, (hr θ hθ).2.1, (hr θ hθ).2.2⟩)
    have huc : UniformContinuousOn Φ
        {p : (ℝ × ℝ × ℝ × ℝ) × ℝ | p.1 ∈ K ∧ p.2 ∈ Icc (lo p.1) (hi p.1)} :=
      hc.uniformContinuousOn_of_continuous hΦ
    rw [Metric.uniformContinuousOn_iff] at huc
    obtain ⟨δ1, hδ1, hδ1b⟩ := huc η hηpos
    have hlob : ∃ δ > 0, ∀ y ∈ K, dist y x0 < δ → dist (lo y) (lo x0) < δe :=
      Metric.continuousWithinAt_iff.mp (hlo x0 hx0) δe hδepos
    have hhib : ∃ δ > 0, ∀ y ∈ K, dist y x0 < δ → dist (hi y) (hi x0) < δe :=
      Metric.continuousWithinAt_iff.mp (hhi x0 hx0) δe hδepos
    obtain ⟨δ2, hδ2, hδ2b⟩ := hlob
    obtain ⟨δ3, hδ3, hδ3b⟩ := hhib
    refine ⟨min (min δ1 δ2) δ3, lt_min (lt_min hδ1 hδ2) hδ3, ?_⟩
    intro x hx hdist
    rw [Real.dist_eq]
    have hd1 : dist x x0 < δ1 :=
      lt_of_lt_of_le hdist (le_trans (min_le_left _ _) (min_le_left _ _))
    have hd2 : dist x x0 < δ2 :=
      lt_of_lt_of_le hdist (le_trans (min_le_left _ _) (min_le_right _ _))
    have hd3 : dist x x0 < δ3 := lt_of_lt_of_le hdist (min_le_right _ _)
    have hll : |lo x - lo x0| ≤ δe := by
      have h := hδ2b x hx hd2
      rw [Real.dist_eq] at h
      exact le_of_lt h
    have hhh : |hi x - hi x0| ≤ δe := by
      have h := hδ3b x hx hd3
      rw [Real.dist_eq] at h
      exact le_of_lt h
    have hll1 : lo x - lo x0 ≤ δe := by linarith [(abs_le.mp hll).1, (abs_le.mp hll).2]
    have hll2 : lo x0 - lo x ≤ δe := by linarith [(abs_le.mp hll).1, (abs_le.mp hll).2]
    have hhh1 : hi x - hi x0 ≤ δe := by linarith [(abs_le.mp hhh).1, (abs_le.mp hhh).2]
    have hhh2 : hi x0 - hi x ≤ δe := by linarith [(abs_le.mp hhh).1, (abs_le.mp hhh).2]
    have e1 : |lo x - max (lo x) (lo x0)| ≤ δe := by
      rcases le_total (lo x) (lo x0) with h | h
      · rw [max_eq_right h]; exact hll
      · rw [max_eq_left h, sub_self, abs_zero]; exact hδepos.le
    have e2 : |hi x - min (hi x) (hi x0)| ≤ δe := by
      rcases le_total (hi x) (hi x0) with h | h
      · rw [min_eq_left h, sub_self, abs_zero]; exact hδepos.le
      · rw [min_eq_right h]; exact hhh
    have e3 : |max (lo x) (lo x0) - lo x0| ≤ δe := by
      rcases le_total (lo x) (lo x0) with h | h
      · rw [max_eq_right h, sub_self, abs_zero]; exact hδepos.le
      · rw [max_eq_left h]; exact hll
    have e4 : |min (hi x) (hi x0) - hi x0| ≤ δe := by
      rcases le_total (hi x) (hi x0) with h | h
      · rw [min_eq_left h]; exact hhh
      · rw [min_eq_right h, sub_self, abs_zero]; exact hδepos.le
    have hpt : ∀ u ∈ Icc (max (lo x) (lo x0)) (min (hi x) (hi x0)),
        |Φ (x, u) / u - Φ (x0, u) / u| ≤ η / u := by
      intro u hu
      have hu1 : u ∈ Icc (lo x) (hi x) :=
        ⟨(le_max_left _ _).trans hu.1, hu.2.trans (min_le_left _ _)⟩
      have hu2 : u ∈ Icc (lo x0) (hi x0) :=
        ⟨(le_max_right _ _).trans hu.1, hu.2.trans (min_le_right _ _)⟩
      have hmem1 : (x, u) ∈
          {p : (ℝ × ℝ × ℝ × ℝ) × ℝ | p.1 ∈ K ∧ p.2 ∈ Icc (lo p.1) (hi p.1)} := ⟨hx, hu1⟩
      have hmem2 : (x0, u) ∈
          {p : (ℝ × ℝ × ℝ × ℝ) × ℝ | p.1 ∈ K ∧ p.2 ∈ Icc (lo p.1) (hi p.1)} := ⟨hx0, hu2⟩
      have hdd : dist (x, u) (x0, u) < δ1 := by
        have e : dist (x, u) (x0, u) = dist x x0 := by simp [Prod.dist_eq]
        rw [e]; exact hd1
      have h1 : dist (Φ (x, u)) (Φ (x0, u)) < η := hδ1b (x, u) hmem1 (x0, u) hmem2 hdd
      rw [Real.dist_eq] at h1
      have hu0 : (0 : ℝ) < u := lt_of_lt_of_le hmm ((hr x0 hx0).1.trans hu2.1)
      have h2 : Φ (x, u) / u - Φ (x0, u) / u = (Φ (x, u) - Φ (x0, u)) / u := by ring
      rw [h2, abs_div, abs_of_pos hu0]
      exact div_le_div_of_nonneg_right h1.le hu0.le
    by_cases hAB : max (lo x) (lo x0) ≤ min (hi x) (hi x0)
    · have hx' := hr x hx
      have hx0' := hr x0 hx0
      have hA1 : max (lo x) (lo x0) ∈ Icc (lo x) (hi x) :=
        ⟨le_max_left _ _, hAB.trans (min_le_left _ _)⟩
      have hB1 : min (hi x) (hi x0) ∈ Icc (lo x) (hi x) :=
        ⟨(le_max_left _ _).trans hAB, min_le_left _ _⟩
      have hA2 : max (lo x) (lo x0) ∈ Icc (lo x0) (hi x0) :=
        ⟨le_max_right _ _, hAB.trans (min_le_right _ _)⟩
      have hB2 : min (hi x) (hi x0) ∈ Icc (lo x0) (hi x0) :=
        ⟨(le_max_right _ _).trans hAB, min_le_right _ _⟩
      have s1 : |(∫ u in lo x..hi x, Φ (x, u) / u)
          - (∫ u in (max (lo x) (lo x0))..(min (hi x) (hi x0)), Φ (x, u) / u)|
          ≤ Bg * (|lo x - max (lo x) (lo x0)| + |hi x - min (hi x) (hi x0)|) :=
        qs_int_shift hx'.2.1 (hcontI x hx) (fun u hu => hpw x hx u hu)
          ⟨le_refl _, hx'.2.1⟩ ⟨hx'.2.1, le_refl _⟩ hA1 hB1 hx'.2.1 hAB
      have s2 : |(∫ u in (max (lo x) (lo x0))..(min (hi x) (hi x0)), Φ (x0, u) / u)
          - (∫ u in lo x0..hi x0, Φ (x0, u) / u)|
          ≤ Bg * (|max (lo x) (lo x0) - lo x0| + |min (hi x) (hi x0) - hi x0|) :=
        qs_int_shift hx0'.2.1 (hcontI x0 hx0) (fun u hu => hpw x0 hx0 u hu)
          hA2 hB2 ⟨le_refl _, hx0'.2.1⟩ ⟨hx0'.2.1, le_refl _⟩ hAB hx0'.2.1
      have s3 : |(∫ u in (max (lo x) (lo x0))..(min (hi x) (hi x0)), Φ (x, u) / u)
          - (∫ u in (max (lo x) (lo x0))..(min (hi x) (hi x0)), Φ (x0, u) / u)| ≤ η * Lb := by
        have emid : (∫ u in (max (lo x) (lo x0))..(min (hi x) (hi x0)), Φ (x, u) / u)
            - (∫ u in (max (lo x) (lo x0))..(min (hi x) (hi x0)), Φ (x0, u) / u)
            = ∫ u in (max (lo x) (lo x0))..(min (hi x) (hi x0)),
                (Φ (x, u) / u - Φ (x0, u) / u) := by
          rw [intervalIntegral.integral_sub]
          · exact ((hcontI x hx).mono (fun t ht => ⟨(le_max_left _ _).trans ht.1,
              ht.2.trans (min_le_left _ _)⟩)).intervalIntegrable_of_Icc hAB
          · exact ((hcontI x0 hx0).mono (fun t ht => ⟨(le_max_right _ _).trans ht.1,
              ht.2.trans (min_le_right _ _)⟩)).intervalIntegrable_of_Icc hAB
        rw [emid]
        have hA0 : (0 : ℝ) < max (lo x) (lo x0) :=
          lt_of_lt_of_le hmm (hx0'.1.trans (le_max_right _ _))
        have hB0 : (0 : ℝ) < min (hi x) (hi x0) :=
          lt_of_lt_of_le hmm (hx0'.1.trans ((le_max_right _ _).trans hAB))
        have hcontd : ContinuousOn (fun u : ℝ => Φ (x, u) / u - Φ (x0, u) / u)
            (Icc (max (lo x) (lo x0)) (min (hi x) (hi x0))) :=
          ((hcontI x hx).mono (fun t ht => ⟨(le_max_left _ _).trans ht.1,
              ht.2.trans (min_le_left _ _)⟩)).sub
            ((hcontI x0 hx0).mono (fun t ht => ⟨(le_max_right _ _).trans ht.1,
              ht.2.trans (min_le_right _ _)⟩))
        have hfi : IntervalIntegrable
            (fun u => |Φ (x, u) / u - Φ (x0, u) / u|) MeasureTheory.volume
            (max (lo x) (lo x0)) (min (hi x) (hi x0)) :=
          (hcontd.abs).intervalIntegrable_of_Icc hAB
        have hcont2 : ContinuousOn (fun u : ℝ => η / u)
            (Icc (max (lo x) (lo x0)) (min (hi x) (hi x0))) :=
          continuousOn_const.div continuousOn_id (fun u hu => (hA0.trans_le hu.1).ne')
        have hgi : IntervalIntegrable (fun u : ℝ => η / u) MeasureTheory.volume
            (max (lo x) (lo x0)) (min (hi x) (hi x0)) :=
          hcont2.intervalIntegrable_of_Icc hAB
        have hmono : (∫ u in (max (lo x) (lo x0))..(min (hi x) (hi x0)),
            |Φ (x, u) / u - Φ (x0, u) / u|) ≤
            ∫ u in (max (lo x) (lo x0))..(min (hi x) (hi x0)), η / u :=
          intervalIntegral.integral_mono_on hAB hfi hgi hpt
        have hint2 : (∫ u in (max (lo x) (lo x0))..(min (hi x) (hi x0)), η / u)
            = η * (log (min (hi x) (hi x0)) - log (max (lo x) (lo x0))) := by
          have e : (∫ u in (max (lo x) (lo x0))..(min (hi x) (hi x0)), η / u)
              = η * ∫ u in (max (lo x) (lo x0))..(min (hi x) (hi x0)), 1 / u := by
            rw [← intervalIntegral.integral_const_mul]
            exact intervalIntegral.integral_congr (fun u _ => by ring)
          rw [e, integral_one_div_of_pos hA0 hB0, log_div hB0.ne' hA0.ne']
        have hlogb : log (min (hi x) (hi x0)) ≤ 0 :=
          log_nonpos (le_of_lt hB0) ((min_le_right _ _).trans hx0'.2.2)
        have hloga : log mm ≤ log (max (lo x) (lo x0)) :=
          log_le_log hmm (hx0'.1.trans (le_max_right _ _))
        have hlog : log (min (hi x) (hi x0)) - log (max (lo x) (lo x0)) ≤ Lb := by
          rw [hLbdef, log_div one_ne_zero hmm.ne', log_one]
          linarith
        calc |∫ u in (max (lo x) (lo x0))..(min (hi x) (hi x0)),
              (Φ (x, u) / u - Φ (x0, u) / u)|
            ≤ ∫ u in (max (lo x) (lo x0))..(min (hi x) (hi x0)),
                |Φ (x, u) / u - Φ (x0, u) / u| :=
              intervalIntegral.abs_integral_le_integral_abs hAB
          _ ≤ ∫ u in (max (lo x) (lo x0))..(min (hi x) (hi x0)), η / u := hmono
          _ = η * (log (min (hi x) (hi x0)) - log (max (lo x) (lo x0))) := hint2
          _ ≤ η * Lb := mul_le_mul_of_nonneg_left hlog hηpos.le
      have s1' : Bg * (|lo x - max (lo x) (lo x0)| + |hi x - min (hi x) (hi x0)|)
          ≤ Bg * (2 * δe) := by
        refine mul_le_mul_of_nonneg_left (by linarith) hBg0
      have s2' : Bg * (|max (lo x) (lo x0) - lo x0| + |min (hi x) (hi x0) - hi x0|)
          ≤ Bg * (2 * δe) := by
        refine mul_le_mul_of_nonneg_left (by linarith) hBg0
      have e5 : Bg * (2 * δe) ≤ ε / 2 := by linarith [hδe4]
      have htri : |(∫ u in lo x..hi x, Φ (x, u) / u)
          - (∫ u in lo x0..hi x0, Φ (x0, u) / u)|
          ≤ Bg * (2 * δe) + η * Lb + Bg * (2 * δe) := by
        have hsum : (∫ u in lo x..hi x, Φ (x, u) / u)
            - (∫ u in lo x0..hi x0, Φ (x0, u) / u)
            = ((∫ u in lo x..hi x, Φ (x, u) / u)
                - (∫ u in (max (lo x) (lo x0))..(min (hi x) (hi x0)), Φ (x, u) / u))
              + ((∫ u in (max (lo x) (lo x0))..(min (hi x) (hi x0)), Φ (x, u) / u)
                - (∫ u in (max (lo x) (lo x0))..(min (hi x) (hi x0)), Φ (x0, u) / u))
              + ((∫ u in (max (lo x) (lo x0))..(min (hi x) (hi x0)), Φ (x0, u) / u)
                - (∫ u in lo x0..hi x0, Φ (x0, u) / u)) := by ring
        rw [hsum]
        refine (abs_add_three _ _ _).trans ?_
        linarith [s1', s2', s3]
      linarith [htri, e5, hηLb]
    · have hBA : min (hi x) (hi x0) < max (lo x) (lo x0) := lt_of_not_ge hAB
      have hx' := hr x hx
      have hx0' := hr x0 hx0
      have hdisj : hi x < lo x0 ∨ hi x0 < lo x := by
        by_contra hcon
        push_neg at hcon
        obtain ⟨hcb, had⟩ := hcon
        have hA : lo x ≤ min (hi x) (hi x0) := le_min hx'.2.1 had
        have hB : lo x0 ≤ min (hi x) (hi x0) := le_min hcb hx0'.2.1
        exact not_le.mpr hBA (max_le hA hB)
      have hIa := hseg x hx
      have hId := hseg x0 hx0
      have b1 : |∫ u in lo x..hi x, Φ (x, u) / u| ≤ Bg * δe := by
        refine hIa.trans (mul_le_mul_of_nonneg_left ?_ hBg0)
        rcases hdisj with h | h
        · linarith
        · linarith
      have b2 : |∫ u in lo x0..hi x0, Φ (x0, u) / u| ≤ Bg * δe := by
        refine hId.trans (mul_le_mul_of_nonneg_left ?_ hBg0)
        rcases hdisj with h | h
        · linarith
        · linarith
      have e5 : Bg * (2 * δe) ≤ ε / 2 := by linarith [hδe4]
      have h1 := abs_sub_le ((∫ u in lo x..hi x, Φ (x, u) / u)) 0
        (∫ u in lo x0..hi x0, Φ (x0, u) / u)
      simp only [sub_zero, zero_sub, abs_neg] at h1
      linarith [h1, b1, b2, e5]

-- END OMOS helpers



/-- The filtered product over two coordinates is the iterated filtered sum. -/
private theorem qs_nest2 (S : Finset ℕ) (P1 : ℕ → Prop) (P2 : ℕ → ℕ → Prop)
    [DecidablePred P1] [DecidableRel P2] (G : ℕ → ℕ → ℝ) :
    ∑ q ∈ (S ×ˢ S).filter (fun q => P1 q.1 ∧ P2 q.1 q.2), G q.1 q.2
      = ∑ p1 ∈ S.filter P1, ∑ p2 ∈ S.filter (P2 p1), G p1 p2 := by
  classical
  have cell : ∀ (R : ℕ → ℕ → Prop) [DecidableRel R] (X : Prop) [Decidable X] (q : ℕ)
      (Z : ℕ → ℝ),
      (∑ y ∈ S, (if (X ∧ R q y) then Z y else 0))
        = if X then ∑ y ∈ S.filter (R q), Z y else 0 := by
    intro R _ X _ q Z
    by_cases hX : X
    · rw [if_pos hX, Finset.sum_filter]
      refine Finset.sum_congr rfl fun y _ => ?_
      by_cases hR : R q y
      · rw [if_pos (by exact ⟨hX, hR⟩), if_pos hR]
      · rw [if_neg (fun h => hR h.2), if_neg hR]
    · rw [if_neg hX]
      exact Finset.sum_eq_zero fun y _ => if_neg (fun h => hX h.1)
  have hL : (∑ q ∈ (S ×ˢ S).filter (fun q => P1 q.1 ∧ P2 q.1 q.2), G q.1 q.2)
      = ∑ p1 ∈ S, ∑ p2 ∈ S, (if (P1 p1 ∧ P2 p1 p2) then G p1 p2 else 0) := by
    rw [Finset.sum_filter, Finset.sum_product]
  have h2 : ∀ p1, (∑ p2 ∈ S, (if (P1 p1 ∧ P2 p1 p2) then G p1 p2 else 0))
      = if P1 p1 then ∑ p2 ∈ S.filter (P2 p1), G p1 p2 else 0 := by
    intro p1
    exact cell P2 (P1 p1) p1 (fun p2 => G p1 p2)
  have hR : (∑ p1 ∈ S, ∑ p2 ∈ S, (if (P1 p1 ∧ P2 p1 p2) then G p1 p2 else 0))
      = ∑ p1 ∈ S.filter P1, ∑ p2 ∈ S.filter (P2 p1), G p1 p2 := by
    rw [show (∑ p1 ∈ S, ∑ p2 ∈ S, (if (P1 p1 ∧ P2 p1 p2) then G p1 p2 else 0))
        = ∑ p1 ∈ S, (if P1 p1 then ∑ p2 ∈ S.filter (P2 p1), G p1 p2 else 0) from
      Finset.sum_congr rfl fun p1 _ => h2 p1]
    rw [Finset.sum_filter]
  rw [hL, hR]

/-- Wu 2004 page 39 equation 10.5, the two variable prime Riemann sum over the closed
region: prime pairs with `log p / log N` in the closed interval `a` to `b` and
`log q / log N` between the closed curves `lo` and `hi`, weighted by a continuous `g`,
tend to the double integral of `g` over `t u`. -/
private theorem prc_closed_riemann_aux {a b : ℝ} {lo hi : ℝ → ℝ} {g : ℝ × ℝ → ℝ}
    (ha : 0 < a) (hab : a ≤ b) (hb1 : b ≤ 1)
    (hloc : ContinuousOn lo (Icc a b)) (hhic : ContinuousOn hi (Icc a b))
    (hlo0 : ∀ t ∈ Icc a b, 0 < lo t) (hlohi : ∀ t ∈ Icc a b, lo t ≤ hi t)
    (hhi1 : ∀ t ∈ Icc a b, hi t ≤ 1)
    (hg : ContinuousOn g {x : ℝ × ℝ | x.1 ∈ Icc a b ∧ x.2 ∈ Icc (lo x.1) (hi x.1)}) :
    Tendsto (fun N : ℕ => ∑ q ∈ (Finset.range (N + 1) ×ˢ Finset.range (N + 1)).filter
        (fun q : ℕ × ℕ => q.1.Prime ∧ q.2.Prime ∧
          log (q.1 : ℝ) / log N ∈ Icc a b ∧
          log (q.2 : ℝ) / log N ∈
            Icc (lo (log (q.1 : ℝ) / log N)) (hi (log (q.1 : ℝ) / log N))),
        g (log (q.1 : ℝ) / log N, log (q.2 : ℝ) / log N) / ((q.1 : ℝ) * q.2)) atTop
      (𝓝 (∫ t in a..b, ∫ u in lo t..hi t, g (t, u) / (t * u))) := by
  classical
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨t0, ht0, hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr hab) hloc
  set m : ℝ := lo t0 with hmdef
  have hm : 0 < m := hlo0 t0 ht0
  set K1 : Set (ℝ × ℝ × ℝ × ℝ) := Icc a b ×ˢ ({0} : Set ℝ) ×ˢ {0} ×ˢ {0} with hK1def
  have hK1c : IsCompact K1 := by
    rw [hK1def]
    exact isCompact_Icc.prod (isCompact_singleton.prod (isCompact_singleton.prod
      isCompact_singleton))
  set L : ℝ × ℝ × ℝ × ℝ → ℝ := fun x => lo x.1 with hLdef
  set H : ℝ × ℝ × ℝ × ℝ → ℝ := fun x => hi x.1 with hHdef
  set Ψ : (ℝ × ℝ × ℝ × ℝ) × ℝ → ℝ := fun p => g (p.1.1, p.2) with hΨdef
  have hLc : ContinuousOn L K1 := by
    refine hloc.comp (continuous_fst.continuousOn) ?_
    intro x hx
    rw [hK1def] at hx
    exact hx.1
  have hHc : ContinuousOn H K1 := by
    refine hhic.comp (continuous_fst.continuousOn) ?_
    intro x hx
    rw [hK1def] at hx
    exact hx.1
  have hr : ∀ θ ∈ K1, m ≤ L θ ∧ L θ ≤ H θ ∧ H θ ≤ 1 := by
    intro θ hθ
    rw [hK1def] at hθ
    have hmem : θ.1 ∈ Icc a b := hθ.1
    exact ⟨hmin hmem, hlohi θ.1 hmem, hhi1 θ.1 hmem⟩
  have hmaps : ∀ p : (ℝ × ℝ × ℝ × ℝ) × ℝ, p.1 ∈ K1 → p.2 ∈ Icc (L p.1) (H p.1) →
      (p.1.1, p.2) ∈ {x : ℝ × ℝ | x.1 ∈ Icc a b ∧ x.2 ∈ Icc (lo x.1) (hi x.1)} := by
    intro p hp1 hp2
    rw [hK1def] at hp1
    exact ⟨hp1.1, hp2⟩
  have hΨc : ContinuousOn Ψ
      {p : (ℝ × ℝ × ℝ × ℝ) × ℝ | p.1 ∈ K1 ∧ p.2 ∈ Icc (L p.1) (H p.1)} := by
    have hcont : ContinuousOn (fun p : (ℝ × ℝ × ℝ × ℝ) × ℝ => (p.1.1, p.2))
        {p : (ℝ × ℝ × ℝ × ℝ) × ℝ | p.1 ∈ K1 ∧ p.2 ∈ Icc (L p.1) (H p.1)} :=
      continuous_fst.fst.continuousOn.prodMk continuous_snd.continuousOn
    exact hg.comp hcont (fun p hp => hmaps p hp.1 hp.2)
  -- inner stage, uniform over the first coordinate
  have hinner := qs_stage (K := K1) (lo := L) (hi := H) (m := m) hK1c hm hLc hHc hr
    (A := fun (_ : ℕ) (p : (ℝ × ℝ × ℝ × ℝ) × ℝ) => Ψ p) (Ψ := Ψ) hΨc
    (fun e he => ⟨0, fun N _ p _ => by
      have hz : |Ψ p - Ψ p| = 0 := by rw [sub_self, abs_zero]
      rw [hz]; exact le_of_lt he⟩)
  -- continuity of the inner integral in the first coordinate
  have hGcont : ContinuousOn (fun t : ℝ => ∫ u in lo t..hi t, g (t, u) / u) (Icc a b) := by
    have hiter := qs_cont_iter (K := K1) (lo := L) (hi := H) (mm := m) hm hK1c hLc hHc hr
      (Φ := Ψ) hΨc
    have hsub : Set.MapsTo (fun t : ℝ => ((t, (0 : ℝ), 0, 0) : ℝ × ℝ × ℝ × ℝ))
        (Icc a b) K1 := by
      intro t ht
      rw [hK1def]
      exact ⟨ht, rfl, rfl, rfl⟩
    have hcomp := hiter.comp
      (by fun_prop : Continuous (fun t : ℝ => ((t, (0 : ℝ), 0, 0) : ℝ × ℝ × ℝ × ℝ))).continuousOn
      hsub
    have hfun : (fun t : ℝ => ∫ u in lo t..hi t, g (t, u) / u)
        = ((fun θ : ℝ × ℝ × ℝ × ℝ => ∫ u in L θ..H θ, Ψ (θ, u) / u) ∘
            fun t : ℝ => (t, (0 : ℝ), 0, 0)) := by
      funext t
      simp only [Function.comp, hLdef, hHdef, hΨdef]
    rw [hfun]
    exact hcomp
  -- outer stage
  have houter := qs_stage (K := ({0} : Set ℝ) ×ˢ {0} ×ˢ {0} ×ˢ {0})
    (lo := fun _ => a) (hi := fun _ => b) (m := a)
    (isCompact_singleton.prod (isCompact_singleton.prod (isCompact_singleton.prod
      isCompact_singleton)))
    ha continuousOn_const continuousOn_const (fun θ _ => ⟨le_refl a, hab, hb1⟩)
    (A := fun (N : ℕ) (p : (ℝ × ℝ × ℝ × ℝ) × ℝ) =>
      ∑ q ∈ (Finset.range (N + 1)).filter
        (fun q : ℕ => q.Prime ∧ log (q : ℝ) / log N ∈ Icc (lo p.2) (hi p.2)),
        g (p.2, log (q : ℝ) / log N) / (q : ℝ))
    (Ψ := fun p : (ℝ × ℝ × ℝ × ℝ) × ℝ => ∫ u in lo p.2..hi p.2, g (p.2, u) / u)
    (by
      have hcont : ContinuousOn (fun p : (ℝ × ℝ × ℝ × ℝ) × ℝ => p.2)
          {p : (ℝ × ℝ × ℝ × ℝ) × ℝ | p.1 ∈ ({0} : Set ℝ) ×ˢ {0} ×ˢ {0} ×ˢ {0} ∧
            p.2 ∈ Icc a b} := continuous_snd.continuousOn
      have hmaps : ∀ p ∈ {p : (ℝ × ℝ × ℝ × ℝ) × ℝ |
          p.1 ∈ ({0} : Set ℝ) ×ˢ {0} ×ˢ {0} ×ˢ {0} ∧ p.2 ∈ Icc a b}, p.2 ∈ Icc a b :=
        fun p hp => hp.2
      exact hGcont.comp hcont hmaps)
    (fun e he => by
      obtain ⟨N₀, hN₀⟩ := hinner e he
      refine ⟨N₀, fun N hN p hp => ?_⟩
      have hp2 : p.2 ∈ Icc a b := hp.2
      have hθ : ((p.2, (0 : ℝ), 0, 0) : ℝ × ℝ × ℝ × ℝ) ∈ K1 := by
        rw [hK1def]; exact ⟨hp2, rfl, rfl, rfl⟩
      have hN₀' := hN₀ N hN _ hθ
      simpa only [hLdef, hHdef, hΨdef] using hN₀')
  obtain ⟨N2, hN2⟩ := houter (ε / 2) (by linarith)
  refine ⟨N2, fun N hN => ?_⟩
  have hnest := qs_nest2 (Finset.range (N + 1))
    (fun p : ℕ => p.Prime ∧ log (p : ℝ) / log N ∈ Icc a b)
    (fun p1 p2 : ℕ => p2.Prime ∧ log (p2 : ℝ) / log N ∈ Icc (lo (log (p1 : ℝ) / log N))
      (hi (log (p1 : ℝ) / log N)))
    (fun p1 p2 => g (log (p1 : ℝ) / log N, log (p2 : ℝ) / log N) / ((p1 : ℝ) * p2))
  have hsets : (Finset.range (N + 1) ×ˢ Finset.range (N + 1)).filter
      (fun q : ℕ × ℕ => q.1.Prime ∧ q.2.Prime ∧
        log (q.1 : ℝ) / log N ∈ Icc a b ∧
        log (q.2 : ℝ) / log N ∈
          Icc (lo (log (q.1 : ℝ) / log N)) (hi (log (q.1 : ℝ) / log N)))
      = (Finset.range (N + 1) ×ˢ Finset.range (N + 1)).filter
        (fun q : ℕ × ℕ => (fun p : ℕ => p.Prime ∧ log (p : ℝ) / log N ∈ Icc a b) q.1 ∧
          (fun p1 p2 : ℕ => p2.Prime ∧ log (p2 : ℝ) / log N ∈
            Icc (lo (log (p1 : ℝ) / log N)) (hi (log (p1 : ℝ) / log N))) q.1 q.2) := by
    refine Finset.filter_congr fun q _ => ?_
    tauto
  have hsplit : ∀ p1 : ℕ, (∑ p2 ∈ (Finset.range (N + 1)).filter
        (fun p2 : ℕ => p2.Prime ∧ log (p2 : ℝ) / log N ∈
          Icc (lo (log (p1 : ℝ) / log N)) (hi (log (p1 : ℝ) / log N))),
        g (log (p1 : ℝ) / log N, log (p2 : ℝ) / log N) / ((p1 : ℝ) * p2))
      = (∑ p2 ∈ (Finset.range (N + 1)).filter
        (fun p2 : ℕ => p2.Prime ∧ log (p2 : ℝ) / log N ∈
          Icc (lo (log (p1 : ℝ) / log N)) (hi (log (p1 : ℝ) / log N))),
        g (log (p1 : ℝ) / log N, log (p2 : ℝ) / log N) / (p2 : ℝ)) / (p1 : ℝ) := by
    intro p1
    rw [Finset.sum_div]
    exact Finset.sum_congr rfl fun p2 _ => by rw [div_div]; ring
  rw [hsets, hnest]
  simp only [hsplit]
  have h1 := hN2 N hN ((0, (0 : ℝ), 0, 0) : ℝ × ℝ × ℝ × ℝ) ⟨rfl, rfl, rfl, rfl⟩
  have hgoal : (∫ t in a..b, ∫ u in lo t..hi t, g (t, u) / (t * u))
      = ∫ t in a..b, (∫ u in lo t..hi t, g (t, u) / u) / t := by
    refine intervalIntegral.integral_congr fun t ht => ?_
    have hcongr : (∫ u in lo t..hi t, g (t, u) / (t * u))
        = ∫ u in lo t..hi t, (g (t, u) / u) / t := by
      exact intervalIntegral.integral_congr fun u hu => by rw [div_div]; ring
    rw [hcongr, intervalIntegral.integral_div]
  rw [hgoal]
  rw [Real.dist_eq]
  exact lt_of_le_of_lt h1 (by linarith)

end PrcTransplant

/-- LEAF: Wu 2004 page 39 equation 10.5, the Riemann sum step over the closed region:
given the one dimensional Mertens limit on every interval, the sum over prime pairs of the
closed region of g of t and u over p q tends to the double integral of g over t u, by
approximating the region and g with finitely many rectangles. Class HARD. -/
theorem prc_closed_riemann {a b : ℝ} {lo hi : ℝ → ℝ} {g : ℝ × ℝ → ℝ}
    (ha : 0 < a) (hab : a ≤ b) (hb1 : b ≤ 1)
    (hlo : ContinuousOn lo (Icc a b)) (hhi : ContinuousOn hi (Icc a b))
    (hlo0 : ∀ t ∈ Icc a b, 0 < lo t) (hlohi : ∀ t ∈ Icc a b, lo t ≤ hi t)
    (hhi1 : ∀ t ∈ Icc a b, hi t ≤ 1)
    (hg : ContinuousOn g {x : ℝ × ℝ | x.1 ∈ Icc a b ∧ x.2 ∈ Icc (lo x.1) (hi x.1)})
    (hM : ∀ a' b' : ℝ, 0 < a' → a' ≤ b' → b' ≤ 1 →
      Tendsto (fun N : ℕ => prcMertens a' b' N) atTop (𝓝 (log b' - log a'))) :
    Tendsto (fun N : ℕ => ∑ q ∈ prcClosed a b lo hi N,
      g (log (q.1 : ℝ) / log N, log (q.2 : ℝ) / log N) / ((q.1 : ℝ) * q.2)) atTop
      (𝓝 (∫ t in a..b, ∫ u in lo t..hi t, g (t, u) / (t * u))) := by
  have _hbase := hM a b ha hab hb1
  simpa only [prcClosed] using
    prc_closed_riemann_aux (lo := lo) (hi := hi) (g := g)
      ha hab hb1 hlo hhi hlo0 hlohi hhi1 hg



/-! ## Private helpers for the boundary step, Wu 2004 page 39 equation 10.5.

These restate, with private names so that no other module's names are shadowed, the
lab's already drafted boundary estimates: the closed region is compact, so a continuous
weight is bounded on it, at most 3 + 1/a primes in the region are on a level t = a or
t = b or divide N, and the reciprocal mass on the boundary curves and on the primes
dividing N vanishes. -/

/-- The closed region between two continuous curves is compact. -/
private theorem prc_pv_region_isCompact {a b : ℝ} {lo hi : ℝ → ℝ}
    (hlo : ContinuousOn lo (Icc a b)) (hhi : ContinuousOn hi (Icc a b))
    (hlo0 : ∀ t ∈ Icc a b, 0 < lo t) (hhi1 : ∀ t ∈ Icc a b, hi t ≤ 1) :
    IsCompact {x : ℝ × ℝ | x.1 ∈ Icc a b ∧ x.2 ∈ Icc (lo x.1) (hi x.1)} := by
  have hs : IsClosed (Icc a b ×ˢ (univ : Set ℝ)) := isClosed_Icc.prod isClosed_univ
  have hf : ContinuousOn (fun x : ℝ × ℝ => (lo x.1, x.2, hi x.1)) (Icc a b ×ˢ univ) := by
    have h1 : ContinuousOn (fun x : ℝ × ℝ => lo x.1) (Icc a b ×ˢ univ) :=
      hlo.comp continuousOn_fst (fun x hx => hx.1)
    have h2 : ContinuousOn (fun x : ℝ × ℝ => hi x.1) (Icc a b ×ˢ univ) :=
      hhi.comp continuousOn_fst (fun x hx => hx.1)
    exact h1.prodMk (continuousOn_snd.prodMk h2)
  have ht : IsClosed {y : ℝ × ℝ × ℝ | y.1 ≤ y.2.1 ∧ y.2.1 ≤ y.2.2} :=
    (isClosed_le continuous_fst (continuous_fst.comp continuous_snd)).inter
      (isClosed_le (continuous_fst.comp continuous_snd) (continuous_snd.comp continuous_snd))
  have hcl := hf.preimage_isClosed_of_isClosed hs ht
  refine ((isCompact_Icc (a := a) (b := b)).prod
    (isCompact_Icc (a := (0 : ℝ)) (b := 1))).of_isClosed_subset ?_ ?_
  · convert hcl using 1
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_prod, Set.mem_univ, and_true,
      Set.mem_preimage, Set.mem_Icc]
  · intro x hx
    refine ⟨hx.1, ?_, ?_⟩
    · exact (hlo0 _ hx.1).le.trans hx.2.1
    · exact hx.2.2.trans (hhi1 _ hx.1)

/-- Wu 2004 page 39, divisor count: distinct primes dividing N, each at least N to the a,
number at most 1 / a, since their product divides N. -/
private theorem prc_pv_card_dvd_bound {N : ℕ} {a : ℝ} (ha : 0 < a) (hN : 2 ≤ N) (s : Finset ℕ)
    (hs : ∀ p ∈ s, p.Prime ∧ p ∣ N ∧ (N : ℝ) ^ a ≤ p) : (s.card : ℝ) ≤ 1 / a := by
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hL : 0 < log (N : ℝ) := log_pos (by exact_mod_cast (by omega : 1 < N))
  have hdvd : (∏ p ∈ s, p) ∣ N :=
    Finset.prod_primes_dvd N (fun p hp => (hs p hp).1.prime) (fun p hp => (hs p hp).2.1)
  have hle : (∏ p ∈ s, p) ≤ N := Nat.le_of_dvd (by omega) hdvd
  have h1 : ((N : ℝ) ^ a) ^ s.card ≤ ∏ p ∈ s, (p : ℝ) := by
    rw [← Finset.prod_const]
    gcongr with p hp
    exact (hs p hp).2.2
  have h2 : ∏ p ∈ s, (p : ℝ) ≤ N := by rw [← Nat.cast_prod]; exact_mod_cast hle
  have h3 : ((N : ℝ) ^ a) ^ s.card ≤ N := h1.trans h2
  rw [← Real.rpow_natCast, ← Real.rpow_mul hN0.le] at h3
  have h4 := Real.log_le_log (by positivity) h3
  rw [Real.log_rpow hN0] at h4
  have h5 : a * s.card ≤ 1 := (mul_le_iff_le_one_left hL).mp h4
  rw [le_div_iff₀ ha]
  linarith

/-- At most one positive integer has log p / log N equal to a given level c. -/
private theorem prc_pv_card_level_le_one {N : ℕ} (hN : 2 ≤ N) (c : ℝ) (s : Finset ℕ)
    (hs : ∀ p ∈ s, 0 < p ∧ log (p : ℝ) / log N = c) : s.card ≤ 1 := by
  have hL : 0 < log (N : ℝ) := log_pos (by exact_mod_cast (by omega : 1 < N))
  refine Finset.card_le_one.2 fun x hx y hy => ?_
  obtain ⟨x0, hx1⟩ := hs x hx
  obtain ⟨y0, hy1⟩ := hs y hy
  have hxy : log (x : ℝ) = log (y : ℝ) := by
    rw [← hy1, div_left_inj' hL.ne'] at hx1; exact hx1
  have := Real.log_injOn_pos (Set.mem_Ioi.2 (by exact_mod_cast x0 : (0 : ℝ) < x))
    (Set.mem_Ioi.2 (by exact_mod_cast y0 : (0 : ℝ) < y)) hxy
  exact_mod_cast this

/-- Reciprocal mass of a set of primes at least N to the c, each on one of two levels or
dividing N: at most 3 + 1 / c times N to the minus c. -/
private theorem prc_pv_level_sum_bound {N : ℕ} (hN : 2 ≤ N) {c c1 c2 : ℝ} (hc : 0 < c) (R : Finset ℕ)
    (hR : ∀ r ∈ R, r.Prime ∧ (N : ℝ) ^ c ≤ r ∧
      (log (r : ℝ) / log N = c1 ∨ log (r : ℝ) / log N = c2 ∨ r ∣ N)) :
    ∑ r ∈ R, 1 / (r : ℝ) ≤ (3 + 1 / c) * ((N : ℝ) ^ c)⁻¹ := by
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hsplit : R ⊆ R.filter (fun r : ℕ => log (r : ℝ) / log N = c1) ∪
      R.filter (fun r : ℕ => log (r : ℝ) / log N = c2) ∪ R.filter (fun r : ℕ => r ∣ N) := by
    intro r hr
    rcases (hR r hr).2.2 with h | h | h
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_filter.2 ⟨hr, h⟩))
    · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.2 ⟨hr, h⟩))
    · exact Finset.mem_union_right _ (Finset.mem_filter.2 ⟨hr, h⟩)
  have c1' := prc_pv_card_level_le_one hN c1 (R.filter (fun r : ℕ => log (r : ℝ) / log N = c1))
    (fun r hr => ⟨(hR r (Finset.mem_filter.1 hr).1).1.pos, (Finset.mem_filter.1 hr).2⟩)
  have c2' := prc_pv_card_level_le_one hN c2 (R.filter (fun r : ℕ => log (r : ℝ) / log N = c2))
    (fun r hr => ⟨(hR r (Finset.mem_filter.1 hr).1).1.pos, (Finset.mem_filter.1 hr).2⟩)
  have c3 := prc_pv_card_dvd_bound hc hN (R.filter (fun r : ℕ => r ∣ N))
    (fun r hr => ⟨(hR r (Finset.mem_filter.1 hr).1).1, (Finset.mem_filter.1 hr).2,
      (hR r (Finset.mem_filter.1 hr).1).2.1⟩)
  have hc := (Finset.card_le_card hsplit).trans
    ((Finset.card_union_le _ _).trans (Nat.add_le_add_right (Finset.card_union_le _ _) _))
  have hc' : (R.card : ℝ) ≤ ((R.filter (fun r : ℕ => log (r : ℝ) / log N = c1)).card : ℝ) +
      ((R.filter (fun r : ℕ => log (r : ℝ) / log N = c2)).card : ℝ) +
      ((R.filter (fun r : ℕ => r ∣ N)).card : ℝ) := by exact_mod_cast hc
  have c1'' : ((R.filter (fun r : ℕ => log (r : ℝ) / log N = c1)).card : ℝ) ≤ 1 := by
    exact_mod_cast c1'
  have c2'' : ((R.filter (fun r : ℕ => log (r : ℝ) / log N = c2)).card : ℝ) ≤ 1 := by
    exact_mod_cast c2'
  have hcard : (R.card : ℝ) ≤ 3 + 1 / c := by linarith
  have hy : (0 : ℝ) < (N : ℝ) ^ c := rpow_pos_of_pos hN0 c
  calc ∑ r ∈ R, 1 / (r : ℝ) ≤ ∑ _r ∈ R, ((N : ℝ) ^ c)⁻¹ := by
        refine Finset.sum_le_sum fun r hr => ?_
        rw [one_div]
        exact inv_anti₀ hy (hR r hr).2.1
    _ = R.card * ((N : ℝ) ^ c)⁻¹ := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (3 + 1 / c) * ((N : ℝ) ^ c)⁻¹ := mul_le_mul_of_nonneg_right hcard (inv_nonneg.2 hy.le)

/-- Wu 2004 page 39 equation 10.5, boundary mass in the first coordinate: given
the Mertens interval limit, the reciprocal mass of the pairs of the closed region set
with t equal a or b, or with the first prime dividing N, tends to zero. At most two
primes sit on t equal a or b, at most 1 / a primes at least N to the a divide N, each
has 1 / p at most N to the minus a, and the second coordinate carries a bounded Mertens
mass. PROVED, CLOUD S132. -/
private theorem prc_pv_boundary_first {a b : ℝ} {lo hi : ℝ → ℝ}
    (ha : 0 < a) (hab : a ≤ b) (hb1 : b ≤ 1)
    (hlo : ContinuousOn lo (Icc a b)) (hhi : ContinuousOn hi (Icc a b))
    (hlo0 : ∀ t ∈ Icc a b, 0 < lo t) (hlohi : ∀ t ∈ Icc a b, lo t ≤ hi t)
    (hhi1 : ∀ t ∈ Icc a b, hi t ≤ 1)
    (hM : ∀ a' b' : ℝ, 0 < a' → a' ≤ b' → b' ≤ 1 →
      Tendsto (fun N : ℕ => prcMertens a' b' N) atTop (𝓝 (log b' - log a'))) :
    Tendsto (fun N : ℕ => ∑ q ∈ (prcClosed a b lo hi N).filter
      (fun q => log (q.1 : ℝ) / log N = a ∨ log (q.1 : ℝ) / log N = b ∨ q.1 ∣ N), 1 / ((q.1 : ℝ) * q.2)) atTop (𝓝 0) := by
  obtain ⟨t0, ht0, hmin⟩ := isCompact_Icc.exists_isMinOn (Set.nonempty_Icc.2 hab) hlo
  have hm : 0 < lo t0 := hlo0 t0 ht0
  have hm1 : lo t0 ≤ 1 := (hlohi t0 ht0).trans (hhi1 t0 ht0)
  have hQ := hM (lo t0) 1 hm hm1 le_rfl
  have hpow : Tendsto (fun N : ℕ => (3 + 1 / a) * ((N : ℝ) ^ a)⁻¹) atTop (𝓝 0) := by
    have h := ((tendsto_rpow_atTop ha).comp tendsto_natCast_atTop_atTop).inv_tendsto_atTop
    simpa using h.const_mul (3 + 1 / a)
  have hprod := hpow.mul hQ
  rw [zero_mul] at hprod
  refine squeeze_zero' (Eventually.of_forall fun N => Finset.sum_nonneg fun q _ => by positivity)
    ?_ hprod
  filter_upwards [eventually_ge_atTop 2] with N hN
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  set P0 := (Finset.range (N + 1)).filter
    (fun p : ℕ => p.Prime ∧ log (p : ℝ) / log N ∈ Icc a b) with hP0
  set P := P0.filter (fun p : ℕ => log (p : ℝ) / log N = a ∨ log (p : ℝ) / log N = b ∨ p ∣ N)
    with hP
  set Q := (Finset.range (N + 1)).filter
    (fun p : ℕ => p.Prime ∧ log (p : ℝ) / log N ∈ Icc (lo t0) 1) with hQd
  have hsub : (prcClosed a b lo hi N).filter (fun q => log (q.1 : ℝ) / log N = a ∨ log (q.1 : ℝ) / log N = b ∨ q.1 ∣ N) ⊆ P ×ˢ Q := by
    intro q hq
    simp only [prcClosed, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hq
    obtain ⟨⟨⟨r1, r2⟩, p1, p2, ht, hu⟩, e⟩ := hq
    simp only [P, P0, Q, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
    exact ⟨⟨⟨r1, p1, ht⟩, e⟩, r2, p2, (hmin ht).trans hu.1, hu.2.trans (hhi1 _ ht)⟩
  have hPmem : ∀ p ∈ P, p.Prime ∧ (N : ℝ) ^ a ≤ p := by
    intro p hp
    simp only [P, P0, Finset.mem_filter] at hp
    exact ⟨hp.1.2.1, (prc_rpow_le_iff hN hp.1.2.1.pos a).2 hp.1.2.2.1⟩
  have hcard : (P.card : ℝ) ≤ 3 + 1 / a := by
    have hsplit : P ⊆ P.filter (fun p : ℕ => log (p : ℝ) / log N = a) ∪
        P.filter (fun p : ℕ => log (p : ℝ) / log N = b) ∪ P.filter (fun p : ℕ => p ∣ N) := by
      intro p hp
      have hp' := hp
      simp only [P, Finset.mem_filter] at hp'
      rcases hp'.2 with h | h | h
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_filter.2 ⟨hp, h⟩))
      · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.2 ⟨hp, h⟩))
      · exact Finset.mem_union_right _ (Finset.mem_filter.2 ⟨hp, h⟩)
    have c1 := prc_pv_card_level_le_one hN a (P.filter (fun p : ℕ => log (p : ℝ) / log N = a))
      (fun p hp => ⟨(hPmem p (Finset.mem_filter.1 hp).1).1.pos, (Finset.mem_filter.1 hp).2⟩)
    have c2 := prc_pv_card_level_le_one hN b (P.filter (fun p : ℕ => log (p : ℝ) / log N = b))
      (fun p hp => ⟨(hPmem p (Finset.mem_filter.1 hp).1).1.pos, (Finset.mem_filter.1 hp).2⟩)
    have c3 := prc_pv_card_dvd_bound ha hN (P.filter (fun p : ℕ => p ∣ N))
      (fun p hp => ⟨(hPmem p (Finset.mem_filter.1 hp).1).1, (Finset.mem_filter.1 hp).2,
        (hPmem p (Finset.mem_filter.1 hp).1).2⟩)
    have hc := (Finset.card_le_card hsplit).trans
      ((Finset.card_union_le _ _).trans (Nat.add_le_add_right (Finset.card_union_le _ _) _))
    have hc' : (P.card : ℝ) ≤ ((P.filter (fun p : ℕ => log (p : ℝ) / log N = a)).card : ℝ) +
        ((P.filter (fun p : ℕ => log (p : ℝ) / log N = b)).card : ℝ) +
        ((P.filter (fun p : ℕ => p ∣ N)).card : ℝ) := by exact_mod_cast hc
    have c1' : ((P.filter (fun p : ℕ => log (p : ℝ) / log N = a)).card : ℝ) ≤ 1 := by
      exact_mod_cast c1
    have c2' : ((P.filter (fun p : ℕ => log (p : ℝ) / log N = b)).card : ℝ) ≤ 1 := by
      exact_mod_cast c2
    linarith
  have hPsum : ∑ p ∈ P, 1 / (p : ℝ) ≤ (3 + 1 / a) * ((N : ℝ) ^ a)⁻¹ := by
    have hy : (0 : ℝ) < (N : ℝ) ^ a := rpow_pos_of_pos hN0 a
    calc ∑ p ∈ P, 1 / (p : ℝ) ≤ ∑ _p ∈ P, ((N : ℝ) ^ a)⁻¹ := by
          refine Finset.sum_le_sum fun p hp => ?_
          rw [one_div]
          exact inv_anti₀ hy (hPmem p hp).2
      _ = P.card * ((N : ℝ) ^ a)⁻¹ := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (3 + 1 / a) * ((N : ℝ) ^ a)⁻¹ :=
          mul_le_mul_of_nonneg_right hcard (inv_nonneg.2 hy.le)
  have hQnn : 0 ≤ prcMertens (lo t0) 1 N := Finset.sum_nonneg fun _ _ => by positivity
  calc ∑ q ∈ (prcClosed a b lo hi N).filter (fun q => log (q.1 : ℝ) / log N = a ∨ log (q.1 : ℝ) / log N = b ∨ q.1 ∣ N),
        1 / ((q.1 : ℝ) * q.2)
      ≤ ∑ q ∈ P ×ˢ Q, 1 / ((q.1 : ℝ) * q.2) :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
    _ = (∑ p ∈ P, 1 / (p : ℝ)) * prcMertens (lo t0) 1 N := by
        rw [Finset.sum_product, prcMertens, Finset.sum_mul_sum]
        refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun r _ => ?_
        rw [one_div_mul_one_div]
    _ ≤ (3 + 1 / a) * ((N : ℝ) ^ a)⁻¹ * prcMertens (lo t0) 1 N :=
        mul_le_mul_of_nonneg_right hPsum hQnn

/-- Wu 2004 page 39 equation 10.5, boundary mass in the second coordinate: given
the Mertens interval limit, the reciprocal mass of the pairs of the closed region set
with u equal lo t or hi t, or with the second prime dividing N, tends to zero. For each
first prime at most two second primes sit on the curves and at most 1 / m second primes
at least N to the m divide N, m the minimum of lo, each with 1 / q at most N to the
minus m, and the first coordinate carries a bounded Mertens mass. PROVED, CLOUD S132. -/
private theorem prc_pv_boundary_second {a b : ℝ} {lo hi : ℝ → ℝ}
    (ha : 0 < a) (hab : a ≤ b) (hb1 : b ≤ 1)
    (hlo : ContinuousOn lo (Icc a b)) (hhi : ContinuousOn hi (Icc a b))
    (hlo0 : ∀ t ∈ Icc a b, 0 < lo t) (hlohi : ∀ t ∈ Icc a b, lo t ≤ hi t)
    (hhi1 : ∀ t ∈ Icc a b, hi t ≤ 1)
    (hM : ∀ a' b' : ℝ, 0 < a' → a' ≤ b' → b' ≤ 1 →
      Tendsto (fun N : ℕ => prcMertens a' b' N) atTop (𝓝 (log b' - log a'))) :
    Tendsto (fun N : ℕ => ∑ q ∈ (prcClosed a b lo hi N).filter
      (fun q => log (q.2 : ℝ) / log N = lo (log (q.1 : ℝ) / log N) ∨ log (q.2 : ℝ) / log N = hi (log (q.1 : ℝ) / log N) ∨ q.2 ∣ N),
      1 / ((q.1 : ℝ) * q.2)) atTop (𝓝 0) := by
  obtain ⟨t0, ht0, hmin⟩ := isCompact_Icc.exists_isMinOn (Set.nonempty_Icc.2 hab) hlo
  have hm : 0 < lo t0 := hlo0 t0 ht0
  have hA := hM a b ha hab hb1
  have hpow : Tendsto (fun N : ℕ => (3 + 1 / lo t0) * ((N : ℝ) ^ lo t0)⁻¹) atTop (𝓝 0) := by
    have h := ((tendsto_rpow_atTop hm).comp tendsto_natCast_atTop_atTop).inv_tendsto_atTop
    simpa using h.const_mul (3 + 1 / lo t0)
  have hprod := hpow.mul hA
  rw [zero_mul] at hprod
  refine squeeze_zero' (Eventually.of_forall fun N => Finset.sum_nonneg fun q _ => by positivity)
    ?_ hprod
  filter_upwards [eventually_ge_atTop 2] with N hN
  set K := (3 + 1 / lo t0) * ((N : ℝ) ^ lo t0)⁻¹ with hK
  set P0 := (Finset.range (N + 1)).filter
    (fun p : ℕ => p.Prime ∧ log (p : ℝ) / log N ∈ Icc a b) with hP0
  set Q := (Finset.range (N + 1)).filter
    (fun p : ℕ => p.Prime ∧ log (p : ℝ) / log N ∈ Icc (lo t0) 1) with hQd
  have hsub : (prcClosed a b lo hi N).filter
      (fun q => log (q.2 : ℝ) / log N = lo (log (q.1 : ℝ) / log N) ∨ log (q.2 : ℝ) / log N = hi (log (q.1 : ℝ) / log N) ∨ q.2 ∣ N) ⊆
      (P0 ×ˢ Q).filter (fun q => log (q.2 : ℝ) / log N = lo (log (q.1 : ℝ) / log N) ∨ log (q.2 : ℝ) / log N = hi (log (q.1 : ℝ) / log N) ∨ q.2 ∣ N) := by
    intro q hq
    simp only [prcClosed, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hq
    obtain ⟨⟨⟨r1, r2⟩, p1, p2, ht, hu⟩, e⟩ := hq
    simp only [P0, Q, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
    exact ⟨⟨⟨r1, p1, ht⟩, r2, p2, (hmin ht).trans hu.1, hu.2.trans (hhi1 _ ht)⟩, e⟩
  have inner : ∀ p ∈ P0, ∑ r ∈ Q.filter (fun r : ℕ => log (r : ℝ) / log N =
      lo (log (p : ℝ) / log N) ∨ log (r : ℝ) / log N = hi (log (p : ℝ) / log N) ∨ r ∣ N),
      1 / (r : ℝ) ≤ K := by
    intro p _
    refine prc_pv_level_sum_bound hN (c1 := lo (log (p : ℝ) / log N)) (c2 := hi (log (p : ℝ) / log N))
      hm _ fun r hr => ?_
    simp only [Q, Finset.mem_filter, Finset.mem_range] at hr
    exact ⟨hr.1.2.1, (prc_rpow_le_iff hN hr.1.2.1.pos _).2 hr.1.2.2.1, hr.2⟩
  have hAnn : 0 ≤ prcMertens a b N := Finset.sum_nonneg fun _ _ => by positivity
  calc ∑ q ∈ (prcClosed a b lo hi N).filter
        (fun q => log (q.2 : ℝ) / log N = lo (log (q.1 : ℝ) / log N) ∨ log (q.2 : ℝ) / log N = hi (log (q.1 : ℝ) / log N) ∨ q.2 ∣ N), 1 / ((q.1 : ℝ) * q.2)
      ≤ ∑ q ∈ (P0 ×ˢ Q).filter (fun q => log (q.2 : ℝ) / log N = lo (log (q.1 : ℝ) / log N) ∨ log (q.2 : ℝ) / log N = hi (log (q.1 : ℝ) / log N) ∨ q.2 ∣ N),
        1 / ((q.1 : ℝ) * q.2) :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
    _ = ∑ p ∈ P0, 1 / (p : ℝ) * ∑ r ∈ Q.filter (fun r : ℕ => log (r : ℝ) / log N =
        lo (log (p : ℝ) / log N) ∨ log (r : ℝ) / log N = hi (log (p : ℝ) / log N) ∨ r ∣ N),
        1 / (r : ℝ) := by
        rw [Finset.sum_filter, Finset.sum_product]
        refine Finset.sum_congr rfl fun p _ => ?_
        rw [Finset.mul_sum, Finset.sum_filter (s := Q)]
        refine Finset.sum_congr rfl fun r _ => ?_
        exact if_congr Iff.rfl (one_div_mul_one_div _ _).symm rfl
    _ ≤ ∑ p ∈ P0, 1 / (p : ℝ) * K :=
        Finset.sum_le_sum fun p hp => mul_le_mul_of_nonneg_left (inner p hp) (by positivity)
    _ = K * prcMertens a b N := by rw [← Finset.sum_mul, prcMertens, mul_comm]

/-- Wu 2004 page 39 equation 10.5, the reciprocal boundary mass: the pairs of the closed
region set outside the open region set have reciprocal mass tending to zero, from the
proved `prc_pv_boundary_first` and `prc_pv_boundary_second`. -/
private theorem prc_pv_boundary_mass {a b : ℝ} {lo hi : ℝ → ℝ}
    (ha : 0 < a) (hab : a ≤ b) (hb1 : b ≤ 1)
    (hlo : ContinuousOn lo (Icc a b)) (hhi : ContinuousOn hi (Icc a b))
    (hlo0 : ∀ t ∈ Icc a b, 0 < lo t) (hlohi : ∀ t ∈ Icc a b, lo t ≤ hi t)
    (hhi1 : ∀ t ∈ Icc a b, hi t ≤ 1)
    (hM : ∀ a' b' : ℝ, 0 < a' → a' ≤ b' → b' ≤ 1 →
      Tendsto (fun N : ℕ => prcMertens a' b' N) atTop (𝓝 (log b' - log a'))) :
    Tendsto (fun N : ℕ => ∑ q ∈ prcClosed a b lo hi N \ prcOpen a b lo hi N,
      1 / ((q.1 : ℝ) * q.2)) atTop (𝓝 0) := by
  have h1 := prc_pv_boundary_first ha hab hb1 hlo hhi hlo0 hlohi hhi1 hM
  have h2 := prc_pv_boundary_second ha hab hb1 hlo hhi hlo0 hlohi hhi1 hM
  have h12 := h1.add h2
  rw [add_zero] at h12
  refine squeeze_zero' (Eventually.of_forall fun N => Finset.sum_nonneg fun q _ => by positivity)
    ?_ h12
  filter_upwards with N
  have hsub : prcClosed a b lo hi N \ prcOpen a b lo hi N ⊆
      (prcClosed a b lo hi N).filter (fun q => log (q.1 : ℝ) / log N = a ∨ log (q.1 : ℝ) / log N = b ∨ q.1 ∣ N) ∪
      (prcClosed a b lo hi N).filter (fun q => log (q.2 : ℝ) / log N = lo (log (q.1 : ℝ) / log N) ∨ log (q.2 : ℝ) / log N = hi (log (q.1 : ℝ) / log N) ∨ q.2 ∣ N) := by
    intro q hq
    rw [Finset.mem_sdiff] at hq
    obtain ⟨hC, hO⟩ := hq
    have hC' := hC
    simp only [prcClosed, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hC'
    obtain ⟨⟨r1, r2⟩, p1, p2, ht, hu⟩ := hC'
    by_cases e1 : log (q.1 : ℝ) / log N = a ∨ log (q.1 : ℝ) / log N = b ∨ q.1 ∣ N
    · exact Finset.mem_union_left _ (Finset.mem_filter.2 ⟨hC, e1⟩)
    by_cases e2 : log (q.2 : ℝ) / log N = lo (log (q.1 : ℝ) / log N) ∨ log (q.2 : ℝ) / log N = hi (log (q.1 : ℝ) / log N) ∨ q.2 ∣ N
    · exact Finset.mem_union_right _ (Finset.mem_filter.2 ⟨hC, e2⟩)
    exfalso
    apply hO
    push Not at e1 e2
    obtain ⟨a1, b1, d1⟩ := e1
    obtain ⟨a2, b2, d2⟩ := e2
    have ne1 : q.1 ≠ N := by rintro h; apply d1; rw [h]
    have ne2 : q.2 ≠ N := by rintro h; apply d2; rw [h]
    simp only [prcOpen, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
    exact ⟨⟨by omega, by omega⟩, p1, p2, (Nat.Prime.coprime_iff_not_dvd p1).2 d1,
      (Nat.Prime.coprime_iff_not_dvd p2).2 d2,
      ⟨lt_of_le_of_ne ht.1 (Ne.symm a1), lt_of_le_of_ne ht.2 b1⟩,
      ⟨lt_of_le_of_ne hu.1 (Ne.symm a2), lt_of_le_of_ne hu.2 b2⟩⟩
  refine (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity).trans ?_
  rw [← Finset.sum_union_inter]
  exact le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => by positivity)

/-- LEAF: Wu 2004 page 39 equation 10.5, the boundary step: given the one dimensional
Mertens limit, the weighted mass of the pairs in the closed region set but not in the
open region set tends to zero. These pairs lie on the curves t equal a or b, u equal lo t
or hi t, or have a prime dividing N or equal to N; g is bounded on the compact region.
Class MEDIUM. -/
theorem prc_boundary_weighted {a b : ℝ} {lo hi : ℝ → ℝ} {g : ℝ × ℝ → ℝ}
    (ha : 0 < a) (hab : a ≤ b) (hb1 : b ≤ 1)
    (hlo : ContinuousOn lo (Icc a b)) (hhi : ContinuousOn hi (Icc a b))
    (hlo0 : ∀ t ∈ Icc a b, 0 < lo t) (hlohi : ∀ t ∈ Icc a b, lo t ≤ hi t)
    (hhi1 : ∀ t ∈ Icc a b, hi t ≤ 1)
    (hg : ContinuousOn g {x : ℝ × ℝ | x.1 ∈ Icc a b ∧ x.2 ∈ Icc (lo x.1) (hi x.1)})
    (hM : ∀ a' b' : ℝ, 0 < a' → a' ≤ b' → b' ≤ 1 →
      Tendsto (fun N : ℕ => prcMertens a' b' N) atTop (𝓝 (log b' - log a'))) :
    Tendsto (fun N : ℕ => ∑ q ∈ prcClosed a b lo hi N \ prcOpen a b lo hi N,
      |g (log (q.1 : ℝ) / log N, log (q.2 : ℝ) / log N) / ((q.1 : ℝ) * q.2)|) atTop
      (𝓝 0) := by
  obtain ⟨M, hMb⟩ := (prc_pv_region_isCompact hlo hhi hlo0 hhi1).exists_bound_of_continuousOn hg
  have hmass := prc_pv_boundary_mass ha hab hb1 hlo hhi hlo0 hlohi hhi1 hM
  have hlim : Tendsto (fun N : ℕ => M * ∑ q ∈ prcClosed a b lo hi N \ prcOpen a b lo hi N,
      1 / ((q.1 : ℝ) * q.2)) atTop (𝓝 0) := by
    simpa using hmass.const_mul M
  refine squeeze_zero (fun N => Finset.sum_nonneg fun _ _ => abs_nonneg _) (fun N => ?_) hlim
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun q hq => ?_
  have hqC := (Finset.mem_sdiff.1 hq).1
  simp only [prcClosed, Finset.mem_filter] at hqC
  obtain ⟨-, hp, hq', ht, hu⟩ := hqC
  have hpos : (0 : ℝ) < (q.1 : ℝ) * q.2 := by
    have := hp.pos; have := hq'.pos; positivity
  have hb := hMb (log (q.1 : ℝ) / log N, log (q.2 : ℝ) / log N) ⟨ht, hu⟩
  rw [Real.norm_eq_abs] at hb
  rw [abs_div, abs_of_pos hpos, mul_one_div]
  exact div_le_div_of_nonneg_right hb hpos.le

/-- Wu 2004 page 39 equation 10.5 for any sets S N between `prcOpen` and `prcClosed`,
proved from the proved `prc_mertens_interval` and the LEAFs `prc_closed_riemann` and
`prc_boundary_weighted`. -/
theorem prc_region_riemann_of_sandwich {a b : ℝ} {lo hi : ℝ → ℝ} {g : ℝ × ℝ → ℝ}
    (ha : 0 < a) (hab : a ≤ b) (hb1 : b ≤ 1)
    (hlo : ContinuousOn lo (Icc a b)) (hhi : ContinuousOn hi (Icc a b))
    (hlo0 : ∀ t ∈ Icc a b, 0 < lo t) (hlohi : ∀ t ∈ Icc a b, lo t ≤ hi t)
    (hhi1 : ∀ t ∈ Icc a b, hi t ≤ 1)
    (hg : ContinuousOn g {x : ℝ × ℝ | x.1 ∈ Icc a b ∧ x.2 ∈ Icc (lo x.1) (hi x.1)})
    (S : ℕ → Finset (ℕ × ℕ))
    (hsub : ∀ᶠ N in atTop, S N ⊆ prcClosed a b lo hi N)
    (hsup : ∀ᶠ N in atTop, prcOpen a b lo hi N ⊆ S N) :
    Tendsto (fun N : ℕ => ∑ q ∈ S N,
      g (log (q.1 : ℝ) / log N, log (q.2 : ℝ) / log N) / ((q.1 : ℝ) * q.2)) atTop
      (𝓝 (∫ t in a..b, ∫ u in lo t..hi t, g (t, u) / (t * u))) := by
  have hM : ∀ a' b' : ℝ, 0 < a' → a' ≤ b' → b' ≤ 1 →
      Tendsto (fun N : ℕ => prcMertens a' b' N) atTop (𝓝 (log b' - log a')) :=
    fun _ _ h1 h2 h3 => prc_mertens_interval h1 h2 h3
  exact prc_sandwich (prcClosed a b lo hi) (prcOpen a b lo hi) S
    (fun N q => g (log (q.1 : ℝ) / log N, log (q.2 : ℝ) / log N) / ((q.1 : ℝ) * q.2))
    hsub hsup (prc_closed_riemann ha hab hb1 hlo hhi hlo0 hlohi hhi1 hg hM)
    (prc_boundary_weighted ha hab hb1 hlo hhi hlo0 hlohi hhi1 hg hM)

/-- Membership in `prcClosed` from the closed region conditions, N at least 2. -/
theorem prc_mem_closed {a b : ℝ} {lo hi : ℝ → ℝ} (hb1 : b ≤ 1)
    (hhi1 : ∀ t ∈ Icc a b, hi t ≤ 1) {N : ℕ} (hN : 2 ≤ N) {q : ℕ × ℕ}
    (p1 : q.1.Prime) (p2 : q.2.Prime) (ht : log (q.1 : ℝ) / log N ∈ Icc a b)
    (hu : log (q.2 : ℝ) / log N ∈ Icc (lo (log (q.1 : ℝ) / log N)) (hi (log (q.1 : ℝ) / log N))) :
    q ∈ prcClosed a b lo hi N := by
  simp only [prcClosed, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
  exact ⟨⟨prc_lt_succ_of_le_one hN p1.pos (ht.2.trans hb1),
    prc_lt_succ_of_le_one hN p2.pos (hu.2.trans (hhi1 _ ht))⟩, p1, p2, ht, hu⟩

end LeanLab.ChenDoubleSieve.PrimeRiemannCore
