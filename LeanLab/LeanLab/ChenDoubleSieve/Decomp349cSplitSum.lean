import LeanLab.ChenDoubleSieve.Decomp349c
import LeanLab.ChenDoubleSieve.Decomp349PrimeRiemannCore

/-!
Split of `refined_sum_tendsto` from Decomp349c.
Wu 2004 page 41 equation 10.12: prime partial summation turns each finite
refined sum into the printed integrals. The one tenth cutoff on the first prime
separates the `36/5` piece from the weight eight piece, one LEAF each.
Source: https://arxiv.org/pdf/0705.1652, page 41.
AI wrote the Lean code. Binary Goldbach is open.
-/
noncomputable section
open Real Finset Filter Set
open scoped Classical Topology
namespace LeanLab.ChenDoubleSieve.Task349.SplitSum
open Task275 Task348 Task349
open Wu04Functional (IsBuchstab)

/-! ## Explicit-rate Mertens input for the prime partial summation leaves

The leaves below are the two variable prime partial summations of Wu 2004 page 39
equation 10.5. The one dimensional input is Mertens' second theorem at the scale
`t = log p / log N`, needed here at an explicit rate and uniformly in the interval
endpoints. `prc_mertens_interval` of `Decomp349PrimeRiemannCore` states the limit;
this restates the same proof at the rate `5 / (a log N)` that it already establishes. -/

open LeanLab.ChenDoubleSieve.PrimeRiemannCore

/-- Wu 2004 page 39, Mertens' second theorem in the scale `t = log p / log N` with an
explicit rate: for `2 ≤ N` with `log 2 ≤ a * log N`, the reciprocal prime mass of the
primes with `log p / log N` in the closed interval `a` to `b` differs from `log b - log a`
by at most `5 / (a * log N)`. Explicit-rate form of `prc_mertens_interval`, proved from
the lab's explicit Mertens `LeanLab.AlmostPrimes.Decomp1528b.mertens2_block`. -/
private theorem prc_mertens_rate {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) (hb1 : b ≤ 1)
    {N : ℕ} (hN : 2 ≤ N) (hNa : log 2 ≤ a * log N) :
    |prcMertens a b N - (log b - log a)| ≤ 5 / (a * log N) := by
  have hNl : log 2 / a ≤ log (N : ℝ) := by
    rw [div_le_iff₀ ha]; linarith
  have hL : 0 < log (N : ℝ) := log_pos (by exact_mod_cast (by omega : 1 < N))
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast (by omega : 1 ≤ N)
  have hly : log ((N : ℝ) ^ a) = a * log N := log_rpow hN0 a
  have hlx : log ((N : ℝ) ^ b) = b * log N := log_rpow hN0 b
  have hy2 : 2 ≤ (N : ℝ) ^ a := by
    have h1 : log 2 ≤ a * log N := by rw [div_le_iff₀ ha] at hNl; linarith
    rw [← hly] at h1
    exact (log_le_log_iff (by norm_num) (rpow_pos_of_pos hN0 a)).mp h1
  have hyx : (N : ℝ) ^ a ≤ (N : ℝ) ^ b := rpow_le_rpow_of_exponent_le hN1 hab
  have hxN : (N : ℝ) ^ b ≤ N := by
    calc (N : ℝ) ^ b ≤ (N : ℝ) ^ (1 : ℝ) := rpow_le_rpow_of_exponent_le hN1 hb1
      _ = N := rpow_one _
  have hMB := LeanLab.AlmostPrimes.Decomp1528b.mertens2_block hy2 hyx
  have hlogdiff : log (log ((N : ℝ) ^ b)) - log (log ((N : ℝ) ^ a)) = log b - log a := by
    rw [hlx, hly, log_mul (ha.trans_le hab).ne' hL.ne', log_mul ha.ne' hL.ne']; ring
  rw [hlogdiff, hly] at hMB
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
    have hpN' : p ≤ N := by exact_mod_cast hpN
    exact ⟨Nat.lt_succ_of_le hpN', hpp, (prc_rpow_le_iff hN hpp.pos a).mp hp1.le,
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
  have hy1 : 1 / y ≤ 1 / (a * log N) := by
    rw [← hly]
    exact one_div_le_one_div_of_le (log_pos (by linarith))
      ((log_le_sub_one_of_pos (by linarith)).trans (by linarith))
  have h5 : 5 / (a * log N) = 4 / (a * log N) + 1 / (a * log N) := by ring
  rw [hsum, h5]
  rw [abs_le] at hMB ⊢
  constructor <;> linarith [hMB.1, hMB.2]

/-- Wu 2004 page 39 equation 10.5, the rectangular case of two variable prime partial
summation: over a product of a vertical band `log p / log N ∈ [a,b]` and a fixed
horizontal band `log q / log N ∈ [r,s]` the reciprocal prime pair mass tends to the
product of the two interval masses, `(log b - log a) * (log s - log r)`. The two
coordinates decouple, so this is two one dimensional Mertens limits multiplied. -/
private theorem prc_rect_riemann {a b r s c : ℝ} (ha : 0 < a) (hab : a ≤ b) (hb1 : b ≤ 1)
    (hr : 0 < r) (hrs : r ≤ s) (hs1 : s ≤ 1) :
    Tendsto (fun N : ℕ =>
      ∑ q ∈ (Finset.range (N + 1) ×ˢ Finset.range (N + 1)).filter (fun q : ℕ × ℕ =>
        q.1.Prime ∧ q.2.Prime ∧
          log (q.1 : ℝ) / log N ∈ Set.Icc a b ∧
          log (q.2 : ℝ) / log N ∈ Set.Icc r s),
        c / ((q.1 : ℝ) * q.2)) atTop
      (𝓝 (c * ((log b - log a) * (log s - log r)))) := by
  have hP := prc_mertens_interval ha hab hb1
  have hQ := prc_mertens_interval hr hrs hs1
  refine ((hP.mul hQ).const_mul c).congr' (Eventually.of_forall fun N => ?_)
  have hset : (Finset.range (N + 1) ×ˢ Finset.range (N + 1)).filter (fun q : ℕ × ℕ =>
        q.1.Prime ∧ q.2.Prime ∧
          log (q.1 : ℝ) / log N ∈ Set.Icc a b ∧
          log (q.2 : ℝ) / log N ∈ Set.Icc r s)
      = ((Finset.range (N + 1)).filter
          (fun p : ℕ => p.Prime ∧ log (p : ℝ) / log N ∈ Set.Icc a b)) ×ˢ
        ((Finset.range (N + 1)).filter
          (fun p : ℕ => p.Prime ∧ log (p : ℝ) / log N ∈ Set.Icc r s)) := by
    ext q
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range, Set.mem_Icc]
    tauto
  have hval : (∑ q ∈ (Finset.range (N + 1) ×ˢ Finset.range (N + 1)).filter (fun q : ℕ × ℕ =>
        q.1.Prime ∧ q.2.Prime ∧
          log (q.1 : ℝ) / log N ∈ Set.Icc a b ∧
          log (q.2 : ℝ) / log N ∈ Set.Icc r s),
        c / ((q.1 : ℝ) * q.2)) = c * (prcMertens a b N * prcMertens r s N) := by
    rw [hset, Finset.sum_product]
    have h1 : ∀ p ∈ (Finset.range (N + 1)).filter
          (fun p : ℕ => p.Prime ∧ log (p : ℝ) / log N ∈ Set.Icc a b),
        ∑ q ∈ (Finset.range (N + 1)).filter
            (fun p : ℕ => p.Prime ∧ log (p : ℝ) / log N ∈ Set.Icc r s),
          c / ((p : ℝ) * q)
          = (c / (p : ℝ)) * ∑ q ∈ (Finset.range (N + 1)).filter
              (fun p : ℕ => p.Prime ∧ log (p : ℝ) / log N ∈ Set.Icc r s),
            1 / (q : ℝ) := by
      intro p _
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun q _ => by ring
    rw [Finset.sum_congr rfl h1, ← Finset.sum_mul]
    have h2 : ∀ p ∈ (Finset.range (N + 1)).filter
          (fun p : ℕ => p.Prime ∧ log (p : ℝ) / log N ∈ Set.Icc a b),
        c / (p : ℝ) = c * (1 / (p : ℝ)) := fun p _ => by ring
    rw [Finset.sum_congr rfl h2, ← Finset.mul_sum]
    simp only [prcMertens]
    ring
  exact hval.symm

/-! ## Four variable prime partial summation, Wu 2004 page 39 equation 10.5

The four variable prime Riemann sum of Wu page 39 equation 10.5 is developed in full below:
the quantitative one dimensional Mertens bound uniform over the interval, the staircase
approximation of a continuous weight by cells, the single stage iteration uniform over a
parameter set, and the vanishing boundary mass between the closed and the open region.
The proof bodies are those of the in-tree `Decomp349cQuadRiemannSplit`, whose two region sets
are written out inline here because this file may introduce no new definition.
AI wrote the Lean code. Binary Goldbach is open. -/

-- BEGIN OMOS DeepSeek V4.1 Flash Low: uniform 4-variable Riemann staircase helpers
-- (private; every one of them is used by the proof of `qc_closed_riemann4` below)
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


/-! ## The three nested parameter regions of the four stage applications

The four variable closed region is summed one coordinate at a time, from the innermost
coordinate outwards.  At the innermost stage the free parameters are `t1 t2 t3`, at the
next `t1 t2`, then `t1`, and at the last none; each parameter tuple is coded as a four
tuple with the unused coordinates set to zero, so that every stage runs on the same
parameter space `ℝ × ℝ × ℝ × ℝ`. -/

/-- The three variable nested region, with the fourth coordinate zero, is compact. -/
private theorem qs_compactK3 {a b : ℝ} {l2 h2 l3 h3 : ℝ → ℝ}
    (hl2 : Continuous l2) (hh2 : Continuous h2) (hl3 : Continuous l3) (hh3 : Continuous h3)
    (hu2 : ∀ t1 ∈ Icc a b, 0 ≤ l2 t1 ∧ h2 t1 ≤ 1)
    (hu3 : ∀ t1 ∈ Icc a b, ∀ t2 ∈ Icc (l2 t1) (h2 t1), 0 ≤ l3 t2 ∧ h3 t2 ≤ 1) :
    IsCompact {θ : ℝ × ℝ × ℝ × ℝ | θ.1 ∈ Icc a b ∧ θ.2.1 ∈ Icc (l2 θ.1) (h2 θ.1) ∧
      θ.2.2.1 ∈ Icc (l3 θ.2.1) (h3 θ.2.1) ∧ θ.2.2.2 = 0} := by
  have hbox : IsCompact (Icc a b ×ˢ (Icc (0 : ℝ) 1 ×ˢ (Icc (0 : ℝ) 1 ×ˢ ({(0 : ℝ)} : Set ℝ)))) :=
    isCompact_Icc.prod (isCompact_Icc.prod (isCompact_Icc.prod isCompact_singleton))
  refine hbox.of_isClosed_subset ?_ ?_
  · have hc1 : IsClosed {θ : ℝ × ℝ × ℝ × ℝ | θ.1 ∈ Icc a b} :=
      isClosed_Icc.preimage (by fun_prop)
    have hc2 : IsClosed {θ : ℝ × ℝ × ℝ × ℝ | θ.2.1 ∈ Icc (l2 θ.1) (h2 θ.1)} := by
      have e : {θ : ℝ × ℝ × ℝ × ℝ | θ.2.1 ∈ Icc (l2 θ.1) (h2 θ.1)} =
          {θ : ℝ × ℝ × ℝ × ℝ | 0 ≤ θ.2.1 - l2 θ.1} ∩
            {θ : ℝ × ℝ × ℝ × ℝ | 0 ≤ h2 θ.1 - θ.2.1} := by
        ext θ
        simp only [Set.mem_setOf_eq, Set.mem_Icc, Set.mem_inter_iff]
        constructor
        · rintro ⟨h1, h2⟩
          exact ⟨by linarith, by linarith⟩
        · rintro ⟨h1, h2⟩
          exact ⟨by linarith, by linarith⟩
      rw [e]
      exact (IsClosed.preimage
        (by fun_prop : Continuous fun θ : ℝ × ℝ × ℝ × ℝ => θ.2.1 - l2 θ.1) isClosed_Ici).inter
        (IsClosed.preimage
          (by fun_prop : Continuous fun θ : ℝ × ℝ × ℝ × ℝ => h2 θ.1 - θ.2.1) isClosed_Ici)
    have hc3 : IsClosed {θ : ℝ × ℝ × ℝ × ℝ | θ.2.2.1 ∈ Icc (l3 θ.2.1) (h3 θ.2.1)} := by
      have e : {θ : ℝ × ℝ × ℝ × ℝ | θ.2.2.1 ∈ Icc (l3 θ.2.1) (h3 θ.2.1)} =
          {θ : ℝ × ℝ × ℝ × ℝ | 0 ≤ θ.2.2.1 - l3 θ.2.1} ∩
            {θ : ℝ × ℝ × ℝ × ℝ | 0 ≤ h3 θ.2.1 - θ.2.2.1} := by
        ext θ
        simp only [Set.mem_setOf_eq, Set.mem_Icc, Set.mem_inter_iff]
        constructor
        · rintro ⟨h1, h2⟩
          exact ⟨by linarith, by linarith⟩
        · rintro ⟨h1, h2⟩
          exact ⟨by linarith, by linarith⟩
      rw [e]
      exact (IsClosed.preimage
        (by fun_prop : Continuous fun θ : ℝ × ℝ × ℝ × ℝ => θ.2.2.1 - l3 θ.2.1) isClosed_Ici).inter
        (IsClosed.preimage
          (by fun_prop : Continuous fun θ : ℝ × ℝ × ℝ × ℝ => h3 θ.2.1 - θ.2.2.1) isClosed_Ici)
    have hc4 : IsClosed {θ : ℝ × ℝ × ℝ × ℝ | θ.2.2.2 = 0} := by
      exact isClosed_eq (by fun_prop : Continuous fun θ : ℝ × ℝ × ℝ × ℝ => θ.2.2.2)
        continuous_const
    have hK : {θ : ℝ × ℝ × ℝ × ℝ | θ.1 ∈ Icc a b ∧ θ.2.1 ∈ Icc (l2 θ.1) (h2 θ.1) ∧
        θ.2.2.1 ∈ Icc (l3 θ.2.1) (h3 θ.2.1) ∧ θ.2.2.2 = 0} =
        {θ : ℝ × ℝ × ℝ × ℝ | θ.1 ∈ Icc a b} ∩
          {θ : ℝ × ℝ × ℝ × ℝ | θ.2.1 ∈ Icc (l2 θ.1) (h2 θ.1)} ∩
          {θ : ℝ × ℝ × ℝ × ℝ | θ.2.2.1 ∈ Icc (l3 θ.2.1) (h3 θ.2.1)} ∩
          {θ : ℝ × ℝ × ℝ × ℝ | θ.2.2.2 = 0} := by
      ext θ
      simp only [Set.mem_setOf_eq, Set.mem_inter_iff]
      tauto
    rw [hK]
    exact ((hc1.inter hc2).inter hc3).inter hc4
  · rintro ⟨t1, t2, t3, z⟩ ⟨h1, h2, h3, h4⟩
    subst h4
    refine Set.mem_prod.mpr ⟨h1, Set.mem_prod.mpr ⟨Set.mem_Icc.mpr ⟨?_, ?_⟩,
      Set.mem_prod.mpr ⟨Set.mem_Icc.mpr ⟨?_, ?_⟩, by simp⟩⟩⟩
    · exact (hu2 t1 h1).1.trans h2.1
    · exact h2.2.trans (hu2 t1 h1).2
    · exact (hu3 t1 h1 t2 h2).1.trans h3.1
    · exact h3.2.trans (hu3 t1 h1 t2 h2).2

/-- The two variable nested region, with the third and fourth coordinates zero, is compact. -/
private theorem qs_compactK2 {a b : ℝ} {l2 h2 : ℝ → ℝ}
    (hl2 : Continuous l2) (hh2 : Continuous h2)
    (hu2 : ∀ t1 ∈ Icc a b, 0 ≤ l2 t1 ∧ h2 t1 ≤ 1) :
    IsCompact {θ : ℝ × ℝ × ℝ × ℝ | θ.1 ∈ Icc a b ∧ θ.2.1 ∈ Icc (l2 θ.1) (h2 θ.1) ∧
      θ.2.2.1 = 0 ∧ θ.2.2.2 = 0} := by
  have hbox : IsCompact
      (Icc a b ×ˢ (Icc (0 : ℝ) 1 ×ˢ (({(0 : ℝ)} : Set ℝ) ×ˢ ({(0 : ℝ)} : Set ℝ)))) :=
    isCompact_Icc.prod (isCompact_Icc.prod (isCompact_singleton.prod isCompact_singleton))
  refine hbox.of_isClosed_subset ?_ ?_
  · have hc1 : IsClosed {θ : ℝ × ℝ × ℝ × ℝ | θ.1 ∈ Icc a b} :=
      isClosed_Icc.preimage (by fun_prop)
    have hc2 : IsClosed {θ : ℝ × ℝ × ℝ × ℝ | θ.2.1 ∈ Icc (l2 θ.1) (h2 θ.1)} := by
      have e : {θ : ℝ × ℝ × ℝ × ℝ | θ.2.1 ∈ Icc (l2 θ.1) (h2 θ.1)} =
          {θ : ℝ × ℝ × ℝ × ℝ | 0 ≤ θ.2.1 - l2 θ.1} ∩
            {θ : ℝ × ℝ × ℝ × ℝ | 0 ≤ h2 θ.1 - θ.2.1} := by
        ext θ
        simp only [Set.mem_setOf_eq, Set.mem_Icc, Set.mem_inter_iff]
        constructor
        · rintro ⟨h1, h2⟩
          exact ⟨by linarith, by linarith⟩
        · rintro ⟨h1, h2⟩
          exact ⟨by linarith, by linarith⟩
      rw [e]
      exact (IsClosed.preimage
        (by fun_prop : Continuous fun θ : ℝ × ℝ × ℝ × ℝ => θ.2.1 - l2 θ.1) isClosed_Ici).inter
        (IsClosed.preimage
          (by fun_prop : Continuous fun θ : ℝ × ℝ × ℝ × ℝ => h2 θ.1 - θ.2.1) isClosed_Ici)
    have hc3 : IsClosed {θ : ℝ × ℝ × ℝ × ℝ | θ.2.2.1 = 0} := by
      exact isClosed_eq (by fun_prop : Continuous fun θ : ℝ × ℝ × ℝ × ℝ => θ.2.2.1)
        continuous_const
    have hc4 : IsClosed {θ : ℝ × ℝ × ℝ × ℝ | θ.2.2.2 = 0} := by
      exact isClosed_eq (by fun_prop : Continuous fun θ : ℝ × ℝ × ℝ × ℝ => θ.2.2.2)
        continuous_const
    have hK : {θ : ℝ × ℝ × ℝ × ℝ | θ.1 ∈ Icc a b ∧ θ.2.1 ∈ Icc (l2 θ.1) (h2 θ.1) ∧
        θ.2.2.1 = 0 ∧ θ.2.2.2 = 0} =
        {θ : ℝ × ℝ × ℝ × ℝ | θ.1 ∈ Icc a b} ∩
          {θ : ℝ × ℝ × ℝ × ℝ | θ.2.1 ∈ Icc (l2 θ.1) (h2 θ.1)} ∩
          {θ : ℝ × ℝ × ℝ × ℝ | θ.2.2.1 = 0} ∩
          {θ : ℝ × ℝ × ℝ × ℝ | θ.2.2.2 = 0} := by
      ext θ
      simp only [Set.mem_setOf_eq, Set.mem_inter_iff]
      tauto
    rw [hK]
    exact ((hc1.inter hc2).inter hc3).inter hc4
  · rintro ⟨t1, t2, t3, z⟩ ⟨h1, h2, h3, h4⟩
    subst h3
    subst h4
    exact Set.mem_prod.mpr ⟨h1, Set.mem_prod.mpr ⟨Set.mem_Icc.mpr ⟨(hu2 t1 h1).1.trans h2.1,
      h2.2.trans (hu2 t1 h1).2⟩, by simp⟩⟩

/-- The one variable region, with the last three coordinates zero, is compact. -/
private theorem qs_compactK1 (a b : ℝ) :
    IsCompact {θ : ℝ × ℝ × ℝ × ℝ | θ.1 ∈ Icc a b ∧ θ.2.1 = 0 ∧ θ.2.2.1 = 0 ∧
      θ.2.2.2 = 0} := by
  have hbox : IsCompact
      (Icc a b ×ˢ (({(0 : ℝ)} : Set ℝ) ×ˢ (({(0 : ℝ)} : Set ℝ) ×ˢ ({(0 : ℝ)} : Set ℝ)))) :=
    isCompact_Icc.prod (isCompact_singleton.prod (isCompact_singleton.prod isCompact_singleton))
  refine hbox.of_isClosed_subset ?_ ?_
  · have hc1 : IsClosed {θ : ℝ × ℝ × ℝ × ℝ | θ.1 ∈ Icc a b} :=
      isClosed_Icc.preimage (by fun_prop)
    have hc2 : IsClosed {θ : ℝ × ℝ × ℝ × ℝ | θ.2.1 = 0} := by
      exact isClosed_eq (by fun_prop : Continuous fun θ : ℝ × ℝ × ℝ × ℝ => θ.2.1)
        continuous_const
    have hc3 : IsClosed {θ : ℝ × ℝ × ℝ × ℝ | θ.2.2.1 = 0} := by
      exact isClosed_eq (by fun_prop : Continuous fun θ : ℝ × ℝ × ℝ × ℝ => θ.2.2.1)
        continuous_const
    have hc4 : IsClosed {θ : ℝ × ℝ × ℝ × ℝ | θ.2.2.2 = 0} := by
      exact isClosed_eq (by fun_prop : Continuous fun θ : ℝ × ℝ × ℝ × ℝ => θ.2.2.2)
        continuous_const
    have hK : {θ : ℝ × ℝ × ℝ × ℝ | θ.1 ∈ Icc a b ∧ θ.2.1 = 0 ∧ θ.2.2.1 = 0 ∧
        θ.2.2.2 = 0} =
        {θ : ℝ × ℝ × ℝ × ℝ | θ.1 ∈ Icc a b} ∩
          {θ : ℝ × ℝ × ℝ × ℝ | θ.2.1 = 0} ∩
          {θ : ℝ × ℝ × ℝ × ℝ | θ.2.2.1 = 0} ∩
          {θ : ℝ × ℝ × ℝ × ℝ | θ.2.2.2 = 0} := by
      ext θ
      simp only [Set.mem_setOf_eq, Set.mem_inter_iff]
      tauto
    rw [hK]
    exact ((hc1.inter hc2).inter hc3).inter hc4
  · rintro ⟨t1, t2, t3, z⟩ ⟨h1, h2, h3, h4⟩
    subst h2
    subst h3
    subst h4
    exact Set.mem_prod.mpr ⟨h1, by simp⟩

/-- The lower curves `l2`, `l3`, `l4` have positive uniform lower bounds on their nested
domains: `m2` on `a` to `b`, `m3` on the pairs, and `m4` on the triples. -/
private theorem qs_minima3 {a b : ℝ} {l2 h2 l3 h3 l4 h4 : ℝ → ℝ}
    (ha : 0 < a) (hab : a ≤ b)
    (hl2 : Continuous l2) (hh2 : Continuous h2) (hl3 : Continuous l3) (hh3 : Continuous h3)
    (hl4 : Continuous l4) (hh4 : Continuous h4)
    (hr2 : ∀ t1 ∈ Icc a b, 0 < l2 t1 ∧ l2 t1 ≤ h2 t1 ∧ h2 t1 ≤ 1)
    (hr3 : ∀ t1 ∈ Icc a b, ∀ t2 ∈ Icc (l2 t1) (h2 t1), 0 < l3 t2 ∧ l3 t2 ≤ h3 t2 ∧ h3 t2 ≤ 1)
    (hr4 : ∀ t1 ∈ Icc a b, ∀ t2 ∈ Icc (l2 t1) (h2 t1), ∀ t3 ∈ Icc (l3 t2) (h3 t2),
      0 < l4 t3 ∧ l4 t3 ≤ h4 t3 ∧ h4 t3 ≤ 1) :
    ∃ m2 m3 m4 : ℝ, 0 < m2 ∧ 0 < m3 ∧ 0 < m4 ∧
      (∀ t ∈ Icc a b, m2 ≤ l2 t) ∧
      (∀ t1 ∈ Icc a b, ∀ t2 ∈ Icc (l2 t1) (h2 t1), m3 ≤ l3 t2) ∧
      (∀ t1 ∈ Icc a b, ∀ t2 ∈ Icc (l2 t1) (h2 t1), ∀ t3 ∈ Icc (l3 t2) (h3 t2),
        m4 ≤ l4 t3) := by
  have hu2 : ∀ t1 ∈ Icc a b, 0 ≤ l2 t1 ∧ h2 t1 ≤ 1 :=
    fun t ht => ⟨(hr2 t ht).1.le, (hr2 t ht).2.2⟩
  have hu3 : ∀ t1 ∈ Icc a b, ∀ t2 ∈ Icc (l2 t1) (h2 t1), 0 ≤ l3 t2 ∧ h3 t2 ≤ 1 :=
    fun t1 h1 t2 h2' => ⟨(hr3 t1 h1 t2 h2').1.le, (hr3 t1 h1 t2 h2').2.2⟩
  have hK3 := qs_compactK3 hl2 hh2 hl3 hh3 hu2 hu3
  have hK2 := qs_compactK2 hl2 hh2 hu2
  have hK1 := qs_compactK1 (a := a) (b := b)
  have h2a : l2 a ∈ Icc (l2 a) (h2 a) := ⟨le_refl _, (hr2 a ⟨le_refl a, hab⟩).2.1⟩
  have h3a : l3 (l2 a) ∈ Icc (l3 (l2 a)) (h3 (l2 a)) :=
    ⟨le_refl _, (hr3 a ⟨le_refl a, hab⟩ (l2 a) h2a).2.1⟩
  have hne3 : ({θ : ℝ × ℝ × ℝ × ℝ | θ.1 ∈ Icc a b ∧ θ.2.1 ∈ Icc (l2 θ.1) (h2 θ.1) ∧
      θ.2.2.1 ∈ Icc (l3 θ.2.1) (h3 θ.2.1) ∧ θ.2.2.2 = 0}).Nonempty :=
    ⟨(a, l2 a, l3 (l2 a), 0), ⟨⟨le_refl a, hab⟩, h2a, h3a, rfl⟩⟩
  have hne2 : ({θ : ℝ × ℝ × ℝ × ℝ | θ.1 ∈ Icc a b ∧ θ.2.1 ∈ Icc (l2 θ.1) (h2 θ.1) ∧
      θ.2.2.1 = 0 ∧ θ.2.2.2 = 0}).Nonempty :=
    ⟨(a, l2 a, 0, 0), ⟨⟨le_refl a, hab⟩, h2a, rfl, rfl⟩⟩
  have hne1 : ({θ : ℝ × ℝ × ℝ × ℝ | θ.1 ∈ Icc a b ∧ θ.2.1 = 0 ∧ θ.2.2.1 = 0 ∧
      θ.2.2.2 = 0}).Nonempty :=
    ⟨(a, 0, 0, 0), ⟨⟨le_refl a, hab⟩, rfl, rfl, rfl⟩⟩
  obtain ⟨x4, hx4, hmin4⟩ := hK3.exists_isMinOn hne3
    ((hl4.comp (by fun_prop : Continuous fun θ : ℝ × ℝ × ℝ × ℝ => θ.2.2.1)).continuousOn)
  obtain ⟨x2, hx2, hmin2⟩ := hK1.exists_isMinOn hne1
    ((hl2.comp (by fun_prop : Continuous fun θ : ℝ × ℝ × ℝ × ℝ => θ.1)).continuousOn)
  obtain ⟨x3, hx3, hmin3⟩ := hK2.exists_isMinOn hne2
    ((hl3.comp (by fun_prop : Continuous fun θ : ℝ × ℝ × ℝ × ℝ => θ.2.1)).continuousOn)
  have hb2 : ∀ y : ℝ × ℝ × ℝ × ℝ, y ∈ {θ : ℝ × ℝ × ℝ × ℝ | θ.1 ∈ Icc a b ∧
      θ.2.1 = 0 ∧ θ.2.2.1 = 0 ∧ θ.2.2.2 = 0} → l2 x2.1 ≤ l2 y.1 := by
    intro y hy
    exact hmin2 hy
  have hb3 : ∀ y : ℝ × ℝ × ℝ × ℝ, y ∈ {θ : ℝ × ℝ × ℝ × ℝ | θ.1 ∈ Icc a b ∧
      θ.2.1 ∈ Icc (l2 θ.1) (h2 θ.1) ∧ θ.2.2.1 = 0 ∧ θ.2.2.2 = 0} →
      l3 x3.2.1 ≤ l3 y.2.1 := by
    intro y hy
    exact hmin3 hy
  have hb4 : ∀ y : ℝ × ℝ × ℝ × ℝ, y ∈ {θ : ℝ × ℝ × ℝ × ℝ | θ.1 ∈ Icc a b ∧
      θ.2.1 ∈ Icc (l2 θ.1) (h2 θ.1) ∧ θ.2.2.1 ∈ Icc (l3 θ.2.1) (h3 θ.2.1) ∧
      θ.2.2.2 = 0} → l4 x4.2.2.1 ≤ l4 y.2.2.1 := by
    intro y hy
    exact hmin4 hy
  obtain ⟨h41, h42, h43, h44⟩ := hx4
  obtain ⟨h21, h22, h23, h24⟩ := hx2
  obtain ⟨h31, h32, h33, h34⟩ := hx3
  refine ⟨l2 x2.1, l3 x3.2.1, l4 x4.2.2.1, (hr2 x2.1 h21).1,
    (hr3 x3.1 h31 x3.2.1 h32).1, (hr4 x4.1 h41 x4.2.1 h42 x4.2.2.1 h43).1, ?_, ?_, ?_⟩
  · intro t ht
    exact hb2 (t, (0 : ℝ), (0 : ℝ), (0 : ℝ)) ⟨ht, rfl, rfl, rfl⟩
  · intro t1 h1 t2 h2'
    exact hb3 (t1, t2, (0 : ℝ), (0 : ℝ)) ⟨h1, h2', rfl, rfl⟩
  · intro t1 h1 t2 h2' t3 h3'
    exact hb4 (t1, t2, t3, (0 : ℝ)) ⟨h1, h2', h3', rfl⟩

/-- Pulling the four reciprocal prime weights out of the four nested prime sums: the flat
four variable sum of `w p1 * (w p2 * (w p3 * (w p4 * A)))` is the nested sum with each
factor outside its own sum. -/
private theorem qs_pull4 (Q1 : Finset ℕ) (Q2 Q3 Q4 : ℕ → Finset ℕ)
    (w : ℕ → ℝ) (A : ℕ → ℕ → ℕ → ℕ → ℝ) :
    (∑ p1 ∈ Q1, ∑ p2 ∈ Q2 p1, ∑ p3 ∈ Q3 p2, ∑ p4 ∈ Q4 p3,
        w p1 * (w p2 * (w p3 * (w p4 * A p1 p2 p3 p4))))
      = ∑ p1 ∈ Q1, w p1 * (∑ p2 ∈ Q2 p1, w p2 * (∑ p3 ∈ Q3 p2, w p3 *
          (∑ p4 ∈ Q4 p3, w p4 * A p1 p2 p3 p4))) := by
  simp only [← Finset.mul_sum]

/-- The four variable weight splits into the four reciprocal prime factors. -/
private theorem qs_split_weight (gg : ℝ) {p1 p2 p3 p4 : ℕ} (h1 : p1 ≠ 0) (h2 : p2 ≠ 0)
    (h3 : p3 ≠ 0) (h4 : p4 ≠ 0) :
    gg / quadProduct (p1, p2, p3, p4)
      = ((p1 : ℝ))⁻¹ * (((p2 : ℝ))⁻¹ * (((p3 : ℝ))⁻¹ * (((p4 : ℝ))⁻¹ * gg))) := by
  rw [quadProduct]
  field_simp
  try ring

/-- A sum of `F q` over `q` divided by `q` is the sum of the reciprocal factors times
`F q`, term by term. -/
private theorem qs_div_inv (Q : Finset ℕ) (F : ℕ → ℝ) :
    (∑ q ∈ Q, F q / (q : ℝ)) = ∑ q ∈ Q, ((q : ℝ))⁻¹ * F q :=
  Finset.sum_congr rfl fun q _ => by rw [div_eq_inv_mul]

/-- LEAF: Wu 2004 page 39 equation 10.5 and page 41 equation 10.12, the four variable
Riemann sum step over the closed region: given the one dimensional Mertens limit on every
interval, the sum over prime quadruples of the closed region of g over p1 p2 p3 p4 tends
to the iterated integral of g against dt1 dt2 dt3 dt4 over t1 t2 t3 t4, by approximating
the nested region and g with finitely many boxes. Class HARD. -/
private theorem qc_closed_riemann4 {a b : ℝ} {l2 h2 l3 h3 l4 h4 : ℝ → ℝ}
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
    Tendsto (fun N : ℕ => ∑ q ∈ ((fun (a b : ℝ) (l2 h2 l3 h3 l4 h4 : ℝ → ℝ) (N : ℕ) =>
  ((Finset.range (N + 1) ×ˢ Finset.range (N + 1) ×ˢ Finset.range (N + 1) ×ˢ
       Finset.range (N + 1)).filter fun q =>
     q.1.Prime ∧ q.2.1.Prime ∧ q.2.2.1.Prime ∧ q.2.2.2.Prime ∧
       log (q.1 : ℝ) / log N ∈ Icc a b ∧
       log (q.2.1 : ℝ) / log N ∈ Icc (l2 (log (q.1 : ℝ) / log N)) (h2 (log (q.1 : ℝ) / log N)) ∧
       log (q.2.2.1 : ℝ) / log N ∈ Icc (l3 (log (q.2.1 : ℝ) / log N))
         (h3 (log (q.2.1 : ℝ) / log N)) ∧
       log (q.2.2.2 : ℝ) / log N ∈ Icc (l4 (log (q.2.2.1 : ℝ) / log N))
         (h4 (log (q.2.2.1 : ℝ) / log N))))) a b l2 h2 l3 h3 l4 h4 N,
      g (log (q.1 : ℝ) / log N, log (q.2.1 : ℝ) / log N, log (q.2.2.1 : ℝ) / log N,
        log (q.2.2.2 : ℝ) / log N) / quadProduct q) atTop
      (𝓝 (∫ t1 in a..b, (∫ t2 in l2 t1..h2 t1, (∫ t3 in l3 t2..h3 t2,
        (∫ t4 in l4 t3..h4 t3, g (t1, t2, t3, t4) / t4) / t3) / t2) / t1)) := by
  classical
  -- positive uniform lower bounds of the three lower curves
  obtain ⟨m2, m3, m4, hm2, hm3, hm4, hmin2, hmin3, hmin4⟩ :=
    qs_minima3 ha hab hl2 hh2 hl3 hh3 hl4 hh4 hr2 hr3 hr4
  have hu2 : ∀ t1 ∈ Icc a b, 0 ≤ l2 t1 ∧ h2 t1 ≤ 1 :=
    fun t ht => ⟨(hr2 t ht).1.le, (hr2 t ht).2.2⟩
  have hu3 : ∀ t1 ∈ Icc a b, ∀ t2 ∈ Icc (l2 t1) (h2 t1), 0 ≤ l3 t2 ∧ h3 t2 ≤ 1 :=
    fun t1 h1 t2 h2' => ⟨(hr3 t1 h1 t2 h2').1.le, (hr3 t1 h1 t2 h2').2.2⟩
  -- the four parameter regions, one per stage, innermost first
  set K3 : Set (ℝ × ℝ × ℝ × ℝ) := {θ | θ.1 ∈ Icc a b ∧ θ.2.1 ∈ Icc (l2 θ.1) (h2 θ.1) ∧
    θ.2.2.1 ∈ Icc (l3 θ.2.1) (h3 θ.2.1) ∧ θ.2.2.2 = 0} with hK3def
  set K2 : Set (ℝ × ℝ × ℝ × ℝ) := {θ | θ.1 ∈ Icc a b ∧ θ.2.1 ∈ Icc (l2 θ.1) (h2 θ.1) ∧
    θ.2.2.1 = 0 ∧ θ.2.2.2 = 0} with hK2def
  set K1 : Set (ℝ × ℝ × ℝ × ℝ) := {θ | θ.1 ∈ Icc a b ∧ θ.2.1 = 0 ∧ θ.2.2.1 = 0 ∧
    θ.2.2.2 = 0} with hK1def
  set K0 : Set (ℝ × ℝ × ℝ × ℝ) := {θ | θ.1 = 0 ∧ θ.2.1 = 0 ∧ θ.2.2.1 = 0 ∧
    θ.2.2.2 = 0} with hK0def
  have hK3c : IsCompact K3 := by
    rw [hK3def]; exact qs_compactK3 hl2 hh2 hl3 hh3 hu2 hu3
  have hK2c : IsCompact K2 := by
    rw [hK2def]; exact qs_compactK2 hl2 hh2 hu2
  have hK1c : IsCompact K1 := by
    rw [hK1def]; exact qs_compactK1 a b
  have hK0c : IsCompact K0 := by
    have hK0eq : K0 = {(0, 0, 0, 0)} := by
      rw [hK0def]
      ext θ
      simp only [Set.mem_setOf_eq, Set.mem_singleton_iff]
      constructor
      · rintro ⟨h1, h2, h3, h4⟩
        obtain ⟨t1, t2, t3, t4⟩ := θ
        simp only at h1 h2 h3 h4
        rw [h1, h2, h3, h4]
      · rintro rfl
        exact ⟨rfl, rfl, rfl, rfl⟩
    rw [hK0eq]
    exact isCompact_singleton
  -- the four nested stage sums of the closed region, innermost first
  set S4 : ℕ → ℝ → ℝ → ℝ → ℝ := fun N t1 t2 t3 =>
    ∑ q ∈ (Finset.range (N + 1)).filter (fun q : ℕ =>
        q.Prime ∧ log (q : ℝ) / log N ∈ Icc (l4 t3) (h4 t3)),
      ((q : ℝ))⁻¹ * g (t1, t2, t3, log (q : ℝ) / log N) with hS4def
  set S3 : ℕ → ℝ → ℝ → ℝ := fun N t1 t2 =>
    ∑ q ∈ (Finset.range (N + 1)).filter (fun q : ℕ =>
        q.Prime ∧ log (q : ℝ) / log N ∈ Icc (l3 t2) (h3 t2)),
      ((q : ℝ))⁻¹ * S4 N t1 t2 (log (q : ℝ) / log N) with hS3def
  set S2 : ℕ → ℝ → ℝ := fun N t1 =>
    ∑ q ∈ (Finset.range (N + 1)).filter (fun q : ℕ =>
        q.Prime ∧ log (q : ℝ) / log N ∈ Icc (l2 t1) (h2 t1)),
      ((q : ℝ))⁻¹ * S3 N t1 (log (q : ℝ) / log N) with hS2def
  set S1 : ℕ → ℝ := fun N =>
    ∑ q ∈ (Finset.range (N + 1)).filter (fun q : ℕ =>
        q.Prime ∧ log (q : ℝ) / log N ∈ Icc a b),
      ((q : ℝ))⁻¹ * S2 N (log (q : ℝ) / log N) with hS1def
  -- the continuous level functions, one integral per stage
  set G3 : ℝ × ℝ × ℝ × ℝ → ℝ := fun θ =>
    ∫ v in l4 θ.2.2.1..h4 θ.2.2.1, g (θ.1, θ.2.1, θ.2.2.1, v) / v with hG3def
  set G2 : ℝ × ℝ × ℝ × ℝ → ℝ := fun θ =>
    ∫ v in l3 θ.2.1..h3 θ.2.1, G3 (θ.1, θ.2.1, v, 0) / v with hG2def
  set G1 : ℝ × ℝ × ℝ × ℝ → ℝ := fun θ =>
    ∫ v in l2 θ.1..h2 θ.1, G2 (θ.1, v, 0, 0) / v with hG1def
  -- the innermost stage: the mass of the fourth coordinate
  have hlo4c : ContinuousOn (fun θ : ℝ × ℝ × ℝ × ℝ => l4 θ.2.2.1) K3 :=
    (hl4.comp (by fun_prop : Continuous fun θ : ℝ × ℝ × ℝ × ℝ => θ.2.2.1)).continuousOn
  have hhi4c : ContinuousOn (fun θ : ℝ × ℝ × ℝ × ℝ => h4 θ.2.2.1) K3 :=
    (hh4.comp (by fun_prop : Continuous fun θ : ℝ × ℝ × ℝ × ℝ => θ.2.2.1)).continuousOn
  have hr4c : ∀ θ ∈ K3, m4 ≤ l4 θ.2.2.1 ∧ l4 θ.2.2.1 ≤ h4 θ.2.2.1 ∧ h4 θ.2.2.1 ≤ 1 := by
    intro θ hθ
    rw [hK3def] at hθ
    simp only [Set.mem_setOf_eq] at hθ
    obtain ⟨h1, h2', h3', h4'⟩ := hθ
    exact ⟨hmin4 θ.1 h1 θ.2.1 h2' θ.2.2.1 h3',
      (hr4 θ.1 h1 θ.2.1 h2' θ.2.2.1 h3').2.1, (hr4 θ.1 h1 θ.2.1 h2' θ.2.2.1 h3').2.2⟩
  have hΦ4 : ContinuousOn (fun p : (ℝ × ℝ × ℝ × ℝ) × ℝ => g (p.1.1, p.1.2.1, p.1.2.2.1, p.2))
      {p : (ℝ × ℝ × ℝ × ℝ) × ℝ | p.1 ∈ K3 ∧ p.2 ∈ Icc (l4 p.1.2.2.1) (h4 p.1.2.2.1)} := by
    refine hg.comp ?_ ?_
    · exact (by fun_prop : Continuous fun p : (ℝ × ℝ × ℝ × ℝ) × ℝ =>
        (p.1.1, p.1.2.1, p.1.2.2.1, p.2)).continuousOn
    · rintro ⟨⟨t1, t2, t3, z⟩, u⟩ ⟨hθ, hu⟩
      rw [hK3def] at hθ
      simp only [Set.mem_setOf_eq] at hθ
      obtain ⟨h1, h2', h3', h4'⟩ := hθ
      exact ⟨h1, h2', h3', hu⟩
  have hG3c : ContinuousOn G3 K3 := by
    rw [hG3def]
    exact qs_cont_iter hm4 hK3c hlo4c hhi4c hr4c hΦ4
  have hst4 : ∀ e > 0, ∃ N₀, ∀ N ≥ N₀, ∀ θ ∈ K3, |S4 N θ.1 θ.2.1 θ.2.2.1 - G3 θ| ≤ e := by
    intro e he
    obtain ⟨N₀, hN₀⟩ := qs_stage (K := K3)
      (lo := fun θ : ℝ × ℝ × ℝ × ℝ => l4 θ.2.2.1)
      (hi := fun θ : ℝ × ℝ × ℝ × ℝ => h4 θ.2.2.1) (m := m4)
      (A := fun (N : ℕ) (p : (ℝ × ℝ × ℝ × ℝ) × ℝ) => g (p.1.1, p.1.2.1, p.1.2.2.1, p.2))
      (Ψ := fun p : (ℝ × ℝ × ℝ × ℝ) × ℝ => g (p.1.1, p.1.2.1, p.1.2.2.1, p.2))
      hK3c hm4 hlo4c hhi4c hr4c hΦ4
      (fun e' he' => ⟨0, fun N _ p _ => by
        simp only [sub_self, abs_zero]; exact he'.le⟩) e he
    exact ⟨N₀, fun N hN θ hθ => by
      have h := hN₀ N hN θ hθ
      rw [qs_div_inv] at h
      simpa only [hS4def, hG3def] using h⟩
  -- the third coordinate
  have hlo3c : ContinuousOn (fun θ : ℝ × ℝ × ℝ × ℝ => l3 θ.2.1) K2 :=
    (hl3.comp (by fun_prop : Continuous fun θ : ℝ × ℝ × ℝ × ℝ => θ.2.1)).continuousOn
  have hhi3c : ContinuousOn (fun θ : ℝ × ℝ × ℝ × ℝ => h3 θ.2.1) K2 :=
    (hh3.comp (by fun_prop : Continuous fun θ : ℝ × ℝ × ℝ × ℝ => θ.2.1)).continuousOn
  have hr3c : ∀ θ ∈ K2, m3 ≤ l3 θ.2.1 ∧ l3 θ.2.1 ≤ h3 θ.2.1 ∧ h3 θ.2.1 ≤ 1 := by
    intro θ hθ
    rw [hK2def] at hθ
    simp only [Set.mem_setOf_eq] at hθ
    obtain ⟨h1, h2', h3', h4'⟩ := hθ
    exact ⟨hmin3 θ.1 h1 θ.2.1 h2', (hr3 θ.1 h1 θ.2.1 h2').2.1, (hr3 θ.1 h1 θ.2.1 h2').2.2⟩
  have hΦ3 : ContinuousOn
      (fun p : (ℝ × ℝ × ℝ × ℝ) × ℝ => G3 (p.1.1, p.1.2.1, p.2, 0))
      {p : (ℝ × ℝ × ℝ × ℝ) × ℝ | p.1 ∈ K2 ∧ p.2 ∈ Icc (l3 p.1.2.1) (h3 p.1.2.1)} := by
    refine hG3c.comp ?_ ?_
    · exact (by fun_prop : Continuous fun p : (ℝ × ℝ × ℝ × ℝ) × ℝ =>
        (p.1.1, p.1.2.1, p.2, (0 : ℝ))).continuousOn
    · rintro ⟨⟨t1, t2, t3, z⟩, u⟩ ⟨hθ, hu⟩
      rw [hK2def] at hθ
      simp only [Set.mem_setOf_eq] at hθ
      obtain ⟨h1, h2', h3', h4'⟩ := hθ
      rw [hK3def]
      exact ⟨h1, h2', hu, rfl⟩
  have hG2c : ContinuousOn G2 K2 := by
    rw [hG2def]
    exact qs_cont_iter hm3 hK2c hlo3c hhi3c hr3c hΦ3
  have hconv3 : ∀ e' > 0, ∃ N₀, ∀ N ≥ N₀,
      ∀ p ∈ {p : (ℝ × ℝ × ℝ × ℝ) × ℝ | p.1 ∈ K2 ∧ p.2 ∈ Icc (l3 p.1.2.1) (h3 p.1.2.1)},
      |S4 N p.1.1 p.1.2.1 p.2 - G3 (p.1.1, p.1.2.1, p.2, 0)| ≤ e' := by
    intro e' he'
    obtain ⟨N₄, hN₄⟩ := hst4 e' he'
    refine ⟨N₄, fun N hN p hp => ?_⟩
    obtain ⟨hθ, hu⟩ := hp
    rw [hK2def] at hθ
    simp only [Set.mem_setOf_eq] at hθ
    obtain ⟨h1, h2', h3', h4'⟩ := hθ
    have hmem : (p.1.1, p.1.2.1, p.2, (0 : ℝ)) ∈ K3 := by
      rw [hK3def]
      exact ⟨h1, h2', hu, rfl⟩
    have h := hN₄ N hN _ hmem
    simpa only [hG3def] using h
  have hst3 : ∀ e > 0, ∃ N₀, ∀ N ≥ N₀, ∀ θ ∈ K2, |S3 N θ.1 θ.2.1 - G2 θ| ≤ e := by
    intro e he
    obtain ⟨N₀, hN₀⟩ := qs_stage (K := K2)
      (lo := fun θ : ℝ × ℝ × ℝ × ℝ => l3 θ.2.1)
      (hi := fun θ : ℝ × ℝ × ℝ × ℝ => h3 θ.2.1) (m := m3)
      (A := fun (N : ℕ) (p : (ℝ × ℝ × ℝ × ℝ) × ℝ) => S4 N p.1.1 p.1.2.1 p.2)
      (Ψ := fun p : (ℝ × ℝ × ℝ × ℝ) × ℝ => G3 (p.1.1, p.1.2.1, p.2, 0))
      hK2c hm3 hlo3c hhi3c hr3c hΦ3 hconv3 e he
    refine ⟨N₀, fun N hN θ hθ => ?_⟩
    have h := hN₀ N hN θ hθ
    rw [qs_div_inv] at h
    simpa only [hS3def, hG2def, hG3def] using h
  -- the second coordinate
  have hlo2c : ContinuousOn (fun θ : ℝ × ℝ × ℝ × ℝ => l2 θ.1) K1 :=
    (hl2.comp (by fun_prop : Continuous fun θ : ℝ × ℝ × ℝ × ℝ => θ.1)).continuousOn
  have hhi2c : ContinuousOn (fun θ : ℝ × ℝ × ℝ × ℝ => h2 θ.1) K1 :=
    (hh2.comp (by fun_prop : Continuous fun θ : ℝ × ℝ × ℝ × ℝ => θ.1)).continuousOn
  have hr2c : ∀ θ ∈ K1, m2 ≤ l2 θ.1 ∧ l2 θ.1 ≤ h2 θ.1 ∧ h2 θ.1 ≤ 1 := by
    intro θ hθ
    rw [hK1def] at hθ
    simp only [Set.mem_setOf_eq] at hθ
    obtain ⟨h1, h2', h3', h4'⟩ := hθ
    exact ⟨hmin2 θ.1 h1, (hr2 θ.1 h1).2.1, (hr2 θ.1 h1).2.2⟩
  have hΦ2 : ContinuousOn (fun p : (ℝ × ℝ × ℝ × ℝ) × ℝ => G2 (p.1.1, p.2, 0, 0))
      {p : (ℝ × ℝ × ℝ × ℝ) × ℝ | p.1 ∈ K1 ∧ p.2 ∈ Icc (l2 p.1.1) (h2 p.1.1)} := by
    refine hG2c.comp ?_ ?_
    · exact (by fun_prop : Continuous fun p : (ℝ × ℝ × ℝ × ℝ) × ℝ =>
        (p.1.1, p.2, (0 : ℝ), (0 : ℝ))).continuousOn
    · rintro ⟨⟨t1, t2, t3, z⟩, u⟩ ⟨hθ, hu⟩
      rw [hK1def] at hθ
      simp only [Set.mem_setOf_eq] at hθ
      obtain ⟨h1, h2', h3', h4'⟩ := hθ
      rw [hK2def]
      exact ⟨h1, hu, rfl, rfl⟩
  have hG1c : ContinuousOn G1 K1 := by
    rw [hG1def]
    exact qs_cont_iter hm2 hK1c hlo2c hhi2c hr2c hΦ2
  have hconv2 : ∀ e' > 0, ∃ N₀, ∀ N ≥ N₀,
      ∀ p ∈ {p : (ℝ × ℝ × ℝ × ℝ) × ℝ | p.1 ∈ K1 ∧ p.2 ∈ Icc (l2 p.1.1) (h2 p.1.1)},
      |S3 N p.1.1 p.2 - G2 (p.1.1, p.2, 0, 0)| ≤ e' := by
    intro e' he'
    obtain ⟨N₃, hN₃⟩ := hst3 e' he'
    refine ⟨N₃, fun N hN p hp => ?_⟩
    obtain ⟨hθ, hu⟩ := hp
    rw [hK1def] at hθ
    simp only [Set.mem_setOf_eq] at hθ
    obtain ⟨h1, h2', h3', h4'⟩ := hθ
    have hmem : (p.1.1, p.2, (0 : ℝ), (0 : ℝ)) ∈ K2 := by
      rw [hK2def]
      exact ⟨h1, hu, rfl, rfl⟩
    have h := hN₃ N hN _ hmem
    simpa only [hG2def] using h
  have hst2 : ∀ e > 0, ∃ N₀, ∀ N ≥ N₀, ∀ θ ∈ K1, |S2 N θ.1 - G1 θ| ≤ e := by
    intro e he
    obtain ⟨N₀, hN₀⟩ := qs_stage (K := K1)
      (lo := fun θ : ℝ × ℝ × ℝ × ℝ => l2 θ.1)
      (hi := fun θ : ℝ × ℝ × ℝ × ℝ => h2 θ.1) (m := m2)
      (A := fun (N : ℕ) (p : (ℝ × ℝ × ℝ × ℝ) × ℝ) => S3 N p.1.1 p.2)
      (Ψ := fun p : (ℝ × ℝ × ℝ × ℝ) × ℝ => G2 (p.1.1, p.2, 0, 0))
      hK1c hm2 hlo2c hhi2c hr2c hΦ2 hconv2 e he
    refine ⟨N₀, fun N hN θ hθ => ?_⟩
    have h := hN₀ N hN θ hθ
    rw [qs_div_inv] at h
    simpa only [hS2def, hG1def, hG2def] using h
  -- the first coordinate
  have hlo1c : ContinuousOn (fun _ : ℝ × ℝ × ℝ × ℝ => a) K0 := continuousOn_const
  have hhi1c : ContinuousOn (fun _ : ℝ × ℝ × ℝ × ℝ => b) K0 := continuousOn_const
  have hr1c' : ∀ θ ∈ K0, a ≤ (fun _ : ℝ × ℝ × ℝ × ℝ => a) θ ∧
      (fun _ : ℝ × ℝ × ℝ × ℝ => a) θ ≤ (fun _ : ℝ × ℝ × ℝ × ℝ => b) θ ∧
      (fun _ : ℝ × ℝ × ℝ × ℝ => b) θ ≤ 1 := fun θ hθ => ⟨le_refl _, hab, hb1⟩
  have hΦ1 : ContinuousOn (fun p : (ℝ × ℝ × ℝ × ℝ) × ℝ => G1 (p.2, 0, 0, 0))
      {p : (ℝ × ℝ × ℝ × ℝ) × ℝ | p.1 ∈ K0 ∧ p.2 ∈ Icc a b} := by
    refine hG1c.comp ?_ ?_
    · exact (by fun_prop : Continuous fun p : (ℝ × ℝ × ℝ × ℝ) × ℝ => (p.2, (0 : ℝ), (0 : ℝ), (0 : ℝ))).continuousOn
    · rintro ⟨⟨t1, t2, t3, z⟩, u⟩ ⟨hθ, hu⟩
      rw [hK0def] at hθ
      simp only [Set.mem_setOf_eq] at hθ
      obtain ⟨h1, h2', h3', h4'⟩ := hθ
      rw [hK1def]
      exact ⟨hu, rfl, rfl, rfl⟩
  have hconv1 : ∀ e' > 0, ∃ N₀, ∀ N ≥ N₀,
      ∀ p ∈ {p : (ℝ × ℝ × ℝ × ℝ) × ℝ | p.1 ∈ K0 ∧ p.2 ∈ Icc a b},
      |S2 N p.2 - G1 (p.2, 0, 0, 0)| ≤ e' := by
    intro e' he'
    obtain ⟨N₂, hN₂⟩ := hst2 e' he'
    refine ⟨N₂, fun N hN p hp => ?_⟩
    obtain ⟨hθ, hu⟩ := hp
    have hmem : (p.2, (0 : ℝ), (0 : ℝ), (0 : ℝ)) ∈ K1 := by
      rw [hK1def]
      exact ⟨hu, rfl, rfl, rfl⟩
    have h := hN₂ N hN _ hmem
    simpa only [hG1def] using h
  have hst1 : ∀ e > 0, ∃ N₀, ∀ N ≥ N₀, ∀ θ ∈ K0,
      |S1 N - ∫ v in a..b, G1 (v, 0, 0, 0) / v| ≤ e := by
    intro e he
    obtain ⟨N₀, hN₀⟩ := qs_stage (K := K0)
      (lo := fun _ : ℝ × ℝ × ℝ × ℝ => a) (hi := fun _ : ℝ × ℝ × ℝ × ℝ => b) (m := a)
      (A := fun (N : ℕ) (p : (ℝ × ℝ × ℝ × ℝ) × ℝ) => S2 N p.2)
      (Ψ := fun p : (ℝ × ℝ × ℝ × ℝ) × ℝ => G1 (p.2, 0, 0, 0))
      hK0c ha hlo1c hhi1c hr1c' hΦ1 hconv1 e he
    refine ⟨N₀, fun N hN θ hθ => ?_⟩
    have h := hN₀ N hN θ hθ
    rw [qs_div_inv] at h
    simpa only [hS1def] using h
  -- the target sum is the outermost stage sum
  have hLHS : ∀ N : ℕ, (∑ q ∈ ((fun (a b : ℝ) (l2 h2 l3 h3 l4 h4 : ℝ → ℝ) (N : ℕ) =>
  ((Finset.range (N + 1) ×ˢ Finset.range (N + 1) ×ˢ Finset.range (N + 1) ×ˢ
       Finset.range (N + 1)).filter fun q =>
     q.1.Prime ∧ q.2.1.Prime ∧ q.2.2.1.Prime ∧ q.2.2.2.Prime ∧
       log (q.1 : ℝ) / log N ∈ Icc a b ∧
       log (q.2.1 : ℝ) / log N ∈ Icc (l2 (log (q.1 : ℝ) / log N)) (h2 (log (q.1 : ℝ) / log N)) ∧
       log (q.2.2.1 : ℝ) / log N ∈ Icc (l3 (log (q.2.1 : ℝ) / log N))
         (h3 (log (q.2.1 : ℝ) / log N)) ∧
       log (q.2.2.2 : ℝ) / log N ∈ Icc (l4 (log (q.2.2.1 : ℝ) / log N))
         (h4 (log (q.2.2.1 : ℝ) / log N))))) a b l2 h2 l3 h3 l4 h4 N,
      g (log (q.1 : ℝ) / log N, log (q.2.1 : ℝ) / log N, log (q.2.2.1 : ℝ) / log N,
        log (q.2.2.2 : ℝ) / log N) / quadProduct q) = S1 N := by
    intro N
    have hfil : ((fun (a b : ℝ) (l2 h2 l3 h3 l4 h4 : ℝ → ℝ) (N : ℕ) =>
  ((Finset.range (N + 1) ×ˢ Finset.range (N + 1) ×ˢ Finset.range (N + 1) ×ˢ
       Finset.range (N + 1)).filter fun q =>
     q.1.Prime ∧ q.2.1.Prime ∧ q.2.2.1.Prime ∧ q.2.2.2.Prime ∧
       log (q.1 : ℝ) / log N ∈ Icc a b ∧
       log (q.2.1 : ℝ) / log N ∈ Icc (l2 (log (q.1 : ℝ) / log N)) (h2 (log (q.1 : ℝ) / log N)) ∧
       log (q.2.2.1 : ℝ) / log N ∈ Icc (l3 (log (q.2.1 : ℝ) / log N))
         (h3 (log (q.2.1 : ℝ) / log N)) ∧
       log (q.2.2.2 : ℝ) / log N ∈ Icc (l4 (log (q.2.2.1 : ℝ) / log N))
         (h4 (log (q.2.2.1 : ℝ) / log N))))) a b l2 h2 l3 h3 l4 h4 N =
        (Finset.range (N + 1) ×ˢ Finset.range (N + 1) ×ˢ Finset.range (N + 1) ×ˢ
          Finset.range (N + 1)).filter (fun q : ℕ × ℕ × ℕ × ℕ =>
          (q.1.Prime ∧ log (q.1 : ℝ) / log N ∈ Icc a b) ∧
          (q.2.1.Prime ∧ log (q.2.1 : ℝ) / log N ∈
            Icc (l2 (log (q.1 : ℝ) / log N)) (h2 (log (q.1 : ℝ) / log N))) ∧
          (q.2.2.1.Prime ∧ log (q.2.2.1 : ℝ) / log N ∈
            Icc (l3 (log (q.2.1 : ℝ) / log N)) (h3 (log (q.2.1 : ℝ) / log N))) ∧
          (q.2.2.2.Prime ∧ log (q.2.2.2 : ℝ) / log N ∈
            Icc (l4 (log (q.2.2.1 : ℝ) / log N)) (h4 (log (q.2.2.1 : ℝ) / log N)))) := by
      simp only []
      refine Finset.filter_congr fun q _ => ?_
      tauto
    rw [hfil]
    rw [qs_nest4 (S := Finset.range (N + 1))
      (P1 := fun p : ℕ => p.Prime ∧ log (p : ℝ) / log N ∈ Icc a b)
      (P2 := fun p1 p2 : ℕ => p2.Prime ∧ log (p2 : ℝ) / log N ∈
        Icc (l2 (log (p1 : ℝ) / log N)) (h2 (log (p1 : ℝ) / log N)))
      (P3 := fun p2 p3 : ℕ => p3.Prime ∧ log (p3 : ℝ) / log N ∈
        Icc (l3 (log (p2 : ℝ) / log N)) (h3 (log (p2 : ℝ) / log N)))
      (P4 := fun p3 p4 : ℕ => p4.Prime ∧ log (p4 : ℝ) / log N ∈
        Icc (l4 (log (p3 : ℝ) / log N)) (h4 (log (p3 : ℝ) / log N)))
      (G := fun p1 p2 p3 p4 => g (log (p1 : ℝ) / log N, log (p2 : ℝ) / log N,
        log (p3 : ℝ) / log N, log (p4 : ℝ) / log N) / quadProduct (p1, p2, p3, p4))]
    -- split the weight into the four reciprocal prime factors
    rw [show (∑ p1 ∈ (Finset.range (N + 1)).filter (fun p : ℕ =>
            p.Prime ∧ log (p : ℝ) / log N ∈ Icc a b),
          ∑ p2 ∈ (Finset.range (N + 1)).filter (fun p2 : ℕ => p2.Prime ∧
            log (p2 : ℝ) / log N ∈ Icc (l2 (log (p1 : ℝ) / log N)) (h2 (log (p1 : ℝ) / log N))),
          ∑ p3 ∈ (Finset.range (N + 1)).filter (fun p3 : ℕ => p3.Prime ∧
            log (p3 : ℝ) / log N ∈ Icc (l3 (log (p2 : ℝ) / log N)) (h3 (log (p2 : ℝ) / log N))),
          ∑ p4 ∈ (Finset.range (N + 1)).filter (fun p4 : ℕ => p4.Prime ∧
            log (p4 : ℝ) / log N ∈ Icc (l4 (log (p3 : ℝ) / log N)) (h4 (log (p3 : ℝ) / log N))),
          g (log (p1 : ℝ) / log N, log (p2 : ℝ) / log N, log (p3 : ℝ) / log N,
            log (p4 : ℝ) / log N) / quadProduct (p1, p2, p3, p4))
        = ∑ p1 ∈ (Finset.range (N + 1)).filter (fun p : ℕ =>
            p.Prime ∧ log (p : ℝ) / log N ∈ Icc a b),
          ∑ p2 ∈ (Finset.range (N + 1)).filter (fun p2 : ℕ => p2.Prime ∧
            log (p2 : ℝ) / log N ∈ Icc (l2 (log (p1 : ℝ) / log N)) (h2 (log (p1 : ℝ) / log N))),
          ∑ p3 ∈ (Finset.range (N + 1)).filter (fun p3 : ℕ => p3.Prime ∧
            log (p3 : ℝ) / log N ∈ Icc (l3 (log (p2 : ℝ) / log N)) (h3 (log (p2 : ℝ) / log N))),
          ∑ p4 ∈ (Finset.range (N + 1)).filter (fun p4 : ℕ => p4.Prime ∧
            log (p4 : ℝ) / log N ∈ Icc (l4 (log (p3 : ℝ) / log N)) (h4 (log (p3 : ℝ) / log N))),
          ((p1 : ℝ))⁻¹ * (((p2 : ℝ))⁻¹ * (((p3 : ℝ))⁻¹ * (((p4 : ℝ))⁻¹ *
            g (log (p1 : ℝ) / log N, log (p2 : ℝ) / log N, log (p3 : ℝ) / log N,
              log (p4 : ℝ) / log N)))) from by
      refine Finset.sum_congr rfl fun p1 h1 => Finset.sum_congr rfl fun p2 h2 =>
        Finset.sum_congr rfl fun p3 h3 => Finset.sum_congr rfl fun p4 h4 => ?_
      exact qs_split_weight _ (Finset.mem_filter.mp h1).2.1.ne_zero
        (Finset.mem_filter.mp h2).2.1.ne_zero (Finset.mem_filter.mp h3).2.1.ne_zero
        (Finset.mem_filter.mp h4).2.1.ne_zero]
    rw [qs_pull4 (Q1 := (Finset.range (N + 1)).filter (fun p : ℕ =>
          p.Prime ∧ log (p : ℝ) / log N ∈ Icc a b))
      (Q2 := fun p1 => (Finset.range (N + 1)).filter (fun p2 : ℕ => p2.Prime ∧
        log (p2 : ℝ) / log N ∈ Icc (l2 (log (p1 : ℝ) / log N)) (h2 (log (p1 : ℝ) / log N))))
      (Q3 := fun p2 => (Finset.range (N + 1)).filter (fun p3 : ℕ => p3.Prime ∧
        log (p3 : ℝ) / log N ∈ Icc (l3 (log (p2 : ℝ) / log N)) (h3 (log (p2 : ℝ) / log N))))
      (Q4 := fun p3 => (Finset.range (N + 1)).filter (fun p4 : ℕ => p4.Prime ∧
        log (p4 : ℝ) / log N ∈ Icc (l4 (log (p3 : ℝ) / log N)) (h4 (log (p3 : ℝ) / log N))))
      (w := fun p : ℕ => ((p : ℝ))⁻¹)
      (A := fun p1 p2 p3 p4 => g (log (p1 : ℝ) / log N, log (p2 : ℝ) / log N,
        log (p3 : ℝ) / log N, log (p4 : ℝ) / log N))]
  -- the target integral is the outermost stage integral
  have hRHS : (∫ t1 in a..b, (∫ t2 in l2 t1..h2 t1, (∫ t3 in l3 t2..h3 t2,
      (∫ t4 in l4 t3..h4 t3, g (t1, t2, t3, t4) / t4) / t3) / t2) / t1)
      = ∫ v in a..b, G1 (v, 0, 0, 0) / v := by
    simp only [hG1def, hG2def, hG3def]
  rw [tendsto_iff_norm_sub_tendsto_zero, Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N₁, hN₁⟩ := hst1 (ε / 2) (by linarith)
  refine ⟨N₁, fun N hN => ?_⟩
  rw [hLHS N, hRHS]
  have hK0mem : ((0 : ℝ), (0 : ℝ), (0 : ℝ), (0 : ℝ)) ∈ K0 := by
    rw [hK0def]
    exact ⟨rfl, rfl, rfl, rfl⟩
  have h := hN₁ N hN _ hK0mem
  rw [Real.dist_eq, sub_zero, Real.norm_eq_abs, abs_abs]
  linarith [abs_nonneg (S1 N - ∫ v in a..b, G1 (v, 0, 0, 0) / v)]

/-! ## Degenerate value pass, done before proving

Both leaves were tested at degenerate values before any proof was attempted.

`a = b`: the closed region forces `log p1 / log N = a`, which at most one prime can
satisfy per level, so the closed sum carries mass at most `(1 / N ^ a) · M` times the
bounded inner mass and vanishes; the iterated integral over `a..a` is zero, so the two
sides agree. `l = h` on the whole region: the region collapses to a surface, each level
again has at most one prime with mass at most `1 / N ^ c`, vanishing, and each interval
integral over a point is zero. `N = 0` and `N = 1`: the scale `log N` is zero and
`Real.div` returns zero, but the limit is taken at infinity, so finitely many values of
`N` are irrelevant. Primes equal to `N`, primes dividing `N`, and prime levels equal to
one of the curve endpoints `a b`, `l2 h2`, `l3 h3`, `l4 h4` are exactly the boundary
mass of `qc_boundary4`, counted by the prime factor count of `N`, and they contribute
`O((log N) ^ 4 / N ^ c)` with `c` the smallest of `a` and the minima of the lower
curves, which vanishes. No counterexample was found; both leaves are true, and the
closed one needs the four variable Riemann sum argument rather than a refutation. -/

/-! ## Auxiliary bounds for the boundary leaf -/

/-- The prime reciprocal sum up to N is at most 1 plus log N. -/
private theorem qd_prime_recip_le (N : ℕ) :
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
private theorem qd_card_primeFactors_le (N : ℕ) (hN : 1 ≤ N) :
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
private theorem qd_card_level_le (s : Finset ℕ) (L x : ℝ) (hL : 0 < L) :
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
private theorem qd_rpow_le_of_level {N n : ℕ} (hN : 2 ≤ N) (hn : 0 < n) {c : ℝ}
    (h : c ≤ log (n : ℝ) / log N) : (N : ℝ) ^ c ≤ n := by
  have hL : 0 < log (N : ℝ) := log_pos (by exact_mod_cast (by omega : 1 < N))
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  rw [le_div_iff₀ hL] at h
  rw [Real.rpow_def_of_pos hN0]
  calc rexp (log N * c) ≤ rexp (log n) := Real.exp_le_exp.mpr (by linarith)
    _ = n := Real.exp_log hn0

/-- K log N to the fourth over N to the c tends to 0 for c positive. -/
private theorem qd_decay_tendsto {c : ℝ} (hc : 0 < c) (K : ℝ) :
    Tendsto (fun N : ℕ => K * (log (N : ℝ) ^ (4 : ℝ)) / (N : ℝ) ^ c) atTop (𝓝 0) := by
  have h := (isLittleO_log_rpow_rpow_atTop (4 : ℝ) hc).tendsto_div_nhds_zero
  have h' : Tendsto (fun x : ℝ => K * (log x ^ (4 : ℝ) / x ^ c)) atTop (𝓝 0) := by
    simpa using h.const_mul K
  have := h'.comp tendsto_natCast_atTop_atTop
  refine this.congr' (Eventually.of_forall fun N => ?_)
  simp only [Function.comp, mul_div_assoc]

/-- Primes of s that divide N or lie at one of two levels number at most the prime
factor count of N plus 2. -/
private theorem qd_card_bad_le (N : ℕ) (hN : 1 ≤ N) (s : Finset ℕ) (hs : ∀ n ∈ s, n.Prime)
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
  have h1 := qd_card_level_le s L x hL
  have h2 := qd_card_level_le s L y hL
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
private theorem qd_compact_region {a b : ℝ} {l2 h2 l3 h3 l4 h4 : ℝ → ℝ}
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
private theorem qd_minima {a b : ℝ} {l2 h2 l3 h3 l4 h4 : ℝ → ℝ}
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
  have hKc := qd_compact_region hl2 hh2 hl3 hh3 hl4 hh4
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
private theorem qd_mem_closed {a b : ℝ} {l2 h2 l3 h3 l4 h4 : ℝ → ℝ} {N : ℕ}
    {q : ℕ × ℕ × ℕ × ℕ} :
    q ∈ ((fun (a b : ℝ) (l2 h2 l3 h3 l4 h4 : ℝ → ℝ) (N : ℕ) =>
  ((Finset.range (N + 1) ×ˢ Finset.range (N + 1) ×ˢ Finset.range (N + 1) ×ˢ
       Finset.range (N + 1)).filter fun q =>
     q.1.Prime ∧ q.2.1.Prime ∧ q.2.2.1.Prime ∧ q.2.2.2.Prime ∧
       log (q.1 : ℝ) / log N ∈ Icc a b ∧
       log (q.2.1 : ℝ) / log N ∈ Icc (l2 (log (q.1 : ℝ) / log N)) (h2 (log (q.1 : ℝ) / log N)) ∧
       log (q.2.2.1 : ℝ) / log N ∈ Icc (l3 (log (q.2.1 : ℝ) / log N))
         (h3 (log (q.2.1 : ℝ) / log N)) ∧
       log (q.2.2.2 : ℝ) / log N ∈ Icc (l4 (log (q.2.2.1 : ℝ) / log N))
         (h4 (log (q.2.2.1 : ℝ) / log N))))) a b l2 h2 l3 h3 l4 h4 N ↔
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
private theorem qd_mem_open {a b : ℝ} {l2 h2 l3 h3 l4 h4 : ℝ → ℝ} {N : ℕ}
    {q : ℕ × ℕ × ℕ × ℕ} :
    q ∈ ((fun (a b : ℝ) (l2 h2 l3 h3 l4 h4 : ℝ → ℝ) (N : ℕ) =>
  ((Finset.range N ×ˢ Finset.range N ×ˢ Finset.range N ×ˢ Finset.range N).filter fun q =>
     q.1.Prime ∧ q.2.1.Prime ∧ q.2.2.1.Prime ∧ q.2.2.2.Prime ∧
       q.1.Coprime N ∧ q.2.1.Coprime N ∧ q.2.2.1.Coprime N ∧ q.2.2.2.Coprime N ∧
       log (q.1 : ℝ) / log N ∈ Ioo a b ∧
       log (q.2.1 : ℝ) / log N ∈ Ioo (l2 (log (q.1 : ℝ) / log N)) (h2 (log (q.1 : ℝ) / log N)) ∧
       log (q.2.2.1 : ℝ) / log N ∈ Ioo (l3 (log (q.2.1 : ℝ) / log N))
         (h3 (log (q.2.1 : ℝ) / log N)) ∧
       log (q.2.2.2 : ℝ) / log N ∈ Ioo (l4 (log (q.2.2.1 : ℝ) / log N))
         (h4 (log (q.2.2.1 : ℝ) / log N))))) a b l2 h2 l3 h3 l4 h4 N ↔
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
private theorem qd_sdiff_subset {a b : ℝ} {l2 h2 l3 h3 l4 h4 : ℝ → ℝ} {N : ℕ}
    {q : ℕ × ℕ × ℕ × ℕ}
    (hq : q ∈ ((fun (a b : ℝ) (l2 h2 l3 h3 l4 h4 : ℝ → ℝ) (N : ℕ) =>
  ((Finset.range (N + 1) ×ˢ Finset.range (N + 1) ×ˢ Finset.range (N + 1) ×ˢ
       Finset.range (N + 1)).filter fun q =>
     q.1.Prime ∧ q.2.1.Prime ∧ q.2.2.1.Prime ∧ q.2.2.2.Prime ∧
       log (q.1 : ℝ) / log N ∈ Icc a b ∧
       log (q.2.1 : ℝ) / log N ∈ Icc (l2 (log (q.1 : ℝ) / log N)) (h2 (log (q.1 : ℝ) / log N)) ∧
       log (q.2.2.1 : ℝ) / log N ∈ Icc (l3 (log (q.2.1 : ℝ) / log N))
         (h3 (log (q.2.1 : ℝ) / log N)) ∧
       log (q.2.2.2 : ℝ) / log N ∈ Icc (l4 (log (q.2.2.1 : ℝ) / log N))
         (h4 (log (q.2.2.1 : ℝ) / log N))))) a b l2 h2 l3 h3 l4 h4 N \ ((fun (a b : ℝ) (l2 h2 l3 h3 l4 h4 : ℝ → ℝ) (N : ℕ) =>
  ((Finset.range N ×ˢ Finset.range N ×ˢ Finset.range N ×ˢ Finset.range N).filter fun q =>
     q.1.Prime ∧ q.2.1.Prime ∧ q.2.2.1.Prime ∧ q.2.2.2.Prime ∧
       q.1.Coprime N ∧ q.2.1.Coprime N ∧ q.2.2.1.Coprime N ∧ q.2.2.2.Coprime N ∧
       log (q.1 : ℝ) / log N ∈ Ioo a b ∧
       log (q.2.1 : ℝ) / log N ∈ Ioo (l2 (log (q.1 : ℝ) / log N)) (h2 (log (q.1 : ℝ) / log N)) ∧
       log (q.2.2.1 : ℝ) / log N ∈ Ioo (l3 (log (q.2.1 : ℝ) / log N))
         (h3 (log (q.2.1 : ℝ) / log N)) ∧
       log (q.2.2.2 : ℝ) / log N ∈ Ioo (l4 (log (q.2.2.1 : ℝ) / log N))
         (h4 (log (q.2.2.1 : ℝ) / log N))))) a b l2 h2 l3 h3 l4 h4 N) :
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
  rw [qd_mem_closed] at hc
  obtain ⟨⟨hle, hpr⟩, ht⟩ := hc
  apply ho
  rw [qd_mem_open]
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
private theorem qd_sum4 (Q : Finset ℕ) (F : ℕ → ℕ → ℕ → ℕ → ℝ) :
    ∑ q ∈ Q ×ˢ Q ×ˢ Q ×ˢ Q, F q.1 q.2.1 q.2.2.1 q.2.2.2
      = ∑ p1 ∈ Q, ∑ p2 ∈ Q, ∑ p3 ∈ Q, ∑ p4 ∈ Q, F p1 p2 p3 p4 := by
  simp only [Finset.sum_product]

/-- A product of four one dimensional sums is the four variable sum of the product. -/
private theorem qd_fact4 (s1 s2 s3 s4 : Finset ℕ) (f1 f2 f3 f4 : ℕ → ℝ) :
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
private theorem qd_fact12 (s1 s2 s3 s4 : Finset ℕ) (X : ℕ → ℕ → ℝ) (g h : ℕ → ℝ) :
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
private theorem qd_fact23 (s1 s2 s3 s4 : Finset ℕ) (w : ℕ → ℝ) (X : ℕ → ℕ → ℝ)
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
private theorem qd_fact34 (s1 s2 s3 s4 : Finset ℕ) (w z : ℕ → ℝ) (X : ℕ → ℕ → ℝ) :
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
private theorem qd_bad_sum (Q : Finset ℕ) (bad : ℕ → Prop) [DecidablePred bad] (M Nc : ℝ)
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
private theorem qd_pair_sum (Q : Finset ℕ) (bad : ℕ → ℕ → Prop) [DecidableRel bad]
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
private theorem qd_case1 (Q : Finset ℕ) (bad : ℕ → Prop) [DecidablePred bad]
    (M Nc B S : ℝ) (hM : 0 ≤ M) (hB : 0 ≤ B) (hNc : 0 < Nc)
    (hS : S = ∑ p ∈ Q, (1 : ℝ) / p) (hcard : ((Q.filter bad).card : ℝ) ≤ B) :
    ∑ q ∈ Q ×ˢ Q ×ˢ Q ×ˢ Q, (if bad q.1 then (1 : ℝ) else 0) * (M / Nc) *
        (1 / (q.2.1 : ℝ)) * (1 / (q.2.2.1 : ℝ)) * (1 / (q.2.2.2 : ℝ))
      ≤ M * B / Nc * S * S * S := by
  have h1 : ∑ p ∈ Q, (if bad p then (1 : ℝ) else 0) * (M / Nc) ≤ M * B / Nc :=
    qd_bad_sum Q bad M Nc hM hNc B hB hcard
  have hS0 : (0 : ℝ) ≤ ∑ p ∈ Q, (1 : ℝ) / p := Finset.sum_nonneg fun _ _ => by positivity
  rw [qd_sum4 Q (fun a b c d => (if bad a then (1 : ℝ) else 0) * (M / Nc) *
    (1 / (b : ℝ)) * (1 / (c : ℝ)) * (1 / (d : ℝ)))]
  rw [← qd_fact4 Q Q Q Q (fun p => (if bad p then (1 : ℝ) else 0) * (M / Nc))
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
private theorem qd_case2 (Q : Finset ℕ) (bad : ℕ → ℕ → Prop) [DecidableRel bad]
    (M Nc B S : ℝ) (hM : 0 ≤ M) (hB : 0 ≤ B) (hNc : 0 < Nc)
    (hS : S = ∑ p ∈ Q, (1 : ℝ) / p)
    (hcard : ∀ p1 ∈ Q, ((Q.filter (fun p2 => bad p1 p2)).card : ℝ) ≤ B) :
    ∑ q ∈ Q ×ˢ Q ×ˢ Q ×ˢ Q, (if bad q.1 q.2.1 then (1 : ℝ) else 0) *
        (M * (1 / (q.1 : ℝ)) / Nc) * (1 / (q.2.2.1 : ℝ)) * (1 / (q.2.2.2 : ℝ))
      ≤ M * B / Nc * S * S * S := by
  have h1 : ∑ p ∈ Q, ∑ p' ∈ Q, (if bad p p' then (1 : ℝ) else 0) * (M * (1 / (p : ℝ)) / Nc)
      ≤ M * B / Nc * S := qd_pair_sum Q bad M Nc B S hM hNc hB hS hcard
  rw [hS] at h1
  have hS0 : (0 : ℝ) ≤ ∑ p ∈ Q, (1 : ℝ) / p := Finset.sum_nonneg fun _ _ => by positivity
  rw [qd_sum4 Q (fun a b c d => (if bad a b then (1 : ℝ) else 0) *
    (M * (1 / (a : ℝ)) / Nc) * (1 / (c : ℝ)) * (1 / (d : ℝ)))]
  rw [← qd_fact12 Q Q Q Q (fun p1 p2 => (if bad p1 p2 then (1 : ℝ) else 0) *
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
private theorem qd_case3 (Q : Finset ℕ) (bad : ℕ → ℕ → Prop) [DecidableRel bad]
    (M Nc B S : ℝ) (hM : 0 ≤ M) (hB : 0 ≤ B) (hNc : 0 < Nc)
    (hS : S = ∑ p ∈ Q, (1 : ℝ) / p)
    (hcard : ∀ p2 ∈ Q, ((Q.filter (fun p3 => bad p2 p3)).card : ℝ) ≤ B) :
    ∑ q ∈ Q ×ˢ Q ×ˢ Q ×ˢ Q, (if bad q.2.1 q.2.2.1 then (1 : ℝ) else 0) * (M / Nc) *
        (1 / (q.1 : ℝ)) * (1 / (q.2.1 : ℝ)) * (1 / (q.2.2.2 : ℝ))
      ≤ M * B / Nc * S * S * S := by
  have h1 : ∑ p ∈ Q, ∑ p' ∈ Q, (if bad p p' then (1 : ℝ) else 0) * (M * (1 / (p : ℝ)) / Nc)
      ≤ M * B / Nc * S := qd_pair_sum Q bad M Nc B S hM hNc hB hS hcard
  rw [hS] at h1
  have hS0 : (0 : ℝ) ≤ ∑ p ∈ Q, (1 : ℝ) / p := Finset.sum_nonneg fun _ _ => by positivity
  have e : ∑ q ∈ Q ×ˢ Q ×ˢ Q ×ˢ Q, (if bad q.2.1 q.2.2.1 then (1 : ℝ) else 0) * (M / Nc) *
        (1 / (q.1 : ℝ)) * (1 / (q.2.1 : ℝ)) * (1 / (q.2.2.2 : ℝ))
      = ∑ q ∈ Q ×ˢ Q ×ˢ Q ×ˢ Q, (1 / (q.1 : ℝ)) *
          ((if bad q.2.1 q.2.2.1 then (1 : ℝ) else 0) * (M * (1 / (q.2.1 : ℝ)) / Nc)) *
            (1 / (q.2.2.2 : ℝ)) :=
    Finset.sum_congr rfl fun q _ => by ring
  rw [e, qd_sum4 Q (fun a b c d => (1 / (a : ℝ)) *
    ((if bad b c then (1 : ℝ) else 0) * (M * (1 / (b : ℝ)) / Nc)) * (1 / (d : ℝ)))]
  rw [← qd_fact23 Q Q Q Q (fun p => (1 : ℝ) / p)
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
private theorem qd_case4 (Q : Finset ℕ) (bad : ℕ → ℕ → Prop) [DecidableRel bad]
    (M Nc B S : ℝ) (hM : 0 ≤ M) (hB : 0 ≤ B) (hNc : 0 < Nc)
    (hS : S = ∑ p ∈ Q, (1 : ℝ) / p)
    (hcard : ∀ p3 ∈ Q, ((Q.filter (fun p4 => bad p3 p4)).card : ℝ) ≤ B) :
    ∑ q ∈ Q ×ˢ Q ×ˢ Q ×ˢ Q, (if bad q.2.2.1 q.2.2.2 then (1 : ℝ) else 0) * (M / Nc) *
        (1 / (q.1 : ℝ)) * (1 / (q.2.1 : ℝ)) * (1 / (q.2.2.1 : ℝ))
      ≤ M * B / Nc * S * S * S := by
  have h1 : ∑ p ∈ Q, ∑ p' ∈ Q, (if bad p p' then (1 : ℝ) else 0) * (M * (1 / (p : ℝ)) / Nc)
      ≤ M * B / Nc * S := qd_pair_sum Q bad M Nc B S hM hNc hB hS hcard
  rw [hS] at h1
  have hS0 : (0 : ℝ) ≤ ∑ p ∈ Q, (1 : ℝ) / p := Finset.sum_nonneg fun _ _ => by positivity
  have e : ∑ q ∈ Q ×ˢ Q ×ˢ Q ×ˢ Q, (if bad q.2.2.1 q.2.2.2 then (1 : ℝ) else 0) * (M / Nc) *
        (1 / (q.1 : ℝ)) * (1 / (q.2.1 : ℝ)) * (1 / (q.2.2.1 : ℝ))
      = ∑ q ∈ Q ×ˢ Q ×ˢ Q ×ˢ Q, (1 / (q.1 : ℝ)) * (1 / (q.2.1 : ℝ)) *
          ((if bad q.2.2.1 q.2.2.2 then (1 : ℝ) else 0) * (M * (1 / (q.2.2.1 : ℝ)) / Nc)) :=
    Finset.sum_congr rfl fun q _ => by ring
  rw [e, qd_sum4 Q (fun a b c d => (1 / (a : ℝ)) * (1 / (b : ℝ)) *
    ((if bad c d then (1 : ℝ) else 0) * (M * (1 / (c : ℝ)) / Nc)))]
  rw [← qd_fact34 Q Q Q Q (fun p => (1 : ℝ) / p) (fun p => (1 : ℝ) / p)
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
private theorem qd_boundary_step {a b : ℝ} {l2 h2 l3 h3 l4 h4 : ℝ → ℝ}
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
    ∑ q ∈ ((fun (a b : ℝ) (l2 h2 l3 h3 l4 h4 : ℝ → ℝ) (N : ℕ) =>
  ((Finset.range (N + 1) ×ˢ Finset.range (N + 1) ×ˢ Finset.range (N + 1) ×ˢ
       Finset.range (N + 1)).filter fun q =>
     q.1.Prime ∧ q.2.1.Prime ∧ q.2.2.1.Prime ∧ q.2.2.2.Prime ∧
       log (q.1 : ℝ) / log N ∈ Icc a b ∧
       log (q.2.1 : ℝ) / log N ∈ Icc (l2 (log (q.1 : ℝ) / log N)) (h2 (log (q.1 : ℝ) / log N)) ∧
       log (q.2.2.1 : ℝ) / log N ∈ Icc (l3 (log (q.2.1 : ℝ) / log N))
         (h3 (log (q.2.1 : ℝ) / log N)) ∧
       log (q.2.2.2 : ℝ) / log N ∈ Icc (l4 (log (q.2.2.1 : ℝ) / log N))
         (h4 (log (q.2.2.1 : ℝ) / log N))))) a b l2 h2 l3 h3 l4 h4 N \ ((fun (a b : ℝ) (l2 h2 l3 h3 l4 h4 : ℝ → ℝ) (N : ℕ) =>
  ((Finset.range N ×ˢ Finset.range N ×ˢ Finset.range N ×ˢ Finset.range N).filter fun q =>
     q.1.Prime ∧ q.2.1.Prime ∧ q.2.2.1.Prime ∧ q.2.2.2.Prime ∧
       q.1.Coprime N ∧ q.2.1.Coprime N ∧ q.2.2.1.Coprime N ∧ q.2.2.2.Coprime N ∧
       log (q.1 : ℝ) / log N ∈ Ioo a b ∧
       log (q.2.1 : ℝ) / log N ∈ Ioo (l2 (log (q.1 : ℝ) / log N)) (h2 (log (q.1 : ℝ) / log N)) ∧
       log (q.2.2.1 : ℝ) / log N ∈ Ioo (l3 (log (q.2.1 : ℝ) / log N))
         (h3 (log (q.2.1 : ℝ) / log N)) ∧
       log (q.2.2.2 : ℝ) / log N ∈ Ioo (l4 (log (q.2.2.1 : ℝ) / log N))
         (h4 (log (q.2.2.1 : ℝ) / log N))))) a b l2 h2 l3 h3 l4 h4 N,
        |g (log (q.1 : ℝ) / log N, log (q.2.1 : ℝ) / log N,
            log (q.2.2.1 : ℝ) / log N, log (q.2.2.2 : ℝ) / log N) / quadProduct q|
      ≤ 4 * M * ((N.primeFactors.card : ℝ) + 2) * (1 + log N) ^ 3 / (N : ℝ) ^ c := by
  have hN2 : 2 ≤ N := by omega
  have hNr : (3 : ℝ) ≤ N := by exact_mod_cast hN
  have hN0 : (0 : ℝ) < N := by linarith
  have hL : 0 < log (N : ℝ) := log_pos (by linarith)
  have hNc : 0 < (N : ℝ) ^ c := Real.rpow_pos_of_pos hN0 c
  set Q : Finset ℕ := (Finset.range (N + 1)).filter Nat.Prime with hQdef
  set S : ℝ := ∑ p ∈ Q, (1 : ℝ) / p with hSdef
  have hSle : S ≤ 1 + log N := qd_prime_recip_le N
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
  have hlb : ∀ q ∈ ((fun (a b : ℝ) (l2 h2 l3 h3 l4 h4 : ℝ → ℝ) (N : ℕ) =>
  ((Finset.range (N + 1) ×ˢ Finset.range (N + 1) ×ˢ Finset.range (N + 1) ×ˢ
       Finset.range (N + 1)).filter fun q =>
     q.1.Prime ∧ q.2.1.Prime ∧ q.2.2.1.Prime ∧ q.2.2.2.Prime ∧
       log (q.1 : ℝ) / log N ∈ Icc a b ∧
       log (q.2.1 : ℝ) / log N ∈ Icc (l2 (log (q.1 : ℝ) / log N)) (h2 (log (q.1 : ℝ) / log N)) ∧
       log (q.2.2.1 : ℝ) / log N ∈ Icc (l3 (log (q.2.1 : ℝ) / log N))
         (h3 (log (q.2.1 : ℝ) / log N)) ∧
       log (q.2.2.2 : ℝ) / log N ∈ Icc (l4 (log (q.2.2.1 : ℝ) / log N))
         (h4 (log (q.2.2.1 : ℝ) / log N))))) a b l2 h2 l3 h3 l4 h4 N,
      (N : ℝ) ^ c ≤ (q.1 : ℝ) ∧ (N : ℝ) ^ c ≤ (q.2.1 : ℝ) ∧
        (N : ℝ) ^ c ≤ (q.2.2.1 : ℝ) ∧ (N : ℝ) ^ c ≤ (q.2.2.2 : ℝ) := by
    intro q hq
    rw [qd_mem_closed] at hq
    obtain ⟨⟨hle, hpr⟩, ht⟩ := hq
    have hb := hmin (log (q.1 : ℝ) / log N) ht.1 (log (q.2.1 : ℝ) / log N) ht.2.1
      (log (q.2.2.1 : ℝ) / log N) ht.2.2.1 (log (q.2.2.2 : ℝ) / log N) ht.2.2.2
    exact ⟨qd_rpow_le_of_level hN2 (hpr.1).pos (hca.trans ht.1.1),
      qd_rpow_le_of_level hN2 (hpr.2.1).pos (hcm2.trans (hb.1.trans ht.2.1.1)),
      qd_rpow_le_of_level hN2 (hpr.2.2.1).pos (hcm3.trans (hb.2.1.trans ht.2.2.1.1)),
      qd_rpow_le_of_level hN2 (hpr.2.2.2).pos (hcm4.trans (hb.2.2.trans ht.2.2.2.1))⟩
  -- membership of everything in the prime box
  have hsubQ : ((fun (a b : ℝ) (l2 h2 l3 h3 l4 h4 : ℝ → ℝ) (N : ℕ) =>
  ((Finset.range (N + 1) ×ˢ Finset.range (N + 1) ×ˢ Finset.range (N + 1) ×ˢ
       Finset.range (N + 1)).filter fun q =>
     q.1.Prime ∧ q.2.1.Prime ∧ q.2.2.1.Prime ∧ q.2.2.2.Prime ∧
       log (q.1 : ℝ) / log N ∈ Icc a b ∧
       log (q.2.1 : ℝ) / log N ∈ Icc (l2 (log (q.1 : ℝ) / log N)) (h2 (log (q.1 : ℝ) / log N)) ∧
       log (q.2.2.1 : ℝ) / log N ∈ Icc (l3 (log (q.2.1 : ℝ) / log N))
         (h3 (log (q.2.1 : ℝ) / log N)) ∧
       log (q.2.2.2 : ℝ) / log N ∈ Icc (l4 (log (q.2.2.1 : ℝ) / log N))
         (h4 (log (q.2.2.1 : ℝ) / log N))))) a b l2 h2 l3 h3 l4 h4 N \ ((fun (a b : ℝ) (l2 h2 l3 h3 l4 h4 : ℝ → ℝ) (N : ℕ) =>
  ((Finset.range N ×ˢ Finset.range N ×ˢ Finset.range N ×ˢ Finset.range N).filter fun q =>
     q.1.Prime ∧ q.2.1.Prime ∧ q.2.2.1.Prime ∧ q.2.2.2.Prime ∧
       q.1.Coprime N ∧ q.2.1.Coprime N ∧ q.2.2.1.Coprime N ∧ q.2.2.2.Coprime N ∧
       log (q.1 : ℝ) / log N ∈ Ioo a b ∧
       log (q.2.1 : ℝ) / log N ∈ Ioo (l2 (log (q.1 : ℝ) / log N)) (h2 (log (q.1 : ℝ) / log N)) ∧
       log (q.2.2.1 : ℝ) / log N ∈ Ioo (l3 (log (q.2.1 : ℝ) / log N))
         (h3 (log (q.2.1 : ℝ) / log N)) ∧
       log (q.2.2.2 : ℝ) / log N ∈ Ioo (l4 (log (q.2.2.1 : ℝ) / log N))
         (h4 (log (q.2.2.1 : ℝ) / log N))))) a b l2 h2 l3 h3 l4 h4 N ⊆
      Q ×ˢ Q ×ˢ Q ×ˢ Q := by
    intro q hq
    have hqc := (Finset.mem_sdiff.mp hq).1
    rw [qd_mem_closed] at hqc
    obtain ⟨⟨hle, hpr⟩, -⟩ := hqc
    refine Finset.mem_product.mpr ⟨?_, Finset.mem_product.mpr ⟨?_, Finset.mem_product.mpr
      ⟨?_, ?_⟩⟩⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hpr.1⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hpr.2.1⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hpr.2.2.1⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hpr.2.2.2⟩
  -- the pointwise bound by the weight M over the product
  have hpt : ∀ q ∈ ((fun (a b : ℝ) (l2 h2 l3 h3 l4 h4 : ℝ → ℝ) (N : ℕ) =>
  ((Finset.range (N + 1) ×ˢ Finset.range (N + 1) ×ˢ Finset.range (N + 1) ×ˢ
       Finset.range (N + 1)).filter fun q =>
     q.1.Prime ∧ q.2.1.Prime ∧ q.2.2.1.Prime ∧ q.2.2.2.Prime ∧
       log (q.1 : ℝ) / log N ∈ Icc a b ∧
       log (q.2.1 : ℝ) / log N ∈ Icc (l2 (log (q.1 : ℝ) / log N)) (h2 (log (q.1 : ℝ) / log N)) ∧
       log (q.2.2.1 : ℝ) / log N ∈ Icc (l3 (log (q.2.1 : ℝ) / log N))
         (h3 (log (q.2.1 : ℝ) / log N)) ∧
       log (q.2.2.2 : ℝ) / log N ∈ Icc (l4 (log (q.2.2.1 : ℝ) / log N))
         (h4 (log (q.2.2.1 : ℝ) / log N))))) a b l2 h2 l3 h3 l4 h4 N \ ((fun (a b : ℝ) (l2 h2 l3 h3 l4 h4 : ℝ → ℝ) (N : ℕ) =>
  ((Finset.range N ×ˢ Finset.range N ×ˢ Finset.range N ×ˢ Finset.range N).filter fun q =>
     q.1.Prime ∧ q.2.1.Prime ∧ q.2.2.1.Prime ∧ q.2.2.2.Prime ∧
       q.1.Coprime N ∧ q.2.1.Coprime N ∧ q.2.2.1.Coprime N ∧ q.2.2.2.Coprime N ∧
       log (q.1 : ℝ) / log N ∈ Ioo a b ∧
       log (q.2.1 : ℝ) / log N ∈ Ioo (l2 (log (q.1 : ℝ) / log N)) (h2 (log (q.1 : ℝ) / log N)) ∧
       log (q.2.2.1 : ℝ) / log N ∈ Ioo (l3 (log (q.2.1 : ℝ) / log N))
         (h3 (log (q.2.1 : ℝ) / log N)) ∧
       log (q.2.2.2 : ℝ) / log N ∈ Ioo (l4 (log (q.2.2.1 : ℝ) / log N))
         (h4 (log (q.2.2.1 : ℝ) / log N))))) a b l2 h2 l3 h3 l4 h4 N,
      |g (log (q.1 : ℝ) / log N, log (q.2.1 : ℝ) / log N,
          log (q.2.2.1 : ℝ) / log N, log (q.2.2.2 : ℝ) / log N) / quadProduct q|
        ≤ M * (1 / (q.1 : ℝ)) * (1 / (q.2.1 : ℝ)) * (1 / (q.2.2.1 : ℝ)) *
          (1 / (q.2.2.2 : ℝ)) := by
    intro q hq
    have hqc := (Finset.mem_sdiff.mp hq).1
    rw [qd_mem_closed] at hqc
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
    have hqpos : (0 : ℝ) < quadProduct q := by
      rw [quadProduct]; positivity
    rw [abs_div, abs_of_pos hqpos]
    refine (div_le_div_of_nonneg_right hMq hqpos.le).trans_eq ?_
    rw [quadProduct]
    field_simp
  -- the cover: every closed quadruple outside the open one is bad somewhere
  have hcover : ∀ q ∈ ((fun (a b : ℝ) (l2 h2 l3 h3 l4 h4 : ℝ → ℝ) (N : ℕ) =>
  ((Finset.range (N + 1) ×ˢ Finset.range (N + 1) ×ˢ Finset.range (N + 1) ×ˢ
       Finset.range (N + 1)).filter fun q =>
     q.1.Prime ∧ q.2.1.Prime ∧ q.2.2.1.Prime ∧ q.2.2.2.Prime ∧
       log (q.1 : ℝ) / log N ∈ Icc a b ∧
       log (q.2.1 : ℝ) / log N ∈ Icc (l2 (log (q.1 : ℝ) / log N)) (h2 (log (q.1 : ℝ) / log N)) ∧
       log (q.2.2.1 : ℝ) / log N ∈ Icc (l3 (log (q.2.1 : ℝ) / log N))
         (h3 (log (q.2.1 : ℝ) / log N)) ∧
       log (q.2.2.2 : ℝ) / log N ∈ Icc (l4 (log (q.2.2.1 : ℝ) / log N))
         (h4 (log (q.2.2.1 : ℝ) / log N))))) a b l2 h2 l3 h3 l4 h4 N \ ((fun (a b : ℝ) (l2 h2 l3 h3 l4 h4 : ℝ → ℝ) (N : ℕ) =>
  ((Finset.range N ×ˢ Finset.range N ×ˢ Finset.range N ×ˢ Finset.range N).filter fun q =>
     q.1.Prime ∧ q.2.1.Prime ∧ q.2.2.1.Prime ∧ q.2.2.2.Prime ∧
       q.1.Coprime N ∧ q.2.1.Coprime N ∧ q.2.2.1.Coprime N ∧ q.2.2.2.Coprime N ∧
       log (q.1 : ℝ) / log N ∈ Ioo a b ∧
       log (q.2.1 : ℝ) / log N ∈ Ioo (l2 (log (q.1 : ℝ) / log N)) (h2 (log (q.1 : ℝ) / log N)) ∧
       log (q.2.2.1 : ℝ) / log N ∈ Ioo (l3 (log (q.2.1 : ℝ) / log N))
         (h3 (log (q.2.1 : ℝ) / log N)) ∧
       log (q.2.2.2 : ℝ) / log N ∈ Ioo (l4 (log (q.2.2.1 : ℝ) / log N))
         (h4 (log (q.2.2.1 : ℝ) / log N))))) a b l2 h2 l3 h3 l4 h4 N,
      1 ≤ (if bad1 q.1 then (1 : ℝ) else 0) + (if bad2 q.1 q.2.1 then (1 : ℝ) else 0) +
        (if bad3 q.2.1 q.2.2.1 then (1 : ℝ) else 0) +
          (if bad4 q.2.2.1 q.2.2.2 then (1 : ℝ) else 0) := by
    intro q hq
    have hlbq := hlb q (Finset.mem_sdiff.mp hq).1
    rcases qd_sdiff_subset hq with h | h | h | h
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
    qd_card_bad_le N (by omega) Q hQp (log N) a b hL bad1 (fun n _ h => h.1)
  have hcard2 : ∀ p1 ∈ Q, ((Q.filter (fun p2 => bad2 p1 p2)).card : ℝ) ≤
      (N.primeFactors.card : ℝ) + 2 := by
    intro p1 _
    exact qd_card_bad_le N (by omega) Q hQp (log N) (l2 (log (p1 : ℝ) / log N))
      (h2 (log (p1 : ℝ) / log N)) hL (fun p2 => bad2 p1 p2) (fun n _ h => h.1)
  have hcard3 : ∀ p2 ∈ Q, ((Q.filter (fun p3 => bad3 p2 p3)).card : ℝ) ≤
      (N.primeFactors.card : ℝ) + 2 := by
    intro p2 _
    exact qd_card_bad_le N (by omega) Q hQp (log N) (l3 (log (p2 : ℝ) / log N))
      (h3 (log (p2 : ℝ) / log N)) hL (fun p3 => bad3 p2 p3) (fun n _ h => h.1)
  have hcard4 : ∀ p3 ∈ Q, ((Q.filter (fun p4 => bad4 p3 p4)).card : ℝ) ≤
      (N.primeFactors.card : ℝ) + 2 := by
    intro p3 _
    exact qd_card_bad_le N (by omega) Q hQp (log N) (l4 (log (p3 : ℝ) / log N))
      (h4 (log (p3 : ℝ) / log N)) hL (fun p4 => bad4 p3 p4) (fun n _ h => h.1)
  -- the four case bounds
  have hc1 := qd_case1 Q bad1 M ((N : ℝ) ^ c) ((N.primeFactors.card : ℝ) + 2) S hM0 hcp0 hNc
    hSdef hcard1
  have hc2 := qd_case2 Q bad2 M ((N : ℝ) ^ c) ((N.primeFactors.card : ℝ) + 2) S hM0 hcp0 hNc
    hSdef hcard2
  have hc3 := qd_case3 Q bad3 M ((N : ℝ) ^ c) ((N.primeFactors.card : ℝ) + 2) S hM0 hcp0 hNc
    hSdef hcard3
  have hc4 := qd_case4 Q bad4 M ((N : ℝ) ^ c) ((N.primeFactors.card : ℝ) + 2) S hM0 hcp0 hNc
    hSdef hcard4
  -- assemble
  have hfilter : (Q ×ˢ Q ×ˢ Q ×ˢ Q).filter
      (fun q => q ∈ ((fun (a b : ℝ) (l2 h2 l3 h3 l4 h4 : ℝ → ℝ) (N : ℕ) =>
  ((Finset.range (N + 1) ×ˢ Finset.range (N + 1) ×ˢ Finset.range (N + 1) ×ˢ
       Finset.range (N + 1)).filter fun q =>
     q.1.Prime ∧ q.2.1.Prime ∧ q.2.2.1.Prime ∧ q.2.2.2.Prime ∧
       log (q.1 : ℝ) / log N ∈ Icc a b ∧
       log (q.2.1 : ℝ) / log N ∈ Icc (l2 (log (q.1 : ℝ) / log N)) (h2 (log (q.1 : ℝ) / log N)) ∧
       log (q.2.2.1 : ℝ) / log N ∈ Icc (l3 (log (q.2.1 : ℝ) / log N))
         (h3 (log (q.2.1 : ℝ) / log N)) ∧
       log (q.2.2.2 : ℝ) / log N ∈ Icc (l4 (log (q.2.2.1 : ℝ) / log N))
         (h4 (log (q.2.2.1 : ℝ) / log N))))) a b l2 h2 l3 h3 l4 h4 N \ ((fun (a b : ℝ) (l2 h2 l3 h3 l4 h4 : ℝ → ℝ) (N : ℕ) =>
  ((Finset.range N ×ˢ Finset.range N ×ˢ Finset.range N ×ˢ Finset.range N).filter fun q =>
     q.1.Prime ∧ q.2.1.Prime ∧ q.2.2.1.Prime ∧ q.2.2.2.Prime ∧
       q.1.Coprime N ∧ q.2.1.Coprime N ∧ q.2.2.1.Coprime N ∧ q.2.2.2.Coprime N ∧
       log (q.1 : ℝ) / log N ∈ Ioo a b ∧
       log (q.2.1 : ℝ) / log N ∈ Ioo (l2 (log (q.1 : ℝ) / log N)) (h2 (log (q.1 : ℝ) / log N)) ∧
       log (q.2.2.1 : ℝ) / log N ∈ Ioo (l3 (log (q.2.1 : ℝ) / log N))
         (h3 (log (q.2.1 : ℝ) / log N)) ∧
       log (q.2.2.2 : ℝ) / log N ∈ Ioo (l4 (log (q.2.2.1 : ℝ) / log N))
         (h4 (log (q.2.2.1 : ℝ) / log N))))) a b l2 h2 l3 h3 l4 h4 N) =
      ((fun (a b : ℝ) (l2 h2 l3 h3 l4 h4 : ℝ → ℝ) (N : ℕ) =>
  ((Finset.range (N + 1) ×ˢ Finset.range (N + 1) ×ˢ Finset.range (N + 1) ×ˢ
       Finset.range (N + 1)).filter fun q =>
     q.1.Prime ∧ q.2.1.Prime ∧ q.2.2.1.Prime ∧ q.2.2.2.Prime ∧
       log (q.1 : ℝ) / log N ∈ Icc a b ∧
       log (q.2.1 : ℝ) / log N ∈ Icc (l2 (log (q.1 : ℝ) / log N)) (h2 (log (q.1 : ℝ) / log N)) ∧
       log (q.2.2.1 : ℝ) / log N ∈ Icc (l3 (log (q.2.1 : ℝ) / log N))
         (h3 (log (q.2.1 : ℝ) / log N)) ∧
       log (q.2.2.2 : ℝ) / log N ∈ Icc (l4 (log (q.2.2.1 : ℝ) / log N))
         (h4 (log (q.2.2.1 : ℝ) / log N))))) a b l2 h2 l3 h3 l4 h4 N \ ((fun (a b : ℝ) (l2 h2 l3 h3 l4 h4 : ℝ → ℝ) (N : ℕ) =>
  ((Finset.range N ×ˢ Finset.range N ×ˢ Finset.range N ×ˢ Finset.range N).filter fun q =>
     q.1.Prime ∧ q.2.1.Prime ∧ q.2.2.1.Prime ∧ q.2.2.2.Prime ∧
       q.1.Coprime N ∧ q.2.1.Coprime N ∧ q.2.2.1.Coprime N ∧ q.2.2.2.Coprime N ∧
       log (q.1 : ℝ) / log N ∈ Ioo a b ∧
       log (q.2.1 : ℝ) / log N ∈ Ioo (l2 (log (q.1 : ℝ) / log N)) (h2 (log (q.1 : ℝ) / log N)) ∧
       log (q.2.2.1 : ℝ) / log N ∈ Ioo (l3 (log (q.2.1 : ℝ) / log N))
         (h3 (log (q.2.1 : ℝ) / log N)) ∧
       log (q.2.2.2 : ℝ) / log N ∈ Ioo (l4 (log (q.2.2.1 : ℝ) / log N))
         (h4 (log (q.2.2.1 : ℝ) / log N))))) a b l2 h2 l3 h3 l4 h4 N := by
    rw [Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr hsubQ]
  have hstep1 : ∑ q ∈ ((fun (a b : ℝ) (l2 h2 l3 h3 l4 h4 : ℝ → ℝ) (N : ℕ) =>
  ((Finset.range (N + 1) ×ˢ Finset.range (N + 1) ×ˢ Finset.range (N + 1) ×ˢ
       Finset.range (N + 1)).filter fun q =>
     q.1.Prime ∧ q.2.1.Prime ∧ q.2.2.1.Prime ∧ q.2.2.2.Prime ∧
       log (q.1 : ℝ) / log N ∈ Icc a b ∧
       log (q.2.1 : ℝ) / log N ∈ Icc (l2 (log (q.1 : ℝ) / log N)) (h2 (log (q.1 : ℝ) / log N)) ∧
       log (q.2.2.1 : ℝ) / log N ∈ Icc (l3 (log (q.2.1 : ℝ) / log N))
         (h3 (log (q.2.1 : ℝ) / log N)) ∧
       log (q.2.2.2 : ℝ) / log N ∈ Icc (l4 (log (q.2.2.1 : ℝ) / log N))
         (h4 (log (q.2.2.1 : ℝ) / log N))))) a b l2 h2 l3 h3 l4 h4 N \ ((fun (a b : ℝ) (l2 h2 l3 h3 l4 h4 : ℝ → ℝ) (N : ℕ) =>
  ((Finset.range N ×ˢ Finset.range N ×ˢ Finset.range N ×ˢ Finset.range N).filter fun q =>
     q.1.Prime ∧ q.2.1.Prime ∧ q.2.2.1.Prime ∧ q.2.2.2.Prime ∧
       q.1.Coprime N ∧ q.2.1.Coprime N ∧ q.2.2.1.Coprime N ∧ q.2.2.2.Coprime N ∧
       log (q.1 : ℝ) / log N ∈ Ioo a b ∧
       log (q.2.1 : ℝ) / log N ∈ Ioo (l2 (log (q.1 : ℝ) / log N)) (h2 (log (q.1 : ℝ) / log N)) ∧
       log (q.2.2.1 : ℝ) / log N ∈ Ioo (l3 (log (q.2.1 : ℝ) / log N))
         (h3 (log (q.2.1 : ℝ) / log N)) ∧
       log (q.2.2.2 : ℝ) / log N ∈ Ioo (l4 (log (q.2.2.1 : ℝ) / log N))
         (h4 (log (q.2.2.1 : ℝ) / log N))))) a b l2 h2 l3 h3 l4 h4 N,
      |g (log (q.1 : ℝ) / log N, log (q.2.1 : ℝ) / log N,
          log (q.2.2.1 : ℝ) / log N, log (q.2.2.2 : ℝ) / log N) / quadProduct q|
      ≤ ∑ q ∈ ((fun (a b : ℝ) (l2 h2 l3 h3 l4 h4 : ℝ → ℝ) (N : ℕ) =>
  ((Finset.range (N + 1) ×ˢ Finset.range (N + 1) ×ˢ Finset.range (N + 1) ×ˢ
       Finset.range (N + 1)).filter fun q =>
     q.1.Prime ∧ q.2.1.Prime ∧ q.2.2.1.Prime ∧ q.2.2.2.Prime ∧
       log (q.1 : ℝ) / log N ∈ Icc a b ∧
       log (q.2.1 : ℝ) / log N ∈ Icc (l2 (log (q.1 : ℝ) / log N)) (h2 (log (q.1 : ℝ) / log N)) ∧
       log (q.2.2.1 : ℝ) / log N ∈ Icc (l3 (log (q.2.1 : ℝ) / log N))
         (h3 (log (q.2.1 : ℝ) / log N)) ∧
       log (q.2.2.2 : ℝ) / log N ∈ Icc (l4 (log (q.2.2.1 : ℝ) / log N))
         (h4 (log (q.2.2.1 : ℝ) / log N))))) a b l2 h2 l3 h3 l4 h4 N \ ((fun (a b : ℝ) (l2 h2 l3 h3 l4 h4 : ℝ → ℝ) (N : ℕ) =>
  ((Finset.range N ×ˢ Finset.range N ×ˢ Finset.range N ×ˢ Finset.range N).filter fun q =>
     q.1.Prime ∧ q.2.1.Prime ∧ q.2.2.1.Prime ∧ q.2.2.2.Prime ∧
       q.1.Coprime N ∧ q.2.1.Coprime N ∧ q.2.2.1.Coprime N ∧ q.2.2.2.Coprime N ∧
       log (q.1 : ℝ) / log N ∈ Ioo a b ∧
       log (q.2.1 : ℝ) / log N ∈ Ioo (l2 (log (q.1 : ℝ) / log N)) (h2 (log (q.1 : ℝ) / log N)) ∧
       log (q.2.2.1 : ℝ) / log N ∈ Ioo (l3 (log (q.2.1 : ℝ) / log N))
         (h3 (log (q.2.1 : ℝ) / log N)) ∧
       log (q.2.2.2 : ℝ) / log N ∈ Ioo (l4 (log (q.2.2.1 : ℝ) / log N))
         (h4 (log (q.2.2.1 : ℝ) / log N))))) a b l2 h2 l3 h3 l4 h4 N,
        M * (1 / (q.1 : ℝ)) * (1 / (q.2.1 : ℝ)) * (1 / (q.2.2.1 : ℝ)) *
          (1 / (q.2.2.2 : ℝ)) := Finset.sum_le_sum hpt
  have hstep2 : ∑ q ∈ ((fun (a b : ℝ) (l2 h2 l3 h3 l4 h4 : ℝ → ℝ) (N : ℕ) =>
  ((Finset.range (N + 1) ×ˢ Finset.range (N + 1) ×ˢ Finset.range (N + 1) ×ˢ
       Finset.range (N + 1)).filter fun q =>
     q.1.Prime ∧ q.2.1.Prime ∧ q.2.2.1.Prime ∧ q.2.2.2.Prime ∧
       log (q.1 : ℝ) / log N ∈ Icc a b ∧
       log (q.2.1 : ℝ) / log N ∈ Icc (l2 (log (q.1 : ℝ) / log N)) (h2 (log (q.1 : ℝ) / log N)) ∧
       log (q.2.2.1 : ℝ) / log N ∈ Icc (l3 (log (q.2.1 : ℝ) / log N))
         (h3 (log (q.2.1 : ℝ) / log N)) ∧
       log (q.2.2.2 : ℝ) / log N ∈ Icc (l4 (log (q.2.2.1 : ℝ) / log N))
         (h4 (log (q.2.2.1 : ℝ) / log N))))) a b l2 h2 l3 h3 l4 h4 N \ ((fun (a b : ℝ) (l2 h2 l3 h3 l4 h4 : ℝ → ℝ) (N : ℕ) =>
  ((Finset.range N ×ˢ Finset.range N ×ˢ Finset.range N ×ˢ Finset.range N).filter fun q =>
     q.1.Prime ∧ q.2.1.Prime ∧ q.2.2.1.Prime ∧ q.2.2.2.Prime ∧
       q.1.Coprime N ∧ q.2.1.Coprime N ∧ q.2.2.1.Coprime N ∧ q.2.2.2.Coprime N ∧
       log (q.1 : ℝ) / log N ∈ Ioo a b ∧
       log (q.2.1 : ℝ) / log N ∈ Ioo (l2 (log (q.1 : ℝ) / log N)) (h2 (log (q.1 : ℝ) / log N)) ∧
       log (q.2.2.1 : ℝ) / log N ∈ Ioo (l3 (log (q.2.1 : ℝ) / log N))
         (h3 (log (q.2.1 : ℝ) / log N)) ∧
       log (q.2.2.2 : ℝ) / log N ∈ Ioo (l4 (log (q.2.2.1 : ℝ) / log N))
         (h4 (log (q.2.2.1 : ℝ) / log N))))) a b l2 h2 l3 h3 l4 h4 N,
        M * (1 / (q.1 : ℝ)) * (1 / (q.2.1 : ℝ)) * (1 / (q.2.2.1 : ℝ)) * (1 / (q.2.2.2 : ℝ))
      = ∑ q ∈ Q ×ˢ Q ×ˢ Q ×ˢ Q, (if q ∈ ((fun (a b : ℝ) (l2 h2 l3 h3 l4 h4 : ℝ → ℝ) (N : ℕ) =>
  ((Finset.range (N + 1) ×ˢ Finset.range (N + 1) ×ˢ Finset.range (N + 1) ×ˢ
       Finset.range (N + 1)).filter fun q =>
     q.1.Prime ∧ q.2.1.Prime ∧ q.2.2.1.Prime ∧ q.2.2.2.Prime ∧
       log (q.1 : ℝ) / log N ∈ Icc a b ∧
       log (q.2.1 : ℝ) / log N ∈ Icc (l2 (log (q.1 : ℝ) / log N)) (h2 (log (q.1 : ℝ) / log N)) ∧
       log (q.2.2.1 : ℝ) / log N ∈ Icc (l3 (log (q.2.1 : ℝ) / log N))
         (h3 (log (q.2.1 : ℝ) / log N)) ∧
       log (q.2.2.2 : ℝ) / log N ∈ Icc (l4 (log (q.2.2.1 : ℝ) / log N))
         (h4 (log (q.2.2.1 : ℝ) / log N))))) a b l2 h2 l3 h3 l4 h4 N \
          ((fun (a b : ℝ) (l2 h2 l3 h3 l4 h4 : ℝ → ℝ) (N : ℕ) =>
  ((Finset.range N ×ˢ Finset.range N ×ˢ Finset.range N ×ˢ Finset.range N).filter fun q =>
     q.1.Prime ∧ q.2.1.Prime ∧ q.2.2.1.Prime ∧ q.2.2.2.Prime ∧
       q.1.Coprime N ∧ q.2.1.Coprime N ∧ q.2.2.1.Coprime N ∧ q.2.2.2.Coprime N ∧
       log (q.1 : ℝ) / log N ∈ Ioo a b ∧
       log (q.2.1 : ℝ) / log N ∈ Ioo (l2 (log (q.1 : ℝ) / log N)) (h2 (log (q.1 : ℝ) / log N)) ∧
       log (q.2.2.1 : ℝ) / log N ∈ Ioo (l3 (log (q.2.1 : ℝ) / log N))
         (h3 (log (q.2.1 : ℝ) / log N)) ∧
       log (q.2.2.2 : ℝ) / log N ∈ Ioo (l4 (log (q.2.2.1 : ℝ) / log N))
         (h4 (log (q.2.2.1 : ℝ) / log N))))) a b l2 h2 l3 h3 l4 h4 N then
          M * (1 / (q.1 : ℝ)) * (1 / (q.2.1 : ℝ)) * (1 / (q.2.2.1 : ℝ)) *
            (1 / (q.2.2.2 : ℝ)) else 0) := by
    rw [← Finset.sum_filter, hfilter]
  have hstep3 : ∑ q ∈ Q ×ˢ Q ×ˢ Q ×ˢ Q, (if q ∈ ((fun (a b : ℝ) (l2 h2 l3 h3 l4 h4 : ℝ → ℝ) (N : ℕ) =>
  ((Finset.range (N + 1) ×ˢ Finset.range (N + 1) ×ˢ Finset.range (N + 1) ×ˢ
       Finset.range (N + 1)).filter fun q =>
     q.1.Prime ∧ q.2.1.Prime ∧ q.2.2.1.Prime ∧ q.2.2.2.Prime ∧
       log (q.1 : ℝ) / log N ∈ Icc a b ∧
       log (q.2.1 : ℝ) / log N ∈ Icc (l2 (log (q.1 : ℝ) / log N)) (h2 (log (q.1 : ℝ) / log N)) ∧
       log (q.2.2.1 : ℝ) / log N ∈ Icc (l3 (log (q.2.1 : ℝ) / log N))
         (h3 (log (q.2.1 : ℝ) / log N)) ∧
       log (q.2.2.2 : ℝ) / log N ∈ Icc (l4 (log (q.2.2.1 : ℝ) / log N))
         (h4 (log (q.2.2.1 : ℝ) / log N))))) a b l2 h2 l3 h3 l4 h4 N \
        ((fun (a b : ℝ) (l2 h2 l3 h3 l4 h4 : ℝ → ℝ) (N : ℕ) =>
  ((Finset.range N ×ˢ Finset.range N ×ˢ Finset.range N ×ˢ Finset.range N).filter fun q =>
     q.1.Prime ∧ q.2.1.Prime ∧ q.2.2.1.Prime ∧ q.2.2.2.Prime ∧
       q.1.Coprime N ∧ q.2.1.Coprime N ∧ q.2.2.1.Coprime N ∧ q.2.2.2.Coprime N ∧
       log (q.1 : ℝ) / log N ∈ Ioo a b ∧
       log (q.2.1 : ℝ) / log N ∈ Ioo (l2 (log (q.1 : ℝ) / log N)) (h2 (log (q.1 : ℝ) / log N)) ∧
       log (q.2.2.1 : ℝ) / log N ∈ Ioo (l3 (log (q.2.1 : ℝ) / log N))
         (h3 (log (q.2.1 : ℝ) / log N)) ∧
       log (q.2.2.2 : ℝ) / log N ∈ Ioo (l4 (log (q.2.2.1 : ℝ) / log N))
         (h4 (log (q.2.2.1 : ℝ) / log N))))) a b l2 h2 l3 h3 l4 h4 N then
        M * (1 / (q.1 : ℝ)) * (1 / (q.2.1 : ℝ)) * (1 / (q.2.2.1 : ℝ)) * (1 / (q.2.2.2 : ℝ))
        else 0)
      ≤ ∑ q ∈ Q ×ˢ Q ×ˢ Q ×ˢ Q, ((if bad1 q.1 then (1 : ℝ) else 0) +
          (if bad2 q.1 q.2.1 then (1 : ℝ) else 0) +
          (if bad3 q.2.1 q.2.2.1 then (1 : ℝ) else 0) +
          (if bad4 q.2.2.1 q.2.2.2 then (1 : ℝ) else 0)) *
        (M * (1 / (q.1 : ℝ)) * (1 / (q.2.1 : ℝ)) * (1 / (q.2.2.1 : ℝ)) *
          (1 / (q.2.2.2 : ℝ))) := by
    refine Finset.sum_le_sum fun q _ => ?_
    by_cases hq : q ∈ ((fun (a b : ℝ) (l2 h2 l3 h3 l4 h4 : ℝ → ℝ) (N : ℕ) =>
  ((Finset.range (N + 1) ×ˢ Finset.range (N + 1) ×ˢ Finset.range (N + 1) ×ˢ
       Finset.range (N + 1)).filter fun q =>
     q.1.Prime ∧ q.2.1.Prime ∧ q.2.2.1.Prime ∧ q.2.2.2.Prime ∧
       log (q.1 : ℝ) / log N ∈ Icc a b ∧
       log (q.2.1 : ℝ) / log N ∈ Icc (l2 (log (q.1 : ℝ) / log N)) (h2 (log (q.1 : ℝ) / log N)) ∧
       log (q.2.2.1 : ℝ) / log N ∈ Icc (l3 (log (q.2.1 : ℝ) / log N))
         (h3 (log (q.2.1 : ℝ) / log N)) ∧
       log (q.2.2.2 : ℝ) / log N ∈ Icc (l4 (log (q.2.2.1 : ℝ) / log N))
         (h4 (log (q.2.2.1 : ℝ) / log N))))) a b l2 h2 l3 h3 l4 h4 N \ ((fun (a b : ℝ) (l2 h2 l3 h3 l4 h4 : ℝ → ℝ) (N : ℕ) =>
  ((Finset.range N ×ˢ Finset.range N ×ˢ Finset.range N ×ˢ Finset.range N).filter fun q =>
     q.1.Prime ∧ q.2.1.Prime ∧ q.2.2.1.Prime ∧ q.2.2.2.Prime ∧
       q.1.Coprime N ∧ q.2.1.Coprime N ∧ q.2.2.1.Coprime N ∧ q.2.2.2.Coprime N ∧
       log (q.1 : ℝ) / log N ∈ Ioo a b ∧
       log (q.2.1 : ℝ) / log N ∈ Ioo (l2 (log (q.1 : ℝ) / log N)) (h2 (log (q.1 : ℝ) / log N)) ∧
       log (q.2.2.1 : ℝ) / log N ∈ Ioo (l3 (log (q.2.1 : ℝ) / log N))
         (h3 (log (q.2.1 : ℝ) / log N)) ∧
       log (q.2.2.2 : ℝ) / log N ∈ Ioo (l4 (log (q.2.2.1 : ℝ) / log N))
         (h4 (log (q.2.2.1 : ℝ) / log N))))) a b l2 h2 l3 h3 l4 h4 N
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
private theorem qc_boundary4 {a b : ℝ} {l2 h2 l3 h3 l4 h4 : ℝ → ℝ}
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
    Tendsto (fun N : ℕ => ∑ q ∈ ((fun (a b : ℝ) (l2 h2 l3 h3 l4 h4 : ℝ → ℝ) (N : ℕ) =>
  ((Finset.range (N + 1) ×ˢ Finset.range (N + 1) ×ˢ Finset.range (N + 1) ×ˢ
       Finset.range (N + 1)).filter fun q =>
     q.1.Prime ∧ q.2.1.Prime ∧ q.2.2.1.Prime ∧ q.2.2.2.Prime ∧
       log (q.1 : ℝ) / log N ∈ Icc a b ∧
       log (q.2.1 : ℝ) / log N ∈ Icc (l2 (log (q.1 : ℝ) / log N)) (h2 (log (q.1 : ℝ) / log N)) ∧
       log (q.2.2.1 : ℝ) / log N ∈ Icc (l3 (log (q.2.1 : ℝ) / log N))
         (h3 (log (q.2.1 : ℝ) / log N)) ∧
       log (q.2.2.2 : ℝ) / log N ∈ Icc (l4 (log (q.2.2.1 : ℝ) / log N))
         (h4 (log (q.2.2.1 : ℝ) / log N))))) a b l2 h2 l3 h3 l4 h4 N \ ((fun (a b : ℝ) (l2 h2 l3 h3 l4 h4 : ℝ → ℝ) (N : ℕ) =>
  ((Finset.range N ×ˢ Finset.range N ×ˢ Finset.range N ×ˢ Finset.range N).filter fun q =>
     q.1.Prime ∧ q.2.1.Prime ∧ q.2.2.1.Prime ∧ q.2.2.2.Prime ∧
       q.1.Coprime N ∧ q.2.1.Coprime N ∧ q.2.2.1.Coprime N ∧ q.2.2.2.Coprime N ∧
       log (q.1 : ℝ) / log N ∈ Ioo a b ∧
       log (q.2.1 : ℝ) / log N ∈ Ioo (l2 (log (q.1 : ℝ) / log N)) (h2 (log (q.1 : ℝ) / log N)) ∧
       log (q.2.2.1 : ℝ) / log N ∈ Ioo (l3 (log (q.2.1 : ℝ) / log N))
         (h3 (log (q.2.1 : ℝ) / log N)) ∧
       log (q.2.2.2 : ℝ) / log N ∈ Ioo (l4 (log (q.2.2.1 : ℝ) / log N))
         (h4 (log (q.2.2.1 : ℝ) / log N))))) a b l2 h2 l3 h3 l4 h4 N,
      |g (log (q.1 : ℝ) / log N, log (q.2.1 : ℝ) / log N, log (q.2.2.1 : ℝ) / log N,
        log (q.2.2.2 : ℝ) / log N) / quadProduct q|) atTop (𝓝 0) := by
  -- `g` is bounded on the compact region
  have hKc := qd_compact_region hl2 hh2 hl3 hh3 hl4 hh4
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
    qd_minima ha hab hl2 hh2 hl3 hh3 hl4 hh4 hr2 hr3 hr4
  set c : ℝ := min (min a m2) (min m3 m4) with hcdef
  have hc0 : 0 < c := lt_min (lt_min ha hm2) (lt_min hm3 hm4)
  have hca : c ≤ a := (min_le_left _ _).trans (min_le_left _ _)
  have hcm2 : c ≤ m2 := (min_le_left _ _).trans (min_le_right _ _)
  have hcm3 : c ≤ m3 := (min_le_right _ _).trans (min_le_left _ _)
  have hcm4 : c ≤ m4 := (min_le_right _ _).trans (min_le_right _ _)
  have hNc0 : (0 : ℝ) < 1 / log 2 + 2 := by positivity
  -- squeeze between the explicit bound and its decay
  refine squeeze_zero' (Eventually.of_forall fun N => Finset.sum_nonneg fun x _ => abs_nonneg _)
    ?_ (qd_decay_tendsto hc0 (32 * ‖g x0‖ * (1 / log 2 + 2)))
  filter_upwards [eventually_ge_atTop 3] with N hN
  have hNr : (3 : ℝ) ≤ N := by exact_mod_cast hN
  have hN0 : (0 : ℝ) < N := by linarith
  refine (qd_boundary_step (M := ‖g x0‖) (m2 := m2) (m3 := m3) (m4 := m4) (c := c)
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
    rw [hxdef]; exact qd_card_primeFactors_le N (by omega)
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

/-- Statement identical to `qt_prime_region_riemann4` of `Decomp349cQuadTendsto`, Wu 2004
page 39 equation 10.5 and page 41 equation 10.12, proved from the proved
`prc_mertens_interval` and the LEAFs `qc_closed_riemann4` and `qc_boundary4`. -/
private theorem qt_prime_region_riemann4_of_leaves {a b : ℝ} {l2 h2 l3 h3 l4 h4 : ℝ → ℝ}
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
    (S : ℕ → Finset (ℕ × ℕ × ℕ × ℕ))
    (hclosed : ∀ᶠ N : ℕ in atTop, ∀ q ∈ S N, q.1.Prime ∧ q.2.1.Prime ∧ q.2.2.1.Prime ∧
      q.2.2.2.Prime ∧
      log (q.1 : ℝ) / log N ∈ Icc a b ∧
      log (q.2.1 : ℝ) / log N ∈ Icc (l2 (log (q.1 : ℝ) / log N)) (h2 (log (q.1 : ℝ) / log N)) ∧
      log (q.2.2.1 : ℝ) / log N ∈
        Icc (l3 (log (q.2.1 : ℝ) / log N)) (h3 (log (q.2.1 : ℝ) / log N)) ∧
      log (q.2.2.2 : ℝ) / log N ∈
        Icc (l4 (log (q.2.2.1 : ℝ) / log N)) (h4 (log (q.2.2.1 : ℝ) / log N)))
    (hopen : ∀ᶠ N : ℕ in atTop, ∀ q : ℕ × ℕ × ℕ × ℕ, q.1.Prime → q.2.1.Prime →
      q.2.2.1.Prime → q.2.2.2.Prime → q.1 < N → q.2.1 < N → q.2.2.1 < N → q.2.2.2 < N →
      q.1.Coprime N → q.2.1.Coprime N → q.2.2.1.Coprime N → q.2.2.2.Coprime N →
      log (q.1 : ℝ) / log N ∈ Ioo a b →
      log (q.2.1 : ℝ) / log N ∈ Ioo (l2 (log (q.1 : ℝ) / log N)) (h2 (log (q.1 : ℝ) / log N)) →
      log (q.2.2.1 : ℝ) / log N ∈
        Ioo (l3 (log (q.2.1 : ℝ) / log N)) (h3 (log (q.2.1 : ℝ) / log N)) →
      log (q.2.2.2 : ℝ) / log N ∈
        Ioo (l4 (log (q.2.2.1 : ℝ) / log N)) (h4 (log (q.2.2.1 : ℝ) / log N)) →
      q ∈ S N) :
    Tendsto (fun N : ℕ => ∑ q ∈ S N,
      g (log (q.1 : ℝ) / log N, log (q.2.1 : ℝ) / log N, log (q.2.2.1 : ℝ) / log N,
        log (q.2.2.2 : ℝ) / log N) / quadProduct q) atTop
      (𝓝 (∫ t1 in a..b, (∫ t2 in l2 t1..h2 t1, (∫ t3 in l3 t2..h3 t2,
        (∫ t4 in l4 t3..h4 t3, g (t1, t2, t3, t4) / t4) / t3) / t2) / t1)) := by
  have hM : ∀ a' b' : ℝ, 0 < a' → a' ≤ b' → b' ≤ 1 →
      Tendsto (fun N : ℕ => prcMertens a' b' N) atTop (𝓝 (log b' - log a')) :=
    fun _ _ h1 h2 h3 => prc_mertens_interval h1 h2 h3
  refine prc_sandwich (((fun (a b : ℝ) (l2 h2 l3 h3 l4 h4 : ℝ → ℝ) (N : ℕ) =>
  ((Finset.range (N + 1) ×ˢ Finset.range (N + 1) ×ˢ Finset.range (N + 1) ×ˢ
       Finset.range (N + 1)).filter fun q =>
     q.1.Prime ∧ q.2.1.Prime ∧ q.2.2.1.Prime ∧ q.2.2.2.Prime ∧
       log (q.1 : ℝ) / log N ∈ Icc a b ∧
       log (q.2.1 : ℝ) / log N ∈ Icc (l2 (log (q.1 : ℝ) / log N)) (h2 (log (q.1 : ℝ) / log N)) ∧
       log (q.2.2.1 : ℝ) / log N ∈ Icc (l3 (log (q.2.1 : ℝ) / log N))
         (h3 (log (q.2.1 : ℝ) / log N)) ∧
       log (q.2.2.2 : ℝ) / log N ∈ Icc (l4 (log (q.2.2.1 : ℝ) / log N))
         (h4 (log (q.2.2.1 : ℝ) / log N))))) a b l2 h2 l3 h3 l4 h4) (((fun (a b : ℝ) (l2 h2 l3 h3 l4 h4 : ℝ → ℝ) (N : ℕ) =>
  ((Finset.range N ×ˢ Finset.range N ×ˢ Finset.range N ×ˢ Finset.range N).filter fun q =>
     q.1.Prime ∧ q.2.1.Prime ∧ q.2.2.1.Prime ∧ q.2.2.2.Prime ∧
       q.1.Coprime N ∧ q.2.1.Coprime N ∧ q.2.2.1.Coprime N ∧ q.2.2.2.Coprime N ∧
       log (q.1 : ℝ) / log N ∈ Ioo a b ∧
       log (q.2.1 : ℝ) / log N ∈ Ioo (l2 (log (q.1 : ℝ) / log N)) (h2 (log (q.1 : ℝ) / log N)) ∧
       log (q.2.2.1 : ℝ) / log N ∈ Ioo (l3 (log (q.2.1 : ℝ) / log N))
         (h3 (log (q.2.1 : ℝ) / log N)) ∧
       log (q.2.2.2 : ℝ) / log N ∈ Ioo (l4 (log (q.2.2.1 : ℝ) / log N))
         (h4 (log (q.2.2.1 : ℝ) / log N))))) a b l2 h2 l3 h3 l4 h4) S
    (fun N q => g (log (q.1 : ℝ) / log N, log (q.2.1 : ℝ) / log N, log (q.2.2.1 : ℝ) / log N,
        log (q.2.2.2 : ℝ) / log N) / quadProduct q) ?_ ?_
    (qc_closed_riemann4 ha hab hb1 hl2 hh2 hl3 hh3 hl4 hh4 hr2 hr3 hr4 hg hM)
    (qc_boundary4 ha hab hb1 hl2 hh2 hl3 hh3 hl4 hh4 hr2 hr3 hr4 hg hM)
  · filter_upwards [hclosed, eventually_ge_atTop 2] with N hN hN2 q hq
    obtain ⟨p1, p2, p3, p4, t1, t2, t3, t4⟩ := hN q hq
    have e2 := (hr2 _ t1).2.2
    have e3 := (hr3 _ t1 _ t2).2.2
    have e4 := (hr4 _ t1 _ t2 _ t3).2.2
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range]
    exact ⟨⟨prc_lt_succ_of_le_one hN2 p1.pos (t1.2.trans hb1),
      prc_lt_succ_of_le_one hN2 p2.pos (t2.2.trans e2),
      prc_lt_succ_of_le_one hN2 p3.pos (t3.2.trans e3),
      prc_lt_succ_of_le_one hN2 p4.pos (t4.2.trans e4)⟩,
      p1, p2, p3, p4, t1, t2, t3, t4⟩
  · filter_upwards [hopen] with N hN q hq
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hq
    obtain ⟨⟨n1, n2, n3, n4⟩, p1, p2, p3, p4, c1, c2, c3, c4, t1, t2, t3, t4⟩ := hq
    exact hN q p1 p2 p3 p4 n1 n2 n3 n4 c1 c2 c3 c4 t1 t2 t3 t4

/-! ## Coordinate translations, N at least 2 -/

private theorem qt_rpow_le_iff {N p : ℕ} (hN : 2 ≤ N) (hp : 0 < p) (σ : ℝ) :
    (N : ℝ) ^ σ ≤ p ↔ σ ≤ log (p : ℝ) / log N := by
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hL : 0 < log (N : ℝ) := log_pos (by exact_mod_cast (by omega : 1 < N))
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp
  rw [le_div_iff₀ hL, rpow_def_of_pos hN0, ← le_log_iff_exp_le hp0, mul_comm]

private theorem qt_lt_rpow_iff {N p : ℕ} (hN : 2 ≤ N) (hp : 0 < p) (σ : ℝ) :
    (p : ℝ) < (N : ℝ) ^ σ ↔ log (p : ℝ) / log N < σ := by
  rw [← not_le, qt_rpow_le_iff hN hp σ, not_le]

private theorem qt_le_rpow_iff {N p : ℕ} (hN : 2 ≤ N) (hp : 0 < p) (σ : ℝ) :
    (p : ℝ) ≤ (N : ℝ) ^ σ ↔ log (p : ℝ) / log N ≤ σ := by
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hL : 0 < log (N : ℝ) := log_pos (by exact_mod_cast (by omega : 1 < N))
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp
  rw [div_le_iff₀ hL, rpow_def_of_pos hN0, ← log_le_iff_le_exp hp0, mul_comm]

private theorem qt_lt_iff {N p q : ℕ} (hN : 2 ≤ N) (hp : 0 < p) (hq : 0 < q) :
    p < q ↔ log (p : ℝ) / log N < log (q : ℝ) / log N := by
  have hL : 0 < log (N : ℝ) := log_pos (by exact_mod_cast (by omega : 1 < N))
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp
  have hq0 : (0 : ℝ) < q := by exact_mod_cast hq
  rw [div_lt_div_iff_of_pos_right hL, log_lt_log_iff hp0 hq0, Nat.cast_lt]

private theorem qt_lt_rpow_div_iff {N r s : ℕ} (hN : 2 ≤ N) (hr : 0 < r) (hs : 0 < s) (σ : ℝ) :
    (s : ℝ) < (N : ℝ) ^ σ / r ↔ log (s : ℝ) / log N < σ - log (r : ℝ) / log N := by
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hL : 0 < log (N : ℝ) := log_pos (by exact_mod_cast (by omega : 1 < N))
  have hr0 : (0 : ℝ) < r := by exact_mod_cast hr
  have hs0 : (0 : ℝ) < s := by exact_mod_cast hs
  rw [lt_div_iff₀ hr0, ← log_lt_log_iff (by positivity) (by positivity),
    log_mul hs0.ne' hr0.ne', log_rpow hN0, lt_sub_iff_add_lt, ← add_div,
    div_lt_iff₀ hL]

/-- Membership in the F13 domain `refinedQuads N 10` in the coordinates t_i. -/
private theorem qt_mem10 {N : ℕ} (hN : 2 ≤ N) (q : ℕ × ℕ × ℕ × ℕ) :
    q ∈ refinedQuads N 10 ↔ (q.1 < N ∧ q.2.1 < N ∧ q.2.2.1 < N ∧ q.2.2.2 < N) ∧
      (q.1.Prime ∧ q.2.1.Prime ∧ q.2.2.1.Prime ∧ q.2.2.2.Prime) ∧
      (q.1.Coprime N ∧ q.2.1.Coprime N ∧ q.2.2.1.Coprime N ∧ q.2.2.2.Coprime N) ∧
      kappa1 ≤ log (q.1 : ℝ) / log N ∧
      log (q.1 : ℝ) / log N < log (q.2.1 : ℝ) / log N ∧
      log (q.2.1 : ℝ) / log N < log (q.2.2.1 : ℝ) / log N ∧
      log (q.2.2.1 : ℝ) / log N < log (q.2.2.2 : ℝ) / log N ∧
      log (q.2.2.2 : ℝ) / log N < kappa2 := by
  unfold refinedQuads Wu08Sum.P4
  simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range, ite_true]
  constructor
  · rintro ⟨⟨h1, h2, h3, h4⟩, p1, p2, p3, p4, c1, c2, c3, c4, a1, a2, a3, a4, a5⟩
    exact ⟨⟨h1, h2, h3, h4⟩, ⟨p1, p2, p3, p4⟩, ⟨c1, c2, c3, c4⟩,
      (qt_rpow_le_iff hN p1.pos _).1 a1, (qt_lt_iff hN p1.pos p2.pos).1 a2,
      (qt_lt_iff hN p2.pos p3.pos).1 a3, (qt_lt_iff hN p3.pos p4.pos).1 a4,
      (qt_lt_rpow_iff hN p4.pos _).1 a5⟩
  · rintro ⟨⟨h1, h2, h3, h4⟩, ⟨p1, p2, p3, p4⟩, ⟨c1, c2, c3, c4⟩, a1, a2, a3, a4, a5⟩
    exact ⟨⟨h1, h2, h3, h4⟩, p1, p2, p3, p4, c1, c2, c3, c4,
      (qt_rpow_le_iff hN p1.pos _).2 a1, (qt_lt_iff hN p1.pos p2.pos).2 a2,
      (qt_lt_iff hN p2.pos p3.pos).2 a3, (qt_lt_iff hN p3.pos p4.pos).2 a4,
      (qt_lt_rpow_iff hN p4.pos _).2 a5⟩

/-- Membership in the F14 domain `refinedQuads N 11` in the coordinates t_i. -/
private theorem qt_mem11 {N : ℕ} (hN : 2 ≤ N) (q : ℕ × ℕ × ℕ × ℕ) :
    q ∈ refinedQuads N 11 ↔ (q.1 < N ∧ q.2.1 < N ∧ q.2.2.1 < N ∧ q.2.2.2 < N) ∧
      (q.1.Prime ∧ q.2.1.Prime ∧ q.2.2.1.Prime ∧ q.2.2.2.Prime) ∧
      (q.1.Coprime N ∧ q.2.1.Coprime N ∧ q.2.2.1.Coprime N ∧ q.2.2.2.Coprime N) ∧
      kappa1 ≤ log (q.1 : ℝ) / log N ∧
      log (q.1 : ℝ) / log N < log (q.2.1 : ℝ) / log N ∧
      log (q.2.1 : ℝ) / log N < log (q.2.2.1 : ℝ) / log N ∧
      log (q.2.2.1 : ℝ) / log N < kappa2 ∧
      kappa2 ≤ log (q.2.2.2 : ℝ) / log N ∧
      log (q.2.2.2 : ℝ) / log N < 1 / 2 - 2 * kappa1 - log (q.2.2.1 : ℝ) / log N := by
  unfold refinedQuads Wu08Sum.P4
  simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range,
    show (11 : Fin 12) ≠ 10 by decide, if_false]
  constructor
  · rintro ⟨⟨h1, h2, h3, h4⟩, p1, p2, p3, p4, c1, c2, c3, c4, a1, a2, a3, a4, a5, a6⟩
    exact ⟨⟨h1, h2, h3, h4⟩, ⟨p1, p2, p3, p4⟩, ⟨c1, c2, c3, c4⟩,
      (qt_rpow_le_iff hN p1.pos _).1 a1, (qt_lt_iff hN p1.pos p2.pos).1 a2,
      (qt_lt_iff hN p2.pos p3.pos).1 a3, (qt_lt_rpow_iff hN p3.pos _).1 a4,
      (qt_rpow_le_iff hN p4.pos _).1 a5, (qt_lt_rpow_div_iff hN p3.pos p4.pos _).1 a6⟩
  · rintro ⟨⟨h1, h2, h3, h4⟩, ⟨p1, p2, p3, p4⟩, ⟨c1, c2, c3, c4⟩, a1, a2, a3, a4, a5, a6⟩
    exact ⟨⟨h1, h2, h3, h4⟩, p1, p2, p3, p4, c1, c2, c3, c4,
      (qt_rpow_le_iff hN p1.pos _).2 a1, (qt_lt_iff hN p1.pos p2.pos).2 a2,
      (qt_lt_iff hN p2.pos p3.pos).2 a3, (qt_lt_rpow_iff hN p3.pos _).2 a4,
      (qt_rpow_le_iff hN p4.pos _).2 a5, (qt_lt_rpow_div_iff hN p3.pos p4.pos _).2 a6⟩

/-- The summand identity: with t_i equal log p_i over log N, log N times
w times omega of log of N over the product, over log p2, divided by the product
times log p2, equals w over t2 times omega of 1 minus the t_i over t2, divided by
the product. -/
private theorem qt_summand {N : ℕ} (hN : 2 ≤ N) (q : ℕ × ℕ × ℕ × ℕ) (h1 : 0 < q.1)
    (h2 : 1 < q.2.1) (h3 : 0 < q.2.2.1) (h4 : 0 < q.2.2.2) (w : ℝ) (ω : ℝ → ℝ) :
    log N * (w * ω (log ((N : ℝ) / quadProduct q) / log q.2.1) /
      (quadProduct q * log q.2.1)) =
    w / (log (q.2.1 : ℝ) / log N) *
      ω ((1 - log (q.1 : ℝ) / log N - log (q.2.1 : ℝ) / log N -
        log (q.2.2.1 : ℝ) / log N - log (q.2.2.2 : ℝ) / log N) /
        (log (q.2.1 : ℝ) / log N)) / quadProduct q := by
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hL : 0 < log (N : ℝ) := log_pos (by exact_mod_cast (by omega : 1 < N))
  have p1 : (0 : ℝ) < q.1 := by exact_mod_cast h1
  have p2 : (0 : ℝ) < q.2.1 := by exact_mod_cast (by omega : 0 < q.2.1)
  have p3 : (0 : ℝ) < q.2.2.1 := by exact_mod_cast h3
  have p4 : (0 : ℝ) < q.2.2.2 := by exact_mod_cast h4
  have hl2 : 0 < log (q.2.1 : ℝ) := log_pos (by exact_mod_cast h2)
  have harg : log ((N : ℝ) / quadProduct q) / log q.2.1 =
      (1 - log (q.1 : ℝ) / log N - log (q.2.1 : ℝ) / log N -
        log (q.2.2.1 : ℝ) / log N - log (q.2.2.2 : ℝ) / log N) /
        (log (q.2.1 : ℝ) / log N) := by
    unfold quadProduct
    rw [log_div hN0.ne' (by positivity), log_mul (by positivity) p4.ne',
      log_mul (by positivity) p3.ne', log_mul p1.ne' p2.ne']
    field_simp
    ring
  rw [harg]
  field_simp

/-! ## Algebra of the iterated integrals -/

/-- The LEAF's iterated integral with the weight c of t1 over t2 times the Buchstab
factor is c times t1 over the weight, times Wu's `fourfold` integrand form. -/
private theorem qt_integral_eq (ω : ℝ → ℝ) (c : ℝ → ℝ) (a b : ℝ) (l2 h2 l3 h3 l4 h4 : ℝ → ℝ) :
    (∫ t1 in a..b, (∫ t2 in l2 t1..h2 t1, (∫ t3 in l3 t2..h3 t2,
        (∫ t4 in l4 t3..h4 t3, c t1 / t2 * ω ((1 - t1 - t2 - t3 - t4) / t2) / t4) / t3) /
          t2) / t1) =
    ∫ t1 in a..b, c t1 * ((∫ t2 in l2 t1..h2 t1, (∫ t3 in l3 t2..h3 t2,
        (∫ t4 in l4 t3..h4 t3, ω ((1 - t1 - t2 - t3 - t4) / t2) / t4) / t3) /
          t2 ^ 2) / t1) := by
  refine intervalIntegral.integral_congr (fun t1 _ => ?_)
  try simp only
  have e2 : (∫ t2 in l2 t1..h2 t1, (∫ t3 in l3 t2..h3 t2,
        (∫ t4 in l4 t3..h4 t3, c t1 / t2 * ω ((1 - t1 - t2 - t3 - t4) / t2) / t4) / t3) /
          t2) = c t1 * ∫ t2 in l2 t1..h2 t1, (∫ t3 in l3 t2..h3 t2,
        (∫ t4 in l4 t3..h4 t3, ω ((1 - t1 - t2 - t3 - t4) / t2) / t4) / t3) / t2 ^ 2 := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr (fun t2 _ => ?_)
    try simp only
    have e3 : (∫ t3 in l3 t2..h3 t2,
        (∫ t4 in l4 t3..h4 t3, c t1 / t2 * ω ((1 - t1 - t2 - t3 - t4) / t2) / t4) / t3) =
        c t1 / t2 * ∫ t3 in l3 t2..h3 t2,
          (∫ t4 in l4 t3..h4 t3, ω ((1 - t1 - t2 - t3 - t4) / t2) / t4) / t3 := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr (fun t3 _ => ?_)
      try simp only
      have e4 : (∫ t4 in l4 t3..h4 t3, c t1 / t2 * ω ((1 - t1 - t2 - t3 - t4) / t2) / t4) =
          c t1 / t2 * ∫ t4 in l4 t3..h4 t3, ω ((1 - t1 - t2 - t3 - t4) / t2) / t4 := by
        rw [← intervalIntegral.integral_const_mul]
        refine intervalIntegral.integral_congr (fun t4 _ => ?_)
        try simp only
        ring
      rw [e4]
      ring
    rw [e3]
    ring
  rw [e2]
  ring

/-! ## Continuity of the weights, Wu Lemma 2.10 range -/

private theorem qt_cont13 (ω : ℝ → ℝ) (hω : IsBuchstab ω) (c : ℝ → ℝ) (a b : ℝ) (hc : ContinuousOn c (Icc a b))
    (ha : 0 < a) (hb : b ≤ kappa2) :
    ContinuousOn (fun x : ℝ × ℝ × ℝ × ℝ => c x.1 / x.2.1 *
        ω ((1 - x.1 - x.2.1 - x.2.2.1 - x.2.2.2) / x.2.1))
      {x : ℝ × ℝ × ℝ × ℝ | x.1 ∈ Icc a b ∧
      x.2.1 ∈ Icc (id x.1) ((fun _ => kappa2) x.1) ∧
      x.2.2.1 ∈ Icc (id x.2.1) ((fun _ => kappa2) x.2.1) ∧
      x.2.2.2 ∈ Icc (id x.2.2.1) ((fun _ => kappa2) x.2.2.1)} := by
  have hpos : ∀ x ∈ {x : ℝ × ℝ × ℝ × ℝ | x.1 ∈ Icc a b ∧
      x.2.1 ∈ Icc (id x.1) ((fun _ => kappa2) x.1) ∧
      x.2.2.1 ∈ Icc (id x.2.1) ((fun _ => kappa2) x.2.1) ∧
      x.2.2.2 ∈ Icc (id x.2.2.1) ((fun _ => kappa2) x.2.2.1)}, 0 < x.2.1 := by
    intro x hx
    obtain ⟨⟨a1, _⟩, ⟨a2, _⟩, _⟩ := hx
    simp only [id] at a2
    linarith
  apply ContinuousOn.mul
  · exact ContinuousOn.div (hc.comp (by fun_prop) (fun x hx => hx.1)) (by fun_prop)
      (fun x hx => (hpos x hx).ne')
  · refine hω.1.comp (ContinuousOn.div (by fun_prop) (by fun_prop)
      (fun x hx => (hpos x hx).ne')) ?_
    intro x hx
    have h0 := hpos x hx
    obtain ⟨⟨_, b1⟩, ⟨_, b2⟩, ⟨_, b3⟩, ⟨_, b4⟩⟩ := hx
    have := fourfold13_argument x.1 x.2.1 x.2.2.1 x.2.2.2 h0 (by linarith) b2 b3 b4
    rw [Set.mem_Ici]
    linarith

private theorem qt_cont14 (ω : ℝ → ℝ) (hω : IsBuchstab ω) (c : ℝ → ℝ) (a b : ℝ) (hc : ContinuousOn c (Icc a b))
    (ha : 0 < a) (hb : b ≤ kappa2) :
    ContinuousOn (fun x : ℝ × ℝ × ℝ × ℝ => c x.1 / x.2.1 *
        ω ((1 - x.1 - x.2.1 - x.2.2.1 - x.2.2.2) / x.2.1))
      {x : ℝ × ℝ × ℝ × ℝ | x.1 ∈ Icc a b ∧
      x.2.1 ∈ Icc (id x.1) ((fun _ => kappa2) x.1) ∧
      x.2.2.1 ∈ Icc (id x.2.1) ((fun _ => kappa2) x.2.1) ∧
      x.2.2.2 ∈ Icc ((fun _ => kappa2) x.2.2.1) ((fun t => 1 / 2 - 2 * kappa1 - t) x.2.2.1)} := by
  have hpos : ∀ x ∈ {x : ℝ × ℝ × ℝ × ℝ | x.1 ∈ Icc a b ∧
      x.2.1 ∈ Icc (id x.1) ((fun _ => kappa2) x.1) ∧
      x.2.2.1 ∈ Icc (id x.2.1) ((fun _ => kappa2) x.2.1) ∧
      x.2.2.2 ∈ Icc ((fun _ => kappa2) x.2.2.1) ((fun t => 1 / 2 - 2 * kappa1 - t) x.2.2.1)},
      0 < x.2.1 := by
    intro x hx
    obtain ⟨⟨a1, _⟩, ⟨a2, _⟩, _⟩ := hx
    simp only [id] at a2
    linarith
  apply ContinuousOn.mul
  · exact ContinuousOn.div (hc.comp (by fun_prop) (fun x hx => hx.1)) (by fun_prop)
      (fun x hx => (hpos x hx).ne')
  · refine hω.1.comp (ContinuousOn.div (by fun_prop) (by fun_prop)
      (fun x hx => (hpos x hx).ne')) ?_
    intro x hx
    have h0 := hpos x hx
    obtain ⟨⟨_, b1⟩, ⟨_, b2⟩, _, ⟨_, b4⟩⟩ := hx
    have := fourfold14_argument x.1 x.2.1 x.2.2.1 x.2.2.2 h0 (by linarith) b2 b4
    rw [Set.mem_Ici]
    linarith


/-- Statement identical to `quad13_low_tendsto`, Wu 2004 page 41 equation 10.12, proved from the
LEAF `qt_prime_region_riemann4_of_leaves`. -/
private theorem quad13_low_tendsto_proved (ω : ℝ → ℝ) (hω : IsBuchstab ω) :
    Tendsto (fun N : ℕ => log N *
      ∑ q ∈ (refinedQuads N 10).filter (fun q => (q.1 : ℝ) ≤ (N : ℝ) ^ (1 / 10 : ℝ)),
        refinedWeight N q.1 * ω (log ((N : ℝ) / quadProduct q) / log q.2.1) /
          (quadProduct q * log q.2.1))
      atTop (𝓝 (36 / 5 * fourfold ω (fun _ => kappa2) kappa1 (1 / 10) id
        (fun t => t * (1 - t)))) := by
  have hk : (0 : ℝ) < kappa1 := by norm_num [kappa1]
  have hk10 : kappa1 < (1 / 10 : ℝ) := by norm_num [kappa1]
  have h10k : (1 / 10 : ℝ) < kappa2 := by norm_num [kappa2]
  have hk21 : kappa2 < 1 / 2 - 2 * kappa1 - kappa2 := by norm_num [kappa1, kappa2]
  have hk2 : kappa2 ≤ 1 := by norm_num [kappa2]
  have hk3 : 2 * kappa1 ≤ 1 / 2 := by norm_num [kappa1]
  let c : ℝ → ℝ := fun t => 36 / 5 / (1 - t)
  have hc : ContinuousOn c (Icc kappa1 (1 / 10)) := by
    exact continuousOn_const.div (continuousOn_const.sub continuousOn_id)
      (fun t ht => (by linarith [ht.2] : (0 : ℝ) < 1 - t).ne')
  let g : ℝ × ℝ × ℝ × ℝ → ℝ := fun x => c x.1 / x.2.1 *
    ω ((1 - x.1 - x.2.1 - x.2.2.1 - x.2.2.2) / x.2.1)
  have hg := qt_cont13 ω hω c kappa1 (1 / 10) hc (by linarith) (by linarith)
  have hR := qt_prime_region_riemann4_of_leaves (a := kappa1) (b := (1 / 10)) (l2 := id)
    (h2 := fun _ => kappa2) (l3 := id) (h3 := fun _ => kappa2) (l4 := id)
    (h4 := fun _ => kappa2) (g := g) (by linarith) (by linarith) (by linarith)
    continuous_id continuous_const continuous_id continuous_const (by fun_prop) (by fun_prop)
    (fun t ht => ⟨by simp only [id]; linarith [ht.1], by simp only [id]; linarith [ht.2], hk2⟩)
    (fun t ht u hu => ⟨by simp only [id] at hu ⊢; linarith [ht.1, hu.1],
      by simp only [id]; linarith [hu.2], hk2⟩)
    (fun t ht u hu v hv => by
      simp only [id] at ht hu hv ⊢
      obtain ⟨ht1, ht2⟩ := ht
      obtain ⟨hu1, hu2⟩ := hu
      obtain ⟨hv1, hv2⟩ := hv
      refine ⟨?_, ?_, ?_⟩ <;> linarith)
    hg
    (fun N => (refinedQuads N 10).filter (fun q => (q.1 : ℝ) ≤ (N : ℝ) ^ (1 / 10 : ℝ)))
    (by
      filter_upwards [eventually_ge_atTop 2] with N hN q hq
      rw [Finset.mem_filter, qt_mem10 hN] at hq
      obtain ⟨⟨_, ⟨p1, p2, p3, p4⟩, _, a1, a2, a3, a4, a5⟩, h10⟩ := hq
      exact ⟨p1, p2, p3, p4, ⟨a1, (qt_le_rpow_iff hN p1.pos _).1 h10⟩, ⟨a2.le, by linarith⟩, ⟨a3.le, by linarith⟩, ⟨a4.le, a5.le⟩⟩)
    (by
      filter_upwards [eventually_ge_atTop 2] with N hN q hp1 hp2 hp3 hp4 h1 h2 h3 h4 c1 c2 c3 c4
        ht1 ht2 ht3 ht4
      simp only [id] at ht2 ht3 ht4
      rw [Finset.mem_filter, qt_mem10 hN]
      exact ⟨⟨⟨h1, h2, h3, h4⟩, ⟨hp1, hp2, hp3, hp4⟩, ⟨c1, c2, c3, c4⟩, ht1.1.le, ht2.1,
        ht3.1, ht4.1, ht4.2⟩, (qt_le_rpow_iff hN hp1.pos _).2 ht1.2.le⟩)
  have hlim := qt_integral_eq ω c kappa1 (1 / 10) id (fun _ => kappa2) id (fun _ => kappa2)
    (id) (fun _ => kappa2)
  refine Tendsto.congr' (f₁ := fun N => ∑ q ∈ (refinedQuads N 10).filter (fun q => (q.1 : ℝ) ≤ (N : ℝ) ^ (1 / 10 : ℝ)),
      g (log (q.1 : ℝ) / log N, log (q.2.1 : ℝ) / log N, log (q.2.2.1 : ℝ) / log N,
        log (q.2.2.2 : ℝ) / log N) / quadProduct q) ?_ ?_
  · filter_upwards [eventually_ge_atTop 2] with N hN
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro q hq
    have hq2 := hq
    rw [Finset.mem_filter, qt_mem10 hN] at hq2
    obtain ⟨⟨_, ⟨p1, p2, p3, p4⟩, _⟩, h10⟩ := hq2
    unfold refinedWeight
    rw [if_pos h10, qt_summand hN q p1.pos p2.one_lt p3.pos p4.pos]
  · convert hR using 2
    refine (hlim.trans ?_).symm
    unfold fourfold
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr (fun t1 _ => ?_)
    simp only [id, c, div_eq_mul_inv, mul_inv] <;> ring

/-- Statement identical to `quad13_high_tendsto`, Wu 2004 page 41 equation 10.12, proved from the
LEAF `qt_prime_region_riemann4_of_leaves`. -/
private theorem quad13_high_tendsto_proved (ω : ℝ → ℝ) (hω : IsBuchstab ω) :
    Tendsto (fun N : ℕ => log N *
      ∑ q ∈ (refinedQuads N 10).filter (fun q => ¬ (q.1 : ℝ) ≤ (N : ℝ) ^ (1 / 10 : ℝ)),
        refinedWeight N q.1 * ω (log ((N : ℝ) / quadProduct q) / log q.2.1) /
          (quadProduct q * log q.2.1))
      atTop (𝓝 (8 * fourfold ω (fun _ => kappa2) (1 / 10) kappa2 id
        id)) := by
  have hk : (0 : ℝ) < kappa1 := by norm_num [kappa1]
  have hk10 : kappa1 < (1 / 10 : ℝ) := by norm_num [kappa1]
  have h10k : (1 / 10 : ℝ) < kappa2 := by norm_num [kappa2]
  have hk21 : kappa2 < 1 / 2 - 2 * kappa1 - kappa2 := by norm_num [kappa1, kappa2]
  have hk2 : kappa2 ≤ 1 := by norm_num [kappa2]
  have hk3 : 2 * kappa1 ≤ 1 / 2 := by norm_num [kappa1]
  let c : ℝ → ℝ := fun _ => 8
  have hc : ContinuousOn c (Icc (1 / 10) kappa2) := by exact continuousOn_const
  let g : ℝ × ℝ × ℝ × ℝ → ℝ := fun x => c x.1 / x.2.1 *
    ω ((1 - x.1 - x.2.1 - x.2.2.1 - x.2.2.2) / x.2.1)
  have hg := qt_cont13 ω hω c (1 / 10) kappa2 hc (by linarith) (by linarith)
  have hR := qt_prime_region_riemann4_of_leaves (a := (1 / 10)) (b := kappa2) (l2 := id)
    (h2 := fun _ => kappa2) (l3 := id) (h3 := fun _ => kappa2) (l4 := id)
    (h4 := fun _ => kappa2) (g := g) (by linarith) (by linarith) (by linarith)
    continuous_id continuous_const continuous_id continuous_const (by fun_prop) (by fun_prop)
    (fun t ht => ⟨by simp only [id]; linarith [ht.1], by simp only [id]; linarith [ht.2], hk2⟩)
    (fun t ht u hu => ⟨by simp only [id] at hu ⊢; linarith [ht.1, hu.1],
      by simp only [id]; linarith [hu.2], hk2⟩)
    (fun t ht u hu v hv => by
      simp only [id] at ht hu hv ⊢
      obtain ⟨ht1, ht2⟩ := ht
      obtain ⟨hu1, hu2⟩ := hu
      obtain ⟨hv1, hv2⟩ := hv
      refine ⟨?_, ?_, ?_⟩ <;> linarith)
    hg
    (fun N => (refinedQuads N 10).filter (fun q => ¬ (q.1 : ℝ) ≤ (N : ℝ) ^ (1 / 10 : ℝ)))
    (by
      filter_upwards [eventually_ge_atTop 2] with N hN q hq
      rw [Finset.mem_filter, qt_mem10 hN] at hq
      obtain ⟨⟨_, ⟨p1, p2, p3, p4⟩, _, a1, a2, a3, a4, a5⟩, h10⟩ := hq
      rw [qt_le_rpow_iff hN p1.pos, not_le] at h10
      exact ⟨p1, p2, p3, p4, ⟨h10.le, by linarith⟩, ⟨a2.le, by linarith⟩, ⟨a3.le, by linarith⟩, ⟨a4.le, a5.le⟩⟩)
    (by
      filter_upwards [eventually_ge_atTop 2] with N hN q hp1 hp2 hp3 hp4 h1 h2 h3 h4 c1 c2 c3 c4
        ht1 ht2 ht3 ht4
      simp only [id] at ht2 ht3 ht4
      rw [Finset.mem_filter, qt_mem10 hN]
      exact ⟨⟨⟨h1, h2, h3, h4⟩, ⟨hp1, hp2, hp3, hp4⟩, ⟨c1, c2, c3, c4⟩, (by linarith [ht1.1]), ht2.1,
        ht3.1, ht4.1, ht4.2⟩, by rw [qt_le_rpow_iff hN hp1.pos, not_le]; exact ht1.1⟩)
  have hlim := qt_integral_eq ω c (1 / 10) kappa2 id (fun _ => kappa2) id (fun _ => kappa2)
    (id) (fun _ => kappa2)
  refine Tendsto.congr' (f₁ := fun N => ∑ q ∈ (refinedQuads N 10).filter (fun q => ¬ (q.1 : ℝ) ≤ (N : ℝ) ^ (1 / 10 : ℝ)),
      g (log (q.1 : ℝ) / log N, log (q.2.1 : ℝ) / log N, log (q.2.2.1 : ℝ) / log N,
        log (q.2.2.2 : ℝ) / log N) / quadProduct q) ?_ ?_
  · filter_upwards [eventually_ge_atTop 2] with N hN
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro q hq
    have hq2 := hq
    rw [Finset.mem_filter, qt_mem10 hN] at hq2
    obtain ⟨⟨_, ⟨p1, p2, p3, p4⟩, _⟩, h10⟩ := hq2
    unfold refinedWeight
    rw [if_neg h10, qt_summand hN q p1.pos p2.one_lt p3.pos p4.pos]
  · convert hR using 2
    refine (hlim.trans ?_).symm
    unfold fourfold
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr (fun t1 _ => ?_)
    simp only [id, c, div_eq_mul_inv, mul_inv] <;> ring

/-- Statement identical to `quad14_low_tendsto`, Wu 2004 page 41 equation 10.12, proved from the
LEAF `qt_prime_region_riemann4_of_leaves`. -/
private theorem quad14_low_tendsto_proved (ω : ℝ → ℝ) (hω : IsBuchstab ω) :
    Tendsto (fun N : ℕ => log N *
      ∑ q ∈ (refinedQuads N 11).filter (fun q => (q.1 : ℝ) ≤ (N : ℝ) ^ (1 / 10 : ℝ)),
        refinedWeight N q.1 * ω (log ((N : ℝ) / quadProduct q) / log q.2.1) /
          (quadProduct q * log q.2.1))
      atTop (𝓝 (36 / 5 * fourfold ω (fun t => 1 / 2 - 2 * kappa1 - t) kappa1 (1 / 10) (fun _ => kappa2)
        (fun t => t * (1 - t)))) := by
  have hk : (0 : ℝ) < kappa1 := by norm_num [kappa1]
  have hk10 : kappa1 < (1 / 10 : ℝ) := by norm_num [kappa1]
  have h10k : (1 / 10 : ℝ) < kappa2 := by norm_num [kappa2]
  have hk21 : kappa2 < 1 / 2 - 2 * kappa1 - kappa2 := by norm_num [kappa1, kappa2]
  have hk2 : kappa2 ≤ 1 := by norm_num [kappa2]
  have hk3 : 2 * kappa1 ≤ 1 / 2 := by norm_num [kappa1]
  let c : ℝ → ℝ := fun t => 36 / 5 / (1 - t)
  have hc : ContinuousOn c (Icc kappa1 (1 / 10)) := by
    exact continuousOn_const.div (continuousOn_const.sub continuousOn_id)
      (fun t ht => (by linarith [ht.2] : (0 : ℝ) < 1 - t).ne')
  let g : ℝ × ℝ × ℝ × ℝ → ℝ := fun x => c x.1 / x.2.1 *
    ω ((1 - x.1 - x.2.1 - x.2.2.1 - x.2.2.2) / x.2.1)
  have hg := qt_cont14 ω hω c kappa1 (1 / 10) hc (by linarith) (by linarith)
  have hR := qt_prime_region_riemann4_of_leaves (a := kappa1) (b := (1 / 10)) (l2 := id)
    (h2 := fun _ => kappa2) (l3 := id) (h3 := fun _ => kappa2) (l4 := fun _ => kappa2)
    (h4 := fun t => 1 / 2 - 2 * kappa1 - t) (g := g) (by linarith) (by linarith) (by linarith)
    continuous_id continuous_const continuous_id continuous_const (by fun_prop) (by fun_prop)
    (fun t ht => ⟨by simp only [id]; linarith [ht.1], by simp only [id]; linarith [ht.2], hk2⟩)
    (fun t ht u hu => ⟨by simp only [id] at hu ⊢; linarith [ht.1, hu.1],
      by simp only [id]; linarith [hu.2], hk2⟩)
    (fun t ht u hu v hv => by
      simp only [id] at ht hu hv ⊢
      obtain ⟨ht1, ht2⟩ := ht
      obtain ⟨hu1, hu2⟩ := hu
      obtain ⟨hv1, hv2⟩ := hv
      refine ⟨?_, ?_, ?_⟩ <;> linarith)
    hg
    (fun N => (refinedQuads N 11).filter (fun q => (q.1 : ℝ) ≤ (N : ℝ) ^ (1 / 10 : ℝ)))
    (by
      filter_upwards [eventually_ge_atTop 2] with N hN q hq
      rw [Finset.mem_filter, qt_mem11 hN] at hq
      obtain ⟨⟨_, ⟨p1, p2, p3, p4⟩, _, a1, a2, a3, a4, a5, a6⟩, h10⟩ := hq
      exact ⟨p1, p2, p3, p4, ⟨a1, (qt_le_rpow_iff hN p1.pos _).1 h10⟩, ⟨a2.le, by linarith⟩, ⟨a3.le, a4.le⟩, ⟨a5, a6.le⟩⟩)
    (by
      filter_upwards [eventually_ge_atTop 2] with N hN q hp1 hp2 hp3 hp4 h1 h2 h3 h4 c1 c2 c3 c4
        ht1 ht2 ht3 ht4
      simp only [id] at ht2 ht3 ht4
      rw [Finset.mem_filter, qt_mem11 hN]
      exact ⟨⟨⟨h1, h2, h3, h4⟩, ⟨hp1, hp2, hp3, hp4⟩, ⟨c1, c2, c3, c4⟩, ht1.1.le, ht2.1,
        ht3.1, ht3.2, ht4.1.le, ht4.2⟩, (qt_le_rpow_iff hN hp1.pos _).2 ht1.2.le⟩)
  have hlim := qt_integral_eq ω c kappa1 (1 / 10) id (fun _ => kappa2) id (fun _ => kappa2)
    (fun _ => kappa2) (fun t => 1 / 2 - 2 * kappa1 - t)
  refine Tendsto.congr' (f₁ := fun N => ∑ q ∈ (refinedQuads N 11).filter (fun q => (q.1 : ℝ) ≤ (N : ℝ) ^ (1 / 10 : ℝ)),
      g (log (q.1 : ℝ) / log N, log (q.2.1 : ℝ) / log N, log (q.2.2.1 : ℝ) / log N,
        log (q.2.2.2 : ℝ) / log N) / quadProduct q) ?_ ?_
  · filter_upwards [eventually_ge_atTop 2] with N hN
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro q hq
    have hq2 := hq
    rw [Finset.mem_filter, qt_mem11 hN] at hq2
    obtain ⟨⟨_, ⟨p1, p2, p3, p4⟩, _⟩, h10⟩ := hq2
    unfold refinedWeight
    rw [if_pos h10, qt_summand hN q p1.pos p2.one_lt p3.pos p4.pos]
  · convert hR using 2
    refine (hlim.trans ?_).symm
    unfold fourfold
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr (fun t1 _ => ?_)
    simp only [id, c, div_eq_mul_inv, mul_inv] <;> ring

/-- Statement identical to `quad14_high_tendsto`, Wu 2004 page 41 equation 10.12, proved from the
LEAF `qt_prime_region_riemann4_of_leaves`. -/
private theorem quad14_high_tendsto_proved (ω : ℝ → ℝ) (hω : IsBuchstab ω) :
    Tendsto (fun N : ℕ => log N *
      ∑ q ∈ (refinedQuads N 11).filter (fun q => ¬ (q.1 : ℝ) ≤ (N : ℝ) ^ (1 / 10 : ℝ)),
        refinedWeight N q.1 * ω (log ((N : ℝ) / quadProduct q) / log q.2.1) /
          (quadProduct q * log q.2.1))
      atTop (𝓝 (8 * fourfold ω (fun t => 1 / 2 - 2 * kappa1 - t) (1 / 10) kappa2 (fun _ => kappa2)
        id)) := by
  have hk : (0 : ℝ) < kappa1 := by norm_num [kappa1]
  have hk10 : kappa1 < (1 / 10 : ℝ) := by norm_num [kappa1]
  have h10k : (1 / 10 : ℝ) < kappa2 := by norm_num [kappa2]
  have hk21 : kappa2 < 1 / 2 - 2 * kappa1 - kappa2 := by norm_num [kappa1, kappa2]
  have hk2 : kappa2 ≤ 1 := by norm_num [kappa2]
  have hk3 : 2 * kappa1 ≤ 1 / 2 := by norm_num [kappa1]
  let c : ℝ → ℝ := fun _ => 8
  have hc : ContinuousOn c (Icc (1 / 10) kappa2) := by exact continuousOn_const
  let g : ℝ × ℝ × ℝ × ℝ → ℝ := fun x => c x.1 / x.2.1 *
    ω ((1 - x.1 - x.2.1 - x.2.2.1 - x.2.2.2) / x.2.1)
  have hg := qt_cont14 ω hω c (1 / 10) kappa2 hc (by linarith) (by linarith)
  have hR := qt_prime_region_riemann4_of_leaves (a := (1 / 10)) (b := kappa2) (l2 := id)
    (h2 := fun _ => kappa2) (l3 := id) (h3 := fun _ => kappa2) (l4 := fun _ => kappa2)
    (h4 := fun t => 1 / 2 - 2 * kappa1 - t) (g := g) (by linarith) (by linarith) (by linarith)
    continuous_id continuous_const continuous_id continuous_const (by fun_prop) (by fun_prop)
    (fun t ht => ⟨by simp only [id]; linarith [ht.1], by simp only [id]; linarith [ht.2], hk2⟩)
    (fun t ht u hu => ⟨by simp only [id] at hu ⊢; linarith [ht.1, hu.1],
      by simp only [id]; linarith [hu.2], hk2⟩)
    (fun t ht u hu v hv => by
      simp only [id] at ht hu hv ⊢
      obtain ⟨ht1, ht2⟩ := ht
      obtain ⟨hu1, hu2⟩ := hu
      obtain ⟨hv1, hv2⟩ := hv
      refine ⟨?_, ?_, ?_⟩ <;> linarith)
    hg
    (fun N => (refinedQuads N 11).filter (fun q => ¬ (q.1 : ℝ) ≤ (N : ℝ) ^ (1 / 10 : ℝ)))
    (by
      filter_upwards [eventually_ge_atTop 2] with N hN q hq
      rw [Finset.mem_filter, qt_mem11 hN] at hq
      obtain ⟨⟨_, ⟨p1, p2, p3, p4⟩, _, a1, a2, a3, a4, a5, a6⟩, h10⟩ := hq
      rw [qt_le_rpow_iff hN p1.pos, not_le] at h10
      exact ⟨p1, p2, p3, p4, ⟨h10.le, by linarith⟩, ⟨a2.le, by linarith⟩, ⟨a3.le, a4.le⟩, ⟨a5, a6.le⟩⟩)
    (by
      filter_upwards [eventually_ge_atTop 2] with N hN q hp1 hp2 hp3 hp4 h1 h2 h3 h4 c1 c2 c3 c4
        ht1 ht2 ht3 ht4
      simp only [id] at ht2 ht3 ht4
      rw [Finset.mem_filter, qt_mem11 hN]
      exact ⟨⟨⟨h1, h2, h3, h4⟩, ⟨hp1, hp2, hp3, hp4⟩, ⟨c1, c2, c3, c4⟩, (by linarith [ht1.1]), ht2.1,
        ht3.1, ht3.2, ht4.1.le, ht4.2⟩, by rw [qt_le_rpow_iff hN hp1.pos, not_le]; exact ht1.1⟩)
  have hlim := qt_integral_eq ω c (1 / 10) kappa2 id (fun _ => kappa2) id (fun _ => kappa2)
    (fun _ => kappa2) (fun t => 1 / 2 - 2 * kappa1 - t)
  refine Tendsto.congr' (f₁ := fun N => ∑ q ∈ (refinedQuads N 11).filter (fun q => ¬ (q.1 : ℝ) ≤ (N : ℝ) ^ (1 / 10 : ℝ)),
      g (log (q.1 : ℝ) / log N, log (q.2.1 : ℝ) / log N, log (q.2.2.1 : ℝ) / log N,
        log (q.2.2.2 : ℝ) / log N) / quadProduct q) ?_ ?_
  · filter_upwards [eventually_ge_atTop 2] with N hN
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro q hq
    have hq2 := hq
    rw [Finset.mem_filter, qt_mem11 hN] at hq2
    obtain ⟨⟨_, ⟨p1, p2, p3, p4⟩, _⟩, h10⟩ := hq2
    unfold refinedWeight
    rw [if_neg h10, qt_summand hN q p1.pos p2.one_lt p3.pos p4.pos]
  · convert hR using 2
    refine (hlim.trans ?_).symm
    unfold fourfold
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr (fun t1 _ => ?_)
    simp only [id, c, div_eq_mul_inv, mul_inv] <;> ring

/-! ## Two variable prime partial summation, Wu 2004 page 39 equation 10.5

The two variable prime Riemann sum over the closed region, obtained as two stages of the
generic `qs_stage`: the inner prime sum converges uniformly over the first coordinate by
`qs_cont_iter` and `qs_stage`, and the outer prime sum is a second `qs_stage`. -/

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
private theorem pt_closed_riemann2 {a b : ℝ} {lo hi : ℝ → ℝ} {g : ℝ × ℝ → ℝ}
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


/-! ## Boundary mass and the open region, Wu 2004 page 39 equation 10.5

The closed region sum is `pt_closed_riemann2`. The pairs of a region lying between the
closed and the open region but outside the open region lie on the boundary curves or
involve a prime dividing `N`, and carry vanishing reciprocal mass. The proof bodies below
are those of the in-tree `Decomp349cPrimeRegionRiemann`, whose open region set is written
out inline here because this file may introduce no new definition. -/

private theorem bm_prime_recip_le (N : ℕ) :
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
private theorem bm_card_primeFactors_le (N : ℕ) (hN : 1 ≤ N) :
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

/-- For a positive real x, the naturals n with log n over L equal to x form a set with
at most one element. -/
private theorem bm_card_level_le (s : Finset ℕ) (L x : ℝ) (hL : 0 < L) :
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
private theorem bm_rpow_le_of_level {N n : ℕ} (hN : 2 ≤ N) (hn : 0 < n) {c : ℝ}
    (h : c ≤ log (n : ℝ) / log N) : (N : ℝ) ^ c ≤ n := by
  have hL : 0 < log (N : ℝ) := log_pos (by exact_mod_cast (by omega : 1 < N))
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  rw [le_div_iff₀ hL] at h
  rw [Real.rpow_def_of_pos hN0]
  calc rexp (log N * c) ≤ rexp (log n) := Real.exp_le_exp.mpr (by linarith)
    _ = n := Real.exp_log hn0

/-- K log N squared over N to c tends to 0 for c positive. -/
private theorem bm_decay_tendsto {c : ℝ} (hc : 0 < c) (K : ℝ) :
    Tendsto (fun N : ℕ => K * (log (N : ℝ)) ^ 2 / (N : ℝ) ^ c) atTop (𝓝 0) := by
  have h := (isLittleO_log_rpow_rpow_atTop (2 : ℝ) hc).tendsto_div_nhds_zero
  have h' : Tendsto (fun x : ℝ => K * (log x ^ (2 : ℝ) / x ^ c)) atTop (𝓝 0) := by
    simpa using h.const_mul K
  have := h'.comp tendsto_natCast_atTop_atTop
  refine this.congr' (Eventually.of_forall fun N => ?_)
  simp only [Function.comp, Real.rpow_two]
  ring

/-- Primes of s that divide N or lie at one of two levels number at most the prime
factor count of N plus 2. -/
private theorem bm_card_bad_le (N : ℕ) (hN : 1 ≤ N) (s : Finset ℕ) (hs : ∀ n ∈ s, n.Prime)
    (L x y : ℝ) (hL : 0 < L) (R : ℕ → Prop) [DecidablePred R]
    (hR : ∀ n ∈ s, R n → (n ∣ N ∨ log (n : ℝ) / L = x ∨ log (n : ℝ) / L = y)) :
    ((s.filter R).card : ℝ) ≤ N.primeFactors.card + 2 := by
  have hsub : s.filter R ⊆ (N.primeFactors ∪ s.filter (fun n : ℕ => 0 < n ∧ log (n : ℝ) / L = x)) ∪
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
  have h1 := bm_card_level_le s L x hL
  have h2 := bm_card_level_le s L y hL
  have hc := Finset.card_le_card hsub
  have hu1 := Finset.card_union_le (N.primeFactors ∪ s.filter (fun n : ℕ => 0 < n ∧ log (n : ℝ) / L = x))
    (s.filter (fun n : ℕ => 0 < n ∧ log (n : ℝ) / L = y))
  have hu2 := Finset.card_union_le N.primeFactors (s.filter (fun n : ℕ => 0 < n ∧ log (n : ℝ) / L = x))
  have : (s.filter R).card ≤ N.primeFactors.card + 2 := by omega
  exact_mod_cast this

/-- LEAF: Wu 2004 page 39 equation 10.5, the boundary mass: for sets S N between
the closed region and the open region restricted to primes coprime to N, the
reciprocal mass of the pairs of S N outside `((fun (a b : ℝ) (lo hi : ℝ → ℝ) (N : ℕ) =>
  ((Finset.range N ×ˢ Finset.range N).filter fun q =>
     q.1.Prime ∧ q.2.Prime ∧ q.1.Coprime N ∧ q.2.Coprime N ∧
       log (q.1 : ℝ) / log N ∈ Ioo a b ∧
       log (q.2 : ℝ) / log N ∈ Ioo (lo (log (q.1 : ℝ) / log N)) (hi (log (q.1 : ℝ) / log N)))))` tends to zero. These
pairs lie on the boundary curves t equal a or b, u equal lo t or hi t, or involve
a prime dividing N or equal to N. Class MEDIUM. -/
private theorem pt_region_boundary_mass {a b : ℝ} {lo hi : ℝ → ℝ}
    (ha : 0 < a) (hab : a ≤ b) (hb1 : b ≤ 1)
    (hlo : ContinuousOn lo (Icc a b)) (hhi : ContinuousOn hi (Icc a b))
    (hlo0 : ∀ t ∈ Icc a b, 0 < lo t) (hlohi : ∀ t ∈ Icc a b, lo t ≤ hi t)
    (hhi1 : ∀ t ∈ Icc a b, hi t ≤ 1)
    (S : ℕ → Finset (ℕ × ℕ))
    (hclosed : ∀ᶠ N : ℕ in atTop, ∀ q ∈ S N, q.1.Prime ∧ q.2.Prime ∧
      log (q.1 : ℝ) / log N ∈ Icc a b ∧
      log (q.2 : ℝ) / log N ∈ Icc (lo (log (q.1 : ℝ) / log N)) (hi (log (q.1 : ℝ) / log N)))
    (hopen : ∀ᶠ N : ℕ in atTop, ∀ q : ℕ × ℕ, q.1.Prime → q.2.Prime → q.1 < N → q.2 < N →
      q.1.Coprime N → q.2.Coprime N →
      log (q.1 : ℝ) / log N ∈ Ioo a b →
      log (q.2 : ℝ) / log N ∈ Ioo (lo (log (q.1 : ℝ) / log N)) (hi (log (q.1 : ℝ) / log N)) →
      q ∈ S N) :
    Tendsto (fun N : ℕ => ∑ q ∈ S N \ ((fun (a b : ℝ) (lo hi : ℝ → ℝ) (N : ℕ) =>
  ((Finset.range N ×ˢ Finset.range N).filter fun q =>
     q.1.Prime ∧ q.2.Prime ∧ q.1.Coprime N ∧ q.2.Coprime N ∧
       log (q.1 : ℝ) / log N ∈ Ioo a b ∧
       log (q.2 : ℝ) / log N ∈ Ioo (lo (log (q.1 : ℝ) / log N)) (hi (log (q.1 : ℝ) / log N))))) a b lo hi N, 1 / ((q.1 : ℝ) * q.2))
      atTop (𝓝 0) := by
  obtain ⟨t0, ht0, hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr hab) hlo
  set m := lo t0 with hm_def
  have hm : 0 < m := hlo0 t0 ht0
  set c := min a m with hc_def
  have hc : 0 < c := lt_min ha hm
  have hl2 : 0 < log 2 := log_pos (by norm_num)
  refine squeeze_zero' (Eventually.of_forall fun N => Finset.sum_nonneg fun x _ => by positivity)
    ?_ (bm_decay_tendsto hc (4 * (1 / log 2 + 2)))
  filter_upwards [hclosed, eventually_ge_atTop 3] with N hN hN3
  have hNr : (3 : ℝ) ≤ N := by exact_mod_cast hN3
  have hN0 : (0 : ℝ) < N := by linarith
  have hL : 0 < log (N : ℝ) := log_pos (by linarith)
  have hL1 : 1 ≤ log (N : ℝ) := by
    rw [← Real.log_exp 1]
    exact Real.log_le_log (Real.exp_pos 1) (by linarith [Real.exp_one_lt_d9])
  set Q := (Finset.range (N + 1)).filter Nat.Prime with hQ
  set lev : ℕ → ℝ := fun n => log (n : ℝ) / log N with hlev
  set Pb := Q.filter (fun p : ℕ => (N : ℝ) ^ a ≤ (p : ℝ) ∧ (p ∣ N ∨ lev p = a ∨ lev p = b)) with hPb
  set Qb : ℕ → Finset ℕ := fun p : ℕ => Q.filter (fun q : ℕ => (N : ℝ) ^ m ≤ (q : ℝ) ∧
    (q ∣ N ∨ lev q = lo (lev p) ∨ lev q = hi (lev p))) with hQb
  set T := (Q ×ˢ Q).filter (fun x => x.2 ∈ Qb x.1) with hT
  set f : ℕ × ℕ → ℝ := fun x => 1 / ((x.1 : ℝ) * x.2) with hf
  have hfnn : ∀ x, 0 ≤ f x := fun x => by simp only [hf]; positivity
  -- membership of S N in the prime box
  have hle_of_lev : ∀ n : ℕ, 0 < n → lev n ≤ 1 → n ≤ N := by
    intro n hn h
    have h' : log (n : ℝ) ≤ log N := by
      simp only [hlev] at h
      rwa [div_le_one hL] at h
    have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
    exact_mod_cast (Real.log_le_log_iff hn0 hN0).mp h'
  have hsub : S N \ ((fun (a b : ℝ) (lo hi : ℝ → ℝ) (N : ℕ) =>
  ((Finset.range N ×ˢ Finset.range N).filter fun q =>
     q.1.Prime ∧ q.2.Prime ∧ q.1.Coprime N ∧ q.2.Coprime N ∧
       log (q.1 : ℝ) / log N ∈ Ioo a b ∧
       log (q.2 : ℝ) / log N ∈ Ioo (lo (log (q.1 : ℝ) / log N)) (hi (log (q.1 : ℝ) / log N))))) a b lo hi N ⊆ (Pb ×ˢ Q) ∪ T := by
    intro x hx
    rw [Finset.mem_sdiff] at hx
    obtain ⟨hp, hq, ht, hu⟩ := hN x hx.1
    have hp1 : x.1 ≤ N := hle_of_lev x.1 hp.pos (ht.2.trans hb1)
    have hq1 : x.2 ≤ N := hle_of_lev x.2 hq.pos (hu.2.trans (hhi1 _ ht))
    have hpQ : x.1 ∈ Q := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hp⟩
    have hqQ : x.2 ∈ Q := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hq⟩
    by_cases hbad : x.1 ∣ N ∨ lev x.1 = a ∨ lev x.1 = b
    · refine Finset.mem_union_left _ (Finset.mem_product.mpr ⟨?_, hqQ⟩)
      exact Finset.mem_filter.mpr ⟨hpQ, bm_rpow_le_of_level (by omega) hp.pos ht.1, hbad⟩
    · refine Finset.mem_union_right _ (Finset.mem_filter.mpr
        ⟨Finset.mem_product.mpr ⟨hpQ, hqQ⟩, Finset.mem_filter.mpr ⟨hqQ, ?_, ?_⟩⟩)
      · exact bm_rpow_le_of_level (by omega) hq.pos ((hmin ht).trans hu.1)
      · by_contra hgood
        push Not at hbad hgood
        apply hx.2
        have hpN : x.1 < N := lt_of_le_of_ne hp1 (fun h => hbad.1 (h ▸ dvd_refl _))
        have hqN : x.2 < N := lt_of_le_of_ne hq1 (fun h => hgood.1 (h ▸ dvd_refl _))
        simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range]
        refine ⟨⟨hpN, hqN⟩, hp, hq, (Nat.Prime.coprime_iff_not_dvd hp).mpr hbad.1,
          (Nat.Prime.coprime_iff_not_dvd hq).mpr hgood.1,
          ⟨lt_of_le_of_ne ht.1 (Ne.symm hbad.2.1), lt_of_le_of_ne ht.2 hbad.2.2⟩,
          ⟨lt_of_le_of_ne hu.1 (Ne.symm hgood.2.1), lt_of_le_of_ne hu.2 hgood.2.2⟩⟩
  -- the harmonic bound
  have hH := bm_prime_recip_le N
  have hpf := bm_card_primeFactors_le N (by omega)
  set cp : ℝ := (N.primeFactors.card : ℝ) + 2 with hcp
  have hcp0 : 0 ≤ cp := by positivity
  have hQprime : ∀ n ∈ Q, n.Prime := fun n hn => (Finset.mem_filter.mp hn).2
  have hNa : (N : ℝ) ^ c ≤ (N : ℝ) ^ a :=
    Real.rpow_le_rpow_of_exponent_le (by linarith) (min_le_left _ _)
  have hNm : (N : ℝ) ^ c ≤ (N : ℝ) ^ m :=
    Real.rpow_le_rpow_of_exponent_le (by linarith) (min_le_right _ _)
  have hNc : 0 < (N : ℝ) ^ c := Real.rpow_pos_of_pos hN0 c
  -- first piece
  have hP : ∑ x ∈ Pb ×ˢ Q, f x ≤ cp / (N : ℝ) ^ c * (1 + log N) := by
    rw [Finset.sum_product]
    have hstep : ∀ p ∈ Pb, ∑ q ∈ Q, f (p, q) = (1 / (p : ℝ)) * ∑ q ∈ Q, (1 : ℝ) / q := by
      intro p _
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun q _ => ?_
      simp only [hf]
      rw [one_div_mul_one_div]
    rw [Finset.sum_congr rfl hstep, ← Finset.sum_mul]
    have hsumP : ∑ p ∈ Pb, (1 / (p : ℝ)) ≤ cp / (N : ℝ) ^ c := by
      have hcard : (Pb.card : ℝ) ≤ cp :=
        bm_card_bad_le N (by omega) Q hQprime (log N) a b hL _ (fun n _ h => h.2)
      have hterm : ∀ p ∈ Pb, (1 / (p : ℝ)) ≤ 1 / (N : ℝ) ^ c := by
        intro p hp
        have h := (Finset.mem_filter.mp hp).2.1
        exact one_div_le_one_div_of_le hNc (hNa.trans h)
      calc ∑ p ∈ Pb, (1 / (p : ℝ)) ≤ Pb.card • (1 / (N : ℝ) ^ c) :=
            Finset.sum_le_card_nsmul _ _ _ hterm
        _ = (Pb.card : ℝ) * (1 / (N : ℝ) ^ c) := by rw [nsmul_eq_mul]
        _ ≤ cp * (1 / (N : ℝ) ^ c) := mul_le_mul_of_nonneg_right hcard (by positivity)
        _ = cp / (N : ℝ) ^ c := by ring
    have hS0 : 0 ≤ ∑ q ∈ Q, (1 : ℝ) / q := Finset.sum_nonneg fun _ _ => by positivity
    calc (∑ p ∈ Pb, 1 / (p : ℝ)) * ∑ q ∈ Q, (1 : ℝ) / q
        ≤ cp / (N : ℝ) ^ c * ∑ q ∈ Q, (1 : ℝ) / q := mul_le_mul_of_nonneg_right hsumP hS0
      _ ≤ cp / (N : ℝ) ^ c * (1 + log N) :=
          mul_le_mul_of_nonneg_left hH (by positivity)
  -- second piece
  have hTb : ∑ x ∈ T, f x ≤ cp / (N : ℝ) ^ c * (1 + log N) := by
    rw [hT, Finset.sum_filter, Finset.sum_product]
    have hstep : ∀ p ∈ Q, (∑ q ∈ Q, if (p, q).2 ∈ Qb (p, q).1 then f (p, q) else 0) ≤
        (1 / (p : ℝ)) * (cp / (N : ℝ) ^ c) := by
      intro p _
      rw [← Finset.sum_filter]
      have hcard : ((Q.filter (fun q => (p, q).2 ∈ Qb (p, q).1)).card : ℝ) ≤ cp := by
        have h := bm_card_bad_le N (by omega) Q hQprime (log N) (lo (lev p)) (hi (lev p)) hL
          (fun q => q ∈ Qb p) (fun n _ h => ((Finset.mem_filter.mp h).2.2))
        simpa using h
      have hterm : ∀ q ∈ Q.filter (fun q => (p, q).2 ∈ Qb (p, q).1),
          f (p, q) ≤ (1 / (p : ℝ)) * (1 / (N : ℝ) ^ c) := by
        intro q hq
        have h := (Finset.mem_filter.mp (Finset.mem_filter.mp hq).2).2.1
        simp only [hf]
        rw [← one_div_mul_one_div]
        exact mul_le_mul_of_nonneg_left (one_div_le_one_div_of_le hNc (hNm.trans h))
          (by positivity)
      calc ∑ q ∈ Q.filter (fun q => (p, q).2 ∈ Qb (p, q).1), f (p, q)
          ≤ (Q.filter (fun q => (p, q).2 ∈ Qb (p, q).1)).card •
              ((1 / (p : ℝ)) * (1 / (N : ℝ) ^ c)) := Finset.sum_le_card_nsmul _ _ _ hterm
        _ = ((Q.filter (fun q => (p, q).2 ∈ Qb (p, q).1)).card : ℝ) *
              ((1 / (p : ℝ)) * (1 / (N : ℝ) ^ c)) := by rw [nsmul_eq_mul]
        _ ≤ cp * ((1 / (p : ℝ)) * (1 / (N : ℝ) ^ c)) :=
            mul_le_mul_of_nonneg_right hcard (by positivity)
        _ = (1 / (p : ℝ)) * (cp / (N : ℝ) ^ c) := by ring
    calc ∑ p ∈ Q, (∑ q ∈ Q, if (p, q).2 ∈ Qb (p, q).1 then f (p, q) else 0)
        ≤ ∑ p ∈ Q, (1 / (p : ℝ)) * (cp / (N : ℝ) ^ c) := Finset.sum_le_sum hstep
      _ = (∑ p ∈ Q, (1 : ℝ) / p) * (cp / (N : ℝ) ^ c) := by rw [Finset.sum_mul]
      _ ≤ (1 + log N) * (cp / (N : ℝ) ^ c) := mul_le_mul_of_nonneg_right hH (by positivity)
      _ = cp / (N : ℝ) ^ c * (1 + log N) := by ring
  -- combine
  have hU : ∑ x ∈ (Pb ×ˢ Q) ∪ T, f x ≤ ∑ x ∈ Pb ×ˢ Q, f x + ∑ x ∈ T, f x := by
    rw [← Finset.sum_union_inter]
    exact le_add_of_nonneg_right (Finset.sum_nonneg fun x _ => hfnn x)
  have hmono : ∑ x ∈ S N \ ((fun (a b : ℝ) (lo hi : ℝ → ℝ) (N : ℕ) =>
  ((Finset.range N ×ˢ Finset.range N).filter fun q =>
     q.1.Prime ∧ q.2.Prime ∧ q.1.Coprime N ∧ q.2.Coprime N ∧
       log (q.1 : ℝ) / log N ∈ Ioo a b ∧
       log (q.2 : ℝ) / log N ∈ Ioo (lo (log (q.1 : ℝ) / log N)) (hi (log (q.1 : ℝ) / log N))))) a b lo hi N, f x ≤ ∑ x ∈ (Pb ×ˢ Q) ∪ T, f x :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub (fun x _ _ => hfnn x)
  have hcpL : cp ≤ (1 / log 2 + 2) * log N := by
    have : log (N : ℝ) / log 2 = (1 / log 2) * log N := by ring
    rw [hcp]; nlinarith
  have hfin : 2 * (cp / (N : ℝ) ^ c * (1 + log N)) ≤
      4 * (1 / log 2 + 2) * log (N : ℝ) ^ 2 / (N : ℝ) ^ c := by
    rw [div_mul_eq_mul_div, mul_div_assoc', div_le_div_iff_of_pos_right hNc]
    have h12 : 0 ≤ 1 / log 2 + 2 := by positivity
    nlinarith
  calc ∑ x ∈ S N \ ((fun (a b : ℝ) (lo hi : ℝ → ℝ) (N : ℕ) =>
  ((Finset.range N ×ˢ Finset.range N).filter fun q =>
     q.1.Prime ∧ q.2.Prime ∧ q.1.Coprime N ∧ q.2.Coprime N ∧
       log (q.1 : ℝ) / log N ∈ Ioo a b ∧
       log (q.2 : ℝ) / log N ∈ Ioo (lo (log (q.1 : ℝ) / log N)) (hi (log (q.1 : ℝ) / log N))))) a b lo hi N, 1 / ((x.1 : ℝ) * x.2)
      = ∑ x ∈ S N \ ((fun (a b : ℝ) (lo hi : ℝ → ℝ) (N : ℕ) =>
  ((Finset.range N ×ˢ Finset.range N).filter fun q =>
     q.1.Prime ∧ q.2.Prime ∧ q.1.Coprime N ∧ q.2.Coprime N ∧
       log (q.1 : ℝ) / log N ∈ Ioo a b ∧
       log (q.2 : ℝ) / log N ∈ Ioo (lo (log (q.1 : ℝ) / log N)) (hi (log (q.1 : ℝ) / log N))))) a b lo hi N, f x := rfl
    _ ≤ 2 * (cp / (N : ℝ) ^ c * (1 + log N)) := by linarith
    _ ≤ _ := hfin


/-- The closed region between two continuous curves is compact. -/
private theorem pt_region_isCompact {a b : ℝ} {lo hi : ℝ → ℝ}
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

/-- Wu 2004 page 39 equation 10.5, the boundary terms: the weighted sum over S N
minus the sum over `((fun (a b : ℝ) (lo hi : ℝ → ℝ) (N : ℕ) =>
  ((Finset.range N ×ˢ Finset.range N).filter fun q =>
     q.1.Prime ∧ q.2.Prime ∧ q.1.Coprime N ∧ q.2.Coprime N ∧
       log (q.1 : ℝ) / log N ∈ Ioo a b ∧
       log (q.2 : ℝ) / log N ∈ Ioo (lo (log (q.1 : ℝ) / log N)) (hi (log (q.1 : ℝ) / log N)))))` tends to zero, from the LEAF
`pt_region_boundary_mass` and the boundedness of g on the compact region. -/
private theorem pt_region_boundary_negligible {a b : ℝ} {lo hi : ℝ → ℝ} {g : ℝ × ℝ → ℝ}
    (ha : 0 < a) (hab : a ≤ b) (hb1 : b ≤ 1)
    (hlo : ContinuousOn lo (Icc a b)) (hhi : ContinuousOn hi (Icc a b))
    (hlo0 : ∀ t ∈ Icc a b, 0 < lo t) (hlohi : ∀ t ∈ Icc a b, lo t ≤ hi t)
    (hhi1 : ∀ t ∈ Icc a b, hi t ≤ 1)
    (hg : ContinuousOn g {x : ℝ × ℝ | x.1 ∈ Icc a b ∧ x.2 ∈ Icc (lo x.1) (hi x.1)})
    (S : ℕ → Finset (ℕ × ℕ))
    (hclosed : ∀ᶠ N : ℕ in atTop, ∀ q ∈ S N, q.1.Prime ∧ q.2.Prime ∧
      log (q.1 : ℝ) / log N ∈ Icc a b ∧
      log (q.2 : ℝ) / log N ∈ Icc (lo (log (q.1 : ℝ) / log N)) (hi (log (q.1 : ℝ) / log N)))
    (hopen : ∀ᶠ N : ℕ in atTop, ∀ q : ℕ × ℕ, q.1.Prime → q.2.Prime → q.1 < N → q.2 < N →
      q.1.Coprime N → q.2.Coprime N →
      log (q.1 : ℝ) / log N ∈ Ioo a b →
      log (q.2 : ℝ) / log N ∈ Ioo (lo (log (q.1 : ℝ) / log N)) (hi (log (q.1 : ℝ) / log N)) →
      q ∈ S N) :
    Tendsto (fun N : ℕ => ∑ q ∈ S N,
      g (log (q.1 : ℝ) / log N, log (q.2 : ℝ) / log N) / ((q.1 : ℝ) * q.2) -
      ∑ q ∈ ((fun (a b : ℝ) (lo hi : ℝ → ℝ) (N : ℕ) =>
  ((Finset.range N ×ˢ Finset.range N).filter fun q =>
     q.1.Prime ∧ q.2.Prime ∧ q.1.Coprime N ∧ q.2.Coprime N ∧
       log (q.1 : ℝ) / log N ∈ Ioo a b ∧
       log (q.2 : ℝ) / log N ∈ Ioo (lo (log (q.1 : ℝ) / log N)) (hi (log (q.1 : ℝ) / log N))))) a b lo hi N,
      g (log (q.1 : ℝ) / log N, log (q.2 : ℝ) / log N) / ((q.1 : ℝ) * q.2)) atTop (𝓝 0) := by
  obtain ⟨M, hM⟩ := (pt_region_isCompact hlo hhi hlo0 hhi1).exists_bound_of_continuousOn hg
  have hmass := pt_region_boundary_mass ha hab hb1 hlo hhi hlo0 hlohi hhi1 S hclosed hopen
  have hlim : Tendsto (fun N : ℕ => M * ∑ q ∈ S N \ ((fun (a b : ℝ) (lo hi : ℝ → ℝ) (N : ℕ) =>
  ((Finset.range N ×ˢ Finset.range N).filter fun q =>
     q.1.Prime ∧ q.2.Prime ∧ q.1.Coprime N ∧ q.2.Coprime N ∧
       log (q.1 : ℝ) / log N ∈ Ioo a b ∧
       log (q.2 : ℝ) / log N ∈ Ioo (lo (log (q.1 : ℝ) / log N)) (hi (log (q.1 : ℝ) / log N))))) a b lo hi N,
      1 / ((q.1 : ℝ) * q.2)) atTop (𝓝 0) := by
    simpa using hmass.const_mul M
  refine squeeze_zero_norm' ?_ hlim
  filter_upwards [hclosed, hopen] with N hcN hoN
  have hsub : ((fun (a b : ℝ) (lo hi : ℝ → ℝ) (N : ℕ) =>
  ((Finset.range N ×ˢ Finset.range N).filter fun q =>
     q.1.Prime ∧ q.2.Prime ∧ q.1.Coprime N ∧ q.2.Coprime N ∧
       log (q.1 : ℝ) / log N ∈ Ioo a b ∧
       log (q.2 : ℝ) / log N ∈ Ioo (lo (log (q.1 : ℝ) / log N)) (hi (log (q.1 : ℝ) / log N))))) a b lo hi N ⊆ S N := by
    intro q hq
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hq
    obtain ⟨⟨h1, h2⟩, hp, hq', hc1, hc2, ht, hu⟩ := hq
    exact hoN q hp hq' h1 h2 hc1 hc2 ht hu
  rw [← Finset.sum_sdiff hsub, add_sub_cancel_right, Finset.mul_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum ?_)
  intro q hq
  have hqS := (Finset.mem_sdiff.1 hq).1
  obtain ⟨hp, hq', ht, hu⟩ := hcN q hqS
  have hpos : (0 : ℝ) < (q.1 : ℝ) * q.2 := by
    have := hp.pos; have := hq'.pos; positivity
  have hb := hM (log (q.1 : ℝ) / log N, log (q.2 : ℝ) / log N) ⟨ht, hu⟩
  rw [norm_div, Real.norm_of_nonneg hpos.le, mul_one_div]
  exact div_le_div_of_nonneg_right hb hpos.le

/-- The sum over the canonical open region converges to the double integral. The closed
region sum does by `pt_closed_riemann2`, and the weighted mass between the closed and the
open region vanishes by `pt_region_boundary_negligible`. -/
private theorem pt_open_region_riemann {a b : ℝ} {lo hi : ℝ → ℝ} {g : ℝ × ℝ → ℝ}
    (ha : 0 < a) (hab : a ≤ b) (hb1 : b ≤ 1)
    (hlo : ContinuousOn lo (Icc a b)) (hhi : ContinuousOn hi (Icc a b))
    (hlo0 : ∀ t ∈ Icc a b, 0 < lo t) (hlohi : ∀ t ∈ Icc a b, lo t ≤ hi t)
    (hhi1 : ∀ t ∈ Icc a b, hi t ≤ 1)
    (hg : ContinuousOn g {x : ℝ × ℝ | x.1 ∈ Icc a b ∧ x.2 ∈ Icc (lo x.1) (hi x.1)}) :
    Tendsto (fun N : ℕ => ∑ q ∈ (Finset.range N ×ˢ Finset.range N).filter (fun q : ℕ × ℕ =>
        q.1.Prime ∧ q.2.Prime ∧ q.1.Coprime N ∧ q.2.Coprime N ∧
          log (q.1 : ℝ) / log N ∈ Ioo a b ∧
          log (q.2 : ℝ) / log N ∈
            Ioo (lo (log (q.1 : ℝ) / log N)) (hi (log (q.1 : ℝ) / log N))),
        g (log (q.1 : ℝ) / log N, log (q.2 : ℝ) / log N) / ((q.1 : ℝ) * q.2)) atTop
      (𝓝 (∫ t in a..b, ∫ u in lo t..hi t, g (t, u) / (t * u))) := by
  have hcl := pt_closed_riemann2 (lo := lo) (hi := hi) (g := g) ha hab hb1 hlo hhi hlo0 hlohi
    hhi1 hg
  have hbd := pt_region_boundary_negligible (a := a) (b := b) (lo := lo) (hi := hi) (g := g)
    ha hab hb1 hlo hhi hlo0 hlohi hhi1 hg
    (fun N => (Finset.range (N + 1) ×ˢ Finset.range (N + 1)).filter (fun q : ℕ × ℕ =>
      q.1.Prime ∧ q.2.Prime ∧
        log (q.1 : ℝ) / log N ∈ Icc a b ∧
        log (q.2 : ℝ) / log N ∈
          Icc (lo (log (q.1 : ℝ) / log N)) (hi (log (q.1 : ℝ) / log N))))
    (by
      filter_upwards with N q hq
      exact (Finset.mem_filter.mp hq).2)
    (by
      filter_upwards with N q hp hq h1 h2 hc1 hc2 ht hu
      exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by omega),
        Finset.mem_range.mpr (by omega)⟩,
        hp, hq, ⟨ht.1.le, ht.2.le⟩, ⟨hu.1.le, hu.2.le⟩⟩)
  have h := hcl.sub hbd
  simpa only [sub_sub_cancel, sub_zero] using h

/-- Wu 2004 page 39 equation 10.5, two variable prime partial summation: any family of
prime pair sets lying between the closed region and the open region restricted to primes
below `N` coprime to `N` has the double integral of `g` over `t u` as the limit. -/
private theorem pt_prime_region_riemann {a b : ℝ} {lo hi : ℝ → ℝ} {g : ℝ × ℝ → ℝ}
    (ha : 0 < a) (hab : a ≤ b) (hb1 : b ≤ 1)
    (hlo : ContinuousOn lo (Icc a b)) (hhi : ContinuousOn hi (Icc a b))
    (hlo0 : ∀ t ∈ Icc a b, 0 < lo t) (hlohi : ∀ t ∈ Icc a b, lo t ≤ hi t)
    (hhi1 : ∀ t ∈ Icc a b, hi t ≤ 1)
    (hg : ContinuousOn g {x : ℝ × ℝ | x.1 ∈ Icc a b ∧ x.2 ∈ Icc (lo x.1) (hi x.1)})
    (S : ℕ → Finset (ℕ × ℕ))
    (hclosed : ∀ᶠ N : ℕ in atTop, ∀ q ∈ S N, q.1.Prime ∧ q.2.Prime ∧
      log (q.1 : ℝ) / log N ∈ Icc a b ∧
      log (q.2 : ℝ) / log N ∈ Icc (lo (log (q.1 : ℝ) / log N)) (hi (log (q.1 : ℝ) / log N)))
    (hopen : ∀ᶠ N : ℕ in atTop, ∀ q : ℕ × ℕ, q.1.Prime → q.2.Prime → q.1 < N → q.2 < N →
      q.1.Coprime N → q.2.Coprime N →
      log (q.1 : ℝ) / log N ∈ Ioo a b →
      log (q.2 : ℝ) / log N ∈ Ioo (lo (log (q.1 : ℝ) / log N)) (hi (log (q.1 : ℝ) / log N)) →
      q ∈ S N) :
    Tendsto (fun N : ℕ => ∑ q ∈ S N,
      g (log (q.1 : ℝ) / log N, log (q.2 : ℝ) / log N) / ((q.1 : ℝ) * q.2)) atTop
      (𝓝 (∫ t in a..b, ∫ u in lo t..hi t, g (t, u) / (t * u))) := by
  have hA := pt_open_region_riemann ha hab hb1 hlo hhi hlo0 hlohi hhi1 hg
  have hB := pt_region_boundary_negligible ha hab hb1 hlo hhi hlo0 hlohi hhi1 hg S hclosed hopen
  have h := hA.add hB
  simpa only [add_sub_cancel, add_zero] using h

/-! ## The inner integral, Wu page 41 -/

/-- Partial fractions: the integral of 1 over u times c minus u from s to c/2 is
log of c minus s over s, divided by c. -/
private theorem pt_inner_integral {c s : ℝ} (hs : 0 < s) (hsc : s ≤ c / 2) :
    ∫ u in s..c / 2, 1 / ((c - u) * u) = log ((c - s) / s) / c := by
  have hc : 0 < c := by linarith
  have key : ∀ u ∈ uIcc s (c / 2), 1 / ((c - u) * u) = (1 / c) * (u⁻¹ + (c - u)⁻¹) := by
    intro u hu
    rw [uIcc_of_le hsc] at hu
    have hu0 : 0 < u := by linarith [hu.1]
    have hcu : 0 < c - u := by linarith [hu.2]
    field_simp
    ring
  have hi1 : IntervalIntegrable (fun u : ℝ => u⁻¹) MeasureTheory.volume s (c / 2) := by
    apply ContinuousOn.intervalIntegrable
    apply ContinuousOn.inv₀ continuousOn_id
    intro u hu
    rw [uIcc_of_le hsc] at hu
    exact (by linarith [hu.1] : (0:ℝ) < u).ne'
  have hi2 : IntervalIntegrable (fun u : ℝ => (c - u)⁻¹) MeasureTheory.volume s (c / 2) := by
    apply ContinuousOn.intervalIntegrable
    apply ContinuousOn.inv₀ (continuousOn_const.sub continuousOn_id)
    intro u hu
    rw [uIcc_of_le hsc] at hu
    exact (by linarith [hu.2] : (0:ℝ) < c - u).ne'
  have h1 : ∫ u in s..c / 2, u⁻¹ = log ((c / 2) / s) := integral_inv_of_pos hs (by linarith)
  have h2 : ∫ u in s..c / 2, (c - u)⁻¹ = log ((c - s) / (c - c / 2)) := by
    have := intervalIntegral.integral_comp_sub_left (fun x : ℝ => x⁻¹) c (a := s) (b := c / 2)
    rw [this]
    exact integral_inv_of_pos (by linarith) (by linarith)
  rw [intervalIntegral.integral_congr key, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_add hi1 hi2, h1, h2,
    ← log_mul (by positivity) (by have : 0 < c - s := by linarith
                                  have : 0 < c - c / 2 := by linarith
                                  positivity)]
  rw [one_div_mul_eq_div]
  have hcc : c - c / 2 ≠ 0 := by
    have : 0 < c - c / 2 := by linarith
    exact this.ne'
  congr 2
  field_simp
  ring

/-- The inner integral of Wu page 41 in the coordinates of the F9 integrand:
for t below 1 minus 2 sigma1, the u integral from sigma1 to 1 minus t over 2 of
1 over 1 minus t minus u, times t u, is log of 1/sigma1 minus 1 minus t/sigma1
divided by t times 1 minus t. -/
private theorem pt_inner_F9 {t : ℝ} (ht : 0 < t) (ht2 : t ≤ 1 - 2 * sigma1) (K : ℝ) :
    ∫ u in sigma1..(1 - t) / 2, K / (1 - t - u) / (t * u) =
      K * log (1 / sigma1 - 1 - t / sigma1) / (t * (1 - t)) := by
  have hs : (0 : ℝ) < sigma1 := by norm_num [sigma1]
  have hsc : sigma1 ≤ (1 - t) / 2 := by linarith
  have h := pt_inner_integral (c := 1 - t) hs hsc
  have hfun : (fun u : ℝ => K / (1 - t - u) / (t * u)) =
      fun u => (K / t) * (1 / ((1 - t - u) * u)) := by
    funext u
    simp only [div_eq_mul_inv, mul_inv, one_mul]
    ring
  rw [hfun, intervalIntegral.integral_const_mul, h]
  have h1t : (1 : ℝ) - t ≠ 0 := by
    have : (0 : ℝ) < 1 - t := by linarith
    exact this.ne'
  rw [show (1 - t - sigma1) / sigma1 = 1 / sigma1 - 1 - t / sigma1 by field_simp; ring]
  field_simp

/-! ## Coordinate translations, N at least 2 -/

private theorem pt_rpow_le_iff {N p : ℕ} (hN : 2 ≤ N) (hp : 0 < p) (σ : ℝ) :
    (N : ℝ) ^ σ ≤ p ↔ σ ≤ log (p : ℝ) / log N := by
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hL : 0 < log (N : ℝ) := log_pos (by exact_mod_cast (by omega : 1 < N))
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp
  rw [le_div_iff₀ hL, rpow_def_of_pos hN0, ← le_log_iff_exp_le hp0, mul_comm]

private theorem pt_lt_rpow_iff {N p : ℕ} (hN : 2 ≤ N) (hp : 0 < p) (σ : ℝ) :
    (p : ℝ) < (N : ℝ) ^ σ ↔ log (p : ℝ) / log N < σ := by
  rw [← not_le, pt_rpow_le_iff hN hp σ, not_le]

private theorem pt_le_rpow_iff {N p : ℕ} (hN : 2 ≤ N) (hp : 0 < p) (σ : ℝ) :
    (p : ℝ) ≤ (N : ℝ) ^ σ ↔ log (p : ℝ) / log N ≤ σ := by
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hL : 0 < log (N : ℝ) := log_pos (by exact_mod_cast (by omega : 1 < N))
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp
  rw [div_le_iff₀ hL, rpow_def_of_pos hN0, ← log_le_iff_le_exp hp0, mul_comm]

private theorem pt_lt_sqrt_iff {N p q : ℕ} (hN : 2 ≤ N) (hp : 0 < p) (hq : 0 < q) :
    (q : ℝ) < sqrt ((N : ℝ) / p) ↔
      log (q : ℝ) / log N < (1 - log (p : ℝ) / log N) / 2 := by
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hL : 0 < log (N : ℝ) := log_pos (by exact_mod_cast (by omega : 1 < N))
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp
  have hq0 : (0 : ℝ) < q := by exact_mod_cast hq
  rw [lt_sqrt hq0.le, lt_div_iff₀ hp0, ← log_lt_log_iff (by positivity) hN0,
    log_mul (by positivity) hp0.ne', log_pow]
  rw [show (1 - log (p : ℝ) / log N) / 2 = (log N - log p) / (2 * log N) by
    field_simp]
  rw [lt_div_iff₀ (by positivity)]
  rw [div_mul_eq_mul_div, div_lt_iff₀ hL]
  push_cast
  constructor <;> intro h <;> nlinarith

/-- Membership in `refinedPairs` in the coordinates t and u. -/
private theorem pt_mem_refinedPairs {N : ℕ} (hN : 2 ≤ N) (q : ℕ × ℕ) :
    q ∈ refinedPairs N ↔ q.1 < N ∧ q.2 < N ∧ q.1.Prime ∧ q.2.Prime ∧
      q.1.Coprime N ∧ q.2.Coprime N ∧
      kappa1 ≤ log (q.1 : ℝ) / log N ∧ log (q.1 : ℝ) / log N < sigma1 ∧
      sigma1 ≤ log (q.2 : ℝ) / log N ∧
      log (q.2 : ℝ) / log N < (1 - log (q.1 : ℝ) / log N) / 2 := by
  unfold refinedPairs Wu08Sum.P2
  simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range]
  constructor
  · rintro ⟨⟨h1, h2⟩, hp, hq, hc1, hc2, a1, a2, a3, a4⟩
    have hp0 := hp.pos
    have hq0 := hq.pos
    exact ⟨h1, h2, hp, hq, hc1, hc2, (pt_rpow_le_iff hN hp0 _).1 a1,
      (pt_lt_rpow_iff hN hp0 _).1 a2, (pt_rpow_le_iff hN hq0 _).1 a3,
      (pt_lt_sqrt_iff hN hp0 hq0).1 a4⟩
  · rintro ⟨h1, h2, hp, hq, hc1, hc2, a1, a2, a3, a4⟩
    have hp0 := hp.pos
    have hq0 := hq.pos
    exact ⟨⟨h1, h2⟩, hp, hq, hc1, hc2, (pt_rpow_le_iff hN hp0 _).2 a1,
      (pt_lt_rpow_iff hN hp0 _).2 a2, (pt_rpow_le_iff hN hq0 _).2 a3,
      (pt_lt_sqrt_iff hN hp0 hq0).2 a4⟩

/-- The summand identity: log N over p q log of N over p q is 1 over p q times
1 minus t minus u. -/
private theorem pt_summand {N : ℕ} (hN : 2 ≤ N) (p q : ℕ) (hp : 0 < p) (hq : 0 < q) (w : ℝ) :
    log N * (w / (((p : ℝ) * q) * log ((N : ℝ) / ((p : ℝ) * q)))) =
      w / (1 - log (p : ℝ) / log N - log (q : ℝ) / log N) / ((p : ℝ) * q) := by
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hL : 0 < log (N : ℝ) := log_pos (by exact_mod_cast (by omega : 1 < N))
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp
  have hq0 : (0 : ℝ) < q := by exact_mod_cast hq
  rw [log_div hN0.ne' (by positivity), log_mul hp0.ne' hq0.ne']
  rw [show 1 - log (p : ℝ) / log N - log (q : ℝ) / log N =
    (log N - log p - log q) / log N by field_simp]
  rw [div_div_eq_mul_div]
  simp only [div_eq_mul_inv, mul_inv]
  ring

/-! ## The two targets -/

/-- Statement identical to `pair_low_tendsto`, Wu 2004 page 41 equation 10.12, F9
first integral, proved from the LEAF `pt_prime_region_riemann`. -/
private theorem pair_low_tendsto_proved :
    Tendsto (fun N : ℕ => log N *
      ∑ q ∈ (refinedPairs N).filter (fun q => (q.1 : ℝ) ≤ (N : ℝ) ^ (1 / 10 : ℝ)),
        refinedWeight N q.1 / (((q.1 : ℝ) * q.2) * log ((N : ℝ) / ((q.1 : ℝ) * q.2))))
      atTop (𝓝 (36 / 5 * ∫ t in kappa1..(1 / 10 : ℝ),
        log (1 / sigma1 - 1 - t / sigma1) / (t * (1 - t) ^ 2))) := by
  have hk : (0 : ℝ) < kappa1 := by norm_num [kappa1]
  have hab : kappa1 ≤ (1 / 10 : ℝ) := by norm_num [kappa1]
  have hs0 : (0 : ℝ) < sigma1 := by norm_num [sigma1]
  have hs1 : (1 / 10 : ℝ) < sigma1 := by norm_num [sigma1]
  have hst : (1 / 10 : ℝ) ≤ 1 - 2 * sigma1 := by norm_num [sigma1]
  let g : ℝ × ℝ → ℝ := fun x => 36 / 5 / (1 - x.1) / (1 - x.1 - x.2)
  have hg : ContinuousOn g {x : ℝ × ℝ | x.1 ∈ Icc kappa1 (1 / 10) ∧
      x.2 ∈ Icc ((fun _ => sigma1) x.1) ((fun t : ℝ => (1 - t) / 2) x.1)} := by
    apply ContinuousOn.div
    · apply ContinuousOn.div continuousOn_const
      · exact (continuousOn_const.sub continuous_fst.continuousOn)
      · intro x hx
        have := hx.1.2
        linarith
    · exact (continuousOn_const.sub continuous_fst.continuousOn).sub continuous_snd.continuousOn
    · intro x hx
      have h1 := hx.1.2
      have h2 := hx.2.2
      try simp only at h1 h2
      linarith
  have hR := pt_prime_region_riemann (a := kappa1) (b := 1 / 10) (lo := fun _ => sigma1)
    (hi := fun t => (1 - t) / 2) (g := g) hk hab (by norm_num) continuousOn_const
    ((continuousOn_const.sub continuousOn_id).div_const 2)
    (fun _ _ => hs0) (fun t ht => by linarith [ht.2])
    (fun t ht => by linarith [ht.1]) hg
    (fun N => (refinedPairs N).filter (fun q => (q.1 : ℝ) ≤ (N : ℝ) ^ (1 / 10 : ℝ)))
    (by
      filter_upwards [eventually_ge_atTop 2] with N hN q hq
      rw [Finset.mem_filter, pt_mem_refinedPairs hN] at hq
      obtain ⟨⟨_, _, hp, hq', _, _, a1, _, a3, a4⟩, h10⟩ := hq
      exact ⟨hp, hq', ⟨a1, (pt_le_rpow_iff hN hp.pos _).1 h10⟩, ⟨a3, a4.le⟩⟩)
    (by
      filter_upwards [eventually_ge_atTop 2] with N hN q hp hq h1 h2 hc1 hc2 ht hu
      rw [Finset.mem_filter, pt_mem_refinedPairs hN]
      exact ⟨⟨h1, h2, hp, hq, hc1, hc2, ht.1.le, by linarith [ht.2], hu.1.le, hu.2⟩,
        (pt_le_rpow_iff hN hp.pos _).2 ht.2.le⟩)
  have hI : (∫ t in kappa1..(1 / 10 : ℝ), ∫ u in (fun _ => sigma1) t..(fun t : ℝ => (1 - t) / 2) t,
      g (t, u) / (t * u)) = 36 / 5 * ∫ t in kappa1..(1 / 10 : ℝ),
        log (1 / sigma1 - 1 - t / sigma1) / (t * (1 - t) ^ 2) := by
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro t ht
    rw [uIcc_of_le hab] at ht
    have ht0 : 0 < t := by linarith [ht.1]
    have ht1 : (1 : ℝ) - t ≠ 0 := by
      have : (0 : ℝ) < 1 - t := by linarith [ht.2]
      exact this.ne'
    simp only [g]
    rw [pt_inner_F9 ht0 (by linarith [ht.2])]
    field_simp
  rw [hI] at hR
  refine hR.congr' ?_
  filter_upwards [eventually_ge_atTop 2] with N hN
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro q hq
  have hq2 := hq
  rw [Finset.mem_filter, pt_mem_refinedPairs hN] at hq2
  obtain ⟨⟨_, _, hp, hq', _⟩, h10⟩ := hq2
  unfold refinedWeight
  rw [if_pos h10, pt_summand hN _ _ hp.pos hq'.pos]

/-- Statement identical to `pair_high_tendsto`, Wu 2004 page 41 equation 10.12, F9
second integral, proved from the LEAF `pt_prime_region_riemann`. -/
private theorem pair_high_tendsto_proved :
    Tendsto (fun N : ℕ => log N *
      ∑ q ∈ (refinedPairs N).filter (fun q => ¬ (q.1 : ℝ) ≤ (N : ℝ) ^ (1 / 10 : ℝ)),
        refinedWeight N q.1 / (((q.1 : ℝ) * q.2) * log ((N : ℝ) / ((q.1 : ℝ) * q.2))))
      atTop (𝓝 (8 * ∫ t in (1 / 10 : ℝ)..sigma1,
        log (1 / sigma1 - 1 - t / sigma1) / (t * (1 - t)))) := by
  have hk : (0 : ℝ) < kappa1 := by norm_num [kappa1]
  have hk10 : kappa1 < (1 / 10 : ℝ) := by norm_num [kappa1]
  have hs0 : (0 : ℝ) < sigma1 := by norm_num [sigma1]
  have hs1 : (1 / 10 : ℝ) ≤ sigma1 := by norm_num [sigma1]
  have hst : sigma1 ≤ 1 - 2 * sigma1 := by norm_num [sigma1]
  let g : ℝ × ℝ → ℝ := fun x => 8 / (1 - x.1 - x.2)
  have hg : ContinuousOn g {x : ℝ × ℝ | x.1 ∈ Icc (1 / 10) sigma1 ∧
      x.2 ∈ Icc ((fun _ => sigma1) x.1) ((fun t : ℝ => (1 - t) / 2) x.1)} := by
    apply ContinuousOn.div continuousOn_const
    · exact (continuousOn_const.sub continuous_fst.continuousOn).sub continuous_snd.continuousOn
    · intro x hx
      have h1 := hx.1.2
      have h2 := hx.2.2
      try simp only at h1 h2
      linarith
  have hR := pt_prime_region_riemann (a := 1 / 10) (b := sigma1) (lo := fun _ => sigma1)
    (hi := fun t => (1 - t) / 2) (g := g) (by norm_num) hs1 (by norm_num [sigma1])
    continuousOn_const ((continuousOn_const.sub continuousOn_id).div_const 2)
    (fun _ _ => hs0) (fun t ht => by linarith [ht.2])
    (fun t ht => by linarith [ht.1]) hg
    (fun N => (refinedPairs N).filter (fun q => ¬ (q.1 : ℝ) ≤ (N : ℝ) ^ (1 / 10 : ℝ)))
    (by
      filter_upwards [eventually_ge_atTop 2] with N hN q hq
      rw [Finset.mem_filter, pt_mem_refinedPairs hN] at hq
      obtain ⟨⟨_, _, hp, hq', _, _, _, a2, a3, a4⟩, h10⟩ := hq
      rw [pt_le_rpow_iff hN hp.pos, not_le] at h10
      exact ⟨hp, hq', ⟨h10.le, a2.le⟩, ⟨a3, a4.le⟩⟩)
    (by
      filter_upwards [eventually_ge_atTop 2] with N hN q hp hq h1 h2 hc1 hc2 ht hu
      rw [Finset.mem_filter, pt_mem_refinedPairs hN, pt_le_rpow_iff hN hp.pos, not_le]
      exact ⟨⟨h1, h2, hp, hq, hc1, hc2, by linarith [ht.1], ht.2, hu.1.le, hu.2⟩, ht.1⟩)
  have hI : (∫ t in (1 / 10 : ℝ)..sigma1, ∫ u in (fun _ => sigma1) t..(fun t : ℝ => (1 - t) / 2) t,
      g (t, u) / (t * u)) = 8 * ∫ t in (1 / 10 : ℝ)..sigma1,
        log (1 / sigma1 - 1 - t / sigma1) / (t * (1 - t)) := by
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro t ht
    rw [uIcc_of_le hs1] at ht
    have ht0 : 0 < t := by linarith [ht.1]
    simp only [g]
    rw [pt_inner_F9 ht0 (by linarith [ht.2])]
    ring
  rw [hI] at hR
  refine hR.congr' ?_
  filter_upwards [eventually_ge_atTop 2] with N hN
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro q hq
  have hq2 := hq
  rw [Finset.mem_filter, pt_mem_refinedPairs hN] at hq2
  obtain ⟨⟨_, _, hp, hq', _⟩, h10⟩ := hq2
  unfold refinedWeight
  rw [if_neg h10, pt_summand hN _ _ hp.pos hq'.pos]




/-- LEAF: Wu 2004 page 41 equation 10.12, F9 first integral: prime partial
summation over `N^kappa1 ≤ p1 ≤ N^(1/10)`, `N^sigma1 ≤ p2 < (N/p1)^(1/2)`;
the inner `p2` sum gives `log(1/σ1 - 1 - t/σ1) / (1 - t)`. Class HARD. -/
theorem pair_low_tendsto :
    Tendsto (fun N : ℕ => log N *
      ∑ q ∈ (refinedPairs N).filter (fun q => (q.1 : ℝ) ≤ (N : ℝ) ^ (1 / 10 : ℝ)),
        refinedWeight N q.1 / (((q.1 : ℝ) * q.2) * log ((N : ℝ) / ((q.1 : ℝ) * q.2))))
      atTop (𝓝 (36 / 5 * ∫ t in kappa1..(1 / 10 : ℝ),
        log (1 / sigma1 - 1 - t / sigma1) / (t * (1 - t) ^ 2))) := pair_low_tendsto_proved

/-- LEAF: Wu 2004 page 41 equation 10.12, F9 second integral, first prime
above `N^(1/10)` with weight eight. Class HARD. -/
theorem pair_high_tendsto :
    Tendsto (fun N : ℕ => log N *
      ∑ q ∈ (refinedPairs N).filter (fun q => ¬ (q.1 : ℝ) ≤ (N : ℝ) ^ (1 / 10 : ℝ)),
        refinedWeight N q.1 / (((q.1 : ℝ) * q.2) * log ((N : ℝ) / ((q.1 : ℝ) * q.2))))
      atTop (𝓝 (8 * ∫ t in (1 / 10 : ℝ)..sigma1,
        log (1 / sigma1 - 1 - t / sigma1) / (t * (1 - t)))) := pair_high_tendsto_proved

/-- LEAF: Wu 2004 page 41 equation 10.12, F13 first fourfold integral over
`kappa1 ≤ t1 ≤ 1/10`, prime partial summation in four variables with the
Buchstab factor, continuous on the range of Lemma 2.10. Class HARD. -/
theorem quad13_low_tendsto (ω : ℝ → ℝ) (hω : IsBuchstab ω) :
    Tendsto (fun N : ℕ => log N *
      ∑ q ∈ (refinedQuads N 10).filter (fun q => (q.1 : ℝ) ≤ (N : ℝ) ^ (1 / 10 : ℝ)),
        refinedWeight N q.1 * ω (log ((N : ℝ) / quadProduct q) / log q.2.1) /
          (quadProduct q * log q.2.1))
      atTop (𝓝 (36 / 5 * fourfold ω (fun _ => kappa2) kappa1 (1 / 10) id
        (fun t => t * (1 - t)))) := quad13_low_tendsto_proved ω hω

/-- LEAF: Wu 2004 page 41 equation 10.12, F13 second fourfold integral over
`1/10 < t1 < kappa2` with weight eight. Class HARD. -/
theorem quad13_high_tendsto (ω : ℝ → ℝ) (hω : IsBuchstab ω) :
    Tendsto (fun N : ℕ => log N *
      ∑ q ∈ (refinedQuads N 10).filter (fun q => ¬ (q.1 : ℝ) ≤ (N : ℝ) ^ (1 / 10 : ℝ)),
        refinedWeight N q.1 * ω (log ((N : ℝ) / quadProduct q) / log q.2.1) /
          (quadProduct q * log q.2.1))
      atTop (𝓝 (8 * fourfold ω (fun _ => kappa2) (1 / 10) kappa2 id id)) := quad13_high_tendsto_proved ω hω

/-- LEAF: Wu 2004 page 41 equation 10.12, F14 first fourfold integral over
`kappa1 ≤ t1 ≤ 1/10`, with `kappa2 ≤ t4 < 1/2 - 2 kappa1 - t3`. Class HARD. -/
theorem quad14_low_tendsto (ω : ℝ → ℝ) (hω : IsBuchstab ω) :
    Tendsto (fun N : ℕ => log N *
      ∑ q ∈ (refinedQuads N 11).filter (fun q => (q.1 : ℝ) ≤ (N : ℝ) ^ (1 / 10 : ℝ)),
        refinedWeight N q.1 * ω (log ((N : ℝ) / quadProduct q) / log q.2.1) /
          (quadProduct q * log q.2.1))
      atTop (𝓝 (36 / 5 * fourfold ω (fun t => 1 / 2 - 2 * kappa1 - t) kappa1 (1 / 10)
        (fun _ => kappa2) (fun t => t * (1 - t)))) := quad14_low_tendsto_proved ω hω

/-- LEAF: Wu 2004 page 41 equation 10.12, F14 second fourfold integral over
`1/10 < t1 < kappa2` with weight eight. Class HARD. -/
theorem quad14_high_tendsto (ω : ℝ → ℝ) (hω : IsBuchstab ω) :
    Tendsto (fun N : ℕ => log N *
      ∑ q ∈ (refinedQuads N 11).filter (fun q => ¬ (q.1 : ℝ) ≤ (N : ℝ) ^ (1 / 10 : ℝ)),
        refinedWeight N q.1 * ω (log ((N : ℝ) / quadProduct q) / log q.2.1) /
          (quadProduct q * log q.2.1))
      atTop (𝓝 (8 * fourfold ω (fun t => 1 / 2 - 2 * kappa1 - t) (1 / 10) kappa2
        (fun _ => kappa2) id)) := quad14_high_tendsto_proved ω hω

/-- Glue: two limits of the split pieces give the limit of the whole sum
along the even filter. -/
theorem split_tendsto {α : Type*} (s : ℕ → Finset α) (p : ℕ → α → Prop)
    [∀ N, DecidablePred (p N)] (g : ℕ → α → ℝ) (A B : ℝ)
    (hlo : Tendsto (fun N : ℕ => log N * ∑ x ∈ (s N).filter (p N), g N x) atTop (𝓝 A))
    (hhi : Tendsto (fun N : ℕ => log N * ∑ x ∈ (s N).filter (fun x => ¬ p N x), g N x)
      atTop (𝓝 B)) :
    Tendsto (fun N : ℕ => log N * ∑ x ∈ s N, g N x) evenAtTop (𝓝 (A + B)) := by
  have h : evenAtTop ≤ atTop := inf_le_left
  refine ((hlo.add hhi).mono_left h).congr' (Eventually.of_forall fun N => ?_)
  simp only
  rw [← mul_add, sum_filter_add_sum_filter_not]

/-- The exact statement of `refined_sum_tendsto`, assembled from the six LEAFs.
CONDITIONAL ON the LEAFs above. -/
theorem refined_sum_tendsto_of_leaves (F f ω : ℝ → ℝ) (hω : IsBuchstab ω) :
    ∀ i : Fin 12, i ∈ ({8, 10, 11} : Finset (Fin 12)) →
      Tendsto (fun N : ℕ => log N * refinedSum ω N i) evenAtTop
        (𝓝 (integralTerms F f ω i)) := by
  intro i hi
  simp only [Finset.mem_insert, Finset.mem_singleton] at hi
  rcases hi with rfl | rfl | rfl
  · have h := split_tendsto _ _ _ _ _ pair_low_tendsto pair_high_tendsto
    unfold refinedSum
    simp only [if_pos rfl]
    exact h
  · have h := split_tendsto _ _ _ _ _ (quad13_low_tendsto ω hω) (quad13_high_tendsto ω hω)
    unfold refinedSum
    simp only [show (10 : Fin 12) ≠ 8 by decide, ↓reduceIte]
    exact h
  · have h := split_tendsto _ _ _ _ _ (quad14_low_tendsto ω hω) (quad14_high_tendsto ω hω)
    unfold refinedSum
    simp only [show (11 : Fin 12) ≠ 8 by decide, ↓reduceIte]
    exact h

end LeanLab.ChenDoubleSieve.Task349.SplitSum
