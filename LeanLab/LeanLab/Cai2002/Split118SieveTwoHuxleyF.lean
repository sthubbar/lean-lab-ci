/-
Split118SieveTwoHuxleyF: the MEDIUM LEAF leaf118TwoHB_mertens_riemann_unif of
Split118SieveTwoHuxleyE.lean split into its number theory and its real analysis, Cai 2002, P0044,
pages 603 to 604, display 4.13. ROUTE BURST S9 burst-20261210, KEEP GOING.
* leaf118TwoHF_cell, EASY: Mertens on cells, the sum of 1/p over primes p in [N^u, N^v) is
  log (v/u) up to η for large N, uniformly in b0 ≤ u ≤ v ≤ b1, from mertens2_block of
  AlmostPrimes/Decomp1528b.lean.
* leaf118TwoHF_riemann, MEDIUM: no prime in it; weighted points t_p in [b0, b1) whose mass on every
  cell [u, v) is log (v/u) up to η give, for F continuous on [a0, a1] × [b0, b1], a weighted sum of
  F (a, t_p) over t_p < β' at most the integral of F(a, b)/b over [b0, β'] plus δ, once η is small.
* huxF_rpow_le_iff and huxF_lt_rpow_iff, PROVED: N^u ≤ p iff u ≤ log p / log N, and the strict form.
* leaf118TwoHB_mertens_riemann_unif_of_split, PROVED from the two LEAFs: the exact statement.
No new definition. AI wrote the Lean code. Binary Goldbach is open.
-/
import LeanLab.Cai2002.Split118SieveTwoHuxleyE

open Finset Real
noncomputable section
namespace LeanLab.Cai2002

/-- LEAF: Cai 2002 page 604, display 4.13, Mertens' second theorem on cells: for
0 < b0 ≤ b1 < 1 and η > 0, for large N and all b0 ≤ u ≤ v ≤ b1, the sum of 1/p over primes p in
[N^u, N^v) differs from log (v / u) by at most η.
Class EASY: mertens2_block of AlmostPrimes/Decomp1528b.lean with y just below N^u and x just
below N^v, the boundary primes contributing at most 2 N^(-b0). -/
theorem leaf118TwoHF_cell (b0 b1 : ℝ) (hb0 : 0 < b0) (hb1 : b1 < 1) (η : ℝ) (hη : 0 < η) :
    ∃ N0 : ℕ, ∀ N : ℕ, N0 ≤ N → ∀ u v : ℝ, b0 ≤ u → u ≤ v → v ≤ b1 →
      |∑ p ∈ (range (N + 1)).filter (fun p : ℕ => p.Prime ∧ (N : ℝ) ^ u ≤ (p : ℝ) ∧
          (p : ℝ) < (N : ℝ) ^ v), 1 / (p : ℝ) - Real.log (v / u)| ≤ η := by
  sorry

/-- LEAF: Cai 2002 page 604, display 4.13, the Riemann sum step with no prime in it: for F
continuous on [a0, a1] × [b0, b1], 0 < b0 < b1, and δ > 0 there is η > 0 such that for every
finite family of points t_p in [b0, b1) with weights w_p ≥ 0 whose mass on every cell [u, v),
b0 ≤ u ≤ v ≤ b1, is log (v / u) up to η, the sum of w_p F (a, t_p) over t_p < β' is at most the
integral of F(a, b)/b over [b0, β'] plus δ, for all a in [a0, a1] and β' in [b0, b1].
Class MEDIUM: a partition of [b0, b1] of mesh below the modulus of uniform continuity of F, and
upper Riemann sums for F(a, b)/b. -/
theorem leaf118TwoHF_riemann (F : ℝ × ℝ → ℝ) (a0 a1 b0 b1 : ℝ) (hb0 : 0 < b0) (hb01 : b0 < b1)
    (hF : ContinuousOn F (Set.Icc a0 a1 ×ˢ Set.Icc b0 b1)) (δ : ℝ) (hδ : 0 < δ) :
    ∃ η : ℝ, 0 < η ∧ ∀ (S : Finset ℕ) (t w : ℕ → ℝ),
      (∀ p ∈ S, b0 ≤ t p ∧ t p < b1) → (∀ p ∈ S, 0 ≤ w p) →
      (∀ u v : ℝ, b0 ≤ u → u ≤ v → v ≤ b1 →
        |∑ p ∈ S.filter (fun p => u ≤ t p ∧ t p < v), w p - Real.log (v / u)| ≤ η) →
      ∀ a ∈ Set.Icc a0 a1, ∀ β' ∈ Set.Icc b0 b1,
        ∑ p ∈ S.filter (fun p => t p < β'), w p * F (a, t p) ≤
          (∫ b in b0..β', F (a, b) / b) + δ := by
  sorry

/-- N^u ≤ p iff u ≤ log p / log N, for N ≥ 2 and p > 0. PROVED. -/
theorem huxF_rpow_le_iff (N p : ℕ) (hN : 2 ≤ N) (hp : 0 < p) (u : ℝ) :
    (N : ℝ) ^ u ≤ (p : ℝ) ↔ u ≤ Real.log p / Real.log N := by
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp
  have hL : 0 < Real.log N := Real.log_pos (by exact_mod_cast (show 1 < N by omega))
  rw [← Real.log_le_log_iff (by positivity) hp0, Real.log_rpow hN0, le_div_iff₀ hL]

/-- p < N^v iff log p / log N < v, for N ≥ 2 and p > 0. PROVED. -/
theorem huxF_lt_rpow_iff (N p : ℕ) (hN : 2 ≤ N) (hp : 0 < p) (v : ℝ) :
    (p : ℝ) < (N : ℝ) ^ v ↔ Real.log p / Real.log N < v := by
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp
  have hL : 0 < Real.log N := Real.log_pos (by exact_mod_cast (show 1 < N by omega))
  rw [← Real.log_lt_log_iff hp0 (by positivity), Real.log_rpow hN0, div_lt_iff₀ hL]

/-- The exact statement of leaf118TwoHB_mertens_riemann_unif, PROVED from leaf118TwoHF_cell and
leaf118TwoHF_riemann with S the primes in [N^b0, N^b1), t_p = log p / log N and w_p = 1/p. -/
theorem leaf118TwoHB_mertens_riemann_unif_of_split (F : ℝ × ℝ → ℝ) (a0 a1 b0 b1 : ℝ)
    (hb0 : 0 < b0) (hb01 : b0 < b1) (hb1 : b1 < 1)
    (hF : ContinuousOn F (Set.Icc a0 a1 ×ˢ Set.Icc b0 b1)) (δ : ℝ) (hδ : 0 < δ) :
    ∃ N0 : ℕ, ∀ N : ℕ, N0 ≤ N → ∀ a ∈ Set.Icc a0 a1, ∀ β' ∈ Set.Icc b0 b1,
      ∑ p ∈ (range (N + 1)).filter (fun p : ℕ => p.Prime ∧ (N : ℝ) ^ b0 ≤ (p : ℝ) ∧
          (p : ℝ) < (N : ℝ) ^ β'),
        (1 / (p : ℝ)) * F (a, Real.log p / Real.log N) ≤ (∫ b in b0..β', F (a, b) / b) + δ := by
  obtain ⟨η, hη, hR⟩ := leaf118TwoHF_riemann F a0 a1 b0 b1 hb0 hb01 hF δ hδ
  obtain ⟨N1, hC⟩ := leaf118TwoHF_cell b0 b1 hb0 hb1 η hη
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

/-- Check, not a new statement: same type as the LEAF of Split118SieveTwoHuxleyE.lean. -/
example : (type_of% @leaf118TwoHB_mertens_riemann_unif) =
    (type_of% @leaf118TwoHB_mertens_riemann_unif_of_split) := rfl

end LeanLab.Cai2002

#print axioms LeanLab.Cai2002.huxF_rpow_le_iff
#print axioms LeanLab.Cai2002.huxF_lt_rpow_iff
#print axioms LeanLab.Cai2002.leaf118TwoHB_mertens_riemann_unif_of_split
