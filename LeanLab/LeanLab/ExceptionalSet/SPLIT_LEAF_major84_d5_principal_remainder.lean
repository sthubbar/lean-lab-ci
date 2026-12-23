/-
Split of LEAF_major84_d5_principal_remainder of ExceptionalSet/SPLIT_LEAF_major84_d5_upper_bound.
The principal remainder is decomposed into the principal arc integral and the remaining
major arc integral, and the principal filtered sums are reduced to their single-modulus
double integrals. The two regional estimates are bounded separately and recombined
through the triangle inequality for the complex norm.
-/
import LeanLab.ExceptionalSet.SPLIT_LEAF_major84_d5_upper_bound

namespace LeanLab.ExceptionalSet.SplitS5LuZeros
open LeanLab.ExceptionalSet
open LeanLab.ExceptionalSet.Lu2010Assembly
open LeanLab.ExceptionalSet.Lu2010Formula63
open LeanLab.ExceptionalSet.Lu2010ZeroIntegral
open LeanLab.ExceptionalSet.Lu2010Arcs
open LeanLab.ExceptionalSet.Lu2010Eq63
open Filter MeasureTheory Topology Finset Real

attribute [local instance] Classical.propDecidable

/-- LEAF: reduction of the principal modulus part of the main term. Filtering the modulus
interval by q = 1 leaves the single modulus q = 1, where the only reduced residue is
h = 0 and the arithmetic factor is one, so the filtered double sum equals the single
double integral over the principal interval with phase e(-k z). This is the algebraic
simplification of the principal main-term sum. -/
theorem LEAF_major84_d5_principal_d3_reduce (N k : ℕ) :
    (∑ q ∈ (Finset.Icc 1 ⌊PP N⌋₊).filter (fun q => q = 1),
        ∑ h ∈ (Finset.range q).filter (fun h => Nat.Coprime h q),
          ∫ z in (-1 / (q * Lu2010Orth.QQ N))..(1 / (q * Lu2010Orth.QQ N)),
            ∫ t in aa N..bb N,
              (ArithmeticFunction.moebius q : ℂ) ^ 2 / (q.totient : ℂ) ^ 2 *
                (∑ n ∈ Finset.Ioc ⌊t * dd N⌋₊ ⌊t * dd N + dd N⌋₊, Lu2010Orth.ee (n * z)) *
                (∑ m ∈ Finset.Ioc ⌊(N : ℝ) - t * dd N - dd N⌋₊ ⌊(N : ℝ) - t * dd N⌋₊,
                  Lu2010Orth.ee (m * z)) *
                Lu2010Orth.ee (-(k : ℝ) * ((h : ℝ) / q + z))) =
      (∫ z in (-1 / Lu2010Orth.QQ N)..(1 / Lu2010Orth.QQ N),
        ∫ t in aa N..bb N,
          (∑ n ∈ Finset.Ioc ⌊t * dd N⌋₊ ⌊t * dd N + dd N⌋₊, Lu2010Orth.ee (n * z)) *
            (∑ m ∈ Finset.Ioc ⌊(N : ℝ) - t * dd N - dd N⌋₊ ⌊(N : ℝ) - t * dd N⌋₊,
              Lu2010Orth.ee (m * z)) *
            Lu2010Orth.ee (-(k : ℝ) * z)) := by
  rcases Nat.eq_zero_or_pos N with hN | hN
  · subst hN
    have hPP0 : ⌊PP 0⌋₊ = 0 := by
      have h : PP 0 = 0 := by
        unfold PP
        rw [show ((0 : ℕ) : ℝ) = 0 by norm_num]
        exact Real.zero_rpow (by unfold c; norm_num)
      rw [h]
      simp
    have hQ0 : Lu2010Orth.QQ 0 = 0 := by
      unfold Lu2010Orth.QQ
      rw [show ((0 : ℕ) : ℝ) = 0 by norm_num]
      exact Real.zero_rpow (by norm_num)
    rw [hPP0, hQ0]
    simp [aa, bb, dd]
  · have hPP1 : 1 ≤ ⌊PP N⌋₊ := by
      apply Nat.one_le_floor_iff _ |>.2
      apply Real.one_le_rpow
      · exact_mod_cast (show 1 ≤ N by omega)
      · unfold c
        norm_num
    have hq : (Finset.Icc 1 ⌊PP N⌋₊).filter (fun q => q = 1) = {1} := by
      ext q
      simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_singleton]
      constructor
      · rintro ⟨⟨h1, h2⟩, rfl⟩; rfl
      · rintro rfl; exact ⟨⟨le_rfl, hPP1⟩, rfl⟩
    have hh : (Finset.range 1).filter (fun h => Nat.Coprime h 1) = {0} := by
      ext h
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_singleton]
      constructor
      · rintro ⟨hlt, _⟩; omega
      · rintro rfl; simp
    rw [hq, Finset.sum_singleton, hh, Finset.sum_singleton]
    simp

/-- LEAF: reduction of the principal modulus part of the double zero term. Filtering the
modulus interval by q = 1 leaves the single modulus q = 1 with reduced residue h = 0,
so the filtered double sum equals the single double integral involving the zero kernel
majorJ N 1 0 over the principal interval with phase e(-k z). This is the algebraic
simplification of the principal zero-term sum. -/
theorem LEAF_major84_d5_principal_d4_reduce (N k : ℕ) :
    (∑ q ∈ (Finset.Icc 1 ⌊PP N⌋₊).filter (fun q => q = 1),
        ∑ h ∈ (Finset.range q).filter (fun h => Nat.Coprime h q),
          ∫ z in (-1 / (q * Lu2010Orth.QQ N))..(1 / (q * Lu2010Orth.QQ N)),
            ∫ t in aa N..bb N,
              majorJ N q h (t * dd N + dd N) (t * dd N) z *
                majorJ N q h (N - t * dd N) (N - t * dd N - dd N) z *
                Lu2010Orth.ee (-(k : ℝ) * ((h : ℝ) / q + z))) =
      (∫ z in (-1 / Lu2010Orth.QQ N)..(1 / Lu2010Orth.QQ N),
        ∫ t in aa N..bb N,
          majorJ N 1 0 (t * dd N + dd N) (t * dd N) z *
            majorJ N 1 0 (N - t * dd N) (N - t * dd N - dd N) z *
            Lu2010Orth.ee (-(k : ℝ) * z)) := by
  rcases Nat.eq_zero_or_pos N with hN | hN
  · subst hN
    have hPP0 : ⌊PP 0⌋₊ = 0 := by
      have h : PP 0 = 0 := by
        unfold PP
        rw [show ((0 : ℕ) : ℝ) = 0 by norm_num]
        exact Real.zero_rpow (by unfold c; norm_num)
      rw [h]
      simp
    have hQ0 : Lu2010Orth.QQ 0 = 0 := by
      unfold Lu2010Orth.QQ
      rw [show ((0 : ℕ) : ℝ) = 0 by norm_num]
      exact Real.zero_rpow (by norm_num)
    rw [hPP0, hQ0]
    simp [aa, bb, dd]
  · have hPP1 : 1 ≤ ⌊PP N⌋₊ := by
      apply Nat.one_le_floor_iff _ |>.2
      apply Real.one_le_rpow
      · exact_mod_cast (show 1 ≤ N by omega)
      · unfold c
        norm_num
    have hq : (Finset.Icc 1 ⌊PP N⌋₊).filter (fun q => q = 1) = {1} := by
      ext q
      simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_singleton]
      constructor
      · rintro ⟨⟨h1, h2⟩, rfl⟩; rfl
      · rintro rfl; exact ⟨⟨le_rfl, hPP1⟩, rfl⟩
    have hh : (Finset.range 1).filter (fun h => Nat.Coprime h 1) = {0} := by
      ext h
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_singleton]
      constructor
      · rintro ⟨hlt, _⟩; omega
      · rintro rfl; simp
    rw [hq, Finset.sum_singleton, hh, Finset.sum_singleton]
    simp

/-- LEAF: additive split of the major arc integral into its principal arc and the rest.
The principal arc is the interval of radius 1 / QQ N around zero, and the remaining
major arcs are its set difference from the whole major arc region. Integrating over the
disjoint union gives the sum of the two restricted integrals. This is the region
decomposition step for the principal remainder. -/
theorem LEAF_major84_d5_principal_arc_split (N k : ℕ) :
    Lu2010Arcs.D1c N k =
      (∫ α in ((Lu2010Arcs.per N ∩ Lu2010Arcs.major N) ∩ Set.Icc (-1 / Lu2010Orth.QQ N) (1 / Lu2010Orth.QQ N)), Lu2010Arcs.F N k α) +
      (∫ α in ((Lu2010Arcs.per N ∩ Lu2010Arcs.major N) \ Set.Icc (-1 / Lu2010Orth.QQ N) (1 / Lu2010Orth.QQ N)), Lu2010Arcs.F N k α) := by
  rcases Nat.eq_zero_or_pos N with hN | hN
  · subst hN
    have hPP0 : ⌊PP 0⌋₊ = 0 := by
      have h : PP 0 = 0 := by
        unfold PP
        rw [show ((0 : ℕ) : ℝ) = 0 by norm_num]
        exact Real.zero_rpow (by unfold c; norm_num)
      rw [h]
      simp
    have hQ0 : Lu2010Orth.QQ 0 = 0 := by
      unfold Lu2010Orth.QQ
      rw [show ((0 : ℕ) : ℝ) = 0 by norm_num]
      exact Real.zero_rpow (by norm_num)
    have hmaj0 : Lu2010Arcs.major 0 = ∅ := by
      unfold Lu2010Arcs.major
      rw [hPP0]
      simp
    simp [Lu2010Arcs.D1c, hmaj0]
  · have hQ : 0 < Lu2010Orth.QQ N :=
      rpow_pos_of_pos (by exact_mod_cast (show 0 < N by omega) : (0 : ℝ) < N) (3 / 4 : ℝ)
    have hint : IntegrableOn (Lu2010Arcs.F N k) (Lu2010Arcs.per N ∩ Lu2010Arcs.major N) := by
      have hIcc : IntegrableOn (Lu2010Arcs.F N k)
          (Set.Icc (-1 / Lu2010Orth.QQ N) (1 - 1 / Lu2010Orth.QQ N)) :=
        (Lu2010Arcs.F_continuous hN k).integrableOn_Icc
      exact hIcc.mono_set (fun x hx => Set.Ioc_subset_Icc_self hx.1)
    unfold Lu2010Arcs.D1c
    exact (integral_inter_add_sdiff (s := Lu2010Arcs.per N ∩ Lu2010Arcs.major N)
      (t := Set.Icc (-1 / Lu2010Orth.QQ N) (1 / Lu2010Orth.QQ N))
      (f := Lu2010Arcs.F N k) measurableSet_Icc hint).symm

/-- LEAF: estimate for the principal arc error. For large N and even k in the window
Win N, the integral over the principal arc minus the single-modulus main-term integral
and the single-modulus zero-term integral has norm at most C times the totient ratio
k / phi(k) times N times (log N)^(-1/2). This is the estimate on the principal arc
region isolated from the whole major arc. -/
theorem LEAF_major84_d5_principal_arc_estimate :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ N0 : ℕ, ∀ N : ℕ, N0 ≤ N → ∀ k ∈ Win N, Even k →
      ‖(∫ α in ((Lu2010Arcs.per N ∩ Lu2010Arcs.major N) ∩ Set.Icc (-1 / Lu2010Orth.QQ N) (1 / Lu2010Orth.QQ N)), Lu2010Arcs.F N k α) -
        (∫ z in (-1 / Lu2010Orth.QQ N)..(1 / Lu2010Orth.QQ N),
        ∫ t in aa N..bb N,
          (∑ n ∈ Finset.Ioc ⌊t * dd N⌋₊ ⌊t * dd N + dd N⌋₊, Lu2010Orth.ee (n * z)) *
            (∑ m ∈ Finset.Ioc ⌊(N : ℝ) - t * dd N - dd N⌋₊ ⌊(N : ℝ) - t * dd N⌋₊,
              Lu2010Orth.ee (m * z)) *
            Lu2010Orth.ee (-(k : ℝ) * z)) -
        (∫ z in (-1 / Lu2010Orth.QQ N)..(1 / Lu2010Orth.QQ N),
        ∫ t in aa N..bb N,
          majorJ N 1 0 (t * dd N + dd N) (t * dd N) z *
            majorJ N 1 0 (N - t * dd N) (N - t * dd N - dd N) z *
            Lu2010Orth.ee (-(k : ℝ) * z))‖ ≤
        C * ((k : ℝ) / (k.totient : ℝ)) * N * (Real.log N) ^ (-(1 / 2) : ℝ) := by
  sorry

/-- LEAF: estimate for the remaining major arc integral. For large N and even k in the
window Win N, the integral over the major arc region outside the principal arc has norm
at most C times the totient ratio k / phi(k) times N times (log N)^(-1/2). This is the
estimate on the complementary region of the major arcs. -/
theorem LEAF_major84_d5_nonprincipal_arc_estimate :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ N0 : ℕ, ∀ N : ℕ, N0 ≤ N → ∀ k ∈ Win N, Even k →
      ‖(∫ α in ((Lu2010Arcs.per N ∩ Lu2010Arcs.major N) \ Set.Icc (-1 / Lu2010Orth.QQ N) (1 / Lu2010Orth.QQ N)), Lu2010Arcs.F N k α)‖ ≤
        C * ((k : ℝ) / (k.totient : ℝ)) * N * (Real.log N) ^ (-(1 / 2) : ℝ) := by
  sorry

/-- ASSEMBLY: the principal remainder bound from the two single-modulus reductions, the
principal arc split, the principal arc estimate, the remaining arc estimate and the
triangle inequality. The constants add, the threshold is the maximum of the two
thresholds, and the two partial bounds combine into the stated bound. -/
theorem LEAF_major84_d5_principal_remainder_split :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ N0 : ℕ, ∀ N : ℕ, N0 ≤ N → ∀ k ∈ Win N, Even k →
      ‖Lu2010Arcs.D1c N k - (∑ q ∈ (Finset.Icc 1 ⌊PP N⌋₊).filter (fun q => q = 1),
        ∑ h ∈ (Finset.range q).filter (fun h => Nat.Coprime h q),
          ∫ z in (-1 / (q * Lu2010Orth.QQ N))..(1 / (q * Lu2010Orth.QQ N)),
            ∫ t in aa N..bb N,
              (ArithmeticFunction.moebius q : ℂ) ^ 2 / (q.totient : ℂ) ^ 2 *
                (∑ n ∈ Finset.Ioc ⌊t * dd N⌋₊ ⌊t * dd N + dd N⌋₊, Lu2010Orth.ee (n * z)) *
                (∑ m ∈ Finset.Ioc ⌊(N : ℝ) - t * dd N - dd N⌋₊ ⌊(N : ℝ) - t * dd N⌋₊,
                  Lu2010Orth.ee (m * z)) *
                Lu2010Orth.ee (-(k : ℝ) * ((h : ℝ) / q + z))) - (∑ q ∈ (Finset.Icc 1 ⌊PP N⌋₊).filter (fun q => q = 1),
        ∑ h ∈ (Finset.range q).filter (fun h => Nat.Coprime h q),
          ∫ z in (-1 / (q * Lu2010Orth.QQ N))..(1 / (q * Lu2010Orth.QQ N)),
            ∫ t in aa N..bb N,
              majorJ N q h (t * dd N + dd N) (t * dd N) z *
                majorJ N q h (N - t * dd N) (N - t * dd N - dd N) z *
                Lu2010Orth.ee (-(k : ℝ) * ((h : ℝ) / q + z)))‖ ≤
        C * ((k : ℝ) / (k.totient : ℝ)) * N * (Real.log N) ^ (-(1 / 2) : ℝ) := by
  obtain ⟨C1, hC1, N1, h1⟩ := LEAF_major84_d5_principal_arc_estimate
  obtain ⟨C2, hC2, N2, h2⟩ := LEAF_major84_d5_nonprincipal_arc_estimate
  refine ⟨C1 + C2, add_nonneg hC1 hC2, max N1 N2, ?_⟩
  intro N hN k hk hke
  have hN1 : N1 ≤ N := le_trans (le_max_left _ _) hN
  have hN2 : N2 ≤ N := le_trans (le_max_right _ _) hN
  let Q3 : ℂ := (∫ z in (-1 / Lu2010Orth.QQ N)..(1 / Lu2010Orth.QQ N),
        ∫ t in aa N..bb N,
          (∑ n ∈ Finset.Ioc ⌊t * dd N⌋₊ ⌊t * dd N + dd N⌋₊, Lu2010Orth.ee (n * z)) *
            (∑ m ∈ Finset.Ioc ⌊(N : ℝ) - t * dd N - dd N⌋₊ ⌊(N : ℝ) - t * dd N⌋₊,
              Lu2010Orth.ee (m * z)) *
            Lu2010Orth.ee (-(k : ℝ) * z))
  let Q4 : ℂ := (∫ z in (-1 / Lu2010Orth.QQ N)..(1 / Lu2010Orth.QQ N),
        ∫ t in aa N..bb N,
          majorJ N 1 0 (t * dd N + dd N) (t * dd N) z *
            majorJ N 1 0 (N - t * dd N) (N - t * dd N - dd N) z *
            Lu2010Orth.ee (-(k : ℝ) * z))
  let I1 : ℂ := (∫ α in ((Lu2010Arcs.per N ∩ Lu2010Arcs.major N) ∩ Set.Icc (-1 / Lu2010Orth.QQ N) (1 / Lu2010Orth.QQ N)), Lu2010Arcs.F N k α)
  let I2 : ℂ := (∫ α in ((Lu2010Arcs.per N ∩ Lu2010Arcs.major N) \ Set.Icc (-1 / Lu2010Orth.QQ N) (1 / Lu2010Orth.QQ N)), Lu2010Arcs.F N k α)
  have hP3 : (∑ q ∈ (Finset.Icc 1 ⌊PP N⌋₊).filter (fun q => q = 1),
        ∑ h ∈ (Finset.range q).filter (fun h => Nat.Coprime h q),
          ∫ z in (-1 / (q * Lu2010Orth.QQ N))..(1 / (q * Lu2010Orth.QQ N)),
            ∫ t in aa N..bb N,
              (ArithmeticFunction.moebius q : ℂ) ^ 2 / (q.totient : ℂ) ^ 2 *
                (∑ n ∈ Finset.Ioc ⌊t * dd N⌋₊ ⌊t * dd N + dd N⌋₊, Lu2010Orth.ee (n * z)) *
                (∑ m ∈ Finset.Ioc ⌊(N : ℝ) - t * dd N - dd N⌋₊ ⌊(N : ℝ) - t * dd N⌋₊,
                  Lu2010Orth.ee (m * z)) *
                Lu2010Orth.ee (-(k : ℝ) * ((h : ℝ) / q + z))) = Q3 := by
    have h := LEAF_major84_d5_principal_d3_reduce N k
    dsimp only [Q3] at h ⊢
    exact h
  have hP4 : (∑ q ∈ (Finset.Icc 1 ⌊PP N⌋₊).filter (fun q => q = 1),
        ∑ h ∈ (Finset.range q).filter (fun h => Nat.Coprime h q),
          ∫ z in (-1 / (q * Lu2010Orth.QQ N))..(1 / (q * Lu2010Orth.QQ N)),
            ∫ t in aa N..bb N,
              majorJ N q h (t * dd N + dd N) (t * dd N) z *
                majorJ N q h (N - t * dd N) (N - t * dd N - dd N) z *
                Lu2010Orth.ee (-(k : ℝ) * ((h : ℝ) / q + z))) = Q4 := by
    have h := LEAF_major84_d5_principal_d4_reduce N k
    dsimp only [Q4] at h ⊢
    exact h
  have hA : ‖I1 - Q3 - Q4‖ ≤ C1 * ((k : ℝ) / (k.totient : ℝ)) * N * (Real.log N) ^ (-(1 / 2) : ℝ) := by
    have h := h1 N hN1 k hk hke
    dsimp only [I1, Q3, Q4] at h ⊢
    exact h
  have hB : ‖I2‖ ≤ C2 * ((k : ℝ) / (k.totient : ℝ)) * N * (Real.log N) ^ (-(1 / 2) : ℝ) := by
    have h := h2 N hN2 k hk hke
    dsimp only [I2] at h ⊢
    exact h
  have hsplit : Lu2010Arcs.D1c N k = I1 + I2 := by
    have h := LEAF_major84_d5_principal_arc_split N k
    dsimp only [I1, I2] at h ⊢
    exact h
  have hD : Lu2010Arcs.D1c N k - (∑ q ∈ (Finset.Icc 1 ⌊PP N⌋₊).filter (fun q => q = 1),
        ∑ h ∈ (Finset.range q).filter (fun h => Nat.Coprime h q),
          ∫ z in (-1 / (q * Lu2010Orth.QQ N))..(1 / (q * Lu2010Orth.QQ N)),
            ∫ t in aa N..bb N,
              (ArithmeticFunction.moebius q : ℂ) ^ 2 / (q.totient : ℂ) ^ 2 *
                (∑ n ∈ Finset.Ioc ⌊t * dd N⌋₊ ⌊t * dd N + dd N⌋₊, Lu2010Orth.ee (n * z)) *
                (∑ m ∈ Finset.Ioc ⌊(N : ℝ) - t * dd N - dd N⌋₊ ⌊(N : ℝ) - t * dd N⌋₊,
                  Lu2010Orth.ee (m * z)) *
                Lu2010Orth.ee (-(k : ℝ) * ((h : ℝ) / q + z))) - (∑ q ∈ (Finset.Icc 1 ⌊PP N⌋₊).filter (fun q => q = 1),
        ∑ h ∈ (Finset.range q).filter (fun h => Nat.Coprime h q),
          ∫ z in (-1 / (q * Lu2010Orth.QQ N))..(1 / (q * Lu2010Orth.QQ N)),
            ∫ t in aa N..bb N,
              majorJ N q h (t * dd N + dd N) (t * dd N) z *
                majorJ N q h (N - t * dd N) (N - t * dd N - dd N) z *
                Lu2010Orth.ee (-(k : ℝ) * ((h : ℝ) / q + z))) = (I1 - Q3 - Q4) + I2 := by
    rw [hP3, hP4, hsplit]
    ring
  rw [hD]
  calc ‖(I1 - Q3 - Q4) + I2‖
      ≤ ‖I1 - Q3 - Q4‖ + ‖I2‖ := norm_add_le _ _
    _ ≤ C1 * ((k : ℝ) / (k.totient : ℝ)) * N * (Real.log N) ^ (-(1 / 2) : ℝ) +
          C2 * ((k : ℝ) / (k.totient : ℝ)) * N * (Real.log N) ^ (-(1 / 2) : ℝ) :=
        add_le_add hA hB
    _ = (C1 + C2) * ((k : ℝ) / (k.totient : ℝ)) * N * (Real.log N) ^ (-(1 / 2) : ℝ) := by
        ring

end LeanLab.ExceptionalSet.SplitS5LuZeros
