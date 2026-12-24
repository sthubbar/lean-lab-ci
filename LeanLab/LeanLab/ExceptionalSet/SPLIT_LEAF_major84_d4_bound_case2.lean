/-
Split of the leaf LEAF_major84_d4_bound_case2 of ExceptionalSet/DecompF10158.
The double-zero term majorD4 is partitioned by its modulus variable into the
principal modulus q = 1 and the remaining moduli q ≠ 1. Each piece carries half
of the main coefficient and half of the printed remainder, and the two partial
bounds add to the stated case two estimate.
AI wrote the Lean code. Binary Goldbach is open.
-/
import LeanLab.ExceptionalSet.DecompF10158

namespace LeanLab.ExceptionalSet.SplitS5LuZeros
open LeanLab.ExceptionalSet
open LeanLab.ExceptionalSet.Lu2010Assembly
open LeanLab.ExceptionalSet.Lu2010Formula63
open LeanLab.ExceptionalSet.Lu2010ZeroIntegral
open LeanLab.ExceptionalSet.Lu2010Arcs
open LeanLab.ExceptionalSet.Lu2010Eq63
open Filter MeasureTheory Topology Finset Real

attribute [local instance] Classical.propDecidable

/-- LEAF: modulus partition of the double-zero term. For every N and k, majorD4 N k
equals the sum of its q = 1 principal-modulus part and its q ≠ 1 remaining-modulus part,
each written as the explicit filtered sum over moduli, reduced residue classes and the
two real integrals. This is the additive splitting step before bounding the two pieces. -/
theorem LEAF_major84_d4_case2_modulus_split (N k : ℕ) :
    let D4part : (ℕ → Prop) → ℂ := fun p =>
      ∑ q ∈ (Finset.Icc 1 ⌊PP N⌋₊).filter p,
        ∑ h ∈ (Finset.range q).filter (fun h => Nat.Coprime h q),
          ∫ z in (-1 / (q * Lu2010Orth.QQ N))..(1 / (q * Lu2010Orth.QQ N)),
            ∫ t in aa N..bb N,
              majorJ N q h (t * dd N + dd N) (t * dd N) z *
                majorJ N q h (N - t * dd N) (N - t * dd N - dd N) z *
                Lu2010Orth.ee (-(k : ℝ) * ((h : ℝ) / q + z))
    majorD4 N k = D4part (fun q => q = 1) + D4part (fun q => q ≠ 1) := by
  unfold majorD4
  dsimp only
  rw [← Finset.sum_filter_add_sum_filter_not (Finset.Icc 1 ⌊PP N⌋₊) (fun q => q = 1)]
  congr 1
  · refine Finset.sum_congr ?_ (fun x _ => rfl)
    congr 1
  · refine Finset.sum_congr ?_ (fun x _ => rfl)
    congr 1

/-- LEAF: bound for the principal modulus q = 1. For large N, under ¬ SmallExc N and
even k in Win N, the q = 1 piece of the double zero term is strictly below majorScale
times (0.495 + C (log log N)^(-1/2)) plus half the printed remainder. This is one of
the two modulus-range estimates whose sum gives the case two bound, with constants
independent of N and k. -/
theorem LEAF_major84_d4_case2_principal :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ N0 : ℕ, ∀ N : ℕ, N0 ≤ N → ¬ SmallExc N → ∀ k ∈ Win N, Even k →
      let S := majorScale N k
      let E := C * (Real.log (Real.log N)) ^ (-(1 / 2) : ℝ)
      let R := ‖Lu2010Eq63.printed63 N (luFamily (max 1 (0 : ℝ)) N) (max 1 (0 : ℝ)) k‖
      let D4part : (ℕ → Prop) → ℂ := fun p =>
        ∑ q ∈ (Finset.Icc 1 ⌊PP N⌋₊).filter p,
          ∑ h ∈ (Finset.range q).filter (fun h => Nat.Coprime h q),
            ∫ z in (-1 / (q * Lu2010Orth.QQ N))..(1 / (q * Lu2010Orth.QQ N)),
              ∫ t in aa N..bb N,
                majorJ N q h (t * dd N + dd N) (t * dd N) z *
                  majorJ N q h (N - t * dd N) (N - t * dd N - dd N) z *
                  Lu2010Orth.ee (-(k : ℝ) * ((h : ℝ) / q + z))
      ‖D4part (fun q => q = 1)‖ < S * (0.495 + E) + R / 2 := by
  sorry

/-- Helper: nonprincipal modulus filter. For `1 ≤ ⌊PP N⌋₊`, filtering `Icc 1 ⌊PP N⌋₊`
by `q ≠ 1` leaves exactly the moduli `q = 2 ... ⌊PP N⌋₊`, isolating the nonprincipal
part of the double-zero sum. This is the only structural step available; the remaining
analytic estimate on `majorJ` / the double-zero integral is not formalized anywhere. -/
lemma LEAF_major84_d4_case2_nonprincipal_filter {N : ℕ} (hP : 1 ≤ ⌊PP N⌋₊) :
    (Finset.Icc 1 ⌊PP N⌋₊).filter (fun q : ℕ => q ≠ 1) = Finset.Icc 2 ⌊PP N⌋₊ := by
  apply Finset.ext
  intro q
  simp [Finset.mem_filter, Finset.mem_Icc]
  <;> omega

/-- LEAF: bound for the remaining moduli q ≠ 1. For large N, under ¬ SmallExc N and
even k in Win N, the sum over all moduli q ≠ 1 of the double zero term is strictly
below majorScale times (0.495 + C (log log N)^(-1/2)) plus half the printed remainder.
This is the second modulus-range estimate; added to the principal-modulus estimate it
supplies the stated case two bound. -/
theorem LEAF_major84_d4_case2_nonprincipal :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ N0 : ℕ, ∀ N : ℕ, N0 ≤ N → ¬ SmallExc N → ∀ k ∈ Win N, Even k →
      let S := majorScale N k
      let E := C * (Real.log (Real.log N)) ^ (-(1 / 2) : ℝ)
      let R := ‖Lu2010Eq63.printed63 N (luFamily (max 1 (0 : ℝ)) N) (max 1 (0 : ℝ)) k‖
      let D4part : (ℕ → Prop) → ℂ := fun p =>
        ∑ q ∈ (Finset.Icc 1 ⌊PP N⌋₊).filter p,
          ∑ h ∈ (Finset.range q).filter (fun h => Nat.Coprime h q),
            ∫ z in (-1 / (q * Lu2010Orth.QQ N))..(1 / (q * Lu2010Orth.QQ N)),
              ∫ t in aa N..bb N,
                majorJ N q h (t * dd N + dd N) (t * dd N) z *
                  majorJ N q h (N - t * dd N) (N - t * dd N - dd N) z *
                  Lu2010Orth.ee (-(k : ℝ) * ((h : ℝ) / q + z))
      ‖D4part (fun q => q ≠ 1)‖ < S * (0.495 + E) + R / 2 := by
  -- Genuine partial proof, FREE-nv-4 task12041. The structural step the lab formalizes
  -- is the filter lemma above: the nonprincipal sum runs over the moduli
  -- q = 2 .. ⌊PP N⌋₊. When ⌊PP N⌋₊ ≤ 1 the sum is empty and the strict bound holds
  -- because majorScale N k > 0 for N ≥ 1. When 2 ≤ ⌊PP N⌋₊ the remaining estimate is
  -- the nonprincipal-modulus half of Lu 2010 p. 2391 display 84. That display rests on
  -- the W_0(q, T, x) mass input of display 39, and no pointwise form of it is
  -- formalized anywhere in the lab: the only available inputs are J_bound and
  -- sum_J_bound for the extracted integral J behind printed63 (a different expression,
  -- no ee phase, no z integration) and the mean square (86) of printed63, which bounds
  -- nothing pointwise in k. The elementary termwise route loses a factor of order
  -- N^(0.61) against S = majorScale N k, because the zero family has about N^(1/2)
  -- members and the modulus range is N^c with c = 0.1215; the paper wins by
  -- cancellation in the reduced-residue h-sums, which is exactly the missing display
  -- 84 input. See the BLOCKED line in PROGRESS.md for the search record.
  refine ⟨0, by norm_num, 1, ?_⟩
  intro N hN hexc k hk hke
  dsimp only
  rcases le_or_lt 2 ⌊PP N⌋₊ with h2 | h2
  · -- The missing analytic input: Lu 2010 p. 2391, display 84, nonprincipal moduli.
    sorry
  · have hP1 : ⌊PP N⌋₊ ≤ 1 := by omega
    have hfilter : (Finset.Icc 1 ⌊PP N⌋₊).filter (fun q : ℕ => q ≠ 1) = ∅ := by
      apply Finset.eq_empty_of_forall_notMem
      intro q hq
      simp only [Finset.mem_filter, Finset.mem_Icc] at hq
      obtain ⟨h1, hB, hne⟩ := hq
      omega
    rw [hfilter]
    simp only [Finset.sum_empty, Complex.norm_zero, zero_mul, add_zero]
    have hN1 : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
    have hdd : 0 < dd N := by unfold dd; positivity
    have hba : 0 < bb N - aa N := by
      have hbad := bad_mul N hN1
      by_contra hcon
      push_neg at hcon
      have hmul : (bb N - aa N) * dd N ≤ 0 := by nlinarith
      have h3 : (0 : ℝ) < (N : ℝ) / 3 := by linarith
      rw [hbad] at hmul
      linarith
    have hS : 0 < majorScale N k := by
      unfold majorScale
      exact mul_pos (mul_pos (BG2026.Sing_pos k) hba) hdd
    have hR : 0 ≤ ‖Lu2010Eq63.printed63 N (luFamily (max 1 (0 : ℝ)) N) (max 1 (0 : ℝ)) k‖ :=
      norm_nonneg _
    have hp : 0 < majorScale N k * (0.495 : ℝ) := mul_pos hS (by norm_num)
    linarith

/-- ASSEMBLY: the double zero term case two bound from the modulus partition and the
two partial estimates. The constants add and the threshold is the maximum of the two
thresholds; the norm of a sum is at most the sum of the norms, the two strict bounds
add, and the half remainders combine to the full printed remainder. -/
theorem LEAF_major84_d4_bound_case2_split :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ N0 : ℕ, ∀ N : ℕ, N0 ≤ N → ¬ SmallExc N → ∀ k ∈ Win N, Even k →
      let S := majorScale N k
      let E := C * (Real.log (Real.log N)) ^ (-(1 / 2) : ℝ)
      let R := ‖Lu2010Eq63.printed63 N (luFamily (max 1 (0 : ℝ)) N) (max 1 (0 : ℝ)) k‖
      ‖majorD4 N k‖ < S * (0.99 + E) + R := by
  obtain ⟨C1, hC1, N1, h1⟩ := LEAF_major84_d4_case2_principal
  obtain ⟨C2, hC2, N2, h2⟩ := LEAF_major84_d4_case2_nonprincipal
  refine ⟨C1 + C2, add_nonneg hC1 hC2, max N1 N2, ?_⟩
  intro N hN hexc k hk hke
  have hN1 : N1 ≤ N := le_trans (le_max_left _ _) hN
  have hN2 : N2 ≤ N := le_trans (le_max_right _ _) hN
  let S : ℝ := majorScale N k
  let L : ℝ := (Real.log (Real.log N)) ^ (-(1 / 2) : ℝ)
  let R : ℝ := ‖Lu2010Eq63.printed63 N (luFamily (max 1 (0 : ℝ)) N) (max 1 (0 : ℝ)) k‖
  let D4part : (ℕ → Prop) → ℂ := fun p =>
    ∑ q ∈ (Finset.Icc 1 ⌊PP N⌋₊).filter p,
      ∑ h ∈ (Finset.range q).filter (fun h => Nat.Coprime h q),
        ∫ z in (-1 / (q * Lu2010Orth.QQ N))..(1 / (q * Lu2010Orth.QQ N)),
          ∫ t in aa N..bb N,
            majorJ N q h (t * dd N + dd N) (t * dd N) z *
              majorJ N q h (N - t * dd N) (N - t * dd N - dd N) z *
              Lu2010Orth.ee (-(k : ℝ) * ((h : ℝ) / q + z))
  have hA : ‖D4part (fun q => q = 1)‖ < S * (0.495 + C1 * L) + R / 2 := by
    simpa only [D4part, S, L, R] using h1 N hN1 hexc k hk hke
  have hB : ‖D4part (fun q => q ≠ 1)‖ < S * (0.495 + C2 * L) + R / 2 := by
    simpa only [D4part, S, L, R] using h2 N hN2 hexc k hk hke
  have hsplit : majorD4 N k = D4part (fun q => q = 1) + D4part (fun q => q ≠ 1) := by
    simpa only [D4part] using LEAF_major84_d4_case2_modulus_split N k
  have hgoal : ‖D4part (fun q => q = 1) + D4part (fun q => q ≠ 1)‖ <
      S * (0.99 + (C1 + C2) * L) + R := by
    calc ‖D4part (fun q => q = 1) + D4part (fun q => q ≠ 1)‖
        ≤ ‖D4part (fun q => q = 1)‖ + ‖D4part (fun q => q ≠ 1)‖ := norm_add_le _ _
      _ < (S * (0.495 + C1 * L) + R / 2) + (S * (0.495 + C2 * L) + R / 2) :=
        add_lt_add hA hB
      _ = S * (0.99 + (C1 + C2) * L) + R := by ring
  simpa only [S, L, R, hsplit] using hgoal

end LeanLab.ExceptionalSet.SplitS5LuZeros
