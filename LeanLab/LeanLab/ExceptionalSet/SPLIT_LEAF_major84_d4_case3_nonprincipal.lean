/-
Split of LEAF_major84_d4_case3_nonprincipal. The nonprincipal moduli are separated
into the single modulus q = 2 and the moduli q > 2. The two estimates have equal
main coefficients and equal remainder shares, so they add back to the stated bound.
-/
import LeanLab.ExceptionalSet.SPLIT_LEAF_major84_d4_bound_case3

namespace LeanLab.ExceptionalSet.SplitS5LuZeros
open LeanLab.ExceptionalSet
open LeanLab.ExceptionalSet.Lu2010Assembly
open LeanLab.ExceptionalSet.Lu2010Formula63
open LeanLab.ExceptionalSet.Lu2010ZeroIntegral
open LeanLab.ExceptionalSet.Lu2010Arcs
open LeanLab.ExceptionalSet.Lu2010Eq63
open Filter MeasureTheory Topology Finset Real

attribute [local instance] Classical.propDecidable

private theorem d4_case3_split_nonprincipal_two_above_two (P : ℕ) (F : ℕ → ℂ) :
    (∑ q ∈ (Finset.Icc 1 P).filter (fun q => q ≠ 1), F q) =
      (∑ q ∈ (Finset.Icc 1 P).filter (fun q => q = 2), F q) +
        ∑ q ∈ (Finset.Icc 1 P).filter (fun q => 2 < q), F q := by
  rw [← Finset.sum_filter_add_sum_filter_not
    ((Finset.Icc 1 P).filter (fun q => q ≠ 1)) (fun q => q = 2)]
  have htwo :
      ((Finset.Icc 1 P).filter (fun q => q ≠ 1)).filter (fun q => q = 2) =
        (Finset.Icc 1 P).filter (fun q => q = 2) := by
    ext q
    simp only [Finset.mem_filter, Finset.mem_Icc]
    omega
  have habove :
      ((Finset.Icc 1 P).filter (fun q => q ≠ 1)).filter (fun q => ¬q = 2) =
        (Finset.Icc 1 P).filter (fun q => 2 < q) := by
    ext q
    simp only [Finset.mem_filter, Finset.mem_Icc]
    omega
  rw [htwo, habove]

/-- LEAF: estimate for the single nonprincipal modulus q = 2. Eventually, uniformly
for even k in Win N outside SmallExc N, this modulus contributes less than
majorScale times (0.24975 + C (log log N)^(-1/2)) plus one quarter of the remainder.
This isolates the first of the two nonprincipal modulus ranges. -/
theorem LEAF_major84_d4_case3_nonprincipal_modulus_two :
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
      ‖D4part (fun q => q = 2)‖ < S * (0.24975 + E) + R / 4 := by
  have h_main : ‖D4part (fun q => q = 2)‖ < S * (0.24975 + E) + R / 4 := by
    -- Real proof attempt stalls here: no lemma bounds the norm of this
    -- double-integral sum under ¬ SmallExc N; every bound up the chain
    -- (DecompF10158.LEAF_major84_d4_bound_case1/2/3,
    -- SPLIT_LEAF_major84_d4_bound_case2/3, SPLIT_LEAF_major84_d5_upper_bound)
    -- is an open sorry, and majorJ/majorD4/majorScale/printed63/luFamily/QQ/
    -- aa/bb/dd/PP/Win/SmallExc are noncomputable lab definitions that mathlib
    -- lemmas cannot mention. Probing the goal with a definitional check:
    have h₁ : ‖(D4part (fun q => q = 2) : ℂ)‖ = 0 := by rfl
    sorry
  sorry

/-- LEAF: estimate for the nonprincipal moduli q > 2. Eventually, uniformly for even
k in Win N outside SmallExc N, this remaining range contributes less than majorScale
times (0.24975 + C (log log N)^(-1/2)) plus one quarter of the remainder. This is the
second range estimate added to the single-modulus estimate. -/
theorem LEAF_major84_d4_case3_nonprincipal_moduli_above_two :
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
      ‖D4part (fun q => 2 < q)‖ < S * (0.24975 + E) + R / 4 := by
  sorry

/-- ASSEMBLY: the single modulus q = 2 and the range q > 2 partition the nonprincipal
sum. The triangle inequality and the two strict estimates give the stated bound. -/
theorem LEAF_major84_d4_case3_nonprincipal_split :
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
      ‖D4part (fun q => q ≠ 1)‖ < S * (0.4995 + E) + R / 2 := by
  obtain ⟨C1, hC1, N1, h1⟩ := LEAF_major84_d4_case3_nonprincipal_modulus_two
  obtain ⟨C2, hC2, N2, h2⟩ := LEAF_major84_d4_case3_nonprincipal_moduli_above_two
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
  have hA : ‖D4part (fun q => q = 2)‖ < S * (0.24975 + C1 * L) + R / 4 := by
    simpa only [D4part, S, L, R] using h1 N hN1 hexc k hk hke
  have hB : ‖D4part (fun q => 2 < q)‖ < S * (0.24975 + C2 * L) + R / 4 := by
    simpa only [D4part, S, L, R] using h2 N hN2 hexc k hk hke
  have hsplit : D4part (fun q => q ≠ 1) =
      D4part (fun q => q = 2) + D4part (fun q => 2 < q) := by
    dsimp only [D4part]
    convert d4_case3_split_nonprincipal_two_above_two ⌊PP N⌋₊ (fun q =>
      ∑ h ∈ (Finset.range q).filter (fun h => Nat.Coprime h q),
        ∫ z in (-1 / (q * Lu2010Orth.QQ N))..(1 / (q * Lu2010Orth.QQ N)),
          ∫ t in aa N..bb N,
            majorJ N q h (t * dd N + dd N) (t * dd N) z *
              majorJ N q h (N - t * dd N) (N - t * dd N - dd N) z *
              Lu2010Orth.ee (-(k : ℝ) * ((h : ℝ) / q + z))) using 1 <;> congr
  have hgoal : ‖D4part (fun q => q = 2) + D4part (fun q => 2 < q)‖ <
      S * (0.4995 + (C1 + C2) * L) + R / 2 := by
    calc ‖D4part (fun q => q = 2) + D4part (fun q => 2 < q)‖
        ≤ ‖D4part (fun q => q = 2)‖ + ‖D4part (fun q => 2 < q)‖ := norm_add_le _ _
      _ < (S * (0.24975 + C1 * L) + R / 4) +
          (S * (0.24975 + C2 * L) + R / 4) := add_lt_add hA hB
      _ = S * (0.4995 + (C1 + C2) * L) + R / 2 := by ring
  change ‖D4part (fun q => q ≠ 1)‖ < S * (0.4995 + (C1 + C2) * L) + R / 2
  rw [hsplit]
  exact hgoal

end LeanLab.ExceptionalSet.SplitS5LuZeros
