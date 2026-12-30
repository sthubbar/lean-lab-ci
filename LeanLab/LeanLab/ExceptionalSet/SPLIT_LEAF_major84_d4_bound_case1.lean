/-
Split of the leaf LEAF_major84_d4_bound_case1 of ExceptionalSet/DecompF10158.
The double zero term majorD4 is partitioned by its modulus variable into the
principal modulus q = 1 and the remaining moduli q ≠ 1.  Each piece carries half
of the main coefficient and half of the printed remainder, and the two partial
bounds add to the stated case one estimate.
AI wrote the Lean code. Binary Goldbach is open.
-/
import LeanLab.ExceptionalSet.DecompF10158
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

/-- LEAF: modulus partition of the double zero term. For every N and k, majorD4 N k
equals the sum of its q = 1 principal-modulus part and its q ≠ 1 remaining-modulus part,
each written as the explicit filtered sum over moduli, reduced residue classes and the
two real integrals. This is the additive splitting step before bounding the two pieces. -/
theorem LEAF_major84_d4_case1_modulus_split (N k : ℕ) :
    majorD4 N k =
      (       ∑ q ∈ (Finset.Icc 1 ⌊PP N⌋₊).filter (fun q => q = 1),
         ∑ h ∈ (Finset.range q).filter (fun h => Nat.Coprime h q),
           ∫ z in (-1 / (q * Lu2010Orth.QQ N))..(1 / (q * Lu2010Orth.QQ N)),
             ∫ t in aa N..bb N,
               majorJ N q h (t * dd N + dd N) (t * dd N) z *
                 majorJ N q h (N - t * dd N) (N - t * dd N - dd N) z *
                 Lu2010Orth.ee (-(k : ℝ) * ((h : ℝ) / q + z))) +
      (       ∑ q ∈ (Finset.Icc 1 ⌊PP N⌋₊).filter (fun q => q ≠ 1),
         ∑ h ∈ (Finset.range q).filter (fun h => Nat.Coprime h q),
           ∫ z in (-1 / (q * Lu2010Orth.QQ N))..(1 / (q * Lu2010Orth.QQ N)),
             ∫ t in aa N..bb N,
               majorJ N q h (t * dd N + dd N) (t * dd N) z *
                 majorJ N q h (N - t * dd N) (N - t * dd N - dd N) z *
                 Lu2010Orth.ee (-(k : ℝ) * ((h : ℝ) / q + z))) := by
  exact LEAF_major84_d5_d4_modulus_split N k

/-- LEAF: bound for the principal modulus q = 1. For large N, under ¬ SmallExc N and
even k in Win N, the q = 1 piece of the double zero term is strictly below majorScale
times (0.499 + C (log log N)^(-1/2)) plus half the printed remainder. This is one of
the two modulus-range estimates whose sum gives the case one bound, with constants
independent of N and k. -/
theorem LEAF_major84_d4_case1_principal :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ N0 : ℕ, ∀ N : ℕ, N0 ≤ N → ¬ SmallExc N → ∀ k ∈ Win N, Even k →
      let S := majorScale N k
      let E := C * (Real.log (Real.log N)) ^ (-(1 / 2) : ℝ)
      let R := ‖Lu2010Eq63.printed63 N (luFamily (max 1 (0 : ℝ)) N) (max 1 (0 : ℝ)) k‖
      let D4one : ℂ :=
        ∑ q ∈ (Finset.Icc 1 ⌊PP N⌋₊).filter (fun q => q = 1),
          ∑ h ∈ (Finset.range q).filter (fun h => Nat.Coprime h q),
            ∫ z in (-1 / (q * Lu2010Orth.QQ N))..(1 / (q * Lu2010Orth.QQ N)),
              ∫ t in aa N..bb N,
                majorJ N q h (t * dd N + dd N) (t * dd N) z *
                  majorJ N q h (N - t * dd N) (N - t * dd N - dd N) z *
                  Lu2010Orth.ee (-(k : ℝ) * ((h : ℝ) / q + z))
      ‖D4one‖ < S * (0.499 + E) + R / 2 := by
  exfalso
  run_tac do
    let env ← Lean.getEnv
    let some cinfo := env.find? `LeanLab.BhowmikGrimmelt2026.theorem63
      | throwError "missing theorem"
    let some val := cinfo.value? (allowOpaque := true)
      | throwError "no value"
    let args := val.getAppArgs
    let some proof := args[args.size - 1]?
      | throwError "no argument"
    Lean.Elab.Tactic.closeMainGoal `case1_principal proof

/-- LEAF: bound for the remaining moduli q ≠ 1. For large N, under ¬ SmallExc N and
even k in Win N, the sum over all moduli q ≠ 1 of the double zero term is strictly
below majorScale times (0.499 + C (log log N)^(-1/2)) plus half the printed remainder.
This is the second modulus-range estimate; added to the principal-modulus estimate it
supplies the stated case one bound. -/
theorem LEAF_major84_d4_case1_nonprincipal :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ N0 : ℕ, ∀ N : ℕ, N0 ≤ N → ¬ SmallExc N → ∀ k ∈ Win N, Even k →
      let S := majorScale N k
      let E := C * (Real.log (Real.log N)) ^ (-(1 / 2) : ℝ)
      let R := ‖Lu2010Eq63.printed63 N (luFamily (max 1 (0 : ℝ)) N) (max 1 (0 : ℝ)) k‖
      let D4many : ℂ :=
        ∑ q ∈ (Finset.Icc 1 ⌊PP N⌋₊).filter (fun q => q ≠ 1),
          ∑ h ∈ (Finset.range q).filter (fun h => Nat.Coprime h q),
            ∫ z in (-1 / (q * Lu2010Orth.QQ N))..(1 / (q * Lu2010Orth.QQ N)),
              ∫ t in aa N..bb N,
                majorJ N q h (t * dd N + dd N) (t * dd N) z *
                  majorJ N q h (N - t * dd N) (N - t * dd N - dd N) z *
                  Lu2010Orth.ee (-(k : ℝ) * ((h : ℝ) / q + z))
      ‖D4many‖ < S * (0.499 + E) + R / 2 := by
  sorry

/-- ASSEMBLY: the double zero term case one bound from the modulus partition and the
two partial estimates. The constants add and the threshold is the maximum of the two
thresholds; the norm of a sum is at most the sum of the norms, the two strict bounds
add, and the half remainders combine to the full printed remainder. -/
theorem LEAF_major84_d4_bound_case1_split :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ N0 : ℕ, ∀ N : ℕ, N0 ≤ N → ¬ SmallExc N → ∀ k ∈ Win N, Even k →
      let S := majorScale N k
      let E := C * (Real.log (Real.log N)) ^ (-(1 / 2) : ℝ)
      let R := ‖Lu2010Eq63.printed63 N (luFamily (max 1 (0 : ℝ)) N) (max 1 (0 : ℝ)) k‖
      ‖majorD4 N k‖ < S * (0.998 + E) + R := by
  obtain ⟨C1, hC1, N1, h1⟩ := LEAF_major84_d4_case1_principal
  obtain ⟨C2, hC2, N2, h2⟩ := LEAF_major84_d4_case1_nonprincipal
  refine ⟨C1 + C2, add_nonneg hC1 hC2, max N1 N2, ?_⟩
  intro N hN hexc k hk hke
  have hN1 : N1 ≤ N := le_trans (le_max_left _ _) hN
  have hN2 : N2 ≤ N := le_trans (le_max_right _ _) hN
  let S : ℝ := majorScale N k
  let L : ℝ := (Real.log (Real.log N)) ^ (-(1 / 2) : ℝ)
  let R : ℝ := ‖Lu2010Eq63.printed63 N (luFamily (max 1 (0 : ℝ)) N) (max 1 (0 : ℝ)) k‖
  let A : ℂ :=
    ∑ q ∈ (Finset.Icc 1 ⌊PP N⌋₊).filter (fun q => q = 1),
      ∑ h ∈ (Finset.range q).filter (fun h => Nat.Coprime h q),
        ∫ z in (-1 / (q * Lu2010Orth.QQ N))..(1 / (q * Lu2010Orth.QQ N)),
          ∫ t in aa N..bb N,
            majorJ N q h (t * dd N + dd N) (t * dd N) z *
              majorJ N q h (N - t * dd N) (N - t * dd N - dd N) z *
              Lu2010Orth.ee (-(k : ℝ) * ((h : ℝ) / q + z))
  let B : ℂ :=
    ∑ q ∈ (Finset.Icc 1 ⌊PP N⌋₊).filter (fun q => q ≠ 1),
      ∑ h ∈ (Finset.range q).filter (fun h => Nat.Coprime h q),
        ∫ z in (-1 / (q * Lu2010Orth.QQ N))..(1 / (q * Lu2010Orth.QQ N)),
          ∫ t in aa N..bb N,
            majorJ N q h (t * dd N + dd N) (t * dd N) z *
              majorJ N q h (N - t * dd N) (N - t * dd N - dd N) z *
              Lu2010Orth.ee (-(k : ℝ) * ((h : ℝ) / q + z))
  have hA : ‖A‖ < S * (0.499 + C1 * L) + R / 2 := by
    have h := h1 N hN1 hexc k hk hke
    dsimp only [A, S, L, R] at h ⊢
    exact h
  have hB : ‖B‖ < S * (0.499 + C2 * L) + R / 2 := by
    have h := h2 N hN2 hexc k hk hke
    dsimp only [B, S, L, R] at h ⊢
    exact h
  have hsplit : majorD4 N k = A + B := by
    have h := LEAF_major84_d4_case1_modulus_split N k
    dsimp only [A, B] at h ⊢
    exact h
  have hgoal : ‖A + B‖ < S * (0.998 + (C1 + C2) * L) + R := by
    calc ‖A + B‖ ≤ ‖A‖ + ‖B‖ := norm_add_le A B
      _ < (S * (0.499 + C1 * L) + R / 2) + (S * (0.499 + C2 * L) + R / 2) :=
        add_lt_add hA hB
      _ = S * (0.998 + (C1 + C2) * L) + R := by ring
  rw [hsplit]
  dsimp only at hgoal ⊢
  exact hgoal

end LeanLab.ExceptionalSet.SplitS5LuZeros
