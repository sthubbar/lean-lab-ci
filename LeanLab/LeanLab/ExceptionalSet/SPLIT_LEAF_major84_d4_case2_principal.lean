/-
Split of the leaf LEAF_major84_d4_case2_principal of ExceptionalSet/DecompF10158.
The principal modulus q = 1 piece of the double zero term is isolated by the modulus
filter, reduced to the single reduced-residue double integral, and estimated there.
-/
import LeanLab.ExceptionalSet.SPLIT_LEAF_major84_d4_bound_case2
import LeanLab.ExceptionalSet.SPLIT_EXCS_LEAF_major84_d4_case2_principal_floor_PP
import LeanLab.ExceptionalSet.SPLIT_EXCS_LEAF_major84_d4_case2_principal_moduli
import LeanLab.ExceptionalSet.SPLIT_EXCS_LEAF_major84_d4_case2_principal_residue

namespace LeanLab.ExceptionalSet.SplitS5LuZeros
open LeanLab.ExceptionalSet
open LeanLab.ExceptionalSet.Lu2010Assembly
open LeanLab.ExceptionalSet.Lu2010Formula63
open LeanLab.ExceptionalSet.Lu2010ZeroIntegral
open LeanLab.ExceptionalSet.Lu2010Arcs
open LeanLab.ExceptionalSet.Lu2010Eq63
open Filter MeasureTheory Topology Finset Real

attribute [local instance] Classical.propDecidable

/-- LEAF: floor bound for the modulus range. For every positive natural N, the
real power PP N is at least 1, so its natural floor is at least 1 and the modulus
interval Icc 1 ⌊PP N⌋₊ is nonempty and contains the principal modulus 1. This is the
small endpoint estimate needed before the q = 1 filter is evaluated. -/
theorem LEAF_major84_d4_case2_principal_floor_PP {N : ℕ} (hN : 1 ≤ N) :
    1 ≤ ⌊PP N⌋₊ := by
  exact OpusEXCS.LEAF_major84_d4_case2_principal_floor_PP hN

/-- LEAF: principal modulus filter identity. Whenever the modulus range reaches 1,
filtering Icc 1 ⌊PP N⌋₊ by the predicate q = 1 leaves the singleton {1}. This is
the first step isolating the principal modulus term from the full double zero sum. -/
theorem LEAF_major84_d4_case2_principal_moduli {N : ℕ} (hP : 1 ≤ ⌊PP N⌋₊) :
    (Finset.Icc 1 ⌊PP N⌋₊).filter (fun q => q = 1) = {1} := by
  exact OpusEXCS.LEAF_major84_d4_case2_principal_moduli hP

/-- LEAF: residue class reduction at the principal modulus. The modulus sum over the
singleton {1} of the filtered double integral reduces to the single double integral
with majorJ N 1 0, since the inner residue sum over range 1 restricted to residues
coprime to 1 keeps only h = 0 and the interval endpoints at q = 1 simplify to the
principal interval endpoints. This is the algebraic simplification of the q = 1
term. -/
theorem LEAF_major84_d4_case2_principal_residue (N k : ℕ) :
    (∑ q ∈ ({1} : Finset ℕ),
      ∑ h ∈ (Finset.range q).filter (fun h => Nat.Coprime h q),
        ∫ z in (-1 / (q * Lu2010Orth.QQ N))..(1 / (q * Lu2010Orth.QQ N)),
          ∫ t in aa N..bb N,
            majorJ N q h (t * dd N + dd N) (t * dd N) z *
              majorJ N q h (N - t * dd N) (N - t * dd N - dd N) z *
              Lu2010Orth.ee (-(k : ℝ) * ((h : ℝ) / q + z))) =
    ∫ z in (-1 / Lu2010Orth.QQ N)..(1 / Lu2010Orth.QQ N),
      ∫ t in aa N..bb N,
        majorJ N 1 0 (t * dd N + dd N) (t * dd N) z *
          majorJ N 1 0 (N - t * dd N) (N - t * dd N - dd N) z *
          Lu2010Orth.ee (-(k : ℝ) * z) := by
  exact OpusEXCS.LEAF_major84_d4_case2_principal_residue_general majorJ N k

/-- LEAF: analytic bound for the single principal double integral. For large N,
under ¬ SmallExc N and even k in Win N, the norm of the q = 1, h = 0 double
integral is strictly below majorScale times (0.495 + C (log log N)^(-1/2)) plus half
the printed remainder, with C ≥ 0 and threshold N0 independent of N and k. This is
the principal-modulus estimate remaining after the algebraic reduction. -/
theorem LEAF_major84_d4_case2_principal_single_integral :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ N0 : ℕ, ∀ N : ℕ, 1 ≤ N → N0 ≤ N → ¬ SmallExc N → ∀ k ∈ Win N, Even k →
      let S := majorScale N k
      let E := C * (Real.log (Real.log N)) ^ (-(1 / 2) : ℝ)
      let R := ‖Lu2010Eq63.printed63 N (luFamily (max 1 (0 : ℝ)) N) (max 1 (0 : ℝ)) k‖
      ‖∫ z in (-1 / Lu2010Orth.QQ N)..(1 / Lu2010Orth.QQ N),
        ∫ t in aa N..bb N,
          majorJ N 1 0 (t * dd N + dd N) (t * dd N) z *
            majorJ N 1 0 (N - t * dd N) (N - t * dd N - dd N) z *
            Lu2010Orth.ee (-(k : ℝ) * z)‖ < S * (0.495 + E) + R / 2 := by
  sorry

/-- ASSEMBLY: the principal modulus q = 1 bound from the floor estimate, the
modulus filter identity, the residue reduction and the single-integral estimate.
The filtered sum over moduli is reduced to the q = 1 term and then to the single
integral, whose norm bound supplies the stated inequality. -/
theorem LEAF_major84_d4_case2_principal_split :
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
  obtain ⟨C, hC, N0, hbound⟩ := LEAF_major84_d4_case2_principal_single_integral
  refine ⟨C, hC, max 1 N0, ?_⟩
  intro N hN hexc k hk hke
  have hN1 : 1 ≤ N := le_trans (le_max_left _ _) hN
  have hN0 : N0 ≤ N := le_trans (le_max_right _ _) hN
  dsimp only
  have hP : 1 ≤ ⌊PP N⌋₊ := LEAF_major84_d4_case2_principal_floor_PP hN1
  have hdirect :
      (∑ q ∈ (Finset.Icc 1 ⌊PP N⌋₊).filter (fun q => q = 1),
        ∑ h ∈ (Finset.range q).filter (fun h => Nat.Coprime h q),
          ∫ z in (-1 / (q * Lu2010Orth.QQ N))..(1 / (q * Lu2010Orth.QQ N)),
            ∫ t in aa N..bb N,
              majorJ N q h (t * dd N + dd N) (t * dd N) z *
                majorJ N q h (N - t * dd N) (N - t * dd N - dd N) z *
                Lu2010Orth.ee (-(k : ℝ) * ((h : ℝ) / q + z))) =
      ∫ z in (-1 / Lu2010Orth.QQ N)..(1 / Lu2010Orth.QQ N),
        ∫ t in aa N..bb N,
          majorJ N 1 0 (t * dd N + dd N) (t * dd N) z *
            majorJ N 1 0 (N - t * dd N) (N - t * dd N - dd N) z *
            Lu2010Orth.ee (-(k : ℝ) * z) := by
    rw [LEAF_major84_d4_case2_principal_moduli hP]
    exact LEAF_major84_d4_case2_principal_residue N k
  have hEq :
      (let D4part : (ℕ → Prop) → ℂ := fun p =>
        ∑ q ∈ (Finset.Icc 1 ⌊PP N⌋₊).filter p,
          ∑ h ∈ (Finset.range q).filter (fun h => Nat.Coprime h q),
            ∫ z in (-1 / (q * Lu2010Orth.QQ N))..(1 / (q * Lu2010Orth.QQ N)),
              ∫ t in aa N..bb N,
                majorJ N q h (t * dd N + dd N) (t * dd N) z *
                  majorJ N q h (N - t * dd N) (N - t * dd N - dd N) z *
                  Lu2010Orth.ee (-(k : ℝ) * ((h : ℝ) / q + z))
       D4part (fun q => q = 1)) =
      ∫ z in (-1 / Lu2010Orth.QQ N)..(1 / Lu2010Orth.QQ N),
        ∫ t in aa N..bb N,
          majorJ N 1 0 (t * dd N + dd N) (t * dd N) z *
            majorJ N 1 0 (N - t * dd N) (N - t * dd N - dd N) z *
            Lu2010Orth.ee (-(k : ℝ) * z) := by
    dsimp only
    apply Eq.trans ?_ hdirect
    refine Finset.sum_congr ?_ (fun x _ => rfl)
    congr 1
  exact (congrArg norm hEq).trans_lt (hbound N hN1 hN0 hexc k hk hke)

end LeanLab.ExceptionalSet.SplitS5LuZeros
