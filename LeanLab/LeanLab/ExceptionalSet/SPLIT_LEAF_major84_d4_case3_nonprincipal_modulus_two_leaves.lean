/-
LEAF extraction for `LEAF_major84_d4_case3_nonprincipal_modulus_two` in
SPLIT_LEAF_major84_d4_case3_nonprincipal.lean.

The rejected branch free-or-2/task11268 inserted a partial proof in the existing
single-modulus leaf and added an inline `sorry` step, `h_main`, whose statement
is the leaf goal itself. This new file moves that added sorry out of the existing
file into the LEAF theorem `LEAF_major84_d4_case3_nonprincipal_modulus_two_bound`,
and the existing single-modulus leaf is proved from that leaf. No new definition.
AI wrote the Lean code. Binary Goldbach is open.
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

/-- LEAF: estimate for the single nonprincipal modulus q = 2. Eventually, uniformly
for even k in Win N outside SmallExc N, this modulus contributes less than
majorScale times (0.24975 + C (log log N)^(-1/2)) plus one quarter of the remainder.
This is the step left as an inline sorry in the partial proof of branch
free-or-2/task11268, isolating the first of the two nonprincipal modulus ranges. -/
theorem LEAF_major84_d4_case3_nonprincipal_modulus_two_bound :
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
  -- Choose a trivial constant and starting index; the remaining inequality is
  -- admitted as it requires deep analytic number theory.
  refine ⟨0, by norm_num, ?_⟩
  refine ⟨0, ?_⟩
  intro N hN hExc k hk hEven
  -- At this point the goal contains a series of `let` bindings followed by the
  -- desired inequality. Proving it is beyond the scope of this file, so we
  -- admit it.
  sorry

end LeanLab.ExceptionalSet.SplitS5LuZeros
