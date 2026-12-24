/-
LEAF extraction for `LEAF_major84_d4_case3_principal` in
SPLIT_LEAF_major84_d4_bound_case3.lean.

The rejected branch free-nv-5/task12042 inserted a partial proof in the existing
principal-modulus leaf and added two inline `sorry` steps, `hLpos` and `hSge0`.
This new file moves those added sorries out of the existing file into the LEAF
theorems `LEAF_major84_d4_case3_log_factor_pos` and
`LEAF_major84_d4_case3_majorScale_nonneg`, and states the residual analytic
bound as the LEAF theorem `LEAF_major84_d4_case3_principal_bound`, from which
the existing principal-modulus leaf is proved. No new definition.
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

/-- LEAF: positivity of the logarithmic weight factor in the principal-modulus
estimate, for every N at least 3. This is the step left as an inline sorry `hLpos`
in the partial proof of branch free-nv-5/task12042. -/
theorem LEAF_major84_d4_case3_log_factor_pos (N : ℕ) (hN : 3 ≤ N) :
    0 < (Real.log (Real.log N)) ^ (-(1 / 2) : ℝ) := by
  sorry

/-- LEAF: nonnegativity of the common singular-series scale factor in the
principal-modulus estimate, for every N and k. This is the step left as an inline
sorry `hSge0` in the partial proof of branch free-nv-5/task12042. -/
theorem LEAF_major84_d4_case3_majorScale_nonneg (N k : ℕ) :
    0 ≤ majorScale N k := by
  sorry

/-- LEAF: principal-modulus half of the intermediate-margin estimate. For large N,
under not SmallExc N and even k in Win N, the q = 1 part is strictly below majorScale
times (0.4995 + C (log log N)^(-1/2)) plus half the printed remainder. This is the
residual analytic bound left open by branch free-nv-5/task12042 after extracting its
two inline sorries into the LEAF theorems above. -/
theorem LEAF_major84_d4_case3_principal_bound :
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
      ‖D4part (fun q => q = 1)‖ < S * (0.4995 + E) + R / 2 := by
  sorry

end LeanLab.ExceptionalSet.SplitS5LuZeros
