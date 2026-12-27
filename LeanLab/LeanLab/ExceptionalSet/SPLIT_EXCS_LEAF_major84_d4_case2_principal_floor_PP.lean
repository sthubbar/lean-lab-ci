/-
OPUS-EXCS. Proof of the leaf `LEAF_major84_d4_case2_principal_floor_PP` of
ExceptionalSet/SPLIT_LEAF_major84_d4_case2_principal.lean, line 23.
The statement is copied verbatim; `PP` is the real definition, imported from
Lu2010Assembly, which is the `PP` that the target file opens. AI wrote this file.
-/
import LeanLab.ExceptionalSet.Lu2010Assembly

namespace LeanLab.ExceptionalSet.OpusEXCS
open LeanLab.ExceptionalSet
open LeanLab.ExceptionalSet.Lu2010Assembly
open Filter MeasureTheory Topology Finset Real

theorem LEAF_major84_d4_case2_principal_floor_PP {N : ℕ} (hN : 1 ≤ N) :
    1 ≤ ⌊PP N⌋₊ := by
  have h1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hc : (0 : ℝ) ≤ c := by unfold c; norm_num
  have : (1 : ℝ) ≤ PP N := by
    unfold PP
    exact Real.one_le_rpow h1 hc
  exact Nat.le_floor (by simpa using this)

#print axioms LEAF_major84_d4_case2_principal_floor_PP

end LeanLab.ExceptionalSet.OpusEXCS
