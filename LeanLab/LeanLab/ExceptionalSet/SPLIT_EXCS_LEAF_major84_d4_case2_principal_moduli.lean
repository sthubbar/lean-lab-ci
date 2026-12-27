/-
OPUS-EXCS. Proof of the leaf `LEAF_major84_d4_case2_principal_moduli` of
ExceptionalSet/SPLIT_LEAF_major84_d4_case2_principal.lean, line 30.
The statement is copied verbatim; `PP` is the real definition, imported from
Lu2010Assembly, which is the `PP` that the target file opens. AI wrote this file.
-/
import LeanLab.ExceptionalSet.Lu2010Assembly

namespace LeanLab.ExceptionalSet.OpusEXCS
open LeanLab.ExceptionalSet
open LeanLab.ExceptionalSet.Lu2010Assembly
open Filter MeasureTheory Topology Finset Real

theorem LEAF_major84_d4_case2_principal_moduli {N : ℕ} (hP : 1 ≤ ⌊PP N⌋₊) :
    (Finset.Icc 1 ⌊PP N⌋₊).filter (fun q => q = 1) = {1} := by
  ext q
  simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_singleton]
  constructor
  · rintro ⟨_, rfl⟩; rfl
  · rintro rfl; exact ⟨⟨le_refl 1, hP⟩, rfl⟩

#print axioms LEAF_major84_d4_case2_principal_moduli

end LeanLab.ExceptionalSet.OpusEXCS
