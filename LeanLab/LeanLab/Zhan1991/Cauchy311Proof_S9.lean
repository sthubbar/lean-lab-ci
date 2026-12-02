/-
P0068 Zhan 1991, page 268, first inequality of the proof of Proposition 3: the LEAF
`cauchy_311_leaf_S9` of SPLIT_prop3_311_S9.lean, PROVED. Burst 20261124, session S9, unit
B-extra-1. Cauchy's inequality in `t` for each character, by Hölder with exponents `2, 2`, then
Cauchy's inequality over the characters. AI-written Lean code, Claude. Checked only by the Lean
kernel. Binary Goldbach is OPEN.

REPAIR 2026-11-30, OMOS: the proof and its two helper theorems now live in
SPLIT_prop3_311_S9.lean, on the LEAF itself, because this module imports that one and so could not
feed the proof back. `cauchy_311_proof_S9` is kept here as an alias of the same statement, so
nothing that imported it changed. No statement is altered.
-/
import LeanLab.Zhan1991.SPLIT_prop3_311_S9

namespace LeanLab.Zhan1991
open Finset Real MeasureTheory

noncomputable section

/-- PROVED in SPLIT_prop3_311_S9.lean as the LEAF `cauchy_311_leaf_S9`, page 268, first inequality
of the proof of Proposition 3. Same statement, kept as an alias for the earlier name. -/
theorem cauchy_311_proof_S9 (Nv : Fin 20 → ℝ) (q : ℕ) [NeZero q] (J1 : Finset (Fin 20))
    (T1 H : ℝ) :
    ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)).filter (· ≠ 1),
        ∫ t in Set.Ioc T1 (T1 + H), ‖Fprod Nv χ (1 / 2 + t * Complex.I)‖
      ≤ Real.sqrt (∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)).filter (· ≠ 1),
          ∫ t in Set.Ioc T1 (T1 + H), ‖FJ311 Nv J1 χ (1 / 2 + t * Complex.I)‖ ^ 2) *
        Real.sqrt (∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)).filter (· ≠ 1),
          ∫ t in Set.Ioc T1 (T1 + H), ‖FJ311 Nv J1ᶜ χ (1 / 2 + t * Complex.I)‖ ^ 2) :=
  cauchy_311_leaf_S9 Nv q J1 T1 H

end

end LeanLab.Zhan1991

#print axioms LeanLab.Zhan1991.integral_cauchy_Ioc_S9
#print axioms LeanLab.Zhan1991.cauchy_311_leaf_S9
