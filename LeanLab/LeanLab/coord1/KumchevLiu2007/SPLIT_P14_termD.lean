/-
Job P14. Kumchev and Liu 2007, P0088, arXiv 0801.0130, page 7 display 26 on the
low theta2 slice: the sealed OPEN leaf `Task768e.leaf_termD_low_theta` of
`SPLIT_major_arc_low_theta_terms.lean`.

The leaf is not proved here. Its statement is kept verbatim in
`P14.leaf_termD_low_theta` below, which has no sorry of its own and follows
from two named open leaves that already exist in this folder:

1. `Split1122A12Corr.huxley_psi_short` in `SPLIT_thetaChi_short.lean`, the
   modulus one case, Huxley 1972 on primes in short intervals with a log power
   saving;
2. `LeanLab.Task5823.primitive_psi_short_leaf` in
   `PrimitivePsiShortLeaf870.lean`, the short interval Siegel Walfisz bound for
   primitive nonprincipal characters of conductor at most a power of log X.

Both are CITATION WALLS of Huxley strength with the window X^(7/12 + eps/2);
Mathlib at the pinned version has no zero density estimate, no zero free region and no
Siegel theorem. No sorry is added by this file.

The chain, every link already on main and proved in Lean:
the two psi leaves, by `Split1122A12Corr.thetaChi_short_of_analytic_t12152`,
give the theta form; `Split1122A12Corr.a12Corr_of_thetaChi_short` gives the
named hypothesis `A12Corr` by partial summation;
`Task889.termD_low_theta_of_A12Corr` gives display 26 on the whole sealed low
range, every eps up to 5/6.

`termD_low_theta_of_psi_short` states the same reduction with the two leaves
as explicit hypotheses, so its axiom list is free of sorryAx. This file sits
beside the shared file because `EqualWindowInnerPrime889.lean` imports the
shared file, so the proof cannot be placed inside it.

No paper error is claimed. AI wrote the Lean code. Goldbach is open.
-/
import LeanLab.KumchevLiu2007.EqualWindowInnerPrime889
import LeanLab.KumchevLiu2007.SPLIT_thetaChi_short

namespace LeanLab.KumchevLiu2007.P14

open Real Complex MeasureTheory LeanLab.KumchevLiu2007 Task556a Task556d BlockSplit628
open scoped BigOperators Topology
attribute [local instance] Classical.propDecidable

/-- PROVED, CONDITIONAL ON the two cited short interval inputs, taken here as
hypotheses. P0088 page 7 display 26 on the low theta2 slice follows from the
modulus one short interval prime number theorem `huxley_psi_short` and the
primitive character bound `primitive_psi_short_leaf`. It has no placeholder proof. -/
theorem termD_low_theta_of_psi_short
    (hHuxley : type_of% @Split1122A12Corr.huxley_psi_short)
    (hPrimitive : type_of% @LeanLab.Task5823.primitive_psi_short_leaf) :
    type_of% @Task768e.leaf_termD_low_theta :=
  Task889.termD_low_theta_of_A12Corr
    (Split1122A12Corr.a12Corr_of_thetaChi_short
      (Split1122A12Corr.thetaChi_short_of_analytic_t12152 hHuxley hPrimitive))

/-- P0088 page 7 display 26, the fourth term of display 28 over M0, low theta2
slice. The statement is `Task768e.leaf_termD_low_theta` verbatim. No sorry of
its own; CONDITIONAL ON the open leaves `Split1122A12Corr.huxley_psi_short`
and `LeanLab.Task5823.primitive_psi_short_leaf`, so its axiom list still
shows sorryAx. -/
theorem leaf_termD_low_theta :
    ∀ B : ℝ, 0 < B → ∀ ε : ℝ, 0 < ε → ε ≤ 5 / 6 → ∀ η : ℝ, 0 < η →
      ∃ C X0 : ℝ, 0 < C ∧ ∀ X H : ℝ,
          X0 ≤ X →
          windowY X ε ^ (2 / 3 + η) * (Real.log X ^ B) ^ (-4 : ℤ) ≤ H →
          H < X ^ (7 / 18 + ε) * (Real.log X ^ B) ^ (-4 : ℤ) →
          H ≤ windowY X ε * (Real.log X ^ B) ^ (-4 : ℤ) →
        (∫ α in Set.Ioc (0 : ℝ) 1 ∩
            majorArcs (windowY X ε * (Real.log X ^ B) ^ (-2 : ℤ)) (Real.log X ^ B),
          ‖(primeSum X (windowY X ε) α -
              S1star X (windowY X ε) H (Real.log X ^ B) α) *
            S2star (windowY X ε) H (Real.log X ^ B) α‖) ≤
          C * Real.sqrt (windowY X ε) * (Real.log X ^ B) ^ (-(1 / 4 : ℝ)) :=
  termD_low_theta_of_psi_short Split1122A12Corr.huxley_psi_short
    LeanLab.Task5823.primitive_psi_short_leaf

/-- The statement above is the sealed target, with nothing changed. -/
example : type_of% @Task768e.leaf_termD_low_theta := leaf_termD_low_theta

end LeanLab.KumchevLiu2007.P14

#print axioms LeanLab.KumchevLiu2007.P14.termD_low_theta_of_psi_short
#print axioms LeanLab.KumchevLiu2007.P14.leaf_termD_low_theta
#print axioms LeanLab.KumchevLiu2007.Split1122A12Corr.huxley_psi_short
#print axioms LeanLab.Task5823.primitive_psi_short_leaf
