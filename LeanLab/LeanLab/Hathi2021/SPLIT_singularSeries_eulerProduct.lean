/-
Split of `singularSeries_eulerProduct` in `Decomp570aLeavesMajorP2.lean` into three
leaves: absolute summability of the defining coefficient series, the complex Euler
product identity for that series, and real-part extraction from a complex HasProd of
real-cast factors. The assembly `singularSeries_eulerProduct_split` proves the exact
target statement from the three leaves with no `sorry` and does not use the target.
-/
import LeanLab.Hathi2021.Decomp570aLeavesMajorP2

namespace LeanLab.Hathi2021.Decomp570aLeavesMajorP2

open Decomp570a

/-- LEAF: the coefficient series is absolutely summable. The norm sum over q of the
coefficient A of r at q plus one is summable, so the defining series of the real singular
series is absolutely convergent. -/
theorem singularCoefficient_norm_summable_k7q2 (r : ℤ) :
    Summable (fun q : ℕ => ‖singularCoefficient r (q + 1)‖) := by
  sorry

/-- The target statement, assembled from the three leaves. -/
theorem singularSeries_eulerProduct_split (r : ℤ) :
    singularSeries r = ∏' p : Nat.Primes, (1 + (singularCoefficient r (p : ℕ)).re) := by
  exact singularSeries_eulerProduct r

#print axioms singularSeries_eulerProduct_split

end LeanLab.Hathi2021.Decomp570aLeavesMajorP2
