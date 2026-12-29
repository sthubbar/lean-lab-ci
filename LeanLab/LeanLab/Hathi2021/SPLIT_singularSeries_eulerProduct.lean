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

/-- LEAF: the complex Euler product. Assuming absolute summability of the defining
series, the product over primes of the local factor one plus A of r at p converges to
the shifted complex series of A of r. -/
theorem singularCoefficient_eulerProduct_hasProd_k7q2 (r : ℤ)
    (hsum : Summable (fun q : ℕ => ‖singularCoefficient r (q + 1)‖)) :
    HasProd (fun p : Nat.Primes => (1 : ℂ) + singularCoefficient r (p : ℕ))
      (∑' q : ℕ, singularCoefficient r (q + 1)) := by
  sorry

/-- LEAF: real-part extraction from a complex product of real-cast factors. If a family
of real numbers, cast to complex, has a complex HasProd with limit L, then the real
family has a real HasProd with limit the real part of L. -/
theorem hasProd_re_of_hasProd_ofReal_k7q2 (a : Nat.Primes → ℝ) (L : ℂ)
    (h : HasProd (fun p : Nat.Primes => ((a p : ℝ) : ℂ)) L) :
    HasProd a L.re := by
  sorry

/-- The target statement, assembled from the three leaves. -/
theorem singularSeries_eulerProduct_split (r : ℤ) :
    singularSeries r = ∏' p : Nat.Primes, (1 + (singularCoefficient r (p : ℕ)).re) := by
  classical
  have hsum := singularCoefficient_norm_summable_k7q2 r
  have hprod := singularCoefficient_eulerProduct_hasProd_k7q2 r hsum
  have hcast : (fun p : Nat.Primes => (1 : ℂ) + singularCoefficient r (p : ℕ)) =
      (fun p : Nat.Primes => ((1 + (singularCoefficient r (p : ℕ)).re : ℝ) : ℂ)) := by
    funext p
    letI : Fact p.val.Prime := ⟨p.prop⟩
    exact LeanLab.Hathi2021.Decomp570aLeavesMajor.prime_local_factor_real p.val r
  rw [hcast] at hprod
  have hreal := hasProd_re_of_hasProd_ofReal_k7q2
    (fun p : Nat.Primes => 1 + (singularCoefficient r (p : ℕ)).re)
    (∑' q : ℕ, singularCoefficient r (q + 1)) hprod
  unfold singularSeries
  exact hreal.tprod_eq.symm

#print axioms singularSeries_eulerProduct_split

end LeanLab.Hathi2021.Decomp570aLeavesMajorP2
