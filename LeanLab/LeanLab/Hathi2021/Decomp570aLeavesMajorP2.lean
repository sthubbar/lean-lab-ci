/-
P0101 Hu 2019, DOI https://doi.org/10.4064/aa190121-10-4.
Second split, burst-20261122 S123, of the leaf `singularSeries_nonneg` of
Decomp570aLeavesMajor, page 193 definition of the singular series S of n.
The leaf is assembled as `singularSeries_nonneg_of_leaves` from the Euler product
of S of n and the nonnegativity of each local factor.
AI wrote this Lean code. Binary Goldbach is OPEN.
-/
import LeanLab.Hathi2021.SPLIT_majorIntegral_asymptotic_residual

namespace LeanLab.Hathi2021.Decomp570aLeavesMajorP2

open Decomp570a Decomp570aLeavesMajor

/-- LEAF: the complex Euler product. Assuming absolute summability of the defining
series, the product over primes of the local factor one plus A of r at p converges to
the shifted complex series of A of r. -/
theorem singularCoefficient_eulerProduct_hasProd_k7q2 (r : ℤ)
    (hsum : Summable (fun q : ℕ => ‖singularCoefficient r (q + 1)‖)) :
    HasProd (fun p : Nat.Primes => (1 : ℂ) + singularCoefficient r (p : ℕ))
      (∑' q : ℕ, singularCoefficient r (q + 1)) := by
  have hfull : Summable (fun q : ℕ => ‖singularCoefficient r q‖) :=
    (summable_nat_add_iff 1).mp hsum
  have hshift := hfull.of_norm.sum_add_tsum_nat_add 1
  simp only [Finset.sum_range_one, singularCoefficient_zero, zero_add] at hshift
  have hpowers (p : Nat.Primes) : (∑' k : ℕ, singularCoefficient r (p.val ^ k)) =
      (1 : ℂ) + singularCoefficient r p.val := by
    letI : Fact p.val.Prime := ⟨p.prop⟩
    exact prime_power_series p.val r
  have hprod := EulerProduct.eulerProduct_hasProd (singularCoefficient_one r)
    (fun {m n} h => singularCoefficient_multiplicative r m n h) hfull
    (singularCoefficient_zero r)
  simpa only [hpowers, ← hshift] using hprod

/-- LEAF: real-part extraction from a complex product of real-cast factors. If a family
of real numbers, cast to complex, has a complex HasProd with limit L, then the real
family has a real HasProd with limit the real part of L. -/
theorem hasProd_re_of_hasProd_ofReal_k7q2 (a : Nat.Primes → ℝ) (L : ℂ)
    (h : HasProd (fun p : Nat.Primes => ((a p : ℝ) : ℂ)) L) :
    HasProd a L.re := by
  have hlim := Complex.continuous_re.continuousAt.tendsto.comp h
  simpa only [HasProd, Function.comp_def, ← Complex.ofReal_prod, Complex.ofReal_re] using hlim

/-- LEAF: Hu page 193, the Euler product of the singular series S of n for one prime
and two prime squares: the coefficient A of n and q is real, multiplicative in q,
vanishes on higher prime powers, and the series is absolutely convergent, so S of n
is the product over primes p of one plus the real part of A of n and p.
Class HARD. P0101 page 193 definition of S of n, standard Euler product. -/
theorem singularSeries_eulerProduct (r : ℤ) :
    singularSeries r = ∏' p : Nat.Primes, (1 + (singularCoefficient r (p : ℕ)).re) := by
  by_cases hr : r = 0
  · subst r
    rw [singularSeries_eq_zero_of_even 0 (by simp)]
    symm
    apply tprod_of_exists_eq_zero
    refine ⟨⟨2, Nat.prime_two⟩, ?_⟩
    have h := congrArg Complex.re (prime_local_factor_two 0)
    simpa using h
  · have hsum := singularCoefficient_norm_summable_of_ne_zero r hr
    have hprod := singularCoefficient_eulerProduct_hasProd_k7q2 r hsum
    have hreal := hprod.congr_fun (g :=
      fun p : Nat.Primes => ((1 + (singularCoefficient r p.val).re : ℝ) : ℂ)) (fun p => by
        letI : Fact p.val.Prime := ⟨p.prop⟩
        exact (prime_local_factor_real p.val r).symm)
    exact (hasProd_re_of_hasProd_ofReal_k7q2 _ _ hreal).tprod_eq.symm

/-- LEAF: Hu page 193, each local factor one plus A of n and p is nonnegative, since
it is p times the normalized count of solutions modulo p of the local congruence
x plus y squared plus z squared equal to n with x, y, z prime to p.
Class MEDIUM. P0101 page 193 definition of S of n, local densities. -/
theorem localFactor_nonneg (r : ℤ) (p : Nat.Primes) :
    0 ≤ 1 + (singularCoefficient r (p : ℕ)).re := by
  letI : Fact p.val.Prime := ⟨p.prop⟩
  exact Decomp570aLeavesMajor.prime_local_factor_nonneg p.val r

/-- Hu page 193. The leaf `singularSeries_nonneg` of Decomp570aLeavesMajor, with its
exact statement, from the Euler product and the local factor bound. -/
theorem singularSeries_nonneg_of_leaves (r : ℤ) : 0 ≤ singularSeries r := by
  rw [singularSeries_eulerProduct r]
  exact tprod_nonneg fun p => localFactor_nonneg r p

#print axioms singularCoefficient_eulerProduct_hasProd_k7q2
#print axioms hasProd_re_of_hasProd_ofReal_k7q2
#print axioms singularSeries_eulerProduct
#print axioms localFactor_nonneg

end LeanLab.Hathi2021.Decomp570aLeavesMajorP2

#print axioms LeanLab.Hathi2021.Decomp570aLeavesMajorP2.singularSeries_nonneg_of_leaves
