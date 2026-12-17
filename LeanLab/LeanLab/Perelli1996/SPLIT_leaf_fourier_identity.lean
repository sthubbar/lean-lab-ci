/-
Split of `leaf_fourier_identity` in `Perelli1996/SPLIT_theorem1.lean` into
six elementary leaves: the exponential kernel rewrite, unit-interval
orthogonality at integer frequencies, the integral of one product term,
expansion and interchange of the squared sum integral, collapse of the
double sum, and identification of the resulting diagonal sum with `R`.
`leaf_fourier_identity_split` is assembled from these leaves with no `sorry`.
-/
import LeanLab.Perelli1996.SPLIT_theorem1

namespace LeanLab.Perelli1996.EncA
open Real Filter Topology ArithmeticFunction Polynomial
open LeanLab.ExceptionalSet.Pintz2021 (EPoly EPoly_le PolyLogPowerSaving)

attribute [local instance] Classical.propDecidable

/-- LEAF: Exponential kernel rewrite. The kernel `e x` equals the complex
exponential `exp (I * (2 * pi * x))` for every real `x`. This is the
definitional normalization used before integrating a product of kernels. -/
theorem leaf_e_eq_exp (x : ℝ) :
    LeanLab.PerelliPintz1992.e x =
      Complex.exp (Complex.I * (2 * Real.pi * (x : ℂ))) := by
  sorry

/-- LEAF: Unit-interval orthogonality at integer frequencies. For every
integer `z`, the integral over `[0, 1]` of `e (z * alpha)` equals one when
`z = 0` and zero otherwise. This is the geometric-series evaluation that
kills all off-diagonal frequencies. -/
theorem leaf_e_integral_int (z : ℤ) :
    (∫ α in Set.Icc (0 : ℝ) 1,
      LeanLab.PerelliPintz1992.e ((z : ℝ) * α)) =
      if z = 0 then 1 else 0 := by
  sorry

/-- LEAF: Integral of one product term. For natural numbers `m, p, q`, the
integral over `[0, 1]` of the product of the two von Mangoldt weighted
kernels at frequencies `p` and `q` with the kernel at frequency `-m` equals
`Lambda p * Lambda q` when `p + q = m` and zero otherwise. This is the
term-by-term orthogonality computation in the double sum. -/
theorem leaf_term_integral (m p q : ℕ) :
    (∫ α in Set.Icc (0 : ℝ) 1,
      ((ArithmeticFunction.vonMangoldt p : ℂ) *
          LeanLab.PerelliPintz1992.e ((p : ℝ) * α)) *
        ((ArithmeticFunction.vonMangoldt q : ℂ) *
          LeanLab.PerelliPintz1992.e ((q : ℝ) * α)) *
        LeanLab.PerelliPintz1992.e (-((m) : ℝ) * α)) =
      if p + q = m then
        ((ArithmeticFunction.vonMangoldt p *
          ArithmeticFunction.vonMangoldt q : ℝ) : ℂ)
      else 0 := by
  sorry

/-- LEAF: Expansion and interchange of the integral. The integral over
`[0, 1]` of the squared finite prime sum times `e (-m * alpha)` equals the
double sum over `p, q` in `range (M + 1)` of the individual term integrals.
This combines squaring the sum, expanding the product and interchanging the
finite sum with the Bochner integral using continuity on the compact
interval. -/
theorem leaf_expand_integral (M m : ℕ) :
    (∫ α in Set.Icc (0 : ℝ) 1,
      ((∑ r ∈ Finset.range (M + 1),
              (ArithmeticFunction.vonMangoldt r : ℂ) *
                LeanLab.PerelliPintz1992.e ((r : ℝ) * α))) ^ 2 *
              LeanLab.PerelliPintz1992.e (-((m) : ℝ) * α)) =
      ∑ p ∈ Finset.range (M + 1), ∑ q ∈ Finset.range (M + 1),
        ∫ α in Set.Icc (0 : ℝ) 1,
          ((ArithmeticFunction.vonMangoldt p : ℂ) *
              LeanLab.PerelliPintz1992.e ((p : ℝ) * α)) *
            ((ArithmeticFunction.vonMangoldt q : ℂ) *
              LeanLab.PerelliPintz1992.e ((q : ℝ) * α)) *
            LeanLab.PerelliPintz1992.e (-((m) : ℝ) * α) := by
  sorry

/-- LEAF: Collapse of the double sum. For `m ≤ M`, the double sum over
`p, q` in `range (M + 1)` of the conditional von Mangoldt product supported
on `p + q = m` equals the single diagonal sum over `p` in `range (m + 1)`
of `Lambda p * Lambda (m - p)`. This is the unique-solution elimination of
`q = m - p` together with the range truncation. -/
theorem leaf_double_sum_collapse (M m : ℕ) (hm : m ≤ M) :
    (∑ p ∈ Finset.range (M + 1), ∑ q ∈ Finset.range (M + 1),
      if p + q = m then
        ((ArithmeticFunction.vonMangoldt p *
          ArithmeticFunction.vonMangoldt q : ℝ) : ℂ)
      else 0) =
    (∑ p ∈ Finset.range (m + 1),
      ((ArithmeticFunction.vonMangoldt p *
        ArithmeticFunction.vonMangoldt (m - p) : ℝ) : ℂ)) := by
  sorry

/-- LEAF: Identification of the diagonal sum with `R m`. The diagonal sum
over `p` in `range (m + 1)` of `Lambda p * Lambda (m - p)` cast to the
complex numbers equals `(R m : ℂ)`. This is the final unfolding of the
diagonal representation sum. -/
theorem leaf_sum_eq_R (m : ℕ) :
    (∑ p ∈ Finset.range (m + 1),
      ((ArithmeticFunction.vonMangoldt p *
        ArithmeticFunction.vonMangoldt (m - p) : ℝ) : ℂ)) = (R m : ℂ) := by
  sorry

/-- Assembly: the Fourier orthogonality identity for `m ≤ M`. Rewrite the
integral by expansion and interchange, evaluate each term by integer
frequency orthogonality, collapse the double sum by `q = m - p`, and
identify the diagonal sum with `R m`. -/
theorem leaf_fourier_identity_split (M m : ℕ) (hm : m ≤ M) :
    (∫ α in Set.Icc (0 : ℝ) 1,
      ((∑ r ∈ Finset.range (M + 1),
              (ArithmeticFunction.vonMangoldt r : ℂ) *
                LeanLab.PerelliPintz1992.e ((r : ℝ) * α))) ^ 2 *
              LeanLab.PerelliPintz1992.e (-((m) : ℝ) * α)) = (R m : ℂ) := by
  rw [leaf_expand_integral M m]
  simp_rw [leaf_term_integral m]
  rw [leaf_double_sum_collapse M m hm, leaf_sum_eq_R m]

end LeanLab.Perelli1996.EncA
