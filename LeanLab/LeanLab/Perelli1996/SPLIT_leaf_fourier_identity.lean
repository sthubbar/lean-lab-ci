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
  unfold LeanLab.PerelliPintz1992.e
  congr 1
  push_cast
  ring

/-- LEAF: Unit-interval orthogonality at integer frequencies. For every
integer `z`, the integral over `[0, 1]` of `e (z * alpha)` equals one when
`z = 0` and zero otherwise. This is the geometric-series evaluation that
kills all off-diagonal frequencies. -/
theorem leaf_e_integral_int (z : ℤ) :
    (∫ α in Set.Icc (0 : ℝ) 1,
      LeanLab.PerelliPintz1992.e ((z : ℝ) * α)) =
      if z = 0 then 1 else 0 := by
  by_cases hz : z = 0
  · subst hz
    simp [LeanLab.PerelliPintz1992.e]
  · rw [if_neg hz]
    rw [MeasureTheory.integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
    have hfun : (fun α : ℝ => LeanLab.PerelliPintz1992.e ((z : ℝ) * α))
        = fun α : ℝ =>
          Complex.exp ((2 * Real.pi * Complex.I * (z : ℂ)) * α) := by
      funext α
      simp only [LeanLab.PerelliPintz1992.e]
      congr 1
      push_cast
      ring
    rw [hfun]
    have hc : (2 * Real.pi * Complex.I * (z : ℂ)) ≠ 0 := by
      simp [Complex.I_ne_zero, hz, Real.pi_ne_zero]
    rw [integral_exp_mul_complex hc]
    have hexp : Complex.exp (2 * Real.pi * Complex.I * (z : ℂ)) = 1 := by
      have h := Complex.exp_int_mul_two_pi_mul_I z
      convert h using 2
      ring
    simp [hexp, hc]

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
  have hfun : (fun α : ℝ =>
      ((ArithmeticFunction.vonMangoldt p : ℂ) *
          LeanLab.PerelliPintz1992.e ((p : ℝ) * α)) *
        ((ArithmeticFunction.vonMangoldt q : ℂ) *
          LeanLab.PerelliPintz1992.e ((q : ℝ) * α)) *
        LeanLab.PerelliPintz1992.e (-((m) : ℝ) * α))
      = fun α : ℝ =>
        ((ArithmeticFunction.vonMangoldt p *
          ArithmeticFunction.vonMangoldt q : ℝ) : ℂ) *
          LeanLab.PerelliPintz1992.e
            (((((p : ℤ) + (q : ℤ) - (m : ℤ) : ℤ) : ℝ)) * α) := by
    funext α
    simp only [LeanLab.PerelliPintz1992.e]
    have hsum : Complex.exp
          (2 * ↑Real.pi * Complex.I * (((p : ℝ) * α : ℝ) : ℂ)) *
          Complex.exp (2 * ↑Real.pi * Complex.I * (((q : ℝ) * α : ℝ) : ℂ)) *
          Complex.exp (2 * ↑Real.pi * Complex.I * ((((-((m : ℝ))) * α : ℝ) : ℂ)))
        = Complex.exp (2 * ↑Real.pi * Complex.I *
          (((((p : ℤ) + (q : ℤ) - (m : ℤ) : ℤ) : ℝ) * α : ℝ) : ℂ)) := by
      rw [← Complex.exp_add, ← Complex.exp_add]
      congr 1
      push_cast
      ring
    calc
      ((ArithmeticFunction.vonMangoldt p : ℂ) *
            Complex.exp (2 * ↑Real.pi * Complex.I * (((p : ℝ) * α : ℝ) : ℂ))) *
          ((ArithmeticFunction.vonMangoldt q : ℂ) *
            Complex.exp (2 * ↑Real.pi * Complex.I * (((q : ℝ) * α : ℝ) : ℂ))) *
          Complex.exp (2 * ↑Real.pi * Complex.I * ((((-((m : ℝ))) * α : ℝ) : ℂ)))
        = ((ArithmeticFunction.vonMangoldt p : ℂ) *
              (ArithmeticFunction.vonMangoldt q : ℂ)) *
            (Complex.exp (2 * ↑Real.pi * Complex.I * (((p : ℝ) * α : ℝ) : ℂ)) *
              Complex.exp (2 * ↑Real.pi * Complex.I * (((q : ℝ) * α : ℝ) : ℂ)) *
              Complex.exp (2 * ↑Real.pi * Complex.I * ((((-((m : ℝ))) * α : ℝ) : ℂ)))) := by
          ring
      _ = ((ArithmeticFunction.vonMangoldt p : ℂ) *
              (ArithmeticFunction.vonMangoldt q : ℂ)) *
            Complex.exp (2 * ↑Real.pi * Complex.I *
              (((((p : ℤ) + (q : ℤ) - (m : ℤ) : ℤ) : ℝ) * α : ℝ) : ℂ)) := by
          rw [hsum]
      _ = ((ArithmeticFunction.vonMangoldt p *
              ArithmeticFunction.vonMangoldt q : ℝ) : ℂ) *
            Complex.exp (2 * ↑Real.pi * Complex.I *
              (((((p : ℤ) + (q : ℤ) - (m : ℤ) : ℤ) : ℝ) * α : ℝ) : ℂ)) := by
          push_cast
          ring
  rw [hfun, MeasureTheory.integral_const_mul]
  rw [leaf_e_integral_int ((p : ℤ) + (q : ℤ) - (m : ℤ))]
  have hz : ((p : ℤ) + (q : ℤ) - (m : ℤ) = 0) ↔ p + q = m := by omega
  by_cases hpq : p + q = m
  · rw [if_pos (hz.mpr hpq), if_pos hpq]
    simp
  · rw [if_neg (mt hz.mp hpq), if_neg hpq]
    simp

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
  have h_cont_e : Continuous (fun x : ℝ => LeanLab.PerelliPintz1992.e x) := by
    unfold LeanLab.PerelliPintz1992.e
    fun_prop
  have hterm_cont : ∀ (p q : ℕ), Continuous (fun α : ℝ =>
      ((ArithmeticFunction.vonMangoldt p : ℂ) *
              LeanLab.PerelliPintz1992.e ((p : ℝ) * α)) *
            ((ArithmeticFunction.vonMangoldt q : ℂ) *
              LeanLab.PerelliPintz1992.e ((q : ℝ) * α)) *
            LeanLab.PerelliPintz1992.e (-((m) : ℝ) * α)) := by
    intro p q
    have hp : Continuous (fun α : ℝ =>
        LeanLab.PerelliPintz1992.e ((p : ℝ) * α)) :=
      h_cont_e.comp (continuous_const.mul continuous_id)
    have hq : Continuous (fun α : ℝ =>
        LeanLab.PerelliPintz1992.e ((q : ℝ) * α)) :=
      h_cont_e.comp (continuous_const.mul continuous_id)
    have hm : Continuous (fun α : ℝ =>
        LeanLab.PerelliPintz1992.e (-((m) : ℝ) * α)) :=
      h_cont_e.comp (continuous_const.mul continuous_id)
    fun_prop
  simp_rw [pow_two, Finset.sum_mul_sum]
  simp_rw [Finset.sum_mul]
  rw [MeasureTheory.integral_finsetSum]
  · refine Finset.sum_congr rfl ?_
    intro p hp
    exact MeasureTheory.integral_finsetSum (Finset.range (M + 1))
      (fun q hq => (hterm_cont p q).integrableOn_Icc)
  · intro p hp
    exact MeasureTheory.integrable_finsetSum (Finset.range (M + 1))
      (fun q hq => (hterm_cont p q).integrableOn_Icc)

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
  let F : ℕ → ℕ → ℂ := fun p q =>
    ((ArithmeticFunction.vonMangoldt p *
      ArithmeticFunction.vonMangoldt q : ℝ) : ℂ)
  have h1 : (∑ p ∈ Finset.range (M + 1),
        ∑ q ∈ Finset.range (M + 1),
          if p + q = m then F p q else 0)
      = ∑ p ∈ Finset.range (M + 1),
          (if p ≤ m then F p (m - p) else 0) := by
    refine Finset.sum_congr rfl ?_
    intro p hp
    by_cases hpm : p ≤ m
    · rw [if_pos hpm]
      have hqmem : m - p ∈ Finset.range (M + 1) := by
        rw [Finset.mem_range]
        omega
      rw [Finset.sum_eq_single (m - p)]
      · simp [F, Nat.add_sub_cancel' hpm]
      · intro q hq hqne
        have hpq : p + q ≠ m := by
          intro h
          apply hqne
          omega
        simp [hpq]
      · intro hnot
        exact absurd hqmem hnot
    · rw [if_neg hpm]
      apply Finset.sum_eq_zero
      intro q hq
      have hpq : p + q ≠ m := by omega
      simp [hpq]
  rw [h1]
  have h2 : (∑ p ∈ Finset.range (M + 1),
        (if p ≤ m then F p (m - p) else 0))
      = ∑ p ∈ Finset.range (m + 1), F p (m - p) := by
    have hsub : Finset.range (m + 1) ⊆ Finset.range (M + 1) := by
      intro p hp
      rw [Finset.mem_range] at hp ⊢
      omega
    have hzero : ∀ p ∈ Finset.range (M + 1), p ∉ Finset.range (m + 1) →
        (if p ≤ m then F p (m - p) else 0) = 0 := by
      intro p hp hpnot
      rw [Finset.mem_range] at hp hpnot
      have hpgt : ¬ p ≤ m := by omega
      simp [hpgt]
    calc
      (∑ p ∈ Finset.range (M + 1),
          (if p ≤ m then F p (m - p) else 0))
          = ∑ p ∈ Finset.range (m + 1),
              (if p ≤ m then F p (m - p) else 0) :=
            (Finset.sum_subset hsub hzero).symm
      _ = ∑ p ∈ Finset.range (m + 1), F p (m - p) := by
            refine Finset.sum_congr rfl ?_
            intro p hp
            rw [Finset.mem_range] at hp
            simp [show p ≤ m by omega]
  exact h2

/-- LEAF: Identification of the diagonal sum with `R m`. The diagonal sum
over `p` in `range (m + 1)` of `Lambda p * Lambda (m - p)` cast to the
complex numbers equals `(R m : ℂ)`. This is the final unfolding of the
diagonal representation sum. -/
theorem leaf_sum_eq_R (m : ℕ) :
    (∑ p ∈ Finset.range (m + 1),
      ((ArithmeticFunction.vonMangoldt p *
        ArithmeticFunction.vonMangoldt (m - p) : ℝ) : ℂ)) = (R m : ℂ) := by
  simp [LeanLab.Perelli1996.EncA.R, LeanLab.PerelliPintz1992.r]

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
