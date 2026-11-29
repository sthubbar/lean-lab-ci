import LeanLab.HelfgottMajor.Prep1122BinetSplit

/-!
The real Binet Laplace identities follow from the two forms of the digamma integral.
See DLMF 5.9.13 and 5.9.15 and Helfgott arXiv 1305.2897v4 page 34.

AI wrote the Lean code. Binary Goldbach is open.
-/

namespace LeanLab.HelfgottMajor.BinetLaplace735
open Complex MeasureTheory Set
open scoped Real

/-- The difference of reciprocals in the digamma Laplace integral has magnitude at most one. -/
private theorem laplace_kernel_bound (t : ℝ) (ht : 0 < t) :
    |1 / t - 1 / (1 - Real.exp (-t))| ≤ 1 := by
  have hden : 0 < 1 - Real.exp (-t) := sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr ht))
  have hupper : 1 / t ≤ 1 / (1 - Real.exp (-t)) :=
    one_div_le_one_div_of_le hden (by linarith [Real.add_one_le_exp (-t)])
  have hprod : Real.exp (-t) * (1 + t) ≤ 1 := by
    calc
      _ ≤ Real.exp (-t) * Real.exp t :=
        mul_le_mul_of_nonneg_left (by linarith [Real.add_one_le_exp t]) (Real.exp_pos _).le
      _ = _ := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  have hlower : 1 / (1 - Real.exp (-t)) ≤ 1 / t + 1 := by
    calc
      _ ≤ 1 / (t / (1 + t)) := by
        apply one_div_le_one_div_of_le (by positivity)
        rw [div_le_iff₀ (by positivity : 0 < 1 + t)]
        nlinarith only [hprod]
      _ = _ := by field_simp
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- The Binet Laplace integral in terms of the digamma function. -/
private theorem laplace_eq_log_sub_digamma (y : ℝ) (hy : 0 < y) :
    ((∫ s in Ioi (0 : ℝ), Real.exp (-(y * s)) * (1 / 2 - 1 / s + 1 / (Real.exp s - 1)) : ℝ) : ℂ) =
      Complex.log (y : ℂ) - 1 / (2 * (y : ℂ)) - digamma (y : ℂ) := by
  let E (s : ℝ) := Real.exp (-(y * s))
  let K (s : ℝ) := 1 / s - 1 / (1 - Real.exp (-s))
  have hrate : -y < 0 := neg_lt_zero.mpr hy
  have heq : E = fun s => Real.exp (-y * s) := by ext s; simp [E]
  have hE : IntegrableOn E (Ioi (0 : ℝ)) := by rw [heq]; exact integrableOn_exp_mul_Ioi hrate 0
  have hEval : ∫ s in Ioi (0 : ℝ), E s = 1 / y := by
    rw [heq, integral_exp_mul_Ioi hrate]; simp
  have hK : IntegrableOn (fun s => K s * E s) (Ioi (0 : ℝ)) := by
    refine hE.mono' (Measurable.aestronglyMeasurable (by dsimp only [K, E]; fun_prop)) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
    rw [norm_mul, Real.norm_eq_abs (K s), Real.norm_eq_abs (E s), abs_of_pos (Real.exp_pos _)]
    exact (mul_le_mul_of_nonneg_right (laplace_kernel_bound s hs) (Real.exp_pos _).le).trans_eq (one_mul _)
  have hsplit : ∫ s in Ioi (0 : ℝ), E s * (1 / 2 - 1 / s + 1 / (Real.exp s - 1)) =
      ∫ s in Ioi (0 : ℝ), -(1 / 2) * E s - K s * E s := by
    refine setIntegral_congr_fun measurableSet_Ioi (fun s hs => ?_)
    have hs₀ : 0 < s := hs
    have hne : Real.exp s - 1 ≠ 0 := (sub_pos.mpr (Real.one_lt_exp_iff.mpr hs₀)).ne'
    have hh : 1 / (1 - Real.exp (-s)) = 1 + 1 / (Real.exp s - 1) := by
      have hinv : 1 - (Real.exp s)⁻¹ ≠ 0 := by
        rw [← Real.exp_neg]
        exact (sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hs₀))).ne'
      rw [Real.exp_neg]
      field_simp [hinv, hne, (Real.exp_pos s).ne']
      ring
    dsimp only [K]
    rw [hh]
    ring
  have hD := Prep1122BinetSplit.digamma_log_laplace (y : ℂ) (by simpa using hy)
  have hcast :
      (∫ s in Ioi (0 : ℝ), (1 / (s : ℂ) - 1 / (1 - (Real.exp (-s) : ℂ))) *
        Complex.exp (-(s : ℂ) * (y : ℂ))) = ((∫ s in Ioi (0 : ℝ), K s * E s : ℝ) : ℂ) := by
    rw [← integral_complex_ofReal]
    refine setIntegral_congr_fun measurableSet_Ioi (fun s _ => ?_)
    dsimp only [K, E]
    push_cast
    rw [show -(s : ℂ) * (y : ℂ) = -((y : ℂ) * (s : ℂ)) by ring]
  rw [hcast] at hD
  change ((∫ s in Ioi (0 : ℝ), E s * (1 / 2 - 1 / s + 1 / (Real.exp s - 1)) : ℝ) : ℂ) = _
  rw [hsplit, integral_sub (hE.const_mul _) hK, integral_const_mul, hEval]
  push_cast
  linear_combination hD

/-- The Planck and Laplace integrals in the two Binet formulas have the same value after the
factor of two on the Planck integral. -/
theorem two_binetJ_eq_laplace (y : ℝ) (hy : 0 < y) :
    2 * (∫ t in Ioi (0 : ℝ), (t : ℂ) / (((t : ℂ) ^ 2 + (y : ℂ) ^ 2) * ((Real.exp (2 * π * t) : ℂ) - 1))) =
      ((∫ s in Ioi (0 : ℝ), Real.exp (-(y * s)) * (1 / 2 - 1 / s + 1 / (Real.exp s - 1)) : ℝ) : ℂ) := by
  rw [laplace_eq_log_sub_digamma y hy]
  have h := Prep1122BinetSplit.binet_formula (y : ℂ) (by simpa using hy)
  linear_combination h

/-- The first difference of the Binet Laplace integral follows from the digamma recurrence. -/
theorem binetLaplace_sub (x : ℝ) (hx : 0 < x) :
    (∫ s in Ioi (0 : ℝ), Real.exp (-((x + 1) * s)) * (1 / 2 - 1 / s + 1 / (Real.exp s - 1))) -
      (∫ s in Ioi (0 : ℝ), Real.exp (-(x * s)) * (1 / 2 - 1 / s + 1 / (Real.exp s - 1))) =
      Real.log (x + 1) - Real.log x - 1 / (2 * (x + 1)) - 1 / (2 * x) := by
  have hx₁ : 0 < x + 1 := by positivity
  apply Complex.ofReal_injective
  rw [Complex.ofReal_sub, laplace_eq_log_sub_digamma (x + 1) hx₁, laplace_eq_log_sub_digamma x hx]
  have hpole (n : ℕ) : (x : ℂ) ≠ -(n : ℂ) := by
    intro h
    have hr := congrArg Complex.re h
    simp only [ofReal_re, neg_re, natCast_re] at hr
    linarith [Nat.cast_nonneg (α := ℝ) n]
  push_cast
  rw [digamma_apply_add_one _ hpole, Complex.ofReal_log hx₁.le, Complex.ofReal_log hx.le]
  push_cast
  have hxne : (x : ℂ) ≠ 0 := by exact_mod_cast hx.ne'
  field_simp
  ring

end LeanLab.HelfgottMajor.BinetLaplace735
