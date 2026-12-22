import Mathlib.Analysis.LocallyConvex.AbsConvexOpen
import Mathlib.Analysis.SpecialFunctions.Gamma.BohrMollerup
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Cotangent
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.NumberTheory.ZetaValues

/-!
Derived Bernoulli kernel bounds for the digamma remainder in P0014 page 34 display 4.10.
The partial fraction adapter follows Prep1122BinetSplit and uses Mathlib cot_series_rep'.
AI wrote the Lean code. Binary Goldbach is open.
-/

namespace LeanLab.HelfgottMajor.DigammaStirling689
open Complex Real

/-- A two term bound on the hyperbolic cotangent remainder.
Derived support for the Binet kernel in P0014 page 34 display 4.10. -/
theorem coth_remainder_bounds (y : ℝ) (hy : 0 < y) :
    0 ≤ π ^ 2 / 3 * y - (π * (Real.cosh (π * y) / Real.sinh (π * y)) - 1 / y) ∧
      π ^ 2 / 3 * y - (π * (Real.cosh (π * y) / Real.sinh (π * y)) - 1 / y) ≤
        π ^ 4 / 45 * y ^ 3 := by
  have hcoth (y : ℝ) (hy : 0 < y) :
      HasSum (fun n : ℕ => 2 * y / (y ^ 2 + ((n : ℝ) + 1) ^ 2))
        (Real.pi * (Real.cosh (Real.pi * y) / Real.sinh (Real.pi * y)) - 1 / y) := by
    have hx : (I * y : ℂ) ∈ integerComplement := by
      rw [mem_integerComplement_iff]
      rintro ⟨n, hn⟩
      have h2 := congrArg Complex.im hn
      simp at h2
      linarith
    have hs := (summable_cotTerm hx).hasSum
    have hs1 := cot_series_rep' hx
    simp only [cotTerm] at hs
    rw [← hs1] at hs
    have hs2 := hs.mul_left I
    have hy0 : (y : ℂ) ≠ 0 := by exact_mod_cast hy.ne'
    have hsh : Real.sinh (Real.pi * y) ≠ 0 := by
      have := Real.sinh_pos_iff.mpr (by positivity : 0 < Real.pi * y); exact this.ne'
    have hshC : Complex.sinh ((Real.pi * y : ℝ) : ℂ) ≠ 0 := by
      rw [← Complex.ofReal_sinh]; exact_mod_cast hsh
    rw [← Complex.hasSum_ofReal]
    convert hs2 using 1
    · funext n
      have hd : ((y : ℂ) ^ 2 + ((n : ℂ) + 1) ^ 2) ≠ 0 := by
        have : (0 : ℝ) < y ^ 2 + ((n : ℝ) + 1) ^ 2 := by positivity
        exact_mod_cast this.ne'
      have h1 : I * y - ((n : ℂ) + 1) ≠ 0 := by
        intro h; have := congrArg Complex.re h; simp at this; linarith
      have h2 : I * y + ((n : ℂ) + 1) ≠ 0 := by
        intro h; have := congrArg Complex.re h; simp at this; linarith
      push_cast
      rw [div_add_div _ _ h1 h2, mul_div_assoc', div_eq_div_iff hd (mul_ne_zero h1 h2)]
      linear_combination (-(2 : ℂ) * y * (y ^ 2 + ((n : ℂ) + 1) ^ 2) + 2 * (y : ℂ) ^ 3) * I_sq
    · have hc : Complex.cot ((Real.pi : ℂ) * (I * y)) = Complex.cosh ((Real.pi * y : ℝ) : ℂ) /
          (Complex.sinh ((Real.pi * y : ℝ) : ℂ) * I) := by
        rw [Complex.cot, show (Real.pi : ℂ) * (I * y) = ((Real.pi * y : ℝ) : ℂ) * I by push_cast; ring,
          Complex.cos_mul_I, Complex.sin_mul_I]
      rw [hc, ← Complex.ofReal_cosh, ← Complex.ofReal_sinh]
      push_cast
      field_simp
  have h2 : HasSum (fun n : ℕ => 1 / ((n : ℝ) + 1) ^ 2) (π ^ 2 / 6) := by
    simpa using (hasSum_nat_add_iff' 1).mpr hasSum_zeta_two
  have h4 : HasSum (fun n : ℕ => 1 / ((n : ℝ) + 1) ^ 4) (π ^ 4 / 90) := by
    simpa using (hasSum_nat_add_iff' 1).mpr hasSum_zeta_four
  have hs := (h2.mul_left (2 * y)).sub (hcoth y hy)
  have hn (n : ℕ) : 0 ≤ 2 * y * (1 / ((n : ℝ) + 1) ^ 2) -
      2 * y / (y ^ 2 + ((n : ℝ) + 1) ^ 2) := by
    rw [mul_one_div]
    apply sub_nonneg.mpr
    exact div_le_div_of_nonneg_left (by positivity) (by positivity) (by nlinarith [sq_nonneg y])
  have hu (n : ℕ) : 2 * y * (1 / ((n : ℝ) + 1) ^ 2) -
      2 * y / (y ^ 2 + ((n : ℝ) + 1) ^ 2) ≤
        (2 * y ^ 3) * (1 / ((n : ℝ) + 1) ^ 4) := by
    have hn0 : 0 < (n : ℝ) + 1 := by positivity
    have hd : 0 < y ^ 2 + ((n : ℝ) + 1) ^ 2 := by positivity
    have he : 2 * y * (1 / ((n : ℝ) + 1) ^ 2) -
        2 * y / (y ^ 2 + ((n : ℝ) + 1) ^ 2) =
          2 * y ^ 3 / (((n : ℝ) + 1) ^ 2 * (y ^ 2 + ((n : ℝ) + 1) ^ 2)) := by
      field_simp
      ring
    rw [he, mul_one_div]
    apply div_le_div_of_nonneg_left (by positivity) (by positivity)
    nlinarith [mul_nonneg (sq_nonneg y) (sq_nonneg ((n : ℝ) + 1))]
  have hz : HasSum (fun _ : ℕ => (0 : ℝ)) 0 := hasSum_zero
  have hl := hasSum_le hn hz hs
  have hh := hasSum_le hu hs (h4.mul_left (2 * y ^ 3))
  constructor
  · convert hl using 1 <;> ring
  · convert hh using 1 <;> ring

/-- The two correction term Binet kernel remainder, from the cotangent series.
Derived support for P0014 page 34 display 4.10 and DLMF 5.11.2. -/
theorem planck_kernel_remainder_bounds (t : ℝ) (ht : 0 < t) :
    0 ≤ t / 12 - (1 / (Real.exp t - 1) - 1 / t + 1 / 2) ∧
      t / 12 - (1 / (Real.exp t - 1) - 1 / t + 1 / 2) ≤ t ^ 3 / 720 := by
  have ht0 : t ≠ 0 := ht.ne'
  have hp0 : π ≠ 0 := pi_pos.ne'
  have he0 : Real.exp t - 1 ≠ 0 := sub_ne_zero.mpr (ne_of_gt (Real.one_lt_exp_iff.mpr ht))
  have hsh : Real.sinh (t / 2) ≠ 0 := (Real.sinh_pos_iff.mpr (by linarith : 0 < t / 2)).ne'
  have he : Real.exp t = Real.exp (t / 2) ^ 2 := by
    rw [← Real.exp_nat_mul]
    congr 1
    ring
  have hc : Real.cosh (t / 2) / Real.sinh (t / 2) = (Real.exp t + 1) / (Real.exp t - 1) := by
    apply (div_eq_div_iff hsh he0).mpr
    rw [Real.cosh_eq, Real.sinh_eq, Real.exp_neg, he]
    have hhalf : Real.exp (t / 2) ≠ 0 := (Real.exp_pos _).ne'
    field_simp <;> ring
  have ha : π * (t / (2 * π)) = t / 2 := by field_simp <;> ring
  have hid : (1 / (2 * π)) *
      (π ^ 2 / 3 * (t / (2 * π)) -
        (π * (Real.cosh (π * (t / (2 * π))) / Real.sinh (π * (t / (2 * π)))) -
          1 / (t / (2 * π)))) =
      t / 12 - (1 / (Real.exp t - 1) - 1 / t + 1 / 2) := by
    rw [ha, hc]
    field_simp <;> ring
  have hupper : (1 / (2 * π)) * (π ^ 4 / 45 * (t / (2 * π)) ^ 3) = t ^ 3 / 720 := by
    field_simp <;> ring
  have hh := coth_remainder_bounds (t / (2 * π)) (by positivity)
  constructor
  · rw [← hid]
    exact mul_nonneg (by positivity) hh.1
  · rw [← hid, ← hupper]
    exact mul_le_mul_of_nonneg_left hh.2 (by positivity)

open MeasureTheory Set Filter
open scoped Topology

/-- The first Laplace moment used by the Binet correction on P0014 page 34 display 4.10. -/
theorem laplace_first_moment (z : ℂ) (hz : 0 < z.re) :
    (∫ x in Ioi (0 : ℝ), (x : ℂ) * Complex.exp (-(x : ℂ) * z)) = 1 / z ^ 2 := by
  have hz0 : z ≠ 0 := by intro h; simpa [h] using hz
  let E : ℝ → ℂ := fun x => Complex.exp (-(x : ℂ) * z)
  have hnE (x : ℝ) : ‖E x‖ = Real.exp (-z.re * x) := by
    simp only [E, Complex.norm_exp, Complex.mul_re, Complex.neg_re,
      Complex.ofReal_re, Complex.neg_im, Complex.ofReal_im, neg_zero, zero_mul, sub_zero]
    congr 1
    ring
  have hnA (x : ℝ) (hx : 0 < x) : ‖(x : ℂ) * E x‖ = x * Real.exp (-z.re * x) := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hx, hnE]
  have hRi : IntegrableOn (fun x : ℝ => x * Real.exp (-z.re * x)) (Ioi 0) := by
    apply Integrable.of_integral_ne_zero
    have h := Real.integral_rpow_mul_exp_neg_mul_Ioi (a := 2) (r := z.re) (by norm_num) hz
    have he : (fun x : ℝ => x * Real.exp (-z.re * x)) =
        fun x : ℝ => x ^ ((2 : ℝ) - 1) * Real.exp (-(z.re * x)) := by
      ext x
      norm_num
    rw [he, h, Real.Gamma_two]
    positivity
  have hAi : IntegrableOn (fun x : ℝ => (x : ℂ) * E x) (Ioi 0) := by
    apply hRi.mono' (Continuous.aestronglyMeasurable (by dsimp [E]; fun_prop))
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    exact (hnA x hx).le
  have hAt : Tendsto (fun x : ℝ => (x : ℂ) * E x) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hr : Tendsto (fun x : ℝ => x * Real.exp (-z.re * x)) atTop (𝓝 0) := by
      simpa using tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 1 z.re hz
    apply (tendsto_congr' ?_).mpr hr
    filter_upwards [Ioi_mem_atTop (0 : ℝ)] with x hx
    exact hnA x hx
  have hEt : Tendsto E atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hr : Tendsto (fun x : ℝ => Real.exp (-z.re * x)) atTop (𝓝 0) := by
      simpa using tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 0 z.re hz
    simpa only [hnE] using hr
  let P : ℝ → ℂ := fun x => -((x : ℂ) / z + 1 / z ^ 2) * E x
  have hPt : Tendsto P atTop (𝓝 0) := by
    have he : P = fun x : ℝ => -(1 / z) * ((x : ℂ) * E x) - (1 / z ^ 2) * E x := by
      ext x
      dsimp [P]
      ring
    rw [he]
    simpa only [mul_zero, sub_zero] using (hAt.const_mul (-(1 / z))).sub (hEt.const_mul (1 / z ^ 2))
  have hP (x : ℝ) (_hx : x ∈ Ici (0 : ℝ)) : HasDerivAt P ((x : ℂ) * E x) x := by
    have hb : HasDerivAt (fun x : ℝ => (x : ℂ)) (1 : ℂ) x :=
      Complex.ofRealCLM.hasDerivAt
    have hu : HasDerivAt (fun u : ℝ => -((u : ℂ) / z + 1 / z ^ 2)) (-(1 / z)) x := by
      simpa only [Pi.neg_apply] using! ((hb.div_const z).add_const (1 / z ^ 2)).neg
    have hv : HasDerivAt E (E x * (-z)) x := by
      simpa only [E, Pi.neg_apply, neg_one_mul] using! (hb.neg.mul_const z).cexp
    have hh := hu.mul hv
    change HasDerivAt P (-(1 / z) * E x + (-((x : ℂ) / z + 1 / z ^ 2)) * (E x * (-z))) x at hh
    have he : -(1 / z) * E x + (-((x : ℂ) / z + 1 / z ^ 2)) * (E x * (-z)) =
        (x : ℂ) * E x := by
      field_simp
      ring
    rw [he] at hh
    exact hh
  have h := integral_Ioi_of_hasDerivAt_of_tendsto' hP hAi hPt
  simpa [P, E] using h

end LeanLab.HelfgottMajor.DigammaStirling689
