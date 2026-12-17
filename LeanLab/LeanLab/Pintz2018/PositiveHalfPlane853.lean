import LeanLab.Pintz2018.Certificates117Core

/-!
# The Pintz transform on the right half-plane

AI wrote the Lean code. Binary Goldbach is open.
-/

namespace LeanLab.Pintz2018

open Filter MeasureTheory

/-- The kernel mass bounds the transform norm on the closed right half-plane. -/
theorem Gc_norm_le_mass (z : ℂ) (hz : 0 ≤ z.re) : ‖Gc z‖ ≤ 8 / 9 := by
  let f (u : ℝ) := Complex.exp (-z * (u : ℂ)) * (gP u : ℂ)
  have hf : Continuous f := by unfold f gP; fun_prop
  calc
    ‖Gc z‖ ≤ ∫ u in (0 : ℝ)..2, ‖f u‖ :=
      intervalIntegral.norm_integral_le_integral_norm (by norm_num)
    _ ≤ ∫ u in (0 : ℝ)..2, gP u := by
      apply intervalIntegral.integral_mono_on (by norm_num)
        (hf.norm.intervalIntegrable _ _) (gP_cont.intervalIntegrable _ _)
      intro u hu
      have hg := gP_nonneg u hu.1 hu.2
      have harg : (-z * (u : ℂ)).re = -z.re * u := by
        simp [Complex.mul_re]
      have he := Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hz) hu.1)
      simp only [f, norm_mul, Complex.norm_exp, harg, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg hg]
      simpa only [one_mul] using mul_le_mul_of_nonneg_right he hg
    _ = _ := gP_integral

/-- Condition 1 for the Pintz transform, display 4.22 on page 15. -/
theorem Gc_re_nonneg_right_half_plane (z : ℂ) (hz : 0 ≤ z.re) : 0 ≤ (Gc z).re := by
  let f (w : ℂ) := Complex.exp (-Gc w)
  have hdiff : Differentiable ℂ Gc :=
    fun w => (Gc_hasDerivAt_integral w).differentiableAt
  have hf : Differentiable ℂ f := hdiff.neg.cexp
  have hbound (w : ℂ) (hw : 0 ≤ w.re) : ‖f w‖ ≤ Real.exp (8/9) := by
    change ‖Complex.exp (-Gc w)‖ ≤ _
    rw [Complex.norm_exp, Complex.neg_re, Real.exp_le_exp]
    exact (neg_le_abs (Gc w).re).trans
      ((Complex.abs_re_le_norm _).trans (Gc_norm_le_mass w hw))
  have h : ‖f z‖ ≤ 1 := by
    refine PhragmenLindelof.right_half_plane_of_bounded_on_real hf.diffContOnCl ?_ ?_ ?_ hz
    · refine ⟨0, by norm_num, 0, Asymptotics.IsBigO.of_bound (Real.exp (8/9)) ?_⟩
      refine eventually_inf_principal.2 <| Eventually.of_forall fun w hw => ?_
      simpa only [zero_mul, Real.exp_zero, Real.norm_eq_abs, abs_one, mul_one] using
        hbound w ((show 0 < w.re from hw).le)
    · refine ⟨Real.exp (8/9), ?_⟩
      exact (eventually_ge_atTop (0 : ℝ)).mono fun w hw => hbound (w : ℂ)
        (by simpa only [Complex.ofReal_re] using hw)
    · intro t
      change ‖Complex.exp (-Gc ((t : ℂ)*Complex.I))‖ ≤ 1
      rw [Complex.norm_exp, Complex.neg_re, Real.exp_le_one_iff]
      exact neg_nonpos.mpr (Gc_imaginary_nonneg t)
  change ‖Complex.exp (-Gc z)‖ ≤ 1 at h
  rw [Complex.norm_exp, Complex.neg_re, Real.exp_le_one_iff] at h
  exact neg_nonpos.mp h

end LeanLab.Pintz2018
