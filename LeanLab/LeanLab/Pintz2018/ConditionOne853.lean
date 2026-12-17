import LeanLab.Pintz2018.KernelFormulas853
import LeanLab.Pintz2018.PositiveHalfPlane853

/-!
# Condition 1 for the scaled Pintz kernel

AI wrote the Lean code. Binary Goldbach is open.
-/

namespace LeanLab.Pintz2018

open Set
open scoped Interval

/-- The scaled kernel with zero continuation at its right endpoint. -/
noncomputable def pintzScaledKernel (x u : ℝ) : ℝ :=
  x * ((max (2-u*x) 0)^3 * (4+6*(u*x)+(u*x)^2) / 30)

/-- On the support, the scaled kernel is the scaled Pintz polynomial. -/
theorem pintzScaledKernel_eq (x u : ℝ) (hx : 0 < x) (hu : u ≤ 2 / x) :
    pintzScaledKernel x u = x * gP (u*x) := by
  have h := mul_le_mul_of_nonneg_right hu hx.le
  rw [div_mul_cancel₀ _ hx.ne'] at h
  rw [pintzScaledKernel, max_eq_left (sub_nonneg.mpr h)]
  rfl

/-- The scaled Pintz kernel satisfies Condition 1 on the nonnegative real line. -/
theorem pintzScaledKernel_condition_one (x : ℝ) (hx : 0 < x) :
    ContinuousOn (pintzScaledKernel x) (Ici (0 : ℝ)) ∧
    (∀ u : ℝ, 0 ≤ u → 0 ≤ pintzScaledKernel x u) ∧
    (∀ u : ℝ, 2/x ≤ u → pintzScaledKernel x u = 0) ∧
    ContDiffOn ℝ 2 (pintzScaledKernel x) (Ioo (0 : ℝ) (2/x)) ∧
    (∃ C : ℝ, ∀ u ∈ Ioo (0 : ℝ) (2/x), |iteratedDeriv 2 (pintzScaledKernel x) u| ≤ C) ∧
    (∀ z : ℂ, 0 ≤ z.re →
      0 ≤ (∫ u in (0 : ℝ)..(2/x), Complex.exp (-z * (u : ℂ)) * (pintzScaledKernel x u : ℂ)).re) := by
  let p (u : ℝ) := x * gP (u*x)
  have hp : ContDiff ℝ 2 p := by unfold p gP; fun_prop
  have heq : EqOn (pintzScaledKernel x) p (Ioo (0 : ℝ) (2/x)) :=
    fun u hu => pintzScaledKernel_eq x u hx hu.2.le
  have hc : Continuous (pintzScaledKernel x) := by unfold pintzScaledKernel; fun_prop
  refine ⟨hc.continuousOn, ?_, ?_, hp.contDiffOn.congr heq, ?_, ?_⟩
  · intro u hu
    unfold pintzScaledKernel
    positivity
  · intro u hu
    have h := mul_le_mul_of_nonneg_right hu hx.le
    rw [div_mul_cancel₀ _ hx.ne'] at h
    simp [pintzScaledKernel, max_eq_right (sub_nonpos.mpr h)]
  · have hp₂ : Continuous (iteratedDeriv 2 p) := hp.continuous_iteratedDeriv 2 (by norm_num)
    have hcompact : IsCompact (Icc (0 : ℝ) (2/x)) := isCompact_Icc
    obtain ⟨C, hC⟩ := hcompact.exists_bound_of_continuousOn hp₂.continuousOn
    refine ⟨C, fun u hu => ?_⟩
    rw [heq.iteratedDeriv_of_isOpen isOpen_Ioo 2 hu, ← Real.norm_eq_abs]
    exact hC u ⟨hu.1.le, hu.2.le⟩
  · intro z hz
    have hsame : (∫ u in (0 : ℝ)..(2/x), Complex.exp (-z * (u : ℂ)) * (pintzScaledKernel x u : ℂ)) =
        Gc (z / (x : ℂ)) := by
      calc
        _ = ∫ u in (0 : ℝ)..(2/x), Complex.exp (-z * (u : ℂ)) * (x*gP (u*x) : ℝ) := by
          apply intervalIntegral.integral_congr
          intro u hu
          rw [uIcc_of_le (by positivity : (0 : ℝ) ≤ 2/x)] at hu
          dsimp only
          rw [pintzScaledKernel_eq x u hx hu.2]
        _ = _ := scaled_transform_eq x hx z
    rw [hsame]
    apply Gc_re_nonneg_right_half_plane
    have hx' : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx.ne'
    rw [show z / (x : ℂ) = ((x⁻¹ : ℝ) : ℂ) * z by push_cast; field_simp [hx'] ]
    rw [Complex.re_ofReal_mul]
    exact mul_nonneg (inv_nonneg.mpr hx.le) hz

end LeanLab.Pintz2018
