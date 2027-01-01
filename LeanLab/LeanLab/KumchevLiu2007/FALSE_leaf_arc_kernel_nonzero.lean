/-
Counterexample to the oscillatory arc kernel bound, leaf three of the
one-root band estimate. The sealed statement claims that a single
nonzero-frequency character has integral at most one over pi times the
absolute frequency over any measurable piece of the period. At frequency
two the piece built from the two positive cosine lobes has an integral of
norm sqrt(10) / (4 pi), which exceeds 1 / (2 pi). AI wrote the Lean code.
-/
import LeanLab.KumchevLiu2007.SPLIT_leaf_one_root_band_size

namespace LeanLab.KumchevLiu2007.Task972

open Filter Real Complex MeasureTheory
open scoped BigOperators Topology
attribute [local instance] Classical.propDecidable

theorem not_leaf_arc_kernel_nonzero : ¬ (type_of% @leaf_arc_kernel_nonzero) := by
  intro h
  set c : ℂ := 2 * (Real.pi : ℂ) * Complex.I * 2 with hcdef
  have hc : c ≠ 0 := by
    rw [hcdef]
    exact mul_ne_zero
      (mul_ne_zero (mul_ne_zero (by norm_num) (by exact_mod_cast Real.pi_ne_zero)) Complex.I_ne_zero)
      (by norm_num)
  have harg : ∀ α : ℝ, fourier (2 : ℤ) (α : AddCircle (1 : ℝ)) = Complex.exp (c * (α : ℂ)) := by
    intro α
    rw [fourier_coe_apply]
    congr 1
    rw [hcdef]
    push_cast
    ring
  have hc8 : c * ((1 / 8 : ℝ) : ℂ) = ((Real.pi / 2 : ℝ) : ℂ) * Complex.I := by
    rw [hcdef]; push_cast; ring
  have hc0 : c * ((0 : ℝ) : ℂ) = 0 := by
    rw [hcdef]; simp
  have hc38 : c * ((3 / 8 : ℝ) : ℂ) = ((3 * Real.pi / 2 : ℝ) : ℂ) * Complex.I := by
    rw [hcdef]; push_cast; ring
  have hc58 : c * ((5 / 8 : ℝ) : ℂ) = ((5 * Real.pi / 2 : ℝ) : ℂ) * Complex.I := by
    rw [hcdef]; push_cast; ring
  have hE8 : Complex.exp (((Real.pi / 2 : ℝ) : ℂ) * Complex.I) = Complex.I := by
    have h : ((Real.pi / 2 : ℝ) : ℂ) * Complex.I = (Real.pi : ℂ) / 2 * Complex.I := by
      push_cast
      ring
    rw [h]
    exact Complex.exp_pi_div_two_mul_I
  have hE38 : Complex.exp (((3 * Real.pi / 2 : ℝ) : ℂ) * Complex.I) = -Complex.I := by
    have hdec : ((3 * Real.pi / 2 : ℝ) : ℂ) * Complex.I =
        (Real.pi : ℂ) * Complex.I + ((Real.pi / 2 : ℝ) : ℂ) * Complex.I := by
      push_cast
      ring
    rw [hdec, Complex.exp_add, Complex.exp_pi_mul_I, hE8, neg_one_mul]
  have hE58 : Complex.exp (((5 * Real.pi / 2 : ℝ) : ℂ) * Complex.I) = Complex.I := by
    have hdec : ((5 * Real.pi / 2 : ℝ) : ℂ) * Complex.I =
        2 * (Real.pi : ℂ) * Complex.I + ((Real.pi / 2 : ℝ) : ℂ) * Complex.I := by
      push_cast
      ring
    rw [hdec, Complex.exp_add, Complex.exp_two_pi_mul_I, one_mul, hE8]
  have hnorm_exp (α : ℝ) : ‖Complex.exp (c * (α : ℂ))‖ = 1 := by
    have h2 : c * (α : ℂ) = ((4 * Real.pi * α : ℝ) : ℂ) * Complex.I := by
      rw [hcdef]; push_cast; ring
    rw [h2]
    exact Complex.norm_exp_ofReal_mul_I _
  have hIoc_meas : MeasurableSet (Set.Ioc (0 : ℝ) (1 / 8) ∪ Set.Ioc (3 / 8 : ℝ) (5 / 8)) :=
    measurableSet_Ioc.union measurableSet_Ioc
  have hsub : Set.Ioc (0 : ℝ) (1 / 8) ∪ Set.Ioc (3 / 8 : ℝ) (5 / 8) ⊆ Set.Ioc (0 : ℝ) 1 := by
    intro x hx
    rcases hx with hx | hx
    · exact ⟨hx.1, by linarith [hx.2]⟩
    · exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hIntOn (a b : ℝ) :
      IntegrableOn (fun α : ℝ => Complex.exp (c * (α : ℂ))) (Set.Ioc a b) volume := by
    have hcont : Continuous fun α : ℝ => Complex.exp (c * (α : ℂ)) :=
      continuous_exp.comp (continuous_const.mul continuous_ofReal)
    apply IntegrableOn.of_bound measure_Ioc_lt_top hcont.aestronglyMeasurable 1
    exact Eventually.of_forall fun α => (hnorm_exp α).le
  have hsplitE : ∫ α in Set.Ioc (0 : ℝ) (1 / 8) ∪ Set.Ioc (3 / 8 : ℝ) (5 / 8),
        Complex.exp (c * (α : ℂ)) =
      (∫ α in Set.Ioc (0 : ℝ) (1 / 8), Complex.exp (c * (α : ℂ))) +
        (∫ α in Set.Ioc (3 / 8 : ℝ) (5 / 8), Complex.exp (c * (α : ℂ))) := by
    have hf1 : IntegrableOn (fun α : ℝ => Complex.exp (c * (α : ℂ))) (Set.Ioc (0 : ℝ) (1 / 8)) volume :=
      hIntOn _ _
    have hf2 : IntegrableOn (fun α : ℝ => Complex.exp (c * (α : ℂ))) (Set.Ioc (3 / 8 : ℝ) (5 / 8)) volume :=
      hIntOn _ _
    have hI₁ : Integrable (Set.indicator (Set.Ioc (0 : ℝ) (1 / 8))
        (fun α : ℝ => Complex.exp (c * (α : ℂ)))) volume :=
      (integrable_indicator_iff measurableSet_Ioc).mpr hf1
    have hI₂ : Integrable (Set.indicator (Set.Ioc (3 / 8 : ℝ) (5 / 8))
        (fun α : ℝ => Complex.exp (c * (α : ℂ)))) volume :=
      (integrable_indicator_iff measurableSet_Ioc).mpr hf2
    calc ∫ α in Set.Ioc (0 : ℝ) (1 / 8) ∪ Set.Ioc (3 / 8 : ℝ) (5 / 8), Complex.exp (c * (α : ℂ))
        = ∫ α, Set.indicator (Set.Ioc (0 : ℝ) (1 / 8) ∪ Set.Ioc (3 / 8 : ℝ) (5 / 8))
              (fun α : ℝ => Complex.exp (c * (α : ℂ))) α ∂volume :=
          (integral_indicator hIoc_meas).symm
      _ = ∫ α, (Set.indicator (Set.Ioc (0 : ℝ) (1 / 8)) (fun α : ℝ => Complex.exp (c * (α : ℂ))) +
              Set.indicator (Set.Ioc (3 / 8 : ℝ) (5 / 8)) (fun α : ℝ => Complex.exp (c * (α : ℂ)))) α
            ∂volume := by
          congr 1
          funext α
          by_cases hα : α ∈ Set.Ioc (0 : ℝ) (1 / 8)
          · have hα2 : α ∉ Set.Ioc (3 / 8 : ℝ) (5 / 8) := by
              rintro ⟨h1, h2⟩
              linarith [hα.2]
            rw [Set.indicator_of_mem (Set.mem_union_left _ hα), Pi.add_apply,
              Set.indicator_of_mem hα, Set.indicator_of_notMem hα2, add_zero]
          · by_cases hα2 : α ∈ Set.Ioc (3 / 8 : ℝ) (5 / 8)
            · have hα1 : α ∉ Set.Ioc (0 : ℝ) (1 / 8) := by
                rintro ⟨h1, h2⟩
                linarith [hα2.1]
              rw [Set.indicator_of_mem (Set.mem_union_right _ hα2), Pi.add_apply,
                Set.indicator_of_mem hα2, Set.indicator_of_notMem hα1, zero_add]
            · have hnot : α ∉ Set.Ioc (0 : ℝ) (1 / 8) ∪ Set.Ioc (3 / 8 : ℝ) (5 / 8) :=
                fun hmem => hmem.elim hα hα2
              rw [Set.indicator_of_notMem hnot, Pi.add_apply,
                Set.indicator_of_notMem hα, Set.indicator_of_notMem hα2, add_zero]
      _ = ∫ α, Set.indicator (Set.Ioc (0 : ℝ) (1 / 8)) (fun α : ℝ => Complex.exp (c * (α : ℂ))) α
              ∂volume +
            ∫ α, Set.indicator (Set.Ioc (3 / 8 : ℝ) (5 / 8)) (fun α : ℝ => Complex.exp (c * (α : ℂ))) α
              ∂volume :=
          integral_add hI₁ hI₂
      _ = (∫ α in Set.Ioc (0 : ℝ) (1 / 8), Complex.exp (c * (α : ℂ))) +
            (∫ α in Set.Ioc (3 / 8 : ℝ) (5 / 8), Complex.exp (c * (α : ℂ))) := by
          rw [integral_indicator measurableSet_Ioc, integral_indicator measurableSet_Ioc]

  have hJ1 : ∫ α in Set.Ioc (0 : ℝ) (1 / 8), Complex.exp (c * (α : ℂ)) =
      (Complex.exp (c * ((1 / 8 : ℝ) : ℂ)) - Complex.exp (c * ((0 : ℝ) : ℂ))) / c := by
    rw [← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1 / 8)]
    exact integral_exp_mul_complex hc
  have hJ2 : ∫ α in Set.Ioc (3 / 8 : ℝ) (5 / 8), Complex.exp (c * (α : ℂ)) =
      (Complex.exp (c * ((5 / 8 : ℝ) : ℂ)) - Complex.exp (c * ((3 / 8 : ℝ) : ℂ))) / c := by
    rw [← intervalIntegral.integral_of_le (by norm_num : (3 / 8 : ℝ) ≤ 5 / 8)]
    exact integral_exp_mul_complex hc
  have hval : ∫ α in Set.Ioc (0 : ℝ) (1 / 8) ∪ Set.Ioc (3 / 8 : ℝ) (5 / 8),
        fourier (2 : ℤ) (α : AddCircle (1 : ℝ)) =
      (3 * Complex.I - 1) / c := by
    rw [integral_congr_ae (Eventually.of_forall harg), hsplitE]
    simp only [hJ1, hJ2, hc8, hc0, hc58, hc38, hE8, hE38, hE58, Complex.exp_zero]
    field_simp
    ring
  have hnorm : ‖∫ α in Set.Ioc (0 : ℝ) (1 / 8) ∪ Set.Ioc (3 / 8 : ℝ) (5 / 8),
        fourier (2 : ℤ) (α : AddCircle (1 : ℝ))‖ = Real.sqrt 10 / (4 * Real.pi) := by
    rw [hval, norm_div]
    have h3I1 : ‖3 * Complex.I - 1‖ = Real.sqrt 10 := by
      have hre : (3 * Complex.I - 1 : ℂ).re = -1 := by
        simp [Complex.sub_re, Complex.I_re, Complex.I_im, Complex.one_re]
      have him : (3 * Complex.I - 1 : ℂ).im = 3 := by
        simp [Complex.sub_im, Complex.mul_re, Complex.I_re, Complex.I_im, Complex.one_im]
      rw [Complex.norm_def, Complex.normSq_apply, hre, him]
      norm_num
    have hpinorm : ‖(Real.pi : ℂ)‖ = Real.pi := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos Real.pi_pos]
    have hcnorm : ‖c‖ = 4 * Real.pi := by
      rw [hcdef]
      simp only [norm_mul, Complex.norm_ofNat, hpinorm, Complex.norm_I]
      ring
    rw [h3I1, hcnorm]
  have hRHS : 1 / (Real.pi * ((|(2 : ℤ)| : ℤ) : ℝ)) = 1 / (2 * Real.pi) := by
    have : ((|(2 : ℤ)| : ℤ) : ℝ) = 2 := by norm_num [abs_of_nonneg]
    rw [this]
    ring_nf
  have hcontra : (1 / (2 * Real.pi)) < Real.sqrt 10 / (4 * Real.pi) := by
    have hpi : (0 : ℝ) < Real.pi := Real.pi_pos
    have h2 : (2 : ℝ) < Real.sqrt 10 := by
      have h4 : Real.sqrt 4 = 2 := by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      calc (2 : ℝ) = Real.sqrt 4 := h4.symm
        _ < Real.sqrt 10 := Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    rw [div_lt_div_iff₀ (by positivity) (by positivity)]
    nlinarith [hpi, h2]
  have h2 := h (Set.Ioc (0 : ℝ) (1 / 8) ∪ Set.Ioc (3 / 8 : ℝ) (5 / 8))
    hIoc_meas hsub (2 : ℤ) (by decide)
  rw [hRHS] at h2
  rw [hnorm] at h2
  linarith [hcontra]

end LeanLab.KumchevLiu2007.Task972
