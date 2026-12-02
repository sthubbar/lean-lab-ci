/-
P0059 arXiv 1407.7902v1 pages 4 and 5, displays 2.17 to 2.19, and Table 2 on page 13.
The first row has a strictly positive absolute zero sum at X = exp 38.
AI wrote this Lean code. Goldbach is open.
-/
import LeanLab.KadiriLumley2014.Audit1614
import LeanLab.HelfgottMajor.ZetaFirstIsolation748

namespace LeanLab.KadiriLumley2014.Task92

open Real Set MeasureTheory Task64 Complex

/-- On a small enough phase range the transform in display 2.17 is nonzero. -/
theorem smoothingG_ne_zero_of_small_phase (m : ℕ) {δ u : ℝ} {s : ℂ}
    (hδ : 0 ≤ δ) (hu : 0 < u) (hσ : 0 < s.re) (hphase : δ * |s.im| < π / 2) :
    smoothingG m δ u s ≠ 0 := by
  have hs : s ≠ 0 := by
    intro hz
    simp [hz] at hσ
  have hexp : Complex.exp (s * (u : ℂ)) ≠ 1 := by
    intro hz
    have hnorm : 1 < ‖Complex.exp (s * (u : ℂ))‖ := by
      rw [Complex.norm_exp, Complex.mul_re]
      simp only [Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
      exact Real.one_lt_exp_iff.mpr (mul_pos hσ hu)
    simp [hz] at hnorm
  have hden : ((Real.exp u - 1 : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (sub_pos.mpr (Real.one_lt_exp_iff.mpr hu)).ne'
  let f : ℝ → ℂ := fun t => ((1 + δ * t : ℝ) : ℂ) ^ s * (weight m t : ℂ)
  have hcont : ContinuousOn f (Icc (0 : ℝ) 1) := by
    apply ((Complex.continuous_ofReal_cpow_const (y := s) hσ).comp
      (by fun_prop : Continuous fun t : ℝ => 1 + δ * t)).continuousOn.mul
    exact (Complex.continuous_ofReal.comp (weight_continuous m)).continuousOn
  have hf : IntervalIntegrable f volume 0 1 := hcont.intervalIntegrable_of_Icc (by norm_num)
  have hir : 0 < (∫ t in (0 : ℝ)..1, f t).re := by
    change 0 < Complex.reCLM (∫ t in (0 : ℝ)..1, f t)
    rw [← Complex.reCLM.intervalIntegral_comp_comm hf]
    have hfi : IntervalIntegrable (fun t => (f t).re) volume 0 1 :=
      (Complex.continuous_re.comp_continuousOn hcont).intervalIntegrable_of_Icc (by norm_num)
    apply intervalIntegral.intervalIntegral_pos_of_pos_on hfi _ (by norm_num)
    intro t ht
    have ht0 : 0 < t := ht.1
    have ht1 : t < 1 := ht.2
    have hb : 1 ≤ 1 + δ * t := by nlinarith
    have hb0 : 0 < 1 + δ * t := by linarith
    have hl : 0 ≤ Real.log (1 + δ * t) := Real.log_nonneg hb
    have hld : Real.log (1 + δ * t) ≤ δ := by
      have := Real.log_le_sub_one_of_pos hb0
      nlinarith [mul_nonneg hδ (sub_nonneg.mpr ht1.le)]
    have ha : |Real.log (1 + δ * t) * s.im| < π / 2 := by
      rw [abs_mul, abs_of_nonneg hl]
      exact (mul_le_mul_of_nonneg_right hld (abs_nonneg _)).trans_lt hphase
    have hcos := Real.cos_pos_of_mem_Ioo (abs_lt.mp ha)
    dsimp only [f]
    rw [Complex.re_mul_ofReal, Complex.cpow_def_of_ne_zero (by exact_mod_cast hb0.ne'),
      ← Complex.ofReal_log hb0.le, Complex.exp_re, Complex.mul_im]
    simp only [Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
    exact mul_pos (mul_pos (Real.exp_pos _) hcos) (Audit1614.weight_pos ht0 ht1)
  have hf0 : (∫ t in (0 : ℝ)..1, f t) ≠ 0 := by
    intro hz
    simp [hz] at hir
  unfold smoothingG weightTransform
  exact mul_ne_zero (div_ne_zero (div_ne_zero (sub_ne_zero.mpr hexp) hs) hden)
    (div_ne_zero hf0 (by exact_mod_cast (weight_mass_pos m).ne'))

/-- A counterexample to `Task251.lemma2_6`, at the first row and X = exp 38. -/
theorem first_row_zeroError_pos :
    0 < zeroError Audit1614.r0.m Audit1614.r0.deltaQ Audit1614.r0.uQ (Real.exp 38) := by
  obtain ⟨t, ht, hz, ho⟩ := LeanLab.HelfgottMajor.zeta_first_zero_on_line_certified
  let s : ℂ := 1 / 2 + (t : ℂ) * I
  have hre : s.re = 1 / 2 := by norm_num [s, add_re, div_re, mul_re]
  have him : s.im = t := by norm_num [s, add_im, div_im, mul_im]
  have hs0 : 0 < s.re := by rw [hre]; norm_num
  have hs1 : s.re < 1 := by rw [hre]; norm_num
  let ρ : {z : ℂ // riemannZeta z = 0 ∧ 0 < z.re ∧ z.re < 1} := ⟨s, hz, hs0, hs1⟩
  have hd : (0 : ℝ) < Audit1614.r0.deltaQ := by norm_num [Audit1614.r0, PrintedRow.deltaQ]
  have hu : (0 : ℝ) < Audit1614.r0.uQ := by
    norm_num [Audit1614.r0, PrintedRow.uQ, PrintedRow.deltaQ]
  have hp : (Audit1614.r0.deltaQ : ℝ) * |s.im| < π / 2 := by
    have h14 := abs_lt.mp ht
    have hi0 : 0 ≤ t := by linarith
    rw [him, abs_of_nonneg hi0]
    norm_num [Audit1614.r0, PrintedRow.deltaQ]
    linarith [Real.pi_gt_three]
  have hg := smoothingG_ne_zero_of_small_phase Audit1614.r0.m hd.le hu hs0 hp
  have hρ : 0 < zeroSummand Audit1614.r0.m Audit1614.r0.deltaQ Audit1614.r0.uQ (Real.exp 38) ρ := by
    have horder : analyticOrderNatAt riemannZeta (ρ : ℂ) = 1 := ho
    unfold zeroSummand
    rw [horder, Nat.cast_one, one_mul]
    exact mul_pos (norm_pos_iff.mpr hg) (Real.rpow_pos_of_pos (Real.exp_pos 38) _)
  have hm : 0 < Audit1614.r0.m := by norm_num [Audit1614.r0]
  exact (Task259.absolute_zero_summable hm hd hu (Real.exp_pos 38)).tsum_pos
    (zeroSummand_nonneg _ _ _ (Real.exp_pos 38).le) ρ hρ

end LeanLab.KadiriLumley2014.Task92
