import LeanLab.HelfgottMajor.ZetaFirstIsolation748
import LeanLab.HelfgottMajor.ZetaUpperEndpoint748

/-! The first positive critical line zero. AI wrote the Lean code. -/

namespace LeanLab.HelfgottMajor
open Complex Set

/-- The first positive critical line zeta zero lies strictly between heights
14.134 and 14.135. It is simple and it is the only zero on that interval. -/
theorem zeta_first_critical_line_zero_bracket :
    ∃ t : ℝ, 14.134 < t ∧ t < 14.135 ∧ riemannZeta (1/2+(t:ℂ)*I)=0 ∧
      analyticOrderNatAt riemannZeta (1/2+(t:ℂ)*I)=1 ∧
      (∀ u : ℝ, 0<u → u<t → riemannZeta (1/2+(u:ℂ)*I) ≠ 0) := by
  let a : ℂ := 1/2+(14.134:ℂ)*I
  let C := ∑ n ∈ Finset.Icc 1 10, zetaTenTerm a n * ((Real.log n:ℝ):ℂ)
  let p := fun u : ℝ => 1/2+(u:ℂ)*I
  have diff (u v : ℝ) : p u-p v = ((u-v:ℝ):ℂ)*I := by dsimp [p]; push_cast; ring
  have dist' (u v : ℝ) : ‖p u-p v‖=|u-v| := by rw [diff,norm_mul,Complex.norm_I,mul_one,Complex.norm_real,Real.norm_eq_abs]
  have hc : C.re ≤ -0.75 := by
    simpa only [C,re_sum,mul_re,ofReal_re,ofReal_im,mul_zero,sub_zero] using zeta_ten_anchor_coefficients.2.1
  obtain ⟨t,ht,hz,ho⟩ := zeta_first_zero_on_line_certified
  have ht0 : 0<t := by linarith [(abs_lt.mp ht).1]
  have tl : 14.134<t := by
    by_contra! h
    exact zeta_no_critical_zero_below_14134 ht0 h hz
  have tu : t<14.135 := by
    by_contra! hb
    have h1 : ‖p t-a‖ ≤ 0.009 := by
      change ‖p t - p 14.134‖ ≤ _
      rw [dist']
      linarith
    have h2 : ‖p 14.135-a‖ ≤ 0.009 := by
      change ‖p 14.135-p 14.134‖ ≤ _
      norm_num [dist']
    have H := zeta_first_disk_increment (x := p 14.135) (y := p t) h2 h1
    change ‖(riemannZeta (p t)-riemannZeta (p 14.135))+(p t-p 14.135)*C‖ ≤ 0.7*‖p t-p 14.135‖ at H
    change riemannZeta (p t)=0 at hz
    rw [hz,zero_sub,dist',abs_of_nonneg (sub_nonneg.mpr hb),diff] at H
    have hi := (abs_le.mp ((Complex.abs_im_le_norm _).trans H)).1
    simp only [add_im,neg_im,mul_im,mul_re,ofReal_re,ofReal_im,I_re,I_im,mul_zero,zero_mul,
      zero_add,add_zero,mul_one,sub_zero] at hi
    have hp : 0 < (riemannZeta (p 14.135)).im := zeta_upper_endpoint_im_pos
    nlinarith only [hi,hp,mul_le_mul_of_nonneg_right hc (sub_nonneg.mpr hb),hb]
  refine ⟨t,tl,tu,hz,ho,?_⟩
  intro u hu hu' h0
  by_cases hh : u ≤ 14.134
  · exact zeta_no_critical_zero_below_14134 hu hh h0
  · have he := zeta_first_zero_unique_proved (t := u) (t' := t) (le_of_not_ge hh)
      (hu'.le.trans tu.le) tl.le tu.le h0 hz
    exact (ne_of_lt hu') he

end LeanLab.HelfgottMajor
