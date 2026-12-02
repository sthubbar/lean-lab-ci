import LeanLab.HelfgottMajor.ZetaFirstDisk748
import LeanLab.HelfgottMajor.ZetaFirstZero1123
import LeanLab.HelfgottMajor.SPLIT_zeta_first_zero_box_mult_sum_le_one

/-! Simplicity and isolation of the low zeta zero. AI wrote the Lean code. -/

namespace LeanLab.HelfgottMajor
open Complex Set MeasureTheory

/-- A zero in the small disk has analytic order one. -/
theorem zeta_first_disk_order_one {z : ℂ} (hz : ‖z-(1/2+(14.134:ℂ)*I)‖ ≤ 0.009)
    (h0 : riemannZeta z = 0) : analyticOrderNatAt riemannZeta z = 1 := by
  let a : ℂ := 1/2+(14.134:ℂ)*I
  let C := ∑ n ∈ Finset.Icc 1 10, zetaTenTerm a n * ((Real.log n:ℝ):ℂ)
  have hne : z≠1 := by
    intro he
    have hi := (Complex.abs_im_le_norm (z-a)).trans hz
    norm_num [he,a] at hi
  have hd : deriv riemannZeta z ≠ 0 := by
    intro he
    have hb := zeta_first_disk_derivative z hz
    change ‖deriv riemannZeta z+C‖ ≤ 0.7 at hb
    rw [he,zero_add] at hb
    have hc : 0.75 ≤ ‖C‖ := zeta_first_slope_norm
    linarith
  have hA : AnalyticAt ℂ riemannZeta z := by
    apply DifferentiableOn.analyticAt (s := ({1}:Set ℂ)ᶜ) _ (isOpen_compl_singleton.mem_nhds hne)
    exact fun w hw => (differentiableAt_riemannZeta hw).differentiableWithinAt
  have horder := hA.analyticOrderAt_eq_one_of_zero_deriv_ne_zero h0 hd
  simp [analyticOrderNatAt,horder]

/-- Reflection fixes the unique zero in the disk. Its ordinate is positive and
its analytic order is one. -/
theorem zeta_first_zero_on_line_certified :
    ∃ t : ℝ, |t-14.134| < 0.008 ∧ riemannZeta (1/2+(t:ℂ)*I)=0 ∧
      analyticOrderNatAt riemannZeta (1/2+(t:ℂ)*I)=1 := by
  let a : ℂ := 1/2+(14.134:ℂ)*I
  obtain ⟨z,hz,h0⟩ := zeta_first_disk_contains_zero
  rw [Metric.mem_ball,dist_eq_norm] at hz
  change ‖z-a‖ < 0.008 at hz
  have hx := (Complex.abs_re_le_norm (z-a)).trans_lt hz
  have hi := (Complex.abs_im_le_norm (z-a)).trans_lt hz
  norm_num [a,sub_re,sub_im,abs_lt] at hx
  have hflip := ZetaFirstZero1123.zeta_zero_one_sub (ZetaFirstZero1123.zeta_zero_conj h0)
    (by simp; linarith [hx.1]) (by simp; linarith [hx.2])
  have heq : 1-starRingEnd ℂ z-a = -starRingEnd ℂ (z-a) := by
    apply Complex.ext <;> simp only [sub_re,sub_im,neg_re,neg_im,conj_re,conj_im] <;> norm_num [a] <;> ring
  have hdist : ‖(1-starRingEnd ℂ z)-a‖ = ‖z-a‖ := by rw [heq,norm_neg,Complex.norm_conj]
  have hsame := zeta_first_disk_unique (x := z) (y := 1-starRingEnd ℂ z)
    (by change ‖z-a‖ ≤ _; linarith) (by change ‖(1-starRingEnd ℂ z)-a‖ ≤ _; rw [hdist]; linarith)
    h0 hflip
  have hx' := congrArg Complex.re hsame
  simp [sub_re] at hx'
  have he : (1/2+(z.im:ℂ)*I) = z := by apply Complex.ext <;> norm_num <;> linarith
  refine ⟨z.im,?_,he.symm ▸ h0,?_⟩
  · simpa [a,sub_im] using hi
  · rw [he]
    apply zeta_first_disk_order_one _ h0
    change ‖z-a‖ ≤ _
    linarith

/-- Exact interval of the sealed critical line uniqueness statement. -/
theorem zeta_first_zero_unique_proved :
    type_of% @ZeroCount1623.zeta_first_zero_line_unique := by
  intro t t' h0 h1 h0' h1' hz hz'
  have hd (y : ℝ) (hl : 14.134 ≤ y) (hu : y ≤ 14.135) :
      ‖(1/2+(y:ℂ)*I)-(1/2+(14.134:ℂ)*I)‖ ≤ 0.009 := by
    rw [add_sub_add_left_eq_sub,← sub_mul,norm_mul,Complex.norm_I,mul_one]
    rw [show (14.134:ℂ)=((14.134:ℝ):ℂ) by norm_num,← Complex.ofReal_sub]
    rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (by linarith)]
    linarith
  have hi := congrArg Complex.im (zeta_first_disk_unique (hd t h0 h1) (hd t' h0' h1') hz hz')
  simpa using hi

/-- Exact interval of the sealed critical line simplicity statement. -/
theorem zeta_first_zero_simple_proved :
    type_of% @ZeroCount1623.zeta_first_zero_line_simple := by
  intro t hl hu hz
  apply le_of_eq
  apply zeta_first_disk_order_one _ hz
  rw [add_sub_add_left_eq_sub,← sub_mul,norm_mul,Complex.norm_I,mul_one]
  rw [show (14.134:ℂ)=((14.134:ℝ):ℂ) by norm_num,← Complex.ofReal_sub]
  rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (by linarith)]
  linarith

end LeanLab.HelfgottMajor
