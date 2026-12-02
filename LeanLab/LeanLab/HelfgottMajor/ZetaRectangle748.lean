import Mathlib
import LeanLab.HelfgottMajor.SPLIT_S1_hurwitzZeta_EM2_eq
import LeanLab.HelfgottMajor.SPLIT_zeta_em6_six_seven_half
import LeanLab.HelfgottMajor.ZetaRealSegment1123

/-! Low zeta zeros from the finite Euler Maclaurin expansion.
AI wrote the Lean code. Binary Goldbach is open. -/

namespace LeanLab.HelfgottMajor
open Complex Set HurwitzZeta
open scoped ComplexConjugate

set_option maxHeartbeats 1200000

/-- The two term Euler Maclaurin estimate at cutoff three leaves two
Dirichlet series terms and one boundary term. -/
theorem zeta_em2_at_three {s : ℂ} (hσ : 0 < s.re) (hs : s ≠ 1) :
    ‖riemannZeta s - (1 + (2 : ℂ)^(-s) + (3 : ℂ)^(-s) * (3/(s-1) + 1/2 + s/36))‖ ≤
      ‖s‖ * ‖s+1‖ * (3 : ℝ)^(-s.re-1) / (12*(s.re+1)) := by
  have h := Feed1127LowZeroEMHalf.hurwitzZeta_EM2_bound_proved
    (α := 1) (by norm_num) le_rfl hσ hs 2
  have hz : ((1 : ℝ) : UnitAddCircle) = 0 := by simp
  rw [hz, HurwitzZeta.hurwitzZeta_zero] at h
  norm_num [Finset.sum_range_succ] at h
  have he₁ : (3 : ℂ)^(1-s) = 3 * (3 : ℂ)^(-s) := by
    rw [sub_eq_add_neg, Complex.cpow_add _ _ (by norm_num), Complex.cpow_one]
  have he₂ : (3 : ℂ)^(-s-1) = (3 : ℂ)^(-s) / 3 := by
    rw [sub_eq_add_neg, Complex.cpow_add _ _ (by norm_num), Complex.cpow_neg_one]
    ring
  rw [he₁, he₂] at h
  convert h using 3 <;> ring

/-- The real part of zeta is positive on the closed right half of the strip
from height seven and a half to height ten. -/
theorem zeta_real_part_positive_seven_half_ten (s : ℂ)
    (hx : 1/2 ≤ s.re) (hx' : s.re ≤ 1) (hl : 15/2 ≤ s.im) (hu : s.im ≤ 10) :
    0 < (riemannZeta s).re := by
  let x := s.re
  let t := s.im
  have hxt : x ∈ Icc 0.5 1 := ⟨by change 0.5 ≤ s.re; linarith, hx'⟩
  have htt : t ∈ Icc 7.5 10 := ⟨by change 7.5 ≤ s.im; linarith, hu⟩
  have hs : s ≠ 1 := by intro h; subst s; norm_num at hl
  let F := 3/(s-1) + 1/2 + s/36
  let M := 1 + (2 : ℂ)^(-s) + (3 : ℂ)^(-s) * F
  have hEM : ‖riemannZeta s - M‖ ≤ ‖s‖ * ‖s+1‖ * (3 : ℝ)^(-x-1) / (12*(x+1)) :=
    zeta_em2_at_three (by linarith) hs
  have hF : ‖F‖ ≤ 0.57 := by
    let P := (s-1)*(s+18) + 108
    have he : F = P/(36*(s-1)) := by
      dsimp [F,P]; field_simp [sub_ne_zero.mpr hs] <;> ring
    rw [he, norm_div, norm_mul, Complex.norm_ofNat, div_le_iff₀ (mul_pos (by norm_num : (0:ℝ) < 36) (norm_pos_iff.mpr (sub_ne_zero.mpr hs)))]
    have h1 : |P.re| ≤ 7*t := by
      have he : P.re = (x-1)*(x+18)+108-t^2 := by
        dsimp [P,x,t]; norm_num [mul_re,sub_re,add_re]; ring
      rw [he]
      have ha : |(x-1)*(x+18)+108-t^2| ≤ 52 := by
        clear_value x t
        dyadic_interval +kernel [prec := 12]
      linarith [htt.1]
    have h2 : |P.im| ≤ 19*t := by
      have he : P.im = (2*x+17)*t := by
        dsimp [P,x,t]; norm_num [mul_im, sub_re, add_re]; ring
      have hnn : 0 ≤ (2*x+17)*t := mul_nonneg (by linarith [hxt.1]) (by linarith [htt.1])
      rw [he, abs_of_nonneg hnn]
      exact mul_le_mul_of_nonneg_right (by linarith [hxt.2]) (by linarith [htt.1])
    have h1' := (sq_le_sq₀ (abs_nonneg P.re) (by linarith [htt.1])).mpr h1
    have h2' := (sq_le_sq₀ (abs_nonneg P.im) (by linarith [htt.1])).mpr h2
    rw [sq_abs] at h1' h2'
    have ht : t ≤ ‖s-1‖ := by
      simpa [t] using Complex.im_le_norm (s-1)
    have ht' := (sq_le_sq₀ (by linarith [htt.1]) (norm_nonneg _)).mpr ht
    apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
    rw [Complex.sq_norm, Complex.normSq_apply]
    nlinarith [sq_nonneg t]
  have h3pow : (3 : ℝ)^(-x) ≤ 0.58 := by
    refine (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 3)
      (show -x ≤ -(1/2 : ℝ) by linarith [hxt.1])).trans ?_
    rw [Real.rpow_neg (by norm_num), ← Real.sqrt_eq_rpow]
    apply (inv_le_comm₀ (Real.sqrt_pos.2 (by norm_num)) (by norm_num)).2
    have ha := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)
    nlinarith [Real.sqrt_nonneg 3]
  have h3e : (3 : ℝ)^(-x-1) ≤ 0.194 := by
    rw [Real.rpow_sub (by norm_num), Real.rpow_one]
    linarith
  have hterm : ‖(3 : ℂ)^(-s)*F‖ ≤ 0.331 := by
    rw [norm_mul]
    change ‖((3 : ℝ):ℂ)^(-s)‖ * ‖F‖ ≤ _
    rw [Complex.norm_cpow_eq_rpow_re_of_pos (by norm_num), neg_re]
    linarith [mul_le_mul h3pow hF (norm_nonneg _) (by norm_num)]
  have htwo : (1:ℝ) ≤ (1+x) * (2:ℝ)^(-x) := by
    have hz := rpow_one_add_le_one_add_mul_self (by norm_num : (-1 : ℝ) ≤ 1)
      (by linarith [hxt.1] : 0 ≤ x) hxt.2
    norm_num at hz
    rw [Real.rpow_neg (by norm_num), ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
    linarith
  have hre : ((2 : ℂ)^(-s)).re = (2 : ℝ)^(-x)* Real.cos (t*Real.log 2) := by
    change (((2 : ℝ) : ℂ)^(-s)).re = _
    rw [Complex.cpow_def_of_ne_zero (by norm_num), ← Complex.ofReal_log (by norm_num), Complex.exp_re,
      Real.rpow_def_of_pos (by norm_num)]
    simp only [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.neg_re, Complex.neg_im, zero_mul, mul_zero, sub_zero, add_zero,
      mul_neg, Real.cos_neg, x, t]
    rw [mul_comm (Real.log 2) s.im]
  have hcos (D : ℝ) (hD : |t*Real.log 2 - 2*Real.pi| ≤ D) :
      1-D^2/2 ≤ Real.cos (t*Real.log 2) := by
    let v := t*Real.log 2 - 2*Real.pi
    have hvs : v^2 ≤ D^2 := (sq_le_sq).2 (by simpa [abs_of_nonneg ((abs_nonneg _).trans hD)] using hD)
    have h := Real.sin_sq_le_sq (x := v/2)
    rw [← Real.cos_sub_two_pi, show t*Real.log 2 - 2*Real.pi = 2*(v/2) by dsimp [v]; ring,
      Real.cos_two_mul_eq_one_sub]
    nlinarith
  have hlog : Real.log 2 ∈ Icc 0.6931 0.6932 :=
    ⟨by linarith [Real.log_two_gt_d9], by linarith [Real.log_two_lt_d9]⟩
  have hpi : Real.pi ∈ Icc 3.1415 3.1416 := ⟨Real.pi_gt_d4.le, Real.pi_lt_d4.le⟩
  have finish (c R : ℝ) (hc : 0 ≤ c) (hcos' : c ≤ Real.cos (t*Real.log 2))
      (hR : ‖s‖ * ‖s+1‖ * (3 : ℝ)^(-x-1) / 12 ≤ R)
      (hgap : R < 0.669 * (1+x) + c) : 0 < (riemannZeta s).re := by
    have hpos : 0 < 1+x := by linarith [hxt.1]
    have hm : 0.669 + (2:ℝ)^(-x)*c ≤ M.re := by
      have he : -0.331 ≤ ((3:ℂ)^(-s)*F).re := by
        have hh := (Complex.abs_re_le_norm ((3:ℂ)^(-s)*F)).trans hterm
        exact (abs_le.mp hh).1
      dsimp only [M]
      rw [add_re, add_re, one_re, hre]
      linarith [mul_le_mul_of_nonneg_left hcos' (by positivity : 0 ≤ (2:ℝ)^(-x))]
    have herr : M.re - (riemannZeta s).re ≤ ‖riemannZeta s-M‖ := by
      simpa [sub_re, norm_sub_rev] using Complex.re_le_norm (M-riemannZeta s)
    have hscale := (le_div_iff₀ (show 0 < 12*(x+1) by linarith)).mp hEM
    by_contra! hz
    have hlo := mul_le_mul_of_nonneg_right hm hpos.le
    have hup := mul_le_mul_of_nonneg_right herr hpos.le
    nlinarith [mul_nonneg (sub_nonneg.mpr htwo) hc, mul_nonpos_of_nonpos_of_nonneg hz hpos.le]
  have norms (B C : ℝ) (hB : 0 ≤ B) (hC : 0 ≤ C)
      (hN : x^2+t^2 ≤ B^2) (hN' : (x+1)^2+t^2 ≤ C^2) :
      ‖s‖ * ‖s+1‖ * (3:ℝ)^(-x-1)/12 ≤ B*C*0.194/12 := by
    have h0 : ‖s‖ ≤ B := by
      apply (sq_le_sq₀ (norm_nonneg _) hB).mp
      rw [Complex.sq_norm, Complex.normSq_apply]; dsimp [x,t] at hN; linarith only [hN]
    have h1 : ‖s+1‖ ≤ C := by
      apply (sq_le_sq₀ (norm_nonneg _) hC).mp
      rw [Complex.sq_norm, Complex.normSq_apply]
      simp only [add_re, one_re, add_im, one_im, add_zero]
      dsimp [x,t] at hN'; linarith only [hN']
    gcongr
  by_cases ht : t ≤ 8.25
  · have hh : |t*Real.log 2-2*Real.pi| ≤ 1.1 := by
      clear_value t
      dyadic_interval +kernel [prec := 14]
    apply finish 0.39 _ (by norm_num) (by linarith [hcos _ hh])
      (norms 8.4 8.5 (by norm_num) (by norm_num) ?_ ?_)
    · linarith [hxt.1]
    · clear_value x t; dyadic_interval +kernel [prec := 14]
    · clear_value x t; dyadic_interval +kernel [prec := 14]
  · have ht' : 8.25 ≤ t := le_of_not_ge ht
    have hh : |t*Real.log 2-2*Real.pi| ≤ 0.65 := by
      clear_value t
      dyadic_interval +kernel [prec := 14]
    apply finish 0.78 _ (by norm_num) (by linarith [hcos _ hh])
      (norms 10.1 10.2 (by norm_num) (by norm_num) ?_ ?_)
    · linarith [hxt.1]
    · clear_value x t; dyadic_interval +kernel [prec := 14]
    · clear_value x t; dyadic_interval +kernel [prec := 14]

/-- Every nontrivial zeta zero has ordinate of magnitude greater than ten.
The reflection step preserves the magnitude of the ordinate. -/
theorem zeta_zero_height_above_ten {s : ℂ} (hz : riemannZeta s = 0)
    (h0 : 0 < s.re) (h1 : s.re < 1) : 10 < |s.im| := by
  have hupper (u : ℂ) (hu : riemannZeta u = 0) (ha : 0 < u.re) (hb : u.re < 1)
      (hc : 0 ≤ u.im) : 10 < u.im := by
    by_contra! hd
    rcases hc.eq_or_lt with he | hp
    · have hu' : u = (u.re : ℂ) := by apply Complex.ext <;> simp [← he]
      exact (ZetaRealSegment1123.zeta_ne_zero_of_real ha hb) (by rwa [hu'] at hu)
    by_cases hsmall : u.im ≤ 15/2
    · exact (SplitZetaEM6.riemannZeta_ne_zero_strip_zero_seven_half u ha hb hp hsmall) hu
    have hright (v : ℂ) (hv : riemannZeta v = 0) (hlo : 1/2 ≤ v.re)
        (hhi : v.re ≤ 1) (ht : v.im = u.im) : False := by
      have h := zeta_real_part_positive_seven_half_ten v hlo hhi
        (by rw [ht]; linarith) (by rw [ht]; exact hd)
      simpa [hv] using h
    by_cases hlo : 1/2 ≤ u.re
    · exact hright u hu hlo hb.le rfl
    · have h := ZetaFirstZero1123.zeta_zero_conj (ZetaFirstZero1123.zeta_zero_one_sub hu ha hb)
      apply hright _ h
      · simp only [conj_re,sub_re,one_re]; linarith
      · simp only [conj_re,sub_re,one_re]; linarith
      · simp
  by_cases hp : 0 ≤ s.im
  · rw [abs_of_nonneg hp]
    exact hupper s hz h0 h1 hp
  · have h := hupper _ (ZetaFirstZero1123.zeta_zero_conj hz)
      (by simpa only [conj_re] using h0) (by simpa only [conj_re] using h1)
      (by simp only [conj_im]; linarith)
    rw [abs_of_neg (lt_of_not_ge hp)]
    simpa only [conj_im] using h

end LeanLab.HelfgottMajor
