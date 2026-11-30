import LeanLab.HelfgottMajor.ZetaLineEMN1129
import LeanLab.HelfgottMajor.ZetaLineThirteenSplit1129

/-!
# The critical line range `(27/2, 55/4]`

Burst fable-20261129 S3, step zetaline-p4. Source: Gram 1903 as cited in Helfgott arXiv
1305.2897v4 Section 4.6 page 56, by the Euler Maclaurin formula started at `N = 4` with two
Bernoulli terms, `ZetaLineEMN1129.riemannZeta_eq_EM4N`. The term `4^{-s}` is the square of
`2^{-s}`, so only `log 2` and `log 3` are needed.

* PROVED `zeta_line_EM4_four_trig_gt_27_2_55_4`, `zeta_line_EM4_four_main_gt_27_2_55_4`.
* PROVED `riemannZeta_critical_line_ne_zero_27_2_55_4_proved`, exact twin of the leaf
  `ZetaLineThirteenSplit1129.riemannZeta_critical_line_ne_zero_27_2_55_4`.

No open step in this file. AI wrote this Lean code. Binary Goldbach is open.
-/

namespace LeanLab.HelfgottMajor.ZetaLine27Half1129
open Complex Set MeasureTheory Filter Topology

set_option maxHeartbeats 2000000 in
/-- Gram 1903 through Helfgott arXiv 1305.2897v4 Section 4.6 page 56: the finite computation on
the range `(27/2, 55/4]`, polar form, start point `N = 4`. With `A = 2^{-s}`, `c = 1/2 +
4/(s-1) + s/48 - s(s+1)(s+2)/46080`, the main term is `M = 1 + A + 3^{-s} + A² c` and
`-Im M = 2^{-1/2} sin(t log 2) + 3^{-1/2} sin(t log 3) + (sin(2 t log 2) cr - cos(2 t log 2) ci)/2`.
On the range the three terms are at least `-0.0757`, `0.2935`, `-0.0661`, so `-Im M ≥ 0.15`
against the remainder bound `0.118`. -/
theorem zeta_line_EM4_four_trig_gt_27_2_55_4 {t : ℝ} (ht0 : 27 / 2 < t) (ht : t ≤ 55 / 4) :
    ‖(1 / 2 + t * I : ℂ)‖ * ‖(1 / 2 + t * I : ℂ) + 1‖ * ‖(1 / 2 + t * I : ℂ) + 2‖ *
        ‖(1 / 2 + t * I : ℂ) + 3‖ * ((4 : ℕ) : ℝ) ^ (-(1 / 2 + t * I : ℂ).re - 3) /
        (720 * ((1 / 2 + t * I : ℂ).re + 3)) <
      ‖(1 : ℂ) + (((2 : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) *
          ((Real.cos (t * Real.log 2) : ℝ) - (Real.sin (t * Real.log 2) : ℝ) * I) +
        (((3 : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) *
          ((Real.cos (t * Real.log 3) : ℝ) - (Real.sin (t * Real.log 3) : ℝ) * I) +
        ((((2 : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) *
          ((Real.cos (t * Real.log 2) : ℝ) - (Real.sin (t * Real.log 2) : ℝ) * I)) *
        ((((2 : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) *
          ((Real.cos (t * Real.log 2) : ℝ) - (Real.sin (t * Real.log 2) : ℝ) * I)) *
          (1 / 2 + 4 / ((1 / 2 + t * I : ℂ) - 1) + (1 / 2 + t * I : ℂ) / 48 -
            (1 / 2 + t * I : ℂ) * ((1 / 2 + t * I : ℂ) + 1) * ((1 / 2 + t * I : ℂ) + 2) /
              46080)‖ := by
  set s : ℂ := 1 / 2 + (t : ℂ) * I with hs
  have hre : s.re = 1 / 2 := by simp [hs]
  have him : s.im = t := by simp [hs]
  have hsq : ∀ z : ℂ, ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
    intro z; rw [Complex.sq_norm, Complex.normSq_apply]; ring
  have hup : ∀ (z : ℂ) (B : ℝ), 0 ≤ B → z.re ^ 2 + z.im ^ 2 ≤ B ^ 2 → ‖z‖ ≤ B := by
    intro z B hB h
    by_contra hc
    rw [not_le] at hc
    nlinarith [norm_nonneg z, hsq z]
  have htp : (0 : ℝ) ≤ t := by linarith
  have ht2 : t ^ 2 ≤ 3025 / 16 := by nlinarith
  have ht2' : (729 / 4 : ℝ) ≤ t ^ 2 := by nlinarith
  have ht3 : t ^ 3 ≤ 2600 := by
    nlinarith [mul_nonneg htp (show 0 ≤ 3025 / 16 - t ^ 2 by linarith)]
  have ht3' : (2460 : ℝ) ≤ t ^ 3 := by
    nlinarith [mul_nonneg htp (show 0 ≤ t ^ 2 - 729 / 4 by linarith)]
  have h0 : ‖s‖ ≤ 1376 / 100 := hup _ _ (by norm_num) (by rw [hre, him]; nlinarith)
  have h1 : ‖s + 1‖ ≤ 1384 / 100 := hup _ _ (by norm_num) (by
    simp only [add_re, add_im, one_re, one_im, hre, him]; nlinarith)
  have h2 : ‖s + 2‖ ≤ 1398 / 100 := hup _ _ (by norm_num) (by
    simp only [add_re, add_im, re_ofNat, im_ofNat, hre, him]; nlinarith)
  have h3 : ‖s + 3‖ ≤ 1419 / 100 := hup _ _ (by norm_num) (by
    simp only [add_re, add_im, re_ofNat, im_ofNat, hre, him]; nlinarith)
  -- the constants 3^(-1/2) and 2^(-1/2)
  have ha3pos : 0 < (3 : ℝ) ^ (-(1 / 2 : ℝ)) := Real.rpow_pos_of_pos (by norm_num) _
  have ha3mul : (3 : ℝ) ^ (-(1 / 2 : ℝ)) * Real.sqrt 3 = 1 := by
    rw [Real.rpow_neg (by norm_num), ← Real.sqrt_eq_rpow]
    exact inv_mul_cancel₀ (by positivity)
  have ha2pos : 0 < (2 : ℝ) ^ (-(1 / 2 : ℝ)) := Real.rpow_pos_of_pos (by norm_num) _
  have ha2mul : (2 : ℝ) ^ (-(1 / 2 : ℝ)) * Real.sqrt 2 = 1 := by
    rw [Real.rpow_neg (by norm_num), ← Real.sqrt_eq_rpow]
    exact inv_mul_cancel₀ (by positivity)
  have h22 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  have ha2eq : (2 : ℝ) ^ (-(1 / 2 : ℝ)) = Real.sqrt 2 / 2 := by
    linear_combination (Real.sqrt 2 / 2) * ha2mul - ((2 : ℝ) ^ (-(1 / 2 : ℝ)) / 2) * h22
  have ha2sq : (2 : ℝ) ^ (-(1 / 2 : ℝ)) * (2 : ℝ) ^ (-(1 / 2 : ℝ)) = 1 / 2 := by
    rw [ha2eq]; linear_combination (1 / 4 : ℝ) * h22
  have hr2 : Real.sqrt 2 ≤ 14144 / 10000 := by nlinarith [Real.sqrt_nonneg 2]
  have ha2hi : (2 : ℝ) ^ (-(1 / 2 : ℝ)) ≤ 7072 / 10000 := by rw [ha2eq]; linarith
  have h5' : Real.sqrt 3 ≤ 17321 / 10000 := by
    have := Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)
    nlinarith [Real.sqrt_nonneg 3]
  have ha3lo : (5773 / 10000 : ℝ) ≤ (3 : ℝ) ^ (-(1 / 2 : ℝ)) := by
    nlinarith [mul_nonneg ha3pos.le (sub_nonneg.mpr h5')]
  have hpw : ((4 : ℕ) : ℝ) ^ (-s.re - 3) = 1 / 128 := by
    rw [hre, Nat.cast_ofNat]
    have e4 : (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) := by rw [Real.rpow_two]; norm_num
    rw [e4, ← Real.rpow_mul (by norm_num),
      show (2 : ℝ) * (-(1 / 2) - 3) = -((7 : ℕ) : ℝ) by norm_num,
      Real.rpow_neg (by norm_num), Real.rpow_natCast]
    norm_num
  -- enclosures of log 2, log 3, pi
  have hl1 : (0.6931 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hl2 : Real.log 2 < (0.6932 : ℝ) := by linarith [Real.log_two_lt_d9]
  have hπ1 := Real.pi_gt_d4
  have hπ2 := Real.pi_lt_d4
  have hl3 : Real.log 3 = (3 * Real.log 2 + Real.log (9 / 8)) / 2 := by
    have e1 : Real.log 9 = 2 * Real.log 3 := by
      rw [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.log_pow]; norm_num
    have e2 : Real.log 8 = 3 * Real.log 2 := by
      rw [show (8 : ℝ) = 2 ^ 3 by norm_num, Real.log_pow]; norm_num
    have e3 : Real.log 9 = Real.log 8 + Real.log (9 / 8) := by
      rw [← Real.log_mul (by norm_num) (by norm_num)]; norm_num
    linarith
  have hl98a : Real.log (9 / 8) ≤ 1 / 8 := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 9 / 8 by norm_num)
    linarith
  have hl98b : (1 / 9 : ℝ) ≤ Real.log (9 / 8) := by
    have := Real.one_sub_inv_le_log_of_pos (show (0 : ℝ) < 9 / 8 by norm_num)
    norm_num at this
    linarith
  have hl3a : (1.0952 : ℝ) ≤ Real.log 3 := by rw [hl3]; linarith
  have hl3b : Real.log 3 ≤ (1.1023 : ℝ) := by rw [hl3]; linarith
  have hθ2lo : 27 / 2 * (0.6931 : ℝ) ≤ t * Real.log 2 :=
    mul_le_mul ht0.le hl1.le (by norm_num) (by linarith)
  have hθ2hi : t * Real.log 2 ≤ 55 / 4 * (0.6932 : ℝ) :=
    mul_le_mul ht hl2.le (by linarith) (by norm_num)
  have hθ3lo : 27 / 2 * (1.0952 : ℝ) ≤ t * Real.log 3 :=
    mul_le_mul ht0.le hl3a (by norm_num) (by linarith)
  have hθ3hi : t * Real.log 3 ≤ 55 / 4 * (1.1023 : ℝ) :=
    mul_le_mul ht hl3b (by linarith) (by norm_num)
  -- sin(t log 2) ≥ -0.107
  have hsin2 : -(107 / 1000 : ℝ) ≤ Real.sin (t * Real.log 2) := by
    have e : Real.sin (t * Real.log 2) =
        -Real.sin (t * Real.log 2 - 2 * Real.pi - Real.pi) := by
      rw [Real.sin_sub_pi, Real.sin_sub_two_pi, neg_neg]
    rw [e]
    rcases le_or_gt 0 (t * Real.log 2 - 2 * Real.pi - Real.pi) with hy | hy
    · have := Real.sin_le hy
      linarith
    · have := Real.sin_neg_of_neg_of_neg_pi_lt hy (by linarith)
      linarith
  -- sin(2 t log 2) ≥ -0.136
  have hsin22 : -(136 / 1000 : ℝ) ≤ Real.sin (2 * (t * Real.log 2)) := by
    have e : Real.sin (2 * (t * Real.log 2)) =
        Real.sin (2 * (t * Real.log 2) - 2 * Real.pi - 2 * Real.pi - 2 * Real.pi) := by
      rw [Real.sin_sub_two_pi, Real.sin_sub_two_pi, Real.sin_sub_two_pi]
    rw [e]
    rcases le_or_gt 0 (2 * (t * Real.log 2) - 2 * Real.pi - 2 * Real.pi - 2 * Real.pi)
      with hy | hy
    · have := Real.sin_nonneg_of_nonneg_of_le_pi hy (by linarith)
      linarith
    · have := Real.sin_le (x := -(2 * (t * Real.log 2) - 2 * Real.pi - 2 * Real.pi -
        2 * Real.pi)) (by linarith)
      rw [Real.sin_neg] at this
      linarith
  have hcos22 : Real.cos (2 * (t * Real.log 2)) ≤ 1 := Real.cos_le_one _
  -- sin(t log 3) ≥ 0.508
  have hsin3 : (508 / 1000 : ℝ) ≤ Real.sin (t * Real.log 3) := by
    have e : Real.sin (t * Real.log 3) =
        Real.sin (Real.pi - (t * Real.log 3 - 2 * Real.pi - 2 * Real.pi)) := by
      rw [Real.sin_pi_sub, Real.sin_sub_two_pi, Real.sin_sub_two_pi]
    have hm : Real.sin (55 / 100) ≤
        Real.sin (Real.pi - (t * Real.log 3 - 2 * Real.pi - 2 * Real.pi)) :=
      Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) (by linarith) (by linarith)
    have hc := Real.sin_gt_sub_cube (x := 55 / 100) (by norm_num)
    rw [e]
    norm_num at hc
    linarith
  -- the bracket c = cr + i ci
  set E3 : ℂ := (Real.cos (t * Real.log 3) : ℝ) - (Real.sin (t * Real.log 3) : ℝ) * I with hE3
  set E2 : ℂ := (Real.cos (t * Real.log 2) : ℝ) - (Real.sin (t * Real.log 2) : ℝ) * I with hE2
  have e3r : E3.re = Real.cos (t * Real.log 3) := by
    simp only [hE3, Complex.sub_re, Complex.ofReal_re, Complex.mul_I_re, Complex.ofReal_im,
      neg_zero, sub_zero]
  have e3i : E3.im = -Real.sin (t * Real.log 3) := by
    simp only [hE3, Complex.sub_im, Complex.ofReal_im, Complex.mul_I_im, Complex.ofReal_re,
      zero_sub]
  have e2r : E2.re = Real.cos (t * Real.log 2) := by
    simp only [hE2, Complex.sub_re, Complex.ofReal_re, Complex.mul_I_re, Complex.ofReal_im,
      neg_zero, sub_zero]
  have e2i : E2.im = -Real.sin (t * Real.log 2) := by
    simp only [hE2, Complex.sub_im, Complex.ofReal_im, Complex.mul_I_im, Complex.ofReal_re,
      zero_sub]
  have hne : s - 1 ≠ 0 := by
    intro h; have := congrArg Complex.re h; simp [hre] at this; linarith
  set w : ℂ := 4 / (s - 1) with hw
  have hwmul : w * (s - 1) = 4 := by rw [hw]; field_simp
  have E1 : w.re * (-(1 / 2)) - w.im * t = 4 := by
    have := congrArg Complex.re hwmul
    simp [Complex.mul_re, hre, him] at this
    linear_combination this
  have E2' : w.re * t + w.im * (-(1 / 2)) = 0 := by
    have := congrArg Complex.im hwmul
    simp [Complex.mul_im, hre, him] at this
    linear_combination this
  have hwre : w.re * (1 + 4 * t ^ 2) = -8 := by linear_combination (-2) * E1 + (4 * t) * E2'
  have hwim : w.im * (1 + 4 * t ^ 2) = -(16 * t) := by
    linear_combination (-4 * t) * E1 + (-2) * E2'
  have hpos : (0 : ℝ) < 1 + 4 * t ^ 2 := by positivity
  have hwre_lo : -(1 / 72 : ℝ) ≤ w.re := by
    by_contra h; rw [not_le] at h
    have := mul_lt_mul_of_pos_right h hpos
    rw [hwre] at this
    linarith
  have hwre_hi : w.re ≤ 0 := by
    by_contra h; rw [not_le] at h
    have := mul_pos h hpos
    linarith
  have hwim_lo : -(297 / 1000 : ℝ) ≤ w.im := by
    by_contra h; rw [not_le] at h
    have := mul_lt_mul_of_pos_right h hpos
    rw [hwim] at this
    have hh := mul_nonneg (show (0 : ℝ) ≤ t - 27 / 2 by linarith) htp
    linarith
  have hwim_hi : w.im ≤ -(29 / 100 : ℝ) := by
    by_contra h; rw [not_le] at h
    have := mul_lt_mul_of_pos_right h hpos
    rw [hwim] at this
    have hh := mul_nonneg (show (0 : ℝ) ≤ 55 / 4 - t by linarith) htp
    linarith
  set q : ℂ := s * (s + 1) * (s + 2) with hq
  have hqre : q.re = 15 / 8 - 9 * t ^ 2 / 2 := by
    simp only [hq, Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im, Complex.one_re,
      Complex.one_im, Complex.re_ofNat, Complex.im_ofNat, hre, him]
    ring
  have hqim : q.im = 23 * t / 4 - t ^ 3 := by
    simp only [hq, Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im, Complex.one_re,
      Complex.one_im, Complex.re_ofNat, Complex.im_ofNat, hre, him]
    ring
  set c : ℂ := 1 / 2 + w + s / 48 - q / 46080 with hc
  have hc' : c = ((1 / 2 : ℝ) : ℂ) + w + ((1 / 48 : ℝ) : ℂ) * s - ((1 / 46080 : ℝ) : ℂ) * q := by
    rw [hc]; push_cast; ring
  have hcre : c.re = 1 / 2 + w.re + 1 / 48 * (1 / 2) - 1 / 46080 * (15 / 8 - 9 * t ^ 2 / 2) := by
    rw [hc', Complex.sub_re, Complex.add_re, Complex.add_re, Complex.ofReal_re,
      Complex.re_ofReal_mul, Complex.re_ofReal_mul, hre, hqre]
  have hcim : c.im = w.im + 1 / 48 * t - 1 / 46080 * (23 * t / 4 - t ^ 3) := by
    rw [hc', Complex.sub_im, Complex.add_im, Complex.add_im, Complex.ofReal_im,
      Complex.im_ofReal_mul, Complex.im_ofReal_mul, him, hqim]
    ring
  have hcr0 : (0 : ℝ) ≤ c.re := by rw [hcre]; linarith
  have hcr1 : c.re ≤ 53 / 100 := by rw [hcre]; linarith
  have hci0 : 0 ≤ c.im := by rw [hcim]; linarith
  have hci1 : c.im ≤ 6 / 100 := by rw [hcim]; linarith
  -- the remainder side
  have n0 := norm_nonneg s
  have n1 := norm_nonneg (s + 1)
  have n2 := norm_nonneg (s + 2)
  have n3 := norm_nonneg (s + 3)
  have p2 : ‖s‖ * ‖s + 1‖ ≤ 1376 / 100 * (1384 / 100) := mul_le_mul h0 h1 n1 (by norm_num)
  have p3 : ‖s‖ * ‖s + 1‖ * ‖s + 2‖ ≤ 1376 / 100 * (1384 / 100) * (1398 / 100) :=
    mul_le_mul p2 h2 n2 (by norm_num)
  have p4 : ‖s‖ * ‖s + 1‖ * ‖s + 2‖ * ‖s + 3‖ ≤
      1376 / 100 * (1384 / 100) * (1398 / 100) * (1419 / 100) :=
    mul_le_mul p3 h3 n3 (by norm_num)
  have hL : ‖s‖ * ‖s + 1‖ * ‖s + 2‖ * ‖s + 3‖ * ((4 : ℕ) : ℝ) ^ (-s.re - 3) /
      (720 * (s.re + 3)) ≤ 118 / 1000 := by
    rw [hpw, hre, div_le_iff₀ (by norm_num)]
    linarith
  -- the main side through minus the imaginary part
  set Mn : ℂ := (1 : ℂ) + (((2 : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * E2 +
      (((3 : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * E3 +
      ((((2 : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * E2) *
        ((((2 : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * E2) * c with hMn
  have hMim : Mn.im = -((2 : ℝ) ^ (-(1 / 2 : ℝ)) * Real.sin (t * Real.log 2)) -
      (3 : ℝ) ^ (-(1 / 2 : ℝ)) * Real.sin (t * Real.log 3) +
      1 / 2 * (Real.cos (2 * (t * Real.log 2)) * c.im -
        Real.sin (2 * (t * Real.log 2)) * c.re) := by
    rw [Real.sin_two_mul, Real.cos_two_mul, hMn]
    simp only [Complex.add_im, Complex.one_im, Complex.mul_im, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, e2r, e2i, e3r, e3i]
    linear_combination ((Real.cos (t * Real.log 2) ^ 2 - Real.sin (t * Real.log 2) ^ 2) * c.im -
      2 * Real.sin (t * Real.log 2) * Real.cos (t * Real.log 2) * c.re) * ha2sq -
      (1 / 2 * c.im) * Real.sin_sq_add_cos_sq (t * Real.log 2)
  have t1 : -(757 / 10000 : ℝ) ≤ (2 : ℝ) ^ (-(1 / 2 : ℝ)) * Real.sin (t * Real.log 2) := by
    have hh := mul_nonneg ha2pos.le (show 0 ≤ Real.sin (t * Real.log 2) + 107 / 1000 by linarith)
    linarith
  have t2 : (2932 / 10000 : ℝ) ≤ (3 : ℝ) ^ (-(1 / 2 : ℝ)) * Real.sin (t * Real.log 3) := by
    have hh := mul_nonneg (show 0 ≤ (3 : ℝ) ^ (-(1 / 2 : ℝ)) - 5773 / 10000 by linarith)
      (show 0 ≤ Real.sin (t * Real.log 3) by linarith)
    linarith
  have t3 : -(721 / 10000 : ℝ) ≤ Real.sin (2 * (t * Real.log 2)) * c.re := by
    have hh := mul_nonneg hcr0 (show 0 ≤ Real.sin (2 * (t * Real.log 2)) + 136 / 1000 by linarith)
    linarith
  have t4 : Real.cos (2 * (t * Real.log 2)) * c.im ≤ 6 / 100 := by
    have hh := mul_nonneg hci0 (show 0 ≤ 1 - Real.cos (2 * (t * Real.log 2)) by linarith)
    linarith
  have hD : (15 / 100 : ℝ) ≤ -Mn.im := by
    rw [hMim]
    linarith
  by_contra hcon
  rw [not_lt] at hcon
  have hMle : ‖Mn‖ ≤ 118 / 1000 := le_trans hcon hL
  have q1 : ‖Mn‖ ^ 2 ≤ (118 / 1000 : ℝ) ^ 2 := pow_le_pow_left₀ (norm_nonneg Mn) hMle 2
  have q2 : (15 / 100 : ℝ) ^ 2 ≤ (-Mn.im) ^ 2 := pow_le_pow_left₀ (by norm_num) hD 2
  have q5 := hsq Mn
  have q6 := sq_nonneg Mn.re
  have q7 : (-Mn.im) ^ 2 = Mn.im ^ 2 := by ring
  norm_num at q1 q2
  linarith

/-- Gram 1903 through Helfgott arXiv 1305.2897v4 Section 4.6 page 56: the finite inequality on
the range `(27/2, 55/4]` in the form the criterion `riemannZeta_ne_zero_of_EM4N_main_gt` takes
at `N = 4`, from the polar form above, with `4^{-s} = 2^{-s} 2^{-s}`. -/
theorem zeta_line_EM4_four_main_gt_27_2_55_4 {t : ℝ} (ht0 : 27 / 2 < t) (ht : t ≤ 55 / 4) :
    ‖(1 / 2 + t * I : ℂ)‖ * ‖(1 / 2 + t * I : ℂ) + 1‖ * ‖(1 / 2 + t * I : ℂ) + 2‖ *
        ‖(1 / 2 + t * I : ℂ) + 3‖ * ((4 : ℕ) : ℝ) ^ (-(1 / 2 + t * I : ℂ).re - 3) /
        (720 * ((1 / 2 + t * I : ℂ).re + 3)) <
      ‖(∑ n ∈ Finset.range (4 + 1), 1 / (n : ℂ) ^ (1 / 2 + t * I : ℂ)) +
        ((4 : ℕ) : ℂ) ^ (1 - (1 / 2 + t * I : ℂ)) / ((1 / 2 + t * I : ℂ) - 1) -
        ((4 : ℕ) : ℂ) ^ (-(1 / 2 + t * I : ℂ)) / 2 +
        (1 / 2 + t * I : ℂ) * ((4 : ℕ) : ℂ) ^ (-(1 / 2 + t * I : ℂ) - 1) / 12 -
        (1 / 2 + t * I : ℂ) * ((1 / 2 + t * I : ℂ) + 1) * ((1 / 2 + t * I : ℂ) + 2) / 720 *
          ((4 : ℕ) : ℂ) ^ (-(1 / 2 + t * I : ℂ) - 3)‖ := by
  have hs0 : (1 / 2 + (t : ℂ) * I) ≠ 0 := by
    intro h; have := congrArg Complex.re h; simp at this
  have h4 : (4 : ℂ) ≠ 0 := by norm_num
  have e0 : ((4 : ℕ) : ℂ) = 4 := by norm_num
  have e1 : (4 : ℂ) ^ (1 - (1 / 2 + (t : ℂ) * I)) = 4 * (4 : ℂ) ^ (-(1 / 2 + (t : ℂ) * I)) := by
    rw [show (1 - (1 / 2 + (t : ℂ) * I)) = 1 + -(1 / 2 + (t : ℂ) * I) by ring,
      Complex.cpow_add _ _ h4, Complex.cpow_one]
  have e2 : (4 : ℂ) ^ (-(1 / 2 + (t : ℂ) * I) - 1) = (4 : ℂ) ^ (-(1 / 2 + (t : ℂ) * I)) / 4 := by
    rw [Complex.cpow_sub _ _ h4, Complex.cpow_one]
  have e3 : (4 : ℂ) ^ (-(1 / 2 + (t : ℂ) * I) - 3) =
      (4 : ℂ) ^ (-(1 / 2 + (t : ℂ) * I)) / 64 := by
    rw [Complex.cpow_sub _ _ h4, Complex.cpow_ofNat]
    norm_num
  have hsum : (∑ n ∈ Finset.range (4 + 1), 1 / (n : ℂ) ^ (1 / 2 + (t : ℂ) * I)) =
      1 + (2 : ℂ) ^ (-(1 / 2 + (t : ℂ) * I)) + (3 : ℂ) ^ (-(1 / 2 + (t : ℂ) * I)) +
        (4 : ℂ) ^ (-(1 / 2 + (t : ℂ) * I)) := by
    have hz : (0 : ℂ) ^ (2⁻¹ + (t : ℂ) * I) = 0 :=
      Complex.zero_cpow (by rw [← one_div]; exact hs0)
    rw [Complex.cpow_neg, Complex.cpow_neg, Complex.cpow_neg]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.cast_zero, Nat.cast_one,
      Nat.cast_ofNat, hz, Complex.one_cpow, one_div, zero_add, inv_zero, inv_one]
  have p4 : (4 : ℂ) ^ (-(1 / 2 + (t : ℂ) * I)) =
      (2 : ℂ) ^ (-(1 / 2 + (t : ℂ) * I)) * (2 : ℂ) ^ (-(1 / 2 + (t : ℂ) * I)) := by
    have := Complex.mul_cpow_ofReal_nonneg (show (0 : ℝ) ≤ 2 by norm_num)
      (show (0 : ℝ) ≤ 2 by norm_num) (-(1 / 2 + (t : ℂ) * I))
    simp only [Complex.ofReal_ofNat] at this
    rw [← this]
    norm_num
  have p2 := ZetaLineEMN1129.cpow_neg_line (x := 2) (by norm_num) t
  have p3 := ZetaLineEMN1129.cpow_neg_line (x := 3) (by norm_num) t
  rw [Complex.ofReal_ofNat] at p2 p3
  have key := zeta_line_EM4_four_trig_gt_27_2_55_4 ht0 ht
  rw [hsum, e0, e1, e2, e3, p4, p2, p3]
  convert key using 2
  ring

/-- Gram 1903 through Helfgott arXiv 1305.2897v4 Section 4.6 page 56, the range `(27/2, 55/4]`
of the critical line, exact twin of the leaf
`ZetaLineThirteenSplit1129.riemannZeta_critical_line_ne_zero_27_2_55_4`: for `27/2 < t ≤ 55/4`,
`ζ(1/2 + it) ≠ 0`. No open step. -/
theorem riemannZeta_critical_line_ne_zero_27_2_55_4_proved {t : ℝ} (ht0 : 27 / 2 < t)
    (ht : t ≤ 55 / 4) :
    riemannZeta (1 / 2 + t * I) ≠ 0 := by
  have hre : (1 / 2 + (t : ℂ) * I).re = 1 / 2 := by simp
  have h1 : (1 / 2 + (t : ℂ) * I) ≠ 1 := by
    intro h; have := congrArg Complex.re h; rw [hre] at this; norm_num at this
  exact ZetaLineEMN1129.riemannZeta_ne_zero_of_EM4N_main_gt (N := 4) (by norm_num) _
    (by rw [hre]; norm_num) h1 (zeta_line_EM4_four_main_gt_27_2_55_4 ht0 ht)

example : type_of% @riemannZeta_critical_line_ne_zero_27_2_55_4_proved =
    type_of% @ZetaLineThirteenSplit1129.riemannZeta_critical_line_ne_zero_27_2_55_4 := rfl

end LeanLab.HelfgottMajor.ZetaLine27Half1129

#print axioms LeanLab.HelfgottMajor.ZetaLine27Half1129.zeta_line_EM4_four_trig_gt_27_2_55_4
#print axioms LeanLab.HelfgottMajor.ZetaLine27Half1129.zeta_line_EM4_four_main_gt_27_2_55_4
#print axioms LeanLab.HelfgottMajor.ZetaLine27Half1129.riemannZeta_critical_line_ne_zero_27_2_55_4_proved
