import Mathlib

/-!
Split of the leaf `Decomp457b.tail_neg_digamma_main_term_envelope`, the elementary envelope
closing the gamma factor step of P0014, Helfgott, Major arcs for Goldbach's problem,
arXiv 1305.2897, page 34 display 4.10, on the line of real part minus one half.

The main term at height `-t` is the complex conjugate of the main term at height `t`, so its
norm is even in `t`; this symmetry is proved here. The positive range `2 ≤ t` is then split
at `t = 5/2`: numerically the margin of the envelope is `0.00040` at `t = 2`, already `0.226`
at `t = 5/2`, `0.383` at `t = 3` and increasing to about `1.37` by `t = 10^4`.
AI wrote this Lean code. Binary Goldbach is open.
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace LeanLab.HelfgottMajor.Decomp457b
namespace TailNegMainTerm
open Complex ComplexConjugate

/-- Auxiliary: `x - x^3/3 ≤ arctan x` for `x ≥ 0`. -/
private lemma arctan_ge_sub_cube {x : ℝ} (hx : 0 ≤ x) : x - x ^ 3 / 3 ≤ Real.arctan x := by
  have hderivAt : ∀ y : ℝ, HasDerivAt (fun y : ℝ => Real.arctan y - y + y ^ 3 / 3)
      (y ^ 4 / (1 + y ^ 2)) y := by
    intro y
    have h1 : HasDerivAt (fun y : ℝ => Real.arctan y) (1 / (1 + y ^ 2)) y :=
      Real.hasDerivAt_arctan y
    have h2 : HasDerivAt (fun y : ℝ => y ^ 3 / 3) (y ^ 2) y := by
      have h := (hasDerivAt_pow 3 y).div_const 3
      convert h using 1
      ring
    have h3 : HasDerivAt (fun y : ℝ => Real.arctan y - y + y ^ 3 / 3)
        (1 / (1 + y ^ 2) - 1 + y ^ 2) y :=
      (h1.sub (hasDerivAt_id y)).add h2
    convert h3 using 1
    have hy : (0:ℝ) < 1 + y ^ 2 := by positivity
    field_simp
    ring
  have hcont : ContinuousOn (fun y : ℝ => Real.arctan y - y + y ^ 3 / 3) (Set.Ici 0) :=
    ((Real.continuous_arctan.sub continuous_id).add
      (continuous_id.pow 3 |>.div_const 3)).continuousOn
  have hdiff : DifferentiableOn ℝ (fun y : ℝ => Real.arctan y - y + y ^ 3 / 3)
      (interior (Set.Ici (0:ℝ))) := by
    intro y _
    exact (hderivAt y).differentiableAt.differentiableWithinAt
  have hnonneg : ∀ y ∈ interior (Set.Ici (0:ℝ)),
      0 ≤ deriv (fun y : ℝ => Real.arctan y - y + y ^ 3 / 3) y := by
    intro y _
    rw [(hderivAt y).deriv]
    exact div_nonneg (by positivity) (by positivity)
  have hmono := monotoneOn_of_deriv_nonneg (convex_Ici (0:ℝ)) hcont hdiff hnonneg
  have h := hmono (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hx) hx
  norm_num at h
  linarith

/-- Auxiliary: `2y/(y+2) ≤ log (1+y)` for `y ≥ 0`. -/
private lemma log_one_add_ge_two {y : ℝ} (hy : 0 ≤ y) : 2 * y / (y + 2) ≤ Real.log (1 + y) := by
  have hderivAt : ∀ z : ℝ, (0:ℝ) < z → HasDerivAt (fun z : ℝ => Real.log (1 + z) - 2 * z / (z + 2))
      (z ^ 2 / ((1 + z) * (z + 2) ^ 2)) z := by
    intro z hz0
    have h1 : HasDerivAt (fun z : ℝ => Real.log (1 + z)) (1 / (1 + z)) z := by
      have hc : HasDerivAt (fun z : ℝ => (1:ℝ) + z) 1 z := by
        simpa using (hasDerivAt_id z).const_add 1
      exact hc.log (by positivity)
    have h2 : HasDerivAt (fun z : ℝ => 2 * z / (z + 2)) (4 / (z + 2) ^ 2) z := by
      have hnum : HasDerivAt (fun z : ℝ => 2 * z) 2 z := by
        simpa using (hasDerivAt_id z).const_mul 2
      have hden : HasDerivAt (fun z : ℝ => z + 2) 1 z := by
        simpa using (hasDerivAt_id z).add_const 2
      have h := hnum.div hden (by positivity)
      convert h using 1
      field_simp
      ring
    have h3 : HasDerivAt (fun z : ℝ => Real.log (1 + z) - 2 * z / (z + 2))
        (1 / (1 + z) - 4 / (z + 2) ^ 2) z := h1.sub h2
    convert h3 using 1
    have h1z : (1:ℝ) + z ≠ 0 := by positivity
    have h2z : (z:ℝ) + 2 ≠ 0 := by positivity
    field_simp
    ring
  have hcont : ContinuousOn (fun z : ℝ => Real.log (1 + z) - 2 * z / (z + 2)) (Set.Ici 0) := by
    have hlog : ContinuousOn (fun z : ℝ => Real.log (1 + z)) (Set.Ici (0:ℝ)) := by
      apply ContinuousOn.log
      · exact continuousOn_const.add continuousOn_id
      · intro x hx
        have hx0 : (0:ℝ) ≤ x := hx
        intro h
        linarith
    have hrat : ContinuousOn (fun z : ℝ => 2 * z / (z + 2)) (Set.Ici (0:ℝ)) := by
      apply ContinuousOn.div
      · exact continuousOn_const.mul continuousOn_id
      · exact continuousOn_id.add continuousOn_const
      · intro x hx
        have hx0 : (0:ℝ) ≤ x := hx
        intro h
        linarith
    exact hlog.sub hrat
  have hdiff : DifferentiableOn ℝ (fun z : ℝ => Real.log (1 + z) - 2 * z / (z + 2))
      (interior (Set.Ici (0:ℝ))) := by
    intro z hz
    rw [interior_Ici] at hz
    exact (hderivAt z hz).differentiableAt.differentiableWithinAt
  have hnonneg : ∀ z ∈ interior (Set.Ici (0:ℝ)),
      0 ≤ deriv (fun z : ℝ => Real.log (1 + z) - 2 * z / (z + 2)) z := by
    intro z hz
    rw [interior_Ici] at hz
    rw [(hderivAt z hz).deriv]
    have h1 : (0:ℝ) ≤ z ^ 2 := by positivity
    have hz0 : (0:ℝ) < z := hz
    have h2 : (0:ℝ) < (1 + z) * (z + 2) ^ 2 := by
      have h3 : (0:ℝ) < 1 + z := by linarith
      have h4 : (0:ℝ) < (z + 2) ^ 2 := by positivity
      exact mul_pos h3 h4
    exact div_nonneg h1 h2.le
  have hmono := monotoneOn_of_deriv_nonneg (convex_Ici (0:ℝ)) hcont hdiff hnonneg
  have h := hmono (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hy) hy
  norm_num at h
  linarith

/-- Auxiliary: `arg (5/2 + t*I) = arctan (t/(5/2))` for `t ≥ 0`. -/
private lemma arg_five_halves {t : ℝ} (ht : 0 ≤ t) :
    ((5 / 2 : ℂ) + t * I).arg = Real.arctan (t / (5 / 2)) := by
  have htan : Real.tan (((5 / 2 : ℂ) + t * I).arg) = t / (5 / 2) := by
    rw [Complex.tan_arg]
    simp
  have hle : ((5 / 2 : ℂ) + t * I).arg ≤ Real.pi / 2 := by
    rw [Complex.arg_le_pi_div_two_iff]
    left
    norm_num
  have hlt : ((5 / 2 : ℂ) + t * I).arg < Real.pi / 2 := by
    rcases lt_or_eq_of_le hle with h | h
    · exact h
    · exfalso
      have hre : (((5 / 2 : ℂ) + t * I)).re = 0 := (Complex.arg_eq_pi_div_two_iff.mp h).1
      norm_num at hre
  have hge : 0 ≤ ((5 / 2 : ℂ) + t * I).arg :=
    Complex.arg_nonneg_iff.mpr (by simp; exact ht)
  have hmem : ((5 / 2 : ℂ) + t * I).arg ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) :=
    ⟨by linarith [Real.pi_pos], hlt⟩
  exact (Real.arctan_eq_of_tan_eq htan hmem).symm

/-- Auxiliary: real part of the main term in explicit elementary form. -/
private lemma re_main {t : ℝ} (ht : 0 < t) :
    (Complex.log ((5 / 2 : ℂ) + t * I) - 1 / (2 * ((5 / 2 : ℂ) + t * I)) -
          1 / (12 * ((5 / 2 : ℂ) + t * I) ^ 2) -
        (((-1 / 2 : ℂ) + t * I)⁻¹ + ((1 / 2 : ℂ) + t * I)⁻¹ + ((3 / 2 : ℂ) + t * I)⁻¹)).re =
      (1 / 2) * Real.log (t ^ 2 + 25 / 4) -
        ((5 / 2) / (2 * (t ^ 2 + 25 / 4)) + (25 / 4 - t ^ 2) / (12 * (t ^ 2 + 25 / 4) ^ 2) +
          (3 / 2) / (t ^ 2 + 9 / 4)) := by
  have hnorm : ‖((5 / 2 : ℂ) + t * I)‖ = Real.sqrt (t ^ 2 + 25 / 4) := by
    have h2 : ‖((5 / 2 : ℂ) + t * I)‖ ^ 2 = t ^ 2 + 25 / 4 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
      simp
      ring
    rw [← h2, Real.sqrt_sq (norm_nonneg _)]
  have hlog : (Complex.log ((5 / 2 : ℂ) + t * I)).re = (1 / 2) * Real.log (t ^ 2 + 25 / 4) := by
    rw [Complex.log_re, hnorm, Real.log_sqrt (by positivity)]
    ring
  have hA : (1 / (2 * ((5 / 2 : ℂ) + t * I))).re = (5 / 2) / (2 * (t ^ 2 + 25 / 4)) := by
    rw [one_div, Complex.inv_re]
    simp [Complex.normSq_apply]
    field_simp
    ring
  have hw2re : (((5 / 2 : ℂ) + t * I) ^ 2).re = 25 / 4 - t ^ 2 := by
    rw [pow_two, Complex.mul_re]
    simp
    ring
  have hw2im : (((5 / 2 : ℂ) + t * I) ^ 2).im = 5 * t := by
    rw [pow_two, Complex.mul_im]
    simp
    ring
  have hBsre : (12 * ((5 / 2 : ℂ) + t * I) ^ 2).re = 12 * (25 / 4 - t ^ 2) := by
    rw [Complex.mul_re]
    simp [hw2re, hw2im]
  have hBsim : (12 * ((5 / 2 : ℂ) + t * I) ^ 2).im = 12 * (5 * t) := by
    rw [Complex.mul_im]
    simp [hw2re, hw2im]
  have hB : (1 / (12 * ((5 / 2 : ℂ) + t * I) ^ 2)).re =
      (25 / 4 - t ^ 2) / (12 * (t ^ 2 + 25 / 4) ^ 2) := by
    rw [one_div, Complex.inv_re, hBsre, Complex.normSq_apply, hBsre, hBsim]
    field_simp
    ring
  have h1 : (((-1 / 2 : ℂ) + t * I)⁻¹).re = (-1 / 2) / (1 / 4 + t ^ 2) := by
    rw [Complex.inv_re]
    simp [Complex.normSq_apply]
    field_simp
    ring
  have h2 : (((1 / 2 : ℂ) + t * I)⁻¹).re = (1 / 2) / (1 / 4 + t ^ 2) := by
    rw [Complex.inv_re]
    simp [Complex.normSq_apply]
    field_simp
    ring
  have h3 : (((3 / 2 : ℂ) + t * I)⁻¹).re = (3 / 2) / (9 / 4 + t ^ 2) := by
    rw [Complex.inv_re]
    simp [Complex.normSq_apply]
    field_simp
    ring
  rw [Complex.sub_re, Complex.sub_re, Complex.sub_re, Complex.add_re, Complex.add_re,
    hlog, hA, hB, h1, h2, h3]
  have e1 : (1 / 4 + t ^ 2) ≠ 0 := by positivity
  have e2 : (9 / 4 + t ^ 2) ≠ 0 := by positivity
  field_simp
  ring

/-- Auxiliary: imaginary part of the main term in explicit elementary form. -/
private lemma im_main {t : ℝ} (ht : 0 < t) :
    (Complex.log ((5 / 2 : ℂ) + t * I) - 1 / (2 * ((5 / 2 : ℂ) + t * I)) -
          1 / (12 * ((5 / 2 : ℂ) + t * I) ^ 2) -
        (((-1 / 2 : ℂ) + t * I)⁻¹ + ((1 / 2 : ℂ) + t * I)⁻¹ + ((3 / 2 : ℂ) + t * I)⁻¹)).im =
      ((5 / 2 : ℂ) + t * I).arg + t / (2 * (t ^ 2 + 25 / 4)) +
        (5 / 2) * t / (6 * (t ^ 2 + 25 / 4) ^ 2) + 2 * t / (t ^ 2 + 1 / 4) +
          t / (t ^ 2 + 9 / 4) := by
  have hlog : (Complex.log ((5 / 2 : ℂ) + t * I)).im = ((5 / 2 : ℂ) + t * I).arg :=
    Complex.log_im _
  have hA : (1 / (2 * ((5 / 2 : ℂ) + t * I))).im = -t / (2 * (t ^ 2 + 25 / 4)) := by
    rw [one_div, Complex.inv_im]
    simp [Complex.normSq_apply]
    field_simp
    ring
  have hw2re : (((5 / 2 : ℂ) + t * I) ^ 2).re = 25 / 4 - t ^ 2 := by
    rw [pow_two, Complex.mul_re]
    simp
    ring
  have hw2im : (((5 / 2 : ℂ) + t * I) ^ 2).im = 5 * t := by
    rw [pow_two, Complex.mul_im]
    simp
    ring
  have hBsre : (12 * ((5 / 2 : ℂ) + t * I) ^ 2).re = 12 * (25 / 4 - t ^ 2) := by
    rw [Complex.mul_re]
    simp [hw2re, hw2im]
  have hBsim : (12 * ((5 / 2 : ℂ) + t * I) ^ 2).im = 12 * (5 * t) := by
    rw [Complex.mul_im]
    simp [hw2re, hw2im]
  have hB : (1 / (12 * ((5 / 2 : ℂ) + t * I) ^ 2)).im =
      -(5 / 2) * t / (6 * (t ^ 2 + 25 / 4) ^ 2) := by
    rw [one_div, Complex.inv_im, hBsim, Complex.normSq_apply, hBsre, hBsim]
    field_simp
    ring
  have h1 : (((-1 / 2 : ℂ) + t * I)⁻¹).im = -t / (1 / 4 + t ^ 2) := by
    rw [Complex.inv_im]
    simp [Complex.normSq_apply]
    field_simp
    ring
  have h2 : (((1 / 2 : ℂ) + t * I)⁻¹).im = -t / (1 / 4 + t ^ 2) := by
    rw [Complex.inv_im]
    simp [Complex.normSq_apply]
    field_simp
    ring
  have h3 : (((3 / 2 : ℂ) + t * I)⁻¹).im = -t / (9 / 4 + t ^ 2) := by
    rw [Complex.inv_im]
    simp [Complex.normSq_apply]
    field_simp
    ring
  rw [Complex.sub_im, Complex.sub_im, Complex.sub_im, Complex.add_im, Complex.add_im,
    hlog, hA, hB, h1, h2, h3]
  have e1 : (1 / 4 + t ^ 2) ≠ 0 := by positivity
  have e2 : (9 / 4 + t ^ 2) ≠ 0 := by positivity
  field_simp
  ring

/-- Auxiliary: split of `log (t^2 + 25/4)`. -/
private lemma re_shift {t : ℝ} (ht : 0 < t) :
    (1 / 2) * Real.log (t ^ 2 + 25 / 4) =
      Real.log t + (1 / 2) * Real.log (1 + (25 / 4) / t ^ 2) := by
  have htne : t ≠ 0 := ne_of_gt ht
  have h1 : t ^ 2 + 25 / 4 = t ^ 2 * (1 + (25 / 4) / t ^ 2) := by
    field_simp
  rw [h1, Real.log_mul (by positivity) (by positivity), Real.log_pow]
  push_cast
  ring

/-- Auxiliary: two-sided bound for `log 2`. -/
private lemma log_two_bounds :
    (69313 / 100000 : ℝ) ≤ Real.log 2 ∧ Real.log 2 ≤ 69317 / 100000 := by
  have h := Real.abs_log_sub_add_sum_range_le (x := (1 / 2 : ℝ)) (by norm_num) 16
  have hlog : Real.log (1 - (1 / 2 : ℝ)) = -Real.log 2 := by
    rw [show (1 : ℝ) - 1 / 2 = (2 : ℝ)⁻¹ by norm_num, Real.log_inv]
  rw [hlog] at h
  rw [abs_le] at h
  norm_num at h
  constructor <;> linarith [h.1, h.2]

/-- Auxiliary: upper bound for `log (41/32)`. -/
private lemma log_41_32_le : Real.log (41 / 32) ≤ 2479 / 10000 := by
  have h := Real.abs_log_sub_add_sum_range_le (x := (-(9 / 32) : ℝ)) (by norm_num) 8
  have hlog : (1 : ℝ) - (-(9 / 32)) = 41 / 32 := by norm_num
  rw [hlog] at h
  rw [abs_le] at h
  norm_num at h
  linarith [h.1, h.2]

/-- Auxiliary: `89604/100000 ≤ arctan (5/4)`. -/
private lemma arctan_five_four_ge : (89604 / 100000 : ℝ) ≤ Real.arctan (5 / 4) := by
  have hadd := Real.arctan_add (x := (1 : ℝ)) (y := (1 / 9 : ℝ)) (by norm_num)
  rw [Real.arctan_one] at hadd
  have harg : (1 + 1 / 9) / (1 - 1 * (1 / 9)) = (5 / 4 : ℝ) := by norm_num
  rw [harg] at hadd
  have h9 : (1 / 9 : ℝ) - (1 / 9) ^ 3 / 3 ≤ Real.arctan (1 / 9) := arctan_ge_sub_cube (by norm_num)
  have hpi : (3.141592 : ℝ) < Real.pi := Real.pi_gt_d6
  linarith [hadd, h9, hpi]

/-- Auxiliary: elementary polynomial inequality (real part, `u ≥ 4`). -/
private lemma poly_re {u : ℝ} (hu : 4 ≤ u) :
    (36359 : ℝ) / 100000 ≤ 25 * (u - 4) / (57 * (u - 4) + 328) +
      ((5 / 2) / (2 * (u + 25 / 4)) + (25 / 4 - u) / (12 * (u + 25 / 4) ^ 2) +
        (3 / 2) / (u + 9 / 4)) := by
  have hkey : 25 * (u - 4) / (57 * (u - 4) + 328) +
      ((5 / 2) / (2 * (u + 25 / 4)) + (25 / 4 - u) / (12 * (u + 25 / 4) ^ 2) +
        (3 / 2) / (u + 9 / 4)) - (36359 : ℝ) / 100000 =
      (603216600 + 102792558731 * (u - 4) + 30544624292 * (u - 4) ^ 2 +
        2824485648 * (u - 4) ^ 3 + 82087104 * (u - 4) ^ 4) /
      (300000 * (4 * (u - 4) + 25) * (4 * (u - 4) + 41) ^ 2 * (57 * (u - 4) + 328)) := by
    have h1 : (57 * (u - 4) + 328) ≠ 0 := by nlinarith
    have h2 : (u + 25 / 4) ≠ 0 := by nlinarith
    have h3 : (u + 9 / 4) ≠ 0 := by nlinarith
    field_simp
    ring
  have hs : (0 : ℝ) ≤ u - 4 := by linarith
  have hden : (0 : ℝ) < 300000 * (4 * (u - 4) + 25) * (4 * (u - 4) + 41) ^ 2 *
      (57 * (u - 4) + 328) := by positivity
  have hnum : (0 : ℝ) ≤ 603216600 + 102792558731 * (u - 4) + 30544624292 * (u - 4) ^ 2 +
      2824485648 * (u - 4) ^ 3 + 82087104 * (u - 4) ^ 4 := by positivity
  have h := div_nonneg hnum hden.le
  linarith [h, hkey]

/-- Auxiliary: elementary polynomial inequality (nonnegativity of the real part, `u ≥ 4`). -/
private lemma poly_c_nonneg {u : ℝ} (hu : 4 ≤ u) :
    (0 : ℝ) ≤ (25 / 4) / (25 / 4 + 2 * u) -
      ((5 / 2) / (2 * (u + 25 / 4)) + (25 / 4 - u) / (12 * (u + 25 / 4) ^ 2) +
        (3 / 2) / (u + 9 / 4)) := by
  obtain ⟨s, hs, rfl⟩ : ∃ s : ℝ, 0 ≤ s ∧ u = s + 4 := ⟨u - 4, by linarith, by ring⟩
  have hkey : (25 / 4) / (25 / 4 + 2 * (s + 4)) -
      ((5 / 2) / (2 * (s + 4 + 25 / 4)) + (25 / 4 - (s + 4)) / (12 * (s + 4 + 25 / 4) ^ 2) +
        (3 / 2) / (s + 4 + 9 / 4)) =
      (537969 + 193836 * s + 20816 * s ^ 2 + 704 * s ^ 3) /
      (3 * (4 * s + 25) * (4 * s + 41) ^ 2 * (8 * s + 57)) := by
    field_simp
    ring
  have hden : (0 : ℝ) < 3 * (4 * s + 25) * (4 * s + 41) ^ 2 * (8 * s + 57) := by positivity
  have hnum : (0 : ℝ) ≤ 537969 + 193836 * s + 20816 * s ^ 2 + 704 * s ^ 3 := by positivity
  have h := div_nonneg hnum hden.le
  linarith [h, hkey]

/-- Auxiliary: elementary polynomial inequality (imaginary part, `s ≥ 0`). -/
private lemma poly_im {t : ℝ} (ht : 2 ≤ t) :
    (5 / 2) * (t - 2) / (2 * t + 25 / 4) +
      (t / (2 * (t ^ 2 + 25 / 4)) + (5 / 2) * t / (6 * (t ^ 2 + 25 / 4) ^ 2) +
        2 * t / (t ^ 2 + 1 / 4) + t / (t ^ 2 + 9 / 4)) ≤ 136684 / 100000 := by
  obtain ⟨s, hs, rfl⟩ : ∃ s : ℝ, 0 ≤ s ∧ t = s + 2 := ⟨t - 2, by linarith, by ring⟩
  have hkey : (136684 : ℝ) / 100000 -
      ((5 / 2) * (s + 2 - 2) / (2 * (s + 2) + 25 / 4) +
        ((s + 2) / (2 * ((s + 2) ^ 2 + 25 / 4)) +
          (5 / 2) * (s + 2) / (6 * ((s + 2) ^ 2 + 25 / 4) ^ 2) +
          2 * (s + 2) / ((s + 2) ^ 2 + 1 / 4) + (s + 2) / ((s + 2) ^ 2 + 9 / 4))) =
      (375151025 + 457113074856 * s + 981767942192 * s ^ 2 + 968950307264 * s ^ 3 +
        574769039328 * s ^ 4 + 221985356800 * s ^ 5 + 56962688768 * s ^ 6 +
        9213244416 * s ^ 7 + 825522432 * s ^ 8 + 17946624 * s ^ 9) /
      (75000 * (8 * s + 41) * (4 * (s + 2) ^ 2 + 1) * (4 * (s + 2) ^ 2 + 9) *
        (4 * (s + 2) ^ 2 + 25) ^ 2) := by
    field_simp
    ring
  have hden : (0 : ℝ) < 75000 * (8 * s + 41) * (4 * (s + 2) ^ 2 + 1) *
      (4 * (s + 2) ^ 2 + 9) * (4 * (s + 2) ^ 2 + 25) ^ 2 := by positivity
  have hnum : (0 : ℝ) ≤ 375151025 + 457113074856 * s + 981767942192 * s ^ 2 +
      968950307264 * s ^ 3 + 574769039328 * s ^ 4 + 221985356800 * s ^ 5 +
      56962688768 * s ^ 6 + 9213244416 * s ^ 7 + 825522432 * s ^ 8 +
      17946624 * s ^ 9 := by positivity
  have h := div_nonneg hnum hden.le
  linarith [h, hkey]

/-- Auxiliary: upper bound for the real-part correction. -/
private lemma c_upper {u : ℝ} (hu : 4 ≤ u) :
    (1 / 2) * Real.log (1 + (25 / 4) / u) -
        ((5 / 2) / (2 * (u + 25 / 4)) + (25 / 4 - u) / (12 * (u + 25 / 4) ^ 2) +
          (3 / 2) / (u + 9 / 4)) ≤ 107 / 1000 := by
  have hu0 : (0 : ℝ) < u := by linarith
  set y : ℝ := (25 / 4) * (u - 4) / (4 * (u + 25 / 4)) with hydef
  have hy : 0 ≤ y := by
    rw [hydef]
    apply div_nonneg
    · nlinarith
    · nlinarith
  have hprod : (1 + (25 / 4) / u) * (1 + y) = 1 + (25 / 4) / 4 := by
    rw [hydef]
    field_simp
    ring
  have hp1 : (0 : ℝ) < 1 + (25 / 4) / u := by positivity
  have hp2 : (0 : ℝ) < 1 + y := by linarith
  have hid : (1 / 2) * Real.log (1 + (25 / 4) / u) =
      (1 / 2) * Real.log (1 + (25 / 4) / 4) - (1 / 2) * Real.log (1 + y) := by
    have h := congrArg Real.log hprod
    rw [Real.log_mul hp1.ne' hp2.ne'] at h
    linarith [h]
  have hnum : (1 / 2) * Real.log (1 + (25 / 4) / 4) ≤ 107 / 1000 + 36359 / 100000 := by
    have h16 : (1 + (25 / 4) / 4 : ℝ) = 41 / 16 := by norm_num
    rw [h16, show (41 / 16 : ℝ) = 2 * (41 / 32) by norm_num,
      Real.log_mul (by norm_num) (by norm_num)]
    have h2 := log_two_bounds
    have h3 := log_41_32_le
    linarith [h2.1, h2.2, h3]
  have hlow : y / (y + 2) ≤ (1 / 2) * Real.log (1 + y) := by
    have h := log_one_add_ge_two hy
    have e : 2 * y / (y + 2) = 2 * (y / (y + 2)) := by ring
    rw [e] at h
    linarith [h]
  have hyform : y / (y + 2) = 25 * (u - 4) / (57 * (u - 4) + 328) := by
    rw [hydef]
    have e : (u + 25 / 4) ≠ 0 := by nlinarith
    field_simp
    ring
  have hpoly := poly_re hu
  linarith [hid, hnum, hlow, hyform, hpoly]

/-- Auxiliary: nonnegativity of the real-part correction. -/
private lemma c_nonneg {u : ℝ} (hu : 4 ≤ u) :
    (0 : ℝ) ≤ (1 / 2) * Real.log (1 + (25 / 4) / u) -
      ((5 / 2) / (2 * (u + 25 / 4)) + (25 / 4 - u) / (12 * (u + 25 / 4) ^ 2) +
        (3 / 2) / (u + 9 / 4)) := by
  have hu0 : (0 : ℝ) < u := by linarith
  have hy0 : (0 : ℝ) ≤ (25 / 4) / u := by positivity
  have h := log_one_add_ge_two hy0
  have hyform : 2 * ((25 / 4) / u) / ((25 / 4) / u + 2) = 2 * ((25 / 4) / (25 / 4 + 2 * u)) := by
    have e : u ≠ 0 := ne_of_gt hu0
    field_simp
  rw [hyform] at h
  have hpoly := poly_c_nonneg hu
  linarith [h, hpoly]

/-- Auxiliary: upper bound for the imaginary part. -/
private lemma im_upper {t : ℝ} (ht : 2 ≤ t) :
    ((5 / 2 : ℂ) + t * I).arg + t / (2 * (t ^ 2 + 25 / 4)) +
        (5 / 2) * t / (6 * (t ^ 2 + 25 / 4) ^ 2) + 2 * t / (t ^ 2 + 1 / 4) +
          t / (t ^ 2 + 9 / 4) ≤ Real.pi / 2 + 4708 / 10000 := by
  have ht0 : (0 : ℝ) < t := by linarith
  have harg := arg_five_halves (le_of_lt ht0)
  have hinv : Real.arctan ((5 / 2) / t) = Real.pi / 2 - Real.arctan (t / (5 / 2)) := by
    have h := Real.arctan_inv_of_pos (x := t / (5 / 2)) (by positivity)
    have e : (t / (5 / 2))⁻¹ = (5 / 2) / t := by
      field_simp
    rwa [e] at h
  have hpos : (0 : ℝ) < (5 / 2) / t := by positivity
  have hadd := Real.arctan_add (x := (5 / 4 : ℝ)) (y := -((5 / 2) / t)) (by nlinarith)
  rw [Real.arctan_neg] at hadd
  have hz : ((5 / 4 : ℝ) + -((5 / 2) / t)) / (1 - (5 / 4) * -((5 / 2) / t)) =
      (5 / 2) * (t - 2) / (2 * t + 25 / 4) := by
    have htne : t ≠ 0 := ne_of_gt ht0
    have hd1 : (1 - (5 / 4) * -((5 / 2) / t)) ≠ 0 := by
      have he : (1 : ℝ) - (5 / 4) * -((5 / 2) / t) = 1 + 25 / (8 * t) := by
        field_simp
        ring
      rw [he]
      have hpos1 : (0 : ℝ) < 1 + 25 / (8 * t) := by positivity
      exact hpos1.ne'
    have hd2 : (2 * t + 25 / 4) ≠ 0 := by
      have hpos2 : (0 : ℝ) < 2 * t + 25 / 4 := by linarith
      exact hpos2.ne'
    rw [div_eq_div_iff hd1 hd2]
    field_simp
    ring
  rw [hz] at hadd
  have hzle : Real.arctan ((5 / 2) * (t - 2) / (2 * t + 25 / 4)) ≤
      (5 / 2) * (t - 2) / (2 * t + 25 / 4) := by
    apply Real.arctan_le_self
    apply div_nonneg
    · nlinarith
    · nlinarith
  have h54 := arctan_five_four_ge
  have hpoly := poly_im ht
  linarith [harg, hinv, hadd, hzle, h54, hpoly]

/-- Auxiliary: the envelope on the positive range `2 ≤ t`. -/
private lemma norm_bound {t : ℝ} (ht : 2 ≤ t) :
    ‖Complex.log ((5 / 2 : ℂ) + t * I) - 1 / (2 * ((5 / 2 : ℂ) + t * I)) -
          1 / (12 * ((5 / 2 : ℂ) + t * I) ^ 2) -
        (((-1 / 2 : ℂ) + t * I)⁻¹ + ((1 / 2 : ℂ) + t * I)⁻¹ + ((3 / 2 : ℂ) + t * I)⁻¹)‖ +
      2 / 9375 ≤ Real.log t + 3 / 2 := by
  have ht0 : (0 : ℝ) < t := by linarith
  have hu4 : (4 : ℝ) ≤ t ^ 2 := by nlinarith
  let E : ℂ := Complex.log ((5 / 2 : ℂ) + t * I) - 1 / (2 * ((5 / 2 : ℂ) + t * I)) -
          1 / (12 * ((5 / 2 : ℂ) + t * I) ^ 2) -
        (((-1 / 2 : ℂ) + t * I)⁻¹ + ((1 / 2 : ℂ) + t * I)⁻¹ + ((3 / 2 : ℂ) + t * I)⁻¹)
  have hre : E.re = (1 / 2) * Real.log (t ^ 2 + 25 / 4) -
      ((5 / 2) / (2 * (t ^ 2 + 25 / 4)) + (25 / 4 - t ^ 2) / (12 * (t ^ 2 + 25 / 4) ^ 2) +
        (3 / 2) / (t ^ 2 + 9 / 4)) := re_main ht0
  have him : E.im = ((5 / 2 : ℂ) + t * I).arg + t / (2 * (t ^ 2 + 25 / 4)) +
        (5 / 2) * t / (6 * (t ^ 2 + 25 / 4) ^ 2) + 2 * t / (t ^ 2 + 1 / 4) +
          t / (t ^ 2 + 9 / 4) := im_main ht0
  have hshift : (1 / 2) * Real.log (t ^ 2 + 25 / 4) =
      Real.log t + (1 / 2) * Real.log (1 + (25 / 4) / t ^ 2) := re_shift ht0
  have hcu := c_upper (u := t ^ 2) hu4
  have hcn := c_nonneg (u := t ^ 2) hu4
  have hiu := im_upper ht
  have hsq : ‖E‖ ^ 2 = E.re ^ 2 + E.im ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    ring
  have hlogt : (0 : ℝ) ≤ Real.log t := Real.log_nonneg (by linarith)
  have hrelo : (0 : ℝ) ≤ E.re := by
    rw [hre]
    linarith [hshift, hcn, hlogt]
  have hrehi : E.re ≤ Real.log t + 107 / 1000 := by
    rw [hre]
    linarith [hshift, hcu]
  have himlo : (0 : ℝ) ≤ E.im := by
    rw [him]
    have h1 : (0 : ℝ) ≤ ((5 / 2 : ℂ) + t * I).arg :=
      Complex.arg_nonneg_iff.mpr (by simp; linarith)
    have h2 : (0 : ℝ) < t / (2 * (t ^ 2 + 25 / 4)) := by positivity
    have h3 : (0 : ℝ) ≤ (5 / 2) * t / (6 * (t ^ 2 + 25 / 4) ^ 2) := by positivity
    have h4 : (0 : ℝ) ≤ 2 * t / (t ^ 2 + 1 / 4) := by positivity
    have h5 : (0 : ℝ) ≤ t / (t ^ 2 + 9 / 4) := by positivity
    linarith
  have himhi : E.im ≤ Real.pi / 2 + 4708 / 10000 := by
    rw [him]
    exact hiu
  have hmain : (Real.log t + 107 / 1000) ^ 2 + (Real.pi / 2 + 4708 / 10000) ^ 2 ≤
      (Real.log t + (3 / 2 - 2 / 9375)) ^ 2 := by
    have h2 := log_two_bounds
    have hp : Real.pi < (3.141593 : ℝ) := Real.pi_lt_d6
    have hlt : Real.log 2 ≤ Real.log t := Real.log_le_log (by norm_num) (by linarith)
    have hl2 : (69313 / 100000 : ℝ) ≤ Real.log t := le_trans h2.1 hlt
    nlinarith [hl2, hp, Real.pi_pos]
  have hE2 : ‖E‖ ^ 2 ≤ (Real.log t + (3 / 2 - 2 / 9375)) ^ 2 := by
    rw [hsq]
    nlinarith [hrelo, hrehi, himlo, himhi, hmain]
  have hS : (0 : ℝ) ≤ Real.log t + (3 / 2 - 2 / 9375) := by
    have h1 : (0 : ℝ) ≤ Real.log t := Real.log_nonneg (by linarith)
    linarith
  have hfin : ‖E‖ ≤ Real.log t + (3 / 2 - 2 / 9375) := by
    have h1 : Real.sqrt (‖E‖ ^ 2) ≤ Real.sqrt ((Real.log t + (3 / 2 - 2 / 9375)) ^ 2) :=
      Real.sqrt_le_sqrt hE2
    rwa [Real.sqrt_sq (norm_nonneg E), Real.sqrt_sq hS] at h1
  show ‖E‖ + 2 / 9375 ≤ Real.log t + 3 / 2
  linarith


/-- LEAF: the elementary envelope of P0014 page 34 display 4.10 on the line of real part
minus one half, near range `2 ≤ t ≤ 5/2`: the explicit Stirling main term at `w = 5/2 + it`
minus the three recurrence terms, plus the remainder budget `2/9375`, is at most
`log t + 3/2`. Numerically the margin is `0.00040` at `t = 2` and `0.226` at `t = 5/2`, so
the argument of `w` and the logarithm need about four correct digits near `t = 2`.
Class HARD: a sharp real variable inequality on a compact range, rigorous numerics. -/
theorem main_term_envelope_near (t : ℝ) (ht : 2 ≤ t) (ht' : t ≤ 5 / 2) :
    ‖Complex.log ((5 / 2 : ℂ) + t * I) - 1 / (2 * ((5 / 2 : ℂ) + t * I)) -
          1 / (12 * ((5 / 2 : ℂ) + t * I) ^ 2) -
        (((-1 / 2 : ℂ) + t * I)⁻¹ + ((1 / 2 : ℂ) + t * I)⁻¹ + ((3 / 2 : ℂ) + t * I)⁻¹)‖ +
      2 / 9375 ≤ Real.log t + 3 / 2 :=
  norm_bound ht

/-- The squared norm of a complex number is the sum of the squares of its real and
imaginary parts. -/
lemma complex_norm_sq_eq (z : ℂ) : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  ring

/-- LEAF: the elementary envelope of P0014 page 34 display 4.10 on the line of real part
minus one half, far range `5/2 ≤ t`: the explicit Stirling main term at `w = 5/2 + it` minus
the three recurrence terms, plus `2/9375`, is at most `log t + 3/2`. Here the margin is at
least `0.226`. A route: `‖log w‖^2 = (log |w|)^2 + (arg w)^2` with `0 < arg w < π/2` and
`log |w| ≤ log t + 25/(8 t^2)`, so `‖log w‖ ≤ log |w| + (π/2)^2/(2 log |w|)`, and the other
five reciprocal terms are bounded by their moduli, about `3/t` for the recurrence terms.
Class MEDIUM: an elementary real inequality on an unbounded range. -/
theorem main_term_envelope_far (t : ℝ) (ht : 5 / 2 ≤ t) :
    ‖Complex.log ((5 / 2 : ℂ) + t * I) - 1 / (2 * ((5 / 2 : ℂ) + t * I)) -
          1 / (12 * ((5 / 2 : ℂ) + t * I) ^ 2) -
        (((-1 / 2 : ℂ) + t * I)⁻¹ + ((1 / 2 : ℂ) + t * I)⁻¹ + ((3 / 2 : ℂ) + t * I)⁻¹)‖ +
      2 / 9375 ≤ Real.log t + 3 / 2 :=
  norm_bound (t := t) (by linarith)

/-- The norm of the main term is even in `t`: at `-t` every quantity is the complex
conjugate of the one at `t`, and `log` commutes with conjugation off the negative axis. -/
theorem main_term_norm_neg (t : ℝ) :
    ‖Complex.log ((5 / 2 : ℂ) + ((-t : ℝ) : ℂ) * I) -
          1 / (2 * ((5 / 2 : ℂ) + ((-t : ℝ) : ℂ) * I)) -
          1 / (12 * ((5 / 2 : ℂ) + ((-t : ℝ) : ℂ) * I) ^ 2) -
        (((-1 / 2 : ℂ) + ((-t : ℝ) : ℂ) * I)⁻¹ + ((1 / 2 : ℂ) + ((-t : ℝ) : ℂ) * I)⁻¹ +
          ((3 / 2 : ℂ) + ((-t : ℝ) : ℂ) * I)⁻¹)‖ =
    ‖Complex.log ((5 / 2 : ℂ) + t * I) - 1 / (2 * ((5 / 2 : ℂ) + t * I)) -
          1 / (12 * ((5 / 2 : ℂ) + t * I) ^ 2) -
        (((-1 / 2 : ℂ) + t * I)⁻¹ + ((1 / 2 : ℂ) + t * I)⁻¹ + ((3 / 2 : ℂ) + t * I)⁻¹)‖ := by
  have harg : ((5 / 2 : ℂ) + t * I).arg ≠ Real.pi := by
    intro h
    have := Complex.arg_eq_pi_iff.mp h
    norm_num at this
  have e1 : (5 / 2 : ℂ) + ((-t : ℝ) : ℂ) * I = conj ((5 / 2 : ℂ) + t * I) := by
    simp only [map_add, map_mul, map_div₀, map_neg, map_one, map_ofNat, Complex.conj_ofReal,
      Complex.conj_I]; push_cast; ring
  have e2 : (-1 / 2 : ℂ) + ((-t : ℝ) : ℂ) * I = conj ((-1 / 2 : ℂ) + t * I) := by
    simp only [map_add, map_mul, map_div₀, map_neg, map_one, map_ofNat, Complex.conj_ofReal,
      Complex.conj_I]; push_cast; ring
  have e3 : (1 / 2 : ℂ) + ((-t : ℝ) : ℂ) * I = conj ((1 / 2 : ℂ) + t * I) := by
    simp only [map_add, map_mul, map_div₀, map_neg, map_one, map_ofNat, Complex.conj_ofReal,
      Complex.conj_I]; push_cast; ring
  have e4 : (3 / 2 : ℂ) + ((-t : ℝ) : ℂ) * I = conj ((3 / 2 : ℂ) + t * I) := by
    simp only [map_add, map_mul, map_div₀, map_neg, map_one, map_ofNat, Complex.conj_ofReal,
      Complex.conj_I]; push_cast; ring
  rw [e1, e2, e3, e4, Complex.log_conj _ harg]
  rw [← Complex.norm_conj]
  congr 1
  simp [map_sub, map_add, map_inv₀, map_div₀, map_mul, map_pow, map_ofNat]

/-- The envelope on the whole range `2 ≤ |t|`, from the two leaves and the symmetry. -/
theorem main_term_envelope_of_leaves (t : ℝ) (ht : 2 ≤ |t|) :
    ‖Complex.log ((5 / 2 : ℂ) + t * I) - 1 / (2 * ((5 / 2 : ℂ) + t * I)) -
          1 / (12 * ((5 / 2 : ℂ) + t * I) ^ 2) -
        (((-1 / 2 : ℂ) + t * I)⁻¹ + ((1 / 2 : ℂ) + t * I)⁻¹ + ((3 / 2 : ℂ) + t * I)⁻¹)‖ +
      2 / 9375 ≤ Real.log |t| + 3 / 2 := by
  have pos : ∀ u : ℝ, 2 ≤ u →
      ‖Complex.log ((5 / 2 : ℂ) + u * I) - 1 / (2 * ((5 / 2 : ℂ) + u * I)) -
          1 / (12 * ((5 / 2 : ℂ) + u * I) ^ 2) -
        (((-1 / 2 : ℂ) + u * I)⁻¹ + ((1 / 2 : ℂ) + u * I)⁻¹ + ((3 / 2 : ℂ) + u * I)⁻¹)‖ +
      2 / 9375 ≤ Real.log u + 3 / 2 := by
    intro u hu
    rcases le_total u (5 / 2) with h | h
    · exact main_term_envelope_near u hu h
    · exact main_term_envelope_far u h
  rcases le_total 0 t with h0 | h0
  · rw [abs_of_nonneg h0] at ht ⊢
    exact pos t ht
  · rw [abs_of_nonpos h0] at ht ⊢
    have h := pos (-t) ht
    have hn := main_term_norm_neg (-t)
    rw [neg_neg] at hn
    rw [hn]
    exact h

end TailNegMainTerm
end LeanLab.HelfgottMajor.Decomp457b
