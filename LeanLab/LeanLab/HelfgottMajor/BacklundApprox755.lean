import LeanLab.HelfgottMajor.S16ZetaEM6N

/-!
A cutoff 64 Euler Maclaurin error for Backlund's calculation through height 200.
See Backlund pages 348 to 351 and 375, and Edwards chapter 6 section 6.4.
AI wrote this Lean code. Binary Goldbach is open.
-/

namespace LeanLab.HelfgottMajor.Backlund755

open Complex Set MeasureTheory
open ZetaLineEMN1129 S16ZetaEM6N SplitZetaEM6

def sumError {R : Type*} [Field R] (t : R) : R :=
  8 / t + 1 / 16 + (t + 2) / (12 * 8 ^ 3) + (t + 2) ^ 3 / (720 * 8 ^ 7) +
    (t + 2) ^ 5 / (30240 * 8 ^ 11) + (t + 2) ^ 6 / (166320 * 8 ^ 11)

/-- The first 64 Dirichlet terms approximate zeta with the explicit six-derivative error. -/
theorem zeta_sum64_error (σ t : ℝ) (hσ₀ : 1 / 2 ≤ σ) (hσ₁ : σ ≤ 2) (ht : 13 ≤ t) :
    let s := (σ : ℂ) + (t : ℂ) * I
    ‖riemannZeta s - ∑ n ∈ Finset.range 64, ((n : ℂ) + 1) ^ (-s)‖ ≤ sumError t := by
  let s : ℂ := (σ : ℂ) + (t : ℂ) * I
  have hre : s.re = σ := by simp [s]
  have him : s.im = t := by simp [s]
  have hs0 : 0 < s.re := by rw [hre]; linarith
  have ht0 : 0 < t := by linarith
  have hs1 : s ≠ 1 := by
    intro h
    rw [h, Complex.one_im] at him
    linarith
  have hnorm (k : ℝ) (hk₀ : 0 ≤ k) (hk₁ : k ≤ 5) : ‖s + (k : ℂ)‖ ≤ t + 2 := by
    rw [Complex.norm_def, Complex.normSq_apply, Complex.add_re, Complex.ofReal_re,
      Complex.add_im, Complex.ofReal_im, add_zero, hre, him,
      Real.sqrt_le_left (by linarith : 0 ≤ t + 2)]
    have hsq : (σ + k) ^ 2 ≤ 7 ^ 2 :=
      pow_le_pow_left₀ (by linarith) (by linarith) 2
    nlinarith
  have h₀ : ‖s‖ ≤ t + 2 := by simpa using hnorm 0 (by norm_num) (by norm_num)
  have h₁ : ‖s + 1‖ ≤ t + 2 := by simpa using hnorm 1 (by norm_num) (by norm_num)
  have h₂ : ‖s + 2‖ ≤ t + 2 := by simpa using hnorm 2 (by norm_num) (by norm_num)
  have h₃ : ‖s + 3‖ ≤ t + 2 := by simpa using hnorm 3 (by norm_num) (by norm_num)
  have h₄ : ‖s + 4‖ ≤ t + 2 := by simpa using hnorm 4 (by norm_num) (by norm_num)
  have h₅ : ‖s + 5‖ ≤ t + 2 := by simpa using hnorm 5 (by norm_num) (by norm_num)
  have hdenom : t ≤ ‖s - 1‖ := by
    simpa [him, abs_of_pos ht0] using Complex.abs_im_le_norm (s - 1)
  have hcp (w : ℂ) : ‖(64 : ℂ) ^ w‖ = (64 : ℝ) ^ w.re := by
    simpa using Complex.norm_cpow_eq_rpow_re_of_pos (by norm_num : (0 : ℝ) < 64) w
  have hroot : (64 : ℝ) ^ (1 / 2 : ℝ) = 8 := by
    rw [← Real.sqrt_eq_rpow, show (64 : ℝ) = 8 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hpow (k : ℕ) : (64 : ℝ) ^ (-σ - k) ≤ 1 / (8 : ℝ) ^ (2 * k + 1) := by
    calc
      _ ≤ (64 : ℝ) ^ (-(1 / 2 * (2 * (k : ℝ) + 1))) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
      _ = _ := by
        rw [Real.rpow_neg (by norm_num), Real.rpow_mul (by norm_num), hroot, one_div]
        rw [← Real.rpow_natCast]
        push_cast
        ring_nf
  have hA : ‖(64 : ℂ) ^ (1 - s) / (s - 1)‖ ≤ 8 / t := by
    rw [norm_div, hcp, Complex.sub_re, Complex.one_re, hre, ← hroot]
    exact (div_le_div_of_nonneg_right
      (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)) (norm_nonneg _)).trans
        (div_le_div_of_nonneg_left (Real.rpow_nonneg (by norm_num) _) ht0 hdenom)
  have hB : ‖(64 : ℂ) ^ (-s) / 2‖ ≤ 1 / 16 := by
    rw [norm_div, hcp, Complex.neg_re, hre, Complex.norm_ofNat]
    have h := hpow 0
    norm_num at h
    linarith
  have hC : ‖s * (64 : ℂ) ^ (-s - 1) / 12‖ ≤ (t + 2) / (12 * 8 ^ 3) := by
    simp only [norm_div, norm_mul, hcp, Complex.sub_re, Complex.neg_re, Complex.one_re, hre,
      Complex.norm_ofNat]
    have h := mul_le_mul h₀ (by simpa using hpow 1)
      (Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 64) _) (by positivity : 0 ≤ t + 2)
    linarith
  have hD : ‖s * (s + 1) * (s + 2) / 720 * (64 : ℂ) ^ (-s - 3)‖ ≤
      (t + 2) ^ 3 / (720 * 8 ^ 7) := by
    simp only [norm_div, norm_mul, hcp, Complex.sub_re, Complex.neg_re, hre,
      Complex.norm_ofNat]
    rw [show (3 : ℂ).re = 3 by norm_num]
    have hp : (64 : ℝ) ^ (-σ - 3) ≤ 1 / (8 : ℝ) ^ 7 := by simpa using hpow 3
    calc
      _ ≤ ((t + 2) * (t + 2) * (t + 2) / 720) * (1 / (8 : ℝ) ^ 7) := by gcongr
      _ = _ := by ring
  have hE : ‖s * (s + 1) * (s + 2) * (s + 3) * (s + 4) / 30240 * (64 : ℂ) ^ (-s - 5)‖ ≤
      (t + 2) ^ 5 / (30240 * 8 ^ 11) := by
    simp only [norm_div, norm_mul, hcp, Complex.sub_re, Complex.neg_re, hre,
      Complex.norm_ofNat]
    rw [show (5 : ℂ).re = 5 by norm_num]
    have hp : (64 : ℝ) ^ (-σ - 5) ≤ 1 / (8 : ℝ) ^ 11 := by simpa using hpow 5
    calc
      _ ≤ ((t + 2) * (t + 2) * (t + 2) * (t + 2) * (t + 2) / 30240) *
          (1 / (8 : ℝ) ^ 11) := by gcongr
      _ = _ := by ring
  let w (x : ℝ) := ((Int.fract x) ^ 6 - 3 * (Int.fract x) ^ 5 +
    5 / 2 * (Int.fract x) ^ 4 - 1 / 2 * (Int.fract x) ^ 2 + 1 / 42) / 360
  let J := ∫ x in Ioi (64 : ℝ), (w x : ℂ) * (x : ℂ) ^ (-s - 6)
  have hJ : ‖J‖ ≤ (1 / 15120 * (1 / (8 : ℝ) ^ 11)) / (11 / 2) := by
    have hw : Measurable w := by
      dsimp [w]
      fun_prop
    have h := norm_weight_int_le_N (N := 64) (by decide) hw abs_B6_le
      (a := -s - 6) (by simp [hre]; linarith)
    norm_num [Complex.sub_re, Complex.neg_re, hre] at h
    refine h.trans ?_
    have e : -σ - 6 + 1 = -σ - 5 := by ring
    have e' : 6 + σ - 1 = σ + 5 := by ring
    rw [e, e']
    have hp : (64 : ℝ) ^ (-σ - 5) ≤ 1 / (8 : ℝ) ^ 11 := by simpa using hpow 5
    gcongr
    linarith
  have hR : ‖s * (s + 1) * (s + 2) * (s + 3) * (s + 4) * (s + 5) / 2 * J‖ ≤
      (t + 2) ^ 6 / (166320 * 8 ^ 11) := by
    simp only [norm_div, norm_mul, Complex.norm_ofNat]
    calc
      _ ≤ ((t + 2) * (t + 2) * (t + 2) * (t + 2) * (t + 2) * (t + 2) / 2) *
          ((1 / 15120 * (1 / (8 : ℝ) ^ 11)) / (11 / 2)) := by gcongr
      _ = _ := by ring
  have hsum : (∑ n ∈ Finset.range (64 + 1), 1 / (n : ℂ) ^ s) =
      ∑ n ∈ Finset.range 64, ((n : ℂ) + 1) ^ (-s) := by
    rw [Finset.sum_range_succ']
    have hsne : s ≠ 0 := by
      intro he
      rw [he, Complex.zero_re] at hs0
      linarith
    simp [Complex.cpow_neg, one_div, Nat.cast_add, hsne]
  have he := riemannZeta_eq_EM6N (N := 64) (by decide) hs0 hs1
  push_cast at he
  rw [hsum] at he
  change ‖riemannZeta s - _‖ ≤ _
  rw [he]
  have triangle (a b c d e f g : ℂ) :
      ‖a + b - c + d - e + f - g - a‖ ≤ ‖b‖ + ‖c‖ + ‖d‖ + ‖e‖ + ‖f‖ + ‖g‖ := by
    rw [show a + b - c + d - e + f - g - a = b - c + d - e + f - g by ring]
    calc
      _ ≤ ‖b - c + d - e + f‖ + ‖g‖ := norm_sub_le _ _
      _ ≤ (‖b - c + d - e‖ + ‖f‖) + ‖g‖ := add_le_add (norm_add_le _ _) le_rfl
      _ ≤ ((‖b - c + d‖ + ‖e‖) + ‖f‖) + ‖g‖ := by gcongr; exact norm_sub_le _ _
      _ ≤ (((‖b - c‖ + ‖d‖) + ‖e‖) + ‖f‖) + ‖g‖ := by gcongr; exact norm_add_le _ _
      _ ≤ _ := by gcongr; exact norm_sub_le _ _
  refine (triangle _ _ _ _ _ _ _).trans ?_
  unfold sumError
  refine add_le_add (add_le_add (add_le_add (add_le_add (add_le_add hA hB) hC) hD) hE) ?_
  simpa only [J, w, Complex.ofReal_div, Complex.ofReal_sub, Complex.ofReal_add,
    Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_ofNat, Complex.ofReal_one] using hR

#print axioms zeta_sum64_error

end LeanLab.HelfgottMajor.Backlund755
