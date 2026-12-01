import LeanLab.HelfgottMajor.ZetaCriticalEM746
import LeanLab.HelfgottMajor.HardyZTheta746

/-!
The real part of the cutoff 49 approximation for Hardy Z.
See Edwards chapter 6 page 96 for the Euler Maclaurin method.
AI wrote the Lean code. Binary Goldbach is open.
-/

namespace LeanLab.HelfgottMajor.BookZeroS1127b
open Complex

/-- The real cosine and sine form of the cutoff 49 Hardy Z approximation. -/
theorem hardyZ_EM49_trig_error (t : ℝ) (ht : 0 ≤ t) :
    let arg (x : ℝ) := rsTheta t - t * Real.log x
    |hardyZ t -
      ((∑ n ∈ Finset.range 48, (Real.sqrt ((n : ℝ) + 1))⁻¹ * Real.cos (arg ((n : ℝ) + 1))) +
        (- (7 / 2) / (1 / 4 + t ^ 2) + 1 / 14 + 1 / 8232) * Real.cos (arg 49) -
        (-7 * t / (1 / 4 + t ^ 2) + t / 4116) * Real.sin (arg 49))| ≤
      (t + 1 / 2) * (t + 3 / 2) / 6174 := by
  let s : ℂ := 1 / 2 + (t : ℂ) * I
  let spin := Complex.exp ((rsTheta t : ℂ) * I)
  let arg (x : ℝ) := rsTheta t - t * Real.log x
  let wave (x : ℝ) := Complex.exp ((arg x : ℂ) * I)
  have hrot (x : ℝ) (hx : 0 < x) :
      spin * (x : ℂ) ^ (-s) = ((Real.sqrt x)⁻¹ : ℝ) * wave x := by
    have hxc : (x : ℂ) ≠ 0 := ofReal_ne_zero.mpr hx.ne'
    have hsplit : (Complex.log (x : ℂ)) * (-s) =
        ((Real.log x * (-(1 / 2)) : ℝ) : ℂ) + ((-t * Real.log x : ℝ) : ℂ) * I := by
      rw [← Complex.ofReal_log hx.le]
      dsimp [s]
      push_cast
      ring
    have hmag : Real.exp (Real.log x * (-(1 / 2))) = (Real.sqrt x)⁻¹ := by
      rw [← Real.rpow_def_of_pos hx, Real.rpow_neg hx.le, ← Real.sqrt_eq_rpow]
    rw [Complex.cpow_def_of_ne_zero hxc, hsplit, Complex.exp_add, ← Complex.ofReal_exp, hmag]
    dsimp [spin, wave, arg]
    rw [mul_left_comm, ← Complex.exp_add]
    congr 2
    push_cast
    ring
  have h49 : (49 : ℂ) ≠ 0 := by norm_num
  have hpow1 : (49 : ℂ) ^ (1 - s) = 49 * (49 : ℂ) ^ (-s) := by
    rw [sub_eq_add_neg, Complex.cpow_add _ _ h49, Complex.cpow_one]
  have hpowm1 : (49 : ℂ) ^ (-s - 1) = (49 : ℂ) ^ (-s) / 49 := by
    rw [sub_eq_add_neg, Complex.cpow_add _ _ h49, Complex.cpow_neg (49 : ℂ) (1 : ℂ),
      Complex.cpow_one, div_eq_mul_inv]
  let main := (∑ n ∈ Finset.range 48, ((n : ℂ) + 1) ^ (-s)) +
        (49 : ℂ) ^ (1 - s) / (s - 1) + (49 : ℂ) ^ (-s) / 2 + s * (49 : ℂ) ^ (-s - 1) / 12
  have hsum : spin * (∑ n ∈ Finset.range 48, ((n : ℂ) + 1) ^ (-s)) =
      ∑ n ∈ Finset.range 48, ((Real.sqrt ((n : ℝ) + 1))⁻¹ : ℝ) * wave ((n : ℝ) + 1) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro n _
    simpa using hrot ((n : ℝ) + 1) (by positivity)
  have hrot49 : spin * (49 : ℂ) ^ (-s) = wave 49 / 7 := by
    have h := hrot 49 (by norm_num)
    rw [show Real.sqrt 49 = 7 by rw [show (49 : ℝ) = 7 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]] at h
    push_cast at h
    simpa [div_eq_mul_inv, mul_comm] using h
  let tail := 7 / (s - 1) + 1 / 14 + s / 4116
  have hmain : spin * main =
      (∑ n ∈ Finset.range 48, ((Real.sqrt ((n : ℝ) + 1))⁻¹ : ℝ) * wave ((n : ℝ) + 1)) +
      tail * wave 49 := by
    dsimp only [main, tail]
    rw [hpow1, hpowm1]
    simp only [mul_add]
    rw [hsum]
    have htail : spin * (49 * (49 : ℂ) ^ (-s) / (s - 1)) + spin * ((49 : ℂ) ^ (-s) / 2) +
        spin * (s * ((49 : ℂ) ^ (-s) / 49) / 12) =
      (7 / (s - 1) + 1 / 14 + s / 4116) * wave 49 := by
      simp only [div_eq_mul_inv]
      rw [show spin * (49 * (49 : ℂ) ^ (-s) * (s - 1)⁻¹) =
          (spin * (49 : ℂ) ^ (-s)) * 49 * (s - 1)⁻¹ by ring,
        show spin * ((49 : ℂ) ^ (-s) * (2 : ℂ)⁻¹) =
          (spin * (49 : ℂ) ^ (-s)) * (2 : ℂ)⁻¹ by ring,
        show spin * (s * ((49 : ℂ) ^ (-s) * (49 : ℂ)⁻¹) * (12 : ℂ)⁻¹) =
          (spin * (49 : ℂ) ^ (-s)) * s * (49 : ℂ)⁻¹ * (12 : ℂ)⁻¹ by ring,
        hrot49]
      ring
    linear_combination htail
  have htailre : tail.re = -(7 / 2) / (1 / 4 + t ^ 2) + 1 / 14 + 1 / 8232 := by
    simp [tail, s, Complex.div_re, Complex.normSq_apply, Complex.inv_re, pow_two]
    ring
  have htailim : tail.im = -7 * t / (1 / 4 + t ^ 2) + t / 4116 := by
    simp [tail, s, Complex.div_im, Complex.normSq_apply, Complex.inv_im, pow_two]
    ring
  have hnorm : ‖spin * riemannZeta s - spin * main‖ ≤
      (t + 1 / 2) * (t + 3 / 2) / 6174 := by
    rw [← mul_sub, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
    exact zeta_critical_EM49_error t ht
  have hre := (Complex.abs_re_le_norm _).trans hnorm
  rw [Complex.sub_re, ← hardyZ_eq_theta_mul_zeta, Complex.ofReal_re, hmain] at hre
  have hRealSum : (∑ n ∈ Finset.range 48, ((Real.sqrt ((n : ℝ) + 1))⁻¹ : ℝ) *
       wave ((n : ℝ) + 1) : ℂ).re =
      ∑ n ∈ Finset.range 48, (Real.sqrt ((n : ℝ) + 1))⁻¹ * Real.cos (arg ((n : ℝ) + 1)) := by
    change Complex.reCLM (∑ n ∈ Finset.range 48, ((Real.sqrt ((n : ℝ) + 1))⁻¹ : ℝ) *
      wave ((n : ℝ) + 1)) = _
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro n _
    simp [wave, Complex.mul_re, Complex.exp_ofReal_mul_I_re]
  simpa only [Complex.add_re, hRealSum, Complex.mul_re, htailre, htailim, wave,
    Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im, add_sub_assoc] using hre

end LeanLab.HelfgottMajor.BookZeroS1127b
