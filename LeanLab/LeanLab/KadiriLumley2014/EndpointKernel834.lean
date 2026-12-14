/-
P0059 arXiv 1407.7902v1, page 5 displays 2.21, 2.24 and 2.28,
page 10 after Lemma 3.1.
An oscillatory estimate for the actual smoothing transform.
AI wrote the Lean code. Binary Goldbach is open.
-/
import LeanLab.KadiriLumley2014.EndpointFourier834
import LeanLab.KadiriLumley2014.GIterated92

namespace LeanLab.KadiriLumley2014.Task834

open Complex MeasureTheory Set Task64 Task92

/-- Page 5 display 2.24. Changing the argument of a unit complex exponential
changes its value by at most the change in argument. -/
private theorem phase_difference_le (x y : ℝ) :
    ‖Complex.exp ((x : ℂ) * I) - Complex.exp ((y : ℂ) * I)‖ ≤ |x - y| := by
  calc
    _ = ‖Complex.exp ((y : ℂ) * I) * (Complex.exp (I * ((x - y : ℝ) : ℂ)) - 1)‖ := by
      congr 1
      rw [mul_sub, ← Complex.exp_add, mul_one]
      congr 2
      push_cast
      ring
    _ ≤ |x - y| := by
      rw [norm_mul, norm_exp_ofReal_mul_I, one_mul]
      simpa only [Real.norm_eq_abs] using Real.norm_exp_I_mul_ofReal_sub_one_le (x := x - y)

/-- Page 5 display 2.24. The complex power in the shifted derivative integral
differs from its linear phase by the amplitude change and a quadratic log error. -/
private theorem cpow_shifted_phase_difference_le (m : ℕ) {δ t : ℝ} {s : ℂ}
    (hδ : 0 ≤ δ) (ht : t ∈ Icc (0 : ℝ) 1) (hσ : 0 < s.re) (hσ1 : s.re ≤ 1)
    (hτ : 0 ≤ s.im) :
    ‖((1 + δ * t : ℝ) : ℂ) ^ (s + m) - Complex.exp (((s.im * δ * t : ℝ) : ℂ) * I)‖ ≤
      (1 + δ) ^ (m + 1) - 1 + s.im * δ ^ 2 / 2 := by
  let x := δ * t
  let q := 1 + x
  let a := q ^ (s.re + m)
  let w := s.im * Real.log q
  let v := s.im * x
  have hx : 0 ≤ x := mul_nonneg hδ ht.1
  have hxδ : x ≤ δ := mul_le_of_le_one_right hδ ht.2
  have hq1 : 1 ≤ q := by dsimp [q]; linarith
  have hq : 0 < q := by linarith
  have hlog1 : Real.log q ≤ x := by linarith [Real.log_le_sub_one_of_pos hq]
  have hlog2 : x - x ^ 2 / 2 ≤ Real.log q := by
    refine le_trans ?_ (Real.le_log_one_add_of_nonneg hx)
    rw [le_div_iff₀ (by positivity)]
    nlinarith [pow_nonneg hx 3]
  have hA₁ : 1 ≤ a := Real.one_le_rpow hq1 (by positivity)
  have hA₂ : a ≤ (1 + δ) ^ (m + 1) := by
    have h := Real.rpow_le_rpow_of_exponent_le hq1 (show s.re + m ≤ ((m + 1 : ℕ) : ℝ) by push_cast; linarith)
    rw [Real.rpow_natCast] at h
    exact h.trans (pow_le_pow_left₀ hq.le (by dsimp [q]; linarith) _)
  have hsplit : ((q : ℂ) ^ (s + m)) = (a : ℂ) * Complex.exp ((w : ℂ) * I) := by
    have hs : s + (m : ℂ) = ((s.re + (m : ℝ)) : ℂ) + (s.im : ℂ) * I := by
      apply Complex.ext <;> simp
    rw [Complex.cpow_def_of_ne_zero (ofReal_ne_zero.mpr hq.ne'), ← Complex.ofReal_log hq.le,
      hs, mul_add, Complex.exp_add]
    congr 1
    · rw [← Complex.ofReal_add s.re (m : ℝ), ← Complex.ofReal_mul, ← Complex.ofReal_exp]
      congr 1
      exact (Real.rpow_def_of_pos hq (s.re + m)).symm
    · congr 1
      dsimp [w]
      push_cast
      ring
  have hDiff : |w - v| ≤ s.im * δ ^ 2 / 2 := by
    have hwv : w ≤ v := mul_le_mul_of_nonneg_left hlog1 hτ
    rw [abs_of_nonpos (sub_nonpos.mpr hwv)]
    have he : v - w = s.im * (x - Real.log q) := by dsimp [v, w]; ring
    rw [neg_sub, he]
    have hh1 : x - Real.log q ≤ x ^ 2 / 2 := by linarith
    have hh2 := pow_le_pow_left₀ hx hxδ 2
    linarith [mul_le_mul_of_nonneg_left hh1 hτ,
      mul_le_mul_of_nonneg_left (show x ^ 2 / 2 ≤ δ ^ 2 / 2 by linarith) hτ]
  rw [show s.im * δ * t = v by dsimp [v, x]; ring]
  change ‖(q : ℂ) ^ (s + m) - Complex.exp ((v : ℂ) * I)‖ ≤ _
  rw [hsplit]
  have hdiff :
      (a : ℂ) * Complex.exp ((w : ℂ) * I) - Complex.exp ((v : ℂ) * I) =
        ((a - 1 : ℝ) : ℂ) * Complex.exp ((w : ℂ) * I) +
          (Complex.exp ((w : ℂ) * I) - Complex.exp ((v : ℂ) * I)) := by push_cast; ring
  rw [hdiff]
  refine (norm_add_le _ _).trans (add_le_add ?_ ((phase_difference_le w v).trans hDiff))
  rw [norm_mul, norm_exp_ofReal_mul_I, mul_one, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (sub_nonneg.mpr hA₁)]
  linarith

/-- Page 10 Lemma 3.1. The absolute integral of the shifted Legendre
polynomial is at most one by its squared norm on the unit interval. -/
private theorem shifted_legendre_abs_integral_le_one (m : ℕ) :
    (∫ t in (0 : ℝ)..1, |shiftedLegendreValue m t|) ≤ 1 := by
  let c := (4 : ℝ) ^ m * m.factorial
  have hc : 0 < c := by dsimp [c]; positivity
  have hpow : (4 : ℝ) ^ m = 2 ^ (2 * m) := by rw [pow_mul]; norm_num
  have h := weight_mth_derivative_sq_integral m
  simp_rw [weight_rodrigues, mul_pow, ← hpow] at h
  rw [intervalIntegral.integral_const_mul] at h
  rw [← mul_pow] at h
  change c ^ 2 * (∫ t in (0 : ℝ)..1, shiftedLegendreValue m t ^ 2) =
    c ^ 2 / (2 * (m : ℝ) + 1) at h
  have hs : (∫ t in (0 : ℝ)..1, shiftedLegendreValue m t ^ 2) = 1 / (2 * (m : ℝ) + 1) := by
    apply mul_left_cancel₀ (pow_ne_zero 2 hc.ne')
    rw [h, mul_one_div]
  have hh := integral_mul_le_sqrt (continuous_const (y := (1 : ℝ)))
    ((Polynomial.continuous _ : Continuous (shiftedLegendreValue m)).abs)
  simp only [one_mul, one_pow, intervalIntegral.integral_const, sub_zero, smul_eq_mul,
    mul_one, Real.sqrt_one, sq_abs] at hh
  change (∫ t in (0 : ℝ)..1, |shiftedLegendreValue m t|) ≤
    Real.sqrt (∫ t in (0 : ℝ)..1, shiftedLegendreValue m t ^ 2) at hh
  rw [hs] at hh
  refine hh.trans (Real.sqrt_le_one.mpr ?_)
  exact (div_le_one₀ (by positivity : 0 < 2 * (m : ℝ) + 1)).mpr (by linarith [Nat.cast_nonneg (α := ℝ) m])


/-- Page 5 display 2.24. The centered Fourier bound and the phase error
bound the weighted shifted derivative integral in the smoothing transform. -/
private theorem cpow_legendre_integral_norm_le (m : ℕ) {δ : ℝ} {s : ℂ}
    (hδ : 0 < δ) (hσ : 0 < s.re) (hσ1 : s.re ≤ 1) (hτ : 0 < s.im)
    (hpos : (m : ℝ) * (m + 1) < (s.im * δ / 2) ^ 2) :
    ‖∫ t in (0 : ℝ)..1, ((1 + δ * t : ℝ) : ℂ) ^ (s + m) *
        (shiftedLegendreValue m t : ℂ)‖ ≤
      1 / Real.sqrt ((s.im * δ / 2) ^ 2 - (m : ℝ) * (m + 1)) +
        ((1 + δ) ^ (m + 1) - 1 + s.im * δ ^ 2 / 2) := by
  let v := s.im * δ / 2
  let e := (1 + δ) ^ (m + 1) - 1 + s.im * δ ^ 2 / 2
  let P (t : ℝ) : ℂ := shiftedLegendreValue m t
  let w (t : ℝ) : ℂ := Complex.exp (((s.im * δ * t : ℝ) : ℂ) * I)
  let q (t : ℝ) : ℂ := ((1 + δ * t : ℝ) : ℂ) ^ (s + m)
  have hv : 0 < v := by dsimp [v]; positivity
  have he : 0 ≤ e := by
    have hp : 1 ≤ (1 + δ) ^ (m + 1) := one_le_pow₀ (by linarith)
    dsimp [e]
    positivity
  have hP : Continuous P := Complex.continuous_ofReal.comp (Polynomial.continuous _)
  have hw : Continuous w := by dsimp [w]; fun_prop
  have hq : Continuous q := (Complex.continuous_ofReal_cpow_const
    (show 0 < (s + m).re by simp; positivity)).comp (by fun_prop)
  have hCenter : (∫ t in (0 : ℝ)..1, w t * P t) =
      Complex.exp ((v : ℂ) * I) * ∫ t in (0 : ℝ)..1,
        Complex.exp ((v : ℂ) * (2 * (t : ℂ) - 1) * I) * P t := by
    rw [← intervalIntegral.integral_const_mul]
    congr 1
    ext t
    dsimp [w, v]
    rw [← mul_assoc, ← Complex.exp_add]
    congr 2
    push_cast
    ring
  have hLinear : ‖∫ t in (0 : ℝ)..1, w t * P t‖ ≤ 1 / Real.sqrt (v ^ 2 - (m : ℝ) * (m + 1)) := by
    rw [hCenter, norm_mul, norm_exp_ofReal_mul_I, one_mul]
    exact centered_legendre_fourier_norm_le m hv hpos
  have hErr : ‖∫ t in (0 : ℝ)..1, (q t - w t) * P t‖ ≤ e := by
    have h := intervalIntegral.norm_integral_le_integral_norm (μ := volume)
      (f := fun t => (q t - w t) * P t) (by norm_num : (0 : ℝ) ≤ 1)
    have hAbs : Continuous (fun t => |shiftedLegendreValue m t|) :=
      (Polynomial.continuous _ : Continuous (shiftedLegendreValue m)).abs
    refine h.trans ((intervalIntegral.integral_mono_on (by norm_num : (0 : ℝ) ≤ 1)
      (((hq.sub hw).mul hP).norm.intervalIntegrable _ _) ((hAbs.const_mul e).intervalIntegrable _ _) ?_).trans ?_)
    · intro t ht
      change ‖(q t - w t) * P t‖ ≤ _
      rw [norm_mul, show ‖P t‖ = |shiftedLegendreValue m t| from norm_real _]
      exact mul_le_mul_of_nonneg_right (cpow_shifted_phase_difference_le m hδ.le ht hσ hσ1 hτ.le) (abs_nonneg _)
    · rw [intervalIntegral.integral_const_mul]
      exact (mul_le_mul_of_nonneg_left (shifted_legendre_abs_integral_le_one m) he).trans_eq (mul_one _)
  have hSplit : (∫ t in (0 : ℝ)..1, q t * P t) =
      (∫ t in (0 : ℝ)..1, w t * P t) + ∫ t in (0 : ℝ)..1, (q t - w t) * P t := by
    have hwi : IntervalIntegrable (fun t => w t * P t) volume 0 1 :=
      (hw.mul hP).intervalIntegrable _ _
    have hei : IntervalIntegrable (fun t => (q t - w t) * P t) volume 0 1 :=
      ((hq.sub hw).mul hP).intervalIntegrable _ _
    rw [← intervalIntegral.integral_add hwi hei]
    congr 1
    ext t
    ring
  change ‖∫ t in (0 : ℝ)..1, q t * P t‖ ≤ _
  rw [hSplit]
  exact (norm_add_le _ _).trans (add_le_add hLinear hErr)

/-- Page 5 displays 2.24 and 2.28. The oscillatory estimate bounds the
actual absolute smoothing transform whenever the frequency is above the turning point. -/
theorem smoothingG_norm_fourier_le (m : ℕ) {δ u : ℝ} {s : ℂ} {b : ℝ}
    (hδ : 0 < δ) (hu : 0 < u) (hσ : 0 < s.re) (hσ1 : s.re ≤ 1)
    (hτ : 0 < s.im) (hv : (m : ℝ) * (m + 1) < (s.im * δ / 2) ^ 2)
    (hb : 1 / Real.sqrt ((s.im * δ / 2) ^ 2 - (m : ℝ) * (m + 1)) +
      ((1 + δ) ^ (m + 1) - 1 + s.im * δ ^ 2 / 2) ≤ b) :
    ‖smoothingG m δ u s‖ ≤
      (((2 * m + 1).factorial : ℝ) / m.factorial * (Real.exp u + 1) /
        ((Real.exp u - 1) * δ ^ m)) * b / s.im ^ (m + 1) := by
  let C := (4 : ℝ) ^ m * m.factorial
  let W := ∫ t in (0 : ℝ)..1, weight m t
  let K := ((2 * m + 1).factorial : ℝ) / m.factorial
  have hC : 0 < C := by dsimp [C]; positivity
  have hW : 0 < W := weight_mass_pos m
  have hCW : C / W = K := by
    dsimp [C, W, K]
    rw [weight_mass, show (4 : ℝ) ^ m = 2 ^ (2 * m) by rw [pow_mul]; norm_num]
    field_simp
  have hE : 0 < Real.exp u - 1 := sub_pos.mpr (Real.one_lt_exp_iff.mpr hu)
  have hi := weight_iterated_norm (m := m) le_rfl hδ hσ hτ
  have hId (t : ℝ) : ((iteratedDeriv m (weight m) t : ℝ) : ℂ) =
      (C : ℂ) * (shiftedLegendreValue m t : ℂ) := by rw [weight_rodrigues]; push_cast [C]; rfl
  simp only [hId, mul_left_comm _ (C : ℂ), intervalIntegral.integral_const_mul, norm_mul,
    Complex.norm_real, Real.norm_eq_abs, abs_of_pos hC, mul_pow] at hi
  have hDiv : ‖weightTransform m δ s‖ ≤ K * b / (δ ^ m * s.im ^ m) := by
    have hRight := mul_le_mul_of_nonneg_left
      ((cpow_legendre_integral_norm_le m hδ hσ hσ1 hτ hv).trans hb) hC.le
    unfold weightTransform
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hW, ← hCW,
      div_mul_eq_mul_div, div_div]
    apply (le_div_iff₀ (by positivity)).mpr
    calc
      _ = δ ^ m * s.im ^ m * ‖∫ t in (0 : ℝ)..1, ((1 + δ * t : ℝ) : ℂ) ^ s * (weight m t : ℂ)‖ := by
        field_simp
      _ ≤ _ := hi.trans hRight
  have hNum : Real.exp (u * s.re) + 1 ≤ Real.exp u + 1 :=
    add_le_add (Real.exp_le_exp.mpr (by nlinarith)) le_rfl
  have hQ := (exp_quotient_norm_im (u := u) hτ).trans
    (div_le_div_of_nonneg_right hNum hτ.le)
  unfold smoothingG
  rw [norm_mul, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hE]
  have h := mul_le_mul ((div_le_div_iff_of_pos_right hE).mpr hQ) hDiv (norm_nonneg _)
    (by positivity : 0 ≤ (Real.exp u + 1) / s.im / (Real.exp u - 1))
  refine h.trans_eq ?_
  rw [pow_succ]
  change _ = K * (Real.exp u + 1) / ((Real.exp u - 1) * δ ^ m) * b / _
  field_simp

end LeanLab.KadiriLumley2014.Task834
