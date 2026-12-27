/-
Split of the sealed statement p04_principal_mean_square into three smaller leaves:
the principal-character window difference estimate at the first Perron term, the bound
comparing the two Perron terms, and the mean square estimate comparing the second Perron
term with the constant window sum. The assembly theorem p04_principal_mean_square_split
has the exact target statement and is proved from the three leaves without using the
target theorem. New file, no new definition, no existing statement changed.
AI wrote the Lean code. Goldbach is open.
-/
import LeanLab.BHP1997.SPLIT_P04_upper_slack

namespace LeanLab.BHP1997.DecompC165d
open Classical Complex Decomp132 DecompC165b
open MeasureTheory

/-- The square of the norm of a sum of three complex numbers is at most three times the sum
of the squares of their norms. PROVED. -/
private theorem p04_norm_add3_sq_le (a b c : ℂ) :
    ‖a + b + c‖ ^ 2 ≤ 3 * (‖a‖ ^ 2 + ‖b‖ ^ 2 + ‖c‖ ^ 2) := by
  have h := norm_add₃_le (a := a) (b := b) (c := c)
  have h0 := norm_nonneg (a + b + c)
  have ha := norm_nonneg a
  have hb := norm_nonneg b
  have hc := norm_nonneg c
  have hsq : ‖a + b + c‖ ^ 2 ≤ (‖a‖ + ‖b‖ + ‖c‖) ^ 2 := by
    rw [sq, sq]; exact mul_le_mul h h h0 (by positivity)
  nlinarith [sq_nonneg (‖a‖ - ‖b‖), sq_nonneg (‖b‖ - ‖c‖), sq_nonneg (‖a‖ - ‖c‖)]

/-- The pointwise triangle decomposition at the principal character. PROVED. -/
private theorem p04_pointwise_split (S W Hz M : ℂ) :
    ‖S - M‖ ^ 2 ≤ 3 * (‖S - W‖ ^ 2 + ‖W - Hz‖ ^ 2 + ‖Hz - M‖ ^ 2) := by
  have hdec : S - M = (S - W) + (W - Hz) + (Hz - M) := by ring
  rw [hdec]
  exact p04_norm_add3_sq_le (S - W) (W - Hz) (Hz - M)

/-- The summand of the target is the window sum of the coefficient minus the principal
character times the window sum of the constant term. PROVED. -/
private theorem p04_window_sum_sub (b : ℝ → ℕ → ℝ) (v ε x : ℝ) {q : ℕ}
    (χ : DirichletCharacter ℂ q) (s : Finset ℕ) :
    ∑ m ∈ s, ((b x m : ℂ) * χ (m : ZMod q) -
        Thm2.delta χ * v / Real.log (x ^ (11 / 20 + ε))) =
      (∑ m ∈ s, (b x m : ℂ) * χ (m : ZMod q)) -
        Thm2.delta χ * ∑ m ∈ s, ((v / Real.log (x ^ (11 / 20 + ε)) : ℝ) : ℂ) := by
  rw [Finset.sum_sub_distrib, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun _ _ => ?_
  push_cast
  ring

/-- LEAF: the display 5.18 principal-character window difference estimate: the integral over
the window of the squared norm of the window sum of the normalized coefficient minus the
first Perron integral is bounded by C (q Q)^2 Y (log x)^(-A), with its integrability clause. -/
theorem p04_principal_518
    {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1 / 10 ^ 8) (v : ℝ) {D : ℝ → ℕ → ℝ} {c K : ℝ}
    (hc : 0 < c) (hDc : ∀ x m, c ≤ D x m)
    (hDLip : ∀ x : ℝ, ∀ m ∈ rightInterval ε x, ∀ m' ∈ rightInterval ε x,
      |D x m - D x m'| ≤ K * |(m : ℝ) - m'| / x ^ (11 / 20 + ε)) :
    ∀ A : ℝ, 0 < A → ∃ C : ℝ, ∀ x : ℝ, C ≤ x → ∀ q : ℕ,
      1 ≤ q → q ≤ sieveQ ε x →
      ∀ z : ℝ, (q * sieveQ ε x : ℝ) / (6 * x ^ (11 / 20 + ε)) ≤ z →
        z ≤ 6 * q * sieveQ ε x / x ^ (11 / 20 + ε) →
        let G : ℂ → ℂ := fun s =>
          ∑ m ∈ rightInterval ε x,
            (upperNormCoeff ε (fun x m => v / D x m) x m : ℂ) *
              (1 : DirichletCharacter ℂ q) (m : ZMod q) / (m : ℂ) ^ s
        let W : ℝ → ℂ := fun y =>
          ((2 * Real.pi : ℝ) : ℂ)⁻¹ *
            ∫ t in (-Real.exp (Real.log x ^ (1 / 3 : ℝ)))..(Real.exp (Real.log x ^ (1 / 3 : ℝ))),
              G ((1 / 2 : ℂ) + (t : ℂ) * I) *
                ((((y + y * z : ℝ)) : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I) -
                  (y : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)) / ((1 / 2 : ℂ) + (t : ℂ) * I)
        IntervalIntegrable (fun y =>
          ‖(∑ m ∈ (rightInterval ε x).filter
              (fun m : ℕ => y ≤ (m : ℝ) ∧ (m : ℝ) ≤ y + y * z),
            (upperNormCoeff ε (fun x m => v / D x m) x m : ℂ) *
              (1 : DirichletCharacter ℂ q) (m : ZMod q)) - W y‖ ^ 2) volume
          (x ^ (11 / 20 + ε) / 2) (3 * x ^ (11 / 20 + ε)) ∧
        ∫ y in (x ^ (11 / 20 + ε) / 2)..(3 * x ^ (11 / 20 + ε)),
          ‖(∑ m ∈ (rightInterval ε x).filter
              (fun m : ℕ => y ≤ (m : ℝ) ∧ (m : ℝ) ≤ y + y * z),
            (upperNormCoeff ε (fun x m => v / D x m) x m : ℂ) *
              (1 : DirichletCharacter ℂ q) (m : ZMod q)) - W y‖ ^ 2 ≤
          C * ((q : ℝ) * sieveQ ε x) ^ 2 * x ^ (11 / 20 + ε) * Real.log x ^ (-A) := by
  sorry




/-- The complex power of a product of two positive reals splits multiplicatively. -/
private theorem p04_cpow_mul_real_p523 {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (s : ℂ) :
    ((a * b : ℝ) : ℂ) ^ s = (a : ℂ) ^ s * (b : ℂ) ^ s := by
  have hca : (a : ℝ) ≠ 0 := ne_of_gt ha
  have hcb : (b : ℝ) ≠ 0 := ne_of_gt hb
  have hab : (a * b : ℝ) ≠ 0 := by positivity
  have hCa : (a : ℂ) ≠ 0 := by exact_mod_cast hca
  have hCb : (b : ℂ) ≠ 0 := by exact_mod_cast hcb
  have hCab : ((a * b : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hab
  rw [Complex.cpow_def, Complex.cpow_def, Complex.cpow_def, if_neg hCab, if_neg hCa, if_neg hCb]
  rw [← Complex.ofReal_log ha.le, ← Complex.ofReal_log hb.le,
    ← Complex.ofReal_log (mul_pos ha hb).le, Real.log_mul hca hcb]
  push_cast
  rw [add_mul, Complex.exp_add]

/-- The modulus of a positive real raised to a complex power. -/
private theorem p04_cpow_pos_norm_p523 {y : ℝ} (hy : 0 < y) (s : ℂ) :
    ‖(y : ℂ) ^ s‖ = Real.exp (Complex.re s * Real.log y) := by
  have hy0 : (y : ℂ) ≠ 0 := by exact_mod_cast ne_of_gt hy
  rw [Complex.cpow_def, if_neg hy0, ← Complex.ofReal_log hy.le, Complex.norm_exp,
    Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, mul_comm]

/-- A positive real to a power with real part one half has squared modulus `y`. -/
private theorem p04_cpow_pos_norm_sq_p523 {y : ℝ} (hy : 0 < y) {s : ℂ} (hs : Complex.re s = 1 / 2) :
    ‖(y : ℂ) ^ s‖ ^ 2 = y := by
  rw [p04_cpow_pos_norm_p523 hy s, hs, pow_two]
  have h1 : (1 / 2 : ℝ) * Real.log y + (1 / 2 : ℝ) * Real.log y = Real.log y := by ring
  rw [← Real.exp_add, h1, Real.exp_log hy]

/-- Continuity of a nonnegative continuous real function raised to a fixed complex power with
positive real part. -/
private theorem p04_cont_cpow_pos_p523 (w : ℂ) (hw : 0 < Complex.re w) {f : ℝ → ℝ}
    (hf : Continuous f) {s : Set ℝ} (hfpos : ∀ x ∈ s, 0 ≤ f x) :
    ContinuousOn (fun x => ((f x : ℝ) : ℂ) ^ w) s := by
  have h2 : ContinuousOn (fun z : ℂ => z ^ w) {z : ℂ | 0 ≤ z.re} := by
    intro z hz
    exact (Complex.continuousAt_cpow_const_of_re_pos (Or.inl hz) hw).continuousWithinAt
  exact h2.comp' (continuous_ofReal.comp_continuousOn hf.continuousOn)
    (fun x hx => by
      show (0 : ℝ) ≤ (Complex.ofReal (f x)).re
      simpa using hfpos x hx)

/-- Parameter continuity of an interval integral with an integrable dominating bound. -/
private theorem p04_cont_int_p523 {T a b : ℝ} (hT : -T ≤ T) (F : ℝ → ℝ → ℂ) (bound : ℝ → ℝ)
    (hbnd : ∀ y ∈ Set.Icc a b, ∀ t, ‖F y t‖ ≤ bound t)
    (hintF : ∀ y ∈ Set.Icc a b, IntervalIntegrable (fun t => F y t) volume (-T) T)
    (hbndint : IntervalIntegrable bound volume (-T) T)
    (hc : ∀ t : ℝ, ContinuousOn (fun y => F y t) (Set.Icc a b)) :
    ContinuousOn (fun y => ∫ t in (-T)..T, F y t) (Set.Icc a b) := by
  have hle : (-T : ℝ) ≤ T := hT
  simp only [intervalIntegral.integral_of_le hle]
  refine MeasureTheory.continuousOn_of_dominated (bound := bound) ?_ ?_ ?_ ?_
  · intro y hy
    exact (hintF y hy).aestronglyMeasurable
  · intro y hy
    exact Filter.Eventually.of_forall fun t => hbnd y hy t
  · rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hle] at hbndint
    exact hbndint
  · exact Filter.Eventually.of_forall hc

/-- A positive real is nonzero as a complex number. -/
private theorem p04_cne_of_pos_p523 {y : ℝ} (hy : 0 < y) : ((y : ℝ) : ℂ) ≠ 0 := by
  intro h
  have : y = 0 := by exact_mod_cast h
  linarith

/-- Continuity in the exponent of a fixed nonzero base to a varying complex power. -/
private theorem p04_cont_cpow_base_p523 (w : ℂ) (hw : w ≠ 0) {σ : ℝ → ℂ} (hσ : Continuous σ) :
    Continuous (fun t => w ^ σ t) := by
  have h : (fun t => w ^ σ t) = fun t => Complex.exp (Complex.log w * σ t) := by
    funext t; rw [Complex.cpow_def, if_neg hw]
  rw [h]
  exact (continuous_exp.comp (continuous_const.mul hσ))

/-- The Taylor remainder of the truncated Perron kernel: the bracket in `W - z H`. -/
private theorem p04_bracket_le_p523 {s : ℂ} (hsre : Complex.re s = 1 / 2) (hs0 : s ≠ 0) (t z : ℝ)
    (hsn : ‖s - 1‖ ≤ 1 / 2 + |t|) (hz : 0 < z)
    (hsmall : (1 / 2 + |t|) * Real.log (1 + z) ≤ 1) :
    ‖(((1 + z : ℝ) : ℂ) ^ s - 1) / s - z‖ ≤ 2 * (1 / 2 + |t|) * z ^ 2 := by
  have hz1 : (1 : ℝ) < 1 + z := by linarith
  have hle1 : (1 : ℝ) ≤ 1 + z := le_of_lt hz1
  have hsm1 : s - 1 ≠ 0 := by
    intro h
    have hre : Complex.re (s - 1) = 0 := by rw [h]; simp
    rw [Complex.sub_re, hsre] at hre
    norm_num at hre
  have hpowcont : ContinuousOn (fun r : ℝ => ((r : ℝ) : ℂ) ^ (s - 1)) (Set.Icc 1 (1 + z)) := by
    intro y hy
    have hy0 : (y : ℝ) ≠ 0 := by have := hy.1; linarith
    exact ((hasDerivAt_ofReal_cpow_const hy0 hsm1).continuousAt).continuousWithinAt
  have hint : IntervalIntegrable (fun r : ℝ => ((r : ℝ) : ℂ) ^ (s - 1)) volume 1 (1 + z) :=
    ContinuousOn.intervalIntegrable_of_Icc hle1 hpowcont
  have hder : ∀ u ∈ Set.Ioo (1 : ℝ) (1 + z),
      HasDerivAt (fun r : ℝ => ((r : ℝ) : ℂ) ^ s / s) (((u : ℝ) : ℂ) ^ (s - 1)) u := by
    intro u hu
    have hu1 : (1 : ℝ) < u := hu.1
    have hu0 : (u : ℝ) ≠ 0 := ne_of_gt (by linarith)
    have h1 := hasDerivAt_ofReal_cpow_const hu0 hs0
    have h2 : HasDerivAt (fun r : ℝ => ((r : ℝ) : ℂ) ^ s / s) (s⁻¹ * (s * ((u : ℝ) : ℂ) ^ (s - 1))) u := by
      simpa only [div_eq_inv_mul] using h1.const_mul s⁻¹
    simpa only [← mul_assoc, inv_mul_cancel₀ hs0, one_mul] using h2
  have hcont : ContinuousOn (fun r : ℝ => ((r : ℝ) : ℂ) ^ s / s) (Set.Icc 1 (1 + z)) := by
    refine ContinuousOn.mul ?_ continuousOn_const
    exact p04_cont_cpow_pos_p523 s (by rw [hsre]; norm_num) continuous_id
      (fun x hx => le_trans (by norm_num : (0 : ℝ) ≤ 1) (Set.mem_Icc.mp hx).1)
  have hftc : ∫ u in 1..(1 + z), ((u : ℝ) : ℂ) ^ (s - 1) =
      (((1 + z : ℝ) : ℂ) ^ s / s) - ((1 : ℝ) : ℂ) ^ s / s :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hle1 hcont hder hint
  have hint1 : IntervalIntegrable (fun _ : ℝ => (1 : ℂ)) volume 1 (1 + z) :=
    ContinuousOn.intervalIntegrable_of_Icc hle1 continuousOn_const
  have hintsub : IntervalIntegrable
      (fun u : ℝ => ((u : ℝ) : ℂ) ^ (s - 1) - 1) volume 1 (1 + z) := hint.sub hint1
  have hsplit : (((1 + z : ℝ) : ℂ) ^ s - 1) / s - z =
      ∫ u in 1..(1 + z), (((u : ℝ) : ℂ) ^ (s - 1) - 1) := by
    rw [intervalIntegral.integral_sub hint hint1, hftc, intervalIntegral.integral_const]
    have h1c : ((1 : ℝ) : ℂ) ^ s = 1 := by simp
    rw [h1c]
    have hconst : (1 + z - 1 : ℝ) • (1 : ℂ) = ((z : ℝ) : ℂ) := by
      rw [add_sub_cancel_left]
      simp [Complex.real_smul]
    rw [hconst]
    simp only [div_eq_mul_inv]
    ring
  have hpt : ∀ u ∈ Set.Icc 1 (1 + z), ‖((u : ℝ) : ℂ) ^ (s - 1) - 1‖ ≤ 2 * (1 / 2 + |t|) * Real.log (1 + z) := by
    intro u hu
    have hu1 : (1 : ℝ) ≤ u := hu.1
    have hule : Real.log u ≤ Real.log (1 + z) := Real.log_le_log (by linarith) hu.2
    have hu0 : ((u : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (by linarith : (u : ℝ) ≠ 0)
    have hexp : ((u : ℝ) : ℂ) ^ (s - 1) = Complex.exp (((Real.log u : ℝ) : ℂ) * (s - 1)) := by
      rw [Complex.cpow_def, if_neg hu0, ← Complex.ofReal_log (by linarith : (0 : ℝ) ≤ u)]
    have hnorm : ‖((Real.log u : ℝ) : ℂ) * (s - 1)‖ ≤ 1 := by
      rw [Complex.norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.log_nonneg hu1)]
      calc
        Real.log u * ‖s - 1‖ ≤ Real.log (1 + z) * (1 / 2 + |t|) :=
            mul_le_mul hule hsn (by positivity) (Real.log_nonneg (by linarith))
        _ ≤ 1 := by rw [mul_comm]; exact hsmall
    rw [hexp]
    have h1 := Complex.norm_exp_sub_one_le (x := ((Real.log u : ℝ) : ℂ) * (s - 1)) hnorm
    rw [Complex.norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.log_nonneg hu1)] at h1
    calc
      ‖Complex.exp (((Real.log u : ℝ) : ℂ) * (s - 1)) - 1‖ ≤ 2 * (Real.log u * ‖s - 1‖) := h1
      _ ≤ 2 * (1 / 2 + |t|) * Real.log (1 + z) := by
        have hmul : Real.log u * ‖s - 1‖ ≤ Real.log (1 + z) * (1 / 2 + |t|) :=
          mul_le_mul hule hsn (by positivity) (Real.log_nonneg (by linarith))
        nlinarith
  rw [hsplit]
  refine le_trans (intervalIntegral.norm_integral_le_integral_norm hle1) ?_
  calc
    ∫ u in 1..(1 + z), ‖((u : ℝ) : ℂ) ^ (s - 1) - 1‖
      ≤ ∫ u in 1..(1 + z), (2 * (1 / 2 + |t|) * Real.log (1 + z) : ℝ) :=
        intervalIntegral.integral_mono_on hle1
          (ContinuousOn.intervalIntegrable_of_Icc hle1 ((hpowcont.sub continuousOn_const).norm))
          (ContinuousOn.intervalIntegrable_of_Icc hle1 continuousOn_const) hpt
    _ = 2 * (1 / 2 + |t|) * Real.log (1 + z) * z := by
      rw [intervalIntegral.integral_const, smul_eq_mul]
      ring
    _ ≤ 2 * (1 / 2 + |t|) * (z * z) := by
      have hlogz : Real.log (1 + z) * z ≤ z * z :=
        mul_le_mul_of_nonneg_right
          (show Real.log (1 + z) ≤ z by
            linarith [Real.log_le_sub_one_of_pos (show (0 : ℝ) < 1 + z by linarith)]) hz.le
      calc
        2 * (1 / 2 + |t|) * Real.log (1 + z) * z = 2 * (1 / 2 + |t|) * (Real.log (1 + z) * z) := by ring
        _ ≤ 2 * (1 / 2 + |t|) * (z * z) := mul_le_mul_of_nonneg_left hlogz (by positivity)
    _ = 2 * (1 / 2 + |t|) * z ^ 2 := by ring

/-- The integral of the identity over an interval `[a, b]`. -/
private theorem p04_integral_id_p523 {a b : ℝ} (hab : a ≤ b) :
    ∫ y in a..b, y = b ^ 2 / 2 - a ^ 2 / 2 := by
  have hcont : ContinuousOn (fun y : ℝ => y ^ 2 / 2) (Set.Icc a b) := by
    fun_prop
  have hint : IntervalIntegrable (fun y : ℝ => y) volume a b :=
    (continuous_id).intervalIntegrable a b
  refine intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab hcont ?_ hint
  intro y hy
  have h1 : HasDerivAt (fun y : ℝ => y ^ 2 / 2) ((2 * y ^ (2 - 1 : ℕ)) * 1 / 2) y :=
    ((hasDerivAt_id y).pow 2).div_const 2
  simpa using h1

/-- Core estimate for display 5.23 (chat tag `_p523`): with `Wf` the first Perron integral and `Hf`
the second one, the mean square of `Wf y - z * Hf y` over `[Y/2, 3 Y]` is bounded by a constant
times `GB ^ 2 * Y ^ 2 * z ^ 4 * (T + T ^ 2) ^ 2`, where `GB` bounds `‖G‖` on the line. -/
private theorem p04_523_core_p523 {T Y z GB : ℝ} (hT : 0 < T) (hY : 2 ≤ Y) (hz : 0 < z)
    (hz1 : z ≤ 1) (Gv : ℝ → ℂ) (hscont : Continuous Gv) (hGB : ∀ t, ‖Gv t‖ ≤ GB) (hGB0 : 0 ≤ GB)
    (σ : ℝ → ℂ) (hsre : ∀ t, Complex.re (σ t) = 1 / 2) (hs0 : ∀ t, σ t ≠ 0)
    (hsn : ∀ t, ‖σ t - 1‖ ≤ 1 / 2 + |t|) (hscontσ : Continuous σ)
    (hsmall : (1 / 2 + T) * Real.log (1 + z) ≤ 1)
    (Wf Hf : ℝ → ℂ)
    (hWf : ∀ y, Wf y = ((2 * Real.pi : ℝ) : ℂ)⁻¹ *
      ∫ t in (-T)..T, Gv t * ((((y + y * z : ℝ)) : ℂ) ^ σ t - (y : ℂ) ^ σ t) / σ t)
    (hHf : ∀ y, Hf y = ((2 * Real.pi : ℝ) : ℂ)⁻¹ * ∫ t in (-T)..T, Gv t * (y : ℂ) ^ σ t) :
    IntervalIntegrable (fun y => ‖Wf y - z * Hf y‖ ^ 2) volume (Y / 2) (3 * Y) ∧
      ∫ y in (Y / 2)..(3 * Y), ‖Wf y - z * Hf y‖ ^ 2 ≤ 5 * GB ^ 2 * Y ^ 2 * z ^ 4 * (T + T ^ 2) ^ 2 := by
  have hT0 : -T ≤ T := by linarith
  have hab : Y / 2 ≤ 3 * Y := by linarith
  have hy1 : ∀ y ∈ Set.Icc (Y / 2) (3 * Y), 1 ≤ y := by
    intro y hy; have := hy.1; linarith
  have hy3 : ∀ y ∈ Set.Icc (Y / 2) (3 * Y), y ≤ 3 * Y := fun y hy => hy.2
  have hconty : ∀ t : ℝ, ContinuousOn (fun y : ℝ => ((y : ℝ) : ℂ) ^ σ t) (Set.Icc (Y / 2) (3 * Y)) :=
    fun t => p04_cont_cpow_pos_p523 (σ t) (by rw [hsre t]; norm_num) continuous_id
      (fun y hy => le_trans (by norm_num : (0 : ℝ) ≤ 1) (hy1 y hy))
  have hcontyz : ∀ t : ℝ, ContinuousOn (fun y : ℝ => ((y + y * z : ℝ) : ℂ) ^ σ t)
      (Set.Icc (Y / 2) (3 * Y)) :=
    fun t => p04_cont_cpow_pos_p523 (σ t) (by rw [hsre t]; norm_num)
      (by fun_prop : Continuous (fun y : ℝ => y + y * z)) (fun y hy => by
        have hyz0 : 0 ≤ y * z := mul_nonneg (le_trans (by norm_num : (0 : ℝ) ≤ 1) (hy1 y hy)) hz.le
        exact le_trans (by norm_num : (0 : ℝ) ≤ 1) (by linarith [hy1 y hy, hyz0]))
  have hFwc : ∀ t : ℝ, ContinuousOn
      (fun y : ℝ => Gv t * ((((y + y * z : ℝ)) : ℂ) ^ σ t - ((y : ℝ) : ℂ) ^ σ t) / σ t)
      (Set.Icc (Y / 2) (3 * Y)) := by
    intro t
    exact ContinuousOn.div (continuousOn_const.mul ((hcontyz t).sub (hconty t))) continuousOn_const
      (fun y _ => hs0 t)
  have hHfc : ∀ t : ℝ, ContinuousOn (fun y : ℝ => Gv t * ((y : ℝ) : ℂ) ^ σ t)
      (Set.Icc (Y / 2) (3 * Y)) := fun t => continuousOn_const.mul (hconty t)
  have hnormpow : ∀ u : ℝ, 1 ≤ u → u ≤ 6 * Y → ∀ t : ℝ, ‖((u : ℝ) : ℂ) ^ σ t‖ ≤ 6 * Y := by
    intro u hu1 hu6 t
    calc
      ‖((u : ℝ) : ℂ) ^ σ t‖ = Real.exp ((1 / 2 : ℝ) * Real.log u) := by
          rw [p04_cpow_pos_norm_p523 (by linarith : 0 < u) (σ t), hsre t]
      _ ≤ Real.exp (Real.log u) := by
          apply Real.exp_le_exp.mpr
          have : 0 ≤ Real.log u := Real.log_nonneg hu1
          linarith
      _ = u := Real.exp_log (by linarith)
      _ ≤ 6 * Y := hu6
  have hinvσ : ∀ t : ℝ, (‖σ t‖)⁻¹ ≤ 2 := by
    intro t
    have h1 : (1 / 2 : ℝ) ≤ ‖σ t‖ := by
      have := Complex.abs_re_le_norm (σ t)
      rw [hsre t] at this
      linarith
    rw [← one_div, div_le_iff₀ (norm_pos_iff.mpr (hs0 t))]
    linarith
  have hFwbnd : ∀ y ∈ Set.Icc (Y / 2) (3 * Y), ∀ t : ℝ,
      ‖Gv t * ((((y + y * z : ℝ)) : ℂ) ^ σ t - ((y : ℝ) : ℂ) ^ σ t) / σ t‖ ≤ 24 * GB * Y := by
    intro y hy t
    have hyz0 : 0 ≤ y * z := mul_nonneg (le_trans (by norm_num : (0 : ℝ) ≤ 1) (hy1 y hy)) hz.le
    have hy6 : y ≤ 6 * Y := by linarith [hy3 y hy]
    have hyz6 : y + y * z ≤ 6 * Y := by
      have hy3' : y ≤ 3 * Y := hy3 y hy
      have h1 : y * z ≤ (3 * Y) * z := mul_le_mul_of_nonneg_right hy3' hz.le
      nlinarith
    have hyz1 : 1 ≤ y + y * z := by
      have hy0 : (0 : ℝ) ≤ y := le_trans (by norm_num : (0 : ℝ) ≤ 1) (hy1 y hy)
      linarith [hy1 y hy, mul_nonneg hy0 hz.le]
    have e1 : ‖Gv t‖ * (‖(((y + y * z : ℝ)) : ℂ) ^ σ t - ((y : ℝ) : ℂ) ^ σ t‖)
        ≤ GB * (6 * Y + 6 * Y) := by
      calc
        ‖Gv t‖ * ‖(((y + y * z : ℝ)) : ℂ) ^ σ t - ((y : ℝ) : ℂ) ^ σ t‖
          ≤ ‖Gv t‖ * (‖(((y + y * z : ℝ)) : ℂ) ^ σ t‖ + ‖((y : ℝ) : ℂ) ^ σ t‖) :=
            mul_le_mul_of_nonneg_left (norm_sub_le _ _) (norm_nonneg _)
        _ ≤ GB * (‖(((y + y * z : ℝ)) : ℂ) ^ σ t‖ + ‖((y : ℝ) : ℂ) ^ σ t‖) :=
            mul_le_mul_of_nonneg_right (hGB t) (by positivity)
        _ ≤ GB * (6 * Y + 6 * Y) :=
            mul_le_mul_of_nonneg_left
              (add_le_add (hnormpow (y + y * z) hyz1 hyz6 t) (hnormpow y (hy1 y hy) hy6 t))
              hGB0
    calc
      ‖Gv t * ((((y + y * z : ℝ)) : ℂ) ^ σ t - ((y : ℝ) : ℂ) ^ σ t) / σ t‖
        = ‖Gv t‖ * ‖(((y + y * z : ℝ)) : ℂ) ^ σ t - ((y : ℝ) : ℂ) ^ σ t‖ * ‖σ t‖⁻¹ := by
          rw [norm_div, norm_mul, div_eq_mul_inv]
      _ ≤ (GB * (6 * Y + 6 * Y)) * 2 := by
          have h2 : ‖Gv t‖ * ‖(((y + y * z : ℝ)) : ℂ) ^ σ t - ((y : ℝ) : ℂ) ^ σ t‖ * ‖σ t‖⁻¹
              ≤ (GB * (6 * Y + 6 * Y)) * ‖σ t‖⁻¹ :=
            mul_le_mul_of_nonneg_right e1 (by positivity)
          exact le_trans h2 (mul_le_mul_of_nonneg_left (hinvσ t)
                (mul_nonneg hGB0 (by positivity : (0 : ℝ) ≤ 6 * Y + 6 * Y)))
      _ = 24 * GB * Y := by ring
  have hHfbnd : ∀ y ∈ Set.Icc (Y / 2) (3 * Y), ∀ t : ℝ, ‖Gv t * ((y : ℝ) : ℂ) ^ σ t‖ ≤ 6 * GB * Y := by
    intro y hy t
    have hy6 : y ≤ 6 * Y := by linarith [hy3 y hy]
    rw [norm_mul]
    calc
      ‖Gv t‖ * ‖((y : ℝ) : ℂ) ^ σ t‖ ≤ GB * (6 * Y) :=
        mul_le_mul (hGB t) (hnormpow y (hy1 y hy) hy6 t) (by positivity) hGB0
      _ = 6 * GB * Y := by ring
  have hFwint : ∀ y ∈ Set.Icc (Y / 2) (3 * Y), IntervalIntegrable
      (fun t => Gv t * ((((y + y * z : ℝ)) : ℂ) ^ σ t - ((y : ℝ) : ℂ) ^ σ t) / σ t) volume (-T) T := by
    intro y hy
    refine Continuous.intervalIntegrable ?_ (-T) T
    have hyz0 : (0 : ℝ) < y + y * z := by
      have : 0 ≤ y * z := mul_nonneg (le_trans (by norm_num : (0 : ℝ) ≤ 1) (hy1 y hy)) hz.le
      linarith [hy1 y hy]
    have hcontW : Continuous
        (fun t => Gv t * ((((y + y * z : ℝ)) : ℂ) ^ σ t - ((y : ℝ) : ℂ) ^ σ t) / σ t) :=
      (hscont.mul ((p04_cont_cpow_base_p523 _ (p04_cne_of_pos_p523 hyz0) hscontσ).sub
        (p04_cont_cpow_base_p523 _ (p04_cne_of_pos_p523 (lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1)
          (hy1 y hy))) hscontσ))).div hscontσ (fun t => hs0 t)
    exact hcontW
  have hFhint : ∀ y ∈ Set.Icc (Y / 2) (3 * Y), IntervalIntegrable (fun t => Gv t * ((y : ℝ) : ℂ) ^ σ t)
      volume (-T) T := fun y hy => (hscont.mul (p04_cont_cpow_base_p523 _
        (p04_cne_of_pos_p523 (lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1) (hy1 y hy))) hscontσ)).intervalIntegrable (-T) T
  have hWc : ContinuousOn (fun y => ∫ t in (-T)..T,
      Gv t * ((((y + y * z : ℝ)) : ℂ) ^ σ t - ((y : ℝ) : ℂ) ^ σ t) / σ t) (Set.Icc (Y / 2) (3 * Y)) :=
    p04_cont_int_p523 (a := Y / 2) (b := 3 * Y) hT0 _ (fun _ => 24 * GB * Y) hFwbnd hFwint
      (continuous_const.intervalIntegrable (-T) T) hFwc
  have hHc : ContinuousOn (fun y => ∫ t in (-T)..T, Gv t * ((y : ℝ) : ℂ) ^ σ t)
      (Set.Icc (Y / 2) (3 * Y)) :=
    p04_cont_int_p523 (a := Y / 2) (b := 3 * Y) hT0 _ (fun _ => 6 * GB * Y) hHfbnd hFhint
      (continuous_const.intervalIntegrable (-T) T) hHfc
  have hintclause : IntervalIntegrable (fun y => ‖Wf y - z * Hf y‖ ^ 2) volume (Y / 2) (3 * Y) := by
    have hW : ContinuousOn Wf (Set.Icc (Y / 2) (3 * Y)) :=
      (hWc.const_mul ((2 * Real.pi : ℝ) : ℂ)⁻¹).congr (fun x _ => hWf x)
    have hH : ContinuousOn Hf (Set.Icc (Y / 2) (3 * Y)) :=
      (hHc.const_mul ((2 * Real.pi : ℝ) : ℂ)⁻¹).congr (fun x _ => hHf x)
    exact ContinuousOn.intervalIntegrable_of_Icc hab (((hW.sub (hH.const_mul z)).norm).pow 2)
  refine ⟨hintclause, ?_⟩
  have hident : ∀ y : ℝ, 0 < y →
      Wf y - z * Hf y = ((2 * Real.pi : ℝ) : ℂ)⁻¹ *
        ∫ t in (-T)..T, Gv t * ((y : ℝ) : ℂ) ^ σ t * ((((1 + z : ℝ) : ℂ) ^ σ t - 1) / σ t - z) := by
    intro y hy
    have hFw : IntervalIntegrable
        (fun t => Gv t * ((((y + y * z : ℝ)) : ℂ) ^ σ t - ((y : ℝ) : ℂ) ^ σ t) / σ t) volume (-T) T :=
      Continuous.intervalIntegrable
        (Continuous.div
          (hscont.mul ((p04_cont_cpow_base_p523 _
            (p04_cne_of_pos_p523 (show (0 : ℝ) < y + y * z by
              have : 0 ≤ y * z := mul_nonneg hy.le hz.le; linarith)) hscontσ).sub
            (p04_cont_cpow_base_p523 _ (p04_cne_of_pos_p523 hy) hscontσ)))
          hscontσ (fun t => hs0 t)) (-T) T
    have hFh : IntervalIntegrable (fun t => Gv t * ((y : ℝ) : ℂ) ^ σ t) volume (-T) T :=
      (hscont.mul (p04_cont_cpow_base_p523 _ (p04_cne_of_pos_p523 hy) hscontσ)).intervalIntegrable (-T) T
    have hFhz : IntervalIntegrable (fun t => z * (Gv t * ((y : ℝ) : ℂ) ^ σ t)) volume (-T) T :=
      (continuous_const.mul (hscont.mul (p04_cont_cpow_base_p523 _ (p04_cne_of_pos_p523 hy) hscontσ))).intervalIntegrable (-T) T
    rw [hWf y, hHf y]
    have e1 : z * (((2 * Real.pi : ℝ) : ℂ)⁻¹ *
        ∫ t in (-T)..T, Gv t * ((y : ℝ) : ℂ) ^ σ t) =
        ((2 * Real.pi : ℝ) : ℂ)⁻¹ * ∫ t in (-T)..T, z * (Gv t * ((y : ℝ) : ℂ) ^ σ t) := by
      rw [intervalIntegral.integral_const_mul]; ring
    rw [e1, ← mul_sub, ← intervalIntegral.integral_sub hFw hFhz]
    congr 1
    refine intervalIntegral.integral_congr (fun t ht => ?_)
    have hprod : (((y + y * z : ℝ)) : ℂ) ^ σ t = ((y : ℝ) : ℂ) ^ σ t * (((1 + z : ℝ)) : ℂ) ^ σ t := by
      have : (y + y * z : ℝ) = y * (1 + z) := by ring
      rw [this]
      exact p04_cpow_mul_real_p523 hy (by linarith) (σ t)
    rw [hprod]
    simp only [div_eq_mul_inv]
    ring
  have hbr : ∀ t : ℝ, |t| ≤ T →
      ‖(((1 + z : ℝ) : ℂ) ^ σ t - 1) / σ t - z‖ ≤ 2 * (1 / 2 + |t|) * z ^ 2 := by
    intro t ht
    refine p04_bracket_le_p523 (hsre t) (hs0 t) t z (hsn t) hz ?_
    have hlog : 0 ≤ Real.log (1 + z) := Real.log_nonneg (by linarith)
    have habs : 1 / 2 + |t| ≤ 1 / 2 + T := by gcongr
    calc
      (1 / 2 + |t|) * Real.log (1 + z) ≤ (1 / 2 + T) * Real.log (1 + z) :=
          mul_le_mul_of_nonneg_right habs hlog
      _ ≤ 1 := hsmall
  have hest : ∀ y ∈ Set.Icc (Y / 2) (3 * Y),
      ‖Wf y - z * Hf y‖ ^ 2 ≤ GB ^ 2 * y * z ^ 4 * (T + T ^ 2) ^ 2 := by
    intro y hy
    have hy1' : 1 ≤ y := hy1 y hy
    have hypos : 0 < y := by linarith
    have hny : ∀ t : ℝ, ‖((y : ℝ) : ℂ) ^ σ t‖ ^ 2 = y :=
      fun t => p04_cpow_pos_norm_sq_p523 hypos (hsre t)
    have hneq : ∀ t : ℝ, ‖((y : ℝ) : ℂ) ^ σ t‖ = ‖((y : ℝ) : ℂ) ^ σ 0‖ := by
      intro t
      have hA : ‖((y : ℝ) : ℂ) ^ σ t‖ = Real.sqrt y := by
        calc
          ‖((y : ℝ) : ℂ) ^ σ t‖ = Real.sqrt (‖((y : ℝ) : ℂ) ^ σ t‖ ^ 2) :=
            (Real.sqrt_sq (norm_nonneg _)).symm
          _ = Real.sqrt y := by rw [hny t]
      have hB : ‖((y : ℝ) : ℂ) ^ σ 0‖ = Real.sqrt y := by
        calc
          ‖((y : ℝ) : ℂ) ^ σ 0‖ = Real.sqrt (‖((y : ℝ) : ℂ) ^ σ 0‖ ^ 2) :=
            (Real.sqrt_sq (norm_nonneg _)).symm
          _ = Real.sqrt y := by rw [hny 0]
      rw [hA, hB]
    have hzpos : (0 : ℝ) < 1 + z := by linarith
    have hcontB : Continuous
        (fun t => Gv t * ((y : ℝ) : ℂ) ^ σ t * ((((1 + z : ℝ) : ℂ) ^ σ t - 1) / σ t - z)) :=
      Continuous.mul (Continuous.mul hscont (p04_cont_cpow_base_p523 _ (p04_cne_of_pos_p523 hypos) hscontσ))
        (Continuous.sub
          (Continuous.div (Continuous.sub (p04_cont_cpow_base_p523 _ (p04_cne_of_pos_p523 hzpos) hscontσ)
            continuous_const) hscontσ (fun t => hs0 t)) continuous_const)
    have hpt : ∀ t : ℝ, |t| ≤ T →
        ‖Gv t * ((y : ℝ) : ℂ) ^ σ t * ((((1 + z : ℝ) : ℂ) ^ σ t - 1) / σ t - z)‖ ≤
          ‖((y : ℝ) : ℂ) ^ σ 0‖ * (GB * z ^ 2 * (2 * (1 / 2 + T))) := by
      intro t hbt
      have hb : ‖(((1 + z : ℝ) : ℂ) ^ σ t - 1) / σ t - z‖ ≤ 2 * (1 / 2 + |t|) * z ^ 2 := hbr t hbt
      have hwn : 0 ≤ ‖((y : ℝ) : ℂ) ^ σ 0‖ := norm_nonneg _
      have hz2 : 0 ≤ z ^ 2 := sq_nonneg z
      have h1 : 2 * (1 / 2 + |t|) ≤ 2 * (1 / 2 + T) :=
        mul_le_mul_of_nonneg_left (add_le_add_right hbt (1 / 2)) (by norm_num)
      calc
        ‖Gv t * ((y : ℝ) : ℂ) ^ σ t * ((((1 + z : ℝ) : ℂ) ^ σ t - 1) / σ t - z)‖
            = ‖Gv t‖ * ‖((y : ℝ) : ℂ) ^ σ t‖ *
                ‖(((1 + z : ℝ) : ℂ) ^ σ t - 1) / σ t - z‖ := by
              rw [norm_mul, norm_mul]
        _ = ‖Gv t‖ * ‖((y : ℝ) : ℂ) ^ σ 0‖ *
                ‖(((1 + z : ℝ) : ℂ) ^ σ t - 1) / σ t - z‖ := by
              rw [hneq t]
        _ ≤ (GB * ‖((y : ℝ) : ℂ) ^ σ 0‖) * (2 * (1 / 2 + |t|) * z ^ 2) :=
          mul_le_mul (mul_le_mul_of_nonneg_right (hGB t) hwn) hb (norm_nonneg _) (mul_nonneg hGB0 hwn)
        _ = ‖((y : ℝ) : ℂ) ^ σ 0‖ * (GB * z ^ 2 * (2 * (1 / 2 + |t|))) := by ring
        _ ≤ ‖((y : ℝ) : ℂ) ^ σ 0‖ * (GB * z ^ 2 * (2 * (1 / 2 + T))) := by
          refine mul_le_mul_of_nonneg_left ?_ hwn
          exact mul_le_mul_of_nonneg_left h1 (mul_nonneg hGB0 hz2)
    have hmono : ∫ t in (-T)..T,
        ‖Gv t * ((y : ℝ) : ℂ) ^ σ t * ((((1 + z : ℝ) : ℂ) ^ σ t - 1) / σ t - z)‖ ≤
        ∫ t in (-T)..T, ‖((y : ℝ) : ℂ) ^ σ 0‖ * (GB * z ^ 2 * (2 * (1 / 2 + T))) := by
      refine intervalIntegral.integral_mono_on hT0 ?_ ?_ ?_
      · exact hcontB.norm.intervalIntegrable (-T) T
      · exact continuous_const.intervalIntegrable (-T) T
      · intro t ht
        exact hpt t (by rw [abs_le]; exact ⟨ht.1, ht.2⟩)
    have hconst : ∫ t in (-T)..T, ‖((y : ℝ) : ℂ) ^ σ 0‖ * (GB * z ^ 2 * (2 * (1 / 2 + T))) =
        (2 * T) * (‖((y : ℝ) : ℂ) ^ σ 0‖ * (GB * z ^ 2 * (2 * (1 / 2 + T)))) := by
      rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const,
        show T - (-T) = 2 * T by ring, smul_eq_mul]
      ring
    have hI : ‖∫ t in (-T)..T, Gv t * ((y : ℝ) : ℂ) ^ σ t * ((((1 + z : ℝ) : ℂ) ^ σ t - 1) / σ t - z)‖
        ≤ ‖((y : ℝ) : ℂ) ^ σ 0‖ * ((GB * z ^ 2) * (4 * (T + T ^ 2))) := by
      refine le_trans (intervalIntegral.norm_integral_le_integral_norm hT0) ?_
      have hscal : 2 * (1 / 2 + T) * (2 * T) ≤ 4 * (T + T ^ 2) := by nlinarith [sq_nonneg T]
      have hz2 : 0 ≤ z ^ 2 := sq_nonneg z
      have hwn : 0 ≤ ‖((y : ℝ) : ℂ) ^ σ 0‖ := norm_nonneg _
      calc
        ∫ t in (-T)..T, ‖Gv t * ((y : ℝ) : ℂ) ^ σ t * ((((1 + z : ℝ) : ℂ) ^ σ t - 1) / σ t - z)‖
            ≤ ∫ t in (-T)..T, ‖((y : ℝ) : ℂ) ^ σ 0‖ * (GB * z ^ 2 * (2 * (1 / 2 + T))) := hmono
        _ = (2 * T) * (‖((y : ℝ) : ℂ) ^ σ 0‖ * (GB * z ^ 2 * (2 * (1 / 2 + T)))) := hconst
        _ = ‖((y : ℝ) : ℂ) ^ σ 0‖ * ((GB * z ^ 2 * (2 * (1 / 2 + T))) * (2 * T)) := by ring
        _ ≤ ‖((y : ℝ) : ℂ) ^ σ 0‖ * ((GB * z ^ 2) * (4 * (T + T ^ 2))) := by
          refine mul_le_mul_of_nonneg_left ?_ hwn
          calc
            GB * z ^ 2 * (2 * (1 / 2 + T)) * (2 * T) = (GB * z ^ 2) * ((2 * (1 / 2 + T)) * (2 * T)) :=
              by ring
            _ ≤ (GB * z ^ 2) * (4 * (T + T ^ 2)) :=
              mul_le_mul_of_nonneg_left hscal (mul_nonneg hGB0 hz2)
            _ = GB * z ^ 2 * (4 * (T + T ^ 2)) := by ring
    have hcn : ‖((2 * Real.pi : ℝ) : ℂ)⁻¹‖ ≤ 1 / 6 := by
      rw [norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
      rw [inv_le_iff_one_le_mul₀ (by positivity : (0 : ℝ) < 2 * Real.pi)]
      have hpi : (3 : ℝ) ≤ Real.pi := Real.pi_gt_three.le
      nlinarith
    have hA : ‖Wf y - z * Hf y‖
        ≤ (1 / 6) * (‖((y : ℝ) : ℂ) ^ σ 0‖ * ((GB * z ^ 2) * (4 * (T + T ^ 2)))) := by
      rw [hident y hypos, norm_mul]
      calc
        ‖((2 * Real.pi : ℝ) : ℂ)⁻¹‖ *
            ‖∫ t in (-T)..T, Gv t * ((y : ℝ) : ℂ) ^ σ t * ((((1 + z : ℝ) : ℂ) ^ σ t - 1) / σ t - z)‖
            ≤ (1 / 6) *
              ‖∫ t in (-T)..T, Gv t * ((y : ℝ) : ℂ) ^ σ t * ((((1 + z : ℝ) : ℂ) ^ σ t - 1) / σ t - z)‖ :=
            mul_le_mul_of_nonneg_right hcn (norm_nonneg _)
        _ ≤ (1 / 6) * (‖((y : ℝ) : ℂ) ^ σ 0‖ * ((GB * z ^ 2) * (4 * (T + T ^ 2)))) :=
          mul_le_mul_of_nonneg_left hI (by norm_num)
    have hX : 0 ≤ (1 / 6) * (‖((y : ℝ) : ℂ) ^ σ 0‖ * ((GB * z ^ 2) * (4 * (T + T ^ 2)))) := by
      positivity
    have hprod : ‖Wf y - z * Hf y‖ * ‖Wf y - z * Hf y‖
        ≤ ((1 / 6) * (‖((y : ℝ) : ℂ) ^ σ 0‖ * ((GB * z ^ 2) * (4 * (T + T ^ 2))))) *
          ((1 / 6) * (‖((y : ℝ) : ℂ) ^ σ 0‖ * ((GB * z ^ 2) * (4 * (T + T ^ 2))))) :=
      mul_le_mul hA hA (norm_nonneg _) hX
    have hsq : ((1 / 6) * (‖((y : ℝ) : ℂ) ^ σ 0‖ * ((GB * z ^ 2) * (4 * (T + T ^ 2))))) ^ 2
        = (1 / 36) * (y * ((GB * z ^ 2) ^ 2 * (4 * (T + T ^ 2)) ^ 2)) := by
      rw [mul_pow, mul_pow, hny 0]
      ring
    have hfin : (1 / 36) * (y * ((GB * z ^ 2) ^ 2 * (4 * (T + T ^ 2)) ^ 2))
        ≤ y * (GB ^ 2 * z ^ 4 * (T + T ^ 2) ^ 2) := by
      have e1 : (GB * z ^ 2) ^ 2 * (4 * (T + T ^ 2)) ^ 2 = 16 * (GB ^ 2 * z ^ 4 * (T + T ^ 2) ^ 2) := by
        ring
      have hyy : 0 ≤ y * (GB ^ 2 * z ^ 4 * (T + T ^ 2) ^ 2) := by positivity
      calc
        (1 / 36) * (y * ((GB * z ^ 2) ^ 2 * (4 * (T + T ^ 2)) ^ 2))
            = (1 / 36) * (16 * (y * (GB ^ 2 * z ^ 4 * (T + T ^ 2) ^ 2))) := by ring
        _ = (16 / 36 : ℝ) * (y * (GB ^ 2 * z ^ 4 * (T + T ^ 2) ^ 2)) := by ring
        _ ≤ 1 * (y * (GB ^ 2 * z ^ 4 * (T + T ^ 2) ^ 2)) := by
          exact mul_le_mul_of_nonneg_right (by norm_num) hyy
        _ = y * (GB ^ 2 * z ^ 4 * (T + T ^ 2) ^ 2) := one_mul _
    calc
      ‖Wf y - z * Hf y‖ ^ 2 = ‖Wf y - z * Hf y‖ * ‖Wf y - z * Hf y‖ := sq _
      _ ≤ ((1 / 6) * (‖((y : ℝ) : ℂ) ^ σ 0‖ * ((GB * z ^ 2) * (4 * (T + T ^ 2))))) ^ 2 :=
        le_trans hprod (le_of_eq (sq _).symm)
      _ = (1 / 36) * (y * ((GB * z ^ 2) ^ 2 * (4 * (T + T ^ 2)) ^ 2)) := hsq
      _ ≤ y * (GB ^ 2 * z ^ 4 * (T + T ^ 2) ^ 2) := hfin
      _ = GB ^ 2 * y * z ^ 4 * (T + T ^ 2) ^ 2 := by ring
  have hrw : (fun y : ℝ => GB ^ 2 * y * z ^ 4 * (T + T ^ 2) ^ 2) =
      fun y => GB ^ 2 * z ^ 4 * (T + T ^ 2) ^ 2 * y := by funext y; ring
  calc
    ∫ y in (Y / 2)..(3 * Y), ‖Wf y - z * Hf y‖ ^ 2
      ≤ ∫ y in (Y / 2)..(3 * Y), GB ^ 2 * y * z ^ 4 * (T + T ^ 2) ^ 2 :=
        intervalIntegral.integral_mono_on hab hintclause
          (Continuous.intervalIntegrable (by fun_prop) (Y / 2) (3 * Y)) hest
    _ = GB ^ 2 * z ^ 4 * (T + T ^ 2) ^ 2 * ((3 * Y) ^ 2 / 2 - (Y / 2) ^ 2 / 2) := by
      rw [hrw]
      have h1 : ∫ y in (Y / 2)..(3 * Y), GB ^ 2 * z ^ 4 * (T + T ^ 2) ^ 2 * y =
          GB ^ 2 * z ^ 4 * (T + T ^ 2) ^ 2 * ∫ y in (Y / 2)..(3 * Y), y := by
        rw [intervalIntegral.integral_const_mul]
      rw [h1, p04_integral_id_p523 hab]
    _ ≤ 5 * GB ^ 2 * Y ^ 2 * z ^ 4 * (T + T ^ 2) ^ 2 := by
      have hineq : (3 * Y) ^ 2 / 2 - (Y / 2) ^ 2 / 2 ≤ 5 * Y ^ 2 := by nlinarith [sq_nonneg (Y / 4)]
      have h0 : 0 ≤ GB ^ 2 * z ^ 4 * (T + T ^ 2) ^ 2 := by positivity
      calc
        GB ^ 2 * z ^ 4 * (T + T ^ 2) ^ 2 * ((3 * Y) ^ 2 / 2 - (Y / 2) ^ 2 / 2)
          ≤ (GB ^ 2 * z ^ 4 * (T + T ^ 2) ^ 2) * (5 * Y ^ 2) := mul_le_mul_of_nonneg_left hineq h0
        _ = 5 * GB ^ 2 * Y ^ 2 * z ^ 4 * (T + T ^ 2) ^ 2 := by ring





/-- The truncated Perron height `T = exp((log x) ^ (1/3))` is `x ^ o(1)`: eventually `T ≤ x ^ δ`. -/
private theorem p04_T_le_pow_p923 (δ : ℝ) (hδ : 0 < δ) :
    ∀ᶠ x in Filter.atTop, Real.exp (Real.log x ^ (1 / 3 : ℝ)) ≤ x ^ δ := by
  filter_upwards [Filter.eventually_ge_atTop (Real.exp ((2 / δ) ^ (3 / 2 : ℝ))),
    Filter.eventually_ge_atTop 2] with x hx hx1
  have hlog0 : 0 ≤ Real.log x := Real.log_nonneg (le_trans (by norm_num : (1 : ℝ) ≤ 2) hx1)
  have hlogpos : 0 < Real.log x := Real.log_pos (by linarith)
  have hbig : (2 / δ : ℝ) ^ (3 / 2 : ℝ) ≤ Real.log x := by
    have h := Real.log_le_log (Real.exp_pos _) hx
    rwa [Real.log_exp] at h
  have e1 : ((2 / δ : ℝ) ^ (3 / 2 : ℝ)) ^ (2 / 3 : ℝ) = 2 / δ := by
    have e2 : (3 / 2 : ℝ) * (2 / 3 : ℝ) = 1 := by norm_num
    rw [← Real.rpow_mul (by positivity : (0 : ℝ) ≤ 2 / δ), e2, Real.rpow_one]
  have hlog2 : 2 / δ ≤ Real.log x ^ (2 / 3 : ℝ) := by
    calc
      2 / δ = ((2 / δ : ℝ) ^ (3 / 2 : ℝ)) ^ (2 / 3 : ℝ) := e1.symm
      _ ≤ (Real.log x) ^ (2 / 3 : ℝ) :=
        Real.rpow_le_rpow (by positivity : (0 : ℝ) ≤ (2 / δ) ^ (3 / 2 : ℝ)) hbig (by norm_num : (0 : ℝ) ≤ 2 / 3)
  have h3 : (1 : ℝ) ≤ (δ / 2) * Real.log x ^ (2 / 3 : ℝ) := by
    calc
      (1 : ℝ) = (δ / 2) * (2 / δ) := by field_simp
      _ ≤ (δ / 2) * Real.log x ^ (2 / 3 : ℝ) := mul_le_mul_of_nonneg_left hlog2 (by linarith)
  have e3 : Real.log x ^ ((1 / 3 : ℝ) + (2 / 3 : ℝ)) =
      Real.log x ^ (1 / 3 : ℝ) * Real.log x ^ (2 / 3 : ℝ) := Real.rpow_add hlogpos _ _
  have e4 : (1 / 3 : ℝ) + (2 / 3 : ℝ) = 1 := by norm_num
  have hL0 : 0 ≤ Real.log x ^ (1 / 3 : ℝ) := Real.rpow_nonneg hlog0 _
  have hL : Real.log x ^ (1 / 3 : ℝ) ≤ (δ / 2) * Real.log x := by
    calc
      Real.log x ^ (1 / 3 : ℝ) = Real.log x ^ (1 / 3 : ℝ) * 1 := (mul_one _).symm
      _ ≤ Real.log x ^ (1 / 3 : ℝ) * ((δ / 2) * Real.log x ^ (2 / 3 : ℝ)) :=
        mul_le_mul_of_nonneg_left h3 hL0
      _ = (δ / 2) * (Real.log x ^ (1 / 3 : ℝ) * Real.log x ^ (2 / 3 : ℝ)) := by ring
      _ = (δ / 2) * Real.log x ^ ((1 / 3 : ℝ) + (2 / 3 : ℝ)) := by rw [← e3]
      _ = (δ / 2) * Real.log x := by rw [e4, Real.rpow_one]
  have e5 : x ^ (δ / 2) = Real.exp (Real.log x * (δ / 2)) := Real.rpow_def_of_pos (by linarith) _
  calc
    Real.exp (Real.log x ^ (1 / 3 : ℝ)) ≤ Real.exp ((δ / 2) * Real.log x) := Real.exp_le_exp.mpr hL
    _ = x ^ (δ / 2) := by
      rw [e5]
      congr 1
      ring
    _ ≤ x ^ δ :=
      Real.rpow_le_rpow_of_exponent_le (le_trans (by norm_num : (1 : ℝ) ≤ 2) hx1) (by linarith)

/-- Any fixed power of `log x` is eventually below `x ^ δ`: `A log log x ≤ δ log x` once
`log x ≥ (2A/δ) ^ 2`, applied to `log x ^ A = exp (A log log x)`. -/
private theorem p04_logpow_le_pow_p923 (A δ : ℝ) (hA : 0 < A) (hδ : 0 < δ) :
    ∀ᶠ x in Filter.atTop, Real.log x ^ A ≤ x ^ δ := by
  filter_upwards [Filter.eventually_ge_atTop (Real.exp 1),
    Filter.eventually_ge_atTop (Real.exp ((2 * A / δ) ^ 2))] with x hx1 hx2
  have hxpos : 0 < x := lt_of_lt_of_le (Real.exp_pos 1) (by linarith)
  have hL : 1 ≤ Real.log x := by
    have h := Real.log_le_log (Real.exp_pos 1) hx1
    rwa [Real.log_exp] at h
  have hL0 : 0 < Real.log x := lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1) hL
  have hs1 : Real.log (Real.sqrt (Real.log x)) = Real.log (Real.log x) / 2 := Real.log_sqrt hL0.le
  have hs2 : Real.log (Real.sqrt (Real.log x)) ≤ Real.sqrt (Real.log x) - 1 :=
    Real.log_le_sub_one_of_pos (Real.sqrt_pos_of_pos hL0)
  have hs3 : (1 : ℝ) ≤ Real.sqrt (Real.log x) := (Real.one_le_sqrt).mpr hL
  have hbig : (2 * A / δ) ^ 2 ≤ Real.log x := by
    have h := Real.log_le_log (Real.exp_pos _) hx2
    rwa [Real.log_exp] at h
  have hs4 : 2 * A / δ ≤ Real.sqrt (Real.log x) := by
    have h1 : Real.sqrt ((2 * A / δ) ^ 2) ≤ Real.sqrt (Real.log x) :=
      Real.sqrt_le_sqrt hbig
    calc
      2 * A / δ = Real.sqrt ((2 * A / δ) ^ 2) := (Real.sqrt_sq (by positivity : (0 : ℝ) ≤ 2 * A / δ)).symm
      _ ≤ Real.sqrt (Real.log x) := h1
  have e2 : Real.sqrt (Real.log x) ^ 2 = Real.log x := Real.sq_sqrt hL0.le
  have hd : 2 * A ≤ δ * Real.sqrt (Real.log x) := by
    have h := (div_le_iff₀ hδ).mp hs4
    linarith
  have hkey : A * Real.log (Real.log x) ≤ δ * Real.log x := by
    have e1 : Real.log (Real.log x) = 2 * Real.log (Real.sqrt (Real.log x)) := by
      rw [hs1]
      ring
    have hs3' : Real.sqrt (Real.log x) - 1 ≤ Real.sqrt (Real.log x) := by linarith
    calc
      A * Real.log (Real.log x) = (2 * A) * Real.log (Real.sqrt (Real.log x)) := by
          rw [e1]
          ring
      _ ≤ (2 * A) * (Real.sqrt (Real.log x) - 1) := mul_le_mul_of_nonneg_left hs2 (by positivity)
      _ ≤ (2 * A) * Real.sqrt (Real.log x) := mul_le_mul_of_nonneg_left hs3' (by positivity)
      _ ≤ (δ * Real.sqrt (Real.log x)) * Real.sqrt (Real.log x) :=
        mul_le_mul_of_nonneg_right hd (Real.sqrt_nonneg _)
      _ = δ * Real.log x := by
          rw [mul_assoc, ← sq, e2]
  have e5 : x ^ δ = Real.exp (Real.log x * δ) := Real.rpow_def_of_pos hxpos _
  calc
    Real.log x ^ A = Real.exp (Real.log (Real.log x ^ A)) :=
        (Real.exp_log (Real.rpow_pos_of_pos hL0 _)).symm
    _ = Real.exp (A * Real.log (Real.log x)) := by rw [Real.log_rpow hL0]
    _ ≤ Real.exp (δ * Real.log x) := Real.exp_le_exp.mpr hkey
    _ = x ^ δ := by
      rw [e5]
      congr 1
      ring

/-- A power of a power with a natural exponent. -/
private theorem p04_rpow_nat_mul_p923 {x : ℝ} (a : ℝ) (n : ℕ) (hx : 0 ≤ x) :
    (x ^ a) ^ n = x ^ (a * (n : ℝ)) := by
  have h2 : x ^ (a * ((n : ℕ) : ℝ)) = (x ^ a) ^ ((n : ℕ) : ℝ) := Real.rpow_mul hx _ _
  rw [← Real.rpow_natCast]
  exact h2.symm

/-- Elementary parameter bounds for display 5.23: with `q ≤ Q` and `1 ≤ Q ≤ Y ^ (1/16) / 2`, the
fourth power of `q Q` is at most `Y ^ (1/2) / 256`, and `q Q ≤ Y ^ (1/8) / 4`. -/
private theorem p04_qQ_bounds_p923 {q Q Y : ℝ} (hY0 : 0 < Y) (hq0 : 0 ≤ q) (hqq : q ≤ Q)
    (hQ1 : 1 ≤ Q) (hQ : Q ≤ Y ^ (1 / 16 : ℝ) / 2) :
    (q * Q) ^ 4 ≤ Y ^ (1 / 2 : ℝ) / 256 ∧ q * Q ≤ Y ^ (1 / 8 : ℝ) / 4 := by
  have hQ0 : 0 ≤ Q := le_trans (by norm_num : (0 : ℝ) ≤ 1) hQ1
  have hY16 : 0 ≤ Y ^ (1 / 16 : ℝ) := Real.rpow_nonneg hY0.le _
  have h16 : (Y ^ (1 / 16 : ℝ)) ^ 2 = Y ^ (1 / 8 : ℝ) := by
    rw [p04_rpow_nat_mul_p923 (1 / 16 : ℝ) 2 hY0.le,
      show (1 / 16 : ℝ) * ((2 : ℕ) : ℝ) = 1 / 8 by norm_num]
  have h8 : (Y ^ (1 / 8 : ℝ)) ^ 4 = Y ^ (1 / 2 : ℝ) := by
    rw [p04_rpow_nat_mul_p923 (1 / 8 : ℝ) 4 hY0.le,
      show (1 / 8 : ℝ) * ((4 : ℕ) : ℝ) = 1 / 2 by norm_num]
  have hqQ : q * Q ≤ Y ^ (1 / 8 : ℝ) / 4 := by
    calc
      q * Q ≤ Q * Q := mul_le_mul_of_nonneg_right hqq hQ0
      _ ≤ (Y ^ (1 / 16 : ℝ) / 2) * (Y ^ (1 / 16 : ℝ) / 2) :=
        mul_le_mul hQ hQ hQ0 (div_nonneg hY16 (by norm_num : (0 : ℝ) ≤ 2))
      _ = (Y ^ (1 / 16 : ℝ)) ^ 2 / 4 := by ring
      _ = Y ^ (1 / 8 : ℝ) / 4 := by rw [h16]
  refine ⟨?_, hqQ⟩
  have hqQ0 : 0 ≤ q * Q := mul_nonneg hq0 hQ0
  calc
    (q * Q) ^ 4 ≤ (Y ^ (1 / 8 : ℝ) / 4) ^ 4 := pow_le_pow_left₀ hqQ0 hqQ 4
    _ = (Y ^ (1 / 8 : ℝ)) ^ 4 / 4 ^ 4 := div_pow _ _ 4
    _ = Y ^ (1 / 2 : ℝ) / 256 := by rw [h8]; norm_num

/-- The bracket smallness for display 5.23, in terms of the two power bounds it needs. -/
private theorem p04_small_z_p923 {T Y z : ℝ} (hY0 : 0 < Y) (hT0 : 0 ≤ T) (hT : T ≤ Y ^ (1 / 16 : ℝ))
    (hA1 : (2 : ℝ) ^ 16 ≤ Y ^ (13 / 16 : ℝ)) (hA2 : (2 : ℝ) ^ 17 ≤ Y ^ (7 / 8 : ℝ))
    (hz0 : 0 < z) (hz : z ≤ (3 / 2 : ℝ) * (1 / Y ^ (7 / 8 : ℝ))) :
    (1 / 2 + T) * Real.log (1 + z) ≤ 1 := by
  have hz1 : 0 < 1 + z := by linarith
  have h1 : 1 / Y ^ (13 / 16 : ℝ) ≤ 1 / (2 : ℝ) ^ 16 :=
    one_div_le_one_div_of_le (by positivity) hA1
  have h2 : 1 / Y ^ (7 / 8 : ℝ) ≤ 1 / (2 : ℝ) ^ 17 :=
    one_div_le_one_div_of_le (by positivity) hA2
  have e1 : Y ^ (1 / 16 : ℝ) / Y ^ (7 / 8 : ℝ) = 1 / Y ^ (13 / 16 : ℝ) := by
    rw [← Real.rpow_sub hY0, show (1 / 16 : ℝ) - 7 / 8 = -(13 / 16 : ℝ) by norm_num,
      Real.rpow_neg (le_of_lt hY0), one_div]
  have hT1 : T * (1 / Y ^ (7 / 8 : ℝ)) ≤ 1 / (2 : ℝ) ^ 16 := by
    have hA : T * (1 / Y ^ (7 / 8 : ℝ)) = T / Y ^ (7 / 8 : ℝ) := by
      rw [one_div]; ring
    rw [hA]
    calc
      T / Y ^ (7 / 8 : ℝ) ≤ Y ^ (1 / 16 : ℝ) / Y ^ (7 / 8 : ℝ) :=
          div_le_div_of_nonneg_right hT (by positivity)
      _ = 1 / Y ^ (13 / 16 : ℝ) := e1
      _ ≤ 1 / (2 : ℝ) ^ 16 := h1
  have hpow : 0 ≤ 1 / Y ^ (7 / 8 : ℝ) := by positivity
  have hlog : Real.log (1 + z) ≤ z := by
    have := Real.log_le_sub_one_of_pos hz1
    linarith
  calc
    (1 / 2 + T) * Real.log (1 + z) ≤ (1 / 2 + T) * z :=
        mul_le_mul_of_nonneg_left hlog (by linarith)
    _ ≤ (1 / 2 + T) * ((3 / 2 : ℝ) * (1 / Y ^ (7 / 8 : ℝ))) := mul_le_mul_of_nonneg_left hz (by linarith)
    _ = (1 / 2) * ((3 / 2 : ℝ) * (1 / Y ^ (7 / 8 : ℝ))) + (3 / 2 : ℝ) * (T * (1 / Y ^ (7 / 8 : ℝ))) := by
      ring
    _ ≤ (1 / 2) * ((3 / 2 : ℝ) * (1 / (2 : ℝ) ^ 17)) + (3 / 2 : ℝ) * (1 / (2 : ℝ) ^ 16) := by
      gcongr
    _ ≤ 1 := by norm_num

/-- The final budget of display 5.23: `810 K ^ 2 T ^ 4 / Y ^ (1/2)` is below
`(810 K ^ 2 + 1) * (q Q) ^ 2 * Y * L ^ (-A)` once `T ^ 4` and `L ^ A` are at most `Y ^ (1/4)`. -/
private theorem p04_budget_p923 {q Q Y T K A L c : ℝ} (hc : 0 ≤ c) (hY : 1 ≤ Y) (hq : 1 ≤ q * Q)
    (hT : T ^ 4 ≤ Y ^ (1 / 4 : ℝ)) (hK : 0 ≤ K) (hL : 0 < L) (hLA : L ^ A ≤ Y ^ (1 / 4 : ℝ)) :
    c * K ^ 2 * T ^ 4 * Y ^ (-(1 / 2 : ℝ)) ≤ (c * K ^ 2 + 1) * (q * Q) ^ 2 * Y * L ^ (-A) := by
  have hY0 : 0 < Y := lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1) hY
  have hLA' : L ^ (-A) = (L ^ A)⁻¹ := Real.rpow_neg hL.le A
  have hYq : 1 ≤ Y ^ (1 / 4 : ℝ) := by
    calc
      (1 : ℝ) = (1 : ℝ) ^ (1 / 4 : ℝ) := (Real.one_rpow (1 / 4 : ℝ)).symm
      _ ≤ Y ^ (1 / 4 : ℝ) := Real.rpow_le_rpow (by norm_num : (0 : ℝ) ≤ 1) hY (by norm_num : (0 : ℝ) ≤ 1 / 4)
  have hinv : (Y ^ (1 / 4 : ℝ))⁻¹ ≤ (L ^ A)⁻¹ :=
    inv_anti₀ (Real.rpow_pos_of_pos hL _) hLA
  have hYY : Y * (Y ^ (1 / 4 : ℝ))⁻¹ = Y ^ (3 / 4 : ℝ) := by
    have h := Real.rpow_sub hY0 (1 : ℝ) (1 / 4 : ℝ)
    norm_num [Real.rpow_one] at h
    rw [← div_eq_mul_inv]
    exact h.symm
  have hY34 : 1 ≤ Y ^ (3 / 4 : ℝ) := by
    calc
      (1 : ℝ) = (1 : ℝ) ^ (3 / 4 : ℝ) := (Real.one_rpow (3 / 4 : ℝ)).symm
      _ ≤ Y ^ (3 / 4 : ℝ) := Real.rpow_le_rpow (by norm_num : (0 : ℝ) ≤ 1) hY (by norm_num : (0 : ℝ) ≤ 3 / 4)
  have hqQ2 : 1 ≤ (q * Q) ^ 2 := by nlinarith [sq_nonneg (q * Q - 1)]
  have hYYL : 1 ≤ Y * L ^ (-A) := by
    rw [hLA']
    calc
      (1 : ℝ) ≤ Y * (Y ^ (1 / 4 : ℝ))⁻¹ := by rw [hYY]; exact hY34
      _ ≤ Y * (L ^ A)⁻¹ := mul_le_mul_of_nonneg_left hinv (by linarith)
  have hX : 1 ≤ (q * Q) ^ 2 * (Y * L ^ (-A)) := by
    have := mul_le_mul hqQ2 hYYL (by norm_num : (0 : ℝ) ≤ 1) (sq_nonneg (q * Q))
    simpa [one_mul] using this
  have hYn : Y ^ (-(1 / 4 : ℝ)) = (Y ^ (1 / 4 : ℝ))⁻¹ := Real.rpow_neg (le_of_lt hY0) _
  have hK2 : 0 ≤ c * K ^ 2 := mul_nonneg hc (sq_nonneg K)
  have hYnn : 0 ≤ Y ^ (-(1 / 2 : ℝ)) := Real.rpow_nonneg hY0.le _
  have hstep1 : c * K ^ 2 * T ^ 4 ≤ c * K ^ 2 * Y ^ (1 / 4 : ℝ) := mul_le_mul_of_nonneg_left hT hK2
  calc
    c * K ^ 2 * T ^ 4 * Y ^ (-(1 / 2 : ℝ))
      = (c * K ^ 2 * T ^ 4) * Y ^ (-(1 / 2 : ℝ)) := by ring
    _ ≤ (c * K ^ 2 * Y ^ (1 / 4 : ℝ)) * Y ^ (-(1 / 2 : ℝ)) := mul_le_mul_of_nonneg_right hstep1 hYnn
    _ = c * K ^ 2 * (Y ^ (1 / 4 : ℝ) * Y ^ (-(1 / 2 : ℝ))) := by ring
    _ = c * K ^ 2 * Y ^ (-(1 / 4 : ℝ)) := by
      have hA : Y ^ ((1 / 4 : ℝ) + -(1 / 2 : ℝ)) = Y ^ (1 / 4 : ℝ) * Y ^ (-(1 / 2 : ℝ)) := Real.rpow_add hY0 _ _
      rw [← hA]
      congr 2
      norm_num
    _ = c * K ^ 2 * (Y ^ (1 / 4 : ℝ))⁻¹ := by rw [hYn]
    _ ≤ c * K ^ 2 * 1 := by
      have h1 : (Y ^ (1 / 4 : ℝ))⁻¹ ≤ 1 := by
        have h := (inv_le_inv₀ (Real.rpow_pos_of_pos hY0 _) (by norm_num : (0 : ℝ) < 1)).mpr hYq
        rwa [inv_one] at h
      exact mul_le_mul_of_nonneg_left h1 (by positivity)
    _ ≤ c * K ^ 2 * ((q * Q) ^ 2 * (Y * L ^ (-A))) :=
      mul_le_mul_of_nonneg_left hX (by positivity)
    _ ≤ (c * K ^ 2 + 1) * ((q * Q) ^ 2 * (Y * L ^ (-A))) :=
      mul_le_mul_of_nonneg_right (by linarith : c * K ^ 2 ≤ c * K ^ 2 + 1) (by positivity)
    _ = (c * K ^ 2 + 1) * (q * Q) ^ 2 * Y * L ^ (-A) := by ring



set_option maxHeartbeats 1000000
/-- LEAF: the display 5.23 comparison of the two Perron terms: the integral over the window
of the squared norm of the difference between the first Perron integral and z times the
second Perron integral is bounded by C (q Q)^2 Y (log x)^(-A), with its integrability clause. -/
theorem p04_principal_523
    {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1 / 10 ^ 8) (v : ℝ) {D : ℝ → ℕ → ℝ} {c : ℝ}
    (hc : 0 < c) (hDc : ∀ x m, c ≤ D x m) :
    ∀ A : ℝ, 0 < A → ∃ C : ℝ, ∀ x : ℝ, C ≤ x → ∀ q : ℕ,
      1 ≤ q → q ≤ sieveQ ε x →
      ∀ z : ℝ, (q * sieveQ ε x : ℝ) / (6 * x ^ (11 / 20 + ε)) ≤ z →
        z ≤ 6 * q * sieveQ ε x / x ^ (11 / 20 + ε) →
        let G : ℂ → ℂ := fun s =>
          ∑ m ∈ rightInterval ε x,
            (upperNormCoeff ε (fun x m => v / D x m) x m : ℂ) *
              (1 : DirichletCharacter ℂ q) (m : ZMod q) / (m : ℂ) ^ s
        let W : ℝ → ℂ := fun y =>
          ((2 * Real.pi : ℝ) : ℂ)⁻¹ *
            ∫ t in (-Real.exp (Real.log x ^ (1 / 3 : ℝ)))..(Real.exp (Real.log x ^ (1 / 3 : ℝ))),
              G ((1 / 2 : ℂ) + (t : ℂ) * I) *
                ((((y + y * z : ℝ)) : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I) -
                  (y : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)) / ((1 / 2 : ℂ) + (t : ℂ) * I)
        let H : ℝ → ℂ := fun y =>
          ((2 * Real.pi : ℝ) : ℂ)⁻¹ *
            ∫ t in (-Real.exp (Real.log x ^ (1 / 3 : ℝ)))..(Real.exp (Real.log x ^ (1 / 3 : ℝ))),
              G ((1 / 2 : ℂ) + (t : ℂ) * I) * (y : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)
        IntervalIntegrable (fun y => ‖W y - z * H y‖ ^ 2) volume
          (x ^ (11 / 20 + ε) / 2) (3 * x ^ (11 / 20 + ε)) ∧
        ∫ y in (x ^ (11 / 20 + ε) / 2)..(3 * x ^ (11 / 20 + ε)),
          ‖W y - z * H y‖ ^ 2 ≤
          C * ((q : ℝ) * sieveQ ε x) ^ 2 * x ^ (11 / 20 + ε) * Real.log x ^ (-A) := by
  -- Proof of the display 5.23 leaf (chat tag `_k5zx`, helper tag `_p523`/`_p923`).
  intro A hA
  set K0 : ℝ := |v| * (1 + 18 + 18 ^ 2 + 18 ^ 3) / c with hK0def
  have hK0 : 0 ≤ K0 := by
    dsimp [K0]
    positivity
  have hYbig : ∀ᶠ x in Filter.atTop, (2 : ℝ) ^ 20 ≤ x ^ (11 / 20 + ε) := by
    filter_upwards [Filter.eventually_ge_atTop ((2 : ℝ) ^ 37)] with x hx
    have hx1 : (1 : ℝ) ≤ x := by
      have : (1 : ℝ) ≤ (2 : ℝ) ^ 37 := by norm_num
      linarith
    calc
      (2 : ℝ) ^ 20 = (2 : ℝ) ^ ((20 : ℕ) : ℝ) := (Real.rpow_natCast (2 : ℝ) 20).symm
      _ ≤ (2 : ℝ) ^ (((37 : ℕ) : ℝ) * (11 / 20 : ℝ)) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
      _ = ((2 : ℝ) ^ 37) ^ (11 / 20 : ℝ) := by
        rw [show ((2 : ℝ) ^ 37 : ℝ) = (2 : ℝ) ^ ((37 : ℕ) : ℝ) from (Real.rpow_natCast (2 : ℝ) 37).symm]
        exact Real.rpow_mul (show (0 : ℝ) ≤ 2 by norm_num) _ _
      _ ≤ x ^ (11 / 20 : ℝ) := Real.rpow_le_rpow (by norm_num) (by linarith) (by norm_num)
      _ ≤ x ^ (11 / 20 + ε) := Real.rpow_le_rpow_of_exponent_le hx1 (by linarith)
  have hx1ev : ∀ᶠ x in Filter.atTop, (2 : ℝ) ≤ x := Filter.eventually_ge_atTop 2
  have hTev : ∀ᶠ x in Filter.atTop, Real.exp (Real.log x ^ (1 / 3 : ℝ)) ≤ x ^ ((11 / 20 + ε) / 16) :=
    p04_T_le_pow_p923 _ (by positivity)
  have hLev : ∀ᶠ x in Filter.atTop, Real.log x ^ A ≤ x ^ ((11 / 20 + ε) / 4) :=
    p04_logpow_le_pow_p923 A _ hA (by positivity)
  obtain ⟨M, hM⟩ := Filter.eventually_atTop.1 (Filter.eventually_and.2 ⟨hYbig, Filter.eventually_and.2 ⟨hx1ev, Filter.eventually_and.2 ⟨hTev, hLev⟩⟩⟩)
  refine ⟨max M (1823 * K0 ^ 2 + 1), ?_⟩
  intro x hx q hq hqQ z hz1 hz2
  rw [max_le_iff] at hx
  obtain ⟨hMx, hCx⟩ := hx
  obtain ⟨hYb, hx2, hTb, hLb⟩ := hM x hMx
  have hx1 : (1 : ℝ) ≤ x := le_trans (by norm_num) hx2
  intro Gd Wd Hd
  set Y : ℝ := x ^ (11 / 20 + ε) with hYdef
  set T : ℝ := Real.exp (Real.log x ^ (1 / 3 : ℝ)) with hTdef
  set Q : ℝ := (sieveQ ε x : ℝ) with hQdef
  set σ : ℝ → ℂ := fun t : ℝ => (1 / 2 : ℂ) + (t : ℝ) * I with hσdef
  have hY0 : 0 < Y := by
    dsimp [Y]
    positivity
  have hY1 : 1 ≤ Y := by linarith
  have hY2 : 2 ≤ Y := by
    have : (2 : ℝ) ≤ (2 : ℝ) ^ 20 := by norm_num
    linarith
  have hYpow : ∀ a : ℝ, 0 ≤ a → (2 : ℝ) ^ (((20 : ℕ) : ℝ) * a) ≤ Y ^ a := by
    intro a ha
    calc
      (2 : ℝ) ^ (((20 : ℕ) : ℝ) * a) = ((2 : ℝ) ^ ((20 : ℕ) : ℝ)) ^ a :=
        Real.rpow_mul (show (0 : ℝ) ≤ 2 by norm_num) _ _
      _ = ((2 : ℝ) ^ 20) ^ a := by rw [Real.rpow_natCast]
      _ ≤ Y ^ a := Real.rpow_le_rpow (show (0 : ℝ) ≤ (2 : ℝ) ^ 20 by positivity) hYb ha
  have hA1 : (2 : ℝ) ^ 16 ≤ Y ^ (13 / 16 : ℝ) := by
    calc
      (2 : ℝ) ^ 16 = (2 : ℝ) ^ ((16 : ℕ) : ℝ) := (Real.rpow_natCast (2 : ℝ) 16).symm
      _ ≤ (2 : ℝ) ^ (((20 : ℕ) : ℝ) * (13 / 16 : ℝ)) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
      _ ≤ Y ^ (13 / 16 : ℝ) := hYpow _ (by norm_num)
  have hA2 : (2 : ℝ) ^ 17 ≤ Y ^ (7 / 8 : ℝ) := by
    calc
      (2 : ℝ) ^ 17 = (2 : ℝ) ^ ((17 : ℕ) : ℝ) := (Real.rpow_natCast (2 : ℝ) 17).symm
      _ ≤ (2 : ℝ) ^ (((20 : ℕ) : ℝ) * (7 / 8 : ℝ)) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
      _ ≤ Y ^ (7 / 8 : ℝ) := hYpow _ (by norm_num)
  have hTQ : T ≤ Y ^ (1 / 16 : ℝ) := by
    have h2 : x ^ ((11 / 20 + ε) / 16 : ℝ) = Y ^ (1 / 16 : ℝ) := by
      rw [hYdef, ← Real.rpow_mul (show (0 : ℝ) ≤ x by linarith)]
      exact congrArg (fun e : ℝ => x ^ e) (by ring)
    rw [← h2]
    exact hTb
  have hLQ : Real.log x ^ A ≤ Y ^ (1 / 4 : ℝ) := by
    have h2 : x ^ ((11 / 20 + ε) / 4 : ℝ) = Y ^ (1 / 4 : ℝ) := by
      rw [hYdef, ← Real.rpow_mul (show (0 : ℝ) ≤ x by linarith)]
      exact congrArg (fun e : ℝ => x ^ e) (by ring)
    rw [← h2]
    exact hLb
  have hT0 : 0 ≤ T := (Real.exp_pos _).le
  have hTp : 0 < T := Real.exp_pos _
  have hT4 : T ^ 4 ≤ Y ^ (1 / 4 : ℝ) := by
    calc
      T ^ 4 ≤ (Y ^ (1 / 16 : ℝ)) ^ 4 := pow_le_pow_left₀ hT0 hTQ 4
      _ = Y ^ ((1 / 16 : ℝ) * ((4 : ℕ) : ℝ)) := by
        rw [← Real.rpow_natCast, Real.rpow_mul (show (0 : ℝ) ≤ Y by linarith)]
      _ = Y ^ (1 / 4 : ℝ) := by norm_num
  -- the sieve level
  have hYe : (2 : ℝ) ≤ Y ^ ((1 / 16 - 1 / 10 ^ 5 : ℝ)) := by
    calc
      (2 : ℝ) = (2 : ℝ) ^ (1 : ℝ) := (Real.rpow_one _).symm
      _ ≤ (2 : ℝ) ^ (((20 : ℕ) : ℝ) * ((1 / 16 - 1 / 10 ^ 5 : ℝ))) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
      _ ≤ Y ^ ((1 / 16 - 1 / 10 ^ 5 : ℝ)) := hYpow _ (by norm_num)
  have hhalf : (Y ^ ((2 : ℝ) * (1 / 16 - 1 / 10 ^ 5))) ^ (1 / 2 : ℝ) = Y ^ ((1 / 16 - 1 / 10 ^ 5 : ℝ)) := by
    calc
      (Y ^ ((2 : ℝ) * (1 / 16 - 1 / 10 ^ 5))) ^ (1 / 2 : ℝ)
          = Y ^ (((2 : ℝ) * (1 / 16 - 1 / 10 ^ 5)) * (1 / 2 : ℝ)) :=
        (Real.rpow_mul (show (0 : ℝ) ≤ Y by linarith) _ _).symm
      _ = Y ^ ((1 / 16 - 1 / 10 ^ 5 : ℝ)) := congrArg (fun (e : ℝ) => Y ^ e) (by ring)
  have ha : (1 : ℝ) ≤ (Y ^ ((2 : ℝ) * (1 / 16 - 1 / 10 ^ 5))) ^ (1 / 2 : ℝ) / 2 := by
    rw [hhalf]
    linarith
  have hQ1 : (1 : ℝ) ≤ Q := by
    have h : (1 : ℕ) ≤ sieveQ ε x := by
      unfold sieveQ
      exact (Nat.le_floor_iff
        (show (0 : ℝ) ≤ (Y ^ ((2 : ℝ) * (1 / 16 - 1 / 10 ^ 5))) ^ (1 / 2 : ℝ) / 2 by
          positivity)).mpr (by exact_mod_cast ha)
    have h2 : ((1 : ℕ) : ℝ) ≤ (sieveQ ε x : ℝ) := Nat.cast_le.mpr h
    rw [Nat.cast_one] at h2
    exact h2
  have hQle : Q ≤ Y ^ (1 / 16 : ℝ) / 2 := by
    calc
      Q ≤ (Y ^ ((2 : ℝ) * (1 / 16 - 1 / 10 ^ 5))) ^ (1 / 2 : ℝ) / 2 := by
        dsimp [Q]
        unfold sieveQ
        exact Nat.floor_le
          (show (0 : ℝ) ≤ (Y ^ ((2 : ℝ) * (1 / 16 - 1 / 10 ^ 5))) ^ (1 / 2 : ℝ) / 2 by
            positivity)
      _ = Y ^ ((1 / 16 - 1 / 10 ^ 5 : ℝ)) / 2 := by rw [hhalf]
      _ ≤ Y ^ (1 / 16 : ℝ) / 2 :=
        div_le_div_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le hY1
          (show (1 / 16 : ℝ) - 1 / 10 ^ 5 ≤ (1 / 16 : ℝ) by norm_num)) (show (0 : ℝ) ≤ 2 by norm_num)
  have hqQle : (q : ℝ) ≤ Q := by
    dsimp [Q]
    exact_mod_cast hqQ
  obtain ⟨hqq4, hqq1⟩ := p04_qQ_bounds_p923 hY0 (Nat.cast_nonneg q) hqQle hQ1 hQle
  have hz0 : 0 < z := by
    have hq' : (0 : ℝ) < (q : ℝ) := by
      exact_mod_cast (lt_of_lt_of_le (by norm_num : (0 : ℕ) < 1) hq)
    have hQ' : (0 : ℝ) < Q := lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1) hQ1
    have hp : (0 : ℝ) < q * Q / (6 * Y) :=
      div_pos (mul_pos hq' hQ') (by exact mul_pos (by norm_num) hY0)
    exact lt_of_lt_of_le hp hz1
  have hz3 : z ≤ (3 / 2 : ℝ) * (Y ^ (1 / 8 : ℝ) / Y) := by
    have h1 : z ≤ 6 * (q * Q) / Y := by
      dsimp [Q]
      simpa only [mul_assoc] using hz2
    have h3 : (6 : ℝ) * (Y ^ (1 / 8 : ℝ) / 4) / Y = (3 / 2 : ℝ) * (Y ^ (1 / 8 : ℝ) / Y) := by ring
    calc
      z ≤ 6 * (q * Q) / Y := h1
      _ ≤ 6 * (Y ^ (1 / 8 : ℝ) / 4) / Y :=
        div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_left hqq1 (show (0 : ℝ) ≤ 6 by norm_num)) hY0.le
      _ = (3 / 2 : ℝ) * (Y ^ (1 / 8 : ℝ) / Y) := h3
  have e2 : Y ^ (1 / 8 : ℝ) / Y = 1 / Y ^ (7 / 8 : ℝ) := by
    have hs : Y ^ ((1 / 8 : ℝ) - 1) = Y ^ (1 / 8 : ℝ) / Y ^ (1 : ℝ) := Real.rpow_sub hY0 _ _
    rw [Real.rpow_one, show ((1 / 8 : ℝ) - (1 : ℝ)) = -(7 / 8 : ℝ) by norm_num,
      Real.rpow_neg hY0.le] at hs
    rw [← hs]
    exact (one_div _).symm
  have hz1b : z ≤ 1 := by
    have h2 : (3 / 2 : ℝ) * (Y ^ (1 / 8 : ℝ) / Y) ≤ 1 := by
      rw [e2]
      have h : 1 / Y ^ (7 / 8 : ℝ) ≤ 1 / (2 : ℝ) ^ 17 :=
        one_div_le_one_div_of_le (by positivity) hA2
      calc
        (3 / 2 : ℝ) * (1 / Y ^ (7 / 8 : ℝ)) ≤ (3 / 2 : ℝ) * (1 / (2 : ℝ) ^ 17) :=
          mul_le_mul_of_nonneg_left h (by norm_num)
        _ ≤ 1 := by norm_num
    exact hz3.trans h2
  have hz3' : z ≤ (3 / 2 : ℝ) * (1 / Y ^ (7 / 8 : ℝ)) := by
    rw [← e2]
    exact hz3
  have hsmall : (1 / 2 + T) * Real.log (1 + z) ≤ 1 :=
    p04_small_z_p923 hY0 hT0 hTQ hA1 hA2 hz0 hz3'
  -- the exponent
  have hscontσ : Continuous σ := by
    dsimp [σ]
    exact continuous_const.add (continuous_ofReal.mul continuous_const)
  have hsre : ∀ t : ℝ, Complex.re (σ t) = 1 / 2 := by
    intro t
    dsimp [σ]
    norm_num [Complex.add_re, Complex.mul_re]
  have hs0 : ∀ t : ℝ, σ t ≠ 0 := by
    intro t h
    have h0 : Complex.re (σ t) = 0 := by rw [h]; simp
    rw [hsre t] at h0
    norm_num at h0
  have hsn : ∀ t : ℝ, ‖σ t - 1‖ ≤ 1 / 2 + |t| := by
    intro t
    have hsub : (1 / 2 : ℂ) - (1 : ℂ) = ((-1 / 2 : ℝ) : ℂ) := by norm_num
    calc
      ‖σ t - 1‖ = ‖((1 / 2 : ℂ) + (t : ℝ) * I) - (1 : ℂ)‖ := rfl
      _ = ‖((1 / 2 : ℂ) - (1 : ℂ)) + (t : ℝ) * I‖ := by ring
      _ = ‖((-1 / 2 : ℝ) : ℂ) + (t : ℝ) * I‖ := by rw [hsub]
      _ ≤ ‖((-1 / 2 : ℝ) : ℂ)‖ + ‖(t : ℝ) * I‖ := norm_add_le _ _
      _ = 1 / 2 + |t| := by
        simp [Complex.norm_real, Complex.norm_mul, Complex.norm_I, abs_of_neg]
  -- the coefficient sum
  set Gv : ℝ → ℂ := fun t : ℝ => ∑ m ∈ rightInterval ε x,
    (upperNormCoeff ε (fun x m => v / D x m) x m : ℂ) * (1 : DirichletCharacter ℂ q) (m : ZMod q) /
      (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℝ) * I) with hGvdef
  have hcard : (rightInterval ε x).card ≤ (3 : ℝ) * Y := by
    have hsub : rightInterval ε x ⊆ Finset.range (⌊2 * x ^ (11 / 20 + ε)⌋₊ + 1) := by
      unfold rightInterval
      intro m hm
      exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_Ioc.mp hm).2)
    have hfl : ((⌊2 * x ^ (11 / 20 + ε)⌋₊ : ℕ) : ℝ) ≤ 2 * x ^ (11 / 20 + ε) :=
      Nat.floor_le (show (0 : ℝ) ≤ 2 * x ^ (11 / 20 + ε) by positivity)
    have hY1 : (1 : ℝ) ≤ Y := by linarith
    calc
      (((rightInterval ε x).card : ℕ) : ℝ) ≤ (((Finset.range (⌊2 * x ^ (11 / 20 + ε)⌋₊ + 1)).card : ℕ) : ℝ) := by
        exact_mod_cast Finset.card_le_card hsub
      _ = ((⌊2 * x ^ (11 / 20 + ε)⌋₊ : ℕ) : ℝ) + 1 := by
        rw [Finset.card_range]
        push_cast
        ring
      _ ≤ (3 : ℝ) * Y := by
        have hfl' : ((⌊2 * x ^ (11 / 20 + ε)⌋₊ : ℕ) : ℝ) ≤ 2 * Y := by
          calc
            ((⌊2 * x ^ (11 / 20 + ε)⌋₊ : ℕ) : ℝ) ≤ 2 * x ^ (11 / 20 + ε) := hfl
            _ = 2 * Y := by rw [hYdef]
        linarith
  have hterm : ∀ m ∈ rightInterval ε x, ∀ t : ℝ,
      ‖(upperNormCoeff ε (fun x m => v / D x m) x m : ℂ) *
          (1 : DirichletCharacter ℂ q) (m : ZMod q) / (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℝ) * I)‖ ≤
        K0 * ((x ^ (11 / 20 + ε) / 2 : ℝ) ^ (-(1 / 2 : ℝ))) := by
    intro m hm t
    have hmI : (⌊x ^ (11 / 20 + ε)⌋₊ : ℕ) < m ∧ m ≤ (⌊2 * x ^ (11 / 20 + ε)⌋₊ : ℕ) :=
      Finset.mem_Ioc.mp hm
    have hmr : (x ^ (11 / 20 + ε) / 2 : ℝ) ≤ (m : ℝ) := by
      have h1 : ((⌊x ^ (11 / 20 + ε)⌋₊ : ℕ) : ℝ) < (m : ℝ) := by exact_mod_cast hmI.1
      have h2 : x ^ (11 / 20 + ε) < ((⌊x ^ (11 / 20 + ε)⌋₊ : ℕ) : ℝ) + 1 := by
        have := Nat.lt_floor_add_one (x ^ (11 / 20 + ε))
        simpa using this
      have h4 : (2 : ℝ) ≤ x ^ (11 / 20 + ε) := hY2
      linarith
    have hm2 : (m : ℝ) ≤ 2 * x ^ (11 / 20 + ε) := by
      calc
        (m : ℝ) ≤ ((⌊2 * x ^ (11 / 20 + ε)⌋₊ : ℕ) : ℝ) := by exact_mod_cast hmI.2
        _ ≤ 2 * x ^ (11 / 20 + ε) := Nat.floor_le (show (0 : ℝ) ≤ 2 * x ^ (11 / 20 + ε) by positivity)
    have hmne : m ≠ 0 := by
      intro h
      rw [h] at hmI
      simp at hmI
    have hval : (upperNormCoeff ε (fun x m => v / D x m) x m : ℝ) =
        (v / D x m) * upperRawWeight ε (x ^ (11 / 20 + ε)) m := by
      unfold upperNormCoeff
      rw [if_pos ⟨hY2, hm⟩]
    have hraw : |upperRawWeight ε (x ^ (11 / 20 + ε)) m| ≤ 1 + 18 + 18 ^ 2 + 18 ^ 3 :=
      p04_raw_abs_le hε8 hY2 hmne hm2
    have hDc' : (0 : ℝ) < D x m := lt_of_lt_of_le hc (hDc x m)
    have hvD : |v / D x m| ≤ |v| / c := by
      rw [abs_div, abs_of_pos hDc', div_eq_mul_inv, div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_left (inv_anti₀ hc (hDc x m)) (abs_nonneg _)
    have hre : Complex.re ((1 / 2 : ℂ) + (t : ℝ) * I) = 1 / 2 := by
      norm_num [Complex.add_re, Complex.mul_re]
    have hx' : (0 : ℝ) < x := lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1) hx1
    have hm0 : (0 : ℝ) < (m : ℝ) := by
      have : (0 : ℝ) < x ^ (11 / 20 + ε) / 2 :=
        div_pos (Real.rpow_pos_of_pos hx' _) (by norm_num)
      linarith
    have hw : ‖((m : ℝ) : ℂ) ^ ((1 / 2 : ℂ) + (t : ℝ) * I)‖⁻¹ ≤
        (x ^ (11 / 20 + ε) / 2 : ℝ) ^ (-(1 / 2 : ℝ)) := by
      rw [p04_cpow_pos_norm_p523 hm0 _]
      have hlog : Real.log (x ^ (11 / 20 + ε) / 2) ≤ Real.log (m : ℝ) :=
        Real.log_le_log (by positivity) hmr
      have hmono : -(((1 / 2 : ℝ)) * Real.log (m : ℝ)) ≤ -(((1 / 2 : ℝ)) * Real.log (x ^ (11 / 20 + ε) / 2)) := by
        rw [neg_le_neg_iff]
        exact mul_le_mul_of_nonneg_left hlog (by norm_num)
      have e1 : (Real.exp ((1 / 2 : ℝ) * Real.log (m : ℝ)))⁻¹ =
          Real.exp (-(((1 / 2 : ℝ)) * Real.log (m : ℝ))) := (Real.exp_neg _).symm
      have e2 : (x ^ (11 / 20 + ε) / 2 : ℝ) ^ (-(1 / 2 : ℝ)) =
          Real.exp (-(((1 / 2 : ℝ)) * Real.log (x ^ (11 / 20 + ε) / 2))) := by
        have hp : 0 < x ^ (11 / 20 + ε) / 2 := div_pos (Real.rpow_pos_of_pos hx' _) (by norm_num)
        rw [Real.rpow_def_of_pos hp]
        congr 1
        ring
      rw [hre, e1, e2]
      exact Real.exp_le_exp.mpr hmono
    have hchi : ‖(1 : DirichletCharacter ℂ q) (m : ZMod q)‖ ≤ 1 := by
      by_cases h : IsUnit (m : ZMod q)
      · rw [MulChar.one_apply h]
        simp
      · rw [MulChar.map_nonunit _ h]
        simp
    have h1 : ‖((upperNormCoeff ε (fun x m => v / D x m) x m : ℂ) *
        (1 : DirichletCharacter ℂ q) (m : ZMod q))‖ ≤
        |v / D x m| * |upperRawWeight ε (x ^ (11 / 20 + ε)) m| := by
      rw [hval]
      have hn : ‖((v / D x m * upperRawWeight ε (x ^ (11 / 20 + ε)) m : ℝ) : ℂ)‖ =
          |v / D x m| * |upperRawWeight ε (x ^ (11 / 20 + ε)) m| := by
        rw [Complex.norm_real, Real.norm_eq_abs, abs_mul]
      calc
        ‖((v / D x m * upperRawWeight ε (x ^ (11 / 20 + ε)) m : ℝ) : ℂ) *
            (1 : DirichletCharacter ℂ q) (m : ZMod q)‖
            = ‖((v / D x m * upperRawWeight ε (x ^ (11 / 20 + ε)) m : ℝ) : ℂ)‖ *
                ‖(1 : DirichletCharacter ℂ q) (m : ZMod q)‖ := by
              rw [norm_mul]
        _ ≤ (|v / D x m| * |upperRawWeight ε (x ^ (11 / 20 + ε)) m|) * 1 := by
          rw [hn]
          exact mul_le_mul_of_nonneg_left hchi (by positivity)
        _ = |v / D x m| * |upperRawWeight ε (x ^ (11 / 20 + ε)) m| := by rw [mul_one]
    have hprod : |v / D x m| * |upperRawWeight ε (x ^ (11 / 20 + ε)) m| ≤ K0 := by
      refine le_trans (mul_le_mul hvD hraw (abs_nonneg (upperRawWeight ε (x ^ (11 / 20 + ε)) m))
        (by positivity : (0 : ℝ) ≤ |v| / c)) ?_
      exact le_of_eq (by dsimp [K0]; ring)
    calc
      ‖((upperNormCoeff ε (fun x m => v / D x m) x m : ℂ) *
          (1 : DirichletCharacter ℂ q) (m : ZMod q) / (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℝ) * I))‖
          = ‖((upperNormCoeff ε (fun x m => v / D x m) x m : ℂ) *
              (1 : DirichletCharacter ℂ q) (m : ZMod q))‖ * ‖(m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℝ) * I)‖⁻¹ := by
            rw [norm_div]
            exact div_eq_mul_inv _ _
      _ ≤ (|v / D x m| * |upperRawWeight ε (x ^ (11 / 20 + ε)) m|) *
          ((x ^ (11 / 20 + ε) / 2 : ℝ) ^ (-(1 / 2 : ℝ))) :=
        mul_le_mul h1 hw (by positivity) (by positivity)
      _ ≤ K0 * ((x ^ (11 / 20 + ε) / 2 : ℝ) ^ (-(1 / 2 : ℝ))) :=
        mul_le_mul_of_nonneg_right hprod (by positivity)
  have hscont : Continuous Gv := by
    dsimp [Gv]
    refine continuous_finset_sum _ fun m hm => ?_
    have hmne : (m : ℂ) ≠ 0 := by
      have hmI : (⌊x ^ (11 / 20 + ε)⌋₊ : ℕ) < m := (Finset.mem_Ioc.mp hm).1
      have : (0 : ℝ) < (m : ℝ) := by
        have h1 : ((⌊x ^ (11 / 20 + ε)⌋₊ : ℕ) : ℝ) < (m : ℝ) := by exact_mod_cast hmI
        have h2 : (0 : ℝ) ≤ (⌊x ^ (11 / 20 + ε)⌋₊ : ℕ) := by positivity
        linarith
      exact p04_cne_of_pos_p523 this
    exact (continuous_const.mul continuous_const).div
      (p04_cont_cpow_base_p523 _ hmne hscontσ)
      (fun _ => by simp [Complex.cpow_eq_zero_iff, hmne])
  have hGB : ∀ t : ℝ, ‖Gv t‖ ≤ K0 * (3 * Y * (Y / 2 : ℝ) ^ (-(1 / 2 : ℝ))) := by
    intro t
    dsimp [Gv]
    calc
      ‖∑ m ∈ rightInterval ε x, (upperNormCoeff ε (fun x m => v / D x m) x m : ℂ) *
          (1 : DirichletCharacter ℂ q) (m : ZMod q) / (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℝ) * I)‖
        ≤ ∑ m ∈ rightInterval ε x, ‖(upperNormCoeff ε (fun x m => v / D x m) x m : ℂ) *
          (1 : DirichletCharacter ℂ q) (m : ZMod q) / (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℝ) * I)‖ :=
          norm_sum_le _ _
      _ ≤ ∑ m ∈ rightInterval ε x, K0 * ((x ^ (11 / 20 + ε) / 2 : ℝ) ^ (-(1 / 2 : ℝ))) :=
          Finset.sum_le_sum fun m hm => hterm m hm t
      _ = (rightInterval ε x).card * (K0 * ((x ^ (11 / 20 + ε) / 2 : ℝ) ^ (-(1 / 2 : ℝ)))) := by
        rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (3 * Y) * (K0 * ((Y / 2 : ℝ) ^ (-(1 / 2 : ℝ)))) := by
        rw [← hYdef]
        exact mul_le_mul_of_nonneg_right hcard (by positivity)
      _ = K0 * (3 * Y * (Y / 2 : ℝ) ^ (-(1 / 2 : ℝ))) := by ring
  have hGB2 : (K0 * (3 * Y * (Y / 2 : ℝ) ^ (-(1 / 2 : ℝ)))) ^ 2 ≤ 18 * K0 ^ 2 * Y := by
    have h1 : ((Y / 2 : ℝ) ^ (-(1 / 2 : ℝ))) ^ 2 = 2 / Y := by
      have hYh : 0 < Y / 2 := by linarith
      have hA : (Y / 2 : ℝ) ^ (-(1 / 2 : ℝ) + -(1 / 2 : ℝ)) =
          (Y / 2 : ℝ) ^ (-(1 / 2 : ℝ)) * (Y / 2 : ℝ) ^ (-(1 / 2 : ℝ)) := Real.rpow_add hYh _ _
      have hB : (Y / 2 : ℝ) ^ (-(1 : ℝ)) = 2 / Y := by
        rw [Real.rpow_neg hYh.le, Real.rpow_one, ← one_div, one_div_div]
      calc
        ((Y / 2 : ℝ) ^ (-(1 / 2 : ℝ))) ^ 2 = (Y / 2 : ℝ) ^ (-(1 / 2 : ℝ) + -(1 / 2 : ℝ)) := by
          rw [hA, sq]
        _ = (Y / 2 : ℝ) ^ (-(1 : ℝ)) := by
          rw [show (-(1 / 2 : ℝ)) + -(1 / 2 : ℝ) = -(1 : ℝ) by norm_num]
        _ = 2 / Y := hB
    have hYne : Y ≠ 0 := ne_of_gt hY0
    have hYinv : Y * Y⁻¹ = 1 := mul_inv_cancel₀ hYne
    calc
      (K0 * (3 * Y * (Y / 2 : ℝ) ^ (-(1 / 2 : ℝ)))) ^ 2 = K0 ^ 2 * ((3 * Y) ^ 2 * (2 / Y)) := by
        rw [mul_pow, mul_pow, mul_pow, h1]
      _ = 18 * K0 ^ 2 * (Y * (Y * Y⁻¹)) := by
        rw [div_eq_mul_inv]
        ring
      _ = 18 * K0 ^ 2 * (Y * 1) := by rw [hYinv]
      _ ≤ 18 * K0 ^ 2 * Y := by rw [mul_one]
  obtain ⟨hintc, hb⟩ := p04_523_core_p523 (T := T) (Y := Y) (z := z)
    (GB := K0 * (3 * Y * (Y / 2 : ℝ) ^ (-(1 / 2 : ℝ)))) hTp hY2 hz0 hz1b Gv hscont hGB
    (show (0 : ℝ) ≤ K0 * (3 * Y * (Y / 2 : ℝ) ^ (-(1 / 2 : ℝ))) from
      mul_nonneg hK0 (by positivity))
    σ hsre hs0 hsn
    hscontσ hsmall Wd Hd (fun y => rfl) (fun y => rfl)
  refine ⟨hintc, ?_⟩
  have hqQ1 : (1 : ℝ) ≤ q * Q := by
    calc
      (1 : ℝ) ≤ (sieveQ ε x : ℝ) := hQ1
      _ = 1 * (sieveQ ε x : ℝ) := (one_mul _).symm
      _ ≤ ((q : ℝ) : ℝ) * (sieveQ ε x : ℝ) :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hq) (le_trans (by norm_num : (0 : ℝ) ≤ 1) hQ1)
  have hYne : Y ≠ 0 := ne_of_gt hY0
  have hzq : z ≤ 6 * (q * Q) / Y := by
    dsimp [Q]
    simpa only [mul_assoc] using hz2
  have hzle : 0 ≤ z := le_of_lt hz0
  have hT1 : (1 : ℝ) ≤ T := Real.one_le_exp (Real.rpow_nonneg (Real.log_nonneg hx1) _)
  have hTplus : T + T ^ 2 ≤ 2 * T ^ 2 := by nlinarith [sq_nonneg (T - 1)]
  have hTplus0 : 0 ≤ T + T ^ 2 := by positivity
  have eY : Y ^ (1 / 2 : ℝ) / Y = Y ^ (-(1 / 2 : ℝ)) := by
    have h := Real.rpow_sub hY0 (1 / 2 : ℝ) (1 : ℝ)
    norm_num [Real.rpow_one] at h
    exact h.symm
  calc
    ∫ y in (Y / 2)..(3 * Y), ‖Wd y - z * Hd y‖ ^ 2
        ≤ 5 * (K0 * (3 * Y * (Y / 2 : ℝ) ^ (-(1 / 2 : ℝ)))) ^ 2 * Y ^ 2 * z ^ 4 * (T + T ^ 2) ^ 2 := hb
    _ ≤ 5 * (18 * K0 ^ 2 * Y) * Y ^ 2 * ((6 * (q * Q) / Y) ^ 4) * ((2 * T ^ 2) ^ 2) := by
      have hz4 : z ^ 4 ≤ (6 * (q * Q) / Y) ^ 4 := pow_le_pow_left₀ hzle hzq 4
      have hT4' : (T + T ^ 2) ^ 2 ≤ (2 * T ^ 2) ^ 2 := pow_le_pow_left₀ hTplus0 hTplus 2
      have hz4' : z ^ 4 * (T + T ^ 2) ^ 2 ≤ (6 * (q * Q) / Y) ^ 4 * (2 * T ^ 2) ^ 2 :=
        mul_le_mul hz4 hT4' (show (0 : ℝ) ≤ (T + T ^ 2) ^ 2 by positivity)
          (show (0 : ℝ) ≤ (6 * (q * Q) / Y) ^ 4 by positivity)
      calc
        5 * (K0 * (3 * Y * (Y / 2 : ℝ) ^ (-(1 / 2 : ℝ)))) ^ 2 * Y ^ 2 * z ^ 4 * (T + T ^ 2) ^ 2
            = (5 * (K0 * (3 * Y * (Y / 2 : ℝ) ^ (-(1 / 2 : ℝ)))) ^ 2 * Y ^ 2) *
                (z ^ 4 * (T + T ^ 2) ^ 2) := by ring
        _ ≤ (5 * (18 * K0 ^ 2 * Y) * Y ^ 2) * (z ^ 4 * (T + T ^ 2) ^ 2) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hGB2 (show (0 : ℝ) ≤ 5 by norm_num))
              (sq_nonneg Y))
            (by positivity)
        _ ≤ (5 * (18 * K0 ^ 2 * Y) * Y ^ 2) * ((6 * (q * Q) / Y) ^ 4 * (2 * T ^ 2) ^ 2) :=
          mul_le_mul_of_nonneg_left hz4' (by positivity)
        _ = 5 * (18 * K0 ^ 2 * Y) * Y ^ 2 * ((6 * (q * Q) / Y) ^ 4) * ((2 * T ^ 2) ^ 2) := by ring
    _ = 466560 * K0 ^ 2 * T ^ 4 * (q * Q) ^ 4 / Y := by
      field_simp
      ring
    _ ≤ 466560 * K0 ^ 2 * T ^ 4 * (Y ^ (1 / 2 : ℝ) / 256) / Y := by
      have hX : 0 ≤ 466560 * K0 ^ 2 * T ^ 4 := by positivity
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hqq4 hX) hY0.le
    _ = (466560 / 256 : ℝ) * (K0 ^ 2 * T ^ 4 * (Y ^ (1 / 2 : ℝ) / Y)) := by ring
    _ = (466560 / 256 : ℝ) * (K0 ^ 2 * T ^ 4 * Y ^ (-(1 / 2 : ℝ))) := by rw [eY]
    _ ≤ 1823 * (K0 ^ 2 * T ^ 4 * Y ^ (-(1 / 2 : ℝ))) := by
      have h0 : 0 ≤ K0 ^ 2 * T ^ 4 * Y ^ (-(1 / 2 : ℝ)) := by positivity
      exact mul_le_mul_of_nonneg_right (by norm_num) h0
    _ = 1823 * K0 ^ 2 * T ^ 4 * Y ^ (-(1 / 2 : ℝ)) := by ring
    _ ≤ (1823 * K0 ^ 2 + 1) * (q * Q) ^ 2 * Y * Real.log x ^ (-A) :=
      p04_budget_p923 (by norm_num : (0 : ℝ) ≤ 1823) hY1 hqQ1 hT4 hK0 (Real.log_pos (by linarith : 1 < x)) hLQ
    _ ≤ max M (1823 * K0 ^ 2 + 1) * ((q : ℝ) * sieveQ ε x) ^ 2 * Y * Real.log x ^ (-A) := by
      have h1 : (q * Q) ^ 2 = ((q : ℝ) * sieveQ ε x) ^ 2 := by
        dsimp [Q]
      rw [h1]
      calc
        (1823 * K0 ^ 2 + 1) * ((q : ℝ) * sieveQ ε x) ^ 2 * Y * Real.log x ^ (-A)
            = (1823 * K0 ^ 2 + 1) * ((((q : ℝ) * sieveQ ε x) ^ 2 * Y) * Real.log x ^ (-A)) := by
              ring
        _ ≤ max M (1823 * K0 ^ 2 + 1) * ((((q : ℝ) * sieveQ ε x) ^ 2 * Y) * Real.log x ^ (-A)) :=
          mul_le_mul_of_nonneg_right (le_max_right _ _)
            (mul_nonneg (mul_nonneg (sq_nonneg ((q : ℝ) * sieveQ ε x)) hY0.le)
              (Real.rpow_nonneg (Real.log_nonneg hx1) _))
        _ = max M (1823 * K0 ^ 2 + 1) * ((q : ℝ) * sieveQ ε x) ^ 2 * Y * Real.log x ^ (-A) := by ring

/-- LEAF: the display 5.22 mean square estimate: the integral over the window of the squared
norm of z times the second Perron integral minus the constant window sum is bounded by
C (q Q)^2 Y (log x)^(-A), with its integrability clause. -/
theorem p04_principal_522
    {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1 / 10 ^ 8) (v : ℝ) {D : ℝ → ℕ → ℝ} {c K : ℝ}
    (hc : 0 < c) (hDc : ∀ x m, c ≤ D x m)
    (hDLip : ∀ x : ℝ, ∀ m ∈ rightInterval ε x, ∀ m' ∈ rightInterval ε x,
      |D x m - D x m'| ≤ K * |(m : ℝ) - m'| / x ^ (11 / 20 + ε))
    (hDpre : ∀ A : ℝ, 0 < A → ∃ C : ℝ, ∀ x : ℝ, C ≤ x → ∀ t : ℝ, t ≤ 2 * x ^ (11 / 20 + ε) →
      |∑ m ∈ (rightInterval ε x).filter (fun m : ℕ => (m : ℝ) ≤ t),
        (upperRawWeight ε (x ^ (11 / 20 + ε)) m - D x m / Real.log (x ^ (11 / 20 + ε)))| ≤
          C * x ^ (11 / 20 + ε) * Real.log x ^ (-A)) :
    ∀ A : ℝ, 0 < A → ∃ C : ℝ, ∀ x : ℝ, C ≤ x → ∀ q : ℕ,
      1 ≤ q → q ≤ sieveQ ε x →
      ∀ z : ℝ, (q * sieveQ ε x : ℝ) / (6 * x ^ (11 / 20 + ε)) ≤ z →
        z ≤ 6 * q * sieveQ ε x / x ^ (11 / 20 + ε) →
        let G : ℂ → ℂ := fun s =>
          ∑ m ∈ rightInterval ε x,
            (upperNormCoeff ε (fun x m => v / D x m) x m : ℂ) *
              (1 : DirichletCharacter ℂ q) (m : ZMod q) / (m : ℂ) ^ s
        let H : ℝ → ℂ := fun y =>
          ((2 * Real.pi : ℝ) : ℂ)⁻¹ *
            ∫ t in (-Real.exp (Real.log x ^ (1 / 3 : ℝ)))..(Real.exp (Real.log x ^ (1 / 3 : ℝ))),
              G ((1 / 2 : ℂ) + (t : ℂ) * I) * (y : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)
        IntervalIntegrable (fun y =>
          ‖z * H y -
            ∑ m ∈ (rightInterval ε x).filter
              (fun m : ℕ => y ≤ (m : ℝ) ∧ (m : ℝ) ≤ y + y * z),
              ((v / Real.log (x ^ (11 / 20 + ε)) : ℝ) : ℂ)‖ ^ 2) volume
          (x ^ (11 / 20 + ε) / 2) (3 * x ^ (11 / 20 + ε)) ∧
        ∫ y in (x ^ (11 / 20 + ε) / 2)..(3 * x ^ (11 / 20 + ε)),
          ‖z * H y -
            ∑ m ∈ (rightInterval ε x).filter
              (fun m : ℕ => y ≤ (m : ℝ) ∧ (m : ℝ) ≤ y + y * z),
              ((v / Real.log (x ^ (11 / 20 + ε)) : ℝ) : ℂ)‖ ^ 2 ≤
          C * ((q : ℝ) * sieveQ ε x) ^ 2 * x ^ (11 / 20 + ε) * Real.log x ^ (-A) := by
  sorry

/-- Assembly of the principal-character mean square from the three display estimates.
PROVED from p04_principal_518, p04_principal_523 and p04_principal_522. -/
theorem p04_principal_mean_square_split
    (h4 : Thm4.Theorem4Paper) (h9 : MeanValue132.Lemma9) {ε : ℝ} (hε : 0 < ε)
    (hε8 : ε ≤ 1 / 10 ^ 8) (v : ℝ) {D : ℝ → ℕ → ℝ} {c K : ℝ} (hc : 0 < c)
    (hDc : ∀ x m, c ≤ D x m)
    (hDLip : ∀ x : ℝ, ∀ m ∈ rightInterval ε x, ∀ m' ∈ rightInterval ε x,
      |D x m - D x m'| ≤ K * |(m : ℝ) - m'| / x ^ (11 / 20 + ε))
    (hDpre : ∀ A : ℝ, 0 < A → ∃ C : ℝ, ∀ x : ℝ, C ≤ x → ∀ t : ℝ, t ≤ 2 * x ^ (11 / 20 + ε) →
      |∑ m ∈ (rightInterval ε x).filter (fun m : ℕ => (m : ℝ) ≤ t),
        (upperRawWeight ε (x ^ (11 / 20 + ε)) m - D x m / Real.log (x ^ (11 / 20 + ε)))| ≤
          C * x ^ (11 / 20 + ε) * Real.log x ^ (-A))
    {A : ℝ} (hA : 0 < A) :
    ∃ C : ℝ, ∀ x : ℝ, C ≤ x → ∀ q : ℕ, 1 ≤ q → q ≤ sieveQ ε x →
      ∀ z : ℝ, (q * sieveQ ε x : ℝ) / (6 * x ^ (11 / 20 + ε)) ≤ z →
        z ≤ 6 * q * sieveQ ε x / x ^ (11 / 20 + ε) →
        ∫ y in (x ^ (11 / 20 + ε) / 2)..(3 * x ^ (11 / 20 + ε)),
          ‖∑ m ∈ (rightInterval ε x).filter
              (fun m : ℕ => y ≤ (m : ℝ) ∧ (m : ℝ) ≤ y + y * z),
            ((upperNormCoeff ε (fun x m => v / D x m) x m : ℂ) *
                (1 : DirichletCharacter ℂ q) (m : ZMod q) -
              Thm2.delta (1 : DirichletCharacter ℂ q) * (v : ℂ) /
                Real.log (x ^ (11 / 20 + ε)))‖ ^ 2 ≤
          C * ((q : ℝ) * sieveQ ε x) ^ 2 * x ^ (11 / 20 + ε) * Real.log x ^ (-A) := by
  obtain ⟨C1, h1⟩ := p04_principal_518 hε hε8 v hc hDc hDLip A hA
  obtain ⟨C2, h2⟩ := p04_principal_523 (D := D) hε hε8 v hc hDc A hA
  obtain ⟨C3, h3⟩ := p04_principal_522 hε hε8 v hc hDc hDLip hDpre A hA
  set K0 := max (max C1 C2) C3 with hK0
  set Kc := max K0 0 with hKc
  set X := max (max (max C1 C2) C3) 1 with hX
  refine ⟨max (9 * Kc) X, fun x hx q hq hqQ z hz1 hz2 => ?_⟩
  rcases max_le_iff.mp hx with ⟨hx9, hxX⟩
  have hxX' : max (max (max C1 C2) C3) 1 ≤ x := by simpa only [hX] using hxX
  have hx1 : 1 ≤ x := le_trans (le_max_right _ _) hxX'
  have hmax : max (max C1 C2) C3 ≤ x := le_trans (le_max_left _ _) hxX'
  have hxC1 : C1 ≤ x :=
    le_trans (le_trans (le_max_left C1 C2) (le_max_left _ _)) hmax
  have hxC2 : C2 ≤ x :=
    le_trans (le_trans (le_max_right C1 C2) (le_max_left _ _)) hmax
  have hxC3 : C3 ≤ x := le_trans (le_max_right _ _) hmax
  let G : ℂ → ℂ := fun s =>
    ∑ m ∈ rightInterval ε x,
      (upperNormCoeff ε (fun x m => v / D x m) x m : ℂ) *
        (1 : DirichletCharacter ℂ q) (m : ZMod q) / (m : ℂ) ^ s
  let W : ℝ → ℂ := fun y =>
    ((2 * Real.pi : ℝ) : ℂ)⁻¹ *
      ∫ t in (-Real.exp (Real.log x ^ (1 / 3 : ℝ)))..(Real.exp (Real.log x ^ (1 / 3 : ℝ))),
        G ((1 / 2 : ℂ) + (t : ℂ) * I) *
          ((((y + y * z : ℝ)) : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I) -
            (y : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)) / ((1 / 2 : ℂ) + (t : ℂ) * I)
  let H : ℝ → ℂ := fun y =>
    ((2 * Real.pi : ℝ) : ℂ)⁻¹ *
      ∫ t in (-Real.exp (Real.log x ^ (1 / 3 : ℝ)))..(Real.exp (Real.log x ^ (1 / 3 : ℝ))),
        G ((1 / 2 : ℂ) + (t : ℂ) * I) * (y : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)
  obtain ⟨hint1, hb1⟩ := h1 x hxC1 q hq hqQ z hz1 hz2
  obtain ⟨hint2, hb2⟩ := h2 x hxC2 q hq hqQ z hz1 hz2
  obtain ⟨hint3, hb3⟩ := h3 x hxC3 q hq hqQ z hz1 hz2
  set Y := x ^ (11 / 20 + ε) with hY
  have hYpos : 0 < Y := Real.rpow_pos_of_pos (by linarith) _
  have hY0 : 0 ≤ Y := hYpos.le
  have hab : Y / 2 ≤ 3 * Y := by linarith
  have hL0 : 0 ≤ Real.log x := Real.log_nonneg hx1
  have hLA : 0 ≤ Real.log x ^ (-A) := Real.rpow_nonneg hL0 _
  have hqQ0 : 0 ≤ (q : ℝ) * sieveQ ε x := by
    have hq0 : 0 ≤ (q : ℝ) := Nat.cast_nonneg q
    have hQ0 : 0 ≤ (sieveQ ε x : ℝ) := Nat.cast_nonneg _
    positivity
  set R0 : ℝ := ((q : ℝ) * sieveQ ε x) ^ 2 * Y * Real.log x ^ (-A) with hR0def
  have hR0 : 0 ≤ R0 := by
    rw [hR0def]
    have h1' : 0 ≤ ((q : ℝ) * sieveQ ε x) ^ 2 := sq_nonneg _
    positivity
  let Csum : ℝ → ℂ := fun y =>
    ∑ m ∈ (rightInterval ε x).filter (fun m : ℕ => y ≤ (m : ℝ) ∧ (m : ℝ) ≤ y + y * z),
      (upperNormCoeff ε (fun x m => v / D x m) x m : ℂ) *
        (1 : DirichletCharacter ℂ q) (m : ZMod q)
  let Msum : ℝ → ℂ := fun y =>
    ∑ m ∈ (rightInterval ε x).filter (fun m : ℕ => y ≤ (m : ℝ) ∧ (m : ℝ) ≤ y + y * z),
      ((v / Real.log (x ^ (11 / 20 + ε)) : ℝ) : ℂ)
  let f1 : ℝ → ℝ := fun y => ‖Csum y - W y‖ ^ 2
  let f2 : ℝ → ℝ := fun y => ‖W y - z * H y‖ ^ 2
  let f3 : ℝ → ℝ := fun y => ‖z * H y - Msum y‖ ^ 2
  have hint1f : IntervalIntegrable f1 volume (Y / 2) (3 * Y) := by
    simpa only [f1, Csum, W, Y, G] using hint1
  have hint2f : IntervalIntegrable f2 volume (Y / 2) (3 * Y) := by
    simpa only [f2, W, H, Y, G] using hint2
  have hint3f : IntervalIntegrable f3 volume (Y / 2) (3 * Y) := by
    simpa only [f3, H, Msum, Y, G] using hint3
  have hb1R : ∫ y in (Y / 2)..(3 * Y), f1 y ≤ C1 * R0 := by
    calc ∫ y in (Y / 2)..(3 * Y), f1 y
        ≤ C1 * ((q : ℝ) * sieveQ ε x) ^ 2 * Y * Real.log x ^ (-A) := by
          simpa only [f1, Csum, W, Y, G] using hb1
      _ = C1 * R0 := by rw [hR0def]; ring
  have hb2R : ∫ y in (Y / 2)..(3 * Y), f2 y ≤ C2 * R0 := by
    calc ∫ y in (Y / 2)..(3 * Y), f2 y
        ≤ C2 * ((q : ℝ) * sieveQ ε x) ^ 2 * Y * Real.log x ^ (-A) := by
          simpa only [f2, W, H, Y, G] using hb2
      _ = C2 * R0 := by rw [hR0def]; ring
  have hb3R : ∫ y in (Y / 2)..(3 * Y), f3 y ≤ C3 * R0 := by
    calc ∫ y in (Y / 2)..(3 * Y), f3 y
        ≤ C3 * ((q : ℝ) * sieveQ ε x) ^ 2 * Y * Real.log x ^ (-A) := by
          simpa only [f3, H, Msum, Y, G] using hb3
      _ = C3 * R0 := by rw [hR0def]; ring
  have hsum_eq : ∀ y : ℝ,
      (∑ m ∈ (rightInterval ε x).filter (fun m : ℕ => y ≤ (m : ℝ) ∧ (m : ℝ) ≤ y + y * z),
        ((upperNormCoeff ε (fun x m => v / D x m) x m : ℂ) *
            (1 : DirichletCharacter ℂ q) (m : ZMod q) -
          Thm2.delta (1 : DirichletCharacter ℂ q) * (v : ℂ) /
            Real.log (x ^ (11 / 20 + ε)))) =
      Csum y - Msum y := by
    intro y
    have hsub := p04_window_sum_sub
      (fun x m => upperNormCoeff ε (fun x m => v / D x m) x m) v ε x
      (1 : DirichletCharacter ℂ q)
      ((rightInterval ε x).filter (fun m : ℕ => y ≤ (m : ℝ) ∧ (m : ℝ) ≤ y + y * z))
    have hd : Thm2.delta (1 : DirichletCharacter ℂ q) = 1 := by simp [Thm2.delta]
    simpa only [Csum, Msum, hd, one_mul] using hsub
  have hpt : ∀ y : ℝ,
      ‖∑ m ∈ (rightInterval ε x).filter (fun m : ℕ => y ≤ (m : ℝ) ∧ (m : ℝ) ≤ y + y * z),
          ((upperNormCoeff ε (fun x m => v / D x m) x m : ℂ) *
              (1 : DirichletCharacter ℂ q) (m : ZMod q) -
            Thm2.delta (1 : DirichletCharacter ℂ q) * (v : ℂ) /
              Real.log (x ^ (11 / 20 + ε)))‖ ^ 2 ≤
        3 * (f1 y + f2 y + f3 y) := by
    intro y
    rw [hsum_eq y]
    simpa only [f1, f2, f3] using p04_pointwise_split (Csum y) (W y) (z * H y) (Msum y)
  let LHS : ℝ → ℝ := fun y =>
    ‖∑ m ∈ (rightInterval ε x).filter (fun m : ℕ => y ≤ (m : ℝ) ∧ (m : ℝ) ≤ y + y * z),
        ((upperNormCoeff ε (fun x m => v / D x m) x m : ℂ) *
            (1 : DirichletCharacter ℂ q) (m : ZMod q) -
          Thm2.delta (1 : DirichletCharacter ℂ q) * (v : ℂ) /
            Real.log (x ^ (11 / 20 + ε)))‖ ^ 2
  have hRint : IntervalIntegrable (fun y => 3 * (f1 y + f2 y + f3 y)) volume (Y / 2) (3 * Y) :=
    (((hint1f.add hint2f).add hint3f).const_mul 3)
  have hint_main : ∫ y in (Y / 2)..(3 * Y), LHS y ≤
      3 * (∫ y in (Y / 2)..(3 * Y), f1 y) +
        3 * (∫ y in (Y / 2)..(3 * Y), f2 y) +
        3 * (∫ y in (Y / 2)..(3 * Y), f3 y) := by
    by_cases hintL : IntervalIntegrable LHS volume (Y / 2) (3 * Y)
    · have hmono := intervalIntegral.integral_mono_on hab hintL hRint (fun y _ => hpt y)
      have hsplit : ∫ y in (Y / 2)..(3 * Y), 3 * (f1 y + f2 y + f3 y) =
          3 * (∫ y in (Y / 2)..(3 * Y), f1 y) +
            3 * (∫ y in (Y / 2)..(3 * Y), f2 y) +
            3 * (∫ y in (Y / 2)..(3 * Y), f3 y) := by
        rw [intervalIntegral.integral_const_mul,
          intervalIntegral.integral_add (hint1f.add hint2f) hint3f,
          intervalIntegral.integral_add hint1f hint2f]
        ring
      rw [← hsplit]
      exact hmono
    · rw [intervalIntegral.integral_undef hintL]
      have h1n : 0 ≤ ∫ y in (Y / 2)..(3 * Y), f1 y :=
        intervalIntegral.integral_nonneg hab (fun _ _ => by positivity)
      have h2n : 0 ≤ ∫ y in (Y / 2)..(3 * Y), f2 y :=
        intervalIntegral.integral_nonneg hab (fun _ _ => by positivity)
      have h3n : 0 ≤ ∫ y in (Y / 2)..(3 * Y), f3 y :=
        intervalIntegral.integral_nonneg hab (fun _ _ => by positivity)
      linarith
  have hC1K : C1 ≤ Kc := by
    have h1' : C1 ≤ K0 := le_trans (le_max_left _ _) (le_max_left _ _)
    rw [hKc]; exact le_trans h1' (le_max_left _ _)
  have hC2K : C2 ≤ Kc := by
    have h2' : C2 ≤ K0 := le_trans (le_max_right _ _) (le_max_left _ _)
    rw [hKc]; exact le_trans h2' (le_max_left _ _)
  have hC3K : C3 ≤ Kc := by
    have h3' : C3 ≤ K0 := le_max_right _ _
    rw [hKc]; exact le_trans h3' (le_max_left _ _)
  have hb1K : ∫ y in (Y / 2)..(3 * Y), f1 y ≤ Kc * R0 :=
    le_trans hb1R (mul_le_mul_of_nonneg_right hC1K hR0)
  have hb2K : ∫ y in (Y / 2)..(3 * Y), f2 y ≤ Kc * R0 :=
    le_trans hb2R (mul_le_mul_of_nonneg_right hC2K hR0)
  have hb3K : ∫ y in (Y / 2)..(3 * Y), f3 y ≤ Kc * R0 :=
    le_trans hb3R (mul_le_mul_of_nonneg_right hC3K hR0)
  have h3_1 : 0 ≤ (3 : ℝ) := by norm_num
  have s1 := mul_le_mul_of_nonneg_left hb1K h3_1
  have s2 := mul_le_mul_of_nonneg_left hb2K h3_1
  have s3 := mul_le_mul_of_nonneg_left hb3K h3_1
  have hmainR : ∫ y in (Y / 2)..(3 * Y), LHS y ≤ (9 * Kc) * R0 := by
    nlinarith [hint_main, s1, s2, s3]
  have hfinal : (9 * Kc) ≤ max (9 * Kc) X := le_max_left _ _
  have hmainC : ∫ y in (Y / 2)..(3 * Y), LHS y ≤ max (9 * Kc) X * R0 :=
    le_trans hmainR (mul_le_mul_of_nonneg_right hfinal hR0)
  have hstep1 : (∫ y in (x ^ (11 / 20 + ε) / 2)..(3 * x ^ (11 / 20 + ε)),
      ‖∑ m ∈ (rightInterval ε x).filter
          (fun m : ℕ => y ≤ (m : ℝ) ∧ (m : ℝ) ≤ y + y * z),
        ((upperNormCoeff ε (fun x m => v / D x m) x m : ℂ) *
            (1 : DirichletCharacter ℂ q) (m : ZMod q) -
          Thm2.delta (1 : DirichletCharacter ℂ q) * (v : ℂ) /
            Real.log (x ^ (11 / 20 + ε)))‖ ^ 2) = ∫ y in (Y / 2)..(3 * Y), LHS y := by
    simp only [LHS, Y]
  have heq : max (9 * Kc) X * R0 =
      max (9 * Kc) X * ((q : ℝ) * sieveQ ε x) ^ 2 * x ^ (11 / 20 + ε) *
        Real.log x ^ (-A) := by
    rw [hR0def, hY]; ring
  rw [hstep1, ← heq]
  exact hmainC

end LeanLab.BHP1997.DecompC165d
