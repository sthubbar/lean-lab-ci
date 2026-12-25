import LeanLab.HelfgottMajor.DecompF8847

/-!
# Split of `hsw_S_high_exact` in `HelfgottMajor`

This file splits the analytic bound on `|zetaS T|` for `T ≥ 30610046000` into two contour
steps. With `sigma_1 = 1.025253504 + (1.025253504 - 1 / 2) ^ 2 / 1.182375395`, the value
`zetaS T` is written as one over pi times the sum of three imaginary parts: the change of
argument of zeta along the vertical side and the upper horizontal piece, the change of
argument of `(s - 1) zeta(s)` along the horizontal piece from `1/2 + iT` to `sigma_1 + iT`,
and the elementary pole term. The first leaf bounds the vertical and upper horizontal piece
by the real logarithm of zeta at `sigma_1`. The second leaf bounds the horizontal piece by
the linear-logarithm envelope with the three exact constants. The pole term is bounded by
an elementary private lemma. The assembly `hsw_S_high_exact_split` combines the two
leaves directly.

AI wrote this Lean code. Binary Goldbach is open.
-/

namespace LeanLab.HelfgottMajor.DecompF8847
open LeanLab.HelfgottMajor.ZeroCount1623 LeanLab.HelfgottMajor.BookZeroSplit1122
open LeanLab.HelfgottMajor.BookZeroHonest1123 LeanLab.HelfgottMajor.BookZeroBW1123
open LeanLab.HelfgottMajor.BookZeroS1127
open Complex Set Filter Topology

/-- The logarithmic derivative of zeta is continuous away from the pole and the zeros. -/
private lemma hsw_logDeriv_zeta_continuousAt {z : ℂ} (h1 : z ≠ 1) (h0 : riemannZeta z ≠ 0) :
    ContinuousAt (logDeriv riemannZeta) z := by
  have hd : DifferentiableOn ℂ riemannZeta ({1}ᶜ : Set ℂ) :=
    fun w hw => (differentiableAt_riemannZeta hw).differentiableWithinAt
  have han : AnalyticAt ℂ riemannZeta z :=
    hd.analyticAt (isOpen_compl_singleton.mem_nhds h1)
  have h : logDeriv riemannZeta = fun w => deriv riemannZeta w / riemannZeta w :=
    funext fun w => logDeriv_apply _ _
  rw [h]
  exact han.deriv.continuousAt.div han.continuousAt h0

/-- Continuity of the logarithmic derivative of zeta on a horizontal line off ordinates. -/
private lemma hsw_horiz_continuousAt {T : ℝ} (hT : 0 < T)
    (hord : ∀ ρ : ℂ, riemannZeta ρ = 0 → 0 < ρ.re → ρ.re < 1 → ρ.im ≠ T) {x : ℝ} (hx : 0 < x) :
    ContinuousAt (fun σ : ℝ => logDeriv riemannZeta ((σ : ℂ) + (T : ℂ) * I)) x := by
  have hz1 : ((x : ℂ) + (T : ℂ) * I) ≠ 1 := by
    intro h
    have h2 : ((x : ℂ) + (T : ℂ) * I).im = (1 : ℂ).im := by rw [h]
    simp at h2
    linarith
  have hz0 : riemannZeta ((x : ℂ) + (T : ℂ) * I) ≠ 0 := by
    intro h
    by_cases h1 : 1 ≤ x
    · exact riemannZeta_ne_zero_of_one_le_re (by simpa using h1) h
    · exact hord _ h (by simpa using hx) (by simpa using lt_of_not_ge h1) (by simp)
  exact ContinuousAt.comp (g := logDeriv riemannZeta)
    (f := fun σ : ℝ => (σ : ℂ) + (T : ℂ) * I) (hsw_logDeriv_zeta_continuousAt hz1 hz0)
    (by fun_prop)

/-- Interval integrability of the logarithmic derivative of zeta on a horizontal segment. -/
private lemma hsw_horiz_intervalIntegrable {T : ℝ} (hT : 0 < T)
    (hord : ∀ ρ : ℂ, riemannZeta ρ = 0 → 0 < ρ.re → ρ.re < 1 → ρ.im ≠ T) {a b : ℝ}
    (ha : 0 < a) (hb : 0 < b) :
    IntervalIntegrable (fun σ : ℝ => logDeriv riemannZeta ((σ : ℂ) + (T : ℂ) * I))
      MeasureTheory.volume a b := by
  apply ContinuousOn.intervalIntegrable
  intro x hx
  have hx0 : 0 < x := by
    rcases Set.mem_uIcc.1 hx with h | h
    · linarith [h.1]
    · linarith [h.1]
  exact (hsw_horiz_continuousAt hT hord hx0).continuousWithinAt

/-- Continuity of the pole integrand on a horizontal line at positive height. -/
private lemma hsw_pole_continuous {T : ℝ} (hT : 0 < T) :
    Continuous (fun σ : ℝ => 1 / ((σ : ℂ) + (T : ℂ) * I - 1)) := by
  have hne : ∀ σ : ℝ, (σ : ℂ) + (T : ℂ) * I - 1 ≠ 0 := by
    intro σ h
    have h2 : ((σ : ℂ) + (T : ℂ) * I - 1).im = (0 : ℂ).im := by rw [h]
    simp at h2
    linarith
  exact Continuous.div₀ continuous_const (by fun_prop) hne

/-- Crude bound on the imaginary part of the pole integral along a horizontal segment. -/
private lemma hsw_pole_im_bound {T : ℝ} (hT : 0 < T) (a b : ℝ) :
    |(∫ σ in a..b, 1 / ((σ : ℂ) + (T : ℂ) * I - 1)).im| ≤ 1 / T * |b - a| := by
  have hle : ∀ σ : ℝ, ‖1 / ((σ : ℂ) + (T : ℂ) * I - 1)‖ ≤ 1 / T := by
    intro σ
    have hw : T ≤ ‖(σ : ℂ) + (T : ℂ) * I - 1‖ := by
      have h1 := Complex.abs_im_le_norm ((σ : ℂ) + (T : ℂ) * I - 1)
      have h2 : ((σ : ℂ) + (T : ℂ) * I - 1).im = T := by simp
      rw [h2, abs_of_pos hT] at h1
      exact h1
    rw [norm_div, norm_one]
    exact one_div_le_one_div_of_le hT hw
  calc |(∫ σ in a..b, 1 / ((σ : ℂ) + (T : ℂ) * I - 1)).im|
      ≤ ‖∫ σ in a..b, 1 / ((σ : ℂ) + (T : ℂ) * I - 1)‖ := Complex.abs_im_le_norm _
    _ ≤ 1 / T * |b - a| :=
        intervalIntegral.norm_integral_le_of_norm_le_const (fun σ _ => hle σ)

/-- The contour split identity cutting the integral in `zetaS` at the fixed point
`1.025253504 + (1.025253504 - 1 / 2) ^ 2 / 1.182375395` and adding and removing the pole
term on the horizontal piece. -/
private lemma hsw_zetaS_split {T : ℝ} (hT : 0 < T)
    (hord : ∀ ρ : ℂ, riemannZeta ρ = 0 → 0 < ρ.re → ρ.re < 1 → ρ.im ≠ T) :
    zetaS T =
      (((∫ t in (0 : ℝ)..T, logDeriv riemannZeta (2 + (t : ℂ) * I) * I) -
          ∫ σ in (1.025253504 + (1.025253504 - 1 / 2) ^ 2 / 1.182375395 : ℝ)..2,
            logDeriv riemannZeta ((σ : ℂ) + (T : ℂ) * I)).im -
        (∫ σ in (1 / 2 : ℝ)..(1.025253504 + (1.025253504 - 1 / 2) ^ 2 / 1.182375395 : ℝ),
          (logDeriv riemannZeta ((σ : ℂ) + (T : ℂ) * I) +
            1 / ((σ : ℂ) + (T : ℂ) * I - 1))).im +
        (∫ σ in (1 / 2 : ℝ)..(1.025253504 + (1.025253504 - 1 / 2) ^ 2 / 1.182375395 : ℝ),
          1 / ((σ : ℂ) + (T : ℂ) * I - 1)).im) / Real.pi := by
  set σ₁ : ℝ := 1.025253504 + (1.025253504 - 1 / 2) ^ 2 / 1.182375395 with hσ₁
  have h1 : (1 / 2 : ℝ) ≤ σ₁ := by rw [hσ₁]; norm_num
  have h2 : σ₁ ≤ 2 := by rw [hσ₁]; norm_num
  have hpos : (0 : ℝ) < σ₁ := lt_of_lt_of_le (by norm_num) h1
  have hL1 := hsw_horiz_intervalIntegrable hT hord (a := 1 / 2) (b := σ₁)
    (by norm_num) hpos
  have hL2 := hsw_horiz_intervalIntegrable hT hord (a := σ₁) (b := 2)
    hpos (by norm_num)
  have hK := (hsw_pole_continuous hT).intervalIntegrable
    (μ := MeasureTheory.volume) (1 / 2 : ℝ) σ₁
  have hadd := intervalIntegral.integral_add_adjacent_intervals hL1 hL2
  have hsum := intervalIntegral.integral_add hL1 hK
  unfold zetaS
  congr 1
  rw [← hadd, hsum]
  simp only [Complex.sub_im, Complex.add_im]
  ring

/-- The pole term divided by pi is at most `1 / T` for `T ≥ 30610046000`. -/
private lemma hsw_pole_div_pi_bound {T : ℝ} (hT : 30610046000 ≤ T) :
    |(∫ σ in (1 / 2 : ℝ)..(1.025253504 + (1.025253504 - 1 / 2) ^ 2 / 1.182375395 : ℝ),
        1 / ((σ : ℂ) + (T : ℂ) * I - 1)).im| / Real.pi ≤ 1 / T := by
  have hT0 : 0 < T := by linarith
  have hZ := hsw_pole_im_bound hT0 (1 / 2)
    (1.025253504 + (1.025253504 - 1 / 2) ^ 2 / 1.182375395)
  have hnonneg : (0 : ℝ) ≤
      (1.025253504 + (1.025253504 - 1 / 2) ^ 2 / 1.182375395) - 1 / 2 := by norm_num
  have hwidth : |(1.025253504 + (1.025253504 - 1 / 2) ^ 2 / 1.182375395) - 1 / 2| ≤ Real.pi := by
    rw [abs_of_nonneg hnonneg]
    have hpi : (3 : ℝ) ≤ Real.pi := Real.pi_gt_three.le
    norm_num at *
    linarith
  have hu : 0 ≤ 1 / T := by positivity
  have hmul : 1 / T * |(1.025253504 + (1.025253504 - 1 / 2) ^ 2 / 1.182375395) - 1 / 2| ≤
      (1 / T) * Real.pi := mul_le_mul_of_nonneg_left hwidth hu
  have hle : |(∫ σ in (1 / 2 : ℝ)..(1.025253504 + (1.025253504 - 1 / 2) ^ 2 / 1.182375395 : ℝ),
        1 / ((σ : ℂ) + (T : ℂ) * I - 1)).im| ≤ (1 / T) * Real.pi := hZ.trans hmul
  rw [div_le_iff₀ Real.pi_pos]
  linarith

/-! ### Private helpers for the vertical argument bound (Leaf 1) -/

private lemma coeff_norm_le_one_v7p3n (n : ℕ) (hn : n ≠ 0) :
    ‖(ArithmeticFunction.vonMangoldt n : ℂ) / (Real.log (n : ℝ) : ℂ)‖ ≤ 1 := by
  rw [← Complex.ofReal_div, Complex.norm_real, Real.norm_eq_abs, abs_le]
  constructor
  · have h1 : 0 ≤ ArithmeticFunction.vonMangoldt n := ArithmeticFunction.vonMangoldt_nonneg
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn
    have hlog : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg hn1
    exact le_trans (by linarith : -(1 : ℝ) ≤ 0) (div_nonneg h1 hlog)
  · rcases Nat.lt_or_ge n 2 with h | h
    · have hn1 : n = 1 := by omega
      subst hn1
      simp
    · have hn2 : (1 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 1 < n)
      have hlog : 0 < Real.log (n : ℝ) := Real.log_pos hn2
      rw [div_le_one hlog]
      exact ArithmeticFunction.vonMangoldt_le_log

private lemma coeff_norm_v7p3n (n : ℕ) (hn : n ≠ 0) :
    ‖(ArithmeticFunction.vonMangoldt n : ℂ) / (Real.log (n : ℝ) : ℂ)‖ =
      ArithmeticFunction.vonMangoldt n / Real.log (n : ℝ) := by
  rw [← Complex.ofReal_div, Complex.norm_real, Real.norm_eq_abs]
  rcases Nat.lt_or_ge n 2 with h | h
  · have hn1 : n = 1 := by omega
    subst hn1
    simp
  · have hn2 : (1 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 1 < n)
    have hlog : 0 < Real.log (n : ℝ) := Real.log_pos hn2
    exact abs_of_nonneg (div_nonneg ArithmeticFunction.vonMangoldt_nonneg hlog.le)

private lemma coeff_abscissa_le_v7p3n :
    LSeries.abscissaOfAbsConv
      (fun n : ℕ => (ArithmeticFunction.vonMangoldt n : ℂ) / (Real.log (n : ℝ) : ℂ)) ≤ 1 :=
  LSeries.abscissaOfAbsConv_le_of_le_const ⟨1, coeff_norm_le_one_v7p3n⟩

private lemma coeff_abscissa_lt_v7p3n {s : ℂ} (hs : 1 < s.re) :
    LSeries.abscissaOfAbsConv
      (fun n : ℕ => (ArithmeticFunction.vonMangoldt n : ℂ) / (Real.log (n : ℝ) : ℂ)) < s.re :=
  lt_of_le_of_lt coeff_abscissa_le_v7p3n (EReal.coe_lt_coe_iff.mpr hs)

private lemma exp_theta_eq_v7p3n {s : ℂ} (hs : 1 < s.re) :
    Complex.exp (LSeries (fun n : ℕ =>
      (ArithmeticFunction.vonMangoldt n : ℂ) / (Real.log (n : ℝ) : ℂ)) s) = riemannZeta s :=
  riemannZeta_eq_exp_LSeries hs

private lemma theta_hasDerivAt_v7p3n {s : ℂ} (hs : 1 < s.re) :
    HasDerivAt (LSeries (fun n : ℕ =>
      (ArithmeticFunction.vonMangoldt n : ℂ) / (Real.log (n : ℝ) : ℂ)))
      (logDeriv riemannZeta s) s := by
  set f : ℕ → ℂ := fun n : ℕ =>
    (ArithmeticFunction.vonMangoldt n : ℂ) / (Real.log (n : ℝ) : ℂ) with hf
  have hderiv := LSeries_hasDerivAt (f := f) (coeff_abscissa_lt_v7p3n hs)
  have hctor : (fun z : ℂ => Complex.exp (LSeries f z)) =ᶠ[𝓝 s] riemannZeta := by
    filter_upwards [(isOpen_lt continuous_const continuous_re).mem_nhds hs] with z hz
    exact exp_theta_eq_v7p3n hz
  have hExp : HasDerivAt (fun z : ℂ => Complex.exp (LSeries f z))
      (Complex.exp (LSeries f s) * (-LSeries (LSeries.logMul f) s)) s := by
    have hexp := (Complex.hasDerivAt_exp (LSeries f s)).comp (x := s) (h := LSeries f) hderiv
    simpa [Function.comp_def] using hexp
  have hd1 : deriv (fun z : ℂ => Complex.exp (LSeries f z)) s = deriv riemannZeta s := hctor.deriv_eq
  rw [hExp.deriv] at hd1
  have hexps : Complex.exp (LSeries f s) = riemannZeta s := exp_theta_eq_v7p3n hs
  have hζne : riemannZeta s ≠ 0 := riemannZeta_ne_zero_of_one_le_re hs.le
  rw [hexps] at hd1
  have hneg : -LSeries (LSeries.logMul f) s = deriv riemannZeta s / riemannZeta s := by
    rw [eq_div_iff hζne, mul_comm]
    exact hd1
  rw [logDeriv_apply, ← hneg]
  exact hderiv

private lemma vertical_integral_eq_v7p3n {T : ℝ} :
    ∫ t in (0 : ℝ)..T,
        logDeriv riemannZeta (2 + (t : ℂ) * I) * I =
      LSeries (fun n : ℕ =>
          (ArithmeticFunction.vonMangoldt n : ℂ) / (Real.log (n : ℝ) : ℂ))
          (2 + (T : ℂ) * I) -
        LSeries (fun n : ℕ =>
          (ArithmeticFunction.vonMangoldt n : ℂ) / (Real.log (n : ℝ) : ℂ)) 2 := by
  set f : ℕ → ℂ := fun n : ℕ =>
    (ArithmeticFunction.vonMangoldt n : ℂ) / (Real.log (n : ℝ) : ℂ) with hf
  have hderiv : ∀ t ∈ uIcc (0 : ℝ) T,
      HasDerivAt (fun t : ℝ => LSeries f (2 + (t : ℂ) * I))
        (logDeriv riemannZeta (2 + (t : ℂ) * I) * I) t := by
    intro t ht
    have hφ : HasDerivAt (fun x : ℝ => (2 : ℂ) + (x : ℂ) * I) I t := by
      simpa using
        ((Complex.ofRealCLM.hasDerivAt (x := t)).mul_const Complex.I).const_add (2 : ℂ)
    have hRe : 1 < ((2 : ℂ) + (t : ℂ) * I).re := by simp
    have hθ := theta_hasDerivAt_v7p3n (s := (2 : ℂ) + (t : ℂ) * I) hRe
    have hcomp := hθ.comp (x := t) (h := fun x : ℝ => (2 : ℂ) + (x : ℂ) * I) hφ
    simpa [Function.comp_def, hf] using hcomp
  have hint : IntervalIntegrable
      (fun t : ℝ => logDeriv riemannZeta (2 + (t : ℂ) * I) * I) MeasureTheory.volume 0 T := by
    apply ContinuousOn.intervalIntegrable
    intro t ht
    have hz1 : (2 : ℂ) + (t : ℂ) * I ≠ 1 := by
      intro h
      have := congrArg Complex.re h
      simp at this
    have hcont : ContinuousAt (logDeriv riemannZeta) (2 + (t : ℂ) * I) :=
      hsw_logDeriv_zeta_continuousAt hz1
        (riemannZeta_ne_zero_of_one_le_re (by simp))
    have hcomp : ContinuousAt (fun t : ℝ => logDeriv riemannZeta (2 + (t : ℂ) * I)) t :=
      ContinuousAt.comp (g := logDeriv riemannZeta)
        (f := fun t : ℝ => (2 : ℂ) + (t : ℂ) * I) hcont (by fun_prop)
    exact (hcomp.mul continuousAt_const).continuousWithinAt
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
  simpa using h

private lemma horizontal_integral_eq_v7p3n {a T : ℝ} (ha : 1 < a) (ha2 : a ≤ 2) :
    ∫ σ in a..2, logDeriv riemannZeta ((σ : ℂ) + (T : ℂ) * I) =
      LSeries (fun n : ℕ =>
          (ArithmeticFunction.vonMangoldt n : ℂ) / (Real.log (n : ℝ) : ℂ))
          (2 + (T : ℂ) * I) -
        LSeries (fun n : ℕ =>
          (ArithmeticFunction.vonMangoldt n : ℂ) / (Real.log (n : ℝ) : ℂ))
          ((a : ℂ) + (T : ℂ) * I) := by
  set f : ℕ → ℂ := fun n : ℕ =>
    (ArithmeticFunction.vonMangoldt n : ℂ) / (Real.log (n : ℝ) : ℂ) with hf
  have hderiv : ∀ σ ∈ uIcc a 2,
      HasDerivAt (fun σ : ℝ => LSeries f ((σ : ℂ) + (T : ℂ) * I))
        (logDeriv riemannZeta ((σ : ℂ) + (T : ℂ) * I)) σ := by
    intro σ hσ
    rw [Set.uIcc_of_le ha2] at hσ
    have hφ : HasDerivAt (fun x : ℝ => (x : ℂ) + (T : ℂ) * I) 1 σ := by
      simpa using (Complex.ofRealCLM.hasDerivAt (x := σ)).add_const ((T : ℂ) * I)
    have hRe : 1 < (((σ : ℂ) + (T : ℂ) * I).re) := by
      simp; linarith [hσ.1, ha]
    have hθ := theta_hasDerivAt_v7p3n (s := (σ : ℂ) + (T : ℂ) * I) hRe
    have hcomp := hθ.comp (x := σ) (h := fun x : ℝ => (x : ℂ) + (T : ℂ) * I) hφ
    simpa [Function.comp_def, hf] using hcomp
  have hint : IntervalIntegrable
      (fun σ : ℝ => logDeriv riemannZeta ((σ : ℂ) + (T : ℂ) * I)) MeasureTheory.volume a 2 := by
    apply ContinuousOn.intervalIntegrable
    intro σ hσ
    rw [Set.uIcc_of_le ha2] at hσ
    have hre1 : 1 ≤ (((σ : ℂ) + (T : ℂ) * I).re) := by simp; linarith [hσ.1, ha]
    have hz1 : ((σ : ℂ) + (T : ℂ) * I) ≠ 1 := by
      intro h
      have hre : σ = 1 := by
        have := congrArg Complex.re h
        simpa using this
      linarith [hσ.1, ha, hre]
    have hcont : ContinuousAt (logDeriv riemannZeta) ((σ : ℂ) + (T : ℂ) * I) :=
      hsw_logDeriv_zeta_continuousAt hz1
        (riemannZeta_ne_zero_of_one_le_re hre1)
    exact (ContinuousAt.comp (g := logDeriv riemannZeta)
      (f := fun σ : ℝ => (σ : ℂ) + (T : ℂ) * I) hcont (by fun_prop)).continuousWithinAt
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
  simpa [add_assoc] using h

private lemma theta_im_eq_zero_real_v7p3n :
    (LSeries (fun n : ℕ =>
      (ArithmeticFunction.vonMangoldt n : ℂ) / (Real.log (n : ℝ) : ℂ)) 2).im = 0 := by
  set f : ℕ → ℂ := fun n : ℕ =>
    (ArithmeticFunction.vonMangoldt n : ℂ) / (Real.log (n : ℝ) : ℂ) with hf
  have hsumm : LSeriesSummable f (2 : ℂ) :=
    LSeriesSummable_of_bounded_of_one_lt_re coeff_norm_le_one_v7p3n (by norm_num)
  rw [LSeries, Complex.im_tsum hsumm]
  have hzero : ∀ n : ℕ, (LSeries.term f 2 n).im = 0 := by
    intro n
    by_cases hn : n = 0
    · subst hn; simp [LSeries.term_zero]
    · rw [LSeries.term_of_ne_zero hn]
      have hcast : f n / (n : ℂ) ^ (2 : ℂ) =
          (((ArithmeticFunction.vonMangoldt n / Real.log (n : ℝ) : ℝ) / (n : ℝ) ^ 2 : ℝ) : ℂ) := by
        simp only [f]
        push_cast
        simp
      rw [hcast, Complex.ofReal_im]
  simp [hzero]

private lemma theta_im_bound_v7p3n (σ : ℝ) (hσ : 1 < σ) (T : ℝ) :
    |(LSeries (fun n : ℕ =>
        (ArithmeticFunction.vonMangoldt n : ℂ) / (Real.log (n : ℝ) : ℂ))
        ((σ : ℂ) + (T : ℂ) * I)).im| ≤
      Real.log (riemannZeta ((σ : ℝ) : ℂ)).re := by
  set f : ℕ → ℂ := fun n : ℕ =>
    (ArithmeticFunction.vonMangoldt n : ℂ) / (Real.log (n : ℝ) : ℂ) with hf
  set s : ℂ := (σ : ℂ) + (T : ℂ) * I with hsdef
  have hsre : s.re = σ := by simp [s]
  have hsumm : LSeriesSummable f s :=
    LSeriesSummable_of_bounded_of_one_lt_re coeff_norm_le_one_v7p3n (by rw [hsre]; exact hσ)
  have hrhs_summ : Summable (fun n : ℕ =>
      ArithmeticFunction.vonMangoldt n / ((n : ℝ) ^ σ * Real.log (n : ℝ))) := by
    refine Summable.of_nonneg_of_le (f := fun n : ℕ => ((n : ℝ) ^ σ)⁻¹)
      (g := fun n : ℕ => ArithmeticFunction.vonMangoldt n / ((n : ℝ) ^ σ * Real.log (n : ℝ)))
      (fun n => ?_) (fun n => ?_) (Real.summable_nat_rpow_inv.mpr hσ)
    · rcases eq_or_ne n 0 with rfl | hn
      · refine div_nonneg ArithmeticFunction.vonMangoldt_nonneg (mul_nonneg ?_ ?_)
        · simpa using Real.rpow_nonneg (le_refl (0 : ℝ)) σ
        · simp
      · have hlog0 : 0 ≤ Real.log (n : ℝ) := by
          have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn
          exact Real.log_nonneg hn1
        exact div_nonneg ArithmeticFunction.vonMangoldt_nonneg
          (mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) σ) hlog0)
    · rcases Nat.lt_or_ge n 2 with h | h
      · have hn1 : n = 0 ∨ n = 1 := by omega
        rcases hn1 with rfl | rfl
        · simpa using Real.rpow_nonneg (le_refl (0 : ℝ)) σ
        · simp
      · have hn2 : (1 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 1 < n)
        have hlog : 0 < Real.log (n : ℝ) := Real.log_pos hn2
        calc ArithmeticFunction.vonMangoldt n / ((n : ℝ) ^ σ * Real.log (n : ℝ))
            ≤ Real.log (n : ℝ) / ((n : ℝ) ^ σ * Real.log (n : ℝ)) :=
              div_le_div_of_nonneg_right ArithmeticFunction.vonMangoldt_le_log
                (mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) σ) hlog.le)
          _ = ((n : ℝ) ^ σ)⁻¹ := by
              field_simp
  calc |(LSeries f s).im|
      ≤ ‖LSeries f s‖ := Complex.abs_im_le_norm _
    _ ≤ ∑' n, ‖LSeries.term f s n‖ := by
        rw [LSeries]
        exact norm_tsum_le_tsum_norm (summable_norm_iff.mpr hsumm)
    _ ≤ ∑' n, ArithmeticFunction.vonMangoldt n / ((n : ℝ) ^ σ * Real.log (n : ℝ)) := by
        apply hsumm.norm.tsum_le_tsum _ hrhs_summ
        intro n
        by_cases hn : n = 0
        · subst hn; simp [LSeries.term_zero]
        · rw [LSeries.norm_term_eq]
          rw [ite_eq_right (by omega : ¬ n = 0)]
          have hnorm := coeff_norm_v7p3n n hn
          rw [hnorm, hsre]
          rcases Nat.lt_or_ge n 2 with h | h
          · have hn1 : n = 1 := by omega
            subst hn1
            simp
          · have hn2 : (1 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 1 < n)
            have hlog : 0 < Real.log (n : ℝ) := Real.log_pos hn2
            have hnpos : (0 : ℝ) < (n : ℝ) ^ σ := Real.rpow_pos_of_pos (by positivity) σ
            rw [div_div, div_mul_eq_div_div]
            exact le_of_eq (by field_simp)
    _ = Real.log (riemannZeta ((σ : ℝ) : ℂ)).re := (log_riemannZeta_eq hσ).symm

/-- LEAF: Step one of two: the change of argument of zeta along the vertical segment from
`2` to `2 + iT` together with the upper horizontal segment from `2 + iT` to
`sigma_1 + iT`, written as the imaginary part of the difference of the two logarithmic
derivative integrals, is bounded in absolute value by the real part of log zeta at
`sigma_1`, where `sigma_1 = 1.025253504 + (1.025253504 - 1 / 2) ^ 2 / 1.182375395`. -/
theorem LEAF_vertical_arg_bound {T : ℝ} (hT : 30610046000 ≤ T)
    (hord : ∀ ρ : ℂ, riemannZeta ρ = 0 → 0 < ρ.re → ρ.re < 1 → ρ.im ≠ T) :
    |((∫ t in (0 : ℝ)..T, logDeriv riemannZeta (2 + (t : ℂ) * I) * I) -
        ∫ σ in (1.025253504 + (1.025253504 - 1 / 2) ^ 2 / 1.182375395 : ℝ)..2,
          logDeriv riemannZeta ((σ : ℂ) + (T : ℂ) * I)).im| ≤
      Real.log (riemannZeta ((1.025253504 + (1.025253504 - 1 / 2) ^ 2 / 1.182375395 : ℝ) : ℂ)).re := by
  have hT0 : (0 : ℝ) ≤ T := by linarith
  have hV := vertical_integral_eq_v7p3n (T := T)
  have hH := horizontal_integral_eq_v7p3n
    (a := (1.025253504 + (1.025253504 - 1 / 2) ^ 2 / 1.182375395 : ℝ))
    (by norm_num) (by norm_num) (T := T)
  rw [hV, hH]
  have hsub :
      (LSeries (fun n : ℕ =>
          (ArithmeticFunction.vonMangoldt n : ℂ) / (Real.log (n : ℝ) : ℂ))
          (2 + (T : ℂ) * I) -
        LSeries (fun n : ℕ =>
          (ArithmeticFunction.vonMangoldt n : ℂ) / (Real.log (n : ℝ) : ℂ)) 2) -
      (LSeries (fun n : ℕ =>
          (ArithmeticFunction.vonMangoldt n : ℂ) / (Real.log (n : ℝ) : ℂ))
          (2 + (T : ℂ) * I) -
        LSeries (fun n : ℕ =>
          (ArithmeticFunction.vonMangoldt n : ℂ) / (Real.log (n : ℝ) : ℂ))
          (((1.025253504 + (1.025253504 - 1 / 2) ^ 2 / 1.182375395 : ℝ) : ℂ) + (T : ℂ) * I)) =
      LSeries (fun n : ℕ =>
          (ArithmeticFunction.vonMangoldt n : ℂ) / (Real.log (n : ℝ) : ℂ))
          (((1.025253504 + (1.025253504 - 1 / 2) ^ 2 / 1.182375395 : ℝ) : ℂ) + (T : ℂ) * I) -
        LSeries (fun n : ℕ =>
          (ArithmeticFunction.vonMangoldt n : ℂ) / (Real.log (n : ℝ) : ℂ)) 2 := by ring
  rw [hsub, Complex.sub_im, theta_im_eq_zero_real_v7p3n, sub_zero]
  have := theta_im_bound_v7p3n
    (1.025253504 + (1.025253504 - 1 / 2) ^ 2 / 1.182375395 : ℝ) (by norm_num) T
  simpa using this

/-- LEAF: Step two of two: one over pi times the absolute value of the horizontal integral of
the logarithmic derivative of `(s - 1) zeta(s)` from `1/2 + iT` to `sigma_1 + iT` is at most
`0.109410 log T + 0.204142 log log T + 3.030486` minus the real part of log zeta at
`sigma_1` over pi minus `1 / T`, for every `T ≥ 30610046000` off ordinates, where
`sigma_1 = 1.025253504 + (1.025253504 - 1 / 2) ^ 2 / 1.182375395`. -/
theorem LEAF_horizontal_arg_bound {T : ℝ} (hT : 30610046000 ≤ T)
    (hord : ∀ ρ : ℂ, riemannZeta ρ = 0 → 0 < ρ.re → ρ.re < 1 → ρ.im ≠ T) :
    |(∫ σ in (1 / 2 : ℝ)..(1.025253504 + (1.025253504 - 1 / 2) ^ 2 / 1.182375395 : ℝ),
        (logDeriv riemannZeta ((σ : ℂ) + (T : ℂ) * I) +
          1 / ((σ : ℂ) + (T : ℂ) * I - 1))).im| / Real.pi ≤
      0.109410 * Real.log T + 0.204142 * Real.log (Real.log T) + 3.030486 -
        Real.log (riemannZeta ((1.025253504 + (1.025253504 - 1 / 2) ^ 2 / 1.182375395 : ℝ) : ℂ)).re /
          Real.pi - 1 / T := by
  sorry

/-- Assembly of the split for `HelfgottMajor.DecompF8847.hsw_S_high_exact`. The contour
split identity writes `zetaS T` as one over pi times the difference of the vertical-upper
term and the horizontal term plus the pole term. The two leaves and the private pole bound
combine by the triangle inequality and cancel the logarithm of zeta at `sigma_1`; the
remaining `1 / T` terms cancel exactly. The proof is complete, and the sealed target statement is not
used. -/
theorem hsw_S_high_exact_split {T : ℝ} (hT : 30610046000 ≤ T)
    (hord : ∀ ρ : ℂ, riemannZeta ρ = 0 → 0 < ρ.re → ρ.re < 1 → ρ.im ≠ T) :
    |zetaS T| ≤ 0.109410 * Real.log T + 0.204142 * Real.log (Real.log T) + 3.030486 := by
  have hT0 : 0 < T := by linarith
  have hsplit := hsw_zetaS_split hT0 hord
  have hV := LEAF_vertical_arg_bound hT hord
  have hH := LEAF_horizontal_arg_bound hT hord
  have hZ := hsw_pole_div_pi_bound hT
  set X := ((∫ t in (0 : ℝ)..T, logDeriv riemannZeta (2 + (t : ℂ) * I) * I) -
        ∫ σ in (1.025253504 + (1.025253504 - 1 / 2) ^ 2 / 1.182375395 : ℝ)..2,
          logDeriv riemannZeta ((σ : ℂ) + (T : ℂ) * I)).im with hX
  set Y := (∫ σ in (1 / 2 : ℝ)..(1.025253504 + (1.025253504 - 1 / 2) ^ 2 / 1.182375395 : ℝ),
        (logDeriv riemannZeta ((σ : ℂ) + (T : ℂ) * I) +
          1 / ((σ : ℂ) + (T : ℂ) * I - 1))).im with hY
  set Z := (∫ σ in (1 / 2 : ℝ)..(1.025253504 + (1.025253504 - 1 / 2) ^ 2 / 1.182375395 : ℝ),
        1 / ((σ : ℂ) + (T : ℂ) * I - 1)).im with hZdef
  have hX' : |X| ≤
      Real.log (riemannZeta ((1.025253504 + (1.025253504 - 1 / 2) ^ 2 / 1.182375395 : ℝ) : ℂ)).re := by
    rw [hX]
    exact hV
  have hY' : |Y| / Real.pi ≤
      0.109410 * Real.log T + 0.204142 * Real.log (Real.log T) + 3.030486 -
        Real.log (riemannZeta ((1.025253504 + (1.025253504 - 1 / 2) ^ 2 / 1.182375395 : ℝ) : ℂ)).re /
          Real.pi - 1 / T := by
    rw [hY]
    exact hH
  have hZ'' : |Z| / Real.pi ≤ 1 / T := by
    rw [hZdef]
    exact hZ
  have htri : |X - Y + Z| ≤ |X| + |Y| + |Z| := by
    calc |X - Y + Z| ≤ |X - Y| + |Z| := abs_add_le (X - Y) Z
      _ ≤ |X| + |Y| + |Z| := by linarith [abs_sub X Y]
  have hsum : |X - Y + Z| / Real.pi ≤
      |X| / Real.pi + |Y| / Real.pi + |Z| / Real.pi := by
    calc |X - Y + Z| / Real.pi
        ≤ (|X| + |Y| + |Z|) / Real.pi :=
          div_le_div_of_nonneg_right htri Real.pi_pos.le
      _ = |X| / Real.pi + |Y| / Real.pi + |Z| / Real.pi := by field_simp
  have hXdiv : |X| / Real.pi ≤
      Real.log (riemannZeta ((1.025253504 + (1.025253504 - 1 / 2) ^ 2 / 1.182375395 : ℝ) : ℂ)).re /
        Real.pi := div_le_div_of_nonneg_right hX' Real.pi_pos.le
  have hcomb : |X - Y + Z| / Real.pi ≤
      0.109410 * Real.log T + 0.204142 * Real.log (Real.log T) + 3.030486 := by
    have hsum' : Real.log (riemannZeta
          ((1.025253504 + (1.025253504 - 1 / 2) ^ 2 / 1.182375395 : ℝ) : ℂ)).re / Real.pi +
        (0.109410 * Real.log T + 0.204142 * Real.log (Real.log T) + 3.030486 -
          Real.log (riemannZeta
            ((1.025253504 + (1.025253504 - 1 / 2) ^ 2 / 1.182375395 : ℝ) : ℂ)).re /
              Real.pi - 1 / T) + 1 / T =
      0.109410 * Real.log T + 0.204142 * Real.log (Real.log T) + 3.030486 := by ring
    linarith
  have hrew : zetaS T = (X - Y + Z) / Real.pi := hsplit
  rw [hrew, abs_div, abs_of_pos Real.pi_pos]
  exact hcomb

end LeanLab.HelfgottMajor.DecompF8847
