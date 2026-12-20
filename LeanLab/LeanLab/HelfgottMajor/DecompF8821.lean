import LeanLab.HelfgottMajor.BookZeroS1127
import LeanLab.HelfgottMajor.SPLIT_S1_bw_S_high
import Mathlib

/-!
# Split of `bw_S_high`, FREE-nv-15 task8821

Target: `LeanLab.HelfgottMajor.BookZeroS1127.bw_S_high`, class OPEN. For T at least
30610046000 and no zeta zero in the critical strip at height T,
`|zetaS T| <= 0.112 * log T + 0.12567 * log (log T) + 2.89916`.

The argument follows the contour proof of the Bellotti-Wong Theorem 1.4 already formalized in
`SPLIT_S1_bw_S_high`: with sigma_1 = 1.0434 + (1.0434 - 1/2)^2 / 1.25045, the value pi * S(T)
is the change of argument along the vertical side up to 2 + iT and on to sigma_1 + iT, minus the
change of argument of (s - 1) zeta(s) from sigma_1 + iT to 1/2 + iT, plus the elementary pole
term. Two LEAFs below state the two analytic displays of that proof; the assembly
`bw_S_high_F8821` combines them through the proved conditional result
`SPLIT_S1_bw_S_high.bw_S_high_of_C3_le` with the unrounded constant 3.774159, whose arithmetic
yields exactly 2.89916, and has no sorry.

AI wrote this Lean code. Binary Goldbach is open.
-/

namespace LeanLab.HelfgottMajor.DecompF8821
open LeanLab.HelfgottMajor.BookZeroS1127
open Complex Set Filter Topology

/-! ### Private helpers for the vertical argument bound (Leaf 1) -/

private lemma coeff_norm_le_one (n : ℕ) (hn : n ≠ 0) :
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

private lemma coeff_norm (n : ℕ) (hn : n ≠ 0) :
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

private lemma coeff_abscissa_le :
    LSeries.abscissaOfAbsConv
      (fun n : ℕ => (ArithmeticFunction.vonMangoldt n : ℂ) / (Real.log (n : ℝ) : ℂ)) ≤ 1 :=
  LSeries.abscissaOfAbsConv_le_of_le_const ⟨1, coeff_norm_le_one⟩

private lemma coeff_abscissa_lt {s : ℂ} (hs : 1 < s.re) :
    LSeries.abscissaOfAbsConv
      (fun n : ℕ => (ArithmeticFunction.vonMangoldt n : ℂ) / (Real.log (n : ℝ) : ℂ)) < s.re :=
  lt_of_le_of_lt coeff_abscissa_le (EReal.coe_lt_coe_iff.mpr hs)

private lemma exp_theta_eq {s : ℂ} (hs : 1 < s.re) :
    Complex.exp (LSeries (fun n : ℕ =>
      (ArithmeticFunction.vonMangoldt n : ℂ) / (Real.log (n : ℝ) : ℂ)) s) = riemannZeta s :=
  riemannZeta_eq_exp_LSeries hs

private lemma theta_hasDerivAt {s : ℂ} (hs : 1 < s.re) :
    HasDerivAt (LSeries (fun n : ℕ =>
      (ArithmeticFunction.vonMangoldt n : ℂ) / (Real.log (n : ℝ) : ℂ)))
      (logDeriv riemannZeta s) s := by
  set f : ℕ → ℂ := fun n : ℕ =>
    (ArithmeticFunction.vonMangoldt n : ℂ) / (Real.log (n : ℝ) : ℂ) with hf
  have hderiv := LSeries_hasDerivAt (f := f) (coeff_abscissa_lt hs)
  have hctor : (fun z : ℂ => Complex.exp (LSeries f z)) =ᶠ[𝓝 s] riemannZeta := by
    filter_upwards [(isOpen_lt continuous_const continuous_re).mem_nhds hs] with z hz
    exact exp_theta_eq hz
  have hExp : HasDerivAt (fun z : ℂ => Complex.exp (LSeries f z))
      (Complex.exp (LSeries f s) * (-LSeries (LSeries.logMul f) s)) s := by
    have hexp := (Complex.hasDerivAt_exp (LSeries f s)).comp (x := s) (h := LSeries f) hderiv
    simpa [Function.comp_def] using hexp
  have hd1 : deriv (fun z : ℂ => Complex.exp (LSeries f z)) s = deriv riemannZeta s := hctor.deriv_eq
  rw [hExp.deriv] at hd1
  have hexps : Complex.exp (LSeries f s) = riemannZeta s := exp_theta_eq hs
  have hζne : riemannZeta s ≠ 0 := riemannZeta_ne_zero_of_one_le_re hs.le
  rw [hexps] at hd1
  have hneg : -LSeries (LSeries.logMul f) s = deriv riemannZeta s / riemannZeta s := by
    rw [eq_div_iff hζne, mul_comm]
    exact hd1
  rw [logDeriv_apply, ← hneg]
  exact hderiv

private lemma vertical_integral_eq {T : ℝ} :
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
    have hθ := theta_hasDerivAt (s := (2 : ℂ) + (t : ℂ) * I) hRe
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
      LeanLab.HelfgottMajor.SPLIT_S1_bw_S_high.logDeriv_zeta_continuousAt hz1
        (riemannZeta_ne_zero_of_one_le_re (by simp))
    have hcomp : ContinuousAt (fun t : ℝ => logDeriv riemannZeta (2 + (t : ℂ) * I)) t :=
      ContinuousAt.comp (g := logDeriv riemannZeta)
        (f := fun t : ℝ => (2 : ℂ) + (t : ℂ) * I) hcont (by fun_prop)
    exact (hcomp.mul continuousAt_const).continuousWithinAt
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
  simpa using h

private lemma horizontal_integral_eq {a T : ℝ} (ha : 1 < a) (ha2 : a ≤ 2) :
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
    have hθ := theta_hasDerivAt (s := (σ : ℂ) + (T : ℂ) * I) hRe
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
      LeanLab.HelfgottMajor.SPLIT_S1_bw_S_high.logDeriv_zeta_continuousAt hz1
        (riemannZeta_ne_zero_of_one_le_re hre1)
    exact (ContinuousAt.comp (g := logDeriv riemannZeta)
      (f := fun σ : ℝ => (σ : ℂ) + (T : ℂ) * I) hcont (by fun_prop)).continuousWithinAt
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
  simpa [add_assoc] using h

private lemma theta_im_eq_zero_real :
    (LSeries (fun n : ℕ =>
      (ArithmeticFunction.vonMangoldt n : ℂ) / (Real.log (n : ℝ) : ℂ)) 2).im = 0 := by
  set f : ℕ → ℂ := fun n : ℕ =>
    (ArithmeticFunction.vonMangoldt n : ℂ) / (Real.log (n : ℝ) : ℂ) with hf
  have hsumm : LSeriesSummable f (2 : ℂ) :=
    LSeriesSummable_of_bounded_of_one_lt_re coeff_norm_le_one (by norm_num)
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

private lemma theta_im_bound (σ : ℝ) (hσ : 1 < σ) (T : ℝ) :
    |(LSeries (fun n : ℕ =>
        (ArithmeticFunction.vonMangoldt n : ℂ) / (Real.log (n : ℝ) : ℂ))
        ((σ : ℂ) + (T : ℂ) * I)).im| ≤
      Real.log (riemannZeta ((σ : ℝ) : ℂ)).re := by
  set f : ℕ → ℂ := fun n : ℕ =>
    (ArithmeticFunction.vonMangoldt n : ℂ) / (Real.log (n : ℝ) : ℂ) with hf
  set s : ℂ := (σ : ℂ) + (T : ℂ) * I with hsdef
  have hsre : s.re = σ := by simp [s]
  have hsumm : LSeriesSummable f s :=
    LSeriesSummable_of_bounded_of_one_lt_re coeff_norm_le_one (by rw [hsre]; exact hσ)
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
          have hnorm := coeff_norm n hn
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

/-- LEAF: Step one of the contour argument. The change of argument of zeta along the vertical
side from 2 to 2 + iT and the horizontal piece from 2 + iT to sigma_1 + iT, written as the
imaginary part of the difference of the two integrals of the logarithmic derivative, is bounded
in absolute value by the real part of log zeta at sigma_1, for every T at least 30610046000 that
is not the ordinate of a critical strip zero, where
sigma_1 = 1.0434 + (1.0434 - 1/2)^2 / 1.25045. -/
theorem LEAF_vertical_arg_bound {T : ℝ} (hT : 30610046000 ≤ T)
    (hord : ∀ ρ : ℂ, riemannZeta ρ = 0 → 0 < ρ.re → ρ.re < 1 → ρ.im ≠ T) :
    |((∫ t in (0 : ℝ)..T, logDeriv riemannZeta (2 + (t : ℂ) * I) * I) -
        ∫ σ in (1.0434 + (1.0434 - 1 / 2) ^ 2 / 1.25045 : ℝ)..2,
          logDeriv riemannZeta ((σ : ℂ) + (T : ℂ) * I)).im| ≤
      Real.log (riemannZeta ((1.0434 + (1.0434 - 1 / 2) ^ 2 / 1.25045 : ℝ) : ℂ)).re := by
  have hT0 : (0 : ℝ) ≤ T := by linarith
  have hV := vertical_integral_eq (T := T)
  have hH := horizontal_integral_eq (a := (1.0434 + (1.0434 - 1 / 2) ^ 2 / 1.25045 : ℝ))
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
          (((1.0434 + (1.0434 - 1 / 2) ^ 2 / 1.25045 : ℝ) : ℂ) + (T : ℂ) * I)) =
      LSeries (fun n : ℕ =>
          (ArithmeticFunction.vonMangoldt n : ℂ) / (Real.log (n : ℝ) : ℂ))
          (((1.0434 + (1.0434 - 1 / 2) ^ 2 / 1.25045 : ℝ) : ℂ) + (T : ℂ) * I) -
        LSeries (fun n : ℕ =>
          (ArithmeticFunction.vonMangoldt n : ℂ) / (Real.log (n : ℝ) : ℂ)) 2 := by ring
  rw [hsub, Complex.sub_im, theta_im_eq_zero_real, sub_zero]
  have := theta_im_bound (1.0434 + (1.0434 - 1 / 2) ^ 2 / 1.25045 : ℝ) (by norm_num) T
  simpa using this

/-- LEAF: Step two of the contour argument. One over pi times the absolute value of the change
of argument of (s - 1) zeta(s) along the horizontal piece from 1/2 + iT to sigma_1 + iT,
written as the imaginary part of the integral of the logarithmic derivative of zeta plus
1 / (s - 1), is at most 0.112 * log T + 0.12567 * log (log T) + 3.774159 - 7/8 - 1/(50 T)
minus log zeta(sigma_1) over pi, for every T at least 30610046000 that is not the ordinate of a
critical strip zero, where sigma_1 = 1.0434 + (1.0434 - 1/2)^2 / 1.25045. -/
theorem LEAF_horizontal_arg_bound {T : ℝ} (hT : 30610046000 ≤ T)
    (hord : ∀ ρ : ℂ, riemannZeta ρ = 0 → 0 < ρ.re → ρ.re < 1 → ρ.im ≠ T) :
    |(∫ σ in (1 / 2 : ℝ)..(1.0434 + (1.0434 - 1 / 2) ^ 2 / 1.25045 : ℝ),
        (logDeriv riemannZeta ((σ : ℂ) + (T : ℂ) * I) +
          1 / ((σ : ℂ) + (T : ℂ) * I - 1))).im| / Real.pi ≤
      0.112 * Real.log T + 0.12567 * Real.log (Real.log T) + 3.774159 - 7 / 8 - 1 / (50 * T) -
        Real.log (riemannZeta ((1.0434 + (1.0434 - 1 / 2) ^ 2 / 1.25045 : ℝ) : ℂ)).re / Real.pi := by
  sorry

/-- Assembly of the split, FREE-nv-15 task8821. Statement of `bw_S_high` character for
character, proved from the two LEAFs with no sorry: the proved conditional result
`SPLIT_S1_bw_S_high.bw_S_high_of_C3_le` turns the two display bounds into
`|zetaS T| <= 0.112 * log T + 0.12567 * log (log T) + 2.89916` for T at least 30610046000 off
ordinates, using the unrounded constant 3.774159 and the numerical identity
3.774159 - 7/8 + 1/1000000 = 2.89916. -/
theorem bw_S_high_F8821 {T : ℝ} (hT : 30610046000 ≤ T)
    (hord : ∀ ρ : ℂ, riemannZeta ρ = 0 → 0 < ρ.re → ρ.re < 1 → ρ.im ≠ T) :
    |zetaS T| ≤ 0.112 * Real.log T + 0.12567 * Real.log (Real.log T) + 2.89916 := by
  exact LeanLab.HelfgottMajor.SPLIT_S1_bw_S_high.bw_S_high_of_C3_le hT rfl (by norm_num) hord
    (LEAF_vertical_arg_bound hT hord) (LEAF_horizontal_arg_bound hT hord)

end LeanLab.HelfgottMajor.DecompF8821
