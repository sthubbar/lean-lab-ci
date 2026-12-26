/-
P0069 page 24. The boundary contribution of a sharp cutoff in a tapered window.
AI wrote the Lean code. Goldbach is open.
-/
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Tactic

namespace LeanLab.BHP1997.LowerSupply795.Recut888

open MeasureTheory

/-- P0069 page 24, display 4.1. If a smooth weight vanishes at the left endpoint, its
right endpoint gives a lower bound for the oscillatory integral up to terms from its
first and second derivatives. This is the continuous estimate for a sharp cut in a
tapered window. -/
theorem oscillatory_integral_endpoint_lower_bound {a b t : ℝ} (hab : a ≤ b)
    (f f₁ f₂ : ℝ → ℂ) (h₀ : f a = 0)
    (hf₁ : ∀ u ∈ Set.Icc a b, HasDerivAt f (f₁ u) u)
    (hf₂ : ∀ u ∈ Set.Icc a b, HasDerivAt f₁ (f₂ u) u)
    (hcont₂ : ContinuousOn f₂ (Set.Icc a b)) :
    |t| * ‖f b‖ ≤ |t| ^ 2 * ‖∫ u in a..b, f u * Complex.exp ((t : ℂ) * Complex.I * u)‖ +
      ‖f₁ b‖ + ‖f₁ a‖ + ∫ u in a..b, ‖f₂ u‖ := by
  let z : ℂ := (t : ℂ) * Complex.I
  let phase (u : ℝ) := Complex.exp (z * u)
  have hz : ‖z‖ = |t| := by simp [z]
  have hphase_norm (u : ℝ) : ‖phase u‖ = 1 := by
    simp [phase, z, Complex.norm_exp, Complex.mul_re, Complex.mul_im]
  have hphase_deriv (u : ℝ) : HasDerivAt phase (z * phase u) u := by
    have h := ((Complex.ofRealCLM.hasDerivAt (x := u)).const_mul z).cexp
    simpa [phase, mul_comm] using h
  have hphase_cont : Continuous phase := continuous_iff_continuousAt.mpr
    fun u => (hphase_deriv u).continuousAt
  have hparts (w w' : ℝ → ℂ) (hw : ∀ u ∈ Set.Icc a b, HasDerivAt w (w' u) u)
      (hc : ContinuousOn w' (Set.Icc a b)) :
      z * (∫ u in a..b, w u * phase u) =
        w b * phase b - w a * phase a - ∫ u in a..b, w' u * phase u := by
    rw [← intervalIntegral.integral_const_mul]
    have eq := intervalIntegral.integral_mul_deriv_eq_deriv_mul (a := a) (b := b)
      (fun u hu => hw u (by simpa only [Set.uIcc_of_le hab] using hu)) (fun u _ => hphase_deriv u)
      ((intervalIntegrable_iff_integrableOn_Icc_of_le hab).mpr hc.integrableOn_Icc) ((continuous_const.mul hphase_cont).intervalIntegrable _ _)
    convert eq using 1
    apply intervalIntegral.integral_congr
    intro u hu
    ring
  have hcont₁ : ContinuousOn f₁ (Set.Icc a b) :=
    fun u hu => (hf₂ u hu).continuousAt.continuousWithinAt
  have h₁ := hparts f f₁ hf₁ hcont₁
  have h₂ := hparts f₁ f₂ hf₂ hcont₂
  let J := ∫ u in a..b, f₁ u * phase u
  have he : f b * phase b = z * (∫ u in a..b, f u * phase u) + J := by
    rw [h₁, h₀, zero_mul, sub_zero]
    dsimp [J]
    ring
  have hend := norm_add_le (z * (∫ u in a..b, f u * phase u)) J
  rw [← he, norm_mul, hphase_norm, mul_one, norm_mul, hz] at hend
  have herr : |t| * ‖J‖ ≤ ‖f₁ b‖ + ‖f₁ a‖ + ∫ u in a..b, ‖f₂ u‖ := calc
    _ = ‖z * J‖ := by rw [norm_mul, hz]
    _ = ‖f₁ b * phase b - f₁ a * phase a - ∫ u in a..b, f₂ u * phase u‖ := by
      change ‖z * (∫ u in a..b, f₁ u * phase u)‖ = _
      rw [h₂]
    _ ≤ ‖f₁ b * phase b - f₁ a * phase a‖ + ‖∫ u in a..b, f₂ u * phase u‖ :=
      norm_sub_le _ _
    _ ≤ _ := by
      apply add_le_add
      · simpa only [norm_mul, hphase_norm, mul_one] using
          norm_sub_le (f₁ b * phase b) (f₁ a * phase a)
      · simpa only [norm_mul, hphase_norm, mul_one] using
          intervalIntegral.norm_integral_le_integral_norm (f := fun u => f₂ u * phase u) hab
  change |t| * ‖f b‖ ≤
    |t| ^ 2 * ‖∫ u in a..b, f u * phase u‖ + ‖f₁ b‖ + ‖f₁ a‖ + ∫ u in a..b, ‖f₂ u‖
  nlinarith [mul_le_mul_of_nonneg_left hend (abs_nonneg t)]


/-- P0069 page 24. A sharp cutoff with a nonzero right endpoint keeps a reciprocal
height contribution after the density factor is inserted on the logarithmic scale. -/
theorem sharp_cutoff_density_integral_lower_bound {a L t W : ℝ}
    (ha : -1 ≤ a) (ha₀ : a ≤ 0) (hL : 2 ≤ L) (ht : t ≠ 0) (hW : 0 ≤ W)
    (hWheight : 36 * W ≤ |t|) (w w₁ w₂ : ℝ → ℂ)
    (hleft : w a = 0) (hright : ‖w 0‖ = 1)
    (hw₁ : ∀ u ∈ Set.Icc a 0, HasDerivAt w (w₁ u) u)
    (hw₂ : ∀ u ∈ Set.Icc a 0, HasDerivAt w₁ (w₂ u) u)
    (hcont : ContinuousOn w₂ (Set.Icc a 0))
    (hwbound : ∀ u ∈ Set.Icc a 0, ‖w u‖ ≤ W ∧ ‖w₁ u‖ ≤ W ∧ ‖w₂ u‖ ≤ W) :
    1 / (2 * |t|) ≤
      ‖∫ u in a..0, w u * ((L : ℂ) / ((L : ℂ) + u)) *
        Complex.exp ((t : ℂ) * Complex.I * u)‖ := by
  let d (u : ℝ) := (L : ℂ) + (u : ℂ)
  let r (u : ℝ) := (L : ℂ) / d u
  let r₁ (u : ℝ) := -r u / d u
  let r₂ (u : ℝ) := 2 * r u / (d u * d u)
  have hd_bound {u : ℝ} (hu : u ∈ Set.Icc a 0) : L / 2 ≤ ‖d u‖ := by
    rw [show d u = ((L + u : ℝ) : ℂ) by simp [d], Complex.norm_real,
      Real.norm_of_nonneg (by linarith [ha.trans hu.1] : 0 ≤ L + u)]
    linarith [ha.trans hu.1]
  have hd_one {u : ℝ} (hu : u ∈ Set.Icc a 0) : 1 ≤ ‖d u‖ := by
    linarith [hd_bound hu]
  have hd_ne {u : ℝ} (hu : u ∈ Set.Icc a 0) : d u ≠ 0 := by
    intro hd
    exact (not_le_of_gt zero_lt_one) (by simpa [hd] using hd_one hu)
  have hd_deriv (u : ℝ) : HasDerivAt d 1 u :=
    (Complex.ofRealCLM.hasDerivAt (x := u)).const_add (L : ℂ)
  have hr₁ {u : ℝ} (hu : u ∈ Set.Icc a 0) : HasDerivAt r (r₁ u) u := by
    convert (hasDerivAt_const u (L : ℂ)).div (hd_deriv u) (hd_ne hu) using 1
    dsimp [r₁, r]
    field_simp [hd_ne hu]
    ring
  have hr₂ {u : ℝ} (hu : u ∈ Set.Icc a 0) : HasDerivAt r₁ (r₂ u) u := by
    convert (hr₁ hu).neg.div (hd_deriv u) (hd_ne hu) using 1
    dsimp [r₂, r₁, r]
    field_simp [hd_ne hu]
    ring
  have hr_bound {u : ℝ} (hu : u ∈ Set.Icc a 0) : ‖r u‖ ≤ 2 := by
    rw [show ‖r u‖ = L / ‖d u‖ by simp [r, abs_of_nonneg (by linarith : 0 ≤ L)],
      div_le_iff₀ (by linarith [hd_one hu] : 0 < ‖d u‖)]
    linarith [hd_bound hu]
  have hr₁_bound {u : ℝ} (hu : u ∈ Set.Icc a 0) : ‖r₁ u‖ ≤ 2 := by
    rw [show ‖r₁ u‖ = ‖r u‖ / ‖d u‖ by simp [r₁],
      div_le_iff₀ (by linarith [hd_one hu] : 0 < ‖d u‖)]
    linarith [hr_bound hu, hd_one hu]
  have hr₂_bound {u : ℝ} (hu : u ∈ Set.Icc a 0) : ‖r₂ u‖ ≤ 4 := by
    rw [show ‖r₂ u‖ = 2 * ‖r u‖ / (‖d u‖ * ‖d u‖) by simp [r₂],
      div_le_iff₀ (mul_pos (zero_lt_one.trans_le (hd_one hu)) (zero_lt_one.trans_le (hd_one hu)))]
    nlinarith [hr_bound hu, hd_one hu]
  let f (u : ℝ) := w u * r u
  let f₁ (u : ℝ) := w₁ u * r u + w u * r₁ u
  let f₂ (u : ℝ) := w₂ u * r u + w₁ u * r₁ u + (w₁ u * r₁ u + w u * r₂ u)
  have hf₁ (u : ℝ) (hu : u ∈ Set.Icc a 0) : HasDerivAt f (f₁ u) u :=
    (hw₁ u hu).mul (hr₁ hu)
  have hf₂ (u : ℝ) (hu : u ∈ Set.Icc a 0) : HasDerivAt f₁ (f₂ u) u :=
    ((hw₂ u hu).mul (hr₁ hu)).add ((hw₁ u hu).mul (hr₂ hu))
  have hrc : ContinuousOn r (Set.Icc a 0) := fun u hu => (hr₁ hu).continuousAt.continuousWithinAt
  have hr₁c : ContinuousOn r₁ (Set.Icc a 0) := fun u hu => (hr₂ hu).continuousAt.continuousWithinAt
  have hdc : ContinuousOn d (Set.Icc a 0) :=
    fun u _ => (hd_deriv u).continuousAt.continuousWithinAt
  have hr₂c : ContinuousOn r₂ (Set.Icc a 0) :=
    (continuousOn_const.mul hrc).div (hdc.mul hdc) fun u hu => mul_ne_zero (hd_ne hu) (hd_ne hu)
  have hwc : ContinuousOn w (Set.Icc a 0) := fun u hu => (hw₁ u hu).continuousAt.continuousWithinAt
  have hw₁c : ContinuousOn w₁ (Set.Icc a 0) := fun u hu => (hw₂ u hu).continuousAt.continuousWithinAt
  have hf₂c : ContinuousOn f₂ (Set.Icc a 0) :=
    ((hcont.mul hrc).add (hw₁c.mul hr₁c)).add ((hw₁c.mul hr₁c).add (hwc.mul hr₂c))
  have hf₁_bound {u : ℝ} (hu : u ∈ Set.Icc a 0) : ‖f₁ u‖ ≤ 4 * W := by
    calc
      _ ≤ ‖w₁ u * r u‖ + ‖w u * r₁ u‖ := norm_add_le _ _
      _ ≤ W * 2 + W * 2 := by
        simp only [norm_mul]
        exact add_le_add
          (mul_le_mul (hwbound u hu).2.1 (hr_bound hu) (norm_nonneg _) hW)
          (mul_le_mul (hwbound u hu).1 (hr₁_bound hu) (norm_nonneg _) hW)
      _ = _ := by ring
  have hf₂_bound {u : ℝ} (hu : u ∈ Set.Icc a 0) : ‖f₂ u‖ ≤ 10 * W := by
    have hprod₁ : ‖w₂ u * r u‖ ≤ W * 2 := by
      rw [norm_mul]
      exact mul_le_mul (hwbound u hu).2.2 (hr_bound hu) (norm_nonneg _) hW
    have hprod₂ : ‖w₁ u * r₁ u‖ ≤ W * 2 := by
      rw [norm_mul]
      exact mul_le_mul (hwbound u hu).2.1 (hr₁_bound hu) (norm_nonneg _) hW
    have hprod₃ : ‖w u * r₂ u‖ ≤ W * 4 := by
      rw [norm_mul]
      exact mul_le_mul (hwbound u hu).1 (hr₂_bound hu) (norm_nonneg _) hW
    calc
      _ ≤ (‖w₂ u * r u‖ + ‖w₁ u * r₁ u‖) + (‖w₁ u * r₁ u‖ + ‖w u * r₂ u‖) :=
        (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) (norm_add_le _ _))
      _ ≤ (W * 2 + W * 2) + (W * 2 + W * 4) :=
        add_le_add (add_le_add hprod₁ hprod₂) (add_le_add hprod₂ hprod₃)
      _ = _ := by ring
  have hLf : f a = 0 := by simp [f, hleft]
  have hRf : ‖f 0‖ = 1 := by
    have hd₀ := hd_ne ⟨ha₀, le_rfl⟩
    simp [f, r, d, hright, show (L : ℂ) ≠ 0 by simpa [d] using hd₀]
  have herror : (∫ u in a..0, ‖f₂ u‖) ≤ 10 * W := by
    have hmono := intervalIntegral.integral_mono_on (μ := volume) ha₀
      ((intervalIntegrable_iff_integrableOn_Icc_of_le ha₀).mpr hf₂c.norm.integrableOn_Icc)
      (intervalIntegrable_const (a := a) (b := 0) (c := 10 * W))
      (fun u hu => hf₂_bound hu)
    rw [intervalIntegral.integral_const, smul_eq_mul] at hmono
    exact hmono.trans (by nlinarith [mul_nonneg (show 0 ≤ a + 1 by linarith) hW])
  have hmain := oscillatory_integral_endpoint_lower_bound ha₀ f f₁ f₂ hLf hf₁ hf₂ hf₂c
    (t := t)
  rw [hRf, mul_one] at hmain
  have htpos : 0 < |t| := abs_pos.mpr ht
  have hb := hf₁_bound ⟨ha₀, le_rfl⟩
  have hA := hf₁_bound ⟨le_rfl, ha₀⟩
  have hbig :
      |t| / 2 ≤ |t| ^ 2 * ‖∫ u in a..0, f u * Complex.exp ((t : ℂ) * Complex.I * u)‖ := by
    linarith
  have hscaled := (le_of_mul_le_mul_left
    (show |t| * (1 / (2 * |t|)) ≤
      |t| * ‖∫ u in a..0, f u * Complex.exp ((t : ℂ) * Complex.I * u)‖ by
      apply le_of_mul_le_mul_left ?_ htpos
      rw [show |t| * (|t| * (1 / (2 * |t|))) = |t| / 2 by field_simp, ← mul_assoc, ← pow_two]
      exact hbig) htpos)
  exact hscaled

/-- P0069 page 24. On a dyadic half window, the substitution y equals x times
the exponential of the new variable puts the prime density integral in Fourier form. -/
theorem half_window_density_integral_log_change {x : ℝ} (hx : 2 ≤ Real.log x)
    (hpos : 0 < x) (t : ℝ) (W : ℝ → ℝ) (hW : Continuous W) :
    (∫ y in (x / 2)..x, (W (y / x) : ℂ) *
      (y : ℂ) ^ (-(1 / 2 + (t : ℂ) * Complex.I)) / (Real.log y : ℂ)) =
      (Complex.exp ((Real.log x : ℂ) * (1 / 2 - (t : ℂ) * Complex.I)) /
        (Real.log x : ℂ)) *
        ∫ u in (-Real.log 2)..0, (W (Real.exp u) : ℂ) * (Real.exp (u / 2) : ℂ) *
          ((Real.log x : ℂ) / ((Real.log x : ℂ) + u)) *
          Complex.exp ((-t : ℂ) * Complex.I * u) := by
  let g (u : ℝ) := x * Real.exp u
  let s : ℂ := -(1 / 2 + (t : ℂ) * Complex.I)
  let f (y : ℝ) := (W (y / x) : ℂ) * (y : ℂ) ^ s / (Real.log y : ℂ)
  let L := Real.log x
  let a := -Real.log 2
  have hL : 0 < L := by dsimp [L]; linarith
  have ha : -1 ≤ a ∧ a ≤ 0 := by
    dsimp [a]
    constructor
    · have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
      linarith
    · exact neg_nonpos.mpr (Real.log_nonneg (by norm_num))
  have hgl (u : ℝ) : Real.log (g u) = L + u := by
    dsimp only [g]
    rw [Real.log_mul hpos.ne' (Real.exp_ne_zero u), Real.log_exp]
  have hgpos (u : ℝ) : 0 < g u := mul_pos hpos (Real.exp_pos u)
  have hnonzero (u : ℝ) (hu : u ∈ Set.uIcc a 0) : 0 < Real.log (g u) := by
    rw [hgl, Set.uIcc_of_le ha.2] at *
    have h₁ := ha.1.trans hu.1
    dsimp [L]
    linarith
  have hfa : ContinuousOn f (g '' Set.uIcc a 0) := by
    intro y hy
    obtain ⟨u, hu, rfl⟩ := hy
    have hpow : ContinuousAt (fun y : ℝ => (y : ℂ) ^ s) (g u) :=
      Complex.continuousAt_ofReal_cpow_const _ _ (Or.inr (hgpos u).ne')
    have hlog : ContinuousAt (fun y : ℝ => (Real.log y : ℂ)) (g u) :=
      Complex.continuous_ofReal.continuousAt.comp (Real.continuousAt_log (hgpos u).ne')
    exact ((Complex.continuous_ofReal.continuousAt.comp
      (hW.continuousAt.comp (continuous_id.div_const x).continuousAt)).mul hpow
      |>.div hlog (by exact_mod_cast (hnonzero u hu).ne')).continuousWithinAt
  have hcv := intervalIntegral.integral_deriv_smul_comp'
    (a := a) (b := 0) (f := g) (f' := g) (g := f)
    (fun u _ => (Real.hasDerivAt_exp u).const_mul x)
    ((continuous_const.mul Real.continuous_exp).continuousOn) hfa
  have hx₂ : g a = x / 2 := by
    simp [g, a, Real.exp_neg, Real.exp_log (by norm_num : (0 : ℝ) < 2), div_eq_mul_inv]
  have hx₁ : g 0 = x := by simp [g]
  rw [hx₂, hx₁] at hcv
  change (∫ y in (x / 2)..x, f y) = _
  rw [← hcv, ← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro u hu
  have hgu : (g u : ℂ) ≠ 0 := by exact_mod_cast (hgpos u).ne'
  have hgu_log : Complex.log (g u : ℂ) = ((L + u : ℝ) : ℂ) := by
    rw [← Complex.ofReal_log (hgpos u).le, hgl]
  have hLne : (L : ℂ) ≠ 0 := by exact_mod_cast hL.ne'
  have hexp : (g u : ℂ) = Complex.exp (((L + u : ℝ) : ℂ)) := by
    rw [← Complex.ofReal_exp, ← hgl, Real.exp_log (hgpos u)]
  have hscale : g u / x = Real.exp u := by
    dsimp [g]
    field_simp
  change (g u : ℂ) * ((W (g u / x) : ℂ) * (g u : ℂ) ^ s / (Real.log (g u) : ℂ)) = _
  dsimp only
  rw [hscale, Complex.cpow_def_of_ne_zero hgu, hgu_log, hgl, Complex.ofReal_exp]
  rw [show (g u : ℂ) * ((W (Real.exp u) : ℂ) * Complex.exp (↑(L + u) * s) /
      (↑(L + u) : ℂ)) = (W (Real.exp u) : ℂ) *
      ((g u : ℂ) * Complex.exp (↑(L + u) * s)) / (↑(L + u) : ℂ) by ring]
  rw [hexp, ← Complex.exp_add]
  have harg : (↑(L + u) : ℂ) + ↑(L + u) * s =
      (L : ℂ) * (1 / 2 - (t : ℂ) * Complex.I) + (u / 2 : ℝ) +
        (-t : ℂ) * Complex.I * u := by
    push_cast
    dsimp [s]
    ring
  rw [harg, Complex.exp_add, Complex.exp_add]
  push_cast
  change _ = Complex.exp ((L : ℂ) * (1 / 2 - (t : ℂ) * Complex.I)) / (L : ℂ) * _
  field_simp [hLne]
  ring

/-- P0069 page 24. A smooth taper cut in half at a point of weight one gives a
prime-density integral of size at least the square root scale divided by
twice the logarithm and the absolute height, beyond a fixed height. -/
theorem half_window_density_integral_lower_bound (W : ℝ → ℝ) (hW : ContDiff ℝ 2 W)
    (hleft : W (1 / 2) = 0) (hright : W 1 = 1) :
    ∃ H : ℝ, 0 ≤ H ∧ ∀ x t : ℝ, 0 < x → 2 ≤ Real.log x → t ≠ 0 → H ≤ |t| →
      x ^ (1 / 2 : ℝ) / (2 * Real.log x * |t|) ≤
        ‖∫ y in (x / 2)..x, (W (y / x) : ℂ) *
          (y : ℂ) ^ (-(1 / 2 + (t : ℂ) * Complex.I)) / (Real.log y : ℂ)‖ := by
  let a := -Real.log 2
  let w (u : ℝ) := ((W (Real.exp u) * Real.exp (u / 2) : ℝ) : ℂ)
  let w₁ := deriv w
  let w₂ := deriv w₁
  have hw : ContDiff ℝ 2 w := by
    apply Complex.ofRealCLM.contDiff.comp
    exact (hW.comp Real.contDiff_exp).mul (Real.contDiff_exp.comp (by fun_prop))
  have hw₁ : ContDiff ℝ 1 w₁ := (contDiff_succ_iff_deriv.mp hw).2.2
  have hw₂ : Continuous w₂ := hw₁.continuous_deriv_one
  have hzero : w a = 0 := by
    have hexp : Real.exp a = 1 / 2 := by
      dsimp [a]
      rw [Real.exp_neg, Real.exp_log (by norm_num : (0 : ℝ) < 2)]
      norm_num
    simp only [w, hexp, hleft, zero_mul, Complex.ofReal_zero]
  have hone : ‖w 0‖ = 1 := by simp [w, hright]
  have ha : -1 ≤ a ∧ a ≤ 0 := by
    have hln₂ := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
    exact ⟨by dsimp [a]; linarith, neg_nonpos.mpr (Real.log_nonneg (by norm_num))⟩
  have hK : IsCompact (Set.Icc a 0) := isCompact_Icc
  obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn (f := w) hw.continuous.continuousOn
  obtain ⟨M₁, hM₁⟩ := hK.exists_bound_of_continuousOn (f := w₁) hw₁.continuous.continuousOn
  obtain ⟨M₂, hM₂⟩ := hK.exists_bound_of_continuousOn (f := w₂) hw₂.continuousOn
  let K := max 0 (max M (max M₁ M₂))
  have hK₀ : 0 ≤ K := le_max_left _ _
  refine ⟨36 * K, by positivity, ?_⟩
  intro x t hx hL ht hheight
  have hmain := sharp_cutoff_density_integral_lower_bound ha.1 ha.2 hL (neg_ne_zero.mpr ht) hK₀
    (by simpa only [abs_neg] using hheight) w w₁ w₂ hzero hone
    (fun u _ => ((hw.differentiable (by norm_num)) u).hasDerivAt)
    (fun u _ => ((hw₁.differentiable (by norm_num)) u).hasDerivAt)
    hw₂.continuousOn
    (fun u hu => ⟨(hM u hu).trans ((le_max_left _ _).trans (le_max_right _ _)),
      (hM₁ u hu).trans ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))),
      (hM₂ u hu).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))⟩)
  rw [half_window_density_integral_log_change hL hx t W hW.continuous, norm_mul, norm_div]
  have hnorm :
      ‖Complex.exp ((Real.log x : ℂ) * (1 / 2 - (t : ℂ) * Complex.I))‖ =
        x ^ (1 / 2 : ℝ) := by
    rw [Complex.norm_exp, Real.rpow_def_of_pos hx]
    congr 1
    simp [Complex.mul_re, Complex.mul_im]
  rw [hnorm, Complex.norm_real, Real.norm_of_nonneg (by linarith : 0 ≤ Real.log x)]
  have hlog : 0 < Real.log x := by linarith
  have hs : 0 ≤ x ^ (1 / 2 : ℝ) / Real.log x := by positivity
  convert mul_le_mul_of_nonneg_left hmain hs using 1
  · rw [abs_neg]
    field_simp [hlog.ne', (abs_pos.mpr ht).ne']
  · simp only [a, w, Complex.ofReal_mul, Complex.ofReal_neg]

end LeanLab.BHP1997.LowerSupply795.Recut888
