/-
FALSE-land refutation of leaf_prime_sample_principal_neg_low_second.
The upper half window sum has the same nonzero sharp endpoint partial sum as
the lower half window.  AI wrote the Lean code.  Goldbach is open.
-/
import LeanLab.BHP1997.SPLIT_leaf_prime_sample_principal
import LeanLab.BHP1997.PrimeSampleHalfWindow905
import LeanLab.BHP1997.DecompC165b

namespace LeanLab.BHP1997.LowerSupply795.Recut888

open Classical Decomp132 Filter Decomp528a DecompC165d MeasureTheory
open scoped BigOperators

set_option maxHeartbeats 0
set_option maxRecDepth 100000

private lemma sharp_cutoff_density_integral_lower_bound_minus_w4n9t {a L t W : ℝ}
    (ha : -1 ≤ a) (ha₀ : a ≤ 0) (hL : 2 ≤ L) (ht : t ≠ 0) (hW : 0 ≤ W)
    (hWheight : 36 * W ≤ |t|) (w w₁ w₂ : ℝ → ℂ)
    (hleft : w a = 0) (hright : ‖w 0‖ = 1)
    (hw₁ : ∀ u ∈ Set.Icc a 0, HasDerivAt w (w₁ u) u)
    (hw₂ : ∀ u ∈ Set.Icc a 0, HasDerivAt w₁ (w₂ u) u)
    (hcont : ContinuousOn w₂ (Set.Icc a 0))
    (hwbound : ∀ u ∈ Set.Icc a 0, ‖w u‖ ≤ W ∧ ‖w₁ u‖ ≤ W ∧ ‖w₂ u‖ ≤ W) :
    1 / (2 * |t|) ≤
      ‖∫ u in a..0, w u * ((L : ℂ) / ((L : ℂ) - u)) *
        Complex.exp ((t : ℂ) * Complex.I * u)‖ := by
  let d (u : ℝ) := (L : ℂ) - (u : ℂ)
  let r (u : ℝ) := (L : ℂ) / d u
  let r₁ (u : ℝ) := r u / d u
  let r₂ (u : ℝ) := 2 * r u / (d u * d u)
  have hd_bound {u : ℝ} (hu : u ∈ Set.Icc a 0) : L / 2 ≤ ‖d u‖ := by
    rw [show d u = ((L - u : ℝ) : ℂ) by simp [d], Complex.norm_real,
      Real.norm_of_nonneg (by linarith [hu.2] : 0 ≤ L - u)]
    linarith [hu.2]
  have hd_one {u : ℝ} (hu : u ∈ Set.Icc a 0) : 1 ≤ ‖d u‖ := by
    linarith [hd_bound hu]
  have hd_ne {u : ℝ} (hu : u ∈ Set.Icc a 0) : d u ≠ 0 := by
    intro hd
    exact (not_le_of_gt zero_lt_one) (by simpa [hd] using hd_one hu)
  have hd_deriv (u : ℝ) : HasDerivAt d (-1 : ℂ) u := by
    have hid : HasDerivAt (fun x : ℝ => (x : ℂ)) (1 : ℂ) u := by
      simpa using (hasDerivAt_id u).ofReal_comp
    have h := (hasDerivAt_const u (L : ℂ)).sub hid
    have hfun : (fun x : ℝ => (L : ℂ) - (x : ℂ)) =
        ((fun _ : ℝ => (L : ℂ)) - fun x : ℝ => (x : ℂ)) := by
      funext x; rfl
    rw [← hfun] at h
    simpa [d] using h
  have hr₁ {u : ℝ} (hu : u ∈ Set.Icc a 0) : HasDerivAt r (r₁ u) u := by
    convert (hasDerivAt_const u (L : ℂ)).div (hd_deriv u) (hd_ne hu) using 1
    dsimp [r₁, r, d] at *
    field_simp [hd_ne hu]
    ring
  have hr₂ {u : ℝ} (hu : u ∈ Set.Icc a 0) : HasDerivAt r₁ (r₂ u) u := by
    convert (hr₁ hu).div (hd_deriv u) (hd_ne hu) using 1
    dsimp [r₂, r₁, r, d] at *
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

private theorem half_window_upper_density_integral_log_change_w4n9t {x : ℝ} (hx : 2 ≤ Real.log x)
    (hpos : 0 < x) (t : ℝ) (W : ℝ → ℝ) (hW : Continuous W) :
    (∫ y in x..(2 * x), (W (y / x) : ℂ) *
      (y : ℂ) ^ (-(1 / 2 + (t : ℂ) * Complex.I)) / (Real.log y : ℂ)) =
      (Complex.exp ((Real.log x : ℂ) * (1 / 2 - (t : ℂ) * Complex.I)) /
        (Real.log x : ℂ)) *
        ∫ u in (-Real.log 2)..0, (W (Real.exp (-u)) : ℂ) * (Real.exp (-u / 2) : ℂ) *
          ((Real.log x : ℂ) / ((Real.log x : ℂ) - u)) *
          Complex.exp ((t : ℂ) * Complex.I * u) := by
  let g (u : ℝ) := x * Real.exp (-u)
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
  have hgl (u : ℝ) : Real.log (g u) = L - u := by
    dsimp only [g]
    rw [Real.log_mul hpos.ne' (Real.exp_ne_zero (-u)), Real.log_exp]
    ring
  have hgpos (u : ℝ) : 0 < g u := mul_pos hpos (Real.exp_pos _)
  have hnonzero (u : ℝ) (hu : u ∈ Set.uIcc a 0) : 0 < Real.log (g u) := by
    rw [hgl, Set.uIcc_of_le ha.2] at *
    linarith [hu.2]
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
  have hgd (u : ℝ) : HasDerivAt g (-g u) u := by
    have h1 := (((Real.hasDerivAt_exp (-u)).comp u (hasDerivAt_id u).neg).const_mul x)
    convert h1 using 1
    dsimp [g]
    ring
  have hgc : ContinuousOn (fun u : ℝ => -g u) (Set.uIcc a 0) := by
    have hc : Continuous (fun u : ℝ => g u) :=
      continuous_const.mul (Real.continuous_exp.comp continuous_neg)
    exact hc.neg.continuousOn
  have hcv := intervalIntegral.integral_deriv_smul_comp'
    (a := a) (b := 0) (f := g) (f' := fun u : ℝ => -g u) (g := f)
    (fun u _ => hgd u) hgc hfa
  have hx₂ : g a = 2 * x := by
    dsimp [g, a]
    rw [neg_neg, Real.exp_log (by norm_num : (0 : ℝ) < 2)]
    ring
  have hx₁ : g 0 = x := by simp [g]
  rw [hx₂, hx₁] at hcv
  have hsign : (∫ y in x..(2 * x), f y) = -∫ y in (2 * x)..x, f y :=
    intervalIntegral.integral_symm (2 * x) x
  change (∫ y in x..(2 * x), f y) = _
  rw [hsign, ← hcv, ← intervalIntegral.integral_neg, ← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro u hu
  dsimp only
  change -((-g u) • f (g u)) = _
  have hsmul : -((-g u) • f (g u)) =
      (g u : ℂ) * ((W (g u / x) : ℂ) * (g u : ℂ) ^ s / (Real.log (g u) : ℂ)) := by
    rw [show (-g u) • f (g u) = (((-g u : ℝ) : ℂ)) * f (g u) by simp [Algebra.smul_def]]
    dsimp [f]
    push_cast
    ring
  rw [hsmul]
  have hgu : (g u : ℂ) ≠ 0 := by exact_mod_cast (hgpos u).ne'
  have hgu_log : Complex.log (g u : ℂ) = ((L - u : ℝ) : ℂ) := by
    rw [← Complex.ofReal_log (hgpos u).le, hgl]
  have hLne : (L : ℂ) ≠ 0 := by exact_mod_cast hL.ne'
  have hLu : ((L : ℂ) - (u : ℂ)) ≠ 0 := by
    have hpos' : 0 < L - u := by
      rw [Set.uIcc_of_le ha.2] at hu
      linarith [hu.2]
    have hreal : (L - (u : ℝ)) ≠ 0 := hpos'.ne'
    have hcast : (((L - u : ℝ) : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hreal
    simpa using hcast
  have hexp : (g u : ℂ) = Complex.exp (((L - u : ℝ) : ℂ)) := by
    rw [← Complex.ofReal_exp, ← hgl, Real.exp_log (hgpos u)]
  have hscale : g u / x = Real.exp (-u) := by
    dsimp [g]
    field_simp
  change (g u : ℂ) * ((W (g u / x) : ℂ) * (g u : ℂ) ^ s / (Real.log (g u) : ℂ)) =
    Complex.exp ((L : ℂ) * (1 / 2 - (t : ℂ) * Complex.I)) / (L : ℂ) *
      ((W (Real.exp (-u)) : ℂ) * (Real.exp (-u / 2) : ℂ) *
        ((L : ℂ) / ((L : ℂ) - u)) * Complex.exp ((t : ℂ) * Complex.I * u))
  rw [hscale, Complex.cpow_def_of_ne_zero hgu, hgu_log, hgl, Complex.ofReal_exp]
  rw [show (g u : ℂ) * ((W (Real.exp (-u)) : ℂ) * Complex.exp (↑(L - u) * s) /
      (↑(L - u) : ℂ)) = (W (Real.exp (-u)) : ℂ) *
      ((g u : ℂ) * Complex.exp (↑(L - u) * s)) / (↑(L - u) : ℂ) by ring]
  rw [hexp, ← Complex.exp_add]
  have harg : ((L - u : ℝ) : ℂ) + ((L - u : ℝ) : ℂ) * s =
      (L : ℂ) * (1 / 2 - (t : ℂ) * Complex.I) + ((-u / 2 : ℝ) : ℂ) +
        (t : ℂ) * Complex.I * u := by
    push_cast
    dsimp [s]
    ring
  rw [harg, Complex.exp_add, Complex.exp_add]
  push_cast
  change _ = Complex.exp ((L : ℂ) * (1 / 2 - (t : ℂ) * Complex.I)) / (L : ℂ) * _
  field_simp [hLne, hLu]

private theorem half_window_upper_density_integral_lower_bound_w4n9t (W : ℝ → ℝ)
    (hW : ContDiff ℝ 2 W) (hleft : W 2 = 0) (hright : W 1 = 1) :
    ∃ H : ℝ, 0 ≤ H ∧ ∀ x t : ℝ, 0 < x → 2 ≤ Real.log x → t ≠ 0 → H ≤ |t| →
      x ^ (1 / 2 : ℝ) / (2 * Real.log x * |t|) ≤
        ‖∫ y in x..(2 * x), (W (y / x) : ℂ) *
          (y : ℂ) ^ (-(1 / 2 + (t : ℂ) * Complex.I)) / (Real.log y : ℂ)‖ := by
  let a := -Real.log 2
  let w (u : ℝ) := ((W (Real.exp (-u)) * Real.exp (-u / 2) : ℝ) : ℂ)
  let w₁ := deriv w
  let w₂ := deriv w₁
  have hw : ContDiff ℝ 2 w := by
    apply Complex.ofRealCLM.contDiff.comp
    exact (hW.comp (Real.contDiff_exp.comp (by fun_prop))).mul
      (Real.contDiff_exp.comp (by fun_prop))
  have hw₁ : ContDiff ℝ 1 w₁ := (contDiff_succ_iff_deriv.mp hw).2.2
  have hw₂ : Continuous w₂ := hw₁.continuous_deriv_one
  have hzero : w a = 0 := by
    have hexp : Real.exp (-a) = 2 := by
      dsimp [a]
      rw [neg_neg, Real.exp_log (by norm_num : (0 : ℝ) < 2)]
    simp only [w, hexp, hleft, zero_mul, Complex.ofReal_zero]
  have hone : ‖w 0‖ = 1 := by
    simp [w, hright]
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
  have hmain := sharp_cutoff_density_integral_lower_bound_minus_w4n9t ha.1 ha.2 hL
    ht hK₀ hheight w w₁ w₂ hzero hone
    (fun u _ => ((hw.differentiable (by norm_num)) u).hasDerivAt)
    (fun u _ => ((hw₁.differentiable (by norm_num)) u).hasDerivAt)
    hw₂.continuousOn
    (fun u hu => ⟨(hM u hu).trans ((le_max_left _ _).trans (le_max_right _ _)),
      (hM₁ u hu).trans ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))),
      (hM₂ u hu).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))⟩)
  rw [half_window_upper_density_integral_log_change_w4n9t hL hx t W hW.continuous,
    norm_mul, norm_div]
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
  · field_simp [hlog.ne', (abs_pos.mpr ht).ne']
  · simp only [a, w, Complex.ofReal_mul]

private theorem half_window_upper_tapered_prime_discrepancy_w4n9t :
    ∃ c C : ℝ, 0 < c ∧ 0 ≤ C ∧ ∀ x : ℝ, 0 < x → 2 ≤ Real.log x → ∀ t : ℝ,
      ‖(∑ k ∈ (Finset.Ioc ⌊x⌋₊ ⌊2 * x⌋₊).filter Nat.Prime,
          (taper x k : ℂ) / (k : ℂ) ^ Thm4.half t) -
        ∫ y in x..(2 * x), (taper x y : ℂ) * (y : ℂ) ^ (-Thm4.half t) /
          (Real.log y : ℂ)‖ ≤
      C * (1 + |t|) * x ^ (1 / 2 : ℝ) * Real.exp (-c * Real.sqrt (Real.log x)) := by
  have thetaError :
      ∃ c C : ℝ, 0 < c ∧ 0 ≤ C ∧ ∀ x : ℝ, Real.exp 1 ≤ x →
        |Chebyshev.theta x - x| ≤ C * x * Real.exp (-c * Real.sqrt (Real.log x)) := by
    obtain ⟨c, hc, K, hK⟩ := LeanLab.PNTPort.psi_explicit_strong
    obtain ⟨B, hB⟩ := Chebyshev.psi_sub_theta_le_mul_sqrt
    refine ⟨min c (1 / 2), max K 0 + max B 0, lt_min hc (by norm_num), by positivity, ?_⟩
    intro x hx
    have h2e : (2 : ℝ) ≤ Real.exp 1 := by
      have h := Real.add_one_le_exp 1
      norm_num at h
      exact h
    have hx2 : 2 ≤ x := h2e.trans hx
    have hx0 : 0 < x := zero_lt_two.trans_le hx2
    have hlog : 1 ≤ Real.log x := by
      simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) hx
    have hroot : Real.sqrt (Real.log x) ≤ Real.log x :=
      (Real.sqrt_le_iff).2 ⟨by linarith, by nlinarith⟩
    have hpsi := hK x hx2
    have hsqrt : Real.sqrt x ≤ x * Real.exp (-(min c (1 / 2)) * Real.sqrt (Real.log x)) := by
      calc
        _ = x * Real.exp (-(1 / 2) * Real.log x) := by
          rw [show -(1 / 2 : ℝ) * Real.log x = Real.log x * (-(1 / 2)) by ring,
            ← Real.rpow_def_of_pos hx0, Real.sqrt_eq_rpow, mul_comm x,
            ← Real.rpow_add_one hx0.ne']
          congr 1
          norm_num
        _ ≤ _ := by
          apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr _) hx0.le
          have h₁ := mul_le_mul_of_nonneg_right (min_le_right c (1 / 2))
            (Real.sqrt_nonneg (Real.log x))
          linarith
    let E := Real.exp (-(min c (1 / 2)) * Real.sqrt (Real.log x))
    have hpsi' : |Chebyshev.psi x - x| ≤ max K 0 * x * E := by
      refine hpsi.trans (mul_le_mul ?_ ?_ (Real.exp_pos _).le (by positivity))
      · exact mul_le_mul_of_nonneg_right (le_max_left _ _) hx0.le
      · apply Real.exp_le_exp.mpr
        have h := mul_le_mul_of_nonneg_right (min_le_left c (1 / 2))
          (Real.sqrt_nonneg (Real.log x))
        linarith
    change |Chebyshev.theta x - x| ≤ (max K 0 + max B 0) * x * E
    rw [show Chebyshev.theta x - x = (Chebyshev.psi x - x) -
      (Chebyshev.psi x - Chebyshev.theta x) by ring]
    calc
      _ ≤ |Chebyshev.psi x - x| + |Chebyshev.psi x - Chebyshev.theta x| := abs_sub _ _
      _ ≤ max K 0 * x * E + max B 0 * (x * E) := by
        apply add_le_add hpsi'
        rw [abs_of_nonneg (sub_nonneg.mpr (Chebyshev.theta_le_psi x))]
        exact (hB x).trans (mul_le_mul (le_max_left _ _) hsqrt (Real.sqrt_nonneg _) (by positivity))
      _ = _ := by ring
  obtain ⟨c, C, hc, hC, hθ⟩ := thetaError
  obtain ⟨K, hK, hk⟩ := taper_power_deriv_bound
  refine ⟨c / 2, 2 * C * (K + 16), by positivity,
    mul_nonneg (mul_nonneg (by norm_num) hC) (by linarith), ?_⟩
  intro x hx hL t
  let E := Real.exp (-(c / 2) * Real.sqrt (Real.log x))
  let f (y : ℝ) := (taper x y : ℂ) * (y : ℂ) ^ (-Thm4.half t)
  let l (y : ℝ) := (Real.log y : ℂ)
  let v (y : ℝ) := f y / l y
  let g (y : ℝ) := deriv f y / l y - f y / ((y : ℂ) * l y ^ 2)
  let M := x ^ (-(1 / 2) : ℝ)
  let N := x ^ (-(3 / 2) : ℝ)
  have h2x : x ≤ 2 * x := by linarith
  have hE : 0 ≤ E := (Real.exp_pos _).le
  have hM : 0 ≤ M := Real.rpow_nonneg hx.le _
  have hN : 0 ≤ N := Real.rpow_nonneg hx.le _
  have hsub (y : ℝ) (hy : y ∈ Set.Icc x (2 * x)) : y ∈ Set.Icc (x / 2) (2 * x) :=
    ⟨by linarith [hy.1], hy.2⟩
  have hypos {y : ℝ} (hy : y ∈ Set.Icc x (2 * x)) : 0 < y :=
    hx.trans_le hy.1
  have hln₁ {y : ℝ} (hy : y ∈ Set.Icc x (2 * x)) : 1 ≤ Real.log y := by
    have h := Real.log_le_log hx hy.1
    linarith
  have hln_ne {y : ℝ} (hy : y ∈ Set.Icc x (2 * x)) : l y ≠ 0 := by
    have h : 0 < Real.log y := zero_lt_one.trans_le (hln₁ hy)
    change (Real.log y : ℂ) ≠ 0
    exact_mod_cast h.ne'
  have hlc : ContinuousOn l (Set.Icc x (2 * x)) := by
    intro y hy
    exact (Complex.continuous_ofReal.continuousAt.comp
      (Real.continuousAt_log (hypos hy).ne')).continuousWithinAt
  have hfc : ContinuousOn f (Set.Icc x (2 * x)) :=
    fun y hy => ((hk x hx t).2 y (hsub y hy)).1.continuousAt.continuousWithinAt
  have hdfc : ContinuousOn (deriv f) (Set.Icc x (2 * x)) :=
    (hk x hx t).1.mono (fun y hy => hsub y hy)
  have hgc : ContinuousOn g (Set.Icc x (2 * x)) :=
    (hdfc.div hlc (fun _ hy => hln_ne hy)).sub
      (hfc.div (Complex.continuous_ofReal.continuousOn.mul (hlc.pow 2))
        (fun _ hy => mul_ne_zero (by exact_mod_cast (hypos hy).ne') (pow_ne_zero _ (hln_ne hy))))
  have hg (y : ℝ) (hy : y ∈ Set.Icc x (2 * x)) : HasDerivAt v (g y) y := by
    have h₁ : HasDerivAt f (deriv f y) y := ((hk x hx t).2 y (hsub y hy)).1.hasDerivAt
    have h₂ : HasDerivAt l (y : ℂ)⁻¹ y := by
      simpa [l] using (Real.hasDerivAt_log (hypos hy).ne').ofReal_comp
    convert h₁.div h₂ (hln_ne hy) using 1
    dsimp [g]
    have hyne : (y : ℂ) ≠ 0 := by exact_mod_cast (hypos hy).ne'
    field_simp [hyne, hln_ne hy]
  have hf_bound (y : ℝ) (hy : y ∈ Set.Icc x (2 * x)) : ‖f y‖ ≤ M := by
    have hpower : ‖(y : ℂ) ^ (-Thm4.half t)‖ ≤ M := by
      rw [Complex.norm_cpow_eq_rpow_re_of_pos (hypos hy)]
      rw [show (-Thm4.half t).re = -(1 / 2 : ℝ) by norm_num [Thm4.half]]
      exact Real.rpow_le_rpow_of_nonpos hx hy.1 (by norm_num)
    calc
      _ = taper x y * ‖(y : ℂ) ^ (-Thm4.half t)‖ := by
        simp [f, abs_of_nonneg (taper_bounds x y).1]
      _ ≤ 1 * M := mul_le_mul (taper_bounds x y).2 hpower (norm_nonneg _) zero_le_one
      _ = _ := one_mul _
  have hl_norm (y : ℝ) (hy : y ∈ Set.Icc x (2 * x)) : 1 ≤ ‖l y‖ := by
    simpa [l, abs_of_nonneg (zero_le_one.trans (hln₁ hy))] using hln₁ hy
  have hv_bound (y : ℝ) (hy : y ∈ Set.Icc x (2 * x)) : ‖v y‖ ≤ M := by
    rw [show ‖v y‖ = ‖f y‖ / ‖l y‖ by simp [v]]
    exact (div_le_self (norm_nonneg _) (hl_norm y hy)).trans (hf_bound y hy)
  have hxd : x * N = M := by
    dsimp [M, N]
    rw [mul_comm, ← Real.rpow_add_one hx.ne']
    norm_num
  have hg_bound (y : ℝ) (hy : y ∈ Set.Icc x (2 * x)) :
      ‖g y‖ ≤ (K + 8) * (1 + |t|) * N := by
    have hd := ((hk x hx t).2 y (hsub y hy)).2
    have hden : 0 < y * ‖l y‖ ^ 2 := mul_pos (hypos hy) (sq_pos_of_pos (zero_lt_one.trans_le (hl_norm y hy)))
    have hden₁ : x ≤ y * ‖l y‖ ^ 2 := by
      refine hy.1.trans ?_
      have hsq : 1 ≤ ‖l y‖ ^ 2 := one_le_pow₀ (hl_norm y hy)
      simpa only [mul_one] using mul_le_mul_of_nonneg_left hsq (hypos hy).le
    have hsecond : ‖f y‖ / (y * ‖l y‖ ^ 2) ≤ N := by
      apply (div_le_iff₀ hden).mpr
      calc
        _ ≤ M := hf_bound y hy
        _ = N * x := by rw [← hxd, mul_comm]
        _ ≤ _ := mul_le_mul_of_nonneg_left hden₁ hN
    calc
      _ ≤ ‖deriv f y / l y‖ + ‖f y / ((y : ℂ) * l y ^ 2)‖ := norm_sub_le _ _
      _ ≤ K * (1 + |t|) * N + N := by
        simp only [norm_div, norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg (hypos hy).le]
        exact add_le_add ((div_le_self (norm_nonneg _) (hl_norm y hy)).trans hd) hsecond
      _ ≤ _ := by nlinarith [mul_nonneg (abs_nonneg t) hN]
  have hθ' (y : ℝ) (hy : y ∈ Set.Icc x (2 * x)) : |Chebyshev.theta y - y| ≤ (2 * C) * x * E := by
    have hly := hln₁ hy
    have hey : Real.exp 1 ≤ y := (Real.exp_le_exp.mpr hly).trans_eq (Real.exp_log (hypos hy))
    have hroot : Real.sqrt (Real.log x) / 2 ≤ Real.sqrt (Real.log y) := by
      rw [← show Real.sqrt (4 : ℝ) = 2 by norm_num,
        ← Real.sqrt_div (by linarith : 0 ≤ Real.log x) 4]
      apply Real.sqrt_le_sqrt
      have hle := Real.log_le_log hx hy.1
      linarith
    have herror : Real.exp (-c * Real.sqrt (Real.log y)) ≤ E := by
      dsimp [E]
      exact Real.exp_le_exp.mpr (by nlinarith [mul_le_mul_of_nonneg_left hroot hc.le])
    calc
      |Chebyshev.theta y - y| ≤ C * y * Real.exp (-c * Real.sqrt (Real.log y)) := hθ y hey
      _ ≤ C * (2 * x) * E :=
        mul_le_mul (mul_le_mul_of_nonneg_left hy.2 hC) herror (Real.exp_pos _).le (by positivity)
      _ = (2 * C) * x * E := by ring
  have hab := s208_weighted_prime_discrepancy hx.le h2x hg hgc hθ' hg_bound
  have hs :
      (∑ k ∈ (Finset.Ioc ⌊x⌋₊ ⌊2 * x⌋₊).filter Nat.Prime, v k * (Real.log k : ℂ)) =
        ∑ k ∈ (Finset.Ioc ⌊x⌋₊ ⌊2 * x⌋₊).filter Nat.Prime,
          (taper x k : ℂ) / (k : ℂ) ^ Thm4.half t := by
    apply Finset.sum_congr rfl
    intro k hk
    have hkprime := (Finset.mem_filter.mp hk).2
    have hlogk : 0 < Real.log (k : ℝ) := Real.log_pos (by exact_mod_cast hkprime.one_lt)
    have hlogk_ne : (Real.log k : ℂ) ≠ 0 := by exact_mod_cast hlogk.ne'
    change ((taper x k : ℂ) * (k : ℂ) ^ (-Thm4.half t) / (Real.log k : ℂ)) *
      (Real.log k : ℂ) = _
    rw [div_mul_cancel₀ _ hlogk_ne, Complex.cpow_neg, div_eq_mul_inv]
  rw [← hs]
  change ‖(∑ k ∈ (Finset.Ioc ⌊x⌋₊ ⌊2 * x⌋₊).filter Nat.Prime, v k * (Real.log k : ℂ)) -
    ∫ y in x..(2 * x), v y‖ ≤ _
  refine hab.trans ?_
  have hsum :
      ‖v x‖ + ‖v (2 * x)‖ + (2 * x - x) * ((K + 8) * (1 + |t|) * N) ≤
        (K + 16) * (1 + |t|) * M := by
    have hleft0 := hv_bound x ⟨le_rfl, h2x⟩
    have hright0 := hv_bound (2 * x) ⟨h2x, le_rfl⟩
    have hmul : (2 * x - x) * ((K + 8) * (1 + |t|) * N) ≤
        (K + 8) * (1 + |t|) * M := by
      have hx' : 2 * x - x = x := by ring
      rw [hx']
      have heq : x * ((K + 8) * (1 + |t|) * N) = (K + 8) * (1 + |t|) * M := by
        rw [show x * ((K + 8) * (1 + |t|) * N) = (K + 8) * (1 + |t|) * (x * N) by ring]
        rw [hxd]
      rw [heq]
    have h12 : ‖v x‖ + ‖v (2 * x)‖ ≤ 2 * M := by linarith [hleft0, hright0]
    have hfac : 0 ≤ (8 * (1 + |t|) - 2) * M :=
      mul_nonneg (by linarith [abs_nonneg t]) hM
    nlinarith [h12, hmul, hfac]
  calc
    _ ≤ ((2 * C) * x * E) * ((K + 16) * (1 + |t|) * M) :=
      mul_le_mul_of_nonneg_left hsum (by positivity)
    _ = (2 * C * (K + 16)) * (1 + |t|) * (x * M) * E := by ring
    _ = _ := by
      rw [show x * M = x ^ (1 / 2 : ℝ) by
        dsimp [M]
        rw [mul_comm, ← Real.rpow_add_one hx.ne']
        norm_num]

private theorem sharp_upper_half_prime_sample_saving_false_w4n9t :
    ∀ C X : ℝ, ∃ x : ℝ, X ≤ x ∧ 1 ≤ Real.log x ∧ ∃ S : Finset ℝ,
      (∀ t ∈ S, Real.exp (Real.log x ^ (1 / 3 : ℝ)) ≤ t ∧ t ≤ x ^ (1 / 4 : ℝ)) ∧
      (∀ s ∈ S, ∀ t ∈ S, s ≠ t → 1 ≤ |s - t|) ∧
      ∀ σ ∈ ({-1, 1} : Finset ℝ),
      C * x ^ (1 / 2 : ℝ) * Real.log x ^ (-2 : ℝ) <
        ∑ t ∈ S, ‖∑ k ∈ Finset.Ioc ⌊x⌋₊ ⌊2 * x⌋₊,
          (tapered (fun _ k => primeWeight k) x k : ℂ) *
            (1 : DirichletCharacter ℂ 1) (k : ZMod 1) / (k : ℂ) ^ Thm4.half (σ * t)‖ := by
  let P (x t : ℝ) := ∑ k ∈ (Finset.Ioc ⌊x⌋₊ ⌊2 * x⌋₊).filter Nat.Prime,
    (taper x k : ℂ) / (k : ℂ) ^ Thm4.half t
  let I (x t : ℝ) := ∫ y in x..(2 * x),
    (taper x y : ℂ) * (y : ℂ) ^ (-Thm4.half t) / (Real.log y : ℂ)
  obtain ⟨H, _, hH⟩ := half_window_upper_density_integral_lower_bound_w4n9t (taper 1)
    ((taper_contDiff 1).of_le (by simp))
    (by simpa using taper_zero zero_lt_one (Or.inr (by norm_num : (2 : ℝ) * 1 ≤ 2)))
    (by simpa using taper_one zero_lt_one (by norm_num) (by norm_num))
  obtain ⟨c, K, hc, hK, hP⟩ := half_window_upper_tapered_prime_discrepancy_w4n9t
  have hR := Real.tendsto_exp_atTop.comp
    ((tendsto_rpow_atTop (show (0 : ℝ) < 1 / 3 by norm_num)).comp Real.tendsto_log_atTop)
  have hpoint : ∀ᶠ x : ℝ in atTop, ∀ t : ℝ,
      Real.exp (Real.log x ^ (1 / 3 : ℝ)) ≤ t →
      t ≤ 2 * Real.exp (Real.log x ^ (1 / 3 : ℝ)) →
      x ^ (1 / 2 : ℝ) / (4 * Real.log x * t) ≤ ‖P x t‖ := by
    filter_upwards [eventually_ge_atTop (1 : ℝ), Real.tendsto_log_atTop.eventually_ge_atTop (2 : ℝ),
      hR.eventually_ge_atTop (max 1 H), root_log_error_below_sample_endpoint hc hK]
      with x hx₁ hL hheight hE
    intro t htlo hthi
    have hx : 0 < x := zero_lt_one.trans_le hx₁
    have hR₁ : 1 ≤ t := ((le_max_left _ _).trans hheight).trans htlo
    have ht : 0 < t := zero_lt_one.trans_le hR₁
    have hHt : H ≤ |t| := by rw [abs_of_pos ht]; exact ((le_max_right _ _).trans hheight).trans htlo
    have hlow : x ^ (1 / 2 : ℝ) / (2 * Real.log x * t) ≤ ‖I x t‖ := by
      have h := hH x t hx hL ht.ne' hHt
      rw [abs_of_pos ht] at h
      simpa only [I, taper, div_one, Thm4.half] using h
    have herr := hP x hx hL t
    rw [abs_of_pos ht] at herr
    have hbudget : ‖P x t - I x t‖ ≤ x ^ (1 / 2 : ℝ) / (4 * Real.log x * t) := by
      calc
        _ ≤ K * (1 + t) * x ^ (1 / 2 : ℝ) * Real.exp (-c * Real.sqrt (Real.log x)) := herr
        _ = x ^ (1 / 2 : ℝ) * (K * (1 + t) * Real.exp (-c * Real.sqrt (Real.log x))) := by ring
        _ ≤ x ^ (1 / 2 : ℝ) * (1 / (4 * Real.log x * t)) :=
          mul_le_mul_of_nonneg_left (hE t hR₁ hthi) (Real.rpow_nonneg hx.le _)
        _ = _ := by ring
    have htri : ‖I x t‖ ≤ ‖P x t‖ + ‖P x t - I x t‖ := by
      simpa only [sub_sub_cancel] using norm_sub_le (P x t) (P x t - I x t)
    have heq : x ^ (1 / 2 : ℝ) / (2 * Real.log x * t) =
        2 * (x ^ (1 / 2 : ℝ) / (4 * Real.log x * t)) := by ring
    rw [heq] at hlow
    linarith
  intro C X
  obtain ⟨x, hx, S, hS, hsep, hbound⟩ :=
    sample_log_squared_saving_obstruction (fun x t => ‖P x t‖) (D := 4) (by norm_num)
      hpoint C (max X (Real.exp 1))
  refine ⟨x, (le_max_left _ _).trans hx, ?_, S, hS, hsep, ?_⟩
  · simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) ((le_max_right _ _).trans hx)
  · intro σ hσ
    have hsign : σ = -1 ∨ σ = 1 := by simpa using hσ
    convert hbound using 1
    apply Finset.sum_congr rfl
    intro t _
    have hpositive :
        ‖∑ k ∈ Finset.Ioc ⌊x⌋₊ ⌊2 * x⌋₊,
          (tapered (fun _ k => primeWeight k) x k : ℂ) *
            (1 : DirichletCharacter ℂ 1) (k : ZMod 1) / (k : ℂ) ^ Thm4.half (σ * t)‖ =
        ‖∑ k ∈ Finset.Ioc ⌊x⌋₊ ⌊2 * x⌋₊,
          (tapered (fun _ k => primeWeight k) x k : ℂ) *
            (1 : DirichletCharacter ℂ 1) (k : ZMod 1) / (k : ℂ) ^ Thm4.half t‖ := by
      rcases hsign with rfl | rfl
      · rw [neg_one_mul]
        simpa only [star_one] using norm_dirichlet_sum_neg_eq_star
          (tapered (fun _ k => primeWeight k) x) (Finset.Ioc ⌊x⌋₊ ⌊2 * x⌋₊)
          (1 : DirichletCharacter ℂ 1) t
      · rw [one_mul]
    rw [hpositive]
    have hP' : P x t = ∑ k ∈ (Finset.Ioc ⌊x⌋₊ ⌊2 * x⌋₊).filter Nat.Prime,
        (taper x k : ℂ) / (k : ℂ) ^ Thm4.half t := rfl
    have hterm : ‖∑ k ∈ Finset.Ioc ⌊x⌋₊ ⌊2 * x⌋₊,
        (tapered (fun _ k => primeWeight k) x k : ℂ) *
          (1 : DirichletCharacter ℂ 1) (k : ZMod 1) / (k : ℂ) ^ Thm4.half t‖ = ‖P x t‖ := by
      rw [hP']
      congr 1
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro k hk
      have hunit : IsUnit (k : ZMod 1) := (ZMod.isUnit_iff_coprime k 1).mpr (Nat.coprime_one_right k)
      rw [MulChar.one_apply hunit, mul_one]
      by_cases hp : k.Prime
      · rw [if_pos hp, tapered, primeWeight, if_pos hp]
        simp
      · rw [if_neg hp, tapered, primeWeight, if_neg hp]
        simp
    rw [hterm]

theorem not_leaf_prime_sample_principal_neg_low_second :
    ¬ (type_of% @leaf_prime_sample_principal_neg_low_second) := by
  intro hleaf
  have h4 : Thm4.Theorem4Paper := LeanLab.BHP1997.DecompC165b.section3_mean_values
  have hε : (0 : ℝ) < 1 / 20 := by norm_num
  have hεη : (1 / 20 : ℝ) < 1 / 10 := by norm_num
  have hmain := hleaf h4 (ε := (1 / 20 : ℝ)) hε hεη 2 (by norm_num)
  obtain ⟨C, X, hCX⟩ := hmain
  obtain ⟨x, hxX, hlog1, S, hS, hsep, hlt⟩ :=
    sharp_upper_half_prime_sample_saving_false_w4n9t C X
  have hqx : ((1 : ℕ) : ℝ) ≤ Real.log x ^ (2 : ℝ) := by
    rw [Nat.cast_one, Real.rpow_two]
    nlinarith [hlog1, sq_nonneg (Real.log x - 1)]
  have hbound := hCX x hxX 1 le_rfl hqx (1 : DirichletCharacter ℂ 1) rfl S hS hsep
  have hviol := hlt (-1) (by simp)
  simp only [neg_one_mul] at hviol
  exact not_lt_of_ge hbound hviol

end LeanLab.BHP1997.LowerSupply795.Recut888
