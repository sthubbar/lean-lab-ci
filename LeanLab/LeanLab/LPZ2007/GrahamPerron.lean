import LeanLab.PNTPort.StrongPNT.ResidueCalcOnRectangles
import Mathlib.Analysis.MellinInversion
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.NumberTheory.LSeries.Dirichlet
import Mathlib.NumberTheory.Harmonic.ZetaAsymp
import Mathlib.Analysis.PSeries
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
A logarithmic Perron integral for the smoothed form of Graham 1978 page 85 displays 7 and 8.
AI wrote this Lean code. Goldbach is open.
-/

namespace LeanLab.LPZ2007.SplitDensity837

open Complex Set Filter MeasureTheory Asymptotics
open scoped Topology ArithmeticFunction.Moebius

/-- Mellin transform of the logarithmic cutoff used in Graham 1978,
page 85, display 8. -/
theorem mellin_log_cutoff {s : ℂ} (hs : 0 < s.re) :
    MellinConvergent (fun t : ℝ => ((max 0 (-Real.log t) : ℝ) : ℂ)) s ∧
      mellin (fun t : ℝ => ((max 0 (-Real.log t) : ℝ) : ℂ)) s = s⁻¹ ^ 2 := by
  let f : ℝ → ℂ := (Ioc (0 : ℝ) 1).indicator (fun _ => 1)
  have hf : Integrable f := integrable_indicator_iff measurableSet_Ioc |>.2
    (integrableOn_const (measure_Ioc_lt_top.ne))
  have htop (a : ℝ) : f =O[atTop] (fun t : ℝ => t ^ (-a)) := by
    apply IsBigO.of_bound 1
    filter_upwards [eventually_gt_atTop (1 : ℝ)] with t ht
    simp [f, not_le.mpr ht]
  have hbot : f =O[𝓝[>] (0 : ℝ)] (fun t : ℝ => t ^ (-(0 : ℝ))) := by
    apply IsBigO.of_bound 1
    filter_upwards with t
    by_cases ht : t ∈ Ioc (0 : ℝ) 1 <;> simp [f, ht]
  have hmf (z : ℂ) (hz : 0 < z.re) : mellin f z = z⁻¹ := by
    have hpoint : (fun t : ℝ => (t : ℂ) ^ (z - 1) • f t) =
        (Ioc (0 : ℝ) 1).indicator (fun t : ℝ => (t : ℂ) ^ (z - 1)) := by
      funext t
      by_cases ht : t ∈ Ioc (0 : ℝ) 1 <;> simp [f, ht, smul_eq_mul]
    rw [mellin, hpoint, setIntegral_indicator measurableSet_Ioc, inter_eq_right.mpr (fun _ h => h.1),
      ← intervalIntegral.integral_of_le zero_le_one, integral_cpow (Or.inl (by simp; linarith))]
    have hz₀ : z ≠ 0 := fun hz₀ => by simp [hz₀] at hz
    simp [Complex.zero_cpow hz₀]
  obtain ⟨hconv,hderiv⟩ := mellin_hasDerivAt_of_isBigO_rpow (hf.locallyIntegrable.locallyIntegrableOn (Ioi 0))
    (htop (s.re + 1)) (by linarith) hbot hs
  have hs₀ : s ≠ 0 := fun hz => by simp [hz] at hs
  have hEq : mellin f =ᶠ[𝓝 s] (fun z : ℂ => z⁻¹) := by
    filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds hs] with z hz
    exact hmf z hz
  have hd := (hasDerivAt_inv hs₀).congr_of_eventuallyEq hEq
  have hderivVal := hderiv.unique hd
  have hEqW : (fun t : ℝ => ((max 0 (-Real.log t) : ℝ) : ℂ)) =ᵐ[volume.restrict (Ioi 0)]
      (fun t : ℝ => -(Real.log t • f t)) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    by_cases hu : t ≤ 1
    · have hln := Real.log_nonpos (le_of_lt ht) hu
      have hmem : t ∈ Ioc (0 : ℝ) 1 := ⟨ht, hu⟩
      simp [max_eq_right (by linarith : 0 ≤ -Real.log t), f, hmem]
    · have hln := Real.log_nonneg (le_of_lt (lt_of_not_ge hu))
      simp [max_eq_left (by linarith : -Real.log t ≤ 0), f, hu]
  have heq : (fun t : ℝ => (t : ℂ) ^ (s - 1) • ((max 0 (-Real.log t) : ℝ) : ℂ)) =ᵐ[
      volume.restrict (Ioi 0)] (fun t : ℝ => -((t : ℂ) ^ (s - 1) • (Real.log t • f t))) := by
    filter_upwards [hEqW] with t ht
    rw [ht, smul_neg]
  constructor
  · exact hconv.neg.congr heq.symm
  · rw [mellin, integral_congr_ae heq, integral_neg, ← mellin, hderivVal]
    simp [inv_pow]

/-- The logarithmic Perron kernel is integrable on every positive
vertical line. This is the kernel for Graham 1978, page 85, display 8. -/
theorem vertical_integrable_inv_square {c : ℝ} (hc : 0 < c) :
    VerticalIntegrable (fun s : ℂ => s⁻¹ ^ 2) c := by
  have hz (t : ℝ) : ((c : ℂ) + t * I) ≠ 0 := by
    intro h
    have h' := congrArg Complex.re h
    simp [hc.ne'] at h'
  have hg : Integrable (fun t : ℝ => (c ^ 2)⁻¹ * (1 + (c⁻¹ * t) ^ 2)⁻¹) :=
    (integrable_inv_one_add_mul_sq (inv_ne_zero hc.ne')).const_mul _
  unfold VerticalIntegrable
  apply (integrable_norm_iff
    (((continuous_const.add (continuous_ofReal.mul continuous_const)).inv₀ hz).pow 2).aestronglyMeasurable).mp
  refine hg.congr (Eventually.of_forall fun t => ?_)
  change (c ^ 2)⁻¹ * (1 + (c⁻¹ * t) ^ 2)⁻¹ = ‖(((c : ℂ) + t * I)⁻¹) ^ 2‖
  rw [norm_pow, norm_inv, inv_pow, Complex.sq_norm]
  simp only [Complex.normSq_apply, add_re, add_im, ofReal_re, ofReal_im, mul_re, mul_im,
    I_re, I_im, mul_zero, mul_one, sub_zero, zero_add, add_zero]
  have h : c * c + t * t = c ^ 2 * (1 + (c⁻¹ * t) ^ 2) := by
    field_simp [hc.ne']
  rw [h, mul_inv]

/-- The inverse Mellin transform of the reciprocal square is the
logarithmic cutoff. The boundary value at one is zero. -/
theorem graham_log_cutoff_perron {c x : ℝ} (hc : 0 < c) (hx : 0 < x) :
    mellinInv c (fun s : ℂ => s⁻¹ ^ 2) x = ((max 0 (-Real.log x) : ℝ) : ℂ) := by
  let f (t : ℝ) := ((max 0 (-Real.log t) : ℝ) : ℂ)
  have hft (t : ℝ) :
      mellin f ((c : ℂ) + t * I) = ((c : ℂ) + t * I)⁻¹ ^ 2 :=
    (mellin_log_cutoff (by simpa using hc : 0 < ((c : ℂ) + t * I).re)).2
  have hI : VerticalIntegrable (mellin f) c :=
    (vertical_integrable_inv_square hc).congr (Eventually.of_forall fun t => (hft t).symm)
  have hf : ContinuousAt f x :=
    Complex.continuous_ofReal.continuousAt.comp
      (continuousAt_const.max (Real.continuousAt_log hx.ne').neg)
  calc
    _ = mellinInv c (mellin f) x := by simp [mellinInv, hft]
    _ = _ := mellinInv_mellin_eq c f hx ((mellin_log_cutoff (by simpa using hc)).1) hI hf

/-- The reciprocal of zeta is the absolutely convergent Möbius
Dirichlet series to the right of one. Graham 1978, page 85, display 8. -/
theorem graham_inv_zeta_moebius_series {s : ℂ} (hs : 1 < s.re) :
    (riemannZeta s)⁻¹ = ∑' n : ℕ, (μ n : ℂ) / (n : ℂ) ^ s := by
  have h := ArithmeticFunction.LSeries_zeta_mul_Lseries_moebius hs
  rw [ArithmeticFunction.LSeries_zeta_eq_riemannZeta hs] at h
  have hn : riemannZeta s ≠ 0 := fun hz => by simp [hz] at h
  calc
    (riemannZeta s)⁻¹ = LSeries (fun n => (μ n : ℂ)) s := by
      apply mul_left_cancel₀ hn
      rw [mul_inv_cancel₀ hn, h]
    _ = _ := by
      rw [LSeries]
      simp_rw [LSeries.term_of_ne_zero' ((fun hz : s = 0 => by norm_num [hz] at hs))]

set_option maxHeartbeats 800000 in
/-- The logarithmic Möbius sum is the inverse Mellin transform of the
reciprocal zeta factor times the reciprocal square. This is the
Perron integral for Graham 1978, page 85, display 8. -/
theorem graham_moebius_perron {c x : ℝ} (hc : 0 < c) (hx : 0 < x) :
    mellinInv c (fun s : ℂ => (riemannZeta (1 + s))⁻¹ * s⁻¹ ^ 2) x =
      ∑' n : ℕ, ((μ n : ℂ) / (n : ℂ)) * ((max 0 (-Real.log ((n : ℝ) * x)) : ℝ) : ℂ) := by
  let s (u : ℝ) := (c : ℂ) + u * I
  let K (u : ℝ) := (s u)⁻¹ ^ 2
  let F (n : ℕ) (u : ℝ) := ((μ n : ℂ) / n) * (((n : ℝ) * x : ℝ) : ℂ) ^ (-s u) * K u
  let a (n : ℕ) := ‖(μ n : ℂ) / (n : ℂ)‖ * ((n : ℝ) * x) ^ (-c)
  have hs (u : ℝ) : (s u).re = c := by simp [s]
  have hs₀ (u : ℝ) : s u ≠ 0 := fun hz => hc.ne' ((hs u).symm.trans (by simp [hz]))
  have hK : Integrable K := vertical_integrable_inv_square hc
  have hnorm (n : ℕ) (u : ℝ) : ‖F n u‖ = a n * ‖K u‖ := by
    by_cases hn : n = 0
    · simp [hn, F, a]
    · simp only [F, a, norm_mul]
      rw [Complex.norm_cpow_eq_rpow_re_of_pos (mul_pos (by exact_mod_cast Nat.pos_of_ne_zero hn) hx),
        neg_re, hs]
  have ha : Summable a := by
    have hsum : Summable (fun n : ℕ => x ^ (-c) * (n : ℝ) ^ (-c - 1)) :=
      (Real.summable_nat_rpow.mpr (by linarith)).mul_left _
    refine Summable.of_nonneg_of_le (fun n => by dsimp [a]; positivity) (fun n => ?_) hsum
    by_cases hn : n = 0
    · simp [hn, a]
      positivity
    · have hn₀ : 0 < (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn
      have hμ : ‖(μ n : ℂ)‖ ≤ 1 := by
        rw [← Complex.ofReal_intCast, Complex.norm_real, Real.norm_eq_abs]
        exact_mod_cast (ArithmeticFunction.abs_moebius_le_one (n := n))
      dsimp [a]
      rw [norm_div, Complex.norm_natCast, Real.mul_rpow hn₀.le hx.le, Real.rpow_sub_one hn₀.ne']
      calc
        _ ≤ 1 / (n : ℝ) * ((n : ℝ) ^ (-c) * x ^ (-c)) := by gcongr
        _ = _ := by ring
  have hF (n : ℕ) : Integrable (F n) := by
    apply (integrable_norm_iff ?_).mp
    · exact (hK.norm.const_mul (a n)).congr (Eventually.of_forall fun u => (hnorm n u).symm)
    · by_cases hn : n = 0
      · simpa [F, hn] using (aestronglyMeasurable_const (b := (0 : ℂ)))
      · have hnx : (((n : ℝ) * x : ℝ) : ℂ) ≠ 0 :=
          ofReal_ne_zero.mpr (mul_ne_zero (by exact_mod_cast hn) hx.ne')
        have hcont : Continuous (s : ℝ → ℂ) := by unfold s; fun_prop
        have hKcont : Continuous K := (hcont.inv₀ hs₀).pow 2
        have hPow : Continuous (fun u : ℝ => (((n : ℝ) * x : ℝ) : ℂ) ^ (-s u)) :=
          (continuous_const_cpow' hnx).comp hcont.neg
        exact ((continuous_const.mul hPow).mul hKcont).aestronglyMeasurable
  have hi : Summable (fun n : ℕ => ∫ u : ℝ, ‖F n u‖) := by
    simp_rw [hnorm, integral_const_mul]
    exact ha.mul_right _
  have heq (u : ℝ) :
      (x : ℂ) ^ (-s u) * ((riemannZeta (1 + s u))⁻¹ * K u) = ∑' n, F n u := by
    rw [graham_inv_zeta_moebius_series (show 1 < (1 + s u).re by simp [hs, hc]),
      ← tsum_mul_right, ← tsum_mul_left]
    refine tsum_congr fun n => ?_
    by_cases hn : n = 0
    · simp [hn, F]
    · have hnR : 0 < (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn
      have hnC : (n : ℂ) ≠ 0 := by exact_mod_cast hn
      dsimp only [F]
      rw [ofReal_mul, Complex.mul_cpow_ofReal_nonneg hnR.le hx.le, ofReal_natCast,
        cpow_add _ _ hnC, cpow_one]
      simp only [cpow_neg]
      ring
  have hterm (n : ℕ) : (1 / (2 * Real.pi)) • (∫ u : ℝ, F n u) =
      ((μ n : ℂ) / (n : ℂ)) * ((max 0 (-Real.log ((n : ℝ) * x)) : ℝ) : ℂ) := by
    by_cases hn : n = 0
    · simp [F, hn]
    · have hnx : 0 < (n : ℝ) * x := mul_pos (by exact_mod_cast Nat.pos_of_ne_zero hn) hx
      rw [← graham_log_cutoff_perron hc hnx]
      simp_rw [F, mul_assoc]
      change (1 / (2 * Real.pi)) •
          (∫ u : ℝ, ((μ n : ℂ) / n) * ((((n : ℝ) * x : ℝ) : ℂ) ^ (-s u) * K u)) =
        ((μ n : ℂ) / n) * ((1 / (2 * Real.pi)) •
          (∫ u : ℝ, (((n : ℝ) * x : ℝ) : ℂ) ^ (-s u) * K u))
      rw [integral_const_mul, Complex.real_smul, Complex.real_smul]
      ring
  rw [mellinInv]
  change (1 / (2 * Real.pi)) • (∫ u : ℝ, (x : ℂ) ^ (-s u) *
    ((riemannZeta (1 + s u))⁻¹ * K u)) = _
  simp_rw [heq]
  rw [← integral_tsum_of_summable_integral_norm hF hi, Complex.real_smul, ← tsum_mul_left]
  exact tsum_congr hterm

/-- The residue for the logarithmically weighted Möbius sum is one.
This gives the constant in the smoothed form of Graham 1978, page 85, displays 7 and 8. -/
theorem graham_moebius_perron_residue {x : ℝ} (hx : 0 < x) :
    Tendsto (fun s : ℂ => s * ((x : ℂ) ^ s * (riemannZeta (1 + s))⁻¹ * s⁻¹ ^ 2))
      (𝓝[≠] 0) (𝓝 1) := by
  have hcont : ContinuousAt (fun s : ℂ => (x : ℂ) ^ s * (riemannZeta₁ (1 + s))⁻¹) 0 := by
    apply ContinuousAt.mul
    · exact continuousAt_const_cpow (ofReal_ne_zero.mpr hx.ne')
    · apply ContinuousAt.inv₀
      · exact differentiable_riemannZeta₁.continuous.continuousAt.comp (by fun_prop)
      · simp
  have hlim : Tendsto (fun s : ℂ => (x : ℂ) ^ s * (riemannZeta₁ (1 + s))⁻¹)
      (𝓝[≠] 0) (𝓝 1) := by
    simpa using hcont.tendsto.mono_left nhdsWithin_le_nhds
  apply hlim.congr'
  filter_upwards [eventually_mem_nhdsWithin] with s hs
  have hs₀ : s ≠ 0 := hs
  rw [inv_riemannZeta_eq_sub_mul_of_ne_one (show (1 : ℂ) + s ≠ 1 by
    intro h
    apply hs₀
    linear_combination h), add_sub_cancel_left]
  field_simp [hs₀]

/-- The rectangular contour for Graham 1978, page 85, display 8,
has residue one when the translated rectangle contains no zeta zeros. -/
theorem graham_moebius_perron_rectangle {x : ℝ} (hx : 0 < x) {z w : ℂ}
    (hRe : z.re ≤ w.re) (hIm : z.im ≤ w.im) (hrect : Rectangle z w ∈ 𝓝 (0 : ℂ))
    (hζ : ∀ s ∈ Rectangle z w, s ≠ 0 → riemannZeta (1 + s) ≠ 0) :
    RectangleIntegral' (fun s : ℂ => (x : ℂ) ^ s * (riemannZeta (1 + s))⁻¹ * s⁻¹ ^ 2) z w = 1 := by
  let F (s : ℂ) := (x : ℂ) ^ s * (riemannZeta (1 + s))⁻¹ * s⁻¹ ^ 2
  let G (s : ℂ) := (x : ℂ) ^ s * (riemannZeta₁ (1 + s))⁻¹
  have hx₀ : (x : ℂ) ≠ 0 := ofReal_ne_zero.mpr hx.ne'
  have hpow : Differentiable ℂ (fun s : ℂ => (x : ℂ) ^ s) := by
    simp_rw [Complex.cpow_def_of_ne_zero hx₀]
    fun_prop
  have hshift (s : ℂ) (hs : s ≠ 0) : (1 : ℂ) + s ≠ 1 := by
    intro h
    apply hs
    linear_combination h
  have hF : HolomorphicOn F (Rectangle z w \ {0}) := by
    intro s hs
    have hs₀ : s ≠ 0 := hs.2
    have hZ : DifferentiableAt ℂ (fun u : ℂ => riemannZeta (1 + u)) s :=
      (differentiableAt_riemannZeta (hshift s hs₀)).comp s (by fun_prop)
    exact (((hpow.differentiableAt.mul (hZ.inv (hζ s hs.1 hs₀))).mul
      ((differentiableAt_id.inv hs₀).pow 2))).differentiableWithinAt
  have hG : DifferentiableAt ℂ G 0 := by
    have hZ : DifferentiableAt ℂ (fun u : ℂ => riemannZeta₁ (1 + u)) 0 :=
      differentiable_riemannZeta₁.differentiableAt.comp 0 (by fun_prop)
    exact hpow.differentiableAt.mul (hZ.inv (by simp))
  have hG₀ : G 0 = 1 := by simp [G]
  have hnear : (F - (fun s : ℂ => 1 / (s - 0))) =O[𝓝[≠] 0] (1 : ℂ → ℂ) := by
    obtain ⟨C, hC⟩ := hG.isBigO_sub.bound
    refine IsBigO.of_bound C ?_
    filter_upwards [hC.filter_mono nhdsWithin_le_nhds, eventually_mem_nhdsWithin] with s hCs hs
    have hs₀ : s ≠ 0 := hs
    have hf : F s = G s / s := by
      dsimp only [F, G]
      rw [inv_riemannZeta_eq_sub_mul_of_ne_one (hshift s hs₀), add_sub_cancel_left]
      field_simp [hs₀]
    simp only [Pi.sub_apply, sub_zero, Pi.one_apply, norm_one, mul_one, hf, ← sub_div, norm_div]
    apply (div_le_iff₀ (norm_pos_iff.mpr hs₀)).mpr
    simpa [hG₀] using hCs
  exact ResidueTheoremOnRectangleWithSimplePole' hRe hIm hrect hF hnear

end LeanLab.LPZ2007.SplitDensity837
