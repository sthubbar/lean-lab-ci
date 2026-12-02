import Mathlib

/-!
The Euler product part of the argument bound of Bellotti and Wong, arXiv 2412.15470v2 page 9.
Use the Dirichlet series for the logarithm in the half plane of absolute convergence.
AI wrote this Lean code. Binary Goldbach is open.
-/

namespace LeanLab.HelfgottMajor.BookEulerArgument756
open Complex Filter Topology Set LSeries ArithmeticFunction

private noncomputable abbrev logCoeff (n : ℕ) : ℂ :=
  (vonMangoldt n : ℂ) / (Real.log n : ℂ)

private theorem norm_logCoeff (n : ℕ) : ‖logCoeff n‖ = vonMangoldt n / Real.log n := by
  rw [logCoeff, ← Complex.ofReal_div, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (div_nonneg vonMangoldt_nonneg (Real.log_natCast_nonneg n))]

private theorem logCoeff_summable {s : ℂ} (hs : 1 < s.re) : LSeriesSummable logCoeff s := by
  have hone := LSeriesSummable_one_iff.mpr hs
  refine Summable.of_norm (hone.norm.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => norm_term_le s ?_))
  rw [norm_logCoeff]
  change vonMangoldt n / Real.log n ≤ ‖(1 : ℂ)‖
  rcases n with _ | n
  · simp
  rcases n with _ | n
  · simp
  rw [norm_one, div_le_one (Real.log_pos (by exact_mod_cast Nat.lt_add_of_pos_left (Nat.succ_pos n)))]
  exact vonMangoldt_le_log

private theorem logCoeff_abscissa : abscissaOfAbsConv logCoeff ≤ 1 := by
  apply LSeries.abscissaOfAbsConv_le_of_forall_lt_LSeriesSummable (x := 1)
  intro x hx
  exact logCoeff_summable (by simpa using hx)

private theorem eulerLog_hasDerivAt {s : ℂ} (hs : 1 < s.re) :
    HasDerivAt (LSeries logCoeff) (logDeriv riemannZeta s) s := by
  have hconv : abscissaOfAbsConv logCoeff < (s.re : EReal) :=
    logCoeff_abscissa.trans_lt (by exact_mod_cast hs)
  have hF := LSeries_hasDerivAt hconv
  have hEq : riemannZeta =ᶠ[𝓝 s] fun w => Complex.exp (LSeries logCoeff w) := by
    filter_upwards [(Complex.continuous_re.continuousAt.tendsto).eventually_const_lt hs] with w hw
    exact (riemannZeta_eq_exp_LSeries hw).symm
  have hZ := hF.cexp.congr_of_eventuallyEq hEq
  have hh : logDeriv riemannZeta s = -LSeries (logMul logCoeff) s := by
    rw [logDeriv_apply, hZ.deriv, ← riemannZeta_eq_exp_LSeries hs]
    change Complex.exp (LSeries logCoeff s) * (-LSeries (logMul logCoeff) s) /
      Complex.exp (LSeries logCoeff s) = _
    field_simp [Complex.exp_ne_zero]
  rwa [hh]

private theorem norm_eulerLog_le {s : ℂ} (hs : 1 < s.re) :
    ‖LSeries logCoeff s‖ ≤ Real.log (riemannZeta (s.re : ℂ)).re := by
  rw [LSeries, log_riemannZeta_eq hs]
  refine (norm_tsum_le_tsum_norm (logCoeff_summable hs).norm).trans_eq ?_
  apply tsum_congr
  intro n
  rw [norm_term_eq]
  by_cases hn : n = 0
  · simp [hn]
  rw [ite_eq_right hn, norm_logCoeff, div_div, mul_comm (Real.log n)]

private theorem eulerLog_at_real {x : ℝ} (hx : 1 < x) :
    LSeries logCoeff (x : ℂ) = (Real.log (riemannZeta (x : ℂ)).re : ℂ) := by
  rw [LSeries_def₀ (by simp [logCoeff]), log_riemannZeta_eq hx, Complex.ofReal_tsum]
  apply tsum_congr
  intro n
  rw [Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_cpow (by positivity),
    Complex.ofReal_natCast]
  simp only [logCoeff, div_div, mul_comm (Real.log n : ℂ)]

/-- The argument variation on the path from two to height T and to real part σ
is at most log ζ of σ for σ greater than one. Bellotti and Wong page 9. -/
theorem zeta_right_argument {σ : ℝ} (hσ : 1 < σ) (T : ℝ) :
    |((∫ t in (0 : ℝ)..T, logDeriv riemannZeta (2 + (t : ℂ) * I) * I) -
      ∫ x in σ..2, logDeriv riemannZeta ((x : ℂ) + (T : ℂ) * I)).im| ≤
        Real.log (riemannZeta (σ : ℂ)).re := by
  let G := LSeries logCoeff
  let V (t : ℝ) : ℂ := 2 + (t : ℂ) * I
  let H (x : ℝ) : ℂ := (x : ℂ) + (T : ℂ) * I
  have hV (t : ℝ) : 1 < (V t).re := by simp [V]
  have hH {x : ℝ} (hx : x ∈ Set.uIcc σ 2) : 1 < (H x).re := by
    have hmin : 1 < min σ 2 := lt_min hσ (by norm_num)
    simpa [H] using hmin.trans_le hx.1
  have hD : ContinuousOn (logDeriv riemannZeta) {s : ℂ | 1 < s.re} := by
    have hv : {s : ℂ | 1 < s.re} ⊆ {s : ℂ | abscissaOfAbsConv (logMul logCoeff) < (s.re : EReal)} := by
      intro s hs
      rw [Set.mem_ofPred_eq, abscissaOfAbsConv_logMul]
      exact logCoeff_abscissa.trans_lt (by exact_mod_cast (show 1 < s.re from hs))
    refine ((LSeries_differentiableOn (logMul logCoeff)).continuousOn.mono hv).neg.congr ?_
    intro s hs
    exact (eulerLog_hasDerivAt hs).unique
      (LSeries_hasDerivAt (logCoeff_abscissa.trans_lt (by exact_mod_cast (show 1 < s.re from hs))))
  have hvderiv (t : ℝ) :
      HasDerivAt (G ∘ V) (logDeriv riemannZeta (V t) * I) t := by
    have hpath : HasDerivAt V I t := by
      simpa [V] using (((hasDerivAt_id t).ofReal_comp.mul_const I).const_add 2)
    simpa only [smul_eq_mul, mul_comm] using (eulerLog_hasDerivAt (hV t)).scomp t hpath
  have hhderiv (x : ℝ) (hx : x ∈ Set.uIcc σ 2) :
      HasDerivAt (G ∘ H) (logDeriv riemannZeta (H x)) x := by
    have hpath : HasDerivAt H 1 x := by
      simpa [H] using (hasDerivAt_id x).ofReal_comp.add_const ((T : ℂ) * I)
    simpa only [one_smul] using (eulerLog_hasDerivAt (hH hx)).scomp x hpath
  have hVint : IntervalIntegrable (fun t => logDeriv riemannZeta (V t) * I) MeasureTheory.volume 0 T :=
    ((hD.comp ((show Continuous V by dsimp [V]; fun_prop).continuousOn)
      (fun t _ => hV t)).mul continuousOn_const).intervalIntegrable
  have hHint : IntervalIntegrable (fun x => logDeriv riemannZeta (H x)) MeasureTheory.volume σ 2 :=
    (hD.comp ((show Continuous H by dsimp [H]; fun_prop).continuousOn)
      (fun _ hx => hH hx)).intervalIntegrable
  change |((∫ t in (0 : ℝ)..T, logDeriv riemannZeta (V t) * I) -
      ∫ x in σ..2, logDeriv riemannZeta (H x)).im| ≤ _
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hvderiv t) hVint,
    intervalIntegral.integral_eq_sub_of_hasDerivAt hhderiv hHint]
  have htop : V T = H 2 := by norm_num [V, H]
  have hbase : V 0 = (2 : ℝ) := by norm_num [V]
  have hreal : (G ((2 : ℝ) : ℂ)).im = 0 := by
    change (LSeries logCoeff ((2 : ℝ) : ℂ)).im = 0
    rw [eulerLog_at_real (by norm_num : (1 : ℝ) < 2), Complex.ofReal_im]
  simp only [Function.comp_apply, htop, hbase, Complex.sub_im, hreal, sub_zero]
  have hnorm : ‖G (H σ)‖ ≤ Real.log (riemannZeta (σ : ℂ)).re := by
    simpa [G, H] using norm_eulerLog_le (s := H σ) (by simpa [H])
  have hbound := (Complex.abs_im_le_norm (G (H σ))).trans hnorm
  convert hbound using 2
  ring

end LeanLab.HelfgottMajor.BookEulerArgument756
