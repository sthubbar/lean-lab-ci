import LeanLab.HelfgottMajor.SPLIT_positive_mass_window_two_high_window_le

/-!
Refutation of `positive_mass_window_two_high_window_low_half_le` in
`LeanLab.HelfgottMajor.SPLIT_positive_mass_window_two_high_window_le`.

The leaf drops the hypothesis `2 * pi * exp 2 ≤ (q : ℝ) * T` carried by the parent
statement. At `q = 1`, the trivial character modulo one, `δ = 0` and `T = 2`, the weight
`log (q * t / (2 * pi)) = log (t / (2 * pi))` is strictly negative on `[1, 2]` while
`‖gaussianMellin 0 (1 / 2 + t I)‖` is strictly positive there, so the right hand side is
strictly negative. The left hand side is a `tsum` of nonnegative terms, hence nonnegative,
so the asserted inequality fails.
-/

namespace LeanLab.HelfgottMajor.Decomp431a
open Real LeanLab.HelfgottArcs Decomp269a Decomp269b Decomp389b

private lemma norm_gaussianMellin_critical_pos_q8v3 (t : ℝ) :
    0 < ‖gaussianMellin 0 ((1 / 2 : ℂ) + (t : ℝ) * Complex.I)‖ := by
  set s : ℂ := (1 / 2 : ℂ) + (t : ℝ) * Complex.I
  have hsre : s.re = 1 / 2 := by
    simp [s, Complex.add_re, Complex.mul_re]
  have hs : 0 < s.re := by rw [hsre]; norm_num
  rw [Gaussian309.mellin_zero_shift s hs]
  rw [norm_mul, norm_mul]
  have h1 : (0 : ℝ) < ‖(1 / 2 : ℂ)‖ := by norm_num
  have h2 : (0 : ℝ) < ‖(2 : ℂ) ^ (s / 2)‖ := by
    have h := Complex.norm_cpow_eq_rpow_re_of_pos (x := (2 : ℝ)) (by norm_num) (s / 2)
    have h2' : ‖(2 : ℂ) ^ (s / 2)‖ = (2 : ℝ) ^ (s / 2).re := by simpa using h
    rw [h2']
    exact Real.rpow_pos_of_pos (by norm_num) _
  have h3 : (0 : ℝ) < ‖Complex.Gamma (s / 2)‖ := by
    rw [norm_pos_iff]
    apply Complex.Gamma_ne_zero_of_re_pos
    have hre : (s / 2).re = 1 / 4 := by
      simp [s, Complex.div_ofNat_re, Complex.add_re, Complex.mul_re]
      norm_num
    rw [hre]; norm_num
  exact mul_pos (mul_pos h1 h2) h3

private lemma integral_high_window_weight_neg_q8v3 :
    (∫ t in (1 : ℝ)..(2 : ℝ),
      ‖gaussianMellin 0 ((1 / 2 : ℂ) + (t : ℝ) * Complex.I)‖ * log (t / (2 * π))) < 0 := by
  let F : ℝ → ℝ := fun t =>
    ‖gaussianMellin 0 ((1 / 2 : ℂ) + (t : ℝ) * Complex.I)‖ * log (t / (2 * π))
  have hcontG : Continuous (fun t : ℝ => gaussianMellin 0 ((1 / 2 : ℂ) + (t : ℝ) * Complex.I)) := by
    rw [continuous_iff_continuousAt]
    intro t
    have hd : DifferentiableAt ℂ (gaussianMellin 0) ((1 / 2 : ℂ) + (t : ℝ) * Complex.I) := by
      apply Continuation457.gaussian_mellin_differentiable
      simp [Complex.add_re, Complex.mul_re]
    have hline : ContinuousAt (fun u : ℝ => (1 / 2 : ℂ) + (u : ℝ) * Complex.I) t := by
      fun_prop
    exact ContinuousAt.comp (f := fun u : ℝ => (1 / 2 : ℂ) + (u : ℝ) * Complex.I) (x := t)
      hd.continuousAt hline
  have hcontN : ContinuousOn
      (fun t : ℝ => ‖gaussianMellin 0 ((1 / 2 : ℂ) + (t : ℝ) * Complex.I)‖)
      (Set.Icc (1 : ℝ) 2) :=
    (continuous_norm.comp hcontG).continuousOn
  have hcontL : ContinuousOn (fun t : ℝ => log (t / (2 * π))) (Set.Icc (1 : ℝ) 2) := by
    have hlin : ContinuousOn (fun t : ℝ => t / (2 * π)) (Set.Icc (1 : ℝ) 2) := by fun_prop
    exact continuousOn_log.comp hlin (by
      intro x hx
      simp only [Set.mem_compl_iff, Set.mem_singleton_iff]
      have hx1 : 0 < x := by linarith [hx.1]
      positivity)
  have hcontF : ContinuousOn F (Set.Icc (1 : ℝ) 2) := hcontN.mul hcontL
  have hlogneg : ∀ t ∈ Set.Icc (1 : ℝ) 2, log (t / (2 * π)) < 0 := by
    intro t ht
    apply Real.log_neg
    · have ht1 : 0 < t := by linarith [ht.1]
      positivity
    · rw [div_lt_one (by positivity)]
      nlinarith [Real.pi_gt_three, ht.2]
  have hFnonpos : ∀ t ∈ Set.Ioc (1 : ℝ) 2, F t ≤ 0 := by
    intro t ht
    have hlog := hlogneg t ⟨ht.1.le, ht.2⟩
    exact mul_nonpos_of_nonneg_of_nonpos (norm_nonneg _) hlog.le
  have hFneg1 : F 1 < 0 := by
    have hlog := hlogneg 1 ⟨by norm_num, by norm_num⟩
    exact mul_neg_of_pos_of_neg (norm_gaussianMellin_critical_pos_q8v3 1) hlog
  have hpos : 0 < ∫ t in (1 : ℝ)..(2 : ℝ), -F t := by
    apply intervalIntegral.integral_pos (by norm_num : (1 : ℝ) < 2)
    · exact hcontF.neg
    · intro x hx
      exact neg_nonneg.mpr (hFnonpos x hx)
    · exact ⟨1, ⟨by norm_num, by norm_num⟩, neg_pos.mpr hFneg1⟩
  have hneg : ∫ t in (1 : ℝ)..(2 : ℝ), F t < 0 := by
    have hie := intervalIntegral.integral_neg (f := F) (a := (1 : ℝ)) (b := (2 : ℝ)) (μ := MeasureTheory.volume)
    rw [hie] at hpos
    linarith
  exact hneg

private lemma tsum_indicator_norm_nonneg_q8v3
    (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (δ T : ℝ)
    (S : Set {ρ : ℂ // DirichletCharacter.LFunction χ ρ = 0 ∧
        0 < ρ.re ∧ ρ.re < 1 ∧ |ρ.im| ≤ T}) :
    (0 : ℝ) ≤ ∑' ρ : {ρ : ℂ // DirichletCharacter.LFunction χ ρ = 0 ∧
        0 < ρ.re ∧ ρ.re < 1 ∧ |ρ.im| ≤ T},
      Set.indicator S (fun ρ => ‖mellinMassTerm χ δ ρ.val‖) ρ := by
  apply tsum_nonneg
  intro ρ
  by_cases hmem : S ρ
  · rw [Set.indicator_of_mem hmem]
    exact norm_nonneg _
  · rw [Set.indicator_of_notMem hmem]

private lemma rhs_q1_delta0_T2_neg_q8v3 :
    (1 / 8 : ℝ) * ((1 / (2 * π)) * (∫ t in (1 : ℝ)..(2 : ℝ),
      ‖gaussianMellin 0 ((1 / 2 : ℂ) + (t : ℝ) * Complex.I)‖ *
        log (((1 : ℕ) : ℝ) * t / (2 * π)))) < 0 := by
  have hint := integral_high_window_weight_neg_q8v3
  have hint' : (∫ t in (1 : ℝ)..(2 : ℝ),
      ‖gaussianMellin 0 ((1 / 2 : ℂ) + (t : ℝ) * Complex.I)‖ *
        log (((1 : ℕ) : ℝ) * t / (2 * π))) < 0 := by
    simpa using hint
  apply mul_neg_of_pos_of_neg
  · norm_num
  apply mul_neg_of_pos_of_neg
  · positivity
  · exact hint'

theorem not_positive_mass_window_two_high_window_low_half_le :
    ¬ (type_of% @positive_mass_window_two_high_window_low_half_le) := by
  intro h
  let χ : DirichletCharacter ℂ 1 := 1
  have hh := h 1 χ 0 2 (by norm_num : (1 : ℝ) ≤ 2)
  have hrhs : (1 / 8 : ℝ) * ((1 / (2 * π)) * (∫ t in (1 : ℝ)..(2 : ℝ),
      ‖gaussianMellin 0 ((1 / 2 : ℂ) + (t : ℝ) * Complex.I)‖ *
        log (((1 : ℕ) : ℝ) * t / (2 * π)))) < 0 := rhs_q1_delta0_T2_neg_q8v3
  have hlhs : (0 : ℝ) ≤ ∑' ρ : {ρ : ℂ // DirichletCharacter.LFunction χ ρ = 0 ∧
        0 < ρ.re ∧ ρ.re < 1 ∧ |ρ.im| ≤ 2},
      Set.indicator {ρ | 7 / 4 < ρ.val.im ∧ ρ.val.im ≤ 15 / 8}
        (fun ρ => ‖mellinMassTerm χ 0 ρ.val‖) ρ :=
    tsum_indicator_norm_nonneg_q8v3 1 χ 0 2 _
  linarith

end LeanLab.HelfgottMajor.Decomp431a
