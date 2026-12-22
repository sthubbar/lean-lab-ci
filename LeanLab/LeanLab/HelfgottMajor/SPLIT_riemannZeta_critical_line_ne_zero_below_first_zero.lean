import LeanLab.HelfgottMajor.Feed1122ZetaLowBox
import LeanLab.HelfgottMajor.SPLIT_zeta_zero_free_four_fourteen

/-!
# Split of Gram's line leaf `riemannZeta_critical_line_ne_zero_below_first_zero` at height `6`,
burst-20261127 S2

The MEDIUM leaf `ZeroCount1623.riemannZeta_critical_line_ne_zero_below_first_zero` of
`SPLIT_riemannZeta_zero_free_low.lean`, Gram, Acta Math. 27 1903, asks that
`ζ(1/2 + it) ≠ 0` for `0 < t < 14.134`. Up to height `6` the lab now proves more, a zero free
box in the whole open strip, by the Euler Maclaurin formula, Edwards, Riemann's Zeta Function,
1974, Chapter 6:

* `Feed1122ZetaLowBox.riemannZeta_ne_zero_lowbox`, the range `(0, 1]`;
* `Feed1122ZetaEM4.riemannZeta_ne_zero_one_four`, the range `(1, 4]`;
* `SplitZetaZeroFreeFourFourteen.riemannZeta_ne_zero_four_six`, the range `(4, 6]`.

So the leaf reduces to the line segment `6 < t < 14.134`.

* PROVED `riemannZeta_ne_zero_strip_zero_six`: no zero with `0 < Re < 1` and `0 < Im ≤ 6`.
* LEAF MEDIUM `riemannZeta_critical_line_ne_zero_six_first_zero`: `6 < t < 14.134`.
* PROVED `riemannZeta_critical_line_ne_zero_below_first_zero_of_leaves`, exactly the old leaf.

AI wrote this Lean code. Binary Goldbach is open.
-/

namespace LeanLab.HelfgottMajor.SplitGramLineBelowFirstZero
open Complex

/-- `ζ` has no zero with `0 < Re ρ < 1` and `0 < Im ρ ≤ 6`, from the three proved Euler
Maclaurin ranges. -/
theorem riemannZeta_ne_zero_strip_zero_six (ρ : ℂ) (h0 : 0 < ρ.re) (h1 : ρ.re < 1)
    (ht0 : 0 < ρ.im) (ht1 : ρ.im ≤ 6) : riemannZeta ρ ≠ 0 := by
  by_cases ha : ρ.im ≤ 1
  · exact LeanLab.HelfgottMajor.Feed1122ZetaLowBox.riemannZeta_ne_zero_lowbox ρ h0 h1 ht0 ha
  by_cases hb : ρ.im ≤ 4
  · exact LeanLab.HelfgottMajor.Feed1122ZetaEM4.riemannZeta_ne_zero_one_four ρ h0 h1
      (not_le.mp ha) hb
  · exact LeanLab.HelfgottMajor.SplitZetaZeroFreeFourFourteen.riemannZeta_ne_zero_four_six ρ h0
      h1 (not_le.mp hb) ht1

open Set MeasureTheory Filter Topology
open LeanLab.HelfgottMajor.Feed1122ZetaEM4

private lemma integrableOn_weight_cpow_N_aux {N : ℕ} (hN : 1 ≤ N) {g : ℝ → ℝ} (hg : Measurable g) {C : ℝ}
    (hC : ∀ x, |g x| ≤ C) {a : ℂ} (ha : a.re < -1) :
    IntegrableOn (fun x : ℝ => ((g x : ℝ) : ℂ) * (x : ℂ) ^ a) (Ioi (N : ℝ)) :=
  (integrableOn_weight_cpow hg hC ha).mono_set (Ioi_subset_Ioi (by exact_mod_cast hN))

private lemma ibp_genN_aux {N : ℕ} (hN : 1 ≤ N) {P p : ℝ → ℝ} (hPc : Continuous P)
    (hPd : ∀ x, HasDerivWithinAt P (p x) (Ioi x) x)
    (hPm : Measurable P) (hpm : Measurable p) {C C' : ℝ} (hPb : ∀ x, |P x| ≤ C)
    (hpb : ∀ x, |p x| ≤ C') {P0 : ℝ} (hP0 : ∀ n : ℕ, P n = P0) {a : ℂ} (ha : a.re < -1) :
    (∫ x in Ioi (N : ℝ), ((p x : ℝ) : ℂ) * (x : ℂ) ^ a) +
      a * ∫ x in Ioi (N : ℝ), ((P x : ℝ) : ℂ) * (x : ℂ) ^ (a - 1) =
      -(P0 : ℂ) * (N : ℂ) ^ a := by
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  set f1 : ℝ → ℂ := fun x => ((p x : ℝ) : ℂ) * (x : ℂ) ^ a with hf1
  set f2 : ℝ → ℂ := fun x => ((P x : ℝ) : ℂ) * (x : ℂ) ^ (a - 1) with hf2
  set G : ℝ → ℂ := fun x => ((P x : ℝ) : ℂ) * (x : ℂ) ^ a with hG
  have i1 : IntegrableOn f1 (Ioi (N : ℝ)) := integrableOn_weight_cpow_N_aux hN hpm hpb ha
  have i2 : IntegrableOn f2 (Ioi (N : ℝ)) :=
    integrableOn_weight_cpow_N_aux hN hPm hPb (by simp; linarith)
  have i12 : IntegrableOn (fun x => f1 x + a * f2 x) (Ioi (N : ℝ)) := i1.add (i2.const_mul _)
  have hr : a ≠ 0 := by
    intro h; rw [h] at ha; simp at ha; linarith
  have hderiv : ∀ x ∈ Ioi (N : ℝ), HasDerivWithinAt G (f1 x + a * f2 x) (Ioi x) x := by
    intro x hx
    rw [mem_Ioi] at hx
    have hp : HasDerivAt (fun y : ℝ => (y : ℂ) ^ a) (a * x ^ (a - 1)) x :=
      hasDerivAt_ofReal_cpow_const (by linarith) hr
    have := (hPd x).ofReal_comp.mul hp.hasDerivWithinAt
    convert this using 1
    simp only [hf1, hf2]
    ring
  have hGcont : ∀ b : ℝ, ContinuousOn G (Icc (N : ℝ) b) := by
    intro b
    refine ContinuousOn.mul (Complex.continuous_ofReal.comp hPc).continuousOn ?_
    intro x hx
    have hx0 : 0 < x := lt_of_lt_of_le (by linarith) hx.1
    exact (hasDerivAt_ofReal_cpow_const hx0.ne' hr).continuousAt.continuousWithinAt
  have hfin : ∀ n : ℕ, N ≤ n → ∫ x in (N : ℝ)..n, (f1 x + a * f2 x) = G n - G N := by
    intro n hn
    have hn' : (N : ℝ) ≤ n := by exact_mod_cast hn
    apply intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le hn' (hGcont n)
    · intro x hx
      exact hderiv x hx.1
    · exact (intervalIntegrable_iff_integrableOn_Ioc_of_le hn').mpr
        (i12.mono_set Ioc_subset_Ioi_self)
  have hGn : ∀ n : ℕ, G n = (P0 : ℂ) * (n : ℂ) ^ a := by
    intro n
    simp only [hG, hP0]
    rfl
  have hlim1 : Tendsto (fun n : ℕ => ∫ x in (N : ℝ)..n, (f1 x + a * f2 x)) atTop
      (𝓝 (∫ x in Ioi (N : ℝ), (f1 x + a * f2 x))) :=
    intervalIntegral_tendsto_integral_Ioi (N : ℝ) i12 tendsto_natCast_atTop_atTop
  have hpow : Tendsto (fun n : ℕ => (n : ℂ) ^ a) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have h2 : Tendsto (fun n : ℕ => (n : ℝ) ^ a.re) atTop (𝓝 0) := by
      have := (tendsto_rpow_neg_atTop (y := -a.re) (by linarith)).comp
        tendsto_natCast_atTop_atTop
      refine this.congr' ?_
      filter_upwards with n
      simp only [Function.comp_apply, neg_neg]
    refine h2.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    rw [show ((n : ℂ)) = ((n : ℝ) : ℂ) by push_cast; rfl,
      Complex.norm_cpow_eq_rpow_re_of_pos (by exact_mod_cast hn)]
  have hlim2 : Tendsto (fun n : ℕ => ∫ x in (N : ℝ)..n, (f1 x + a * f2 x)) atTop
      (𝓝 (-(P0 : ℂ) * (N : ℂ) ^ a)) := by
    have : Tendsto (fun n : ℕ => G n - G N) atTop
        (𝓝 ((P0 : ℂ) * 0 - (P0 : ℂ) * (N : ℂ) ^ a)) := by
      simp_rw [hGn]
      exact ((hpow.const_mul _).sub_const _)
    rw [show ((P0 : ℂ) * 0 - (P0 : ℂ) * (N : ℂ) ^ a) = -(P0 : ℂ) * (N : ℂ) ^ a by ring] at this
    refine this.congr' ?_
    filter_upwards [eventually_ge_atTop N] with n hn
    exact (hfin n hn).symm
  have hval := tendsto_nhds_unique hlim1 hlim2
  rw [integral_add i1 (i2.const_mul _), integral_const_mul] at hval
  exact hval

private theorem riemannZeta_eq_EM4N_aux {N : ℕ} (hN : 1 ≤ N) {s : ℂ} (hs : 0 < s.re) (h1 : s ≠ 1) :
    riemannZeta s = (∑ n ∈ Finset.range (N + 1), 1 / (n : ℂ) ^ s) +
      (N : ℂ) ^ (1 - s) / (s - 1) - (N : ℂ) ^ (-s) / 2 + s * (N : ℂ) ^ (-s - 1) / 12 -
      s * (s + 1) * (s + 2) / 720 * (N : ℂ) ^ (-s - 3) -
      s * (s + 1) * (s + 2) * (s + 3) / 2 * ∫ x in Ioi (N : ℝ),
        ((((Int.fract x) ^ 4 - 2 * (Int.fract x) ^ 3 + (Int.fract x) ^ 2 - 1 / 30) / 12 : ℝ) : ℂ) *
          (x : ℂ) ^ (-s - 4) := by
  have hmf : Measurable (Int.fract : ℝ → ℝ) := measurable_fract
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  -- step one
  have hc2 : Continuous fun x : ℝ => -((Int.fract x) ^ 2 - Int.fract x + 1 / 6) / 2 :=
    (continuous_B2fract.neg).div_const 2
  have hd2 : ∀ x : ℝ, HasDerivWithinAt
      (fun x : ℝ => -((Int.fract x) ^ 2 - Int.fract x + 1 / 6) / 2)
      (1 / 2 - Int.fract x) (Ioi x) x := by
    intro x
    have hf := hasDerivWithinAt_fract x
    have := ((((hf.pow 2).sub hf).add_const (1 / 6 : ℝ)).neg).div_const 2
    convert this using 1
    simp
    ring
  have hb2 : ∀ x : ℝ, |-((Int.fract x) ^ 2 - Int.fract x + 1 / 6) / 2| ≤ 1 / 12 := by
    intro x
    have := abs_B2_le x
    rw [abs_div, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    linarith
  have h2 := ibp_genN_aux hN hc2 hd2 (by fun_prop) (measurable_const.sub hmf)
    hb2 abs_half_sub_fract_le (P0 := -1 / 12) (by intro n; simp; norm_num) (a := -s - 1)
    (by simp; linarith)
  -- step two
  have hc3 : Continuous fun x : ℝ =>
      ((Int.fract x) ^ 3 - 3 / 2 * (Int.fract x) ^ 2 + 1 / 2 * Int.fract x) / 3 := by
    have := ContinuousOn.comp_fract'' (f := fun y : ℝ => (y ^ 3 - 3 / 2 * y ^ 2 + 1 / 2 * y) / 3)
      (by fun_prop) (by norm_num)
    exact this
  have hd3 : ∀ x : ℝ, HasDerivWithinAt (fun x : ℝ =>
      ((Int.fract x) ^ 3 - 3 / 2 * (Int.fract x) ^ 2 + 1 / 2 * Int.fract x) / 3)
      ((Int.fract x) ^ 2 - Int.fract x + 1 / 6) (Ioi x) x := by
    intro x
    have hf := hasDerivWithinAt_fract x
    have := ((((hf.pow 3).sub ((hf.pow 2).const_mul (3 / 2))).add
      (hf.const_mul (1 / 2)))).div_const 3
    convert this using 1
    simp
    ring
  have h3 := ibp_genN_aux hN hc3 hd3 (by fun_prop) (((hmf.pow_const 2).sub hmf).add_const _)
    abs_B3_le abs_B2_le (P0 := 0) (by intro n; simp) (a := -s - 2) (by simp; linarith)
  -- step three
  have hc4 : Continuous fun x : ℝ =>
      ((Int.fract x) ^ 4 - 2 * (Int.fract x) ^ 3 + (Int.fract x) ^ 2 - 1 / 30) / 12 := by
    have := ContinuousOn.comp_fract''
      (f := fun y : ℝ => (y ^ 4 - 2 * y ^ 3 + y ^ 2 - 1 / 30) / 12) (by fun_prop) (by norm_num)
    exact this
  have hd4 : ∀ x : ℝ, HasDerivWithinAt (fun x : ℝ =>
      ((Int.fract x) ^ 4 - 2 * (Int.fract x) ^ 3 + (Int.fract x) ^ 2 - 1 / 30) / 12)
      (((Int.fract x) ^ 3 - 3 / 2 * (Int.fract x) ^ 2 + 1 / 2 * Int.fract x) / 3) (Ioi x) x := by
    intro x
    have hf := hasDerivWithinAt_fract x
    have := ((((hf.pow 4).sub ((hf.pow 3).const_mul 2)).add (hf.pow 2)).sub_const
      (1 / 30 : ℝ)).div_const 12
    convert this using 1
    simp
    ring
  have h4 := ibp_genN_aux hN hc4 hd4 (by fun_prop) (by fun_prop) abs_B4_le abs_B3_le
    (P0 := -1 / 360) (by intro n; simp; norm_num) (a := -s - 3) (by simp; linarith)
  have e2 : (-s - 1 - 1) = -s - 2 := by ring
  have e3 : (-s - 2 - 1) = -s - 3 := by ring
  have e4 : (-s - 3 - 1) = -s - 4 := by ring
  rw [e2] at h2
  rw [e3] at h3
  rw [e4] at h4
  -- the ported first order formula
  have h0 := Zeta0EqZeta hN hs h1
  rw [riemannZeta0] at h0
  have hcongr : ∫ x in Ioi (N : ℝ), ((⌊x⌋ : ℂ) + 1 / 2 - (x : ℂ)) / (x : ℂ) ^ (s + 1) =
      ∫ x in Ioi (N : ℝ), (((1 / 2 - Int.fract x : ℝ)) : ℂ) * (x : ℂ) ^ (-s - 1) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun x _ => ?_
    rw [show (-s - 1) = -(s + 1) by ring, Complex.cpow_neg, div_eq_mul_inv, Int.fract]
    push_cast
    ring
  rw [hcongr] at h0
  have hpw : (N : ℂ) ^ (1 - s) / (s - 1) = -(N : ℂ) ^ (1 - s) / (1 - s) := by
    have ha : s - 1 ≠ 0 := sub_ne_zero.mpr h1
    have hb : 1 - s ≠ 0 := sub_ne_zero.mpr (Ne.symm h1)
    field_simp
    ring
  rw [hpw]
  push_cast at h0 h2 h3 h4 ⊢
  have hneg : ∫ x in Ioi (N : ℝ), -(((Int.fract x : ℝ) : ℂ) ^ 2 - ((Int.fract x : ℝ) : ℂ) +
      1 / 6) / 2 * (x : ℂ) ^ (-s - 2) = -1 / 2 * ∫ x in Ioi (N : ℝ),
      (((Int.fract x : ℝ) : ℂ) ^ 2 - ((Int.fract x : ℝ) : ℂ) + 1 / 6) * (x : ℂ) ^ (-s - 2) := by
    rw [← integral_const_mul]
    congr 1
    ext x
    ring
  rw [hneg] at h2
  linear_combination (-1 : ℂ) * h0 + s * h2 - s * (s + 1) / 2 * h3 -
    s * (s + 1) * (s + 2) / 2 * h4

private lemma norm_weight_int_le_N_aux {N : ℕ} (hN : 1 ≤ N) {g : ℝ → ℝ} (hg : Measurable g) {C : ℝ}
    (hC : ∀ x, |g x| ≤ C) {a : ℂ} (ha : a.re < -1) :
    ‖∫ x in Ioi (N : ℝ), ((g x : ℝ) : ℂ) * (x : ℂ) ^ a‖ ≤
      C * (N : ℝ) ^ (a.re + 1) / (-a.re - 1) := by
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  have hint : IntegrableOn (fun x : ℝ => C * x ^ a.re) (Ioi (N : ℝ)) :=
    (integrableOn_Ioi_rpow_of_lt ha hN0).const_mul C
  refine (norm_integral_le_integral_norm _).trans ?_
  have hI := integral_Ioi_rpow_of_lt ha hN0
  have hval : ∫ x in Ioi (N : ℝ), C * x ^ a.re = C * (N : ℝ) ^ (a.re + 1) / (-a.re - 1) := by
    rw [integral_const_mul, hI, mul_div_assoc]
    congr 1
    rw [neg_div, ← div_neg]
    congr 1
    ring
  rw [← hval]
  refine integral_mono_ae ?_ hint ?_
  · exact (integrableOn_weight_cpow_N_aux hN hg hC ha).norm
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    rw [mem_Ioi] at hx
    have hx0 : 0 < x := lt_trans hN0 hx
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
      Complex.norm_cpow_eq_rpow_re_of_pos hx0]
    exact mul_le_mul_of_nonneg_right (hC x) (Real.rpow_nonneg hx0.le _)

private lemma abs_B5_le_aux (x : ℝ) : |((Int.fract x) ^ 5 - 5 / 2 * (Int.fract x) ^ 4 +
    5 / 3 * (Int.fract x) ^ 3 - 1 / 6 * Int.fract x) / 60| ≤ 1 := by
  have h0 := Int.fract_nonneg x
  have h1 := (Int.fract_lt_one x).le
  have a3 : (Int.fract x) ^ 3 ≤ 1 := pow_le_one₀ h0 h1
  have a4 : (Int.fract x) ^ 4 ≤ 1 := pow_le_one₀ h0 h1
  have a5 : (Int.fract x) ^ 5 ≤ 1 := pow_le_one₀ h0 h1
  have b3 : 0 ≤ (Int.fract x) ^ 3 := pow_nonneg h0 3
  have b4 : 0 ≤ (Int.fract x) ^ 4 := pow_nonneg h0 4
  have b5 : 0 ≤ (Int.fract x) ^ 5 := pow_nonneg h0 5
  rw [abs_le]; constructor <;> linarith

private lemma abs_B6_le_aux (x : ℝ) : |((Int.fract x) ^ 6 - 3 * (Int.fract x) ^ 5 +
    5 / 2 * (Int.fract x) ^ 4 - 1 / 2 * (Int.fract x) ^ 2 + 1 / 42) / 360| ≤ 1 / 15120 := by
  have h0 := Int.fract_nonneg x
  have h1 := Int.fract_lt_one x
  set y := Int.fract x
  have e : y ^ 6 - 3 * y ^ 5 + 5 / 2 * y ^ 4 - 1 / 2 * y ^ 2 + 1 / 42 =
      1 / 42 - (y * (1 - y)) ^ 2 * (y * (1 - y) + 1 / 2) := by ring
  have hw : 0 ≤ y * (1 - y) := mul_nonneg h0 (by linarith)
  have hw' : y * (1 - y) ≤ 1 / 4 := by nlinarith [sq_nonneg (y - 1 / 2)]
  have hw2 : (y * (1 - y)) ^ 2 ≤ 1 / 16 := by nlinarith
  have hp : 0 ≤ (y * (1 - y)) ^ 2 * (y * (1 - y) + 1 / 2) := by positivity
  have hq : (y * (1 - y)) ^ 2 * (y * (1 - y) + 1 / 2) ≤ 3 / 64 := by
    have := mul_le_mul hw2 (by linarith : y * (1 - y) + 1 / 2 ≤ 3 / 4) (by linarith)
      (by norm_num)
    linarith
  rw [e, abs_le]; constructor <;> linarith

private lemma cpow_neg_line_aux {x : ℝ} (hx : 0 < x) (t : ℝ) :
    (x : ℂ) ^ (-(1 / 2 + (t : ℂ) * I)) = ((x ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) *
      ((Real.cos (t * Real.log x) : ℝ) - (Real.sin (t * Real.log x) : ℝ) * I) := by
  have hx0 : (x : ℂ) ≠ 0 := by exact_mod_cast hx.ne'
  rw [Complex.cpow_def_of_ne_zero hx0, ← Complex.ofReal_log hx.le, Real.rpow_def_of_pos hx]
  have e : (Real.log x : ℂ) * -(1 / 2 + (t : ℂ) * I) =
      ((Real.log x * -(1 / 2) : ℝ) : ℂ) + ((-(t * Real.log x) : ℝ) : ℂ) * I := by
    push_cast; ring
  rw [e, Complex.exp_add, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
    Real.cos_neg, Real.sin_neg, ← Complex.ofReal_exp]
  push_cast
  ring

private theorem zeta_em6_at_cutoff_aux {N : ℕ} (hN : 1 ≤ N) {s : ℂ} (hs : 0 < s.re) (h1 : s ≠ 1) :
    riemannZeta s = (∑ n ∈ Finset.range (N + 1), 1 / (n : ℂ) ^ s) +
      (N : ℂ) ^ (1 - s) / (s - 1) - (N : ℂ) ^ (-s) / 2 + s * (N : ℂ) ^ (-s - 1) / 12 -
      s * (s + 1) * (s + 2) / 720 * (N : ℂ) ^ (-s - 3) +
      s*(s+1)*(s+2)*(s+3)*(s+4)/30240 * (N:ℂ)^(-s-5) -
      s*(s+1)*(s+2)*(s+3)*(s+4)*(s+5)/2 * ∫ x in Ioi (N : ℝ),
        ((((Int.fract x)^6 - 3*(Int.fract x)^5 + 5/2*(Int.fract x)^4 -
          1/2*(Int.fract x)^2 + 1/42)/360 : ℝ) : ℂ) * (x : ℂ)^(-s-6) := by
  have hfive :
    (∫ x in Ioi (N : ℝ), ((((Int.fract x) ^ 4 - 2 * (Int.fract x) ^ 3 +
          (Int.fract x) ^ 2 - 1 / 30) / 12 : ℝ) : ℂ) * (x : ℂ) ^ (-s - 4)) =
        (s + 4) * ∫ x in Ioi (N : ℝ), ((((Int.fract x) ^ 5 - 5 / 2 * (Int.fract x) ^ 4 +
          5 / 3 * (Int.fract x) ^ 3 - 1 / 6 * Int.fract x) / 60 : ℝ) : ℂ) * (x : ℂ) ^ (-s - 5) := by
    have hc : Continuous fun x : ℝ => ((Int.fract x) ^ 5 - 5 / 2 * (Int.fract x) ^ 4 +
        5 / 3 * (Int.fract x) ^ 3 - 1 / 6 * Int.fract x) / 60 := by
      have := ContinuousOn.comp_fract''
        (f := fun y : ℝ => (y ^ 5 - 5 / 2 * y ^ 4 + 5 / 3 * y ^ 3 - 1 / 6 * y) / 60)
        (by fun_prop) (by norm_num)
      exact this
    have hd : ∀ x : ℝ, HasDerivWithinAt (fun x : ℝ => ((Int.fract x) ^ 5 -
        5 / 2 * (Int.fract x) ^ 4 + 5 / 3 * (Int.fract x) ^ 3 - 1 / 6 * Int.fract x) / 60)
        (((Int.fract x) ^ 4 - 2 * (Int.fract x) ^ 3 + (Int.fract x) ^ 2 - 1 / 30) / 12)
        (Ioi x) x := by
      intro x
      have hf := hasDerivWithinAt_fract x
      have := (((((hf.pow 5).sub ((hf.pow 4).const_mul (5 / 2))).add
        ((hf.pow 3).const_mul (5 / 3))).sub (hf.const_mul (1 / 6)))).div_const 60
      convert this using 1
      simp
      ring
    have h := ibp_genN_aux hN hc hd (by fun_prop) (by fun_prop) abs_B5_le_aux Feed1122ZetaEM4.abs_B4_le
      (P0 := 0) (by intro n; simp) (a := -s - 4) (by simp; linarith)
    have e : (-s - 4 - 1) = -s - 5 := by ring
    rw [e] at h
    push_cast at h ⊢
    linear_combination h
  have hsix :
    (∫ x in Ioi (N : ℝ), ((((Int.fract x) ^ 5 - 5 / 2 * (Int.fract x) ^ 4 +
          5 / 3 * (Int.fract x) ^ 3 - 1 / 6 * Int.fract x) / 60 : ℝ) : ℂ) * (x : ℂ) ^ (-s - 5)) =
        -(N:ℂ)^(-s-5) / 15120 + (s + 5) * ∫ x in Ioi (N : ℝ), ((((Int.fract x) ^ 6 -
          3 * (Int.fract x) ^ 5 + 5 / 2 * (Int.fract x) ^ 4 - 1 / 2 * (Int.fract x) ^ 2 +
          1 / 42) / 360 : ℝ) : ℂ) * (x : ℂ) ^ (-s - 6) := by
    have hc : Continuous fun x : ℝ => ((Int.fract x) ^ 6 - 3 * (Int.fract x) ^ 5 +
        5 / 2 * (Int.fract x) ^ 4 - 1 / 2 * (Int.fract x) ^ 2 + 1 / 42) / 360 := by
      have := ContinuousOn.comp_fract''
        (f := fun y : ℝ => (y ^ 6 - 3 * y ^ 5 + 5 / 2 * y ^ 4 - 1 / 2 * y ^ 2 + 1 / 42) / 360)
        (by fun_prop) (by norm_num)
      exact this
    have hd : ∀ x : ℝ, HasDerivWithinAt (fun x : ℝ => ((Int.fract x) ^ 6 -
        3 * (Int.fract x) ^ 5 + 5 / 2 * (Int.fract x) ^ 4 - 1 / 2 * (Int.fract x) ^ 2 +
        1 / 42) / 360)
        (((Int.fract x) ^ 5 - 5 / 2 * (Int.fract x) ^ 4 + 5 / 3 * (Int.fract x) ^ 3 -
          1 / 6 * Int.fract x) / 60) (Ioi x) x := by
      intro x
      have hf := hasDerivWithinAt_fract x
      have := ((((((hf.pow 6).sub ((hf.pow 5).const_mul 3)).add
        ((hf.pow 4).const_mul (5 / 2))).sub ((hf.pow 2).const_mul (1 / 2))).add_const
        (1 / 42 : ℝ))).div_const 360
      convert this using 1
      simp
      ring
    have h := ibp_genN_aux hN hc hd (by fun_prop) (by fun_prop) abs_B6_le_aux abs_B5_le_aux
      (P0 := 1 / 15120) (by intro n; simp; norm_num) (a := -s - 5) (by simp; linarith)
    have e : (-s - 5 - 1) = -s - 6 := by ring
    rw [e] at h
    push_cast at h ⊢
    linear_combination h
  rw [riemannZeta_eq_EM4N_aux hN hs h1, hfive, hsix]
  ring

private theorem zeta_phase_taylor_nine_aux {d : ℝ} (hd : |d| ≤ 1) :
    |362880*Real.cos d - (362880 - 181440*d^2 + 15120*d^4 - 504*d^6 + 9*d^8)| ≤ 0.11 ∧
    |362880*Real.sin d - (362880*d - 60480*d^3 + 3024*d^5 - 72*d^7 + d^9)| ≤ 0.11 := by
  let z := (d:ℂ)*I
  have hz : ‖z‖ ≤ 1 := by simpa [z] using hd
  have h := Complex.exp_bound hz (by decide : 0 < 10)
  have hbound : ‖Complex.exp z - ∑ m ∈ Finset.range 10, z^m / m.factorial‖ ≤ 11/36288000 := by
    have hpow := pow_le_one₀ (norm_nonneg z) hz (n := 10)
    norm_num only [Nat.factorial] at h
    convert h.trans (mul_le_mul_of_nonneg_right hpow (by positivity)) using 1 <;> norm_num
  have hr := (Complex.abs_re_le_norm _).trans hbound
  have hi := (Complex.abs_im_le_norm _).trans hbound
  have hcos : (Complex.exp z - ∑ m ∈ Finset.range 10, z^m / m.factorial).re =
      (362880*Real.cos d - (362880 - 181440*d^2 + 15120*d^4 - 504*d^6 + 9*d^8))/362880 := by
    dsimp only [z]
    rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    norm_num [Finset.sum_range_succ, Nat.factorial, pow_succ, div_re, mul_re, mul_im, add_re, sub_re]
    simp only [← Complex.ofReal_cos, ← Complex.ofReal_sin, Complex.ofReal_re, Complex.ofReal_im]
    ring
  have hsin : (Complex.exp z - ∑ m ∈ Finset.range 10, z^m / m.factorial).im =
      (362880*Real.sin d - (362880*d - 60480*d^3 + 3024*d^5 - 72*d^7 + d^9))/362880 := by
    dsimp only [z]
    rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    norm_num [Finset.sum_range_succ, Nat.factorial, pow_succ, div_im, mul_re, mul_im, add_im, sub_im]
    simp only [← Complex.ofReal_cos, ← Complex.ofReal_sin, Complex.ofReal_re, Complex.ofReal_im]
    ring
  rw [hcos,abs_div,abs_of_pos (by norm_num : (0:ℝ) < 362880)] at hr
  rw [hsin,abs_div,abs_of_pos (by norm_num : (0:ℝ) < 362880)] at hi
  exact ⟨by linarith only [hr], by linarith only [hi]⟩

set_option maxHeartbeats 1200000 in
private theorem zeta_ten_short_interval_nonzero_aux {t : ℝ} (ht : 14 ≤ t)
    (hu : t ≤ 14.134) : riemannZeta (1/2+(t:ℂ)*I) ≠ 0 := by
  let zetaTenBoundary : ℂ → ℂ := fun s =>
    10/(s-1) + 1/2 + s/120 - s*(s+1)*(s+2)/720000 +
      s*(s+1)*(s+2)*(s+3)*(s+4)/3024000000
  let zetaTenTerm : ℂ → ℕ → ℂ := fun s n =>
    (n:ℂ)^(-s) * (if n = 10 then zetaTenBoundary s else 1)
  have zeta_anchor_prime_boxes :
      let s : ℂ := 1/2 + (14.134:ℂ)*I
      let p : Fin 4 → ℕ := ![2, 3, 5, 7]
      let R : Fin 4 → ℝ := ![-0.65870003, -0.56800410, -0.32518777, -0.27112366]
      let S : Fin 4 → ℝ := ![0.25712694, -0.10346341, 0.30700637, -0.26334218]
      let L : Fin 4 → ℝ := ![0.69314718, 1.09861229, 1.60943791, 1.94591015]
      ∀ j, |(((p j : ℕ):ℂ)^(-s)).re - R j| ≤ 0.000004 ∧
        |(((p j : ℕ):ℂ)^(-s)).im - S j| ≤ 0.000004 ∧
        |Real.log (p j) - L j| ≤ 0.00000001 := by
    let s : ℂ := 1/2 + (14.134:ℂ)*I
    have h7 : |Real.log 7 - 1.94591015| ≤ 0.00000001 := by
      have h := Real.abs_log_sub_add_sum_range_le (x := 1/8) (by norm_num) 10
      norm_num [Finset.sum_range_succ] at h
      have he : Real.log 7 = Real.log (7/8) + 3*Real.log 2 := by
        rw [show (7:ℝ) = 7/8*2^3 by norm_num, Real.log_mul (by norm_num) (by norm_num), Real.log_pow]
        norm_num
      rw [abs_le] at *
      rw [he]
      constructor <;> linarith [Real.log_two_gt_d9, Real.log_two_lt_d9]
    have hpi : Real.pi ∈ Icc 3.14159265358 3.14159265360 :=
      ⟨by linarith [Real.pi_gt_d20], by linarith [Real.pi_lt_d20]⟩
    let P := fun z : ℝ => 362880 - 181440*z^2 + 15120*z^4 - 504*z^6 + 9*z^8
    let Q := fun z : ℝ => 362880*z - 60480*z^3 + 3024*z^5 - 72*z^7 + z^9
    have evaluate (n k : ℕ) (hn : 0 < n) (hk : (-1:ℝ)^k = -1)
        (l r v dl dh al ah : ℝ) (hlog : |Real.log n-l| ≤ 0.00000001)
        (hangle : ∀ z b : ℝ, |z-l| ≤ 0.00000001 → b ∈ Icc 3.14159265358 3.14159265360 →
          14.134*z-k*b ∈ Icc dl dh)
        (hd : -1 ≤ dl ∧ dh ≤ 1) (ha : 0 ≤ al ∧ 0 ≤ ah ∧ al^2*n ≤ 1 ∧ 1 ≤ ah^2*n)
        (hnum : ∀ d a e f : ℝ, d ∈ Icc dl dh → a ∈ Icc al ah → |e| ≤ 0.11 → |f| ≤ 0.11 →
          |-a*(P d + e) - 362880*r| ≤ 362880*0.000004 ∧
          |a*(Q d + f) - 362880*v| ≤ 362880*0.000004) :
        |((n:ℂ)^(-s)).re-r| ≤ 0.000004 ∧ |((n:ℂ)^(-s)).im-v| ≤ 0.000004 ∧
          |Real.log n-l| ≤ 0.00000001 := by
      let a := (n:ℝ)^(-(1/2:ℝ))
      let d := 14.134*Real.log n-k*Real.pi
      have hn' : (0:ℝ) < n := by exact_mod_cast hn
      have hapos : 0 ≤ a := by dsimp [a]; positivity
      have hasq : a^2*n = 1 := by
        dsimp [a]
        rw [Real.rpow_neg hn'.le, ← Real.sqrt_eq_rpow]
        field_simp
        nlinarith [Real.sq_sqrt hn'.le]
      have hA : a ∈ Icc al ah := by
        rcases ha with ⟨ha,hb,ha',hb'⟩
        exact ⟨(sq_le_sq₀ ha hapos).mp ((mul_le_mul_iff_left₀ hn').mp (ha'.trans hasq.ge)),
          (sq_le_sq₀ hapos hb).mp ((mul_le_mul_iff_left₀ hn').mp (hasq.le.trans hb'))⟩
      have hD : d ∈ Icc dl dh := hangle _ _ hlog hpi
      obtain ⟨hco,hsi⟩ := zeta_phase_taylor_nine_aux
        (d := d) (abs_le.mpr ⟨hd.1.trans hD.1, hD.2.trans hd.2⟩)
      obtain ⟨hr,hi⟩ := hnum d a _ _ hD hA hco hsi
      change _ ≤ _ at hr hi
      have hcs : Real.cos d = -Real.cos (14.134*Real.log n) := by
        dsimp [d]; rw [Real.cos_sub_nat_mul_pi, hk, neg_one_mul]
      have hss : Real.sin d = -Real.sin (14.134*Real.log n) := by
        dsimp [d]; rw [Real.sin_sub_nat_mul_pi, hk, neg_one_mul]
      have hv := cpow_neg_line_aux (x := n) hn' 14.134
      rw [Complex.ofReal_natCast] at hv
      change (n:ℂ)^(-s) = _ at hv
      rw [hv]
      simp only [sub_re, sub_im, mul_re, mul_im, ofReal_re, ofReal_im, I_re, I_im, neg_zero,
        mul_zero, zero_mul, mul_one, sub_zero, zero_sub, add_zero, zero_add, mul_neg]
      dsimp only [P,Q] at hr hi
      rw [hcs] at hr
      rw [hss] at hi
      change |a*_ -r| ≤ _ ∧ |-(a*_) -v| ≤ _ ∧ _
      rw [abs_le] at hr hi
      refine ⟨abs_le.mpr ⟨?_,?_⟩,abs_le.mpr ⟨?_,?_⟩,hlog⟩ <;> linarith only [hr.1,hr.2,hi.1,hi.2]
    dsimp only
    intro i
    fin_cases i
    · refine evaluate 2 3 (by decide) (by norm_num) (0.69314718) (-0.65870003) (0.25712694) (0.37216404) (0.37216454) (0.70710673) (0.70710683) ?_ ?_ ?_ ?_ ?_
      · rw [abs_le]; constructor <;> linarith [Real.log_two_gt_d9, Real.log_two_lt_d9]
      · intro z b hz hb
        rw [abs_le] at hz
        have hz' : z ∈ Icc (0.69314718-0.00000001) (0.69314718+0.00000001) := ⟨by linarith [hz.1],by linarith [hz.2]⟩
        norm_num only [Nat.cast_ofNat]
        constructor <;> linarith only [hz.1,hz.2,hb.1,hb.2]
      · norm_num
      · norm_num
      · intro d a e f hd ha he hf
        rw [abs_le] at he hf
        have he' : e ∈ Icc (-0.11) 0.11 := he
        have hf' : f ∈ Icc (-0.11) 0.11 := hf
        dsimp only [P,Q]
        dyadic_interval +kernel [prec := 30]
    · refine evaluate 3 5 (by decide) (by norm_num) (1.09861229) (-0.56800410) (-0.10346341) (-0.18017743) (-0.18017693) (0.57735022) (0.57735032) ?_ ?_ ?_ ?_ ?_
      · rw [abs_le]; constructor <;> linarith [Real.log_three_gt_d9, Real.log_three_lt_d9]
      · intro z b hz hb
        rw [abs_le] at hz
        have hz' : z ∈ Icc (1.09861229-0.00000001) (1.09861229+0.00000001) := ⟨by linarith [hz.1],by linarith [hz.2]⟩
        norm_num only [Nat.cast_ofNat]
        constructor <;> linarith only [hz.1,hz.2,hb.1,hb.2]
      · norm_num
      · norm_num
      · intro d a e f hd ha he hf
        rw [abs_le] at he hf
        have he' : e ∈ Icc (-0.11) 0.11 := he
        have hf' : f ∈ Icc (-0.11) 0.11 := hf
        dsimp only [P,Q]
        dyadic_interval +kernel [prec := 30]
    · refine evaluate 5 7 (by decide) (by norm_num) (1.60943791) (-0.32518777) (0.30700637) (0.75664663) (0.75664713) (0.44721355) (0.44721365) ?_ ?_ ?_ ?_ ?_
      · rw [abs_le]; constructor <;> linarith [Real.log_five_gt_d9, Real.log_five_lt_d9]
      · intro z b hz hb
        rw [abs_le] at hz
        have hz' : z ∈ Icc (1.60943791-0.00000001) (1.60943791+0.00000001) := ⟨by linarith [hz.1],by linarith [hz.2]⟩
        norm_num only [Nat.cast_ofNat]
        constructor <;> linarith only [hz.1,hz.2,hb.1,hb.2]
      · norm_num
      · norm_num
      · intro d a e f hd ha he hf
        rw [abs_le] at he hf
        have he' : e ∈ Icc (-0.11) 0.11 := he
        have hf' : f ∈ Icc (-0.11) 0.11 := hf
        dsimp only [P,Q]
        dyadic_interval +kernel [prec := 30]
    · refine evaluate 7 9 (by decide) (by norm_num) (1.94591015) (-0.27112366) (-0.26334218) (-0.77084009) (-0.77083959) (0.37796442) (0.37796452) ?_ ?_ ?_ ?_ ?_
      · exact h7
      · intro z b hz hb
        rw [abs_le] at hz
        have hz' : z ∈ Icc (1.94591015-0.00000001) (1.94591015+0.00000001) := ⟨by linarith [hz.1],by linarith [hz.2]⟩
        norm_num only [Nat.cast_ofNat]
        constructor <;> linarith only [hz.1,hz.2,hb.1,hb.2]
      · norm_num
      · norm_num
      · intro d a e f hd ha he hf
        rw [abs_le] at he hf
        have he' : e ∈ Icc (-0.11) 0.11 := he
        have hf' : f ∈ Icc (-0.11) 0.11 := hf
        dsimp only [P,Q]
        dyadic_interval +kernel [prec := 30]
  have zeta_ten_anchor_estimates :
      let a : ℂ := 1/2+(14.134:ℂ)*I
      (‖∑ n ∈ Finset.Icc 1 10, zetaTenTerm a n‖ ≤ 0.00085) ∧
      (∑ n ∈ Finset.Icc 1 10, (zetaTenTerm a n).im) ≤ -0.00035 ∧
      (∑ n ∈ Finset.Icc 1 10, (zetaTenTerm a n).re * Real.log n) ≤ -0.75 ∧
      (∑ n ∈ Finset.Icc 1 10, -(zetaTenTerm a n).im * (Real.log n)^2 / 2) ≤ 0.3 := by
    let a : ℂ := 1/2+(14.134:ℂ)*I
    let z := fun n : ℕ => (n:ℂ)^(-a)
    have hmul (m n : ℕ) : z (m*n) = z m * z n := by
      dsimp only [z]
      rw [Nat.cast_mul, Complex.natCast_mul_natCast_cpow]
    have hlog (m n : ℕ) (hm : m ≠ 0) (hn : n ≠ 0) :
        Real.log ((m*n:ℕ):ℝ) = Real.log (m:ℝ) + Real.log (n:ℝ) := by
      rw [Nat.cast_mul,Real.log_mul (by exact_mod_cast hm) (by exact_mod_cast hn)]
    have hb : (zetaTenBoundary a).re ∈ Icc 0.48057224 0.48057226 ∧
        (zetaTenBoundary a).im ∈ Icc (-0.58490412) (-0.58490409) := by
      norm_num [a,zetaTenBoundary,div_re,div_im,sub_re,sub_im,mul_re,mul_im,add_re,add_im,
        Complex.normSq_apply,Set.mem_Icc]
    obtain ⟨hbR,hbI⟩ := hb
    have b2 := zeta_anchor_prime_boxes 0
    change |(z 2).re-(-0.65870003)| ≤ 0.000004 ∧ |(z 2).im-(0.25712694)| ≤ 0.000004 ∧ |Real.log 2-(0.69314718)| ≤ 0.00000001 at b2
    obtain ⟨br,bi,bl⟩ := b2
    rw [abs_le] at br bi bl
    have hR2 : (z 2).re ∈ Icc (-0.65870404) (-0.65869602) := ⟨by linarith only [br.1],by linarith only [br.2]⟩
    have hI2 : (z 2).im ∈ Icc (0.25712293) (0.25713095) := ⟨by linarith only [bi.1],by linarith only [bi.2]⟩
    have hL2 : Real.log 2 ∈ Icc (0.69314716) (0.69314720) := ⟨by linarith only [bl.1],by linarith only [bl.2]⟩
    have b3 := zeta_anchor_prime_boxes 1
    change |(z 3).re-(-0.56800410)| ≤ 0.000004 ∧ |(z 3).im-(-0.10346341)| ≤ 0.000004 ∧ |Real.log 3-(1.09861229)| ≤ 0.00000001 at b3
    obtain ⟨br,bi,bl⟩ := b3
    rw [abs_le] at br bi bl
    have hR3 : (z 3).re ∈ Icc (-0.56800811) (-0.56800009) := ⟨by linarith only [br.1],by linarith only [br.2]⟩
    have hI3 : (z 3).im ∈ Icc (-0.10346742) (-0.10345940) := ⟨by linarith only [bi.1],by linarith only [bi.2]⟩
    have hL3 : Real.log 3 ∈ Icc (1.09861227) (1.09861231) := ⟨by linarith only [bl.1],by linarith only [bl.2]⟩
    have b5 := zeta_anchor_prime_boxes 2
    change |(z 5).re-(-0.32518777)| ≤ 0.000004 ∧ |(z 5).im-(0.30700637)| ≤ 0.000004 ∧ |Real.log 5-(1.60943791)| ≤ 0.00000001 at b5
    obtain ⟨br,bi,bl⟩ := b5
    rw [abs_le] at br bi bl
    have hR5 : (z 5).re ∈ Icc (-0.32519178) (-0.32518376) := ⟨by linarith only [br.1],by linarith only [br.2]⟩
    have hI5 : (z 5).im ∈ Icc (0.30700236) (0.30701038) := ⟨by linarith only [bi.1],by linarith only [bi.2]⟩
    have hL5 : Real.log 5 ∈ Icc (1.60943789) (1.60943793) := ⟨by linarith only [bl.1],by linarith only [bl.2]⟩
    have b7 := zeta_anchor_prime_boxes 3
    change |(z 7).re-(-0.27112366)| ≤ 0.000004 ∧ |(z 7).im-(-0.26334218)| ≤ 0.000004 ∧ |Real.log 7-(1.94591015)| ≤ 0.00000001 at b7
    obtain ⟨br,bi,bl⟩ := b7
    rw [abs_le] at br bi bl
    have hR7 : (z 7).re ∈ Icc (-0.27112767) (-0.27111965) := ⟨by linarith only [br.1],by linarith only [br.2]⟩
    have hI7 : (z 7).im ∈ Icc (-0.26334619) (-0.26333817) := ⟨by linarith only [bi.1],by linarith only [bi.2]⟩
    have hL7 : Real.log 7 ∈ Icc (1.94591013) (1.94591017) := ⟨by linarith only [bl.1],by linarith only [bl.2]⟩
    have h4 := hmul 2 2
    norm_num only [Nat.reduceMul] at h4
    have g4 := hlog 2 2 (by decide) (by decide)
    norm_num only [Nat.reduceMul,Nat.cast_ofNat] at g4
    have hR4 : (z 4).re ∈ Icc (0.36776347) (0.36777947) := by
      rw [h4,mul_re]
      dyadic_interval +kernel [prec := 32]
    have hI4 : (z 4).im ∈ Icc (-0.33874705) (-0.33873105) := by
      rw [h4,mul_im]
      dyadic_interval +kernel [prec := 32]
    have hL4 : Real.log 4 ∈ Icc (1.38629426) (1.38629446) := by
      rw [g4]
      constructor <;> linarith only [hL2.1,hL2.2,hL2.1,hL2.2]
    have h6 := hmul 2 3
    norm_num only [Nat.reduceMul] at h6
    have g6 := hlog 2 3 (by decide) (by decide)
    norm_num only [Nat.reduceMul,Nat.cast_ofNat] at g6
    have hR6 : (z 6).re ∈ Icc (0.40073955) (0.40075555) := by
      rw [h6,mul_re]
      dyadic_interval +kernel [prec := 32]
    have hI6 : (z 6).im ∈ Icc (-0.07790580) (-0.07788980) := by
      rw [h6,mul_im]
      dyadic_interval +kernel [prec := 32]
    have hL6 : Real.log 6 ∈ Icc (1.79175937) (1.79175957) := by
      rw [g6]
      constructor <;> linarith only [hL2.1,hL2.2,hL3.1,hL3.2]
    have h8 := hmul 2 4
    norm_num only [Nat.reduceMul] at h8
    have g8 := hlog 2 4 (by decide) (by decide)
    norm_num only [Nat.reduceMul,Nat.cast_ofNat] at g8
    have hR8 : (z 8).re ∈ Icc (-0.15516914) (-0.15513514) := by
      rw [h8,mul_re]
      dyadic_interval +kernel [prec := 32]
    have hI8 : (z 8).im ∈ Icc (0.31767438) (0.31770838) := by
      rw [h8,mul_im]
      dyadic_interval +kernel [prec := 32]
    have hL8 : Real.log 8 ∈ Icc (2.07944134) (2.07944174) := by
      rw [g8]
      constructor <;> linarith only [hL2.1,hL2.2,hL4.1,hL4.2]
    have h9 := hmul 3 3
    norm_num only [Nat.reduceMul] at h9
    have g9 := hlog 3 3 (by decide) (by decide)
    norm_num only [Nat.reduceMul,Nat.cast_ofNat] at g9
    have hR9 : (z 9).re ∈ Icc (0.31191698) (0.31193098) := by
      rw [h9,mul_re]
      dyadic_interval +kernel [prec := 32]
    have hI9 : (z 9).im ∈ Icc (0.11752829) (0.11754229) := by
      rw [h9,mul_im]
      dyadic_interval +kernel [prec := 32]
    have hL9 : Real.log 9 ∈ Icc (2.19722448) (2.19722468) := by
      rw [g9]
      constructor <;> linarith only [hL3.1,hL3.2,hL3.1,hL3.2]
    have h10 := hmul 2 5
    norm_num only [Nat.reduceMul] at h10
    have g10 := hlog 2 5 (by decide) (by decide)
    norm_num only [Nat.reduceMul,Nat.cast_ofNat] at g10
    have hR10 : (z 10).re ∈ Icc (0.13525359) (0.13526959) := by
      rw [h10,mul_re]
      dyadic_interval +kernel [prec := 32]
    have hI10 : (z 10).im ∈ Icc (-0.28584764) (-0.28583164) := by
      rw [h10,mul_im]
      dyadic_interval +kernel [prec := 32]
    have hL10 : Real.log 10 ∈ Icc (2.30258499) (2.30258519) := by
      rw [g10]
      constructor <;> linarith only [hL2.1,hL2.2,hL5.1,hL5.2]
    have hCR : (z 10 * zetaTenBoundary a).re ∈ Icc (-0.10220182) (-0.10216982) := by
      rw [mul_re]
      dyadic_interval +kernel [prec := 32]
    have hCI : (z 10 * zetaTenBoundary a).im ∈ Icc (-0.21649766) (-0.21646566) := by
      rw [mul_im]
      dyadic_interval +kernel [prec := 32]
    have s2 : (z 2).re * Real.log 2 ≤ -0.4563761 := by
      dyadic_interval +kernel [prec := 32]
    have c2 : -(z 2).im * (Real.log 2)^2 / 2 ≤ -0.0614687 := by
      apply (div_le_iff₀ (by norm_num : (0:ℝ)<2)).mpr
      dyadic_interval +kernel [prec := 32]
    have s3 : (z 3).re * Real.log 3 ≤ -0.6238163 := by
      dyadic_interval +kernel [prec := 32]
    have c3 : -(z 3).im * (Real.log 3)^2 / 2 ≤ 0.0627375 := by
      apply (div_le_iff₀ (by norm_num : (0:ℝ)<2)).mpr
      dyadic_interval +kernel [prec := 32]
    have s4 : (z 4).re * Real.log 4 ≤ 0.5100395 := by
      dyadic_interval +kernel [prec := 32]
    have c4 : -(z 4).im * (Real.log 4)^2 / 2 ≤ 0.3257964 := by
      apply (div_le_iff₀ (by norm_num : (0:ℝ)<2)).mpr
      dyadic_interval +kernel [prec := 32]
    have s5 : (z 5).re * Real.log 5 ≤ -0.5231695 := by
      dyadic_interval +kernel [prec := 32]
    have c5 : -(z 5).im * (Real.log 5)^2 / 2 ≤ -0.3973178 := by
      apply (div_le_iff₀ (by norm_num : (0:ℝ)<2)).mpr
      dyadic_interval +kernel [prec := 32]
    have s6 : (z 6).re * Real.log 6 ≤ 0.7182432 := by
      dyadic_interval +kernel [prec := 32]
    have c6 : -(z 6).im * (Real.log 6)^2 / 2 ≤ 0.1253416 := by
      apply (div_le_iff₀ (by norm_num : (0:ℝ)<2)).mpr
      dyadic_interval +kernel [prec := 32]
    have s7 : (z 7).re * Real.log 7 ≤ -0.5273823 := by
      dyadic_interval +kernel [prec := 32]
    have c7 : -(z 7).im * (Real.log 7)^2 / 2 ≤ 0.4988813 := by
      apply (div_le_iff₀ (by norm_num : (0:ℝ)<2)).mpr
      dyadic_interval +kernel [prec := 32]
    have s8 : (z 8).re * Real.log 8 ≤ -0.3224298 := by
      dyadic_interval +kernel [prec := 32]
    have c8 : -(z 8).im * (Real.log 8)^2 / 2 ≤ -0.6865610 := by
      apply (div_le_iff₀ (by norm_num : (0:ℝ)<2)).mpr
      dyadic_interval +kernel [prec := 32]
    have s9 : (z 9).re * Real.log 9 ≤ 0.6855670 := by
      dyadic_interval +kernel [prec := 32]
    have c9 : -(z 9).im * (Real.log 9)^2 / 2 ≤ -0.2834182 := by
      apply (div_le_iff₀ (by norm_num : (0:ℝ)<2)).mpr
      dyadic_interval +kernel [prec := 32]
    have s10 : (z 10 * zetaTenBoundary a).re * Real.log 10 ≤ -0.2350915 := by
      dyadic_interval +kernel [prec := 32]
    have c10 : -(z 10 * zetaTenBoundary a).im * (Real.log 10)^2 / 2 ≤ 0.5741819 := by
      apply (div_le_iff₀ (by norm_num : (0:ℝ)<2)).mpr
      dyadic_interval +kernel [prec := 32]
    have h0 : Finset.Icc (1:ℕ) 0 = ∅ := by decide
    constructor
    · change ‖∑ n ∈ Finset.Icc 1 10, zetaTenTerm a n‖ ≤ _
      refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
      simp only [re_sum, im_sum]
      norm_num only [Finset.sum_Icc_succ_top, Nat.reduceAdd, Nat.reduceLeDiff, h0, Finset.sum_empty,
        zetaTenTerm, Nat.reduceEqDiff, ↓reduceIte, mul_one, Nat.cast_one, Complex.one_cpow,
        Nat.cast_ofNat, one_im, one_re, zero_add]
      change |1+(z 2).re+(z 3).re+(z 4).re+(z 5).re+(z 6).re+(z 7).re+(z 8).re+(z 9).re+(z 10*zetaTenBoundary a).re|+
        |(z 2).im+(z 3).im+(z 4).im+(z 5).im+(z 6).im+(z 7).im+(z 8).im+(z 9).im+(z 10*zetaTenBoundary a).im| ≤ 17/20000
      rw [abs_of_nonneg (by linarith only [hR2.1,hR3.1,hR4.1,hR5.1,hR6.1,hR7.1,hR8.1,hR9.1,hCR.1]),abs_of_nonpos (by linarith only [hI2.2,hI3.2,hI4.2,hI5.2,hI6.2,hI7.2,hI8.2,hI9.2,hCI.2])]
      linarith only [hR2.2,hR3.2,hR4.2,hR5.2,hR6.2,hR7.2,hR8.2,hR9.2,hCR.2,hI2.1,hI3.1,hI4.1,hI5.1,hI6.1,hI7.1,hI8.1,hI9.1,hCI.1]
    change (∑ n ∈ Finset.Icc 1 10, (zetaTenTerm a n).im) ≤ -0.00035 ∧
      (∑ n ∈ Finset.Icc 1 10, (zetaTenTerm a n).re * Real.log n) ≤ -0.75 ∧
      (∑ n ∈ Finset.Icc 1 10, -(zetaTenTerm a n).im * (Real.log n)^2 / 2) ≤ 0.3
    norm_num only [Finset.sum_Icc_succ_top, Nat.reduceAdd, Nat.reduceLeDiff, h0, Finset.sum_empty,
      zetaTenTerm,Nat.reduceEqDiff, ↓reduceIte, mul_one, Nat.cast_one, Complex.one_cpow,
      Nat.cast_ofNat, one_im, one_re, Real.log_one, mul_zero, zero_pow, zero_div, neg_zero,
      zero_add, zero_mul]
    change (z 2).im + (z 3).im + (z 4).im + (z 5).im + (z 6).im + (z 7).im + (z 8).im + (z 9).im + (z 10 * zetaTenBoundary a).im ≤ -(7/20000) ∧
      (z 2).re*Real.log 2 + (z 3).re*Real.log 3 + (z 4).re*Real.log 4 + (z 5).re*Real.log 5 + (z 6).re*Real.log 6 + (z 7).re*Real.log 7 + (z 8).re*Real.log 8 + (z 9).re*Real.log 9 + (z 10 * zetaTenBoundary a).re*Real.log 10 ≤ -(3/4) ∧
      -(z 2).im*(Real.log 2)^2/2 + -(z 3).im*(Real.log 3)^2/2 + -(z 4).im*(Real.log 4)^2/2 + -(z 5).im*(Real.log 5)^2/2 + -(z 6).im*(Real.log 6)^2/2 + -(z 7).im*(Real.log 7)^2/2 + -(z 8).im*(Real.log 8)^2/2 + -(z 9).im*(Real.log 9)^2/2 + -(z 10 * zetaTenBoundary a).im*(Real.log 10)^2/2 ≤ 3/10
    refine ⟨?_,?_,?_⟩
    · linarith only [hI2.2,hI3.2,hI4.2,hI5.2,hI6.2,hI7.2,hI8.2,hI9.2,hCI.2]
    · linarith only [s2,s3,s4,s5,s6,s7,s8,s9,s10]
    · linarith only [c2,c3,c4,c5,c6,c7,c8,c9,c10]
  have zeta_ten_anchor_coefficients :
      let a : ℂ := 1/2+(14.134:ℂ)*I
      (∑ n ∈ Finset.Icc 1 10, (zetaTenTerm a n).im) ≤ -0.00035 ∧
      (∑ n ∈ Finset.Icc 1 10, (zetaTenTerm a n).re * Real.log n) ≤ -0.75 ∧
      (∑ n ∈ Finset.Icc 1 10, -(zetaTenTerm a n).im * (Real.log n)^2 / 2) ≤ 0.3 := by
    exact zeta_ten_anchor_estimates.2
  have zeta_ten_boundary_variation {t : ℝ} (hl : 14 ≤ t) (hu : t ≤ 14.134) :
      ‖zetaTenBoundary (1/2+(t:ℂ)*I) - zetaTenBoundary (1/2+(14.134:ℂ)*I)‖ ≤
        0.065*(14.134-t) := by
    let s : ℂ := 1/2+(t:ℂ)*I
    let a : ℂ := 1/2+(14.134:ℂ)*I
    let y : ℝ := 14.134-t
    have hy : 0 ≤ y := sub_nonneg.mpr hu
    have hdiff : ‖s-a‖ = y := by
      have he : s-a = ((t-14.134:ℝ):ℂ)*I := by dsimp [s,a]; push_cast; ring
      rw [he,norm_mul,Complex.norm_I,Complex.norm_real,Real.norm_eq_abs,abs_of_nonpos (by linarith)]
      dsimp [y]
      ring
    have hsize (z : ℂ) (hr : z.re = 1/2) (hi : 14 ≤ z.im) (hi' : z.im ≤ 14.134)
        (k : ℕ) (hk : k ≤ 4) : ‖z+(k:ℂ)‖ ≤ 20 := by
      apply (sq_le_sq₀ (norm_nonneg _) (by norm_num : (0:ℝ) ≤ 20)).mp
      have hh : (k:ℝ) ≤ 4 := by exact_mod_cast hk
      rw [Complex.sq_norm,Complex.normSq_apply]
      simp only [add_re,add_im,natCast_re,natCast_im,add_zero,hr]
      nlinarith [mul_nonneg (sub_nonneg.mpr hh) (show 0 ≤ 5+(k:ℝ) by positivity),
        mul_nonneg (sub_nonneg.mpr hi') (show 0 ≤ 14.134+z.im by linarith)]
    have hs (k : ℕ) (hk : k ≤ 4) := hsize s (by norm_num [s]) (by simpa [s] using hl)
      (by simpa [s] using hu) k hk
    have ha (k : ℕ) (hk : k ≤ 4) := hsize a (by norm_num [a]) (by norm_num [a])
      (by norm_num [a]) k hk
    have hlo : 14 ≤ ‖s-1‖ := by
      apply le_trans _ (Complex.abs_im_le_norm _)
      simpa [s,abs_of_nonneg (by linarith : 0 ≤ t)] using hl
    have hlo' : 14 ≤ ‖a-1‖ := by
      apply le_trans _ (Complex.abs_im_le_norm _)
      norm_num [a]
    have hs1 : s-1 ≠ 0 := by intro h; rw [h,norm_zero] at hlo; linarith
    have ha1 : a-1 ≠ 0 := by intro h; rw [h,norm_zero] at hlo'; linarith
    have hinv : ‖10/(s-1)-10/(a-1)‖ ≤ 10/196*y := by
      rw [show (10:ℂ)/(s-1)-10/(a-1) = -10*(s-a)/((s-1)*(a-1)) by
        field_simp [hs1,ha1]; ring]
      simp only [norm_div,norm_mul,norm_neg,Complex.norm_ofNat,hdiff]
      apply (div_le_iff₀ (by positivity)).mpr
      calc 10*y = 10/196*y*(14*14) := by ring
           _ ≤ _ := by gcongr
    have hstep (P Q u v : ℂ) (A D : ℝ) (hp : ‖P-Q‖ ≤ D*y) (hq : ‖Q‖ ≤ A)
        (hu : ‖u‖ ≤ 20) (hv : ‖u-v‖ = y) :
        ‖P*u-Q*v‖ ≤ (20*D+A)*y := by
      rw [show P*u-Q*v = (P-Q)*u+Q*(u-v) by ring]
      refine (norm_add_le _ _).trans ?_
      simp only [norm_mul,hv]
      have hDy : 0 ≤ D*y := (norm_nonneg _).trans hp
      calc _ ≤ (D*y)*20+A*y := by gcongr
           _ = _ := by ring
    have ha1 : ‖a‖ ≤ 20 := by
      simpa using ha 0 (by decide)
    have h2 : ‖s*(s+1)-a*(a+1)‖ ≤ 40*y := by
      have h := hstep (s) (a) (s+1) (a+1) 20 1 (by simpa using hdiff.le) ha1
        (by simpa using hs 1 (by decide)) (by simpa only [add_sub_add_right_eq_sub] using hdiff)
      norm_num only [Nat.reduceAdd, Nat.reduceMul] at h
      convert h using 1 <;> norm_num
    have ha2 : ‖a*(a+1)‖ ≤ 400 := by
      rw [norm_mul]
      exact (mul_le_mul ha1 (by simpa using ha 1 (by decide)) (norm_nonneg _) (by norm_num)).trans (by norm_num)
    have h3 : ‖s*(s+1)*(s+2)-a*(a+1)*(a+2)‖ ≤ 1200*y := by
      have h := hstep (s*(s+1)) (a*(a+1)) (s+2) (a+2) 400 40 h2 ha2
        (by simpa using hs 2 (by decide)) (by simpa only [add_sub_add_right_eq_sub] using hdiff)
      norm_num only [Nat.reduceAdd, Nat.reduceMul] at h
      convert h using 1 <;> norm_num
    have ha3 : ‖a*(a+1)*(a+2)‖ ≤ 8000 := by
      rw [norm_mul]
      exact (mul_le_mul ha2 (by simpa using ha 2 (by decide)) (norm_nonneg _) (by norm_num)).trans (by norm_num)
    have h4 : ‖s*(s+1)*(s+2)*(s+3)-a*(a+1)*(a+2)*(a+3)‖ ≤ 32000*y := by
      have h := hstep (s*(s+1)*(s+2)) (a*(a+1)*(a+2)) (s+3) (a+3) 8000 1200 h3 ha3
        (by simpa using hs 3 (by decide)) (by simpa only [add_sub_add_right_eq_sub] using hdiff)
      norm_num only [Nat.reduceAdd, Nat.reduceMul] at h
      convert h using 1 <;> norm_num
    have ha4 : ‖a*(a+1)*(a+2)*(a+3)‖ ≤ 160000 := by
      rw [norm_mul]
      exact (mul_le_mul ha3 (by simpa using ha 3 (by decide)) (norm_nonneg _) (by norm_num)).trans (by norm_num)
    have h5 : ‖s*(s+1)*(s+2)*(s+3)*(s+4)-a*(a+1)*(a+2)*(a+3)*(a+4)‖ ≤ 800000*y := by
      have h := hstep (s*(s+1)*(s+2)*(s+3)) (a*(a+1)*(a+2)*(a+3)) (s+4) (a+4) 160000 32000 h4 ha4
        (by simpa using hs 4 (by decide)) (by simpa only [add_sub_add_right_eq_sub] using hdiff)
      norm_num only [Nat.reduceAdd, Nat.reduceMul] at h
      convert h using 1 <;> norm_num
    change ‖zetaTenBoundary s-zetaTenBoundary a‖ ≤ 0.065*y
    rw [show zetaTenBoundary s-zetaTenBoundary a = (10/(s-1)-10/(a-1)) + (s-a)/120 -
        (s*(s+1)*(s+2)-a*(a+1)*(a+2))/720000 +
        (s*(s+1)*(s+2)*(s+3)*(s+4)-a*(a+1)*(a+2)*(a+3)*(a+4))/3024000000 by
          dsimp [zetaTenBoundary]; ring]
    have hfour (A B C D : ℂ) : ‖A+B-C+D‖ ≤ ‖A‖+‖B‖+‖C‖+‖D‖ := by
      calc _ ≤ ‖A+B-C‖+‖D‖ := norm_add_le _ _
           _ ≤ (‖A+B‖+‖C‖)+‖D‖ := by gcongr; exact norm_sub_le _ _
           _ ≤ _ := by gcongr; exact norm_add_le _ _
    apply (hfour _ _ _ _).trans
    simp only [norm_div,Complex.norm_ofNat,hdiff]
    linarith only [hinv,h3,h5,hy]
  have zeta_rotating_term_im_le (A : ℂ) (hA : ‖A‖ ≤ 1) {l y : ℝ}
      (hl : 0 ≤ l) (hl' : l ≤ 2.31) (hy : 0 ≤ y) (hy' : y ≤ 0.134) :
      (A * Complex.exp (((l*y:ℝ):ℂ)*I)).im ≤
        A.im + (A.re*l)*y + (-A.im*l^2/2)*y^2 + 2.75*y^3 := by
    let z := ((l*y:ℝ):ℂ)*I
    have hz : ‖z‖ = l*y := by simp [z,abs_of_nonneg hl,abs_of_nonneg hy]
    have hsmall : ‖z‖ ≤ 1 := by
      rw [hz]
      exact (mul_le_mul hl' hy' hy (by norm_num)).trans (by norm_num)
    have he := Complex.exp_bound hsmall (by decide : 0 < 3)
    let p : ℂ := 1 + z + z^2/2
    have hp : (∑ k ∈ Finset.range 3, z^k/k.factorial) = p := by
      norm_num [Finset.sum_range_succ, Nat.factorial,p]
    rw [hp,hz] at he
    have hnorm : ‖A*(Complex.exp z-p)‖ ≤ 2.75*y^3 := by
      rw [norm_mul]
      calc _ ≤ 1 * ‖Complex.exp z-p‖ := by gcongr
           _ ≤ 1 * ((l*y)^3 * (2/9)) := by
                 gcongr
                 convert he using 1 <;> norm_num [Nat.factorial] <;> ring
           _ = (l^3*(2/9))*y^3 := by ring
           _ ≤ 2.75*y^3 := by
             gcongr
             calc _ ≤ (2.31:ℝ)^3*(2/9) := by gcongr
                  _ ≤ _ := by norm_num
    have hi := (le_abs_self _).trans ((Complex.abs_im_le_norm _).trans hnorm)
    rw [mul_sub,sub_im] at hi
    have him : (A*p).im = A.im + (A.re*l)*y + (-A.im*l^2/2)*y^2 := by
      dsimp only [p,z]
      simp [mul_im,mul_re,add_im,add_re,pow_two,div_im,div_re]
      ring
    rw [him] at hi
    linarith only [hi]
  have zeta_ten_term_em6_error (s : ℂ) (hr : s.re = 1/2) (hl : 14 ≤ s.im)
      (hu : s.im ≤ 14.134) :
      ‖riemannZeta s - ∑ n ∈ Finset.Icc 1 10, zetaTenTerm s n‖ ≤ 0.00025 := by
    have hne : s ≠ 1 := by intro he; simp [he] at hr
    have h := zeta_em6_at_cutoff_aux (N := 10) (by decide) (by linarith : 0 < s.re) hne
    let B := fun x : ℝ => ((Int.fract x)^6 - 3*(Int.fract x)^5 + 5/2*(Int.fract x)^4 -
      1/2*(Int.fract x)^2 + 1/42)/360
    let J := ∫ x in Ioi (10 : ℝ), (B x : ℂ) * (x:ℂ)^(-s-6)
    have hJ : ‖J‖ ≤ 1/15120 * (10:ℝ)^((-s-6).re+1) / (-(-s-6).re-1) :=
      norm_weight_int_le_N_aux (N := 10) (by decide) (by fun_prop)
        abs_B6_le_aux (by simp; linarith)
    have hp : (10:ℝ)^(-(11/2:ℝ)) ≤ 0.00000317 := by
      rw [show -(11/2:ℝ) = -(5+(1/2:ℝ)) by norm_num, Real.rpow_neg (by norm_num),
        Real.rpow_add (by norm_num), ← Real.sqrt_eq_rpow]
      norm_num
      have hroot : 3.16 ≤ Real.sqrt 10 :=
        (Real.le_sqrt (by norm_num) (by norm_num)).mpr (by norm_num)
      have he := (one_div_le_one_div_of_le (by norm_num : (0:ℝ) < 3.16) hroot)
      rw [one_div] at he
      linarith only [he]
    have hJ' : ‖J‖ ≤ 1/15120 * 0.00000317 / (11/2) := by
      norm_num [sub_re,hr] at hJ
      convert hJ.trans _ using 1
      gcongr
    have hdist (z : ℂ) (hx : 0 ≤ z.re) (hx' : z.re ≤ 5.5) (hi : z.im = s.im) :
        ‖z‖ ≤ 15.2 := by
      apply (sq_le_sq₀ (norm_nonneg _) (by norm_num : (0:ℝ) ≤ 15.2)).mp
      rw [Complex.sq_norm, Complex.normSq_apply, hi]
      nlinarith [mul_nonneg (sub_nonneg.mpr hx') (show 0 ≤ 5.5+z.re by linarith),
        mul_nonneg (sub_nonneg.mpr hu) (show 0 ≤ 14.134+s.im by linarith)]
    have hs : s ≠ 0 := by intro he; simp [he] at hr
    have hsum : (∑ n ∈ Finset.range (10+1), 1/(n:ℂ)^s) =
        (∑ n ∈ Finset.Icc 1 9, zetaTenTerm s n) + (10:ℂ)^(-s) := by
      norm_num [Finset.sum_range_succ, Finset.sum_Icc_succ_top, zetaTenTerm, Complex.cpow_neg, hs,
        Complex.zero_cpow, one_div]
    have hp1 : (10:ℂ)^(1-s) = 10*(10:ℂ)^(-s) := by
      rw [sub_eq_add_neg, Complex.cpow_add _ _ (by norm_num : (10:ℂ) ≠ 0), Complex.cpow_one]
    have hsub (k : ℕ) : (10:ℂ)^(-s-(k:ℂ)) = (10:ℂ)^(-s)/10^k := by
      rw [Complex.cpow_sub _ _ (by norm_num : (10:ℂ) ≠ 0), Complex.cpow_natCast]
    have eq : riemannZeta s - (∑ n ∈ Finset.Icc 1 10, zetaTenTerm s n) =
        -(s*(s+1)*(s+2)*(s+3)*(s+4)*(s+5)/2 * J) := by
      rw [Finset.sum_Icc_succ_top (show 1 ≤ 9+1 by decide)]
      norm_num only [Nat.reduceAdd] at *
      rw [h, hsum]
      norm_num only [Nat.cast_ofNat] at *
      rw [hp1]
      have h1 := hsub 1
      have h3 := hsub 3
      have h5 := hsub 5
      norm_num only [Nat.cast_ofNat, Nat.cast_one] at h1 h3 h5
      rw [h1,h3,h5]
      simp only [zetaTenTerm, ite_true, Nat.cast_ofNat, zetaTenBoundary]
      dsimp only [J,B]
      ring
    rw [eq,norm_neg]
    simp only [norm_mul,norm_div,Complex.norm_ofNat]
    calc _ ≤ (15.2:ℝ)*15.2*15.2*15.2*15.2*15.2/2 * (1/15120*0.00000317/(11/2)) := by
              gcongr <;> first | exact hJ' | apply hdist <;> norm_num [hr,add_re,add_im]
         _ ≤ _ := by norm_num
  let s : ℂ := 1/2+(t:ℂ)*I
  let a : ℂ := 1/2+(14.134:ℂ)*I
  let y := 14.134-t
  let L := fun n : ℕ => Real.log n
  let A := fun n : ℕ => zetaTenTerm a n
  let E := fun n : ℕ => Complex.exp (((L n*y:ℝ):ℂ)*I)
  let S := Finset.Icc 1 10
  have hy : 0 ≤ y := sub_nonneg.mpr hu
  have hy' : y ≤ 0.134 := by dsimp [y]; linarith
  have ha : ‖zetaTenBoundary a‖ ≤ 1 := by
    apply (sq_le_sq₀ (norm_nonneg _) zero_le_one).mp
    rw [Complex.sq_norm,Complex.normSq_apply]
    norm_num [a,zetaTenBoundary,div_re,div_im,sub_re,sub_im,mul_re,mul_im,add_re,add_im,
      Complex.normSq_apply]
  have hlog10 : Real.log 10 ≤ 2.31 := by
    rw [show (10:ℝ) = 2*5 by norm_num,Real.log_mul (by norm_num) (by norm_num)]
    linarith [Real.log_two_lt_d9,Real.log_five_lt_d9]
  have hpow (u : ℂ) (hr : u.re=1/2) (n : ℕ) (hn : 1 ≤ n) : ‖(n:ℂ)^(-u)‖ ≤ 1 := by
    rw [← Complex.ofReal_natCast,Complex.norm_cpow_eq_rpow_re_of_pos (by exact_mod_cast (show 0<n by omega))]
    apply Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast hn)
    simp [hr]
  have hA (n : ℕ) (hn : n ∈ S) : ‖A n‖ ≤ 1 := by
    obtain ⟨hn', _⟩ := Finset.mem_Icc.mp hn
    have hb := hpow a (by norm_num [a]) n hn'
    dsimp only [A,zetaTenTerm]
    split_ifs
    · rw [norm_mul]
      exact (mul_le_mul hb ha (norm_nonneg _) zero_le_one).trans (by norm_num)
    · simpa using hb
  have hrot (n : ℕ) (hn : 1 ≤ n) : (n:ℂ)^(-s) = (n:ℂ)^(-a)*E n := by
    have hn0 : (0:ℝ) < n := by exact_mod_cast (show 0<n by omega)
    have hnC : (n:ℂ) ≠ 0 := by exact_mod_cast (show n≠0 by omega)
    have he : -s = -a + (y:ℂ)*I := by dsimp [s,a,y]; push_cast; ring
    rw [he, Complex.cpow_add _ _ hnC]
    congr 1
    dsimp [E,L]
    rw [Complex.cpow_def_of_ne_zero hnC, ← Complex.ofReal_natCast n, ← Complex.ofReal_log hn0.le]
    push_cast
    congr 1
    ring
  have hterm (n : ℕ) (hn : n ∈ S) :
      (zetaTenTerm s n).im ≤ (A n * E n).im + (if n=10 then 0.065*y else 0) := by
    have hn' := (Finset.mem_Icc.mp hn).1
    by_cases he : n = 10
    · subst n
      simp only [ite_true]
      have hid : zetaTenTerm s 10 - A 10 * E 10 = (10:ℂ)^(-s) *
          (zetaTenBoundary s-zetaTenBoundary a) := by
        simp only [zetaTenTerm,A,ite_true,Nat.cast_ofNat]
        have h := hrot 10 (by decide)
        norm_num only [Nat.cast_ofNat] at h
        rw [h]
        ring
      have hb : ‖(10:ℂ)^(-s)‖ ≤ 1 := hpow s (by norm_num [s]) 10 (by decide)
      have hv := zeta_ten_boundary_variation ht hu
      change ‖zetaTenBoundary s-zetaTenBoundary a‖ ≤ 0.065*y at hv
      have hnrm : ‖zetaTenTerm s 10-A 10*E 10‖ ≤ 0.065*y := by
        rw [hid,norm_mul]
        simpa using mul_le_mul hb hv (norm_nonneg _) zero_le_one
      have hi := (le_abs_self _).trans ((Complex.abs_im_le_norm _).trans hnrm)
      rw [sub_im] at hi
      linarith only [hi]
    · simp only [he,ite_false,add_zero]
      dsimp only [A,zetaTenTerm]
      simp only [he,ite_false,mul_one,hrot n hn']
      rfl
  have hsum : (∑ n ∈ S, (zetaTenTerm s n).im) ≤
      ∑ n ∈ S, ((A n).im + (A n).re*L n*y + (-(A n).im*(L n)^2/2)*y^2 +
        2.75*y^3 + (if n=10 then 0.065*y else 0)) := by
    apply Finset.sum_le_sum
    intro n hn
    obtain ⟨hn1,hn2⟩ := Finset.mem_Icc.mp hn
    have hL0 : 0 ≤ L n := Real.log_nonneg (by exact_mod_cast hn1)
    have hL1 : L n ≤ 2.31 := (Real.log_le_log (by exact_mod_cast (show 0<n by omega))
      (by exact_mod_cast hn2)).trans hlog10
    exact (hterm n hn).trans (add_le_add_left
      (zeta_rotating_term_im_le (A n) (hA n hn) hL0 hL1 hy hy') _)
  have hcard : S.card = 10 := by decide
  have hmem : 10 ∈ S := by decide
  simp only [Finset.sum_add_distrib, ← Finset.sum_mul, Finset.sum_const, nsmul_eq_mul,
    hcard, Nat.cast_ofNat, Finset.sum_ite_eq',hmem,ite_true] at hsum
  obtain ⟨hc,hs,hq⟩ := zeta_ten_anchor_coefficients
  change (∑ n ∈ S, (A n).im) ≤ -0.00035 at hc
  change (∑ n ∈ S, (A n).re * L n) ≤ -0.75 at hs
  change (∑ n ∈ S, -(A n).im * (L n)^2 / 2) ≤ 0.3 at hq
  have him : (∑ n ∈ S, (zetaTenTerm s n).im) ≤ -0.00035 := by
    refine hsum.trans ?_
    calc _ ≤ -0.00035 + (-0.75)*y + 0.3*y^2 + (10*2.75)*y^3 + 0.065*y := by gcongr
         _ ≤ _ := by
           have hh : 0.3 + 27.5*y ≤ 4 := by linarith
           have hhy := mul_le_mul_of_nonneg_right hh hy
           have hcoef : -0.75 + (0.3 + 27.5*y)*y + 0.065 ≤ 0 := by linarith
           nlinarith only [mul_nonpos_of_nonpos_of_nonneg hcoef hy]
  have he := zeta_ten_term_em6_error s (by norm_num [s]) (by simpa [s] using ht) (by simpa [s] using hu)
  intro hz
  change riemannZeta s = 0 at hz
  rw [hz,zero_sub,norm_neg] at he
  have hh := (Complex.abs_im_le_norm _).trans he
  rw [Complex.im_sum,abs_le] at hh
  exact (by linarith only [hh.1,him] : False)

private theorem riemannZeta_critical_line_ne_zero_six_fourteen {t : ℝ} (ht0 : 6 < t)
    (ht : t ≤ 14) : riemannZeta (1 / 2 + t * I) ≠ 0 := by
  intro hz
  have hre : (1 / 2 + (t : ℂ) * I).re = 1 / 2 := by simp
  have him : (1 / 2 + (t : ℂ) * I).im = t := by simp
  have hgt := LeanLab.HelfgottMajor.Feed1122ZetaEM4.zeta_zero_free_four_fourteen
    (1 / 2 + (t : ℂ) * I) hz (by rw [hre]; norm_num) (by rw [hre]; norm_num)
    (by rw [him]; linarith)
  rw [him] at hgt
  linarith

/-- LEAF: Gram, Note sur les zéros de la fonction ζ(s) de Riemann, Acta Math. 27 1903, the first
zero on the critical line is at height `14.134725`, cited in Helfgott arXiv 1305.2897v4
Section 4.6 page 56 through Platt's verification [Pla11]. Class MEDIUM, a one variable interval
computation of the Hardy function on `[6, 14.134]`: for `6 < t < 14.134`,
`ζ(1/2 + it) ≠ 0`. -/
theorem riemannZeta_critical_line_ne_zero_six_first_zero {t : ℝ} (ht0 : 6 < t)
    (ht : t < 14.134) :
    riemannZeta (1 / 2 + t * I) ≠ 0 := by
  by_cases h14 : t ≤ 14
  · exact riemannZeta_critical_line_ne_zero_six_fourteen ht0 h14
  · exact zeta_ten_short_interval_nonzero_aux (by linarith) (by linarith)

/-- `ZeroCount1623.riemannZeta_critical_line_ne_zero_below_first_zero`, exactly its statement,
from the proved strip range `(0, 6]` and the line leaf on `(6, 14.134)`. -/
theorem riemannZeta_critical_line_ne_zero_below_first_zero_of_leaves {t : ℝ} (ht0 : 0 < t)
    (ht : t < 14.134) :
    riemannZeta (1 / 2 + t * I) ≠ 0 := by
  by_cases h6 : t ≤ 6
  · have hre : (1 / 2 + (t : ℂ) * I).re = 1 / 2 := by simp
    have him : (1 / 2 + (t : ℂ) * I).im = t := by simp
    exact riemannZeta_ne_zero_strip_zero_six _ (by rw [hre]; norm_num) (by rw [hre]; norm_num)
      (by rw [him]; exact ht0) (by rw [him]; exact h6)
  · exact riemannZeta_critical_line_ne_zero_six_first_zero (not_le.mp h6) ht

end LeanLab.HelfgottMajor.SplitGramLineBelowFirstZero

#print axioms LeanLab.HelfgottMajor.SplitGramLineBelowFirstZero.riemannZeta_ne_zero_strip_zero_six
#print axioms LeanLab.HelfgottMajor.SplitGramLineBelowFirstZero.riemannZeta_critical_line_ne_zero_below_first_zero_of_leaves
