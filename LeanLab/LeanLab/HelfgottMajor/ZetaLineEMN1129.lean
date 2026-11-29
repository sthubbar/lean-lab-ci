import LeanLab.HelfgottMajor.ZetaLineSevenHalf1129

/-!
# Euler Maclaurin for `ζ` started at `N`, two Bernoulli terms, and the line range `(33/4, 12]`

Burst fable-20261129 S3, step zetaline-p2. Source: Gram 1903 as cited in Helfgott arXiv
1305.2897v4 Section 4.6 page 56; the formula is Edwards 1974 Section 6.4 display (1), Titchmarsh
display 2.1.5 with lower limit `N` after three more integrations by parts.

* PROVED `ibp_genN`: the integration by parts of `Feed1122ZetaEM4.ibp_gen` on `(N, ∞)`.
* PROVED `riemannZeta_eq_EM4N`: for `N ≥ 1`, `Re s > 0`, `s ≠ 1`,
  `ζ(s) = ∑_{n ≤ N} n^{-s} + N^{1-s}/(s-1) - N^{-s}/2 + s N^{-s-1}/12 - s(s+1)(s+2) N^{-s-3}/720
  - s(s+1)(s+2)(s+3)/2 ∫_N^∞ (B₄({x})/12) x^{-s-4} dx`.
* PROVED `norm_weight_int_le_N`: the remainder integral bound on `(N, ∞)`.
* PROVED `riemannZeta_ne_zero_of_EM4N_main_gt`: the nonvanishing criterion.
* PROVED `cpow_neg_line`: `x^{-(1/2+it)} = x^{-1/2}(cos(t log x) - i sin(t log x))`.
* PROVED `zeta_line_EM4_three_trig_gt_33_4_ten`, `zeta_line_EM4_three_main_gt_33_4_ten`: the
  finite inequality at `N = 3` on `(33/4, 10]`, from `cos(t log 2) ≥ 0` there.
* PROVED twin `riemannZeta_critical_line_ne_zero_33_4_ten_proved`, exactly the statement of
  `ZetaLineSevenHalf1129.riemannZeta_critical_line_ne_zero_33_4_ten`.
* PROVED `zeta_line_EM4_three_trig_gt_ten_twelve`, `zeta_line_EM4_three_main_gt_ten_twelve`: the
  same on `(10, 12]`, from `cos(t log 2) ≥ -1/2` there.
* PROVED twin `riemannZeta_critical_line_ne_zero_ten_twelve_proved`, exactly the statement of
  `ZetaLineSevenHalf1129.riemannZeta_critical_line_ne_zero_ten_twelve`.

No open step in this file.

AI wrote this Lean code. Binary Goldbach is open.
-/

namespace LeanLab.HelfgottMajor.ZetaLineEMN1129
open Complex Set MeasureTheory Filter Topology
open LeanLab.HelfgottMajor.Feed1122ZetaEM4

/-- A bounded measurable real weight times `x^a`, `Re a < -1`, is integrable on `(N, ∞)`. -/
lemma integrableOn_weight_cpow_N {N : ℕ} (hN : 1 ≤ N) {g : ℝ → ℝ} (hg : Measurable g) {C : ℝ}
    (hC : ∀ x, |g x| ≤ C) {a : ℂ} (ha : a.re < -1) :
    IntegrableOn (fun x : ℝ => ((g x : ℝ) : ℂ) * (x : ℂ) ^ a) (Ioi (N : ℝ)) :=
  (integrableOn_weight_cpow hg hC ha).mono_set (Ioi_subset_Ioi (by exact_mod_cast hN))

/-- Integration by parts on `(N, ∞)` against a continuous weight `P` with right derivative `p`
and constant value `P0` at the integers, the step of Edwards 1974 Section 6.2 that raises the
order of the Euler Maclaurin formula; `Feed1122ZetaEM4.ibp_gen` with lower limit `N`. -/
lemma ibp_genN {N : ℕ} (hN : 1 ≤ N) {P p : ℝ → ℝ} (hPc : Continuous P)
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
  have i1 : IntegrableOn f1 (Ioi (N : ℝ)) := integrableOn_weight_cpow_N hN hpm hpb ha
  have i2 : IntegrableOn f2 (Ioi (N : ℝ)) :=
    integrableOn_weight_cpow_N hN hPm hPb (by simp; linarith)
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

/-- Euler Maclaurin summation for `ζ` started at `N ≥ 1` with two Bernoulli terms, Edwards 1974
Section 6.4 display (1) with `ν = 2`; Titchmarsh display 2.1.5 with lower limit `N`, as in the
ported `Zeta0EqZeta`, after three integrations by parts on `(N, ∞)`. The term `n = 0` of the
sum over `range (N + 1)` is `1 / 0^s = 0`. -/
theorem riemannZeta_eq_EM4N {N : ℕ} (hN : 1 ≤ N) {s : ℂ} (hs : 0 < s.re) (h1 : s ≠ 1) :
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
  have h2 := ibp_genN hN hc2 hd2 (by fun_prop) (measurable_const.sub hmf)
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
  have h3 := ibp_genN hN hc3 hd3 (by fun_prop) (((hmf.pow_const 2).sub hmf).add_const _)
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
  have h4 := ibp_genN hN hc4 hd4 (by fun_prop) (by fun_prop) abs_B4_le abs_B3_le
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

/-- A bounded real weight against `x^a` on `(N, ∞)`: `‖∫‖ ≤ C N^{Re a + 1} / (-Re a - 1)`; the
remainder estimate of Edwards 1974 Section 6.4, `Feed1122ZetaEM4.norm_weight_int_le` with lower
limit `N`. -/
lemma norm_weight_int_le_N {N : ℕ} (hN : 1 ≤ N) {g : ℝ → ℝ} (hg : Measurable g) {C : ℝ}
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
  · exact (integrableOn_weight_cpow_N hN hg hC ha).norm
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    rw [mem_Ioi] at hx
    have hx0 : 0 < x := lt_trans hN0 hx
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
      Complex.norm_cpow_eq_rpow_re_of_pos hx0]
    exact mul_le_mul_of_nonneg_right (hC x) (Real.rpow_nonneg hx0.le _)

/-- The nonvanishing criterion of the formula started at `N` with two Bernoulli terms, Edwards
1974 Section 6.4: if at `s`, `Re s > 0`, `s ≠ 1`, the main term of `riemannZeta_eq_EM4N` is
larger in norm than the remainder bound `|s||s+1||s+2||s+3| N^{-Re s - 3} / (720 (Re s + 3))`,
then `ζ(s) ≠ 0`. This is how Gram's computation certifies a zero free range. -/
theorem riemannZeta_ne_zero_of_EM4N_main_gt {N : ℕ} (hN : 1 ≤ N) (ρ : ℂ) (h0 : 0 < ρ.re)
    (hρ1 : ρ ≠ 1)
    (hlt : ‖ρ‖ * ‖ρ + 1‖ * ‖ρ + 2‖ * ‖ρ + 3‖ * (N : ℝ) ^ (-ρ.re - 3) / (720 * (ρ.re + 3)) <
      ‖(∑ n ∈ Finset.range (N + 1), 1 / (n : ℂ) ^ ρ) +
        (N : ℂ) ^ (1 - ρ) / (ρ - 1) - (N : ℂ) ^ (-ρ) / 2 + ρ * (N : ℂ) ^ (-ρ - 1) / 12 -
        ρ * (ρ + 1) * (ρ + 2) / 720 * (N : ℂ) ^ (-ρ - 3)‖) : riemannZeta ρ ≠ 0 := by
  intro hz
  have hEM := riemannZeta_eq_EM4N hN h0 hρ1
  set J := ∫ x in Ioi (N : ℝ),
    ((((Int.fract x) ^ 4 - 2 * (Int.fract x) ^ 3 + (Int.fract x) ^ 2 - 1 / 30) / 12 : ℝ) : ℂ) *
      (x : ℂ) ^ (-ρ - 4) with hJ
  have hmain : (∑ n ∈ Finset.range (N + 1), 1 / (n : ℂ) ^ ρ) +
        (N : ℂ) ^ (1 - ρ) / (ρ - 1) - (N : ℂ) ^ (-ρ) / 2 + ρ * (N : ℂ) ^ (-ρ - 1) / 12 -
        ρ * (ρ + 1) * (ρ + 2) / 720 * (N : ℂ) ^ (-ρ - 3) =
      ρ * (ρ + 1) * (ρ + 2) * (ρ + 3) / 2 * J := by
    rw [hz] at hEM; linear_combination -hEM
  have hJle : ‖J‖ ≤ 1 / 360 * (N : ℝ) ^ ((-ρ - 4).re + 1) / (-(-ρ - 4).re - 1) :=
    norm_weight_int_le_N hN (by fun_prop) abs_B4_le (by simp; linarith)
  have hre1 : (-ρ - 4).re + 1 = -ρ.re - 3 := by simp; ring
  have hre2 : (-(-ρ - 4).re - 1) = ρ.re + 3 := by simp; ring
  rw [hre1, hre2] at hJle
  rw [hmain, norm_mul, norm_div, norm_mul, norm_mul, norm_mul, Complex.norm_ofNat] at hlt
  have hpos : 0 ≤ ‖ρ‖ * ‖ρ + 1‖ * ‖ρ + 2‖ * ‖ρ + 3‖ / 2 := by positivity
  have := mul_le_mul_of_nonneg_left hJle hpos
  have hσ : 0 < ρ.re + 3 := by linarith
  have e : ‖ρ‖ * ‖ρ + 1‖ * ‖ρ + 2‖ * ‖ρ + 3‖ / 2 *
      (1 / 360 * (N : ℝ) ^ (-ρ.re - 3) / (ρ.re + 3)) =
      ‖ρ‖ * ‖ρ + 1‖ * ‖ρ + 2‖ * ‖ρ + 3‖ * (N : ℝ) ^ (-ρ.re - 3) / (720 * (ρ.re + 3)) := by
    field_simp
    ring
  linarith

/-- On the critical line `x^{-(1/2 + it)} = x^{-1/2} (cos(t log x) - i sin(t log x))` for real
`x > 0`; the polar form in which Gram 1903 evaluates the terms `n^{-s}`. -/
lemma cpow_neg_line {x : ℝ} (hx : 0 < x) (t : ℝ) :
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

/-- Gram, Note sur les zéros de la fonction ζ(s) de Riemann, Acta Math. 27 1903, cited in
Helfgott arXiv 1305.2897v4 Section 4.6 page 56 through Platt's verification [Pla11]: the finite
computation on the range `(33/4, 10]` of the critical line, in polar form. At `s = 1/2 + it`
the main term of the Euler Maclaurin formula started at `N = 3` with two Bernoulli terms is
`1 + 2^{-1/2} e^{-it log 2} + 3^{-1/2} e^{-it log 3} c(s)` with
`c(s) = 1/2 + 3/(s-1) + s/36 - s(s+1)(s+2)/19440`, and it beats the remainder bound
`|s||s+1||s+2||s+3| 3^{-7/2} / 2520`. Proof: on the range `t log 2` lies in
`[3π/2, 5π/2]`, so `cos(t log 2) ≥ 0` and the real part of the main term is at least
`1 - 3^{-1/2} |c(s)| ≥ 1 - (3/5)(6/5)`, while the bound is at most `1/10`. mpmath screen on
3501 points: main term at least 1.343, bound at most 0.0939. -/
theorem zeta_line_EM4_three_trig_gt_33_4_ten {t : ℝ} (ht0 : 33 / 4 < t) (ht : t ≤ 10) :
    ‖(1 / 2 + t * I : ℂ)‖ * ‖(1 / 2 + t * I : ℂ) + 1‖ * ‖(1 / 2 + t * I : ℂ) + 2‖ *
        ‖(1 / 2 + t * I : ℂ) + 3‖ * ((3 : ℕ) : ℝ) ^ (-(1 / 2 + t * I : ℂ).re - 3) /
        (720 * ((1 / 2 + t * I : ℂ).re + 3)) <
      ‖(1 : ℂ) + (((2 : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) *
          ((Real.cos (t * Real.log 2) : ℝ) - (Real.sin (t * Real.log 2) : ℝ) * I) +
        (((3 : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) *
          ((Real.cos (t * Real.log 3) : ℝ) - (Real.sin (t * Real.log 3) : ℝ) * I) *
          (1 / 2 + 3 / ((1 / 2 + t * I : ℂ) - 1) + (1 / 2 + t * I : ℂ) / 36 -
            (1 / 2 + t * I : ℂ) * ((1 / 2 + t * I : ℂ) + 1) * ((1 / 2 + t * I : ℂ) + 2) /
              19440)‖ := by
  set s : ℂ := 1 / 2 + (t : ℂ) * I with hs
  have hre : s.re = 1 / 2 := by simp [hs]
  have him : s.im = t := by simp [hs]
  have hsq : ∀ z : ℂ, ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
    intro z; rw [Complex.sq_norm, Complex.normSq_apply]; ring
  have hup : ∀ (z : ℂ) (B : ℝ), 0 ≤ B → z.re ^ 2 + z.im ^ 2 ≤ B ^ 2 → ‖z‖ ≤ B := by
    intro z B hB h
    by_contra hc
    rw [not_le] at hc
    nlinarith [norm_nonneg z, hsq z]
  have ht2 : t ^ 2 ≤ 100 := by nlinarith
  have ht2' : (33 / 4 : ℝ) ^ 2 ≤ t ^ 2 := by nlinarith
  -- the norms of the linear factors
  have h0 : ‖s‖ ≤ 1002 / 100 := hup _ _ (by norm_num) (by rw [hre, him]; nlinarith)
  have h1 : ‖s + 1‖ ≤ 1012 / 100 := hup _ _ (by norm_num) (by
    simp only [add_re, add_im, one_re, one_im, hre, him]; nlinarith)
  have h2 : ‖s + 2‖ ≤ 1031 / 100 := hup _ _ (by norm_num) (by
    simp only [add_re, add_im, re_ofNat, im_ofNat, hre, him]; nlinarith)
  have h3 : ‖s + 3‖ ≤ 106 / 10 := hup _ _ (by norm_num) (by
    simp only [add_re, add_im, re_ofNat, im_ofNat, hre, him]; nlinarith)
  have hm : (33 / 4 : ℝ) ≤ ‖s - 1‖ := by
    by_contra hc
    rw [not_le] at hc
    have := hsq (s - 1)
    simp only [sub_re, sub_im, one_re, one_im, hre, him] at this
    nlinarith [norm_nonneg (s - 1)]
  -- the constant 3^(-1/2)
  have h5 : (5 / 3 : ℝ) ≤ Real.sqrt 3 := by
    have := Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)
    nlinarith [Real.sqrt_nonneg 3]
  have ha3pos : 0 < (3 : ℝ) ^ (-(1 / 2 : ℝ)) := Real.rpow_pos_of_pos (by norm_num) _
  have ha3mul : (3 : ℝ) ^ (-(1 / 2 : ℝ)) * Real.sqrt 3 = 1 := by
    rw [Real.rpow_neg (by norm_num), ← Real.sqrt_eq_rpow]
    exact inv_mul_cancel₀ (by positivity)
  have ha3 : (3 : ℝ) ^ (-(1 / 2 : ℝ)) ≤ 3 / 5 := by
    nlinarith [mul_nonneg ha3pos.le (sub_nonneg.mpr h5)]
  have ha2 : 0 ≤ (2 : ℝ) ^ (-(1 / 2 : ℝ)) := Real.rpow_nonneg (by norm_num) _
  have h27 : (3 : ℝ) ^ (3 : ℝ) = 27 := by
    rw [show (3 : ℝ) ^ (3 : ℝ) = (3 : ℝ) ^ ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    norm_num
  have hpw : ((3 : ℕ) : ℝ) ^ (-s.re - 3) = (3 : ℝ) ^ (-(1 / 2 : ℝ)) / 27 := by
    rw [hre, Nat.cast_ofNat, Real.rpow_sub (by norm_num), h27]
  -- the cosine of t log 2 is nonnegative on the range
  have hl1 : (0.6931 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hl2 : Real.log 2 < (0.6932 : ℝ) := by linarith [Real.log_two_lt_d9]
  have hθlo : 33 / 4 * (0.6931 : ℝ) ≤ t * Real.log 2 :=
    mul_le_mul ht0.le hl1.le (by norm_num) (by linarith)
  have hθhi : t * Real.log 2 ≤ 10 * (0.6932 : ℝ) :=
    mul_le_mul ht hl2.le (by linarith) (by norm_num)
  have hcos : 0 ≤ Real.cos (t * Real.log 2) := by
    rw [← Real.cos_sub_two_pi]
    apply Real.cos_nonneg_of_mem_Icc
    have hπ1 := Real.pi_gt_three
    have hπ2 := Real.pi_lt_d2
    constructor <;> linarith
  -- the unit factor and the bracket
  set E3 : ℂ := (Real.cos (t * Real.log 3) : ℝ) - (Real.sin (t * Real.log 3) : ℝ) * I with hE3
  set E2 : ℂ := (Real.cos (t * Real.log 2) : ℝ) - (Real.sin (t * Real.log 2) : ℝ) * I with hE2
  have hE3n : ‖E3‖ ≤ 1 := hup _ _ (by norm_num) (by
    have e1 : E3.re = Real.cos (t * Real.log 3) := by
      simp only [hE3, Complex.sub_re, Complex.ofReal_re, Complex.mul_I_re, Complex.ofReal_im,
        neg_zero, sub_zero]
    have e2 : E3.im = -Real.sin (t * Real.log 3) := by
      simp only [hE3, Complex.sub_im, Complex.ofReal_im, Complex.mul_I_im, Complex.ofReal_re,
        zero_sub]
    rw [e1, e2]
    nlinarith [Real.sin_sq_add_cos_sq (t * Real.log 3)])
  have hE2re : E2.re = Real.cos (t * Real.log 2) := by
    simp only [hE2, Complex.sub_re, Complex.ofReal_re, Complex.mul_I_re, Complex.ofReal_im,
      neg_zero, sub_zero]
  set c : ℂ := 1 / 2 + 3 / (s - 1) + s / 36 - s * (s + 1) * (s + 2) / 19440 with hc
  have hcn : ‖c‖ ≤ 1 / 2 + 3 / ‖s - 1‖ + ‖s‖ / 36 + ‖s‖ * ‖s + 1‖ * ‖s + 2‖ / 19440 := by
    have a1 : ‖c‖ ≤ ‖(1 / 2 : ℂ) + 3 / (s - 1) + s / 36‖ + ‖s * (s + 1) * (s + 2) / 19440‖ :=
      norm_sub_le _ _
    have a2 : ‖(1 / 2 : ℂ) + 3 / (s - 1) + s / 36‖ ≤ ‖(1 / 2 : ℂ) + 3 / (s - 1)‖ + ‖s / 36‖ :=
      norm_add_le _ _
    have a3 : ‖(1 / 2 : ℂ) + 3 / (s - 1)‖ ≤ ‖(1 / 2 : ℂ)‖ + ‖3 / (s - 1)‖ := norm_add_le _ _
    have b1 : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by rw [norm_div, norm_one, Complex.norm_ofNat]
    have b2 : ‖3 / (s - 1)‖ = 3 / ‖s - 1‖ := by rw [norm_div, Complex.norm_ofNat]
    have b3 : ‖s / 36‖ = ‖s‖ / 36 := by rw [norm_div, Complex.norm_ofNat]
    have b4 : ‖s * (s + 1) * (s + 2) / 19440‖ = ‖s‖ * ‖s + 1‖ * ‖s + 2‖ / 19440 := by
      rw [norm_div, norm_mul, norm_mul, Complex.norm_ofNat]
    linarith
  have n0 := norm_nonneg s
  have n1 := norm_nonneg (s + 1)
  have n2 := norm_nonneg (s + 2)
  have n3 := norm_nonneg (s + 3)
  have p2 : ‖s‖ * ‖s + 1‖ ≤ 1002 / 100 * (1012 / 100) := mul_le_mul h0 h1 n1 (by norm_num)
  have p3 : ‖s‖ * ‖s + 1‖ * ‖s + 2‖ ≤ 1002 / 100 * (1012 / 100) * (1031 / 100) :=
    mul_le_mul p2 h2 n2 (by norm_num)
  have p4 : ‖s‖ * ‖s + 1‖ * ‖s + 2‖ * ‖s + 3‖ ≤
      1002 / 100 * (1012 / 100) * (1031 / 100) * (106 / 10) :=
    mul_le_mul p3 h3 n3 (by norm_num)
  have hdiv : 3 / ‖s - 1‖ ≤ 4 / 11 := by
    rw [div_le_iff₀ (by linarith)]
    linarith
  have hK : ‖c‖ ≤ 6 / 5 := by linarith
  -- the remainder side
  have hL : ‖s‖ * ‖s + 1‖ * ‖s + 2‖ * ‖s + 3‖ * ((3 : ℕ) : ℝ) ^ (-s.re - 3) /
      (720 * (s.re + 3)) ≤ 1 / 10 := by
    rw [hpw, hre, div_le_iff₀ (by norm_num)]
    have := mul_le_mul p4 (show (3 : ℝ) ^ (-(1 / 2 : ℝ)) / 27 ≤ 1 / 45 by linarith)
      (by positivity) (by norm_num)
    linarith
  -- the main side through the real part
  have hthird : -(3 / 5 * (6 / 5)) ≤
      ((((3 : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * E3 * c).re := by
    have hn : ‖(((3 : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * E3 * c‖ ≤ 3 / 5 * (6 / 5) := by
      rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg ha3pos.le]
      have q1 : (3 : ℝ) ^ (-(1 / 2 : ℝ)) * ‖E3‖ ≤ 3 / 5 * 1 :=
        mul_le_mul ha3 hE3n (norm_nonneg _) (by norm_num)
      have := mul_le_mul q1 hK (norm_nonneg _) (by norm_num)
      linarith
    have := Complex.abs_re_le_norm ((((3 : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * E3 * c)
    have := neg_abs_le ((((3 : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * E3 * c).re
    linarith
  have hMre : ((1 : ℂ) + (((2 : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * E2 +
      (((3 : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * E3 * c).re =
      1 + (2 : ℝ) ^ (-(1 / 2 : ℝ)) * Real.cos (t * Real.log 2) +
        ((((3 : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * E3 * c).re := by
    rw [Complex.add_re, Complex.add_re, Complex.one_re, Complex.re_ofReal_mul, hE2re]
  have hge := le_trans (le_abs_self _) (Complex.abs_re_le_norm ((1 : ℂ) +
      (((2 : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * E2 + (((3 : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * E3 * c))
  rw [hMre] at hge
  have := mul_nonneg ha2 hcos
  linarith

/-- Gram 1903 through Helfgott arXiv 1305.2897v4 Section 4.6 page 56: the finite inequality on
the range `(33/4, 10]` in the form the criterion `riemannZeta_ne_zero_of_EM4N_main_gt` takes at
`N = 3`, from the polar form above. The powers `3^{1-s}`, `3^{-s-1}`, `3^{-s-3}` are
`3 · 3^{-s}`, `3^{-s}/3`, `3^{-s}/27`. -/
theorem zeta_line_EM4_three_main_gt_33_4_ten {t : ℝ} (ht0 : 33 / 4 < t) (ht : t ≤ 10) :
    ‖(1 / 2 + t * I : ℂ)‖ * ‖(1 / 2 + t * I : ℂ) + 1‖ * ‖(1 / 2 + t * I : ℂ) + 2‖ *
        ‖(1 / 2 + t * I : ℂ) + 3‖ * ((3 : ℕ) : ℝ) ^ (-(1 / 2 + t * I : ℂ).re - 3) /
        (720 * ((1 / 2 + t * I : ℂ).re + 3)) <
      ‖(∑ n ∈ Finset.range (3 + 1), 1 / (n : ℂ) ^ (1 / 2 + t * I : ℂ)) +
        ((3 : ℕ) : ℂ) ^ (1 - (1 / 2 + t * I : ℂ)) / ((1 / 2 + t * I : ℂ) - 1) -
        ((3 : ℕ) : ℂ) ^ (-(1 / 2 + t * I : ℂ)) / 2 +
        (1 / 2 + t * I : ℂ) * ((3 : ℕ) : ℂ) ^ (-(1 / 2 + t * I : ℂ) - 1) / 12 -
        (1 / 2 + t * I : ℂ) * ((1 / 2 + t * I : ℂ) + 1) * ((1 / 2 + t * I : ℂ) + 2) / 720 *
          ((3 : ℕ) : ℂ) ^ (-(1 / 2 + t * I : ℂ) - 3)‖ := by
  have hs0 : (1 / 2 + (t : ℂ) * I) ≠ 0 := by
    intro h; have := congrArg Complex.re h; simp at this
  have h3 : (3 : ℂ) ≠ 0 := by norm_num
  have e0 : ((3 : ℕ) : ℂ) = 3 := by norm_num
  have e1 : (3 : ℂ) ^ (1 - (1 / 2 + (t : ℂ) * I)) = 3 * (3 : ℂ) ^ (-(1 / 2 + (t : ℂ) * I)) := by
    rw [show (1 - (1 / 2 + (t : ℂ) * I)) = 1 + -(1 / 2 + (t : ℂ) * I) by ring,
      Complex.cpow_add _ _ h3, Complex.cpow_one]
  have e2 : (3 : ℂ) ^ (-(1 / 2 + (t : ℂ) * I) - 1) = (3 : ℂ) ^ (-(1 / 2 + (t : ℂ) * I)) / 3 := by
    rw [Complex.cpow_sub _ _ h3, Complex.cpow_one]
  have e3 : (3 : ℂ) ^ (-(1 / 2 + (t : ℂ) * I) - 3) =
      (3 : ℂ) ^ (-(1 / 2 + (t : ℂ) * I)) / 27 := by
    rw [Complex.cpow_sub _ _ h3, Complex.cpow_ofNat]
    norm_num
  have hsum : (∑ n ∈ Finset.range (3 + 1), 1 / (n : ℂ) ^ (1 / 2 + (t : ℂ) * I)) =
      1 + (2 : ℂ) ^ (-(1 / 2 + (t : ℂ) * I)) + (3 : ℂ) ^ (-(1 / 2 + (t : ℂ) * I)) := by
    have hz : (0 : ℂ) ^ (2⁻¹ + (t : ℂ) * I) = 0 :=
      Complex.zero_cpow (by rw [← one_div]; exact hs0)
    rw [Complex.cpow_neg, Complex.cpow_neg]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.cast_zero, Nat.cast_one,
      Nat.cast_ofNat, hz, Complex.one_cpow, one_div, zero_add, inv_zero, inv_one]
  have p2 := cpow_neg_line (x := 2) (by norm_num) t
  have p3 := cpow_neg_line (x := 3) (by norm_num) t
  rw [Complex.ofReal_ofNat] at p2 p3
  have key := zeta_line_EM4_three_trig_gt_33_4_ten ht0 ht
  rw [hsum, e0, e1, e2, e3, p2, p3]
  convert key using 2
  ring

/-- `ZetaLineSevenHalf1129.riemannZeta_critical_line_ne_zero_33_4_ten`, exactly its statement:
Gram 1903 through Helfgott arXiv 1305.2897v4 Section 4.6 page 56, the range `(33/4, 10]` of the
critical line, from the proved formula started at `N = 3` and the finite inequality above. No open step. -/
theorem riemannZeta_critical_line_ne_zero_33_4_ten_proved {t : ℝ} (ht0 : 33 / 4 < t)
    (ht : t ≤ 10) :
    riemannZeta (1 / 2 + t * I) ≠ 0 := by
  have hre : (1 / 2 + (t : ℂ) * I).re = 1 / 2 := by simp
  have h1 : (1 / 2 + (t : ℂ) * I) ≠ 1 := by
    intro h; have := congrArg Complex.re h; rw [hre] at this; norm_num at this
  exact riemannZeta_ne_zero_of_EM4N_main_gt (N := 3) (by norm_num) _ (by rw [hre]; norm_num) h1
    (zeta_line_EM4_three_main_gt_33_4_ten ht0 ht)

example : type_of% @riemannZeta_critical_line_ne_zero_33_4_ten_proved =
    type_of% @ZetaLineSevenHalf1129.riemannZeta_critical_line_ne_zero_33_4_ten := rfl

set_option maxHeartbeats 1000000 in
/-- Gram 1903 through Helfgott arXiv 1305.2897v4 Section 4.6 page 56: the finite computation on
the range `(10, 12]` of the critical line, in polar form, for the Euler Maclaurin formula
started at `N = 3` with two Bernoulli terms. Proof: `t log 2 - 2π` lies in `[0, 2π/3]`, so
`cos(t log 2) ≥ -1/2` and `Re(1 + 2^{-1/2} e^{-it log 2}) ≥ 1 - 2^{-3/2} ≥ 0.6464`; with
`3/(s-1) + s/36 = (431/4 - t²)/(36(s-1))` the bracket has `|c(s)| ≤ 0.693`, so the third term
is at most `0.4006`; the remainder bound is at most `0.19`. mpmath screen on 4001 points: main
term at least 1.233, bound at most 0.189. -/
theorem zeta_line_EM4_three_trig_gt_ten_twelve {t : ℝ} (ht0 : 10 < t) (ht : t ≤ 12) :
    ‖(1 / 2 + t * I : ℂ)‖ * ‖(1 / 2 + t * I : ℂ) + 1‖ * ‖(1 / 2 + t * I : ℂ) + 2‖ *
        ‖(1 / 2 + t * I : ℂ) + 3‖ * ((3 : ℕ) : ℝ) ^ (-(1 / 2 + t * I : ℂ).re - 3) /
        (720 * ((1 / 2 + t * I : ℂ).re + 3)) <
      ‖(1 : ℂ) + (((2 : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) *
          ((Real.cos (t * Real.log 2) : ℝ) - (Real.sin (t * Real.log 2) : ℝ) * I) +
        (((3 : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) *
          ((Real.cos (t * Real.log 3) : ℝ) - (Real.sin (t * Real.log 3) : ℝ) * I) *
          (1 / 2 + 3 / ((1 / 2 + t * I : ℂ) - 1) + (1 / 2 + t * I : ℂ) / 36 -
            (1 / 2 + t * I : ℂ) * ((1 / 2 + t * I : ℂ) + 1) * ((1 / 2 + t * I : ℂ) + 2) /
              19440)‖ := by
  set s : ℂ := 1 / 2 + (t : ℂ) * I with hs
  have hre : s.re = 1 / 2 := by simp [hs]
  have him : s.im = t := by simp [hs]
  have hsq : ∀ z : ℂ, ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
    intro z; rw [Complex.sq_norm, Complex.normSq_apply]; ring
  have hup : ∀ (z : ℂ) (B : ℝ), 0 ≤ B → z.re ^ 2 + z.im ^ 2 ≤ B ^ 2 → ‖z‖ ≤ B := by
    intro z B hB h
    by_contra hc
    rw [not_le] at hc
    nlinarith [norm_nonneg z, hsq z]
  have ht2 : t ^ 2 ≤ 144 := by nlinarith
  have ht2' : (100 : ℝ) ≤ t ^ 2 := by nlinarith
  -- the norms of the linear factors
  have h0 : ‖s‖ ≤ 1202 / 100 := hup _ _ (by norm_num) (by rw [hre, him]; nlinarith)
  have h1 : ‖s + 1‖ ≤ 121 / 10 := hup _ _ (by norm_num) (by
    simp only [add_re, add_im, one_re, one_im, hre, him]; nlinarith)
  have h2 : ‖s + 2‖ ≤ 1226 / 100 := hup _ _ (by norm_num) (by
    simp only [add_re, add_im, re_ofNat, im_ofNat, hre, him]; nlinarith)
  have h3 : ‖s + 3‖ ≤ 125 / 10 := hup _ _ (by norm_num) (by
    simp only [add_re, add_im, re_ofNat, im_ofNat, hre, him]; nlinarith)
  have hm : (10 : ℝ) ≤ ‖s - 1‖ := by
    by_contra hc
    rw [not_le] at hc
    have := hsq (s - 1)
    simp only [sub_re, sub_im, one_re, one_im, hre, him] at this
    nlinarith [norm_nonneg (s - 1)]
  -- the constant 3^(-1/2)
  have h5 : (500 / 289 : ℝ) ≤ Real.sqrt 3 := by
    have := Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)
    nlinarith [Real.sqrt_nonneg 3]
  have ha3pos : 0 < (3 : ℝ) ^ (-(1 / 2 : ℝ)) := Real.rpow_pos_of_pos (by norm_num) _
  have ha3mul : (3 : ℝ) ^ (-(1 / 2 : ℝ)) * Real.sqrt 3 = 1 := by
    rw [Real.rpow_neg (by norm_num), ← Real.sqrt_eq_rpow]
    exact inv_mul_cancel₀ (by positivity)
  have ha3 : (3 : ℝ) ^ (-(1 / 2 : ℝ)) ≤ 289 / 500 := by
    nlinarith [mul_nonneg ha3pos.le (sub_nonneg.mpr h5)]
  have ha2 : 0 ≤ (2 : ℝ) ^ (-(1 / 2 : ℝ)) := Real.rpow_nonneg (by norm_num) _
  have h6 : (625 / 442 : ℝ) ≤ Real.sqrt 2 := by
    have := Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
    nlinarith [Real.sqrt_nonneg 2]
  have ha2mul : (2 : ℝ) ^ (-(1 / 2 : ℝ)) * Real.sqrt 2 = 1 := by
    rw [Real.rpow_neg (by norm_num), ← Real.sqrt_eq_rpow]
    exact inv_mul_cancel₀ (by positivity)
  have ha2le : (2 : ℝ) ^ (-(1 / 2 : ℝ)) ≤ 442 / 625 := by
    nlinarith [mul_nonneg ha2 (sub_nonneg.mpr h6)]
  have h27 : (3 : ℝ) ^ (3 : ℝ) = 27 := by
    rw [show (3 : ℝ) ^ (3 : ℝ) = (3 : ℝ) ^ ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    norm_num
  have hpw : ((3 : ℕ) : ℝ) ^ (-s.re - 3) = (3 : ℝ) ^ (-(1 / 2 : ℝ)) / 27 := by
    rw [hre, Nat.cast_ofNat, Real.rpow_sub (by norm_num), h27]
  -- the cosine of t log 2 is nonnegative on the range
  have hl1 : (0.6931 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hl2 : Real.log 2 < (0.6932 : ℝ) := by linarith [Real.log_two_lt_d9]
  have hθlo : 10 * (0.6931 : ℝ) ≤ t * Real.log 2 :=
    mul_le_mul ht0.le hl1.le (by norm_num) (by linarith)
  have hθhi : t * Real.log 2 ≤ 12 * (0.6932 : ℝ) :=
    mul_le_mul ht hl2.le (by linarith) (by norm_num)
  have hcos : -(1 / 2) ≤ Real.cos (t * Real.log 2) := by
    have hπ1 := Real.pi_gt_d2
    have hπ2 := Real.pi_lt_d2
    have hval : Real.cos (Real.pi - Real.pi / 3) = -(1 / 2) := by
      rw [Real.cos_pi_sub, Real.cos_pi_div_three]
    rw [← Real.cos_sub_two_pi, ← hval]
    exact Real.cos_le_cos_of_nonneg_of_le_pi (by linarith) (by linarith) (by linarith)
  -- the unit factor and the bracket
  set E3 : ℂ := (Real.cos (t * Real.log 3) : ℝ) - (Real.sin (t * Real.log 3) : ℝ) * I with hE3
  set E2 : ℂ := (Real.cos (t * Real.log 2) : ℝ) - (Real.sin (t * Real.log 2) : ℝ) * I with hE2
  have hE3n : ‖E3‖ ≤ 1 := hup _ _ (by norm_num) (by
    have e1 : E3.re = Real.cos (t * Real.log 3) := by
      simp only [hE3, Complex.sub_re, Complex.ofReal_re, Complex.mul_I_re, Complex.ofReal_im,
        neg_zero, sub_zero]
    have e2 : E3.im = -Real.sin (t * Real.log 3) := by
      simp only [hE3, Complex.sub_im, Complex.ofReal_im, Complex.mul_I_im, Complex.ofReal_re,
        zero_sub]
    rw [e1, e2]
    nlinarith [Real.sin_sq_add_cos_sq (t * Real.log 3)])
  have hE2re : E2.re = Real.cos (t * Real.log 2) := by
    simp only [hE2, Complex.sub_re, Complex.ofReal_re, Complex.mul_I_re, Complex.ofReal_im,
      neg_zero, sub_zero]
  set c : ℂ := 1 / 2 + 3 / (s - 1) + s / 36 - s * (s + 1) * (s + 2) / 19440 with hc
  have hcn : ‖c‖ ≤ 1 / 2 + 29 / 288 + ‖s‖ * ‖s + 1‖ * ‖s + 2‖ / 19440 := by
    have a1 : ‖c‖ ≤ ‖(1 / 2 : ℂ) + 3 / (s - 1) + s / 36‖ + ‖s * (s + 1) * (s + 2) / 19440‖ :=
      norm_sub_le _ _
    have a2 : ‖(1 / 2 : ℂ) + 3 / (s - 1) + s / 36‖ ≤ ‖(1 / 2 : ℂ)‖ + ‖3 / (s - 1) + s / 36‖ := by
      rw [add_assoc]
      exact norm_add_le _ _
    have b1 : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by rw [norm_div, norm_one, Complex.norm_ofNat]
    have hne : s - 1 ≠ 0 := norm_pos_iff.mp (by linarith)
    have hI : 3 / (s - 1) + s / 36 = ((431 / 4 - t ^ 2 : ℝ) : ℂ) / (36 * (s - 1)) := by
      rw [eq_div_iff (mul_ne_zero (by norm_num) hne)]
      have e : (3 / (s - 1) + s / 36) * (36 * (s - 1)) = 108 + s * (s - 1) := by
        field_simp
        ring
      rw [e, hs]
      push_cast
      linear_combination ((t : ℂ)) ^ 2 * Complex.I_sq
    have habs : |431 / 4 - t ^ 2| ≤ 145 / 4 := by
      rw [abs_le]; constructor <;> linarith
    have b2 : ‖3 / (s - 1) + s / 36‖ ≤ 29 / 288 := by
      rw [hI, norm_div, Complex.norm_real, Real.norm_eq_abs, norm_mul, Complex.norm_ofNat,
        div_le_iff₀ (by positivity)]
      linarith
    have b4 : ‖s * (s + 1) * (s + 2) / 19440‖ = ‖s‖ * ‖s + 1‖ * ‖s + 2‖ / 19440 := by
      rw [norm_div, norm_mul, norm_mul, Complex.norm_ofNat]
    linarith
  have n0 := norm_nonneg s
  have n1 := norm_nonneg (s + 1)
  have n2 := norm_nonneg (s + 2)
  have n3 := norm_nonneg (s + 3)
  have p2 : ‖s‖ * ‖s + 1‖ ≤ 1202 / 100 * (121 / 10) := mul_le_mul h0 h1 n1 (by norm_num)
  have p3 : ‖s‖ * ‖s + 1‖ * ‖s + 2‖ ≤ 1202 / 100 * (121 / 10) * (1226 / 100) :=
    mul_le_mul p2 h2 n2 (by norm_num)
  have p4 : ‖s‖ * ‖s + 1‖ * ‖s + 2‖ * ‖s + 3‖ ≤
      1202 / 100 * (121 / 10) * (1226 / 100) * (125 / 10) :=
    mul_le_mul p3 h3 n3 (by norm_num)
  have hK : ‖c‖ ≤ 693 / 1000 := by linarith
  -- the remainder side
  have hL : ‖s‖ * ‖s + 1‖ * ‖s + 2‖ * ‖s + 3‖ * ((3 : ℕ) : ℝ) ^ (-s.re - 3) /
      (720 * (s.re + 3)) ≤ 19 / 100 := by
    rw [hpw, hre, div_le_iff₀ (by norm_num)]
    have := mul_le_mul p4 (show (3 : ℝ) ^ (-(1 / 2 : ℝ)) / 27 ≤ 289 / 500 / 27 by linarith)
      (by positivity) (by norm_num)
    linarith
  -- the main side through the real part
  have hthird : -(289 / 500 * (693 / 1000)) ≤
      ((((3 : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * E3 * c).re := by
    have hn : ‖(((3 : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * E3 * c‖ ≤ 289 / 500 * (693 / 1000) := by
      rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg ha3pos.le]
      have q1 : (3 : ℝ) ^ (-(1 / 2 : ℝ)) * ‖E3‖ ≤ 289 / 500 * 1 :=
        mul_le_mul ha3 hE3n (norm_nonneg _) (by norm_num)
      have := mul_le_mul q1 hK (norm_nonneg _) (by norm_num)
      linarith
    have := Complex.abs_re_le_norm ((((3 : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * E3 * c)
    have := neg_abs_le ((((3 : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * E3 * c).re
    linarith
  have hMre : ((1 : ℂ) + (((2 : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * E2 +
      (((3 : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * E3 * c).re =
      1 + (2 : ℝ) ^ (-(1 / 2 : ℝ)) * Real.cos (t * Real.log 2) +
        ((((3 : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * E3 * c).re := by
    rw [Complex.add_re, Complex.add_re, Complex.one_re, Complex.re_ofReal_mul, hE2re]
  have hge := le_trans (le_abs_self _) (Complex.abs_re_le_norm ((1 : ℂ) +
      (((2 : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * E2 + (((3 : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * E3 * c))
  rw [hMre] at hge
  have := mul_nonneg ha2 (show 0 ≤ Real.cos (t * Real.log 2) + 1 / 2 by linarith)
  nlinarith

/-- Gram 1903 through Helfgott arXiv 1305.2897v4 Section 4.6 page 56: the finite inequality on
the range `(10, 12]` in the form the criterion `riemannZeta_ne_zero_of_EM4N_main_gt` takes at
`N = 3`, from the polar form above. The powers `3^{1-s}`, `3^{-s-1}`, `3^{-s-3}` are
`3 · 3^{-s}`, `3^{-s}/3`, `3^{-s}/27`. -/
theorem zeta_line_EM4_three_main_gt_ten_twelve {t : ℝ} (ht0 : 10 < t) (ht : t ≤ 12) :
    ‖(1 / 2 + t * I : ℂ)‖ * ‖(1 / 2 + t * I : ℂ) + 1‖ * ‖(1 / 2 + t * I : ℂ) + 2‖ *
        ‖(1 / 2 + t * I : ℂ) + 3‖ * ((3 : ℕ) : ℝ) ^ (-(1 / 2 + t * I : ℂ).re - 3) /
        (720 * ((1 / 2 + t * I : ℂ).re + 3)) <
      ‖(∑ n ∈ Finset.range (3 + 1), 1 / (n : ℂ) ^ (1 / 2 + t * I : ℂ)) +
        ((3 : ℕ) : ℂ) ^ (1 - (1 / 2 + t * I : ℂ)) / ((1 / 2 + t * I : ℂ) - 1) -
        ((3 : ℕ) : ℂ) ^ (-(1 / 2 + t * I : ℂ)) / 2 +
        (1 / 2 + t * I : ℂ) * ((3 : ℕ) : ℂ) ^ (-(1 / 2 + t * I : ℂ) - 1) / 12 -
        (1 / 2 + t * I : ℂ) * ((1 / 2 + t * I : ℂ) + 1) * ((1 / 2 + t * I : ℂ) + 2) / 720 *
          ((3 : ℕ) : ℂ) ^ (-(1 / 2 + t * I : ℂ) - 3)‖ := by
  have hs0 : (1 / 2 + (t : ℂ) * I) ≠ 0 := by
    intro h; have := congrArg Complex.re h; simp at this
  have h3 : (3 : ℂ) ≠ 0 := by norm_num
  have e0 : ((3 : ℕ) : ℂ) = 3 := by norm_num
  have e1 : (3 : ℂ) ^ (1 - (1 / 2 + (t : ℂ) * I)) = 3 * (3 : ℂ) ^ (-(1 / 2 + (t : ℂ) * I)) := by
    rw [show (1 - (1 / 2 + (t : ℂ) * I)) = 1 + -(1 / 2 + (t : ℂ) * I) by ring,
      Complex.cpow_add _ _ h3, Complex.cpow_one]
  have e2 : (3 : ℂ) ^ (-(1 / 2 + (t : ℂ) * I) - 1) = (3 : ℂ) ^ (-(1 / 2 + (t : ℂ) * I)) / 3 := by
    rw [Complex.cpow_sub _ _ h3, Complex.cpow_one]
  have e3 : (3 : ℂ) ^ (-(1 / 2 + (t : ℂ) * I) - 3) =
      (3 : ℂ) ^ (-(1 / 2 + (t : ℂ) * I)) / 27 := by
    rw [Complex.cpow_sub _ _ h3, Complex.cpow_ofNat]
    norm_num
  have hsum : (∑ n ∈ Finset.range (3 + 1), 1 / (n : ℂ) ^ (1 / 2 + (t : ℂ) * I)) =
      1 + (2 : ℂ) ^ (-(1 / 2 + (t : ℂ) * I)) + (3 : ℂ) ^ (-(1 / 2 + (t : ℂ) * I)) := by
    have hz : (0 : ℂ) ^ (2⁻¹ + (t : ℂ) * I) = 0 :=
      Complex.zero_cpow (by rw [← one_div]; exact hs0)
    rw [Complex.cpow_neg, Complex.cpow_neg]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.cast_zero, Nat.cast_one,
      Nat.cast_ofNat, hz, Complex.one_cpow, one_div, zero_add, inv_zero, inv_one]
  have p2 := cpow_neg_line (x := 2) (by norm_num) t
  have p3 := cpow_neg_line (x := 3) (by norm_num) t
  rw [Complex.ofReal_ofNat] at p2 p3
  have key := zeta_line_EM4_three_trig_gt_ten_twelve ht0 ht
  rw [hsum, e0, e1, e2, e3, p2, p3]
  convert key using 2
  ring

/-- `ZetaLineSevenHalf1129.riemannZeta_critical_line_ne_zero_ten_twelve`, exactly its statement:
Gram 1903 through Helfgott arXiv 1305.2897v4 Section 4.6 page 56, the range `(10, 12]` of the
critical line, from the proved formula started at `N = 3` and the finite inequality above. No open step. -/
theorem riemannZeta_critical_line_ne_zero_ten_twelve_proved {t : ℝ} (ht0 : 10 < t)
    (ht : t ≤ 12) :
    riemannZeta (1 / 2 + t * I) ≠ 0 := by
  have hre : (1 / 2 + (t : ℂ) * I).re = 1 / 2 := by simp
  have h1 : (1 / 2 + (t : ℂ) * I) ≠ 1 := by
    intro h; have := congrArg Complex.re h; rw [hre] at this; norm_num at this
  exact riemannZeta_ne_zero_of_EM4N_main_gt (N := 3) (by norm_num) _ (by rw [hre]; norm_num) h1
    (zeta_line_EM4_three_main_gt_ten_twelve ht0 ht)

example : type_of% @riemannZeta_critical_line_ne_zero_ten_twelve_proved =
    type_of% @ZetaLineSevenHalf1129.riemannZeta_critical_line_ne_zero_ten_twelve := rfl

end LeanLab.HelfgottMajor.ZetaLineEMN1129

#print axioms LeanLab.HelfgottMajor.ZetaLineEMN1129.integrableOn_weight_cpow_N
#print axioms LeanLab.HelfgottMajor.ZetaLineEMN1129.ibp_genN
#print axioms LeanLab.HelfgottMajor.ZetaLineEMN1129.riemannZeta_eq_EM4N
#print axioms LeanLab.HelfgottMajor.ZetaLineEMN1129.norm_weight_int_le_N
#print axioms LeanLab.HelfgottMajor.ZetaLineEMN1129.riemannZeta_ne_zero_of_EM4N_main_gt
#print axioms LeanLab.HelfgottMajor.ZetaLineEMN1129.cpow_neg_line
#print axioms LeanLab.HelfgottMajor.ZetaLineEMN1129.zeta_line_EM4_three_trig_gt_33_4_ten
#print axioms LeanLab.HelfgottMajor.ZetaLineEMN1129.zeta_line_EM4_three_main_gt_33_4_ten
#print axioms LeanLab.HelfgottMajor.ZetaLineEMN1129.riemannZeta_critical_line_ne_zero_33_4_ten_proved
#print axioms LeanLab.HelfgottMajor.ZetaLineEMN1129.zeta_line_EM4_three_trig_gt_ten_twelve
#print axioms LeanLab.HelfgottMajor.ZetaLineEMN1129.zeta_line_EM4_three_main_gt_ten_twelve
#print axioms LeanLab.HelfgottMajor.ZetaLineEMN1129.riemannZeta_critical_line_ne_zero_ten_twelve_proved
