import LeanLab.HelfgottMajor.SPLIT_zeta_zero_mult_sum_height_twenty_le_one
import LeanLab.HelfgottMajor.Feed1122ZetaEM4
import LeanLab.HelfgottMajor.Feed1122ZetaLowBox
/-!
# Split of the two zero free leaves below height 20
The leaves `riemannZeta_ne_zero_below_first_zero` and `riemannZeta_ne_zero_first_gap` of
`SPLIT_zeta_zero_mult_sum_height_twenty_le_one.lean` say that zeta has no zero in the critical
strip with `0 < Im < 14.134` or with `14.135 < Im ≤ 20`. The classical proof has two separate
parts, and this file cuts each leaf along them:
* Backlund, Über die Nullstellen der Riemannschen Zetafunktion, Acta Math. 41 1918, footnote on the
  last page: every zero with `0 < Im < 200` lies on the critical line `Re = 1/2`. This is the
  count `N(200) = 79` by the argument principle against the 79 sign changes of the Hardy function.
  One LEAF, `backlund_zeros_on_line_below_200`.
* Gram, Note sur les zéros de la fonction ζ(s) de Riemann, Acta Math. 27 1903: on the line, the
  first zero is at height `14.134725` and the second at `21.022040`. Two LEAFs, one real variable
  each: `ζ(1/2 + it) ≠ 0` for `0 < t < 14.134` and for `14.135 < t ≤ 20`.
The two old leaves are proved from these three. The line leaves are statements about one real
function of one real variable, the Hardy function up to a nonzero factor, so they are separate
rigorous interval computations, smaller than the strip statements they replace.
AI wrote this Lean code. Binary Goldbach is open.
-/
namespace LeanLab.HelfgottMajor.ZeroCount1623
open Complex Set MeasureTheory Filter Topology
open LeanLab.HelfgottMajor.Feed1122ZetaEM4
set_option maxHeartbeats 10000000
set_option maxRecDepth 10000
set_option Elab.async false
/-! ### Euler--Maclaurin to order eight at cutoff ten
We extend the order-six expansion to the order-eight main term with the tenth Bernoulli
polynomial as the remainder kernel, and bound the remainder uniformly by `1/40000` at
`s = 1/2 + it`, `|t| ≤ 20`.
-/
/-- A bounded real weight against `x^a` on `(N, ∞)`, `Re a < -1`. -/
private lemma integrableOn_weight_cpow_N_z4q8x {N : ℕ} (hN : 1 ≤ N) {g : ℝ → ℝ}
    (hg : Measurable g) {C : ℝ} (hC : ∀ x, |g x| ≤ C) {a : ℂ} (ha : a.re < -1) :
    IntegrableOn (fun x : ℝ => ((g x : ℝ) : ℂ) * (x : ℂ) ^ a) (Ioi (N : ℝ)) :=
  (integrableOn_weight_cpow hg hC ha).mono_set (Ioi_subset_Ioi (by exact_mod_cast hN))
/-- Integration by parts on `(N, ∞)` against a continuous weight `P` with right derivative `p`
and constant value `P0` at the integers. -/
private lemma ibp_genN_z4q8x {N : ℕ} (hN : 1 ≤ N) {P p : ℝ → ℝ} (hPc : Continuous P)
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
  have i1 : IntegrableOn f1 (Ioi (N : ℝ)) := integrableOn_weight_cpow_N_z4q8x hN hpm hpb ha
  have i2 : IntegrableOn f2 (Ioi (N : ℝ)) :=
    integrableOn_weight_cpow_N_z4q8x hN hPm hPb (by simp; linarith)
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
/-- Euler Maclaurin summation for `ζ` started at `N ≥ 1` with two Bernoulli terms. -/
private theorem riemannZeta_eq_EM4N_z4q8x {N : ℕ} (hN : 1 ≤ N) {s : ℂ} (hs : 0 < s.re)
    (h1 : s ≠ 1) :
    riemannZeta s = (∑ n ∈ Finset.range (N + 1), 1 / (n : ℂ) ^ s) +
      (N : ℂ) ^ (1 - s) / (s - 1) - (N : ℂ) ^ (-s) / 2 + s * (N : ℂ) ^ (-s - 1) / 12 -
      s * (s + 1) * (s + 2) / 720 * (N : ℂ) ^ (-s - 3) -
      s * (s + 1) * (s + 2) * (s + 3) / 2 * ∫ x in Ioi (N : ℝ),
        ((((Int.fract x) ^ 4 - 2 * (Int.fract x) ^ 3 + (Int.fract x) ^ 2 - 1 / 30) / 12 : ℝ) : ℂ) *
          (x : ℂ) ^ (-s - 4) := by
  have hmf : Measurable (Int.fract : ℝ → ℝ) := measurable_fract
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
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
  have h2 := ibp_genN_z4q8x hN hc2 hd2 (by fun_prop) (measurable_const.sub hmf)
    hb2 abs_half_sub_fract_le (P0 := -1 / 12) (by intro n; simp; norm_num) (a := -s - 1)
    (by simp; linarith)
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
  have h3 := ibp_genN_z4q8x hN hc3 hd3 (by fun_prop) (((hmf.pow_const 2).sub hmf).add_const _)
    abs_B3_le abs_B2_le (P0 := 0) (by intro n; simp) (a := -s - 2) (by simp; linarith)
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
  have h4 := ibp_genN_z4q8x hN hc4 hd4 (by fun_prop) (by fun_prop) abs_B4_le abs_B3_le
    (P0 := -1 / 360) (by intro n; simp; norm_num) (a := -s - 3) (by simp; linarith)
  have e2 : (-s - 1 - 1) = -s - 2 := by ring
  have e3 : (-s - 2 - 1) = -s - 3 := by ring
  have e4 : (-s - 3 - 1) = -s - 4 := by ring
  rw [e2] at h2
  rw [e3] at h3
  rw [e4] at h4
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
/-- A bounded real weight against `x^a` on `(N, ∞)`: `‖∫‖ ≤ C N^{Re a + 1} / (-Re a - 1)`. -/
private lemma norm_weight_int_le_N_z4q8x {N : ℕ} (hN : 1 ≤ N) {g : ℝ → ℝ}
    (hg : Measurable g) {C : ℝ} (hC : ∀ x, |g x| ≤ C) {a : ℂ} (ha : a.re < -1) :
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
  · exact (integrableOn_weight_cpow_N_z4q8x hN hg hC ha).norm
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    rw [mem_Ioi] at hx
    have hx0 : 0 < x := lt_trans hN0 hx
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
      Complex.norm_cpow_eq_rpow_re_of_pos hx0]
    exact mul_le_mul_of_nonneg_right (hC x) (Real.rpow_nonneg hx0.le _)
/-- `|B₅({x})/60| ≤ 1`. -/
private lemma abs_B5_le_z4q8x (x : ℝ) : |((Int.fract x) ^ 5 - 5 / 2 * (Int.fract x) ^ 4 +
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
/-- `|B₆({x})/360| ≤ 1/15120`, since `B₆(y) = 1/42 - w²(w + 1/2)`, `w = y(1-y) ∈ [0, 1/4]`. -/
private lemma abs_B6_le_z4q8x (x : ℝ) : |((Int.fract x) ^ 6 - 3 * (Int.fract x) ^ 5 +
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
/-- Generic bound on a degree-ten polynomial of the fractional part on `[0,1]` by the sum of
the absolute values of its coefficients. -/
private lemma abs_poly_fract_le_z4q8x (c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 C : ℝ)
    (hC : |c0| + |c1| + |c2| + |c3| + |c4| + |c5| + |c6| + |c7| + |c8| + |c9| + |c10| ≤ C)
    (x : ℝ) :
    |c0 + c1 * Int.fract x + c2 * (Int.fract x) ^ 2 + c3 * (Int.fract x) ^ 3 +
      c4 * (Int.fract x) ^ 4 + c5 * (Int.fract x) ^ 5 + c6 * (Int.fract x) ^ 6 +
      c7 * (Int.fract x) ^ 7 + c8 * (Int.fract x) ^ 8 + c9 * (Int.fract x) ^ 9 +
      c10 * (Int.fract x) ^ 10| ≤ C := by
  set y := Int.fract x
  have hy0 : 0 ≤ y := Int.fract_nonneg x
  have hy1 : y ≤ 1 := (Int.fract_lt_one x).le
  have hyabs : |y| ≤ 1 := by rw [abs_of_nonneg hy0]; exact hy1
  let cs : Fin 11 → ℝ := ![c0, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10]
  have hexpr : c0 + c1 * y + c2 * y ^ 2 + c3 * y ^ 3 + c4 * y ^ 4 + c5 * y ^ 5 +
      c6 * y ^ 6 + c7 * y ^ 7 + c8 * y ^ 8 + c9 * y ^ 9 + c10 * y ^ 10 =
      ∑ k : Fin 11, cs k * y ^ (k : ℕ) := by
    simp [Fin.sum_univ_succ, cs]; ring
  rw [hexpr]
  calc |∑ k : Fin 11, cs k * y ^ (k : ℕ)|
      ≤ ∑ k : Fin 11, |cs k * y ^ (k : ℕ)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ k : Fin 11, |cs k| := by
        apply Finset.sum_le_sum
        intro k hk
        rw [abs_mul, abs_pow]
        calc |cs k| * |y| ^ (k : ℕ) ≤ |cs k| * 1 := by
              apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
              exact pow_le_one₀ (abs_nonneg y) hyabs
          _ = |cs k| := mul_one _
    _ = |c0| + |c1| + |c2| + |c3| + |c4| + |c5| + |c6| + |c7| + |c8| + |c9| + |c10| := by
        simp [Fin.sum_univ_succ, cs]; ring
    _ ≤ C := hC
/-- `|B₇({x})/2520| ≤ 1`. -/
private lemma abs_B7_le_z4q8x (x : ℝ) : |((Int.fract x) ^ 7 - 7 / 2 * (Int.fract x) ^ 6 +
    7 / 2 * (Int.fract x) ^ 5 - 7 / 6 * (Int.fract x) ^ 3 + 1 / 6 * Int.fract x) / 2520| ≤ 1 := by
  have h := abs_poly_fract_le_z4q8x 0 (1/15120) 0 (-7/15120) 0 (7/5040) (-7/5040) (1/2520)
    0 0 0 1 (by norm_num) x
  have he : ((Int.fract x) ^ 7 - 7 / 2 * (Int.fract x) ^ 6 +
    7 / 2 * (Int.fract x) ^ 5 - 7 / 6 * (Int.fract x) ^ 3 + 1 / 6 * Int.fract x) / 2520 =
    0 + (1/15120) * Int.fract x + 0 * (Int.fract x) ^ 2 + (-7/15120) * (Int.fract x) ^ 3 +
    0 * (Int.fract x) ^ 4 + (7/5040) * (Int.fract x) ^ 5 + (-7/5040) * (Int.fract x) ^ 6 +
    (1/2520) * (Int.fract x) ^ 7 + 0 * (Int.fract x) ^ 8 + 0 * (Int.fract x) ^ 9 +
    0 * (Int.fract x) ^ 10 := by ring
  rw [he]; exact h
/-- `|B₈({x})/20160| ≤ 1`. -/
private lemma abs_B8_le_z4q8x (x : ℝ) : |((Int.fract x) ^ 8 - 4 * (Int.fract x) ^ 7 +
    14 / 3 * (Int.fract x) ^ 6 - 7 / 3 * (Int.fract x) ^ 4 + 2 / 3 * (Int.fract x) ^ 2 -
    1 / 30) / 20160| ≤ 1 := by
  have h := abs_poly_fract_le_z4q8x (-1/604800) 0 (1/30240) 0 (-1/8640) 0 (1/4320)
    (-1/5040) (1/20160) 0 0 1 (by norm_num) x
  have he : ((Int.fract x) ^ 8 - 4 * (Int.fract x) ^ 7 + 14 / 3 * (Int.fract x) ^ 6 -
    7 / 3 * (Int.fract x) ^ 4 + 2 / 3 * (Int.fract x) ^ 2 - 1 / 30) / 20160 =
    (-1/604800) + 0 * Int.fract x + (1/30240) * (Int.fract x) ^ 2 + 0 * (Int.fract x) ^ 3 +
    (-1/8640) * (Int.fract x) ^ 4 + 0 * (Int.fract x) ^ 5 + (1/4320) * (Int.fract x) ^ 6 +
    (-1/5040) * (Int.fract x) ^ 7 + (1/20160) * (Int.fract x) ^ 8 + 0 * (Int.fract x) ^ 9 +
    0 * (Int.fract x) ^ 10 := by ring
  rw [he]; exact h
/-- `|B₉({x})/181440| ≤ 1`. -/
private lemma abs_B9_le_z4q8x (x : ℝ) : |((Int.fract x) ^ 9 - 9 / 2 * (Int.fract x) ^ 8 +
    6 * (Int.fract x) ^ 7 - 21 / 5 * (Int.fract x) ^ 5 + 2 * (Int.fract x) ^ 3 -
    3 / 10 * Int.fract x) / 181440| ≤ 1 := by
  have h := abs_poly_fract_le_z4q8x 0 (-1/604800) 0 (1/90720) 0 (-1/43200) 0 (1/30240)
    (-1/40320) (1/181440) 0 1 (by norm_num) x
  have he : ((Int.fract x) ^ 9 - 9 / 2 * (Int.fract x) ^ 8 + 6 * (Int.fract x) ^ 7 -
    21 / 5 * (Int.fract x) ^ 5 + 2 * (Int.fract x) ^ 3 - 3 / 10 * Int.fract x) / 181440 =
    0 + (-1/604800) * Int.fract x + 0 * (Int.fract x) ^ 2 + (1/90720) * (Int.fract x) ^ 3 +
    0 * (Int.fract x) ^ 4 + (-1/43200) * (Int.fract x) ^ 5 + 0 * (Int.fract x) ^ 6 +
    (1/30240) * (Int.fract x) ^ 7 + (-1/40320) * (Int.fract x) ^ 8 +
    (1/181440) * (Int.fract x) ^ 9 + 0 * (Int.fract x) ^ 10 := by ring
  rw [he]; exact h
/-- `|B₁₀({x})/1814400| ≤ 1`. -/
private lemma abs_B10_le_z4q8x (x : ℝ) : |((Int.fract x) ^ 10 - 5 * (Int.fract x) ^ 9 +
    15 / 2 * (Int.fract x) ^ 8 - 7 * (Int.fract x) ^ 6 + 5 * (Int.fract x) ^ 4 -
    3 / 2 * (Int.fract x) ^ 2 + 5 / 66) / 1814400| ≤ 1 := by
  have h := abs_poly_fract_le_z4q8x (1/23950080) 0 (-1/1209600) 0 (1/362880) 0 (-7/1814400)
    0 (1/241920) (-1/362880) (1/1814400) 1 (by norm_num) x
  have he : ((Int.fract x) ^ 10 - 5 * (Int.fract x) ^ 9 + 15 / 2 * (Int.fract x) ^ 8 -
    7 * (Int.fract x) ^ 6 + 5 * (Int.fract x) ^ 4 - 3 / 2 * (Int.fract x) ^ 2 + 5 / 66) / 1814400 =
    (1/23950080) + 0 * Int.fract x + (-1/1209600) * (Int.fract x) ^ 2 + 0 * (Int.fract x) ^ 3 +
    (1/362880) * (Int.fract x) ^ 4 + 0 * (Int.fract x) ^ 5 + (-7/1814400) * (Int.fract x) ^ 6 +
    0 * (Int.fract x) ^ 7 + (1/241920) * (Int.fract x) ^ 8 + (-1/362880) * (Int.fract x) ^ 9 +
    (1/1814400) * (Int.fract x) ^ 10 := by ring
  rw [he]; exact h
/-- `|B₁₀({x})| ≤ 5/66`: `B₁₀(y) = 5/66 - w²(1+w)(3+3w+2w²)/2`, `w = y(1-y) ∈ [0,1/4]`. -/
private lemma abs_B10_full_le_z4q8x (x : ℝ) :
    |((Int.fract x) ^ 10 - 5 * (Int.fract x) ^ 9 + 15 / 2 * (Int.fract x) ^ 8 -
      7 * (Int.fract x) ^ 6 + 5 * (Int.fract x) ^ 4 - 3 / 2 * (Int.fract x) ^ 2 + 5 / 66)| ≤ 5 / 66 := by
  set y := Int.fract x
  have hy0 : 0 ≤ y := Int.fract_nonneg x
  have hy1 : y ≤ 1 := (Int.fract_lt_one x).le
  set w := y * (1 - y)
  have hw0 : 0 ≤ w := mul_nonneg hy0 (by linarith)
  have hw1 : w ≤ 1 / 4 := by nlinarith [sq_nonneg (y - 1 / 2)]
  have hid : y ^ 10 - 5 * y ^ 9 + 15 / 2 * y ^ 8 - 7 * y ^ 6 + 5 * y ^ 4 - 3 / 2 * y ^ 2 =
      -(w ^ 2 * (1 + w) * (3 + 3 * w + 2 * w ^ 2)) / 2 := by
    dsimp only [w]; ring
  have hprod0 : 0 ≤ w ^ 2 * (1 + w) * (3 + 3 * w + 2 * w ^ 2) := by positivity
  have hw2 : w ^ 2 ≤ 1 / 16 := by nlinarith
  have h1w : 1 + w ≤ 5 / 4 := by linarith
  have hq : 3 + 3 * w + 2 * w ^ 2 ≤ 31 / 8 := by nlinarith
  have hprodub : w ^ 2 * (1 + w) * (3 + 3 * w + 2 * w ^ 2) ≤ 155 / 512 := by
    have h1 : w ^ 2 * (1 + w) ≤ (1 / 16) * (5 / 4) :=
      mul_le_mul hw2 h1w (by positivity) (by norm_num)
    have h2 : w ^ 2 * (1 + w) * (3 + 3 * w + 2 * w ^ 2) ≤ (1 / 16 * (5 / 4)) * (31 / 8) :=
      mul_le_mul h1 hq (by positivity) (by positivity)
    norm_num at h2 ⊢
    exact h2
  have hb10 : y ^ 10 - 5 * y ^ 9 + 15 / 2 * y ^ 8 - 7 * y ^ 6 + 5 * y ^ 4 - 3 / 2 * y ^ 2 + 5 / 66 =
      5 / 66 - (w ^ 2 * (1 + w) * (3 + 3 * w + 2 * w ^ 2)) / 2 := by
    dsimp only [w]; ring
  rw [hb10, abs_le]
  constructor
  · have : (w ^ 2 * (1 + w) * (3 + 3 * w + 2 * w ^ 2)) / 2 ≤ 155 / 1024 := by linarith
    have hnum : (155 : ℝ) / 1024 ≤ 5 / 33 := by norm_num
    linarith
  · linarith [hprod0]
/-- Step seven on `(N, ∞)`: `∫ (B₆/360) x^(-s-6) = (s+6) ∫ (B₇/2520) x^(-s-7)`. -/
private lemma ibp7N_z4q8x {N : ℕ} (hN : 1 ≤ N) {s : ℂ} (hs : 0 < s.re) :
    (∫ x in Ioi (N : ℝ), ((((Int.fract x) ^ 6 - 3 * (Int.fract x) ^ 5 +
        5 / 2 * (Int.fract x) ^ 4 - 1 / 2 * (Int.fract x) ^ 2 + 1 / 42) / 360 : ℝ) : ℂ) *
        (x : ℂ) ^ (-s - 6)) =
      (s + 6) * ∫ x in Ioi (N : ℝ), ((((Int.fract x) ^ 7 - 7 / 2 * (Int.fract x) ^ 6 +
        7 / 2 * (Int.fract x) ^ 5 - 7 / 6 * (Int.fract x) ^ 3 + 1 / 6 * Int.fract x) / 2520 : ℝ) : ℂ) *
        (x : ℂ) ^ (-s - 7) := by
  have hc : Continuous fun x : ℝ => ((Int.fract x) ^ 7 - 7 / 2 * (Int.fract x) ^ 6 +
      7 / 2 * (Int.fract x) ^ 5 - 7 / 6 * (Int.fract x) ^ 3 + 1 / 6 * Int.fract x) / 2520 := by
    have := ContinuousOn.comp_fract''
      (f := fun y : ℝ => (y ^ 7 - 7 / 2 * y ^ 6 + 7 / 2 * y ^ 5 - 7 / 6 * y ^ 3 + 1 / 6 * y) / 2520)
      (by fun_prop) (by norm_num)
    exact this
  have hd : ∀ x : ℝ, HasDerivWithinAt (fun x : ℝ => ((Int.fract x) ^ 7 -
      7 / 2 * (Int.fract x) ^ 6 + 7 / 2 * (Int.fract x) ^ 5 - 7 / 6 * (Int.fract x) ^ 3 +
      1 / 6 * Int.fract x) / 2520)
      (((Int.fract x) ^ 6 - 3 * (Int.fract x) ^ 5 + 5 / 2 * (Int.fract x) ^ 4 -
        1 / 2 * (Int.fract x) ^ 2 + 1 / 42) / 360) (Ioi x) x := by
    intro x
    have hf := hasDerivWithinAt_fract x
    have := ((((((hf.pow 7).sub ((hf.pow 6).const_mul (7 / 2))).add
      ((hf.pow 5).const_mul (7 / 2))).sub ((hf.pow 3).const_mul (7 / 6))).add
      (hf.const_mul (1 / 6)))).div_const 2520
    convert this using 1
    simp
    ring
  have h := ibp_genN_z4q8x hN hc hd (by fun_prop) (by fun_prop) abs_B7_le_z4q8x abs_B6_le_z4q8x
    (P0 := 0) (by intro n; simp) (a := -s - 6) (by simp; linarith)
  have e : (-s - 6 - 1) = -s - 7 := by ring
  rw [e] at h
  push_cast at h ⊢
  linear_combination h
/-- Step eight on `(N, ∞)`: `∫ (B₇/2520) x^(-s-7) = N^(-s-7)/604800 + (s+7) ∫ (B₈/20160) x^(-s-8)`. -/
private lemma ibp8N_z4q8x {N : ℕ} (hN : 1 ≤ N) {s : ℂ} (hs : 0 < s.re) :
    (∫ x in Ioi (N : ℝ), ((((Int.fract x) ^ 7 - 7 / 2 * (Int.fract x) ^ 6 +
        7 / 2 * (Int.fract x) ^ 5 - 7 / 6 * (Int.fract x) ^ 3 + 1 / 6 * Int.fract x) / 2520 : ℝ) : ℂ) *
        (x : ℂ) ^ (-s - 7)) =
      1 / 604800 * (N : ℂ) ^ (-s - 7) +
      (s + 7) * ∫ x in Ioi (N : ℝ), ((((Int.fract x) ^ 8 - 4 * (Int.fract x) ^ 7 +
        14 / 3 * (Int.fract x) ^ 6 - 7 / 3 * (Int.fract x) ^ 4 + 2 / 3 * (Int.fract x) ^ 2 -
        1 / 30) / 20160 : ℝ) : ℂ) * (x : ℂ) ^ (-s - 8) := by
  have hc : Continuous fun x : ℝ => ((Int.fract x) ^ 8 - 4 * (Int.fract x) ^ 7 +
      14 / 3 * (Int.fract x) ^ 6 - 7 / 3 * (Int.fract x) ^ 4 + 2 / 3 * (Int.fract x) ^ 2 -
      1 / 30) / 20160 := by
    have := ContinuousOn.comp_fract''
      (f := fun y : ℝ => (y ^ 8 - 4 * y ^ 7 + 14 / 3 * y ^ 6 - 7 / 3 * y ^ 4 +
        2 / 3 * y ^ 2 - 1 / 30) / 20160) (by fun_prop) (by norm_num)
    exact this
  have hd : ∀ x : ℝ, HasDerivWithinAt (fun x : ℝ => ((Int.fract x) ^ 8 -
      4 * (Int.fract x) ^ 7 + 14 / 3 * (Int.fract x) ^ 6 - 7 / 3 * (Int.fract x) ^ 4 +
      2 / 3 * (Int.fract x) ^ 2 - 1 / 30) / 20160)
      (((Int.fract x) ^ 7 - 7 / 2 * (Int.fract x) ^ 6 + 7 / 2 * (Int.fract x) ^ 5 -
        7 / 6 * (Int.fract x) ^ 3 + 1 / 6 * Int.fract x) / 2520) (Ioi x) x := by
    intro x
    have hf := hasDerivWithinAt_fract x
    have := (((((((hf.pow 8).sub ((hf.pow 7).const_mul 4)).add
      ((hf.pow 6).const_mul (14 / 3))).sub ((hf.pow 4).const_mul (7 / 3))).add
      ((hf.pow 2).const_mul (2 / 3))).sub_const (1 / 30))).div_const 20160
    convert this using 1
    simp
    ring
  have h := ibp_genN_z4q8x hN hc hd (by fun_prop) (by fun_prop) abs_B8_le_z4q8x abs_B7_le_z4q8x
    (P0 := -1 / 604800) (by intro n; simp; norm_num) (a := -s - 7) (by simp; linarith)
  have e : (-s - 7 - 1) = -s - 8 := by ring
  rw [e] at h
  push_cast at h ⊢
  linear_combination h
/-- Step nine on `(N, ∞)`: `∫ (B₈/20160) x^(-s-8) = (s+8) ∫ (B₉/181440) x^(-s-9)`. -/
private lemma ibp9N_z4q8x {N : ℕ} (hN : 1 ≤ N) {s : ℂ} (hs : 0 < s.re) :
    (∫ x in Ioi (N : ℝ), ((((Int.fract x) ^ 8 - 4 * (Int.fract x) ^ 7 +
        14 / 3 * (Int.fract x) ^ 6 - 7 / 3 * (Int.fract x) ^ 4 + 2 / 3 * (Int.fract x) ^ 2 -
        1 / 30) / 20160 : ℝ) : ℂ) * (x : ℂ) ^ (-s - 8)) =
      (s + 8) * ∫ x in Ioi (N : ℝ), ((((Int.fract x) ^ 9 - 9 / 2 * (Int.fract x) ^ 8 +
        6 * (Int.fract x) ^ 7 - 21 / 5 * (Int.fract x) ^ 5 + 2 * (Int.fract x) ^ 3 -
        3 / 10 * Int.fract x) / 181440 : ℝ) : ℂ) * (x : ℂ) ^ (-s - 9) := by
  have hc : Continuous fun x : ℝ => ((Int.fract x) ^ 9 - 9 / 2 * (Int.fract x) ^ 8 +
      6 * (Int.fract x) ^ 7 - 21 / 5 * (Int.fract x) ^ 5 + 2 * (Int.fract x) ^ 3 -
      3 / 10 * Int.fract x) / 181440 := by
    have := ContinuousOn.comp_fract''
      (f := fun y : ℝ => (y ^ 9 - 9 / 2 * y ^ 8 + 6 * y ^ 7 - 21 / 5 * y ^ 5 + 2 * y ^ 3 -
        3 / 10 * y) / 181440) (by fun_prop) (by norm_num)
    exact this
  have hd : ∀ x : ℝ, HasDerivWithinAt (fun x : ℝ => ((Int.fract x) ^ 9 -
      9 / 2 * (Int.fract x) ^ 8 + 6 * (Int.fract x) ^ 7 - 21 / 5 * (Int.fract x) ^ 5 +
      2 * (Int.fract x) ^ 3 - 3 / 10 * Int.fract x) / 181440)
      (((Int.fract x) ^ 8 - 4 * (Int.fract x) ^ 7 + 14 / 3 * (Int.fract x) ^ 6 -
        7 / 3 * (Int.fract x) ^ 4 + 2 / 3 * (Int.fract x) ^ 2 - 1 / 30) / 20160) (Ioi x) x := by
    intro x
    have hf := hasDerivWithinAt_fract x
    have h1 := hf.pow 9
    have h2 := h1.sub ((hf.pow 8).const_mul (9 / 2))
    have h3 := h2.add ((hf.pow 7).const_mul 6)
    have h4 := h3.sub ((hf.pow 5).const_mul (21 / 5))
    have h5 := h4.add ((hf.pow 3).const_mul 2)
    have h6 := h5.sub (hf.const_mul (3 / 10))
    have h7 := h6.div_const 181440
    convert h7 using 1
    simp
    ring
  have h := ibp_genN_z4q8x hN hc hd (by fun_prop) (by fun_prop) abs_B9_le_z4q8x abs_B8_le_z4q8x
    (P0 := 0) (by intro n; simp) (a := -s - 8) (by simp; linarith)
  have e : (-s - 8 - 1) = -s - 9 := by ring
  rw [e] at h
  push_cast at h ⊢
  linear_combination h
/-- Step ten on `(N, ∞)`: `∫ (B₉/181440) x^(-s-9) = -N^(-s-9)/23950080 + (s+9) ∫ (B₁₀/1814400) x^(-s-10)`. -/
private lemma ibp10N_z4q8x {N : ℕ} (hN : 1 ≤ N) {s : ℂ} (hs : 0 < s.re) :
    (∫ x in Ioi (N : ℝ), ((((Int.fract x) ^ 9 - 9 / 2 * (Int.fract x) ^ 8 +
        6 * (Int.fract x) ^ 7 - 21 / 5 * (Int.fract x) ^ 5 + 2 * (Int.fract x) ^ 3 -
        3 / 10 * Int.fract x) / 181440 : ℝ) : ℂ) * (x : ℂ) ^ (-s - 9)) =
      -1 / 23950080 * (N : ℂ) ^ (-s - 9) +
      (s + 9) * ∫ x in Ioi (N : ℝ), ((((Int.fract x) ^ 10 - 5 * (Int.fract x) ^ 9 +
        15 / 2 * (Int.fract x) ^ 8 - 7 * (Int.fract x) ^ 6 + 5 * (Int.fract x) ^ 4 -
        3 / 2 * (Int.fract x) ^ 2 + 5 / 66) / 1814400 : ℝ) : ℂ) * (x : ℂ) ^ (-s - 10) := by
  have hc : Continuous fun x : ℝ => ((Int.fract x) ^ 10 - 5 * (Int.fract x) ^ 9 +
      15 / 2 * (Int.fract x) ^ 8 - 7 * (Int.fract x) ^ 6 + 5 * (Int.fract x) ^ 4 -
      3 / 2 * (Int.fract x) ^ 2 + 5 / 66) / 1814400 := by
    have := ContinuousOn.comp_fract''
      (f := fun y : ℝ => (y ^ 10 - 5 * y ^ 9 + 15 / 2 * y ^ 8 - 7 * y ^ 6 + 5 * y ^ 4 -
        3 / 2 * y ^ 2 + 5 / 66) / 1814400) (by fun_prop) (by norm_num)
    exact this
  have hd : ∀ x : ℝ, HasDerivWithinAt (fun x : ℝ => ((Int.fract x) ^ 10 -
      5 * (Int.fract x) ^ 9 + 15 / 2 * (Int.fract x) ^ 8 - 7 * (Int.fract x) ^ 6 +
      5 * (Int.fract x) ^ 4 - 3 / 2 * (Int.fract x) ^ 2 + 5 / 66) / 1814400)
      (((Int.fract x) ^ 9 - 9 / 2 * (Int.fract x) ^ 8 + 6 * (Int.fract x) ^ 7 -
        21 / 5 * (Int.fract x) ^ 5 + 2 * (Int.fract x) ^ 3 - 3 / 10 * Int.fract x) / 181440)
      (Ioi x) x := by
    intro x
    have hf := hasDerivWithinAt_fract x
    have := ((((((((((hf.pow 10).sub ((hf.pow 9).const_mul 5)).add
      ((hf.pow 8).const_mul (15 / 2))).sub ((hf.pow 6).const_mul 7)).add
      ((hf.pow 4).const_mul 5)).sub ((hf.pow 2).const_mul (3 / 2))).add_const
      (5 / 66))))).div_const 1814400
    convert this using 1
    simp
    ring
  have h := ibp_genN_z4q8x hN hc hd (by fun_prop) (by fun_prop) abs_B10_le_z4q8x abs_B9_le_z4q8x
    (P0 := 1 / 23950080) (by intro n; simp; norm_num) (a := -s - 9) (by simp; linarith)
  have e : (-s - 9 - 1) = -s - 10 := by ring
  rw [e] at h
  push_cast at h ⊢
  linear_combination h
/-- Euler Maclaurin summation for `ζ` at cutoff ten with four Bernoulli terms and the tenth
Bernoulli polynomial as the remainder kernel. -/
private theorem riemannZeta_eq_EM8_10_z4q8x {s : ℂ} (hs : 0 < s.re) (h1 : s ≠ 1) :
    riemannZeta s = (∑ n ∈ Finset.range (10 + 1), 1 / (n : ℂ) ^ s) +
      (10 : ℂ) ^ (1 - s) / (s - 1) - (10 : ℂ) ^ (-s) / 2 + s * (10 : ℂ) ^ (-s - 1) / 12 -
      s * (s + 1) * (s + 2) / 720 * (10 : ℂ) ^ (-s - 3) +
      s * (s + 1) * (s + 2) * (s + 3) * (s + 4) / 30240 * (10 : ℂ) ^ (-s - 5) -
      s * (s + 1) * (s + 2) * (s + 3) * (s + 4) * (s + 5) * (s + 6) / 1209600 *
        (10 : ℂ) ^ (-s - 7) +
      s * (s + 1) * (s + 2) * (s + 3) * (s + 4) * (s + 5) * (s + 6) * (s + 7) * (s + 8) /
        47900160 * (10 : ℂ) ^ (-s - 9) -
      s * (s + 1) * (s + 2) * (s + 3) * (s + 4) * (s + 5) * (s + 6) * (s + 7) * (s + 8) *
        (s + 9) / 3628800 *
        ∫ x in Ioi (10 : ℝ),
          ((((Int.fract x) ^ 10 - 5 * (Int.fract x) ^ 9 + 15 / 2 * (Int.fract x) ^ 8 -
            7 * (Int.fract x) ^ 6 + 5 * (Int.fract x) ^ 4 - 3 / 2 * (Int.fract x) ^ 2 +
            5 / 66 : ℝ) : ℂ)) * (x : ℂ) ^ (-s - 10) := by
  have h6 := riemannZeta_eq_EM4N_z4q8x (N := 10) (by decide) hs h1
  have h5 : (∫ x in Ioi (10 : ℝ), ((((Int.fract x) ^ 4 - 2 * (Int.fract x) ^ 3 +
        (Int.fract x) ^ 2 - 1 / 30) / 12 : ℝ) : ℂ) * (x : ℂ) ^ (-s - 4)) =
      (s + 4) * ∫ x in Ioi (10 : ℝ), ((((Int.fract x) ^ 5 - 5 / 2 * (Int.fract x) ^ 4 +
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
    have h := ibp_genN_z4q8x (N := 10) (by decide) hc hd (by fun_prop) (by fun_prop)
      abs_B5_le_z4q8x abs_B4_le (P0 := 0) (by intro n; simp) (a := -s - 4) (by simp; linarith)
    have e : (-s - 4 - 1) = -s - 5 := by ring
    rw [e] at h
    push_cast at h ⊢
    linear_combination h
  have h6b : (∫ x in Ioi (10 : ℝ), ((((Int.fract x) ^ 5 - 5 / 2 * (Int.fract x) ^ 4 +
        5 / 3 * (Int.fract x) ^ 3 - 1 / 6 * Int.fract x) / 60 : ℝ) : ℂ) * (x : ℂ) ^ (-s - 5)) =
      -1 / 15120 * (10 : ℂ) ^ (-s - 5) +
      (s + 5) * ∫ x in Ioi (10 : ℝ), ((((Int.fract x) ^ 6 - 3 * (Int.fract x) ^ 5 +
        5 / 2 * (Int.fract x) ^ 4 - 1 / 2 * (Int.fract x) ^ 2 + 1 / 42) / 360 : ℝ) : ℂ) *
        (x : ℂ) ^ (-s - 6) := by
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
    have h := ibp_genN_z4q8x (N := 10) (by decide) hc hd (by fun_prop) (by fun_prop)
      abs_B6_le_z4q8x abs_B5_le_z4q8x (P0 := 1 / 15120) (by intro n; simp; norm_num)
      (a := -s - 5) (by simp; linarith)
    have e : (-s - 5 - 1) = -s - 6 := by ring
    rw [e] at h
    push_cast at h ⊢
    linear_combination h
  simp only [Nat.cast_ofNat] at h6
  have h7 := ibp7N_z4q8x (N := 10) (by decide) hs
  simp only [Nat.cast_ofNat] at h7
  have h8 := ibp8N_z4q8x (N := 10) (by decide) hs
  simp only [Nat.cast_ofNat] at h8
  have h9 := ibp9N_z4q8x (N := 10) (by decide) hs
  simp only [Nat.cast_ofNat] at h9
  have h10 := ibp10N_z4q8x (N := 10) (by decide) hs
  simp only [Nat.cast_ofNat] at h10
  rw [h6, h5, h6b, h7, h8, h9, h10]
  have hint : (∫ x in Ioi (10 : ℝ),
      ((((Int.fract x) ^ 10 - 5 * (Int.fract x) ^ 9 + 15 / 2 * (Int.fract x) ^ 8 -
        7 * (Int.fract x) ^ 6 + 5 * (Int.fract x) ^ 4 - 3 / 2 * (Int.fract x) ^ 2 +
        5 / 66) / 1814400 : ℝ) : ℂ) * (x : ℂ) ^ (-s - 10)) =
      (1 / 1814400 : ℂ) * ∫ x in Ioi (10 : ℝ),
        ((((Int.fract x) ^ 10 - 5 * (Int.fract x) ^ 9 + 15 / 2 * (Int.fract x) ^ 8 -
          7 * (Int.fract x) ^ 6 + 5 * (Int.fract x) ^ 4 - 3 / 2 * (Int.fract x) ^ 2 +
          5 / 66 : ℝ) : ℂ)) * (x : ℂ) ^ (-s - 10) := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun x hx => ?_
    push_cast
    ring
  rw [hint]
  ring
/-! ### Trigonometric form of the explicit main term
Let `A(t)` be the main term of the order-eight Euler--Maclaurin expansion at cutoff ten,
written with the factor `10^{-s}` collected into the boundary polynomial. We define it as a
complex-valued function of the real ordinate `t`, compute its first two derivatives, bound the
second derivative by `15` on `[14, 20]`, and record its trigonometric form.
-/
/-- `e^{-i θ} = cos θ - i sin θ`. -/
private lemma exp_neg_I_eq_z4q8x (θ : ℝ) :
    Complex.exp (-(((θ : ℝ)) : ℂ) * I) =
      (((Real.cos θ : ℝ) : ℂ) - ((Real.sin θ : ℝ) : ℂ) * I) := by
  rw [show -(((θ : ℝ)) : ℂ) * I = (((-θ : ℝ) : ℂ) * I) by push_cast; ring,
    Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_neg, Real.sin_neg]
  push_cast
  ring
/-- On the critical line, `n^{-(1/2+it)} = n^{-1/2} e^{-it log n}`. -/
private lemma cpow_neg_line_exp_z4q8x (n : ℕ) (hn : 1 ≤ n) (t : ℝ) :
    (n : ℂ) ^ (-(1 / 2 + (t : ℂ) * I)) =
      (((n : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) *
        Complex.exp (-(((t * Real.log (n : ℝ) : ℝ)) : ℂ) * I) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hnC : (n : ℂ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  have hlog : Complex.log (n : ℂ) = ((Real.log (n : ℝ) : ℝ) : ℂ) := by
    rw [show (n : ℂ) = ((n : ℝ) : ℂ) by push_cast; rfl]
    exact (Complex.ofReal_log hn0.le).symm
  rw [Complex.cpow_def_of_ne_zero hnC, hlog, Real.rpow_def_of_pos hn0]
  have e : ((Real.log (n : ℝ) : ℝ) : ℂ) * (-(1 / 2 + (t : ℂ) * I)) =
      ((-(1 / 2) * Real.log (n : ℝ) : ℝ) : ℂ) + (-(((t * Real.log (n : ℝ) : ℝ)) : ℂ) * I) := by
    push_cast; ring
  rw [e, Complex.exp_add, Complex.exp_mul_I, ← Complex.ofReal_neg, ← Complex.ofReal_cos,
    ← Complex.ofReal_sin, Real.cos_neg, Real.sin_neg, ← Complex.ofReal_exp]
  push_cast
  ring
/-- Derivative of `e^{-i t log n}` as a function of the real variable `t`. -/
private lemma hasDerivAt_exp_term_z4q8x (n : ℕ) (t : ℝ) :
    HasDerivAt (fun u : ℝ => Complex.exp (-(((u * Real.log (n : ℝ) : ℝ)) : ℂ) * I))
      (-((Real.log (n : ℝ) : ℝ) : ℂ) * I *
        Complex.exp (-(((t * Real.log (n : ℝ) : ℝ)) : ℂ) * I)) t := by
  have hlin : HasDerivAt (fun u : ℝ => ((u * Real.log (n : ℝ) : ℝ) : ℂ))
      ((Real.log (n : ℝ) : ℝ) : ℂ) t := by
    have h := ((hasDerivAt_id t).mul_const (Real.log (n : ℝ))).ofReal_comp
    simpa using h
  have h2 : HasDerivAt (fun u : ℝ => -(((u * Real.log (n : ℝ) : ℝ)) : ℂ) * I)
      (-(((Real.log (n : ℝ) : ℝ)) : ℂ) * I) t := by
    have hneg := (hlin.mul_const I).neg
    refine (hneg.congr_deriv (by ring)).congr_of_eventuallyEq
      (Eventually.of_forall (fun u => by simp [neg_mul, mul_comm]))
  have h := (Complex.hasDerivAt_exp (-(((t * Real.log (n : ℝ) : ℝ)) : ℂ) * I)).comp t h2
  simpa only [Function.comp_def, mul_comm, mul_left_comm, mul_assoc] using h
/-- Derivative of `w(w+1)(w+2)` over `ℂ`. -/
private lemma hasDerivAt_P3_z4q8x (z : ℂ) :
    HasDerivAt (fun w : ℂ => w * (w + 1) * (w + 2)) (3 * z ^ 2 + 6 * z + 2) z := by
  have h := ((hasDerivAt_id z).mul ((hasDerivAt_id z).add_const 1)).mul
    ((hasDerivAt_id z).add_const 2)
  refine (h.congr_of_eventuallyEq (Eventually.of_forall (fun w => by simp [Pi.mul_apply] <;> ring))).congr_deriv ?_
  simp [Pi.mul_apply] <;> ring
/-- Derivative of `w(w+1)(w+2)(w+3)(w+4)` over `ℂ`. -/
private lemma hasDerivAt_P5_z4q8x (z : ℂ) :
    HasDerivAt (fun w : ℂ => w * (w + 1) * (w + 2) * (w + 3) * (w + 4))
      (5 * z ^ 4 + 40 * z ^ 3 + 105 * z ^ 2 + 100 * z + 24) z := by
  have h := ((((hasDerivAt_id z).mul ((hasDerivAt_id z).add_const 1)).mul
    ((hasDerivAt_id z).add_const 2)).mul ((hasDerivAt_id z).add_const 3)).mul
    ((hasDerivAt_id z).add_const 4)
  refine (h.congr_of_eventuallyEq (Eventually.of_forall (fun w => by simp [Pi.mul_apply] <;> ring))).congr_deriv ?_
  simp [Pi.mul_apply] <;> ring
/-- Derivative of `w(w+1)…(w+6)` over `ℂ`. -/
private lemma hasDerivAt_P7_z4q8x (z : ℂ) :
    HasDerivAt (fun w : ℂ => w * (w + 1) * (w + 2) * (w + 3) * (w + 4) * (w + 5) * (w + 6))
      (7 * z ^ 6 + 126 * z ^ 5 + 875 * z ^ 4 + 2940 * z ^ 3 + 4872 * z ^ 2 + 3528 * z + 720) z := by
  have h := ((((((hasDerivAt_id z).mul ((hasDerivAt_id z).add_const 1)).mul
    ((hasDerivAt_id z).add_const 2)).mul ((hasDerivAt_id z).add_const 3)).mul
    ((hasDerivAt_id z).add_const 4)).mul ((hasDerivAt_id z).add_const 5)).mul
    ((hasDerivAt_id z).add_const 6)
  refine (h.congr_of_eventuallyEq (Eventually.of_forall (fun w => by simp [Pi.mul_apply] <;> ring))).congr_deriv ?_
  simp [Pi.mul_apply] <;> ring
/-- Derivative of `3w² + 6w + 2`. -/
private lemma hasDerivAt_P3'_z4q8x (z : ℂ) :
    HasDerivAt (fun w : ℂ => 3 * w ^ 2 + 6 * w + 2) (6 * z + 6) z := by
  have h := ((hasDerivAt_id z).pow 2).const_mul 3 |>.add
    ((hasDerivAt_id z).const_mul 6 |>.add_const 2)
  refine (h.congr_of_eventuallyEq (Eventually.of_forall (fun w => by simp [Pi.add_apply, Pi.mul_apply] <;> ring))).congr_deriv ?_
  simp [Pi.add_apply, Pi.mul_apply] <;> ring
/-- Derivative of `5w⁴+40w³+105w²+100w+24`. -/
private lemma hasDerivAt_P5'_z4q8x (z : ℂ) :
    HasDerivAt (fun w : ℂ => 5 * w ^ 4 + 40 * w ^ 3 + 105 * w ^ 2 + 100 * w + 24)
      (20 * z ^ 3 + 120 * z ^ 2 + 210 * z + 100) z := by
  have h := ((((((hasDerivAt_id z).pow 4).const_mul 5).add
    (((hasDerivAt_id z).pow 3).const_mul 40)).add
    (((hasDerivAt_id z).pow 2).const_mul 105)).add
    ((hasDerivAt_id z).const_mul 100)).add_const 24
  refine (h.congr_of_eventuallyEq (Eventually.of_forall (fun w => by simp [Pi.add_apply, Pi.mul_apply] <;> ring))).congr_deriv ?_
  simp [Pi.add_apply, Pi.mul_apply] <;> ring
/-- Derivative of `7w⁶+126w⁵+875w⁴+2940w³+4872w²+3528w+720`. -/
private lemma hasDerivAt_P7'_z4q8x (z : ℂ) :
    HasDerivAt (fun w : ℂ => 7 * w ^ 6 + 126 * w ^ 5 + 875 * w ^ 4 + 2940 * w ^ 3 +
        4872 * w ^ 2 + 3528 * w + 720)
      (42 * z ^ 5 + 630 * z ^ 4 + 3500 * z ^ 3 + 8820 * z ^ 2 + 9744 * z + 3528) z := by
  have h := ((((((((hasDerivAt_id z).pow 6).const_mul 7).add
    (((hasDerivAt_id z).pow 5).const_mul 126)).add
    (((hasDerivAt_id z).pow 4).const_mul 875)).add
    (((hasDerivAt_id z).pow 3).const_mul 2940)).add
    (((hasDerivAt_id z).pow 2).const_mul 4872)).add
    ((hasDerivAt_id z).const_mul 3528)).add_const 720
  refine (h.congr_of_eventuallyEq (Eventually.of_forall (fun w => by simp [Pi.add_apply, Pi.mul_apply] <;> ring))).congr_deriv ?_
  simp [Pi.add_apply, Pi.mul_apply] <;> ring
/-- Derivative of the boundary polynomial `B_plan(z) = 10/(z-1) + 1/2 + z/120
- (z)_3/720000 + (z)_5/3024000000 - (z)_7/12096000000000`. -/
private lemma hasDerivAt_Bplan_z4q8x (z : ℂ) (hz : z ≠ 1) :
    HasDerivAt (fun w : ℂ =>
        10 / (w - 1) + 1 / 2 + w / 120 - w * (w + 1) * (w + 2) / 720000 +
          w * (w + 1) * (w + 2) * (w + 3) * (w + 4) / 3024000000 -
          w * (w + 1) * (w + 2) * (w + 3) * (w + 4) * (w + 5) * (w + 6) /
            12096000000000)
      (-10 / (z - 1) ^ 2 + 1 / 120 - (3 * z ^ 2 + 6 * z + 2) / 720000 +
        (5 * z ^ 4 + 40 * z ^ 3 + 105 * z ^ 2 + 100 * z + 24) / 3024000000 -
        (7 * z ^ 6 + 126 * z ^ 5 + 875 * z ^ 4 + 2940 * z ^ 3 + 4872 * z ^ 2 +
          3528 * z + 720) / 12096000000000) z := by
  have h0 : HasDerivAt (fun w : ℂ => w - 1) 1 z := by
    simpa using (hasDerivAt_id z).sub_const 1
  have hdiv : HasDerivAt (fun w : ℂ => 10 / (w - 1)) (-10 / (z - 1) ^ 2) z := by
    have h := (hasDerivAt_const z (10 : ℂ)).div h0 (sub_ne_zero.mpr hz)
    refine (h.congr_of_eventuallyEq (Eventually.of_forall (fun w => by simp))).congr_deriv ?_
    ring
  have hlin : HasDerivAt (fun w : ℂ => 1 / 2 + w / 120) (1 / 120) z := by
    have h1 : HasDerivAt (fun w : ℂ => w / 120) (1 / 120) z := by
      simpa using ((hasDerivAt_id z).div_const 120)
    have hc := (hasDerivAt_const z (1 / 2 : ℂ)).add h1
    exact (hc.congr_deriv (by ring)).congr_of_eventuallyEq
      (Eventually.of_forall (fun w => by simp [Pi.add_apply]))
  have hP3 := (hasDerivAt_P3_z4q8x z).div_const 720000
  have hP5 := (hasDerivAt_P5_z4q8x z).div_const 3024000000
  have hP7 := (hasDerivAt_P7_z4q8x z).div_const 12096000000000
  have h := (((hdiv.add hlin).sub hP3).add hP5).sub hP7
  refine (h.congr_of_eventuallyEq (Eventually.of_forall (fun w => by simp [Pi.add_apply, Pi.sub_apply] <;> ring))).congr_deriv ?_
  simp [Pi.add_apply, Pi.sub_apply] <;> ring
/-- Derivative of `B_plan'(z)`. -/
private lemma hasDerivAt_Bplan'_z4q8x (z : ℂ) (hz : z ≠ 1) :
    HasDerivAt (fun w : ℂ =>
        -10 / (w - 1) ^ 2 + 1 / 120 - (3 * w ^ 2 + 6 * w + 2) / 720000 +
          (5 * w ^ 4 + 40 * w ^ 3 + 105 * w ^ 2 + 100 * w + 24) / 3024000000 -
          (7 * w ^ 6 + 126 * w ^ 5 + 875 * w ^ 4 + 2940 * w ^ 3 + 4872 * w ^ 2 +
            3528 * w + 720) / 12096000000000)
      (20 / (z - 1) ^ 3 - (6 * z + 6) / 720000 +
        (20 * z ^ 3 + 120 * z ^ 2 + 210 * z + 100) / 3024000000 -
        (42 * z ^ 5 + 630 * z ^ 4 + 3500 * z ^ 3 + 8820 * z ^ 2 + 9744 * z + 3528) /
          12096000000000) z := by
  have h0 : HasDerivAt (fun w : ℂ => w - 1) 1 z := by
    simpa using (hasDerivAt_id z).sub_const 1
  have h1 : HasDerivAt (fun w : ℂ => -10 / (w - 1) ^ 2) (20 / (z - 1) ^ 3) z := by
    have hsq : HasDerivAt (fun w : ℂ => (w - 1) ^ 2) (2 * (z - 1)) z := by
      have h := h0.pow 2
      refine (h.congr_of_eventuallyEq (Eventually.of_forall (fun w => by simp [Pi.pow_apply]))).congr_deriv ?_
      ring
    have hne : (z - 1) ^ 2 ≠ 0 := pow_ne_zero 2 (sub_ne_zero.mpr hz)
    have h := (hsq.inv hne).const_mul (-10)
    refine (h.congr_of_eventuallyEq (Eventually.of_forall (fun w => by
      simp only [Pi.mul_apply, Pi.inv_apply]; rw [div_eq_mul_inv]))).congr_deriv ?_
    field_simp [sub_ne_zero.mpr hz]
    ring
  have h2 : HasDerivAt (fun w : ℂ => 1 / 120) (0 : ℂ) z := hasDerivAt_const z _
  have h3 := (hasDerivAt_P3'_z4q8x z).div_const 720000
  have h4 := (hasDerivAt_P5'_z4q8x z).div_const 3024000000
  have h5 := (hasDerivAt_P7'_z4q8x z).div_const 12096000000000
  have h := (((h1.add h2).sub h3).add h4).sub h5
  refine (h.congr_of_eventuallyEq (Eventually.of_forall (fun w => by simp [Pi.add_apply, Pi.sub_apply] <;> ring))).congr_deriv ?_
  simp [Pi.add_apply, Pi.sub_apply] <;> ring
/-- Derivative of the explicit main term `A`. -/
private lemma hasDerivAt_Aexpr_z4q8x (t : ℝ) :
    HasDerivAt
      (fun u : ℝ => (1 + ((( 2 : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * Complex.exp (-(((u * Real.log (2 : ℝ) : ℝ)) : ℂ) * I) + ((( 3 : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * Complex.exp (-(((u * Real.log (3 : ℝ) : ℝ)) : ℂ) * I) + ((( 4 : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * Complex.exp (-(((u * Real.log (4 : ℝ) : ℝ)) : ℂ) * I) + ((( 5 : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * Complex.exp (-(((u * Real.log (5 : ℝ) : ℝ)) : ℂ) * I) + ((( 6 : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * Complex.exp (-(((u * Real.log (6 : ℝ) : ℝ)) : ℂ) * I) + ((( 7 : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * Complex.exp (-(((u * Real.log (7 : ℝ) : ℝ)) : ℂ) * I) + ((( 8 : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * Complex.exp (-(((u * Real.log (8 : ℝ) : ℝ)) : ℂ) * I) + ((( 9 : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * Complex.exp (-(((u * Real.log (9 : ℝ) : ℝ)) : ℂ) * I) + ((( 10 : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * Complex.exp (-(((u * Real.log (10 : ℝ) : ℝ)) : ℂ) * I) * (10 / ((((1 / 2 : ℂ) + (u : ℂ) * I)) - 1) + 1 / 2 + (((1 / 2 : ℂ) + (u : ℂ) * I)) / 120 - (((1 / 2 : ℂ) + (u : ℂ) * I)) * ((((1 / 2 : ℂ) + (u : ℂ) * I)) + 1) * ((((1 / 2 : ℂ) + (u : ℂ) * I)) + 2) / 720000 + (((1 / 2 : ℂ) + (u : ℂ) * I)) * ((((1 / 2 : ℂ) + (u : ℂ) * I)) + 1) * ((((1 / 2 : ℂ) + (u : ℂ) * I)) + 2) * ((((1 / 2 : ℂ) + (u : ℂ) * I)) + 3) * ((((1 / 2 : ℂ) + (u : ℂ) * I)) + 4) / 3024000000 - (((1 / 2 : ℂ) + (u : ℂ) * I)) * ((((1 / 2 : ℂ) + (u : ℂ) * I)) + 1) * ((((1 / 2 : ℂ) + (u : ℂ) * I)) + 2) * ((((1 / 2 : ℂ) + (u : ℂ) * I)) + 3) * ((((1 / 2 : ℂ) + (u : ℂ) * I)) + 4) * ((((1 / 2 : ℂ) + (u : ℂ) * I)) + 5) * ((((1 / 2 : ℂ) + (u : ℂ) * I)) + 6) / 12096000000000)))
      ((((( 2 : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * (-(((Real.log (2 : ℝ) : ℝ) : ℂ) * I)) * Complex.exp (-(((t * Real.log (2 : ℝ) : ℝ)) : ℂ) * I) + ((( 3 : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * (-(((Real.log (3 : ℝ) : ℝ) : ℂ) * I)) * Complex.exp (-(((t * Real.log (3 : ℝ) : ℝ)) : ℂ) * I) + ((( 4 : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * (-(((Real.log (4 : ℝ) : ℝ) : ℂ) * I)) * Complex.exp (-(((t * Real.log (4 : ℝ) : ℝ)) : ℂ) * I) + ((( 5 : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * (-(((Real.log (5 : ℝ) : ℝ) : ℂ) * I)) * Complex.exp (-(((t * Real.log (5 : ℝ) : ℝ)) : ℂ) * I) + ((( 6 : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * (-(((Real.log (6 : ℝ) : ℝ) : ℂ) * I)) * Complex.exp (-(((t * Real.log (6 : ℝ) : ℝ)) : ℂ) * I) + ((( 7 : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * (-(((Real.log (7 : ℝ) : ℝ) : ℂ) * I)) * Complex.exp (-(((t * Real.log (7 : ℝ) : ℝ)) : ℂ) * I) + ((( 8 : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * (-(((Real.log (8 : ℝ) : ℝ) : ℂ) * I)) * Complex.exp (-(((t * Real.log (8 : ℝ) : ℝ)) : ℂ) * I) + ((( 9 : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * (-(((Real.log (9 : ℝ) : ℝ) : ℂ) * I)) * Complex.exp (-(((t * Real.log (9 : ℝ) : ℝ)) : ℂ) * I) + ((( 10 : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * Complex.exp (-(((t * Real.log (10 : ℝ) : ℝ)) : ℂ) * I) * (I * ((-10 / ((((1 / 2 : ℂ) + (t : ℂ) * I)) - 1) ^ 2 + 1 / 120 - (3 * (((1 / 2 : ℂ) + (t : ℂ) * I)) ^ 2 + 6 * (((1 / 2 : ℂ) + (t : ℂ) * I)) + 2) / 720000 + (5 * (((1 / 2 : ℂ) + (t : ℂ) * I)) ^ 4 + 40 * (((1 / 2 : ℂ) + (t : ℂ) * I)) ^ 3 + 105 * (((1 / 2 : ℂ) + (t : ℂ) * I)) ^ 2 + 100 * (((1 / 2 : ℂ) + (t : ℂ) * I)) + 24) / 3024000000 - (7 * (((1 / 2 : ℂ) + (t : ℂ) * I)) ^ 6 + 126 * (((1 / 2 : ℂ) + (t : ℂ) * I)) ^ 5 + 875 * (((1 / 2 : ℂ) + (t : ℂ) * I)) ^ 4 + 2940 * (((1 / 2 : ℂ) + (t : ℂ) * I)) ^ 3 + 4872 * (((1 / 2 : ℂ) + (t : ℂ) * I)) ^ 2 + 3528 * (((1 / 2 : ℂ) + (t : ℂ) * I)) + 720) / 12096000000000) - ((Real.log (10 : ℝ) : ℝ) : ℂ) * (10 / ((((1 / 2 : ℂ) + (t : ℂ) * I)) - 1) + 1 / 2 + (((1 / 2 : ℂ) + (t : ℂ) * I)) / 120 - (((1 / 2 : ℂ) + (t : ℂ) * I)) * ((((1 / 2 : ℂ) + (t : ℂ) * I)) + 1) * ((((1 / 2 : ℂ) + (t : ℂ) * I)) + 2) / 720000 + (((1 / 2 : ℂ) + (t : ℂ) * I)) * ((((1 / 2 : ℂ) + (t : ℂ) * I)) + 1) * ((((1 / 2 : ℂ) + (t : ℂ) * I)) + 2) * ((((1 / 2 : ℂ) + (t : ℂ) * I)) + 3) * ((((1 / 2 : ℂ) + (t : ℂ) * I)) + 4) / 3024000000 - (((1 / 2 : ℂ) + (t : ℂ) * I)) * ((((1 / 2 : ℂ) + (t : ℂ) * I)) + 1) * ((((1 / 2 : ℂ) + (t : ℂ) * I)) + 2) * ((((1 / 2 : ℂ) + (t : ℂ) * I)) + 3) * ((((1 / 2 : ℂ) + (t : ℂ) * I)) + 4) * ((((1 / 2 : ℂ) + (t : ℂ) * I)) + 5) * ((((1 / 2 : ℂ) + (t : ℂ) * I)) + 6) / 12096000000000))))) t := by
  set s : ℂ := (1 / 2 : ℂ) + (t : ℂ) * I with hs
  have hne : s ≠ 1 := by
    intro h
    have := congrArg Complex.re h
    simp [hs] at this
  have hsder : HasDerivAt (fun u : ℝ => ((1 / 2 : ℂ) + (u : ℂ) * I)) I t := by
    have h : HasDerivAt (fun u : ℝ => ((u : ℂ) * I)) I t := by
      have h0 : HasDerivAt (fun u : ℝ => (u : ℂ)) (1 : ℂ) t := by
        simpa using (hasDerivAt_id t).ofReal_comp
      simpa using h0.mul_const I
    have hc := (hasDerivAt_const t (1 / 2 : ℂ)).add h
    exact (hc.congr_deriv (by ring)).congr_of_eventuallyEq
      (Eventually.of_forall (fun u => by simp [Pi.add_apply]))
  have hBcomp : HasDerivAt
      (fun u : ℝ => (10 / ((((1 / 2 : ℂ) + (u : ℂ) * I)) - 1) + 1 / 2 + (((1 / 2 : ℂ) + (u : ℂ) * I)) / 120 - (((1 / 2 : ℂ) + (u : ℂ) * I)) * ((((1 / 2 : ℂ) + (u : ℂ) * I)) + 1) * ((((1 / 2 : ℂ) + (u : ℂ) * I)) + 2) / 720000 + (((1 / 2 : ℂ) + (u : ℂ) * I)) * ((((1 / 2 : ℂ) + (u : ℂ) * I)) + 1) * ((((1 / 2 : ℂ) + (u : ℂ) * I)) + 2) * ((((1 / 2 : ℂ) + (u : ℂ) * I)) + 3) * ((((1 / 2 : ℂ) + (u : ℂ) * I)) + 4) / 3024000000 - (((1 / 2 : ℂ) + (u : ℂ) * I)) * ((((1 / 2 : ℂ) + (u : ℂ) * I)) + 1) * ((((1 / 2 : ℂ) + (u : ℂ) * I)) + 2) * ((((1 / 2 : ℂ) + (u : ℂ) * I)) + 3) * ((((1 / 2 : ℂ) + (u : ℂ) * I)) + 4) * ((((1 / 2 : ℂ) + (u : ℂ) * I)) + 5) * ((((1 / 2 : ℂ) + (u : ℂ) * I)) + 6) / 12096000000000))
      ((-10 / ((((1 / 2 : ℂ) + (t : ℂ) * I)) - 1) ^ 2 + 1 / 120 - (3 * (((1 / 2 : ℂ) + (t : ℂ) * I)) ^ 2 + 6 * (((1 / 2 : ℂ) + (t : ℂ) * I)) + 2) / 720000 + (5 * (((1 / 2 : ℂ) + (t : ℂ) * I)) ^ 4 + 40 * (((1 / 2 : ℂ) + (t : ℂ) * I)) ^ 3 + 105 * (((1 / 2 : ℂ) + (t : ℂ) * I)) ^ 2 + 100 * (((1 / 2 : ℂ) + (t : ℂ) * I)) + 24) / 3024000000 - (7 * (((1 / 2 : ℂ) + (t : ℂ) * I)) ^ 6 + 126 * (((1 / 2 : ℂ) + (t : ℂ) * I)) ^ 5 + 875 * (((1 / 2 : ℂ) + (t : ℂ) * I)) ^ 4 + 2940 * (((1 / 2 : ℂ) + (t : ℂ) * I)) ^ 3 + 4872 * (((1 / 2 : ℂ) + (t : ℂ) * I)) ^ 2 + 3528 * (((1 / 2 : ℂ) + (t : ℂ) * I)) + 720) / 12096000000000) * I) t := by
    have h := (hasDerivAt_Bplan_z4q8x s hne).comp t hsder
    simpa only [Function.comp_def] using h
  have h2 : HasDerivAt (fun u : ℝ => ((( 2 : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * Complex.exp (-(((u * Real.log (2 : ℝ) : ℝ)) : ℂ) * I))
      (((( 2 : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * (-(((Real.log (2 : ℝ) : ℝ) : ℂ) * I)) * Complex.exp (-(((t * Real.log (2 : ℝ) : ℝ)) : ℂ) * I) ) t := by
    have h := (hasDerivAt_exp_term_z4q8x 2 t).const_mul ((( 2 : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ)
    convert h using 1
    ring
  have h3 : HasDerivAt (fun u : ℝ => ((( 3 : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * Complex.exp (-(((u * Real.log (3 : ℝ) : ℝ)) : ℂ) * I))
      (((( 3 : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * (-(((Real.log (3 : ℝ) : ℝ) : ℂ) * I)) * Complex.exp (-(((t * Real.log (3 : ℝ) : ℝ)) : ℂ) * I) ) t := by
    have h := (hasDerivAt_exp_term_z4q8x 3 t).const_mul ((( 3 : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ)
    convert h using 1
    ring
  have h4 : HasDerivAt (fun u : ℝ => ((( 4 : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * Complex.exp (-(((u * Real.log (4 : ℝ) : ℝ)) : ℂ) * I))
      (((( 4 : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * (-(((Real.log (4 : ℝ) : ℝ) : ℂ) * I)) * Complex.exp (-(((t * Real.log (4 : ℝ) : ℝ)) : ℂ) * I) ) t := by
    have h := (hasDerivAt_exp_term_z4q8x 4 t).const_mul ((( 4 : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ)
    convert h using 1
    ring
  have h5 : HasDerivAt (fun u : ℝ => ((( 5 : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * Complex.exp (-(((u * Real.log (5 : ℝ) : ℝ)) : ℂ) * I))
      (((( 5 : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * (-(((Real.log (5 : ℝ) : ℝ) : ℂ) * I)) * Complex.exp (-(((t * Real.log (5 : ℝ) : ℝ)) : ℂ) * I) ) t := by
    have h := (hasDerivAt_exp_term_z4q8x 5 t).const_mul ((( 5 : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ)
    convert h using 1
    ring
  have h6 : HasDerivAt (fun u : ℝ => ((( 6 : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * Complex.exp (-(((u * Real.log (6 : ℝ) : ℝ)) : ℂ) * I))
      (((( 6 : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * (-(((Real.log (6 : ℝ) : ℝ) : ℂ) * I)) * Complex.exp (-(((t * Real.log (6 : ℝ) : ℝ)) : ℂ) * I) ) t := by
    have h := (hasDerivAt_exp_term_z4q8x 6 t).const_mul ((( 6 : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ)
    convert h using 1
    ring
  have h7 : HasDerivAt (fun u : ℝ => ((( 7 : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * Complex.exp (-(((u * Real.log (7 : ℝ) : ℝ)) : ℂ) * I))
      (((( 7 : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * (-(((Real.log (7 : ℝ) : ℝ) : ℂ) * I)) * Complex.exp (-(((t * Real.log (7 : ℝ) : ℝ)) : ℂ) * I) ) t := by
    have h := (hasDerivAt_exp_term_z4q8x 7 t).const_mul ((( 7 : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ)
    convert h using 1
    ring
  have h8 : HasDerivAt (fun u : ℝ => ((( 8 : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * Complex.exp (-(((u * Real.log (8 : ℝ) : ℝ)) : ℂ) * I))
      (((( 8 : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * (-(((Real.log (8 : ℝ) : ℝ) : ℂ) * I)) * Complex.exp (-(((t * Real.log (8 : ℝ) : ℝ)) : ℂ) * I) ) t := by
    have h := (hasDerivAt_exp_term_z4q8x 8 t).const_mul ((( 8 : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ)
    convert h using 1
    ring
  have h9 : HasDerivAt (fun u : ℝ => ((( 9 : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * Complex.exp (-(((u * Real.log (9 : ℝ) : ℝ)) : ℂ) * I))
      (((( 9 : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * (-(((Real.log (9 : ℝ) : ℝ) : ℂ) * I)) * Complex.exp (-(((t * Real.log (9 : ℝ) : ℝ)) : ℂ) * I) ) t := by
    have h := (hasDerivAt_exp_term_z4q8x 9 t).const_mul ((( 9 : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ)
    convert h using 1
    ring
  have hterm10 : HasDerivAt
      (fun u : ℝ => ((( 10 : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * Complex.exp (-(((u * Real.log (10 : ℝ) : ℝ)) : ℂ) * I))
      (((( 10 : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * (-(((Real.log (10 : ℝ) : ℝ) : ℂ) * I)) * Complex.exp (-(((t * Real.log (10 : ℝ) : ℝ)) : ℂ) * I)) t := by
    have h := (hasDerivAt_exp_term_z4q8x 10 t).const_mul ((( 10 : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ)
    convert h using 1
    ring
  have hprod := hterm10.mul hBcomp
  have hfull := (((((((((h2.add h3).add h4).add h5).add h6).add h7).add h8).add h9)).add (hasDerivAt_const t (1 : ℂ))).add hprod
  convert hfull using 1
  all_goals first
    | (funext u; simp only [Pi.add_apply, Pi.mul_apply]; ring)
    | (try simp only [Pi.add_apply, Pi.mul_apply, hs]; ring_nf; try simp only [Complex.I_sq, Complex.I_mul_I]; try ring)
/-- A squared imaginary unit factor: `(-(z I)) * (-(z I)) = -(z^2)`. -/
private lemma neg_mul_I_sq_z4q8x (z : ℂ) : (-(z * I)) * (-(z * I)) = -(z ^ 2) := by
  rw [neg_mul_neg]
  have h : (z * I) * (z * I) = z ^ 2 * (I * I) := by ring
  rw [h, Complex.I_mul_I]
  ring
/-- Derivative of `A'`. -/
private lemma hasDerivAt_Aderiv_z4q8x (t : ℝ) :
    HasDerivAt
      (fun u : ℝ => (((( 2 : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * (-(((Real.log (2 : ℝ) : ℝ) : ℂ) * I)) * Complex.exp (-(((u * Real.log (2 : ℝ) : ℝ)) : ℂ) * I) + ((( 3 : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * (-(((Real.log (3 : ℝ) : ℝ) : ℂ) * I)) * Complex.exp (-(((u * Real.log (3 : ℝ) : ℝ)) : ℂ) * I) + ((( 4 : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * (-(((Real.log (4 : ℝ) : ℝ) : ℂ) * I)) * Complex.exp (-(((u * Real.log (4 : ℝ) : ℝ)) : ℂ) * I) + ((( 5 : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * (-(((Real.log (5 : ℝ) : ℝ) : ℂ) * I)) * Complex.exp (-(((u * Real.log (5 : ℝ) : ℝ)) : ℂ) * I) + ((( 6 : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * (-(((Real.log (6 : ℝ) : ℝ) : ℂ) * I)) * Complex.exp (-(((u * Real.log (6 : ℝ) : ℝ)) : ℂ) * I) + ((( 7 : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * (-(((Real.log (7 : ℝ) : ℝ) : ℂ) * I)) * Complex.exp (-(((u * Real.log (7 : ℝ) : ℝ)) : ℂ) * I) + ((( 8 : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * (-(((Real.log (8 : ℝ) : ℝ) : ℂ) * I)) * Complex.exp (-(((u * Real.log (8 : ℝ) : ℝ)) : ℂ) * I) + ((( 9 : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * (-(((Real.log (9 : ℝ) : ℝ) : ℂ) * I)) * Complex.exp (-(((u * Real.log (9 : ℝ) : ℝ)) : ℂ) * I) + ((( 10 : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * Complex.exp (-(((u * Real.log (10 : ℝ) : ℝ)) : ℂ) * I) * (I * ((-10 / ((((1 / 2 : ℂ) + (u : ℂ) * I)) - 1) ^ 2 + 1 / 120 - (3 * (((1 / 2 : ℂ) + (u : ℂ) * I)) ^ 2 + 6 * (((1 / 2 : ℂ) + (u : ℂ) * I)) + 2) / 720000 + (5 * (((1 / 2 : ℂ) + (u : ℂ) * I)) ^ 4 + 40 * (((1 / 2 : ℂ) + (u : ℂ) * I)) ^ 3 + 105 * (((1 / 2 : ℂ) + (u : ℂ) * I)) ^ 2 + 100 * (((1 / 2 : ℂ) + (u : ℂ) * I)) + 24) / 3024000000 - (7 * (((1 / 2 : ℂ) + (u : ℂ) * I)) ^ 6 + 126 * (((1 / 2 : ℂ) + (u : ℂ) * I)) ^ 5 + 875 * (((1 / 2 : ℂ) + (u : ℂ) * I)) ^ 4 + 2940 * (((1 / 2 : ℂ) + (u : ℂ) * I)) ^ 3 + 4872 * (((1 / 2 : ℂ) + (u : ℂ) * I)) ^ 2 + 3528 * (((1 / 2 : ℂ) + (u : ℂ) * I)) + 720) / 12096000000000) - ((Real.log (10 : ℝ) : ℝ) : ℂ) * (10 / ((((1 / 2 : ℂ) + (u : ℂ) * I)) - 1) + 1 / 2 + (((1 / 2 : ℂ) + (u : ℂ) * I)) / 120 - (((1 / 2 : ℂ) + (u : ℂ) * I)) * ((((1 / 2 : ℂ) + (u : ℂ) * I)) + 1) * ((((1 / 2 : ℂ) + (u : ℂ) * I)) + 2) / 720000 + (((1 / 2 : ℂ) + (u : ℂ) * I)) * ((((1 / 2 : ℂ) + (u : ℂ) * I)) + 1) * ((((1 / 2 : ℂ) + (u : ℂ) * I)) + 2) * ((((1 / 2 : ℂ) + (u : ℂ) * I)) + 3) * ((((1 / 2 : ℂ) + (u : ℂ) * I)) + 4) / 3024000000 - (((1 / 2 : ℂ) + (u : ℂ) * I)) * ((((1 / 2 : ℂ) + (u : ℂ) * I)) + 1) * ((((1 / 2 : ℂ) + (u : ℂ) * I)) + 2) * ((((1 / 2 : ℂ) + (u : ℂ) * I)) + 3) * ((((1 / 2 : ℂ) + (u : ℂ) * I)) + 4) * ((((1 / 2 : ℂ) + (u : ℂ) * I)) + 5) * ((((1 / 2 : ℂ) + (u : ℂ) * I)) + 6) / 12096000000000)))))
      ((- (((( 2 : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * (((Real.log (2 : ℝ) : ℝ) : ℂ) ^ 2) * Complex.exp (-(((t * Real.log (2 : ℝ) : ℝ)) : ℂ) * I)) + - (((( 3 : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * (((Real.log (3 : ℝ) : ℝ) : ℂ) ^ 2) * Complex.exp (-(((t * Real.log (3 : ℝ) : ℝ)) : ℂ) * I)) + - (((( 4 : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * (((Real.log (4 : ℝ) : ℝ) : ℂ) ^ 2) * Complex.exp (-(((t * Real.log (4 : ℝ) : ℝ)) : ℂ) * I)) + - (((( 5 : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * (((Real.log (5 : ℝ) : ℝ) : ℂ) ^ 2) * Complex.exp (-(((t * Real.log (5 : ℝ) : ℝ)) : ℂ) * I)) + - (((( 6 : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * (((Real.log (6 : ℝ) : ℝ) : ℂ) ^ 2) * Complex.exp (-(((t * Real.log (6 : ℝ) : ℝ)) : ℂ) * I)) + - (((( 7 : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * (((Real.log (7 : ℝ) : ℝ) : ℂ) ^ 2) * Complex.exp (-(((t * Real.log (7 : ℝ) : ℝ)) : ℂ) * I)) + - (((( 8 : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * (((Real.log (8 : ℝ) : ℝ) : ℂ) ^ 2) * Complex.exp (-(((t * Real.log (8 : ℝ) : ℝ)) : ℂ) * I)) + - (((( 9 : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * (((Real.log (9 : ℝ) : ℝ) : ℂ) ^ 2) * Complex.exp (-(((t * Real.log (9 : ℝ) : ℝ)) : ℂ) * I)) + ((( 10 : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * Complex.exp (-(((t * Real.log (10 : ℝ) : ℝ)) : ℂ) * I) * (-(20 / ((((1 / 2 : ℂ) + (t : ℂ) * I)) - 1) ^ 3 - (6 * (((1 / 2 : ℂ) + (t : ℂ) * I)) + 6) / 720000 + (20 * (((1 / 2 : ℂ) + (t : ℂ) * I)) ^ 3 + 120 * (((1 / 2 : ℂ) + (t : ℂ) * I)) ^ 2 + 210 * (((1 / 2 : ℂ) + (t : ℂ) * I)) + 100) / 3024000000 - (42 * (((1 / 2 : ℂ) + (t : ℂ) * I)) ^ 5 + 630 * (((1 / 2 : ℂ) + (t : ℂ) * I)) ^ 4 + 3500 * (((1 / 2 : ℂ) + (t : ℂ) * I)) ^ 3 + 8820 * (((1 / 2 : ℂ) + (t : ℂ) * I)) ^ 2 + 9744 * (((1 / 2 : ℂ) + (t : ℂ) * I)) + 3528) / 12096000000000) + 2 * ((Real.log (10 : ℝ) : ℝ) : ℂ) * (-10 / ((((1 / 2 : ℂ) + (t : ℂ) * I)) - 1) ^ 2 + 1 / 120 - (3 * (((1 / 2 : ℂ) + (t : ℂ) * I)) ^ 2 + 6 * (((1 / 2 : ℂ) + (t : ℂ) * I)) + 2) / 720000 + (5 * (((1 / 2 : ℂ) + (t : ℂ) * I)) ^ 4 + 40 * (((1 / 2 : ℂ) + (t : ℂ) * I)) ^ 3 + 105 * (((1 / 2 : ℂ) + (t : ℂ) * I)) ^ 2 + 100 * (((1 / 2 : ℂ) + (t : ℂ) * I)) + 24) / 3024000000 - (7 * (((1 / 2 : ℂ) + (t : ℂ) * I)) ^ 6 + 126 * (((1 / 2 : ℂ) + (t : ℂ) * I)) ^ 5 + 875 * (((1 / 2 : ℂ) + (t : ℂ) * I)) ^ 4 + 2940 * (((1 / 2 : ℂ) + (t : ℂ) * I)) ^ 3 + 4872 * (((1 / 2 : ℂ) + (t : ℂ) * I)) ^ 2 + 3528 * (((1 / 2 : ℂ) + (t : ℂ) * I)) + 720) / 12096000000000) - (((Real.log (10 : ℝ) : ℝ) : ℂ) ^ 2) * (10 / ((((1 / 2 : ℂ) + (t : ℂ) * I)) - 1) + 1 / 2 + (((1 / 2 : ℂ) + (t : ℂ) * I)) / 120 - (((1 / 2 : ℂ) + (t : ℂ) * I)) * ((((1 / 2 : ℂ) + (t : ℂ) * I)) + 1) * ((((1 / 2 : ℂ) + (t : ℂ) * I)) + 2) / 720000 + (((1 / 2 : ℂ) + (t : ℂ) * I)) * ((((1 / 2 : ℂ) + (t : ℂ) * I)) + 1) * ((((1 / 2 : ℂ) + (t : ℂ) * I)) + 2) * ((((1 / 2 : ℂ) + (t : ℂ) * I)) + 3) * ((((1 / 2 : ℂ) + (t : ℂ) * I)) + 4) / 3024000000 - (((1 / 2 : ℂ) + (t : ℂ) * I)) * ((((1 / 2 : ℂ) + (t : ℂ) * I)) + 1) * ((((1 / 2 : ℂ) + (t : ℂ) * I)) + 2) * ((((1 / 2 : ℂ) + (t : ℂ) * I)) + 3) * ((((1 / 2 : ℂ) + (t : ℂ) * I)) + 4) * ((((1 / 2 : ℂ) + (t : ℂ) * I)) + 5) * ((((1 / 2 : ℂ) + (t : ℂ) * I)) + 6) / 12096000000000)))) t := by
  set s : ℂ := (1 / 2 : ℂ) + (t : ℂ) * I with hs
  have hne : s ≠ 1 := by
    intro h
    have := congrArg Complex.re h
    simp [hs] at this
  have hsder : HasDerivAt (fun u : ℝ => ((1 / 2 : ℂ) + (u : ℂ) * I)) I t := by
    have h : HasDerivAt (fun u : ℝ => ((u : ℂ) * I)) I t := by
      have h0 : HasDerivAt (fun u : ℝ => (u : ℂ)) (1 : ℂ) t := by
        simpa using (hasDerivAt_id t).ofReal_comp
      simpa using h0.mul_const I
    have hc := (hasDerivAt_const t (1 / 2 : ℂ)).add h
    exact (hc.congr_deriv (by ring)).congr_of_eventuallyEq
      (Eventually.of_forall (fun u => by simp [Pi.add_apply]))
  have hBpcomp : HasDerivAt (fun u : ℝ => (-10 / ((((1 / 2 : ℂ) + (u : ℂ) * I)) - 1) ^ 2 + 1 / 120 - (3 * (((1 / 2 : ℂ) + (u : ℂ) * I)) ^ 2 + 6 * (((1 / 2 : ℂ) + (u : ℂ) * I)) + 2) / 720000 + (5 * (((1 / 2 : ℂ) + (u : ℂ) * I)) ^ 4 + 40 * (((1 / 2 : ℂ) + (u : ℂ) * I)) ^ 3 + 105 * (((1 / 2 : ℂ) + (u : ℂ) * I)) ^ 2 + 100 * (((1 / 2 : ℂ) + (u : ℂ) * I)) + 24) / 3024000000 - (7 * (((1 / 2 : ℂ) + (u : ℂ) * I)) ^ 6 + 126 * (((1 / 2 : ℂ) + (u : ℂ) * I)) ^ 5 + 875 * (((1 / 2 : ℂ) + (u : ℂ) * I)) ^ 4 + 2940 * (((1 / 2 : ℂ) + (u : ℂ) * I)) ^ 3 + 4872 * (((1 / 2 : ℂ) + (u : ℂ) * I)) ^ 2 + 3528 * (((1 / 2 : ℂ) + (u : ℂ) * I)) + 720) / 12096000000000)) ((20 / ((((1 / 2 : ℂ) + (t : ℂ) * I)) - 1) ^ 3 - (6 * (((1 / 2 : ℂ) + (t : ℂ) * I)) + 6) / 720000 + (20 * (((1 / 2 : ℂ) + (t : ℂ) * I)) ^ 3 + 120 * (((1 / 2 : ℂ) + (t : ℂ) * I)) ^ 2 + 210 * (((1 / 2 : ℂ) + (t : ℂ) * I)) + 100) / 3024000000 - (42 * (((1 / 2 : ℂ) + (t : ℂ) * I)) ^ 5 + 630 * (((1 / 2 : ℂ) + (t : ℂ) * I)) ^ 4 + 3500 * (((1 / 2 : ℂ) + (t : ℂ) * I)) ^ 3 + 8820 * (((1 / 2 : ℂ) + (t : ℂ) * I)) ^ 2 + 9744 * (((1 / 2 : ℂ) + (t : ℂ) * I)) + 3528) / 12096000000000) * I) t := by
    have h := (hasDerivAt_Bplan'_z4q8x s hne).comp t hsder
    simpa only [Function.comp_def] using h
  have hBscomp : HasDerivAt (fun u : ℝ => (10 / ((((1 / 2 : ℂ) + (u : ℂ) * I)) - 1) + 1 / 2 + (((1 / 2 : ℂ) + (u : ℂ) * I)) / 120 - (((1 / 2 : ℂ) + (u : ℂ) * I)) * ((((1 / 2 : ℂ) + (u : ℂ) * I)) + 1) * ((((1 / 2 : ℂ) + (u : ℂ) * I)) + 2) / 720000 + (((1 / 2 : ℂ) + (u : ℂ) * I)) * ((((1 / 2 : ℂ) + (u : ℂ) * I)) + 1) * ((((1 / 2 : ℂ) + (u : ℂ) * I)) + 2) * ((((1 / 2 : ℂ) + (u : ℂ) * I)) + 3) * ((((1 / 2 : ℂ) + (u : ℂ) * I)) + 4) / 3024000000 - (((1 / 2 : ℂ) + (u : ℂ) * I)) * ((((1 / 2 : ℂ) + (u : ℂ) * I)) + 1) * ((((1 / 2 : ℂ) + (u : ℂ) * I)) + 2) * ((((1 / 2 : ℂ) + (u : ℂ) * I)) + 3) * ((((1 / 2 : ℂ) + (u : ℂ) * I)) + 4) * ((((1 / 2 : ℂ) + (u : ℂ) * I)) + 5) * ((((1 / 2 : ℂ) + (u : ℂ) * I)) + 6) / 12096000000000)) ((-10 / ((((1 / 2 : ℂ) + (t : ℂ) * I)) - 1) ^ 2 + 1 / 120 - (3 * (((1 / 2 : ℂ) + (t : ℂ) * I)) ^ 2 + 6 * (((1 / 2 : ℂ) + (t : ℂ) * I)) + 2) / 720000 + (5 * (((1 / 2 : ℂ) + (t : ℂ) * I)) ^ 4 + 40 * (((1 / 2 : ℂ) + (t : ℂ) * I)) ^ 3 + 105 * (((1 / 2 : ℂ) + (t : ℂ) * I)) ^ 2 + 100 * (((1 / 2 : ℂ) + (t : ℂ) * I)) + 24) / 3024000000 - (7 * (((1 / 2 : ℂ) + (t : ℂ) * I)) ^ 6 + 126 * (((1 / 2 : ℂ) + (t : ℂ) * I)) ^ 5 + 875 * (((1 / 2 : ℂ) + (t : ℂ) * I)) ^ 4 + 2940 * (((1 / 2 : ℂ) + (t : ℂ) * I)) ^ 3 + 4872 * (((1 / 2 : ℂ) + (t : ℂ) * I)) ^ 2 + 3528 * (((1 / 2 : ℂ) + (t : ℂ) * I)) + 720) / 12096000000000) * I) t := by
    have h := (hasDerivAt_Bplan_z4q8x s hne).comp t hsder
    simpa only [Function.comp_def] using h
  have hDcomp : HasDerivAt
      (fun u : ℝ => I * ((-10 / ((((1 / 2 : ℂ) + (u : ℂ) * I)) - 1) ^ 2 + 1 / 120 - (3 * (((1 / 2 : ℂ) + (u : ℂ) * I)) ^ 2 + 6 * (((1 / 2 : ℂ) + (u : ℂ) * I)) + 2) / 720000 + (5 * (((1 / 2 : ℂ) + (u : ℂ) * I)) ^ 4 + 40 * (((1 / 2 : ℂ) + (u : ℂ) * I)) ^ 3 + 105 * (((1 / 2 : ℂ) + (u : ℂ) * I)) ^ 2 + 100 * (((1 / 2 : ℂ) + (u : ℂ) * I)) + 24) / 3024000000 - (7 * (((1 / 2 : ℂ) + (u : ℂ) * I)) ^ 6 + 126 * (((1 / 2 : ℂ) + (u : ℂ) * I)) ^ 5 + 875 * (((1 / 2 : ℂ) + (u : ℂ) * I)) ^ 4 + 2940 * (((1 / 2 : ℂ) + (u : ℂ) * I)) ^ 3 + 4872 * (((1 / 2 : ℂ) + (u : ℂ) * I)) ^ 2 + 3528 * (((1 / 2 : ℂ) + (u : ℂ) * I)) + 720) / 12096000000000) - ((Real.log (10 : ℝ) : ℝ) : ℂ) * (10 / ((((1 / 2 : ℂ) + (u : ℂ) * I)) - 1) + 1 / 2 + (((1 / 2 : ℂ) + (u : ℂ) * I)) / 120 - (((1 / 2 : ℂ) + (u : ℂ) * I)) * ((((1 / 2 : ℂ) + (u : ℂ) * I)) + 1) * ((((1 / 2 : ℂ) + (u : ℂ) * I)) + 2) / 720000 + (((1 / 2 : ℂ) + (u : ℂ) * I)) * ((((1 / 2 : ℂ) + (u : ℂ) * I)) + 1) * ((((1 / 2 : ℂ) + (u : ℂ) * I)) + 2) * ((((1 / 2 : ℂ) + (u : ℂ) * I)) + 3) * ((((1 / 2 : ℂ) + (u : ℂ) * I)) + 4) / 3024000000 - (((1 / 2 : ℂ) + (u : ℂ) * I)) * ((((1 / 2 : ℂ) + (u : ℂ) * I)) + 1) * ((((1 / 2 : ℂ) + (u : ℂ) * I)) + 2) * ((((1 / 2 : ℂ) + (u : ℂ) * I)) + 3) * ((((1 / 2 : ℂ) + (u : ℂ) * I)) + 4) * ((((1 / 2 : ℂ) + (u : ℂ) * I)) + 5) * ((((1 / 2 : ℂ) + (u : ℂ) * I)) + 6) / 12096000000000)))
      (I * ((20 / ((((1 / 2 : ℂ) + (t : ℂ) * I)) - 1) ^ 3 - (6 * (((1 / 2 : ℂ) + (t : ℂ) * I)) + 6) / 720000 + (20 * (((1 / 2 : ℂ) + (t : ℂ) * I)) ^ 3 + 120 * (((1 / 2 : ℂ) + (t : ℂ) * I)) ^ 2 + 210 * (((1 / 2 : ℂ) + (t : ℂ) * I)) + 100) / 3024000000 - (42 * (((1 / 2 : ℂ) + (t : ℂ) * I)) ^ 5 + 630 * (((1 / 2 : ℂ) + (t : ℂ) * I)) ^ 4 + 3500 * (((1 / 2 : ℂ) + (t : ℂ) * I)) ^ 3 + 8820 * (((1 / 2 : ℂ) + (t : ℂ) * I)) ^ 2 + 9744 * (((1 / 2 : ℂ) + (t : ℂ) * I)) + 3528) / 12096000000000) * I - ((Real.log (10 : ℝ) : ℝ) : ℂ) * ((-10 / ((((1 / 2 : ℂ) + (t : ℂ) * I)) - 1) ^ 2 + 1 / 120 - (3 * (((1 / 2 : ℂ) + (t : ℂ) * I)) ^ 2 + 6 * (((1 / 2 : ℂ) + (t : ℂ) * I)) + 2) / 720000 + (5 * (((1 / 2 : ℂ) + (t : ℂ) * I)) ^ 4 + 40 * (((1 / 2 : ℂ) + (t : ℂ) * I)) ^ 3 + 105 * (((1 / 2 : ℂ) + (t : ℂ) * I)) ^ 2 + 100 * (((1 / 2 : ℂ) + (t : ℂ) * I)) + 24) / 3024000000 - (7 * (((1 / 2 : ℂ) + (t : ℂ) * I)) ^ 6 + 126 * (((1 / 2 : ℂ) + (t : ℂ) * I)) ^ 5 + 875 * (((1 / 2 : ℂ) + (t : ℂ) * I)) ^ 4 + 2940 * (((1 / 2 : ℂ) + (t : ℂ) * I)) ^ 3 + 4872 * (((1 / 2 : ℂ) + (t : ℂ) * I)) ^ 2 + 3528 * (((1 / 2 : ℂ) + (t : ℂ) * I)) + 720) / 12096000000000) * I))) t := by
    have h := (hBpcomp.sub (hBscomp.const_mul ((Real.log (10 : ℝ) : ℝ) : ℂ))).const_mul I
    convert h using 1 <;> (simp [Pi.sub_apply, Pi.mul_apply]; ring)
  have hterm10 : HasDerivAt
      (fun u : ℝ => ((( 10 : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * Complex.exp (-(((u * Real.log (10 : ℝ) : ℝ)) : ℂ) * I))
      (((( 10 : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * (-(((Real.log (10 : ℝ) : ℝ) : ℂ) * I) * Complex.exp (-(((t * Real.log (10 : ℝ) : ℝ)) : ℂ) * I))) t := by
    have h := (hasDerivAt_exp_term_z4q8x 10 t).const_mul ((( 10 : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ)
    convert h using 1
    ring
  have hprod := hterm10.mul hDcomp
  have h2 : HasDerivAt (fun u : ℝ => ((( 2 : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * (-(((Real.log (2 : ℝ) : ℝ) : ℂ) * I)) * Complex.exp (-(((u * Real.log (2 : ℝ) : ℝ)) : ℂ) * I))
      (((( 2 : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * (-(((Real.log (2 : ℝ) : ℝ) : ℂ) * I)) * (-(((Real.log (2 : ℝ) : ℝ) : ℂ) * I)) * Complex.exp (-(((t * Real.log (2 : ℝ) : ℝ)) : ℂ) * I)) t := by
    have h := (hasDerivAt_exp_term_z4q8x 2 t).const_mul (((( 2 : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * (-(((Real.log (2 : ℝ) : ℝ) : ℂ) * I)))
    convert h using 1
    ring
  have h3 : HasDerivAt (fun u : ℝ => ((( 3 : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * (-(((Real.log (3 : ℝ) : ℝ) : ℂ) * I)) * Complex.exp (-(((u * Real.log (3 : ℝ) : ℝ)) : ℂ) * I))
      (((( 3 : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * (-(((Real.log (3 : ℝ) : ℝ) : ℂ) * I)) * (-(((Real.log (3 : ℝ) : ℝ) : ℂ) * I)) * Complex.exp (-(((t * Real.log (3 : ℝ) : ℝ)) : ℂ) * I)) t := by
    have h := (hasDerivAt_exp_term_z4q8x 3 t).const_mul (((( 3 : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * (-(((Real.log (3 : ℝ) : ℝ) : ℂ) * I)))
    convert h using 1
    ring
  have h4 : HasDerivAt (fun u : ℝ => ((( 4 : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * (-(((Real.log (4 : ℝ) : ℝ) : ℂ) * I)) * Complex.exp (-(((u * Real.log (4 : ℝ) : ℝ)) : ℂ) * I))
      (((( 4 : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * (-(((Real.log (4 : ℝ) : ℝ) : ℂ) * I)) * (-(((Real.log (4 : ℝ) : ℝ) : ℂ) * I)) * Complex.exp (-(((t * Real.log (4 : ℝ) : ℝ)) : ℂ) * I)) t := by
    have h := (hasDerivAt_exp_term_z4q8x 4 t).const_mul (((( 4 : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * (-(((Real.log (4 : ℝ) : ℝ) : ℂ) * I)))
    convert h using 1
    ring
  have h5 : HasDerivAt (fun u : ℝ => ((( 5 : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * (-(((Real.log (5 : ℝ) : ℝ) : ℂ) * I)) * Complex.exp (-(((u * Real.log (5 : ℝ) : ℝ)) : ℂ) * I))
      (((( 5 : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * (-(((Real.log (5 : ℝ) : ℝ) : ℂ) * I)) * (-(((Real.log (5 : ℝ) : ℝ) : ℂ) * I)) * Complex.exp (-(((t * Real.log (5 : ℝ) : ℝ)) : ℂ) * I)) t := by
    have h := (hasDerivAt_exp_term_z4q8x 5 t).const_mul (((( 5 : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * (-(((Real.log (5 : ℝ) : ℝ) : ℂ) * I)))
    convert h using 1
    ring
  have h6 : HasDerivAt (fun u : ℝ => ((( 6 : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * (-(((Real.log (6 : ℝ) : ℝ) : ℂ) * I)) * Complex.exp (-(((u * Real.log (6 : ℝ) : ℝ)) : ℂ) * I))
      (((( 6 : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * (-(((Real.log (6 : ℝ) : ℝ) : ℂ) * I)) * (-(((Real.log (6 : ℝ) : ℝ) : ℂ) * I)) * Complex.exp (-(((t * Real.log (6 : ℝ) : ℝ)) : ℂ) * I)) t := by
    have h := (hasDerivAt_exp_term_z4q8x 6 t).const_mul (((( 6 : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * (-(((Real.log (6 : ℝ) : ℝ) : ℂ) * I)))
    convert h using 1
    ring
  have h7 : HasDerivAt (fun u : ℝ => ((( 7 : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * (-(((Real.log (7 : ℝ) : ℝ) : ℂ) * I)) * Complex.exp (-(((u * Real.log (7 : ℝ) : ℝ)) : ℂ) * I))
      (((( 7 : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * (-(((Real.log (7 : ℝ) : ℝ) : ℂ) * I)) * (-(((Real.log (7 : ℝ) : ℝ) : ℂ) * I)) * Complex.exp (-(((t * Real.log (7 : ℝ) : ℝ)) : ℂ) * I)) t := by
    have h := (hasDerivAt_exp_term_z4q8x 7 t).const_mul (((( 7 : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * (-(((Real.log (7 : ℝ) : ℝ) : ℂ) * I)))
    convert h using 1
    ring
  have h8 : HasDerivAt (fun u : ℝ => ((( 8 : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * (-(((Real.log (8 : ℝ) : ℝ) : ℂ) * I)) * Complex.exp (-(((u * Real.log (8 : ℝ) : ℝ)) : ℂ) * I))
      (((( 8 : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * (-(((Real.log (8 : ℝ) : ℝ) : ℂ) * I)) * (-(((Real.log (8 : ℝ) : ℝ) : ℂ) * I)) * Complex.exp (-(((t * Real.log (8 : ℝ) : ℝ)) : ℂ) * I)) t := by
    have h := (hasDerivAt_exp_term_z4q8x 8 t).const_mul (((( 8 : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * (-(((Real.log (8 : ℝ) : ℝ) : ℂ) * I)))
    convert h using 1
    ring
  have h9 : HasDerivAt (fun u : ℝ => ((( 9 : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * (-(((Real.log (9 : ℝ) : ℝ) : ℂ) * I)) * Complex.exp (-(((u * Real.log (9 : ℝ) : ℝ)) : ℂ) * I))
      (((( 9 : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * (-(((Real.log (9 : ℝ) : ℝ) : ℂ) * I)) * (-(((Real.log (9 : ℝ) : ℝ) : ℂ) * I)) * Complex.exp (-(((t * Real.log (9 : ℝ) : ℝ)) : ℂ) * I)) t := by
    have h := (hasDerivAt_exp_term_z4q8x 9 t).const_mul (((( 9 : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * (-(((Real.log (9 : ℝ) : ℝ) : ℂ) * I)))
    convert h using 1
    ring
  have hsum := ((((((((h2.add h3).add h4).add h5).add h6).add h7).add h8).add h9)).add hprod
  convert hsum using 1
  simp only [Pi.add_apply, Pi.mul_apply, hs]
  have hne' : (1 / 2 : ℂ) + (t : ℂ) * I - 1 ≠ 0 := by
    rw [← hs]; exact sub_ne_zero.mpr hne
  field_simp [hne']
  ring_nf
  simp
  try ring
/-- On `[14, 20]`, `‖s + k‖ ≤ 22` for `k ≤ 8`, `s = 1/2 + it`. -/
private lemma norm_s_add_le_22_z4q8x (t : ℝ) (ht0 : 0 ≤ t) (ht : t ≤ 20)
    (k : ℕ) (hk : k ≤ 8) :
    ‖((1 / 2 : ℂ) + (t : ℂ) * I + (k : ℂ))‖ ≤ 22 := by
  have hkR : (k : ℝ) ≤ 8 := by exact_mod_cast hk
  apply (sq_le_sq₀ (norm_nonneg _) (by norm_num : (0 : ℝ) ≤ 22)).mp
  rw [Complex.sq_norm, Complex.normSq_apply]
  have hc : (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) := by norm_num
  rw [hc]
  simp only [Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.natCast_re, Complex.natCast_im, Complex.mul_re, Complex.mul_im, Complex.I_re,
    Complex.I_im, mul_zero, mul_one, sub_zero, add_zero, zero_add, zero_mul]
  nlinarith [mul_nonneg (sub_nonneg.mpr hkR) (show 0 ≤ 9 + (k : ℝ) by positivity),
    mul_nonneg (sub_nonneg.mpr ht) (show 0 ≤ 20 + t by linarith)]
/-- On `t ≥ 14`, `‖s - 1‖ ≥ 14`, `s = 1/2 + it`. -/
private lemma norm_s_sub_one_ge_14_z4q8x {t : ℝ} (ht : 14 ≤ t) :
    14 ≤ ‖((1 / 2 : ℂ) + (t : ℂ) * I - 1)‖ := by
  have h := Complex.abs_im_le_norm (((1 / 2 : ℂ) + (t : ℂ) * I - 1))
  have him : (((1 / 2 : ℂ) + (t : ℂ) * I - 1)).im = t := by simp
  rw [him, abs_of_nonneg (by linarith)] at h
  linarith
/-- A five-term alternating norm bound. -/
private lemma norm_alt5_z4q8x (a b c d e : ℂ) (A B C D E : ℝ)
    (ha : ‖a‖ ≤ A) (hb : ‖b‖ ≤ B) (hc : ‖c‖ ≤ C) (hd : ‖d‖ ≤ D) (he : ‖e‖ ≤ E)
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hC : 0 ≤ C) (hD : 0 ≤ D) (hE : 0 ≤ E) :
    ‖a + b - c + d - e‖ ≤ A + B + C + D + E := by
  have h1 : ‖a + b - c + d - e‖ ≤ ‖a + b - c + d‖ + ‖e‖ := by
    have := norm_sub_le (a + b - c + d) e
    exact this
  have h2 : ‖a + b - c + d‖ ≤ ‖a + b - c‖ + ‖d‖ := norm_add_le _ _
  have h3 : ‖a + b - c‖ ≤ ‖a + b‖ + ‖c‖ := by
    have := norm_sub_le (a + b) c; exact this
  have h4 : ‖a + b‖ ≤ ‖a‖ + ‖b‖ := norm_add_le _ _
  linarith
/-- `‖B_plan(s)‖ ≤ 7/4` on `[14, 20]`. -/
private lemma norm_Bplan_le_z4q8x {t : ℝ} (ht0 : 14 ≤ t) (ht : t ≤ 20) :
    ‖10 / (((1 / 2 : ℂ) + (t : ℂ) * I) - 1) + 1 / 2 + ((1 / 2 : ℂ) + (t : ℂ) * I) / 120 -
      ((1 / 2 : ℂ) + (t : ℂ) * I) * (((1 / 2 : ℂ) + (t : ℂ) * I) + 1) *
        (((1 / 2 : ℂ) + (t : ℂ) * I) + 2) / 720000 +
      ((1 / 2 : ℂ) + (t : ℂ) * I) * (((1 / 2 : ℂ) + (t : ℂ) * I) + 1) *
        (((1 / 2 : ℂ) + (t : ℂ) * I) + 2) * (((1 / 2 : ℂ) + (t : ℂ) * I) + 3) *
        (((1 / 2 : ℂ) + (t : ℂ) * I) + 4) / 3024000000 -
      ((1 / 2 : ℂ) + (t : ℂ) * I) * (((1 / 2 : ℂ) + (t : ℂ) * I) + 1) *
        (((1 / 2 : ℂ) + (t : ℂ) * I) + 2) * (((1 / 2 : ℂ) + (t : ℂ) * I) + 3) *
        (((1 / 2 : ℂ) + (t : ℂ) * I) + 4) * (((1 / 2 : ℂ) + (t : ℂ) * I) + 5) *
        (((1 / 2 : ℂ) + (t : ℂ) * I) + 6) / 12096000000000‖ ≤ 7 / 4 := by
  set s : ℂ := (1 / 2 : ℂ) + (t : ℂ) * I with hs
  have ht0' : 0 ≤ t := by linarith
  have hge := norm_s_sub_one_ge_14_z4q8x ht0
  have h0 : ‖s‖ ≤ 22 := by simpa [hs] using norm_s_add_le_22_z4q8x t ht0' ht 0 (by decide)
  have h1 : ‖s + 1‖ ≤ 22 := by
    have := norm_s_add_le_22_z4q8x t ht0' ht 1 (by decide)
    simpa [hs] using this
  have h2 : ‖s + 2‖ ≤ 22 := by
    have := norm_s_add_le_22_z4q8x t ht0' ht 2 (by decide)
    simpa [hs] using this
  have h3 : ‖s + 3‖ ≤ 22 := by
    have := norm_s_add_le_22_z4q8x t ht0' ht 3 (by decide)
    simpa [hs] using this
  have h4 : ‖s + 4‖ ≤ 22 := by
    have := norm_s_add_le_22_z4q8x t ht0' ht 4 (by decide)
    simpa [hs] using this
  have h5 : ‖s + 5‖ ≤ 22 := by
    have := norm_s_add_le_22_z4q8x t ht0' ht 5 (by decide)
    simpa [hs] using this
  have h6 : ‖s + 6‖ ≤ 22 := by
    have := norm_s_add_le_22_z4q8x t ht0' ht 6 (by decide)
    simpa [hs] using this
  have hA : ‖10 / (s - 1)‖ ≤ 5 / 7 := by
    rw [norm_div, Complex.norm_ofNat]
    have hpos : 0 < ‖s - 1‖ := lt_of_lt_of_le (by norm_num) hge
    rw [div_le_iff₀ hpos]
    nlinarith
  have hB : ‖(1 / 2 : ℂ)‖ ≤ 1 / 2 := by norm_num
  have hC : ‖s / 120‖ ≤ 11 / 60 := by
    rw [norm_div, Complex.norm_ofNat]
    apply (div_le_iff₀ (by norm_num : (0:ℝ) < 120)).mpr
    linarith
  have hP3 : ‖s * (s + 1) * (s + 2)‖ ≤ 22 ^ 3 := by
    rw [norm_mul, norm_mul, show (22 : ℝ) ^ 3 = 22 * 22 * 22 by norm_num]
    gcongr <;> first | exact h0 | exact h1 | exact h2 | positivity | norm_num
  have hD : ‖s * (s + 1) * (s + 2) / 720000‖ ≤ 22 ^ 3 / 720000 := by
    rw [norm_div, Complex.norm_ofNat]; exact div_le_div_of_nonneg_right hP3 (by norm_num)
  have hP5 : ‖s * (s + 1) * (s + 2) * (s + 3) * (s + 4)‖ ≤ 22 ^ 5 := by
    rw [norm_mul, norm_mul, norm_mul, norm_mul, show (22 : ℝ) ^ 5 = 22 * 22 * 22 * 22 * 22 by norm_num]
    gcongr <;> first | exact h0 | exact h1 | exact h2 | exact h3 | exact h4 | positivity | norm_num
  have hE : ‖s * (s + 1) * (s + 2) * (s + 3) * (s + 4) / 3024000000‖ ≤ 22 ^ 5 / 3024000000 := by
    rw [norm_div, Complex.norm_ofNat]; exact div_le_div_of_nonneg_right hP5 (by norm_num)
  have hP7 : ‖s * (s + 1) * (s + 2) * (s + 3) * (s + 4) * (s + 5) * (s + 6)‖ ≤ 22 ^ 7 := by
    rw [norm_mul, norm_mul, norm_mul, norm_mul, norm_mul, norm_mul, show (22 : ℝ) ^ 7 = 22 * 22 * 22 * 22 * 22 * 22 * 22 by norm_num]
    gcongr <;> first | exact h0 | exact h1 | exact h2 | exact h3 | exact h4 | exact h5 | exact h6 | positivity | norm_num
  have hF : ‖s * (s + 1) * (s + 2) * (s + 3) * (s + 4) * (s + 5) * (s + 6) / 12096000000000‖ ≤
      22 ^ 7 / 12096000000000 := by
    rw [norm_div, Complex.norm_ofNat]; exact div_le_div_of_nonneg_right hP7 (by norm_num)
  have hch6 : ‖10 / (s - 1) + 1 / 2 + s / 120 - s * (s + 1) * (s + 2) / 720000 +
      s * (s + 1) * (s + 2) * (s + 3) * (s + 4) / 3024000000‖ ≤
      5 / 7 + 1 / 2 + 11 / 60 + 22 ^ 3 / 720000 + 22 ^ 5 / 3024000000 := by
    have h := norm_alt5_z4q8x (10 / (s - 1)) (1 / 2) (-(s / 120))
      (-(s * (s + 1) * (s + 2) / 720000))
      (-(s * (s + 1) * (s + 2) * (s + 3) * (s + 4) / 3024000000))
      (5 / 7) (1 / 2) (11 / 60) (22 ^ 3 / 720000) (22 ^ 5 / 3024000000)
      hA hB (by rw [norm_neg]; exact hC) (by rw [norm_neg]; exact hD)
      (by rw [norm_neg]; exact hE)
      (by norm_num) (by norm_num) (by norm_num) (by positivity) (by positivity)
    simpa only [sub_eq_add_neg, neg_neg] using h
  have hle := norm_sub_le
    (10 / (s - 1) + 1 / 2 + s / 120 - s * (s + 1) * (s + 2) / 720000 +
      s * (s + 1) * (s + 2) * (s + 3) * (s + 4) / 3024000000)
    (s * (s + 1) * (s + 2) * (s + 3) * (s + 4) * (s + 5) * (s + 6) / 12096000000000)
  have hres := hle.trans (add_le_add hch6 hF)
  have hnum : (5 : ℝ) / 7 + 1 / 2 + 11 / 60 + 22 ^ 3 / 720000 + 22 ^ 5 / 3024000000 +
      22 ^ 7 / 12096000000000 ≤ 7 / 4 := by norm_num
  simpa [hs] using hres.trans hnum
/-- `‖B_plan'(s)‖ ≤ 1/4` on `[14, 20]`. -/
private lemma norm_Bplan'_le_z4q8x {t : ℝ} (ht0 : 14 ≤ t) (ht : t ≤ 20) :
    ‖-10 / (((1 / 2 : ℂ) + (t : ℂ) * I) - 1) ^ 2 + 1 / 120 -
      (3 * ((1 / 2 : ℂ) + (t : ℂ) * I) ^ 2 + 6 * ((1 / 2 : ℂ) + (t : ℂ) * I) + 2) / 720000 +
      (5 * ((1 / 2 : ℂ) + (t : ℂ) * I) ^ 4 + 40 * ((1 / 2 : ℂ) + (t : ℂ) * I) ^ 3 +
        105 * ((1 / 2 : ℂ) + (t : ℂ) * I) ^ 2 + 100 * ((1 / 2 : ℂ) + (t : ℂ) * I) + 24) / 3024000000 -
      (7 * ((1 / 2 : ℂ) + (t : ℂ) * I) ^ 6 + 126 * ((1 / 2 : ℂ) + (t : ℂ) * I) ^ 5 +
        875 * ((1 / 2 : ℂ) + (t : ℂ) * I) ^ 4 + 2940 * ((1 / 2 : ℂ) + (t : ℂ) * I) ^ 3 +
        4872 * ((1 / 2 : ℂ) + (t : ℂ) * I) ^ 2 + 3528 * ((1 / 2 : ℂ) + (t : ℂ) * I) + 720) / 12096000000000‖ ≤
      1 / 4 := by
  set s : ℂ := (1 / 2 : ℂ) + (t : ℂ) * I with hs
  have ht0' : 0 ≤ t := by linarith
  have hge := norm_s_sub_one_ge_14_z4q8x ht0
  have h0 : ‖s‖ ≤ 22 := by simpa [hs] using norm_s_add_le_22_z4q8x t ht0' ht 0 (by decide)
  have hP3p : ‖3 * s ^ 2 + 6 * s + 2‖ ≤ 2000 := by
    have h1 : ‖s ^ 2‖ ≤ 22 ^ 2 := by rw [norm_pow]; exact pow_le_pow_left₀ (norm_nonneg _) h0 2
    have h := norm_add_le (3 * s ^ 2 + 6 * s) 2
    have h' := norm_add_le (3 * s ^ 2) (6 * s)
    have h2 : ‖3 * s ^ 2‖ ≤ 3 * 22 ^ 2 := by rw [norm_mul, Complex.norm_ofNat]; nlinarith
    have h3 : ‖6 * s‖ ≤ 6 * 22 := by rw [norm_mul, Complex.norm_ofNat]; nlinarith
    have h4 : ‖(2 : ℂ)‖ = 2 := by norm_num
    linarith
  have hP5p : ‖5 * s ^ 4 + 40 * s ^ 3 + 105 * s ^ 2 + 100 * s + 24‖ ≤ 2000000 := by
    have hpow : ∀ m : ℕ, m ≤ 4 → ‖s ^ m‖ ≤ 22 ^ m := fun m hm => by
      rw [norm_pow]; exact pow_le_pow_left₀ (norm_nonneg _) h0 m
    have hb : ‖5 * s ^ 4‖ ≤ 5 * 22^4 := by rw [norm_mul, Complex.norm_ofNat]; nlinarith [hpow 4 (by decide)]
    have hc : ‖40 * s ^ 3‖ ≤ 40 * 22^3 := by rw [norm_mul, Complex.norm_ofNat]; nlinarith [hpow 3 (by decide)]
    have hd : ‖105 * s ^ 2‖ ≤ 105 * 22^2 := by rw [norm_mul, Complex.norm_ofNat]; nlinarith [hpow 2 (by decide)]
    have he : ‖100 * s‖ ≤ 100 * 22 := by rw [norm_mul, Complex.norm_ofNat]; nlinarith
    have hrn := norm_add_le (5 * s ^ 4 + 40 * s ^ 3 + 105 * s ^ 2 + 100 * s) 24
    have hrn2 := norm_add_le (5 * s ^ 4 + 40 * s ^ 3 + 105 * s ^ 2) (100 * s)
    have hrn3 := norm_add_le (5 * s ^ 4 + 40 * s ^ 3) (105 * s ^ 2)
    have hrn4 := norm_add_le (5 * s ^ 4) (40 * s ^ 3)
    have h24 : ‖(24 : ℂ)‖ = 24 := by norm_num
    norm_num at hb hc hd he hrn hrn2 hrn3 hrn4 ⊢
    linarith
  have hP7p : ‖7 * s ^ 6 + 126 * s ^ 5 + 875 * s ^ 4 + 2940 * s ^ 3 + 4872 * s ^ 2 +
      3528 * s + 720‖ ≤ 2000000000 := by
    have hpow : ∀ m : ℕ, m ≤ 6 → ‖s ^ m‖ ≤ 22 ^ m := fun m hm => by
      rw [norm_pow]; exact pow_le_pow_left₀ (norm_nonneg _) h0 m
    have hb : ‖7 * s ^ 6‖ ≤ 7 * 22^6 := by rw [norm_mul, Complex.norm_ofNat]; nlinarith [hpow 6 (by decide)]
    have hc : ‖126 * s ^ 5‖ ≤ 126 * 22^5 := by rw [norm_mul, Complex.norm_ofNat]; nlinarith [hpow 5 (by decide)]
    have hd : ‖875 * s ^ 4‖ ≤ 875 * 22^4 := by rw [norm_mul, Complex.norm_ofNat]; nlinarith [hpow 4 (by decide)]
    have he : ‖2940 * s ^ 3‖ ≤ 2940 * 22^3 := by rw [norm_mul, Complex.norm_ofNat]; nlinarith [hpow 3 (by decide)]
    have hf : ‖4872 * s ^ 2‖ ≤ 4872 * 22^2 := by rw [norm_mul, Complex.norm_ofNat]; nlinarith [hpow 2 (by decide)]
    have hg : ‖3528 * s‖ ≤ 3528 * 22 := by rw [norm_mul, Complex.norm_ofNat]; nlinarith
    have h720 : ‖(720 : ℂ)‖ = 720 := by norm_num
    have t1 := norm_add_le (7 * s ^ 6 + 126 * s ^ 5 + 875 * s ^ 4 + 2940 * s ^ 3 + 4872 * s ^ 2 + 3528 * s) 720
    have t2 := norm_add_le (7 * s ^ 6 + 126 * s ^ 5 + 875 * s ^ 4 + 2940 * s ^ 3 + 4872 * s ^ 2) (3528 * s)
    have t3 := norm_add_le (7 * s ^ 6 + 126 * s ^ 5 + 875 * s ^ 4 + 2940 * s ^ 3) (4872 * s ^ 2)
    have t4 := norm_add_le (7 * s ^ 6 + 126 * s ^ 5 + 875 * s ^ 4) (2940 * s ^ 3)
    have t5 := norm_add_le (7 * s ^ 6 + 126 * s ^ 5) (875 * s ^ 4)
    have t6 := norm_add_le (7 * s ^ 6) (126 * s ^ 5)
    norm_num at hb hc hd he hf hg t1 t2 t3 t4 t5 t6 ⊢
    linarith
  have hA : ‖-10 / (s - 1) ^ 2‖ ≤ 10 / 196 := by
    rw [norm_div, norm_neg, Complex.norm_ofNat, norm_pow]
    apply (div_le_iff₀ (by positivity : (0:ℝ) < ‖s - 1‖ ^ 2)).mpr
    have hsq : (14:ℝ)^2 ≤ ‖s - 1‖^2 := by nlinarith [norm_nonneg (s-1)]
    nlinarith
  have hB : ‖(1 : ℂ) / 120‖ ≤ 1 / 120 := by norm_num
  have hC : ‖(3 * s ^ 2 + 6 * s + 2) / 720000‖ ≤ 2000 / 720000 := by
    rw [norm_div, Complex.norm_ofNat]; exact div_le_div_of_nonneg_right hP3p (by norm_num)
  have hD : ‖(5 * s ^ 4 + 40 * s ^ 3 + 105 * s ^ 2 + 100 * s + 24) / 3024000000‖ ≤
      2000000 / 3024000000 := by
    rw [norm_div, Complex.norm_ofNat]; exact div_le_div_of_nonneg_right hP5p (by norm_num)
  have hE : ‖(7 * s ^ 6 + 126 * s ^ 5 + 875 * s ^ 4 + 2940 * s ^ 3 + 4872 * s ^ 2 +
      3528 * s + 720) / 12096000000000‖ ≤ 2000000000 / 12096000000000 := by
    rw [norm_div, Complex.norm_ofNat]; exact div_le_div_of_nonneg_right hP7p (by norm_num)
  have h := norm_alt5_z4q8x (-10 / (s - 1) ^ 2) (1 / 120) ((3 * s ^ 2 + 6 * s + 2) / 720000)
    ((5 * s ^ 4 + 40 * s ^ 3 + 105 * s ^ 2 + 100 * s + 24) / 3024000000)
    ((7 * s ^ 6 + 126 * s ^ 5 + 875 * s ^ 4 + 2940 * s ^ 3 + 4872 * s ^ 2 + 3528 * s + 720) / 12096000000000)
    (10 / 196) (1 / 120) (2000 / 720000) (2000000 / 3024000000) (2000000000 / 12096000000000)
    hA hB hC hD hE (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hnum : (10 : ℝ) / 196 + 1 / 120 + 2000 / 720000 + 2000000 / 3024000000 +
      2000000000 / 12096000000000 ≤ 1 / 4 := by norm_num
  simpa [hs] using h.trans hnum
/-- `‖B_plan''(s)‖ ≤ 1/20` on `[14, 20]`. -/
private lemma norm_Bplan''_le_z4q8x {t : ℝ} (ht0 : 14 ≤ t) (ht : t ≤ 20) :
    ‖20 / (((1 / 2 : ℂ) + (t : ℂ) * I) - 1) ^ 3 - (6 * ((1 / 2 : ℂ) + (t : ℂ) * I) + 6) / 720000 +
      (20 * ((1 / 2 : ℂ) + (t : ℂ) * I) ^ 3 + 120 * ((1 / 2 : ℂ) + (t : ℂ) * I) ^ 2 +
        210 * ((1 / 2 : ℂ) + (t : ℂ) * I) + 100) / 3024000000 -
      (42 * ((1 / 2 : ℂ) + (t : ℂ) * I) ^ 5 + 630 * ((1 / 2 : ℂ) + (t : ℂ) * I) ^ 4 +
        3500 * ((1 / 2 : ℂ) + (t : ℂ) * I) ^ 3 + 8820 * ((1 / 2 : ℂ) + (t : ℂ) * I) ^ 2 +
        9744 * ((1 / 2 : ℂ) + (t : ℂ) * I) + 3528) / 12096000000000‖ ≤ 1 / 20 := by
  set s : ℂ := (1 / 2 : ℂ) + (t : ℂ) * I with hs
  have ht0' : 0 ≤ t := by linarith
  have hge := norm_s_sub_one_ge_14_z4q8x ht0
  have h0 : ‖s‖ ≤ 22 := by simpa [hs] using norm_s_add_le_22_z4q8x t ht0' ht 0 (by decide)
  have hlin : ‖6 * s + 6‖ ≤ 200 := by
    have h := norm_add_le (6 * s) 6
    have h1 : ‖6 * s‖ ≤ 6 * 22 := by rw [norm_mul, Complex.norm_ofNat]; nlinarith
    have h2 : ‖(6 : ℂ)‖ = 6 := by norm_num
    linarith
  have hP5pp : ‖20 * s ^ 3 + 120 * s ^ 2 + 210 * s + 100‖ ≤ 500000 := by
    have hpow : ∀ m : ℕ, m ≤ 3 → ‖s ^ m‖ ≤ 22 ^ m := fun m hm => by
      rw [norm_pow]; exact pow_le_pow_left₀ (norm_nonneg _) h0 m
    have hb : ‖20 * s ^ 3‖ ≤ 20 * 22^3 := by rw [norm_mul, Complex.norm_ofNat]; nlinarith [hpow 3 (by decide)]
    have hc : ‖120 * s ^ 2‖ ≤ 120 * 22^2 := by rw [norm_mul, Complex.norm_ofNat]; nlinarith [hpow 2 (by decide)]
    have hd : ‖210 * s‖ ≤ 210 * 22 := by rw [norm_mul, Complex.norm_ofNat]; nlinarith
    have h100 : ‖(100 : ℂ)‖ = 100 := by norm_num
    have t1 := norm_add_le (20 * s ^ 3 + 120 * s ^ 2 + 210 * s) 100
    have t2 := norm_add_le (20 * s ^ 3 + 120 * s ^ 2) (210 * s)
    have t3 := norm_add_le (20 * s ^ 3) (120 * s ^ 2)
    norm_num at hb hc hd h100 t1 t2 t3 ⊢
    linarith
  have hP7pp : ‖42 * s ^ 5 + 630 * s ^ 4 + 3500 * s ^ 3 + 8820 * s ^ 2 + 9744 * s + 3528‖ ≤
      500000000 := by
    have hpow : ∀ m : ℕ, m ≤ 5 → ‖s ^ m‖ ≤ 22 ^ m := fun m hm => by
      rw [norm_pow]; exact pow_le_pow_left₀ (norm_nonneg _) h0 m
    have hb : ‖42 * s ^ 5‖ ≤ 42 * 22^5 := by rw [norm_mul, Complex.norm_ofNat]; nlinarith [hpow 5 (by decide)]
    have hc : ‖630 * s ^ 4‖ ≤ 630 * 22^4 := by rw [norm_mul, Complex.norm_ofNat]; nlinarith [hpow 4 (by decide)]
    have hd : ‖3500 * s ^ 3‖ ≤ 3500 * 22^3 := by rw [norm_mul, Complex.norm_ofNat]; nlinarith [hpow 3 (by decide)]
    have he : ‖8820 * s ^ 2‖ ≤ 8820 * 22^2 := by rw [norm_mul, Complex.norm_ofNat]; nlinarith [hpow 2 (by decide)]
    have hf : ‖9744 * s‖ ≤ 9744 * 22 := by rw [norm_mul, Complex.norm_ofNat]; nlinarith
    have h3528 : ‖(3528 : ℂ)‖ = 3528 := by norm_num
    have t1 := norm_add_le (42 * s ^ 5 + 630 * s ^ 4 + 3500 * s ^ 3 + 8820 * s ^ 2 + 9744 * s) 3528
    have t2 := norm_add_le (42 * s ^ 5 + 630 * s ^ 4 + 3500 * s ^ 3 + 8820 * s ^ 2) (9744 * s)
    have t3 := norm_add_le (42 * s ^ 5 + 630 * s ^ 4 + 3500 * s ^ 3) (8820 * s ^ 2)
    have t4 := norm_add_le (42 * s ^ 5 + 630 * s ^ 4) (3500 * s ^ 3)
    have t5 := norm_add_le (42 * s ^ 5) (630 * s ^ 4)
    norm_num at hb hc hd he hf h3528 t1 t2 t3 t4 t5 ⊢
    linarith
  have hA : ‖20 / (s - 1) ^ 3‖ ≤ 20 / 2744 := by
    rw [norm_div, Complex.norm_ofNat, norm_pow]
    apply (div_le_iff₀ (by positivity : (0:ℝ) < ‖s - 1‖ ^ 3)).mpr
    have hsq : (14:ℝ)^3 ≤ ‖s - 1‖^3 := by
      exact pow_le_pow_left₀ (by norm_num) hge 3
    nlinarith
  have hB : ‖(6 * s + 6) / 720000‖ ≤ 200 / 720000 := by
    rw [norm_div, Complex.norm_ofNat]; exact div_le_div_of_nonneg_right hlin (by norm_num)
  have hC : ‖(20 * s ^ 3 + 120 * s ^ 2 + 210 * s + 100) / 3024000000‖ ≤ 500000 / 3024000000 := by
    rw [norm_div, Complex.norm_ofNat]; exact div_le_div_of_nonneg_right hP5pp (by norm_num)
  have hD : ‖(42 * s ^ 5 + 630 * s ^ 4 + 3500 * s ^ 3 + 8820 * s ^ 2 + 9744 * s + 3528) /
      12096000000000‖ ≤ 500000000 / 12096000000000 := by
    rw [norm_div, Complex.norm_ofNat]; exact div_le_div_of_nonneg_right hP7pp (by norm_num)
  have hsum : ‖20 / (s - 1) ^ 3 - (6 * s + 6) / 720000 +
      (20 * s ^ 3 + 120 * s ^ 2 + 210 * s + 100) / 3024000000 -
      (42 * s ^ 5 + 630 * s ^ 4 + 3500 * s ^ 3 + 8820 * s ^ 2 + 9744 * s + 3528) / 12096000000000‖ ≤
      20 / 2744 + 200 / 720000 + 500000 / 3024000000 + 500000000 / 12096000000000 := by
    have q1 := norm_sub_le (20 / (s - 1) ^ 3 - (6 * s + 6) / 720000 +
      (20 * s ^ 3 + 120 * s ^ 2 + 210 * s + 100) / 3024000000)
      ((42 * s ^ 5 + 630 * s ^ 4 + 3500 * s ^ 3 + 8820 * s ^ 2 + 9744 * s + 3528) / 12096000000000)
    have q2 := norm_add_le (20 / (s - 1) ^ 3 - (6 * s + 6) / 720000)
      ((20 * s ^ 3 + 120 * s ^ 2 + 210 * s + 100) / 3024000000)
    have q3 := norm_sub_le (20 / (s - 1) ^ 3) ((6 * s + 6) / 720000)
    linarith
  have hnum : (20 : ℝ) / 2744 + 200 / 720000 + 500000 / 3024000000 +
      500000000 / 12096000000000 ≤ 1 / 20 := by norm_num
  simpa [hs] using hsum.trans hnum
private lemma cpow_neg_line_z4q8x {x : ℝ} (hx : 0 < x) (t : ℝ) :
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
private lemma cpow_neg_line_nat_z4q8x (n : ℕ) (hn : 0 < n) (t : ℝ) :
    (n : ℂ) ^ (-(1 / 2 + (t : ℂ) * I)) =
      (((n : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) *
        (((Real.cos (t * Real.log (n : ℝ)) : ℝ) : ℂ) -
          ((Real.sin (t * Real.log (n : ℝ)) : ℝ) : ℂ) * I) := by
  have h := cpow_neg_line_z4q8x (x := (n : ℝ)) (by exact_mod_cast hn) t
  simpa using h
private theorem phase_taylor_nine_z4q8x {d : ℝ} (hd : |d| ≤ 1) :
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
private lemma cos_sin_taylor_z4q8x {d : ℝ} (hd : |d| ≤ 1) :
    |Real.cos d - (1 - d^2/2 + d^4/24 - d^6/720 + d^8/40320)| ≤ 1/3000000 ∧
    |Real.sin d - (d - d^3/6 + d^5/120 - d^7/5040 + d^9/362880)| ≤ 1/3000000 := by
  obtain ⟨h1,h2⟩ := phase_taylor_nine_z4q8x hd
  constructor
  · have e : Real.cos d - (1 - d^2/2 + d^4/24 - d^6/720 + d^8/40320) =
        (362880*Real.cos d - (362880 - 181440*d^2 + 15120*d^4 - 504*d^6 + 9*d^8))/362880 := by ring
    rw [e, abs_div, abs_of_pos (by norm_num : (0:ℝ) < 362880), div_le_iff₀ (by norm_num)]
    norm_num; linarith only [h1]
  · have e : Real.sin d - (d - d^3/6 + d^5/120 - d^7/5040 + d^9/362880) =
        (362880*Real.sin d - (362880*d - 60480*d^3 + 3024*d^5 - 72*d^7 + d^9))/362880 := by ring
    rw [e, abs_div, abs_of_pos (by norm_num : (0:ℝ) < 362880), div_le_iff₀ (by norm_num)]
    norm_num; linarith only [h2]
private lemma phase_cell_z4q8x {θ d e C S : ℝ} (k : ℕ) (hd : |d| ≤ 1)
    (hθ : |θ - (2*d + k*Real.pi)| ≤ e)
    (hc : |(-1:ℝ)^k * (2 * ((362880 - 181440*d^2 + 15120*d^4 - 504*d^6 + 9*d^8)/362880)^2 - 1) - C| ≤ 1/10000000)
    (hs : |(-1:ℝ)^k * (2 * ((362880*d - 60480*d^3 + 3024*d^5 - 72*d^7 + d^9)/362880) *
          ((362880 - 181440*d^2 + 15120*d^4 - 504*d^6 + 9*d^8)/362880)) - S| ≤ 1/10000000) :
    |Real.cos θ - C| ≤ e + 170/100000000 ∧ |Real.sin θ - S| ≤ e + 170/100000000 := by
  let p := (362880 - 181440*d^2 + 15120*d^4 - 504*d^6 + 9*d^8)/362880
  let q := (362880*d - 60480*d^3 + 3024*d^5 - 72*d^7 + d^9)/362880
  obtain ⟨hp0,hq0⟩ := cos_sin_taylor_z4q8x hd
  have hpe : (1 - d^2/2 + d^4/24 - d^6/720 + d^8/40320) = p := by
    dsimp only [p]; field_simp; ring
  have hqe : (d - d^3/6 + d^5/120 - d^7/5040 + d^9/362880) = q := by
    dsimp only [q]; field_simp; ring
  have hp : |Real.cos d - p| ≤ 1/3000000 := by rw [← hpe]; exact hp0
  have hq : |Real.sin d - q| ≤ 1/3000000 := by rw [← hqe]; exact hq0
  have hpn : |p| ≤ 1 + 1/3000000 := by
    rw [abs_le] at hp ⊢
    constructor <;> linarith [Real.neg_one_le_cos d, Real.cos_le_one d]
  have hsign : |(-1:ℝ)^k| = 1 := by simp
  have hcs : |Real.cos (2*d+k*Real.pi) - (-1:ℝ)^k*(2*p^2-1)| ≤ 3/2000000 := by
    rw [Real.cos_add_nat_mul_pi, Real.cos_two_mul, ← mul_sub, abs_mul, hsign, one_mul]
    rw [show 2*Real.cos d^2-1-(2*p^2-1) = 2*(Real.cos d-p)*(Real.cos d+p) by ring, abs_mul, abs_mul]
    have hb := (abs_add_le (Real.cos d) p).trans (add_le_add (Real.abs_cos_le_one d) hpn)
    have hmul := mul_le_mul hp hb (abs_nonneg _) (by norm_num : (0:ℝ) ≤ 1/3000000)
    rw [abs_of_pos (by norm_num : (0:ℝ) < 2)]
    nlinarith only [hmul]
  have hss : |Real.sin (2*d+k*Real.pi) - (-1:ℝ)^k*(2*q*p)| ≤ 3/2000000 := by
    rw [Real.sin_add_nat_mul_pi, Real.sin_two_mul, ← mul_sub, abs_mul, hsign, one_mul]
    rw [show 2*Real.sin d*Real.cos d-2*q*p =
        2*(Real.sin d*(Real.cos d-p)+(Real.sin d-q)*p) by ring]
    rw [abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 2)]
    have h := abs_add_le (Real.sin d*(Real.cos d-p)) ((Real.sin d-q)*p)
    rw [abs_mul, abs_mul] at h
    have hsin1 : |Real.sin d| ≤ 1 := Real.abs_sin_le_one d
    have hp1 : |Real.cos d - p| ≤ 1/3000000 := hp
    have hq1 : |Real.sin d - q| ≤ 1/3000000 := hq
    nlinarith [h, hsin1, hp1, hq1, hpn, abs_nonneg (Real.sin d), abs_nonneg p,
      abs_nonneg (Real.cos d - p), abs_nonneg (Real.sin d - q)]
  have hcl : |Real.cos θ - Real.cos (2*d+k*Real.pi)| ≤ e :=
    (Real.abs_cos_sub_cos_le θ _).trans hθ
  have hsl : |Real.sin θ - Real.sin (2*d+k*Real.pi)| ≤ e :=
    (Real.abs_sin_sub_sin_le θ _).trans hθ
  have hC' : |Real.cos (2*d+k*Real.pi) - C| ≤ 3/2000000 + 1/10000000 := by
    have htri : |Real.cos (2*d+k*Real.pi) - C| ≤
        |Real.cos (2*d+k*Real.pi) - (-1:ℝ)^k*(2*p^2-1)| + |(-1:ℝ)^k*(2*p^2-1) - C| := by
      have h := abs_add_le (Real.cos (2*d+k*Real.pi) - (-1:ℝ)^k*(2*p^2-1))
        ((-1:ℝ)^k*(2*p^2-1) - C)
      simpa [sub_eq_add_neg, add_comm, add_left_comm, add_assoc] using h
    linarith
  have hS' : |Real.sin (2*d+k*Real.pi) - S| ≤ 3/2000000 + 1/10000000 := by
    have htri : |Real.sin (2*d+k*Real.pi) - S| ≤
        |Real.sin (2*d+k*Real.pi) - (-1:ℝ)^k*(2*q*p)| + |(-1:ℝ)^k*(2*q*p) - S| := by
      have h := abs_add_le (Real.sin (2*d+k*Real.pi) - (-1:ℝ)^k*(2*q*p)) ((-1:ℝ)^k*(2*q*p) - S)
      simpa [sub_eq_add_neg, add_comm, add_left_comm, add_assoc] using h
    linarith
  have hcd : |Real.cos θ - C| ≤ e + (3/2000000 + 1/10000000) := by
    have h := abs_add_le (Real.cos θ - Real.cos (2*d+k*Real.pi))
      (Real.cos (2*d+k*Real.pi) - C)
    have h' : Real.cos θ - C = (Real.cos θ - Real.cos (2*d+k*Real.pi)) +
        (Real.cos (2*d+k*Real.pi) - C) := by ring
    rw [h']; exact h.trans (add_le_add hcl hC')
  have hsd : |Real.sin θ - S| ≤ e + (3/2000000 + 1/10000000) := by
    have h := abs_add_le (Real.sin θ - Real.sin (2*d+k*Real.pi))
      (Real.sin (2*d+k*Real.pi) - S)
    have h' : Real.sin θ - S = (Real.sin θ - Real.sin (2*d+k*Real.pi)) +
        (Real.sin (2*d+k*Real.pi) - S) := by ring
    rw [h']; exact h.trans (add_le_add hsl hS')
  constructor <;> linarith [hcd, hsd]
private lemma log_bound_2_z4q8x : |Real.log 2 - (0.6931471806 : ℝ)| ≤ 1 / 100000000 := by
  have h := Real.log_two_near_10
  rw [abs_le] at h ⊢
  norm_num at h ⊢
  constructor <;> linarith [h.1, h.2]
private lemma log_bound_3_z4q8x : |Real.log 3 - (1.0986122887 : ℝ)| ≤ 1 / 100000000 := by
  have h := Real.log_three_near_10
  rw [abs_le] at h ⊢
  norm_num at h ⊢
  constructor <;> linarith [h.1, h.2]
private lemma log_bound_5_z4q8x : |Real.log 5 - (1.6094379124 : ℝ)| ≤ 1 / 100000000 := by
  have h := Real.log_five_near_10
  rw [abs_le] at h ⊢
  norm_num at h ⊢
  constructor <;> linarith [h.1, h.2]
private lemma log_bound_4_z4q8x : |Real.log 4 - (1.3862943611 : ℝ)| ≤ 1 / 100000000 := by
  have hl : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4:ℝ) = 2^2 by norm_num, Real.log_pow]; norm_num
  have h := Real.log_two_near_10
  rw [abs_le] at h ⊢
  rw [hl]
  norm_num at h ⊢
  constructor <;> linarith [h.1, h.2]
private lemma log_bound_6_z4q8x : |Real.log 6 - (1.7917594692 : ℝ)| ≤ 1 / 100000000 := by
  have hl : Real.log 6 = Real.log 2 + Real.log 3 := by
    rw [show (6:ℝ) = 2*3 by norm_num, Real.log_mul (by norm_num) (by norm_num)]
  have h := Real.log_two_near_10
  have h3 := Real.log_three_near_10
  rw [abs_le] at h h3 ⊢
  rw [hl]
  norm_num at h h3 ⊢
  constructor <;> linarith [h.1, h.2, h3.1, h3.2]
private lemma log_bound_8_z4q8x : |Real.log 8 - (2.0794415417 : ℝ)| ≤ 1 / 100000000 := by
  have hl : Real.log 8 = 3 * Real.log 2 := by
    rw [show (8:ℝ) = 2^3 by norm_num, Real.log_pow]; norm_num
  have h := Real.log_two_near_10
  rw [abs_le] at h ⊢
  rw [hl]
  norm_num at h ⊢
  constructor <;> linarith [h.1, h.2]
private lemma log_bound_9_z4q8x : |Real.log 9 - (2.1972245773 : ℝ)| ≤ 1 / 100000000 := by
  have hl : Real.log 9 = 2 * Real.log 3 := by
    rw [show (9:ℝ) = 3^2 by norm_num, Real.log_pow]; norm_num
  rw [abs_le, hl]; constructor <;> linarith [Real.log_three_gt_d9, Real.log_three_lt_d9]
private lemma log_bound_10_z4q8x : |Real.log 10 - (2.302585093 : ℝ)| ≤ 1 / 100000000 := by
  have hl : Real.log 10 = Real.log 2 + Real.log 5 := by
    rw [show (10:ℝ) = 2*5 by norm_num, Real.log_mul (by norm_num) (by norm_num)]
  rw [abs_le, hl]; constructor <;> linarith [Real.log_two_gt_d9, Real.log_two_lt_d9, Real.log_five_gt_d9, Real.log_five_lt_d9]
private lemma log7_tight_z4q8x : |Real.log 7 - (1.9459101491 : ℝ)| ≤ 1 / 500000000 := by
  have h := Real.abs_log_sub_add_sum_range_le (x := 1/8) (by norm_num) 10
  norm_num [Finset.sum_range_succ] at h
  have he : Real.log 7 = Real.log (7/8) + 3 * Real.log 2 := by
    rw [show (7:ℝ) = 7/8*2^3 by norm_num, Real.log_mul (by norm_num) (by norm_num), Real.log_pow]
    norm_num
  have h2a := Real.log_two_gt_d9; have h2b := Real.log_two_lt_d9
  rw [abs_le] at h ⊢
  rw [he]; constructor <;> linarith [h.1, h.2, h2a, h2b]
private lemma log_bound_7_z4q8x : |Real.log 7 - (1.9459101491 : ℝ)| ≤ 1 / 100000000 := by
  exact le_trans log7_tight_z4q8x (by norm_num)
private lemma amp_mem_z4q8x {n : ℕ} (hn : 1 ≤ n) {l h : ℝ} (hl : 0 ≤ l) (hh : 0 ≤ h)
    (hL : l^2 * n ≤ 1) (hH : 1 ≤ h^2 * n) :
    (n:ℝ)^(-(1/2:ℝ)) ∈ Set.Icc l h := by
  have hn0 : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hsq : ((n:ℝ)^(-(1/2:ℝ)))^2 * n = 1 := by
    have hsum : (n:ℝ)^(-(1/2:ℝ)) * (n:ℝ)^(-(1/2:ℝ)) = (n:ℝ)^(-1:ℝ) := by
      rw [← Real.rpow_add hn0 (-(1/2:ℝ)) (-(1/2:ℝ))]; norm_num
    rw [sq, hsum, Real.rpow_neg_one]
    field_simp [hn0.ne']
  have hpos : 0 < (n:ℝ)^(-(1/2:ℝ)) := Real.rpow_pos_of_pos hn0 _
  constructor
  · apply (sq_le_sq₀ hl hpos.le).mp
    exact (mul_le_mul_iff_left₀ hn0).mp (hL.trans hsq.ge)
  · apply (sq_le_sq₀ hpos.le hh).mp
    exact (mul_le_mul_iff_left₀ hn0).mp (hsq.le.trans hH)
private lemma amp_bound_2_z4q8x : |(↑2 : ℝ)^(-(1/2:ℝ)) - (0.70710678 : ℝ)| ≤ 1 / 100000000 := by
  have hh := amp_mem_z4q8x (n := 2) (l := 0.70710677) (h := 0.70710679) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [abs_le]; constructor <;> linarith [hh.1, hh.2]
private lemma amp_bound_3_z4q8x : |(↑3 : ℝ)^(-(1/2:ℝ)) - (0.57735027 : ℝ)| ≤ 1 / 100000000 := by
  have hh := amp_mem_z4q8x (n := 3) (l := 0.57735026) (h := 0.57735028) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [abs_le]; constructor <;> linarith [hh.1, hh.2]
private lemma amp_bound_4_z4q8x : |(↑4 : ℝ)^(-(1/2:ℝ)) - (0.5 : ℝ)| ≤ 1 / 100000000 := by
  have hh := amp_mem_z4q8x (n := 4) (l := 0.49999999) (h := 0.50000001) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [abs_le]; constructor <;> linarith [hh.1, hh.2]
private lemma amp_bound_5_z4q8x : |(↑5 : ℝ)^(-(1/2:ℝ)) - (0.4472136 : ℝ)| ≤ 1 / 100000000 := by
  have hh := amp_mem_z4q8x (n := 5) (l := 0.44721359) (h := 0.44721361) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [abs_le]; constructor <;> linarith [hh.1, hh.2]
private lemma amp_bound_6_z4q8x : |(↑6 : ℝ)^(-(1/2:ℝ)) - (0.40824829 : ℝ)| ≤ 1 / 100000000 := by
  have hh := amp_mem_z4q8x (n := 6) (l := 0.40824828) (h := 0.4082483) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [abs_le]; constructor <;> linarith [hh.1, hh.2]
private lemma amp_bound_7_z4q8x : |(↑7 : ℝ)^(-(1/2:ℝ)) - (0.37796447 : ℝ)| ≤ 1 / 100000000 := by
  have hh := amp_mem_z4q8x (n := 7) (l := 0.37796446) (h := 0.37796448) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [abs_le]; constructor <;> linarith [hh.1, hh.2]
private lemma amp_bound_8_z4q8x : |(↑8 : ℝ)^(-(1/2:ℝ)) - (0.35355339 : ℝ)| ≤ 1 / 100000000 := by
  have hh := amp_mem_z4q8x (n := 8) (l := 0.35355338) (h := 0.3535534) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [abs_le]; constructor <;> linarith [hh.1, hh.2]
private lemma amp_bound_9_z4q8x : |(↑9 : ℝ)^(-(1/2:ℝ)) - (0.33333333 : ℝ)| ≤ 1 / 100000000 := by
  have hh := amp_mem_z4q8x (n := 9) (l := 0.33333332) (h := 0.33333334) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [abs_le]; constructor <;> linarith [hh.1, hh.2]
private lemma amp_bound_10_z4q8x : |(↑10 : ℝ)^(-(1/2:ℝ)) - (0.31622777 : ℝ)| ≤ 1 / 100000000 := by
  have hh := amp_mem_z4q8x (n := 10) (l := 0.31622776) (h := 0.31622778) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [abs_le]; constructor <;> linarith [hh.1, hh.2]
private lemma norm_log_sq_term_z4q8x (n : ℕ) (hn : 2 ≤ n) (t : ℝ) :
    ‖(((n : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * ((((Real.log (n : ℝ) : ℝ) : ℂ) ^ 2)) *
        Complex.exp (-(((t * Real.log (n : ℝ) : ℝ)) : ℂ) * I)‖ =
      (n : ℝ) ^ (-(1 / 2 : ℝ)) * (Real.log (n : ℝ)) ^ 2 := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have ha : 0 ≤ (n : ℝ) ^ (-(1 / 2 : ℝ)) := Real.rpow_nonneg hn0.le _
  have hlog : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast (show 1 ≤ n by omega))
  have hexp : ‖Complex.exp (-(((t * Real.log (n : ℝ) : ℝ)) : ℂ) * I)‖ = 1 := by
    rw [Complex.norm_exp]
    have hre : (-(((t * Real.log (n : ℝ) : ℝ)) : ℂ) * I).re = 0 := by simp only [Complex.mul_re, Complex.neg_re, Complex.neg_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero, mul_one, zero_mul, sub_zero, neg_zero]
    rw [hre]; simp
  rw [norm_mul, norm_mul, norm_pow, hexp, mul_one, Complex.norm_real, Complex.norm_real,
    Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg ha, abs_of_nonneg hlog]
private lemma norm_Aderiv2_sum_le_z4q8x (t : ℝ) :
    ‖- (((( 2 : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * (((Real.log (2 : ℝ) : ℝ) : ℂ) ^ 2) * Complex.exp (-(((t * Real.log (2 : ℝ) : ℝ)) : ℂ) * I)) + - (((( 3 : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * (((Real.log (3 : ℝ) : ℝ) : ℂ) ^ 2) * Complex.exp (-(((t * Real.log (3 : ℝ) : ℝ)) : ℂ) * I)) + - (((( 4 : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * (((Real.log (4 : ℝ) : ℝ) : ℂ) ^ 2) * Complex.exp (-(((t * Real.log (4 : ℝ) : ℝ)) : ℂ) * I)) + - (((( 5 : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * (((Real.log (5 : ℝ) : ℝ) : ℂ) ^ 2) * Complex.exp (-(((t * Real.log (5 : ℝ) : ℝ)) : ℂ) * I)) + - (((( 6 : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * (((Real.log (6 : ℝ) : ℝ) : ℂ) ^ 2) * Complex.exp (-(((t * Real.log (6 : ℝ) : ℝ)) : ℂ) * I)) + - (((( 7 : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * (((Real.log (7 : ℝ) : ℝ) : ℂ) ^ 2) * Complex.exp (-(((t * Real.log (7 : ℝ) : ℝ)) : ℂ) * I)) + - (((( 8 : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * (((Real.log (8 : ℝ) : ℝ) : ℂ) ^ 2) * Complex.exp (-(((t * Real.log (8 : ℝ) : ℝ)) : ℂ) * I)) + - (((( 9 : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * (((Real.log (9 : ℝ) : ℝ) : ℂ) ^ 2) * Complex.exp (-(((t * Real.log (9 : ℝ) : ℝ)) : ℂ) * I))‖ ≤ 46 / 5 := by
  have ht2 : ‖((( 2 : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * (((Real.log (2 : ℝ) : ℝ) : ℂ) ^ 2) * Complex.exp (-(((t * Real.log (2 : ℝ) : ℝ)) : ℂ) * I)‖ ≤ 7/20 := by
    have hnorm := norm_log_sq_term_z4q8x 2 (by decide) t
    simp only [Nat.cast_ofNat] at hnorm
    rw [hnorm]
    have hL := log_bound_2_z4q8x
    have hA := amp_bound_2_z4q8x
    rw [abs_le] at hL hA
    have hl0 : 0 ≤ Real.log (2 : ℝ) := by linarith [hL.1]
    have hlsq : (Real.log (2 : ℝ)) ^ 2 ≤ (0.69314720 : ℝ) ^ 2 := by
      nlinarith [mul_nonneg (sub_nonneg.mpr (by linarith [hL.2] : Real.log (2 : ℝ) ≤ 0.69314720)) (by linarith [hL.1, hL.2] : 0 ≤ 0.69314720 + Real.log (2 : ℝ))]
    have hprod : ((2 : ℝ) ^ (-(1 / 2 : ℝ))) * (Real.log (2 : ℝ)) ^ 2 ≤
        (0.70710679 : ℝ) * (0.69314720 : ℝ) ^ 2 := by
      gcongr
      · linarith [hA.2]
    have hnum : (0.70710679 : ℝ) * (0.69314720 : ℝ) ^ 2 ≤ 7/20 := by norm_num
    linarith
  have ht3 : ‖((( 3 : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * (((Real.log (3 : ℝ) : ℝ) : ℂ) ^ 2) * Complex.exp (-(((t * Real.log (3 : ℝ) : ℝ)) : ℂ) * I)‖ ≤ 71/100 := by
    have hnorm := norm_log_sq_term_z4q8x 3 (by decide) t
    simp only [Nat.cast_ofNat] at hnorm
    rw [hnorm]
    have hL := log_bound_3_z4q8x
    have hA := amp_bound_3_z4q8x
    rw [abs_le] at hL hA
    have hl0 : 0 ≤ Real.log (3 : ℝ) := by linarith [hL.1]
    have hlsq : (Real.log (3 : ℝ)) ^ 2 ≤ (1.09861230 : ℝ) ^ 2 := by
      nlinarith [mul_nonneg (sub_nonneg.mpr (by linarith [hL.2] : Real.log (3 : ℝ) ≤ 1.09861230)) (by linarith [hL.1, hL.2] : 0 ≤ 1.09861230 + Real.log (3 : ℝ))]
    have hprod : ((3 : ℝ) ^ (-(1 / 2 : ℝ))) * (Real.log (3 : ℝ)) ^ 2 ≤
        (0.57735028 : ℝ) * (1.09861230 : ℝ) ^ 2 := by
      gcongr
      · linarith [hA.2]
    have hnum : (0.57735028 : ℝ) * (1.09861230 : ℝ) ^ 2 ≤ 71/100 := by norm_num
    linarith
  have ht4 : ‖((( 4 : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * (((Real.log (4 : ℝ) : ℝ) : ℂ) ^ 2) * Complex.exp (-(((t * Real.log (4 : ℝ) : ℝ)) : ℂ) * I)‖ ≤ 97/100 := by
    have hnorm := norm_log_sq_term_z4q8x 4 (by decide) t
    simp only [Nat.cast_ofNat] at hnorm
    rw [hnorm]
    have hL := log_bound_4_z4q8x
    have hA := amp_bound_4_z4q8x
    rw [abs_le] at hL hA
    have hl0 : 0 ≤ Real.log (4 : ℝ) := by linarith [hL.1]
    have hlsq : (Real.log (4 : ℝ)) ^ 2 ≤ (1.38629438 : ℝ) ^ 2 := by
      nlinarith [mul_nonneg (sub_nonneg.mpr (by linarith [hL.2] : Real.log (4 : ℝ) ≤ 1.38629438)) (by linarith [hL.1, hL.2] : 0 ≤ 1.38629438 + Real.log (4 : ℝ))]
    have hprod : ((4 : ℝ) ^ (-(1 / 2 : ℝ))) * (Real.log (4 : ℝ)) ^ 2 ≤
        (0.50000001 : ℝ) * (1.38629438 : ℝ) ^ 2 := by
      gcongr
      · linarith [hA.2]
    have hnum : (0.50000001 : ℝ) * (1.38629438 : ℝ) ^ 2 ≤ 97/100 := by norm_num
    linarith
  have ht5 : ‖((( 5 : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * (((Real.log (5 : ℝ) : ℝ) : ℂ) ^ 2) * Complex.exp (-(((t * Real.log (5 : ℝ) : ℝ)) : ℂ) * I)‖ ≤ 117/100 := by
    have hnorm := norm_log_sq_term_z4q8x 5 (by decide) t
    simp only [Nat.cast_ofNat] at hnorm
    rw [hnorm]
    have hL := log_bound_5_z4q8x
    have hA := amp_bound_5_z4q8x
    rw [abs_le] at hL hA
    have hl0 : 0 ≤ Real.log (5 : ℝ) := by linarith [hL.1]
    have hlsq : (Real.log (5 : ℝ)) ^ 2 ≤ (1.60943793 : ℝ) ^ 2 := by
      nlinarith [mul_nonneg (sub_nonneg.mpr (by linarith [hL.2] : Real.log (5 : ℝ) ≤ 1.60943793)) (by linarith [hL.1, hL.2] : 0 ≤ 1.60943793 + Real.log (5 : ℝ))]
    have hprod : ((5 : ℝ) ^ (-(1 / 2 : ℝ))) * (Real.log (5 : ℝ)) ^ 2 ≤
        (0.44721361 : ℝ) * (1.60943793 : ℝ) ^ 2 := by
      gcongr
      · linarith [hA.2]
    have hnum : (0.44721361 : ℝ) * (1.60943793 : ℝ) ^ 2 ≤ 117/100 := by norm_num
    linarith
  have ht6 : ‖((( 6 : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * (((Real.log (6 : ℝ) : ℝ) : ℂ) ^ 2) * Complex.exp (-(((t * Real.log (6 : ℝ) : ℝ)) : ℂ) * I)‖ ≤ 33/25 := by
    have hnorm := norm_log_sq_term_z4q8x 6 (by decide) t
    simp only [Nat.cast_ofNat] at hnorm
    rw [hnorm]
    have hL := log_bound_6_z4q8x
    have hA := amp_bound_6_z4q8x
    rw [abs_le] at hL hA
    have hl0 : 0 ≤ Real.log (6 : ℝ) := by linarith [hL.1]
    have hlsq : (Real.log (6 : ℝ)) ^ 2 ≤ (1.79175948 : ℝ) ^ 2 := by
      nlinarith [mul_nonneg (sub_nonneg.mpr (by linarith [hL.2] : Real.log (6 : ℝ) ≤ 1.79175948)) (by linarith [hL.1, hL.2] : 0 ≤ 1.79175948 + Real.log (6 : ℝ))]
    have hprod : ((6 : ℝ) ^ (-(1 / 2 : ℝ))) * (Real.log (6 : ℝ)) ^ 2 ≤
        (0.40824830 : ℝ) * (1.79175948 : ℝ) ^ 2 := by
      gcongr
      · linarith [hA.2]
    have hnum : (0.40824830 : ℝ) * (1.79175948 : ℝ) ^ 2 ≤ 33/25 := by norm_num
    linarith
  have ht7 : ‖((( 7 : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * (((Real.log (7 : ℝ) : ℝ) : ℂ) ^ 2) * Complex.exp (-(((t * Real.log (7 : ℝ) : ℝ)) : ℂ) * I)‖ ≤ 36/25 := by
    have hnorm := norm_log_sq_term_z4q8x 7 (by decide) t
    simp only [Nat.cast_ofNat] at hnorm
    rw [hnorm]
    have hL := log_bound_7_z4q8x
    have hA := amp_bound_7_z4q8x
    rw [abs_le] at hL hA
    have hl0 : 0 ≤ Real.log (7 : ℝ) := by linarith [hL.1]
    have hlsq : (Real.log (7 : ℝ)) ^ 2 ≤ (1.94591016 : ℝ) ^ 2 := by
      nlinarith [mul_nonneg (sub_nonneg.mpr (by linarith [hL.2] : Real.log (7 : ℝ) ≤ 1.94591016)) (by linarith [hL.1, hL.2] : 0 ≤ 1.94591016 + Real.log (7 : ℝ))]
    have hprod : ((7 : ℝ) ^ (-(1 / 2 : ℝ))) * (Real.log (7 : ℝ)) ^ 2 ≤
        (0.37796448 : ℝ) * (1.94591016 : ℝ) ^ 2 := by
      gcongr
      · linarith [hA.2]
    have hnum : (0.37796448 : ℝ) * (1.94591016 : ℝ) ^ 2 ≤ 36/25 := by norm_num
    linarith
  have ht8 : ‖((( 8 : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * (((Real.log (8 : ℝ) : ℝ) : ℂ) ^ 2) * Complex.exp (-(((t * Real.log (8 : ℝ) : ℝ)) : ℂ) * I)‖ ≤ 77/50 := by
    have hnorm := norm_log_sq_term_z4q8x 8 (by decide) t
    simp only [Nat.cast_ofNat] at hnorm
    rw [hnorm]
    have hL := log_bound_8_z4q8x
    have hA := amp_bound_8_z4q8x
    rw [abs_le] at hL hA
    have hl0 : 0 ≤ Real.log (8 : ℝ) := by linarith [hL.1]
    have hlsq : (Real.log (8 : ℝ)) ^ 2 ≤ (2.07944156 : ℝ) ^ 2 := by
      nlinarith [mul_nonneg (sub_nonneg.mpr (by linarith [hL.2] : Real.log (8 : ℝ) ≤ 2.07944156)) (by linarith [hL.1, hL.2] : 0 ≤ 2.07944156 + Real.log (8 : ℝ))]
    have hprod : ((8 : ℝ) ^ (-(1 / 2 : ℝ))) * (Real.log (8 : ℝ)) ^ 2 ≤
        (0.35355340 : ℝ) * (2.07944156 : ℝ) ^ 2 := by
      gcongr
      · linarith [hA.2]
    have hnum : (0.35355340 : ℝ) * (2.07944156 : ℝ) ^ 2 ≤ 77/50 := by norm_num
    linarith
  have ht9 : ‖((( 9 : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * (((Real.log (9 : ℝ) : ℝ) : ℂ) ^ 2) * Complex.exp (-(((t * Real.log (9 : ℝ) : ℝ)) : ℂ) * I)‖ ≤ 81/50 := by
    have hnorm := norm_log_sq_term_z4q8x 9 (by decide) t
    simp only [Nat.cast_ofNat] at hnorm
    rw [hnorm]
    have hL := log_bound_9_z4q8x
    have hA := amp_bound_9_z4q8x
    rw [abs_le] at hL hA
    have hl0 : 0 ≤ Real.log (9 : ℝ) := by linarith [hL.1]
    have hlsq : (Real.log (9 : ℝ)) ^ 2 ≤ (2.19722459 : ℝ) ^ 2 := by
      nlinarith [mul_nonneg (sub_nonneg.mpr (by linarith [hL.2] : Real.log (9 : ℝ) ≤ 2.19722459)) (by linarith [hL.1, hL.2] : 0 ≤ 2.19722459 + Real.log (9 : ℝ))]
    have hprod : ((9 : ℝ) ^ (-(1 / 2 : ℝ))) * (Real.log (9 : ℝ)) ^ 2 ≤
        (0.33333334 : ℝ) * (2.19722459 : ℝ) ^ 2 := by
      gcongr
      · linarith [hA.2]
    have hnum : (0.33333334 : ℝ) * (2.19722459 : ℝ) ^ 2 ≤ 81/50 := by norm_num
    linarith
  have hneg2 : ‖- (((( 2 : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * (((Real.log (2 : ℝ) : ℝ) : ℂ) ^ 2) * Complex.exp (-(((t * Real.log (2 : ℝ) : ℝ)) : ℂ) * I))‖ ≤ 7/20 := by rw [norm_neg]; exact ht2
  have hb2 : ‖- (((( 2 : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * (((Real.log (2 : ℝ) : ℝ) : ℂ) ^ 2) * Complex.exp (-(((t * Real.log (2 : ℝ) : ℝ)) : ℂ) * I))‖ ≤ 7/20 := hneg2
  have hneg3 : ‖- (((( 3 : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * (((Real.log (3 : ℝ) : ℝ) : ℂ) ^ 2) * Complex.exp (-(((t * Real.log (3 : ℝ) : ℝ)) : ℂ) * I))‖ ≤ 71/100 := by rw [norm_neg]; exact ht3
  have hb3 : ‖- (((( 2 : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * (((Real.log (2 : ℝ) : ℝ) : ℂ) ^ 2) * Complex.exp (-(((t * Real.log (2 : ℝ) : ℝ)) : ℂ) * I)) + - (((( 3 : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * (((Real.log (3 : ℝ) : ℝ) : ℂ) ^ 2) * Complex.exp (-(((t * Real.log (3 : ℝ) : ℝ)) : ℂ) * I))‖ ≤ 53/50 := by
    have h := norm_add_le (- (((( 2 : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * (((Real.log (2 : ℝ) : ℝ) : ℂ) ^ 2) * Complex.exp (-(((t * Real.log (2 : ℝ) : ℝ)) : ℂ) * I))) (- (((( 3 : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * (((Real.log (3 : ℝ) : ℝ) : ℂ) ^ 2) * Complex.exp (-(((t * Real.log (3 : ℝ) : ℝ)) : ℂ) * I)))
    linarith [h, hb2, hneg3]
  have hneg4 : ‖- (((( 4 : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * (((Real.log (4 : ℝ) : ℝ) : ℂ) ^ 2) * Complex.exp (-(((t * Real.log (4 : ℝ) : ℝ)) : ℂ) * I))‖ ≤ 97/100 := by rw [norm_neg]; exact ht4
  have hb4 : ‖- (((( 2 : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * (((Real.log (2 : ℝ) : ℝ) : ℂ) ^ 2) * Complex.exp (-(((t * Real.log (2 : ℝ) : ℝ)) : ℂ) * I)) + - (((( 3 : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * (((Real.log (3 : ℝ) : ℝ) : ℂ) ^ 2) * Complex.exp (-(((t * Real.log (3 : ℝ) : ℝ)) : ℂ) * I)) + - (((( 4 : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * (((Real.log (4 : ℝ) : ℝ) : ℂ) ^ 2) * Complex.exp (-(((t * Real.log (4 : ℝ) : ℝ)) : ℂ) * I))‖ ≤ 203/100 := by
    have h := norm_add_le (- (((( 2 : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * (((Real.log (2 : ℝ) : ℝ) : ℂ) ^ 2) * Complex.exp (-(((t * Real.log (2 : ℝ) : ℝ)) : ℂ) * I)) + - (((( 3 : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * (((Real.log (3 : ℝ) : ℝ) : ℂ) ^ 2) * Complex.exp (-(((t * Real.log (3 : ℝ) : ℝ)) : ℂ) * I))) (- (((( 4 : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * (((Real.log (4 : ℝ) : ℝ) : ℂ) ^ 2) * Complex.exp (-(((t * Real.log (4 : ℝ) : ℝ)) : ℂ) * I)))
    linarith [h, hb3, hneg4]
  have hneg5 : ‖- (((( 5 : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * (((Real.log (5 : ℝ) : ℝ) : ℂ) ^ 2) * Complex.exp (-(((t * Real.log (5 : ℝ) : ℝ)) : ℂ) * I))‖ ≤ 117/100 := by rw [norm_neg]; exact ht5
  have hb5 : ‖- (((( 2 : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * (((Real.log (2 : ℝ) : ℝ) : ℂ) ^ 2) * Complex.exp (-(((t * Real.log (2 : ℝ) : ℝ)) : ℂ) * I)) + - (((( 3 : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * (((Real.log (3 : ℝ) : ℝ) : ℂ) ^ 2) * Complex.exp (-(((t * Real.log (3 : ℝ) : ℝ)) : ℂ) * I)) + - (((( 4 : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * (((Real.log (4 : ℝ) : ℝ) : ℂ) ^ 2) * Complex.exp (-(((t * Real.log (4 : ℝ) : ℝ)) : ℂ) * I)) + - (((( 5 : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * (((Real.log (5 : ℝ) : ℝ) : ℂ) ^ 2) * Complex.exp (-(((t * Real.log (5 : ℝ) : ℝ)) : ℂ) * I))‖ ≤ 16/5 := by
    have h := norm_add_le (- (((( 2 : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * (((Real.log (2 : ℝ) : ℝ) : ℂ) ^ 2) * Complex.exp (-(((t * Real.log (2 : ℝ) : ℝ)) : ℂ) * I)) + - (((( 3 : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * (((Real.log (3 : ℝ) : ℝ) : ℂ) ^ 2) * Complex.exp (-(((t * Real.log (3 : ℝ) : ℝ)) : ℂ) * I)) + - (((( 4 : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * (((Real.log (4 : ℝ) : ℝ) : ℂ) ^ 2) * Complex.exp (-(((t * Real.log (4 : ℝ) : ℝ)) : ℂ) * I))) (- (((( 5 : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * (((Real.log (5 : ℝ) : ℝ) : ℂ) ^ 2) * Complex.exp (-(((t * Real.log (5 : ℝ) : ℝ)) : ℂ) * I)))
    linarith [h, hb4, hneg5]
  have hneg6 : ‖- (((( 6 : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * (((Real.log (6 : ℝ) : ℝ) : ℂ) ^ 2) * Complex.exp (-(((t * Real.log (6 : ℝ) : ℝ)) : ℂ) * I))‖ ≤ 33/25 := by rw [norm_neg]; exact ht6
  have hb6 : ‖- (((( 2 : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * (((Real.log (2 : ℝ) : ℝ) : ℂ) ^ 2) * Complex.exp (-(((t * Real.log (2 : ℝ) : ℝ)) : ℂ) * I)) + - (((( 3 : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * (((Real.log (3 : ℝ) : ℝ) : ℂ) ^ 2) * Complex.exp (-(((t * Real.log (3 : ℝ) : ℝ)) : ℂ) * I)) + - (((( 4 : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * (((Real.log (4 : ℝ) : ℝ) : ℂ) ^ 2) * Complex.exp (-(((t * Real.log (4 : ℝ) : ℝ)) : ℂ) * I)) + - (((( 5 : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * (((Real.log (5 : ℝ) : ℝ) : ℂ) ^ 2) * Complex.exp (-(((t * Real.log (5 : ℝ) : ℝ)) : ℂ) * I)) + - (((( 6 : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * (((Real.log (6 : ℝ) : ℝ) : ℂ) ^ 2) * Complex.exp (-(((t * Real.log (6 : ℝ) : ℝ)) : ℂ) * I))‖ ≤ 113/25 := by
    have h := norm_add_le (- (((( 2 : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * (((Real.log (2 : ℝ) : ℝ) : ℂ) ^ 2) * Complex.exp (-(((t * Real.log (2 : ℝ) : ℝ)) : ℂ) * I)) + - (((( 3 : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * (((Real.log (3 : ℝ) : ℝ) : ℂ) ^ 2) * Complex.exp (-(((t * Real.log (3 : ℝ) : ℝ)) : ℂ) * I)) + - (((( 4 : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * (((Real.log (4 : ℝ) : ℝ) : ℂ) ^ 2) * Complex.exp (-(((t * Real.log (4 : ℝ) : ℝ)) : ℂ) * I)) + - (((( 5 : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * (((Real.log (5 : ℝ) : ℝ) : ℂ) ^ 2) * Complex.exp (-(((t * Real.log (5 : ℝ) : ℝ)) : ℂ) * I))) (- (((( 6 : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * (((Real.log (6 : ℝ) : ℝ) : ℂ) ^ 2) * Complex.exp (-(((t * Real.log (6 : ℝ) : ℝ)) : ℂ) * I)))
    linarith [h, hb5, hneg6]
  have hneg7 : ‖- (((( 7 : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * (((Real.log (7 : ℝ) : ℝ) : ℂ) ^ 2) * Complex.exp (-(((t * Real.log (7 : ℝ) : ℝ)) : ℂ) * I))‖ ≤ 36/25 := by rw [norm_neg]; exact ht7
  have hb7 : ‖- (((( 2 : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * (((Real.log (2 : ℝ) : ℝ) : ℂ) ^ 2) * Complex.exp (-(((t * Real.log (2 : ℝ) : ℝ)) : ℂ) * I)) + - (((( 3 : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * (((Real.log (3 : ℝ) : ℝ) : ℂ) ^ 2) * Complex.exp (-(((t * Real.log (3 : ℝ) : ℝ)) : ℂ) * I)) + - (((( 4 : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * (((Real.log (4 : ℝ) : ℝ) : ℂ) ^ 2) * Complex.exp (-(((t * Real.log (4 : ℝ) : ℝ)) : ℂ) * I)) + - (((( 5 : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * (((Real.log (5 : ℝ) : ℝ) : ℂ) ^ 2) * Complex.exp (-(((t * Real.log (5 : ℝ) : ℝ)) : ℂ) * I)) + - (((( 6 : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * (((Real.log (6 : ℝ) : ℝ) : ℂ) ^ 2) * Complex.exp (-(((t * Real.log (6 : ℝ) : ℝ)) : ℂ) * I)) + - (((( 7 : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * (((Real.log (7 : ℝ) : ℝ) : ℂ) ^ 2) * Complex.exp (-(((t * Real.log (7 : ℝ) : ℝ)) : ℂ) * I))‖ ≤ 149/25 := by
    have h := norm_add_le (- (((( 2 : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * (((Real.log (2 : ℝ) : ℝ) : ℂ) ^ 2) * Complex.exp (-(((t * Real.log (2 : ℝ) : ℝ)) : ℂ) * I)) + - (((( 3 : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * (((Real.log (3 : ℝ) : ℝ) : ℂ) ^ 2) * Complex.exp (-(((t * Real.log (3 : ℝ) : ℝ)) : ℂ) * I)) + - (((( 4 : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * (((Real.log (4 : ℝ) : ℝ) : ℂ) ^ 2) * Complex.exp (-(((t * Real.log (4 : ℝ) : ℝ)) : ℂ) * I)) + - (((( 5 : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * (((Real.log (5 : ℝ) : ℝ) : ℂ) ^ 2) * Complex.exp (-(((t * Real.log (5 : ℝ) : ℝ)) : ℂ) * I)) + - (((( 6 : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * (((Real.log (6 : ℝ) : ℝ) : ℂ) ^ 2) * Complex.exp (-(((t * Real.log (6 : ℝ) : ℝ)) : ℂ) * I))) (- (((( 7 : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * (((Real.log (7 : ℝ) : ℝ) : ℂ) ^ 2) * Complex.exp (-(((t * Real.log (7 : ℝ) : ℝ)) : ℂ) * I)))
    linarith [h, hb6, hneg7]
  have hneg8 : ‖- (((( 8 : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * (((Real.log (8 : ℝ) : ℝ) : ℂ) ^ 2) * Complex.exp (-(((t * Real.log (8 : ℝ) : ℝ)) : ℂ) * I))‖ ≤ 77/50 := by rw [norm_neg]; exact ht8
  have hb8 : ‖- (((( 2 : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * (((Real.log (2 : ℝ) : ℝ) : ℂ) ^ 2) * Complex.exp (-(((t * Real.log (2 : ℝ) : ℝ)) : ℂ) * I)) + - (((( 3 : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * (((Real.log (3 : ℝ) : ℝ) : ℂ) ^ 2) * Complex.exp (-(((t * Real.log (3 : ℝ) : ℝ)) : ℂ) * I)) + - (((( 4 : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * (((Real.log (4 : ℝ) : ℝ) : ℂ) ^ 2) * Complex.exp (-(((t * Real.log (4 : ℝ) : ℝ)) : ℂ) * I)) + - (((( 5 : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * (((Real.log (5 : ℝ) : ℝ) : ℂ) ^ 2) * Complex.exp (-(((t * Real.log (5 : ℝ) : ℝ)) : ℂ) * I)) + - (((( 6 : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * (((Real.log (6 : ℝ) : ℝ) : ℂ) ^ 2) * Complex.exp (-(((t * Real.log (6 : ℝ) : ℝ)) : ℂ) * I)) + - (((( 7 : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * (((Real.log (7 : ℝ) : ℝ) : ℂ) ^ 2) * Complex.exp (-(((t * Real.log (7 : ℝ) : ℝ)) : ℂ) * I)) + - (((( 8 : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * (((Real.log (8 : ℝ) : ℝ) : ℂ) ^ 2) * Complex.exp (-(((t * Real.log (8 : ℝ) : ℝ)) : ℂ) * I))‖ ≤ 15/2 := by
    have h := norm_add_le (- (((( 2 : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * (((Real.log (2 : ℝ) : ℝ) : ℂ) ^ 2) * Complex.exp (-(((t * Real.log (2 : ℝ) : ℝ)) : ℂ) * I)) + - (((( 3 : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * (((Real.log (3 : ℝ) : ℝ) : ℂ) ^ 2) * Complex.exp (-(((t * Real.log (3 : ℝ) : ℝ)) : ℂ) * I)) + - (((( 4 : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * (((Real.log (4 : ℝ) : ℝ) : ℂ) ^ 2) * Complex.exp (-(((t * Real.log (4 : ℝ) : ℝ)) : ℂ) * I)) + - (((( 5 : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * (((Real.log (5 : ℝ) : ℝ) : ℂ) ^ 2) * Complex.exp (-(((t * Real.log (5 : ℝ) : ℝ)) : ℂ) * I)) + - (((( 6 : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * (((Real.log (6 : ℝ) : ℝ) : ℂ) ^ 2) * Complex.exp (-(((t * Real.log (6 : ℝ) : ℝ)) : ℂ) * I)) + - (((( 7 : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * (((Real.log (7 : ℝ) : ℝ) : ℂ) ^ 2) * Complex.exp (-(((t * Real.log (7 : ℝ) : ℝ)) : ℂ) * I))) (- (((( 8 : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * (((Real.log (8 : ℝ) : ℝ) : ℂ) ^ 2) * Complex.exp (-(((t * Real.log (8 : ℝ) : ℝ)) : ℂ) * I)))
    linarith [h, hb7, hneg8]
  have hneg9 : ‖- (((( 9 : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * (((Real.log (9 : ℝ) : ℝ) : ℂ) ^ 2) * Complex.exp (-(((t * Real.log (9 : ℝ) : ℝ)) : ℂ) * I))‖ ≤ 81/50 := by rw [norm_neg]; exact ht9
  have hb9 : ‖- (((( 2 : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * (((Real.log (2 : ℝ) : ℝ) : ℂ) ^ 2) * Complex.exp (-(((t * Real.log (2 : ℝ) : ℝ)) : ℂ) * I)) + - (((( 3 : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * (((Real.log (3 : ℝ) : ℝ) : ℂ) ^ 2) * Complex.exp (-(((t * Real.log (3 : ℝ) : ℝ)) : ℂ) * I)) + - (((( 4 : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * (((Real.log (4 : ℝ) : ℝ) : ℂ) ^ 2) * Complex.exp (-(((t * Real.log (4 : ℝ) : ℝ)) : ℂ) * I)) + - (((( 5 : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * (((Real.log (5 : ℝ) : ℝ) : ℂ) ^ 2) * Complex.exp (-(((t * Real.log (5 : ℝ) : ℝ)) : ℂ) * I)) + - (((( 6 : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * (((Real.log (6 : ℝ) : ℝ) : ℂ) ^ 2) * Complex.exp (-(((t * Real.log (6 : ℝ) : ℝ)) : ℂ) * I)) + - (((( 7 : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * (((Real.log (7 : ℝ) : ℝ) : ℂ) ^ 2) * Complex.exp (-(((t * Real.log (7 : ℝ) : ℝ)) : ℂ) * I)) + - (((( 8 : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * (((Real.log (8 : ℝ) : ℝ) : ℂ) ^ 2) * Complex.exp (-(((t * Real.log (8 : ℝ) : ℝ)) : ℂ) * I)) + - (((( 9 : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * (((Real.log (9 : ℝ) : ℝ) : ℂ) ^ 2) * Complex.exp (-(((t * Real.log (9 : ℝ) : ℝ)) : ℂ) * I))‖ ≤ 228/25 := by
    have h := norm_add_le (- (((( 2 : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * (((Real.log (2 : ℝ) : ℝ) : ℂ) ^ 2) * Complex.exp (-(((t * Real.log (2 : ℝ) : ℝ)) : ℂ) * I)) + - (((( 3 : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * (((Real.log (3 : ℝ) : ℝ) : ℂ) ^ 2) * Complex.exp (-(((t * Real.log (3 : ℝ) : ℝ)) : ℂ) * I)) + - (((( 4 : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * (((Real.log (4 : ℝ) : ℝ) : ℂ) ^ 2) * Complex.exp (-(((t * Real.log (4 : ℝ) : ℝ)) : ℂ) * I)) + - (((( 5 : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * (((Real.log (5 : ℝ) : ℝ) : ℂ) ^ 2) * Complex.exp (-(((t * Real.log (5 : ℝ) : ℝ)) : ℂ) * I)) + - (((( 6 : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * (((Real.log (6 : ℝ) : ℝ) : ℂ) ^ 2) * Complex.exp (-(((t * Real.log (6 : ℝ) : ℝ)) : ℂ) * I)) + - (((( 7 : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * (((Real.log (7 : ℝ) : ℝ) : ℂ) ^ 2) * Complex.exp (-(((t * Real.log (7 : ℝ) : ℝ)) : ℂ) * I)) + - (((( 8 : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * (((Real.log (8 : ℝ) : ℝ) : ℂ) ^ 2) * Complex.exp (-(((t * Real.log (8 : ℝ) : ℝ)) : ℂ) * I))) (- (((( 9 : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * (((Real.log (9 : ℝ) : ℝ) : ℂ) ^ 2) * Complex.exp (-(((t * Real.log (9 : ℝ) : ℝ)) : ℂ) * I)))
    linarith [h, hb8, hneg9]
  linarith [hb9]
private lemma norm_D2_le_z4q8x {t : ℝ} (ht0 : 14 ≤ t) (ht1 : t ≤ 20) :
    ‖-(20 / ((((1 / 2 : ℂ) + (t : ℂ) * I)) - 1) ^ 3 - (6 * (((1 / 2 : ℂ) + (t : ℂ) * I)) + 6) / 720000 + (20 * (((1 / 2 : ℂ) + (t : ℂ) * I)) ^ 3 + 120 * (((1 / 2 : ℂ) + (t : ℂ) * I)) ^ 2 + 210 * (((1 / 2 : ℂ) + (t : ℂ) * I)) + 100) / 3024000000 - (42 * (((1 / 2 : ℂ) + (t : ℂ) * I)) ^ 5 + 630 * (((1 / 2 : ℂ) + (t : ℂ) * I)) ^ 4 + 3500 * (((1 / 2 : ℂ) + (t : ℂ) * I)) ^ 3 + 8820 * (((1 / 2 : ℂ) + (t : ℂ) * I)) ^ 2 + 9744 * (((1 / 2 : ℂ) + (t : ℂ) * I)) + 3528) / 12096000000000) + 2 * ((Real.log (10 : ℝ) : ℝ) : ℂ) * (-10 / ((((1 / 2 : ℂ) + (t : ℂ) * I)) - 1) ^ 2 + 1 / 120 - (3 * (((1 / 2 : ℂ) + (t : ℂ) * I)) ^ 2 + 6 * (((1 / 2 : ℂ) + (t : ℂ) * I)) + 2) / 720000 + (5 * (((1 / 2 : ℂ) + (t : ℂ) * I)) ^ 4 + 40 * (((1 / 2 : ℂ) + (t : ℂ) * I)) ^ 3 + 105 * (((1 / 2 : ℂ) + (t : ℂ) * I)) ^ 2 + 100 * (((1 / 2 : ℂ) + (t : ℂ) * I)) + 24) / 3024000000 - (7 * (((1 / 2 : ℂ) + (t : ℂ) * I)) ^ 6 + 126 * (((1 / 2 : ℂ) + (t : ℂ) * I)) ^ 5 + 875 * (((1 / 2 : ℂ) + (t : ℂ) * I)) ^ 4 + 2940 * (((1 / 2 : ℂ) + (t : ℂ) * I)) ^ 3 + 4872 * (((1 / 2 : ℂ) + (t : ℂ) * I)) ^ 2 + 3528 * (((1 / 2 : ℂ) + (t : ℂ) * I)) + 720) / 12096000000000) - (((Real.log (10 : ℝ) : ℝ) : ℂ) ^ 2) * (10 / ((((1 / 2 : ℂ) + (t : ℂ) * I)) - 1) + 1 / 2 + (((1 / 2 : ℂ) + (t : ℂ) * I)) / 120 - (((1 / 2 : ℂ) + (t : ℂ) * I)) * ((((1 / 2 : ℂ) + (t : ℂ) * I)) + 1) * ((((1 / 2 : ℂ) + (t : ℂ) * I)) + 2) / 720000 + (((1 / 2 : ℂ) + (t : ℂ) * I)) * ((((1 / 2 : ℂ) + (t : ℂ) * I)) + 1) * ((((1 / 2 : ℂ) + (t : ℂ) * I)) + 2) * ((((1 / 2 : ℂ) + (t : ℂ) * I)) + 3) * ((((1 / 2 : ℂ) + (t : ℂ) * I)) + 4) / 3024000000 - (((1 / 2 : ℂ) + (t : ℂ) * I)) * ((((1 / 2 : ℂ) + (t : ℂ) * I)) + 1) * ((((1 / 2 : ℂ) + (t : ℂ) * I)) + 2) * ((((1 / 2 : ℂ) + (t : ℂ) * I)) + 3) * ((((1 / 2 : ℂ) + (t : ℂ) * I)) + 4) * ((((1 / 2 : ℂ) + (t : ℂ) * I)) + 5) * ((((1 / 2 : ℂ) + (t : ℂ) * I)) + 6) / 12096000000000)‖ ≤ 11 := by
  have hlog0 : 0 ≤ Real.log (10 : ℝ) := by
    have h := log_bound_10_z4q8x
    rw [abs_le] at h; linarith [h.1]
  have hlog : Real.log (10 : ℝ) ≤ 231 / 100 := by
    have h := log_bound_10_z4q8x
    rw [abs_le] at h; linarith [h.2]
  have hlogc : ‖((Real.log (10 : ℝ) : ℝ) : ℂ)‖ ≤ 231 / 100 := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hlog0]; exact hlog
  have hlogc2 : ‖((Real.log (10 : ℝ) : ℝ) : ℂ) ^ 2‖ ≤ 11 / 2 := by
    rw [norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hlog0]
    nlinarith [hlog, hlog0]
  have h1 : ‖-(20 / ((((1 / 2 : ℂ) + (t : ℂ) * I)) - 1) ^ 3 - (6 * (((1 / 2 : ℂ) + (t : ℂ) * I)) + 6) / 720000 + (20 * (((1 / 2 : ℂ) + (t : ℂ) * I)) ^ 3 + 120 * (((1 / 2 : ℂ) + (t : ℂ) * I)) ^ 2 + 210 * (((1 / 2 : ℂ) + (t : ℂ) * I)) + 100) / 3024000000 - (42 * (((1 / 2 : ℂ) + (t : ℂ) * I)) ^ 5 + 630 * (((1 / 2 : ℂ) + (t : ℂ) * I)) ^ 4 + 3500 * (((1 / 2 : ℂ) + (t : ℂ) * I)) ^ 3 + 8820 * (((1 / 2 : ℂ) + (t : ℂ) * I)) ^ 2 + 9744 * (((1 / 2 : ℂ) + (t : ℂ) * I)) + 3528) / 12096000000000)‖ ≤ 1 / 20 := by rw [norm_neg]; exact norm_Bplan''_le_z4q8x ht0 ht1
  have h2 : ‖2 * ((Real.log (10 : ℝ) : ℝ) : ℂ) * (-10 / ((((1 / 2 : ℂ) + (t : ℂ) * I)) - 1) ^ 2 + 1 / 120 - (3 * (((1 / 2 : ℂ) + (t : ℂ) * I)) ^ 2 + 6 * (((1 / 2 : ℂ) + (t : ℂ) * I)) + 2) / 720000 + (5 * (((1 / 2 : ℂ) + (t : ℂ) * I)) ^ 4 + 40 * (((1 / 2 : ℂ) + (t : ℂ) * I)) ^ 3 + 105 * (((1 / 2 : ℂ) + (t : ℂ) * I)) ^ 2 + 100 * (((1 / 2 : ℂ) + (t : ℂ) * I)) + 24) / 3024000000 - (7 * (((1 / 2 : ℂ) + (t : ℂ) * I)) ^ 6 + 126 * (((1 / 2 : ℂ) + (t : ℂ) * I)) ^ 5 + 875 * (((1 / 2 : ℂ) + (t : ℂ) * I)) ^ 4 + 2940 * (((1 / 2 : ℂ) + (t : ℂ) * I)) ^ 3 + 4872 * (((1 / 2 : ℂ) + (t : ℂ) * I)) ^ 2 + 3528 * (((1 / 2 : ℂ) + (t : ℂ) * I)) + 720) / 12096000000000)‖ ≤ (231 / 100 * 2) * (1 / 4) := by
    rw [norm_mul, norm_mul, Complex.norm_ofNat]
    have hb := norm_Bplan'_le_z4q8x ht0 ht1
    have hmul : (2 : ℝ) * ‖((Real.log (10 : ℝ) : ℝ) : ℂ)‖ ≤ (231 / 100) * 2 := by
      nlinarith [hlogc]
    exact mul_le_mul hmul hb (norm_nonneg _) (by norm_num)
  have h3 : ‖(((Real.log (10 : ℝ) : ℝ) : ℂ) ^ 2) * (10 / ((((1 / 2 : ℂ) + (t : ℂ) * I)) - 1) + 1 / 2 + (((1 / 2 : ℂ) + (t : ℂ) * I)) / 120 - (((1 / 2 : ℂ) + (t : ℂ) * I)) * ((((1 / 2 : ℂ) + (t : ℂ) * I)) + 1) * ((((1 / 2 : ℂ) + (t : ℂ) * I)) + 2) / 720000 + (((1 / 2 : ℂ) + (t : ℂ) * I)) * ((((1 / 2 : ℂ) + (t : ℂ) * I)) + 1) * ((((1 / 2 : ℂ) + (t : ℂ) * I)) + 2) * ((((1 / 2 : ℂ) + (t : ℂ) * I)) + 3) * ((((1 / 2 : ℂ) + (t : ℂ) * I)) + 4) / 3024000000 - (((1 / 2 : ℂ) + (t : ℂ) * I)) * ((((1 / 2 : ℂ) + (t : ℂ) * I)) + 1) * ((((1 / 2 : ℂ) + (t : ℂ) * I)) + 2) * ((((1 / 2 : ℂ) + (t : ℂ) * I)) + 3) * ((((1 / 2 : ℂ) + (t : ℂ) * I)) + 4) * ((((1 / 2 : ℂ) + (t : ℂ) * I)) + 5) * ((((1 / 2 : ℂ) + (t : ℂ) * I)) + 6) / 12096000000000)‖ ≤ (11 / 2) * (7 / 4) := by
    rw [norm_mul]
    exact mul_le_mul hlogc2 (norm_Bplan_le_z4q8x ht0 ht1) (norm_nonneg _) (by norm_num)
  have h12 := norm_sub_le (-(20 / ((((1 / 2 : ℂ) + (t : ℂ) * I)) - 1) ^ 3 - (6 * (((1 / 2 : ℂ) + (t : ℂ) * I)) + 6) / 720000 + (20 * (((1 / 2 : ℂ) + (t : ℂ) * I)) ^ 3 + 120 * (((1 / 2 : ℂ) + (t : ℂ) * I)) ^ 2 + 210 * (((1 / 2 : ℂ) + (t : ℂ) * I)) + 100) / 3024000000 - (42 * (((1 / 2 : ℂ) + (t : ℂ) * I)) ^ 5 + 630 * (((1 / 2 : ℂ) + (t : ℂ) * I)) ^ 4 + 3500 * (((1 / 2 : ℂ) + (t : ℂ) * I)) ^ 3 + 8820 * (((1 / 2 : ℂ) + (t : ℂ) * I)) ^ 2 + 9744 * (((1 / 2 : ℂ) + (t : ℂ) * I)) + 3528) / 12096000000000) + 2 * ((Real.log (10 : ℝ) : ℝ) : ℂ) * (-10 / ((((1 / 2 : ℂ) + (t : ℂ) * I)) - 1) ^ 2 + 1 / 120 - (3 * (((1 / 2 : ℂ) + (t : ℂ) * I)) ^ 2 + 6 * (((1 / 2 : ℂ) + (t : ℂ) * I)) + 2) / 720000 + (5 * (((1 / 2 : ℂ) + (t : ℂ) * I)) ^ 4 + 40 * (((1 / 2 : ℂ) + (t : ℂ) * I)) ^ 3 + 105 * (((1 / 2 : ℂ) + (t : ℂ) * I)) ^ 2 + 100 * (((1 / 2 : ℂ) + (t : ℂ) * I)) + 24) / 3024000000 - (7 * (((1 / 2 : ℂ) + (t : ℂ) * I)) ^ 6 + 126 * (((1 / 2 : ℂ) + (t : ℂ) * I)) ^ 5 + 875 * (((1 / 2 : ℂ) + (t : ℂ) * I)) ^ 4 + 2940 * (((1 / 2 : ℂ) + (t : ℂ) * I)) ^ 3 + 4872 * (((1 / 2 : ℂ) + (t : ℂ) * I)) ^ 2 + 3528 * (((1 / 2 : ℂ) + (t : ℂ) * I)) + 720) / 12096000000000)) ((((Real.log (10 : ℝ) : ℝ) : ℂ) ^ 2) * (10 / ((((1 / 2 : ℂ) + (t : ℂ) * I)) - 1) + 1 / 2 + (((1 / 2 : ℂ) + (t : ℂ) * I)) / 120 - (((1 / 2 : ℂ) + (t : ℂ) * I)) * ((((1 / 2 : ℂ) + (t : ℂ) * I)) + 1) * ((((1 / 2 : ℂ) + (t : ℂ) * I)) + 2) / 720000 + (((1 / 2 : ℂ) + (t : ℂ) * I)) * ((((1 / 2 : ℂ) + (t : ℂ) * I)) + 1) * ((((1 / 2 : ℂ) + (t : ℂ) * I)) + 2) * ((((1 / 2 : ℂ) + (t : ℂ) * I)) + 3) * ((((1 / 2 : ℂ) + (t : ℂ) * I)) + 4) / 3024000000 - (((1 / 2 : ℂ) + (t : ℂ) * I)) * ((((1 / 2 : ℂ) + (t : ℂ) * I)) + 1) * ((((1 / 2 : ℂ) + (t : ℂ) * I)) + 2) * ((((1 / 2 : ℂ) + (t : ℂ) * I)) + 3) * ((((1 / 2 : ℂ) + (t : ℂ) * I)) + 4) * ((((1 / 2 : ℂ) + (t : ℂ) * I)) + 5) * ((((1 / 2 : ℂ) + (t : ℂ) * I)) + 6) / 12096000000000))
  have h123 := norm_add_le (-(20 / ((((1 / 2 : ℂ) + (t : ℂ) * I)) - 1) ^ 3 - (6 * (((1 / 2 : ℂ) + (t : ℂ) * I)) + 6) / 720000 + (20 * (((1 / 2 : ℂ) + (t : ℂ) * I)) ^ 3 + 120 * (((1 / 2 : ℂ) + (t : ℂ) * I)) ^ 2 + 210 * (((1 / 2 : ℂ) + (t : ℂ) * I)) + 100) / 3024000000 - (42 * (((1 / 2 : ℂ) + (t : ℂ) * I)) ^ 5 + 630 * (((1 / 2 : ℂ) + (t : ℂ) * I)) ^ 4 + 3500 * (((1 / 2 : ℂ) + (t : ℂ) * I)) ^ 3 + 8820 * (((1 / 2 : ℂ) + (t : ℂ) * I)) ^ 2 + 9744 * (((1 / 2 : ℂ) + (t : ℂ) * I)) + 3528) / 12096000000000)) (2 * ((Real.log (10 : ℝ) : ℝ) : ℂ) * (-10 / ((((1 / 2 : ℂ) + (t : ℂ) * I)) - 1) ^ 2 + 1 / 120 - (3 * (((1 / 2 : ℂ) + (t : ℂ) * I)) ^ 2 + 6 * (((1 / 2 : ℂ) + (t : ℂ) * I)) + 2) / 720000 + (5 * (((1 / 2 : ℂ) + (t : ℂ) * I)) ^ 4 + 40 * (((1 / 2 : ℂ) + (t : ℂ) * I)) ^ 3 + 105 * (((1 / 2 : ℂ) + (t : ℂ) * I)) ^ 2 + 100 * (((1 / 2 : ℂ) + (t : ℂ) * I)) + 24) / 3024000000 - (7 * (((1 / 2 : ℂ) + (t : ℂ) * I)) ^ 6 + 126 * (((1 / 2 : ℂ) + (t : ℂ) * I)) ^ 5 + 875 * (((1 / 2 : ℂ) + (t : ℂ) * I)) ^ 4 + 2940 * (((1 / 2 : ℂ) + (t : ℂ) * I)) ^ 3 + 4872 * (((1 / 2 : ℂ) + (t : ℂ) * I)) ^ 2 + 3528 * (((1 / 2 : ℂ) + (t : ℂ) * I)) + 720) / 12096000000000))
  have hsp : ‖-(20 / ((((1 / 2 : ℂ) + (t : ℂ) * I)) - 1) ^ 3 - (6 * (((1 / 2 : ℂ) + (t : ℂ) * I)) + 6) / 720000 + (20 * (((1 / 2 : ℂ) + (t : ℂ) * I)) ^ 3 + 120 * (((1 / 2 : ℂ) + (t : ℂ) * I)) ^ 2 + 210 * (((1 / 2 : ℂ) + (t : ℂ) * I)) + 100) / 3024000000 - (42 * (((1 / 2 : ℂ) + (t : ℂ) * I)) ^ 5 + 630 * (((1 / 2 : ℂ) + (t : ℂ) * I)) ^ 4 + 3500 * (((1 / 2 : ℂ) + (t : ℂ) * I)) ^ 3 + 8820 * (((1 / 2 : ℂ) + (t : ℂ) * I)) ^ 2 + 9744 * (((1 / 2 : ℂ) + (t : ℂ) * I)) + 3528) / 12096000000000) + 2 * ((Real.log (10 : ℝ) : ℝ) : ℂ) * (-10 / ((((1 / 2 : ℂ) + (t : ℂ) * I)) - 1) ^ 2 + 1 / 120 - (3 * (((1 / 2 : ℂ) + (t : ℂ) * I)) ^ 2 + 6 * (((1 / 2 : ℂ) + (t : ℂ) * I)) + 2) / 720000 + (5 * (((1 / 2 : ℂ) + (t : ℂ) * I)) ^ 4 + 40 * (((1 / 2 : ℂ) + (t : ℂ) * I)) ^ 3 + 105 * (((1 / 2 : ℂ) + (t : ℂ) * I)) ^ 2 + 100 * (((1 / 2 : ℂ) + (t : ℂ) * I)) + 24) / 3024000000 - (7 * (((1 / 2 : ℂ) + (t : ℂ) * I)) ^ 6 + 126 * (((1 / 2 : ℂ) + (t : ℂ) * I)) ^ 5 + 875 * (((1 / 2 : ℂ) + (t : ℂ) * I)) ^ 4 + 2940 * (((1 / 2 : ℂ) + (t : ℂ) * I)) ^ 3 + 4872 * (((1 / 2 : ℂ) + (t : ℂ) * I)) ^ 2 + 3528 * (((1 / 2 : ℂ) + (t : ℂ) * I)) + 720) / 12096000000000)‖ ≤ 1 / 20 + (231 / 100 * 2) * (1 / 4) := by linarith
  linarith
private lemma norm_Aderiv2_le_15_z4q8x (t : ℝ) (ht0 : 14 ≤ t) (ht1 : t ≤ 20) :
    ‖(- (((( 2 : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * (((Real.log (2 : ℝ) : ℝ) : ℂ) ^ 2) * Complex.exp (-(((t * Real.log (2 : ℝ) : ℝ)) : ℂ) * I)) + - (((( 3 : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * (((Real.log (3 : ℝ) : ℝ) : ℂ) ^ 2) * Complex.exp (-(((t * Real.log (3 : ℝ) : ℝ)) : ℂ) * I)) + - (((( 4 : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * (((Real.log (4 : ℝ) : ℝ) : ℂ) ^ 2) * Complex.exp (-(((t * Real.log (4 : ℝ) : ℝ)) : ℂ) * I)) + - (((( 5 : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * (((Real.log (5 : ℝ) : ℝ) : ℂ) ^ 2) * Complex.exp (-(((t * Real.log (5 : ℝ) : ℝ)) : ℂ) * I)) + - (((( 6 : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * (((Real.log (6 : ℝ) : ℝ) : ℂ) ^ 2) * Complex.exp (-(((t * Real.log (6 : ℝ) : ℝ)) : ℂ) * I)) + - (((( 7 : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * (((Real.log (7 : ℝ) : ℝ) : ℂ) ^ 2) * Complex.exp (-(((t * Real.log (7 : ℝ) : ℝ)) : ℂ) * I)) + - (((( 8 : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * (((Real.log (8 : ℝ) : ℝ) : ℂ) ^ 2) * Complex.exp (-(((t * Real.log (8 : ℝ) : ℝ)) : ℂ) * I)) + - (((( 9 : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * (((Real.log (9 : ℝ) : ℝ) : ℂ) ^ 2) * Complex.exp (-(((t * Real.log (9 : ℝ) : ℝ)) : ℂ) * I)) + ((( 10 : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * Complex.exp (-(((t * Real.log (10 : ℝ) : ℝ)) : ℂ) * I) * (-(20 / ((((1 / 2 : ℂ) + (t : ℂ) * I)) - 1) ^ 3 - (6 * (((1 / 2 : ℂ) + (t : ℂ) * I)) + 6) / 720000 + (20 * (((1 / 2 : ℂ) + (t : ℂ) * I)) ^ 3 + 120 * (((1 / 2 : ℂ) + (t : ℂ) * I)) ^ 2 + 210 * (((1 / 2 : ℂ) + (t : ℂ) * I)) + 100) / 3024000000 - (42 * (((1 / 2 : ℂ) + (t : ℂ) * I)) ^ 5 + 630 * (((1 / 2 : ℂ) + (t : ℂ) * I)) ^ 4 + 3500 * (((1 / 2 : ℂ) + (t : ℂ) * I)) ^ 3 + 8820 * (((1 / 2 : ℂ) + (t : ℂ) * I)) ^ 2 + 9744 * (((1 / 2 : ℂ) + (t : ℂ) * I)) + 3528) / 12096000000000) + 2 * ((Real.log (10 : ℝ) : ℝ) : ℂ) * (-10 / ((((1 / 2 : ℂ) + (t : ℂ) * I)) - 1) ^ 2 + 1 / 120 - (3 * (((1 / 2 : ℂ) + (t : ℂ) * I)) ^ 2 + 6 * (((1 / 2 : ℂ) + (t : ℂ) * I)) + 2) / 720000 + (5 * (((1 / 2 : ℂ) + (t : ℂ) * I)) ^ 4 + 40 * (((1 / 2 : ℂ) + (t : ℂ) * I)) ^ 3 + 105 * (((1 / 2 : ℂ) + (t : ℂ) * I)) ^ 2 + 100 * (((1 / 2 : ℂ) + (t : ℂ) * I)) + 24) / 3024000000 - (7 * (((1 / 2 : ℂ) + (t : ℂ) * I)) ^ 6 + 126 * (((1 / 2 : ℂ) + (t : ℂ) * I)) ^ 5 + 875 * (((1 / 2 : ℂ) + (t : ℂ) * I)) ^ 4 + 2940 * (((1 / 2 : ℂ) + (t : ℂ) * I)) ^ 3 + 4872 * (((1 / 2 : ℂ) + (t : ℂ) * I)) ^ 2 + 3528 * (((1 / 2 : ℂ) + (t : ℂ) * I)) + 720) / 12096000000000) - (((Real.log (10 : ℝ) : ℝ) : ℂ) ^ 2) * (10 / ((((1 / 2 : ℂ) + (t : ℂ) * I)) - 1) + 1 / 2 + (((1 / 2 : ℂ) + (t : ℂ) * I)) / 120 - (((1 / 2 : ℂ) + (t : ℂ) * I)) * ((((1 / 2 : ℂ) + (t : ℂ) * I)) + 1) * ((((1 / 2 : ℂ) + (t : ℂ) * I)) + 2) / 720000 + (((1 / 2 : ℂ) + (t : ℂ) * I)) * ((((1 / 2 : ℂ) + (t : ℂ) * I)) + 1) * ((((1 / 2 : ℂ) + (t : ℂ) * I)) + 2) * ((((1 / 2 : ℂ) + (t : ℂ) * I)) + 3) * ((((1 / 2 : ℂ) + (t : ℂ) * I)) + 4) / 3024000000 - (((1 / 2 : ℂ) + (t : ℂ) * I)) * ((((1 / 2 : ℂ) + (t : ℂ) * I)) + 1) * ((((1 / 2 : ℂ) + (t : ℂ) * I)) + 2) * ((((1 / 2 : ℂ) + (t : ℂ) * I)) + 3) * ((((1 / 2 : ℂ) + (t : ℂ) * I)) + 4) * ((((1 / 2 : ℂ) + (t : ℂ) * I)) + 5) * ((((1 / 2 : ℂ) + (t : ℂ) * I)) + 6) / 12096000000000)))‖ ≤ 15 := by
  have hsum := norm_Aderiv2_sum_le_z4q8x t
  have hbd : ‖((( 10 : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * Complex.exp (-(((t * Real.log (10 : ℝ) : ℝ)) : ℂ) * I) * (-(20 / ((((1 / 2 : ℂ) + (t : ℂ) * I)) - 1) ^ 3 - (6 * (((1 / 2 : ℂ) + (t : ℂ) * I)) + 6) / 720000 + (20 * (((1 / 2 : ℂ) + (t : ℂ) * I)) ^ 3 + 120 * (((1 / 2 : ℂ) + (t : ℂ) * I)) ^ 2 + 210 * (((1 / 2 : ℂ) + (t : ℂ) * I)) + 100) / 3024000000 - (42 * (((1 / 2 : ℂ) + (t : ℂ) * I)) ^ 5 + 630 * (((1 / 2 : ℂ) + (t : ℂ) * I)) ^ 4 + 3500 * (((1 / 2 : ℂ) + (t : ℂ) * I)) ^ 3 + 8820 * (((1 / 2 : ℂ) + (t : ℂ) * I)) ^ 2 + 9744 * (((1 / 2 : ℂ) + (t : ℂ) * I)) + 3528) / 12096000000000) + 2 * ((Real.log (10 : ℝ) : ℝ) : ℂ) * (-10 / ((((1 / 2 : ℂ) + (t : ℂ) * I)) - 1) ^ 2 + 1 / 120 - (3 * (((1 / 2 : ℂ) + (t : ℂ) * I)) ^ 2 + 6 * (((1 / 2 : ℂ) + (t : ℂ) * I)) + 2) / 720000 + (5 * (((1 / 2 : ℂ) + (t : ℂ) * I)) ^ 4 + 40 * (((1 / 2 : ℂ) + (t : ℂ) * I)) ^ 3 + 105 * (((1 / 2 : ℂ) + (t : ℂ) * I)) ^ 2 + 100 * (((1 / 2 : ℂ) + (t : ℂ) * I)) + 24) / 3024000000 - (7 * (((1 / 2 : ℂ) + (t : ℂ) * I)) ^ 6 + 126 * (((1 / 2 : ℂ) + (t : ℂ) * I)) ^ 5 + 875 * (((1 / 2 : ℂ) + (t : ℂ) * I)) ^ 4 + 2940 * (((1 / 2 : ℂ) + (t : ℂ) * I)) ^ 3 + 4872 * (((1 / 2 : ℂ) + (t : ℂ) * I)) ^ 2 + 3528 * (((1 / 2 : ℂ) + (t : ℂ) * I)) + 720) / 12096000000000) - (((Real.log (10 : ℝ) : ℝ) : ℂ) ^ 2) * (10 / ((((1 / 2 : ℂ) + (t : ℂ) * I)) - 1) + 1 / 2 + (((1 / 2 : ℂ) + (t : ℂ) * I)) / 120 - (((1 / 2 : ℂ) + (t : ℂ) * I)) * ((((1 / 2 : ℂ) + (t : ℂ) * I)) + 1) * ((((1 / 2 : ℂ) + (t : ℂ) * I)) + 2) / 720000 + (((1 / 2 : ℂ) + (t : ℂ) * I)) * ((((1 / 2 : ℂ) + (t : ℂ) * I)) + 1) * ((((1 / 2 : ℂ) + (t : ℂ) * I)) + 2) * ((((1 / 2 : ℂ) + (t : ℂ) * I)) + 3) * ((((1 / 2 : ℂ) + (t : ℂ) * I)) + 4) / 3024000000 - (((1 / 2 : ℂ) + (t : ℂ) * I)) * ((((1 / 2 : ℂ) + (t : ℂ) * I)) + 1) * ((((1 / 2 : ℂ) + (t : ℂ) * I)) + 2) * ((((1 / 2 : ℂ) + (t : ℂ) * I)) + 3) * ((((1 / 2 : ℂ) + (t : ℂ) * I)) + 4) * ((((1 / 2 : ℂ) + (t : ℂ) * I)) + 5) * ((((1 / 2 : ℂ) + (t : ℂ) * I)) + 6) / 12096000000000))‖ ≤ 88 / 25 := by
    have hD := norm_D2_le_z4q8x ht0 ht1
    have hE : ‖Complex.exp (-(((t * Real.log (10 : ℝ) : ℝ)) : ℂ) * I)‖ = 1 := by
      rw [Complex.norm_exp]
      have hre : (-(((t * Real.log (10 : ℝ) : ℝ)) : ℂ) * I).re = 0 := by simp only [Complex.mul_re, Complex.neg_re, Complex.neg_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero, mul_one, zero_mul, sub_zero, neg_zero]
      rw [hre]; simp
    have ha : ‖((( 10 : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ)‖ ≤ 8 / 25 := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (by norm_num) _)]
      have hA := amp_bound_10_z4q8x
      rw [abs_le] at hA; linarith [hA.2]
    have hprodnorm : ‖((( 10 : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * Complex.exp (-(((t * Real.log (10 : ℝ) : ℝ)) : ℂ) * I) * (-(20 / ((((1 / 2 : ℂ) + (t : ℂ) * I)) - 1) ^ 3 - (6 * (((1 / 2 : ℂ) + (t : ℂ) * I)) + 6) / 720000 + (20 * (((1 / 2 : ℂ) + (t : ℂ) * I)) ^ 3 + 120 * (((1 / 2 : ℂ) + (t : ℂ) * I)) ^ 2 + 210 * (((1 / 2 : ℂ) + (t : ℂ) * I)) + 100) / 3024000000 - (42 * (((1 / 2 : ℂ) + (t : ℂ) * I)) ^ 5 + 630 * (((1 / 2 : ℂ) + (t : ℂ) * I)) ^ 4 + 3500 * (((1 / 2 : ℂ) + (t : ℂ) * I)) ^ 3 + 8820 * (((1 / 2 : ℂ) + (t : ℂ) * I)) ^ 2 + 9744 * (((1 / 2 : ℂ) + (t : ℂ) * I)) + 3528) / 12096000000000) + 2 * ((Real.log (10 : ℝ) : ℝ) : ℂ) * (-10 / ((((1 / 2 : ℂ) + (t : ℂ) * I)) - 1) ^ 2 + 1 / 120 - (3 * (((1 / 2 : ℂ) + (t : ℂ) * I)) ^ 2 + 6 * (((1 / 2 : ℂ) + (t : ℂ) * I)) + 2) / 720000 + (5 * (((1 / 2 : ℂ) + (t : ℂ) * I)) ^ 4 + 40 * (((1 / 2 : ℂ) + (t : ℂ) * I)) ^ 3 + 105 * (((1 / 2 : ℂ) + (t : ℂ) * I)) ^ 2 + 100 * (((1 / 2 : ℂ) + (t : ℂ) * I)) + 24) / 3024000000 - (7 * (((1 / 2 : ℂ) + (t : ℂ) * I)) ^ 6 + 126 * (((1 / 2 : ℂ) + (t : ℂ) * I)) ^ 5 + 875 * (((1 / 2 : ℂ) + (t : ℂ) * I)) ^ 4 + 2940 * (((1 / 2 : ℂ) + (t : ℂ) * I)) ^ 3 + 4872 * (((1 / 2 : ℂ) + (t : ℂ) * I)) ^ 2 + 3528 * (((1 / 2 : ℂ) + (t : ℂ) * I)) + 720) / 12096000000000) - (((Real.log (10 : ℝ) : ℝ) : ℂ) ^ 2) * (10 / ((((1 / 2 : ℂ) + (t : ℂ) * I)) - 1) + 1 / 2 + (((1 / 2 : ℂ) + (t : ℂ) * I)) / 120 - (((1 / 2 : ℂ) + (t : ℂ) * I)) * ((((1 / 2 : ℂ) + (t : ℂ) * I)) + 1) * ((((1 / 2 : ℂ) + (t : ℂ) * I)) + 2) / 720000 + (((1 / 2 : ℂ) + (t : ℂ) * I)) * ((((1 / 2 : ℂ) + (t : ℂ) * I)) + 1) * ((((1 / 2 : ℂ) + (t : ℂ) * I)) + 2) * ((((1 / 2 : ℂ) + (t : ℂ) * I)) + 3) * ((((1 / 2 : ℂ) + (t : ℂ) * I)) + 4) / 3024000000 - (((1 / 2 : ℂ) + (t : ℂ) * I)) * ((((1 / 2 : ℂ) + (t : ℂ) * I)) + 1) * ((((1 / 2 : ℂ) + (t : ℂ) * I)) + 2) * ((((1 / 2 : ℂ) + (t : ℂ) * I)) + 3) * ((((1 / 2 : ℂ) + (t : ℂ) * I)) + 4) * ((((1 / 2 : ℂ) + (t : ℂ) * I)) + 5) * ((((1 / 2 : ℂ) + (t : ℂ) * I)) + 6) / 12096000000000))‖ = ‖((( 10 : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ)‖ * ‖-(20 / ((((1 / 2 : ℂ) + (t : ℂ) * I)) - 1) ^ 3 - (6 * (((1 / 2 : ℂ) + (t : ℂ) * I)) + 6) / 720000 + (20 * (((1 / 2 : ℂ) + (t : ℂ) * I)) ^ 3 + 120 * (((1 / 2 : ℂ) + (t : ℂ) * I)) ^ 2 + 210 * (((1 / 2 : ℂ) + (t : ℂ) * I)) + 100) / 3024000000 - (42 * (((1 / 2 : ℂ) + (t : ℂ) * I)) ^ 5 + 630 * (((1 / 2 : ℂ) + (t : ℂ) * I)) ^ 4 + 3500 * (((1 / 2 : ℂ) + (t : ℂ) * I)) ^ 3 + 8820 * (((1 / 2 : ℂ) + (t : ℂ) * I)) ^ 2 + 9744 * (((1 / 2 : ℂ) + (t : ℂ) * I)) + 3528) / 12096000000000) + 2 * ((Real.log (10 : ℝ) : ℝ) : ℂ) * (-10 / ((((1 / 2 : ℂ) + (t : ℂ) * I)) - 1) ^ 2 + 1 / 120 - (3 * (((1 / 2 : ℂ) + (t : ℂ) * I)) ^ 2 + 6 * (((1 / 2 : ℂ) + (t : ℂ) * I)) + 2) / 720000 + (5 * (((1 / 2 : ℂ) + (t : ℂ) * I)) ^ 4 + 40 * (((1 / 2 : ℂ) + (t : ℂ) * I)) ^ 3 + 105 * (((1 / 2 : ℂ) + (t : ℂ) * I)) ^ 2 + 100 * (((1 / 2 : ℂ) + (t : ℂ) * I)) + 24) / 3024000000 - (7 * (((1 / 2 : ℂ) + (t : ℂ) * I)) ^ 6 + 126 * (((1 / 2 : ℂ) + (t : ℂ) * I)) ^ 5 + 875 * (((1 / 2 : ℂ) + (t : ℂ) * I)) ^ 4 + 2940 * (((1 / 2 : ℂ) + (t : ℂ) * I)) ^ 3 + 4872 * (((1 / 2 : ℂ) + (t : ℂ) * I)) ^ 2 + 3528 * (((1 / 2 : ℂ) + (t : ℂ) * I)) + 720) / 12096000000000) - (((Real.log (10 : ℝ) : ℝ) : ℂ) ^ 2) * (10 / ((((1 / 2 : ℂ) + (t : ℂ) * I)) - 1) + 1 / 2 + (((1 / 2 : ℂ) + (t : ℂ) * I)) / 120 - (((1 / 2 : ℂ) + (t : ℂ) * I)) * ((((1 / 2 : ℂ) + (t : ℂ) * I)) + 1) * ((((1 / 2 : ℂ) + (t : ℂ) * I)) + 2) / 720000 + (((1 / 2 : ℂ) + (t : ℂ) * I)) * ((((1 / 2 : ℂ) + (t : ℂ) * I)) + 1) * ((((1 / 2 : ℂ) + (t : ℂ) * I)) + 2) * ((((1 / 2 : ℂ) + (t : ℂ) * I)) + 3) * ((((1 / 2 : ℂ) + (t : ℂ) * I)) + 4) / 3024000000 - (((1 / 2 : ℂ) + (t : ℂ) * I)) * ((((1 / 2 : ℂ) + (t : ℂ) * I)) + 1) * ((((1 / 2 : ℂ) + (t : ℂ) * I)) + 2) * ((((1 / 2 : ℂ) + (t : ℂ) * I)) + 3) * ((((1 / 2 : ℂ) + (t : ℂ) * I)) + 4) * ((((1 / 2 : ℂ) + (t : ℂ) * I)) + 5) * ((((1 / 2 : ℂ) + (t : ℂ) * I)) + 6) / 12096000000000)‖ := by
      rw [norm_mul, norm_mul, hE, mul_one]
    rw [hprodnorm]
    refine (mul_le_mul ha hD (norm_nonneg _) (by norm_num)).trans ?_
    norm_num
  have heq : (- (((( 2 : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * (((Real.log (2 : ℝ) : ℝ) : ℂ) ^ 2) * Complex.exp (-(((t * Real.log (2 : ℝ) : ℝ)) : ℂ) * I)) + - (((( 3 : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * (((Real.log (3 : ℝ) : ℝ) : ℂ) ^ 2) * Complex.exp (-(((t * Real.log (3 : ℝ) : ℝ)) : ℂ) * I)) + - (((( 4 : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * (((Real.log (4 : ℝ) : ℝ) : ℂ) ^ 2) * Complex.exp (-(((t * Real.log (4 : ℝ) : ℝ)) : ℂ) * I)) + - (((( 5 : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * (((Real.log (5 : ℝ) : ℝ) : ℂ) ^ 2) * Complex.exp (-(((t * Real.log (5 : ℝ) : ℝ)) : ℂ) * I)) + - (((( 6 : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * (((Real.log (6 : ℝ) : ℝ) : ℂ) ^ 2) * Complex.exp (-(((t * Real.log (6 : ℝ) : ℝ)) : ℂ) * I)) + - (((( 7 : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * (((Real.log (7 : ℝ) : ℝ) : ℂ) ^ 2) * Complex.exp (-(((t * Real.log (7 : ℝ) : ℝ)) : ℂ) * I)) + - (((( 8 : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * (((Real.log (8 : ℝ) : ℝ) : ℂ) ^ 2) * Complex.exp (-(((t * Real.log (8 : ℝ) : ℝ)) : ℂ) * I)) + - (((( 9 : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * (((Real.log (9 : ℝ) : ℝ) : ℂ) ^ 2) * Complex.exp (-(((t * Real.log (9 : ℝ) : ℝ)) : ℂ) * I)) + ((( 10 : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * Complex.exp (-(((t * Real.log (10 : ℝ) : ℝ)) : ℂ) * I) * (-(20 / ((((1 / 2 : ℂ) + (t : ℂ) * I)) - 1) ^ 3 - (6 * (((1 / 2 : ℂ) + (t : ℂ) * I)) + 6) / 720000 + (20 * (((1 / 2 : ℂ) + (t : ℂ) * I)) ^ 3 + 120 * (((1 / 2 : ℂ) + (t : ℂ) * I)) ^ 2 + 210 * (((1 / 2 : ℂ) + (t : ℂ) * I)) + 100) / 3024000000 - (42 * (((1 / 2 : ℂ) + (t : ℂ) * I)) ^ 5 + 630 * (((1 / 2 : ℂ) + (t : ℂ) * I)) ^ 4 + 3500 * (((1 / 2 : ℂ) + (t : ℂ) * I)) ^ 3 + 8820 * (((1 / 2 : ℂ) + (t : ℂ) * I)) ^ 2 + 9744 * (((1 / 2 : ℂ) + (t : ℂ) * I)) + 3528) / 12096000000000) + 2 * ((Real.log (10 : ℝ) : ℝ) : ℂ) * (-10 / ((((1 / 2 : ℂ) + (t : ℂ) * I)) - 1) ^ 2 + 1 / 120 - (3 * (((1 / 2 : ℂ) + (t : ℂ) * I)) ^ 2 + 6 * (((1 / 2 : ℂ) + (t : ℂ) * I)) + 2) / 720000 + (5 * (((1 / 2 : ℂ) + (t : ℂ) * I)) ^ 4 + 40 * (((1 / 2 : ℂ) + (t : ℂ) * I)) ^ 3 + 105 * (((1 / 2 : ℂ) + (t : ℂ) * I)) ^ 2 + 100 * (((1 / 2 : ℂ) + (t : ℂ) * I)) + 24) / 3024000000 - (7 * (((1 / 2 : ℂ) + (t : ℂ) * I)) ^ 6 + 126 * (((1 / 2 : ℂ) + (t : ℂ) * I)) ^ 5 + 875 * (((1 / 2 : ℂ) + (t : ℂ) * I)) ^ 4 + 2940 * (((1 / 2 : ℂ) + (t : ℂ) * I)) ^ 3 + 4872 * (((1 / 2 : ℂ) + (t : ℂ) * I)) ^ 2 + 3528 * (((1 / 2 : ℂ) + (t : ℂ) * I)) + 720) / 12096000000000) - (((Real.log (10 : ℝ) : ℝ) : ℂ) ^ 2) * (10 / ((((1 / 2 : ℂ) + (t : ℂ) * I)) - 1) + 1 / 2 + (((1 / 2 : ℂ) + (t : ℂ) * I)) / 120 - (((1 / 2 : ℂ) + (t : ℂ) * I)) * ((((1 / 2 : ℂ) + (t : ℂ) * I)) + 1) * ((((1 / 2 : ℂ) + (t : ℂ) * I)) + 2) / 720000 + (((1 / 2 : ℂ) + (t : ℂ) * I)) * ((((1 / 2 : ℂ) + (t : ℂ) * I)) + 1) * ((((1 / 2 : ℂ) + (t : ℂ) * I)) + 2) * ((((1 / 2 : ℂ) + (t : ℂ) * I)) + 3) * ((((1 / 2 : ℂ) + (t : ℂ) * I)) + 4) / 3024000000 - (((1 / 2 : ℂ) + (t : ℂ) * I)) * ((((1 / 2 : ℂ) + (t : ℂ) * I)) + 1) * ((((1 / 2 : ℂ) + (t : ℂ) * I)) + 2) * ((((1 / 2 : ℂ) + (t : ℂ) * I)) + 3) * ((((1 / 2 : ℂ) + (t : ℂ) * I)) + 4) * ((((1 / 2 : ℂ) + (t : ℂ) * I)) + 5) * ((((1 / 2 : ℂ) + (t : ℂ) * I)) + 6) / 12096000000000))) = (- (((( 2 : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * (((Real.log (2 : ℝ) : ℝ) : ℂ) ^ 2) * Complex.exp (-(((t * Real.log (2 : ℝ) : ℝ)) : ℂ) * I)) + - (((( 3 : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * (((Real.log (3 : ℝ) : ℝ) : ℂ) ^ 2) * Complex.exp (-(((t * Real.log (3 : ℝ) : ℝ)) : ℂ) * I)) + - (((( 4 : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * (((Real.log (4 : ℝ) : ℝ) : ℂ) ^ 2) * Complex.exp (-(((t * Real.log (4 : ℝ) : ℝ)) : ℂ) * I)) + - (((( 5 : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * (((Real.log (5 : ℝ) : ℝ) : ℂ) ^ 2) * Complex.exp (-(((t * Real.log (5 : ℝ) : ℝ)) : ℂ) * I)) + - (((( 6 : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * (((Real.log (6 : ℝ) : ℝ) : ℂ) ^ 2) * Complex.exp (-(((t * Real.log (6 : ℝ) : ℝ)) : ℂ) * I)) + - (((( 7 : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * (((Real.log (7 : ℝ) : ℝ) : ℂ) ^ 2) * Complex.exp (-(((t * Real.log (7 : ℝ) : ℝ)) : ℂ) * I)) + - (((( 8 : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * (((Real.log (8 : ℝ) : ℝ) : ℂ) ^ 2) * Complex.exp (-(((t * Real.log (8 : ℝ) : ℝ)) : ℂ) * I)) + - (((( 9 : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * (((Real.log (9 : ℝ) : ℝ) : ℂ) ^ 2) * Complex.exp (-(((t * Real.log (9 : ℝ) : ℝ)) : ℂ) * I))) + (((( 10 : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * Complex.exp (-(((t * Real.log (10 : ℝ) : ℝ)) : ℂ) * I) * (-(20 / ((((1 / 2 : ℂ) + (t : ℂ) * I)) - 1) ^ 3 - (6 * (((1 / 2 : ℂ) + (t : ℂ) * I)) + 6) / 720000 + (20 * (((1 / 2 : ℂ) + (t : ℂ) * I)) ^ 3 + 120 * (((1 / 2 : ℂ) + (t : ℂ) * I)) ^ 2 + 210 * (((1 / 2 : ℂ) + (t : ℂ) * I)) + 100) / 3024000000 - (42 * (((1 / 2 : ℂ) + (t : ℂ) * I)) ^ 5 + 630 * (((1 / 2 : ℂ) + (t : ℂ) * I)) ^ 4 + 3500 * (((1 / 2 : ℂ) + (t : ℂ) * I)) ^ 3 + 8820 * (((1 / 2 : ℂ) + (t : ℂ) * I)) ^ 2 + 9744 * (((1 / 2 : ℂ) + (t : ℂ) * I)) + 3528) / 12096000000000) + 2 * ((Real.log (10 : ℝ) : ℝ) : ℂ) * (-10 / ((((1 / 2 : ℂ) + (t : ℂ) * I)) - 1) ^ 2 + 1 / 120 - (3 * (((1 / 2 : ℂ) + (t : ℂ) * I)) ^ 2 + 6 * (((1 / 2 : ℂ) + (t : ℂ) * I)) + 2) / 720000 + (5 * (((1 / 2 : ℂ) + (t : ℂ) * I)) ^ 4 + 40 * (((1 / 2 : ℂ) + (t : ℂ) * I)) ^ 3 + 105 * (((1 / 2 : ℂ) + (t : ℂ) * I)) ^ 2 + 100 * (((1 / 2 : ℂ) + (t : ℂ) * I)) + 24) / 3024000000 - (7 * (((1 / 2 : ℂ) + (t : ℂ) * I)) ^ 6 + 126 * (((1 / 2 : ℂ) + (t : ℂ) * I)) ^ 5 + 875 * (((1 / 2 : ℂ) + (t : ℂ) * I)) ^ 4 + 2940 * (((1 / 2 : ℂ) + (t : ℂ) * I)) ^ 3 + 4872 * (((1 / 2 : ℂ) + (t : ℂ) * I)) ^ 2 + 3528 * (((1 / 2 : ℂ) + (t : ℂ) * I)) + 720) / 12096000000000) - (((Real.log (10 : ℝ) : ℝ) : ℂ) ^ 2) * (10 / ((((1 / 2 : ℂ) + (t : ℂ) * I)) - 1) + 1 / 2 + (((1 / 2 : ℂ) + (t : ℂ) * I)) / 120 - (((1 / 2 : ℂ) + (t : ℂ) * I)) * ((((1 / 2 : ℂ) + (t : ℂ) * I)) + 1) * ((((1 / 2 : ℂ) + (t : ℂ) * I)) + 2) / 720000 + (((1 / 2 : ℂ) + (t : ℂ) * I)) * ((((1 / 2 : ℂ) + (t : ℂ) * I)) + 1) * ((((1 / 2 : ℂ) + (t : ℂ) * I)) + 2) * ((((1 / 2 : ℂ) + (t : ℂ) * I)) + 3) * ((((1 / 2 : ℂ) + (t : ℂ) * I)) + 4) / 3024000000 - (((1 / 2 : ℂ) + (t : ℂ) * I)) * ((((1 / 2 : ℂ) + (t : ℂ) * I)) + 1) * ((((1 / 2 : ℂ) + (t : ℂ) * I)) + 2) * ((((1 / 2 : ℂ) + (t : ℂ) * I)) + 3) * ((((1 / 2 : ℂ) + (t : ℂ) * I)) + 4) * ((((1 / 2 : ℂ) + (t : ℂ) * I)) + 5) * ((((1 / 2 : ℂ) + (t : ℂ) * I)) + 6) / 12096000000000))) := by ring
  rw [heq]
  calc ‖(- (((( 2 : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * (((Real.log (2 : ℝ) : ℝ) : ℂ) ^ 2) * Complex.exp (-(((t * Real.log (2 : ℝ) : ℝ)) : ℂ) * I)) + - (((( 3 : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * (((Real.log (3 : ℝ) : ℝ) : ℂ) ^ 2) * Complex.exp (-(((t * Real.log (3 : ℝ) : ℝ)) : ℂ) * I)) + - (((( 4 : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * (((Real.log (4 : ℝ) : ℝ) : ℂ) ^ 2) * Complex.exp (-(((t * Real.log (4 : ℝ) : ℝ)) : ℂ) * I)) + - (((( 5 : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * (((Real.log (5 : ℝ) : ℝ) : ℂ) ^ 2) * Complex.exp (-(((t * Real.log (5 : ℝ) : ℝ)) : ℂ) * I)) + - (((( 6 : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * (((Real.log (6 : ℝ) : ℝ) : ℂ) ^ 2) * Complex.exp (-(((t * Real.log (6 : ℝ) : ℝ)) : ℂ) * I)) + - (((( 7 : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * (((Real.log (7 : ℝ) : ℝ) : ℂ) ^ 2) * Complex.exp (-(((t * Real.log (7 : ℝ) : ℝ)) : ℂ) * I)) + - (((( 8 : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * (((Real.log (8 : ℝ) : ℝ) : ℂ) ^ 2) * Complex.exp (-(((t * Real.log (8 : ℝ) : ℝ)) : ℂ) * I)) + - (((( 9 : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * (((Real.log (9 : ℝ) : ℝ) : ℂ) ^ 2) * Complex.exp (-(((t * Real.log (9 : ℝ) : ℝ)) : ℂ) * I))) + (((( 10 : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * Complex.exp (-(((t * Real.log (10 : ℝ) : ℝ)) : ℂ) * I) * (-(20 / ((((1 / 2 : ℂ) + (t : ℂ) * I)) - 1) ^ 3 - (6 * (((1 / 2 : ℂ) + (t : ℂ) * I)) + 6) / 720000 + (20 * (((1 / 2 : ℂ) + (t : ℂ) * I)) ^ 3 + 120 * (((1 / 2 : ℂ) + (t : ℂ) * I)) ^ 2 + 210 * (((1 / 2 : ℂ) + (t : ℂ) * I)) + 100) / 3024000000 - (42 * (((1 / 2 : ℂ) + (t : ℂ) * I)) ^ 5 + 630 * (((1 / 2 : ℂ) + (t : ℂ) * I)) ^ 4 + 3500 * (((1 / 2 : ℂ) + (t : ℂ) * I)) ^ 3 + 8820 * (((1 / 2 : ℂ) + (t : ℂ) * I)) ^ 2 + 9744 * (((1 / 2 : ℂ) + (t : ℂ) * I)) + 3528) / 12096000000000) + 2 * ((Real.log (10 : ℝ) : ℝ) : ℂ) * (-10 / ((((1 / 2 : ℂ) + (t : ℂ) * I)) - 1) ^ 2 + 1 / 120 - (3 * (((1 / 2 : ℂ) + (t : ℂ) * I)) ^ 2 + 6 * (((1 / 2 : ℂ) + (t : ℂ) * I)) + 2) / 720000 + (5 * (((1 / 2 : ℂ) + (t : ℂ) * I)) ^ 4 + 40 * (((1 / 2 : ℂ) + (t : ℂ) * I)) ^ 3 + 105 * (((1 / 2 : ℂ) + (t : ℂ) * I)) ^ 2 + 100 * (((1 / 2 : ℂ) + (t : ℂ) * I)) + 24) / 3024000000 - (7 * (((1 / 2 : ℂ) + (t : ℂ) * I)) ^ 6 + 126 * (((1 / 2 : ℂ) + (t : ℂ) * I)) ^ 5 + 875 * (((1 / 2 : ℂ) + (t : ℂ) * I)) ^ 4 + 2940 * (((1 / 2 : ℂ) + (t : ℂ) * I)) ^ 3 + 4872 * (((1 / 2 : ℂ) + (t : ℂ) * I)) ^ 2 + 3528 * (((1 / 2 : ℂ) + (t : ℂ) * I)) + 720) / 12096000000000) - (((Real.log (10 : ℝ) : ℝ) : ℂ) ^ 2) * (10 / ((((1 / 2 : ℂ) + (t : ℂ) * I)) - 1) + 1 / 2 + (((1 / 2 : ℂ) + (t : ℂ) * I)) / 120 - (((1 / 2 : ℂ) + (t : ℂ) * I)) * ((((1 / 2 : ℂ) + (t : ℂ) * I)) + 1) * ((((1 / 2 : ℂ) + (t : ℂ) * I)) + 2) / 720000 + (((1 / 2 : ℂ) + (t : ℂ) * I)) * ((((1 / 2 : ℂ) + (t : ℂ) * I)) + 1) * ((((1 / 2 : ℂ) + (t : ℂ) * I)) + 2) * ((((1 / 2 : ℂ) + (t : ℂ) * I)) + 3) * ((((1 / 2 : ℂ) + (t : ℂ) * I)) + 4) / 3024000000 - (((1 / 2 : ℂ) + (t : ℂ) * I)) * ((((1 / 2 : ℂ) + (t : ℂ) * I)) + 1) * ((((1 / 2 : ℂ) + (t : ℂ) * I)) + 2) * ((((1 / 2 : ℂ) + (t : ℂ) * I)) + 3) * ((((1 / 2 : ℂ) + (t : ℂ) * I)) + 4) * ((((1 / 2 : ℂ) + (t : ℂ) * I)) + 5) * ((((1 / 2 : ℂ) + (t : ℂ) * I)) + 6) / 12096000000000)))‖ ≤ ‖- (((( 2 : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * (((Real.log (2 : ℝ) : ℝ) : ℂ) ^ 2) * Complex.exp (-(((t * Real.log (2 : ℝ) : ℝ)) : ℂ) * I)) + - (((( 3 : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * (((Real.log (3 : ℝ) : ℝ) : ℂ) ^ 2) * Complex.exp (-(((t * Real.log (3 : ℝ) : ℝ)) : ℂ) * I)) + - (((( 4 : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * (((Real.log (4 : ℝ) : ℝ) : ℂ) ^ 2) * Complex.exp (-(((t * Real.log (4 : ℝ) : ℝ)) : ℂ) * I)) + - (((( 5 : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * (((Real.log (5 : ℝ) : ℝ) : ℂ) ^ 2) * Complex.exp (-(((t * Real.log (5 : ℝ) : ℝ)) : ℂ) * I)) + - (((( 6 : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * (((Real.log (6 : ℝ) : ℝ) : ℂ) ^ 2) * Complex.exp (-(((t * Real.log (6 : ℝ) : ℝ)) : ℂ) * I)) + - (((( 7 : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * (((Real.log (7 : ℝ) : ℝ) : ℂ) ^ 2) * Complex.exp (-(((t * Real.log (7 : ℝ) : ℝ)) : ℂ) * I)) + - (((( 8 : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * (((Real.log (8 : ℝ) : ℝ) : ℂ) ^ 2) * Complex.exp (-(((t * Real.log (8 : ℝ) : ℝ)) : ℂ) * I)) + - (((( 9 : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * (((Real.log (9 : ℝ) : ℝ) : ℂ) ^ 2) * Complex.exp (-(((t * Real.log (9 : ℝ) : ℝ)) : ℂ) * I))‖ + ‖((( 10 : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * Complex.exp (-(((t * Real.log (10 : ℝ) : ℝ)) : ℂ) * I) * (-(20 / ((((1 / 2 : ℂ) + (t : ℂ) * I)) - 1) ^ 3 - (6 * (((1 / 2 : ℂ) + (t : ℂ) * I)) + 6) / 720000 + (20 * (((1 / 2 : ℂ) + (t : ℂ) * I)) ^ 3 + 120 * (((1 / 2 : ℂ) + (t : ℂ) * I)) ^ 2 + 210 * (((1 / 2 : ℂ) + (t : ℂ) * I)) + 100) / 3024000000 - (42 * (((1 / 2 : ℂ) + (t : ℂ) * I)) ^ 5 + 630 * (((1 / 2 : ℂ) + (t : ℂ) * I)) ^ 4 + 3500 * (((1 / 2 : ℂ) + (t : ℂ) * I)) ^ 3 + 8820 * (((1 / 2 : ℂ) + (t : ℂ) * I)) ^ 2 + 9744 * (((1 / 2 : ℂ) + (t : ℂ) * I)) + 3528) / 12096000000000) + 2 * ((Real.log (10 : ℝ) : ℝ) : ℂ) * (-10 / ((((1 / 2 : ℂ) + (t : ℂ) * I)) - 1) ^ 2 + 1 / 120 - (3 * (((1 / 2 : ℂ) + (t : ℂ) * I)) ^ 2 + 6 * (((1 / 2 : ℂ) + (t : ℂ) * I)) + 2) / 720000 + (5 * (((1 / 2 : ℂ) + (t : ℂ) * I)) ^ 4 + 40 * (((1 / 2 : ℂ) + (t : ℂ) * I)) ^ 3 + 105 * (((1 / 2 : ℂ) + (t : ℂ) * I)) ^ 2 + 100 * (((1 / 2 : ℂ) + (t : ℂ) * I)) + 24) / 3024000000 - (7 * (((1 / 2 : ℂ) + (t : ℂ) * I)) ^ 6 + 126 * (((1 / 2 : ℂ) + (t : ℂ) * I)) ^ 5 + 875 * (((1 / 2 : ℂ) + (t : ℂ) * I)) ^ 4 + 2940 * (((1 / 2 : ℂ) + (t : ℂ) * I)) ^ 3 + 4872 * (((1 / 2 : ℂ) + (t : ℂ) * I)) ^ 2 + 3528 * (((1 / 2 : ℂ) + (t : ℂ) * I)) + 720) / 12096000000000) - (((Real.log (10 : ℝ) : ℝ) : ℂ) ^ 2) * (10 / ((((1 / 2 : ℂ) + (t : ℂ) * I)) - 1) + 1 / 2 + (((1 / 2 : ℂ) + (t : ℂ) * I)) / 120 - (((1 / 2 : ℂ) + (t : ℂ) * I)) * ((((1 / 2 : ℂ) + (t : ℂ) * I)) + 1) * ((((1 / 2 : ℂ) + (t : ℂ) * I)) + 2) / 720000 + (((1 / 2 : ℂ) + (t : ℂ) * I)) * ((((1 / 2 : ℂ) + (t : ℂ) * I)) + 1) * ((((1 / 2 : ℂ) + (t : ℂ) * I)) + 2) * ((((1 / 2 : ℂ) + (t : ℂ) * I)) + 3) * ((((1 / 2 : ℂ) + (t : ℂ) * I)) + 4) / 3024000000 - (((1 / 2 : ℂ) + (t : ℂ) * I)) * ((((1 / 2 : ℂ) + (t : ℂ) * I)) + 1) * ((((1 / 2 : ℂ) + (t : ℂ) * I)) + 2) * ((((1 / 2 : ℂ) + (t : ℂ) * I)) + 3) * ((((1 / 2 : ℂ) + (t : ℂ) * I)) + 4) * ((((1 / 2 : ℂ) + (t : ℂ) * I)) + 5) * ((((1 / 2 : ℂ) + (t : ℂ) * I)) + 6) / 12096000000000))‖ := norm_add_le _ _
    _ ≤ 46 / 5 + 88 / 25 := by linarith
    _ ≤ 15 := by norm_num
/-- `A` is the main term of the order-eight expansion at cutoff ten. -/
private lemma Aexpr_eq_plan_z4q8x (t : ℝ) :
    (1 + ((( 2 : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * Complex.exp (-(((t * Real.log (2 : ℝ) : ℝ)) : ℂ) * I) + ((( 3 : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * Complex.exp (-(((t * Real.log (3 : ℝ) : ℝ)) : ℂ) * I) + ((( 4 : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * Complex.exp (-(((t * Real.log (4 : ℝ) : ℝ)) : ℂ) * I) + ((( 5 : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * Complex.exp (-(((t * Real.log (5 : ℝ) : ℝ)) : ℂ) * I) + ((( 6 : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * Complex.exp (-(((t * Real.log (6 : ℝ) : ℝ)) : ℂ) * I) + ((( 7 : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * Complex.exp (-(((t * Real.log (7 : ℝ) : ℝ)) : ℂ) * I) + ((( 8 : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * Complex.exp (-(((t * Real.log (8 : ℝ) : ℝ)) : ℂ) * I) + ((( 9 : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * Complex.exp (-(((t * Real.log (9 : ℝ) : ℝ)) : ℂ) * I) + ((( 10 : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * Complex.exp (-(((t * Real.log (10 : ℝ) : ℝ)) : ℂ) * I) * (10 / ((((1 / 2 : ℂ) + (t : ℂ) * I)) - 1) + 1 / 2 + (((1 / 2 : ℂ) + (t : ℂ) * I)) / 120 - (((1 / 2 : ℂ) + (t : ℂ) * I)) * ((((1 / 2 : ℂ) + (t : ℂ) * I)) + 1) * ((((1 / 2 : ℂ) + (t : ℂ) * I)) + 2) / 720000 + (((1 / 2 : ℂ) + (t : ℂ) * I)) * ((((1 / 2 : ℂ) + (t : ℂ) * I)) + 1) * ((((1 / 2 : ℂ) + (t : ℂ) * I)) + 2) * ((((1 / 2 : ℂ) + (t : ℂ) * I)) + 3) * ((((1 / 2 : ℂ) + (t : ℂ) * I)) + 4) / 3024000000 - (((1 / 2 : ℂ) + (t : ℂ) * I)) * ((((1 / 2 : ℂ) + (t : ℂ) * I)) + 1) * ((((1 / 2 : ℂ) + (t : ℂ) * I)) + 2) * ((((1 / 2 : ℂ) + (t : ℂ) * I)) + 3) * ((((1 / 2 : ℂ) + (t : ℂ) * I)) + 4) * ((((1 / 2 : ℂ) + (t : ℂ) * I)) + 5) * ((((1 / 2 : ℂ) + (t : ℂ) * I)) + 6) / 12096000000000)) =
      (∑ n ∈ Finset.range (10 + 1), 1 / (n : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)) +
      (10 : ℂ) ^ (1 - ((1 / 2 : ℂ) + (t : ℂ) * I)) / (((1 / 2 : ℂ) + (t : ℂ) * I) - 1) - (10 : ℂ) ^ (-((1 / 2 : ℂ) + (t : ℂ) * I)) / 2 +
      ((1 / 2 : ℂ) + (t : ℂ) * I) * (10 : ℂ) ^ (-((1 / 2 : ℂ) + (t : ℂ) * I) - 1) / 12 -
      ((1 / 2 : ℂ) + (t : ℂ) * I) * (((1 / 2 : ℂ) + (t : ℂ) * I) + 1) * (((1 / 2 : ℂ) + (t : ℂ) * I) + 2) / 720 * (10 : ℂ) ^ (-((1 / 2 : ℂ) + (t : ℂ) * I) - 3) +
      ((1 / 2 : ℂ) + (t : ℂ) * I) * (((1 / 2 : ℂ) + (t : ℂ) * I) + 1) * (((1 / 2 : ℂ) + (t : ℂ) * I) + 2) * (((1 / 2 : ℂ) + (t : ℂ) * I) + 3) * (((1 / 2 : ℂ) + (t : ℂ) * I) + 4) / 30240 *
        (10 : ℂ) ^ (-((1 / 2 : ℂ) + (t : ℂ) * I) - 5) -
      ((1 / 2 : ℂ) + (t : ℂ) * I) * (((1 / 2 : ℂ) + (t : ℂ) * I) + 1) * (((1 / 2 : ℂ) + (t : ℂ) * I) + 2) * (((1 / 2 : ℂ) + (t : ℂ) * I) + 3) * (((1 / 2 : ℂ) + (t : ℂ) * I) + 4) *
        (((1 / 2 : ℂ) + (t : ℂ) * I) + 5) * (((1 / 2 : ℂ) + (t : ℂ) * I) + 6) / 1209600 * (10 : ℂ) ^ (-((1 / 2 : ℂ) + (t : ℂ) * I) - 7) := by
  have h2 := cpow_neg_line_exp_z4q8x 2 (by norm_num) t
  have h3 := cpow_neg_line_exp_z4q8x 3 (by norm_num) t
  have h4 := cpow_neg_line_exp_z4q8x 4 (by norm_num) t
  have h5 := cpow_neg_line_exp_z4q8x 5 (by norm_num) t
  have h6 := cpow_neg_line_exp_z4q8x 6 (by norm_num) t
  have h7 := cpow_neg_line_exp_z4q8x 7 (by norm_num) t
  have h8 := cpow_neg_line_exp_z4q8x 8 (by norm_num) t
  have h9 := cpow_neg_line_exp_z4q8x 9 (by norm_num) t
  have h10 := cpow_neg_line_exp_z4q8x 10 (by norm_num) t
  simp only [Nat.cast_ofNat] at h2 h3 h4 h5 h6 h7 h8 h9 h10
  rw [← h2, ← h3, ← h4, ← h5, ← h6, ← h7, ← h8, ← h9, ← h10]
  set s : ℂ := (1 / 2 : ℂ) + (t : ℂ) * I with hsdef
  have hs0 : s ≠ 0 := by
    intro h; have := congrArg Complex.re h; simp [hsdef] at this
  have hs1 : s ≠ 1 := by
    intro h; have := congrArg Complex.re h; simp [hsdef] at this
  have hs : (∑ n ∈ Finset.range (10 + 1), 1 / (n : ℂ) ^ s) =
      1 + (2:ℂ)^(-s) + (3:ℂ)^(-s) + (4:ℂ)^(-s) + (5:ℂ)^(-s) + (6:ℂ)^(-s) +
        (7:ℂ)^(-s) + (8:ℂ)^(-s) + (9:ℂ)^(-s) + (10:ℂ)^(-s) := by
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.cast_zero, Nat.cast_one,
      Nat.cast_ofNat, Complex.zero_cpow hs0, Complex.one_cpow, Complex.cpow_neg, one_div,
      zero_add, inv_zero, inv_one]
  rw [hs]
  rw [show (10 : ℂ) ^ (1 - s) = 10 * (10 : ℂ) ^ (-s) by
      rw [sub_eq_add_neg, Complex.cpow_add _ _ (by norm_num : (10 : ℂ) ≠ 0), Complex.cpow_one],
    Complex.cpow_sub _ 1 (by norm_num : (10 : ℂ) ≠ 0), Complex.cpow_one,
    Complex.cpow_sub _ 3 (by norm_num : (10 : ℂ) ≠ 0), Complex.cpow_ofNat,
    Complex.cpow_sub _ 5 (by norm_num : (10 : ℂ) ≠ 0), Complex.cpow_ofNat,
    Complex.cpow_sub _ 7 (by norm_num : (10 : ℂ) ≠ 0), Complex.cpow_ofNat]
  norm_num only [Nat.cast_ofNat]
  ring
/-- `‖s‖^2` on the critical line in terms of the ordinate shift. -/
private lemma norm_s_add_sq_z4q8x (k : ℕ) {s : ℂ} (hre : s.re = 1 / 2) :
    ‖s + (k : ℂ)‖ ^ 2 = ((k : ℝ) + 1 / 2) ^ 2 + s.im ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_apply]
  simp only [add_re, add_im, natCast_re, natCast_im, hre]
  ring
/-- `‖s(s+1)…(s+8)‖ ≤ 7·10^11` for `Re s = 1/2`, `|Im s| ≤ 20`. -/
private lemma norm_prod9_le_z4q8x {s : ℂ} (hre : s.re = 1 / 2) (him : |s.im| ≤ 20) :
    ‖s * (s + 1) * (s + 2) * (s + 3) * (s + 4) * (s + 5) * (s + 6) * (s + 7) * (s + 8)‖ ≤
      7 * 10 ^ 11 := by
  apply (sq_le_sq₀ (norm_nonneg _) (by norm_num : (0:ℝ) ≤ 7 * 10 ^ 11)).mp
  have hprod : (‖s * (s + 1) * (s + 2) * (s + 3) * (s + 4) * (s + 5) * (s + 6) * (s + 7) *
      (s + 8)‖) ^ 2 =
      ∏ k ∈ Finset.range 9, ‖s + (k : ℂ)‖ ^ 2 := by
    have h1 : s * (s + 1) * (s + 2) * (s + 3) * (s + 4) * (s + 5) * (s + 6) * (s + 7) * (s + 8) =
        ∏ k ∈ Finset.range 9, (s + (k : ℂ)) := by
      norm_num [Finset.prod_range_succ]
    rw [h1, norm_prod, Finset.prod_pow]
  rw [hprod]
  have hterm : ∀ k ∈ Finset.range 9, ‖s + (k : ℂ)‖ ^ 2 ≤ ((k : ℝ) + 1 / 2) ^ 2 + 400 := by
    intro k hk
    rw [norm_s_add_sq_z4q8x k hre]
    have ht2 : s.im ^ 2 ≤ 400 := by
      have := abs_le.mp him
      nlinarith
    nlinarith
  have hle := Finset.prod_le_prod₀ (s := Finset.range 9)
    (fun k _ => pow_nonneg (norm_nonneg (s + (k : ℂ))) 2) hterm
  have hnum : (∏ k ∈ Finset.range 9, (((k : ℝ) + 1 / 2) ^ 2 + 400)) ≤ (7 * 10 ^ 11) ^ 2 := by
    norm_num [Finset.prod_range_succ]
  exact hle.trans hnum
/-- `‖s(s+1)…(s+9)‖ ≤ 152·10^11` for `Re s = 1/2`, `|Im s| ≤ 20`. -/
private lemma norm_prod10_le_z4q8x {s : ℂ} (hre : s.re = 1 / 2) (him : |s.im| ≤ 20) :
    ‖s * (s + 1) * (s + 2) * (s + 3) * (s + 4) * (s + 5) * (s + 6) * (s + 7) * (s + 8) *
      (s + 9)‖ ≤ 152 * 10 ^ 11 := by
  apply (sq_le_sq₀ (norm_nonneg _) (by norm_num : (0:ℝ) ≤ 152 * 10 ^ 11)).mp
  have hprod : (‖s * (s + 1) * (s + 2) * (s + 3) * (s + 4) * (s + 5) * (s + 6) * (s + 7) *
      (s + 8) * (s + 9)‖) ^ 2 =
      ∏ k ∈ Finset.range 10, ‖s + (k : ℂ)‖ ^ 2 := by
    have h1 : s * (s + 1) * (s + 2) * (s + 3) * (s + 4) * (s + 5) * (s + 6) * (s + 7) *
        (s + 8) * (s + 9) = ∏ k ∈ Finset.range 10, (s + (k : ℂ)) := by
      norm_num [Finset.prod_range_succ]
    rw [h1, norm_prod, Finset.prod_pow]
  rw [hprod]
  have hterm : ∀ k ∈ Finset.range 10, ‖s + (k : ℂ)‖ ^ 2 ≤ ((k : ℝ) + 1 / 2) ^ 2 + 400 := by
    intro k hk
    rw [norm_s_add_sq_z4q8x k hre]
    have ht2 : s.im ^ 2 ≤ 400 := by
      have := abs_le.mp him
      nlinarith
    nlinarith
  have hle := Finset.prod_le_prod₀ (s := Finset.range 10)
    (fun k _ => pow_nonneg (norm_nonneg (s + (k : ℂ))) 2) hterm
  have hnum : (∏ k ∈ Finset.range 10, (((k : ℝ) + 1 / 2) ^ 2 + 400)) ≤ (152 * 10 ^ 11) ^ 2 := by
    norm_num [Finset.prod_range_succ]
  exact hle.trans hnum
/-- `10^{-19/2} ≤ 1/3160000000`. -/
private lemma pow10_neg_half_le_z4q8x : (10 : ℝ) ^ (-(19 / 2 : ℝ)) ≤ 1 / 3160000000 := by
  have hsqrt : (316 / 100 : ℝ) ≤ Real.sqrt 10 := by
    rw [Real.le_sqrt (by norm_num) (by norm_num)]
    norm_num
  have hle : (10 : ℝ) ^ (9 : ℝ) * (316 / 100) ≤ (10 : ℝ) ^ (9 : ℝ) * Real.sqrt 10 := by
    exact mul_le_mul_of_nonneg_left hsqrt (by positivity)
  have he : (10 : ℝ) ^ (-(19 / 2 : ℝ)) = 1 / ((10 : ℝ) ^ (9 : ℝ) * Real.sqrt 10) := by
    rw [show -(19 / 2 : ℝ) = -((9 : ℝ) + 1 / 2) by norm_num,
      Real.rpow_neg (by norm_num), Real.rpow_add (by norm_num), ← Real.sqrt_eq_rpow]
    norm_num [Real.rpow_natCast]
  rw [he]
  have hden : (0 : ℝ) < (10 : ℝ) ^ (9 : ℝ) * (316 / 100) := by positivity
  have := one_div_le_one_div_of_le hden hle
  have hval : (10 : ℝ) ^ (9 : ℝ) * (316 / 100) = 3160000000 := by norm_num [Real.rpow_natCast]
  rw [hval] at this
  exact this
private lemma A_re_trig_z4q8x (t : ℝ) (B : ℂ) :
    (1 + ((( 2 : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * Complex.exp (-(((t * Real.log (2 : ℝ) : ℝ)) : ℂ) * I) + ((( 3 : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * Complex.exp (-(((t * Real.log (3 : ℝ) : ℝ)) : ℂ) * I) + ((( 4 : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * Complex.exp (-(((t * Real.log (4 : ℝ) : ℝ)) : ℂ) * I) + ((( 5 : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * Complex.exp (-(((t * Real.log (5 : ℝ) : ℝ)) : ℂ) * I) + ((( 6 : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * Complex.exp (-(((t * Real.log (6 : ℝ) : ℝ)) : ℂ) * I) + ((( 7 : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * Complex.exp (-(((t * Real.log (7 : ℝ) : ℝ)) : ℂ) * I) + ((( 8 : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * Complex.exp (-(((t * Real.log (8 : ℝ) : ℝ)) : ℂ) * I) + ((( 9 : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * Complex.exp (-(((t * Real.log (9 : ℝ) : ℝ)) : ℂ) * I) + ((( 10 : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * Complex.exp (-(((t * Real.log (10 : ℝ) : ℝ)) : ℂ) * I) * B).re = 1 + (( 2 : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) * Real.cos (t * Real.log (2 : ℝ)) + (( 3 : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) * Real.cos (t * Real.log (3 : ℝ)) + (( 4 : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) * Real.cos (t * Real.log (4 : ℝ)) + (( 5 : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) * Real.cos (t * Real.log (5 : ℝ)) + (( 6 : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) * Real.cos (t * Real.log (6 : ℝ)) + (( 7 : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) * Real.cos (t * Real.log (7 : ℝ)) + (( 8 : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) * Real.cos (t * Real.log (8 : ℝ)) + (( 9 : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) * Real.cos (t * Real.log (9 : ℝ)) + (( 10 : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) * (Real.cos (t * Real.log 10) * B.re + Real.sin (t * Real.log 10) * B.im) := by
  rw [show Complex.exp (-(((t * Real.log (2 : ℝ) : ℝ)) : ℂ) * I) = (((Real.cos (t * Real.log (2 : ℝ)) : ℝ) : ℂ) - ((Real.sin (t * Real.log (2 : ℝ)) : ℝ) : ℂ) * I) from exp_neg_I_eq_z4q8x (t * Real.log (2 : ℝ))]
  rw [show Complex.exp (-(((t * Real.log (3 : ℝ) : ℝ)) : ℂ) * I) = (((Real.cos (t * Real.log (3 : ℝ)) : ℝ) : ℂ) - ((Real.sin (t * Real.log (3 : ℝ)) : ℝ) : ℂ) * I) from exp_neg_I_eq_z4q8x (t * Real.log (3 : ℝ))]
  rw [show Complex.exp (-(((t * Real.log (4 : ℝ) : ℝ)) : ℂ) * I) = (((Real.cos (t * Real.log (4 : ℝ)) : ℝ) : ℂ) - ((Real.sin (t * Real.log (4 : ℝ)) : ℝ) : ℂ) * I) from exp_neg_I_eq_z4q8x (t * Real.log (4 : ℝ))]
  rw [show Complex.exp (-(((t * Real.log (5 : ℝ) : ℝ)) : ℂ) * I) = (((Real.cos (t * Real.log (5 : ℝ)) : ℝ) : ℂ) - ((Real.sin (t * Real.log (5 : ℝ)) : ℝ) : ℂ) * I) from exp_neg_I_eq_z4q8x (t * Real.log (5 : ℝ))]
  rw [show Complex.exp (-(((t * Real.log (6 : ℝ) : ℝ)) : ℂ) * I) = (((Real.cos (t * Real.log (6 : ℝ)) : ℝ) : ℂ) - ((Real.sin (t * Real.log (6 : ℝ)) : ℝ) : ℂ) * I) from exp_neg_I_eq_z4q8x (t * Real.log (6 : ℝ))]
  rw [show Complex.exp (-(((t * Real.log (7 : ℝ) : ℝ)) : ℂ) * I) = (((Real.cos (t * Real.log (7 : ℝ)) : ℝ) : ℂ) - ((Real.sin (t * Real.log (7 : ℝ)) : ℝ) : ℂ) * I) from exp_neg_I_eq_z4q8x (t * Real.log (7 : ℝ))]
  rw [show Complex.exp (-(((t * Real.log (8 : ℝ) : ℝ)) : ℂ) * I) = (((Real.cos (t * Real.log (8 : ℝ)) : ℝ) : ℂ) - ((Real.sin (t * Real.log (8 : ℝ)) : ℝ) : ℂ) * I) from exp_neg_I_eq_z4q8x (t * Real.log (8 : ℝ))]
  rw [show Complex.exp (-(((t * Real.log (9 : ℝ) : ℝ)) : ℂ) * I) = (((Real.cos (t * Real.log (9 : ℝ)) : ℝ) : ℂ) - ((Real.sin (t * Real.log (9 : ℝ)) : ℝ) : ℂ) * I) from exp_neg_I_eq_z4q8x (t * Real.log (9 : ℝ))]
  rw [show Complex.exp (-(((t * Real.log (10 : ℝ) : ℝ)) : ℂ) * I) = (((Real.cos (t * Real.log (10 : ℝ)) : ℝ) : ℂ) - ((Real.sin (t * Real.log (10 : ℝ)) : ℝ) : ℂ) * I) from exp_neg_I_eq_z4q8x (t * Real.log (10 : ℝ))]
  simp only [Complex.add_re, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.natCast_re, Complex.natCast_im, Complex.sub_re, Complex.sub_im, Complex.neg_re, Complex.neg_im, Complex.I_re, Complex.I_im, Complex.one_re, Complex.one_im, Complex.re_ofNat, Complex.im_ofNat, Complex.add_im]
  ring
private lemma A_im_trig_z4q8x (t : ℝ) (B : ℂ) :
    (1 + ((( 2 : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * Complex.exp (-(((t * Real.log (2 : ℝ) : ℝ)) : ℂ) * I) + ((( 3 : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * Complex.exp (-(((t * Real.log (3 : ℝ) : ℝ)) : ℂ) * I) + ((( 4 : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * Complex.exp (-(((t * Real.log (4 : ℝ) : ℝ)) : ℂ) * I) + ((( 5 : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * Complex.exp (-(((t * Real.log (5 : ℝ) : ℝ)) : ℂ) * I) + ((( 6 : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * Complex.exp (-(((t * Real.log (6 : ℝ) : ℝ)) : ℂ) * I) + ((( 7 : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * Complex.exp (-(((t * Real.log (7 : ℝ) : ℝ)) : ℂ) * I) + ((( 8 : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * Complex.exp (-(((t * Real.log (8 : ℝ) : ℝ)) : ℂ) * I) + ((( 9 : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * Complex.exp (-(((t * Real.log (9 : ℝ) : ℝ)) : ℂ) * I) + ((( 10 : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * Complex.exp (-(((t * Real.log (10 : ℝ) : ℝ)) : ℂ) * I) * B).im = - ((( 2 : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) * Real.sin (t * Real.log (2 : ℝ)) + (( 3 : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) * Real.sin (t * Real.log (3 : ℝ)) + (( 4 : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) * Real.sin (t * Real.log (4 : ℝ)) + (( 5 : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) * Real.sin (t * Real.log (5 : ℝ)) + (( 6 : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) * Real.sin (t * Real.log (6 : ℝ)) + (( 7 : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) * Real.sin (t * Real.log (7 : ℝ)) + (( 8 : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) * Real.sin (t * Real.log (8 : ℝ)) + (( 9 : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) * Real.sin (t * Real.log (9 : ℝ))) + (( 10 : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) * (Real.cos (t * Real.log 10) * B.im - Real.sin (t * Real.log 10) * B.re) := by
  rw [show Complex.exp (-(((t * Real.log (2 : ℝ) : ℝ)) : ℂ) * I) = (((Real.cos (t * Real.log (2 : ℝ)) : ℝ) : ℂ) - ((Real.sin (t * Real.log (2 : ℝ)) : ℝ) : ℂ) * I) from exp_neg_I_eq_z4q8x (t * Real.log (2 : ℝ))]
  rw [show Complex.exp (-(((t * Real.log (3 : ℝ) : ℝ)) : ℂ) * I) = (((Real.cos (t * Real.log (3 : ℝ)) : ℝ) : ℂ) - ((Real.sin (t * Real.log (3 : ℝ)) : ℝ) : ℂ) * I) from exp_neg_I_eq_z4q8x (t * Real.log (3 : ℝ))]
  rw [show Complex.exp (-(((t * Real.log (4 : ℝ) : ℝ)) : ℂ) * I) = (((Real.cos (t * Real.log (4 : ℝ)) : ℝ) : ℂ) - ((Real.sin (t * Real.log (4 : ℝ)) : ℝ) : ℂ) * I) from exp_neg_I_eq_z4q8x (t * Real.log (4 : ℝ))]
  rw [show Complex.exp (-(((t * Real.log (5 : ℝ) : ℝ)) : ℂ) * I) = (((Real.cos (t * Real.log (5 : ℝ)) : ℝ) : ℂ) - ((Real.sin (t * Real.log (5 : ℝ)) : ℝ) : ℂ) * I) from exp_neg_I_eq_z4q8x (t * Real.log (5 : ℝ))]
  rw [show Complex.exp (-(((t * Real.log (6 : ℝ) : ℝ)) : ℂ) * I) = (((Real.cos (t * Real.log (6 : ℝ)) : ℝ) : ℂ) - ((Real.sin (t * Real.log (6 : ℝ)) : ℝ) : ℂ) * I) from exp_neg_I_eq_z4q8x (t * Real.log (6 : ℝ))]
  rw [show Complex.exp (-(((t * Real.log (7 : ℝ) : ℝ)) : ℂ) * I) = (((Real.cos (t * Real.log (7 : ℝ)) : ℝ) : ℂ) - ((Real.sin (t * Real.log (7 : ℝ)) : ℝ) : ℂ) * I) from exp_neg_I_eq_z4q8x (t * Real.log (7 : ℝ))]
  rw [show Complex.exp (-(((t * Real.log (8 : ℝ) : ℝ)) : ℂ) * I) = (((Real.cos (t * Real.log (8 : ℝ)) : ℝ) : ℂ) - ((Real.sin (t * Real.log (8 : ℝ)) : ℝ) : ℂ) * I) from exp_neg_I_eq_z4q8x (t * Real.log (8 : ℝ))]
  rw [show Complex.exp (-(((t * Real.log (9 : ℝ) : ℝ)) : ℂ) * I) = (((Real.cos (t * Real.log (9 : ℝ)) : ℝ) : ℂ) - ((Real.sin (t * Real.log (9 : ℝ)) : ℝ) : ℂ) * I) from exp_neg_I_eq_z4q8x (t * Real.log (9 : ℝ))]
  rw [show Complex.exp (-(((t * Real.log (10 : ℝ) : ℝ)) : ℂ) * I) = (((Real.cos (t * Real.log (10 : ℝ)) : ℝ) : ℂ) - ((Real.sin (t * Real.log (10 : ℝ)) : ℝ) : ℂ) * I) from exp_neg_I_eq_z4q8x (t * Real.log (10 : ℝ))]
  simp only [Complex.add_re, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.natCast_re, Complex.natCast_im, Complex.sub_re, Complex.sub_im, Complex.neg_re, Complex.neg_im, Complex.I_re, Complex.I_im, Complex.one_re, Complex.one_im, Complex.re_ofNat, Complex.im_ofNat, Complex.add_im]
  ring
private lemma Aderiv_re_trig_z4q8x (t : ℝ) (B Bp : ℂ) :
    (((( 2 : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * (-(((Real.log (2 : ℝ) : ℝ) : ℂ) * I)) * Complex.exp (-(((t * Real.log (2 : ℝ) : ℝ)) : ℂ) * I) + ((( 3 : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * (-(((Real.log (3 : ℝ) : ℝ) : ℂ) * I)) * Complex.exp (-(((t * Real.log (3 : ℝ) : ℝ)) : ℂ) * I) + ((( 4 : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * (-(((Real.log (4 : ℝ) : ℝ) : ℂ) * I)) * Complex.exp (-(((t * Real.log (4 : ℝ) : ℝ)) : ℂ) * I) + ((( 5 : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * (-(((Real.log (5 : ℝ) : ℝ) : ℂ) * I)) * Complex.exp (-(((t * Real.log (5 : ℝ) : ℝ)) : ℂ) * I) + ((( 6 : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * (-(((Real.log (6 : ℝ) : ℝ) : ℂ) * I)) * Complex.exp (-(((t * Real.log (6 : ℝ) : ℝ)) : ℂ) * I) + ((( 7 : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * (-(((Real.log (7 : ℝ) : ℝ) : ℂ) * I)) * Complex.exp (-(((t * Real.log (7 : ℝ) : ℝ)) : ℂ) * I) + ((( 8 : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * (-(((Real.log (8 : ℝ) : ℝ) : ℂ) * I)) * Complex.exp (-(((t * Real.log (8 : ℝ) : ℝ)) : ℂ) * I) + ((( 9 : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * (-(((Real.log (9 : ℝ) : ℝ) : ℂ) * I)) * Complex.exp (-(((t * Real.log (9 : ℝ) : ℝ)) : ℂ) * I) + ((( 10 : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * Complex.exp (-(((t * Real.log (10 : ℝ) : ℝ)) : ℂ) * I) * (I * (Bp - ((Real.log (10 : ℝ) : ℝ) : ℂ) * B))).re = (( 2 : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) * (-(Real.log (2 : ℝ)) * Real.sin (t * Real.log (2 : ℝ))) + (( 3 : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) * (-(Real.log (3 : ℝ)) * Real.sin (t * Real.log (3 : ℝ))) + (( 4 : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) * (-(Real.log (4 : ℝ)) * Real.sin (t * Real.log (4 : ℝ))) + (( 5 : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) * (-(Real.log (5 : ℝ)) * Real.sin (t * Real.log (5 : ℝ))) + (( 6 : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) * (-(Real.log (6 : ℝ)) * Real.sin (t * Real.log (6 : ℝ))) + (( 7 : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) * (-(Real.log (7 : ℝ)) * Real.sin (t * Real.log (7 : ℝ))) + (( 8 : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) * (-(Real.log (8 : ℝ)) * Real.sin (t * Real.log (8 : ℝ))) + (( 9 : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) * (-(Real.log (9 : ℝ)) * Real.sin (t * Real.log (9 : ℝ))) + (( 10 : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) * (Real.cos (t * Real.log 10) * (-Bp.im + Real.log 10 * B.im) + Real.sin (t * Real.log 10) * (Bp.re - Real.log 10 * B.re)) := by
  rw [show Complex.exp (-(((t * Real.log (2 : ℝ) : ℝ)) : ℂ) * I) = (((Real.cos (t * Real.log (2 : ℝ)) : ℝ) : ℂ) - ((Real.sin (t * Real.log (2 : ℝ)) : ℝ) : ℂ) * I) from exp_neg_I_eq_z4q8x (t * Real.log (2 : ℝ))]
  rw [show Complex.exp (-(((t * Real.log (3 : ℝ) : ℝ)) : ℂ) * I) = (((Real.cos (t * Real.log (3 : ℝ)) : ℝ) : ℂ) - ((Real.sin (t * Real.log (3 : ℝ)) : ℝ) : ℂ) * I) from exp_neg_I_eq_z4q8x (t * Real.log (3 : ℝ))]
  rw [show Complex.exp (-(((t * Real.log (4 : ℝ) : ℝ)) : ℂ) * I) = (((Real.cos (t * Real.log (4 : ℝ)) : ℝ) : ℂ) - ((Real.sin (t * Real.log (4 : ℝ)) : ℝ) : ℂ) * I) from exp_neg_I_eq_z4q8x (t * Real.log (4 : ℝ))]
  rw [show Complex.exp (-(((t * Real.log (5 : ℝ) : ℝ)) : ℂ) * I) = (((Real.cos (t * Real.log (5 : ℝ)) : ℝ) : ℂ) - ((Real.sin (t * Real.log (5 : ℝ)) : ℝ) : ℂ) * I) from exp_neg_I_eq_z4q8x (t * Real.log (5 : ℝ))]
  rw [show Complex.exp (-(((t * Real.log (6 : ℝ) : ℝ)) : ℂ) * I) = (((Real.cos (t * Real.log (6 : ℝ)) : ℝ) : ℂ) - ((Real.sin (t * Real.log (6 : ℝ)) : ℝ) : ℂ) * I) from exp_neg_I_eq_z4q8x (t * Real.log (6 : ℝ))]
  rw [show Complex.exp (-(((t * Real.log (7 : ℝ) : ℝ)) : ℂ) * I) = (((Real.cos (t * Real.log (7 : ℝ)) : ℝ) : ℂ) - ((Real.sin (t * Real.log (7 : ℝ)) : ℝ) : ℂ) * I) from exp_neg_I_eq_z4q8x (t * Real.log (7 : ℝ))]
  rw [show Complex.exp (-(((t * Real.log (8 : ℝ) : ℝ)) : ℂ) * I) = (((Real.cos (t * Real.log (8 : ℝ)) : ℝ) : ℂ) - ((Real.sin (t * Real.log (8 : ℝ)) : ℝ) : ℂ) * I) from exp_neg_I_eq_z4q8x (t * Real.log (8 : ℝ))]
  rw [show Complex.exp (-(((t * Real.log (9 : ℝ) : ℝ)) : ℂ) * I) = (((Real.cos (t * Real.log (9 : ℝ)) : ℝ) : ℂ) - ((Real.sin (t * Real.log (9 : ℝ)) : ℝ) : ℂ) * I) from exp_neg_I_eq_z4q8x (t * Real.log (9 : ℝ))]
  rw [show Complex.exp (-(((t * Real.log (10 : ℝ) : ℝ)) : ℂ) * I) = (((Real.cos (t * Real.log (10 : ℝ)) : ℝ) : ℂ) - ((Real.sin (t * Real.log (10 : ℝ)) : ℝ) : ℂ) * I) from exp_neg_I_eq_z4q8x (t * Real.log (10 : ℝ))]
  simp only [Complex.add_re, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.natCast_re, Complex.natCast_im, Complex.sub_re, Complex.sub_im, Complex.neg_re, Complex.neg_im, Complex.I_re, Complex.I_im, Complex.one_re, Complex.one_im, Complex.re_ofNat, Complex.im_ofNat, Complex.add_im]
  ring
private lemma Aderiv_im_trig_z4q8x (t : ℝ) (B Bp : ℂ) :
    (((( 2 : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * (-(((Real.log (2 : ℝ) : ℝ) : ℂ) * I)) * Complex.exp (-(((t * Real.log (2 : ℝ) : ℝ)) : ℂ) * I) + ((( 3 : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * (-(((Real.log (3 : ℝ) : ℝ) : ℂ) * I)) * Complex.exp (-(((t * Real.log (3 : ℝ) : ℝ)) : ℂ) * I) + ((( 4 : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * (-(((Real.log (4 : ℝ) : ℝ) : ℂ) * I)) * Complex.exp (-(((t * Real.log (4 : ℝ) : ℝ)) : ℂ) * I) + ((( 5 : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * (-(((Real.log (5 : ℝ) : ℝ) : ℂ) * I)) * Complex.exp (-(((t * Real.log (5 : ℝ) : ℝ)) : ℂ) * I) + ((( 6 : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * (-(((Real.log (6 : ℝ) : ℝ) : ℂ) * I)) * Complex.exp (-(((t * Real.log (6 : ℝ) : ℝ)) : ℂ) * I) + ((( 7 : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * (-(((Real.log (7 : ℝ) : ℝ) : ℂ) * I)) * Complex.exp (-(((t * Real.log (7 : ℝ) : ℝ)) : ℂ) * I) + ((( 8 : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * (-(((Real.log (8 : ℝ) : ℝ) : ℂ) * I)) * Complex.exp (-(((t * Real.log (8 : ℝ) : ℝ)) : ℂ) * I) + ((( 9 : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * (-(((Real.log (9 : ℝ) : ℝ) : ℂ) * I)) * Complex.exp (-(((t * Real.log (9 : ℝ) : ℝ)) : ℂ) * I) + ((( 10 : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * Complex.exp (-(((t * Real.log (10 : ℝ) : ℝ)) : ℂ) * I) * (I * (Bp - ((Real.log (10 : ℝ) : ℝ) : ℂ) * B))).im = - ((( 2 : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) * (Real.log (2 : ℝ) * Real.cos (t * Real.log (2 : ℝ))) + (( 3 : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) * (Real.log (3 : ℝ) * Real.cos (t * Real.log (3 : ℝ))) + (( 4 : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) * (Real.log (4 : ℝ) * Real.cos (t * Real.log (4 : ℝ))) + (( 5 : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) * (Real.log (5 : ℝ) * Real.cos (t * Real.log (5 : ℝ))) + (( 6 : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) * (Real.log (6 : ℝ) * Real.cos (t * Real.log (6 : ℝ))) + (( 7 : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) * (Real.log (7 : ℝ) * Real.cos (t * Real.log (7 : ℝ))) + (( 8 : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) * (Real.log (8 : ℝ) * Real.cos (t * Real.log (8 : ℝ))) + (( 9 : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) * (Real.log (9 : ℝ) * Real.cos (t * Real.log (9 : ℝ)))) + (( 10 : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) * (Real.cos (t * Real.log 10) * (Bp.re - Real.log 10 * B.re) - Real.sin (t * Real.log 10) * (-Bp.im + Real.log 10 * B.im)) := by
  rw [show Complex.exp (-(((t * Real.log (2 : ℝ) : ℝ)) : ℂ) * I) = (((Real.cos (t * Real.log (2 : ℝ)) : ℝ) : ℂ) - ((Real.sin (t * Real.log (2 : ℝ)) : ℝ) : ℂ) * I) from exp_neg_I_eq_z4q8x (t * Real.log (2 : ℝ))]
  rw [show Complex.exp (-(((t * Real.log (3 : ℝ) : ℝ)) : ℂ) * I) = (((Real.cos (t * Real.log (3 : ℝ)) : ℝ) : ℂ) - ((Real.sin (t * Real.log (3 : ℝ)) : ℝ) : ℂ) * I) from exp_neg_I_eq_z4q8x (t * Real.log (3 : ℝ))]
  rw [show Complex.exp (-(((t * Real.log (4 : ℝ) : ℝ)) : ℂ) * I) = (((Real.cos (t * Real.log (4 : ℝ)) : ℝ) : ℂ) - ((Real.sin (t * Real.log (4 : ℝ)) : ℝ) : ℂ) * I) from exp_neg_I_eq_z4q8x (t * Real.log (4 : ℝ))]
  rw [show Complex.exp (-(((t * Real.log (5 : ℝ) : ℝ)) : ℂ) * I) = (((Real.cos (t * Real.log (5 : ℝ)) : ℝ) : ℂ) - ((Real.sin (t * Real.log (5 : ℝ)) : ℝ) : ℂ) * I) from exp_neg_I_eq_z4q8x (t * Real.log (5 : ℝ))]
  rw [show Complex.exp (-(((t * Real.log (6 : ℝ) : ℝ)) : ℂ) * I) = (((Real.cos (t * Real.log (6 : ℝ)) : ℝ) : ℂ) - ((Real.sin (t * Real.log (6 : ℝ)) : ℝ) : ℂ) * I) from exp_neg_I_eq_z4q8x (t * Real.log (6 : ℝ))]
  rw [show Complex.exp (-(((t * Real.log (7 : ℝ) : ℝ)) : ℂ) * I) = (((Real.cos (t * Real.log (7 : ℝ)) : ℝ) : ℂ) - ((Real.sin (t * Real.log (7 : ℝ)) : ℝ) : ℂ) * I) from exp_neg_I_eq_z4q8x (t * Real.log (7 : ℝ))]
  rw [show Complex.exp (-(((t * Real.log (8 : ℝ) : ℝ)) : ℂ) * I) = (((Real.cos (t * Real.log (8 : ℝ)) : ℝ) : ℂ) - ((Real.sin (t * Real.log (8 : ℝ)) : ℝ) : ℂ) * I) from exp_neg_I_eq_z4q8x (t * Real.log (8 : ℝ))]
  rw [show Complex.exp (-(((t * Real.log (9 : ℝ) : ℝ)) : ℂ) * I) = (((Real.cos (t * Real.log (9 : ℝ)) : ℝ) : ℂ) - ((Real.sin (t * Real.log (9 : ℝ)) : ℝ) : ℂ) * I) from exp_neg_I_eq_z4q8x (t * Real.log (9 : ℝ))]
  rw [show Complex.exp (-(((t * Real.log (10 : ℝ) : ℝ)) : ℂ) * I) = (((Real.cos (t * Real.log (10 : ℝ)) : ℝ) : ℂ) - ((Real.sin (t * Real.log (10 : ℝ)) : ℝ) : ℂ) * I) from exp_neg_I_eq_z4q8x (t * Real.log (10 : ℝ))]
  simp only [Complex.add_re, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.natCast_re, Complex.natCast_im, Complex.sub_re, Complex.sub_im, Complex.neg_re, Complex.neg_im, Complex.I_re, Complex.I_im, Complex.one_re, Complex.one_im, Complex.re_ofNat, Complex.im_ofNat, Complex.add_im]
  ring
/-- The error of the order-eight expansion against `A` is at most `1/40000` on `[14, 20]`. -/
private theorem zeta_sub_A_bound_z4q8x {t : ℝ} (ht0 : 14 ≤ t) (ht1 : t ≤ 20) :
    ‖riemannZeta ((1 / 2 : ℂ) + (t : ℂ) * I) - (1 + ((( 2 : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * Complex.exp (-(((t * Real.log (2 : ℝ) : ℝ)) : ℂ) * I) + ((( 3 : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * Complex.exp (-(((t * Real.log (3 : ℝ) : ℝ)) : ℂ) * I) + ((( 4 : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * Complex.exp (-(((t * Real.log (4 : ℝ) : ℝ)) : ℂ) * I) + ((( 5 : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * Complex.exp (-(((t * Real.log (5 : ℝ) : ℝ)) : ℂ) * I) + ((( 6 : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * Complex.exp (-(((t * Real.log (6 : ℝ) : ℝ)) : ℂ) * I) + ((( 7 : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * Complex.exp (-(((t * Real.log (7 : ℝ) : ℝ)) : ℂ) * I) + ((( 8 : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * Complex.exp (-(((t * Real.log (8 : ℝ) : ℝ)) : ℂ) * I) + ((( 9 : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * Complex.exp (-(((t * Real.log (9 : ℝ) : ℝ)) : ℂ) * I) + ((( 10 : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * Complex.exp (-(((t * Real.log (10 : ℝ) : ℝ)) : ℂ) * I) * (10 / ((((1 / 2 : ℂ) + (t : ℂ) * I)) - 1) + 1 / 2 + (((1 / 2 : ℂ) + (t : ℂ) * I)) / 120 - (((1 / 2 : ℂ) + (t : ℂ) * I)) * ((((1 / 2 : ℂ) + (t : ℂ) * I)) + 1) * ((((1 / 2 : ℂ) + (t : ℂ) * I)) + 2) / 720000 + (((1 / 2 : ℂ) + (t : ℂ) * I)) * ((((1 / 2 : ℂ) + (t : ℂ) * I)) + 1) * ((((1 / 2 : ℂ) + (t : ℂ) * I)) + 2) * ((((1 / 2 : ℂ) + (t : ℂ) * I)) + 3) * ((((1 / 2 : ℂ) + (t : ℂ) * I)) + 4) / 3024000000 - (((1 / 2 : ℂ) + (t : ℂ) * I)) * ((((1 / 2 : ℂ) + (t : ℂ) * I)) + 1) * ((((1 / 2 : ℂ) + (t : ℂ) * I)) + 2) * ((((1 / 2 : ℂ) + (t : ℂ) * I)) + 3) * ((((1 / 2 : ℂ) + (t : ℂ) * I)) + 4) * ((((1 / 2 : ℂ) + (t : ℂ) * I)) + 5) * ((((1 / 2 : ℂ) + (t : ℂ) * I)) + 6) / 12096000000000))‖ ≤ 1 / 40000 := by
  set s : ℂ := (1 / 2 : ℂ) + (t : ℂ) * I with hsdef
  have hsre : s.re = 1 / 2 := by simp [hsdef]
  have hs0 : 0 < s.re := by rw [hsre]; norm_num
  have hs1 : s ≠ 1 := by
    intro h; have := congrArg Complex.re h; simp [hsdef] at this
  have him : |s.im| ≤ 20 := by
    have : s.im = t := by simp [hsdef]
    rw [this, abs_of_nonneg (by linarith)]; linarith
  have hEM := riemannZeta_eq_EM8_10_z4q8x hs0 hs1
  have hA := Aexpr_eq_plan_z4q8x t
  rw [← hsdef] at hA
  have hdiff : riemannZeta s - (1 + ((( 2 : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * Complex.exp (-(((t * Real.log (2 : ℝ) : ℝ)) : ℂ) * I) + ((( 3 : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * Complex.exp (-(((t * Real.log (3 : ℝ) : ℝ)) : ℂ) * I) + ((( 4 : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * Complex.exp (-(((t * Real.log (4 : ℝ) : ℝ)) : ℂ) * I) + ((( 5 : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * Complex.exp (-(((t * Real.log (5 : ℝ) : ℝ)) : ℂ) * I) + ((( 6 : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * Complex.exp (-(((t * Real.log (6 : ℝ) : ℝ)) : ℂ) * I) + ((( 7 : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * Complex.exp (-(((t * Real.log (7 : ℝ) : ℝ)) : ℂ) * I) + ((( 8 : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * Complex.exp (-(((t * Real.log (8 : ℝ) : ℝ)) : ℂ) * I) + ((( 9 : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * Complex.exp (-(((t * Real.log (9 : ℝ) : ℝ)) : ℂ) * I) + ((( 10 : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * Complex.exp (-(((t * Real.log (10 : ℝ) : ℝ)) : ℂ) * I) * (10 / ((((1 / 2 : ℂ) + (t : ℂ) * I)) - 1) + 1 / 2 + (((1 / 2 : ℂ) + (t : ℂ) * I)) / 120 - (((1 / 2 : ℂ) + (t : ℂ) * I)) * ((((1 / 2 : ℂ) + (t : ℂ) * I)) + 1) * ((((1 / 2 : ℂ) + (t : ℂ) * I)) + 2) / 720000 + (((1 / 2 : ℂ) + (t : ℂ) * I)) * ((((1 / 2 : ℂ) + (t : ℂ) * I)) + 1) * ((((1 / 2 : ℂ) + (t : ℂ) * I)) + 2) * ((((1 / 2 : ℂ) + (t : ℂ) * I)) + 3) * ((((1 / 2 : ℂ) + (t : ℂ) * I)) + 4) / 3024000000 - (((1 / 2 : ℂ) + (t : ℂ) * I)) * ((((1 / 2 : ℂ) + (t : ℂ) * I)) + 1) * ((((1 / 2 : ℂ) + (t : ℂ) * I)) + 2) * ((((1 / 2 : ℂ) + (t : ℂ) * I)) + 3) * ((((1 / 2 : ℂ) + (t : ℂ) * I)) + 4) * ((((1 / 2 : ℂ) + (t : ℂ) * I)) + 5) * ((((1 / 2 : ℂ) + (t : ℂ) * I)) + 6) / 12096000000000)) =
      s * (s + 1) * (s + 2) * (s + 3) * (s + 4) * (s + 5) * (s + 6) * (s + 7) * (s + 8) * (10 : ℂ) ^ (-s - 9) / 47900160 -
      s * (s + 1) * (s + 2) * (s + 3) * (s + 4) * (s + 5) * (s + 6) * (s + 7) * (s + 8) * (s + 9) / 3628800 *
        ∫ x in Ioi (10 : ℝ), ((((Int.fract x) ^ 10 - 5 * (Int.fract x) ^ 9 + 15 / 2 * (Int.fract x) ^ 8 - 7 * (Int.fract x) ^ 6 + 5 * (Int.fract x) ^ 4 - 3 / 2 * (Int.fract x) ^ 2 + 5 / 66 : ℝ) : ℂ)) * (x : ℂ) ^ (-s - 10) := by
    rw [hEM, hA]
    ring
  have htiny : ‖s * (s + 1) * (s + 2) * (s + 3) * (s + 4) * (s + 5) * (s + 6) * (s + 7) * (s + 8) * (10 : ℂ) ^ (-s - 9) / 47900160‖ ≤ 5 / 1000000 := by
    have hprod := norm_prod9_le_z4q8x hsre him
    have hpow : ‖(10 : ℂ) ^ (-s - 9)‖ ≤ 1 / 3160000000 := by
      have hcp := Complex.norm_cpow_eq_rpow_re_of_pos (x := 10) (by norm_num : (0 : ℝ) < 10) (-s - 9)
      rw [show ‖(10 : ℂ) ^ (-s - 9)‖ = (10 : ℝ) ^ ((-s - 9).re) from hcp]
      have hre : (-s - 9).re = -(19 / 2 : ℝ) := by
        simp only [Complex.sub_re, Complex.neg_re, hsre]; norm_num
      rw [hre]; exact pow10_neg_half_le_z4q8x
    calc ‖s * (s + 1) * (s + 2) * (s + 3) * (s + 4) * (s + 5) * (s + 6) * (s + 7) * (s + 8) * (10 : ℂ) ^ (-s - 9) / 47900160‖
        = ‖s * (s + 1) * (s + 2) * (s + 3) * (s + 4) * (s + 5) * (s + 6) * (s + 7) * (s + 8)‖ * ‖(10 : ℂ) ^ (-s - 9)‖ / 47900160 := by
          rw [norm_div, norm_mul, Complex.norm_ofNat]
      _ ≤ (7 * 10 ^ 11) * (1 / 3160000000) / 47900160 := by gcongr
      _ ≤ 5 / 1000000 := by norm_num
  have hT : ‖s * (s + 1) * (s + 2) * (s + 3) * (s + 4) * (s + 5) * (s + 6) * (s + 7) * (s + 8) * (s + 9) / 3628800 *
        ∫ x in Ioi (10 : ℝ), ((((Int.fract x) ^ 10 - 5 * (Int.fract x) ^ 9 + 15 / 2 * (Int.fract x) ^ 8 - 7 * (Int.fract x) ^ 6 + 5 * (Int.fract x) ^ 4 - 3 / 2 * (Int.fract x) ^ 2 + 5 / 66 : ℝ) : ℂ)) * (x : ℂ) ^ (-s - 10)‖ ≤
      11 / 1000000 := by
    have hprod := norm_prod10_le_z4q8x hsre him
    have ha : (-s - 10).re < -1 := by
      simp only [Complex.sub_re, Complex.neg_re, hsre]; norm_num
    have hJ := norm_weight_int_le_N_z4q8x (N := 10) (by decide) (by fun_prop)
      abs_B10_full_le_z4q8x (a := -s - 10) ha
    have hJre : (-s - 10).re + 1 = -(19 / 2 : ℝ) := by
      simp only [Complex.sub_re, Complex.neg_re, hsre]; norm_num
    have hJden : -(-s - 10).re - 1 = (19 / 2 : ℝ) := by
      simp only [Complex.sub_re, Complex.neg_re, hsre]; norm_num
    rw [hJre, hJden] at hJ
    have hJ2 : ‖∫ x in Ioi (10 : ℝ), ((((Int.fract x) ^ 10 - 5 * (Int.fract x) ^ 9 + 15 / 2 * (Int.fract x) ^ 8 - 7 * (Int.fract x) ^ 6 + 5 * (Int.fract x) ^ 4 - 3 / 2 * (Int.fract x) ^ 2 + 5 / 66 : ℝ) : ℂ)) * (x : ℂ) ^ (-s - 10)‖ ≤
        (5 / 66) * (1 / 3160000000) / (19 / 2) := by
      refine hJ.trans ?_
      gcongr
      exact pow10_neg_half_le_z4q8x
    calc ‖s * (s + 1) * (s + 2) * (s + 3) * (s + 4) * (s + 5) * (s + 6) * (s + 7) * (s + 8) * (s + 9) / 3628800 *
        ∫ x in Ioi (10 : ℝ), ((((Int.fract x) ^ 10 - 5 * (Int.fract x) ^ 9 + 15 / 2 * (Int.fract x) ^ 8 - 7 * (Int.fract x) ^ 6 + 5 * (Int.fract x) ^ 4 - 3 / 2 * (Int.fract x) ^ 2 + 5 / 66 : ℝ) : ℂ)) * (x : ℂ) ^ (-s - 10)‖
        = ‖s * (s + 1) * (s + 2) * (s + 3) * (s + 4) * (s + 5) * (s + 6) * (s + 7) * (s + 8) * (s + 9)‖ / 3628800 *
            ‖∫ x in Ioi (10 : ℝ), ((((Int.fract x) ^ 10 - 5 * (Int.fract x) ^ 9 + 15 / 2 * (Int.fract x) ^ 8 - 7 * (Int.fract x) ^ 6 + 5 * (Int.fract x) ^ 4 - 3 / 2 * (Int.fract x) ^ 2 + 5 / 66 : ℝ) : ℂ)) * (x : ℂ) ^ (-s - 10)‖ := by
          rw [norm_mul, norm_div, Complex.norm_ofNat]
      _ ≤ (152 * 10 ^ 11) / 3628800 * ((5 / 66) * (1 / 3160000000) / (19 / 2)) := by gcongr
      _ ≤ 11 / 1000000 := by norm_num
  rw [hdiff]
  calc ‖s * (s + 1) * (s + 2) * (s + 3) * (s + 4) * (s + 5) * (s + 6) * (s + 7) * (s + 8) * (10 : ℂ) ^ (-s - 9) / 47900160 -
        s * (s + 1) * (s + 2) * (s + 3) * (s + 4) * (s + 5) * (s + 6) * (s + 7) * (s + 8) * (s + 9) / 3628800 *
          ∫ x in Ioi (10 : ℝ), ((((Int.fract x) ^ 10 - 5 * (Int.fract x) ^ 9 + 15 / 2 * (Int.fract x) ^ 8 - 7 * (Int.fract x) ^ 6 + 5 * (Int.fract x) ^ 4 - 3 / 2 * (Int.fract x) ^ 2 + 5 / 66 : ℝ) : ℂ)) * (x : ℂ) ^ (-s - 10)‖
      ≤ ‖s * (s + 1) * (s + 2) * (s + 3) * (s + 4) * (s + 5) * (s + 6) * (s + 7) * (s + 8) * (10 : ℂ) ^ (-s - 9) / 47900160‖ +
          ‖s * (s + 1) * (s + 2) * (s + 3) * (s + 4) * (s + 5) * (s + 6) * (s + 7) * (s + 8) * (s + 9) / 3628800 *
            ∫ x in Ioi (10 : ℝ), ((((Int.fract x) ^ 10 - 5 * (Int.fract x) ^ 9 + 15 / 2 * (Int.fract x) ^ 8 - 7 * (Int.fract x) ^ 6 + 5 * (Int.fract x) ^ 4 - 3 / 2 * (Int.fract x) ^ 2 + 5 / 66 : ℝ) : ℂ)) * (x : ℂ) ^ (-s - 10)‖ := norm_sub_le _ _
    _ ≤ 5 / 1000000 + 11 / 1000000 := by linarith
    _ ≤ 1 / 40000 := by norm_num
private theorem phase_all_z4q8x :
    let cells : Fin 35 → ℚ := ![
    14.135, 14.135222, 14.135663, 14.136535, 14.138238, 14.141497, 14.147526, 14.158136, 14.175662, 14.202687, 14.241718, 14.294979,
    14.364346, 14.451376, 14.557361, 14.683377, 14.830319, 14.998908, 15.18968, 15.402953, 15.638771, 15.896827, 16.176375, 16.476122,
    16.794125, 17.127701, 17.473374, 17.826875, 18.183231, 18.536939, 18.882233, 19.213407, 19.525152, 19.812848, 20
  ]
    let K : Fin 35 → Fin 9 → ℕ := ![
      ![3, 5, 6, 7, 8, 9, 9, 10, 10], ![3, 5, 6, 7, 8, 9, 9, 10, 10], ![3, 5, 6, 7, 8, 9, 9, 10, 10], ![3, 5, 6, 7, 8, 9, 9, 10, 10], ![3, 5, 6, 7, 8, 9, 9, 10, 10], ![3, 5, 6, 7, 8, 9, 9, 10, 10], ![3, 5, 6, 7, 8, 9, 9, 10, 10], ![3, 5, 6, 7, 8, 9, 9, 10, 10], ![3, 5, 6, 7, 8, 9, 9, 10, 10],
      ![3, 5, 6, 7, 8, 9, 9, 10, 10], ![3, 5, 6, 7, 8, 9, 9, 10, 10], ![3, 5, 6, 7, 8, 9, 9, 10, 10], ![3, 5, 6, 7, 8, 9, 10, 10, 11], ![3, 5, 6, 7, 8, 9, 10, 10, 11], ![3, 5, 6, 7, 8, 9, 10, 10, 11], ![3, 5, 6, 8, 8, 9, 10, 10, 11], ![3, 5, 7, 8, 8, 9, 10, 10, 11], ![3, 5, 7, 8, 9, 9, 10, 10, 11],
      ![3, 5, 7, 8, 9, 9, 10, 11, 11], ![3, 5, 7, 8, 9, 10, 10, 11, 11], ![3, 5, 7, 8, 9, 10, 10, 11, 11], ![4, 6, 7, 8, 9, 10, 11, 11, 12], ![4, 6, 7, 8, 9, 10, 11, 11, 12], ![4, 6, 7, 8, 9, 10, 11, 12, 12], ![4, 6, 7, 9, 10, 10, 11, 12, 12], ![4, 6, 8, 9, 10, 11, 11, 12, 13], ![4, 6, 8, 9, 10, 11, 12, 12, 13],
      ![4, 6, 8, 9, 10, 11, 12, 12, 13], ![4, 6, 8, 9, 10, 11, 12, 13, 13], ![4, 6, 8, 9, 11, 11, 12, 13, 14], ![4, 7, 8, 10, 11, 12, 12, 13, 14], ![4, 7, 8, 10, 11, 12, 13, 13, 14], ![4, 7, 9, 10, 11, 12, 13, 14, 14], ![4, 7, 9, 10, 11, 12, 13, 14, 15], ![4, 7, 9, 10, 11, 12, 13, 14, 15]
    ]
    let DR : Fin 35 → Fin 9 → ℚ := ![
      ![0.18642872, -0.08953928, 0.37285744, 0.37912816, 0.09688943, -0.38444696, 0.55928615, -0.17907857, 0.56555688], ![0.18650566, -0.08941734, 0.37301131, 0.37930681, 0.09708832, -0.38423097, 0.55951697, -0.17883468, 0.56581246], ![0.1866585, -0.08917509, 0.37331699, 0.37966169, 0.0974834, -0.38380189, 0.55997549, -0.17835019, 0.56632018], ![0.18696071, -0.0886961, 0.37392142, 0.3803634, 0.09826461, -0.38295348, 0.56088213, -0.1773922, 0.56732411], ![0.18755092, -0.08776063, 0.37510185, 0.38173384, 0.09979029, -0.38129653, 0.56265277, -0.17552126, 0.56928476], ![0.18868041, -0.08597044, 0.37736081, 0.38435642, 0.10270996, -0.37812567, 0.56604122, -0.17194088, 0.57303682], ![0.1907699, -0.08265867, 0.3815398, 0.38920807, 0.10811122, -0.37225973, 0.5723097, -0.16531735, 0.57997797], ![0.19444705, -0.07683054, 0.38889409, 0.39774614, 0.11761651, -0.36193667, 0.58334113, -0.15366107, 0.59219318], ![0.20052109, -0.0672034, 0.40104219, 0.41184964, 0.1333177, -0.34488466, 0.60156328, -0.1344068, 0.61237073],
      ![0.20988725, -0.0523584, 0.41977449, 0.43359717, 0.15752885, -0.31859055, 0.62966173, -0.1047168, 0.64348442], ![0.22341436, -0.03091843, 0.44682872, 0.46500616, 0.19249593, -0.28061514, 0.67024308, -0.06183686, 0.68842051], ![0.24187321, -0.00166184, 0.48374643, 0.50786629, 0.24021138, -0.22879458, 0.72561964, -0.00332367, 0.74973951], ![0.26591399, 0.03644188, 0.53182797, 0.56368723, 0.30235587, -0.16130361, -0.77305437, 0.07288377, -0.74119511], ![0.29607628, 0.084248, 0.59215257, 0.63372192, 0.38032428, -0.07662733, -0.68256747, 0.16849599, -0.64099812], ![0.33280789, 0.14246621, 0.66561577, 0.71901006, 0.47527409, 0.02649132, -0.57237267, 0.28493242, -0.51897838], ![0.3764817, 0.21168757, 0.75296341, -0.7503788, 0.58816928, 0.14909922, -0.44135121, 0.42337514, -0.3738971], ![0.42740792, 0.29240372, -0.71598049, -0.63213179, 0.71981164, 0.29206719, -0.28857257, 0.58480743, -0.20472387], ![0.48583642, 0.38501069, -0.5991235, -0.49646502, -0.69994922, 0.45609671, -0.11328708, 0.77002138, -0.01062861],
      ![0.55195295, 0.48980292, -0.46689042, -0.34294718, -0.52904045, 0.6417093, 0.08506253, -0.59119049, 0.20900577], ![0.62586774, 0.60695509, -0.31906084, -0.17132235, -0.3379735, -0.72158198, 0.3068069, -0.35688615, 0.45454539], ![0.70759603, 0.73649137, -0.15560426, 0.01844486, -0.12670893, -0.49214166, 0.55199177, -0.09781359, 0.72604089], ![-0.7737649, -0.69255321, 0.02326653, 0.22610742, 0.10447821, -0.24106477, -0.75049837, 0.1856899, -0.54765748], ![-0.67688095, -0.53899578, 0.21703444, 0.45106499, 0.3549196, 0.03092288, -0.45984651, 0.49280477, -0.22581595], ![-0.57299655, -0.37434291, 0.42480322, 0.69227708, 0.62345686, 0.32256324, -0.14819333, -0.74868582, 0.11928053], ![-0.46278511, -0.19966191, 0.64522611, -0.6226162, -0.66244702, 0.63196587, 0.182441, -0.39932382, 0.48539502], ![-0.34717648, -0.01642656, -0.69435296, -0.35418127, -0.36360304, -0.61427599, 0.52926689, -0.03285313, -0.70135775], ![-0.22737535, 0.17345374, -0.45475069, -0.07601165, -0.05392161, -0.27795169, -0.68212604, 0.34690748, -0.303387],
      ![-0.10486123, 0.36763401, -0.20972247, 0.2084573, 0.26277278, 0.0659889, -0.3145837, 0.73526802, 0.10359607], ![0.01864234, 0.56338255, 0.03728469, 0.49522373, 0.58202489, 0.41270728, 0.05592703, -0.44403122, 0.51386607], ![0.1412282, 0.75767653, 0.28245639, 0.77985926, -0.6718916, 0.75684927, 0.42368458, -0.05544327, -0.64970887], ![0.26089798, -0.62344768, 0.52179595, -0.51307244, -0.36254971, -0.47799151, 0.78269393, 0.32390096, -0.25217446], ![0.37567414, -0.44153177, 0.75134828, -0.24657044, -0.06585763, -0.15577408, -0.44377391, 0.68773279, 0.1291037], ![0.48371672, -0.27028832, -0.60336288, 0.00429667, 0.2134284, 0.1475398, -0.11964616, -0.54057665, 0.48801339], ![0.58342456, -0.11225514, -0.40394721, 0.23581109, 0.47116941, 0.42745508, 0.17947735, -0.22451029, -0.75156067], ![0.6482865, -0.0094514, -0.27422333, 0.38641586, 0.6388351, 0.60954557, 0.37406317, -0.0189028, -0.53609397]
    ]
    let cPh : Fin 35 → Fin 9 → ℚ := ![
      ![-0.93129025, -0.98400824, 0.73460305, -0.72603617, 0.98128355, -0.71868021, -0.43696708, 0.93654443, 0.42565225], ![-0.93123418, -0.98405165, 0.73439421, -0.72579042, 0.98120688, -0.71898052, -0.4365518, 0.93671531, 0.42518965], ![-0.93112274, -0.98413772, 0.73397913, -0.72530198, 0.9810541, -0.7195767, -0.43572657, 0.9370541, 0.42427035], ![-0.93090213, -0.98430722, 0.73315757, -0.72433511, 0.98075021, -0.72075396, -0.43409376, 0.93772141, 0.42245131], ![-0.93047032, -0.98463565, 0.73155, -0.7224427, 0.98014982, -0.72304716, -0.43090082, 0.93901472, 0.41889386], ![-0.92964033, -0.98525455, 0.72846229, -0.71880611, 0.97897542, -0.72741344, -0.4247755, 0.94145305, 0.41206813], ![-0.92809239, -0.98636618, 0.72271097, -0.71202654, 0.97671486, -0.73541361, -0.41339273, 0.94583648, 0.39937993], ![-0.92532894, -0.98821735, 0.71246733, -0.69993326, 0.97246006, -0.74924607, -0.39320435, 0.95314706, 0.37686552], ![-0.92065465, -0.990981, 0.69520995, -0.67951183, 0.96466288, -0.77139283, -0.35944192, 0.96408667, 0.3391892],
      ![-0.91318087, -0.9945222, 0.66779861, -0.64696845, 0.9507785, -0.803776, -0.30646097, 0.97814883, 0.28003205], ![-0.90182197, -0.99808871, 0.62656573, -0.59782411, 0.92680149, -0.84660096, -0.22827953, 0.99236215, 0.19274156], ![-0.88525868, -0.99999448, 0.56736586, -0.52699748, 0.88679962, -0.89712018, -0.11927246, 0.99997791, 0.07125691], ![-0.86188152, -0.99734515, 0.48567954, -0.42903291, 0.82266601, -0.94841205, 0.02468514, 0.98939471, -0.08829103], ![-0.82974115, -0.9858381, 0.37694075, -0.2987213, 0.72438905, -0.98827947, 0.20421467, 0.94375353, -0.28480222], ![-0.78653666, -0.95968065, 0.23727988, -0.13238645, 0.5812371, -0.99859675, 0.41327805, 0.8419739, -0.5079813], ![-0.72966569, -0.91170749, 0.06482407, 0.06998152, 0.38430766, -0.95586734, 0.63506596, 0.66242111, -0.73319065], ![-0.65635746, -0.8338184, -0.13838979, 0.30175484, 0.13079723, -0.83418977, 0.83802377, 0.39050628, -0.91734082], ![-0.56391884, -0.71789579, -0.36399107, 0.54623792, -0.17006725, -0.61201256, 0.97444169, 0.03074878, -0.99977407],
      ![-0.45011171, -0.55734985, -0.59479892, 0.7738529, -0.49054532, -0.28343848, 0.9855636, -0.37872228, -0.91389795], ![-0.31367495, -0.34935829, -0.80321607, 0.9418694, -0.78011482, 0.12728616, 0.81757244, -0.75589757, -0.61446333], ![-0.15497712, -0.09765773, -0.95196421, 0.99931965, -0.96806117, 0.55346016, 0.45004237, -0.98092595, -0.11843593], ![0.02326449, 0.18462465, -0.99891753, 0.89948152, -0.97824793, 0.88600954, -0.06974297, -0.9318275, 0.45776647], ![0.21533459, 0.47309877, -0.90726203, 0.61994009, -0.75846668, 0.99808816, -0.60606436, -0.5523551, 0.89973608], ![0.41214151, 0.73258403, -0.66027877, 0.18516738, -0.3182497, 0.79902372, -0.95639807, 0.07335877, 0.97167901], ![0.60137911, 0.9213241, -0.27668635, -0.31984315, 0.24343158, 0.30207119, -0.93416587, 0.6976762, 0.56464766], ![0.7684679, 0.99946038, 0.18108584, -0.75942821, 0.74703467, -0.33560213, -0.49015062, 0.99784212, -0.16729055], ![0.89837056, 0.94042864, 0.61413934, -0.9884667, 0.99419055, -0.84942406, 0.20507885, 0.76881204, -0.82149182],
      ![0.97808873, 0.741651, 0.91331513, -0.9143427, 0.86505037, -0.99130356, 0.80851775, 0.10009244, -0.97861238], ![0.99930501, 0.42958326, 0.99722099, -0.54831572, 0.39562342, -0.67825239, 0.99375085, -0.63091647, -0.51676175], ![0.9603737, 0.05541492, 0.8446353, -0.01107765, -0.22506831, -0.05706682, 0.66195736, -0.99385838, 0.26805984], ![0.8669254, -0.3182671, 0.50311933, 0.51812, -0.74843349, 0.57680603, 0.00540851, -0.79741212, 0.87548929], ![0.73076916, -0.63478697, 0.06804719, 0.88085033, -0.99133808, 0.95186015, -0.63131565, -0.19409102, 0.96684927], ![0.56741479, -0.85741207, -0.35608094, 0.99996308, -0.91027157, 0.956779, -0.97150595, 0.47031089, 0.56031789], ![0.39305092, -0.97490325, -0.69102195, 0.89083245, -0.58789768, 0.6562863, -0.93626454, 0.90087268, -0.06762339], ![0.27079938, -0.99982135, -0.8533354, 0.71593653, -0.28894642, 0.34449912, -0.73296474, 0.99928545, -0.47820382]
    ]
    let sPh : Fin 35 → Fin 9 → ℚ := ![
      ![-0.36427802, 0.17812294, 0.67849714, -0.68765652, 0.19256839, 0.69534075, -0.8994775, -0.35054891, 0.90488683], ![-0.36442132, 0.17788296, 0.67872317, -0.68791589, 0.19295871, 0.69503023, -0.89967913, -0.35009204, 0.90510428], ![-0.36470597, 0.17740617, 0.67917202, -0.68843085, 0.19373396, 0.69441297, -0.90007908, -0.34918422, 0.90553557], ![-0.36526869, 0.1764633, 0.68005881, -0.68944807, 0.19526655, 0.69319098, -0.9008677, -0.3473882, 0.90638562], ![-0.36636729, 0.17462141, 0.68178779, -0.6914308, 0.19825825, 0.69079867, -0.90239929, -0.34387694, 0.90803521], ![-0.36846827, 0.17109493, 0.68508591, -0.6952106, 0.20397827, 0.68619945, -0.90529872, -0.33714412, 0.91115304], ![-0.37234999, 0.16456535, 0.69115038, -0.70215255, 0.21454156, 0.67761849, -0.91055283, -0.32464342, 0.91678551], ![-0.37916533, 0.15305709, 0.70170529, -0.71420825, 0.23306959, 0.66229172, -0.91945111, -0.30250733, 0.92626799], ![-0.39037804, 0.13400248, 0.71880673, -0.73366455, 0.26348723, 0.63635925, -0.93316746, -0.26558783, 0.94071818],
      ![-0.40755454, 0.10452552, 0.74434201, -0.76251677, 0.30987133, 0.59493204, -0.95188323, -0.20790591, 0.95999066], ![-0.43210778, 0.06179746, 0.77936858, -0.80162731, 0.37555159, 0.53222816, -0.97359564, -0.12335869, 0.98124957], ![-0.46509898, 0.00332367, 0.82346584, -0.84986685, 0.46215412, 0.44178658, -0.99286158, -0.00664729, 0.99745802], ![-0.50710969, -0.07281925, 0.87413694, -0.90328886, 0.56852496, 0.31704035, -0.99969531, 0.14525187, 0.99609474], ![-0.55814838, -0.16769984, 0.92623738, -0.9543404, 0.6893914, 0.15265545, -0.97892614, 0.33064976, 0.95858631], ![-0.61754358, -0.2810926, 0.97144134, -0.9911982, 0.81373425, -0.05295786, -0.91060489, 0.53951825, 0.8613681], ![-0.68380405, -0.41083993, 0.99789673, -0.99754831, 0.92320509, -0.29379863, -0.77245791, 0.74913168, 0.68002314], ![-0.75445005, -0.55203883, 0.99037786, -0.95338556, 0.99140916, -0.5514775, -0.54563372, 0.92060027, 0.39810278], ![-0.82583021, -0.69615059, 0.93140244, -0.83763007, 0.98543247, -0.79084804, -0.22464057, 0.99952718, 0.02125562],
      ![-0.89297226, -0.83027775, 0.80387452, -0.63336537, 0.87141568, -0.95899043, 0.1693056, 0.92551037, -0.40594401], ![-0.94953043, -0.93698922, 0.5956878, -0.33597923, 0.62563637, -0.99186606, 0.57582576, 0.65468989, -0.78894538], ![-0.98791808, -0.99522008, 0.30620933, 0.03688135, 0.25071411, -0.83287565, 0.8930072, 0.19438179, -0.99296172], ![-0.99972938, -0.98280912, -0.04651627, 0.43695881, -0.20743913, -0.46366702, 0.99756502, -0.36290151, -0.88907247], ![-0.97654034, -0.88100939, -0.42056581, 0.78464915, -0.65171182, 0.06180634, 0.79541561, -0.83360893, -0.43643439], ![-0.91111985, -0.6806766, -0.7510206, 0.98270701, -0.94800693, 0.6012995, 0.29206633, -0.99730564, 0.23630468], ![-0.79896381, -0.38879545, -0.96096029, 0.94747051, -0.96991808, 0.95328538, -0.35683907, -0.71641324, 0.82533207], ![-0.63988834, -0.03284721, -0.98346731, 0.65059111, -0.66478508, 0.94200383, -0.87163775, -0.06565899, 0.98590765], ![-0.43923836, 0.33999114, -0.78919762, 0.15143841, -0.1076343, 0.52771087, -0.97874547, 0.63947482, 0.5702203],
      ![-0.20818845, 0.67078596, -0.40725357, -0.40494127, 0.50168502, -0.131595, -0.58847179, 0.99497816, -0.20571291], ![0.03727604, 0.90302726, 0.07450029, -0.83627141, 0.91841282, -0.73482902, 0.11162097, 0.77585077, -0.85612925], ![0.27871555, 0.99846344, 0.53534215, -0.99993868, 0.974343, -0.99837039, 0.7495415, 0.11065944, -0.96340227], ![0.4984379, 0.94800109, 0.86421695, -0.85530794, 0.66320986, -0.81688115, 0.99998541, -0.60343509, -0.48323753], ![0.68262466, 0.7726872, 0.99768213, -0.47339486, 0.13133474, -0.30653264, 0.77552598, -0.98098354, 0.25534779], ![0.82343212, 0.5146305, 0.93445512, 0.00859323, -0.41401169, 0.29081601, 0.23701517, -0.8825008, 0.82827765], ![0.91951671, 0.22262896, 0.72283378, 0.45433197, -0.8089353, 0.75451196, -0.35129575, -0.43408341, 0.99771095], ![0.96263582, 0.01890167, 0.52136234, 0.69816537, -0.95734528, 0.93878665, -0.68026663, -0.03779659, 0.87824889]
    ]
    let LN : Fin 9 → ℝ := ![2, 3, 4, 5, 6, 7, 8, 9, 10]
    ∀ (i : Fin 35) (j : Fin 9) (a : ℝ), a = ((cells i) : ℝ) →
      Real.cos (a * Real.log (LN j)) ∈
          Set.Icc ((cPh i j : ℝ) - 0.000003) ((cPh i j : ℝ) + 0.000003) ∧
      Real.sin (a * Real.log (LN j)) ∈
          Set.Icc ((sPh i j : ℝ) - 0.000003) ((sPh i j : ℝ) + 0.000003) := by
  dsimp only
  intro i j a ha
  let cells : Fin 35 → ℚ := ![
    14.135, 14.135222, 14.135663, 14.136535, 14.138238, 14.141497, 14.147526, 14.158136, 14.175662, 14.202687, 14.241718, 14.294979,
    14.364346, 14.451376, 14.557361, 14.683377, 14.830319, 14.998908, 15.18968, 15.402953, 15.638771, 15.896827, 16.176375, 16.476122,
    16.794125, 17.127701, 17.473374, 17.826875, 18.183231, 18.536939, 18.882233, 19.213407, 19.525152, 19.812848, 20
  ]
  let K : Fin 35 → Fin 9 → ℕ := ![
      ![3, 5, 6, 7, 8, 9, 9, 10, 10], ![3, 5, 6, 7, 8, 9, 9, 10, 10], ![3, 5, 6, 7, 8, 9, 9, 10, 10], ![3, 5, 6, 7, 8, 9, 9, 10, 10], ![3, 5, 6, 7, 8, 9, 9, 10, 10], ![3, 5, 6, 7, 8, 9, 9, 10, 10], ![3, 5, 6, 7, 8, 9, 9, 10, 10], ![3, 5, 6, 7, 8, 9, 9, 10, 10], ![3, 5, 6, 7, 8, 9, 9, 10, 10],
      ![3, 5, 6, 7, 8, 9, 9, 10, 10], ![3, 5, 6, 7, 8, 9, 9, 10, 10], ![3, 5, 6, 7, 8, 9, 9, 10, 10], ![3, 5, 6, 7, 8, 9, 10, 10, 11], ![3, 5, 6, 7, 8, 9, 10, 10, 11], ![3, 5, 6, 7, 8, 9, 10, 10, 11], ![3, 5, 6, 8, 8, 9, 10, 10, 11], ![3, 5, 7, 8, 8, 9, 10, 10, 11], ![3, 5, 7, 8, 9, 9, 10, 10, 11],
      ![3, 5, 7, 8, 9, 9, 10, 11, 11], ![3, 5, 7, 8, 9, 10, 10, 11, 11], ![3, 5, 7, 8, 9, 10, 10, 11, 11], ![4, 6, 7, 8, 9, 10, 11, 11, 12], ![4, 6, 7, 8, 9, 10, 11, 11, 12], ![4, 6, 7, 8, 9, 10, 11, 12, 12], ![4, 6, 7, 9, 10, 10, 11, 12, 12], ![4, 6, 8, 9, 10, 11, 11, 12, 13], ![4, 6, 8, 9, 10, 11, 12, 12, 13],
      ![4, 6, 8, 9, 10, 11, 12, 12, 13], ![4, 6, 8, 9, 10, 11, 12, 13, 13], ![4, 6, 8, 9, 11, 11, 12, 13, 14], ![4, 7, 8, 10, 11, 12, 12, 13, 14], ![4, 7, 8, 10, 11, 12, 13, 13, 14], ![4, 7, 9, 10, 11, 12, 13, 14, 14], ![4, 7, 9, 10, 11, 12, 13, 14, 15], ![4, 7, 9, 10, 11, 12, 13, 14, 15]
    ]
  let DR : Fin 35 → Fin 9 → ℚ := ![
      ![0.18642872, -0.08953928, 0.37285744, 0.37912816, 0.09688943, -0.38444696, 0.55928615, -0.17907857, 0.56555688], ![0.18650566, -0.08941734, 0.37301131, 0.37930681, 0.09708832, -0.38423097, 0.55951697, -0.17883468, 0.56581246], ![0.1866585, -0.08917509, 0.37331699, 0.37966169, 0.0974834, -0.38380189, 0.55997549, -0.17835019, 0.56632018], ![0.18696071, -0.0886961, 0.37392142, 0.3803634, 0.09826461, -0.38295348, 0.56088213, -0.1773922, 0.56732411], ![0.18755092, -0.08776063, 0.37510185, 0.38173384, 0.09979029, -0.38129653, 0.56265277, -0.17552126, 0.56928476], ![0.18868041, -0.08597044, 0.37736081, 0.38435642, 0.10270996, -0.37812567, 0.56604122, -0.17194088, 0.57303682], ![0.1907699, -0.08265867, 0.3815398, 0.38920807, 0.10811122, -0.37225973, 0.5723097, -0.16531735, 0.57997797], ![0.19444705, -0.07683054, 0.38889409, 0.39774614, 0.11761651, -0.36193667, 0.58334113, -0.15366107, 0.59219318], ![0.20052109, -0.0672034, 0.40104219, 0.41184964, 0.1333177, -0.34488466, 0.60156328, -0.1344068, 0.61237073],
      ![0.20988725, -0.0523584, 0.41977449, 0.43359717, 0.15752885, -0.31859055, 0.62966173, -0.1047168, 0.64348442], ![0.22341436, -0.03091843, 0.44682872, 0.46500616, 0.19249593, -0.28061514, 0.67024308, -0.06183686, 0.68842051], ![0.24187321, -0.00166184, 0.48374643, 0.50786629, 0.24021138, -0.22879458, 0.72561964, -0.00332367, 0.74973951], ![0.26591399, 0.03644188, 0.53182797, 0.56368723, 0.30235587, -0.16130361, -0.77305437, 0.07288377, -0.74119511], ![0.29607628, 0.084248, 0.59215257, 0.63372192, 0.38032428, -0.07662733, -0.68256747, 0.16849599, -0.64099812], ![0.33280789, 0.14246621, 0.66561577, 0.71901006, 0.47527409, 0.02649132, -0.57237267, 0.28493242, -0.51897838], ![0.3764817, 0.21168757, 0.75296341, -0.7503788, 0.58816928, 0.14909922, -0.44135121, 0.42337514, -0.3738971], ![0.42740792, 0.29240372, -0.71598049, -0.63213179, 0.71981164, 0.29206719, -0.28857257, 0.58480743, -0.20472387], ![0.48583642, 0.38501069, -0.5991235, -0.49646502, -0.69994922, 0.45609671, -0.11328708, 0.77002138, -0.01062861],
      ![0.55195295, 0.48980292, -0.46689042, -0.34294718, -0.52904045, 0.6417093, 0.08506253, -0.59119049, 0.20900577], ![0.62586774, 0.60695509, -0.31906084, -0.17132235, -0.3379735, -0.72158198, 0.3068069, -0.35688615, 0.45454539], ![0.70759603, 0.73649137, -0.15560426, 0.01844486, -0.12670893, -0.49214166, 0.55199177, -0.09781359, 0.72604089], ![-0.7737649, -0.69255321, 0.02326653, 0.22610742, 0.10447821, -0.24106477, -0.75049837, 0.1856899, -0.54765748], ![-0.67688095, -0.53899578, 0.21703444, 0.45106499, 0.3549196, 0.03092288, -0.45984651, 0.49280477, -0.22581595], ![-0.57299655, -0.37434291, 0.42480322, 0.69227708, 0.62345686, 0.32256324, -0.14819333, -0.74868582, 0.11928053], ![-0.46278511, -0.19966191, 0.64522611, -0.6226162, -0.66244702, 0.63196587, 0.182441, -0.39932382, 0.48539502], ![-0.34717648, -0.01642656, -0.69435296, -0.35418127, -0.36360304, -0.61427599, 0.52926689, -0.03285313, -0.70135775], ![-0.22737535, 0.17345374, -0.45475069, -0.07601165, -0.05392161, -0.27795169, -0.68212604, 0.34690748, -0.303387],
      ![-0.10486123, 0.36763401, -0.20972247, 0.2084573, 0.26277278, 0.0659889, -0.3145837, 0.73526802, 0.10359607], ![0.01864234, 0.56338255, 0.03728469, 0.49522373, 0.58202489, 0.41270728, 0.05592703, -0.44403122, 0.51386607], ![0.1412282, 0.75767653, 0.28245639, 0.77985926, -0.6718916, 0.75684927, 0.42368458, -0.05544327, -0.64970887], ![0.26089798, -0.62344768, 0.52179595, -0.51307244, -0.36254971, -0.47799151, 0.78269393, 0.32390096, -0.25217446], ![0.37567414, -0.44153177, 0.75134828, -0.24657044, -0.06585763, -0.15577408, -0.44377391, 0.68773279, 0.1291037], ![0.48371672, -0.27028832, -0.60336288, 0.00429667, 0.2134284, 0.1475398, -0.11964616, -0.54057665, 0.48801339], ![0.58342456, -0.11225514, -0.40394721, 0.23581109, 0.47116941, 0.42745508, 0.17947735, -0.22451029, -0.75156067], ![0.6482865, -0.0094514, -0.27422333, 0.38641586, 0.6388351, 0.60954557, 0.37406317, -0.0189028, -0.53609397]
    ]
  let cPh : Fin 35 → Fin 9 → ℚ := ![
      ![-0.93129025, -0.98400824, 0.73460305, -0.72603617, 0.98128355, -0.71868021, -0.43696708, 0.93654443, 0.42565225], ![-0.93123418, -0.98405165, 0.73439421, -0.72579042, 0.98120688, -0.71898052, -0.4365518, 0.93671531, 0.42518965], ![-0.93112274, -0.98413772, 0.73397913, -0.72530198, 0.9810541, -0.7195767, -0.43572657, 0.9370541, 0.42427035], ![-0.93090213, -0.98430722, 0.73315757, -0.72433511, 0.98075021, -0.72075396, -0.43409376, 0.93772141, 0.42245131], ![-0.93047032, -0.98463565, 0.73155, -0.7224427, 0.98014982, -0.72304716, -0.43090082, 0.93901472, 0.41889386], ![-0.92964033, -0.98525455, 0.72846229, -0.71880611, 0.97897542, -0.72741344, -0.4247755, 0.94145305, 0.41206813], ![-0.92809239, -0.98636618, 0.72271097, -0.71202654, 0.97671486, -0.73541361, -0.41339273, 0.94583648, 0.39937993], ![-0.92532894, -0.98821735, 0.71246733, -0.69993326, 0.97246006, -0.74924607, -0.39320435, 0.95314706, 0.37686552], ![-0.92065465, -0.990981, 0.69520995, -0.67951183, 0.96466288, -0.77139283, -0.35944192, 0.96408667, 0.3391892],
      ![-0.91318087, -0.9945222, 0.66779861, -0.64696845, 0.9507785, -0.803776, -0.30646097, 0.97814883, 0.28003205], ![-0.90182197, -0.99808871, 0.62656573, -0.59782411, 0.92680149, -0.84660096, -0.22827953, 0.99236215, 0.19274156], ![-0.88525868, -0.99999448, 0.56736586, -0.52699748, 0.88679962, -0.89712018, -0.11927246, 0.99997791, 0.07125691], ![-0.86188152, -0.99734515, 0.48567954, -0.42903291, 0.82266601, -0.94841205, 0.02468514, 0.98939471, -0.08829103], ![-0.82974115, -0.9858381, 0.37694075, -0.2987213, 0.72438905, -0.98827947, 0.20421467, 0.94375353, -0.28480222], ![-0.78653666, -0.95968065, 0.23727988, -0.13238645, 0.5812371, -0.99859675, 0.41327805, 0.8419739, -0.5079813], ![-0.72966569, -0.91170749, 0.06482407, 0.06998152, 0.38430766, -0.95586734, 0.63506596, 0.66242111, -0.73319065], ![-0.65635746, -0.8338184, -0.13838979, 0.30175484, 0.13079723, -0.83418977, 0.83802377, 0.39050628, -0.91734082], ![-0.56391884, -0.71789579, -0.36399107, 0.54623792, -0.17006725, -0.61201256, 0.97444169, 0.03074878, -0.99977407],
      ![-0.45011171, -0.55734985, -0.59479892, 0.7738529, -0.49054532, -0.28343848, 0.9855636, -0.37872228, -0.91389795], ![-0.31367495, -0.34935829, -0.80321607, 0.9418694, -0.78011482, 0.12728616, 0.81757244, -0.75589757, -0.61446333], ![-0.15497712, -0.09765773, -0.95196421, 0.99931965, -0.96806117, 0.55346016, 0.45004237, -0.98092595, -0.11843593], ![0.02326449, 0.18462465, -0.99891753, 0.89948152, -0.97824793, 0.88600954, -0.06974297, -0.9318275, 0.45776647], ![0.21533459, 0.47309877, -0.90726203, 0.61994009, -0.75846668, 0.99808816, -0.60606436, -0.5523551, 0.89973608], ![0.41214151, 0.73258403, -0.66027877, 0.18516738, -0.3182497, 0.79902372, -0.95639807, 0.07335877, 0.97167901], ![0.60137911, 0.9213241, -0.27668635, -0.31984315, 0.24343158, 0.30207119, -0.93416587, 0.6976762, 0.56464766], ![0.7684679, 0.99946038, 0.18108584, -0.75942821, 0.74703467, -0.33560213, -0.49015062, 0.99784212, -0.16729055], ![0.89837056, 0.94042864, 0.61413934, -0.9884667, 0.99419055, -0.84942406, 0.20507885, 0.76881204, -0.82149182],
      ![0.97808873, 0.741651, 0.91331513, -0.9143427, 0.86505037, -0.99130356, 0.80851775, 0.10009244, -0.97861238], ![0.99930501, 0.42958326, 0.99722099, -0.54831572, 0.39562342, -0.67825239, 0.99375085, -0.63091647, -0.51676175], ![0.9603737, 0.05541492, 0.8446353, -0.01107765, -0.22506831, -0.05706682, 0.66195736, -0.99385838, 0.26805984], ![0.8669254, -0.3182671, 0.50311933, 0.51812, -0.74843349, 0.57680603, 0.00540851, -0.79741212, 0.87548929], ![0.73076916, -0.63478697, 0.06804719, 0.88085033, -0.99133808, 0.95186015, -0.63131565, -0.19409102, 0.96684927], ![0.56741479, -0.85741207, -0.35608094, 0.99996308, -0.91027157, 0.956779, -0.97150595, 0.47031089, 0.56031789], ![0.39305092, -0.97490325, -0.69102195, 0.89083245, -0.58789768, 0.6562863, -0.93626454, 0.90087268, -0.06762339], ![0.27079938, -0.99982135, -0.8533354, 0.71593653, -0.28894642, 0.34449912, -0.73296474, 0.99928545, -0.47820382]
    ]
  let sPh : Fin 35 → Fin 9 → ℚ := ![
      ![-0.36427802, 0.17812294, 0.67849714, -0.68765652, 0.19256839, 0.69534075, -0.8994775, -0.35054891, 0.90488683], ![-0.36442132, 0.17788296, 0.67872317, -0.68791589, 0.19295871, 0.69503023, -0.89967913, -0.35009204, 0.90510428], ![-0.36470597, 0.17740617, 0.67917202, -0.68843085, 0.19373396, 0.69441297, -0.90007908, -0.34918422, 0.90553557], ![-0.36526869, 0.1764633, 0.68005881, -0.68944807, 0.19526655, 0.69319098, -0.9008677, -0.3473882, 0.90638562], ![-0.36636729, 0.17462141, 0.68178779, -0.6914308, 0.19825825, 0.69079867, -0.90239929, -0.34387694, 0.90803521], ![-0.36846827, 0.17109493, 0.68508591, -0.6952106, 0.20397827, 0.68619945, -0.90529872, -0.33714412, 0.91115304], ![-0.37234999, 0.16456535, 0.69115038, -0.70215255, 0.21454156, 0.67761849, -0.91055283, -0.32464342, 0.91678551], ![-0.37916533, 0.15305709, 0.70170529, -0.71420825, 0.23306959, 0.66229172, -0.91945111, -0.30250733, 0.92626799], ![-0.39037804, 0.13400248, 0.71880673, -0.73366455, 0.26348723, 0.63635925, -0.93316746, -0.26558783, 0.94071818],
      ![-0.40755454, 0.10452552, 0.74434201, -0.76251677, 0.30987133, 0.59493204, -0.95188323, -0.20790591, 0.95999066], ![-0.43210778, 0.06179746, 0.77936858, -0.80162731, 0.37555159, 0.53222816, -0.97359564, -0.12335869, 0.98124957], ![-0.46509898, 0.00332367, 0.82346584, -0.84986685, 0.46215412, 0.44178658, -0.99286158, -0.00664729, 0.99745802], ![-0.50710969, -0.07281925, 0.87413694, -0.90328886, 0.56852496, 0.31704035, -0.99969531, 0.14525187, 0.99609474], ![-0.55814838, -0.16769984, 0.92623738, -0.9543404, 0.6893914, 0.15265545, -0.97892614, 0.33064976, 0.95858631], ![-0.61754358, -0.2810926, 0.97144134, -0.9911982, 0.81373425, -0.05295786, -0.91060489, 0.53951825, 0.8613681], ![-0.68380405, -0.41083993, 0.99789673, -0.99754831, 0.92320509, -0.29379863, -0.77245791, 0.74913168, 0.68002314], ![-0.75445005, -0.55203883, 0.99037786, -0.95338556, 0.99140916, -0.5514775, -0.54563372, 0.92060027, 0.39810278], ![-0.82583021, -0.69615059, 0.93140244, -0.83763007, 0.98543247, -0.79084804, -0.22464057, 0.99952718, 0.02125562],
      ![-0.89297226, -0.83027775, 0.80387452, -0.63336537, 0.87141568, -0.95899043, 0.1693056, 0.92551037, -0.40594401], ![-0.94953043, -0.93698922, 0.5956878, -0.33597923, 0.62563637, -0.99186606, 0.57582576, 0.65468989, -0.78894538], ![-0.98791808, -0.99522008, 0.30620933, 0.03688135, 0.25071411, -0.83287565, 0.8930072, 0.19438179, -0.99296172], ![-0.99972938, -0.98280912, -0.04651627, 0.43695881, -0.20743913, -0.46366702, 0.99756502, -0.36290151, -0.88907247], ![-0.97654034, -0.88100939, -0.42056581, 0.78464915, -0.65171182, 0.06180634, 0.79541561, -0.83360893, -0.43643439], ![-0.91111985, -0.6806766, -0.7510206, 0.98270701, -0.94800693, 0.6012995, 0.29206633, -0.99730564, 0.23630468], ![-0.79896381, -0.38879545, -0.96096029, 0.94747051, -0.96991808, 0.95328538, -0.35683907, -0.71641324, 0.82533207], ![-0.63988834, -0.03284721, -0.98346731, 0.65059111, -0.66478508, 0.94200383, -0.87163775, -0.06565899, 0.98590765], ![-0.43923836, 0.33999114, -0.78919762, 0.15143841, -0.1076343, 0.52771087, -0.97874547, 0.63947482, 0.5702203],
      ![-0.20818845, 0.67078596, -0.40725357, -0.40494127, 0.50168502, -0.131595, -0.58847179, 0.99497816, -0.20571291], ![0.03727604, 0.90302726, 0.07450029, -0.83627141, 0.91841282, -0.73482902, 0.11162097, 0.77585077, -0.85612925], ![0.27871555, 0.99846344, 0.53534215, -0.99993868, 0.974343, -0.99837039, 0.7495415, 0.11065944, -0.96340227], ![0.4984379, 0.94800109, 0.86421695, -0.85530794, 0.66320986, -0.81688115, 0.99998541, -0.60343509, -0.48323753], ![0.68262466, 0.7726872, 0.99768213, -0.47339486, 0.13133474, -0.30653264, 0.77552598, -0.98098354, 0.25534779], ![0.82343212, 0.5146305, 0.93445512, 0.00859323, -0.41401169, 0.29081601, 0.23701517, -0.8825008, 0.82827765], ![0.91951671, 0.22262896, 0.72283378, 0.45433197, -0.8089353, 0.75451196, -0.35129575, -0.43408341, 0.99771095], ![0.96263582, 0.01890167, 0.52136234, 0.69816537, -0.95734528, 0.93878665, -0.68026663, -0.03779659, 0.87824889]
    ]
  let LN : Fin 9 → ℝ := ![2, 3, 4, 5, 6, 7, 8, 9, 10]
  let LC : Fin 9 → ℚ := ![0.6931471806, 1.0986122887, 1.3862943611, 1.6094379124, 1.7917594692, 1.9459101491, 2.0794415417, 2.1972245773, 2.302585093]
  let d := DR i j
  let k := K i j
  let C := cPh i j
  let S := sPh i j
  let p := (362880 - 181440*d^2 + 15120*d^4 - 504*d^6 + 9*d^8)/362880
  let q := (362880*d - 60480*d^3 + 3024*d^5 - 72*d^7 + d^9)/362880
  have hlog : |Real.log (LN j) - (LC j : ℝ)| ≤ 1 / 100000000 := by
    fin_cases j <;> simp [LC, LN]
    · simpa only [one_div] using log_bound_2_z4q8x
    · simpa only [one_div] using log_bound_3_z4q8x
    · simpa only [one_div] using log_bound_4_z4q8x
    · simpa only [one_div] using log_bound_5_z4q8x
    · simpa only [one_div] using log_bound_6_z4q8x
    · simpa only [one_div] using log_bound_7_z4q8x
    · simpa only [one_div] using log_bound_8_z4q8x
    · simpa only [one_div] using log_bound_9_z4q8x
    · simpa only [one_div] using log_bound_10_z4q8x
  have htimes : 14 ≤ a ∧ a ≤ 20 := by
    have hh : ∀ u : Fin 35, (14:ℚ) ≤ cells u ∧ cells u ≤ 20 := by decide +kernel
    have h1 := hh i
    constructor
    · rw [ha]; exact_mod_cast h1.1
    · rw [ha]; exact_mod_cast h1.2
  have hn : (k : ℝ) ≤ 20 := by
    have hh : ∀ (u : Fin 35) (v : Fin 9), K u v ≤ 20 := by decide +kernel
    have h2 := hh i j
    exact_mod_cast h2
  have hpi : |(3.1415926536:ℝ) - Real.pi| ≤ 1 / 10000000000 := by
    rw [abs_le]; constructor <;> linarith [Real.pi_gt_d20, Real.pi_lt_d20]
  have hnum : |d| ≤ 1 ∧
      |((cells i) : ℝ) * (LC j : ℝ) - (2 * (d : ℝ) + (k : ℝ) * 3.1415926536)| ≤ 1 / 50000000 ∧
      |(-1:ℝ)^k * (2 * (p : ℝ)^2 - 1) - (C : ℝ)| ≤ 1 / 10000000 ∧
      |(-1:ℝ)^k * (2 * (q : ℝ) * (p : ℝ)) - (S : ℝ)| ≤ 1 / 10000000 := by
    have hrat : ∀ (u : Fin 35) (v : Fin 9),
        let d := DR u v
        let k := K u v
        |d| ≤ 1 ∧ |((cells u) : ℚ) * (LC v) - (2 * d + (k:ℚ) * 3.1415926536)| ≤ 1 / 50000000 ∧
          |(-1:ℚ)^k * (2 * ((362880 - 181440*d^2 + 15120*d^4 - 504*d^6 + 9*d^8)/362880)^2 - 1) - cPh u v| ≤ 1 / 10000000 ∧
          |(-1:ℚ)^k * (2 * ((362880*d - 60480*d^3 + 3024*d^5 - 72*d^7 + d^9)/362880) * ((362880 - 181440*d^2 + 15120*d^4 - 504*d^6 + 9*d^8)/362880)) - sPh u v| ≤ 1 / 10000000 := by
      decide +kernel
    have h := hrat i j
    dsimp only [d,k,C,S,p,q]
    refine ⟨?_,?_,?_,?_⟩
    · exact_mod_cast h.1
    · have H := (Rat.cast_le (K := ℝ)).mpr h.2.1
      push_cast at H ⊢
      simpa only [Rat.cast_ofScientific] using H
    · have H := (Rat.cast_le (K := ℝ)).mpr h.2.2.1
      push_cast at H ⊢
      simpa only [Rat.cast_ofScientific] using H
    · have H := (Rat.cast_le (K := ℝ)).mpr h.2.2.2
      push_cast at H ⊢
      simpa only [Rat.cast_ofScientific] using H
  have he : |a * Real.log (LN j) - (2 * (d : ℝ) + (k : ℝ) * Real.pi)| ≤ 5 / 10000000 := by
    have ha' : a = ((cells i) : ℝ) := ha
    have ha0 : 0 ≤ a := by linarith [htimes.1]
    have ha20 : |a| ≤ 20 := by rw [abs_of_nonneg ha0]; linarith [htimes.2]
    have hkabs : |(k:ℝ)| ≤ 20 := by rw [abs_of_nonneg (Nat.cast_nonneg k)]; exact hn
    have h3' : |a * (LC j : ℝ) - (2 * (d : ℝ) + (k : ℝ) * 3.1415926536)| ≤ 1 / 50000000 := by
      rw [ha']; exact hnum.2.1
    have hA : |a * (Real.log (LN j) - (LC j : ℝ))| ≤ 20 * (1 / 100000000) := by
      rw [abs_mul]
      exact mul_le_mul ha20 hlog (abs_nonneg _) (by norm_num)
    have hB : |(k : ℝ) * (3.1415926536 - Real.pi)| ≤ 20 * (1 / 10000000000) := by
      rw [abs_mul]
      exact mul_le_mul hkabs hpi (abs_nonneg _) (by norm_num)
    have e1 : a * Real.log (LN j) - (2 * (d : ℝ) + (k : ℝ) * Real.pi) =
        (a * (Real.log (LN j) - (LC j : ℝ)) +
          (a * (LC j : ℝ) - (2 * (d : ℝ) + (k : ℝ) * 3.1415926536))) +
          (k : ℝ) * (3.1415926536 - Real.pi) := by ring
    rw [e1]
    have htri1 := abs_add_le
      (a * (Real.log (LN j) - (LC j : ℝ)) +
        (a * (LC j : ℝ) - (2 * (d : ℝ) + (k : ℝ) * 3.1415926536)))
      ((k : ℝ) * (3.1415926536 - Real.pi))
    have htri2 := abs_add_le
      (a * (Real.log (LN j) - (LC j : ℝ)))
      (a * (LC j : ℝ) - (2 * (d : ℝ) + (k : ℝ) * 3.1415926536))
    linarith [htri1, htri2, hA, h3', hB]
  have hd : |(d:ℝ)| ≤ 1 := by exact_mod_cast hnum.1
  have hphase := phase_cell_z4q8x (θ := a * Real.log (LN j)) k hd he
    (by simpa [p] using hnum.2.2.1) (by simpa [p,q] using hnum.2.2.2)
  have hC : (C:ℝ) = (cPh i j : ℝ) := rfl
  have hS : (S:ℝ) = (sPh i j : ℝ) := rfl
  constructor
  · have h1 := hphase.1
    rw [abs_le] at h1
    rw [Set.mem_Icc]
    constructor
    · rw [← hC]; linarith [h1.1]
    · rw [← hC]; linarith [h1.2]
  · have h2 := hphase.2
    rw [abs_le] at h2
    rw [Set.mem_Icc]
    constructor
    · rw [← hS]; linarith [h2.1]
    · rw [← hS]; linarith [h2.2]
private theorem point_bounds_z4q8x :
    let cells : Fin 35 → ℚ := ![
    14.135, 14.135222, 14.135663, 14.136535, 14.138238, 14.141497, 14.147526, 14.158136, 14.175662, 14.202687, 14.241718, 14.294979,
    14.364346, 14.451376, 14.557361, 14.683377, 14.830319, 14.998908, 15.18968, 15.402953, 15.638771, 15.896827, 16.176375, 16.476122,
    16.794125, 17.127701, 17.473374, 17.826875, 18.183231, 18.536939, 18.882233, 19.213407, 19.525152, 19.812848, 20
  ]
    let aLow : Fin 34 → ℚ := ![
    0.0002025, 0.0003784, 0.0007282, 0.0014199, 0.0027713, 0.0053584, 0.010148, 0.0185883, 0.0325616, 0.0541835, 0.0855673, 0.128678,
    0.1852877, 0.2569852, 0.3451799, 0.4510661, 0.5755333, 0.7189958, 0.8811455, 1.0606198, 1.2545953, 1.4583457, 1.6648488, 1.8645609,
    2.0455461, 2.1941483, 2.2963383, 2.3397007, 2.3157595, 2.2220846, 2.0634381, 1.8514774, 1.602941, 1.336834
  ]
    let dUp : Fin 34 → ℚ := ![
    0.79323, 0.79326, 0.79332, 0.79343, 0.79365, 0.79408, 0.79487, 0.79625, 0.79854, 0.80207, 0.80717, 0.81415,
    0.82326, 0.83472, 0.84871, 0.86538, 0.88483, 0.90714, 0.93231, 0.96024, 0.99075, 1.02348, 1.05789, 1.09321,
    1.12843, 1.1623, 1.19339, 1.22021, 1.2414, 1.25584, 1.26296, 1.2628, 1.25609, 1.24411
  ]
    ∀ i : Fin 34,
      let a : ℝ := ((cells i.castSucc) : ℝ)
      let v : ℝ := 1 / (a ^ 2 + 1 / 4)
      ((aLow i : ℝ) ^ 2 ≤ ((1 + ((( 2 : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * Complex.exp (-(((a * Real.log (2 : ℝ) : ℝ)) : ℂ) * I) + ((( 3 : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * Complex.exp (-(((a * Real.log (3 : ℝ) : ℝ)) : ℂ) * I) + ((( 4 : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * Complex.exp (-(((a * Real.log (4 : ℝ) : ℝ)) : ℂ) * I) + ((( 5 : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * Complex.exp (-(((a * Real.log (5 : ℝ) : ℝ)) : ℂ) * I) + ((( 6 : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * Complex.exp (-(((a * Real.log (6 : ℝ) : ℝ)) : ℂ) * I) + ((( 7 : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * Complex.exp (-(((a * Real.log (7 : ℝ) : ℝ)) : ℂ) * I) + ((( 8 : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * Complex.exp (-(((a * Real.log (8 : ℝ) : ℝ)) : ℂ) * I) + ((( 9 : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * Complex.exp (-(((a * Real.log (9 : ℝ) : ℝ)) : ℂ) * I) + ((( 10 : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * Complex.exp (-(((a * Real.log (10 : ℝ) : ℝ)) : ℂ) * I) * (10 / ((((1 / 2 : ℂ) + (a : ℂ) * I)) - 1) + 1 / 2 + (((1 / 2 : ℂ) + (a : ℂ) * I)) / 120 - (((1 / 2 : ℂ) + (a : ℂ) * I)) * ((((1 / 2 : ℂ) + (a : ℂ) * I)) + 1) * ((((1 / 2 : ℂ) + (a : ℂ) * I)) + 2) / 720000 + (((1 / 2 : ℂ) + (a : ℂ) * I)) * ((((1 / 2 : ℂ) + (a : ℂ) * I)) + 1) * ((((1 / 2 : ℂ) + (a : ℂ) * I)) + 2) * ((((1 / 2 : ℂ) + (a : ℂ) * I)) + 3) * ((((1 / 2 : ℂ) + (a : ℂ) * I)) + 4) / 3024000000 - (((1 / 2 : ℂ) + (a : ℂ) * I)) * ((((1 / 2 : ℂ) + (a : ℂ) * I)) + 1) * ((((1 / 2 : ℂ) + (a : ℂ) * I)) + 2) * ((((1 / 2 : ℂ) + (a : ℂ) * I)) + 3) * ((((1 / 2 : ℂ) + (a : ℂ) * I)) + 4) * ((((1 / 2 : ℂ) + (a : ℂ) * I)) + 5) * ((((1 / 2 : ℂ) + (a : ℂ) * I)) + 6) / 12096000000000))).re ^ 2 + ((1 + ((( 2 : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * Complex.exp (-(((a * Real.log (2 : ℝ) : ℝ)) : ℂ) * I) + ((( 3 : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * Complex.exp (-(((a * Real.log (3 : ℝ) : ℝ)) : ℂ) * I) + ((( 4 : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * Complex.exp (-(((a * Real.log (4 : ℝ) : ℝ)) : ℂ) * I) + ((( 5 : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * Complex.exp (-(((a * Real.log (5 : ℝ) : ℝ)) : ℂ) * I) + ((( 6 : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * Complex.exp (-(((a * Real.log (6 : ℝ) : ℝ)) : ℂ) * I) + ((( 7 : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * Complex.exp (-(((a * Real.log (7 : ℝ) : ℝ)) : ℂ) * I) + ((( 8 : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * Complex.exp (-(((a * Real.log (8 : ℝ) : ℝ)) : ℂ) * I) + ((( 9 : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * Complex.exp (-(((a * Real.log (9 : ℝ) : ℝ)) : ℂ) * I) + ((( 10 : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * Complex.exp (-(((a * Real.log (10 : ℝ) : ℝ)) : ℂ) * I) * (10 / ((((1 / 2 : ℂ) + (a : ℂ) * I)) - 1) + 1 / 2 + (((1 / 2 : ℂ) + (a : ℂ) * I)) / 120 - (((1 / 2 : ℂ) + (a : ℂ) * I)) * ((((1 / 2 : ℂ) + (a : ℂ) * I)) + 1) * ((((1 / 2 : ℂ) + (a : ℂ) * I)) + 2) / 720000 + (((1 / 2 : ℂ) + (a : ℂ) * I)) * ((((1 / 2 : ℂ) + (a : ℂ) * I)) + 1) * ((((1 / 2 : ℂ) + (a : ℂ) * I)) + 2) * ((((1 / 2 : ℂ) + (a : ℂ) * I)) + 3) * ((((1 / 2 : ℂ) + (a : ℂ) * I)) + 4) / 3024000000 - (((1 / 2 : ℂ) + (a : ℂ) * I)) * ((((1 / 2 : ℂ) + (a : ℂ) * I)) + 1) * ((((1 / 2 : ℂ) + (a : ℂ) * I)) + 2) * ((((1 / 2 : ℂ) + (a : ℂ) * I)) + 3) * ((((1 / 2 : ℂ) + (a : ℂ) * I)) + 4) * ((((1 / 2 : ℂ) + (a : ℂ) * I)) + 5) * ((((1 / 2 : ℂ) + (a : ℂ) * I)) + 6) / 12096000000000))).im ^ 2) ∧
      ((((((( 2 : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * (-(((Real.log (2 : ℝ) : ℝ) : ℂ) * I)) * Complex.exp (-(((a * Real.log (2 : ℝ) : ℝ)) : ℂ) * I) + ((( 3 : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * (-(((Real.log (3 : ℝ) : ℝ) : ℂ) * I)) * Complex.exp (-(((a * Real.log (3 : ℝ) : ℝ)) : ℂ) * I) + ((( 4 : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * (-(((Real.log (4 : ℝ) : ℝ) : ℂ) * I)) * Complex.exp (-(((a * Real.log (4 : ℝ) : ℝ)) : ℂ) * I) + ((( 5 : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * (-(((Real.log (5 : ℝ) : ℝ) : ℂ) * I)) * Complex.exp (-(((a * Real.log (5 : ℝ) : ℝ)) : ℂ) * I) + ((( 6 : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * (-(((Real.log (6 : ℝ) : ℝ) : ℂ) * I)) * Complex.exp (-(((a * Real.log (6 : ℝ) : ℝ)) : ℂ) * I) + ((( 7 : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * (-(((Real.log (7 : ℝ) : ℝ) : ℂ) * I)) * Complex.exp (-(((a * Real.log (7 : ℝ) : ℝ)) : ℂ) * I) + ((( 8 : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * (-(((Real.log (8 : ℝ) : ℝ) : ℂ) * I)) * Complex.exp (-(((a * Real.log (8 : ℝ) : ℝ)) : ℂ) * I) + ((( 9 : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * (-(((Real.log (9 : ℝ) : ℝ) : ℂ) * I)) * Complex.exp (-(((a * Real.log (9 : ℝ) : ℝ)) : ℂ) * I) + ((( 10 : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * Complex.exp (-(((a * Real.log (10 : ℝ) : ℝ)) : ℂ) * I) * (I * ((-10 / ((((1 / 2 : ℂ) + (a : ℂ) * I)) - 1) ^ 2 + 1 / 120 - (3 * (((1 / 2 : ℂ) + (a : ℂ) * I)) ^ 2 + 6 * (((1 / 2 : ℂ) + (a : ℂ) * I)) + 2) / 720000 + (5 * (((1 / 2 : ℂ) + (a : ℂ) * I)) ^ 4 + 40 * (((1 / 2 : ℂ) + (a : ℂ) * I)) ^ 3 + 105 * (((1 / 2 : ℂ) + (a : ℂ) * I)) ^ 2 + 100 * (((1 / 2 : ℂ) + (a : ℂ) * I)) + 24) / 3024000000 - (7 * (((1 / 2 : ℂ) + (a : ℂ) * I)) ^ 6 + 126 * (((1 / 2 : ℂ) + (a : ℂ) * I)) ^ 5 + 875 * (((1 / 2 : ℂ) + (a : ℂ) * I)) ^ 4 + 2940 * (((1 / 2 : ℂ) + (a : ℂ) * I)) ^ 3 + 4872 * (((1 / 2 : ℂ) + (a : ℂ) * I)) ^ 2 + 3528 * (((1 / 2 : ℂ) + (a : ℂ) * I)) + 720) / 12096000000000) - ((Real.log (10 : ℝ) : ℝ) : ℂ) * (10 / ((((1 / 2 : ℂ) + (a : ℂ) * I)) - 1) + 1 / 2 + (((1 / 2 : ℂ) + (a : ℂ) * I)) / 120 - (((1 / 2 : ℂ) + (a : ℂ) * I)) * ((((1 / 2 : ℂ) + (a : ℂ) * I)) + 1) * ((((1 / 2 : ℂ) + (a : ℂ) * I)) + 2) / 720000 + (((1 / 2 : ℂ) + (a : ℂ) * I)) * ((((1 / 2 : ℂ) + (a : ℂ) * I)) + 1) * ((((1 / 2 : ℂ) + (a : ℂ) * I)) + 2) * ((((1 / 2 : ℂ) + (a : ℂ) * I)) + 3) * ((((1 / 2 : ℂ) + (a : ℂ) * I)) + 4) / 3024000000 - (((1 / 2 : ℂ) + (a : ℂ) * I)) * ((((1 / 2 : ℂ) + (a : ℂ) * I)) + 1) * ((((1 / 2 : ℂ) + (a : ℂ) * I)) + 2) * ((((1 / 2 : ℂ) + (a : ℂ) * I)) + 3) * ((((1 / 2 : ℂ) + (a : ℂ) * I)) + 4) * ((((1 / 2 : ℂ) + (a : ℂ) * I)) + 5) * ((((1 / 2 : ℂ) + (a : ℂ) * I)) + 6) / 12096000000000))))).re ^ 2 + ((((( 2 : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * (-(((Real.log (2 : ℝ) : ℝ) : ℂ) * I)) * Complex.exp (-(((a * Real.log (2 : ℝ) : ℝ)) : ℂ) * I) + ((( 3 : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * (-(((Real.log (3 : ℝ) : ℝ) : ℂ) * I)) * Complex.exp (-(((a * Real.log (3 : ℝ) : ℝ)) : ℂ) * I) + ((( 4 : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * (-(((Real.log (4 : ℝ) : ℝ) : ℂ) * I)) * Complex.exp (-(((a * Real.log (4 : ℝ) : ℝ)) : ℂ) * I) + ((( 5 : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * (-(((Real.log (5 : ℝ) : ℝ) : ℂ) * I)) * Complex.exp (-(((a * Real.log (5 : ℝ) : ℝ)) : ℂ) * I) + ((( 6 : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * (-(((Real.log (6 : ℝ) : ℝ) : ℂ) * I)) * Complex.exp (-(((a * Real.log (6 : ℝ) : ℝ)) : ℂ) * I) + ((( 7 : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * (-(((Real.log (7 : ℝ) : ℝ) : ℂ) * I)) * Complex.exp (-(((a * Real.log (7 : ℝ) : ℝ)) : ℂ) * I) + ((( 8 : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * (-(((Real.log (8 : ℝ) : ℝ) : ℂ) * I)) * Complex.exp (-(((a * Real.log (8 : ℝ) : ℝ)) : ℂ) * I) + ((( 9 : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * (-(((Real.log (9 : ℝ) : ℝ) : ℂ) * I)) * Complex.exp (-(((a * Real.log (9 : ℝ) : ℝ)) : ℂ) * I) + ((( 10 : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * Complex.exp (-(((a * Real.log (10 : ℝ) : ℝ)) : ℂ) * I) * (I * ((-10 / ((((1 / 2 : ℂ) + (a : ℂ) * I)) - 1) ^ 2 + 1 / 120 - (3 * (((1 / 2 : ℂ) + (a : ℂ) * I)) ^ 2 + 6 * (((1 / 2 : ℂ) + (a : ℂ) * I)) + 2) / 720000 + (5 * (((1 / 2 : ℂ) + (a : ℂ) * I)) ^ 4 + 40 * (((1 / 2 : ℂ) + (a : ℂ) * I)) ^ 3 + 105 * (((1 / 2 : ℂ) + (a : ℂ) * I)) ^ 2 + 100 * (((1 / 2 : ℂ) + (a : ℂ) * I)) + 24) / 3024000000 - (7 * (((1 / 2 : ℂ) + (a : ℂ) * I)) ^ 6 + 126 * (((1 / 2 : ℂ) + (a : ℂ) * I)) ^ 5 + 875 * (((1 / 2 : ℂ) + (a : ℂ) * I)) ^ 4 + 2940 * (((1 / 2 : ℂ) + (a : ℂ) * I)) ^ 3 + 4872 * (((1 / 2 : ℂ) + (a : ℂ) * I)) ^ 2 + 3528 * (((1 / 2 : ℂ) + (a : ℂ) * I)) + 720) / 12096000000000) - ((Real.log (10 : ℝ) : ℝ) : ℂ) * (10 / ((((1 / 2 : ℂ) + (a : ℂ) * I)) - 1) + 1 / 2 + (((1 / 2 : ℂ) + (a : ℂ) * I)) / 120 - (((1 / 2 : ℂ) + (a : ℂ) * I)) * ((((1 / 2 : ℂ) + (a : ℂ) * I)) + 1) * ((((1 / 2 : ℂ) + (a : ℂ) * I)) + 2) / 720000 + (((1 / 2 : ℂ) + (a : ℂ) * I)) * ((((1 / 2 : ℂ) + (a : ℂ) * I)) + 1) * ((((1 / 2 : ℂ) + (a : ℂ) * I)) + 2) * ((((1 / 2 : ℂ) + (a : ℂ) * I)) + 3) * ((((1 / 2 : ℂ) + (a : ℂ) * I)) + 4) / 3024000000 - (((1 / 2 : ℂ) + (a : ℂ) * I)) * ((((1 / 2 : ℂ) + (a : ℂ) * I)) + 1) * ((((1 / 2 : ℂ) + (a : ℂ) * I)) + 2) * ((((1 / 2 : ℂ) + (a : ℂ) * I)) + 3) * ((((1 / 2 : ℂ) + (a : ℂ) * I)) + 4) * ((((1 / 2 : ℂ) + (a : ℂ) * I)) + 5) * ((((1 / 2 : ℂ) + (a : ℂ) * I)) + 6) / 12096000000000))))).im ^ 2) ≤ ((dUp i : ℝ)) ^ 2) := by
  dsimp only
  intro i
  have hl2 : Real.log (2 : ℝ) ∈ Set.Icc (0.6931471706 : ℝ) (0.6931471906 : ℝ) := by
    have h := log_bound_2_z4q8x
    rw [abs_le] at h
    constructor <;> linarith [h.1, h.2]
  have hl3 : Real.log (3 : ℝ) ∈ Set.Icc (1.0986122787 : ℝ) (1.0986122987 : ℝ) := by
    have h := log_bound_3_z4q8x
    rw [abs_le] at h
    constructor <;> linarith [h.1, h.2]
  have hl4 : Real.log (4 : ℝ) ∈ Set.Icc (1.3862943511 : ℝ) (1.3862943711 : ℝ) := by
    have h := log_bound_4_z4q8x
    rw [abs_le] at h
    constructor <;> linarith [h.1, h.2]
  have hl5 : Real.log (5 : ℝ) ∈ Set.Icc (1.6094379024 : ℝ) (1.6094379224 : ℝ) := by
    have h := log_bound_5_z4q8x
    rw [abs_le] at h
    constructor <;> linarith [h.1, h.2]
  have hl6 : Real.log (6 : ℝ) ∈ Set.Icc (1.7917594592 : ℝ) (1.7917594792 : ℝ) := by
    have h := log_bound_6_z4q8x
    rw [abs_le] at h
    constructor <;> linarith [h.1, h.2]
  have hl7 : Real.log (7 : ℝ) ∈ Set.Icc (1.9459101391 : ℝ) (1.9459101591 : ℝ) := by
    have h := log_bound_7_z4q8x
    rw [abs_le] at h
    constructor <;> linarith [h.1, h.2]
  have hl8 : Real.log (8 : ℝ) ∈ Set.Icc (2.0794415317 : ℝ) (2.0794415517 : ℝ) := by
    have h := log_bound_8_z4q8x
    rw [abs_le] at h
    constructor <;> linarith [h.1, h.2]
  have hl9 : Real.log (9 : ℝ) ∈ Set.Icc (2.1972245673 : ℝ) (2.1972245873 : ℝ) := by
    have h := log_bound_9_z4q8x
    rw [abs_le] at h
    constructor <;> linarith [h.1, h.2]
  have hl10 : Real.log (10 : ℝ) ∈ Set.Icc (2.302585083 : ℝ) (2.302585103 : ℝ) := by
    have h := log_bound_10_z4q8x
    rw [abs_le] at h
    constructor <;> linarith [h.1, h.2]
  have hp2 : ((2 : ℝ) ^ (-(1 / 2 : ℝ))) ∈ Set.Icc (0.70710677 : ℝ) (0.70710679 : ℝ) := by
    have h := amp_bound_2_z4q8x
    rw [abs_le] at h
    constructor <;> linarith [h.1, h.2]
  have hp3 : ((3 : ℝ) ^ (-(1 / 2 : ℝ))) ∈ Set.Icc (0.57735026 : ℝ) (0.57735028 : ℝ) := by
    have h := amp_bound_3_z4q8x
    rw [abs_le] at h
    constructor <;> linarith [h.1, h.2]
  have hp4 : ((4 : ℝ) ^ (-(1 / 2 : ℝ))) ∈ Set.Icc (0.49999999 : ℝ) (0.50000001 : ℝ) := by
    have h := amp_bound_4_z4q8x
    rw [abs_le] at h
    constructor <;> linarith [h.1, h.2]
  have hp5 : ((5 : ℝ) ^ (-(1 / 2 : ℝ))) ∈ Set.Icc (0.44721359 : ℝ) (0.44721361 : ℝ) := by
    have h := amp_bound_5_z4q8x
    rw [abs_le] at h
    constructor <;> linarith [h.1, h.2]
  have hp6 : ((6 : ℝ) ^ (-(1 / 2 : ℝ))) ∈ Set.Icc (0.40824828 : ℝ) (0.4082483 : ℝ) := by
    have h := amp_bound_6_z4q8x
    rw [abs_le] at h
    constructor <;> linarith [h.1, h.2]
  have hp7 : ((7 : ℝ) ^ (-(1 / 2 : ℝ))) ∈ Set.Icc (0.37796446 : ℝ) (0.37796448 : ℝ) := by
    have h := amp_bound_7_z4q8x
    rw [abs_le] at h
    constructor <;> linarith [h.1, h.2]
  have hp8 : ((8 : ℝ) ^ (-(1 / 2 : ℝ))) ∈ Set.Icc (0.35355338 : ℝ) (0.3535534 : ℝ) := by
    have h := amp_bound_8_z4q8x
    rw [abs_le] at h
    constructor <;> linarith [h.1, h.2]
  have hp9 : ((9 : ℝ) ^ (-(1 / 2 : ℝ))) ∈ Set.Icc (0.33333332 : ℝ) (0.33333334 : ℝ) := by
    have h := amp_bound_9_z4q8x
    rw [abs_le] at h
    constructor <;> linarith [h.1, h.2]
  have hp10 : ((10 : ℝ) ^ (-(1 / 2 : ℝ))) ∈ Set.Icc (0.31622776 : ℝ) (0.31622778 : ℝ) := by
    have h := amp_bound_10_z4q8x
    rw [abs_le] at h
    constructor <;> linarith [h.1, h.2]
  fin_cases i
  · simp only [Matrix.cons_val, Fin.reduceFinMk, Fin.reduceCastSucc, Fin.castSucc_mk, Fin.isValue, Fin.val_mk, Fin.val_ofNat, Fin.val_natCast, Fin.val_zero, Fin.val_one, Nat.cast_ofNat, Nat.reduceAdd, Nat.reduceMod, Matrix.cons_val_zero, Matrix.cons_val_zero', Matrix.cons_val_succ, Matrix.cons_val_succ', Rat.cast_ofScientific]
    generalize hBdef : (10 / ((((1 / 2 : ℂ) + ((14.135 : ℝ) : ℂ) * I)) - 1) + 1 / 2 + (((1 / 2 : ℂ) + ((14.135 : ℝ) : ℂ) * I)) / 120 - (((1 / 2 : ℂ) + ((14.135 : ℝ) : ℂ) * I)) * ((((1 / 2 : ℂ) + ((14.135 : ℝ) : ℂ) * I)) + 1) * ((((1 / 2 : ℂ) + ((14.135 : ℝ) : ℂ) * I)) + 2) / 720000 + (((1 / 2 : ℂ) + ((14.135 : ℝ) : ℂ) * I)) * ((((1 / 2 : ℂ) + ((14.135 : ℝ) : ℂ) * I)) + 1) * ((((1 / 2 : ℂ) + ((14.135 : ℝ) : ℂ) * I)) + 2) * ((((1 / 2 : ℂ) + ((14.135 : ℝ) : ℂ) * I)) + 3) * ((((1 / 2 : ℂ) + ((14.135 : ℝ) : ℂ) * I)) + 4) / 3024000000 - (((1 / 2 : ℂ) + ((14.135 : ℝ) : ℂ) * I)) * ((((1 / 2 : ℂ) + ((14.135 : ℝ) : ℂ) * I)) + 1) * ((((1 / 2 : ℂ) + ((14.135 : ℝ) : ℂ) * I)) + 2) * ((((1 / 2 : ℂ) + ((14.135 : ℝ) : ℂ) * I)) + 3) * ((((1 / 2 : ℂ) + ((14.135 : ℝ) : ℂ) * I)) + 4) * ((((1 / 2 : ℂ) + ((14.135 : ℝ) : ℂ) * I)) + 5) * ((((1 / 2 : ℂ) + ((14.135 : ℝ) : ℂ) * I)) + 6) / 12096000000000) = B
    generalize hBpdef : (-10 / ((((1 / 2 : ℂ) + ((14.135 : ℝ) : ℂ) * I)) - 1) ^ 2 + 1 / 120 - (3 * (((1 / 2 : ℂ) + ((14.135 : ℝ) : ℂ) * I)) ^ 2 + 6 * (((1 / 2 : ℂ) + ((14.135 : ℝ) : ℂ) * I)) + 2) / 720000 + (5 * (((1 / 2 : ℂ) + ((14.135 : ℝ) : ℂ) * I)) ^ 4 + 40 * (((1 / 2 : ℂ) + ((14.135 : ℝ) : ℂ) * I)) ^ 3 + 105 * (((1 / 2 : ℂ) + ((14.135 : ℝ) : ℂ) * I)) ^ 2 + 100 * (((1 / 2 : ℂ) + ((14.135 : ℝ) : ℂ) * I)) + 24) / 3024000000 - (7 * (((1 / 2 : ℂ) + ((14.135 : ℝ) : ℂ) * I)) ^ 6 + 126 * (((1 / 2 : ℂ) + ((14.135 : ℝ) : ℂ) * I)) ^ 5 + 875 * (((1 / 2 : ℂ) + ((14.135 : ℝ) : ℂ) * I)) ^ 4 + 2940 * (((1 / 2 : ℂ) + ((14.135 : ℝ) : ℂ) * I)) ^ 3 + 4872 * (((1 / 2 : ℂ) + ((14.135 : ℝ) : ℂ) * I)) ^ 2 + 3528 * (((1 / 2 : ℂ) + ((14.135 : ℝ) : ℂ) * I)) + 720) / 12096000000000) = Bp
    have hB : B.re ∈ Set.Icc (0.4805881 : ℝ) (0.48058811 : ℝ) ∧ B.im ∈ Set.Icc (-0.58484623 : ℝ) (-0.58484622 : ℝ) ∧ Bp.re ∈ Set.Icc (0.05907626 : ℝ) (0.05907627 : ℝ) ∧ Bp.im ∈ Set.Icc (-0.00376002 : ℝ) (-0.00376001 : ℝ) := by
      rw [← hBdef, ← hBpdef]
      refine ⟨?_, ?_, ?_, ?_⟩ <;> norm_num [Complex.div_re, Complex.div_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im, Complex.normSq_apply, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.re_ofNat, Complex.im_ofNat, Complex.one_re, Complex.one_im, Complex.natCast_re, Complex.natCast_im, pow_succ, pow_zero, pow_one, one_mul, mul_one, Set.mem_Icc]
    rw [A_re_trig_z4q8x, A_im_trig_z4q8x, Aderiv_re_trig_z4q8x, Aderiv_im_trig_z4q8x]
    obtain ⟨hc2, hs2⟩ := phase_all_z4q8x 0 0 (((14.135 : ℚ) : ℝ)) (by norm_num [Rat.cast_ofScientific]); obtain ⟨hc3, hs3⟩ := phase_all_z4q8x 0 1 (((14.135 : ℚ) : ℝ)) (by norm_num [Rat.cast_ofScientific]); obtain ⟨hc4, hs4⟩ := phase_all_z4q8x 0 2 (((14.135 : ℚ) : ℝ)) (by norm_num [Rat.cast_ofScientific]); obtain ⟨hc5, hs5⟩ := phase_all_z4q8x 0 3 (((14.135 : ℚ) : ℝ)) (by norm_num [Rat.cast_ofScientific]); obtain ⟨hc6, hs6⟩ := phase_all_z4q8x 0 4 (((14.135 : ℚ) : ℝ)) (by norm_num [Rat.cast_ofScientific]); obtain ⟨hc7, hs7⟩ := phase_all_z4q8x 0 5 (((14.135 : ℚ) : ℝ)) (by norm_num [Rat.cast_ofScientific]); obtain ⟨hc8, hs8⟩ := phase_all_z4q8x 0 6 (((14.135 : ℚ) : ℝ)) (by norm_num [Rat.cast_ofScientific]); obtain ⟨hc9, hs9⟩ := phase_all_z4q8x 0 7 (((14.135 : ℚ) : ℝ)) (by norm_num [Rat.cast_ofScientific]); obtain ⟨hc10, hs10⟩ := phase_all_z4q8x 0 8 (((14.135 : ℚ) : ℝ)) (by norm_num [Rat.cast_ofScientific])
    simp only [Matrix.cons_val, Fin.reduceFinMk, Fin.reduceCastSucc, Fin.castSucc_mk, Fin.isValue, Fin.val_mk, Fin.val_ofNat, Fin.val_natCast, Fin.val_zero, Fin.val_one, Nat.cast_ofNat, Nat.reduceAdd, Nat.reduceMod, Matrix.cons_val_zero, Matrix.cons_val_zero', Matrix.cons_val_succ, Matrix.cons_val_succ', Rat.cast_ofScientific] at hc2 hs2 hc3 hs3 hc4 hs4 hc5 hs5 hc6 hs6 hc7 hs7 hc8 hs8 hc9 hs9 hc10 hs10
    constructor <;> dyadic_interval +kernel [prec := 40]
  · simp only [Matrix.cons_val, Fin.reduceFinMk, Fin.reduceCastSucc, Fin.castSucc_mk, Fin.isValue, Fin.val_mk, Fin.val_ofNat, Fin.val_natCast, Fin.val_zero, Fin.val_one, Nat.cast_ofNat, Nat.reduceAdd, Nat.reduceMod, Matrix.cons_val_zero, Matrix.cons_val_zero', Matrix.cons_val_succ, Matrix.cons_val_succ', Rat.cast_ofScientific]
    generalize hBdef : (10 / ((((1 / 2 : ℂ) + ((14.135222 : ℝ) : ℂ) * I)) - 1) + 1 / 2 + (((1 / 2 : ℂ) + ((14.135222 : ℝ) : ℂ) * I)) / 120 - (((1 / 2 : ℂ) + ((14.135222 : ℝ) : ℂ) * I)) * ((((1 / 2 : ℂ) + ((14.135222 : ℝ) : ℂ) * I)) + 1) * ((((1 / 2 : ℂ) + ((14.135222 : ℝ) : ℂ) * I)) + 2) / 720000 + (((1 / 2 : ℂ) + ((14.135222 : ℝ) : ℂ) * I)) * ((((1 / 2 : ℂ) + ((14.135222 : ℝ) : ℂ) * I)) + 1) * ((((1 / 2 : ℂ) + ((14.135222 : ℝ) : ℂ) * I)) + 2) * ((((1 / 2 : ℂ) + ((14.135222 : ℝ) : ℂ) * I)) + 3) * ((((1 / 2 : ℂ) + ((14.135222 : ℝ) : ℂ) * I)) + 4) / 3024000000 - (((1 / 2 : ℂ) + ((14.135222 : ℝ) : ℂ) * I)) * ((((1 / 2 : ℂ) + ((14.135222 : ℝ) : ℂ) * I)) + 1) * ((((1 / 2 : ℂ) + ((14.135222 : ℝ) : ℂ) * I)) + 2) * ((((1 / 2 : ℂ) + ((14.135222 : ℝ) : ℂ) * I)) + 3) * ((((1 / 2 : ℂ) + ((14.135222 : ℝ) : ℂ) * I)) + 4) * ((((1 / 2 : ℂ) + ((14.135222 : ℝ) : ℂ) * I)) + 5) * ((((1 / 2 : ℂ) + ((14.135222 : ℝ) : ℂ) * I)) + 6) / 12096000000000) = B
    generalize hBpdef : (-10 / ((((1 / 2 : ℂ) + ((14.135222 : ℝ) : ℂ) * I)) - 1) ^ 2 + 1 / 120 - (3 * (((1 / 2 : ℂ) + ((14.135222 : ℝ) : ℂ) * I)) ^ 2 + 6 * (((1 / 2 : ℂ) + ((14.135222 : ℝ) : ℂ) * I)) + 2) / 720000 + (5 * (((1 / 2 : ℂ) + ((14.135222 : ℝ) : ℂ) * I)) ^ 4 + 40 * (((1 / 2 : ℂ) + ((14.135222 : ℝ) : ℂ) * I)) ^ 3 + 105 * (((1 / 2 : ℂ) + ((14.135222 : ℝ) : ℂ) * I)) ^ 2 + 100 * (((1 / 2 : ℂ) + ((14.135222 : ℝ) : ℂ) * I)) + 24) / 3024000000 - (7 * (((1 / 2 : ℂ) + ((14.135222 : ℝ) : ℂ) * I)) ^ 6 + 126 * (((1 / 2 : ℂ) + ((14.135222 : ℝ) : ℂ) * I)) ^ 5 + 875 * (((1 / 2 : ℂ) + ((14.135222 : ℝ) : ℂ) * I)) ^ 4 + 2940 * (((1 / 2 : ℂ) + ((14.135222 : ℝ) : ℂ) * I)) ^ 3 + 4872 * (((1 / 2 : ℂ) + ((14.135222 : ℝ) : ℂ) * I)) ^ 2 + 3528 * (((1 / 2 : ℂ) + ((14.135222 : ℝ) : ℂ) * I)) + 720) / 12096000000000) = Bp
    have hB : B.re ∈ Set.Icc (0.48058893 : ℝ) (0.48058894 : ℝ) ∧ B.im ∈ Set.Icc (-0.58483311 : ℝ) (-0.5848331 : ℝ) ∧ Bp.re ∈ Set.Icc (0.05907473 : ℝ) (0.05907474 : ℝ) ∧ Bp.im ∈ Set.Icc (-0.00375986 : ℝ) (-0.00375985 : ℝ) := by
      rw [← hBdef, ← hBpdef]
      refine ⟨?_, ?_, ?_, ?_⟩ <;> norm_num [Complex.div_re, Complex.div_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im, Complex.normSq_apply, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.re_ofNat, Complex.im_ofNat, Complex.one_re, Complex.one_im, Complex.natCast_re, Complex.natCast_im, pow_succ, pow_zero, pow_one, one_mul, mul_one, Set.mem_Icc]
    rw [A_re_trig_z4q8x, A_im_trig_z4q8x, Aderiv_re_trig_z4q8x, Aderiv_im_trig_z4q8x]
    obtain ⟨hc2, hs2⟩ := phase_all_z4q8x 1 0 (((14.135222 : ℚ) : ℝ)) (by norm_num [Rat.cast_ofScientific]); obtain ⟨hc3, hs3⟩ := phase_all_z4q8x 1 1 (((14.135222 : ℚ) : ℝ)) (by norm_num [Rat.cast_ofScientific]); obtain ⟨hc4, hs4⟩ := phase_all_z4q8x 1 2 (((14.135222 : ℚ) : ℝ)) (by norm_num [Rat.cast_ofScientific]); obtain ⟨hc5, hs5⟩ := phase_all_z4q8x 1 3 (((14.135222 : ℚ) : ℝ)) (by norm_num [Rat.cast_ofScientific]); obtain ⟨hc6, hs6⟩ := phase_all_z4q8x 1 4 (((14.135222 : ℚ) : ℝ)) (by norm_num [Rat.cast_ofScientific]); obtain ⟨hc7, hs7⟩ := phase_all_z4q8x 1 5 (((14.135222 : ℚ) : ℝ)) (by norm_num [Rat.cast_ofScientific]); obtain ⟨hc8, hs8⟩ := phase_all_z4q8x 1 6 (((14.135222 : ℚ) : ℝ)) (by norm_num [Rat.cast_ofScientific]); obtain ⟨hc9, hs9⟩ := phase_all_z4q8x 1 7 (((14.135222 : ℚ) : ℝ)) (by norm_num [Rat.cast_ofScientific]); obtain ⟨hc10, hs10⟩ := phase_all_z4q8x 1 8 (((14.135222 : ℚ) : ℝ)) (by norm_num [Rat.cast_ofScientific])
    simp only [Matrix.cons_val, Fin.reduceFinMk, Fin.reduceCastSucc, Fin.castSucc_mk, Fin.isValue, Fin.val_mk, Fin.val_ofNat, Fin.val_natCast, Fin.val_zero, Fin.val_one, Nat.cast_ofNat, Nat.reduceAdd, Nat.reduceMod, Matrix.cons_val_zero, Matrix.cons_val_zero', Matrix.cons_val_succ, Matrix.cons_val_succ', Rat.cast_ofScientific] at hc2 hs2 hc3 hs3 hc4 hs4 hc5 hs5 hc6 hs6 hc7 hs7 hc8 hs8 hc9 hs9 hc10 hs10
    constructor <;> dyadic_interval +kernel [prec := 40]
  · simp only [Matrix.cons_val, Fin.reduceFinMk, Fin.reduceCastSucc, Fin.castSucc_mk, Fin.isValue, Fin.val_mk, Fin.val_ofNat, Fin.val_natCast, Fin.val_zero, Fin.val_one, Nat.cast_ofNat, Nat.reduceAdd, Nat.reduceMod, Matrix.cons_val_zero, Matrix.cons_val_zero', Matrix.cons_val_succ, Matrix.cons_val_succ', Rat.cast_ofScientific]
    generalize hBdef : (10 / ((((1 / 2 : ℂ) + ((14.135663 : ℝ) : ℂ) * I)) - 1) + 1 / 2 + (((1 / 2 : ℂ) + ((14.135663 : ℝ) : ℂ) * I)) / 120 - (((1 / 2 : ℂ) + ((14.135663 : ℝ) : ℂ) * I)) * ((((1 / 2 : ℂ) + ((14.135663 : ℝ) : ℂ) * I)) + 1) * ((((1 / 2 : ℂ) + ((14.135663 : ℝ) : ℂ) * I)) + 2) / 720000 + (((1 / 2 : ℂ) + ((14.135663 : ℝ) : ℂ) * I)) * ((((1 / 2 : ℂ) + ((14.135663 : ℝ) : ℂ) * I)) + 1) * ((((1 / 2 : ℂ) + ((14.135663 : ℝ) : ℂ) * I)) + 2) * ((((1 / 2 : ℂ) + ((14.135663 : ℝ) : ℂ) * I)) + 3) * ((((1 / 2 : ℂ) + ((14.135663 : ℝ) : ℂ) * I)) + 4) / 3024000000 - (((1 / 2 : ℂ) + ((14.135663 : ℝ) : ℂ) * I)) * ((((1 / 2 : ℂ) + ((14.135663 : ℝ) : ℂ) * I)) + 1) * ((((1 / 2 : ℂ) + ((14.135663 : ℝ) : ℂ) * I)) + 2) * ((((1 / 2 : ℂ) + ((14.135663 : ℝ) : ℂ) * I)) + 3) * ((((1 / 2 : ℂ) + ((14.135663 : ℝ) : ℂ) * I)) + 4) * ((((1 / 2 : ℂ) + ((14.135663 : ℝ) : ℂ) * I)) + 5) * ((((1 / 2 : ℂ) + ((14.135663 : ℝ) : ℂ) * I)) + 6) / 12096000000000) = B
    generalize hBpdef : (-10 / ((((1 / 2 : ℂ) + ((14.135663 : ℝ) : ℂ) * I)) - 1) ^ 2 + 1 / 120 - (3 * (((1 / 2 : ℂ) + ((14.135663 : ℝ) : ℂ) * I)) ^ 2 + 6 * (((1 / 2 : ℂ) + ((14.135663 : ℝ) : ℂ) * I)) + 2) / 720000 + (5 * (((1 / 2 : ℂ) + ((14.135663 : ℝ) : ℂ) * I)) ^ 4 + 40 * (((1 / 2 : ℂ) + ((14.135663 : ℝ) : ℂ) * I)) ^ 3 + 105 * (((1 / 2 : ℂ) + ((14.135663 : ℝ) : ℂ) * I)) ^ 2 + 100 * (((1 / 2 : ℂ) + ((14.135663 : ℝ) : ℂ) * I)) + 24) / 3024000000 - (7 * (((1 / 2 : ℂ) + ((14.135663 : ℝ) : ℂ) * I)) ^ 6 + 126 * (((1 / 2 : ℂ) + ((14.135663 : ℝ) : ℂ) * I)) ^ 5 + 875 * (((1 / 2 : ℂ) + ((14.135663 : ℝ) : ℂ) * I)) ^ 4 + 2940 * (((1 / 2 : ℂ) + ((14.135663 : ℝ) : ℂ) * I)) ^ 3 + 4872 * (((1 / 2 : ℂ) + ((14.135663 : ℝ) : ℂ) * I)) ^ 2 + 3528 * (((1 / 2 : ℂ) + ((14.135663 : ℝ) : ℂ) * I)) + 720) / 12096000000000) = Bp
    have hB : B.re ∈ Set.Icc (0.48059059 : ℝ) (0.4805906 : ℝ) ∧ B.im ∈ Set.Icc (-0.58480706 : ℝ) (-0.58480705 : ℝ) ∧ Bp.re ∈ Set.Icc (0.05907169 : ℝ) (0.0590717 : ℝ) ∧ Bp.im ∈ Set.Icc (-0.00375954 : ℝ) (-0.00375953 : ℝ) := by
      rw [← hBdef, ← hBpdef]
      refine ⟨?_, ?_, ?_, ?_⟩ <;> norm_num [Complex.div_re, Complex.div_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im, Complex.normSq_apply, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.re_ofNat, Complex.im_ofNat, Complex.one_re, Complex.one_im, Complex.natCast_re, Complex.natCast_im, pow_succ, pow_zero, pow_one, one_mul, mul_one, Set.mem_Icc]
    rw [A_re_trig_z4q8x, A_im_trig_z4q8x, Aderiv_re_trig_z4q8x, Aderiv_im_trig_z4q8x]
    obtain ⟨hc2, hs2⟩ := phase_all_z4q8x 2 0 (((14.135663 : ℚ) : ℝ)) (by norm_num [Rat.cast_ofScientific]); obtain ⟨hc3, hs3⟩ := phase_all_z4q8x 2 1 (((14.135663 : ℚ) : ℝ)) (by norm_num [Rat.cast_ofScientific]); obtain ⟨hc4, hs4⟩ := phase_all_z4q8x 2 2 (((14.135663 : ℚ) : ℝ)) (by norm_num [Rat.cast_ofScientific]); obtain ⟨hc5, hs5⟩ := phase_all_z4q8x 2 3 (((14.135663 : ℚ) : ℝ)) (by norm_num [Rat.cast_ofScientific]); obtain ⟨hc6, hs6⟩ := phase_all_z4q8x 2 4 (((14.135663 : ℚ) : ℝ)) (by norm_num [Rat.cast_ofScientific]); obtain ⟨hc7, hs7⟩ := phase_all_z4q8x 2 5 (((14.135663 : ℚ) : ℝ)) (by norm_num [Rat.cast_ofScientific]); obtain ⟨hc8, hs8⟩ := phase_all_z4q8x 2 6 (((14.135663 : ℚ) : ℝ)) (by norm_num [Rat.cast_ofScientific]); obtain ⟨hc9, hs9⟩ := phase_all_z4q8x 2 7 (((14.135663 : ℚ) : ℝ)) (by norm_num [Rat.cast_ofScientific]); obtain ⟨hc10, hs10⟩ := phase_all_z4q8x 2 8 (((14.135663 : ℚ) : ℝ)) (by norm_num [Rat.cast_ofScientific])
    simp only [Matrix.cons_val, Fin.reduceFinMk, Fin.reduceCastSucc, Fin.castSucc_mk, Fin.isValue, Fin.val_mk, Fin.val_ofNat, Fin.val_natCast, Fin.val_zero, Fin.val_one, Nat.cast_ofNat, Nat.reduceAdd, Nat.reduceMod, Matrix.cons_val_zero, Matrix.cons_val_zero', Matrix.cons_val_succ, Matrix.cons_val_succ', Rat.cast_ofScientific] at hc2 hs2 hc3 hs3 hc4 hs4 hc5 hs5 hc6 hs6 hc7 hs7 hc8 hs8 hc9 hs9 hc10 hs10
    constructor <;> dyadic_interval +kernel [prec := 40]
  · simp only [Matrix.cons_val, Fin.reduceFinMk, Fin.reduceCastSucc, Fin.castSucc_mk, Fin.isValue, Fin.val_mk, Fin.val_ofNat, Fin.val_natCast, Fin.val_zero, Fin.val_one, Nat.cast_ofNat, Nat.reduceAdd, Nat.reduceMod, Matrix.cons_val_zero, Matrix.cons_val_zero', Matrix.cons_val_succ, Matrix.cons_val_succ', Rat.cast_ofScientific]
    generalize hBdef : (10 / ((((1 / 2 : ℂ) + ((14.136535 : ℝ) : ℂ) * I)) - 1) + 1 / 2 + (((1 / 2 : ℂ) + ((14.136535 : ℝ) : ℂ) * I)) / 120 - (((1 / 2 : ℂ) + ((14.136535 : ℝ) : ℂ) * I)) * ((((1 / 2 : ℂ) + ((14.136535 : ℝ) : ℂ) * I)) + 1) * ((((1 / 2 : ℂ) + ((14.136535 : ℝ) : ℂ) * I)) + 2) / 720000 + (((1 / 2 : ℂ) + ((14.136535 : ℝ) : ℂ) * I)) * ((((1 / 2 : ℂ) + ((14.136535 : ℝ) : ℂ) * I)) + 1) * ((((1 / 2 : ℂ) + ((14.136535 : ℝ) : ℂ) * I)) + 2) * ((((1 / 2 : ℂ) + ((14.136535 : ℝ) : ℂ) * I)) + 3) * ((((1 / 2 : ℂ) + ((14.136535 : ℝ) : ℂ) * I)) + 4) / 3024000000 - (((1 / 2 : ℂ) + ((14.136535 : ℝ) : ℂ) * I)) * ((((1 / 2 : ℂ) + ((14.136535 : ℝ) : ℂ) * I)) + 1) * ((((1 / 2 : ℂ) + ((14.136535 : ℝ) : ℂ) * I)) + 2) * ((((1 / 2 : ℂ) + ((14.136535 : ℝ) : ℂ) * I)) + 3) * ((((1 / 2 : ℂ) + ((14.136535 : ℝ) : ℂ) * I)) + 4) * ((((1 / 2 : ℂ) + ((14.136535 : ℝ) : ℂ) * I)) + 5) * ((((1 / 2 : ℂ) + ((14.136535 : ℝ) : ℂ) * I)) + 6) / 12096000000000) = B
    generalize hBpdef : (-10 / ((((1 / 2 : ℂ) + ((14.136535 : ℝ) : ℂ) * I)) - 1) ^ 2 + 1 / 120 - (3 * (((1 / 2 : ℂ) + ((14.136535 : ℝ) : ℂ) * I)) ^ 2 + 6 * (((1 / 2 : ℂ) + ((14.136535 : ℝ) : ℂ) * I)) + 2) / 720000 + (5 * (((1 / 2 : ℂ) + ((14.136535 : ℝ) : ℂ) * I)) ^ 4 + 40 * (((1 / 2 : ℂ) + ((14.136535 : ℝ) : ℂ) * I)) ^ 3 + 105 * (((1 / 2 : ℂ) + ((14.136535 : ℝ) : ℂ) * I)) ^ 2 + 100 * (((1 / 2 : ℂ) + ((14.136535 : ℝ) : ℂ) * I)) + 24) / 3024000000 - (7 * (((1 / 2 : ℂ) + ((14.136535 : ℝ) : ℂ) * I)) ^ 6 + 126 * (((1 / 2 : ℂ) + ((14.136535 : ℝ) : ℂ) * I)) ^ 5 + 875 * (((1 / 2 : ℂ) + ((14.136535 : ℝ) : ℂ) * I)) ^ 4 + 2940 * (((1 / 2 : ℂ) + ((14.136535 : ℝ) : ℂ) * I)) ^ 3 + 4872 * (((1 / 2 : ℂ) + ((14.136535 : ℝ) : ℂ) * I)) ^ 2 + 3528 * (((1 / 2 : ℂ) + ((14.136535 : ℝ) : ℂ) * I)) + 720) / 12096000000000) = Bp
    have hB : B.re ∈ Set.Icc (0.48059387 : ℝ) (0.48059388 : ℝ) ∧ B.im ∈ Set.Icc (-0.58475555 : ℝ) (-0.58475554 : ℝ) ∧ Bp.re ∈ Set.Icc (0.05906568 : ℝ) (0.05906569 : ℝ) ∧ Bp.im ∈ Set.Icc (-0.00375891 : ℝ) (-0.0037589 : ℝ) := by
      rw [← hBdef, ← hBpdef]
      refine ⟨?_, ?_, ?_, ?_⟩ <;> norm_num [Complex.div_re, Complex.div_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im, Complex.normSq_apply, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.re_ofNat, Complex.im_ofNat, Complex.one_re, Complex.one_im, Complex.natCast_re, Complex.natCast_im, pow_succ, pow_zero, pow_one, one_mul, mul_one, Set.mem_Icc]
    rw [A_re_trig_z4q8x, A_im_trig_z4q8x, Aderiv_re_trig_z4q8x, Aderiv_im_trig_z4q8x]
    obtain ⟨hc2, hs2⟩ := phase_all_z4q8x 3 0 (((14.136535 : ℚ) : ℝ)) (by norm_num [Rat.cast_ofScientific]); obtain ⟨hc3, hs3⟩ := phase_all_z4q8x 3 1 (((14.136535 : ℚ) : ℝ)) (by norm_num [Rat.cast_ofScientific]); obtain ⟨hc4, hs4⟩ := phase_all_z4q8x 3 2 (((14.136535 : ℚ) : ℝ)) (by norm_num [Rat.cast_ofScientific]); obtain ⟨hc5, hs5⟩ := phase_all_z4q8x 3 3 (((14.136535 : ℚ) : ℝ)) (by norm_num [Rat.cast_ofScientific]); obtain ⟨hc6, hs6⟩ := phase_all_z4q8x 3 4 (((14.136535 : ℚ) : ℝ)) (by norm_num [Rat.cast_ofScientific]); obtain ⟨hc7, hs7⟩ := phase_all_z4q8x 3 5 (((14.136535 : ℚ) : ℝ)) (by norm_num [Rat.cast_ofScientific]); obtain ⟨hc8, hs8⟩ := phase_all_z4q8x 3 6 (((14.136535 : ℚ) : ℝ)) (by norm_num [Rat.cast_ofScientific]); obtain ⟨hc9, hs9⟩ := phase_all_z4q8x 3 7 (((14.136535 : ℚ) : ℝ)) (by norm_num [Rat.cast_ofScientific]); obtain ⟨hc10, hs10⟩ := phase_all_z4q8x 3 8 (((14.136535 : ℚ) : ℝ)) (by norm_num [Rat.cast_ofScientific])
    simp only [Matrix.cons_val, Fin.reduceFinMk, Fin.reduceCastSucc, Fin.castSucc_mk, Fin.isValue, Fin.val_mk, Fin.val_ofNat, Fin.val_natCast, Fin.val_zero, Fin.val_one, Nat.cast_ofNat, Nat.reduceAdd, Nat.reduceMod, Matrix.cons_val_zero, Matrix.cons_val_zero', Matrix.cons_val_succ, Matrix.cons_val_succ', Rat.cast_ofScientific] at hc2 hs2 hc3 hs3 hc4 hs4 hc5 hs5 hc6 hs6 hc7 hs7 hc8 hs8 hc9 hs9 hc10 hs10
    constructor <;> dyadic_interval +kernel [prec := 40]
  · simp only [Matrix.cons_val, Fin.reduceFinMk, Fin.reduceCastSucc, Fin.castSucc_mk, Fin.isValue, Fin.val_mk, Fin.val_ofNat, Fin.val_natCast, Fin.val_zero, Fin.val_one, Nat.cast_ofNat, Nat.reduceAdd, Nat.reduceMod, Matrix.cons_val_zero, Matrix.cons_val_zero', Matrix.cons_val_succ, Matrix.cons_val_succ', Rat.cast_ofScientific]
    generalize hBdef : (10 / ((((1 / 2 : ℂ) + ((14.138238 : ℝ) : ℂ) * I)) - 1) + 1 / 2 + (((1 / 2 : ℂ) + ((14.138238 : ℝ) : ℂ) * I)) / 120 - (((1 / 2 : ℂ) + ((14.138238 : ℝ) : ℂ) * I)) * ((((1 / 2 : ℂ) + ((14.138238 : ℝ) : ℂ) * I)) + 1) * ((((1 / 2 : ℂ) + ((14.138238 : ℝ) : ℂ) * I)) + 2) / 720000 + (((1 / 2 : ℂ) + ((14.138238 : ℝ) : ℂ) * I)) * ((((1 / 2 : ℂ) + ((14.138238 : ℝ) : ℂ) * I)) + 1) * ((((1 / 2 : ℂ) + ((14.138238 : ℝ) : ℂ) * I)) + 2) * ((((1 / 2 : ℂ) + ((14.138238 : ℝ) : ℂ) * I)) + 3) * ((((1 / 2 : ℂ) + ((14.138238 : ℝ) : ℂ) * I)) + 4) / 3024000000 - (((1 / 2 : ℂ) + ((14.138238 : ℝ) : ℂ) * I)) * ((((1 / 2 : ℂ) + ((14.138238 : ℝ) : ℂ) * I)) + 1) * ((((1 / 2 : ℂ) + ((14.138238 : ℝ) : ℂ) * I)) + 2) * ((((1 / 2 : ℂ) + ((14.138238 : ℝ) : ℂ) * I)) + 3) * ((((1 / 2 : ℂ) + ((14.138238 : ℝ) : ℂ) * I)) + 4) * ((((1 / 2 : ℂ) + ((14.138238 : ℝ) : ℂ) * I)) + 5) * ((((1 / 2 : ℂ) + ((14.138238 : ℝ) : ℂ) * I)) + 6) / 12096000000000) = B
    generalize hBpdef : (-10 / ((((1 / 2 : ℂ) + ((14.138238 : ℝ) : ℂ) * I)) - 1) ^ 2 + 1 / 120 - (3 * (((1 / 2 : ℂ) + ((14.138238 : ℝ) : ℂ) * I)) ^ 2 + 6 * (((1 / 2 : ℂ) + ((14.138238 : ℝ) : ℂ) * I)) + 2) / 720000 + (5 * (((1 / 2 : ℂ) + ((14.138238 : ℝ) : ℂ) * I)) ^ 4 + 40 * (((1 / 2 : ℂ) + ((14.138238 : ℝ) : ℂ) * I)) ^ 3 + 105 * (((1 / 2 : ℂ) + ((14.138238 : ℝ) : ℂ) * I)) ^ 2 + 100 * (((1 / 2 : ℂ) + ((14.138238 : ℝ) : ℂ) * I)) + 24) / 3024000000 - (7 * (((1 / 2 : ℂ) + ((14.138238 : ℝ) : ℂ) * I)) ^ 6 + 126 * (((1 / 2 : ℂ) + ((14.138238 : ℝ) : ℂ) * I)) ^ 5 + 875 * (((1 / 2 : ℂ) + ((14.138238 : ℝ) : ℂ) * I)) ^ 4 + 2940 * (((1 / 2 : ℂ) + ((14.138238 : ℝ) : ℂ) * I)) ^ 3 + 4872 * (((1 / 2 : ℂ) + ((14.138238 : ℝ) : ℂ) * I)) ^ 2 + 3528 * (((1 / 2 : ℂ) + ((14.138238 : ℝ) : ℂ) * I)) + 720) / 12096000000000) = Bp
    have hB : B.re ∈ Set.Icc (0.48060027 : ℝ) (0.48060028 : ℝ) ∧ B.im ∈ Set.Icc (-0.58465497 : ℝ) (-0.58465496 : ℝ) ∧ Bp.re ∈ Set.Icc (0.05905395 : ℝ) (0.05905396 : ℝ) ∧ Bp.im ∈ Set.Icc (-0.00375768 : ℝ) (-0.00375767 : ℝ) := by
      rw [← hBdef, ← hBpdef]
      refine ⟨?_, ?_, ?_, ?_⟩ <;> norm_num [Complex.div_re, Complex.div_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im, Complex.normSq_apply, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.re_ofNat, Complex.im_ofNat, Complex.one_re, Complex.one_im, Complex.natCast_re, Complex.natCast_im, pow_succ, pow_zero, pow_one, one_mul, mul_one, Set.mem_Icc]
    rw [A_re_trig_z4q8x, A_im_trig_z4q8x, Aderiv_re_trig_z4q8x, Aderiv_im_trig_z4q8x]
    obtain ⟨hc2, hs2⟩ := phase_all_z4q8x 4 0 (((14.138238 : ℚ) : ℝ)) (by norm_num [Rat.cast_ofScientific]); obtain ⟨hc3, hs3⟩ := phase_all_z4q8x 4 1 (((14.138238 : ℚ) : ℝ)) (by norm_num [Rat.cast_ofScientific]); obtain ⟨hc4, hs4⟩ := phase_all_z4q8x 4 2 (((14.138238 : ℚ) : ℝ)) (by norm_num [Rat.cast_ofScientific]); obtain ⟨hc5, hs5⟩ := phase_all_z4q8x 4 3 (((14.138238 : ℚ) : ℝ)) (by norm_num [Rat.cast_ofScientific]); obtain ⟨hc6, hs6⟩ := phase_all_z4q8x 4 4 (((14.138238 : ℚ) : ℝ)) (by norm_num [Rat.cast_ofScientific]); obtain ⟨hc7, hs7⟩ := phase_all_z4q8x 4 5 (((14.138238 : ℚ) : ℝ)) (by norm_num [Rat.cast_ofScientific]); obtain ⟨hc8, hs8⟩ := phase_all_z4q8x 4 6 (((14.138238 : ℚ) : ℝ)) (by norm_num [Rat.cast_ofScientific]); obtain ⟨hc9, hs9⟩ := phase_all_z4q8x 4 7 (((14.138238 : ℚ) : ℝ)) (by norm_num [Rat.cast_ofScientific]); obtain ⟨hc10, hs10⟩ := phase_all_z4q8x 4 8 (((14.138238 : ℚ) : ℝ)) (by norm_num [Rat.cast_ofScientific])
    simp only [Matrix.cons_val, Fin.reduceFinMk, Fin.reduceCastSucc, Fin.castSucc_mk, Fin.isValue, Fin.val_mk, Fin.val_ofNat, Fin.val_natCast, Fin.val_zero, Fin.val_one, Nat.cast_ofNat, Nat.reduceAdd, Nat.reduceMod, Matrix.cons_val_zero, Matrix.cons_val_zero', Matrix.cons_val_succ, Matrix.cons_val_succ', Rat.cast_ofScientific] at hc2 hs2 hc3 hs3 hc4 hs4 hc5 hs5 hc6 hs6 hc7 hs7 hc8 hs8 hc9 hs9 hc10 hs10
    constructor <;> dyadic_interval +kernel [prec := 40]
  · simp only [Matrix.cons_val, Fin.reduceFinMk, Fin.reduceCastSucc, Fin.castSucc_mk, Fin.isValue, Fin.val_mk, Fin.val_ofNat, Fin.val_natCast, Fin.val_zero, Fin.val_one, Nat.cast_ofNat, Nat.reduceAdd, Nat.reduceMod, Matrix.cons_val_zero, Matrix.cons_val_zero', Matrix.cons_val_succ, Matrix.cons_val_succ', Rat.cast_ofScientific]
    generalize hBdef : (10 / ((((1 / 2 : ℂ) + ((14.141497 : ℝ) : ℂ) * I)) - 1) + 1 / 2 + (((1 / 2 : ℂ) + ((14.141497 : ℝ) : ℂ) * I)) / 120 - (((1 / 2 : ℂ) + ((14.141497 : ℝ) : ℂ) * I)) * ((((1 / 2 : ℂ) + ((14.141497 : ℝ) : ℂ) * I)) + 1) * ((((1 / 2 : ℂ) + ((14.141497 : ℝ) : ℂ) * I)) + 2) / 720000 + (((1 / 2 : ℂ) + ((14.141497 : ℝ) : ℂ) * I)) * ((((1 / 2 : ℂ) + ((14.141497 : ℝ) : ℂ) * I)) + 1) * ((((1 / 2 : ℂ) + ((14.141497 : ℝ) : ℂ) * I)) + 2) * ((((1 / 2 : ℂ) + ((14.141497 : ℝ) : ℂ) * I)) + 3) * ((((1 / 2 : ℂ) + ((14.141497 : ℝ) : ℂ) * I)) + 4) / 3024000000 - (((1 / 2 : ℂ) + ((14.141497 : ℝ) : ℂ) * I)) * ((((1 / 2 : ℂ) + ((14.141497 : ℝ) : ℂ) * I)) + 1) * ((((1 / 2 : ℂ) + ((14.141497 : ℝ) : ℂ) * I)) + 2) * ((((1 / 2 : ℂ) + ((14.141497 : ℝ) : ℂ) * I)) + 3) * ((((1 / 2 : ℂ) + ((14.141497 : ℝ) : ℂ) * I)) + 4) * ((((1 / 2 : ℂ) + ((14.141497 : ℝ) : ℂ) * I)) + 5) * ((((1 / 2 : ℂ) + ((14.141497 : ℝ) : ℂ) * I)) + 6) / 12096000000000) = B
    generalize hBpdef : (-10 / ((((1 / 2 : ℂ) + ((14.141497 : ℝ) : ℂ) * I)) - 1) ^ 2 + 1 / 120 - (3 * (((1 / 2 : ℂ) + ((14.141497 : ℝ) : ℂ) * I)) ^ 2 + 6 * (((1 / 2 : ℂ) + ((14.141497 : ℝ) : ℂ) * I)) + 2) / 720000 + (5 * (((1 / 2 : ℂ) + ((14.141497 : ℝ) : ℂ) * I)) ^ 4 + 40 * (((1 / 2 : ℂ) + ((14.141497 : ℝ) : ℂ) * I)) ^ 3 + 105 * (((1 / 2 : ℂ) + ((14.141497 : ℝ) : ℂ) * I)) ^ 2 + 100 * (((1 / 2 : ℂ) + ((14.141497 : ℝ) : ℂ) * I)) + 24) / 3024000000 - (7 * (((1 / 2 : ℂ) + ((14.141497 : ℝ) : ℂ) * I)) ^ 6 + 126 * (((1 / 2 : ℂ) + ((14.141497 : ℝ) : ℂ) * I)) ^ 5 + 875 * (((1 / 2 : ℂ) + ((14.141497 : ℝ) : ℂ) * I)) ^ 4 + 2940 * (((1 / 2 : ℂ) + ((14.141497 : ℝ) : ℂ) * I)) ^ 3 + 4872 * (((1 / 2 : ℂ) + ((14.141497 : ℝ) : ℂ) * I)) ^ 2 + 3528 * (((1 / 2 : ℂ) + ((14.141497 : ℝ) : ℂ) * I)) + 720) / 12096000000000) = Bp
    have hB : B.re ∈ Set.Icc (0.48061251 : ℝ) (0.48061252 : ℝ) ∧ B.im ∈ Set.Icc (-0.58446255 : ℝ) (-0.58446254 : ℝ) ∧ Bp.re ∈ Set.Icc (0.05903151 : ℝ) (0.05903152 : ℝ) ∧ Bp.im ∈ Set.Icc (-0.00375532 : ℝ) (-0.00375531 : ℝ) := by
      rw [← hBdef, ← hBpdef]
      refine ⟨?_, ?_, ?_, ?_⟩ <;> norm_num [Complex.div_re, Complex.div_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im, Complex.normSq_apply, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.re_ofNat, Complex.im_ofNat, Complex.one_re, Complex.one_im, Complex.natCast_re, Complex.natCast_im, pow_succ, pow_zero, pow_one, one_mul, mul_one, Set.mem_Icc]
    rw [A_re_trig_z4q8x, A_im_trig_z4q8x, Aderiv_re_trig_z4q8x, Aderiv_im_trig_z4q8x]
    obtain ⟨hc2, hs2⟩ := phase_all_z4q8x 5 0 (((14.141497 : ℚ) : ℝ)) (by norm_num [Rat.cast_ofScientific]); obtain ⟨hc3, hs3⟩ := phase_all_z4q8x 5 1 (((14.141497 : ℚ) : ℝ)) (by norm_num [Rat.cast_ofScientific]); obtain ⟨hc4, hs4⟩ := phase_all_z4q8x 5 2 (((14.141497 : ℚ) : ℝ)) (by norm_num [Rat.cast_ofScientific]); obtain ⟨hc5, hs5⟩ := phase_all_z4q8x 5 3 (((14.141497 : ℚ) : ℝ)) (by norm_num [Rat.cast_ofScientific]); obtain ⟨hc6, hs6⟩ := phase_all_z4q8x 5 4 (((14.141497 : ℚ) : ℝ)) (by norm_num [Rat.cast_ofScientific]); obtain ⟨hc7, hs7⟩ := phase_all_z4q8x 5 5 (((14.141497 : ℚ) : ℝ)) (by norm_num [Rat.cast_ofScientific]); obtain ⟨hc8, hs8⟩ := phase_all_z4q8x 5 6 (((14.141497 : ℚ) : ℝ)) (by norm_num [Rat.cast_ofScientific]); obtain ⟨hc9, hs9⟩ := phase_all_z4q8x 5 7 (((14.141497 : ℚ) : ℝ)) (by norm_num [Rat.cast_ofScientific]); obtain ⟨hc10, hs10⟩ := phase_all_z4q8x 5 8 (((14.141497 : ℚ) : ℝ)) (by norm_num [Rat.cast_ofScientific])
    simp only [Matrix.cons_val, Fin.reduceFinMk, Fin.reduceCastSucc, Fin.castSucc_mk, Fin.isValue, Fin.val_mk, Fin.val_ofNat, Fin.val_natCast, Fin.val_zero, Fin.val_one, Nat.cast_ofNat, Nat.reduceAdd, Nat.reduceMod, Matrix.cons_val_zero, Matrix.cons_val_zero', Matrix.cons_val_succ, Matrix.cons_val_succ', Rat.cast_ofScientific] at hc2 hs2 hc3 hs3 hc4 hs4 hc5 hs5 hc6 hs6 hc7 hs7 hc8 hs8 hc9 hs9 hc10 hs10
    constructor <;> dyadic_interval +kernel [prec := 40]
  · simp only [Matrix.cons_val, Fin.reduceFinMk, Fin.reduceCastSucc, Fin.castSucc_mk, Fin.isValue, Fin.val_mk, Fin.val_ofNat, Fin.val_natCast, Fin.val_zero, Fin.val_one, Nat.cast_ofNat, Nat.reduceAdd, Nat.reduceMod, Matrix.cons_val_zero, Matrix.cons_val_zero', Matrix.cons_val_succ, Matrix.cons_val_succ', Rat.cast_ofScientific]
    generalize hBdef : (10 / ((((1 / 2 : ℂ) + ((14.147526 : ℝ) : ℂ) * I)) - 1) + 1 / 2 + (((1 / 2 : ℂ) + ((14.147526 : ℝ) : ℂ) * I)) / 120 - (((1 / 2 : ℂ) + ((14.147526 : ℝ) : ℂ) * I)) * ((((1 / 2 : ℂ) + ((14.147526 : ℝ) : ℂ) * I)) + 1) * ((((1 / 2 : ℂ) + ((14.147526 : ℝ) : ℂ) * I)) + 2) / 720000 + (((1 / 2 : ℂ) + ((14.147526 : ℝ) : ℂ) * I)) * ((((1 / 2 : ℂ) + ((14.147526 : ℝ) : ℂ) * I)) + 1) * ((((1 / 2 : ℂ) + ((14.147526 : ℝ) : ℂ) * I)) + 2) * ((((1 / 2 : ℂ) + ((14.147526 : ℝ) : ℂ) * I)) + 3) * ((((1 / 2 : ℂ) + ((14.147526 : ℝ) : ℂ) * I)) + 4) / 3024000000 - (((1 / 2 : ℂ) + ((14.147526 : ℝ) : ℂ) * I)) * ((((1 / 2 : ℂ) + ((14.147526 : ℝ) : ℂ) * I)) + 1) * ((((1 / 2 : ℂ) + ((14.147526 : ℝ) : ℂ) * I)) + 2) * ((((1 / 2 : ℂ) + ((14.147526 : ℝ) : ℂ) * I)) + 3) * ((((1 / 2 : ℂ) + ((14.147526 : ℝ) : ℂ) * I)) + 4) * ((((1 / 2 : ℂ) + ((14.147526 : ℝ) : ℂ) * I)) + 5) * ((((1 / 2 : ℂ) + ((14.147526 : ℝ) : ℂ) * I)) + 6) / 12096000000000) = B
    generalize hBpdef : (-10 / ((((1 / 2 : ℂ) + ((14.147526 : ℝ) : ℂ) * I)) - 1) ^ 2 + 1 / 120 - (3 * (((1 / 2 : ℂ) + ((14.147526 : ℝ) : ℂ) * I)) ^ 2 + 6 * (((1 / 2 : ℂ) + ((14.147526 : ℝ) : ℂ) * I)) + 2) / 720000 + (5 * (((1 / 2 : ℂ) + ((14.147526 : ℝ) : ℂ) * I)) ^ 4 + 40 * (((1 / 2 : ℂ) + ((14.147526 : ℝ) : ℂ) * I)) ^ 3 + 105 * (((1 / 2 : ℂ) + ((14.147526 : ℝ) : ℂ) * I)) ^ 2 + 100 * (((1 / 2 : ℂ) + ((14.147526 : ℝ) : ℂ) * I)) + 24) / 3024000000 - (7 * (((1 / 2 : ℂ) + ((14.147526 : ℝ) : ℂ) * I)) ^ 6 + 126 * (((1 / 2 : ℂ) + ((14.147526 : ℝ) : ℂ) * I)) ^ 5 + 875 * (((1 / 2 : ℂ) + ((14.147526 : ℝ) : ℂ) * I)) ^ 4 + 2940 * (((1 / 2 : ℂ) + ((14.147526 : ℝ) : ℂ) * I)) ^ 3 + 4872 * (((1 / 2 : ℂ) + ((14.147526 : ℝ) : ℂ) * I)) ^ 2 + 3528 * (((1 / 2 : ℂ) + ((14.147526 : ℝ) : ℂ) * I)) + 720) / 12096000000000) = Bp
    have hB : B.re ∈ Set.Icc (0.48063514 : ℝ) (0.48063515 : ℝ) ∧ B.im ∈ Set.Icc (-0.58410678 : ℝ) (-0.58410677 : ℝ) ∧ Bp.re ∈ Set.Icc (0.05899004 : ℝ) (0.05899005 : ℝ) ∧ Bp.im ∈ Set.Icc (-0.00375097 : ℝ) (-0.00375096 : ℝ) := by
      rw [← hBdef, ← hBpdef]
      refine ⟨?_, ?_, ?_, ?_⟩ <;> norm_num [Complex.div_re, Complex.div_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im, Complex.normSq_apply, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.re_ofNat, Complex.im_ofNat, Complex.one_re, Complex.one_im, Complex.natCast_re, Complex.natCast_im, pow_succ, pow_zero, pow_one, one_mul, mul_one, Set.mem_Icc]
    rw [A_re_trig_z4q8x, A_im_trig_z4q8x, Aderiv_re_trig_z4q8x, Aderiv_im_trig_z4q8x]
    obtain ⟨hc2, hs2⟩ := phase_all_z4q8x 6 0 (((14.147526 : ℚ) : ℝ)) (by norm_num [Rat.cast_ofScientific]); obtain ⟨hc3, hs3⟩ := phase_all_z4q8x 6 1 (((14.147526 : ℚ) : ℝ)) (by norm_num [Rat.cast_ofScientific]); obtain ⟨hc4, hs4⟩ := phase_all_z4q8x 6 2 (((14.147526 : ℚ) : ℝ)) (by norm_num [Rat.cast_ofScientific]); obtain ⟨hc5, hs5⟩ := phase_all_z4q8x 6 3 (((14.147526 : ℚ) : ℝ)) (by norm_num [Rat.cast_ofScientific]); obtain ⟨hc6, hs6⟩ := phase_all_z4q8x 6 4 (((14.147526 : ℚ) : ℝ)) (by norm_num [Rat.cast_ofScientific]); obtain ⟨hc7, hs7⟩ := phase_all_z4q8x 6 5 (((14.147526 : ℚ) : ℝ)) (by norm_num [Rat.cast_ofScientific]); obtain ⟨hc8, hs8⟩ := phase_all_z4q8x 6 6 (((14.147526 : ℚ) : ℝ)) (by norm_num [Rat.cast_ofScientific]); obtain ⟨hc9, hs9⟩ := phase_all_z4q8x 6 7 (((14.147526 : ℚ) : ℝ)) (by norm_num [Rat.cast_ofScientific]); obtain ⟨hc10, hs10⟩ := phase_all_z4q8x 6 8 (((14.147526 : ℚ) : ℝ)) (by norm_num [Rat.cast_ofScientific])
    simp only [Matrix.cons_val, Fin.reduceFinMk, Fin.reduceCastSucc, Fin.castSucc_mk, Fin.isValue, Fin.val_mk, Fin.val_ofNat, Fin.val_natCast, Fin.val_zero, Fin.val_one, Nat.cast_ofNat, Nat.reduceAdd, Nat.reduceMod, Matrix.cons_val_zero, Matrix.cons_val_zero', Matrix.cons_val_succ, Matrix.cons_val_succ', Rat.cast_ofScientific] at hc2 hs2 hc3 hs3 hc4 hs4 hc5 hs5 hc6 hs6 hc7 hs7 hc8 hs8 hc9 hs9 hc10 hs10
    constructor <;> dyadic_interval +kernel [prec := 40]
  · simp only [Matrix.cons_val, Fin.reduceFinMk, Fin.reduceCastSucc, Fin.castSucc_mk, Fin.isValue, Fin.val_mk, Fin.val_ofNat, Fin.val_natCast, Fin.val_zero, Fin.val_one, Nat.cast_ofNat, Nat.reduceAdd, Nat.reduceMod, Matrix.cons_val_zero, Matrix.cons_val_zero', Matrix.cons_val_succ, Matrix.cons_val_succ', Rat.cast_ofScientific]
    generalize hBdef : (10 / ((((1 / 2 : ℂ) + ((14.158136 : ℝ) : ℂ) * I)) - 1) + 1 / 2 + (((1 / 2 : ℂ) + ((14.158136 : ℝ) : ℂ) * I)) / 120 - (((1 / 2 : ℂ) + ((14.158136 : ℝ) : ℂ) * I)) * ((((1 / 2 : ℂ) + ((14.158136 : ℝ) : ℂ) * I)) + 1) * ((((1 / 2 : ℂ) + ((14.158136 : ℝ) : ℂ) * I)) + 2) / 720000 + (((1 / 2 : ℂ) + ((14.158136 : ℝ) : ℂ) * I)) * ((((1 / 2 : ℂ) + ((14.158136 : ℝ) : ℂ) * I)) + 1) * ((((1 / 2 : ℂ) + ((14.158136 : ℝ) : ℂ) * I)) + 2) * ((((1 / 2 : ℂ) + ((14.158136 : ℝ) : ℂ) * I)) + 3) * ((((1 / 2 : ℂ) + ((14.158136 : ℝ) : ℂ) * I)) + 4) / 3024000000 - (((1 / 2 : ℂ) + ((14.158136 : ℝ) : ℂ) * I)) * ((((1 / 2 : ℂ) + ((14.158136 : ℝ) : ℂ) * I)) + 1) * ((((1 / 2 : ℂ) + ((14.158136 : ℝ) : ℂ) * I)) + 2) * ((((1 / 2 : ℂ) + ((14.158136 : ℝ) : ℂ) * I)) + 3) * ((((1 / 2 : ℂ) + ((14.158136 : ℝ) : ℂ) * I)) + 4) * ((((1 / 2 : ℂ) + ((14.158136 : ℝ) : ℂ) * I)) + 5) * ((((1 / 2 : ℂ) + ((14.158136 : ℝ) : ℂ) * I)) + 6) / 12096000000000) = B
    generalize hBpdef : (-10 / ((((1 / 2 : ℂ) + ((14.158136 : ℝ) : ℂ) * I)) - 1) ^ 2 + 1 / 120 - (3 * (((1 / 2 : ℂ) + ((14.158136 : ℝ) : ℂ) * I)) ^ 2 + 6 * (((1 / 2 : ℂ) + ((14.158136 : ℝ) : ℂ) * I)) + 2) / 720000 + (5 * (((1 / 2 : ℂ) + ((14.158136 : ℝ) : ℂ) * I)) ^ 4 + 40 * (((1 / 2 : ℂ) + ((14.158136 : ℝ) : ℂ) * I)) ^ 3 + 105 * (((1 / 2 : ℂ) + ((14.158136 : ℝ) : ℂ) * I)) ^ 2 + 100 * (((1 / 2 : ℂ) + ((14.158136 : ℝ) : ℂ) * I)) + 24) / 3024000000 - (7 * (((1 / 2 : ℂ) + ((14.158136 : ℝ) : ℂ) * I)) ^ 6 + 126 * (((1 / 2 : ℂ) + ((14.158136 : ℝ) : ℂ) * I)) ^ 5 + 875 * (((1 / 2 : ℂ) + ((14.158136 : ℝ) : ℂ) * I)) ^ 4 + 2940 * (((1 / 2 : ℂ) + ((14.158136 : ℝ) : ℂ) * I)) ^ 3 + 4872 * (((1 / 2 : ℂ) + ((14.158136 : ℝ) : ℂ) * I)) ^ 2 + 3528 * (((1 / 2 : ℂ) + ((14.158136 : ℝ) : ℂ) * I)) + 720) / 12096000000000) = Bp
    have hB : B.re ∈ Set.Icc (0.4806749 : ℝ) (0.48067491 : ℝ) ∧ B.im ∈ Set.Icc (-0.58348128 : ℝ) (-0.58348127 : ℝ) ∧ Bp.re ∈ Set.Icc (0.05891718 : ℝ) (0.05891719 : ℝ) ∧ Bp.im ∈ Set.Icc (-0.00374333 : ℝ) (-0.00374332 : ℝ) := by
      rw [← hBdef, ← hBpdef]
      refine ⟨?_, ?_, ?_, ?_⟩ <;> norm_num [Complex.div_re, Complex.div_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im, Complex.normSq_apply, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.re_ofNat, Complex.im_ofNat, Complex.one_re, Complex.one_im, Complex.natCast_re, Complex.natCast_im, pow_succ, pow_zero, pow_one, one_mul, mul_one, Set.mem_Icc]
    rw [A_re_trig_z4q8x, A_im_trig_z4q8x, Aderiv_re_trig_z4q8x, Aderiv_im_trig_z4q8x]
    obtain ⟨hc2, hs2⟩ := phase_all_z4q8x 7 0 (((14.158136 : ℚ) : ℝ)) (by norm_num [Rat.cast_ofScientific]); obtain ⟨hc3, hs3⟩ := phase_all_z4q8x 7 1 (((14.158136 : ℚ) : ℝ)) (by norm_num [Rat.cast_ofScientific]); obtain ⟨hc4, hs4⟩ := phase_all_z4q8x 7 2 (((14.158136 : ℚ) : ℝ)) (by norm_num [Rat.cast_ofScientific]); obtain ⟨hc5, hs5⟩ := phase_all_z4q8x 7 3 (((14.158136 : ℚ) : ℝ)) (by norm_num [Rat.cast_ofScientific]); obtain ⟨hc6, hs6⟩ := phase_all_z4q8x 7 4 (((14.158136 : ℚ) : ℝ)) (by norm_num [Rat.cast_ofScientific]); obtain ⟨hc7, hs7⟩ := phase_all_z4q8x 7 5 (((14.158136 : ℚ) : ℝ)) (by norm_num [Rat.cast_ofScientific]); obtain ⟨hc8, hs8⟩ := phase_all_z4q8x 7 6 (((14.158136 : ℚ) : ℝ)) (by norm_num [Rat.cast_ofScientific]); obtain ⟨hc9, hs9⟩ := phase_all_z4q8x 7 7 (((14.158136 : ℚ) : ℝ)) (by norm_num [Rat.cast_ofScientific]); obtain ⟨hc10, hs10⟩ := phase_all_z4q8x 7 8 (((14.158136 : ℚ) : ℝ)) (by norm_num [Rat.cast_ofScientific])
    simp only [Matrix.cons_val, Fin.reduceFinMk, Fin.reduceCastSucc, Fin.castSucc_mk, Fin.isValue, Fin.val_mk, Fin.val_ofNat, Fin.val_natCast, Fin.val_zero, Fin.val_one, Nat.cast_ofNat, Nat.reduceAdd, Nat.reduceMod, Matrix.cons_val_zero, Matrix.cons_val_zero', Matrix.cons_val_succ, Matrix.cons_val_succ', Rat.cast_ofScientific] at hc2 hs2 hc3 hs3 hc4 hs4 hc5 hs5 hc6 hs6 hc7 hs7 hc8 hs8 hc9 hs9 hc10 hs10
    constructor <;> dyadic_interval +kernel [prec := 40]
  · simp only [Matrix.cons_val, Fin.reduceFinMk, Fin.reduceCastSucc, Fin.castSucc_mk, Fin.isValue, Fin.val_mk, Fin.val_ofNat, Fin.val_natCast, Fin.val_zero, Fin.val_one, Nat.cast_ofNat, Nat.reduceAdd, Nat.reduceMod, Matrix.cons_val_zero, Matrix.cons_val_zero', Matrix.cons_val_succ, Matrix.cons_val_succ', Rat.cast_ofScientific]
    generalize hBdef : (10 / ((((1 / 2 : ℂ) + ((14.175662 : ℝ) : ℂ) * I)) - 1) + 1 / 2 + (((1 / 2 : ℂ) + ((14.175662 : ℝ) : ℂ) * I)) / 120 - (((1 / 2 : ℂ) + ((14.175662 : ℝ) : ℂ) * I)) * ((((1 / 2 : ℂ) + ((14.175662 : ℝ) : ℂ) * I)) + 1) * ((((1 / 2 : ℂ) + ((14.175662 : ℝ) : ℂ) * I)) + 2) / 720000 + (((1 / 2 : ℂ) + ((14.175662 : ℝ) : ℂ) * I)) * ((((1 / 2 : ℂ) + ((14.175662 : ℝ) : ℂ) * I)) + 1) * ((((1 / 2 : ℂ) + ((14.175662 : ℝ) : ℂ) * I)) + 2) * ((((1 / 2 : ℂ) + ((14.175662 : ℝ) : ℂ) * I)) + 3) * ((((1 / 2 : ℂ) + ((14.175662 : ℝ) : ℂ) * I)) + 4) / 3024000000 - (((1 / 2 : ℂ) + ((14.175662 : ℝ) : ℂ) * I)) * ((((1 / 2 : ℂ) + ((14.175662 : ℝ) : ℂ) * I)) + 1) * ((((1 / 2 : ℂ) + ((14.175662 : ℝ) : ℂ) * I)) + 2) * ((((1 / 2 : ℂ) + ((14.175662 : ℝ) : ℂ) * I)) + 3) * ((((1 / 2 : ℂ) + ((14.175662 : ℝ) : ℂ) * I)) + 4) * ((((1 / 2 : ℂ) + ((14.175662 : ℝ) : ℂ) * I)) + 5) * ((((1 / 2 : ℂ) + ((14.175662 : ℝ) : ℂ) * I)) + 6) / 12096000000000) = B
    generalize hBpdef : (-10 / ((((1 / 2 : ℂ) + ((14.175662 : ℝ) : ℂ) * I)) - 1) ^ 2 + 1 / 120 - (3 * (((1 / 2 : ℂ) + ((14.175662 : ℝ) : ℂ) * I)) ^ 2 + 6 * (((1 / 2 : ℂ) + ((14.175662 : ℝ) : ℂ) * I)) + 2) / 720000 + (5 * (((1 / 2 : ℂ) + ((14.175662 : ℝ) : ℂ) * I)) ^ 4 + 40 * (((1 / 2 : ℂ) + ((14.175662 : ℝ) : ℂ) * I)) ^ 3 + 105 * (((1 / 2 : ℂ) + ((14.175662 : ℝ) : ℂ) * I)) ^ 2 + 100 * (((1 / 2 : ℂ) + ((14.175662 : ℝ) : ℂ) * I)) + 24) / 3024000000 - (7 * (((1 / 2 : ℂ) + ((14.175662 : ℝ) : ℂ) * I)) ^ 6 + 126 * (((1 / 2 : ℂ) + ((14.175662 : ℝ) : ℂ) * I)) ^ 5 + 875 * (((1 / 2 : ℂ) + ((14.175662 : ℝ) : ℂ) * I)) ^ 4 + 2940 * (((1 / 2 : ℂ) + ((14.175662 : ℝ) : ℂ) * I)) ^ 3 + 4872 * (((1 / 2 : ℂ) + ((14.175662 : ℝ) : ℂ) * I)) ^ 2 + 3528 * (((1 / 2 : ℂ) + ((14.175662 : ℝ) : ℂ) * I)) + 720) / 12096000000000) = Bp
    have hB : B.re ∈ Set.Icc (0.48074039 : ℝ) (0.4807404 : ℝ) ∧ B.im ∈ Set.Icc (-0.58244975 : ℝ) (-0.58244974 : ℝ) ∧ Bp.re ∈ Set.Icc (0.05879721 : ℝ) (0.05879722 : ℝ) ∧ Bp.im ∈ Set.Icc (-0.00373076 : ℝ) (-0.00373075 : ℝ) := by
      rw [← hBdef, ← hBpdef]
      refine ⟨?_, ?_, ?_, ?_⟩ <;> norm_num [Complex.div_re, Complex.div_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im, Complex.normSq_apply, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.re_ofNat, Complex.im_ofNat, Complex.one_re, Complex.one_im, Complex.natCast_re, Complex.natCast_im, pow_succ, pow_zero, pow_one, one_mul, mul_one, Set.mem_Icc]
    rw [A_re_trig_z4q8x, A_im_trig_z4q8x, Aderiv_re_trig_z4q8x, Aderiv_im_trig_z4q8x]
    obtain ⟨hc2, hs2⟩ := phase_all_z4q8x 8 0 (((14.175662 : ℚ) : ℝ)) (by norm_num [Rat.cast_ofScientific]); obtain ⟨hc3, hs3⟩ := phase_all_z4q8x 8 1 (((14.175662 : ℚ) : ℝ)) (by norm_num [Rat.cast_ofScientific]); obtain ⟨hc4, hs4⟩ := phase_all_z4q8x 8 2 (((14.175662 : ℚ) : ℝ)) (by norm_num [Rat.cast_ofScientific]); obtain ⟨hc5, hs5⟩ := phase_all_z4q8x 8 3 (((14.175662 : ℚ) : ℝ)) (by norm_num [Rat.cast_ofScientific]); obtain ⟨hc6, hs6⟩ := phase_all_z4q8x 8 4 (((14.175662 : ℚ) : ℝ)) (by norm_num [Rat.cast_ofScientific]); obtain ⟨hc7, hs7⟩ := phase_all_z4q8x 8 5 (((14.175662 : ℚ) : ℝ)) (by norm_num [Rat.cast_ofScientific]); obtain ⟨hc8, hs8⟩ := phase_all_z4q8x 8 6 (((14.175662 : ℚ) : ℝ)) (by norm_num [Rat.cast_ofScientific]); obtain ⟨hc9, hs9⟩ := phase_all_z4q8x 8 7 (((14.175662 : ℚ) : ℝ)) (by norm_num [Rat.cast_ofScientific]); obtain ⟨hc10, hs10⟩ := phase_all_z4q8x 8 8 (((14.175662 : ℚ) : ℝ)) (by norm_num [Rat.cast_ofScientific])
    simp only [Matrix.cons_val, Fin.reduceFinMk, Fin.reduceCastSucc, Fin.castSucc_mk, Fin.isValue, Fin.val_mk, Fin.val_ofNat, Fin.val_natCast, Fin.val_zero, Fin.val_one, Nat.cast_ofNat, Nat.reduceAdd, Nat.reduceMod, Matrix.cons_val_zero, Matrix.cons_val_zero', Matrix.cons_val_succ, Matrix.cons_val_succ', Rat.cast_ofScientific] at hc2 hs2 hc3 hs3 hc4 hs4 hc5 hs5 hc6 hs6 hc7 hs7 hc8 hs8 hc9 hs9 hc10 hs10
    constructor <;> dyadic_interval +kernel [prec := 40]
  · simp only [Matrix.cons_val, Fin.reduceFinMk, Fin.reduceCastSucc, Fin.castSucc_mk, Fin.isValue, Fin.val_mk, Fin.val_ofNat, Fin.val_natCast, Fin.val_zero, Fin.val_one, Nat.cast_ofNat, Nat.reduceAdd, Nat.reduceMod, Matrix.cons_val_zero, Matrix.cons_val_zero', Matrix.cons_val_succ, Matrix.cons_val_succ', Rat.cast_ofScientific]
    generalize hBdef : (10 / ((((1 / 2 : ℂ) + ((14.202687 : ℝ) : ℂ) * I)) - 1) + 1 / 2 + (((1 / 2 : ℂ) + ((14.202687 : ℝ) : ℂ) * I)) / 120 - (((1 / 2 : ℂ) + ((14.202687 : ℝ) : ℂ) * I)) * ((((1 / 2 : ℂ) + ((14.202687 : ℝ) : ℂ) * I)) + 1) * ((((1 / 2 : ℂ) + ((14.202687 : ℝ) : ℂ) * I)) + 2) / 720000 + (((1 / 2 : ℂ) + ((14.202687 : ℝ) : ℂ) * I)) * ((((1 / 2 : ℂ) + ((14.202687 : ℝ) : ℂ) * I)) + 1) * ((((1 / 2 : ℂ) + ((14.202687 : ℝ) : ℂ) * I)) + 2) * ((((1 / 2 : ℂ) + ((14.202687 : ℝ) : ℂ) * I)) + 3) * ((((1 / 2 : ℂ) + ((14.202687 : ℝ) : ℂ) * I)) + 4) / 3024000000 - (((1 / 2 : ℂ) + ((14.202687 : ℝ) : ℂ) * I)) * ((((1 / 2 : ℂ) + ((14.202687 : ℝ) : ℂ) * I)) + 1) * ((((1 / 2 : ℂ) + ((14.202687 : ℝ) : ℂ) * I)) + 2) * ((((1 / 2 : ℂ) + ((14.202687 : ℝ) : ℂ) * I)) + 3) * ((((1 / 2 : ℂ) + ((14.202687 : ℝ) : ℂ) * I)) + 4) * ((((1 / 2 : ℂ) + ((14.202687 : ℝ) : ℂ) * I)) + 5) * ((((1 / 2 : ℂ) + ((14.202687 : ℝ) : ℂ) * I)) + 6) / 12096000000000) = B
    generalize hBpdef : (-10 / ((((1 / 2 : ℂ) + ((14.202687 : ℝ) : ℂ) * I)) - 1) ^ 2 + 1 / 120 - (3 * (((1 / 2 : ℂ) + ((14.202687 : ℝ) : ℂ) * I)) ^ 2 + 6 * (((1 / 2 : ℂ) + ((14.202687 : ℝ) : ℂ) * I)) + 2) / 720000 + (5 * (((1 / 2 : ℂ) + ((14.202687 : ℝ) : ℂ) * I)) ^ 4 + 40 * (((1 / 2 : ℂ) + ((14.202687 : ℝ) : ℂ) * I)) ^ 3 + 105 * (((1 / 2 : ℂ) + ((14.202687 : ℝ) : ℂ) * I)) ^ 2 + 100 * (((1 / 2 : ℂ) + ((14.202687 : ℝ) : ℂ) * I)) + 24) / 3024000000 - (7 * (((1 / 2 : ℂ) + ((14.202687 : ℝ) : ℂ) * I)) ^ 6 + 126 * (((1 / 2 : ℂ) + ((14.202687 : ℝ) : ℂ) * I)) ^ 5 + 875 * (((1 / 2 : ℂ) + ((14.202687 : ℝ) : ℂ) * I)) ^ 4 + 2940 * (((1 / 2 : ℂ) + ((14.202687 : ℝ) : ℂ) * I)) ^ 3 + 4872 * (((1 / 2 : ℂ) + ((14.202687 : ℝ) : ℂ) * I)) ^ 2 + 3528 * (((1 / 2 : ℂ) + ((14.202687 : ℝ) : ℂ) * I)) + 720) / 12096000000000) = Bp
    have hB : B.re ∈ Set.Icc (0.48084096 : ℝ) (0.48084097 : ℝ) ∧ B.im ∈ Set.Icc (-0.58086325 : ℝ) (-0.58086324 : ℝ) ∧ Bp.re ∈ Set.Icc (0.0586131 : ℝ) (0.05861311 : ℝ) ∧ Bp.im ∈ Set.Icc (-0.00371151 : ℝ) (-0.0037115 : ℝ) := by
      rw [← hBdef, ← hBpdef]
      refine ⟨?_, ?_, ?_, ?_⟩ <;> norm_num [Complex.div_re, Complex.div_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im, Complex.normSq_apply, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.re_ofNat, Complex.im_ofNat, Complex.one_re, Complex.one_im, Complex.natCast_re, Complex.natCast_im, pow_succ, pow_zero, pow_one, one_mul, mul_one, Set.mem_Icc]
    rw [A_re_trig_z4q8x, A_im_trig_z4q8x, Aderiv_re_trig_z4q8x, Aderiv_im_trig_z4q8x]
    obtain ⟨hc2, hs2⟩ := phase_all_z4q8x 9 0 (((14.202687 : ℚ) : ℝ)) (by norm_num [Rat.cast_ofScientific]); obtain ⟨hc3, hs3⟩ := phase_all_z4q8x 9 1 (((14.202687 : ℚ) : ℝ)) (by norm_num [Rat.cast_ofScientific]); obtain ⟨hc4, hs4⟩ := phase_all_z4q8x 9 2 (((14.202687 : ℚ) : ℝ)) (by norm_num [Rat.cast_ofScientific]); obtain ⟨hc5, hs5⟩ := phase_all_z4q8x 9 3 (((14.202687 : ℚ) : ℝ)) (by norm_num [Rat.cast_ofScientific]); obtain ⟨hc6, hs6⟩ := phase_all_z4q8x 9 4 (((14.202687 : ℚ) : ℝ)) (by norm_num [Rat.cast_ofScientific]); obtain ⟨hc7, hs7⟩ := phase_all_z4q8x 9 5 (((14.202687 : ℚ) : ℝ)) (by norm_num [Rat.cast_ofScientific]); obtain ⟨hc8, hs8⟩ := phase_all_z4q8x 9 6 (((14.202687 : ℚ) : ℝ)) (by norm_num [Rat.cast_ofScientific]); obtain ⟨hc9, hs9⟩ := phase_all_z4q8x 9 7 (((14.202687 : ℚ) : ℝ)) (by norm_num [Rat.cast_ofScientific]); obtain ⟨hc10, hs10⟩ := phase_all_z4q8x 9 8 (((14.202687 : ℚ) : ℝ)) (by norm_num [Rat.cast_ofScientific])
    simp only [Matrix.cons_val, Fin.reduceFinMk, Fin.reduceCastSucc, Fin.castSucc_mk, Fin.isValue, Fin.val_mk, Fin.val_ofNat, Fin.val_natCast, Fin.val_zero, Fin.val_one, Nat.cast_ofNat, Nat.reduceAdd, Nat.reduceMod, Matrix.cons_val_zero, Matrix.cons_val_zero', Matrix.cons_val_succ, Matrix.cons_val_succ', Rat.cast_ofScientific] at hc2 hs2 hc3 hs3 hc4 hs4 hc5 hs5 hc6 hs6 hc7 hs7 hc8 hs8 hc9 hs9 hc10 hs10
    constructor <;> dyadic_interval +kernel [prec := 40]
  · simp only [Matrix.cons_val, Fin.reduceFinMk, Fin.reduceCastSucc, Fin.castSucc_mk, Fin.isValue, Fin.val_mk, Fin.val_ofNat, Fin.val_natCast, Fin.val_zero, Fin.val_one, Nat.cast_ofNat, Nat.reduceAdd, Nat.reduceMod, Matrix.cons_val_zero, Matrix.cons_val_zero', Matrix.cons_val_succ, Matrix.cons_val_succ', Rat.cast_ofScientific]
    generalize hBdef : (10 / ((((1 / 2 : ℂ) + ((14.241718 : ℝ) : ℂ) * I)) - 1) + 1 / 2 + (((1 / 2 : ℂ) + ((14.241718 : ℝ) : ℂ) * I)) / 120 - (((1 / 2 : ℂ) + ((14.241718 : ℝ) : ℂ) * I)) * ((((1 / 2 : ℂ) + ((14.241718 : ℝ) : ℂ) * I)) + 1) * ((((1 / 2 : ℂ) + ((14.241718 : ℝ) : ℂ) * I)) + 2) / 720000 + (((1 / 2 : ℂ) + ((14.241718 : ℝ) : ℂ) * I)) * ((((1 / 2 : ℂ) + ((14.241718 : ℝ) : ℂ) * I)) + 1) * ((((1 / 2 : ℂ) + ((14.241718 : ℝ) : ℂ) * I)) + 2) * ((((1 / 2 : ℂ) + ((14.241718 : ℝ) : ℂ) * I)) + 3) * ((((1 / 2 : ℂ) + ((14.241718 : ℝ) : ℂ) * I)) + 4) / 3024000000 - (((1 / 2 : ℂ) + ((14.241718 : ℝ) : ℂ) * I)) * ((((1 / 2 : ℂ) + ((14.241718 : ℝ) : ℂ) * I)) + 1) * ((((1 / 2 : ℂ) + ((14.241718 : ℝ) : ℂ) * I)) + 2) * ((((1 / 2 : ℂ) + ((14.241718 : ℝ) : ℂ) * I)) + 3) * ((((1 / 2 : ℂ) + ((14.241718 : ℝ) : ℂ) * I)) + 4) * ((((1 / 2 : ℂ) + ((14.241718 : ℝ) : ℂ) * I)) + 5) * ((((1 / 2 : ℂ) + ((14.241718 : ℝ) : ℂ) * I)) + 6) / 12096000000000) = B
    generalize hBpdef : (-10 / ((((1 / 2 : ℂ) + ((14.241718 : ℝ) : ℂ) * I)) - 1) ^ 2 + 1 / 120 - (3 * (((1 / 2 : ℂ) + ((14.241718 : ℝ) : ℂ) * I)) ^ 2 + 6 * (((1 / 2 : ℂ) + ((14.241718 : ℝ) : ℂ) * I)) + 2) / 720000 + (5 * (((1 / 2 : ℂ) + ((14.241718 : ℝ) : ℂ) * I)) ^ 4 + 40 * (((1 / 2 : ℂ) + ((14.241718 : ℝ) : ℂ) * I)) ^ 3 + 105 * (((1 / 2 : ℂ) + ((14.241718 : ℝ) : ℂ) * I)) ^ 2 + 100 * (((1 / 2 : ℂ) + ((14.241718 : ℝ) : ℂ) * I)) + 24) / 3024000000 - (7 * (((1 / 2 : ℂ) + ((14.241718 : ℝ) : ℂ) * I)) ^ 6 + 126 * (((1 / 2 : ℂ) + ((14.241718 : ℝ) : ℂ) * I)) ^ 5 + 875 * (((1 / 2 : ℂ) + ((14.241718 : ℝ) : ℂ) * I)) ^ 4 + 2940 * (((1 / 2 : ℂ) + ((14.241718 : ℝ) : ℂ) * I)) ^ 3 + 4872 * (((1 / 2 : ℂ) + ((14.241718 : ℝ) : ℂ) * I)) ^ 2 + 3528 * (((1 / 2 : ℂ) + ((14.241718 : ℝ) : ℂ) * I)) + 720) / 12096000000000) = Bp
    have hB : B.re ∈ Set.Icc (0.48098528 : ℝ) (0.48098529 : ℝ) ∧ B.im ∈ Set.Icc (-0.57858068 : ℝ) (-0.57858067 : ℝ) ∧ Bp.re ∈ Set.Icc (0.05834909 : ℝ) (0.0583491 : ℝ) ∧ Bp.im ∈ Set.Icc (-0.00368397 : ℝ) (-0.00368396 : ℝ) := by
      rw [← hBdef, ← hBpdef]
      refine ⟨?_, ?_, ?_, ?_⟩ <;> norm_num [Complex.div_re, Complex.div_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im, Complex.normSq_apply, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.re_ofNat, Complex.im_ofNat, Complex.one_re, Complex.one_im, Complex.natCast_re, Complex.natCast_im, pow_succ, pow_zero, pow_one, one_mul, mul_one, Set.mem_Icc]
    rw [A_re_trig_z4q8x, A_im_trig_z4q8x, Aderiv_re_trig_z4q8x, Aderiv_im_trig_z4q8x]
    obtain ⟨hc2, hs2⟩ := phase_all_z4q8x 10 0 (((14.241718 : ℚ) : ℝ)) (by norm_num [Rat.cast_ofScientific]); obtain ⟨hc3, hs3⟩ := phase_all_z4q8x 10 1 (((14.241718 : ℚ) : ℝ)) (by norm_num [Rat.cast_ofScientific]); obtain ⟨hc4, hs4⟩ := phase_all_z4q8x 10 2 (((14.241718 : ℚ) : ℝ)) (by norm_num [Rat.cast_ofScientific]); obtain ⟨hc5, hs5⟩ := phase_all_z4q8x 10 3 (((14.241718 : ℚ) : ℝ)) (by norm_num [Rat.cast_ofScientific]); obtain ⟨hc6, hs6⟩ := phase_all_z4q8x 10 4 (((14.241718 : ℚ) : ℝ)) (by norm_num [Rat.cast_ofScientific]); obtain ⟨hc7, hs7⟩ := phase_all_z4q8x 10 5 (((14.241718 : ℚ) : ℝ)) (by norm_num [Rat.cast_ofScientific]); obtain ⟨hc8, hs8⟩ := phase_all_z4q8x 10 6 (((14.241718 : ℚ) : ℝ)) (by norm_num [Rat.cast_ofScientific]); obtain ⟨hc9, hs9⟩ := phase_all_z4q8x 10 7 (((14.241718 : ℚ) : ℝ)) (by norm_num [Rat.cast_ofScientific]); obtain ⟨hc10, hs10⟩ := phase_all_z4q8x 10 8 (((14.241718 : ℚ) : ℝ)) (by norm_num [Rat.cast_ofScientific])
    simp only [Matrix.cons_val, Fin.reduceFinMk, Fin.reduceCastSucc, Fin.castSucc_mk, Fin.isValue, Fin.val_mk, Fin.val_ofNat, Fin.val_natCast, Fin.val_zero, Fin.val_one, Nat.cast_ofNat, Nat.reduceAdd, Nat.reduceMod, Matrix.cons_val_zero, Matrix.cons_val_zero', Matrix.cons_val_succ, Matrix.cons_val_succ', Rat.cast_ofScientific] at hc2 hs2 hc3 hs3 hc4 hs4 hc5 hs5 hc6 hs6 hc7 hs7 hc8 hs8 hc9 hs9 hc10 hs10
    constructor <;> dyadic_interval +kernel [prec := 40]
  · simp only [Matrix.cons_val, Fin.reduceFinMk, Fin.reduceCastSucc, Fin.castSucc_mk, Fin.isValue, Fin.val_mk, Fin.val_ofNat, Fin.val_natCast, Fin.val_zero, Fin.val_one, Nat.cast_ofNat, Nat.reduceAdd, Nat.reduceMod, Matrix.cons_val_zero, Matrix.cons_val_zero', Matrix.cons_val_succ, Matrix.cons_val_succ', Rat.cast_ofScientific]
    generalize hBdef : (10 / ((((1 / 2 : ℂ) + ((14.294979 : ℝ) : ℂ) * I)) - 1) + 1 / 2 + (((1 / 2 : ℂ) + ((14.294979 : ℝ) : ℂ) * I)) / 120 - (((1 / 2 : ℂ) + ((14.294979 : ℝ) : ℂ) * I)) * ((((1 / 2 : ℂ) + ((14.294979 : ℝ) : ℂ) * I)) + 1) * ((((1 / 2 : ℂ) + ((14.294979 : ℝ) : ℂ) * I)) + 2) / 720000 + (((1 / 2 : ℂ) + ((14.294979 : ℝ) : ℂ) * I)) * ((((1 / 2 : ℂ) + ((14.294979 : ℝ) : ℂ) * I)) + 1) * ((((1 / 2 : ℂ) + ((14.294979 : ℝ) : ℂ) * I)) + 2) * ((((1 / 2 : ℂ) + ((14.294979 : ℝ) : ℂ) * I)) + 3) * ((((1 / 2 : ℂ) + ((14.294979 : ℝ) : ℂ) * I)) + 4) / 3024000000 - (((1 / 2 : ℂ) + ((14.294979 : ℝ) : ℂ) * I)) * ((((1 / 2 : ℂ) + ((14.294979 : ℝ) : ℂ) * I)) + 1) * ((((1 / 2 : ℂ) + ((14.294979 : ℝ) : ℂ) * I)) + 2) * ((((1 / 2 : ℂ) + ((14.294979 : ℝ) : ℂ) * I)) + 3) * ((((1 / 2 : ℂ) + ((14.294979 : ℝ) : ℂ) * I)) + 4) * ((((1 / 2 : ℂ) + ((14.294979 : ℝ) : ℂ) * I)) + 5) * ((((1 / 2 : ℂ) + ((14.294979 : ℝ) : ℂ) * I)) + 6) / 12096000000000) = B
    generalize hBpdef : (-10 / ((((1 / 2 : ℂ) + ((14.294979 : ℝ) : ℂ) * I)) - 1) ^ 2 + 1 / 120 - (3 * (((1 / 2 : ℂ) + ((14.294979 : ℝ) : ℂ) * I)) ^ 2 + 6 * (((1 / 2 : ℂ) + ((14.294979 : ℝ) : ℂ) * I)) + 2) / 720000 + (5 * (((1 / 2 : ℂ) + ((14.294979 : ℝ) : ℂ) * I)) ^ 4 + 40 * (((1 / 2 : ℂ) + ((14.294979 : ℝ) : ℂ) * I)) ^ 3 + 105 * (((1 / 2 : ℂ) + ((14.294979 : ℝ) : ℂ) * I)) ^ 2 + 100 * (((1 / 2 : ℂ) + ((14.294979 : ℝ) : ℂ) * I)) + 24) / 3024000000 - (7 * (((1 / 2 : ℂ) + ((14.294979 : ℝ) : ℂ) * I)) ^ 6 + 126 * (((1 / 2 : ℂ) + ((14.294979 : ℝ) : ℂ) * I)) ^ 5 + 875 * (((1 / 2 : ℂ) + ((14.294979 : ℝ) : ℂ) * I)) ^ 4 + 2940 * (((1 / 2 : ℂ) + ((14.294979 : ℝ) : ℂ) * I)) ^ 3 + 4872 * (((1 / 2 : ℂ) + ((14.294979 : ℝ) : ℂ) * I)) ^ 2 + 3528 * (((1 / 2 : ℂ) + ((14.294979 : ℝ) : ℂ) * I)) + 720) / 12096000000000) = Bp
    have hB : B.re ∈ Set.Icc (0.4811805 : ℝ) (0.48118051 : ℝ) ∧ B.im ∈ Set.Icc (-0.57548246 : ℝ) (-0.57548245 : ℝ) ∧ Bp.re ∈ Set.Icc (0.05799239 : ℝ) (0.0579924 : ℝ) ∧ Bp.im ∈ Set.Icc (-0.0036469 : ℝ) (-0.00364689 : ℝ) := by
      rw [← hBdef, ← hBpdef]
      refine ⟨?_, ?_, ?_, ?_⟩ <;> norm_num [Complex.div_re, Complex.div_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im, Complex.normSq_apply, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.re_ofNat, Complex.im_ofNat, Complex.one_re, Complex.one_im, Complex.natCast_re, Complex.natCast_im, pow_succ, pow_zero, pow_one, one_mul, mul_one, Set.mem_Icc]
    rw [A_re_trig_z4q8x, A_im_trig_z4q8x, Aderiv_re_trig_z4q8x, Aderiv_im_trig_z4q8x]
    obtain ⟨hc2, hs2⟩ := phase_all_z4q8x 11 0 (((14.294979 : ℚ) : ℝ)) (by norm_num [Rat.cast_ofScientific]); obtain ⟨hc3, hs3⟩ := phase_all_z4q8x 11 1 (((14.294979 : ℚ) : ℝ)) (by norm_num [Rat.cast_ofScientific]); obtain ⟨hc4, hs4⟩ := phase_all_z4q8x 11 2 (((14.294979 : ℚ) : ℝ)) (by norm_num [Rat.cast_ofScientific]); obtain ⟨hc5, hs5⟩ := phase_all_z4q8x 11 3 (((14.294979 : ℚ) : ℝ)) (by norm_num [Rat.cast_ofScientific]); obtain ⟨hc6, hs6⟩ := phase_all_z4q8x 11 4 (((14.294979 : ℚ) : ℝ)) (by norm_num [Rat.cast_ofScientific]); obtain ⟨hc7, hs7⟩ := phase_all_z4q8x 11 5 (((14.294979 : ℚ) : ℝ)) (by norm_num [Rat.cast_ofScientific]); obtain ⟨hc8, hs8⟩ := phase_all_z4q8x 11 6 (((14.294979 : ℚ) : ℝ)) (by norm_num [Rat.cast_ofScientific]); obtain ⟨hc9, hs9⟩ := phase_all_z4q8x 11 7 (((14.294979 : ℚ) : ℝ)) (by norm_num [Rat.cast_ofScientific]); obtain ⟨hc10, hs10⟩ := phase_all_z4q8x 11 8 (((14.294979 : ℚ) : ℝ)) (by norm_num [Rat.cast_ofScientific])
    simp only [Matrix.cons_val, Fin.reduceFinMk, Fin.reduceCastSucc, Fin.castSucc_mk, Fin.isValue, Fin.val_mk, Fin.val_ofNat, Fin.val_natCast, Fin.val_zero, Fin.val_one, Nat.cast_ofNat, Nat.reduceAdd, Nat.reduceMod, Matrix.cons_val_zero, Matrix.cons_val_zero', Matrix.cons_val_succ, Matrix.cons_val_succ', Rat.cast_ofScientific] at hc2 hs2 hc3 hs3 hc4 hs4 hc5 hs5 hc6 hs6 hc7 hs7 hc8 hs8 hc9 hs9 hc10 hs10
    constructor <;> dyadic_interval +kernel [prec := 40]
  · simp only [Matrix.cons_val, Fin.reduceFinMk, Fin.reduceCastSucc, Fin.castSucc_mk, Fin.isValue, Fin.val_mk, Fin.val_ofNat, Fin.val_natCast, Fin.val_zero, Fin.val_one, Nat.cast_ofNat, Nat.reduceAdd, Nat.reduceMod, Matrix.cons_val_zero, Matrix.cons_val_zero', Matrix.cons_val_succ, Matrix.cons_val_succ', Rat.cast_ofScientific]
    generalize hBdef : (10 / ((((1 / 2 : ℂ) + ((14.364346 : ℝ) : ℂ) * I)) - 1) + 1 / 2 + (((1 / 2 : ℂ) + ((14.364346 : ℝ) : ℂ) * I)) / 120 - (((1 / 2 : ℂ) + ((14.364346 : ℝ) : ℂ) * I)) * ((((1 / 2 : ℂ) + ((14.364346 : ℝ) : ℂ) * I)) + 1) * ((((1 / 2 : ℂ) + ((14.364346 : ℝ) : ℂ) * I)) + 2) / 720000 + (((1 / 2 : ℂ) + ((14.364346 : ℝ) : ℂ) * I)) * ((((1 / 2 : ℂ) + ((14.364346 : ℝ) : ℂ) * I)) + 1) * ((((1 / 2 : ℂ) + ((14.364346 : ℝ) : ℂ) * I)) + 2) * ((((1 / 2 : ℂ) + ((14.364346 : ℝ) : ℂ) * I)) + 3) * ((((1 / 2 : ℂ) + ((14.364346 : ℝ) : ℂ) * I)) + 4) / 3024000000 - (((1 / 2 : ℂ) + ((14.364346 : ℝ) : ℂ) * I)) * ((((1 / 2 : ℂ) + ((14.364346 : ℝ) : ℂ) * I)) + 1) * ((((1 / 2 : ℂ) + ((14.364346 : ℝ) : ℂ) * I)) + 2) * ((((1 / 2 : ℂ) + ((14.364346 : ℝ) : ℂ) * I)) + 3) * ((((1 / 2 : ℂ) + ((14.364346 : ℝ) : ℂ) * I)) + 4) * ((((1 / 2 : ℂ) + ((14.364346 : ℝ) : ℂ) * I)) + 5) * ((((1 / 2 : ℂ) + ((14.364346 : ℝ) : ℂ) * I)) + 6) / 12096000000000) = B
    generalize hBpdef : (-10 / ((((1 / 2 : ℂ) + ((14.364346 : ℝ) : ℂ) * I)) - 1) ^ 2 + 1 / 120 - (3 * (((1 / 2 : ℂ) + ((14.364346 : ℝ) : ℂ) * I)) ^ 2 + 6 * (((1 / 2 : ℂ) + ((14.364346 : ℝ) : ℂ) * I)) + 2) / 720000 + (5 * (((1 / 2 : ℂ) + ((14.364346 : ℝ) : ℂ) * I)) ^ 4 + 40 * (((1 / 2 : ℂ) + ((14.364346 : ℝ) : ℂ) * I)) ^ 3 + 105 * (((1 / 2 : ℂ) + ((14.364346 : ℝ) : ℂ) * I)) ^ 2 + 100 * (((1 / 2 : ℂ) + ((14.364346 : ℝ) : ℂ) * I)) + 24) / 3024000000 - (7 * (((1 / 2 : ℂ) + ((14.364346 : ℝ) : ℂ) * I)) ^ 6 + 126 * (((1 / 2 : ℂ) + ((14.364346 : ℝ) : ℂ) * I)) ^ 5 + 875 * (((1 / 2 : ℂ) + ((14.364346 : ℝ) : ℂ) * I)) ^ 4 + 2940 * (((1 / 2 : ℂ) + ((14.364346 : ℝ) : ℂ) * I)) ^ 3 + 4872 * (((1 / 2 : ℂ) + ((14.364346 : ℝ) : ℂ) * I)) ^ 2 + 3528 * (((1 / 2 : ℂ) + ((14.364346 : ℝ) : ℂ) * I)) + 720) / 12096000000000) = Bp
    have hB : B.re ∈ Set.Icc (0.48143183 : ℝ) (0.48143184 : ℝ) ∧ B.im ∈ Set.Icc (-0.57147565 : ℝ) (-0.57147564 : ℝ) ∧ Bp.re ∈ Set.Icc (0.05753391 : ℝ) (0.05753392 : ℝ) ∧ Bp.im ∈ Set.Icc (-0.00359947 : ℝ) (-0.00359946 : ℝ) := by
      rw [← hBdef, ← hBpdef]
      refine ⟨?_, ?_, ?_, ?_⟩ <;> norm_num [Complex.div_re, Complex.div_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im, Complex.normSq_apply, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.re_ofNat, Complex.im_ofNat, Complex.one_re, Complex.one_im, Complex.natCast_re, Complex.natCast_im, pow_succ, pow_zero, pow_one, one_mul, mul_one, Set.mem_Icc]
    rw [A_re_trig_z4q8x, A_im_trig_z4q8x, Aderiv_re_trig_z4q8x, Aderiv_im_trig_z4q8x]
    obtain ⟨hc2, hs2⟩ := phase_all_z4q8x 12 0 (((14.364346 : ℚ) : ℝ)) (by norm_num [Rat.cast_ofScientific]); obtain ⟨hc3, hs3⟩ := phase_all_z4q8x 12 1 (((14.364346 : ℚ) : ℝ)) (by norm_num [Rat.cast_ofScientific]); obtain ⟨hc4, hs4⟩ := phase_all_z4q8x 12 2 (((14.364346 : ℚ) : ℝ)) (by norm_num [Rat.cast_ofScientific]); obtain ⟨hc5, hs5⟩ := phase_all_z4q8x 12 3 (((14.364346 : ℚ) : ℝ)) (by norm_num [Rat.cast_ofScientific]); obtain ⟨hc6, hs6⟩ := phase_all_z4q8x 12 4 (((14.364346 : ℚ) : ℝ)) (by norm_num [Rat.cast_ofScientific]); obtain ⟨hc7, hs7⟩ := phase_all_z4q8x 12 5 (((14.364346 : ℚ) : ℝ)) (by norm_num [Rat.cast_ofScientific]); obtain ⟨hc8, hs8⟩ := phase_all_z4q8x 12 6 (((14.364346 : ℚ) : ℝ)) (by norm_num [Rat.cast_ofScientific]); obtain ⟨hc9, hs9⟩ := phase_all_z4q8x 12 7 (((14.364346 : ℚ) : ℝ)) (by norm_num [Rat.cast_ofScientific]); obtain ⟨hc10, hs10⟩ := phase_all_z4q8x 12 8 (((14.364346 : ℚ) : ℝ)) (by norm_num [Rat.cast_ofScientific])
    simp only [Matrix.cons_val, Fin.reduceFinMk, Fin.reduceCastSucc, Fin.castSucc_mk, Fin.isValue, Fin.val_mk, Fin.val_ofNat, Fin.val_natCast, Fin.val_zero, Fin.val_one, Nat.cast_ofNat, Nat.reduceAdd, Nat.reduceMod, Matrix.cons_val_zero, Matrix.cons_val_zero', Matrix.cons_val_succ, Matrix.cons_val_succ', Rat.cast_ofScientific] at hc2 hs2 hc3 hs3 hc4 hs4 hc5 hs5 hc6 hs6 hc7 hs7 hc8 hs8 hc9 hs9 hc10 hs10
    constructor <;> dyadic_interval +kernel [prec := 40]
  · simp only [Matrix.cons_val, Fin.reduceFinMk, Fin.reduceCastSucc, Fin.castSucc_mk, Fin.isValue, Fin.val_mk, Fin.val_ofNat, Fin.val_natCast, Fin.val_zero, Fin.val_one, Nat.cast_ofNat, Nat.reduceAdd, Nat.reduceMod, Matrix.cons_val_zero, Matrix.cons_val_zero', Matrix.cons_val_succ, Matrix.cons_val_succ', Rat.cast_ofScientific]
    generalize hBdef : (10 / ((((1 / 2 : ℂ) + ((14.451376 : ℝ) : ℂ) * I)) - 1) + 1 / 2 + (((1 / 2 : ℂ) + ((14.451376 : ℝ) : ℂ) * I)) / 120 - (((1 / 2 : ℂ) + ((14.451376 : ℝ) : ℂ) * I)) * ((((1 / 2 : ℂ) + ((14.451376 : ℝ) : ℂ) * I)) + 1) * ((((1 / 2 : ℂ) + ((14.451376 : ℝ) : ℂ) * I)) + 2) / 720000 + (((1 / 2 : ℂ) + ((14.451376 : ℝ) : ℂ) * I)) * ((((1 / 2 : ℂ) + ((14.451376 : ℝ) : ℂ) * I)) + 1) * ((((1 / 2 : ℂ) + ((14.451376 : ℝ) : ℂ) * I)) + 2) * ((((1 / 2 : ℂ) + ((14.451376 : ℝ) : ℂ) * I)) + 3) * ((((1 / 2 : ℂ) + ((14.451376 : ℝ) : ℂ) * I)) + 4) / 3024000000 - (((1 / 2 : ℂ) + ((14.451376 : ℝ) : ℂ) * I)) * ((((1 / 2 : ℂ) + ((14.451376 : ℝ) : ℂ) * I)) + 1) * ((((1 / 2 : ℂ) + ((14.451376 : ℝ) : ℂ) * I)) + 2) * ((((1 / 2 : ℂ) + ((14.451376 : ℝ) : ℂ) * I)) + 3) * ((((1 / 2 : ℂ) + ((14.451376 : ℝ) : ℂ) * I)) + 4) * ((((1 / 2 : ℂ) + ((14.451376 : ℝ) : ℂ) * I)) + 5) * ((((1 / 2 : ℂ) + ((14.451376 : ℝ) : ℂ) * I)) + 6) / 12096000000000) = B
    generalize hBpdef : (-10 / ((((1 / 2 : ℂ) + ((14.451376 : ℝ) : ℂ) * I)) - 1) ^ 2 + 1 / 120 - (3 * (((1 / 2 : ℂ) + ((14.451376 : ℝ) : ℂ) * I)) ^ 2 + 6 * (((1 / 2 : ℂ) + ((14.451376 : ℝ) : ℂ) * I)) + 2) / 720000 + (5 * (((1 / 2 : ℂ) + ((14.451376 : ℝ) : ℂ) * I)) ^ 4 + 40 * (((1 / 2 : ℂ) + ((14.451376 : ℝ) : ℂ) * I)) ^ 3 + 105 * (((1 / 2 : ℂ) + ((14.451376 : ℝ) : ℂ) * I)) ^ 2 + 100 * (((1 / 2 : ℂ) + ((14.451376 : ℝ) : ℂ) * I)) + 24) / 3024000000 - (7 * (((1 / 2 : ℂ) + ((14.451376 : ℝ) : ℂ) * I)) ^ 6 + 126 * (((1 / 2 : ℂ) + ((14.451376 : ℝ) : ℂ) * I)) ^ 5 + 875 * (((1 / 2 : ℂ) + ((14.451376 : ℝ) : ℂ) * I)) ^ 4 + 2940 * (((1 / 2 : ℂ) + ((14.451376 : ℝ) : ℂ) * I)) ^ 3 + 4872 * (((1 / 2 : ℂ) + ((14.451376 : ℝ) : ℂ) * I)) ^ 2 + 3528 * (((1 / 2 : ℂ) + ((14.451376 : ℝ) : ℂ) * I)) + 720) / 12096000000000) = Bp
    have hB : B.re ∈ Set.Icc (0.48174255 : ℝ) (0.48174256 : ℝ) ∧ B.im ∈ Set.Icc (-0.56649316 : ℝ) (-0.56649315 : ℝ) ∧ Bp.re ∈ Set.Icc (0.05696824 : ℝ) (0.05696825 : ℝ) ∧ Bp.im ∈ Set.Icc (-0.0035413 : ℝ) (-0.00354129 : ℝ) := by
      rw [← hBdef, ← hBpdef]
      refine ⟨?_, ?_, ?_, ?_⟩ <;> norm_num [Complex.div_re, Complex.div_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im, Complex.normSq_apply, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.re_ofNat, Complex.im_ofNat, Complex.one_re, Complex.one_im, Complex.natCast_re, Complex.natCast_im, pow_succ, pow_zero, pow_one, one_mul, mul_one, Set.mem_Icc]
    rw [A_re_trig_z4q8x, A_im_trig_z4q8x, Aderiv_re_trig_z4q8x, Aderiv_im_trig_z4q8x]
    obtain ⟨hc2, hs2⟩ := phase_all_z4q8x 13 0 (((14.451376 : ℚ) : ℝ)) (by norm_num [Rat.cast_ofScientific]); obtain ⟨hc3, hs3⟩ := phase_all_z4q8x 13 1 (((14.451376 : ℚ) : ℝ)) (by norm_num [Rat.cast_ofScientific]); obtain ⟨hc4, hs4⟩ := phase_all_z4q8x 13 2 (((14.451376 : ℚ) : ℝ)) (by norm_num [Rat.cast_ofScientific]); obtain ⟨hc5, hs5⟩ := phase_all_z4q8x 13 3 (((14.451376 : ℚ) : ℝ)) (by norm_num [Rat.cast_ofScientific]); obtain ⟨hc6, hs6⟩ := phase_all_z4q8x 13 4 (((14.451376 : ℚ) : ℝ)) (by norm_num [Rat.cast_ofScientific]); obtain ⟨hc7, hs7⟩ := phase_all_z4q8x 13 5 (((14.451376 : ℚ) : ℝ)) (by norm_num [Rat.cast_ofScientific]); obtain ⟨hc8, hs8⟩ := phase_all_z4q8x 13 6 (((14.451376 : ℚ) : ℝ)) (by norm_num [Rat.cast_ofScientific]); obtain ⟨hc9, hs9⟩ := phase_all_z4q8x 13 7 (((14.451376 : ℚ) : ℝ)) (by norm_num [Rat.cast_ofScientific]); obtain ⟨hc10, hs10⟩ := phase_all_z4q8x 13 8 (((14.451376 : ℚ) : ℝ)) (by norm_num [Rat.cast_ofScientific])
    simp only [Matrix.cons_val, Fin.reduceFinMk, Fin.reduceCastSucc, Fin.castSucc_mk, Fin.isValue, Fin.val_mk, Fin.val_ofNat, Fin.val_natCast, Fin.val_zero, Fin.val_one, Nat.cast_ofNat, Nat.reduceAdd, Nat.reduceMod, Matrix.cons_val_zero, Matrix.cons_val_zero', Matrix.cons_val_succ, Matrix.cons_val_succ', Rat.cast_ofScientific] at hc2 hs2 hc3 hs3 hc4 hs4 hc5 hs5 hc6 hs6 hc7 hs7 hc8 hs8 hc9 hs9 hc10 hs10
    constructor <;> dyadic_interval +kernel [prec := 40]
  · simp only [Matrix.cons_val, Fin.reduceFinMk, Fin.reduceCastSucc, Fin.castSucc_mk, Fin.isValue, Fin.val_mk, Fin.val_ofNat, Fin.val_natCast, Fin.val_zero, Fin.val_one, Nat.cast_ofNat, Nat.reduceAdd, Nat.reduceMod, Matrix.cons_val_zero, Matrix.cons_val_zero', Matrix.cons_val_succ, Matrix.cons_val_succ', Rat.cast_ofScientific]
    generalize hBdef : (10 / ((((1 / 2 : ℂ) + ((14.557361 : ℝ) : ℂ) * I)) - 1) + 1 / 2 + (((1 / 2 : ℂ) + ((14.557361 : ℝ) : ℂ) * I)) / 120 - (((1 / 2 : ℂ) + ((14.557361 : ℝ) : ℂ) * I)) * ((((1 / 2 : ℂ) + ((14.557361 : ℝ) : ℂ) * I)) + 1) * ((((1 / 2 : ℂ) + ((14.557361 : ℝ) : ℂ) * I)) + 2) / 720000 + (((1 / 2 : ℂ) + ((14.557361 : ℝ) : ℂ) * I)) * ((((1 / 2 : ℂ) + ((14.557361 : ℝ) : ℂ) * I)) + 1) * ((((1 / 2 : ℂ) + ((14.557361 : ℝ) : ℂ) * I)) + 2) * ((((1 / 2 : ℂ) + ((14.557361 : ℝ) : ℂ) * I)) + 3) * ((((1 / 2 : ℂ) + ((14.557361 : ℝ) : ℂ) * I)) + 4) / 3024000000 - (((1 / 2 : ℂ) + ((14.557361 : ℝ) : ℂ) * I)) * ((((1 / 2 : ℂ) + ((14.557361 : ℝ) : ℂ) * I)) + 1) * ((((1 / 2 : ℂ) + ((14.557361 : ℝ) : ℂ) * I)) + 2) * ((((1 / 2 : ℂ) + ((14.557361 : ℝ) : ℂ) * I)) + 3) * ((((1 / 2 : ℂ) + ((14.557361 : ℝ) : ℂ) * I)) + 4) * ((((1 / 2 : ℂ) + ((14.557361 : ℝ) : ℂ) * I)) + 5) * ((((1 / 2 : ℂ) + ((14.557361 : ℝ) : ℂ) * I)) + 6) / 12096000000000) = B
    generalize hBpdef : (-10 / ((((1 / 2 : ℂ) + ((14.557361 : ℝ) : ℂ) * I)) - 1) ^ 2 + 1 / 120 - (3 * (((1 / 2 : ℂ) + ((14.557361 : ℝ) : ℂ) * I)) ^ 2 + 6 * (((1 / 2 : ℂ) + ((14.557361 : ℝ) : ℂ) * I)) + 2) / 720000 + (5 * (((1 / 2 : ℂ) + ((14.557361 : ℝ) : ℂ) * I)) ^ 4 + 40 * (((1 / 2 : ℂ) + ((14.557361 : ℝ) : ℂ) * I)) ^ 3 + 105 * (((1 / 2 : ℂ) + ((14.557361 : ℝ) : ℂ) * I)) ^ 2 + 100 * (((1 / 2 : ℂ) + ((14.557361 : ℝ) : ℂ) * I)) + 24) / 3024000000 - (7 * (((1 / 2 : ℂ) + ((14.557361 : ℝ) : ℂ) * I)) ^ 6 + 126 * (((1 / 2 : ℂ) + ((14.557361 : ℝ) : ℂ) * I)) ^ 5 + 875 * (((1 / 2 : ℂ) + ((14.557361 : ℝ) : ℂ) * I)) ^ 4 + 2940 * (((1 / 2 : ℂ) + ((14.557361 : ℝ) : ℂ) * I)) ^ 3 + 4872 * (((1 / 2 : ℂ) + ((14.557361 : ℝ) : ℂ) * I)) ^ 2 + 3528 * (((1 / 2 : ℂ) + ((14.557361 : ℝ) : ℂ) * I)) + 720) / 12096000000000) = Bp
    have hB : B.re ∈ Set.Icc (0.4821142 : ℝ) (0.48211421 : ℝ) ∧ B.im ∈ Set.Icc (-0.56049128 : ℝ) (-0.56049127 : ℝ) ∧ Bp.re ∈ Set.Icc (0.05629337 : ℝ) (0.05629338 : ℝ) ∧ Bp.im ∈ Set.Icc (-0.00347242 : ℝ) (-0.00347241 : ℝ) := by
      rw [← hBdef, ← hBpdef]
      refine ⟨?_, ?_, ?_, ?_⟩ <;> norm_num [Complex.div_re, Complex.div_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im, Complex.normSq_apply, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.re_ofNat, Complex.im_ofNat, Complex.one_re, Complex.one_im, Complex.natCast_re, Complex.natCast_im, pow_succ, pow_zero, pow_one, one_mul, mul_one, Set.mem_Icc]
    rw [A_re_trig_z4q8x, A_im_trig_z4q8x, Aderiv_re_trig_z4q8x, Aderiv_im_trig_z4q8x]
    obtain ⟨hc2, hs2⟩ := phase_all_z4q8x 14 0 (((14.557361 : ℚ) : ℝ)) (by norm_num [Rat.cast_ofScientific]); obtain ⟨hc3, hs3⟩ := phase_all_z4q8x 14 1 (((14.557361 : ℚ) : ℝ)) (by norm_num [Rat.cast_ofScientific]); obtain ⟨hc4, hs4⟩ := phase_all_z4q8x 14 2 (((14.557361 : ℚ) : ℝ)) (by norm_num [Rat.cast_ofScientific]); obtain ⟨hc5, hs5⟩ := phase_all_z4q8x 14 3 (((14.557361 : ℚ) : ℝ)) (by norm_num [Rat.cast_ofScientific]); obtain ⟨hc6, hs6⟩ := phase_all_z4q8x 14 4 (((14.557361 : ℚ) : ℝ)) (by norm_num [Rat.cast_ofScientific]); obtain ⟨hc7, hs7⟩ := phase_all_z4q8x 14 5 (((14.557361 : ℚ) : ℝ)) (by norm_num [Rat.cast_ofScientific]); obtain ⟨hc8, hs8⟩ := phase_all_z4q8x 14 6 (((14.557361 : ℚ) : ℝ)) (by norm_num [Rat.cast_ofScientific]); obtain ⟨hc9, hs9⟩ := phase_all_z4q8x 14 7 (((14.557361 : ℚ) : ℝ)) (by norm_num [Rat.cast_ofScientific]); obtain ⟨hc10, hs10⟩ := phase_all_z4q8x 14 8 (((14.557361 : ℚ) : ℝ)) (by norm_num [Rat.cast_ofScientific])
    simp only [Matrix.cons_val, Fin.reduceFinMk, Fin.reduceCastSucc, Fin.castSucc_mk, Fin.isValue, Fin.val_mk, Fin.val_ofNat, Fin.val_natCast, Fin.val_zero, Fin.val_one, Nat.cast_ofNat, Nat.reduceAdd, Nat.reduceMod, Matrix.cons_val_zero, Matrix.cons_val_zero', Matrix.cons_val_succ, Matrix.cons_val_succ', Rat.cast_ofScientific] at hc2 hs2 hc3 hs3 hc4 hs4 hc5 hs5 hc6 hs6 hc7 hs7 hc8 hs8 hc9 hs9 hc10 hs10
    constructor <;> dyadic_interval +kernel [prec := 40]
  · simp only [Matrix.cons_val, Fin.reduceFinMk, Fin.reduceCastSucc, Fin.castSucc_mk, Fin.isValue, Fin.val_mk, Fin.val_ofNat, Fin.val_natCast, Fin.val_zero, Fin.val_one, Nat.cast_ofNat, Nat.reduceAdd, Nat.reduceMod, Matrix.cons_val_zero, Matrix.cons_val_zero', Matrix.cons_val_succ, Matrix.cons_val_succ', Rat.cast_ofScientific]
    generalize hBdef : (10 / ((((1 / 2 : ℂ) + ((14.683377 : ℝ) : ℂ) * I)) - 1) + 1 / 2 + (((1 / 2 : ℂ) + ((14.683377 : ℝ) : ℂ) * I)) / 120 - (((1 / 2 : ℂ) + ((14.683377 : ℝ) : ℂ) * I)) * ((((1 / 2 : ℂ) + ((14.683377 : ℝ) : ℂ) * I)) + 1) * ((((1 / 2 : ℂ) + ((14.683377 : ℝ) : ℂ) * I)) + 2) / 720000 + (((1 / 2 : ℂ) + ((14.683377 : ℝ) : ℂ) * I)) * ((((1 / 2 : ℂ) + ((14.683377 : ℝ) : ℂ) * I)) + 1) * ((((1 / 2 : ℂ) + ((14.683377 : ℝ) : ℂ) * I)) + 2) * ((((1 / 2 : ℂ) + ((14.683377 : ℝ) : ℂ) * I)) + 3) * ((((1 / 2 : ℂ) + ((14.683377 : ℝ) : ℂ) * I)) + 4) / 3024000000 - (((1 / 2 : ℂ) + ((14.683377 : ℝ) : ℂ) * I)) * ((((1 / 2 : ℂ) + ((14.683377 : ℝ) : ℂ) * I)) + 1) * ((((1 / 2 : ℂ) + ((14.683377 : ℝ) : ℂ) * I)) + 2) * ((((1 / 2 : ℂ) + ((14.683377 : ℝ) : ℂ) * I)) + 3) * ((((1 / 2 : ℂ) + ((14.683377 : ℝ) : ℂ) * I)) + 4) * ((((1 / 2 : ℂ) + ((14.683377 : ℝ) : ℂ) * I)) + 5) * ((((1 / 2 : ℂ) + ((14.683377 : ℝ) : ℂ) * I)) + 6) / 12096000000000) = B
    generalize hBpdef : (-10 / ((((1 / 2 : ℂ) + ((14.683377 : ℝ) : ℂ) * I)) - 1) ^ 2 + 1 / 120 - (3 * (((1 / 2 : ℂ) + ((14.683377 : ℝ) : ℂ) * I)) ^ 2 + 6 * (((1 / 2 : ℂ) + ((14.683377 : ℝ) : ℂ) * I)) + 2) / 720000 + (5 * (((1 / 2 : ℂ) + ((14.683377 : ℝ) : ℂ) * I)) ^ 4 + 40 * (((1 / 2 : ℂ) + ((14.683377 : ℝ) : ℂ) * I)) ^ 3 + 105 * (((1 / 2 : ℂ) + ((14.683377 : ℝ) : ℂ) * I)) ^ 2 + 100 * (((1 / 2 : ℂ) + ((14.683377 : ℝ) : ℂ) * I)) + 24) / 3024000000 - (7 * (((1 / 2 : ℂ) + ((14.683377 : ℝ) : ℂ) * I)) ^ 6 + 126 * (((1 / 2 : ℂ) + ((14.683377 : ℝ) : ℂ) * I)) ^ 5 + 875 * (((1 / 2 : ℂ) + ((14.683377 : ℝ) : ℂ) * I)) ^ 4 + 2940 * (((1 / 2 : ℂ) + ((14.683377 : ℝ) : ℂ) * I)) ^ 3 + 4872 * (((1 / 2 : ℂ) + ((14.683377 : ℝ) : ℂ) * I)) ^ 2 + 3528 * (((1 / 2 : ℂ) + ((14.683377 : ℝ) : ℂ) * I)) + 720) / 12096000000000) = Bp
    have hB : B.re ∈ Set.Icc (0.48254676 : ℝ) (0.48254677 : ℝ) ∧ B.im ∈ Set.Icc (-0.55344696 : ℝ) (-0.55344695 : ℝ) ∧ Bp.re ∈ Set.Icc (0.05551041 : ℝ) (0.05551042 : ℝ) ∧ Bp.im ∈ Set.Icc (-0.00339322 : ℝ) (-0.00339321 : ℝ) := by
      rw [← hBdef, ← hBpdef]
      refine ⟨?_, ?_, ?_, ?_⟩ <;> norm_num [Complex.div_re, Complex.div_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im, Complex.normSq_apply, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.re_ofNat, Complex.im_ofNat, Complex.one_re, Complex.one_im, Complex.natCast_re, Complex.natCast_im, pow_succ, pow_zero, pow_one, one_mul, mul_one, Set.mem_Icc]
    rw [A_re_trig_z4q8x, A_im_trig_z4q8x, Aderiv_re_trig_z4q8x, Aderiv_im_trig_z4q8x]
    obtain ⟨hc2, hs2⟩ := phase_all_z4q8x 15 0 (((14.683377 : ℚ) : ℝ)) (by norm_num [Rat.cast_ofScientific]); obtain ⟨hc3, hs3⟩ := phase_all_z4q8x 15 1 (((14.683377 : ℚ) : ℝ)) (by norm_num [Rat.cast_ofScientific]); obtain ⟨hc4, hs4⟩ := phase_all_z4q8x 15 2 (((14.683377 : ℚ) : ℝ)) (by norm_num [Rat.cast_ofScientific]); obtain ⟨hc5, hs5⟩ := phase_all_z4q8x 15 3 (((14.683377 : ℚ) : ℝ)) (by norm_num [Rat.cast_ofScientific]); obtain ⟨hc6, hs6⟩ := phase_all_z4q8x 15 4 (((14.683377 : ℚ) : ℝ)) (by norm_num [Rat.cast_ofScientific]); obtain ⟨hc7, hs7⟩ := phase_all_z4q8x 15 5 (((14.683377 : ℚ) : ℝ)) (by norm_num [Rat.cast_ofScientific]); obtain ⟨hc8, hs8⟩ := phase_all_z4q8x 15 6 (((14.683377 : ℚ) : ℝ)) (by norm_num [Rat.cast_ofScientific]); obtain ⟨hc9, hs9⟩ := phase_all_z4q8x 15 7 (((14.683377 : ℚ) : ℝ)) (by norm_num [Rat.cast_ofScientific]); obtain ⟨hc10, hs10⟩ := phase_all_z4q8x 15 8 (((14.683377 : ℚ) : ℝ)) (by norm_num [Rat.cast_ofScientific])
    simp only [Matrix.cons_val, Fin.reduceFinMk, Fin.reduceCastSucc, Fin.castSucc_mk, Fin.isValue, Fin.val_mk, Fin.val_ofNat, Fin.val_natCast, Fin.val_zero, Fin.val_one, Nat.cast_ofNat, Nat.reduceAdd, Nat.reduceMod, Matrix.cons_val_zero, Matrix.cons_val_zero', Matrix.cons_val_succ, Matrix.cons_val_succ', Rat.cast_ofScientific] at hc2 hs2 hc3 hs3 hc4 hs4 hc5 hs5 hc6 hs6 hc7 hs7 hc8 hs8 hc9 hs9 hc10 hs10
    constructor <;> dyadic_interval +kernel [prec := 40]
  · simp only [Matrix.cons_val, Fin.reduceFinMk, Fin.reduceCastSucc, Fin.castSucc_mk, Fin.isValue, Fin.val_mk, Fin.val_ofNat, Fin.val_natCast, Fin.val_zero, Fin.val_one, Nat.cast_ofNat, Nat.reduceAdd, Nat.reduceMod, Matrix.cons_val_zero, Matrix.cons_val_zero', Matrix.cons_val_succ, Matrix.cons_val_succ', Rat.cast_ofScientific]
    generalize hBdef : (10 / ((((1 / 2 : ℂ) + ((14.830319 : ℝ) : ℂ) * I)) - 1) + 1 / 2 + (((1 / 2 : ℂ) + ((14.830319 : ℝ) : ℂ) * I)) / 120 - (((1 / 2 : ℂ) + ((14.830319 : ℝ) : ℂ) * I)) * ((((1 / 2 : ℂ) + ((14.830319 : ℝ) : ℂ) * I)) + 1) * ((((1 / 2 : ℂ) + ((14.830319 : ℝ) : ℂ) * I)) + 2) / 720000 + (((1 / 2 : ℂ) + ((14.830319 : ℝ) : ℂ) * I)) * ((((1 / 2 : ℂ) + ((14.830319 : ℝ) : ℂ) * I)) + 1) * ((((1 / 2 : ℂ) + ((14.830319 : ℝ) : ℂ) * I)) + 2) * ((((1 / 2 : ℂ) + ((14.830319 : ℝ) : ℂ) * I)) + 3) * ((((1 / 2 : ℂ) + ((14.830319 : ℝ) : ℂ) * I)) + 4) / 3024000000 - (((1 / 2 : ℂ) + ((14.830319 : ℝ) : ℂ) * I)) * ((((1 / 2 : ℂ) + ((14.830319 : ℝ) : ℂ) * I)) + 1) * ((((1 / 2 : ℂ) + ((14.830319 : ℝ) : ℂ) * I)) + 2) * ((((1 / 2 : ℂ) + ((14.830319 : ℝ) : ℂ) * I)) + 3) * ((((1 / 2 : ℂ) + ((14.830319 : ℝ) : ℂ) * I)) + 4) * ((((1 / 2 : ℂ) + ((14.830319 : ℝ) : ℂ) * I)) + 5) * ((((1 / 2 : ℂ) + ((14.830319 : ℝ) : ℂ) * I)) + 6) / 12096000000000) = B
    generalize hBpdef : (-10 / ((((1 / 2 : ℂ) + ((14.830319 : ℝ) : ℂ) * I)) - 1) ^ 2 + 1 / 120 - (3 * (((1 / 2 : ℂ) + ((14.830319 : ℝ) : ℂ) * I)) ^ 2 + 6 * (((1 / 2 : ℂ) + ((14.830319 : ℝ) : ℂ) * I)) + 2) / 720000 + (5 * (((1 / 2 : ℂ) + ((14.830319 : ℝ) : ℂ) * I)) ^ 4 + 40 * (((1 / 2 : ℂ) + ((14.830319 : ℝ) : ℂ) * I)) ^ 3 + 105 * (((1 / 2 : ℂ) + ((14.830319 : ℝ) : ℂ) * I)) ^ 2 + 100 * (((1 / 2 : ℂ) + ((14.830319 : ℝ) : ℂ) * I)) + 24) / 3024000000 - (7 * (((1 / 2 : ℂ) + ((14.830319 : ℝ) : ℂ) * I)) ^ 6 + 126 * (((1 / 2 : ℂ) + ((14.830319 : ℝ) : ℂ) * I)) ^ 5 + 875 * (((1 / 2 : ℂ) + ((14.830319 : ℝ) : ℂ) * I)) ^ 4 + 2940 * (((1 / 2 : ℂ) + ((14.830319 : ℝ) : ℂ) * I)) ^ 3 + 4872 * (((1 / 2 : ℂ) + ((14.830319 : ℝ) : ℂ) * I)) ^ 2 + 3528 * (((1 / 2 : ℂ) + ((14.830319 : ℝ) : ℂ) * I)) + 720) / 12096000000000) = Bp
    have hB : B.re ∈ Set.Icc (0.4830388 : ℝ) (0.48303881 : ℝ) ∧ B.im ∈ Set.Icc (-0.54535567 : ℝ) (-0.54535566 : ℝ) ∧ Bp.re ∈ Set.Icc (0.05462324 : ℝ) (0.05462325 : ℝ) ∧ Bp.im ∈ Set.Icc (-0.0033044 : ℝ) (-0.00330439 : ℝ) := by
      rw [← hBdef, ← hBpdef]
      refine ⟨?_, ?_, ?_, ?_⟩ <;> norm_num [Complex.div_re, Complex.div_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im, Complex.normSq_apply, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.re_ofNat, Complex.im_ofNat, Complex.one_re, Complex.one_im, Complex.natCast_re, Complex.natCast_im, pow_succ, pow_zero, pow_one, one_mul, mul_one, Set.mem_Icc]
    rw [A_re_trig_z4q8x, A_im_trig_z4q8x, Aderiv_re_trig_z4q8x, Aderiv_im_trig_z4q8x]
    obtain ⟨hc2, hs2⟩ := phase_all_z4q8x 16 0 (((14.830319 : ℚ) : ℝ)) (by norm_num [Rat.cast_ofScientific]); obtain ⟨hc3, hs3⟩ := phase_all_z4q8x 16 1 (((14.830319 : ℚ) : ℝ)) (by norm_num [Rat.cast_ofScientific]); obtain ⟨hc4, hs4⟩ := phase_all_z4q8x 16 2 (((14.830319 : ℚ) : ℝ)) (by norm_num [Rat.cast_ofScientific]); obtain ⟨hc5, hs5⟩ := phase_all_z4q8x 16 3 (((14.830319 : ℚ) : ℝ)) (by norm_num [Rat.cast_ofScientific]); obtain ⟨hc6, hs6⟩ := phase_all_z4q8x 16 4 (((14.830319 : ℚ) : ℝ)) (by norm_num [Rat.cast_ofScientific]); obtain ⟨hc7, hs7⟩ := phase_all_z4q8x 16 5 (((14.830319 : ℚ) : ℝ)) (by norm_num [Rat.cast_ofScientific]); obtain ⟨hc8, hs8⟩ := phase_all_z4q8x 16 6 (((14.830319 : ℚ) : ℝ)) (by norm_num [Rat.cast_ofScientific]); obtain ⟨hc9, hs9⟩ := phase_all_z4q8x 16 7 (((14.830319 : ℚ) : ℝ)) (by norm_num [Rat.cast_ofScientific]); obtain ⟨hc10, hs10⟩ := phase_all_z4q8x 16 8 (((14.830319 : ℚ) : ℝ)) (by norm_num [Rat.cast_ofScientific])
    simp only [Matrix.cons_val, Fin.reduceFinMk, Fin.reduceCastSucc, Fin.castSucc_mk, Fin.isValue, Fin.val_mk, Fin.val_ofNat, Fin.val_natCast, Fin.val_zero, Fin.val_one, Nat.cast_ofNat, Nat.reduceAdd, Nat.reduceMod, Matrix.cons_val_zero, Matrix.cons_val_zero', Matrix.cons_val_succ, Matrix.cons_val_succ', Rat.cast_ofScientific] at hc2 hs2 hc3 hs3 hc4 hs4 hc5 hs5 hc6 hs6 hc7 hs7 hc8 hs8 hc9 hs9 hc10 hs10
    constructor <;> dyadic_interval +kernel [prec := 40]
  · simp only [Matrix.cons_val, Fin.reduceFinMk, Fin.reduceCastSucc, Fin.castSucc_mk, Fin.isValue, Fin.val_mk, Fin.val_ofNat, Fin.val_natCast, Fin.val_zero, Fin.val_one, Nat.cast_ofNat, Nat.reduceAdd, Nat.reduceMod, Matrix.cons_val_zero, Matrix.cons_val_zero', Matrix.cons_val_succ, Matrix.cons_val_succ', Rat.cast_ofScientific]
    generalize hBdef : (10 / ((((1 / 2 : ℂ) + ((14.998908 : ℝ) : ℂ) * I)) - 1) + 1 / 2 + (((1 / 2 : ℂ) + ((14.998908 : ℝ) : ℂ) * I)) / 120 - (((1 / 2 : ℂ) + ((14.998908 : ℝ) : ℂ) * I)) * ((((1 / 2 : ℂ) + ((14.998908 : ℝ) : ℂ) * I)) + 1) * ((((1 / 2 : ℂ) + ((14.998908 : ℝ) : ℂ) * I)) + 2) / 720000 + (((1 / 2 : ℂ) + ((14.998908 : ℝ) : ℂ) * I)) * ((((1 / 2 : ℂ) + ((14.998908 : ℝ) : ℂ) * I)) + 1) * ((((1 / 2 : ℂ) + ((14.998908 : ℝ) : ℂ) * I)) + 2) * ((((1 / 2 : ℂ) + ((14.998908 : ℝ) : ℂ) * I)) + 3) * ((((1 / 2 : ℂ) + ((14.998908 : ℝ) : ℂ) * I)) + 4) / 3024000000 - (((1 / 2 : ℂ) + ((14.998908 : ℝ) : ℂ) * I)) * ((((1 / 2 : ℂ) + ((14.998908 : ℝ) : ℂ) * I)) + 1) * ((((1 / 2 : ℂ) + ((14.998908 : ℝ) : ℂ) * I)) + 2) * ((((1 / 2 : ℂ) + ((14.998908 : ℝ) : ℂ) * I)) + 3) * ((((1 / 2 : ℂ) + ((14.998908 : ℝ) : ℂ) * I)) + 4) * ((((1 / 2 : ℂ) + ((14.998908 : ℝ) : ℂ) * I)) + 5) * ((((1 / 2 : ℂ) + ((14.998908 : ℝ) : ℂ) * I)) + 6) / 12096000000000) = B
    generalize hBpdef : (-10 / ((((1 / 2 : ℂ) + ((14.998908 : ℝ) : ℂ) * I)) - 1) ^ 2 + 1 / 120 - (3 * (((1 / 2 : ℂ) + ((14.998908 : ℝ) : ℂ) * I)) ^ 2 + 6 * (((1 / 2 : ℂ) + ((14.998908 : ℝ) : ℂ) * I)) + 2) / 720000 + (5 * (((1 / 2 : ℂ) + ((14.998908 : ℝ) : ℂ) * I)) ^ 4 + 40 * (((1 / 2 : ℂ) + ((14.998908 : ℝ) : ℂ) * I)) ^ 3 + 105 * (((1 / 2 : ℂ) + ((14.998908 : ℝ) : ℂ) * I)) ^ 2 + 100 * (((1 / 2 : ℂ) + ((14.998908 : ℝ) : ℂ) * I)) + 24) / 3024000000 - (7 * (((1 / 2 : ℂ) + ((14.998908 : ℝ) : ℂ) * I)) ^ 6 + 126 * (((1 / 2 : ℂ) + ((14.998908 : ℝ) : ℂ) * I)) ^ 5 + 875 * (((1 / 2 : ℂ) + ((14.998908 : ℝ) : ℂ) * I)) ^ 4 + 2940 * (((1 / 2 : ℂ) + ((14.998908 : ℝ) : ℂ) * I)) ^ 3 + 4872 * (((1 / 2 : ℂ) + ((14.998908 : ℝ) : ℂ) * I)) ^ 2 + 3528 * (((1 / 2 : ℂ) + ((14.998908 : ℝ) : ℂ) * I)) + 720) / 12096000000000) = Bp
    have hB : B.re ∈ Set.Icc (0.4835876 : ℝ) (0.48358761 : ℝ) ∧ B.im ∈ Set.Icc (-0.5362303 : ℝ) (-0.53623029 : ℝ) ∧ Bp.re ∈ Set.Icc (0.05363829 : ℝ) (0.0536383 : ℝ) ∧ Bp.im ∈ Set.Icc (-0.00320698 : ℝ) (-0.00320697 : ℝ) := by
      rw [← hBdef, ← hBpdef]
      refine ⟨?_, ?_, ?_, ?_⟩ <;> norm_num [Complex.div_re, Complex.div_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im, Complex.normSq_apply, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.re_ofNat, Complex.im_ofNat, Complex.one_re, Complex.one_im, Complex.natCast_re, Complex.natCast_im, pow_succ, pow_zero, pow_one, one_mul, mul_one, Set.mem_Icc]
    rw [A_re_trig_z4q8x, A_im_trig_z4q8x, Aderiv_re_trig_z4q8x, Aderiv_im_trig_z4q8x]
    obtain ⟨hc2, hs2⟩ := phase_all_z4q8x 17 0 (((14.998908 : ℚ) : ℝ)) (by norm_num [Rat.cast_ofScientific]); obtain ⟨hc3, hs3⟩ := phase_all_z4q8x 17 1 (((14.998908 : ℚ) : ℝ)) (by norm_num [Rat.cast_ofScientific]); obtain ⟨hc4, hs4⟩ := phase_all_z4q8x 17 2 (((14.998908 : ℚ) : ℝ)) (by norm_num [Rat.cast_ofScientific]); obtain ⟨hc5, hs5⟩ := phase_all_z4q8x 17 3 (((14.998908 : ℚ) : ℝ)) (by norm_num [Rat.cast_ofScientific]); obtain ⟨hc6, hs6⟩ := phase_all_z4q8x 17 4 (((14.998908 : ℚ) : ℝ)) (by norm_num [Rat.cast_ofScientific]); obtain ⟨hc7, hs7⟩ := phase_all_z4q8x 17 5 (((14.998908 : ℚ) : ℝ)) (by norm_num [Rat.cast_ofScientific]); obtain ⟨hc8, hs8⟩ := phase_all_z4q8x 17 6 (((14.998908 : ℚ) : ℝ)) (by norm_num [Rat.cast_ofScientific]); obtain ⟨hc9, hs9⟩ := phase_all_z4q8x 17 7 (((14.998908 : ℚ) : ℝ)) (by norm_num [Rat.cast_ofScientific]); obtain ⟨hc10, hs10⟩ := phase_all_z4q8x 17 8 (((14.998908 : ℚ) : ℝ)) (by norm_num [Rat.cast_ofScientific])
    simp only [Matrix.cons_val, Fin.reduceFinMk, Fin.reduceCastSucc, Fin.castSucc_mk, Fin.isValue, Fin.val_mk, Fin.val_ofNat, Fin.val_natCast, Fin.val_zero, Fin.val_one, Nat.cast_ofNat, Nat.reduceAdd, Nat.reduceMod, Matrix.cons_val_zero, Matrix.cons_val_zero', Matrix.cons_val_succ, Matrix.cons_val_succ', Rat.cast_ofScientific] at hc2 hs2 hc3 hs3 hc4 hs4 hc5 hs5 hc6 hs6 hc7 hs7 hc8 hs8 hc9 hs9 hc10 hs10
    constructor <;> dyadic_interval +kernel [prec := 40]
  · simp only [Matrix.cons_val, Fin.reduceFinMk, Fin.reduceCastSucc, Fin.castSucc_mk, Fin.isValue, Fin.val_mk, Fin.val_ofNat, Fin.val_natCast, Fin.val_zero, Fin.val_one, Nat.cast_ofNat, Nat.reduceAdd, Nat.reduceMod, Matrix.cons_val_zero, Matrix.cons_val_zero', Matrix.cons_val_succ, Matrix.cons_val_succ', Rat.cast_ofScientific]
    generalize hBdef : (10 / ((((1 / 2 : ℂ) + ((15.18968 : ℝ) : ℂ) * I)) - 1) + 1 / 2 + (((1 / 2 : ℂ) + ((15.18968 : ℝ) : ℂ) * I)) / 120 - (((1 / 2 : ℂ) + ((15.18968 : ℝ) : ℂ) * I)) * ((((1 / 2 : ℂ) + ((15.18968 : ℝ) : ℂ) * I)) + 1) * ((((1 / 2 : ℂ) + ((15.18968 : ℝ) : ℂ) * I)) + 2) / 720000 + (((1 / 2 : ℂ) + ((15.18968 : ℝ) : ℂ) * I)) * ((((1 / 2 : ℂ) + ((15.18968 : ℝ) : ℂ) * I)) + 1) * ((((1 / 2 : ℂ) + ((15.18968 : ℝ) : ℂ) * I)) + 2) * ((((1 / 2 : ℂ) + ((15.18968 : ℝ) : ℂ) * I)) + 3) * ((((1 / 2 : ℂ) + ((15.18968 : ℝ) : ℂ) * I)) + 4) / 3024000000 - (((1 / 2 : ℂ) + ((15.18968 : ℝ) : ℂ) * I)) * ((((1 / 2 : ℂ) + ((15.18968 : ℝ) : ℂ) * I)) + 1) * ((((1 / 2 : ℂ) + ((15.18968 : ℝ) : ℂ) * I)) + 2) * ((((1 / 2 : ℂ) + ((15.18968 : ℝ) : ℂ) * I)) + 3) * ((((1 / 2 : ℂ) + ((15.18968 : ℝ) : ℂ) * I)) + 4) * ((((1 / 2 : ℂ) + ((15.18968 : ℝ) : ℂ) * I)) + 5) * ((((1 / 2 : ℂ) + ((15.18968 : ℝ) : ℂ) * I)) + 6) / 12096000000000) = B
    generalize hBpdef : (-10 / ((((1 / 2 : ℂ) + ((15.18968 : ℝ) : ℂ) * I)) - 1) ^ 2 + 1 / 120 - (3 * (((1 / 2 : ℂ) + ((15.18968 : ℝ) : ℂ) * I)) ^ 2 + 6 * (((1 / 2 : ℂ) + ((15.18968 : ℝ) : ℂ) * I)) + 2) / 720000 + (5 * (((1 / 2 : ℂ) + ((15.18968 : ℝ) : ℂ) * I)) ^ 4 + 40 * (((1 / 2 : ℂ) + ((15.18968 : ℝ) : ℂ) * I)) ^ 3 + 105 * (((1 / 2 : ℂ) + ((15.18968 : ℝ) : ℂ) * I)) ^ 2 + 100 * (((1 / 2 : ℂ) + ((15.18968 : ℝ) : ℂ) * I)) + 24) / 3024000000 - (7 * (((1 / 2 : ℂ) + ((15.18968 : ℝ) : ℂ) * I)) ^ 6 + 126 * (((1 / 2 : ℂ) + ((15.18968 : ℝ) : ℂ) * I)) ^ 5 + 875 * (((1 / 2 : ℂ) + ((15.18968 : ℝ) : ℂ) * I)) ^ 4 + 2940 * (((1 / 2 : ℂ) + ((15.18968 : ℝ) : ℂ) * I)) ^ 3 + 4872 * (((1 / 2 : ℂ) + ((15.18968 : ℝ) : ℂ) * I)) ^ 2 + 3528 * (((1 / 2 : ℂ) + ((15.18968 : ℝ) : ℂ) * I)) + 720) / 12096000000000) = Bp
    have hB : B.re ∈ Set.Icc (0.48418932 : ℝ) (0.48418933 : ℝ) ∧ B.im ∈ Set.Icc (-0.52610073 : ℝ) (-0.52610072 : ℝ) ∧ Bp.re ∈ Set.Icc (0.05256431 : ℝ) (0.05256432 : ℝ) ∧ Bp.im ∈ Set.Icc (-0.00310219 : ℝ) (-0.00310218 : ℝ) := by
      rw [← hBdef, ← hBpdef]
      refine ⟨?_, ?_, ?_, ?_⟩ <;> norm_num [Complex.div_re, Complex.div_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im, Complex.normSq_apply, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.re_ofNat, Complex.im_ofNat, Complex.one_re, Complex.one_im, Complex.natCast_re, Complex.natCast_im, pow_succ, pow_zero, pow_one, one_mul, mul_one, Set.mem_Icc]
    rw [A_re_trig_z4q8x, A_im_trig_z4q8x, Aderiv_re_trig_z4q8x, Aderiv_im_trig_z4q8x]
    obtain ⟨hc2, hs2⟩ := phase_all_z4q8x 18 0 (((15.18968 : ℚ) : ℝ)) (by norm_num [Rat.cast_ofScientific]); obtain ⟨hc3, hs3⟩ := phase_all_z4q8x 18 1 (((15.18968 : ℚ) : ℝ)) (by norm_num [Rat.cast_ofScientific]); obtain ⟨hc4, hs4⟩ := phase_all_z4q8x 18 2 (((15.18968 : ℚ) : ℝ)) (by norm_num [Rat.cast_ofScientific]); obtain ⟨hc5, hs5⟩ := phase_all_z4q8x 18 3 (((15.18968 : ℚ) : ℝ)) (by norm_num [Rat.cast_ofScientific]); obtain ⟨hc6, hs6⟩ := phase_all_z4q8x 18 4 (((15.18968 : ℚ) : ℝ)) (by norm_num [Rat.cast_ofScientific]); obtain ⟨hc7, hs7⟩ := phase_all_z4q8x 18 5 (((15.18968 : ℚ) : ℝ)) (by norm_num [Rat.cast_ofScientific]); obtain ⟨hc8, hs8⟩ := phase_all_z4q8x 18 6 (((15.18968 : ℚ) : ℝ)) (by norm_num [Rat.cast_ofScientific]); obtain ⟨hc9, hs9⟩ := phase_all_z4q8x 18 7 (((15.18968 : ℚ) : ℝ)) (by norm_num [Rat.cast_ofScientific]); obtain ⟨hc10, hs10⟩ := phase_all_z4q8x 18 8 (((15.18968 : ℚ) : ℝ)) (by norm_num [Rat.cast_ofScientific])
    simp only [Matrix.cons_val, Fin.reduceFinMk, Fin.reduceCastSucc, Fin.castSucc_mk, Fin.isValue, Fin.val_mk, Fin.val_ofNat, Fin.val_natCast, Fin.val_zero, Fin.val_one, Nat.cast_ofNat, Nat.reduceAdd, Nat.reduceMod, Matrix.cons_val_zero, Matrix.cons_val_zero', Matrix.cons_val_succ, Matrix.cons_val_succ', Rat.cast_ofScientific] at hc2 hs2 hc3 hs3 hc4 hs4 hc5 hs5 hc6 hs6 hc7 hs7 hc8 hs8 hc9 hs9 hc10 hs10
    constructor <;> dyadic_interval +kernel [prec := 40]
  · simp only [Matrix.cons_val, Fin.reduceFinMk, Fin.reduceCastSucc, Fin.castSucc_mk, Fin.isValue, Fin.val_mk, Fin.val_ofNat, Fin.val_natCast, Fin.val_zero, Fin.val_one, Nat.cast_ofNat, Nat.reduceAdd, Nat.reduceMod, Matrix.cons_val_zero, Matrix.cons_val_zero', Matrix.cons_val_succ, Matrix.cons_val_succ', Rat.cast_ofScientific]
    generalize hBdef : (10 / ((((1 / 2 : ℂ) + ((15.402953 : ℝ) : ℂ) * I)) - 1) + 1 / 2 + (((1 / 2 : ℂ) + ((15.402953 : ℝ) : ℂ) * I)) / 120 - (((1 / 2 : ℂ) + ((15.402953 : ℝ) : ℂ) * I)) * ((((1 / 2 : ℂ) + ((15.402953 : ℝ) : ℂ) * I)) + 1) * ((((1 / 2 : ℂ) + ((15.402953 : ℝ) : ℂ) * I)) + 2) / 720000 + (((1 / 2 : ℂ) + ((15.402953 : ℝ) : ℂ) * I)) * ((((1 / 2 : ℂ) + ((15.402953 : ℝ) : ℂ) * I)) + 1) * ((((1 / 2 : ℂ) + ((15.402953 : ℝ) : ℂ) * I)) + 2) * ((((1 / 2 : ℂ) + ((15.402953 : ℝ) : ℂ) * I)) + 3) * ((((1 / 2 : ℂ) + ((15.402953 : ℝ) : ℂ) * I)) + 4) / 3024000000 - (((1 / 2 : ℂ) + ((15.402953 : ℝ) : ℂ) * I)) * ((((1 / 2 : ℂ) + ((15.402953 : ℝ) : ℂ) * I)) + 1) * ((((1 / 2 : ℂ) + ((15.402953 : ℝ) : ℂ) * I)) + 2) * ((((1 / 2 : ℂ) + ((15.402953 : ℝ) : ℂ) * I)) + 3) * ((((1 / 2 : ℂ) + ((15.402953 : ℝ) : ℂ) * I)) + 4) * ((((1 / 2 : ℂ) + ((15.402953 : ℝ) : ℂ) * I)) + 5) * ((((1 / 2 : ℂ) + ((15.402953 : ℝ) : ℂ) * I)) + 6) / 12096000000000) = B
    generalize hBpdef : (-10 / ((((1 / 2 : ℂ) + ((15.402953 : ℝ) : ℂ) * I)) - 1) ^ 2 + 1 / 120 - (3 * (((1 / 2 : ℂ) + ((15.402953 : ℝ) : ℂ) * I)) ^ 2 + 6 * (((1 / 2 : ℂ) + ((15.402953 : ℝ) : ℂ) * I)) + 2) / 720000 + (5 * (((1 / 2 : ℂ) + ((15.402953 : ℝ) : ℂ) * I)) ^ 4 + 40 * (((1 / 2 : ℂ) + ((15.402953 : ℝ) : ℂ) * I)) ^ 3 + 105 * (((1 / 2 : ℂ) + ((15.402953 : ℝ) : ℂ) * I)) ^ 2 + 100 * (((1 / 2 : ℂ) + ((15.402953 : ℝ) : ℂ) * I)) + 24) / 3024000000 - (7 * (((1 / 2 : ℂ) + ((15.402953 : ℝ) : ℂ) * I)) ^ 6 + 126 * (((1 / 2 : ℂ) + ((15.402953 : ℝ) : ℂ) * I)) ^ 5 + 875 * (((1 / 2 : ℂ) + ((15.402953 : ℝ) : ℂ) * I)) ^ 4 + 2940 * (((1 / 2 : ℂ) + ((15.402953 : ℝ) : ℂ) * I)) ^ 3 + 4872 * (((1 / 2 : ℂ) + ((15.402953 : ℝ) : ℂ) * I)) ^ 2 + 3528 * (((1 / 2 : ℂ) + ((15.402953 : ℝ) : ℂ) * I)) + 720) / 12096000000000) = Bp
    have hB : B.re ∈ Set.Icc (0.48483901 : ℝ) (0.48483902 : ℝ) ∧ B.im ∈ Set.Icc (-0.51501392 : ℝ) (-0.51501391 : ℝ) ∧ Bp.re ∈ Set.Icc (0.05141219 : ℝ) (0.0514122 : ℝ) ∧ Bp.im ∈ Set.Icc (-0.00299148 : ℝ) (-0.00299147 : ℝ) := by
      rw [← hBdef, ← hBpdef]
      refine ⟨?_, ?_, ?_, ?_⟩ <;> norm_num [Complex.div_re, Complex.div_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im, Complex.normSq_apply, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.re_ofNat, Complex.im_ofNat, Complex.one_re, Complex.one_im, Complex.natCast_re, Complex.natCast_im, pow_succ, pow_zero, pow_one, one_mul, mul_one, Set.mem_Icc]
    rw [A_re_trig_z4q8x, A_im_trig_z4q8x, Aderiv_re_trig_z4q8x, Aderiv_im_trig_z4q8x]
    obtain ⟨hc2, hs2⟩ := phase_all_z4q8x 19 0 (((15.402953 : ℚ) : ℝ)) (by norm_num [Rat.cast_ofScientific]); obtain ⟨hc3, hs3⟩ := phase_all_z4q8x 19 1 (((15.402953 : ℚ) : ℝ)) (by norm_num [Rat.cast_ofScientific]); obtain ⟨hc4, hs4⟩ := phase_all_z4q8x 19 2 (((15.402953 : ℚ) : ℝ)) (by norm_num [Rat.cast_ofScientific]); obtain ⟨hc5, hs5⟩ := phase_all_z4q8x 19 3 (((15.402953 : ℚ) : ℝ)) (by norm_num [Rat.cast_ofScientific]); obtain ⟨hc6, hs6⟩ := phase_all_z4q8x 19 4 (((15.402953 : ℚ) : ℝ)) (by norm_num [Rat.cast_ofScientific]); obtain ⟨hc7, hs7⟩ := phase_all_z4q8x 19 5 (((15.402953 : ℚ) : ℝ)) (by norm_num [Rat.cast_ofScientific]); obtain ⟨hc8, hs8⟩ := phase_all_z4q8x 19 6 (((15.402953 : ℚ) : ℝ)) (by norm_num [Rat.cast_ofScientific]); obtain ⟨hc9, hs9⟩ := phase_all_z4q8x 19 7 (((15.402953 : ℚ) : ℝ)) (by norm_num [Rat.cast_ofScientific]); obtain ⟨hc10, hs10⟩ := phase_all_z4q8x 19 8 (((15.402953 : ℚ) : ℝ)) (by norm_num [Rat.cast_ofScientific])
    simp only [Matrix.cons_val, Fin.reduceFinMk, Fin.reduceCastSucc, Fin.castSucc_mk, Fin.isValue, Fin.val_mk, Fin.val_ofNat, Fin.val_natCast, Fin.val_zero, Fin.val_one, Nat.cast_ofNat, Nat.reduceAdd, Nat.reduceMod, Matrix.cons_val_zero, Matrix.cons_val_zero', Matrix.cons_val_succ, Matrix.cons_val_succ', Rat.cast_ofScientific] at hc2 hs2 hc3 hs3 hc4 hs4 hc5 hs5 hc6 hs6 hc7 hs7 hc8 hs8 hc9 hs9 hc10 hs10
    constructor <;> dyadic_interval +kernel [prec := 40]
  · simp only [Matrix.cons_val, Fin.reduceFinMk, Fin.reduceCastSucc, Fin.castSucc_mk, Fin.isValue, Fin.val_mk, Fin.val_ofNat, Fin.val_natCast, Fin.val_zero, Fin.val_one, Nat.cast_ofNat, Nat.reduceAdd, Nat.reduceMod, Matrix.cons_val_zero, Matrix.cons_val_zero', Matrix.cons_val_succ, Matrix.cons_val_succ', Rat.cast_ofScientific]
    generalize hBdef : (10 / ((((1 / 2 : ℂ) + ((15.638771 : ℝ) : ℂ) * I)) - 1) + 1 / 2 + (((1 / 2 : ℂ) + ((15.638771 : ℝ) : ℂ) * I)) / 120 - (((1 / 2 : ℂ) + ((15.638771 : ℝ) : ℂ) * I)) * ((((1 / 2 : ℂ) + ((15.638771 : ℝ) : ℂ) * I)) + 1) * ((((1 / 2 : ℂ) + ((15.638771 : ℝ) : ℂ) * I)) + 2) / 720000 + (((1 / 2 : ℂ) + ((15.638771 : ℝ) : ℂ) * I)) * ((((1 / 2 : ℂ) + ((15.638771 : ℝ) : ℂ) * I)) + 1) * ((((1 / 2 : ℂ) + ((15.638771 : ℝ) : ℂ) * I)) + 2) * ((((1 / 2 : ℂ) + ((15.638771 : ℝ) : ℂ) * I)) + 3) * ((((1 / 2 : ℂ) + ((15.638771 : ℝ) : ℂ) * I)) + 4) / 3024000000 - (((1 / 2 : ℂ) + ((15.638771 : ℝ) : ℂ) * I)) * ((((1 / 2 : ℂ) + ((15.638771 : ℝ) : ℂ) * I)) + 1) * ((((1 / 2 : ℂ) + ((15.638771 : ℝ) : ℂ) * I)) + 2) * ((((1 / 2 : ℂ) + ((15.638771 : ℝ) : ℂ) * I)) + 3) * ((((1 / 2 : ℂ) + ((15.638771 : ℝ) : ℂ) * I)) + 4) * ((((1 / 2 : ℂ) + ((15.638771 : ℝ) : ℂ) * I)) + 5) * ((((1 / 2 : ℂ) + ((15.638771 : ℝ) : ℂ) * I)) + 6) / 12096000000000) = B
    generalize hBpdef : (-10 / ((((1 / 2 : ℂ) + ((15.638771 : ℝ) : ℂ) * I)) - 1) ^ 2 + 1 / 120 - (3 * (((1 / 2 : ℂ) + ((15.638771 : ℝ) : ℂ) * I)) ^ 2 + 6 * (((1 / 2 : ℂ) + ((15.638771 : ℝ) : ℂ) * I)) + 2) / 720000 + (5 * (((1 / 2 : ℂ) + ((15.638771 : ℝ) : ℂ) * I)) ^ 4 + 40 * (((1 / 2 : ℂ) + ((15.638771 : ℝ) : ℂ) * I)) ^ 3 + 105 * (((1 / 2 : ℂ) + ((15.638771 : ℝ) : ℂ) * I)) ^ 2 + 100 * (((1 / 2 : ℂ) + ((15.638771 : ℝ) : ℂ) * I)) + 24) / 3024000000 - (7 * (((1 / 2 : ℂ) + ((15.638771 : ℝ) : ℂ) * I)) ^ 6 + 126 * (((1 / 2 : ℂ) + ((15.638771 : ℝ) : ℂ) * I)) ^ 5 + 875 * (((1 / 2 : ℂ) + ((15.638771 : ℝ) : ℂ) * I)) ^ 4 + 2940 * (((1 / 2 : ℂ) + ((15.638771 : ℝ) : ℂ) * I)) ^ 3 + 4872 * (((1 / 2 : ℂ) + ((15.638771 : ℝ) : ℂ) * I)) ^ 2 + 3528 * (((1 / 2 : ℂ) + ((15.638771 : ℝ) : ℂ) * I)) + 720) / 12096000000000) = Bp
    have hB : B.re ∈ Set.Icc (0.48553075 : ℝ) (0.48553076 : ℝ) ∧ B.im ∈ Set.Icc (-0.50303468 : ℝ) (-0.50303467 : ℝ) ∧ Bp.re ∈ Set.Icc (0.05019476 : ℝ) (0.05019477 : ℝ) ∧ Bp.im ∈ Set.Icc (-0.00287648 : ℝ) (-0.00287647 : ℝ) := by
      rw [← hBdef, ← hBpdef]
      refine ⟨?_, ?_, ?_, ?_⟩ <;> norm_num [Complex.div_re, Complex.div_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im, Complex.normSq_apply, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.re_ofNat, Complex.im_ofNat, Complex.one_re, Complex.one_im, Complex.natCast_re, Complex.natCast_im, pow_succ, pow_zero, pow_one, one_mul, mul_one, Set.mem_Icc]
    rw [A_re_trig_z4q8x, A_im_trig_z4q8x, Aderiv_re_trig_z4q8x, Aderiv_im_trig_z4q8x]
    obtain ⟨hc2, hs2⟩ := phase_all_z4q8x 20 0 (((15.638771 : ℚ) : ℝ)) (by norm_num [Rat.cast_ofScientific]); obtain ⟨hc3, hs3⟩ := phase_all_z4q8x 20 1 (((15.638771 : ℚ) : ℝ)) (by norm_num [Rat.cast_ofScientific]); obtain ⟨hc4, hs4⟩ := phase_all_z4q8x 20 2 (((15.638771 : ℚ) : ℝ)) (by norm_num [Rat.cast_ofScientific]); obtain ⟨hc5, hs5⟩ := phase_all_z4q8x 20 3 (((15.638771 : ℚ) : ℝ)) (by norm_num [Rat.cast_ofScientific]); obtain ⟨hc6, hs6⟩ := phase_all_z4q8x 20 4 (((15.638771 : ℚ) : ℝ)) (by norm_num [Rat.cast_ofScientific]); obtain ⟨hc7, hs7⟩ := phase_all_z4q8x 20 5 (((15.638771 : ℚ) : ℝ)) (by norm_num [Rat.cast_ofScientific]); obtain ⟨hc8, hs8⟩ := phase_all_z4q8x 20 6 (((15.638771 : ℚ) : ℝ)) (by norm_num [Rat.cast_ofScientific]); obtain ⟨hc9, hs9⟩ := phase_all_z4q8x 20 7 (((15.638771 : ℚ) : ℝ)) (by norm_num [Rat.cast_ofScientific]); obtain ⟨hc10, hs10⟩ := phase_all_z4q8x 20 8 (((15.638771 : ℚ) : ℝ)) (by norm_num [Rat.cast_ofScientific])
    simp only [Matrix.cons_val, Fin.reduceFinMk, Fin.reduceCastSucc, Fin.castSucc_mk, Fin.isValue, Fin.val_mk, Fin.val_ofNat, Fin.val_natCast, Fin.val_zero, Fin.val_one, Nat.cast_ofNat, Nat.reduceAdd, Nat.reduceMod, Matrix.cons_val_zero, Matrix.cons_val_zero', Matrix.cons_val_succ, Matrix.cons_val_succ', Rat.cast_ofScientific] at hc2 hs2 hc3 hs3 hc4 hs4 hc5 hs5 hc6 hs6 hc7 hs7 hc8 hs8 hc9 hs9 hc10 hs10
    constructor <;> dyadic_interval +kernel [prec := 40]
  · simp only [Matrix.cons_val, Fin.reduceFinMk, Fin.reduceCastSucc, Fin.castSucc_mk, Fin.isValue, Fin.val_mk, Fin.val_ofNat, Fin.val_natCast, Fin.val_zero, Fin.val_one, Nat.cast_ofNat, Nat.reduceAdd, Nat.reduceMod, Matrix.cons_val_zero, Matrix.cons_val_zero', Matrix.cons_val_succ, Matrix.cons_val_succ', Rat.cast_ofScientific]
    generalize hBdef : (10 / ((((1 / 2 : ℂ) + ((15.896827 : ℝ) : ℂ) * I)) - 1) + 1 / 2 + (((1 / 2 : ℂ) + ((15.896827 : ℝ) : ℂ) * I)) / 120 - (((1 / 2 : ℂ) + ((15.896827 : ℝ) : ℂ) * I)) * ((((1 / 2 : ℂ) + ((15.896827 : ℝ) : ℂ) * I)) + 1) * ((((1 / 2 : ℂ) + ((15.896827 : ℝ) : ℂ) * I)) + 2) / 720000 + (((1 / 2 : ℂ) + ((15.896827 : ℝ) : ℂ) * I)) * ((((1 / 2 : ℂ) + ((15.896827 : ℝ) : ℂ) * I)) + 1) * ((((1 / 2 : ℂ) + ((15.896827 : ℝ) : ℂ) * I)) + 2) * ((((1 / 2 : ℂ) + ((15.896827 : ℝ) : ℂ) * I)) + 3) * ((((1 / 2 : ℂ) + ((15.896827 : ℝ) : ℂ) * I)) + 4) / 3024000000 - (((1 / 2 : ℂ) + ((15.896827 : ℝ) : ℂ) * I)) * ((((1 / 2 : ℂ) + ((15.896827 : ℝ) : ℂ) * I)) + 1) * ((((1 / 2 : ℂ) + ((15.896827 : ℝ) : ℂ) * I)) + 2) * ((((1 / 2 : ℂ) + ((15.896827 : ℝ) : ℂ) * I)) + 3) * ((((1 / 2 : ℂ) + ((15.896827 : ℝ) : ℂ) * I)) + 4) * ((((1 / 2 : ℂ) + ((15.896827 : ℝ) : ℂ) * I)) + 5) * ((((1 / 2 : ℂ) + ((15.896827 : ℝ) : ℂ) * I)) + 6) / 12096000000000) = B
    generalize hBpdef : (-10 / ((((1 / 2 : ℂ) + ((15.896827 : ℝ) : ℂ) * I)) - 1) ^ 2 + 1 / 120 - (3 * (((1 / 2 : ℂ) + ((15.896827 : ℝ) : ℂ) * I)) ^ 2 + 6 * (((1 / 2 : ℂ) + ((15.896827 : ℝ) : ℂ) * I)) + 2) / 720000 + (5 * (((1 / 2 : ℂ) + ((15.896827 : ℝ) : ℂ) * I)) ^ 4 + 40 * (((1 / 2 : ℂ) + ((15.896827 : ℝ) : ℂ) * I)) ^ 3 + 105 * (((1 / 2 : ℂ) + ((15.896827 : ℝ) : ℂ) * I)) ^ 2 + 100 * (((1 / 2 : ℂ) + ((15.896827 : ℝ) : ℂ) * I)) + 24) / 3024000000 - (7 * (((1 / 2 : ℂ) + ((15.896827 : ℝ) : ℂ) * I)) ^ 6 + 126 * (((1 / 2 : ℂ) + ((15.896827 : ℝ) : ℂ) * I)) ^ 5 + 875 * (((1 / 2 : ℂ) + ((15.896827 : ℝ) : ℂ) * I)) ^ 4 + 2940 * (((1 / 2 : ℂ) + ((15.896827 : ℝ) : ℂ) * I)) ^ 3 + 4872 * (((1 / 2 : ℂ) + ((15.896827 : ℝ) : ℂ) * I)) ^ 2 + 3528 * (((1 / 2 : ℂ) + ((15.896827 : ℝ) : ℂ) * I)) + 720) / 12096000000000) = Bp
    have hB : B.re ∈ Set.Icc (0.48625769 : ℝ) (0.4862577 : ℝ) ∧ B.im ∈ Set.Icc (-0.49024665 : ℝ) (-0.49024664 : ℝ) ∧ Bp.re ∈ Set.Icc (0.04892659 : ℝ) (0.0489266 : ℝ) ∧ Bp.im ∈ Set.Icc (-0.00275891 : ℝ) (-0.0027589 : ℝ) := by
      rw [← hBdef, ← hBpdef]
      refine ⟨?_, ?_, ?_, ?_⟩ <;> norm_num [Complex.div_re, Complex.div_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im, Complex.normSq_apply, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.re_ofNat, Complex.im_ofNat, Complex.one_re, Complex.one_im, Complex.natCast_re, Complex.natCast_im, pow_succ, pow_zero, pow_one, one_mul, mul_one, Set.mem_Icc]
    rw [A_re_trig_z4q8x, A_im_trig_z4q8x, Aderiv_re_trig_z4q8x, Aderiv_im_trig_z4q8x]
    obtain ⟨hc2, hs2⟩ := phase_all_z4q8x 21 0 (((15.896827 : ℚ) : ℝ)) (by norm_num [Rat.cast_ofScientific]); obtain ⟨hc3, hs3⟩ := phase_all_z4q8x 21 1 (((15.896827 : ℚ) : ℝ)) (by norm_num [Rat.cast_ofScientific]); obtain ⟨hc4, hs4⟩ := phase_all_z4q8x 21 2 (((15.896827 : ℚ) : ℝ)) (by norm_num [Rat.cast_ofScientific]); obtain ⟨hc5, hs5⟩ := phase_all_z4q8x 21 3 (((15.896827 : ℚ) : ℝ)) (by norm_num [Rat.cast_ofScientific]); obtain ⟨hc6, hs6⟩ := phase_all_z4q8x 21 4 (((15.896827 : ℚ) : ℝ)) (by norm_num [Rat.cast_ofScientific]); obtain ⟨hc7, hs7⟩ := phase_all_z4q8x 21 5 (((15.896827 : ℚ) : ℝ)) (by norm_num [Rat.cast_ofScientific]); obtain ⟨hc8, hs8⟩ := phase_all_z4q8x 21 6 (((15.896827 : ℚ) : ℝ)) (by norm_num [Rat.cast_ofScientific]); obtain ⟨hc9, hs9⟩ := phase_all_z4q8x 21 7 (((15.896827 : ℚ) : ℝ)) (by norm_num [Rat.cast_ofScientific]); obtain ⟨hc10, hs10⟩ := phase_all_z4q8x 21 8 (((15.896827 : ℚ) : ℝ)) (by norm_num [Rat.cast_ofScientific])
    simp only [Matrix.cons_val, Fin.reduceFinMk, Fin.reduceCastSucc, Fin.castSucc_mk, Fin.isValue, Fin.val_mk, Fin.val_ofNat, Fin.val_natCast, Fin.val_zero, Fin.val_one, Nat.cast_ofNat, Nat.reduceAdd, Nat.reduceMod, Matrix.cons_val_zero, Matrix.cons_val_zero', Matrix.cons_val_succ, Matrix.cons_val_succ', Rat.cast_ofScientific] at hc2 hs2 hc3 hs3 hc4 hs4 hc5 hs5 hc6 hs6 hc7 hs7 hc8 hs8 hc9 hs9 hc10 hs10
    constructor <;> dyadic_interval +kernel [prec := 40]
  · simp only [Matrix.cons_val, Fin.reduceFinMk, Fin.reduceCastSucc, Fin.castSucc_mk, Fin.isValue, Fin.val_mk, Fin.val_ofNat, Fin.val_natCast, Fin.val_zero, Fin.val_one, Nat.cast_ofNat, Nat.reduceAdd, Nat.reduceMod, Matrix.cons_val_zero, Matrix.cons_val_zero', Matrix.cons_val_succ, Matrix.cons_val_succ', Rat.cast_ofScientific]
    generalize hBdef : (10 / ((((1 / 2 : ℂ) + ((16.176375 : ℝ) : ℂ) * I)) - 1) + 1 / 2 + (((1 / 2 : ℂ) + ((16.176375 : ℝ) : ℂ) * I)) / 120 - (((1 / 2 : ℂ) + ((16.176375 : ℝ) : ℂ) * I)) * ((((1 / 2 : ℂ) + ((16.176375 : ℝ) : ℂ) * I)) + 1) * ((((1 / 2 : ℂ) + ((16.176375 : ℝ) : ℂ) * I)) + 2) / 720000 + (((1 / 2 : ℂ) + ((16.176375 : ℝ) : ℂ) * I)) * ((((1 / 2 : ℂ) + ((16.176375 : ℝ) : ℂ) * I)) + 1) * ((((1 / 2 : ℂ) + ((16.176375 : ℝ) : ℂ) * I)) + 2) * ((((1 / 2 : ℂ) + ((16.176375 : ℝ) : ℂ) * I)) + 3) * ((((1 / 2 : ℂ) + ((16.176375 : ℝ) : ℂ) * I)) + 4) / 3024000000 - (((1 / 2 : ℂ) + ((16.176375 : ℝ) : ℂ) * I)) * ((((1 / 2 : ℂ) + ((16.176375 : ℝ) : ℂ) * I)) + 1) * ((((1 / 2 : ℂ) + ((16.176375 : ℝ) : ℂ) * I)) + 2) * ((((1 / 2 : ℂ) + ((16.176375 : ℝ) : ℂ) * I)) + 3) * ((((1 / 2 : ℂ) + ((16.176375 : ℝ) : ℂ) * I)) + 4) * ((((1 / 2 : ℂ) + ((16.176375 : ℝ) : ℂ) * I)) + 5) * ((((1 / 2 : ℂ) + ((16.176375 : ℝ) : ℂ) * I)) + 6) / 12096000000000) = B
    generalize hBpdef : (-10 / ((((1 / 2 : ℂ) + ((16.176375 : ℝ) : ℂ) * I)) - 1) ^ 2 + 1 / 120 - (3 * (((1 / 2 : ℂ) + ((16.176375 : ℝ) : ℂ) * I)) ^ 2 + 6 * (((1 / 2 : ℂ) + ((16.176375 : ℝ) : ℂ) * I)) + 2) / 720000 + (5 * (((1 / 2 : ℂ) + ((16.176375 : ℝ) : ℂ) * I)) ^ 4 + 40 * (((1 / 2 : ℂ) + ((16.176375 : ℝ) : ℂ) * I)) ^ 3 + 105 * (((1 / 2 : ℂ) + ((16.176375 : ℝ) : ℂ) * I)) ^ 2 + 100 * (((1 / 2 : ℂ) + ((16.176375 : ℝ) : ℂ) * I)) + 24) / 3024000000 - (7 * (((1 / 2 : ℂ) + ((16.176375 : ℝ) : ℂ) * I)) ^ 6 + 126 * (((1 / 2 : ℂ) + ((16.176375 : ℝ) : ℂ) * I)) ^ 5 + 875 * (((1 / 2 : ℂ) + ((16.176375 : ℝ) : ℂ) * I)) ^ 4 + 2940 * (((1 / 2 : ℂ) + ((16.176375 : ℝ) : ℂ) * I)) ^ 3 + 4872 * (((1 / 2 : ℂ) + ((16.176375 : ℝ) : ℂ) * I)) ^ 2 + 3528 * (((1 / 2 : ℂ) + ((16.176375 : ℝ) : ℂ) * I)) + 720) / 12096000000000) = Bp
    have hB : B.re ∈ Set.Icc (0.48701218 : ℝ) (0.48701219 : ℝ) ∧ B.im ∈ Set.Icc (-0.47675309 : ℝ) (-0.47675308 : ℝ) ∧ Bp.re ∈ Set.Icc (0.04762367 : ℝ) (0.04762368 : ℝ) ∧ Bp.im ∈ Set.Icc (-0.00264056 : ℝ) (-0.00264055 : ℝ) := by
      rw [← hBdef, ← hBpdef]
      refine ⟨?_, ?_, ?_, ?_⟩ <;> norm_num [Complex.div_re, Complex.div_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im, Complex.normSq_apply, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.re_ofNat, Complex.im_ofNat, Complex.one_re, Complex.one_im, Complex.natCast_re, Complex.natCast_im, pow_succ, pow_zero, pow_one, one_mul, mul_one, Set.mem_Icc]
    rw [A_re_trig_z4q8x, A_im_trig_z4q8x, Aderiv_re_trig_z4q8x, Aderiv_im_trig_z4q8x]
    obtain ⟨hc2, hs2⟩ := phase_all_z4q8x 22 0 (((16.176375 : ℚ) : ℝ)) (by norm_num [Rat.cast_ofScientific]); obtain ⟨hc3, hs3⟩ := phase_all_z4q8x 22 1 (((16.176375 : ℚ) : ℝ)) (by norm_num [Rat.cast_ofScientific]); obtain ⟨hc4, hs4⟩ := phase_all_z4q8x 22 2 (((16.176375 : ℚ) : ℝ)) (by norm_num [Rat.cast_ofScientific]); obtain ⟨hc5, hs5⟩ := phase_all_z4q8x 22 3 (((16.176375 : ℚ) : ℝ)) (by norm_num [Rat.cast_ofScientific]); obtain ⟨hc6, hs6⟩ := phase_all_z4q8x 22 4 (((16.176375 : ℚ) : ℝ)) (by norm_num [Rat.cast_ofScientific]); obtain ⟨hc7, hs7⟩ := phase_all_z4q8x 22 5 (((16.176375 : ℚ) : ℝ)) (by norm_num [Rat.cast_ofScientific]); obtain ⟨hc8, hs8⟩ := phase_all_z4q8x 22 6 (((16.176375 : ℚ) : ℝ)) (by norm_num [Rat.cast_ofScientific]); obtain ⟨hc9, hs9⟩ := phase_all_z4q8x 22 7 (((16.176375 : ℚ) : ℝ)) (by norm_num [Rat.cast_ofScientific]); obtain ⟨hc10, hs10⟩ := phase_all_z4q8x 22 8 (((16.176375 : ℚ) : ℝ)) (by norm_num [Rat.cast_ofScientific])
    simp only [Matrix.cons_val, Fin.reduceFinMk, Fin.reduceCastSucc, Fin.castSucc_mk, Fin.isValue, Fin.val_mk, Fin.val_ofNat, Fin.val_natCast, Fin.val_zero, Fin.val_one, Nat.cast_ofNat, Nat.reduceAdd, Nat.reduceMod, Matrix.cons_val_zero, Matrix.cons_val_zero', Matrix.cons_val_succ, Matrix.cons_val_succ', Rat.cast_ofScientific] at hc2 hs2 hc3 hs3 hc4 hs4 hc5 hs5 hc6 hs6 hc7 hs7 hc8 hs8 hc9 hs9 hc10 hs10
    constructor <;> dyadic_interval +kernel [prec := 40]
  · simp only [Matrix.cons_val, Fin.reduceFinMk, Fin.reduceCastSucc, Fin.castSucc_mk, Fin.isValue, Fin.val_mk, Fin.val_ofNat, Fin.val_natCast, Fin.val_zero, Fin.val_one, Nat.cast_ofNat, Nat.reduceAdd, Nat.reduceMod, Matrix.cons_val_zero, Matrix.cons_val_zero', Matrix.cons_val_succ, Matrix.cons_val_succ', Rat.cast_ofScientific]
    generalize hBdef : (10 / ((((1 / 2 : ℂ) + ((16.476122 : ℝ) : ℂ) * I)) - 1) + 1 / 2 + (((1 / 2 : ℂ) + ((16.476122 : ℝ) : ℂ) * I)) / 120 - (((1 / 2 : ℂ) + ((16.476122 : ℝ) : ℂ) * I)) * ((((1 / 2 : ℂ) + ((16.476122 : ℝ) : ℂ) * I)) + 1) * ((((1 / 2 : ℂ) + ((16.476122 : ℝ) : ℂ) * I)) + 2) / 720000 + (((1 / 2 : ℂ) + ((16.476122 : ℝ) : ℂ) * I)) * ((((1 / 2 : ℂ) + ((16.476122 : ℝ) : ℂ) * I)) + 1) * ((((1 / 2 : ℂ) + ((16.476122 : ℝ) : ℂ) * I)) + 2) * ((((1 / 2 : ℂ) + ((16.476122 : ℝ) : ℂ) * I)) + 3) * ((((1 / 2 : ℂ) + ((16.476122 : ℝ) : ℂ) * I)) + 4) / 3024000000 - (((1 / 2 : ℂ) + ((16.476122 : ℝ) : ℂ) * I)) * ((((1 / 2 : ℂ) + ((16.476122 : ℝ) : ℂ) * I)) + 1) * ((((1 / 2 : ℂ) + ((16.476122 : ℝ) : ℂ) * I)) + 2) * ((((1 / 2 : ℂ) + ((16.476122 : ℝ) : ℂ) * I)) + 3) * ((((1 / 2 : ℂ) + ((16.476122 : ℝ) : ℂ) * I)) + 4) * ((((1 / 2 : ℂ) + ((16.476122 : ℝ) : ℂ) * I)) + 5) * ((((1 / 2 : ℂ) + ((16.476122 : ℝ) : ℂ) * I)) + 6) / 12096000000000) = B
    generalize hBpdef : (-10 / ((((1 / 2 : ℂ) + ((16.476122 : ℝ) : ℂ) * I)) - 1) ^ 2 + 1 / 120 - (3 * (((1 / 2 : ℂ) + ((16.476122 : ℝ) : ℂ) * I)) ^ 2 + 6 * (((1 / 2 : ℂ) + ((16.476122 : ℝ) : ℂ) * I)) + 2) / 720000 + (5 * (((1 / 2 : ℂ) + ((16.476122 : ℝ) : ℂ) * I)) ^ 4 + 40 * (((1 / 2 : ℂ) + ((16.476122 : ℝ) : ℂ) * I)) ^ 3 + 105 * (((1 / 2 : ℂ) + ((16.476122 : ℝ) : ℂ) * I)) ^ 2 + 100 * (((1 / 2 : ℂ) + ((16.476122 : ℝ) : ℂ) * I)) + 24) / 3024000000 - (7 * (((1 / 2 : ℂ) + ((16.476122 : ℝ) : ℂ) * I)) ^ 6 + 126 * (((1 / 2 : ℂ) + ((16.476122 : ℝ) : ℂ) * I)) ^ 5 + 875 * (((1 / 2 : ℂ) + ((16.476122 : ℝ) : ℂ) * I)) ^ 4 + 2940 * (((1 / 2 : ℂ) + ((16.476122 : ℝ) : ℂ) * I)) ^ 3 + 4872 * (((1 / 2 : ℂ) + ((16.476122 : ℝ) : ℂ) * I)) ^ 2 + 3528 * (((1 / 2 : ℂ) + ((16.476122 : ℝ) : ℂ) * I)) + 720) / 12096000000000) = Bp
    have hB : B.re ∈ Set.Icc (0.48778586 : ℝ) (0.48778587 : ℝ) ∧ B.im ∈ Set.Icc (-0.46267786 : ℝ) (-0.46267785 : ℝ) ∧ Bp.re ∈ Set.Icc (0.04630311 : ℝ) (0.04630312 : ℝ) ∧ Bp.im ∈ Set.Icc (-0.00252323 : ℝ) (-0.00252322 : ℝ) := by
      rw [← hBdef, ← hBpdef]
      refine ⟨?_, ?_, ?_, ?_⟩ <;> norm_num [Complex.div_re, Complex.div_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im, Complex.normSq_apply, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.re_ofNat, Complex.im_ofNat, Complex.one_re, Complex.one_im, Complex.natCast_re, Complex.natCast_im, pow_succ, pow_zero, pow_one, one_mul, mul_one, Set.mem_Icc]
    rw [A_re_trig_z4q8x, A_im_trig_z4q8x, Aderiv_re_trig_z4q8x, Aderiv_im_trig_z4q8x]
    obtain ⟨hc2, hs2⟩ := phase_all_z4q8x 23 0 (((16.476122 : ℚ) : ℝ)) (by norm_num [Rat.cast_ofScientific]); obtain ⟨hc3, hs3⟩ := phase_all_z4q8x 23 1 (((16.476122 : ℚ) : ℝ)) (by norm_num [Rat.cast_ofScientific]); obtain ⟨hc4, hs4⟩ := phase_all_z4q8x 23 2 (((16.476122 : ℚ) : ℝ)) (by norm_num [Rat.cast_ofScientific]); obtain ⟨hc5, hs5⟩ := phase_all_z4q8x 23 3 (((16.476122 : ℚ) : ℝ)) (by norm_num [Rat.cast_ofScientific]); obtain ⟨hc6, hs6⟩ := phase_all_z4q8x 23 4 (((16.476122 : ℚ) : ℝ)) (by norm_num [Rat.cast_ofScientific]); obtain ⟨hc7, hs7⟩ := phase_all_z4q8x 23 5 (((16.476122 : ℚ) : ℝ)) (by norm_num [Rat.cast_ofScientific]); obtain ⟨hc8, hs8⟩ := phase_all_z4q8x 23 6 (((16.476122 : ℚ) : ℝ)) (by norm_num [Rat.cast_ofScientific]); obtain ⟨hc9, hs9⟩ := phase_all_z4q8x 23 7 (((16.476122 : ℚ) : ℝ)) (by norm_num [Rat.cast_ofScientific]); obtain ⟨hc10, hs10⟩ := phase_all_z4q8x 23 8 (((16.476122 : ℚ) : ℝ)) (by norm_num [Rat.cast_ofScientific])
    simp only [Matrix.cons_val, Fin.reduceFinMk, Fin.reduceCastSucc, Fin.castSucc_mk, Fin.isValue, Fin.val_mk, Fin.val_ofNat, Fin.val_natCast, Fin.val_zero, Fin.val_one, Nat.cast_ofNat, Nat.reduceAdd, Nat.reduceMod, Matrix.cons_val_zero, Matrix.cons_val_zero', Matrix.cons_val_succ, Matrix.cons_val_succ', Rat.cast_ofScientific] at hc2 hs2 hc3 hs3 hc4 hs4 hc5 hs5 hc6 hs6 hc7 hs7 hc8 hs8 hc9 hs9 hc10 hs10
    constructor <;> dyadic_interval +kernel [prec := 40]
  · simp only [Matrix.cons_val, Fin.reduceFinMk, Fin.reduceCastSucc, Fin.castSucc_mk, Fin.isValue, Fin.val_mk, Fin.val_ofNat, Fin.val_natCast, Fin.val_zero, Fin.val_one, Nat.cast_ofNat, Nat.reduceAdd, Nat.reduceMod, Matrix.cons_val_zero, Matrix.cons_val_zero', Matrix.cons_val_succ, Matrix.cons_val_succ', Rat.cast_ofScientific]
    generalize hBdef : (10 / ((((1 / 2 : ℂ) + ((16.794125 : ℝ) : ℂ) * I)) - 1) + 1 / 2 + (((1 / 2 : ℂ) + ((16.794125 : ℝ) : ℂ) * I)) / 120 - (((1 / 2 : ℂ) + ((16.794125 : ℝ) : ℂ) * I)) * ((((1 / 2 : ℂ) + ((16.794125 : ℝ) : ℂ) * I)) + 1) * ((((1 / 2 : ℂ) + ((16.794125 : ℝ) : ℂ) * I)) + 2) / 720000 + (((1 / 2 : ℂ) + ((16.794125 : ℝ) : ℂ) * I)) * ((((1 / 2 : ℂ) + ((16.794125 : ℝ) : ℂ) * I)) + 1) * ((((1 / 2 : ℂ) + ((16.794125 : ℝ) : ℂ) * I)) + 2) * ((((1 / 2 : ℂ) + ((16.794125 : ℝ) : ℂ) * I)) + 3) * ((((1 / 2 : ℂ) + ((16.794125 : ℝ) : ℂ) * I)) + 4) / 3024000000 - (((1 / 2 : ℂ) + ((16.794125 : ℝ) : ℂ) * I)) * ((((1 / 2 : ℂ) + ((16.794125 : ℝ) : ℂ) * I)) + 1) * ((((1 / 2 : ℂ) + ((16.794125 : ℝ) : ℂ) * I)) + 2) * ((((1 / 2 : ℂ) + ((16.794125 : ℝ) : ℂ) * I)) + 3) * ((((1 / 2 : ℂ) + ((16.794125 : ℝ) : ℂ) * I)) + 4) * ((((1 / 2 : ℂ) + ((16.794125 : ℝ) : ℂ) * I)) + 5) * ((((1 / 2 : ℂ) + ((16.794125 : ℝ) : ℂ) * I)) + 6) / 12096000000000) = B
    generalize hBpdef : (-10 / ((((1 / 2 : ℂ) + ((16.794125 : ℝ) : ℂ) * I)) - 1) ^ 2 + 1 / 120 - (3 * (((1 / 2 : ℂ) + ((16.794125 : ℝ) : ℂ) * I)) ^ 2 + 6 * (((1 / 2 : ℂ) + ((16.794125 : ℝ) : ℂ) * I)) + 2) / 720000 + (5 * (((1 / 2 : ℂ) + ((16.794125 : ℝ) : ℂ) * I)) ^ 4 + 40 * (((1 / 2 : ℂ) + ((16.794125 : ℝ) : ℂ) * I)) ^ 3 + 105 * (((1 / 2 : ℂ) + ((16.794125 : ℝ) : ℂ) * I)) ^ 2 + 100 * (((1 / 2 : ℂ) + ((16.794125 : ℝ) : ℂ) * I)) + 24) / 3024000000 - (7 * (((1 / 2 : ℂ) + ((16.794125 : ℝ) : ℂ) * I)) ^ 6 + 126 * (((1 / 2 : ℂ) + ((16.794125 : ℝ) : ℂ) * I)) ^ 5 + 875 * (((1 / 2 : ℂ) + ((16.794125 : ℝ) : ℂ) * I)) ^ 4 + 2940 * (((1 / 2 : ℂ) + ((16.794125 : ℝ) : ℂ) * I)) ^ 3 + 4872 * (((1 / 2 : ℂ) + ((16.794125 : ℝ) : ℂ) * I)) ^ 2 + 3528 * (((1 / 2 : ℂ) + ((16.794125 : ℝ) : ℂ) * I)) + 720) / 12096000000000) = Bp
    have hB : B.re ∈ Set.Icc (0.48856978 : ℝ) (0.48856979 : ℝ) ∧ B.im ∈ Set.Icc (-0.4481654 : ℝ) (-0.44816539 : ℝ) ∧ Bp.re ∈ Set.Icc (0.04498272 : ℝ) (0.04498273 : ℝ) ∧ Bp.im ∈ Set.Icc (-0.00240867 : ℝ) (-0.00240866 : ℝ) := by
      rw [← hBdef, ← hBpdef]
      refine ⟨?_, ?_, ?_, ?_⟩ <;> norm_num [Complex.div_re, Complex.div_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im, Complex.normSq_apply, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.re_ofNat, Complex.im_ofNat, Complex.one_re, Complex.one_im, Complex.natCast_re, Complex.natCast_im, pow_succ, pow_zero, pow_one, one_mul, mul_one, Set.mem_Icc]
    rw [A_re_trig_z4q8x, A_im_trig_z4q8x, Aderiv_re_trig_z4q8x, Aderiv_im_trig_z4q8x]
    obtain ⟨hc2, hs2⟩ := phase_all_z4q8x 24 0 (((16.794125 : ℚ) : ℝ)) (by norm_num [Rat.cast_ofScientific]); obtain ⟨hc3, hs3⟩ := phase_all_z4q8x 24 1 (((16.794125 : ℚ) : ℝ)) (by norm_num [Rat.cast_ofScientific]); obtain ⟨hc4, hs4⟩ := phase_all_z4q8x 24 2 (((16.794125 : ℚ) : ℝ)) (by norm_num [Rat.cast_ofScientific]); obtain ⟨hc5, hs5⟩ := phase_all_z4q8x 24 3 (((16.794125 : ℚ) : ℝ)) (by norm_num [Rat.cast_ofScientific]); obtain ⟨hc6, hs6⟩ := phase_all_z4q8x 24 4 (((16.794125 : ℚ) : ℝ)) (by norm_num [Rat.cast_ofScientific]); obtain ⟨hc7, hs7⟩ := phase_all_z4q8x 24 5 (((16.794125 : ℚ) : ℝ)) (by norm_num [Rat.cast_ofScientific]); obtain ⟨hc8, hs8⟩ := phase_all_z4q8x 24 6 (((16.794125 : ℚ) : ℝ)) (by norm_num [Rat.cast_ofScientific]); obtain ⟨hc9, hs9⟩ := phase_all_z4q8x 24 7 (((16.794125 : ℚ) : ℝ)) (by norm_num [Rat.cast_ofScientific]); obtain ⟨hc10, hs10⟩ := phase_all_z4q8x 24 8 (((16.794125 : ℚ) : ℝ)) (by norm_num [Rat.cast_ofScientific])
    simp only [Matrix.cons_val, Fin.reduceFinMk, Fin.reduceCastSucc, Fin.castSucc_mk, Fin.isValue, Fin.val_mk, Fin.val_ofNat, Fin.val_natCast, Fin.val_zero, Fin.val_one, Nat.cast_ofNat, Nat.reduceAdd, Nat.reduceMod, Matrix.cons_val_zero, Matrix.cons_val_zero', Matrix.cons_val_succ, Matrix.cons_val_succ', Rat.cast_ofScientific] at hc2 hs2 hc3 hs3 hc4 hs4 hc5 hs5 hc6 hs6 hc7 hs7 hc8 hs8 hc9 hs9 hc10 hs10
    constructor <;> dyadic_interval +kernel [prec := 40]
  · simp only [Matrix.cons_val, Fin.reduceFinMk, Fin.reduceCastSucc, Fin.castSucc_mk, Fin.isValue, Fin.val_mk, Fin.val_ofNat, Fin.val_natCast, Fin.val_zero, Fin.val_one, Nat.cast_ofNat, Nat.reduceAdd, Nat.reduceMod, Matrix.cons_val_zero, Matrix.cons_val_zero', Matrix.cons_val_succ, Matrix.cons_val_succ', Rat.cast_ofScientific]
    generalize hBdef : (10 / ((((1 / 2 : ℂ) + ((17.127701 : ℝ) : ℂ) * I)) - 1) + 1 / 2 + (((1 / 2 : ℂ) + ((17.127701 : ℝ) : ℂ) * I)) / 120 - (((1 / 2 : ℂ) + ((17.127701 : ℝ) : ℂ) * I)) * ((((1 / 2 : ℂ) + ((17.127701 : ℝ) : ℂ) * I)) + 1) * ((((1 / 2 : ℂ) + ((17.127701 : ℝ) : ℂ) * I)) + 2) / 720000 + (((1 / 2 : ℂ) + ((17.127701 : ℝ) : ℂ) * I)) * ((((1 / 2 : ℂ) + ((17.127701 : ℝ) : ℂ) * I)) + 1) * ((((1 / 2 : ℂ) + ((17.127701 : ℝ) : ℂ) * I)) + 2) * ((((1 / 2 : ℂ) + ((17.127701 : ℝ) : ℂ) * I)) + 3) * ((((1 / 2 : ℂ) + ((17.127701 : ℝ) : ℂ) * I)) + 4) / 3024000000 - (((1 / 2 : ℂ) + ((17.127701 : ℝ) : ℂ) * I)) * ((((1 / 2 : ℂ) + ((17.127701 : ℝ) : ℂ) * I)) + 1) * ((((1 / 2 : ℂ) + ((17.127701 : ℝ) : ℂ) * I)) + 2) * ((((1 / 2 : ℂ) + ((17.127701 : ℝ) : ℂ) * I)) + 3) * ((((1 / 2 : ℂ) + ((17.127701 : ℝ) : ℂ) * I)) + 4) * ((((1 / 2 : ℂ) + ((17.127701 : ℝ) : ℂ) * I)) + 5) * ((((1 / 2 : ℂ) + ((17.127701 : ℝ) : ℂ) * I)) + 6) / 12096000000000) = B
    generalize hBpdef : (-10 / ((((1 / 2 : ℂ) + ((17.127701 : ℝ) : ℂ) * I)) - 1) ^ 2 + 1 / 120 - (3 * (((1 / 2 : ℂ) + ((17.127701 : ℝ) : ℂ) * I)) ^ 2 + 6 * (((1 / 2 : ℂ) + ((17.127701 : ℝ) : ℂ) * I)) + 2) / 720000 + (5 * (((1 / 2 : ℂ) + ((17.127701 : ℝ) : ℂ) * I)) ^ 4 + 40 * (((1 / 2 : ℂ) + ((17.127701 : ℝ) : ℂ) * I)) ^ 3 + 105 * (((1 / 2 : ℂ) + ((17.127701 : ℝ) : ℂ) * I)) ^ 2 + 100 * (((1 / 2 : ℂ) + ((17.127701 : ℝ) : ℂ) * I)) + 24) / 3024000000 - (7 * (((1 / 2 : ℂ) + ((17.127701 : ℝ) : ℂ) * I)) ^ 6 + 126 * (((1 / 2 : ℂ) + ((17.127701 : ℝ) : ℂ) * I)) ^ 5 + 875 * (((1 / 2 : ℂ) + ((17.127701 : ℝ) : ℂ) * I)) ^ 4 + 2940 * (((1 / 2 : ℂ) + ((17.127701 : ℝ) : ℂ) * I)) ^ 3 + 4872 * (((1 / 2 : ℂ) + ((17.127701 : ℝ) : ℂ) * I)) ^ 2 + 3528 * (((1 / 2 : ℂ) + ((17.127701 : ℝ) : ℂ) * I)) + 720) / 12096000000000) = Bp
    have hB : B.re ∈ Set.Icc (0.4893546 : ℝ) (0.48935461 : ℝ) ∧ B.im ∈ Set.Icc (-0.43337971 : ℝ) (-0.4333797 : ℝ) ∧ Bp.re ∈ Set.Icc (0.04368048 : ℝ) (0.04368049 : ℝ) ∧ Bp.im ∈ Set.Icc (-0.00229852 : ℝ) (-0.00229851 : ℝ) := by
      rw [← hBdef, ← hBpdef]
      refine ⟨?_, ?_, ?_, ?_⟩ <;> norm_num [Complex.div_re, Complex.div_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im, Complex.normSq_apply, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.re_ofNat, Complex.im_ofNat, Complex.one_re, Complex.one_im, Complex.natCast_re, Complex.natCast_im, pow_succ, pow_zero, pow_one, one_mul, mul_one, Set.mem_Icc]
    rw [A_re_trig_z4q8x, A_im_trig_z4q8x, Aderiv_re_trig_z4q8x, Aderiv_im_trig_z4q8x]
    obtain ⟨hc2, hs2⟩ := phase_all_z4q8x 25 0 (((17.127701 : ℚ) : ℝ)) (by norm_num [Rat.cast_ofScientific]); obtain ⟨hc3, hs3⟩ := phase_all_z4q8x 25 1 (((17.127701 : ℚ) : ℝ)) (by norm_num [Rat.cast_ofScientific]); obtain ⟨hc4, hs4⟩ := phase_all_z4q8x 25 2 (((17.127701 : ℚ) : ℝ)) (by norm_num [Rat.cast_ofScientific]); obtain ⟨hc5, hs5⟩ := phase_all_z4q8x 25 3 (((17.127701 : ℚ) : ℝ)) (by norm_num [Rat.cast_ofScientific]); obtain ⟨hc6, hs6⟩ := phase_all_z4q8x 25 4 (((17.127701 : ℚ) : ℝ)) (by norm_num [Rat.cast_ofScientific]); obtain ⟨hc7, hs7⟩ := phase_all_z4q8x 25 5 (((17.127701 : ℚ) : ℝ)) (by norm_num [Rat.cast_ofScientific]); obtain ⟨hc8, hs8⟩ := phase_all_z4q8x 25 6 (((17.127701 : ℚ) : ℝ)) (by norm_num [Rat.cast_ofScientific]); obtain ⟨hc9, hs9⟩ := phase_all_z4q8x 25 7 (((17.127701 : ℚ) : ℝ)) (by norm_num [Rat.cast_ofScientific]); obtain ⟨hc10, hs10⟩ := phase_all_z4q8x 25 8 (((17.127701 : ℚ) : ℝ)) (by norm_num [Rat.cast_ofScientific])
    simp only [Matrix.cons_val, Fin.reduceFinMk, Fin.reduceCastSucc, Fin.castSucc_mk, Fin.isValue, Fin.val_mk, Fin.val_ofNat, Fin.val_natCast, Fin.val_zero, Fin.val_one, Nat.cast_ofNat, Nat.reduceAdd, Nat.reduceMod, Matrix.cons_val_zero, Matrix.cons_val_zero', Matrix.cons_val_succ, Matrix.cons_val_succ', Rat.cast_ofScientific] at hc2 hs2 hc3 hs3 hc4 hs4 hc5 hs5 hc6 hs6 hc7 hs7 hc8 hs8 hc9 hs9 hc10 hs10
    constructor <;> dyadic_interval +kernel [prec := 40]
  · simp only [Matrix.cons_val, Fin.reduceFinMk, Fin.reduceCastSucc, Fin.castSucc_mk, Fin.isValue, Fin.val_mk, Fin.val_ofNat, Fin.val_natCast, Fin.val_zero, Fin.val_one, Nat.cast_ofNat, Nat.reduceAdd, Nat.reduceMod, Matrix.cons_val_zero, Matrix.cons_val_zero', Matrix.cons_val_succ, Matrix.cons_val_succ', Rat.cast_ofScientific]
    generalize hBdef : (10 / ((((1 / 2 : ℂ) + ((17.473374 : ℝ) : ℂ) * I)) - 1) + 1 / 2 + (((1 / 2 : ℂ) + ((17.473374 : ℝ) : ℂ) * I)) / 120 - (((1 / 2 : ℂ) + ((17.473374 : ℝ) : ℂ) * I)) * ((((1 / 2 : ℂ) + ((17.473374 : ℝ) : ℂ) * I)) + 1) * ((((1 / 2 : ℂ) + ((17.473374 : ℝ) : ℂ) * I)) + 2) / 720000 + (((1 / 2 : ℂ) + ((17.473374 : ℝ) : ℂ) * I)) * ((((1 / 2 : ℂ) + ((17.473374 : ℝ) : ℂ) * I)) + 1) * ((((1 / 2 : ℂ) + ((17.473374 : ℝ) : ℂ) * I)) + 2) * ((((1 / 2 : ℂ) + ((17.473374 : ℝ) : ℂ) * I)) + 3) * ((((1 / 2 : ℂ) + ((17.473374 : ℝ) : ℂ) * I)) + 4) / 3024000000 - (((1 / 2 : ℂ) + ((17.473374 : ℝ) : ℂ) * I)) * ((((1 / 2 : ℂ) + ((17.473374 : ℝ) : ℂ) * I)) + 1) * ((((1 / 2 : ℂ) + ((17.473374 : ℝ) : ℂ) * I)) + 2) * ((((1 / 2 : ℂ) + ((17.473374 : ℝ) : ℂ) * I)) + 3) * ((((1 / 2 : ℂ) + ((17.473374 : ℝ) : ℂ) * I)) + 4) * ((((1 / 2 : ℂ) + ((17.473374 : ℝ) : ℂ) * I)) + 5) * ((((1 / 2 : ℂ) + ((17.473374 : ℝ) : ℂ) * I)) + 6) / 12096000000000) = B
    generalize hBpdef : (-10 / ((((1 / 2 : ℂ) + ((17.473374 : ℝ) : ℂ) * I)) - 1) ^ 2 + 1 / 120 - (3 * (((1 / 2 : ℂ) + ((17.473374 : ℝ) : ℂ) * I)) ^ 2 + 6 * (((1 / 2 : ℂ) + ((17.473374 : ℝ) : ℂ) * I)) + 2) / 720000 + (5 * (((1 / 2 : ℂ) + ((17.473374 : ℝ) : ℂ) * I)) ^ 4 + 40 * (((1 / 2 : ℂ) + ((17.473374 : ℝ) : ℂ) * I)) ^ 3 + 105 * (((1 / 2 : ℂ) + ((17.473374 : ℝ) : ℂ) * I)) ^ 2 + 100 * (((1 / 2 : ℂ) + ((17.473374 : ℝ) : ℂ) * I)) + 24) / 3024000000 - (7 * (((1 / 2 : ℂ) + ((17.473374 : ℝ) : ℂ) * I)) ^ 6 + 126 * (((1 / 2 : ℂ) + ((17.473374 : ℝ) : ℂ) * I)) ^ 5 + 875 * (((1 / 2 : ℂ) + ((17.473374 : ℝ) : ℂ) * I)) ^ 4 + 2940 * (((1 / 2 : ℂ) + ((17.473374 : ℝ) : ℂ) * I)) ^ 3 + 4872 * (((1 / 2 : ℂ) + ((17.473374 : ℝ) : ℂ) * I)) ^ 2 + 3528 * (((1 / 2 : ℂ) + ((17.473374 : ℝ) : ℂ) * I)) + 720) / 12096000000000) = Bp
    have hB : B.re ∈ Set.Icc (0.49013084 : ℝ) (0.49013085 : ℝ) ∧ B.im ∈ Set.Icc (-0.41850179 : ℝ) (-0.41850178 : ℝ) ∧ Bp.re ∈ Set.Icc (0.04241393 : ℝ) (0.04241394 : ℝ) ∧ Bp.im ∈ Set.Icc (-0.00219422 : ℝ) (-0.00219421 : ℝ) := by
      rw [← hBdef, ← hBpdef]
      refine ⟨?_, ?_, ?_, ?_⟩ <;> norm_num [Complex.div_re, Complex.div_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im, Complex.normSq_apply, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.re_ofNat, Complex.im_ofNat, Complex.one_re, Complex.one_im, Complex.natCast_re, Complex.natCast_im, pow_succ, pow_zero, pow_one, one_mul, mul_one, Set.mem_Icc]
    rw [A_re_trig_z4q8x, A_im_trig_z4q8x, Aderiv_re_trig_z4q8x, Aderiv_im_trig_z4q8x]
    obtain ⟨hc2, hs2⟩ := phase_all_z4q8x 26 0 (((17.473374 : ℚ) : ℝ)) (by norm_num [Rat.cast_ofScientific]); obtain ⟨hc3, hs3⟩ := phase_all_z4q8x 26 1 (((17.473374 : ℚ) : ℝ)) (by norm_num [Rat.cast_ofScientific]); obtain ⟨hc4, hs4⟩ := phase_all_z4q8x 26 2 (((17.473374 : ℚ) : ℝ)) (by norm_num [Rat.cast_ofScientific]); obtain ⟨hc5, hs5⟩ := phase_all_z4q8x 26 3 (((17.473374 : ℚ) : ℝ)) (by norm_num [Rat.cast_ofScientific]); obtain ⟨hc6, hs6⟩ := phase_all_z4q8x 26 4 (((17.473374 : ℚ) : ℝ)) (by norm_num [Rat.cast_ofScientific]); obtain ⟨hc7, hs7⟩ := phase_all_z4q8x 26 5 (((17.473374 : ℚ) : ℝ)) (by norm_num [Rat.cast_ofScientific]); obtain ⟨hc8, hs8⟩ := phase_all_z4q8x 26 6 (((17.473374 : ℚ) : ℝ)) (by norm_num [Rat.cast_ofScientific]); obtain ⟨hc9, hs9⟩ := phase_all_z4q8x 26 7 (((17.473374 : ℚ) : ℝ)) (by norm_num [Rat.cast_ofScientific]); obtain ⟨hc10, hs10⟩ := phase_all_z4q8x 26 8 (((17.473374 : ℚ) : ℝ)) (by norm_num [Rat.cast_ofScientific])
    simp only [Matrix.cons_val, Fin.reduceFinMk, Fin.reduceCastSucc, Fin.castSucc_mk, Fin.isValue, Fin.val_mk, Fin.val_ofNat, Fin.val_natCast, Fin.val_zero, Fin.val_one, Nat.cast_ofNat, Nat.reduceAdd, Nat.reduceMod, Matrix.cons_val_zero, Matrix.cons_val_zero', Matrix.cons_val_succ, Matrix.cons_val_succ', Rat.cast_ofScientific] at hc2 hs2 hc3 hs3 hc4 hs4 hc5 hs5 hc6 hs6 hc7 hs7 hc8 hs8 hc9 hs9 hc10 hs10
    constructor <;> dyadic_interval +kernel [prec := 40]
  · simp only [Matrix.cons_val, Fin.reduceFinMk, Fin.reduceCastSucc, Fin.castSucc_mk, Fin.isValue, Fin.val_mk, Fin.val_ofNat, Fin.val_natCast, Fin.val_zero, Fin.val_one, Nat.cast_ofNat, Nat.reduceAdd, Nat.reduceMod, Matrix.cons_val_zero, Matrix.cons_val_zero', Matrix.cons_val_succ, Matrix.cons_val_succ', Rat.cast_ofScientific]
    generalize hBdef : (10 / ((((1 / 2 : ℂ) + ((17.826875 : ℝ) : ℂ) * I)) - 1) + 1 / 2 + (((1 / 2 : ℂ) + ((17.826875 : ℝ) : ℂ) * I)) / 120 - (((1 / 2 : ℂ) + ((17.826875 : ℝ) : ℂ) * I)) * ((((1 / 2 : ℂ) + ((17.826875 : ℝ) : ℂ) * I)) + 1) * ((((1 / 2 : ℂ) + ((17.826875 : ℝ) : ℂ) * I)) + 2) / 720000 + (((1 / 2 : ℂ) + ((17.826875 : ℝ) : ℂ) * I)) * ((((1 / 2 : ℂ) + ((17.826875 : ℝ) : ℂ) * I)) + 1) * ((((1 / 2 : ℂ) + ((17.826875 : ℝ) : ℂ) * I)) + 2) * ((((1 / 2 : ℂ) + ((17.826875 : ℝ) : ℂ) * I)) + 3) * ((((1 / 2 : ℂ) + ((17.826875 : ℝ) : ℂ) * I)) + 4) / 3024000000 - (((1 / 2 : ℂ) + ((17.826875 : ℝ) : ℂ) * I)) * ((((1 / 2 : ℂ) + ((17.826875 : ℝ) : ℂ) * I)) + 1) * ((((1 / 2 : ℂ) + ((17.826875 : ℝ) : ℂ) * I)) + 2) * ((((1 / 2 : ℂ) + ((17.826875 : ℝ) : ℂ) * I)) + 3) * ((((1 / 2 : ℂ) + ((17.826875 : ℝ) : ℂ) * I)) + 4) * ((((1 / 2 : ℂ) + ((17.826875 : ℝ) : ℂ) * I)) + 5) * ((((1 / 2 : ℂ) + ((17.826875 : ℝ) : ℂ) * I)) + 6) / 12096000000000) = B
    generalize hBpdef : (-10 / ((((1 / 2 : ℂ) + ((17.826875 : ℝ) : ℂ) * I)) - 1) ^ 2 + 1 / 120 - (3 * (((1 / 2 : ℂ) + ((17.826875 : ℝ) : ℂ) * I)) ^ 2 + 6 * (((1 / 2 : ℂ) + ((17.826875 : ℝ) : ℂ) * I)) + 2) / 720000 + (5 * (((1 / 2 : ℂ) + ((17.826875 : ℝ) : ℂ) * I)) ^ 4 + 40 * (((1 / 2 : ℂ) + ((17.826875 : ℝ) : ℂ) * I)) ^ 3 + 105 * (((1 / 2 : ℂ) + ((17.826875 : ℝ) : ℂ) * I)) ^ 2 + 100 * (((1 / 2 : ℂ) + ((17.826875 : ℝ) : ℂ) * I)) + 24) / 3024000000 - (7 * (((1 / 2 : ℂ) + ((17.826875 : ℝ) : ℂ) * I)) ^ 6 + 126 * (((1 / 2 : ℂ) + ((17.826875 : ℝ) : ℂ) * I)) ^ 5 + 875 * (((1 / 2 : ℂ) + ((17.826875 : ℝ) : ℂ) * I)) ^ 4 + 2940 * (((1 / 2 : ℂ) + ((17.826875 : ℝ) : ℂ) * I)) ^ 3 + 4872 * (((1 / 2 : ℂ) + ((17.826875 : ℝ) : ℂ) * I)) ^ 2 + 3528 * (((1 / 2 : ℂ) + ((17.826875 : ℝ) : ℂ) * I)) + 720) / 12096000000000) = Bp
    have hB : B.re ∈ Set.Icc (0.49088904 : ℝ) (0.49088905 : ℝ) ∧ B.im ∈ Set.Icc (-0.40372539 : ℝ) (-0.40372538 : ℝ) ∧ Bp.re ∈ Set.Icc (0.04119951 : ℝ) (0.04119952 : ℝ) ∧ Bp.im ∈ Set.Icc (-0.002097 : ℝ) (-0.00209699 : ℝ) := by
      rw [← hBdef, ← hBpdef]
      refine ⟨?_, ?_, ?_, ?_⟩ <;> norm_num [Complex.div_re, Complex.div_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im, Complex.normSq_apply, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.re_ofNat, Complex.im_ofNat, Complex.one_re, Complex.one_im, Complex.natCast_re, Complex.natCast_im, pow_succ, pow_zero, pow_one, one_mul, mul_one, Set.mem_Icc]
    rw [A_re_trig_z4q8x, A_im_trig_z4q8x, Aderiv_re_trig_z4q8x, Aderiv_im_trig_z4q8x]
    obtain ⟨hc2, hs2⟩ := phase_all_z4q8x 27 0 (((17.826875 : ℚ) : ℝ)) (by norm_num [Rat.cast_ofScientific]); obtain ⟨hc3, hs3⟩ := phase_all_z4q8x 27 1 (((17.826875 : ℚ) : ℝ)) (by norm_num [Rat.cast_ofScientific]); obtain ⟨hc4, hs4⟩ := phase_all_z4q8x 27 2 (((17.826875 : ℚ) : ℝ)) (by norm_num [Rat.cast_ofScientific]); obtain ⟨hc5, hs5⟩ := phase_all_z4q8x 27 3 (((17.826875 : ℚ) : ℝ)) (by norm_num [Rat.cast_ofScientific]); obtain ⟨hc6, hs6⟩ := phase_all_z4q8x 27 4 (((17.826875 : ℚ) : ℝ)) (by norm_num [Rat.cast_ofScientific]); obtain ⟨hc7, hs7⟩ := phase_all_z4q8x 27 5 (((17.826875 : ℚ) : ℝ)) (by norm_num [Rat.cast_ofScientific]); obtain ⟨hc8, hs8⟩ := phase_all_z4q8x 27 6 (((17.826875 : ℚ) : ℝ)) (by norm_num [Rat.cast_ofScientific]); obtain ⟨hc9, hs9⟩ := phase_all_z4q8x 27 7 (((17.826875 : ℚ) : ℝ)) (by norm_num [Rat.cast_ofScientific]); obtain ⟨hc10, hs10⟩ := phase_all_z4q8x 27 8 (((17.826875 : ℚ) : ℝ)) (by norm_num [Rat.cast_ofScientific])
    simp only [Matrix.cons_val, Fin.reduceFinMk, Fin.reduceCastSucc, Fin.castSucc_mk, Fin.isValue, Fin.val_mk, Fin.val_ofNat, Fin.val_natCast, Fin.val_zero, Fin.val_one, Nat.cast_ofNat, Nat.reduceAdd, Nat.reduceMod, Matrix.cons_val_zero, Matrix.cons_val_zero', Matrix.cons_val_succ, Matrix.cons_val_succ', Rat.cast_ofScientific] at hc2 hs2 hc3 hs3 hc4 hs4 hc5 hs5 hc6 hs6 hc7 hs7 hc8 hs8 hc9 hs9 hc10 hs10
    constructor <;> dyadic_interval +kernel [prec := 40]
  · simp only [Matrix.cons_val, Fin.reduceFinMk, Fin.reduceCastSucc, Fin.castSucc_mk, Fin.isValue, Fin.val_mk, Fin.val_ofNat, Fin.val_natCast, Fin.val_zero, Fin.val_one, Nat.cast_ofNat, Nat.reduceAdd, Nat.reduceMod, Matrix.cons_val_zero, Matrix.cons_val_zero', Matrix.cons_val_succ, Matrix.cons_val_succ', Rat.cast_ofScientific]
    generalize hBdef : (10 / ((((1 / 2 : ℂ) + ((18.183231 : ℝ) : ℂ) * I)) - 1) + 1 / 2 + (((1 / 2 : ℂ) + ((18.183231 : ℝ) : ℂ) * I)) / 120 - (((1 / 2 : ℂ) + ((18.183231 : ℝ) : ℂ) * I)) * ((((1 / 2 : ℂ) + ((18.183231 : ℝ) : ℂ) * I)) + 1) * ((((1 / 2 : ℂ) + ((18.183231 : ℝ) : ℂ) * I)) + 2) / 720000 + (((1 / 2 : ℂ) + ((18.183231 : ℝ) : ℂ) * I)) * ((((1 / 2 : ℂ) + ((18.183231 : ℝ) : ℂ) * I)) + 1) * ((((1 / 2 : ℂ) + ((18.183231 : ℝ) : ℂ) * I)) + 2) * ((((1 / 2 : ℂ) + ((18.183231 : ℝ) : ℂ) * I)) + 3) * ((((1 / 2 : ℂ) + ((18.183231 : ℝ) : ℂ) * I)) + 4) / 3024000000 - (((1 / 2 : ℂ) + ((18.183231 : ℝ) : ℂ) * I)) * ((((1 / 2 : ℂ) + ((18.183231 : ℝ) : ℂ) * I)) + 1) * ((((1 / 2 : ℂ) + ((18.183231 : ℝ) : ℂ) * I)) + 2) * ((((1 / 2 : ℂ) + ((18.183231 : ℝ) : ℂ) * I)) + 3) * ((((1 / 2 : ℂ) + ((18.183231 : ℝ) : ℂ) * I)) + 4) * ((((1 / 2 : ℂ) + ((18.183231 : ℝ) : ℂ) * I)) + 5) * ((((1 / 2 : ℂ) + ((18.183231 : ℝ) : ℂ) * I)) + 6) / 12096000000000) = B
    generalize hBpdef : (-10 / ((((1 / 2 : ℂ) + ((18.183231 : ℝ) : ℂ) * I)) - 1) ^ 2 + 1 / 120 - (3 * (((1 / 2 : ℂ) + ((18.183231 : ℝ) : ℂ) * I)) ^ 2 + 6 * (((1 / 2 : ℂ) + ((18.183231 : ℝ) : ℂ) * I)) + 2) / 720000 + (5 * (((1 / 2 : ℂ) + ((18.183231 : ℝ) : ℂ) * I)) ^ 4 + 40 * (((1 / 2 : ℂ) + ((18.183231 : ℝ) : ℂ) * I)) ^ 3 + 105 * (((1 / 2 : ℂ) + ((18.183231 : ℝ) : ℂ) * I)) ^ 2 + 100 * (((1 / 2 : ℂ) + ((18.183231 : ℝ) : ℂ) * I)) + 24) / 3024000000 - (7 * (((1 / 2 : ℂ) + ((18.183231 : ℝ) : ℂ) * I)) ^ 6 + 126 * (((1 / 2 : ℂ) + ((18.183231 : ℝ) : ℂ) * I)) ^ 5 + 875 * (((1 / 2 : ℂ) + ((18.183231 : ℝ) : ℂ) * I)) ^ 4 + 2940 * (((1 / 2 : ℂ) + ((18.183231 : ℝ) : ℂ) * I)) ^ 3 + 4872 * (((1 / 2 : ℂ) + ((18.183231 : ℝ) : ℂ) * I)) ^ 2 + 3528 * (((1 / 2 : ℂ) + ((18.183231 : ℝ) : ℂ) * I)) + 720) / 12096000000000) = Bp
    have hB : B.re ∈ Set.Icc (0.49162018 : ℝ) (0.49162019 : ℝ) ∧ B.im ∈ Set.Icc (-0.38925037 : ℝ) (-0.38925036 : ℝ) ∧ Bp.re ∈ Set.Icc (0.04005188 : ℝ) (0.04005189 : ℝ) ∧ Bp.im ∈ Set.Icc (-0.0020078 : ℝ) (-0.00200779 : ℝ) := by
      rw [← hBdef, ← hBpdef]
      refine ⟨?_, ?_, ?_, ?_⟩ <;> norm_num [Complex.div_re, Complex.div_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im, Complex.normSq_apply, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.re_ofNat, Complex.im_ofNat, Complex.one_re, Complex.one_im, Complex.natCast_re, Complex.natCast_im, pow_succ, pow_zero, pow_one, one_mul, mul_one, Set.mem_Icc]
    rw [A_re_trig_z4q8x, A_im_trig_z4q8x, Aderiv_re_trig_z4q8x, Aderiv_im_trig_z4q8x]
    obtain ⟨hc2, hs2⟩ := phase_all_z4q8x 28 0 (((18.183231 : ℚ) : ℝ)) (by norm_num [Rat.cast_ofScientific]); obtain ⟨hc3, hs3⟩ := phase_all_z4q8x 28 1 (((18.183231 : ℚ) : ℝ)) (by norm_num [Rat.cast_ofScientific]); obtain ⟨hc4, hs4⟩ := phase_all_z4q8x 28 2 (((18.183231 : ℚ) : ℝ)) (by norm_num [Rat.cast_ofScientific]); obtain ⟨hc5, hs5⟩ := phase_all_z4q8x 28 3 (((18.183231 : ℚ) : ℝ)) (by norm_num [Rat.cast_ofScientific]); obtain ⟨hc6, hs6⟩ := phase_all_z4q8x 28 4 (((18.183231 : ℚ) : ℝ)) (by norm_num [Rat.cast_ofScientific]); obtain ⟨hc7, hs7⟩ := phase_all_z4q8x 28 5 (((18.183231 : ℚ) : ℝ)) (by norm_num [Rat.cast_ofScientific]); obtain ⟨hc8, hs8⟩ := phase_all_z4q8x 28 6 (((18.183231 : ℚ) : ℝ)) (by norm_num [Rat.cast_ofScientific]); obtain ⟨hc9, hs9⟩ := phase_all_z4q8x 28 7 (((18.183231 : ℚ) : ℝ)) (by norm_num [Rat.cast_ofScientific]); obtain ⟨hc10, hs10⟩ := phase_all_z4q8x 28 8 (((18.183231 : ℚ) : ℝ)) (by norm_num [Rat.cast_ofScientific])
    simp only [Matrix.cons_val, Fin.reduceFinMk, Fin.reduceCastSucc, Fin.castSucc_mk, Fin.isValue, Fin.val_mk, Fin.val_ofNat, Fin.val_natCast, Fin.val_zero, Fin.val_one, Nat.cast_ofNat, Nat.reduceAdd, Nat.reduceMod, Matrix.cons_val_zero, Matrix.cons_val_zero', Matrix.cons_val_succ, Matrix.cons_val_succ', Rat.cast_ofScientific] at hc2 hs2 hc3 hs3 hc4 hs4 hc5 hs5 hc6 hs6 hc7 hs7 hc8 hs8 hc9 hs9 hc10 hs10
    constructor <;> dyadic_interval +kernel [prec := 40]
  · simp only [Matrix.cons_val, Fin.reduceFinMk, Fin.reduceCastSucc, Fin.castSucc_mk, Fin.isValue, Fin.val_mk, Fin.val_ofNat, Fin.val_natCast, Fin.val_zero, Fin.val_one, Nat.cast_ofNat, Nat.reduceAdd, Nat.reduceMod, Matrix.cons_val_zero, Matrix.cons_val_zero', Matrix.cons_val_succ, Matrix.cons_val_succ', Rat.cast_ofScientific]
    generalize hBdef : (10 / ((((1 / 2 : ℂ) + ((18.536939 : ℝ) : ℂ) * I)) - 1) + 1 / 2 + (((1 / 2 : ℂ) + ((18.536939 : ℝ) : ℂ) * I)) / 120 - (((1 / 2 : ℂ) + ((18.536939 : ℝ) : ℂ) * I)) * ((((1 / 2 : ℂ) + ((18.536939 : ℝ) : ℂ) * I)) + 1) * ((((1 / 2 : ℂ) + ((18.536939 : ℝ) : ℂ) * I)) + 2) / 720000 + (((1 / 2 : ℂ) + ((18.536939 : ℝ) : ℂ) * I)) * ((((1 / 2 : ℂ) + ((18.536939 : ℝ) : ℂ) * I)) + 1) * ((((1 / 2 : ℂ) + ((18.536939 : ℝ) : ℂ) * I)) + 2) * ((((1 / 2 : ℂ) + ((18.536939 : ℝ) : ℂ) * I)) + 3) * ((((1 / 2 : ℂ) + ((18.536939 : ℝ) : ℂ) * I)) + 4) / 3024000000 - (((1 / 2 : ℂ) + ((18.536939 : ℝ) : ℂ) * I)) * ((((1 / 2 : ℂ) + ((18.536939 : ℝ) : ℂ) * I)) + 1) * ((((1 / 2 : ℂ) + ((18.536939 : ℝ) : ℂ) * I)) + 2) * ((((1 / 2 : ℂ) + ((18.536939 : ℝ) : ℂ) * I)) + 3) * ((((1 / 2 : ℂ) + ((18.536939 : ℝ) : ℂ) * I)) + 4) * ((((1 / 2 : ℂ) + ((18.536939 : ℝ) : ℂ) * I)) + 5) * ((((1 / 2 : ℂ) + ((18.536939 : ℝ) : ℂ) * I)) + 6) / 12096000000000) = B
    generalize hBpdef : (-10 / ((((1 / 2 : ℂ) + ((18.536939 : ℝ) : ℂ) * I)) - 1) ^ 2 + 1 / 120 - (3 * (((1 / 2 : ℂ) + ((18.536939 : ℝ) : ℂ) * I)) ^ 2 + 6 * (((1 / 2 : ℂ) + ((18.536939 : ℝ) : ℂ) * I)) + 2) / 720000 + (5 * (((1 / 2 : ℂ) + ((18.536939 : ℝ) : ℂ) * I)) ^ 4 + 40 * (((1 / 2 : ℂ) + ((18.536939 : ℝ) : ℂ) * I)) ^ 3 + 105 * (((1 / 2 : ℂ) + ((18.536939 : ℝ) : ℂ) * I)) ^ 2 + 100 * (((1 / 2 : ℂ) + ((18.536939 : ℝ) : ℂ) * I)) + 24) / 3024000000 - (7 * (((1 / 2 : ℂ) + ((18.536939 : ℝ) : ℂ) * I)) ^ 6 + 126 * (((1 / 2 : ℂ) + ((18.536939 : ℝ) : ℂ) * I)) ^ 5 + 875 * (((1 / 2 : ℂ) + ((18.536939 : ℝ) : ℂ) * I)) ^ 4 + 2940 * (((1 / 2 : ℂ) + ((18.536939 : ℝ) : ℂ) * I)) ^ 3 + 4872 * (((1 / 2 : ℂ) + ((18.536939 : ℝ) : ℂ) * I)) ^ 2 + 3528 * (((1 / 2 : ℂ) + ((18.536939 : ℝ) : ℂ) * I)) + 720) / 12096000000000) = Bp
    have hB : B.re ∈ Set.Icc (0.49231587 : ℝ) (0.49231588 : ℝ) ∧ B.im ∈ Set.Icc (-0.37527468 : ℝ) (-0.37527467 : ℝ) ∧ Bp.re ∈ Set.Icc (0.03898329 : ℝ) (0.0389833 : ℝ) ∧ Bp.im ∈ Set.Icc (-0.00192722 : ℝ) (-0.00192721 : ℝ) := by
      rw [← hBdef, ← hBpdef]
      refine ⟨?_, ?_, ?_, ?_⟩ <;> norm_num [Complex.div_re, Complex.div_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im, Complex.normSq_apply, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.re_ofNat, Complex.im_ofNat, Complex.one_re, Complex.one_im, Complex.natCast_re, Complex.natCast_im, pow_succ, pow_zero, pow_one, one_mul, mul_one, Set.mem_Icc]
    rw [A_re_trig_z4q8x, A_im_trig_z4q8x, Aderiv_re_trig_z4q8x, Aderiv_im_trig_z4q8x]
    obtain ⟨hc2, hs2⟩ := phase_all_z4q8x 29 0 (((18.536939 : ℚ) : ℝ)) (by norm_num [Rat.cast_ofScientific]); obtain ⟨hc3, hs3⟩ := phase_all_z4q8x 29 1 (((18.536939 : ℚ) : ℝ)) (by norm_num [Rat.cast_ofScientific]); obtain ⟨hc4, hs4⟩ := phase_all_z4q8x 29 2 (((18.536939 : ℚ) : ℝ)) (by norm_num [Rat.cast_ofScientific]); obtain ⟨hc5, hs5⟩ := phase_all_z4q8x 29 3 (((18.536939 : ℚ) : ℝ)) (by norm_num [Rat.cast_ofScientific]); obtain ⟨hc6, hs6⟩ := phase_all_z4q8x 29 4 (((18.536939 : ℚ) : ℝ)) (by norm_num [Rat.cast_ofScientific]); obtain ⟨hc7, hs7⟩ := phase_all_z4q8x 29 5 (((18.536939 : ℚ) : ℝ)) (by norm_num [Rat.cast_ofScientific]); obtain ⟨hc8, hs8⟩ := phase_all_z4q8x 29 6 (((18.536939 : ℚ) : ℝ)) (by norm_num [Rat.cast_ofScientific]); obtain ⟨hc9, hs9⟩ := phase_all_z4q8x 29 7 (((18.536939 : ℚ) : ℝ)) (by norm_num [Rat.cast_ofScientific]); obtain ⟨hc10, hs10⟩ := phase_all_z4q8x 29 8 (((18.536939 : ℚ) : ℝ)) (by norm_num [Rat.cast_ofScientific])
    simp only [Matrix.cons_val, Fin.reduceFinMk, Fin.reduceCastSucc, Fin.castSucc_mk, Fin.isValue, Fin.val_mk, Fin.val_ofNat, Fin.val_natCast, Fin.val_zero, Fin.val_one, Nat.cast_ofNat, Nat.reduceAdd, Nat.reduceMod, Matrix.cons_val_zero, Matrix.cons_val_zero', Matrix.cons_val_succ, Matrix.cons_val_succ', Rat.cast_ofScientific] at hc2 hs2 hc3 hs3 hc4 hs4 hc5 hs5 hc6 hs6 hc7 hs7 hc8 hs8 hc9 hs9 hc10 hs10
    constructor <;> dyadic_interval +kernel [prec := 40]
  · simp only [Matrix.cons_val, Fin.reduceFinMk, Fin.reduceCastSucc, Fin.castSucc_mk, Fin.isValue, Fin.val_mk, Fin.val_ofNat, Fin.val_natCast, Fin.val_zero, Fin.val_one, Nat.cast_ofNat, Nat.reduceAdd, Nat.reduceMod, Matrix.cons_val_zero, Matrix.cons_val_zero', Matrix.cons_val_succ, Matrix.cons_val_succ', Rat.cast_ofScientific]
    generalize hBdef : (10 / ((((1 / 2 : ℂ) + ((18.882233 : ℝ) : ℂ) * I)) - 1) + 1 / 2 + (((1 / 2 : ℂ) + ((18.882233 : ℝ) : ℂ) * I)) / 120 - (((1 / 2 : ℂ) + ((18.882233 : ℝ) : ℂ) * I)) * ((((1 / 2 : ℂ) + ((18.882233 : ℝ) : ℂ) * I)) + 1) * ((((1 / 2 : ℂ) + ((18.882233 : ℝ) : ℂ) * I)) + 2) / 720000 + (((1 / 2 : ℂ) + ((18.882233 : ℝ) : ℂ) * I)) * ((((1 / 2 : ℂ) + ((18.882233 : ℝ) : ℂ) * I)) + 1) * ((((1 / 2 : ℂ) + ((18.882233 : ℝ) : ℂ) * I)) + 2) * ((((1 / 2 : ℂ) + ((18.882233 : ℝ) : ℂ) * I)) + 3) * ((((1 / 2 : ℂ) + ((18.882233 : ℝ) : ℂ) * I)) + 4) / 3024000000 - (((1 / 2 : ℂ) + ((18.882233 : ℝ) : ℂ) * I)) * ((((1 / 2 : ℂ) + ((18.882233 : ℝ) : ℂ) * I)) + 1) * ((((1 / 2 : ℂ) + ((18.882233 : ℝ) : ℂ) * I)) + 2) * ((((1 / 2 : ℂ) + ((18.882233 : ℝ) : ℂ) * I)) + 3) * ((((1 / 2 : ℂ) + ((18.882233 : ℝ) : ℂ) * I)) + 4) * ((((1 / 2 : ℂ) + ((18.882233 : ℝ) : ℂ) * I)) + 5) * ((((1 / 2 : ℂ) + ((18.882233 : ℝ) : ℂ) * I)) + 6) / 12096000000000) = B
    generalize hBpdef : (-10 / ((((1 / 2 : ℂ) + ((18.882233 : ℝ) : ℂ) * I)) - 1) ^ 2 + 1 / 120 - (3 * (((1 / 2 : ℂ) + ((18.882233 : ℝ) : ℂ) * I)) ^ 2 + 6 * (((1 / 2 : ℂ) + ((18.882233 : ℝ) : ℂ) * I)) + 2) / 720000 + (5 * (((1 / 2 : ℂ) + ((18.882233 : ℝ) : ℂ) * I)) ^ 4 + 40 * (((1 / 2 : ℂ) + ((18.882233 : ℝ) : ℂ) * I)) ^ 3 + 105 * (((1 / 2 : ℂ) + ((18.882233 : ℝ) : ℂ) * I)) ^ 2 + 100 * (((1 / 2 : ℂ) + ((18.882233 : ℝ) : ℂ) * I)) + 24) / 3024000000 - (7 * (((1 / 2 : ℂ) + ((18.882233 : ℝ) : ℂ) * I)) ^ 6 + 126 * (((1 / 2 : ℂ) + ((18.882233 : ℝ) : ℂ) * I)) ^ 5 + 875 * (((1 / 2 : ℂ) + ((18.882233 : ℝ) : ℂ) * I)) ^ 4 + 2940 * (((1 / 2 : ℂ) + ((18.882233 : ℝ) : ℂ) * I)) ^ 3 + 4872 * (((1 / 2 : ℂ) + ((18.882233 : ℝ) : ℂ) * I)) ^ 2 + 3528 * (((1 / 2 : ℂ) + ((18.882233 : ℝ) : ℂ) * I)) + 720) / 12096000000000) = Bp
    have hB : B.re ∈ Set.Icc (0.49296877 : ℝ) (0.49296878 : ℝ) ∧ B.im ∈ Set.Icc (-0.36198494 : ℝ) (-0.36198493 : ℝ) ∧ Bp.re ∈ Set.Icc (0.03800308 : ℝ) (0.03800309 : ℝ) ∧ Bp.im ∈ Set.Icc (-0.00185556 : ℝ) (-0.00185555 : ℝ) := by
      rw [← hBdef, ← hBpdef]
      refine ⟨?_, ?_, ?_, ?_⟩ <;> norm_num [Complex.div_re, Complex.div_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im, Complex.normSq_apply, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.re_ofNat, Complex.im_ofNat, Complex.one_re, Complex.one_im, Complex.natCast_re, Complex.natCast_im, pow_succ, pow_zero, pow_one, one_mul, mul_one, Set.mem_Icc]
    rw [A_re_trig_z4q8x, A_im_trig_z4q8x, Aderiv_re_trig_z4q8x, Aderiv_im_trig_z4q8x]
    obtain ⟨hc2, hs2⟩ := phase_all_z4q8x 30 0 (((18.882233 : ℚ) : ℝ)) (by norm_num [Rat.cast_ofScientific]); obtain ⟨hc3, hs3⟩ := phase_all_z4q8x 30 1 (((18.882233 : ℚ) : ℝ)) (by norm_num [Rat.cast_ofScientific]); obtain ⟨hc4, hs4⟩ := phase_all_z4q8x 30 2 (((18.882233 : ℚ) : ℝ)) (by norm_num [Rat.cast_ofScientific]); obtain ⟨hc5, hs5⟩ := phase_all_z4q8x 30 3 (((18.882233 : ℚ) : ℝ)) (by norm_num [Rat.cast_ofScientific]); obtain ⟨hc6, hs6⟩ := phase_all_z4q8x 30 4 (((18.882233 : ℚ) : ℝ)) (by norm_num [Rat.cast_ofScientific]); obtain ⟨hc7, hs7⟩ := phase_all_z4q8x 30 5 (((18.882233 : ℚ) : ℝ)) (by norm_num [Rat.cast_ofScientific]); obtain ⟨hc8, hs8⟩ := phase_all_z4q8x 30 6 (((18.882233 : ℚ) : ℝ)) (by norm_num [Rat.cast_ofScientific]); obtain ⟨hc9, hs9⟩ := phase_all_z4q8x 30 7 (((18.882233 : ℚ) : ℝ)) (by norm_num [Rat.cast_ofScientific]); obtain ⟨hc10, hs10⟩ := phase_all_z4q8x 30 8 (((18.882233 : ℚ) : ℝ)) (by norm_num [Rat.cast_ofScientific])
    simp only [Matrix.cons_val, Fin.reduceFinMk, Fin.reduceCastSucc, Fin.castSucc_mk, Fin.isValue, Fin.val_mk, Fin.val_ofNat, Fin.val_natCast, Fin.val_zero, Fin.val_one, Nat.cast_ofNat, Nat.reduceAdd, Nat.reduceMod, Matrix.cons_val_zero, Matrix.cons_val_zero', Matrix.cons_val_succ, Matrix.cons_val_succ', Rat.cast_ofScientific] at hc2 hs2 hc3 hs3 hc4 hs4 hc5 hs5 hc6 hs6 hc7 hs7 hc8 hs8 hc9 hs9 hc10 hs10
    constructor <;> dyadic_interval +kernel [prec := 40]
  · simp only [Matrix.cons_val, Fin.reduceFinMk, Fin.reduceCastSucc, Fin.castSucc_mk, Fin.isValue, Fin.val_mk, Fin.val_ofNat, Fin.val_natCast, Fin.val_zero, Fin.val_one, Nat.cast_ofNat, Nat.reduceAdd, Nat.reduceMod, Matrix.cons_val_zero, Matrix.cons_val_zero', Matrix.cons_val_succ, Matrix.cons_val_succ', Rat.cast_ofScientific]
    generalize hBdef : (10 / ((((1 / 2 : ℂ) + ((19.213407 : ℝ) : ℂ) * I)) - 1) + 1 / 2 + (((1 / 2 : ℂ) + ((19.213407 : ℝ) : ℂ) * I)) / 120 - (((1 / 2 : ℂ) + ((19.213407 : ℝ) : ℂ) * I)) * ((((1 / 2 : ℂ) + ((19.213407 : ℝ) : ℂ) * I)) + 1) * ((((1 / 2 : ℂ) + ((19.213407 : ℝ) : ℂ) * I)) + 2) / 720000 + (((1 / 2 : ℂ) + ((19.213407 : ℝ) : ℂ) * I)) * ((((1 / 2 : ℂ) + ((19.213407 : ℝ) : ℂ) * I)) + 1) * ((((1 / 2 : ℂ) + ((19.213407 : ℝ) : ℂ) * I)) + 2) * ((((1 / 2 : ℂ) + ((19.213407 : ℝ) : ℂ) * I)) + 3) * ((((1 / 2 : ℂ) + ((19.213407 : ℝ) : ℂ) * I)) + 4) / 3024000000 - (((1 / 2 : ℂ) + ((19.213407 : ℝ) : ℂ) * I)) * ((((1 / 2 : ℂ) + ((19.213407 : ℝ) : ℂ) * I)) + 1) * ((((1 / 2 : ℂ) + ((19.213407 : ℝ) : ℂ) * I)) + 2) * ((((1 / 2 : ℂ) + ((19.213407 : ℝ) : ℂ) * I)) + 3) * ((((1 / 2 : ℂ) + ((19.213407 : ℝ) : ℂ) * I)) + 4) * ((((1 / 2 : ℂ) + ((19.213407 : ℝ) : ℂ) * I)) + 5) * ((((1 / 2 : ℂ) + ((19.213407 : ℝ) : ℂ) * I)) + 6) / 12096000000000) = B
    generalize hBpdef : (-10 / ((((1 / 2 : ℂ) + ((19.213407 : ℝ) : ℂ) * I)) - 1) ^ 2 + 1 / 120 - (3 * (((1 / 2 : ℂ) + ((19.213407 : ℝ) : ℂ) * I)) ^ 2 + 6 * (((1 / 2 : ℂ) + ((19.213407 : ℝ) : ℂ) * I)) + 2) / 720000 + (5 * (((1 / 2 : ℂ) + ((19.213407 : ℝ) : ℂ) * I)) ^ 4 + 40 * (((1 / 2 : ℂ) + ((19.213407 : ℝ) : ℂ) * I)) ^ 3 + 105 * (((1 / 2 : ℂ) + ((19.213407 : ℝ) : ℂ) * I)) ^ 2 + 100 * (((1 / 2 : ℂ) + ((19.213407 : ℝ) : ℂ) * I)) + 24) / 3024000000 - (7 * (((1 / 2 : ℂ) + ((19.213407 : ℝ) : ℂ) * I)) ^ 6 + 126 * (((1 / 2 : ℂ) + ((19.213407 : ℝ) : ℂ) * I)) ^ 5 + 875 * (((1 / 2 : ℂ) + ((19.213407 : ℝ) : ℂ) * I)) ^ 4 + 2940 * (((1 / 2 : ℂ) + ((19.213407 : ℝ) : ℂ) * I)) ^ 3 + 4872 * (((1 / 2 : ℂ) + ((19.213407 : ℝ) : ℂ) * I)) ^ 2 + 3528 * (((1 / 2 : ℂ) + ((19.213407 : ℝ) : ℂ) * I)) + 720) / 12096000000000) = Bp
    have hB : B.re ∈ Set.Icc (0.49357274 : ℝ) (0.49357275 : ℝ) ∧ B.im ∈ Set.Icc (-0.34954738 : ℝ) (-0.34954737 : ℝ) ∧ Bp.re ∈ Set.Icc (0.03711744 : ℝ) (0.03711745 : ℝ) ∧ Bp.im ∈ Set.Icc (-0.00179282 : ℝ) (-0.00179281 : ℝ) := by
      rw [← hBdef, ← hBpdef]
      refine ⟨?_, ?_, ?_, ?_⟩ <;> norm_num [Complex.div_re, Complex.div_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im, Complex.normSq_apply, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.re_ofNat, Complex.im_ofNat, Complex.one_re, Complex.one_im, Complex.natCast_re, Complex.natCast_im, pow_succ, pow_zero, pow_one, one_mul, mul_one, Set.mem_Icc]
    rw [A_re_trig_z4q8x, A_im_trig_z4q8x, Aderiv_re_trig_z4q8x, Aderiv_im_trig_z4q8x]
    obtain ⟨hc2, hs2⟩ := phase_all_z4q8x 31 0 (((19.213407 : ℚ) : ℝ)) (by norm_num [Rat.cast_ofScientific]); obtain ⟨hc3, hs3⟩ := phase_all_z4q8x 31 1 (((19.213407 : ℚ) : ℝ)) (by norm_num [Rat.cast_ofScientific]); obtain ⟨hc4, hs4⟩ := phase_all_z4q8x 31 2 (((19.213407 : ℚ) : ℝ)) (by norm_num [Rat.cast_ofScientific]); obtain ⟨hc5, hs5⟩ := phase_all_z4q8x 31 3 (((19.213407 : ℚ) : ℝ)) (by norm_num [Rat.cast_ofScientific]); obtain ⟨hc6, hs6⟩ := phase_all_z4q8x 31 4 (((19.213407 : ℚ) : ℝ)) (by norm_num [Rat.cast_ofScientific]); obtain ⟨hc7, hs7⟩ := phase_all_z4q8x 31 5 (((19.213407 : ℚ) : ℝ)) (by norm_num [Rat.cast_ofScientific]); obtain ⟨hc8, hs8⟩ := phase_all_z4q8x 31 6 (((19.213407 : ℚ) : ℝ)) (by norm_num [Rat.cast_ofScientific]); obtain ⟨hc9, hs9⟩ := phase_all_z4q8x 31 7 (((19.213407 : ℚ) : ℝ)) (by norm_num [Rat.cast_ofScientific]); obtain ⟨hc10, hs10⟩ := phase_all_z4q8x 31 8 (((19.213407 : ℚ) : ℝ)) (by norm_num [Rat.cast_ofScientific])
    simp only [Matrix.cons_val, Fin.reduceFinMk, Fin.reduceCastSucc, Fin.castSucc_mk, Fin.isValue, Fin.val_mk, Fin.val_ofNat, Fin.val_natCast, Fin.val_zero, Fin.val_one, Nat.cast_ofNat, Nat.reduceAdd, Nat.reduceMod, Matrix.cons_val_zero, Matrix.cons_val_zero', Matrix.cons_val_succ, Matrix.cons_val_succ', Rat.cast_ofScientific] at hc2 hs2 hc3 hs3 hc4 hs4 hc5 hs5 hc6 hs6 hc7 hs7 hc8 hs8 hc9 hs9 hc10 hs10
    constructor <;> dyadic_interval +kernel [prec := 40]
  · simp only [Matrix.cons_val, Fin.reduceFinMk, Fin.reduceCastSucc, Fin.castSucc_mk, Fin.isValue, Fin.val_mk, Fin.val_ofNat, Fin.val_natCast, Fin.val_zero, Fin.val_one, Nat.cast_ofNat, Nat.reduceAdd, Nat.reduceMod, Matrix.cons_val_zero, Matrix.cons_val_zero', Matrix.cons_val_succ, Matrix.cons_val_succ', Rat.cast_ofScientific]
    generalize hBdef : (10 / ((((1 / 2 : ℂ) + ((19.525152 : ℝ) : ℂ) * I)) - 1) + 1 / 2 + (((1 / 2 : ℂ) + ((19.525152 : ℝ) : ℂ) * I)) / 120 - (((1 / 2 : ℂ) + ((19.525152 : ℝ) : ℂ) * I)) * ((((1 / 2 : ℂ) + ((19.525152 : ℝ) : ℂ) * I)) + 1) * ((((1 / 2 : ℂ) + ((19.525152 : ℝ) : ℂ) * I)) + 2) / 720000 + (((1 / 2 : ℂ) + ((19.525152 : ℝ) : ℂ) * I)) * ((((1 / 2 : ℂ) + ((19.525152 : ℝ) : ℂ) * I)) + 1) * ((((1 / 2 : ℂ) + ((19.525152 : ℝ) : ℂ) * I)) + 2) * ((((1 / 2 : ℂ) + ((19.525152 : ℝ) : ℂ) * I)) + 3) * ((((1 / 2 : ℂ) + ((19.525152 : ℝ) : ℂ) * I)) + 4) / 3024000000 - (((1 / 2 : ℂ) + ((19.525152 : ℝ) : ℂ) * I)) * ((((1 / 2 : ℂ) + ((19.525152 : ℝ) : ℂ) * I)) + 1) * ((((1 / 2 : ℂ) + ((19.525152 : ℝ) : ℂ) * I)) + 2) * ((((1 / 2 : ℂ) + ((19.525152 : ℝ) : ℂ) * I)) + 3) * ((((1 / 2 : ℂ) + ((19.525152 : ℝ) : ℂ) * I)) + 4) * ((((1 / 2 : ℂ) + ((19.525152 : ℝ) : ℂ) * I)) + 5) * ((((1 / 2 : ℂ) + ((19.525152 : ℝ) : ℂ) * I)) + 6) / 12096000000000) = B
    generalize hBpdef : (-10 / ((((1 / 2 : ℂ) + ((19.525152 : ℝ) : ℂ) * I)) - 1) ^ 2 + 1 / 120 - (3 * (((1 / 2 : ℂ) + ((19.525152 : ℝ) : ℂ) * I)) ^ 2 + 6 * (((1 / 2 : ℂ) + ((19.525152 : ℝ) : ℂ) * I)) + 2) / 720000 + (5 * (((1 / 2 : ℂ) + ((19.525152 : ℝ) : ℂ) * I)) ^ 4 + 40 * (((1 / 2 : ℂ) + ((19.525152 : ℝ) : ℂ) * I)) ^ 3 + 105 * (((1 / 2 : ℂ) + ((19.525152 : ℝ) : ℂ) * I)) ^ 2 + 100 * (((1 / 2 : ℂ) + ((19.525152 : ℝ) : ℂ) * I)) + 24) / 3024000000 - (7 * (((1 / 2 : ℂ) + ((19.525152 : ℝ) : ℂ) * I)) ^ 6 + 126 * (((1 / 2 : ℂ) + ((19.525152 : ℝ) : ℂ) * I)) ^ 5 + 875 * (((1 / 2 : ℂ) + ((19.525152 : ℝ) : ℂ) * I)) ^ 4 + 2940 * (((1 / 2 : ℂ) + ((19.525152 : ℝ) : ℂ) * I)) ^ 3 + 4872 * (((1 / 2 : ℂ) + ((19.525152 : ℝ) : ℂ) * I)) ^ 2 + 3528 * (((1 / 2 : ℂ) + ((19.525152 : ℝ) : ℂ) * I)) + 720) / 12096000000000) = Bp
    have hB : B.re ∈ Set.Icc (0.49412308 : ℝ) (0.49412309 : ℝ) ∧ B.im ∈ Set.Icc (-0.33810014 : ℝ) (-0.33810013 : ℝ) ∧ Bp.re ∈ Set.Icc (0.03632942 : ℝ) (0.03632943 : ℝ) ∧ Bp.im ∈ Set.Icc (-0.0017387 : ℝ) (-0.00173869 : ℝ) := by
      rw [← hBdef, ← hBpdef]
      refine ⟨?_, ?_, ?_, ?_⟩ <;> norm_num [Complex.div_re, Complex.div_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im, Complex.normSq_apply, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.re_ofNat, Complex.im_ofNat, Complex.one_re, Complex.one_im, Complex.natCast_re, Complex.natCast_im, pow_succ, pow_zero, pow_one, one_mul, mul_one, Set.mem_Icc]
    rw [A_re_trig_z4q8x, A_im_trig_z4q8x, Aderiv_re_trig_z4q8x, Aderiv_im_trig_z4q8x]
    obtain ⟨hc2, hs2⟩ := phase_all_z4q8x 32 0 (((19.525152 : ℚ) : ℝ)) (by norm_num [Rat.cast_ofScientific]); obtain ⟨hc3, hs3⟩ := phase_all_z4q8x 32 1 (((19.525152 : ℚ) : ℝ)) (by norm_num [Rat.cast_ofScientific]); obtain ⟨hc4, hs4⟩ := phase_all_z4q8x 32 2 (((19.525152 : ℚ) : ℝ)) (by norm_num [Rat.cast_ofScientific]); obtain ⟨hc5, hs5⟩ := phase_all_z4q8x 32 3 (((19.525152 : ℚ) : ℝ)) (by norm_num [Rat.cast_ofScientific]); obtain ⟨hc6, hs6⟩ := phase_all_z4q8x 32 4 (((19.525152 : ℚ) : ℝ)) (by norm_num [Rat.cast_ofScientific]); obtain ⟨hc7, hs7⟩ := phase_all_z4q8x 32 5 (((19.525152 : ℚ) : ℝ)) (by norm_num [Rat.cast_ofScientific]); obtain ⟨hc8, hs8⟩ := phase_all_z4q8x 32 6 (((19.525152 : ℚ) : ℝ)) (by norm_num [Rat.cast_ofScientific]); obtain ⟨hc9, hs9⟩ := phase_all_z4q8x 32 7 (((19.525152 : ℚ) : ℝ)) (by norm_num [Rat.cast_ofScientific]); obtain ⟨hc10, hs10⟩ := phase_all_z4q8x 32 8 (((19.525152 : ℚ) : ℝ)) (by norm_num [Rat.cast_ofScientific])
    simp only [Matrix.cons_val, Fin.reduceFinMk, Fin.reduceCastSucc, Fin.castSucc_mk, Fin.isValue, Fin.val_mk, Fin.val_ofNat, Fin.val_natCast, Fin.val_zero, Fin.val_one, Nat.cast_ofNat, Nat.reduceAdd, Nat.reduceMod, Matrix.cons_val_zero, Matrix.cons_val_zero', Matrix.cons_val_succ, Matrix.cons_val_succ', Rat.cast_ofScientific] at hc2 hs2 hc3 hs3 hc4 hs4 hc5 hs5 hc6 hs6 hc7 hs7 hc8 hs8 hc9 hs9 hc10 hs10
    constructor <;> dyadic_interval +kernel [prec := 40]
  · simp only [Matrix.cons_val, Fin.reduceFinMk, Fin.reduceCastSucc, Fin.castSucc_mk, Fin.isValue, Fin.val_mk, Fin.val_ofNat, Fin.val_natCast, Fin.val_zero, Fin.val_one, Nat.cast_ofNat, Nat.reduceAdd, Nat.reduceMod, Matrix.cons_val_zero, Matrix.cons_val_zero', Matrix.cons_val_succ, Matrix.cons_val_succ', Rat.cast_ofScientific]
    generalize hBdef : (10 / ((((1 / 2 : ℂ) + ((19.812848 : ℝ) : ℂ) * I)) - 1) + 1 / 2 + (((1 / 2 : ℂ) + ((19.812848 : ℝ) : ℂ) * I)) / 120 - (((1 / 2 : ℂ) + ((19.812848 : ℝ) : ℂ) * I)) * ((((1 / 2 : ℂ) + ((19.812848 : ℝ) : ℂ) * I)) + 1) * ((((1 / 2 : ℂ) + ((19.812848 : ℝ) : ℂ) * I)) + 2) / 720000 + (((1 / 2 : ℂ) + ((19.812848 : ℝ) : ℂ) * I)) * ((((1 / 2 : ℂ) + ((19.812848 : ℝ) : ℂ) * I)) + 1) * ((((1 / 2 : ℂ) + ((19.812848 : ℝ) : ℂ) * I)) + 2) * ((((1 / 2 : ℂ) + ((19.812848 : ℝ) : ℂ) * I)) + 3) * ((((1 / 2 : ℂ) + ((19.812848 : ℝ) : ℂ) * I)) + 4) / 3024000000 - (((1 / 2 : ℂ) + ((19.812848 : ℝ) : ℂ) * I)) * ((((1 / 2 : ℂ) + ((19.812848 : ℝ) : ℂ) * I)) + 1) * ((((1 / 2 : ℂ) + ((19.812848 : ℝ) : ℂ) * I)) + 2) * ((((1 / 2 : ℂ) + ((19.812848 : ℝ) : ℂ) * I)) + 3) * ((((1 / 2 : ℂ) + ((19.812848 : ℝ) : ℂ) * I)) + 4) * ((((1 / 2 : ℂ) + ((19.812848 : ℝ) : ℂ) * I)) + 5) * ((((1 / 2 : ℂ) + ((19.812848 : ℝ) : ℂ) * I)) + 6) / 12096000000000) = B
    generalize hBpdef : (-10 / ((((1 / 2 : ℂ) + ((19.812848 : ℝ) : ℂ) * I)) - 1) ^ 2 + 1 / 120 - (3 * (((1 / 2 : ℂ) + ((19.812848 : ℝ) : ℂ) * I)) ^ 2 + 6 * (((1 / 2 : ℂ) + ((19.812848 : ℝ) : ℂ) * I)) + 2) / 720000 + (5 * (((1 / 2 : ℂ) + ((19.812848 : ℝ) : ℂ) * I)) ^ 4 + 40 * (((1 / 2 : ℂ) + ((19.812848 : ℝ) : ℂ) * I)) ^ 3 + 105 * (((1 / 2 : ℂ) + ((19.812848 : ℝ) : ℂ) * I)) ^ 2 + 100 * (((1 / 2 : ℂ) + ((19.812848 : ℝ) : ℂ) * I)) + 24) / 3024000000 - (7 * (((1 / 2 : ℂ) + ((19.812848 : ℝ) : ℂ) * I)) ^ 6 + 126 * (((1 / 2 : ℂ) + ((19.812848 : ℝ) : ℂ) * I)) ^ 5 + 875 * (((1 / 2 : ℂ) + ((19.812848 : ℝ) : ℂ) * I)) ^ 4 + 2940 * (((1 / 2 : ℂ) + ((19.812848 : ℝ) : ℂ) * I)) ^ 3 + 4872 * (((1 / 2 : ℂ) + ((19.812848 : ℝ) : ℂ) * I)) ^ 2 + 3528 * (((1 / 2 : ℂ) + ((19.812848 : ℝ) : ℂ) * I)) + 720) / 12096000000000) = Bp
    have hB : B.re ∈ Set.Icc (0.49461659 : ℝ) (0.4946166 : ℝ) ∧ B.im ∈ Set.Icc (-0.32774843 : ℝ) (-0.32774842 : ℝ) ∧ Bp.re ∈ Set.Icc (0.03563916 : ℝ) (0.03563917 : ℝ) ∧ Bp.im ∈ Set.Icc (-0.00169272 : ℝ) (-0.00169271 : ℝ) := by
      rw [← hBdef, ← hBpdef]
      refine ⟨?_, ?_, ?_, ?_⟩ <;> norm_num [Complex.div_re, Complex.div_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im, Complex.normSq_apply, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.re_ofNat, Complex.im_ofNat, Complex.one_re, Complex.one_im, Complex.natCast_re, Complex.natCast_im, pow_succ, pow_zero, pow_one, one_mul, mul_one, Set.mem_Icc]
    rw [A_re_trig_z4q8x, A_im_trig_z4q8x, Aderiv_re_trig_z4q8x, Aderiv_im_trig_z4q8x]
    obtain ⟨hc2, hs2⟩ := phase_all_z4q8x 33 0 (((19.812848 : ℚ) : ℝ)) (by norm_num [Rat.cast_ofScientific]); obtain ⟨hc3, hs3⟩ := phase_all_z4q8x 33 1 (((19.812848 : ℚ) : ℝ)) (by norm_num [Rat.cast_ofScientific]); obtain ⟨hc4, hs4⟩ := phase_all_z4q8x 33 2 (((19.812848 : ℚ) : ℝ)) (by norm_num [Rat.cast_ofScientific]); obtain ⟨hc5, hs5⟩ := phase_all_z4q8x 33 3 (((19.812848 : ℚ) : ℝ)) (by norm_num [Rat.cast_ofScientific]); obtain ⟨hc6, hs6⟩ := phase_all_z4q8x 33 4 (((19.812848 : ℚ) : ℝ)) (by norm_num [Rat.cast_ofScientific]); obtain ⟨hc7, hs7⟩ := phase_all_z4q8x 33 5 (((19.812848 : ℚ) : ℝ)) (by norm_num [Rat.cast_ofScientific]); obtain ⟨hc8, hs8⟩ := phase_all_z4q8x 33 6 (((19.812848 : ℚ) : ℝ)) (by norm_num [Rat.cast_ofScientific]); obtain ⟨hc9, hs9⟩ := phase_all_z4q8x 33 7 (((19.812848 : ℚ) : ℝ)) (by norm_num [Rat.cast_ofScientific]); obtain ⟨hc10, hs10⟩ := phase_all_z4q8x 33 8 (((19.812848 : ℚ) : ℝ)) (by norm_num [Rat.cast_ofScientific])
    simp only [Matrix.cons_val, Fin.reduceFinMk, Fin.reduceCastSucc, Fin.castSucc_mk, Fin.isValue, Fin.val_mk, Fin.val_ofNat, Fin.val_natCast, Fin.val_zero, Fin.val_one, Nat.cast_ofNat, Nat.reduceAdd, Nat.reduceMod, Matrix.cons_val_zero, Matrix.cons_val_zero', Matrix.cons_val_succ, Matrix.cons_val_succ', Rat.cast_ofScientific] at hc2 hs2 hc3 hs3 hc4 hs4 hc5 hs5 hc6 hs6 hc7 hs7 hc8 hs8 hc9 hs9 hc10 hs10
    constructor <;> dyadic_interval +kernel [prec := 40]
private theorem cell_table_z4q8x :
    let cells : Fin 35 → ℚ := ![
    14.135, 14.135222, 14.135663, 14.136535, 14.138238, 14.141497, 14.147526, 14.158136, 14.175662, 14.202687, 14.241718, 14.294979,
    14.364346, 14.451376, 14.557361, 14.683377, 14.830319, 14.998908, 15.18968, 15.402953, 15.638771, 15.896827, 16.176375, 16.476122,
    16.794125, 17.127701, 17.473374, 17.826875, 18.183231, 18.536939, 18.882233, 19.213407, 19.525152, 19.812848, 20
  ]
    let aLow : Fin 34 → ℚ := ![
    0.0002025, 0.0003784, 0.0007282, 0.0014199, 0.0027713, 0.0053584, 0.010148, 0.0185883, 0.0325616, 0.0541835, 0.0855673, 0.128678,
    0.1852877, 0.2569852, 0.3451799, 0.4510661, 0.5755333, 0.7189958, 0.8811455, 1.0606198, 1.2545953, 1.4583457, 1.6648488, 1.8645609,
    2.0455461, 2.1941483, 2.2963383, 2.3397007, 2.3157595, 2.2220846, 2.0634381, 1.8514774, 1.602941, 1.336834
  ]
    let dUp : Fin 34 → ℚ := ![
    0.79323, 0.79326, 0.79332, 0.79343, 0.79365, 0.79408, 0.79487, 0.79625, 0.79854, 0.80207, 0.80717, 0.81415,
    0.82326, 0.83472, 0.84871, 0.86538, 0.88483, 0.90714, 0.93231, 0.96024, 0.99075, 1.02348, 1.05789, 1.09321,
    1.12843, 1.1623, 1.19339, 1.22021, 1.2414, 1.25584, 1.26296, 1.2628, 1.25609, 1.24411
  ]
    ∀ i : Fin 34,
      (1 / 40000 : ℚ) < aLow i - dUp i * (cells i.succ - cells i.castSucc) -
        15 * (cells i.succ - cells i.castSucc) ^ 2 := by
  dsimp only
  intro i
  fin_cases i <;> decide +kernel
/-- A monotone chain of rational anchor points covers `[f 0, f (N+1)]`. -/
private lemma cover_chain_succ_z4q8x (N : ℕ) (f : ℕ → ℝ)
    (hmono : ∀ i < N + 1, f i ≤ f (i + 1)) (t : ℝ)
    (h0 : f 0 ≤ t) (hN : t ≤ f (N + 1)) :
    ∃ i < N + 1, f i ≤ t ∧ t ≤ f (i + 1) := by
  induction N with
  | zero => exact ⟨0, by omega, h0, hN⟩
  | succ n ih =>
      by_cases ht : t ≤ f (n + 1)
      · obtain ⟨i, hi, h1, h2⟩ := ih (fun i hi => hmono i (by omega)) ht
        exact ⟨i, by omega, h1, h2⟩
      · push_neg at ht
        exact ⟨n + 1, by omega, le_of_lt ht, hN⟩
/-- All numeric data for the covering proof. -/
private theorem data_z4q8x :
    ∃ (cells : Fin 35 → ℚ) (aLow dUp : Fin 34 → ℚ),
      cells 0 = 14.135 ∧ cells 34 = 20 ∧
      (∀ i : Fin 35, (14 : ℚ) ≤ cells i ∧ cells i ≤ 20) ∧
      (∀ i : Fin 34, cells i.castSucc ≤ cells i.succ) ∧
      (∀ i : Fin 34, (0 : ℚ) ≤ aLow i) ∧
      (∀ i : Fin 34, (0 : ℚ) ≤ dUp i) ∧
      (∀ i : Fin 34,
        (1 / 40000 : ℚ) < aLow i - dUp i * (cells i.succ - cells i.castSucc) -
          15 * (cells i.succ - cells i.castSucc) ^ 2) ∧
      (∀ i : Fin 34,
        ((aLow i : ℝ) ^ 2 ≤ ((1 + ((( 2 : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * Complex.exp (-(((((cells i.castSucc : ℚ) : ℝ) * Real.log (2 : ℝ) : ℝ)) : ℂ) * I) + ((( 3 : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * Complex.exp (-(((((cells i.castSucc : ℚ) : ℝ) * Real.log (3 : ℝ) : ℝ)) : ℂ) * I) + ((( 4 : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * Complex.exp (-(((((cells i.castSucc : ℚ) : ℝ) * Real.log (4 : ℝ) : ℝ)) : ℂ) * I) + ((( 5 : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * Complex.exp (-(((((cells i.castSucc : ℚ) : ℝ) * Real.log (5 : ℝ) : ℝ)) : ℂ) * I) + ((( 6 : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * Complex.exp (-(((((cells i.castSucc : ℚ) : ℝ) * Real.log (6 : ℝ) : ℝ)) : ℂ) * I) + ((( 7 : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * Complex.exp (-(((((cells i.castSucc : ℚ) : ℝ) * Real.log (7 : ℝ) : ℝ)) : ℂ) * I) + ((( 8 : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * Complex.exp (-(((((cells i.castSucc : ℚ) : ℝ) * Real.log (8 : ℝ) : ℝ)) : ℂ) * I) + ((( 9 : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * Complex.exp (-(((((cells i.castSucc : ℚ) : ℝ) * Real.log (9 : ℝ) : ℝ)) : ℂ) * I) + ((( 10 : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * Complex.exp (-(((((cells i.castSucc : ℚ) : ℝ) * Real.log (10 : ℝ) : ℝ)) : ℂ) * I) * (10 / ((((1 / 2 : ℂ) + (((cells i.castSucc : ℚ) : ℝ) : ℂ) * I)) - 1) + 1 / 2 + (((1 / 2 : ℂ) + (((cells i.castSucc : ℚ) : ℝ) : ℂ) * I)) / 120 - (((1 / 2 : ℂ) + (((cells i.castSucc : ℚ) : ℝ) : ℂ) * I)) * ((((1 / 2 : ℂ) + (((cells i.castSucc : ℚ) : ℝ) : ℂ) * I)) + 1) * ((((1 / 2 : ℂ) + (((cells i.castSucc : ℚ) : ℝ) : ℂ) * I)) + 2) / 720000 + (((1 / 2 : ℂ) + (((cells i.castSucc : ℚ) : ℝ) : ℂ) * I)) * ((((1 / 2 : ℂ) + (((cells i.castSucc : ℚ) : ℝ) : ℂ) * I)) + 1) * ((((1 / 2 : ℂ) + (((cells i.castSucc : ℚ) : ℝ) : ℂ) * I)) + 2) * ((((1 / 2 : ℂ) + (((cells i.castSucc : ℚ) : ℝ) : ℂ) * I)) + 3) * ((((1 / 2 : ℂ) + (((cells i.castSucc : ℚ) : ℝ) : ℂ) * I)) + 4) / 3024000000 - (((1 / 2 : ℂ) + (((cells i.castSucc : ℚ) : ℝ) : ℂ) * I)) * ((((1 / 2 : ℂ) + (((cells i.castSucc : ℚ) : ℝ) : ℂ) * I)) + 1) * ((((1 / 2 : ℂ) + (((cells i.castSucc : ℚ) : ℝ) : ℂ) * I)) + 2) * ((((1 / 2 : ℂ) + (((cells i.castSucc : ℚ) : ℝ) : ℂ) * I)) + 3) * ((((1 / 2 : ℂ) + (((cells i.castSucc : ℚ) : ℝ) : ℂ) * I)) + 4) * ((((1 / 2 : ℂ) + (((cells i.castSucc : ℚ) : ℝ) : ℂ) * I)) + 5) * ((((1 / 2 : ℂ) + (((cells i.castSucc : ℚ) : ℝ) : ℂ) * I)) + 6) / 12096000000000))).re ^ 2 + ((1 + ((( 2 : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * Complex.exp (-(((((cells i.castSucc : ℚ) : ℝ) * Real.log (2 : ℝ) : ℝ)) : ℂ) * I) + ((( 3 : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * Complex.exp (-(((((cells i.castSucc : ℚ) : ℝ) * Real.log (3 : ℝ) : ℝ)) : ℂ) * I) + ((( 4 : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * Complex.exp (-(((((cells i.castSucc : ℚ) : ℝ) * Real.log (4 : ℝ) : ℝ)) : ℂ) * I) + ((( 5 : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * Complex.exp (-(((((cells i.castSucc : ℚ) : ℝ) * Real.log (5 : ℝ) : ℝ)) : ℂ) * I) + ((( 6 : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * Complex.exp (-(((((cells i.castSucc : ℚ) : ℝ) * Real.log (6 : ℝ) : ℝ)) : ℂ) * I) + ((( 7 : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * Complex.exp (-(((((cells i.castSucc : ℚ) : ℝ) * Real.log (7 : ℝ) : ℝ)) : ℂ) * I) + ((( 8 : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * Complex.exp (-(((((cells i.castSucc : ℚ) : ℝ) * Real.log (8 : ℝ) : ℝ)) : ℂ) * I) + ((( 9 : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * Complex.exp (-(((((cells i.castSucc : ℚ) : ℝ) * Real.log (9 : ℝ) : ℝ)) : ℂ) * I) + ((( 10 : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * Complex.exp (-(((((cells i.castSucc : ℚ) : ℝ) * Real.log (10 : ℝ) : ℝ)) : ℂ) * I) * (10 / ((((1 / 2 : ℂ) + (((cells i.castSucc : ℚ) : ℝ) : ℂ) * I)) - 1) + 1 / 2 + (((1 / 2 : ℂ) + (((cells i.castSucc : ℚ) : ℝ) : ℂ) * I)) / 120 - (((1 / 2 : ℂ) + (((cells i.castSucc : ℚ) : ℝ) : ℂ) * I)) * ((((1 / 2 : ℂ) + (((cells i.castSucc : ℚ) : ℝ) : ℂ) * I)) + 1) * ((((1 / 2 : ℂ) + (((cells i.castSucc : ℚ) : ℝ) : ℂ) * I)) + 2) / 720000 + (((1 / 2 : ℂ) + (((cells i.castSucc : ℚ) : ℝ) : ℂ) * I)) * ((((1 / 2 : ℂ) + (((cells i.castSucc : ℚ) : ℝ) : ℂ) * I)) + 1) * ((((1 / 2 : ℂ) + (((cells i.castSucc : ℚ) : ℝ) : ℂ) * I)) + 2) * ((((1 / 2 : ℂ) + (((cells i.castSucc : ℚ) : ℝ) : ℂ) * I)) + 3) * ((((1 / 2 : ℂ) + (((cells i.castSucc : ℚ) : ℝ) : ℂ) * I)) + 4) / 3024000000 - (((1 / 2 : ℂ) + (((cells i.castSucc : ℚ) : ℝ) : ℂ) * I)) * ((((1 / 2 : ℂ) + (((cells i.castSucc : ℚ) : ℝ) : ℂ) * I)) + 1) * ((((1 / 2 : ℂ) + (((cells i.castSucc : ℚ) : ℝ) : ℂ) * I)) + 2) * ((((1 / 2 : ℂ) + (((cells i.castSucc : ℚ) : ℝ) : ℂ) * I)) + 3) * ((((1 / 2 : ℂ) + (((cells i.castSucc : ℚ) : ℝ) : ℂ) * I)) + 4) * ((((1 / 2 : ℂ) + (((cells i.castSucc : ℚ) : ℝ) : ℂ) * I)) + 5) * ((((1 / 2 : ℂ) + (((cells i.castSucc : ℚ) : ℝ) : ℂ) * I)) + 6) / 12096000000000))).im ^ 2) ∧
        ((((((( 2 : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * (-(((Real.log (2 : ℝ) : ℝ) : ℂ) * I)) * Complex.exp (-(((((cells i.castSucc : ℚ) : ℝ) * Real.log (2 : ℝ) : ℝ)) : ℂ) * I) + ((( 3 : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * (-(((Real.log (3 : ℝ) : ℝ) : ℂ) * I)) * Complex.exp (-(((((cells i.castSucc : ℚ) : ℝ) * Real.log (3 : ℝ) : ℝ)) : ℂ) * I) + ((( 4 : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * (-(((Real.log (4 : ℝ) : ℝ) : ℂ) * I)) * Complex.exp (-(((((cells i.castSucc : ℚ) : ℝ) * Real.log (4 : ℝ) : ℝ)) : ℂ) * I) + ((( 5 : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * (-(((Real.log (5 : ℝ) : ℝ) : ℂ) * I)) * Complex.exp (-(((((cells i.castSucc : ℚ) : ℝ) * Real.log (5 : ℝ) : ℝ)) : ℂ) * I) + ((( 6 : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * (-(((Real.log (6 : ℝ) : ℝ) : ℂ) * I)) * Complex.exp (-(((((cells i.castSucc : ℚ) : ℝ) * Real.log (6 : ℝ) : ℝ)) : ℂ) * I) + ((( 7 : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * (-(((Real.log (7 : ℝ) : ℝ) : ℂ) * I)) * Complex.exp (-(((((cells i.castSucc : ℚ) : ℝ) * Real.log (7 : ℝ) : ℝ)) : ℂ) * I) + ((( 8 : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * (-(((Real.log (8 : ℝ) : ℝ) : ℂ) * I)) * Complex.exp (-(((((cells i.castSucc : ℚ) : ℝ) * Real.log (8 : ℝ) : ℝ)) : ℂ) * I) + ((( 9 : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * (-(((Real.log (9 : ℝ) : ℝ) : ℂ) * I)) * Complex.exp (-(((((cells i.castSucc : ℚ) : ℝ) * Real.log (9 : ℝ) : ℝ)) : ℂ) * I) + ((( 10 : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * Complex.exp (-(((((cells i.castSucc : ℚ) : ℝ) * Real.log (10 : ℝ) : ℝ)) : ℂ) * I) * (I * ((-10 / ((((1 / 2 : ℂ) + (((cells i.castSucc : ℚ) : ℝ) : ℂ) * I)) - 1) ^ 2 + 1 / 120 - (3 * (((1 / 2 : ℂ) + (((cells i.castSucc : ℚ) : ℝ) : ℂ) * I)) ^ 2 + 6 * (((1 / 2 : ℂ) + (((cells i.castSucc : ℚ) : ℝ) : ℂ) * I)) + 2) / 720000 + (5 * (((1 / 2 : ℂ) + (((cells i.castSucc : ℚ) : ℝ) : ℂ) * I)) ^ 4 + 40 * (((1 / 2 : ℂ) + (((cells i.castSucc : ℚ) : ℝ) : ℂ) * I)) ^ 3 + 105 * (((1 / 2 : ℂ) + (((cells i.castSucc : ℚ) : ℝ) : ℂ) * I)) ^ 2 + 100 * (((1 / 2 : ℂ) + (((cells i.castSucc : ℚ) : ℝ) : ℂ) * I)) + 24) / 3024000000 - (7 * (((1 / 2 : ℂ) + (((cells i.castSucc : ℚ) : ℝ) : ℂ) * I)) ^ 6 + 126 * (((1 / 2 : ℂ) + (((cells i.castSucc : ℚ) : ℝ) : ℂ) * I)) ^ 5 + 875 * (((1 / 2 : ℂ) + (((cells i.castSucc : ℚ) : ℝ) : ℂ) * I)) ^ 4 + 2940 * (((1 / 2 : ℂ) + (((cells i.castSucc : ℚ) : ℝ) : ℂ) * I)) ^ 3 + 4872 * (((1 / 2 : ℂ) + (((cells i.castSucc : ℚ) : ℝ) : ℂ) * I)) ^ 2 + 3528 * (((1 / 2 : ℂ) + (((cells i.castSucc : ℚ) : ℝ) : ℂ) * I)) + 720) / 12096000000000) - ((Real.log (10 : ℝ) : ℝ) : ℂ) * (10 / ((((1 / 2 : ℂ) + (((cells i.castSucc : ℚ) : ℝ) : ℂ) * I)) - 1) + 1 / 2 + (((1 / 2 : ℂ) + (((cells i.castSucc : ℚ) : ℝ) : ℂ) * I)) / 120 - (((1 / 2 : ℂ) + (((cells i.castSucc : ℚ) : ℝ) : ℂ) * I)) * ((((1 / 2 : ℂ) + (((cells i.castSucc : ℚ) : ℝ) : ℂ) * I)) + 1) * ((((1 / 2 : ℂ) + (((cells i.castSucc : ℚ) : ℝ) : ℂ) * I)) + 2) / 720000 + (((1 / 2 : ℂ) + (((cells i.castSucc : ℚ) : ℝ) : ℂ) * I)) * ((((1 / 2 : ℂ) + (((cells i.castSucc : ℚ) : ℝ) : ℂ) * I)) + 1) * ((((1 / 2 : ℂ) + (((cells i.castSucc : ℚ) : ℝ) : ℂ) * I)) + 2) * ((((1 / 2 : ℂ) + (((cells i.castSucc : ℚ) : ℝ) : ℂ) * I)) + 3) * ((((1 / 2 : ℂ) + (((cells i.castSucc : ℚ) : ℝ) : ℂ) * I)) + 4) / 3024000000 - (((1 / 2 : ℂ) + (((cells i.castSucc : ℚ) : ℝ) : ℂ) * I)) * ((((1 / 2 : ℂ) + (((cells i.castSucc : ℚ) : ℝ) : ℂ) * I)) + 1) * ((((1 / 2 : ℂ) + (((cells i.castSucc : ℚ) : ℝ) : ℂ) * I)) + 2) * ((((1 / 2 : ℂ) + (((cells i.castSucc : ℚ) : ℝ) : ℂ) * I)) + 3) * ((((1 / 2 : ℂ) + (((cells i.castSucc : ℚ) : ℝ) : ℂ) * I)) + 4) * ((((1 / 2 : ℂ) + (((cells i.castSucc : ℚ) : ℝ) : ℂ) * I)) + 5) * ((((1 / 2 : ℂ) + (((cells i.castSucc : ℚ) : ℝ) : ℂ) * I)) + 6) / 12096000000000))))).re ^ 2 + ((((( 2 : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * (-(((Real.log (2 : ℝ) : ℝ) : ℂ) * I)) * Complex.exp (-(((((cells i.castSucc : ℚ) : ℝ) * Real.log (2 : ℝ) : ℝ)) : ℂ) * I) + ((( 3 : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * (-(((Real.log (3 : ℝ) : ℝ) : ℂ) * I)) * Complex.exp (-(((((cells i.castSucc : ℚ) : ℝ) * Real.log (3 : ℝ) : ℝ)) : ℂ) * I) + ((( 4 : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * (-(((Real.log (4 : ℝ) : ℝ) : ℂ) * I)) * Complex.exp (-(((((cells i.castSucc : ℚ) : ℝ) * Real.log (4 : ℝ) : ℝ)) : ℂ) * I) + ((( 5 : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * (-(((Real.log (5 : ℝ) : ℝ) : ℂ) * I)) * Complex.exp (-(((((cells i.castSucc : ℚ) : ℝ) * Real.log (5 : ℝ) : ℝ)) : ℂ) * I) + ((( 6 : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * (-(((Real.log (6 : ℝ) : ℝ) : ℂ) * I)) * Complex.exp (-(((((cells i.castSucc : ℚ) : ℝ) * Real.log (6 : ℝ) : ℝ)) : ℂ) * I) + ((( 7 : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * (-(((Real.log (7 : ℝ) : ℝ) : ℂ) * I)) * Complex.exp (-(((((cells i.castSucc : ℚ) : ℝ) * Real.log (7 : ℝ) : ℝ)) : ℂ) * I) + ((( 8 : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * (-(((Real.log (8 : ℝ) : ℝ) : ℂ) * I)) * Complex.exp (-(((((cells i.castSucc : ℚ) : ℝ) * Real.log (8 : ℝ) : ℝ)) : ℂ) * I) + ((( 9 : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * (-(((Real.log (9 : ℝ) : ℝ) : ℂ) * I)) * Complex.exp (-(((((cells i.castSucc : ℚ) : ℝ) * Real.log (9 : ℝ) : ℝ)) : ℂ) * I) + ((( 10 : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * Complex.exp (-(((((cells i.castSucc : ℚ) : ℝ) * Real.log (10 : ℝ) : ℝ)) : ℂ) * I) * (I * ((-10 / ((((1 / 2 : ℂ) + (((cells i.castSucc : ℚ) : ℝ) : ℂ) * I)) - 1) ^ 2 + 1 / 120 - (3 * (((1 / 2 : ℂ) + (((cells i.castSucc : ℚ) : ℝ) : ℂ) * I)) ^ 2 + 6 * (((1 / 2 : ℂ) + (((cells i.castSucc : ℚ) : ℝ) : ℂ) * I)) + 2) / 720000 + (5 * (((1 / 2 : ℂ) + (((cells i.castSucc : ℚ) : ℝ) : ℂ) * I)) ^ 4 + 40 * (((1 / 2 : ℂ) + (((cells i.castSucc : ℚ) : ℝ) : ℂ) * I)) ^ 3 + 105 * (((1 / 2 : ℂ) + (((cells i.castSucc : ℚ) : ℝ) : ℂ) * I)) ^ 2 + 100 * (((1 / 2 : ℂ) + (((cells i.castSucc : ℚ) : ℝ) : ℂ) * I)) + 24) / 3024000000 - (7 * (((1 / 2 : ℂ) + (((cells i.castSucc : ℚ) : ℝ) : ℂ) * I)) ^ 6 + 126 * (((1 / 2 : ℂ) + (((cells i.castSucc : ℚ) : ℝ) : ℂ) * I)) ^ 5 + 875 * (((1 / 2 : ℂ) + (((cells i.castSucc : ℚ) : ℝ) : ℂ) * I)) ^ 4 + 2940 * (((1 / 2 : ℂ) + (((cells i.castSucc : ℚ) : ℝ) : ℂ) * I)) ^ 3 + 4872 * (((1 / 2 : ℂ) + (((cells i.castSucc : ℚ) : ℝ) : ℂ) * I)) ^ 2 + 3528 * (((1 / 2 : ℂ) + (((cells i.castSucc : ℚ) : ℝ) : ℂ) * I)) + 720) / 12096000000000) - ((Real.log (10 : ℝ) : ℝ) : ℂ) * (10 / ((((1 / 2 : ℂ) + (((cells i.castSucc : ℚ) : ℝ) : ℂ) * I)) - 1) + 1 / 2 + (((1 / 2 : ℂ) + (((cells i.castSucc : ℚ) : ℝ) : ℂ) * I)) / 120 - (((1 / 2 : ℂ) + (((cells i.castSucc : ℚ) : ℝ) : ℂ) * I)) * ((((1 / 2 : ℂ) + (((cells i.castSucc : ℚ) : ℝ) : ℂ) * I)) + 1) * ((((1 / 2 : ℂ) + (((cells i.castSucc : ℚ) : ℝ) : ℂ) * I)) + 2) / 720000 + (((1 / 2 : ℂ) + (((cells i.castSucc : ℚ) : ℝ) : ℂ) * I)) * ((((1 / 2 : ℂ) + (((cells i.castSucc : ℚ) : ℝ) : ℂ) * I)) + 1) * ((((1 / 2 : ℂ) + (((cells i.castSucc : ℚ) : ℝ) : ℂ) * I)) + 2) * ((((1 / 2 : ℂ) + (((cells i.castSucc : ℚ) : ℝ) : ℂ) * I)) + 3) * ((((1 / 2 : ℂ) + (((cells i.castSucc : ℚ) : ℝ) : ℂ) * I)) + 4) / 3024000000 - (((1 / 2 : ℂ) + (((cells i.castSucc : ℚ) : ℝ) : ℂ) * I)) * ((((1 / 2 : ℂ) + (((cells i.castSucc : ℚ) : ℝ) : ℂ) * I)) + 1) * ((((1 / 2 : ℂ) + (((cells i.castSucc : ℚ) : ℝ) : ℂ) * I)) + 2) * ((((1 / 2 : ℂ) + (((cells i.castSucc : ℚ) : ℝ) : ℂ) * I)) + 3) * ((((1 / 2 : ℂ) + (((cells i.castSucc : ℚ) : ℝ) : ℂ) * I)) + 4) * ((((1 / 2 : ℂ) + (((cells i.castSucc : ℚ) : ℝ) : ℂ) * I)) + 5) * ((((1 / 2 : ℂ) + (((cells i.castSucc : ℚ) : ℝ) : ℂ) * I)) + 6) / 12096000000000))))).im ^ 2) ≤ ((dUp i : ℝ)) ^ 2)) := by
  let cellsQ : Fin 35 → ℚ := ![
    14.135, 14.135222, 14.135663, 14.136535, 14.138238, 14.141497, 14.147526, 14.158136, 14.175662, 14.202687, 14.241718, 14.294979,
    14.364346, 14.451376, 14.557361, 14.683377, 14.830319, 14.998908, 15.18968, 15.402953, 15.638771, 15.896827, 16.176375, 16.476122,
    16.794125, 17.127701, 17.473374, 17.826875, 18.183231, 18.536939, 18.882233, 19.213407, 19.525152, 19.812848, 20
  ]
  let aLowQ : Fin 34 → ℚ := ![
    0.0002025, 0.0003784, 0.0007282, 0.0014199, 0.0027713, 0.0053584, 0.010148, 0.0185883, 0.0325616, 0.0541835, 0.0855673, 0.128678,
    0.1852877, 0.2569852, 0.3451799, 0.4510661, 0.5755333, 0.7189958, 0.8811455, 1.0606198, 1.2545953, 1.4583457, 1.6648488, 1.8645609,
    2.0455461, 2.1941483, 2.2963383, 2.3397007, 2.3157595, 2.2220846, 2.0634381, 1.8514774, 1.602941, 1.336834
  ]
  let dUpQ : Fin 34 → ℚ := ![
    0.79323, 0.79326, 0.79332, 0.79343, 0.79365, 0.79408, 0.79487, 0.79625, 0.79854, 0.80207, 0.80717, 0.81415,
    0.82326, 0.83472, 0.84871, 0.86538, 0.88483, 0.90714, 0.93231, 0.96024, 0.99075, 1.02348, 1.05789, 1.09321,
    1.12843, 1.1623, 1.19339, 1.22021, 1.2414, 1.25584, 1.26296, 1.2628, 1.25609, 1.24411
  ]
  refine ⟨cellsQ, aLowQ, dUpQ, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · dsimp only [cellsQ]; decide +kernel
  · dsimp only [cellsQ]; decide +kernel
  · dsimp only [cellsQ]; decide +kernel
  · dsimp only [cellsQ]; decide +kernel
  · dsimp only [aLowQ]; decide +kernel
  · dsimp only [dUpQ]; decide +kernel
  · dsimp only [cellsQ, aLowQ, dUpQ]
    have hc := cell_table_z4q8x
    dsimp only at hc
    exact hc
  · dsimp only [cellsQ, aLowQ, dUpQ]
    have hp := point_bounds_z4q8x
    dsimp only at hp
    exact hp
/-- Lipschitz bound on `A'` on `[14, 20]`. -/
private lemma Aderiv_lipschitz_z4q8x {u v : ℝ} (hu : 14 ≤ u) (huv : u ≤ v) (hv : v ≤ 20) :
    let F : ℝ → ℂ := fun x => (((( 2 : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * (-(((Real.log (2 : ℝ) : ℝ) : ℂ) * I)) * Complex.exp (-(((x * Real.log (2 : ℝ) : ℝ)) : ℂ) * I) + ((( 3 : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * (-(((Real.log (3 : ℝ) : ℝ) : ℂ) * I)) * Complex.exp (-(((x * Real.log (3 : ℝ) : ℝ)) : ℂ) * I) + ((( 4 : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * (-(((Real.log (4 : ℝ) : ℝ) : ℂ) * I)) * Complex.exp (-(((x * Real.log (4 : ℝ) : ℝ)) : ℂ) * I) + ((( 5 : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * (-(((Real.log (5 : ℝ) : ℝ) : ℂ) * I)) * Complex.exp (-(((x * Real.log (5 : ℝ) : ℝ)) : ℂ) * I) + ((( 6 : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * (-(((Real.log (6 : ℝ) : ℝ) : ℂ) * I)) * Complex.exp (-(((x * Real.log (6 : ℝ) : ℝ)) : ℂ) * I) + ((( 7 : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * (-(((Real.log (7 : ℝ) : ℝ) : ℂ) * I)) * Complex.exp (-(((x * Real.log (7 : ℝ) : ℝ)) : ℂ) * I) + ((( 8 : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * (-(((Real.log (8 : ℝ) : ℝ) : ℂ) * I)) * Complex.exp (-(((x * Real.log (8 : ℝ) : ℝ)) : ℂ) * I) + ((( 9 : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * (-(((Real.log (9 : ℝ) : ℝ) : ℂ) * I)) * Complex.exp (-(((x * Real.log (9 : ℝ) : ℝ)) : ℂ) * I) + ((( 10 : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * Complex.exp (-(((x * Real.log (10 : ℝ) : ℝ)) : ℂ) * I) * (I * ((-10 / ((((1 / 2 : ℂ) + (x : ℂ) * I)) - 1) ^ 2 + 1 / 120 - (3 * (((1 / 2 : ℂ) + (x : ℂ) * I)) ^ 2 + 6 * (((1 / 2 : ℂ) + (x : ℂ) * I)) + 2) / 720000 + (5 * (((1 / 2 : ℂ) + (x : ℂ) * I)) ^ 4 + 40 * (((1 / 2 : ℂ) + (x : ℂ) * I)) ^ 3 + 105 * (((1 / 2 : ℂ) + (x : ℂ) * I)) ^ 2 + 100 * (((1 / 2 : ℂ) + (x : ℂ) * I)) + 24) / 3024000000 - (7 * (((1 / 2 : ℂ) + (x : ℂ) * I)) ^ 6 + 126 * (((1 / 2 : ℂ) + (x : ℂ) * I)) ^ 5 + 875 * (((1 / 2 : ℂ) + (x : ℂ) * I)) ^ 4 + 2940 * (((1 / 2 : ℂ) + (x : ℂ) * I)) ^ 3 + 4872 * (((1 / 2 : ℂ) + (x : ℂ) * I)) ^ 2 + 3528 * (((1 / 2 : ℂ) + (x : ℂ) * I)) + 720) / 12096000000000) - ((Real.log (10 : ℝ) : ℝ) : ℂ) * (10 / ((((1 / 2 : ℂ) + (x : ℂ) * I)) - 1) + 1 / 2 + (((1 / 2 : ℂ) + (x : ℂ) * I)) / 120 - (((1 / 2 : ℂ) + (x : ℂ) * I)) * ((((1 / 2 : ℂ) + (x : ℂ) * I)) + 1) * ((((1 / 2 : ℂ) + (x : ℂ) * I)) + 2) / 720000 + (((1 / 2 : ℂ) + (x : ℂ) * I)) * ((((1 / 2 : ℂ) + (x : ℂ) * I)) + 1) * ((((1 / 2 : ℂ) + (x : ℂ) * I)) + 2) * ((((1 / 2 : ℂ) + (x : ℂ) * I)) + 3) * ((((1 / 2 : ℂ) + (x : ℂ) * I)) + 4) / 3024000000 - (((1 / 2 : ℂ) + (x : ℂ) * I)) * ((((1 / 2 : ℂ) + (x : ℂ) * I)) + 1) * ((((1 / 2 : ℂ) + (x : ℂ) * I)) + 2) * ((((1 / 2 : ℂ) + (x : ℂ) * I)) + 3) * ((((1 / 2 : ℂ) + (x : ℂ) * I)) + 4) * ((((1 / 2 : ℂ) + (x : ℂ) * I)) + 5) * ((((1 / 2 : ℂ) + (x : ℂ) * I)) + 6) / 12096000000000))))
    ‖F v - F u‖ ≤ 15 * (v - u) := by
  dsimp only
  have hderiv : ∀ x ∈ Set.Icc u v,
      HasDerivWithinAt (fun x => (((( 2 : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * (-(((Real.log (2 : ℝ) : ℝ) : ℂ) * I)) * Complex.exp (-(((x * Real.log (2 : ℝ) : ℝ)) : ℂ) * I) + ((( 3 : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * (-(((Real.log (3 : ℝ) : ℝ) : ℂ) * I)) * Complex.exp (-(((x * Real.log (3 : ℝ) : ℝ)) : ℂ) * I) + ((( 4 : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * (-(((Real.log (4 : ℝ) : ℝ) : ℂ) * I)) * Complex.exp (-(((x * Real.log (4 : ℝ) : ℝ)) : ℂ) * I) + ((( 5 : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * (-(((Real.log (5 : ℝ) : ℝ) : ℂ) * I)) * Complex.exp (-(((x * Real.log (5 : ℝ) : ℝ)) : ℂ) * I) + ((( 6 : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * (-(((Real.log (6 : ℝ) : ℝ) : ℂ) * I)) * Complex.exp (-(((x * Real.log (6 : ℝ) : ℝ)) : ℂ) * I) + ((( 7 : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * (-(((Real.log (7 : ℝ) : ℝ) : ℂ) * I)) * Complex.exp (-(((x * Real.log (7 : ℝ) : ℝ)) : ℂ) * I) + ((( 8 : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * (-(((Real.log (8 : ℝ) : ℝ) : ℂ) * I)) * Complex.exp (-(((x * Real.log (8 : ℝ) : ℝ)) : ℂ) * I) + ((( 9 : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * (-(((Real.log (9 : ℝ) : ℝ) : ℂ) * I)) * Complex.exp (-(((x * Real.log (9 : ℝ) : ℝ)) : ℂ) * I) + ((( 10 : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * Complex.exp (-(((x * Real.log (10 : ℝ) : ℝ)) : ℂ) * I) * (I * ((-10 / ((((1 / 2 : ℂ) + (x : ℂ) * I)) - 1) ^ 2 + 1 / 120 - (3 * (((1 / 2 : ℂ) + (x : ℂ) * I)) ^ 2 + 6 * (((1 / 2 : ℂ) + (x : ℂ) * I)) + 2) / 720000 + (5 * (((1 / 2 : ℂ) + (x : ℂ) * I)) ^ 4 + 40 * (((1 / 2 : ℂ) + (x : ℂ) * I)) ^ 3 + 105 * (((1 / 2 : ℂ) + (x : ℂ) * I)) ^ 2 + 100 * (((1 / 2 : ℂ) + (x : ℂ) * I)) + 24) / 3024000000 - (7 * (((1 / 2 : ℂ) + (x : ℂ) * I)) ^ 6 + 126 * (((1 / 2 : ℂ) + (x : ℂ) * I)) ^ 5 + 875 * (((1 / 2 : ℂ) + (x : ℂ) * I)) ^ 4 + 2940 * (((1 / 2 : ℂ) + (x : ℂ) * I)) ^ 3 + 4872 * (((1 / 2 : ℂ) + (x : ℂ) * I)) ^ 2 + 3528 * (((1 / 2 : ℂ) + (x : ℂ) * I)) + 720) / 12096000000000) - ((Real.log (10 : ℝ) : ℝ) : ℂ) * (10 / ((((1 / 2 : ℂ) + (x : ℂ) * I)) - 1) + 1 / 2 + (((1 / 2 : ℂ) + (x : ℂ) * I)) / 120 - (((1 / 2 : ℂ) + (x : ℂ) * I)) * ((((1 / 2 : ℂ) + (x : ℂ) * I)) + 1) * ((((1 / 2 : ℂ) + (x : ℂ) * I)) + 2) / 720000 + (((1 / 2 : ℂ) + (x : ℂ) * I)) * ((((1 / 2 : ℂ) + (x : ℂ) * I)) + 1) * ((((1 / 2 : ℂ) + (x : ℂ) * I)) + 2) * ((((1 / 2 : ℂ) + (x : ℂ) * I)) + 3) * ((((1 / 2 : ℂ) + (x : ℂ) * I)) + 4) / 3024000000 - (((1 / 2 : ℂ) + (x : ℂ) * I)) * ((((1 / 2 : ℂ) + (x : ℂ) * I)) + 1) * ((((1 / 2 : ℂ) + (x : ℂ) * I)) + 2) * ((((1 / 2 : ℂ) + (x : ℂ) * I)) + 3) * ((((1 / 2 : ℂ) + (x : ℂ) * I)) + 4) * ((((1 / 2 : ℂ) + (x : ℂ) * I)) + 5) * ((((1 / 2 : ℂ) + (x : ℂ) * I)) + 6) / 12096000000000))))) ((- (((( 2 : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * (((Real.log (2 : ℝ) : ℝ) : ℂ) ^ 2) * Complex.exp (-(((x * Real.log (2 : ℝ) : ℝ)) : ℂ) * I)) + - (((( 3 : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * (((Real.log (3 : ℝ) : ℝ) : ℂ) ^ 2) * Complex.exp (-(((x * Real.log (3 : ℝ) : ℝ)) : ℂ) * I)) + - (((( 4 : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * (((Real.log (4 : ℝ) : ℝ) : ℂ) ^ 2) * Complex.exp (-(((x * Real.log (4 : ℝ) : ℝ)) : ℂ) * I)) + - (((( 5 : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * (((Real.log (5 : ℝ) : ℝ) : ℂ) ^ 2) * Complex.exp (-(((x * Real.log (5 : ℝ) : ℝ)) : ℂ) * I)) + - (((( 6 : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * (((Real.log (6 : ℝ) : ℝ) : ℂ) ^ 2) * Complex.exp (-(((x * Real.log (6 : ℝ) : ℝ)) : ℂ) * I)) + - (((( 7 : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * (((Real.log (7 : ℝ) : ℝ) : ℂ) ^ 2) * Complex.exp (-(((x * Real.log (7 : ℝ) : ℝ)) : ℂ) * I)) + - (((( 8 : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * (((Real.log (8 : ℝ) : ℝ) : ℂ) ^ 2) * Complex.exp (-(((x * Real.log (8 : ℝ) : ℝ)) : ℂ) * I)) + - (((( 9 : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * (((Real.log (9 : ℝ) : ℝ) : ℂ) ^ 2) * Complex.exp (-(((x * Real.log (9 : ℝ) : ℝ)) : ℂ) * I)) + ((( 10 : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * Complex.exp (-(((x * Real.log (10 : ℝ) : ℝ)) : ℂ) * I) * (-(20 / ((((1 / 2 : ℂ) + (x : ℂ) * I)) - 1) ^ 3 - (6 * (((1 / 2 : ℂ) + (x : ℂ) * I)) + 6) / 720000 + (20 * (((1 / 2 : ℂ) + (x : ℂ) * I)) ^ 3 + 120 * (((1 / 2 : ℂ) + (x : ℂ) * I)) ^ 2 + 210 * (((1 / 2 : ℂ) + (x : ℂ) * I)) + 100) / 3024000000 - (42 * (((1 / 2 : ℂ) + (x : ℂ) * I)) ^ 5 + 630 * (((1 / 2 : ℂ) + (x : ℂ) * I)) ^ 4 + 3500 * (((1 / 2 : ℂ) + (x : ℂ) * I)) ^ 3 + 8820 * (((1 / 2 : ℂ) + (x : ℂ) * I)) ^ 2 + 9744 * (((1 / 2 : ℂ) + (x : ℂ) * I)) + 3528) / 12096000000000) + 2 * ((Real.log (10 : ℝ) : ℝ) : ℂ) * (-10 / ((((1 / 2 : ℂ) + (x : ℂ) * I)) - 1) ^ 2 + 1 / 120 - (3 * (((1 / 2 : ℂ) + (x : ℂ) * I)) ^ 2 + 6 * (((1 / 2 : ℂ) + (x : ℂ) * I)) + 2) / 720000 + (5 * (((1 / 2 : ℂ) + (x : ℂ) * I)) ^ 4 + 40 * (((1 / 2 : ℂ) + (x : ℂ) * I)) ^ 3 + 105 * (((1 / 2 : ℂ) + (x : ℂ) * I)) ^ 2 + 100 * (((1 / 2 : ℂ) + (x : ℂ) * I)) + 24) / 3024000000 - (7 * (((1 / 2 : ℂ) + (x : ℂ) * I)) ^ 6 + 126 * (((1 / 2 : ℂ) + (x : ℂ) * I)) ^ 5 + 875 * (((1 / 2 : ℂ) + (x : ℂ) * I)) ^ 4 + 2940 * (((1 / 2 : ℂ) + (x : ℂ) * I)) ^ 3 + 4872 * (((1 / 2 : ℂ) + (x : ℂ) * I)) ^ 2 + 3528 * (((1 / 2 : ℂ) + (x : ℂ) * I)) + 720) / 12096000000000) - (((Real.log (10 : ℝ) : ℝ) : ℂ) ^ 2) * (10 / ((((1 / 2 : ℂ) + (x : ℂ) * I)) - 1) + 1 / 2 + (((1 / 2 : ℂ) + (x : ℂ) * I)) / 120 - (((1 / 2 : ℂ) + (x : ℂ) * I)) * ((((1 / 2 : ℂ) + (x : ℂ) * I)) + 1) * ((((1 / 2 : ℂ) + (x : ℂ) * I)) + 2) / 720000 + (((1 / 2 : ℂ) + (x : ℂ) * I)) * ((((1 / 2 : ℂ) + (x : ℂ) * I)) + 1) * ((((1 / 2 : ℂ) + (x : ℂ) * I)) + 2) * ((((1 / 2 : ℂ) + (x : ℂ) * I)) + 3) * ((((1 / 2 : ℂ) + (x : ℂ) * I)) + 4) / 3024000000 - (((1 / 2 : ℂ) + (x : ℂ) * I)) * ((((1 / 2 : ℂ) + (x : ℂ) * I)) + 1) * ((((1 / 2 : ℂ) + (x : ℂ) * I)) + 2) * ((((1 / 2 : ℂ) + (x : ℂ) * I)) + 3) * ((((1 / 2 : ℂ) + (x : ℂ) * I)) + 4) * ((((1 / 2 : ℂ) + (x : ℂ) * I)) + 5) * ((((1 / 2 : ℂ) + (x : ℂ) * I)) + 6) / 12096000000000)))) (Set.Icc u v) x := by
    intro x hx
    exact (hasDerivAt_Aderiv_z4q8x x).hasDerivWithinAt
  have hbound : ∀ x ∈ Set.Ico u v, ‖(- (((( 2 : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * (((Real.log (2 : ℝ) : ℝ) : ℂ) ^ 2) * Complex.exp (-(((x * Real.log (2 : ℝ) : ℝ)) : ℂ) * I)) + - (((( 3 : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * (((Real.log (3 : ℝ) : ℝ) : ℂ) ^ 2) * Complex.exp (-(((x * Real.log (3 : ℝ) : ℝ)) : ℂ) * I)) + - (((( 4 : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * (((Real.log (4 : ℝ) : ℝ) : ℂ) ^ 2) * Complex.exp (-(((x * Real.log (4 : ℝ) : ℝ)) : ℂ) * I)) + - (((( 5 : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * (((Real.log (5 : ℝ) : ℝ) : ℂ) ^ 2) * Complex.exp (-(((x * Real.log (5 : ℝ) : ℝ)) : ℂ) * I)) + - (((( 6 : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * (((Real.log (6 : ℝ) : ℝ) : ℂ) ^ 2) * Complex.exp (-(((x * Real.log (6 : ℝ) : ℝ)) : ℂ) * I)) + - (((( 7 : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * (((Real.log (7 : ℝ) : ℝ) : ℂ) ^ 2) * Complex.exp (-(((x * Real.log (7 : ℝ) : ℝ)) : ℂ) * I)) + - (((( 8 : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * (((Real.log (8 : ℝ) : ℝ) : ℂ) ^ 2) * Complex.exp (-(((x * Real.log (8 : ℝ) : ℝ)) : ℂ) * I)) + - (((( 9 : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * (((Real.log (9 : ℝ) : ℝ) : ℂ) ^ 2) * Complex.exp (-(((x * Real.log (9 : ℝ) : ℝ)) : ℂ) * I)) + ((( 10 : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * Complex.exp (-(((x * Real.log (10 : ℝ) : ℝ)) : ℂ) * I) * (-(20 / ((((1 / 2 : ℂ) + (x : ℂ) * I)) - 1) ^ 3 - (6 * (((1 / 2 : ℂ) + (x : ℂ) * I)) + 6) / 720000 + (20 * (((1 / 2 : ℂ) + (x : ℂ) * I)) ^ 3 + 120 * (((1 / 2 : ℂ) + (x : ℂ) * I)) ^ 2 + 210 * (((1 / 2 : ℂ) + (x : ℂ) * I)) + 100) / 3024000000 - (42 * (((1 / 2 : ℂ) + (x : ℂ) * I)) ^ 5 + 630 * (((1 / 2 : ℂ) + (x : ℂ) * I)) ^ 4 + 3500 * (((1 / 2 : ℂ) + (x : ℂ) * I)) ^ 3 + 8820 * (((1 / 2 : ℂ) + (x : ℂ) * I)) ^ 2 + 9744 * (((1 / 2 : ℂ) + (x : ℂ) * I)) + 3528) / 12096000000000) + 2 * ((Real.log (10 : ℝ) : ℝ) : ℂ) * (-10 / ((((1 / 2 : ℂ) + (x : ℂ) * I)) - 1) ^ 2 + 1 / 120 - (3 * (((1 / 2 : ℂ) + (x : ℂ) * I)) ^ 2 + 6 * (((1 / 2 : ℂ) + (x : ℂ) * I)) + 2) / 720000 + (5 * (((1 / 2 : ℂ) + (x : ℂ) * I)) ^ 4 + 40 * (((1 / 2 : ℂ) + (x : ℂ) * I)) ^ 3 + 105 * (((1 / 2 : ℂ) + (x : ℂ) * I)) ^ 2 + 100 * (((1 / 2 : ℂ) + (x : ℂ) * I)) + 24) / 3024000000 - (7 * (((1 / 2 : ℂ) + (x : ℂ) * I)) ^ 6 + 126 * (((1 / 2 : ℂ) + (x : ℂ) * I)) ^ 5 + 875 * (((1 / 2 : ℂ) + (x : ℂ) * I)) ^ 4 + 2940 * (((1 / 2 : ℂ) + (x : ℂ) * I)) ^ 3 + 4872 * (((1 / 2 : ℂ) + (x : ℂ) * I)) ^ 2 + 3528 * (((1 / 2 : ℂ) + (x : ℂ) * I)) + 720) / 12096000000000) - (((Real.log (10 : ℝ) : ℝ) : ℂ) ^ 2) * (10 / ((((1 / 2 : ℂ) + (x : ℂ) * I)) - 1) + 1 / 2 + (((1 / 2 : ℂ) + (x : ℂ) * I)) / 120 - (((1 / 2 : ℂ) + (x : ℂ) * I)) * ((((1 / 2 : ℂ) + (x : ℂ) * I)) + 1) * ((((1 / 2 : ℂ) + (x : ℂ) * I)) + 2) / 720000 + (((1 / 2 : ℂ) + (x : ℂ) * I)) * ((((1 / 2 : ℂ) + (x : ℂ) * I)) + 1) * ((((1 / 2 : ℂ) + (x : ℂ) * I)) + 2) * ((((1 / 2 : ℂ) + (x : ℂ) * I)) + 3) * ((((1 / 2 : ℂ) + (x : ℂ) * I)) + 4) / 3024000000 - (((1 / 2 : ℂ) + (x : ℂ) * I)) * ((((1 / 2 : ℂ) + (x : ℂ) * I)) + 1) * ((((1 / 2 : ℂ) + (x : ℂ) * I)) + 2) * ((((1 / 2 : ℂ) + (x : ℂ) * I)) + 3) * ((((1 / 2 : ℂ) + (x : ℂ) * I)) + 4) * ((((1 / 2 : ℂ) + (x : ℂ) * I)) + 5) * ((((1 / 2 : ℂ) + (x : ℂ) * I)) + 6) / 12096000000000)))‖ ≤ 15 := by
    intro x hx
    exact norm_Aderiv2_le_15_z4q8x x (le_trans hu hx.1) (le_trans hx.2.le hv)
  have h := norm_image_sub_le_of_norm_deriv_le_segment' (a := u) (b := v)
    (f := fun x => (((( 2 : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * (-(((Real.log (2 : ℝ) : ℝ) : ℂ) * I)) * Complex.exp (-(((x * Real.log (2 : ℝ) : ℝ)) : ℂ) * I) + ((( 3 : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * (-(((Real.log (3 : ℝ) : ℝ) : ℂ) * I)) * Complex.exp (-(((x * Real.log (3 : ℝ) : ℝ)) : ℂ) * I) + ((( 4 : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * (-(((Real.log (4 : ℝ) : ℝ) : ℂ) * I)) * Complex.exp (-(((x * Real.log (4 : ℝ) : ℝ)) : ℂ) * I) + ((( 5 : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * (-(((Real.log (5 : ℝ) : ℝ) : ℂ) * I)) * Complex.exp (-(((x * Real.log (5 : ℝ) : ℝ)) : ℂ) * I) + ((( 6 : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * (-(((Real.log (6 : ℝ) : ℝ) : ℂ) * I)) * Complex.exp (-(((x * Real.log (6 : ℝ) : ℝ)) : ℂ) * I) + ((( 7 : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * (-(((Real.log (7 : ℝ) : ℝ) : ℂ) * I)) * Complex.exp (-(((x * Real.log (7 : ℝ) : ℝ)) : ℂ) * I) + ((( 8 : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * (-(((Real.log (8 : ℝ) : ℝ) : ℂ) * I)) * Complex.exp (-(((x * Real.log (8 : ℝ) : ℝ)) : ℂ) * I) + ((( 9 : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * (-(((Real.log (9 : ℝ) : ℝ) : ℂ) * I)) * Complex.exp (-(((x * Real.log (9 : ℝ) : ℝ)) : ℂ) * I) + ((( 10 : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * Complex.exp (-(((x * Real.log (10 : ℝ) : ℝ)) : ℂ) * I) * (I * ((-10 / ((((1 / 2 : ℂ) + (x : ℂ) * I)) - 1) ^ 2 + 1 / 120 - (3 * (((1 / 2 : ℂ) + (x : ℂ) * I)) ^ 2 + 6 * (((1 / 2 : ℂ) + (x : ℂ) * I)) + 2) / 720000 + (5 * (((1 / 2 : ℂ) + (x : ℂ) * I)) ^ 4 + 40 * (((1 / 2 : ℂ) + (x : ℂ) * I)) ^ 3 + 105 * (((1 / 2 : ℂ) + (x : ℂ) * I)) ^ 2 + 100 * (((1 / 2 : ℂ) + (x : ℂ) * I)) + 24) / 3024000000 - (7 * (((1 / 2 : ℂ) + (x : ℂ) * I)) ^ 6 + 126 * (((1 / 2 : ℂ) + (x : ℂ) * I)) ^ 5 + 875 * (((1 / 2 : ℂ) + (x : ℂ) * I)) ^ 4 + 2940 * (((1 / 2 : ℂ) + (x : ℂ) * I)) ^ 3 + 4872 * (((1 / 2 : ℂ) + (x : ℂ) * I)) ^ 2 + 3528 * (((1 / 2 : ℂ) + (x : ℂ) * I)) + 720) / 12096000000000) - ((Real.log (10 : ℝ) : ℝ) : ℂ) * (10 / ((((1 / 2 : ℂ) + (x : ℂ) * I)) - 1) + 1 / 2 + (((1 / 2 : ℂ) + (x : ℂ) * I)) / 120 - (((1 / 2 : ℂ) + (x : ℂ) * I)) * ((((1 / 2 : ℂ) + (x : ℂ) * I)) + 1) * ((((1 / 2 : ℂ) + (x : ℂ) * I)) + 2) / 720000 + (((1 / 2 : ℂ) + (x : ℂ) * I)) * ((((1 / 2 : ℂ) + (x : ℂ) * I)) + 1) * ((((1 / 2 : ℂ) + (x : ℂ) * I)) + 2) * ((((1 / 2 : ℂ) + (x : ℂ) * I)) + 3) * ((((1 / 2 : ℂ) + (x : ℂ) * I)) + 4) / 3024000000 - (((1 / 2 : ℂ) + (x : ℂ) * I)) * ((((1 / 2 : ℂ) + (x : ℂ) * I)) + 1) * ((((1 / 2 : ℂ) + (x : ℂ) * I)) + 2) * ((((1 / 2 : ℂ) + (x : ℂ) * I)) + 3) * ((((1 / 2 : ℂ) + (x : ℂ) * I)) + 4) * ((((1 / 2 : ℂ) + (x : ℂ) * I)) + 5) * ((((1 / 2 : ℂ) + (x : ℂ) * I)) + 6) / 12096000000000))))) (f' := fun x => (- (((( 2 : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * (((Real.log (2 : ℝ) : ℝ) : ℂ) ^ 2) * Complex.exp (-(((x * Real.log (2 : ℝ) : ℝ)) : ℂ) * I)) + - (((( 3 : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * (((Real.log (3 : ℝ) : ℝ) : ℂ) ^ 2) * Complex.exp (-(((x * Real.log (3 : ℝ) : ℝ)) : ℂ) * I)) + - (((( 4 : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * (((Real.log (4 : ℝ) : ℝ) : ℂ) ^ 2) * Complex.exp (-(((x * Real.log (4 : ℝ) : ℝ)) : ℂ) * I)) + - (((( 5 : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * (((Real.log (5 : ℝ) : ℝ) : ℂ) ^ 2) * Complex.exp (-(((x * Real.log (5 : ℝ) : ℝ)) : ℂ) * I)) + - (((( 6 : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * (((Real.log (6 : ℝ) : ℝ) : ℂ) ^ 2) * Complex.exp (-(((x * Real.log (6 : ℝ) : ℝ)) : ℂ) * I)) + - (((( 7 : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * (((Real.log (7 : ℝ) : ℝ) : ℂ) ^ 2) * Complex.exp (-(((x * Real.log (7 : ℝ) : ℝ)) : ℂ) * I)) + - (((( 8 : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * (((Real.log (8 : ℝ) : ℝ) : ℂ) ^ 2) * Complex.exp (-(((x * Real.log (8 : ℝ) : ℝ)) : ℂ) * I)) + - (((( 9 : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * (((Real.log (9 : ℝ) : ℝ) : ℂ) ^ 2) * Complex.exp (-(((x * Real.log (9 : ℝ) : ℝ)) : ℂ) * I)) + ((( 10 : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * Complex.exp (-(((x * Real.log (10 : ℝ) : ℝ)) : ℂ) * I) * (-(20 / ((((1 / 2 : ℂ) + (x : ℂ) * I)) - 1) ^ 3 - (6 * (((1 / 2 : ℂ) + (x : ℂ) * I)) + 6) / 720000 + (20 * (((1 / 2 : ℂ) + (x : ℂ) * I)) ^ 3 + 120 * (((1 / 2 : ℂ) + (x : ℂ) * I)) ^ 2 + 210 * (((1 / 2 : ℂ) + (x : ℂ) * I)) + 100) / 3024000000 - (42 * (((1 / 2 : ℂ) + (x : ℂ) * I)) ^ 5 + 630 * (((1 / 2 : ℂ) + (x : ℂ) * I)) ^ 4 + 3500 * (((1 / 2 : ℂ) + (x : ℂ) * I)) ^ 3 + 8820 * (((1 / 2 : ℂ) + (x : ℂ) * I)) ^ 2 + 9744 * (((1 / 2 : ℂ) + (x : ℂ) * I)) + 3528) / 12096000000000) + 2 * ((Real.log (10 : ℝ) : ℝ) : ℂ) * (-10 / ((((1 / 2 : ℂ) + (x : ℂ) * I)) - 1) ^ 2 + 1 / 120 - (3 * (((1 / 2 : ℂ) + (x : ℂ) * I)) ^ 2 + 6 * (((1 / 2 : ℂ) + (x : ℂ) * I)) + 2) / 720000 + (5 * (((1 / 2 : ℂ) + (x : ℂ) * I)) ^ 4 + 40 * (((1 / 2 : ℂ) + (x : ℂ) * I)) ^ 3 + 105 * (((1 / 2 : ℂ) + (x : ℂ) * I)) ^ 2 + 100 * (((1 / 2 : ℂ) + (x : ℂ) * I)) + 24) / 3024000000 - (7 * (((1 / 2 : ℂ) + (x : ℂ) * I)) ^ 6 + 126 * (((1 / 2 : ℂ) + (x : ℂ) * I)) ^ 5 + 875 * (((1 / 2 : ℂ) + (x : ℂ) * I)) ^ 4 + 2940 * (((1 / 2 : ℂ) + (x : ℂ) * I)) ^ 3 + 4872 * (((1 / 2 : ℂ) + (x : ℂ) * I)) ^ 2 + 3528 * (((1 / 2 : ℂ) + (x : ℂ) * I)) + 720) / 12096000000000) - (((Real.log (10 : ℝ) : ℝ) : ℂ) ^ 2) * (10 / ((((1 / 2 : ℂ) + (x : ℂ) * I)) - 1) + 1 / 2 + (((1 / 2 : ℂ) + (x : ℂ) * I)) / 120 - (((1 / 2 : ℂ) + (x : ℂ) * I)) * ((((1 / 2 : ℂ) + (x : ℂ) * I)) + 1) * ((((1 / 2 : ℂ) + (x : ℂ) * I)) + 2) / 720000 + (((1 / 2 : ℂ) + (x : ℂ) * I)) * ((((1 / 2 : ℂ) + (x : ℂ) * I)) + 1) * ((((1 / 2 : ℂ) + (x : ℂ) * I)) + 2) * ((((1 / 2 : ℂ) + (x : ℂ) * I)) + 3) * ((((1 / 2 : ℂ) + (x : ℂ) * I)) + 4) / 3024000000 - (((1 / 2 : ℂ) + (x : ℂ) * I)) * ((((1 / 2 : ℂ) + (x : ℂ) * I)) + 1) * ((((1 / 2 : ℂ) + (x : ℂ) * I)) + 2) * ((((1 / 2 : ℂ) + (x : ℂ) * I)) + 3) * ((((1 / 2 : ℂ) + (x : ℂ) * I)) + 4) * ((((1 / 2 : ℂ) + (x : ℂ) * I)) + 5) * ((((1 / 2 : ℂ) + (x : ℂ) * I)) + 6) / 12096000000000)))) (C := 15) hderiv hbound v ⟨huv, le_rfl⟩
  simpa using h
/-- Taylor estimate with linear remainder for `A` on a cell `[u, v]` inside `[14, 20]`. -/
private lemma Aexpr_taylor_z4q8x {u v : ℝ} (hu : 14 ≤ u) (huv : u ≤ v) (hv : v ≤ 20) :
    let F : ℝ → ℂ := fun x => (1 + ((( 2 : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * Complex.exp (-(((x * Real.log (2 : ℝ) : ℝ)) : ℂ) * I) + ((( 3 : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * Complex.exp (-(((x * Real.log (3 : ℝ) : ℝ)) : ℂ) * I) + ((( 4 : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * Complex.exp (-(((x * Real.log (4 : ℝ) : ℝ)) : ℂ) * I) + ((( 5 : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * Complex.exp (-(((x * Real.log (5 : ℝ) : ℝ)) : ℂ) * I) + ((( 6 : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * Complex.exp (-(((x * Real.log (6 : ℝ) : ℝ)) : ℂ) * I) + ((( 7 : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * Complex.exp (-(((x * Real.log (7 : ℝ) : ℝ)) : ℂ) * I) + ((( 8 : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * Complex.exp (-(((x * Real.log (8 : ℝ) : ℝ)) : ℂ) * I) + ((( 9 : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * Complex.exp (-(((x * Real.log (9 : ℝ) : ℝ)) : ℂ) * I) + ((( 10 : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * Complex.exp (-(((x * Real.log (10 : ℝ) : ℝ)) : ℂ) * I) * (10 / ((((1 / 2 : ℂ) + (x : ℂ) * I)) - 1) + 1 / 2 + (((1 / 2 : ℂ) + (x : ℂ) * I)) / 120 - (((1 / 2 : ℂ) + (x : ℂ) * I)) * ((((1 / 2 : ℂ) + (x : ℂ) * I)) + 1) * ((((1 / 2 : ℂ) + (x : ℂ) * I)) + 2) / 720000 + (((1 / 2 : ℂ) + (x : ℂ) * I)) * ((((1 / 2 : ℂ) + (x : ℂ) * I)) + 1) * ((((1 / 2 : ℂ) + (x : ℂ) * I)) + 2) * ((((1 / 2 : ℂ) + (x : ℂ) * I)) + 3) * ((((1 / 2 : ℂ) + (x : ℂ) * I)) + 4) / 3024000000 - (((1 / 2 : ℂ) + (x : ℂ) * I)) * ((((1 / 2 : ℂ) + (x : ℂ) * I)) + 1) * ((((1 / 2 : ℂ) + (x : ℂ) * I)) + 2) * ((((1 / 2 : ℂ) + (x : ℂ) * I)) + 3) * ((((1 / 2 : ℂ) + (x : ℂ) * I)) + 4) * ((((1 / 2 : ℂ) + (x : ℂ) * I)) + 5) * ((((1 / 2 : ℂ) + (x : ℂ) * I)) + 6) / 12096000000000))
    ‖F v - F u‖ ≤ (‖(((( 2 : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * (-(((Real.log (2 : ℝ) : ℝ) : ℂ) * I)) * Complex.exp (-(((u * Real.log (2 : ℝ) : ℝ)) : ℂ) * I) + ((( 3 : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * (-(((Real.log (3 : ℝ) : ℝ) : ℂ) * I)) * Complex.exp (-(((u * Real.log (3 : ℝ) : ℝ)) : ℂ) * I) + ((( 4 : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * (-(((Real.log (4 : ℝ) : ℝ) : ℂ) * I)) * Complex.exp (-(((u * Real.log (4 : ℝ) : ℝ)) : ℂ) * I) + ((( 5 : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * (-(((Real.log (5 : ℝ) : ℝ) : ℂ) * I)) * Complex.exp (-(((u * Real.log (5 : ℝ) : ℝ)) : ℂ) * I) + ((( 6 : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * (-(((Real.log (6 : ℝ) : ℝ) : ℂ) * I)) * Complex.exp (-(((u * Real.log (6 : ℝ) : ℝ)) : ℂ) * I) + ((( 7 : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * (-(((Real.log (7 : ℝ) : ℝ) : ℂ) * I)) * Complex.exp (-(((u * Real.log (7 : ℝ) : ℝ)) : ℂ) * I) + ((( 8 : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * (-(((Real.log (8 : ℝ) : ℝ) : ℂ) * I)) * Complex.exp (-(((u * Real.log (8 : ℝ) : ℝ)) : ℂ) * I) + ((( 9 : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * (-(((Real.log (9 : ℝ) : ℝ) : ℂ) * I)) * Complex.exp (-(((u * Real.log (9 : ℝ) : ℝ)) : ℂ) * I) + ((( 10 : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * Complex.exp (-(((u * Real.log (10 : ℝ) : ℝ)) : ℂ) * I) * (I * ((-10 / ((((1 / 2 : ℂ) + (u : ℂ) * I)) - 1) ^ 2 + 1 / 120 - (3 * (((1 / 2 : ℂ) + (u : ℂ) * I)) ^ 2 + 6 * (((1 / 2 : ℂ) + (u : ℂ) * I)) + 2) / 720000 + (5 * (((1 / 2 : ℂ) + (u : ℂ) * I)) ^ 4 + 40 * (((1 / 2 : ℂ) + (u : ℂ) * I)) ^ 3 + 105 * (((1 / 2 : ℂ) + (u : ℂ) * I)) ^ 2 + 100 * (((1 / 2 : ℂ) + (u : ℂ) * I)) + 24) / 3024000000 - (7 * (((1 / 2 : ℂ) + (u : ℂ) * I)) ^ 6 + 126 * (((1 / 2 : ℂ) + (u : ℂ) * I)) ^ 5 + 875 * (((1 / 2 : ℂ) + (u : ℂ) * I)) ^ 4 + 2940 * (((1 / 2 : ℂ) + (u : ℂ) * I)) ^ 3 + 4872 * (((1 / 2 : ℂ) + (u : ℂ) * I)) ^ 2 + 3528 * (((1 / 2 : ℂ) + (u : ℂ) * I)) + 720) / 12096000000000) - ((Real.log (10 : ℝ) : ℝ) : ℂ) * (10 / ((((1 / 2 : ℂ) + (u : ℂ) * I)) - 1) + 1 / 2 + (((1 / 2 : ℂ) + (u : ℂ) * I)) / 120 - (((1 / 2 : ℂ) + (u : ℂ) * I)) * ((((1 / 2 : ℂ) + (u : ℂ) * I)) + 1) * ((((1 / 2 : ℂ) + (u : ℂ) * I)) + 2) / 720000 + (((1 / 2 : ℂ) + (u : ℂ) * I)) * ((((1 / 2 : ℂ) + (u : ℂ) * I)) + 1) * ((((1 / 2 : ℂ) + (u : ℂ) * I)) + 2) * ((((1 / 2 : ℂ) + (u : ℂ) * I)) + 3) * ((((1 / 2 : ℂ) + (u : ℂ) * I)) + 4) / 3024000000 - (((1 / 2 : ℂ) + (u : ℂ) * I)) * ((((1 / 2 : ℂ) + (u : ℂ) * I)) + 1) * ((((1 / 2 : ℂ) + (u : ℂ) * I)) + 2) * ((((1 / 2 : ℂ) + (u : ℂ) * I)) + 3) * ((((1 / 2 : ℂ) + (u : ℂ) * I)) + 4) * ((((1 / 2 : ℂ) + (u : ℂ) * I)) + 5) * ((((1 / 2 : ℂ) + (u : ℂ) * I)) + 6) / 12096000000000))))‖ + 15 * (v - u)) * (v - u) := by
  dsimp only
  have hderiv : ∀ x ∈ Set.Icc u v,
      HasDerivWithinAt (fun x => (1 + ((( 2 : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * Complex.exp (-(((x * Real.log (2 : ℝ) : ℝ)) : ℂ) * I) + ((( 3 : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * Complex.exp (-(((x * Real.log (3 : ℝ) : ℝ)) : ℂ) * I) + ((( 4 : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * Complex.exp (-(((x * Real.log (4 : ℝ) : ℝ)) : ℂ) * I) + ((( 5 : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * Complex.exp (-(((x * Real.log (5 : ℝ) : ℝ)) : ℂ) * I) + ((( 6 : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * Complex.exp (-(((x * Real.log (6 : ℝ) : ℝ)) : ℂ) * I) + ((( 7 : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * Complex.exp (-(((x * Real.log (7 : ℝ) : ℝ)) : ℂ) * I) + ((( 8 : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * Complex.exp (-(((x * Real.log (8 : ℝ) : ℝ)) : ℂ) * I) + ((( 9 : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * Complex.exp (-(((x * Real.log (9 : ℝ) : ℝ)) : ℂ) * I) + ((( 10 : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * Complex.exp (-(((x * Real.log (10 : ℝ) : ℝ)) : ℂ) * I) * (10 / ((((1 / 2 : ℂ) + (x : ℂ) * I)) - 1) + 1 / 2 + (((1 / 2 : ℂ) + (x : ℂ) * I)) / 120 - (((1 / 2 : ℂ) + (x : ℂ) * I)) * ((((1 / 2 : ℂ) + (x : ℂ) * I)) + 1) * ((((1 / 2 : ℂ) + (x : ℂ) * I)) + 2) / 720000 + (((1 / 2 : ℂ) + (x : ℂ) * I)) * ((((1 / 2 : ℂ) + (x : ℂ) * I)) + 1) * ((((1 / 2 : ℂ) + (x : ℂ) * I)) + 2) * ((((1 / 2 : ℂ) + (x : ℂ) * I)) + 3) * ((((1 / 2 : ℂ) + (x : ℂ) * I)) + 4) / 3024000000 - (((1 / 2 : ℂ) + (x : ℂ) * I)) * ((((1 / 2 : ℂ) + (x : ℂ) * I)) + 1) * ((((1 / 2 : ℂ) + (x : ℂ) * I)) + 2) * ((((1 / 2 : ℂ) + (x : ℂ) * I)) + 3) * ((((1 / 2 : ℂ) + (x : ℂ) * I)) + 4) * ((((1 / 2 : ℂ) + (x : ℂ) * I)) + 5) * ((((1 / 2 : ℂ) + (x : ℂ) * I)) + 6) / 12096000000000))) ((((( 2 : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * (-(((Real.log (2 : ℝ) : ℝ) : ℂ) * I)) * Complex.exp (-(((x * Real.log (2 : ℝ) : ℝ)) : ℂ) * I) + ((( 3 : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * (-(((Real.log (3 : ℝ) : ℝ) : ℂ) * I)) * Complex.exp (-(((x * Real.log (3 : ℝ) : ℝ)) : ℂ) * I) + ((( 4 : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * (-(((Real.log (4 : ℝ) : ℝ) : ℂ) * I)) * Complex.exp (-(((x * Real.log (4 : ℝ) : ℝ)) : ℂ) * I) + ((( 5 : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * (-(((Real.log (5 : ℝ) : ℝ) : ℂ) * I)) * Complex.exp (-(((x * Real.log (5 : ℝ) : ℝ)) : ℂ) * I) + ((( 6 : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * (-(((Real.log (6 : ℝ) : ℝ) : ℂ) * I)) * Complex.exp (-(((x * Real.log (6 : ℝ) : ℝ)) : ℂ) * I) + ((( 7 : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * (-(((Real.log (7 : ℝ) : ℝ) : ℂ) * I)) * Complex.exp (-(((x * Real.log (7 : ℝ) : ℝ)) : ℂ) * I) + ((( 8 : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * (-(((Real.log (8 : ℝ) : ℝ) : ℂ) * I)) * Complex.exp (-(((x * Real.log (8 : ℝ) : ℝ)) : ℂ) * I) + ((( 9 : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * (-(((Real.log (9 : ℝ) : ℝ) : ℂ) * I)) * Complex.exp (-(((x * Real.log (9 : ℝ) : ℝ)) : ℂ) * I) + ((( 10 : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * Complex.exp (-(((x * Real.log (10 : ℝ) : ℝ)) : ℂ) * I) * (I * ((-10 / ((((1 / 2 : ℂ) + (x : ℂ) * I)) - 1) ^ 2 + 1 / 120 - (3 * (((1 / 2 : ℂ) + (x : ℂ) * I)) ^ 2 + 6 * (((1 / 2 : ℂ) + (x : ℂ) * I)) + 2) / 720000 + (5 * (((1 / 2 : ℂ) + (x : ℂ) * I)) ^ 4 + 40 * (((1 / 2 : ℂ) + (x : ℂ) * I)) ^ 3 + 105 * (((1 / 2 : ℂ) + (x : ℂ) * I)) ^ 2 + 100 * (((1 / 2 : ℂ) + (x : ℂ) * I)) + 24) / 3024000000 - (7 * (((1 / 2 : ℂ) + (x : ℂ) * I)) ^ 6 + 126 * (((1 / 2 : ℂ) + (x : ℂ) * I)) ^ 5 + 875 * (((1 / 2 : ℂ) + (x : ℂ) * I)) ^ 4 + 2940 * (((1 / 2 : ℂ) + (x : ℂ) * I)) ^ 3 + 4872 * (((1 / 2 : ℂ) + (x : ℂ) * I)) ^ 2 + 3528 * (((1 / 2 : ℂ) + (x : ℂ) * I)) + 720) / 12096000000000) - ((Real.log (10 : ℝ) : ℝ) : ℂ) * (10 / ((((1 / 2 : ℂ) + (x : ℂ) * I)) - 1) + 1 / 2 + (((1 / 2 : ℂ) + (x : ℂ) * I)) / 120 - (((1 / 2 : ℂ) + (x : ℂ) * I)) * ((((1 / 2 : ℂ) + (x : ℂ) * I)) + 1) * ((((1 / 2 : ℂ) + (x : ℂ) * I)) + 2) / 720000 + (((1 / 2 : ℂ) + (x : ℂ) * I)) * ((((1 / 2 : ℂ) + (x : ℂ) * I)) + 1) * ((((1 / 2 : ℂ) + (x : ℂ) * I)) + 2) * ((((1 / 2 : ℂ) + (x : ℂ) * I)) + 3) * ((((1 / 2 : ℂ) + (x : ℂ) * I)) + 4) / 3024000000 - (((1 / 2 : ℂ) + (x : ℂ) * I)) * ((((1 / 2 : ℂ) + (x : ℂ) * I)) + 1) * ((((1 / 2 : ℂ) + (x : ℂ) * I)) + 2) * ((((1 / 2 : ℂ) + (x : ℂ) * I)) + 3) * ((((1 / 2 : ℂ) + (x : ℂ) * I)) + 4) * ((((1 / 2 : ℂ) + (x : ℂ) * I)) + 5) * ((((1 / 2 : ℂ) + (x : ℂ) * I)) + 6) / 12096000000000))))) (Set.Icc u v) x := by
    intro x hx
    exact (hasDerivAt_Aexpr_z4q8x x).hasDerivWithinAt
  have hbound : ∀ x ∈ Set.Ico u v, ‖(((( 2 : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * (-(((Real.log (2 : ℝ) : ℝ) : ℂ) * I)) * Complex.exp (-(((x * Real.log (2 : ℝ) : ℝ)) : ℂ) * I) + ((( 3 : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * (-(((Real.log (3 : ℝ) : ℝ) : ℂ) * I)) * Complex.exp (-(((x * Real.log (3 : ℝ) : ℝ)) : ℂ) * I) + ((( 4 : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * (-(((Real.log (4 : ℝ) : ℝ) : ℂ) * I)) * Complex.exp (-(((x * Real.log (4 : ℝ) : ℝ)) : ℂ) * I) + ((( 5 : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * (-(((Real.log (5 : ℝ) : ℝ) : ℂ) * I)) * Complex.exp (-(((x * Real.log (5 : ℝ) : ℝ)) : ℂ) * I) + ((( 6 : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * (-(((Real.log (6 : ℝ) : ℝ) : ℂ) * I)) * Complex.exp (-(((x * Real.log (6 : ℝ) : ℝ)) : ℂ) * I) + ((( 7 : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * (-(((Real.log (7 : ℝ) : ℝ) : ℂ) * I)) * Complex.exp (-(((x * Real.log (7 : ℝ) : ℝ)) : ℂ) * I) + ((( 8 : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * (-(((Real.log (8 : ℝ) : ℝ) : ℂ) * I)) * Complex.exp (-(((x * Real.log (8 : ℝ) : ℝ)) : ℂ) * I) + ((( 9 : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * (-(((Real.log (9 : ℝ) : ℝ) : ℂ) * I)) * Complex.exp (-(((x * Real.log (9 : ℝ) : ℝ)) : ℂ) * I) + ((( 10 : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * Complex.exp (-(((x * Real.log (10 : ℝ) : ℝ)) : ℂ) * I) * (I * ((-10 / ((((1 / 2 : ℂ) + (x : ℂ) * I)) - 1) ^ 2 + 1 / 120 - (3 * (((1 / 2 : ℂ) + (x : ℂ) * I)) ^ 2 + 6 * (((1 / 2 : ℂ) + (x : ℂ) * I)) + 2) / 720000 + (5 * (((1 / 2 : ℂ) + (x : ℂ) * I)) ^ 4 + 40 * (((1 / 2 : ℂ) + (x : ℂ) * I)) ^ 3 + 105 * (((1 / 2 : ℂ) + (x : ℂ) * I)) ^ 2 + 100 * (((1 / 2 : ℂ) + (x : ℂ) * I)) + 24) / 3024000000 - (7 * (((1 / 2 : ℂ) + (x : ℂ) * I)) ^ 6 + 126 * (((1 / 2 : ℂ) + (x : ℂ) * I)) ^ 5 + 875 * (((1 / 2 : ℂ) + (x : ℂ) * I)) ^ 4 + 2940 * (((1 / 2 : ℂ) + (x : ℂ) * I)) ^ 3 + 4872 * (((1 / 2 : ℂ) + (x : ℂ) * I)) ^ 2 + 3528 * (((1 / 2 : ℂ) + (x : ℂ) * I)) + 720) / 12096000000000) - ((Real.log (10 : ℝ) : ℝ) : ℂ) * (10 / ((((1 / 2 : ℂ) + (x : ℂ) * I)) - 1) + 1 / 2 + (((1 / 2 : ℂ) + (x : ℂ) * I)) / 120 - (((1 / 2 : ℂ) + (x : ℂ) * I)) * ((((1 / 2 : ℂ) + (x : ℂ) * I)) + 1) * ((((1 / 2 : ℂ) + (x : ℂ) * I)) + 2) / 720000 + (((1 / 2 : ℂ) + (x : ℂ) * I)) * ((((1 / 2 : ℂ) + (x : ℂ) * I)) + 1) * ((((1 / 2 : ℂ) + (x : ℂ) * I)) + 2) * ((((1 / 2 : ℂ) + (x : ℂ) * I)) + 3) * ((((1 / 2 : ℂ) + (x : ℂ) * I)) + 4) / 3024000000 - (((1 / 2 : ℂ) + (x : ℂ) * I)) * ((((1 / 2 : ℂ) + (x : ℂ) * I)) + 1) * ((((1 / 2 : ℂ) + (x : ℂ) * I)) + 2) * ((((1 / 2 : ℂ) + (x : ℂ) * I)) + 3) * ((((1 / 2 : ℂ) + (x : ℂ) * I)) + 4) * ((((1 / 2 : ℂ) + (x : ℂ) * I)) + 5) * ((((1 / 2 : ℂ) + (x : ℂ) * I)) + 6) / 12096000000000))))‖ ≤ ‖(((( 2 : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * (-(((Real.log (2 : ℝ) : ℝ) : ℂ) * I)) * Complex.exp (-(((u * Real.log (2 : ℝ) : ℝ)) : ℂ) * I) + ((( 3 : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * (-(((Real.log (3 : ℝ) : ℝ) : ℂ) * I)) * Complex.exp (-(((u * Real.log (3 : ℝ) : ℝ)) : ℂ) * I) + ((( 4 : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * (-(((Real.log (4 : ℝ) : ℝ) : ℂ) * I)) * Complex.exp (-(((u * Real.log (4 : ℝ) : ℝ)) : ℂ) * I) + ((( 5 : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * (-(((Real.log (5 : ℝ) : ℝ) : ℂ) * I)) * Complex.exp (-(((u * Real.log (5 : ℝ) : ℝ)) : ℂ) * I) + ((( 6 : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * (-(((Real.log (6 : ℝ) : ℝ) : ℂ) * I)) * Complex.exp (-(((u * Real.log (6 : ℝ) : ℝ)) : ℂ) * I) + ((( 7 : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * (-(((Real.log (7 : ℝ) : ℝ) : ℂ) * I)) * Complex.exp (-(((u * Real.log (7 : ℝ) : ℝ)) : ℂ) * I) + ((( 8 : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * (-(((Real.log (8 : ℝ) : ℝ) : ℂ) * I)) * Complex.exp (-(((u * Real.log (8 : ℝ) : ℝ)) : ℂ) * I) + ((( 9 : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * (-(((Real.log (9 : ℝ) : ℝ) : ℂ) * I)) * Complex.exp (-(((u * Real.log (9 : ℝ) : ℝ)) : ℂ) * I) + ((( 10 : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * Complex.exp (-(((u * Real.log (10 : ℝ) : ℝ)) : ℂ) * I) * (I * ((-10 / ((((1 / 2 : ℂ) + (u : ℂ) * I)) - 1) ^ 2 + 1 / 120 - (3 * (((1 / 2 : ℂ) + (u : ℂ) * I)) ^ 2 + 6 * (((1 / 2 : ℂ) + (u : ℂ) * I)) + 2) / 720000 + (5 * (((1 / 2 : ℂ) + (u : ℂ) * I)) ^ 4 + 40 * (((1 / 2 : ℂ) + (u : ℂ) * I)) ^ 3 + 105 * (((1 / 2 : ℂ) + (u : ℂ) * I)) ^ 2 + 100 * (((1 / 2 : ℂ) + (u : ℂ) * I)) + 24) / 3024000000 - (7 * (((1 / 2 : ℂ) + (u : ℂ) * I)) ^ 6 + 126 * (((1 / 2 : ℂ) + (u : ℂ) * I)) ^ 5 + 875 * (((1 / 2 : ℂ) + (u : ℂ) * I)) ^ 4 + 2940 * (((1 / 2 : ℂ) + (u : ℂ) * I)) ^ 3 + 4872 * (((1 / 2 : ℂ) + (u : ℂ) * I)) ^ 2 + 3528 * (((1 / 2 : ℂ) + (u : ℂ) * I)) + 720) / 12096000000000) - ((Real.log (10 : ℝ) : ℝ) : ℂ) * (10 / ((((1 / 2 : ℂ) + (u : ℂ) * I)) - 1) + 1 / 2 + (((1 / 2 : ℂ) + (u : ℂ) * I)) / 120 - (((1 / 2 : ℂ) + (u : ℂ) * I)) * ((((1 / 2 : ℂ) + (u : ℂ) * I)) + 1) * ((((1 / 2 : ℂ) + (u : ℂ) * I)) + 2) / 720000 + (((1 / 2 : ℂ) + (u : ℂ) * I)) * ((((1 / 2 : ℂ) + (u : ℂ) * I)) + 1) * ((((1 / 2 : ℂ) + (u : ℂ) * I)) + 2) * ((((1 / 2 : ℂ) + (u : ℂ) * I)) + 3) * ((((1 / 2 : ℂ) + (u : ℂ) * I)) + 4) / 3024000000 - (((1 / 2 : ℂ) + (u : ℂ) * I)) * ((((1 / 2 : ℂ) + (u : ℂ) * I)) + 1) * ((((1 / 2 : ℂ) + (u : ℂ) * I)) + 2) * ((((1 / 2 : ℂ) + (u : ℂ) * I)) + 3) * ((((1 / 2 : ℂ) + (u : ℂ) * I)) + 4) * ((((1 / 2 : ℂ) + (u : ℂ) * I)) + 5) * ((((1 / 2 : ℂ) + (u : ℂ) * I)) + 6) / 12096000000000))))‖ + 15 * (v - u) := by
    intro x hx
    have hxle : x ≤ v := hx.2.le
    have hlip := Aderiv_lipschitz_z4q8x (u := u) (v := x) hu hx.1 (le_trans hxle hv)
    have hxsub : x - u ≤ v - u := by linarith
    have h1 : ‖(((( 2 : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * (-(((Real.log (2 : ℝ) : ℝ) : ℂ) * I)) * Complex.exp (-(((x * Real.log (2 : ℝ) : ℝ)) : ℂ) * I) + ((( 3 : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * (-(((Real.log (3 : ℝ) : ℝ) : ℂ) * I)) * Complex.exp (-(((x * Real.log (3 : ℝ) : ℝ)) : ℂ) * I) + ((( 4 : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * (-(((Real.log (4 : ℝ) : ℝ) : ℂ) * I)) * Complex.exp (-(((x * Real.log (4 : ℝ) : ℝ)) : ℂ) * I) + ((( 5 : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * (-(((Real.log (5 : ℝ) : ℝ) : ℂ) * I)) * Complex.exp (-(((x * Real.log (5 : ℝ) : ℝ)) : ℂ) * I) + ((( 6 : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * (-(((Real.log (6 : ℝ) : ℝ) : ℂ) * I)) * Complex.exp (-(((x * Real.log (6 : ℝ) : ℝ)) : ℂ) * I) + ((( 7 : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * (-(((Real.log (7 : ℝ) : ℝ) : ℂ) * I)) * Complex.exp (-(((x * Real.log (7 : ℝ) : ℝ)) : ℂ) * I) + ((( 8 : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * (-(((Real.log (8 : ℝ) : ℝ) : ℂ) * I)) * Complex.exp (-(((x * Real.log (8 : ℝ) : ℝ)) : ℂ) * I) + ((( 9 : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * (-(((Real.log (9 : ℝ) : ℝ) : ℂ) * I)) * Complex.exp (-(((x * Real.log (9 : ℝ) : ℝ)) : ℂ) * I) + ((( 10 : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * Complex.exp (-(((x * Real.log (10 : ℝ) : ℝ)) : ℂ) * I) * (I * ((-10 / ((((1 / 2 : ℂ) + (x : ℂ) * I)) - 1) ^ 2 + 1 / 120 - (3 * (((1 / 2 : ℂ) + (x : ℂ) * I)) ^ 2 + 6 * (((1 / 2 : ℂ) + (x : ℂ) * I)) + 2) / 720000 + (5 * (((1 / 2 : ℂ) + (x : ℂ) * I)) ^ 4 + 40 * (((1 / 2 : ℂ) + (x : ℂ) * I)) ^ 3 + 105 * (((1 / 2 : ℂ) + (x : ℂ) * I)) ^ 2 + 100 * (((1 / 2 : ℂ) + (x : ℂ) * I)) + 24) / 3024000000 - (7 * (((1 / 2 : ℂ) + (x : ℂ) * I)) ^ 6 + 126 * (((1 / 2 : ℂ) + (x : ℂ) * I)) ^ 5 + 875 * (((1 / 2 : ℂ) + (x : ℂ) * I)) ^ 4 + 2940 * (((1 / 2 : ℂ) + (x : ℂ) * I)) ^ 3 + 4872 * (((1 / 2 : ℂ) + (x : ℂ) * I)) ^ 2 + 3528 * (((1 / 2 : ℂ) + (x : ℂ) * I)) + 720) / 12096000000000) - ((Real.log (10 : ℝ) : ℝ) : ℂ) * (10 / ((((1 / 2 : ℂ) + (x : ℂ) * I)) - 1) + 1 / 2 + (((1 / 2 : ℂ) + (x : ℂ) * I)) / 120 - (((1 / 2 : ℂ) + (x : ℂ) * I)) * ((((1 / 2 : ℂ) + (x : ℂ) * I)) + 1) * ((((1 / 2 : ℂ) + (x : ℂ) * I)) + 2) / 720000 + (((1 / 2 : ℂ) + (x : ℂ) * I)) * ((((1 / 2 : ℂ) + (x : ℂ) * I)) + 1) * ((((1 / 2 : ℂ) + (x : ℂ) * I)) + 2) * ((((1 / 2 : ℂ) + (x : ℂ) * I)) + 3) * ((((1 / 2 : ℂ) + (x : ℂ) * I)) + 4) / 3024000000 - (((1 / 2 : ℂ) + (x : ℂ) * I)) * ((((1 / 2 : ℂ) + (x : ℂ) * I)) + 1) * ((((1 / 2 : ℂ) + (x : ℂ) * I)) + 2) * ((((1 / 2 : ℂ) + (x : ℂ) * I)) + 3) * ((((1 / 2 : ℂ) + (x : ℂ) * I)) + 4) * ((((1 / 2 : ℂ) + (x : ℂ) * I)) + 5) * ((((1 / 2 : ℂ) + (x : ℂ) * I)) + 6) / 12096000000000)))) - (((( 2 : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * (-(((Real.log (2 : ℝ) : ℝ) : ℂ) * I)) * Complex.exp (-(((u * Real.log (2 : ℝ) : ℝ)) : ℂ) * I) + ((( 3 : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * (-(((Real.log (3 : ℝ) : ℝ) : ℂ) * I)) * Complex.exp (-(((u * Real.log (3 : ℝ) : ℝ)) : ℂ) * I) + ((( 4 : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * (-(((Real.log (4 : ℝ) : ℝ) : ℂ) * I)) * Complex.exp (-(((u * Real.log (4 : ℝ) : ℝ)) : ℂ) * I) + ((( 5 : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * (-(((Real.log (5 : ℝ) : ℝ) : ℂ) * I)) * Complex.exp (-(((u * Real.log (5 : ℝ) : ℝ)) : ℂ) * I) + ((( 6 : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * (-(((Real.log (6 : ℝ) : ℝ) : ℂ) * I)) * Complex.exp (-(((u * Real.log (6 : ℝ) : ℝ)) : ℂ) * I) + ((( 7 : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * (-(((Real.log (7 : ℝ) : ℝ) : ℂ) * I)) * Complex.exp (-(((u * Real.log (7 : ℝ) : ℝ)) : ℂ) * I) + ((( 8 : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * (-(((Real.log (8 : ℝ) : ℝ) : ℂ) * I)) * Complex.exp (-(((u * Real.log (8 : ℝ) : ℝ)) : ℂ) * I) + ((( 9 : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * (-(((Real.log (9 : ℝ) : ℝ) : ℂ) * I)) * Complex.exp (-(((u * Real.log (9 : ℝ) : ℝ)) : ℂ) * I) + ((( 10 : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * Complex.exp (-(((u * Real.log (10 : ℝ) : ℝ)) : ℂ) * I) * (I * ((-10 / ((((1 / 2 : ℂ) + (u : ℂ) * I)) - 1) ^ 2 + 1 / 120 - (3 * (((1 / 2 : ℂ) + (u : ℂ) * I)) ^ 2 + 6 * (((1 / 2 : ℂ) + (u : ℂ) * I)) + 2) / 720000 + (5 * (((1 / 2 : ℂ) + (u : ℂ) * I)) ^ 4 + 40 * (((1 / 2 : ℂ) + (u : ℂ) * I)) ^ 3 + 105 * (((1 / 2 : ℂ) + (u : ℂ) * I)) ^ 2 + 100 * (((1 / 2 : ℂ) + (u : ℂ) * I)) + 24) / 3024000000 - (7 * (((1 / 2 : ℂ) + (u : ℂ) * I)) ^ 6 + 126 * (((1 / 2 : ℂ) + (u : ℂ) * I)) ^ 5 + 875 * (((1 / 2 : ℂ) + (u : ℂ) * I)) ^ 4 + 2940 * (((1 / 2 : ℂ) + (u : ℂ) * I)) ^ 3 + 4872 * (((1 / 2 : ℂ) + (u : ℂ) * I)) ^ 2 + 3528 * (((1 / 2 : ℂ) + (u : ℂ) * I)) + 720) / 12096000000000) - ((Real.log (10 : ℝ) : ℝ) : ℂ) * (10 / ((((1 / 2 : ℂ) + (u : ℂ) * I)) - 1) + 1 / 2 + (((1 / 2 : ℂ) + (u : ℂ) * I)) / 120 - (((1 / 2 : ℂ) + (u : ℂ) * I)) * ((((1 / 2 : ℂ) + (u : ℂ) * I)) + 1) * ((((1 / 2 : ℂ) + (u : ℂ) * I)) + 2) / 720000 + (((1 / 2 : ℂ) + (u : ℂ) * I)) * ((((1 / 2 : ℂ) + (u : ℂ) * I)) + 1) * ((((1 / 2 : ℂ) + (u : ℂ) * I)) + 2) * ((((1 / 2 : ℂ) + (u : ℂ) * I)) + 3) * ((((1 / 2 : ℂ) + (u : ℂ) * I)) + 4) / 3024000000 - (((1 / 2 : ℂ) + (u : ℂ) * I)) * ((((1 / 2 : ℂ) + (u : ℂ) * I)) + 1) * ((((1 / 2 : ℂ) + (u : ℂ) * I)) + 2) * ((((1 / 2 : ℂ) + (u : ℂ) * I)) + 3) * ((((1 / 2 : ℂ) + (u : ℂ) * I)) + 4) * ((((1 / 2 : ℂ) + (u : ℂ) * I)) + 5) * ((((1 / 2 : ℂ) + (u : ℂ) * I)) + 6) / 12096000000000))))‖ ≤ 15 * (v - u) := by
      refine hlip.trans ?_
      nlinarith
    have h2 := norm_add_le ((((( 2 : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * (-(((Real.log (2 : ℝ) : ℝ) : ℂ) * I)) * Complex.exp (-(((x * Real.log (2 : ℝ) : ℝ)) : ℂ) * I) + ((( 3 : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * (-(((Real.log (3 : ℝ) : ℝ) : ℂ) * I)) * Complex.exp (-(((x * Real.log (3 : ℝ) : ℝ)) : ℂ) * I) + ((( 4 : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * (-(((Real.log (4 : ℝ) : ℝ) : ℂ) * I)) * Complex.exp (-(((x * Real.log (4 : ℝ) : ℝ)) : ℂ) * I) + ((( 5 : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * (-(((Real.log (5 : ℝ) : ℝ) : ℂ) * I)) * Complex.exp (-(((x * Real.log (5 : ℝ) : ℝ)) : ℂ) * I) + ((( 6 : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * (-(((Real.log (6 : ℝ) : ℝ) : ℂ) * I)) * Complex.exp (-(((x * Real.log (6 : ℝ) : ℝ)) : ℂ) * I) + ((( 7 : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * (-(((Real.log (7 : ℝ) : ℝ) : ℂ) * I)) * Complex.exp (-(((x * Real.log (7 : ℝ) : ℝ)) : ℂ) * I) + ((( 8 : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * (-(((Real.log (8 : ℝ) : ℝ) : ℂ) * I)) * Complex.exp (-(((x * Real.log (8 : ℝ) : ℝ)) : ℂ) * I) + ((( 9 : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * (-(((Real.log (9 : ℝ) : ℝ) : ℂ) * I)) * Complex.exp (-(((x * Real.log (9 : ℝ) : ℝ)) : ℂ) * I) + ((( 10 : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * Complex.exp (-(((x * Real.log (10 : ℝ) : ℝ)) : ℂ) * I) * (I * ((-10 / ((((1 / 2 : ℂ) + (x : ℂ) * I)) - 1) ^ 2 + 1 / 120 - (3 * (((1 / 2 : ℂ) + (x : ℂ) * I)) ^ 2 + 6 * (((1 / 2 : ℂ) + (x : ℂ) * I)) + 2) / 720000 + (5 * (((1 / 2 : ℂ) + (x : ℂ) * I)) ^ 4 + 40 * (((1 / 2 : ℂ) + (x : ℂ) * I)) ^ 3 + 105 * (((1 / 2 : ℂ) + (x : ℂ) * I)) ^ 2 + 100 * (((1 / 2 : ℂ) + (x : ℂ) * I)) + 24) / 3024000000 - (7 * (((1 / 2 : ℂ) + (x : ℂ) * I)) ^ 6 + 126 * (((1 / 2 : ℂ) + (x : ℂ) * I)) ^ 5 + 875 * (((1 / 2 : ℂ) + (x : ℂ) * I)) ^ 4 + 2940 * (((1 / 2 : ℂ) + (x : ℂ) * I)) ^ 3 + 4872 * (((1 / 2 : ℂ) + (x : ℂ) * I)) ^ 2 + 3528 * (((1 / 2 : ℂ) + (x : ℂ) * I)) + 720) / 12096000000000) - ((Real.log (10 : ℝ) : ℝ) : ℂ) * (10 / ((((1 / 2 : ℂ) + (x : ℂ) * I)) - 1) + 1 / 2 + (((1 / 2 : ℂ) + (x : ℂ) * I)) / 120 - (((1 / 2 : ℂ) + (x : ℂ) * I)) * ((((1 / 2 : ℂ) + (x : ℂ) * I)) + 1) * ((((1 / 2 : ℂ) + (x : ℂ) * I)) + 2) / 720000 + (((1 / 2 : ℂ) + (x : ℂ) * I)) * ((((1 / 2 : ℂ) + (x : ℂ) * I)) + 1) * ((((1 / 2 : ℂ) + (x : ℂ) * I)) + 2) * ((((1 / 2 : ℂ) + (x : ℂ) * I)) + 3) * ((((1 / 2 : ℂ) + (x : ℂ) * I)) + 4) / 3024000000 - (((1 / 2 : ℂ) + (x : ℂ) * I)) * ((((1 / 2 : ℂ) + (x : ℂ) * I)) + 1) * ((((1 / 2 : ℂ) + (x : ℂ) * I)) + 2) * ((((1 / 2 : ℂ) + (x : ℂ) * I)) + 3) * ((((1 / 2 : ℂ) + (x : ℂ) * I)) + 4) * ((((1 / 2 : ℂ) + (x : ℂ) * I)) + 5) * ((((1 / 2 : ℂ) + (x : ℂ) * I)) + 6) / 12096000000000)))) - (((( 2 : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * (-(((Real.log (2 : ℝ) : ℝ) : ℂ) * I)) * Complex.exp (-(((u * Real.log (2 : ℝ) : ℝ)) : ℂ) * I) + ((( 3 : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * (-(((Real.log (3 : ℝ) : ℝ) : ℂ) * I)) * Complex.exp (-(((u * Real.log (3 : ℝ) : ℝ)) : ℂ) * I) + ((( 4 : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * (-(((Real.log (4 : ℝ) : ℝ) : ℂ) * I)) * Complex.exp (-(((u * Real.log (4 : ℝ) : ℝ)) : ℂ) * I) + ((( 5 : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * (-(((Real.log (5 : ℝ) : ℝ) : ℂ) * I)) * Complex.exp (-(((u * Real.log (5 : ℝ) : ℝ)) : ℂ) * I) + ((( 6 : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * (-(((Real.log (6 : ℝ) : ℝ) : ℂ) * I)) * Complex.exp (-(((u * Real.log (6 : ℝ) : ℝ)) : ℂ) * I) + ((( 7 : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * (-(((Real.log (7 : ℝ) : ℝ) : ℂ) * I)) * Complex.exp (-(((u * Real.log (7 : ℝ) : ℝ)) : ℂ) * I) + ((( 8 : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * (-(((Real.log (8 : ℝ) : ℝ) : ℂ) * I)) * Complex.exp (-(((u * Real.log (8 : ℝ) : ℝ)) : ℂ) * I) + ((( 9 : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * (-(((Real.log (9 : ℝ) : ℝ) : ℂ) * I)) * Complex.exp (-(((u * Real.log (9 : ℝ) : ℝ)) : ℂ) * I) + ((( 10 : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * Complex.exp (-(((u * Real.log (10 : ℝ) : ℝ)) : ℂ) * I) * (I * ((-10 / ((((1 / 2 : ℂ) + (u : ℂ) * I)) - 1) ^ 2 + 1 / 120 - (3 * (((1 / 2 : ℂ) + (u : ℂ) * I)) ^ 2 + 6 * (((1 / 2 : ℂ) + (u : ℂ) * I)) + 2) / 720000 + (5 * (((1 / 2 : ℂ) + (u : ℂ) * I)) ^ 4 + 40 * (((1 / 2 : ℂ) + (u : ℂ) * I)) ^ 3 + 105 * (((1 / 2 : ℂ) + (u : ℂ) * I)) ^ 2 + 100 * (((1 / 2 : ℂ) + (u : ℂ) * I)) + 24) / 3024000000 - (7 * (((1 / 2 : ℂ) + (u : ℂ) * I)) ^ 6 + 126 * (((1 / 2 : ℂ) + (u : ℂ) * I)) ^ 5 + 875 * (((1 / 2 : ℂ) + (u : ℂ) * I)) ^ 4 + 2940 * (((1 / 2 : ℂ) + (u : ℂ) * I)) ^ 3 + 4872 * (((1 / 2 : ℂ) + (u : ℂ) * I)) ^ 2 + 3528 * (((1 / 2 : ℂ) + (u : ℂ) * I)) + 720) / 12096000000000) - ((Real.log (10 : ℝ) : ℝ) : ℂ) * (10 / ((((1 / 2 : ℂ) + (u : ℂ) * I)) - 1) + 1 / 2 + (((1 / 2 : ℂ) + (u : ℂ) * I)) / 120 - (((1 / 2 : ℂ) + (u : ℂ) * I)) * ((((1 / 2 : ℂ) + (u : ℂ) * I)) + 1) * ((((1 / 2 : ℂ) + (u : ℂ) * I)) + 2) / 720000 + (((1 / 2 : ℂ) + (u : ℂ) * I)) * ((((1 / 2 : ℂ) + (u : ℂ) * I)) + 1) * ((((1 / 2 : ℂ) + (u : ℂ) * I)) + 2) * ((((1 / 2 : ℂ) + (u : ℂ) * I)) + 3) * ((((1 / 2 : ℂ) + (u : ℂ) * I)) + 4) / 3024000000 - (((1 / 2 : ℂ) + (u : ℂ) * I)) * ((((1 / 2 : ℂ) + (u : ℂ) * I)) + 1) * ((((1 / 2 : ℂ) + (u : ℂ) * I)) + 2) * ((((1 / 2 : ℂ) + (u : ℂ) * I)) + 3) * ((((1 / 2 : ℂ) + (u : ℂ) * I)) + 4) * ((((1 / 2 : ℂ) + (u : ℂ) * I)) + 5) * ((((1 / 2 : ℂ) + (u : ℂ) * I)) + 6) / 12096000000000))))) ((((( 2 : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * (-(((Real.log (2 : ℝ) : ℝ) : ℂ) * I)) * Complex.exp (-(((u * Real.log (2 : ℝ) : ℝ)) : ℂ) * I) + ((( 3 : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * (-(((Real.log (3 : ℝ) : ℝ) : ℂ) * I)) * Complex.exp (-(((u * Real.log (3 : ℝ) : ℝ)) : ℂ) * I) + ((( 4 : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * (-(((Real.log (4 : ℝ) : ℝ) : ℂ) * I)) * Complex.exp (-(((u * Real.log (4 : ℝ) : ℝ)) : ℂ) * I) + ((( 5 : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * (-(((Real.log (5 : ℝ) : ℝ) : ℂ) * I)) * Complex.exp (-(((u * Real.log (5 : ℝ) : ℝ)) : ℂ) * I) + ((( 6 : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * (-(((Real.log (6 : ℝ) : ℝ) : ℂ) * I)) * Complex.exp (-(((u * Real.log (6 : ℝ) : ℝ)) : ℂ) * I) + ((( 7 : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * (-(((Real.log (7 : ℝ) : ℝ) : ℂ) * I)) * Complex.exp (-(((u * Real.log (7 : ℝ) : ℝ)) : ℂ) * I) + ((( 8 : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * (-(((Real.log (8 : ℝ) : ℝ) : ℂ) * I)) * Complex.exp (-(((u * Real.log (8 : ℝ) : ℝ)) : ℂ) * I) + ((( 9 : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * (-(((Real.log (9 : ℝ) : ℝ) : ℂ) * I)) * Complex.exp (-(((u * Real.log (9 : ℝ) : ℝ)) : ℂ) * I) + ((( 10 : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * Complex.exp (-(((u * Real.log (10 : ℝ) : ℝ)) : ℂ) * I) * (I * ((-10 / ((((1 / 2 : ℂ) + (u : ℂ) * I)) - 1) ^ 2 + 1 / 120 - (3 * (((1 / 2 : ℂ) + (u : ℂ) * I)) ^ 2 + 6 * (((1 / 2 : ℂ) + (u : ℂ) * I)) + 2) / 720000 + (5 * (((1 / 2 : ℂ) + (u : ℂ) * I)) ^ 4 + 40 * (((1 / 2 : ℂ) + (u : ℂ) * I)) ^ 3 + 105 * (((1 / 2 : ℂ) + (u : ℂ) * I)) ^ 2 + 100 * (((1 / 2 : ℂ) + (u : ℂ) * I)) + 24) / 3024000000 - (7 * (((1 / 2 : ℂ) + (u : ℂ) * I)) ^ 6 + 126 * (((1 / 2 : ℂ) + (u : ℂ) * I)) ^ 5 + 875 * (((1 / 2 : ℂ) + (u : ℂ) * I)) ^ 4 + 2940 * (((1 / 2 : ℂ) + (u : ℂ) * I)) ^ 3 + 4872 * (((1 / 2 : ℂ) + (u : ℂ) * I)) ^ 2 + 3528 * (((1 / 2 : ℂ) + (u : ℂ) * I)) + 720) / 12096000000000) - ((Real.log (10 : ℝ) : ℝ) : ℂ) * (10 / ((((1 / 2 : ℂ) + (u : ℂ) * I)) - 1) + 1 / 2 + (((1 / 2 : ℂ) + (u : ℂ) * I)) / 120 - (((1 / 2 : ℂ) + (u : ℂ) * I)) * ((((1 / 2 : ℂ) + (u : ℂ) * I)) + 1) * ((((1 / 2 : ℂ) + (u : ℂ) * I)) + 2) / 720000 + (((1 / 2 : ℂ) + (u : ℂ) * I)) * ((((1 / 2 : ℂ) + (u : ℂ) * I)) + 1) * ((((1 / 2 : ℂ) + (u : ℂ) * I)) + 2) * ((((1 / 2 : ℂ) + (u : ℂ) * I)) + 3) * ((((1 / 2 : ℂ) + (u : ℂ) * I)) + 4) / 3024000000 - (((1 / 2 : ℂ) + (u : ℂ) * I)) * ((((1 / 2 : ℂ) + (u : ℂ) * I)) + 1) * ((((1 / 2 : ℂ) + (u : ℂ) * I)) + 2) * ((((1 / 2 : ℂ) + (u : ℂ) * I)) + 3) * ((((1 / 2 : ℂ) + (u : ℂ) * I)) + 4) * ((((1 / 2 : ℂ) + (u : ℂ) * I)) + 5) * ((((1 / 2 : ℂ) + (u : ℂ) * I)) + 6) / 12096000000000)))))
    have he : (((( 2 : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * (-(((Real.log (2 : ℝ) : ℝ) : ℂ) * I)) * Complex.exp (-(((x * Real.log (2 : ℝ) : ℝ)) : ℂ) * I) + ((( 3 : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * (-(((Real.log (3 : ℝ) : ℝ) : ℂ) * I)) * Complex.exp (-(((x * Real.log (3 : ℝ) : ℝ)) : ℂ) * I) + ((( 4 : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * (-(((Real.log (4 : ℝ) : ℝ) : ℂ) * I)) * Complex.exp (-(((x * Real.log (4 : ℝ) : ℝ)) : ℂ) * I) + ((( 5 : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * (-(((Real.log (5 : ℝ) : ℝ) : ℂ) * I)) * Complex.exp (-(((x * Real.log (5 : ℝ) : ℝ)) : ℂ) * I) + ((( 6 : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * (-(((Real.log (6 : ℝ) : ℝ) : ℂ) * I)) * Complex.exp (-(((x * Real.log (6 : ℝ) : ℝ)) : ℂ) * I) + ((( 7 : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * (-(((Real.log (7 : ℝ) : ℝ) : ℂ) * I)) * Complex.exp (-(((x * Real.log (7 : ℝ) : ℝ)) : ℂ) * I) + ((( 8 : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * (-(((Real.log (8 : ℝ) : ℝ) : ℂ) * I)) * Complex.exp (-(((x * Real.log (8 : ℝ) : ℝ)) : ℂ) * I) + ((( 9 : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * (-(((Real.log (9 : ℝ) : ℝ) : ℂ) * I)) * Complex.exp (-(((x * Real.log (9 : ℝ) : ℝ)) : ℂ) * I) + ((( 10 : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * Complex.exp (-(((x * Real.log (10 : ℝ) : ℝ)) : ℂ) * I) * (I * ((-10 / ((((1 / 2 : ℂ) + (x : ℂ) * I)) - 1) ^ 2 + 1 / 120 - (3 * (((1 / 2 : ℂ) + (x : ℂ) * I)) ^ 2 + 6 * (((1 / 2 : ℂ) + (x : ℂ) * I)) + 2) / 720000 + (5 * (((1 / 2 : ℂ) + (x : ℂ) * I)) ^ 4 + 40 * (((1 / 2 : ℂ) + (x : ℂ) * I)) ^ 3 + 105 * (((1 / 2 : ℂ) + (x : ℂ) * I)) ^ 2 + 100 * (((1 / 2 : ℂ) + (x : ℂ) * I)) + 24) / 3024000000 - (7 * (((1 / 2 : ℂ) + (x : ℂ) * I)) ^ 6 + 126 * (((1 / 2 : ℂ) + (x : ℂ) * I)) ^ 5 + 875 * (((1 / 2 : ℂ) + (x : ℂ) * I)) ^ 4 + 2940 * (((1 / 2 : ℂ) + (x : ℂ) * I)) ^ 3 + 4872 * (((1 / 2 : ℂ) + (x : ℂ) * I)) ^ 2 + 3528 * (((1 / 2 : ℂ) + (x : ℂ) * I)) + 720) / 12096000000000) - ((Real.log (10 : ℝ) : ℝ) : ℂ) * (10 / ((((1 / 2 : ℂ) + (x : ℂ) * I)) - 1) + 1 / 2 + (((1 / 2 : ℂ) + (x : ℂ) * I)) / 120 - (((1 / 2 : ℂ) + (x : ℂ) * I)) * ((((1 / 2 : ℂ) + (x : ℂ) * I)) + 1) * ((((1 / 2 : ℂ) + (x : ℂ) * I)) + 2) / 720000 + (((1 / 2 : ℂ) + (x : ℂ) * I)) * ((((1 / 2 : ℂ) + (x : ℂ) * I)) + 1) * ((((1 / 2 : ℂ) + (x : ℂ) * I)) + 2) * ((((1 / 2 : ℂ) + (x : ℂ) * I)) + 3) * ((((1 / 2 : ℂ) + (x : ℂ) * I)) + 4) / 3024000000 - (((1 / 2 : ℂ) + (x : ℂ) * I)) * ((((1 / 2 : ℂ) + (x : ℂ) * I)) + 1) * ((((1 / 2 : ℂ) + (x : ℂ) * I)) + 2) * ((((1 / 2 : ℂ) + (x : ℂ) * I)) + 3) * ((((1 / 2 : ℂ) + (x : ℂ) * I)) + 4) * ((((1 / 2 : ℂ) + (x : ℂ) * I)) + 5) * ((((1 / 2 : ℂ) + (x : ℂ) * I)) + 6) / 12096000000000)))) - (((( 2 : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * (-(((Real.log (2 : ℝ) : ℝ) : ℂ) * I)) * Complex.exp (-(((u * Real.log (2 : ℝ) : ℝ)) : ℂ) * I) + ((( 3 : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * (-(((Real.log (3 : ℝ) : ℝ) : ℂ) * I)) * Complex.exp (-(((u * Real.log (3 : ℝ) : ℝ)) : ℂ) * I) + ((( 4 : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * (-(((Real.log (4 : ℝ) : ℝ) : ℂ) * I)) * Complex.exp (-(((u * Real.log (4 : ℝ) : ℝ)) : ℂ) * I) + ((( 5 : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * (-(((Real.log (5 : ℝ) : ℝ) : ℂ) * I)) * Complex.exp (-(((u * Real.log (5 : ℝ) : ℝ)) : ℂ) * I) + ((( 6 : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * (-(((Real.log (6 : ℝ) : ℝ) : ℂ) * I)) * Complex.exp (-(((u * Real.log (6 : ℝ) : ℝ)) : ℂ) * I) + ((( 7 : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * (-(((Real.log (7 : ℝ) : ℝ) : ℂ) * I)) * Complex.exp (-(((u * Real.log (7 : ℝ) : ℝ)) : ℂ) * I) + ((( 8 : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * (-(((Real.log (8 : ℝ) : ℝ) : ℂ) * I)) * Complex.exp (-(((u * Real.log (8 : ℝ) : ℝ)) : ℂ) * I) + ((( 9 : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * (-(((Real.log (9 : ℝ) : ℝ) : ℂ) * I)) * Complex.exp (-(((u * Real.log (9 : ℝ) : ℝ)) : ℂ) * I) + ((( 10 : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * Complex.exp (-(((u * Real.log (10 : ℝ) : ℝ)) : ℂ) * I) * (I * ((-10 / ((((1 / 2 : ℂ) + (u : ℂ) * I)) - 1) ^ 2 + 1 / 120 - (3 * (((1 / 2 : ℂ) + (u : ℂ) * I)) ^ 2 + 6 * (((1 / 2 : ℂ) + (u : ℂ) * I)) + 2) / 720000 + (5 * (((1 / 2 : ℂ) + (u : ℂ) * I)) ^ 4 + 40 * (((1 / 2 : ℂ) + (u : ℂ) * I)) ^ 3 + 105 * (((1 / 2 : ℂ) + (u : ℂ) * I)) ^ 2 + 100 * (((1 / 2 : ℂ) + (u : ℂ) * I)) + 24) / 3024000000 - (7 * (((1 / 2 : ℂ) + (u : ℂ) * I)) ^ 6 + 126 * (((1 / 2 : ℂ) + (u : ℂ) * I)) ^ 5 + 875 * (((1 / 2 : ℂ) + (u : ℂ) * I)) ^ 4 + 2940 * (((1 / 2 : ℂ) + (u : ℂ) * I)) ^ 3 + 4872 * (((1 / 2 : ℂ) + (u : ℂ) * I)) ^ 2 + 3528 * (((1 / 2 : ℂ) + (u : ℂ) * I)) + 720) / 12096000000000) - ((Real.log (10 : ℝ) : ℝ) : ℂ) * (10 / ((((1 / 2 : ℂ) + (u : ℂ) * I)) - 1) + 1 / 2 + (((1 / 2 : ℂ) + (u : ℂ) * I)) / 120 - (((1 / 2 : ℂ) + (u : ℂ) * I)) * ((((1 / 2 : ℂ) + (u : ℂ) * I)) + 1) * ((((1 / 2 : ℂ) + (u : ℂ) * I)) + 2) / 720000 + (((1 / 2 : ℂ) + (u : ℂ) * I)) * ((((1 / 2 : ℂ) + (u : ℂ) * I)) + 1) * ((((1 / 2 : ℂ) + (u : ℂ) * I)) + 2) * ((((1 / 2 : ℂ) + (u : ℂ) * I)) + 3) * ((((1 / 2 : ℂ) + (u : ℂ) * I)) + 4) / 3024000000 - (((1 / 2 : ℂ) + (u : ℂ) * I)) * ((((1 / 2 : ℂ) + (u : ℂ) * I)) + 1) * ((((1 / 2 : ℂ) + (u : ℂ) * I)) + 2) * ((((1 / 2 : ℂ) + (u : ℂ) * I)) + 3) * ((((1 / 2 : ℂ) + (u : ℂ) * I)) + 4) * ((((1 / 2 : ℂ) + (u : ℂ) * I)) + 5) * ((((1 / 2 : ℂ) + (u : ℂ) * I)) + 6) / 12096000000000)))) + (((( 2 : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * (-(((Real.log (2 : ℝ) : ℝ) : ℂ) * I)) * Complex.exp (-(((u * Real.log (2 : ℝ) : ℝ)) : ℂ) * I) + ((( 3 : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * (-(((Real.log (3 : ℝ) : ℝ) : ℂ) * I)) * Complex.exp (-(((u * Real.log (3 : ℝ) : ℝ)) : ℂ) * I) + ((( 4 : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * (-(((Real.log (4 : ℝ) : ℝ) : ℂ) * I)) * Complex.exp (-(((u * Real.log (4 : ℝ) : ℝ)) : ℂ) * I) + ((( 5 : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * (-(((Real.log (5 : ℝ) : ℝ) : ℂ) * I)) * Complex.exp (-(((u * Real.log (5 : ℝ) : ℝ)) : ℂ) * I) + ((( 6 : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * (-(((Real.log (6 : ℝ) : ℝ) : ℂ) * I)) * Complex.exp (-(((u * Real.log (6 : ℝ) : ℝ)) : ℂ) * I) + ((( 7 : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * (-(((Real.log (7 : ℝ) : ℝ) : ℂ) * I)) * Complex.exp (-(((u * Real.log (7 : ℝ) : ℝ)) : ℂ) * I) + ((( 8 : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * (-(((Real.log (8 : ℝ) : ℝ) : ℂ) * I)) * Complex.exp (-(((u * Real.log (8 : ℝ) : ℝ)) : ℂ) * I) + ((( 9 : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * (-(((Real.log (9 : ℝ) : ℝ) : ℂ) * I)) * Complex.exp (-(((u * Real.log (9 : ℝ) : ℝ)) : ℂ) * I) + ((( 10 : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * Complex.exp (-(((u * Real.log (10 : ℝ) : ℝ)) : ℂ) * I) * (I * ((-10 / ((((1 / 2 : ℂ) + (u : ℂ) * I)) - 1) ^ 2 + 1 / 120 - (3 * (((1 / 2 : ℂ) + (u : ℂ) * I)) ^ 2 + 6 * (((1 / 2 : ℂ) + (u : ℂ) * I)) + 2) / 720000 + (5 * (((1 / 2 : ℂ) + (u : ℂ) * I)) ^ 4 + 40 * (((1 / 2 : ℂ) + (u : ℂ) * I)) ^ 3 + 105 * (((1 / 2 : ℂ) + (u : ℂ) * I)) ^ 2 + 100 * (((1 / 2 : ℂ) + (u : ℂ) * I)) + 24) / 3024000000 - (7 * (((1 / 2 : ℂ) + (u : ℂ) * I)) ^ 6 + 126 * (((1 / 2 : ℂ) + (u : ℂ) * I)) ^ 5 + 875 * (((1 / 2 : ℂ) + (u : ℂ) * I)) ^ 4 + 2940 * (((1 / 2 : ℂ) + (u : ℂ) * I)) ^ 3 + 4872 * (((1 / 2 : ℂ) + (u : ℂ) * I)) ^ 2 + 3528 * (((1 / 2 : ℂ) + (u : ℂ) * I)) + 720) / 12096000000000) - ((Real.log (10 : ℝ) : ℝ) : ℂ) * (10 / ((((1 / 2 : ℂ) + (u : ℂ) * I)) - 1) + 1 / 2 + (((1 / 2 : ℂ) + (u : ℂ) * I)) / 120 - (((1 / 2 : ℂ) + (u : ℂ) * I)) * ((((1 / 2 : ℂ) + (u : ℂ) * I)) + 1) * ((((1 / 2 : ℂ) + (u : ℂ) * I)) + 2) / 720000 + (((1 / 2 : ℂ) + (u : ℂ) * I)) * ((((1 / 2 : ℂ) + (u : ℂ) * I)) + 1) * ((((1 / 2 : ℂ) + (u : ℂ) * I)) + 2) * ((((1 / 2 : ℂ) + (u : ℂ) * I)) + 3) * ((((1 / 2 : ℂ) + (u : ℂ) * I)) + 4) / 3024000000 - (((1 / 2 : ℂ) + (u : ℂ) * I)) * ((((1 / 2 : ℂ) + (u : ℂ) * I)) + 1) * ((((1 / 2 : ℂ) + (u : ℂ) * I)) + 2) * ((((1 / 2 : ℂ) + (u : ℂ) * I)) + 3) * ((((1 / 2 : ℂ) + (u : ℂ) * I)) + 4) * ((((1 / 2 : ℂ) + (u : ℂ) * I)) + 5) * ((((1 / 2 : ℂ) + (u : ℂ) * I)) + 6) / 12096000000000)))) = (((( 2 : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * (-(((Real.log (2 : ℝ) : ℝ) : ℂ) * I)) * Complex.exp (-(((x * Real.log (2 : ℝ) : ℝ)) : ℂ) * I) + ((( 3 : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * (-(((Real.log (3 : ℝ) : ℝ) : ℂ) * I)) * Complex.exp (-(((x * Real.log (3 : ℝ) : ℝ)) : ℂ) * I) + ((( 4 : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * (-(((Real.log (4 : ℝ) : ℝ) : ℂ) * I)) * Complex.exp (-(((x * Real.log (4 : ℝ) : ℝ)) : ℂ) * I) + ((( 5 : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * (-(((Real.log (5 : ℝ) : ℝ) : ℂ) * I)) * Complex.exp (-(((x * Real.log (5 : ℝ) : ℝ)) : ℂ) * I) + ((( 6 : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * (-(((Real.log (6 : ℝ) : ℝ) : ℂ) * I)) * Complex.exp (-(((x * Real.log (6 : ℝ) : ℝ)) : ℂ) * I) + ((( 7 : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * (-(((Real.log (7 : ℝ) : ℝ) : ℂ) * I)) * Complex.exp (-(((x * Real.log (7 : ℝ) : ℝ)) : ℂ) * I) + ((( 8 : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * (-(((Real.log (8 : ℝ) : ℝ) : ℂ) * I)) * Complex.exp (-(((x * Real.log (8 : ℝ) : ℝ)) : ℂ) * I) + ((( 9 : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * (-(((Real.log (9 : ℝ) : ℝ) : ℂ) * I)) * Complex.exp (-(((x * Real.log (9 : ℝ) : ℝ)) : ℂ) * I) + ((( 10 : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * Complex.exp (-(((x * Real.log (10 : ℝ) : ℝ)) : ℂ) * I) * (I * ((-10 / ((((1 / 2 : ℂ) + (x : ℂ) * I)) - 1) ^ 2 + 1 / 120 - (3 * (((1 / 2 : ℂ) + (x : ℂ) * I)) ^ 2 + 6 * (((1 / 2 : ℂ) + (x : ℂ) * I)) + 2) / 720000 + (5 * (((1 / 2 : ℂ) + (x : ℂ) * I)) ^ 4 + 40 * (((1 / 2 : ℂ) + (x : ℂ) * I)) ^ 3 + 105 * (((1 / 2 : ℂ) + (x : ℂ) * I)) ^ 2 + 100 * (((1 / 2 : ℂ) + (x : ℂ) * I)) + 24) / 3024000000 - (7 * (((1 / 2 : ℂ) + (x : ℂ) * I)) ^ 6 + 126 * (((1 / 2 : ℂ) + (x : ℂ) * I)) ^ 5 + 875 * (((1 / 2 : ℂ) + (x : ℂ) * I)) ^ 4 + 2940 * (((1 / 2 : ℂ) + (x : ℂ) * I)) ^ 3 + 4872 * (((1 / 2 : ℂ) + (x : ℂ) * I)) ^ 2 + 3528 * (((1 / 2 : ℂ) + (x : ℂ) * I)) + 720) / 12096000000000) - ((Real.log (10 : ℝ) : ℝ) : ℂ) * (10 / ((((1 / 2 : ℂ) + (x : ℂ) * I)) - 1) + 1 / 2 + (((1 / 2 : ℂ) + (x : ℂ) * I)) / 120 - (((1 / 2 : ℂ) + (x : ℂ) * I)) * ((((1 / 2 : ℂ) + (x : ℂ) * I)) + 1) * ((((1 / 2 : ℂ) + (x : ℂ) * I)) + 2) / 720000 + (((1 / 2 : ℂ) + (x : ℂ) * I)) * ((((1 / 2 : ℂ) + (x : ℂ) * I)) + 1) * ((((1 / 2 : ℂ) + (x : ℂ) * I)) + 2) * ((((1 / 2 : ℂ) + (x : ℂ) * I)) + 3) * ((((1 / 2 : ℂ) + (x : ℂ) * I)) + 4) / 3024000000 - (((1 / 2 : ℂ) + (x : ℂ) * I)) * ((((1 / 2 : ℂ) + (x : ℂ) * I)) + 1) * ((((1 / 2 : ℂ) + (x : ℂ) * I)) + 2) * ((((1 / 2 : ℂ) + (x : ℂ) * I)) + 3) * ((((1 / 2 : ℂ) + (x : ℂ) * I)) + 4) * ((((1 / 2 : ℂ) + (x : ℂ) * I)) + 5) * ((((1 / 2 : ℂ) + (x : ℂ) * I)) + 6) / 12096000000000)))) := by ring
    rw [he] at h2
    linarith
  have h := norm_image_sub_le_of_norm_deriv_le_segment' (a := u) (b := v)
    (f := fun x => (1 + ((( 2 : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * Complex.exp (-(((x * Real.log (2 : ℝ) : ℝ)) : ℂ) * I) + ((( 3 : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * Complex.exp (-(((x * Real.log (3 : ℝ) : ℝ)) : ℂ) * I) + ((( 4 : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * Complex.exp (-(((x * Real.log (4 : ℝ) : ℝ)) : ℂ) * I) + ((( 5 : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * Complex.exp (-(((x * Real.log (5 : ℝ) : ℝ)) : ℂ) * I) + ((( 6 : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * Complex.exp (-(((x * Real.log (6 : ℝ) : ℝ)) : ℂ) * I) + ((( 7 : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * Complex.exp (-(((x * Real.log (7 : ℝ) : ℝ)) : ℂ) * I) + ((( 8 : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * Complex.exp (-(((x * Real.log (8 : ℝ) : ℝ)) : ℂ) * I) + ((( 9 : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * Complex.exp (-(((x * Real.log (9 : ℝ) : ℝ)) : ℂ) * I) + ((( 10 : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * Complex.exp (-(((x * Real.log (10 : ℝ) : ℝ)) : ℂ) * I) * (10 / ((((1 / 2 : ℂ) + (x : ℂ) * I)) - 1) + 1 / 2 + (((1 / 2 : ℂ) + (x : ℂ) * I)) / 120 - (((1 / 2 : ℂ) + (x : ℂ) * I)) * ((((1 / 2 : ℂ) + (x : ℂ) * I)) + 1) * ((((1 / 2 : ℂ) + (x : ℂ) * I)) + 2) / 720000 + (((1 / 2 : ℂ) + (x : ℂ) * I)) * ((((1 / 2 : ℂ) + (x : ℂ) * I)) + 1) * ((((1 / 2 : ℂ) + (x : ℂ) * I)) + 2) * ((((1 / 2 : ℂ) + (x : ℂ) * I)) + 3) * ((((1 / 2 : ℂ) + (x : ℂ) * I)) + 4) / 3024000000 - (((1 / 2 : ℂ) + (x : ℂ) * I)) * ((((1 / 2 : ℂ) + (x : ℂ) * I)) + 1) * ((((1 / 2 : ℂ) + (x : ℂ) * I)) + 2) * ((((1 / 2 : ℂ) + (x : ℂ) * I)) + 3) * ((((1 / 2 : ℂ) + (x : ℂ) * I)) + 4) * ((((1 / 2 : ℂ) + (x : ℂ) * I)) + 5) * ((((1 / 2 : ℂ) + (x : ℂ) * I)) + 6) / 12096000000000))) (f' := fun x => (((( 2 : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * (-(((Real.log (2 : ℝ) : ℝ) : ℂ) * I)) * Complex.exp (-(((x * Real.log (2 : ℝ) : ℝ)) : ℂ) * I) + ((( 3 : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * (-(((Real.log (3 : ℝ) : ℝ) : ℂ) * I)) * Complex.exp (-(((x * Real.log (3 : ℝ) : ℝ)) : ℂ) * I) + ((( 4 : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * (-(((Real.log (4 : ℝ) : ℝ) : ℂ) * I)) * Complex.exp (-(((x * Real.log (4 : ℝ) : ℝ)) : ℂ) * I) + ((( 5 : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * (-(((Real.log (5 : ℝ) : ℝ) : ℂ) * I)) * Complex.exp (-(((x * Real.log (5 : ℝ) : ℝ)) : ℂ) * I) + ((( 6 : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * (-(((Real.log (6 : ℝ) : ℝ) : ℂ) * I)) * Complex.exp (-(((x * Real.log (6 : ℝ) : ℝ)) : ℂ) * I) + ((( 7 : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * (-(((Real.log (7 : ℝ) : ℝ) : ℂ) * I)) * Complex.exp (-(((x * Real.log (7 : ℝ) : ℝ)) : ℂ) * I) + ((( 8 : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * (-(((Real.log (8 : ℝ) : ℝ) : ℂ) * I)) * Complex.exp (-(((x * Real.log (8 : ℝ) : ℝ)) : ℂ) * I) + ((( 9 : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * (-(((Real.log (9 : ℝ) : ℝ) : ℂ) * I)) * Complex.exp (-(((x * Real.log (9 : ℝ) : ℝ)) : ℂ) * I) + ((( 10 : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * Complex.exp (-(((x * Real.log (10 : ℝ) : ℝ)) : ℂ) * I) * (I * ((-10 / ((((1 / 2 : ℂ) + (x : ℂ) * I)) - 1) ^ 2 + 1 / 120 - (3 * (((1 / 2 : ℂ) + (x : ℂ) * I)) ^ 2 + 6 * (((1 / 2 : ℂ) + (x : ℂ) * I)) + 2) / 720000 + (5 * (((1 / 2 : ℂ) + (x : ℂ) * I)) ^ 4 + 40 * (((1 / 2 : ℂ) + (x : ℂ) * I)) ^ 3 + 105 * (((1 / 2 : ℂ) + (x : ℂ) * I)) ^ 2 + 100 * (((1 / 2 : ℂ) + (x : ℂ) * I)) + 24) / 3024000000 - (7 * (((1 / 2 : ℂ) + (x : ℂ) * I)) ^ 6 + 126 * (((1 / 2 : ℂ) + (x : ℂ) * I)) ^ 5 + 875 * (((1 / 2 : ℂ) + (x : ℂ) * I)) ^ 4 + 2940 * (((1 / 2 : ℂ) + (x : ℂ) * I)) ^ 3 + 4872 * (((1 / 2 : ℂ) + (x : ℂ) * I)) ^ 2 + 3528 * (((1 / 2 : ℂ) + (x : ℂ) * I)) + 720) / 12096000000000) - ((Real.log (10 : ℝ) : ℝ) : ℂ) * (10 / ((((1 / 2 : ℂ) + (x : ℂ) * I)) - 1) + 1 / 2 + (((1 / 2 : ℂ) + (x : ℂ) * I)) / 120 - (((1 / 2 : ℂ) + (x : ℂ) * I)) * ((((1 / 2 : ℂ) + (x : ℂ) * I)) + 1) * ((((1 / 2 : ℂ) + (x : ℂ) * I)) + 2) / 720000 + (((1 / 2 : ℂ) + (x : ℂ) * I)) * ((((1 / 2 : ℂ) + (x : ℂ) * I)) + 1) * ((((1 / 2 : ℂ) + (x : ℂ) * I)) + 2) * ((((1 / 2 : ℂ) + (x : ℂ) * I)) + 3) * ((((1 / 2 : ℂ) + (x : ℂ) * I)) + 4) / 3024000000 - (((1 / 2 : ℂ) + (x : ℂ) * I)) * ((((1 / 2 : ℂ) + (x : ℂ) * I)) + 1) * ((((1 / 2 : ℂ) + (x : ℂ) * I)) + 2) * ((((1 / 2 : ℂ) + (x : ℂ) * I)) + 3) * ((((1 / 2 : ℂ) + (x : ℂ) * I)) + 4) * ((((1 / 2 : ℂ) + (x : ℂ) * I)) + 5) * ((((1 / 2 : ℂ) + (x : ℂ) * I)) + 6) / 12096000000000)))))
    (C := ‖(((( 2 : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * (-(((Real.log (2 : ℝ) : ℝ) : ℂ) * I)) * Complex.exp (-(((u * Real.log (2 : ℝ) : ℝ)) : ℂ) * I) + ((( 3 : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * (-(((Real.log (3 : ℝ) : ℝ) : ℂ) * I)) * Complex.exp (-(((u * Real.log (3 : ℝ) : ℝ)) : ℂ) * I) + ((( 4 : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * (-(((Real.log (4 : ℝ) : ℝ) : ℂ) * I)) * Complex.exp (-(((u * Real.log (4 : ℝ) : ℝ)) : ℂ) * I) + ((( 5 : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * (-(((Real.log (5 : ℝ) : ℝ) : ℂ) * I)) * Complex.exp (-(((u * Real.log (5 : ℝ) : ℝ)) : ℂ) * I) + ((( 6 : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * (-(((Real.log (6 : ℝ) : ℝ) : ℂ) * I)) * Complex.exp (-(((u * Real.log (6 : ℝ) : ℝ)) : ℂ) * I) + ((( 7 : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * (-(((Real.log (7 : ℝ) : ℝ) : ℂ) * I)) * Complex.exp (-(((u * Real.log (7 : ℝ) : ℝ)) : ℂ) * I) + ((( 8 : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * (-(((Real.log (8 : ℝ) : ℝ) : ℂ) * I)) * Complex.exp (-(((u * Real.log (8 : ℝ) : ℝ)) : ℂ) * I) + ((( 9 : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * (-(((Real.log (9 : ℝ) : ℝ) : ℂ) * I)) * Complex.exp (-(((u * Real.log (9 : ℝ) : ℝ)) : ℂ) * I) + ((( 10 : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * Complex.exp (-(((u * Real.log (10 : ℝ) : ℝ)) : ℂ) * I) * (I * ((-10 / ((((1 / 2 : ℂ) + (u : ℂ) * I)) - 1) ^ 2 + 1 / 120 - (3 * (((1 / 2 : ℂ) + (u : ℂ) * I)) ^ 2 + 6 * (((1 / 2 : ℂ) + (u : ℂ) * I)) + 2) / 720000 + (5 * (((1 / 2 : ℂ) + (u : ℂ) * I)) ^ 4 + 40 * (((1 / 2 : ℂ) + (u : ℂ) * I)) ^ 3 + 105 * (((1 / 2 : ℂ) + (u : ℂ) * I)) ^ 2 + 100 * (((1 / 2 : ℂ) + (u : ℂ) * I)) + 24) / 3024000000 - (7 * (((1 / 2 : ℂ) + (u : ℂ) * I)) ^ 6 + 126 * (((1 / 2 : ℂ) + (u : ℂ) * I)) ^ 5 + 875 * (((1 / 2 : ℂ) + (u : ℂ) * I)) ^ 4 + 2940 * (((1 / 2 : ℂ) + (u : ℂ) * I)) ^ 3 + 4872 * (((1 / 2 : ℂ) + (u : ℂ) * I)) ^ 2 + 3528 * (((1 / 2 : ℂ) + (u : ℂ) * I)) + 720) / 12096000000000) - ((Real.log (10 : ℝ) : ℝ) : ℂ) * (10 / ((((1 / 2 : ℂ) + (u : ℂ) * I)) - 1) + 1 / 2 + (((1 / 2 : ℂ) + (u : ℂ) * I)) / 120 - (((1 / 2 : ℂ) + (u : ℂ) * I)) * ((((1 / 2 : ℂ) + (u : ℂ) * I)) + 1) * ((((1 / 2 : ℂ) + (u : ℂ) * I)) + 2) / 720000 + (((1 / 2 : ℂ) + (u : ℂ) * I)) * ((((1 / 2 : ℂ) + (u : ℂ) * I)) + 1) * ((((1 / 2 : ℂ) + (u : ℂ) * I)) + 2) * ((((1 / 2 : ℂ) + (u : ℂ) * I)) + 3) * ((((1 / 2 : ℂ) + (u : ℂ) * I)) + 4) / 3024000000 - (((1 / 2 : ℂ) + (u : ℂ) * I)) * ((((1 / 2 : ℂ) + (u : ℂ) * I)) + 1) * ((((1 / 2 : ℂ) + (u : ℂ) * I)) + 2) * ((((1 / 2 : ℂ) + (u : ℂ) * I)) + 3) * ((((1 / 2 : ℂ) + (u : ℂ) * I)) + 4) * ((((1 / 2 : ℂ) + (u : ℂ) * I)) + 5) * ((((1 / 2 : ℂ) + (u : ℂ) * I)) + 6) / 12096000000000))))‖ + 15 * (v - u)) hderiv hbound v ⟨huv, le_rfl⟩
  simpa using h
private theorem phase_low14_q5n8c :
    let DR : Fin 9 → ℚ := ![0.13964128, -0.16369561, 0.27928257, 0.2704911, -0.02405433, -0.5157959, 0.41892385, -0.32739123, 0.41013238]
    let cPh : Fin 9 → ℚ := ![-0.96125346, -0.94688448, 0.84801642, -0.85720328, 0.998843, -0.51345355, -0.66906397, 0.79318043, 0.68202761]
    let sPh : Fin 9 → ℚ := ![-0.27566608, 0.32157391, 0.52996996, -0.51497818, -0.0480901, 0.85811739, -0.74320482, -0.60898671, 0.73132643]
    let LN : Fin 9 → ℝ := ![2, 3, 4, 5, 6, 7, 8, 9, 10]
    ∀ j : Fin 9,
      Real.cos ((14 : ℝ) * Real.log (LN j)) ∈
          Set.Icc ((cPh j : ℝ) - 0.000003) ((cPh j : ℝ) + 0.000003) ∧
      Real.sin ((14 : ℝ) * Real.log (LN j)) ∈
          Set.Icc ((sPh j : ℝ) - 0.000003) ((sPh j : ℝ) + 0.000003) := by
  dsimp only
  intro j
  let DR : Fin 9 → ℚ := ![0.13964128, -0.16369561, 0.27928257, 0.2704911, -0.02405433, -0.5157959, 0.41892385, -0.32739123, 0.41013238]
  let cPh : Fin 9 → ℚ := ![-0.96125346, -0.94688448, 0.84801642, -0.85720328, 0.998843, -0.51345355, -0.66906397, 0.79318043, 0.68202761]
  let sPh : Fin 9 → ℚ := ![-0.27566608, 0.32157391, 0.52996996, -0.51497818, -0.0480901, 0.85811739, -0.74320482, -0.60898671, 0.73132643]
  let K : Fin 9 → ℕ := ![3, 5, 6, 7, 8, 9, 9, 10, 10]
  let LN : Fin 9 → ℝ := ![2, 3, 4, 5, 6, 7, 8, 9, 10]
  let LC : Fin 9 → ℚ := ![0.6931471806, 1.0986122887, 1.3862943611, 1.6094379124, 1.7917594692, 1.9459101491, 2.0794415417, 2.1972245773, 2.302585093]
  let d := DR j
  let k := K j
  let C := cPh j
  let S := sPh j
  let p := (362880 - 181440*d^2 + 15120*d^4 - 504*d^6 + 9*d^8)/362880
  let q := (362880*d - 60480*d^3 + 3024*d^5 - 72*d^7 + d^9)/362880
  have hlog : |Real.log (LN j) - (LC j : ℝ)| ≤ 1 / 100000000 := by
    fin_cases j <;> simp [LC, LN]
    all_goals first | simpa only [one_div] using log_bound_2_z4q8x | simpa only [one_div] using log_bound_3_z4q8x | simpa only [one_div] using log_bound_4_z4q8x | simpa only [one_div] using log_bound_5_z4q8x | simpa only [one_div] using log_bound_6_z4q8x | simpa only [one_div] using log_bound_7_z4q8x | simpa only [one_div] using log_bound_8_z4q8x | simpa only [one_div] using log_bound_9_z4q8x | simpa only [one_div] using log_bound_10_z4q8x
  have hn : (k : ℝ) ≤ 20 := by
    have hh : ∀ v : Fin 9, K v ≤ 20 := by decide +kernel
    exact_mod_cast hh j
  have hpi : |(3.1415926536:ℝ) - Real.pi| ≤ 1 / 10000000000 := by rw [abs_le]; constructor <;> linarith [Real.pi_gt_d20, Real.pi_lt_d20]
  have hnum : |d| ≤ 1 ∧ |(14 : ℝ) * (LC j : ℝ) - (2 * (d : ℝ) + (k : ℝ) * 3.1415926536)| ≤ 1 / 50000000 ∧ |(-1:ℝ)^k * (2 * (p : ℝ)^2 - 1) - (C : ℝ)| ≤ 1 / 10000000 ∧ |(-1:ℝ)^k * (2 * (q : ℝ) * (p : ℝ)) - (S : ℝ)| ≤ 1 / 10000000 := by
    have hrat : ∀ v : Fin 9,
        let d := DR v
        let k := K v
        |d| ≤ 1 ∧ |(14 : ℚ) * (LC v) - (2 * d + (k:ℚ) * 3.1415926536)| ≤ 1 / 50000000 ∧
          |(-1:ℚ)^k * (2 * ((362880 - 181440*d^2 + 15120*d^4 - 504*d^6 + 9*d^8)/362880)^2 - 1) - cPh v| ≤ 1 / 10000000 ∧
          |(-1:ℚ)^k * (2 * ((362880*d - 60480*d^3 + 3024*d^5 - 72*d^7 + d^9)/362880) * ((362880 - 181440*d^2 + 15120*d^4 - 504*d^6 + 9*d^8)/362880)) - sPh v| ≤ 1 / 10000000 := by
      decide +kernel
    have h := hrat j
    dsimp only [d,k,C,S,p,q]
    refine ⟨by exact_mod_cast h.1, by have H := (Rat.cast_le (K := ℝ)).mpr h.2.1; push_cast at H ⊢; simpa only [Rat.cast_ofScientific] using H, by have H := (Rat.cast_le (K := ℝ)).mpr h.2.2.1; push_cast at H ⊢; simpa only [Rat.cast_ofScientific] using H, by have H := (Rat.cast_le (K := ℝ)).mpr h.2.2.2; push_cast at H ⊢; simpa only [Rat.cast_ofScientific] using H⟩
  have he : |(14 : ℝ) * Real.log (LN j) - (2 * (d : ℝ) + (k : ℝ) * Real.pi)| ≤ 5 / 10000000 := by
    have h3' : |(14 : ℝ) * (LC j : ℝ) - (2 * (d : ℝ) + (k : ℝ) * 3.1415926536)| ≤ 1 / 50000000 := hnum.2.1
    have hA : |(14 : ℝ) * (Real.log (LN j) - (LC j : ℝ))| ≤ 20 * (1 / 100000000) := by rw [abs_mul]; exact mul_le_mul (by norm_num [abs_of_nonneg]) hlog (abs_nonneg _) (by norm_num)
    have hB : |(k : ℝ) * (3.1415926536 - Real.pi)| ≤ 20 * (1 / 10000000000) := by rw [abs_mul]; exact mul_le_mul (by rw [abs_of_nonneg (Nat.cast_nonneg k)]; exact hn) hpi (abs_nonneg _) (by norm_num)
    have e1 : (14 : ℝ) * Real.log (LN j) - (2 * (d : ℝ) + (k : ℝ) * Real.pi) = ((14 : ℝ) * (Real.log (LN j) - (LC j : ℝ)) + ((14 : ℝ) * (LC j : ℝ) - (2 * (d : ℝ) + (k : ℝ) * 3.1415926536))) + (k : ℝ) * (3.1415926536 - Real.pi) := by ring
    rw [e1]
    have htri1 := abs_add_le (((14 : ℝ) * (Real.log (LN j) - (LC j : ℝ))) + ((14 : ℝ) * (LC j : ℝ) - (2 * (d : ℝ) + (k : ℝ) * 3.1415926536))) ((k : ℝ) * (3.1415926536 - Real.pi))
    have htri2 := abs_add_le ((14 : ℝ) * (Real.log (LN j) - (LC j : ℝ))) ((14 : ℝ) * (LC j : ℝ) - (2 * (d : ℝ) + (k : ℝ) * 3.1415926536))
    linarith [htri1, htri2, hA, h3', hB]
  have hd : |(d : ℝ)| ≤ 1 := by exact_mod_cast hnum.1
  have hphase := phase_cell_z4q8x (θ := (14 : ℝ) * Real.log (LN j)) k hd he (by simpa [p] using hnum.2.2.1) (by simpa [p,q] using hnum.2.2.2)
  have h1 := abs_le.mp hphase.1; have h2 := abs_le.mp hphase.2
  simp only [Set.mem_Icc, C, S, LN, cPh, sPh] at h1 h2 ⊢
  exact ⟨⟨by linarith [h1.1], by linarith [h1.2]⟩, ⟨by linarith [h2.1], by linarith [h2.2]⟩⟩
private theorem A_anchor_boxes_q5n8c :
    let A : ℝ → ℂ := fun x => (1 + ((( 2 : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * Complex.exp (-(((x * Real.log (2 : ℝ) : ℝ)) : ℂ) * I) + ((( 3 : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * Complex.exp (-(((x * Real.log (3 : ℝ) : ℝ)) : ℂ) * I) + ((( 4 : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * Complex.exp (-(((x * Real.log (4 : ℝ) : ℝ)) : ℂ) * I) + ((( 5 : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * Complex.exp (-(((x * Real.log (5 : ℝ) : ℝ)) : ℂ) * I) + ((( 6 : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * Complex.exp (-(((x * Real.log (6 : ℝ) : ℝ)) : ℂ) * I) + ((( 7 : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * Complex.exp (-(((x * Real.log (7 : ℝ) : ℝ)) : ℂ) * I) + ((( 8 : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * Complex.exp (-(((x * Real.log (8 : ℝ) : ℝ)) : ℂ) * I) + ((( 9 : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * Complex.exp (-(((x * Real.log (9 : ℝ) : ℝ)) : ℂ) * I) + ((( 10 : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * Complex.exp (-(((x * Real.log (10 : ℝ) : ℝ)) : ℂ) * I) * (10 / ((((1 / 2 : ℂ) + (x : ℂ) * I)) - 1) + 1 / 2 + (((1 / 2 : ℂ) + (x : ℂ) * I)) / 120 - (((1 / 2 : ℂ) + (x : ℂ) * I)) * ((((1 / 2 : ℂ) + (x : ℂ) * I)) + 1) * ((((1 / 2 : ℂ) + (x : ℂ) * I)) + 2) / 720000 + (((1 / 2 : ℂ) + (x : ℂ) * I)) * ((((1 / 2 : ℂ) + (x : ℂ) * I)) + 1) * ((((1 / 2 : ℂ) + (x : ℂ) * I)) + 2) * ((((1 / 2 : ℂ) + (x : ℂ) * I)) + 3) * ((((1 / 2 : ℂ) + (x : ℂ) * I)) + 4) / 3024000000 - (((1 / 2 : ℂ) + (x : ℂ) * I)) * ((((1 / 2 : ℂ) + (x : ℂ) * I)) + 1) * ((((1 / 2 : ℂ) + (x : ℂ) * I)) + 2) * ((((1 / 2 : ℂ) + (x : ℂ) * I)) + 3) * ((((1 / 2 : ℂ) + (x : ℂ) * I)) + 4) * ((((1 / 2 : ℂ) + (x : ℂ) * I)) + 5) * ((((1 / 2 : ℂ) + (x : ℂ) * I)) + 6) / 12096000000000))
    let A' : ℝ → ℂ := fun x => (((( 2 : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * (-(((Real.log (2 : ℝ) : ℝ) : ℂ) * I)) * Complex.exp (-(((x * Real.log (2 : ℝ) : ℝ)) : ℂ) * I) + ((( 3 : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * (-(((Real.log (3 : ℝ) : ℝ) : ℂ) * I)) * Complex.exp (-(((x * Real.log (3 : ℝ) : ℝ)) : ℂ) * I) + ((( 4 : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * (-(((Real.log (4 : ℝ) : ℝ) : ℂ) * I)) * Complex.exp (-(((x * Real.log (4 : ℝ) : ℝ)) : ℂ) * I) + ((( 5 : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * (-(((Real.log (5 : ℝ) : ℝ) : ℂ) * I)) * Complex.exp (-(((x * Real.log (5 : ℝ) : ℝ)) : ℂ) * I) + ((( 6 : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * (-(((Real.log (6 : ℝ) : ℝ) : ℂ) * I)) * Complex.exp (-(((x * Real.log (6 : ℝ) : ℝ)) : ℂ) * I) + ((( 7 : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * (-(((Real.log (7 : ℝ) : ℝ) : ℂ) * I)) * Complex.exp (-(((x * Real.log (7 : ℝ) : ℝ)) : ℂ) * I) + ((( 8 : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * (-(((Real.log (8 : ℝ) : ℝ) : ℂ) * I)) * Complex.exp (-(((x * Real.log (8 : ℝ) : ℝ)) : ℂ) * I) + ((( 9 : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * (-(((Real.log (9 : ℝ) : ℝ) : ℂ) * I)) * Complex.exp (-(((x * Real.log (9 : ℝ) : ℝ)) : ℂ) * I) + ((( 10 : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * Complex.exp (-(((x * Real.log (10 : ℝ) : ℝ)) : ℂ) * I) * (I * ((-10 / ((((1 / 2 : ℂ) + (x : ℂ) * I)) - 1) ^ 2 + 1 / 120 - (3 * (((1 / 2 : ℂ) + (x : ℂ) * I)) ^ 2 + 6 * (((1 / 2 : ℂ) + (x : ℂ) * I)) + 2) / 720000 + (5 * (((1 / 2 : ℂ) + (x : ℂ) * I)) ^ 4 + 40 * (((1 / 2 : ℂ) + (x : ℂ) * I)) ^ 3 + 105 * (((1 / 2 : ℂ) + (x : ℂ) * I)) ^ 2 + 100 * (((1 / 2 : ℂ) + (x : ℂ) * I)) + 24) / 3024000000 - (7 * (((1 / 2 : ℂ) + (x : ℂ) * I)) ^ 6 + 126 * (((1 / 2 : ℂ) + (x : ℂ) * I)) ^ 5 + 875 * (((1 / 2 : ℂ) + (x : ℂ) * I)) ^ 4 + 2940 * (((1 / 2 : ℂ) + (x : ℂ) * I)) ^ 3 + 4872 * (((1 / 2 : ℂ) + (x : ℂ) * I)) ^ 2 + 3528 * (((1 / 2 : ℂ) + (x : ℂ) * I)) + 720) / 12096000000000) - ((Real.log (10 : ℝ) : ℝ) : ℂ) * (10 / ((((1 / 2 : ℂ) + (x : ℂ) * I)) - 1) + 1 / 2 + (((1 / 2 : ℂ) + (x : ℂ) * I)) / 120 - (((1 / 2 : ℂ) + (x : ℂ) * I)) * ((((1 / 2 : ℂ) + (x : ℂ) * I)) + 1) * ((((1 / 2 : ℂ) + (x : ℂ) * I)) + 2) / 720000 + (((1 / 2 : ℂ) + (x : ℂ) * I)) * ((((1 / 2 : ℂ) + (x : ℂ) * I)) + 1) * ((((1 / 2 : ℂ) + (x : ℂ) * I)) + 2) * ((((1 / 2 : ℂ) + (x : ℂ) * I)) + 3) * ((((1 / 2 : ℂ) + (x : ℂ) * I)) + 4) / 3024000000 - (((1 / 2 : ℂ) + (x : ℂ) * I)) * ((((1 / 2 : ℂ) + (x : ℂ) * I)) + 1) * ((((1 / 2 : ℂ) + (x : ℂ) * I)) + 2) * ((((1 / 2 : ℂ) + (x : ℂ) * I)) + 3) * ((((1 / 2 : ℂ) + (x : ℂ) * I)) + 4) * ((((1 / 2 : ℂ) + (x : ℂ) * I)) + 5) * ((((1 / 2 : ℂ) + (x : ℂ) * I)) + 6) / 12096000000000))))
    ((0.105 : ℝ) ^ 2 ≤ (A 14).re ^ 2 + (A 14).im ^ 2) ∧ ((A' 14).re ^ 2 + (A' 14).im ^ 2 ≤ (0.78 : ℝ) ^ 2) ∧ (A (14.135 : ℝ)).im ≤ 0.0003 ∧ ((0.78 : ℝ) ≤ (A' (14.135 : ℝ)).im) := by
  dsimp only
  generalize hB14def : (10 / ((((1 / 2 : ℂ) + (((14 : ℝ)) : ℂ) * I)) - 1) + 1 / 2 + (((1 / 2 : ℂ) + (((14 : ℝ)) : ℂ) * I)) / 120 - (((1 / 2 : ℂ) + (((14 : ℝ)) : ℂ) * I)) * ((((1 / 2 : ℂ) + (((14 : ℝ)) : ℂ) * I)) + 1) * ((((1 / 2 : ℂ) + (((14 : ℝ)) : ℂ) * I)) + 2) / 720000 + (((1 / 2 : ℂ) + (((14 : ℝ)) : ℂ) * I)) * ((((1 / 2 : ℂ) + (((14 : ℝ)) : ℂ) * I)) + 1) * ((((1 / 2 : ℂ) + (((14 : ℝ)) : ℂ) * I)) + 2) * ((((1 / 2 : ℂ) + (((14 : ℝ)) : ℂ) * I)) + 3) * ((((1 / 2 : ℂ) + (((14 : ℝ)) : ℂ) * I)) + 4) / 3024000000 - (((1 / 2 : ℂ) + (((14 : ℝ)) : ℂ) * I)) * ((((1 / 2 : ℂ) + (((14 : ℝ)) : ℂ) * I)) + 1) * ((((1 / 2 : ℂ) + (((14 : ℝ)) : ℂ) * I)) + 2) * ((((1 / 2 : ℂ) + (((14 : ℝ)) : ℂ) * I)) + 3) * ((((1 / 2 : ℂ) + (((14 : ℝ)) : ℂ) * I)) + 4) * ((((1 / 2 : ℂ) + (((14 : ℝ)) : ℂ) * I)) + 5) * ((((1 / 2 : ℂ) + (((14 : ℝ)) : ℂ) * I)) + 6) / 12096000000000) = B14
  generalize hBp14def : (-10 / ((((1 / 2 : ℂ) + (((14 : ℝ)) : ℂ) * I)) - 1) ^ 2 + 1 / 120 - (3 * (((1 / 2 : ℂ) + (((14 : ℝ)) : ℂ) * I)) ^ 2 + 6 * (((1 / 2 : ℂ) + (((14 : ℝ)) : ℂ) * I)) + 2) / 720000 + (5 * (((1 / 2 : ℂ) + (((14 : ℝ)) : ℂ) * I)) ^ 4 + 40 * (((1 / 2 : ℂ) + (((14 : ℝ)) : ℂ) * I)) ^ 3 + 105 * (((1 / 2 : ℂ) + (((14 : ℝ)) : ℂ) * I)) ^ 2 + 100 * (((1 / 2 : ℂ) + (((14 : ℝ)) : ℂ) * I)) + 24) / 3024000000 - (7 * (((1 / 2 : ℂ) + (((14 : ℝ)) : ℂ) * I)) ^ 6 + 126 * (((1 / 2 : ℂ) + (((14 : ℝ)) : ℂ) * I)) ^ 5 + 875 * (((1 / 2 : ℂ) + (((14 : ℝ)) : ℂ) * I)) ^ 4 + 2940 * (((1 / 2 : ℂ) + (((14 : ℝ)) : ℂ) * I)) ^ 3 + 4872 * (((1 / 2 : ℂ) + (((14 : ℝ)) : ℂ) * I)) ^ 2 + 3528 * (((1 / 2 : ℂ) + (((14 : ℝ)) : ℂ) * I)) + 720) / 12096000000000) = Bp14
  generalize hB2def : (10 / ((((1 / 2 : ℂ) + (((14.135 : ℝ)) : ℂ) * I)) - 1) + 1 / 2 + (((1 / 2 : ℂ) + (((14.135 : ℝ)) : ℂ) * I)) / 120 - (((1 / 2 : ℂ) + (((14.135 : ℝ)) : ℂ) * I)) * ((((1 / 2 : ℂ) + (((14.135 : ℝ)) : ℂ) * I)) + 1) * ((((1 / 2 : ℂ) + (((14.135 : ℝ)) : ℂ) * I)) + 2) / 720000 + (((1 / 2 : ℂ) + (((14.135 : ℝ)) : ℂ) * I)) * ((((1 / 2 : ℂ) + (((14.135 : ℝ)) : ℂ) * I)) + 1) * ((((1 / 2 : ℂ) + (((14.135 : ℝ)) : ℂ) * I)) + 2) * ((((1 / 2 : ℂ) + (((14.135 : ℝ)) : ℂ) * I)) + 3) * ((((1 / 2 : ℂ) + (((14.135 : ℝ)) : ℂ) * I)) + 4) / 3024000000 - (((1 / 2 : ℂ) + (((14.135 : ℝ)) : ℂ) * I)) * ((((1 / 2 : ℂ) + (((14.135 : ℝ)) : ℂ) * I)) + 1) * ((((1 / 2 : ℂ) + (((14.135 : ℝ)) : ℂ) * I)) + 2) * ((((1 / 2 : ℂ) + (((14.135 : ℝ)) : ℂ) * I)) + 3) * ((((1 / 2 : ℂ) + (((14.135 : ℝ)) : ℂ) * I)) + 4) * ((((1 / 2 : ℂ) + (((14.135 : ℝ)) : ℂ) * I)) + 5) * ((((1 / 2 : ℂ) + (((14.135 : ℝ)) : ℂ) * I)) + 6) / 12096000000000) = B2
  generalize hBp2def : (-10 / ((((1 / 2 : ℂ) + (((14.135 : ℝ)) : ℂ) * I)) - 1) ^ 2 + 1 / 120 - (3 * (((1 / 2 : ℂ) + (((14.135 : ℝ)) : ℂ) * I)) ^ 2 + 6 * (((1 / 2 : ℂ) + (((14.135 : ℝ)) : ℂ) * I)) + 2) / 720000 + (5 * (((1 / 2 : ℂ) + (((14.135 : ℝ)) : ℂ) * I)) ^ 4 + 40 * (((1 / 2 : ℂ) + (((14.135 : ℝ)) : ℂ) * I)) ^ 3 + 105 * (((1 / 2 : ℂ) + (((14.135 : ℝ)) : ℂ) * I)) ^ 2 + 100 * (((1 / 2 : ℂ) + (((14.135 : ℝ)) : ℂ) * I)) + 24) / 3024000000 - (7 * (((1 / 2 : ℂ) + (((14.135 : ℝ)) : ℂ) * I)) ^ 6 + 126 * (((1 / 2 : ℂ) + (((14.135 : ℝ)) : ℂ) * I)) ^ 5 + 875 * (((1 / 2 : ℂ) + (((14.135 : ℝ)) : ℂ) * I)) ^ 4 + 2940 * (((1 / 2 : ℂ) + (((14.135 : ℝ)) : ℂ) * I)) ^ 3 + 4872 * (((1 / 2 : ℂ) + (((14.135 : ℝ)) : ℂ) * I)) ^ 2 + 3528 * (((1 / 2 : ℂ) + (((14.135 : ℝ)) : ℂ) * I)) + 720) / 12096000000000) = Bp2
  have hB14 : B14.re ∈ Set.Icc (0.48007381 : ℝ) (0.48007382 : ℝ) ∧ B14.im ∈ Set.Icc (-0.59288496 : ℝ) (-0.59288495 : ℝ) ∧ Bp14.re ∈ Set.Icc (0.06002064 : ℝ) (0.06002065 : ℝ) ∧ Bp14.im ∈ Set.Icc (-0.00385972 : ℝ) (-0.00385971 : ℝ) := by rw [← hB14def, ← hBp14def]; refine ⟨?_, ?_, ?_, ?_⟩ <;> norm_num [Complex.div_re, Complex.div_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im, Complex.normSq_apply, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.re_ofNat, Complex.im_ofNat, Complex.one_re, Complex.one_im, Complex.natCast_re, Complex.natCast_im, pow_succ, pow_zero, pow_one, one_mul, mul_one, Set.mem_Icc]
  have hB2 : B2.re ∈ Set.Icc (0.4805881 : ℝ) (0.48058811 : ℝ) ∧ B2.im ∈ Set.Icc (-0.58484623 : ℝ) (-0.58484622 : ℝ) ∧ Bp2.re ∈ Set.Icc (0.05907626 : ℝ) (0.05907627 : ℝ) ∧ Bp2.im ∈ Set.Icc (-0.00376002 : ℝ) (-0.00376001 : ℝ) := by rw [← hB2def, ← hBp2def]; refine ⟨?_, ?_, ?_, ?_⟩ <;> norm_num [Complex.div_re, Complex.div_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im, Complex.normSq_apply, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.re_ofNat, Complex.im_ofNat, Complex.one_re, Complex.one_im, Complex.natCast_re, Complex.natCast_im, pow_succ, pow_zero, pow_one, one_mul, mul_one, Set.mem_Icc]
  rw [A_re_trig_z4q8x 14 B14, A_im_trig_z4q8x 14 B14, Aderiv_re_trig_z4q8x 14 B14 Bp14, Aderiv_im_trig_z4q8x 14 B14 Bp14, A_im_trig_z4q8x 14.135 B2, Aderiv_im_trig_z4q8x 14.135 B2 Bp2]
  have hl2 : Real.log (2 : ℝ) ∈ Set.Icc (0.6931471706 : ℝ) (0.6931471906 : ℝ) := by have h := log_bound_2_z4q8x; rw [abs_le] at h; constructor <;> linarith [h.1, h.2]
  have hl3 : Real.log (3 : ℝ) ∈ Set.Icc (1.0986122787 : ℝ) (1.0986122987 : ℝ) := by have h := log_bound_3_z4q8x; rw [abs_le] at h; constructor <;> linarith [h.1, h.2]
  have hl4 : Real.log (4 : ℝ) ∈ Set.Icc (1.3862943511 : ℝ) (1.3862943711 : ℝ) := by have h := log_bound_4_z4q8x; rw [abs_le] at h; constructor <;> linarith [h.1, h.2]
  have hl5 : Real.log (5 : ℝ) ∈ Set.Icc (1.6094379024 : ℝ) (1.6094379224 : ℝ) := by have h := log_bound_5_z4q8x; rw [abs_le] at h; constructor <;> linarith [h.1, h.2]
  have hl6 : Real.log (6 : ℝ) ∈ Set.Icc (1.7917594592 : ℝ) (1.7917594792 : ℝ) := by have h := log_bound_6_z4q8x; rw [abs_le] at h; constructor <;> linarith [h.1, h.2]
  have hl7 : Real.log (7 : ℝ) ∈ Set.Icc (1.9459101391 : ℝ) (1.9459101591 : ℝ) := by have h := log_bound_7_z4q8x; rw [abs_le] at h; constructor <;> linarith [h.1, h.2]
  have hl8 : Real.log (8 : ℝ) ∈ Set.Icc (2.0794415317 : ℝ) (2.0794415517 : ℝ) := by have h := log_bound_8_z4q8x; rw [abs_le] at h; constructor <;> linarith [h.1, h.2]
  have hl9 : Real.log (9 : ℝ) ∈ Set.Icc (2.1972245673 : ℝ) (2.1972245873 : ℝ) := by have h := log_bound_9_z4q8x; rw [abs_le] at h; constructor <;> linarith [h.1, h.2]
  have hl10 : Real.log (10 : ℝ) ∈ Set.Icc (2.302585083 : ℝ) (2.302585103 : ℝ) := by have h := log_bound_10_z4q8x; rw [abs_le] at h; constructor <;> linarith [h.1, h.2]
  have hp2 : ((2 : ℝ) ^ (-(1 / 2 : ℝ))) ∈ Set.Icc (0.70710677 : ℝ) (0.70710679 : ℝ) := by have h := amp_bound_2_z4q8x; rw [abs_le] at h; constructor <;> linarith [h.1, h.2]
  have hp3 : ((3 : ℝ) ^ (-(1 / 2 : ℝ))) ∈ Set.Icc (0.57735026 : ℝ) (0.57735028 : ℝ) := by have h := amp_bound_3_z4q8x; rw [abs_le] at h; constructor <;> linarith [h.1, h.2]
  have hp4 : ((4 : ℝ) ^ (-(1 / 2 : ℝ))) ∈ Set.Icc (0.49999999 : ℝ) (0.50000001 : ℝ) := by have h := amp_bound_4_z4q8x; rw [abs_le] at h; constructor <;> linarith [h.1, h.2]
  have hp5 : ((5 : ℝ) ^ (-(1 / 2 : ℝ))) ∈ Set.Icc (0.44721359 : ℝ) (0.44721361 : ℝ) := by have h := amp_bound_5_z4q8x; rw [abs_le] at h; constructor <;> linarith [h.1, h.2]
  have hp6 : ((6 : ℝ) ^ (-(1 / 2 : ℝ))) ∈ Set.Icc (0.40824828 : ℝ) (0.4082483 : ℝ) := by have h := amp_bound_6_z4q8x; rw [abs_le] at h; constructor <;> linarith [h.1, h.2]
  have hp7 : ((7 : ℝ) ^ (-(1 / 2 : ℝ))) ∈ Set.Icc (0.37796446 : ℝ) (0.37796448 : ℝ) := by have h := amp_bound_7_z4q8x; rw [abs_le] at h; constructor <;> linarith [h.1, h.2]
  have hp8 : ((8 : ℝ) ^ (-(1 / 2 : ℝ))) ∈ Set.Icc (0.35355338 : ℝ) (0.3535534 : ℝ) := by have h := amp_bound_8_z4q8x; rw [abs_le] at h; constructor <;> linarith [h.1, h.2]
  have hp9 : ((9 : ℝ) ^ (-(1 / 2 : ℝ))) ∈ Set.Icc (0.33333332 : ℝ) (0.33333334 : ℝ) := by have h := amp_bound_9_z4q8x; rw [abs_le] at h; constructor <;> linarith [h.1, h.2]
  have hp10 : ((10 : ℝ) ^ (-(1 / 2 : ℝ))) ∈ Set.Icc (0.31622776 : ℝ) (0.31622778 : ℝ) := by have h := amp_bound_10_z4q8x; rw [abs_le] at h; constructor <;> linarith [h.1, h.2]
  obtain ⟨hc2, hs2⟩ := phase_low14_q5n8c 0; obtain ⟨hc3, hs3⟩ := phase_low14_q5n8c 1; obtain ⟨hc4, hs4⟩ := phase_low14_q5n8c 2; obtain ⟨hc5, hs5⟩ := phase_low14_q5n8c 3; obtain ⟨hc6, hs6⟩ := phase_low14_q5n8c 4; obtain ⟨hc7, hs7⟩ := phase_low14_q5n8c 5; obtain ⟨hc8, hs8⟩ := phase_low14_q5n8c 6; obtain ⟨hc9, hs9⟩ := phase_low14_q5n8c 7; obtain ⟨hc10, hs10⟩ := phase_low14_q5n8c 8
  obtain ⟨gc2, gs2⟩ := phase_all_z4q8x 0 0 (14.135 : ℝ) (by norm_num [Rat.cast_ofScientific]); obtain ⟨gc3, gs3⟩ := phase_all_z4q8x 0 1 (14.135 : ℝ) (by norm_num [Rat.cast_ofScientific]); obtain ⟨gc4, gs4⟩ := phase_all_z4q8x 0 2 (14.135 : ℝ) (by norm_num [Rat.cast_ofScientific]); obtain ⟨gc5, gs5⟩ := phase_all_z4q8x 0 3 (14.135 : ℝ) (by norm_num [Rat.cast_ofScientific]); obtain ⟨gc6, gs6⟩ := phase_all_z4q8x 0 4 (14.135 : ℝ) (by norm_num [Rat.cast_ofScientific]); obtain ⟨gc7, gs7⟩ := phase_all_z4q8x 0 5 (14.135 : ℝ) (by norm_num [Rat.cast_ofScientific]); obtain ⟨gc8, gs8⟩ := phase_all_z4q8x 0 6 (14.135 : ℝ) (by norm_num [Rat.cast_ofScientific]); obtain ⟨gc9, gs9⟩ := phase_all_z4q8x 0 7 (14.135 : ℝ) (by norm_num [Rat.cast_ofScientific]); obtain ⟨gc10, gs10⟩ := phase_all_z4q8x 0 8 (14.135 : ℝ) (by norm_num [Rat.cast_ofScientific])
  simp only [Matrix.cons_val, Fin.reduceFinMk, Fin.reduceCastSucc, Fin.castSucc_mk, Fin.isValue, Fin.val_mk, Fin.val_ofNat, Fin.val_natCast, Fin.val_zero, Fin.val_one, Nat.cast_ofNat, Nat.reduceAdd, Nat.reduceMod, Matrix.cons_val_zero, Matrix.cons_val_zero', Matrix.cons_val_succ, Matrix.cons_val_succ', Rat.cast_ofScientific] at hc2 hs2 hc3 hs3 hc4 hs4 hc5 hs5 hc6 hs6 hc7 hs7 hc8 hs8 hc9 hs9 hc10 hs10 gc2 gs2 gc3 gs3 gc4 gs4 gc5 gs5 gc6 gs6 gc7 gs7 gc8 gs8 gc9 gs9 gc10 gs10
  refine ⟨?_, ?_, ?_, ?_⟩ <;> dyadic_interval [prec := 40]
private lemma Aexpr_back_taylor_q5n8c {u v : ℝ} (hu : 14 ≤ u) (huv : u ≤ v) (hv : v ≤ 20) :
    let F : ℝ → ℂ := fun x => (1 + ((( 2 : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * Complex.exp (-(((x * Real.log (2 : ℝ) : ℝ)) : ℂ) * I) + ((( 3 : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * Complex.exp (-(((x * Real.log (3 : ℝ) : ℝ)) : ℂ) * I) + ((( 4 : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * Complex.exp (-(((x * Real.log (4 : ℝ) : ℝ)) : ℂ) * I) + ((( 5 : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * Complex.exp (-(((x * Real.log (5 : ℝ) : ℝ)) : ℂ) * I) + ((( 6 : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * Complex.exp (-(((x * Real.log (6 : ℝ) : ℝ)) : ℂ) * I) + ((( 7 : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * Complex.exp (-(((x * Real.log (7 : ℝ) : ℝ)) : ℂ) * I) + ((( 8 : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * Complex.exp (-(((x * Real.log (8 : ℝ) : ℝ)) : ℂ) * I) + ((( 9 : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * Complex.exp (-(((x * Real.log (9 : ℝ) : ℝ)) : ℂ) * I) + ((( 10 : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * Complex.exp (-(((x * Real.log (10 : ℝ) : ℝ)) : ℂ) * I) * (10 / ((((1 / 2 : ℂ) + (x : ℂ) * I)) - 1) + 1 / 2 + (((1 / 2 : ℂ) + (x : ℂ) * I)) / 120 - (((1 / 2 : ℂ) + (x : ℂ) * I)) * ((((1 / 2 : ℂ) + (x : ℂ) * I)) + 1) * ((((1 / 2 : ℂ) + (x : ℂ) * I)) + 2) / 720000 + (((1 / 2 : ℂ) + (x : ℂ) * I)) * ((((1 / 2 : ℂ) + (x : ℂ) * I)) + 1) * ((((1 / 2 : ℂ) + (x : ℂ) * I)) + 2) * ((((1 / 2 : ℂ) + (x : ℂ) * I)) + 3) * ((((1 / 2 : ℂ) + (x : ℂ) * I)) + 4) / 3024000000 - (((1 / 2 : ℂ) + (x : ℂ) * I)) * ((((1 / 2 : ℂ) + (x : ℂ) * I)) + 1) * ((((1 / 2 : ℂ) + (x : ℂ) * I)) + 2) * ((((1 / 2 : ℂ) + (x : ℂ) * I)) + 3) * ((((1 / 2 : ℂ) + (x : ℂ) * I)) + 4) * ((((1 / 2 : ℂ) + (x : ℂ) * I)) + 5) * ((((1 / 2 : ℂ) + (x : ℂ) * I)) + 6) / 12096000000000))
    let F' : ℝ → ℂ := fun x => (((( 2 : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * (-(((Real.log (2 : ℝ) : ℝ) : ℂ) * I)) * Complex.exp (-(((x * Real.log (2 : ℝ) : ℝ)) : ℂ) * I) + ((( 3 : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * (-(((Real.log (3 : ℝ) : ℝ) : ℂ) * I)) * Complex.exp (-(((x * Real.log (3 : ℝ) : ℝ)) : ℂ) * I) + ((( 4 : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * (-(((Real.log (4 : ℝ) : ℝ) : ℂ) * I)) * Complex.exp (-(((x * Real.log (4 : ℝ) : ℝ)) : ℂ) * I) + ((( 5 : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * (-(((Real.log (5 : ℝ) : ℝ) : ℂ) * I)) * Complex.exp (-(((x * Real.log (5 : ℝ) : ℝ)) : ℂ) * I) + ((( 6 : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * (-(((Real.log (6 : ℝ) : ℝ) : ℂ) * I)) * Complex.exp (-(((x * Real.log (6 : ℝ) : ℝ)) : ℂ) * I) + ((( 7 : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * (-(((Real.log (7 : ℝ) : ℝ) : ℂ) * I)) * Complex.exp (-(((x * Real.log (7 : ℝ) : ℝ)) : ℂ) * I) + ((( 8 : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * (-(((Real.log (8 : ℝ) : ℝ) : ℂ) * I)) * Complex.exp (-(((x * Real.log (8 : ℝ) : ℝ)) : ℂ) * I) + ((( 9 : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * (-(((Real.log (9 : ℝ) : ℝ) : ℂ) * I)) * Complex.exp (-(((x * Real.log (9 : ℝ) : ℝ)) : ℂ) * I) + ((( 10 : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * Complex.exp (-(((x * Real.log (10 : ℝ) : ℝ)) : ℂ) * I) * (I * ((-10 / ((((1 / 2 : ℂ) + (x : ℂ) * I)) - 1) ^ 2 + 1 / 120 - (3 * (((1 / 2 : ℂ) + (x : ℂ) * I)) ^ 2 + 6 * (((1 / 2 : ℂ) + (x : ℂ) * I)) + 2) / 720000 + (5 * (((1 / 2 : ℂ) + (x : ℂ) * I)) ^ 4 + 40 * (((1 / 2 : ℂ) + (x : ℂ) * I)) ^ 3 + 105 * (((1 / 2 : ℂ) + (x : ℂ) * I)) ^ 2 + 100 * (((1 / 2 : ℂ) + (x : ℂ) * I)) + 24) / 3024000000 - (7 * (((1 / 2 : ℂ) + (x : ℂ) * I)) ^ 6 + 126 * (((1 / 2 : ℂ) + (x : ℂ) * I)) ^ 5 + 875 * (((1 / 2 : ℂ) + (x : ℂ) * I)) ^ 4 + 2940 * (((1 / 2 : ℂ) + (x : ℂ) * I)) ^ 3 + 4872 * (((1 / 2 : ℂ) + (x : ℂ) * I)) ^ 2 + 3528 * (((1 / 2 : ℂ) + (x : ℂ) * I)) + 720) / 12096000000000) - ((Real.log (10 : ℝ) : ℝ) : ℂ) * (10 / ((((1 / 2 : ℂ) + (x : ℂ) * I)) - 1) + 1 / 2 + (((1 / 2 : ℂ) + (x : ℂ) * I)) / 120 - (((1 / 2 : ℂ) + (x : ℂ) * I)) * ((((1 / 2 : ℂ) + (x : ℂ) * I)) + 1) * ((((1 / 2 : ℂ) + (x : ℂ) * I)) + 2) / 720000 + (((1 / 2 : ℂ) + (x : ℂ) * I)) * ((((1 / 2 : ℂ) + (x : ℂ) * I)) + 1) * ((((1 / 2 : ℂ) + (x : ℂ) * I)) + 2) * ((((1 / 2 : ℂ) + (x : ℂ) * I)) + 3) * ((((1 / 2 : ℂ) + (x : ℂ) * I)) + 4) / 3024000000 - (((1 / 2 : ℂ) + (x : ℂ) * I)) * ((((1 / 2 : ℂ) + (x : ℂ) * I)) + 1) * ((((1 / 2 : ℂ) + (x : ℂ) * I)) + 2) * ((((1 / 2 : ℂ) + (x : ℂ) * I)) + 3) * ((((1 / 2 : ℂ) + (x : ℂ) * I)) + 4) * ((((1 / 2 : ℂ) + (x : ℂ) * I)) + 5) * ((((1 / 2 : ℂ) + (x : ℂ) * I)) + 6) / 12096000000000))))
    ‖F u - (F v - F' v * ((v - u : ℝ) : ℂ))‖ ≤ (15 / 2) * (v - u) ^ 2 := by
  dsimp only
  let F : ℝ → ℂ := fun x => (1 + ((( 2 : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * Complex.exp (-(((x * Real.log (2 : ℝ) : ℝ)) : ℂ) * I) + ((( 3 : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * Complex.exp (-(((x * Real.log (3 : ℝ) : ℝ)) : ℂ) * I) + ((( 4 : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * Complex.exp (-(((x * Real.log (4 : ℝ) : ℝ)) : ℂ) * I) + ((( 5 : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * Complex.exp (-(((x * Real.log (5 : ℝ) : ℝ)) : ℂ) * I) + ((( 6 : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * Complex.exp (-(((x * Real.log (6 : ℝ) : ℝ)) : ℂ) * I) + ((( 7 : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * Complex.exp (-(((x * Real.log (7 : ℝ) : ℝ)) : ℂ) * I) + ((( 8 : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * Complex.exp (-(((x * Real.log (8 : ℝ) : ℝ)) : ℂ) * I) + ((( 9 : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * Complex.exp (-(((x * Real.log (9 : ℝ) : ℝ)) : ℂ) * I) + ((( 10 : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * Complex.exp (-(((x * Real.log (10 : ℝ) : ℝ)) : ℂ) * I) * (10 / ((((1 / 2 : ℂ) + (x : ℂ) * I)) - 1) + 1 / 2 + (((1 / 2 : ℂ) + (x : ℂ) * I)) / 120 - (((1 / 2 : ℂ) + (x : ℂ) * I)) * ((((1 / 2 : ℂ) + (x : ℂ) * I)) + 1) * ((((1 / 2 : ℂ) + (x : ℂ) * I)) + 2) / 720000 + (((1 / 2 : ℂ) + (x : ℂ) * I)) * ((((1 / 2 : ℂ) + (x : ℂ) * I)) + 1) * ((((1 / 2 : ℂ) + (x : ℂ) * I)) + 2) * ((((1 / 2 : ℂ) + (x : ℂ) * I)) + 3) * ((((1 / 2 : ℂ) + (x : ℂ) * I)) + 4) / 3024000000 - (((1 / 2 : ℂ) + (x : ℂ) * I)) * ((((1 / 2 : ℂ) + (x : ℂ) * I)) + 1) * ((((1 / 2 : ℂ) + (x : ℂ) * I)) + 2) * ((((1 / 2 : ℂ) + (x : ℂ) * I)) + 3) * ((((1 / 2 : ℂ) + (x : ℂ) * I)) + 4) * ((((1 / 2 : ℂ) + (x : ℂ) * I)) + 5) * ((((1 / 2 : ℂ) + (x : ℂ) * I)) + 6) / 12096000000000))
  let F' : ℝ → ℂ := fun x => (((( 2 : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * (-(((Real.log (2 : ℝ) : ℝ) : ℂ) * I)) * Complex.exp (-(((x * Real.log (2 : ℝ) : ℝ)) : ℂ) * I) + ((( 3 : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * (-(((Real.log (3 : ℝ) : ℝ) : ℂ) * I)) * Complex.exp (-(((x * Real.log (3 : ℝ) : ℝ)) : ℂ) * I) + ((( 4 : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * (-(((Real.log (4 : ℝ) : ℝ) : ℂ) * I)) * Complex.exp (-(((x * Real.log (4 : ℝ) : ℝ)) : ℂ) * I) + ((( 5 : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * (-(((Real.log (5 : ℝ) : ℝ) : ℂ) * I)) * Complex.exp (-(((x * Real.log (5 : ℝ) : ℝ)) : ℂ) * I) + ((( 6 : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * (-(((Real.log (6 : ℝ) : ℝ) : ℂ) * I)) * Complex.exp (-(((x * Real.log (6 : ℝ) : ℝ)) : ℂ) * I) + ((( 7 : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * (-(((Real.log (7 : ℝ) : ℝ) : ℂ) * I)) * Complex.exp (-(((x * Real.log (7 : ℝ) : ℝ)) : ℂ) * I) + ((( 8 : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * (-(((Real.log (8 : ℝ) : ℝ) : ℂ) * I)) * Complex.exp (-(((x * Real.log (8 : ℝ) : ℝ)) : ℂ) * I) + ((( 9 : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * (-(((Real.log (9 : ℝ) : ℝ) : ℂ) * I)) * Complex.exp (-(((x * Real.log (9 : ℝ) : ℝ)) : ℂ) * I) + ((( 10 : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * Complex.exp (-(((x * Real.log (10 : ℝ) : ℝ)) : ℂ) * I) * (I * ((-10 / ((((1 / 2 : ℂ) + (x : ℂ) * I)) - 1) ^ 2 + 1 / 120 - (3 * (((1 / 2 : ℂ) + (x : ℂ) * I)) ^ 2 + 6 * (((1 / 2 : ℂ) + (x : ℂ) * I)) + 2) / 720000 + (5 * (((1 / 2 : ℂ) + (x : ℂ) * I)) ^ 4 + 40 * (((1 / 2 : ℂ) + (x : ℂ) * I)) ^ 3 + 105 * (((1 / 2 : ℂ) + (x : ℂ) * I)) ^ 2 + 100 * (((1 / 2 : ℂ) + (x : ℂ) * I)) + 24) / 3024000000 - (7 * (((1 / 2 : ℂ) + (x : ℂ) * I)) ^ 6 + 126 * (((1 / 2 : ℂ) + (x : ℂ) * I)) ^ 5 + 875 * (((1 / 2 : ℂ) + (x : ℂ) * I)) ^ 4 + 2940 * (((1 / 2 : ℂ) + (x : ℂ) * I)) ^ 3 + 4872 * (((1 / 2 : ℂ) + (x : ℂ) * I)) ^ 2 + 3528 * (((1 / 2 : ℂ) + (x : ℂ) * I)) + 720) / 12096000000000) - ((Real.log (10 : ℝ) : ℝ) : ℂ) * (10 / ((((1 / 2 : ℂ) + (x : ℂ) * I)) - 1) + 1 / 2 + (((1 / 2 : ℂ) + (x : ℂ) * I)) / 120 - (((1 / 2 : ℂ) + (x : ℂ) * I)) * ((((1 / 2 : ℂ) + (x : ℂ) * I)) + 1) * ((((1 / 2 : ℂ) + (x : ℂ) * I)) + 2) / 720000 + (((1 / 2 : ℂ) + (x : ℂ) * I)) * ((((1 / 2 : ℂ) + (x : ℂ) * I)) + 1) * ((((1 / 2 : ℂ) + (x : ℂ) * I)) + 2) * ((((1 / 2 : ℂ) + (x : ℂ) * I)) + 3) * ((((1 / 2 : ℂ) + (x : ℂ) * I)) + 4) / 3024000000 - (((1 / 2 : ℂ) + (x : ℂ) * I)) * ((((1 / 2 : ℂ) + (x : ℂ) * I)) + 1) * ((((1 / 2 : ℂ) + (x : ℂ) * I)) + 2) * ((((1 / 2 : ℂ) + (x : ℂ) * I)) + 3) * ((((1 / 2 : ℂ) + (x : ℂ) * I)) + 4) * ((((1 / 2 : ℂ) + (x : ℂ) * I)) + 5) * ((((1 / 2 : ℂ) + (x : ℂ) * I)) + 6) / 12096000000000))))
  let d : ℝ := v - u
  have hd0 : 0 ≤ d := by dsimp only [d]; linarith
  let G : ℝ → ℂ := fun y => F (v - y) - F v + F' v * (y : ℂ)
  let B : ℝ → ℝ := fun y => (15 / 2) * y ^ 2
  have hFc : Continuous F := continuous_iff_continuousAt.mpr (fun x => by dsimp only [F]; exact (hasDerivAt_Aexpr_z4q8x x).continuousAt)
  have hGcont : ContinuousOn G (Set.Icc 0 d) := (((hFc.comp (continuous_const.sub continuous_id)).sub continuous_const).add (continuous_const.mul Complex.continuous_ofReal)).continuousOn
  have hGderiv : ∀ y ∈ Set.Ico 0 d, HasDerivWithinAt G (-(F' (v - y)) + F' v) (Set.Ici y) y := by
    intro y hy
    have hFcomp : HasDerivAt (fun y : ℝ => F (v - y)) (-(F' (v - y))) y := by
      have hFd : HasDerivAt F (F' (v - y)) (v - y) := by dsimp only [F, F']; exact hasDerivAt_Aexpr_z4q8x (v - y)
      simpa using HasDerivAt.comp_const_sub (a := v) (x := y) hFd
    have hreal : HasDerivAt (fun y : ℝ => (y : ℂ)) (1 : ℂ) y := by simpa using ((hasDerivAt_id y).ofReal_comp)
    have hterm : HasDerivAt (fun y : ℝ => F' v * (y : ℂ)) (F' v) y := by simpa using hreal.const_mul (F' v)
    have hGd : HasDerivAt G (-(F' (v - y)) + F' v) y := by
      have h := (hFcomp.sub_const (F v)).add hterm
      convert h using 1
      all_goals first | (funext z; simp [G]) | ring
    exact hGd.hasDerivWithinAt
  have hbound : ∀ y ∈ Set.Ico 0 d, ‖(-(F' (v - y)) + F' v)‖ ≤ 15 * y := by
    intro y hy
    have hyd : y < d := hy.2
    have hy0 : 0 ≤ y := hy.1
    have hlip := Aderiv_lipschitz_z4q8x (u := v - y) (v := v) (by dsimp only [d] at hyd; linarith) (by linarith) hv
    have heq : (-(F' (v - y)) + F' v) = F' v - F' (v - y) := by ring
    rw [heq]
    have hyEq : v - (v - y) = y := by ring
    dsimp only at hlip
    rw [hyEq] at hlip
    simpa only [F'] using hlip
  have hBderiv : ∀ y : ℝ, HasDerivAt B (15 * y) y := by
    intro y
    have hsq : HasDerivAt (fun y : ℝ => y ^ 2) (2 * y) y := by simpa using hasDerivAt_pow 2 y
    have h := hsq.const_mul (15 / 2 : ℝ)
    dsimp only [B]
    convert h using 1 <;> ring
  have hfence := image_norm_le_of_norm_deriv_right_le_deriv_boundary
    (f := G) (f' := fun y : ℝ => -(F' (v - y)) + F' v)
    (a := 0) (b := d) hGcont hGderiv (B := B) (B' := fun y : ℝ => 15 * y)
    (by dsimp only [G, B]; simp) hBderiv hbound
  have hGd := hfence ⟨hd0, le_rfl⟩
  have hGd' : ‖F u - F v + F' v * ((v - u : ℝ) : ℂ)‖ ≤ (15 / 2) * (v - u) ^ 2 := by
    dsimp only [G, B] at hGd
    rw [show v - d = u by dsimp only [d]; ring] at hGd
    simpa only [d] using hGd
  have heq : F u - (F v - F' v * ((v - u : ℝ) : ℂ)) = F u - F v + F' v * ((v - u : ℝ) : ℂ) := by ring
  rw [heq]; exact hGd'
private theorem A_lower_high_q5n8c {t : ℝ} (ht14 : (14 : ℝ) ≤ t) (ht : t ≤ 14.134) :
    let A : ℝ → ℂ := fun x => (1 + ((( 2 : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * Complex.exp (-(((x * Real.log (2 : ℝ) : ℝ)) : ℂ) * I) + ((( 3 : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * Complex.exp (-(((x * Real.log (3 : ℝ) : ℝ)) : ℂ) * I) + ((( 4 : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * Complex.exp (-(((x * Real.log (4 : ℝ) : ℝ)) : ℂ) * I) + ((( 5 : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * Complex.exp (-(((x * Real.log (5 : ℝ) : ℝ)) : ℂ) * I) + ((( 6 : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * Complex.exp (-(((x * Real.log (6 : ℝ) : ℝ)) : ℂ) * I) + ((( 7 : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * Complex.exp (-(((x * Real.log (7 : ℝ) : ℝ)) : ℂ) * I) + ((( 8 : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * Complex.exp (-(((x * Real.log (8 : ℝ) : ℝ)) : ℂ) * I) + ((( 9 : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * Complex.exp (-(((x * Real.log (9 : ℝ) : ℝ)) : ℂ) * I) + ((( 10 : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * Complex.exp (-(((x * Real.log (10 : ℝ) : ℝ)) : ℂ) * I) * (10 / ((((1 / 2 : ℂ) + (x : ℂ) * I)) - 1) + 1 / 2 + (((1 / 2 : ℂ) + (x : ℂ) * I)) / 120 - (((1 / 2 : ℂ) + (x : ℂ) * I)) * ((((1 / 2 : ℂ) + (x : ℂ) * I)) + 1) * ((((1 / 2 : ℂ) + (x : ℂ) * I)) + 2) / 720000 + (((1 / 2 : ℂ) + (x : ℂ) * I)) * ((((1 / 2 : ℂ) + (x : ℂ) * I)) + 1) * ((((1 / 2 : ℂ) + (x : ℂ) * I)) + 2) * ((((1 / 2 : ℂ) + (x : ℂ) * I)) + 3) * ((((1 / 2 : ℂ) + (x : ℂ) * I)) + 4) / 3024000000 - (((1 / 2 : ℂ) + (x : ℂ) * I)) * ((((1 / 2 : ℂ) + (x : ℂ) * I)) + 1) * ((((1 / 2 : ℂ) + (x : ℂ) * I)) + 2) * ((((1 / 2 : ℂ) + (x : ℂ) * I)) + 3) * ((((1 / 2 : ℂ) + (x : ℂ) * I)) + 4) * ((((1 / 2 : ℂ) + (x : ℂ) * I)) + 5) * ((((1 / 2 : ℂ) + (x : ℂ) * I)) + 6) / 12096000000000))
    (1 / 40000 : ℝ) < ‖A t‖ := by
  let A : ℝ → ℂ := fun x => (1 + ((( 2 : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * Complex.exp (-(((x * Real.log (2 : ℝ) : ℝ)) : ℂ) * I) + ((( 3 : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * Complex.exp (-(((x * Real.log (3 : ℝ) : ℝ)) : ℂ) * I) + ((( 4 : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * Complex.exp (-(((x * Real.log (4 : ℝ) : ℝ)) : ℂ) * I) + ((( 5 : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * Complex.exp (-(((x * Real.log (5 : ℝ) : ℝ)) : ℂ) * I) + ((( 6 : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * Complex.exp (-(((x * Real.log (6 : ℝ) : ℝ)) : ℂ) * I) + ((( 7 : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * Complex.exp (-(((x * Real.log (7 : ℝ) : ℝ)) : ℂ) * I) + ((( 8 : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * Complex.exp (-(((x * Real.log (8 : ℝ) : ℝ)) : ℂ) * I) + ((( 9 : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * Complex.exp (-(((x * Real.log (9 : ℝ) : ℝ)) : ℂ) * I) + ((( 10 : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * Complex.exp (-(((x * Real.log (10 : ℝ) : ℝ)) : ℂ) * I) * (10 / ((((1 / 2 : ℂ) + (x : ℂ) * I)) - 1) + 1 / 2 + (((1 / 2 : ℂ) + (x : ℂ) * I)) / 120 - (((1 / 2 : ℂ) + (x : ℂ) * I)) * ((((1 / 2 : ℂ) + (x : ℂ) * I)) + 1) * ((((1 / 2 : ℂ) + (x : ℂ) * I)) + 2) / 720000 + (((1 / 2 : ℂ) + (x : ℂ) * I)) * ((((1 / 2 : ℂ) + (x : ℂ) * I)) + 1) * ((((1 / 2 : ℂ) + (x : ℂ) * I)) + 2) * ((((1 / 2 : ℂ) + (x : ℂ) * I)) + 3) * ((((1 / 2 : ℂ) + (x : ℂ) * I)) + 4) / 3024000000 - (((1 / 2 : ℂ) + (x : ℂ) * I)) * ((((1 / 2 : ℂ) + (x : ℂ) * I)) + 1) * ((((1 / 2 : ℂ) + (x : ℂ) * I)) + 2) * ((((1 / 2 : ℂ) + (x : ℂ) * I)) + 3) * ((((1 / 2 : ℂ) + (x : ℂ) * I)) + 4) * ((((1 / 2 : ℂ) + (x : ℂ) * I)) + 5) * ((((1 / 2 : ℂ) + (x : ℂ) * I)) + 6) / 12096000000000))
  let A' : ℝ → ℂ := fun x => (((( 2 : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * (-(((Real.log (2 : ℝ) : ℝ) : ℂ) * I)) * Complex.exp (-(((x * Real.log (2 : ℝ) : ℝ)) : ℂ) * I) + ((( 3 : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * (-(((Real.log (3 : ℝ) : ℝ) : ℂ) * I)) * Complex.exp (-(((x * Real.log (3 : ℝ) : ℝ)) : ℂ) * I) + ((( 4 : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * (-(((Real.log (4 : ℝ) : ℝ) : ℂ) * I)) * Complex.exp (-(((x * Real.log (4 : ℝ) : ℝ)) : ℂ) * I) + ((( 5 : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * (-(((Real.log (5 : ℝ) : ℝ) : ℂ) * I)) * Complex.exp (-(((x * Real.log (5 : ℝ) : ℝ)) : ℂ) * I) + ((( 6 : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * (-(((Real.log (6 : ℝ) : ℝ) : ℂ) * I)) * Complex.exp (-(((x * Real.log (6 : ℝ) : ℝ)) : ℂ) * I) + ((( 7 : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * (-(((Real.log (7 : ℝ) : ℝ) : ℂ) * I)) * Complex.exp (-(((x * Real.log (7 : ℝ) : ℝ)) : ℂ) * I) + ((( 8 : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * (-(((Real.log (8 : ℝ) : ℝ) : ℂ) * I)) * Complex.exp (-(((x * Real.log (8 : ℝ) : ℝ)) : ℂ) * I) + ((( 9 : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * (-(((Real.log (9 : ℝ) : ℝ) : ℂ) * I)) * Complex.exp (-(((x * Real.log (9 : ℝ) : ℝ)) : ℂ) * I) + ((( 10 : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * Complex.exp (-(((x * Real.log (10 : ℝ) : ℝ)) : ℂ) * I) * (I * ((-10 / ((((1 / 2 : ℂ) + (x : ℂ) * I)) - 1) ^ 2 + 1 / 120 - (3 * (((1 / 2 : ℂ) + (x : ℂ) * I)) ^ 2 + 6 * (((1 / 2 : ℂ) + (x : ℂ) * I)) + 2) / 720000 + (5 * (((1 / 2 : ℂ) + (x : ℂ) * I)) ^ 4 + 40 * (((1 / 2 : ℂ) + (x : ℂ) * I)) ^ 3 + 105 * (((1 / 2 : ℂ) + (x : ℂ) * I)) ^ 2 + 100 * (((1 / 2 : ℂ) + (x : ℂ) * I)) + 24) / 3024000000 - (7 * (((1 / 2 : ℂ) + (x : ℂ) * I)) ^ 6 + 126 * (((1 / 2 : ℂ) + (x : ℂ) * I)) ^ 5 + 875 * (((1 / 2 : ℂ) + (x : ℂ) * I)) ^ 4 + 2940 * (((1 / 2 : ℂ) + (x : ℂ) * I)) ^ 3 + 4872 * (((1 / 2 : ℂ) + (x : ℂ) * I)) ^ 2 + 3528 * (((1 / 2 : ℂ) + (x : ℂ) * I)) + 720) / 12096000000000) - ((Real.log (10 : ℝ) : ℝ) : ℂ) * (10 / ((((1 / 2 : ℂ) + (x : ℂ) * I)) - 1) + 1 / 2 + (((1 / 2 : ℂ) + (x : ℂ) * I)) / 120 - (((1 / 2 : ℂ) + (x : ℂ) * I)) * ((((1 / 2 : ℂ) + (x : ℂ) * I)) + 1) * ((((1 / 2 : ℂ) + (x : ℂ) * I)) + 2) / 720000 + (((1 / 2 : ℂ) + (x : ℂ) * I)) * ((((1 / 2 : ℂ) + (x : ℂ) * I)) + 1) * ((((1 / 2 : ℂ) + (x : ℂ) * I)) + 2) * ((((1 / 2 : ℂ) + (x : ℂ) * I)) + 3) * ((((1 / 2 : ℂ) + (x : ℂ) * I)) + 4) / 3024000000 - (((1 / 2 : ℂ) + (x : ℂ) * I)) * ((((1 / 2 : ℂ) + (x : ℂ) * I)) + 1) * ((((1 / 2 : ℂ) + (x : ℂ) * I)) + 2) * ((((1 / 2 : ℂ) + (x : ℂ) * I)) + 3) * ((((1 / 2 : ℂ) + (x : ℂ) * I)) + 4) * ((((1 / 2 : ℂ) + (x : ℂ) * I)) + 5) * ((((1 / 2 : ℂ) + (x : ℂ) * I)) + 6) / 12096000000000))))
  have hbx := A_anchor_boxes_q5n8c
  have hb : ((0.105 : ℝ) ^ 2 ≤ (A 14).re ^ 2 + (A 14).im ^ 2) ∧ ((A' 14).re ^ 2 + (A' 14).im ^ 2 ≤ (0.78 : ℝ) ^ 2) ∧ (A (14.135 : ℝ)).im ≤ 0.0003 ∧ ((0.78 : ℝ) ≤ (A' (14.135 : ℝ)).im) := by dsimp only at hbx; simpa only [A, A'] using hbx
  obtain ⟨hA14sq, hAp14sq, hImv, hImdv⟩ := hb
  have hsq : ∀ z : ℂ, ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by intro z; rw [Complex.sq_norm, Complex.normSq_apply]; ring
  have hA14 : (0.105 : ℝ) ≤ ‖A 14‖ := (sq_le_sq₀ (by norm_num) (norm_nonneg _)).mp (by rw [hsq]; exact hA14sq)
  have hAp14 : ‖A' 14‖ ≤ 0.78 := (sq_le_sq₀ (norm_nonneg _) (by norm_num)).mp (by rw [hsq]; exact hAp14sq)
  have hlarge : (1 / 40000 : ℝ) < ‖A t‖ := by
    by_cases hcut : t ≤ 14.06
    · have htay := Aexpr_taylor_z4q8x (u := 14) (v := t) (by norm_num : (14:ℝ) ≤ 14) ht14 (by linarith)
      have htay' : ‖A t - A 14‖ ≤ (‖A' 14‖ + 15 * (t - 14)) * (t - 14) := by dsimp only at htay; simpa only [A, A'] using htay
      have hdist : ‖A t - A 14‖ ≤ ((0.78 : ℝ) + 15 * (t - 14)) * (t - 14) := htay'.trans (mul_le_mul_of_nonneg_right (by linarith [hAp14]) (by linarith))
      have htri : ‖A 14‖ ≤ ‖A t‖ + ‖A t - A 14‖ := by
        have he : A 14 = A t - (A t - A 14) := by ring
        rw [show ‖A 14‖ = ‖A t - (A t - A 14)‖ from congrArg norm he]
        exact norm_sub_le (A t) (A t - A 14)
      have hh0 : 0 ≤ t - 14 := by linarith
      have hh1 : t - 14 ≤ 3 / 50 := by linarith
      have hquad : (t - 14) ^ 2 ≤ (3 / 50) * (t - 14) := by nlinarith [mul_nonneg hh0 (sub_nonneg.mpr hh1)]
      nlinarith [hA14, hdist, htri, hh0, hh1, hquad]
    · have hge : (14.06 : ℝ) < t := not_le.mp hcut
      have hdlo : (1 / 1000 : ℝ) ≤ 14.135 - t := by linarith
      have hdhi : 14.135 - t ≤ 3 / 40 := by linarith
      have htb := Aexpr_back_taylor_q5n8c (u := t) (v := 14.135) ht14 (by linarith) (by norm_num : (14.135:ℝ) ≤ 20)
      let lin : ℂ := A (14.135 : ℝ) - A' (14.135 : ℝ) * ((14.135 - t : ℝ) : ℂ)
      have htb_lin : ‖A t - lin‖ ≤ (15 / 2) * (14.135 - t) ^ 2 := by dsimp only at htb; dsimp only [lin]; simpa only [A, A'] using htb
      have hlin_im : lin.im = (A 14.135).im - (A' 14.135).im * (14.135 - t) := by simp only [lin, Complex.sub_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero, add_zero]; ring
      have hlin_le : lin.im ≤ 0.0003 - 0.78 * (14.135 - t) := by rw [hlin_im]; nlinarith [hImv, hImdv, hdlo]
      have him_le : (A t).im - lin.im ≤ ‖A t - lin‖ := by
        have h1 : (A t - lin).im = (A t).im - lin.im := by simp
        rw [← h1]
        exact (le_abs_self _).trans (Complex.abs_im_le_norm _)
      have him_upper : (A t).im ≤ 0.0003 - 0.78 * (14.135 - t) + (15 / 2) * (14.135 - t) ^ 2 := by linarith [htb_lin, hlin_le, him_le]
      have hrhs : 0.0003 - 0.78 * (14.135 - t) + (15 / 2) * (14.135 - t) ^ 2 < -1 / 40000 := by nlinarith [mul_nonneg (sub_nonneg.mpr hdlo) (sub_nonneg.mpr hdhi), hdlo, hdhi]
      have him_lt : (A t).im < -1 / 40000 := by linarith
      have habs : (1 / 40000 : ℝ) < |(A t).im| := by rw [abs_of_neg (by linarith)]; linarith
      exact lt_of_lt_of_le habs (Complex.abs_im_le_norm (A t))
  exact hlarge
private theorem critical_line_high_q5n8c {t : ℝ} (ht14 : (14 : ℝ) ≤ t) (ht : t ≤ 14.134) :
    riemannZeta (1 / 2 + t * I) ≠ 0 := by
  intro hz
  let A : ℝ → ℂ := fun x => (1 + ((( 2 : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * Complex.exp (-(((x * Real.log (2 : ℝ) : ℝ)) : ℂ) * I) + ((( 3 : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * Complex.exp (-(((x * Real.log (3 : ℝ) : ℝ)) : ℂ) * I) + ((( 4 : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * Complex.exp (-(((x * Real.log (4 : ℝ) : ℝ)) : ℂ) * I) + ((( 5 : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * Complex.exp (-(((x * Real.log (5 : ℝ) : ℝ)) : ℂ) * I) + ((( 6 : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * Complex.exp (-(((x * Real.log (6 : ℝ) : ℝ)) : ℂ) * I) + ((( 7 : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * Complex.exp (-(((x * Real.log (7 : ℝ) : ℝ)) : ℂ) * I) + ((( 8 : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * Complex.exp (-(((x * Real.log (8 : ℝ) : ℝ)) : ℂ) * I) + ((( 9 : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * Complex.exp (-(((x * Real.log (9 : ℝ) : ℝ)) : ℂ) * I) + ((( 10 : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * Complex.exp (-(((x * Real.log (10 : ℝ) : ℝ)) : ℂ) * I) * (10 / ((((1 / 2 : ℂ) + (x : ℂ) * I)) - 1) + 1 / 2 + (((1 / 2 : ℂ) + (x : ℂ) * I)) / 120 - (((1 / 2 : ℂ) + (x : ℂ) * I)) * ((((1 / 2 : ℂ) + (x : ℂ) * I)) + 1) * ((((1 / 2 : ℂ) + (x : ℂ) * I)) + 2) / 720000 + (((1 / 2 : ℂ) + (x : ℂ) * I)) * ((((1 / 2 : ℂ) + (x : ℂ) * I)) + 1) * ((((1 / 2 : ℂ) + (x : ℂ) * I)) + 2) * ((((1 / 2 : ℂ) + (x : ℂ) * I)) + 3) * ((((1 / 2 : ℂ) + (x : ℂ) * I)) + 4) / 3024000000 - (((1 / 2 : ℂ) + (x : ℂ) * I)) * ((((1 / 2 : ℂ) + (x : ℂ) * I)) + 1) * ((((1 / 2 : ℂ) + (x : ℂ) * I)) + 2) * ((((1 / 2 : ℂ) + (x : ℂ) * I)) + 3) * ((((1 / 2 : ℂ) + (x : ℂ) * I)) + 4) * ((((1 / 2 : ℂ) + (x : ℂ) * I)) + 5) * ((((1 / 2 : ℂ) + (x : ℂ) * I)) + 6) / 12096000000000))
  have hlarge : (1 / 40000 : ℝ) < ‖A t‖ := by
    have hlow := A_lower_high_q5n8c ht14 ht
    dsimp only at hlow
    simpa only [A] using hlow
  have herr := zeta_sub_A_bound_z4q8x ht14 (by linarith)
  have hz' : riemannZeta ((1 / 2 : ℂ) + (t : ℂ) * I) = 0 := by simpa using hz
  have herr' : ‖riemannZeta ((1 / 2 : ℂ) + (t : ℂ) * I) - A t‖ ≤ 1 / 40000 := by dsimp only [A]; exact herr
  rw [hz', zero_sub, norm_neg] at herr'
  linarith
/-- LEAF: Backlund, Acta Math. 41 1918, footnote on the last page, the Riemann hypothesis up to
height 200. HARD, CITED: every zero of zeta with `0 < Re < 1` and `0 < Im < 200` has real part
`1/2`. -/
theorem backlund_zeros_on_line_below_200 {ρ : ℂ} (hz : riemannZeta ρ = 0) (h0 : 0 < ρ.re)
    (h1 : ρ.re < 1) (him0 : 0 < ρ.im) (him : ρ.im < 200) :
    ρ.re = 1 / 2 := by
  sorry
/-- LEAF: Gram, Acta Math. 27 1903, the first zero on the critical line is at height
`14.134725`. MEDIUM, CITED, a one variable interval computation of the Hardy function: for
`0 < t < 14.134`, `ζ(1/2 + it) ≠ 0`. -/
theorem riemannZeta_critical_line_ne_zero_below_first_zero {t : ℝ} (ht0 : 0 < t)
    (ht : t < 14.134) :
    riemannZeta (1 / 2 + t * I) ≠ 0 := by
  intro hz
  let ρ : ℂ := (1 / 2 : ℂ) + (t : ℂ) * I
  have hρre : ρ.re = 1 / 2 := by simp [ρ]
  have hρim : ρ.im = t := by simp [ρ]
  have hzρ : riemannZeta ρ = 0 := by simpa [ρ] using hz
  by_cases h14 : t ≤ 14
  · by_cases h1 : t ≤ 1
    · exact LeanLab.HelfgottMajor.Feed1122ZetaLowBox.riemannZeta_ne_zero_lowbox ρ (by rw [hρre]; norm_num) (by rw [hρre]; norm_num) (by rw [hρim]; exact ht0) (by rw [hρim]; exact h1) hzρ
    · have ht1 : 1 < t := not_le.mp h1
      by_cases h4 : t ≤ 4
      · exact riemannZeta_ne_zero_one_four ρ (by rw [hρre]; norm_num) (by rw [hρre]; norm_num) (by rw [hρim]; exact ht1) (by rw [hρim]; exact h4) hzρ
      · have ht4 : 4 < t := not_le.mp h4
        have hgt := zeta_zero_free_four_fourteen ρ hzρ (by rw [hρre]; norm_num) (by rw [hρre]; norm_num) (by rw [hρim]; exact ht4)
        rw [hρim] at hgt
        linarith
  · have ht14 : 14 < t := not_le.mp h14
    exact critical_line_high_q5n8c (le_of_lt ht14) (le_of_lt ht) hz
/-- LEAF: Gram, Acta Math. 27 1903, the second zero on the critical line is at height
`21.022040`. MEDIUM, CITED, a one variable interval computation of the Hardy function: for
`14.135 < t ≤ 20`, `ζ(1/2 + it) ≠ 0`. -/
theorem riemannZeta_critical_line_ne_zero_first_gap {t : ℝ} (ht0 : 14.135 < t)
    (ht : t ≤ 20) :
    riemannZeta (1 / 2 + t * I) ≠ 0 := by
  intro hz
  obtain ⟨cells, aLow, dUp, hc0, hc34, hbounds, hmono, hlowpos, hudpos, hcell, hpb⟩ := data_z4q8x
  let A : ℝ → ℂ := fun x => (1 + ((( 2 : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * Complex.exp (-(((x * Real.log (2 : ℝ) : ℝ)) : ℂ) * I) + ((( 3 : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * Complex.exp (-(((x * Real.log (3 : ℝ) : ℝ)) : ℂ) * I) + ((( 4 : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * Complex.exp (-(((x * Real.log (4 : ℝ) : ℝ)) : ℂ) * I) + ((( 5 : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * Complex.exp (-(((x * Real.log (5 : ℝ) : ℝ)) : ℂ) * I) + ((( 6 : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * Complex.exp (-(((x * Real.log (6 : ℝ) : ℝ)) : ℂ) * I) + ((( 7 : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * Complex.exp (-(((x * Real.log (7 : ℝ) : ℝ)) : ℂ) * I) + ((( 8 : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * Complex.exp (-(((x * Real.log (8 : ℝ) : ℝ)) : ℂ) * I) + ((( 9 : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * Complex.exp (-(((x * Real.log (9 : ℝ) : ℝ)) : ℂ) * I) + ((( 10 : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * Complex.exp (-(((x * Real.log (10 : ℝ) : ℝ)) : ℂ) * I) * (10 / ((((1 / 2 : ℂ) + (x : ℂ) * I)) - 1) + 1 / 2 + (((1 / 2 : ℂ) + (x : ℂ) * I)) / 120 - (((1 / 2 : ℂ) + (x : ℂ) * I)) * ((((1 / 2 : ℂ) + (x : ℂ) * I)) + 1) * ((((1 / 2 : ℂ) + (x : ℂ) * I)) + 2) / 720000 + (((1 / 2 : ℂ) + (x : ℂ) * I)) * ((((1 / 2 : ℂ) + (x : ℂ) * I)) + 1) * ((((1 / 2 : ℂ) + (x : ℂ) * I)) + 2) * ((((1 / 2 : ℂ) + (x : ℂ) * I)) + 3) * ((((1 / 2 : ℂ) + (x : ℂ) * I)) + 4) / 3024000000 - (((1 / 2 : ℂ) + (x : ℂ) * I)) * ((((1 / 2 : ℂ) + (x : ℂ) * I)) + 1) * ((((1 / 2 : ℂ) + (x : ℂ) * I)) + 2) * ((((1 / 2 : ℂ) + (x : ℂ) * I)) + 3) * ((((1 / 2 : ℂ) + (x : ℂ) * I)) + 4) * ((((1 / 2 : ℂ) + (x : ℂ) * I)) + 5) * ((((1 / 2 : ℂ) + (x : ℂ) * I)) + 6) / 12096000000000))
  let A' : ℝ → ℂ := fun x => (((( 2 : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * (-(((Real.log (2 : ℝ) : ℝ) : ℂ) * I)) * Complex.exp (-(((x * Real.log (2 : ℝ) : ℝ)) : ℂ) * I) + ((( 3 : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * (-(((Real.log (3 : ℝ) : ℝ) : ℂ) * I)) * Complex.exp (-(((x * Real.log (3 : ℝ) : ℝ)) : ℂ) * I) + ((( 4 : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * (-(((Real.log (4 : ℝ) : ℝ) : ℂ) * I)) * Complex.exp (-(((x * Real.log (4 : ℝ) : ℝ)) : ℂ) * I) + ((( 5 : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * (-(((Real.log (5 : ℝ) : ℝ) : ℂ) * I)) * Complex.exp (-(((x * Real.log (5 : ℝ) : ℝ)) : ℂ) * I) + ((( 6 : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * (-(((Real.log (6 : ℝ) : ℝ) : ℂ) * I)) * Complex.exp (-(((x * Real.log (6 : ℝ) : ℝ)) : ℂ) * I) + ((( 7 : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * (-(((Real.log (7 : ℝ) : ℝ) : ℂ) * I)) * Complex.exp (-(((x * Real.log (7 : ℝ) : ℝ)) : ℂ) * I) + ((( 8 : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * (-(((Real.log (8 : ℝ) : ℝ) : ℂ) * I)) * Complex.exp (-(((x * Real.log (8 : ℝ) : ℝ)) : ℂ) * I) + ((( 9 : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * (-(((Real.log (9 : ℝ) : ℝ) : ℂ) * I)) * Complex.exp (-(((x * Real.log (9 : ℝ) : ℝ)) : ℂ) * I) + ((( 10 : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * Complex.exp (-(((x * Real.log (10 : ℝ) : ℝ)) : ℂ) * I) * (I * ((-10 / ((((1 / 2 : ℂ) + (x : ℂ) * I)) - 1) ^ 2 + 1 / 120 - (3 * (((1 / 2 : ℂ) + (x : ℂ) * I)) ^ 2 + 6 * (((1 / 2 : ℂ) + (x : ℂ) * I)) + 2) / 720000 + (5 * (((1 / 2 : ℂ) + (x : ℂ) * I)) ^ 4 + 40 * (((1 / 2 : ℂ) + (x : ℂ) * I)) ^ 3 + 105 * (((1 / 2 : ℂ) + (x : ℂ) * I)) ^ 2 + 100 * (((1 / 2 : ℂ) + (x : ℂ) * I)) + 24) / 3024000000 - (7 * (((1 / 2 : ℂ) + (x : ℂ) * I)) ^ 6 + 126 * (((1 / 2 : ℂ) + (x : ℂ) * I)) ^ 5 + 875 * (((1 / 2 : ℂ) + (x : ℂ) * I)) ^ 4 + 2940 * (((1 / 2 : ℂ) + (x : ℂ) * I)) ^ 3 + 4872 * (((1 / 2 : ℂ) + (x : ℂ) * I)) ^ 2 + 3528 * (((1 / 2 : ℂ) + (x : ℂ) * I)) + 720) / 12096000000000) - ((Real.log (10 : ℝ) : ℝ) : ℂ) * (10 / ((((1 / 2 : ℂ) + (x : ℂ) * I)) - 1) + 1 / 2 + (((1 / 2 : ℂ) + (x : ℂ) * I)) / 120 - (((1 / 2 : ℂ) + (x : ℂ) * I)) * ((((1 / 2 : ℂ) + (x : ℂ) * I)) + 1) * ((((1 / 2 : ℂ) + (x : ℂ) * I)) + 2) / 720000 + (((1 / 2 : ℂ) + (x : ℂ) * I)) * ((((1 / 2 : ℂ) + (x : ℂ) * I)) + 1) * ((((1 / 2 : ℂ) + (x : ℂ) * I)) + 2) * ((((1 / 2 : ℂ) + (x : ℂ) * I)) + 3) * ((((1 / 2 : ℂ) + (x : ℂ) * I)) + 4) / 3024000000 - (((1 / 2 : ℂ) + (x : ℂ) * I)) * ((((1 / 2 : ℂ) + (x : ℂ) * I)) + 1) * ((((1 / 2 : ℂ) + (x : ℂ) * I)) + 2) * ((((1 / 2 : ℂ) + (x : ℂ) * I)) + 3) * ((((1 / 2 : ℂ) + (x : ℂ) * I)) + 4) * ((((1 / 2 : ℂ) + (x : ℂ) * I)) + 5) * ((((1 / 2 : ℂ) + (x : ℂ) * I)) + 6) / 12096000000000))))
  have hcover : ∃ i0 : Fin 34, ((cells i0.castSucc : ℚ) : ℝ) ≤ t ∧ t ≤ ((cells i0.succ : ℚ) : ℝ) := by
    let f : ℕ → ℝ := fun k => if hk : k < 35 then ((cells ⟨k, hk⟩ : ℚ) : ℝ) else 20
    have hf0 : f 0 = 14.135 := by
      have h0f : (⟨0, by omega⟩ : Fin 35) = 0 := by apply Fin.ext; rfl
      dsimp only [f]
      rw [dif_pos (by omega : 0 < 35), h0f, hc0]
      norm_num [Rat.cast_ofScientific]
    have hf34 : f 34 = 20 := by
      have h34f : (⟨34, by omega⟩ : Fin 35) = 34 := by apply Fin.ext; rfl
      dsimp only [f]
      rw [dif_pos (by omega : 34 < 35), h34f, hc34]
      norm_num [Rat.cast_ofScientific]
    have hfmono : ∀ k < 34, f k ≤ f (k + 1) := by
      intro k hk
      have hm := hmono ⟨k, by omega⟩
      have h1 : ((cells ⟨k, by omega⟩ : ℚ) : ℝ) ≤ ((cells ⟨k + 1, by omega⟩ : ℚ) : ℝ) := by
        have hm' : cells (⟨k, by omega⟩ : Fin 34).castSucc ≤ cells (⟨k, by omega⟩ : Fin 34).succ := hm
        have e1 : (⟨k, by omega⟩ : Fin 34).castSucc = ⟨k, by omega⟩ := by apply Fin.ext; rfl
        have e2 : (⟨k, by omega⟩ : Fin 34).succ = ⟨k + 1, by omega⟩ := by apply Fin.ext; rfl
        rw [e1, e2] at hm'
        exact_mod_cast hm'
      simpa only [f, dif_pos (show k < 35 by omega), dif_pos (show k + 1 < 35 by omega)] using h1
    have h := cover_chain_succ_z4q8x 33 f hfmono t (by rw [hf0]; linarith) (by rw [hf34]; exact ht)
    obtain ⟨k, hk, h1, h2⟩ := h
    refine ⟨⟨k, hk⟩, ?_, ?_⟩
    · have hk' : k < 35 := by omega
      have hconv : f k = ((cells ⟨k, hk'⟩ : ℚ) : ℝ) := by simp [f, dif_pos hk']
      rw [hconv] at h1
      have e : (⟨k, hk⟩ : Fin 34).castSucc = ⟨k, hk'⟩ := by apply Fin.ext; rfl
      rwa [e]
    · have hk' : k + 1 < 35 := by omega
      have hconv : f (k + 1) = ((cells ⟨k + 1, hk'⟩ : ℚ) : ℝ) := by simp [f, dif_pos hk']
      rw [hconv] at h2
      have e : (⟨k, hk⟩ : Fin 34).succ = ⟨k + 1, hk'⟩ := by apply Fin.ext; rfl
      rwa [e]
  obtain ⟨i0, hle, hge⟩ := hcover
  set a : ℝ := ((cells i0.castSucc : ℚ) : ℝ) with hadef
  set b : ℝ := ((cells i0.succ : ℚ) : ℝ) with hbdef
  have ha_le_t : a ≤ t := by rw [hadef]; exact hle
  have ht_le_b : t ≤ b := by rw [hbdef]; exact hge
  have ha14 : (14 : ℝ) ≤ a := by
    rw [hadef]; exact_mod_cast (hbounds i0.castSucc).1
  have hb20 : b ≤ 20 := by
    rw [hbdef]; exact_mod_cast (hbounds i0.succ).2
  have haLow_nonneg : (0 : ℝ) ≤ (aLow i0 : ℝ) := by exact_mod_cast hlowpos i0
  have hdUp_nonneg : (0 : ℝ) ≤ (dUp i0 : ℝ) := by exact_mod_cast hudpos i0
  have hpoint := hpb i0
  rw [← hadef] at hpoint
  have hnormA : (aLow i0 : ℝ) ≤ ‖A a‖ := by
    have hsq : ‖A a‖ ^ 2 = (A a).re ^ 2 + (A a).im ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]; ring
    have h1 : (A a).re ^ 2 + (A a).im ^ 2 = (A a).re ^ 2 + (A a).im ^ 2 := rfl
    have h2 := hpoint.1
    have h3 : (aLow i0 : ℝ) ^ 2 ≤ ‖A a‖ ^ 2 := by rw [hsq]; exact h2
    exact (sq_le_sq₀ haLow_nonneg (norm_nonneg _)).mp h3
  have hnormAp : ‖A' a‖ ≤ (dUp i0 : ℝ) := by
    have hsq : ‖A' a‖ ^ 2 = (A' a).re ^ 2 + (A' a).im ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]; ring
    have h2 := hpoint.2
    have h3 : ‖A' a‖ ^ 2 ≤ (dUp i0 : ℝ) ^ 2 := by rw [hsq]; exact h2
    exact (sq_le_sq₀ (norm_nonneg _) hdUp_nonneg).mp h3
  have hcellR : (1 / 40000 : ℝ) < (aLow i0 : ℝ) - (dUp i0 : ℝ) * (b - a) - 15 * (b - a) ^ 2 := by
    have hcast := (Rat.cast_lt (K := ℝ)).mpr (hcell i0)
    push_cast at hcast
    rw [← hadef, ← hbdef] at hcast
    exact hcast
  have hta_nonneg : 0 ≤ t - a := by linarith
  have hdiff_le : t - a ≤ b - a := by linarith
  have hbase20 : t ≤ 20 := le_trans ht_le_b hb20
  have hderiv_bound : ‖A' a‖ + 15 * (t - a) ≤ (dUp i0 : ℝ) + 15 * (b - a) := by
    have := mul_le_mul_of_nonneg_left hdiff_le (by norm_num : (0:ℝ) ≤ 15)
    linarith
  have htay : ‖A t - A a‖ ≤ (‖A' a‖ + 15 * (t - a)) * (t - a) := by
    have h := Aexpr_taylor_z4q8x (u := a) (v := t) ha14 ha_le_t hbase20
    dsimp only [A, A'] at h ⊢
    exact h
  have hdist_le : ‖A t - A a‖ ≤ ((dUp i0 : ℝ) + 15 * (b - a)) * (b - a) := by
    have hmul : (‖A' a‖ + 15 * (t - a)) * (t - a) ≤ ((dUp i0 : ℝ) + 15 * (b - a)) * (b - a) :=
      mul_le_mul hderiv_bound hdiff_le hta_nonneg (by linarith)
    exact htay.trans hmul
  have hstep : ‖A t‖ ≥ (aLow i0 : ℝ) - ((dUp i0 : ℝ) + 15 * (b - a)) * (b - a) := by
    have htri : ‖A a‖ ≤ ‖A t‖ + ‖A t - A a‖ := by
      have he : A a = A t - (A t - A a) := by dsimp only [A]; ring
      rw [show ‖A a‖ = ‖A t - (A t - A a)‖ from congrArg norm he]
      exact norm_sub_le (A t) (A t - A a)
    linarith
  have hlarge : (1 / 40000 : ℝ) < ‖A t‖ := by
    have hcomb : (aLow i0 : ℝ) - ((dUp i0 : ℝ) + 15 * (b - a)) * (b - a) =
        (aLow i0 : ℝ) - (dUp i0 : ℝ) * (b - a) - 15 * (b - a) ^ 2 := by ring
    linarith
  have herr := zeta_sub_A_bound_z4q8x (by linarith : 14 ≤ t) ht
  have hz' : riemannZeta ((1 / 2 : ℂ) + (t : ℂ) * I) = 0 := by simpa using hz
  have herr' : ‖riemannZeta ((1 / 2 : ℂ) + (t : ℂ) * I) - A t‖ ≤ 1 / 40000 := by
    dsimp only [A]; exact herr
  rw [hz', zero_sub, norm_neg] at herr'
  linarith
/-- A point of the critical line is `1/2 + it` with `t` its imaginary part. Proved. -/
lemma eq_half_add_im_mul_I {ρ : ℂ} (hre : ρ.re = 1 / 2) : ρ = 1 / 2 + (ρ.im : ℂ) * I := by
  apply Complex.ext <;> simp [hre]
/-- Split of `riemannZeta_ne_zero_below_first_zero`, same statement, from Backlund's line
leaf and Gram's first line leaf. -/
theorem riemannZeta_ne_zero_below_first_zero_split {ρ : ℂ} (h0 : 0 < ρ.re) (h1 : ρ.re < 1)
    (him0 : 0 < ρ.im) (him : ρ.im < 14.134) :
    riemannZeta ρ ≠ 0 := by
  intro hz
  have hre := backlund_zeros_on_line_below_200 hz h0 h1 him0 (by linarith)
  have hne := riemannZeta_critical_line_ne_zero_below_first_zero him0 him
  rw [← eq_half_add_im_mul_I hre] at hne
  exact hne hz
/-- Split of `riemannZeta_ne_zero_first_gap`, same statement, from Backlund's line leaf and
Gram's second line leaf. -/
theorem riemannZeta_ne_zero_first_gap_split {ρ : ℂ} (h0 : 0 < ρ.re) (h1 : ρ.re < 1)
    (him0 : 14.135 < ρ.im) (him : ρ.im ≤ 20) :
    riemannZeta ρ ≠ 0 := by
  intro hz
  have hre := backlund_zeros_on_line_below_200 hz h0 h1 (by linarith) (by linarith)
  have hne := riemannZeta_critical_line_ne_zero_first_gap him0 him
  rw [← eq_half_add_im_mul_I hre] at hne
  exact hne hz
end LeanLab.HelfgottMajor.ZeroCount1623
#print axioms LeanLab.HelfgottMajor.ZeroCount1623.riemannZeta_ne_zero_below_first_zero_split
#print axioms LeanLab.HelfgottMajor.ZeroCount1623.riemannZeta_ne_zero_first_gap_split
#print axioms LeanLab.HelfgottMajor.ZeroCount1623.eq_half_add_im_mul_I
