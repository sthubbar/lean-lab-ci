import LeanLab.PNTPort.StrongPNT.StrongPNT

/-!
# Split of `card1_zeta_zero_free_below_fourteen` at height `4`, burst 20261122 S126

The leaf asks that `ζ` have no zero in the open strip with ordinate in `(1, 14]`, the classical
fact that the first zero is at `14.1347…`. Below height `4` no zero computation is needed: the
Euler Maclaurin formula with two Bernoulli terms,
`ζ(s) = (s+2)(s+3)/(12(s-1)) - s(s+1)(s+2)/720 - s(s+1)(s+2)(s+3)/24 ∫_1^∞ B₄({u}) u^(-s-4) du`,
valid in `Re s > 0`, Edwards, Riemann's Zeta Function, 1974, Chapter 6, separates `ζ` from `0`.

* PROVED `riemannZeta_eq_EM4`: that formula, from the lab `ZetaAltFormula` by three integrations
  by parts on `(1, ∞)`, each by the right derivative FTC on `[1, N]` and `N → ∞`, `ibp_gen`.
* PROVED `norm_weight_int_le`: the remainder integral is at most `1/(360(Re s + 3))`.
* PROVED `zeta_box_one_four_ineq`: the main term beats that bound on `(0,1) × (1,4]`.
* LEAF HARD `zeta_zero_free_four_fourteen`: no zero with ordinate in `(4, 14]`.
* PROVED assembly `card1_zeta_zero_free_below_fourteen_split`, exactly the leaf's statement.

AI wrote this Lean code. Binary Goldbach is open.
-/

namespace LeanLab.HelfgottMajor.Feed1122ZetaEM4
open Complex Set MeasureTheory Filter Topology
open scoped ComplexConjugate


/-- The fractional part has right derivative `1` everywhere. -/
lemma hasDerivWithinAt_fract (x : ℝ) : HasDerivWithinAt Int.fract 1 (Ioi x) x := by
  have hlt : x < ⌊x⌋ + 1 := Int.lt_floor_add_one x
  have hev : Int.fract =ᶠ[𝓝[>] x] fun y => y - ⌊x⌋ := by
    filter_upwards [Ico_mem_nhdsGT hlt] with y hy
    have : ⌊y⌋ = ⌊x⌋ := by
      rw [Int.floor_eq_iff]
      exact ⟨(Int.floor_le x).trans hy.1, hy.2⟩
    rw [Int.fract, this]
  have h1 : HasDerivWithinAt (fun y : ℝ => y - ⌊x⌋) 1 (Ioi x) x :=
    ((hasDerivAt_id x).sub_const _).hasDerivWithinAt
  exact h1.congr_of_eventuallyEq hev (by rw [Int.fract])

/-- `B₂({x})` is continuous, since `B₂(0) = B₂(1)`. -/
lemma continuous_B2fract : Continuous fun x : ℝ => (Int.fract x) ^ 2 - Int.fract x + 1 / 6 := by
  have := ContinuousOn.comp_fract'' (f := fun y : ℝ => y ^ 2 - y + 1 / 6)
    (by fun_prop) (by norm_num)
  exact this


/-- A bounded measurable real weight times `x^a`, `Re a < -1`, is integrable on `(1, ∞)`. -/
lemma integrableOn_weight_cpow {g : ℝ → ℝ} (hg : Measurable g) {C : ℝ} (hC : ∀ x, |g x| ≤ C)
    {a : ℂ} (ha : a.re < -1) :
    IntegrableOn (fun x : ℝ => ((g x : ℝ) : ℂ) * (x : ℂ) ^ a) (Ioi 1) := by
  have hint : IntegrableOn (fun x : ℝ => C * x ^ a.re) (Ioi 1) :=
    (integrableOn_Ioi_rpow_of_lt ha zero_lt_one).const_mul C
  refine hint.mono' ?_ ?_
  · exact ((Complex.measurable_ofReal.comp hg).mul
      (Complex.measurable_ofReal.pow_const _)).aestronglyMeasurable
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    rw [mem_Ioi] at hx
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
      Complex.norm_cpow_eq_rpow_re_of_pos (by linarith)]
    exact mul_le_mul_of_nonneg_right (hC x) (Real.rpow_nonneg (by linarith) _)

/-- `|1/2 - {x}| ≤ 1/2`. -/
lemma abs_half_sub_fract_le (x : ℝ) : |1 / 2 - Int.fract x| ≤ 1 / 2 := by
  have h0 := Int.fract_nonneg x
  have h1 := Int.fract_lt_one x
  rw [abs_le]; constructor <;> linarith

/-- `|B₂({x})| ≤ 1/6`. -/
lemma abs_B2_le (x : ℝ) : |(Int.fract x) ^ 2 - Int.fract x + 1 / 6| ≤ 1 / 6 := by
  have h0 := Int.fract_nonneg x
  have h1 := Int.fract_lt_one x
  rw [abs_le]; constructor <;> nlinarith


/-- generic integration by parts on `Ioi 1` against a continuous weight `P` with right
derivative `p`, constant `P0` at the integers. -/
lemma ibp_gen {P p : ℝ → ℝ} (hPc : Continuous P) (hPd : ∀ x, HasDerivWithinAt P (p x) (Ioi x) x)
    (hPm : Measurable P) (hpm : Measurable p) {C C' : ℝ} (hPb : ∀ x, |P x| ≤ C)
    (hpb : ∀ x, |p x| ≤ C') {P0 : ℝ} (hP0 : ∀ n : ℕ, P n = P0) {a : ℂ} (ha : a.re < -1) :
    (∫ x in Ioi (1 : ℝ), ((p x : ℝ) : ℂ) * (x : ℂ) ^ a) +
      a * ∫ x in Ioi (1 : ℝ), ((P x : ℝ) : ℂ) * (x : ℂ) ^ (a - 1) = -(P0 : ℂ) := by
  set f1 : ℝ → ℂ := fun x => ((p x : ℝ) : ℂ) * (x : ℂ) ^ a with hf1
  set f2 : ℝ → ℂ := fun x => ((P x : ℝ) : ℂ) * (x : ℂ) ^ (a - 1) with hf2
  set G : ℝ → ℂ := fun x => ((P x : ℝ) : ℂ) * (x : ℂ) ^ a with hG
  have i1 : IntegrableOn f1 (Ioi 1) := integrableOn_weight_cpow hpm hpb ha
  have i2 : IntegrableOn f2 (Ioi 1) := integrableOn_weight_cpow hPm hPb (by simp; linarith)
  have i12 : IntegrableOn (fun x => f1 x + a * f2 x) (Ioi 1) := i1.add (i2.const_mul _)
  have hr : a ≠ 0 := by
    intro h; rw [h] at ha; simp at ha; linarith
  have hderiv : ∀ x ∈ Ioi (1 : ℝ), HasDerivWithinAt G (f1 x + a * f2 x) (Ioi x) x := by
    intro x hx
    rw [mem_Ioi] at hx
    have hp : HasDerivAt (fun y : ℝ => (y : ℂ) ^ a) (a * x ^ (a - 1)) x :=
      hasDerivAt_ofReal_cpow_const (by linarith) hr
    have := (hPd x).ofReal_comp.mul hp.hasDerivWithinAt
    convert this using 1
    simp only [hf1, hf2]
    ring
  have hGcont : ∀ b : ℝ, ContinuousOn G (Icc 1 b) := by
    intro b
    refine ContinuousOn.mul (Complex.continuous_ofReal.comp hPc).continuousOn ?_
    intro x hx
    have hx0 : 0 < x := lt_of_lt_of_le zero_lt_one hx.1
    exact (hasDerivAt_ofReal_cpow_const hx0.ne' hr).continuousAt.continuousWithinAt
  have hfin : ∀ n : ℕ, 1 ≤ n → ∫ x in (1 : ℝ)..n, (f1 x + a * f2 x) = G n - G 1 := by
    intro n hn
    have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
    apply intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le hn' (hGcont n)
    · intro x hx
      exact hderiv x hx.1
    · exact (intervalIntegrable_iff_integrableOn_Ioc_of_le hn').mpr
        (i12.mono_set Ioc_subset_Ioi_self)
  have hGn : ∀ n : ℕ, G n = (P0 : ℂ) * (n : ℂ) ^ a := by
    intro n
    simp only [hG, hP0]
    rfl
  have hG1 : G 1 = (P0 : ℂ) := by
    have := hGn 1
    simpa using this
  have hlim1 : Tendsto (fun n : ℕ => ∫ x in (1 : ℝ)..n, (f1 x + a * f2 x)) atTop
      (𝓝 (∫ x in Ioi (1 : ℝ), (f1 x + a * f2 x))) :=
    intervalIntegral_tendsto_integral_Ioi 1 i12 tendsto_natCast_atTop_atTop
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
  have hlim2 : Tendsto (fun n : ℕ => ∫ x in (1 : ℝ)..n, (f1 x + a * f2 x)) atTop
      (𝓝 (-(P0 : ℂ))) := by
    have : Tendsto (fun n : ℕ => G n - G 1) atTop (𝓝 ((P0 : ℂ) * 0 - P0)) := by
      simp_rw [hGn, hG1]
      exact ((hpow.const_mul _).sub_const _)
    rw [show ((P0 : ℂ) * 0 - P0) = -(P0 : ℂ) by ring] at this
    refine this.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    exact (hfin n hn).symm
  have hval := tendsto_nhds_unique hlim1 hlim2
  rw [integral_add i1 (i2.const_mul _), integral_const_mul] at hval
  exact hval

/-- Integration by parts on `Ioi 1`, first step: `∫ (1/2 - {x}) x^(-s-1) + (s+1)/2 ∫ B₂({x}) x^(-s-2) = 1/12`. -/
lemma ibp_Ioi {s : ℂ} (hs : 0 < s.re) :
    (∫ x in Ioi (1 : ℝ), (((1 / 2 - Int.fract x : ℝ)) : ℂ) * (x : ℂ) ^ (-s - 1)) +
      (s + 1) / 2 * ∫ x in Ioi (1 : ℝ), (((Int.fract x) ^ 2 - Int.fract x + 1 / 6 : ℝ) : ℂ) *
        (x : ℂ) ^ (-s - 2) = 1 / 12 := by
  set B : ℝ → ℝ := fun x => (Int.fract x) ^ 2 - Int.fract x + 1 / 6 with hBdef
  set f1 : ℝ → ℂ := fun x => (((1 / 2 - Int.fract x : ℝ)) : ℂ) * (x : ℂ) ^ (-s - 1) with hf1
  set f2 : ℝ → ℂ := fun x => ((B x : ℝ) : ℂ) * (x : ℂ) ^ (-s - 2) with hf2
  set G : ℝ → ℂ := fun x => -((B x / 2 : ℝ) : ℂ) * (x : ℂ) ^ (-s - 1) with hG
  have hmf : Measurable (Int.fract : ℝ → ℝ) := measurable_fract
  have i1 : IntegrableOn f1 (Ioi 1) :=
    integrableOn_weight_cpow (measurable_const.sub hmf) abs_half_sub_fract_le
      (by simp; linarith)
  have i2 : IntegrableOn f2 (Ioi 1) :=
    integrableOn_weight_cpow (((hmf.pow_const 2).sub hmf).add_const _) abs_B2_le
      (by simp; linarith)
  have i12 : IntegrableOn (fun x => f1 x + (s + 1) / 2 * f2 x) (Ioi 1) :=
    i1.add (i2.const_mul _)
  have hr : (-s - 1) ≠ 0 := by
    intro h; have := congrArg Complex.re h; simp at this; linarith
  -- right derivative of G
  have hderiv : ∀ x ∈ Ioi (1 : ℝ),
      HasDerivWithinAt G (f1 x + (s + 1) / 2 * f2 x) (Ioi x) x := by
    intro x hx
    rw [mem_Ioi] at hx
    have hfr := hasDerivWithinAt_fract x
    have hB : HasDerivWithinAt (fun y => B y / 2) ((2 * Int.fract x * 1 - 1) / 2) (Ioi x) x := by
      have := ((hfr.pow 2).sub hfr).add_const (1 / 6 : ℝ)
      simpa [hBdef] using this.div_const 2
    have hBc := hB.ofReal_comp
    have hp : HasDerivAt (fun y : ℝ => (y : ℂ) ^ (-s - 1)) ((-s - 1) * x ^ (-s - 1 - 1)) x :=
      hasDerivAt_ofReal_cpow_const (by linarith) hr
    have := (hBc.neg).mul hp.hasDerivWithinAt
    convert this using 1
    simp only [hf1, hf2, hBdef, Pi.neg_apply]
    have e : (-s - 1 - 1) = -s - 2 := by ring
    rw [e]
    push_cast
    ring
  have hcont : Continuous B := continuous_B2fract
  have hGcont : ∀ b : ℝ, 1 ≤ b → ContinuousOn G (Icc 1 b) := by
    intro b _
    refine ContinuousOn.mul ?_ ?_
    · exact (Complex.continuous_ofReal.comp ((hcont.div_const 2))).neg.continuousOn
    · intro x hx
      have hx0 : 0 < x := lt_of_lt_of_le zero_lt_one hx.1
      exact (hasDerivAt_ofReal_cpow_const hx0.ne' hr).continuousAt.continuousWithinAt
  have hfin : ∀ n : ℕ, 1 ≤ n →
      ∫ x in (1 : ℝ)..n, (f1 x + (s + 1) / 2 * f2 x) = G n - G 1 := by
    intro n hn
    have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
    apply intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le hn' (hGcont n hn')
    · intro x hx
      exact hderiv x hx.1
    · exact (intervalIntegrable_iff_integrableOn_Ioc_of_le hn').mpr
        (i12.mono_set Ioc_subset_Ioi_self)
  have hGn : ∀ n : ℕ, G n = -(1 / 12) * (n : ℂ) ^ (-s - 1) := by
    intro n
    simp only [hG, hBdef, Int.fract_natCast]
    push_cast
    ring
  have hG1 : G 1 = -(1 / 12) := by
    have := hGn 1
    simpa using this
  have hlim1 : Tendsto (fun n : ℕ => ∫ x in (1 : ℝ)..n, (f1 x + (s + 1) / 2 * f2 x)) atTop
      (𝓝 (∫ x in Ioi (1 : ℝ), (f1 x + (s + 1) / 2 * f2 x))) :=
    intervalIntegral_tendsto_integral_Ioi 1 i12 tendsto_natCast_atTop_atTop
  have hpow : Tendsto (fun n : ℕ => (n : ℂ) ^ (-s - 1)) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have h2 : Tendsto (fun n : ℕ => (n : ℝ) ^ (-s.re - 1)) atTop (𝓝 0) := by
      have := (tendsto_rpow_neg_atTop (y := s.re + 1) (by linarith)).comp
        tendsto_natCast_atTop_atTop
      refine this.congr' ?_
      filter_upwards with n
      simp only [Function.comp_apply]
      congr 1
      ring
    refine h2.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    rw [show ((n : ℂ)) = ((n : ℝ) : ℂ) by push_cast; rfl,
      Complex.norm_cpow_eq_rpow_re_of_pos (by exact_mod_cast hn)]
    simp
  have hlim2 : Tendsto (fun n : ℕ => ∫ x in (1 : ℝ)..n, (f1 x + (s + 1) / 2 * f2 x)) atTop
      (𝓝 (1 / 12)) := by
    have : Tendsto (fun n : ℕ => G n - G 1) atTop (𝓝 (-(1 / 12) * 0 - -(1 / 12))) := by
      simp_rw [hGn, hG1]
      exact ((hpow.const_mul _).sub_const _)
    rw [show (-(1 / 12) * 0 - -(1 / 12) : ℂ) = 1 / 12 by ring] at this
    refine this.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    exact (hfin n hn).symm
  have hval := tendsto_nhds_unique hlim1 hlim2
  rw [integral_add i1 (i2.const_mul _), integral_const_mul] at hval
  exact hval

/-- Euler Maclaurin with one Bernoulli term, `ζ(s) = (s+2)(s+3)/(12(s-1)) - s(s+1)/2 ∫ B₂({u}) u^(-s-2)`, from the lab `ZetaAltFormula`. -/
theorem riemannZeta_eq_EM2 {s : ℂ} (hs : 0 < s.re) (h1 : s ≠ 1) :
    riemannZeta s = (s + 2) * (s + 3) / (12 * (s - 1)) - s * (s + 1) / 2 *
      ∫ u in Ioi (1 : ℝ), (((Int.fract u) ^ 2 - Int.fract u + 1 / 6 : ℝ) : ℂ) *
        (u : ℂ) ^ (-s - 2) := by
  have hI := ibp_Ioi hs
  rw [ZetaAltFormula hs h1, riemannZeta1]
  have hs0 : s ≠ 0 := by
    intro h; rw [h] at hs; simp at hs
  have hs1 : s - 1 ≠ 0 := sub_ne_zero.mpr h1
  have hre : (-s - 1).re < -1 := by simp; linarith
  have ipow : IntegrableOn (fun x : ℝ => (x : ℂ) ^ (-s - 1)) (Ioi 1) :=
    integrableOn_Ioi_cpow_of_lt hre one_pos
  have i1 : IntegrableOn (fun x : ℝ => (((1 / 2 - Int.fract x : ℝ)) : ℂ) * (x : ℂ) ^ (-s - 1))
      (Ioi 1) :=
    integrableOn_weight_cpow (measurable_const.sub measurable_fract) abs_half_sub_fract_le hre
  have hpow : ∫ x in Ioi (1 : ℝ), (x : ℂ) ^ (-s - 1) = 1 / s := by
    rw [integral_Ioi_cpow_of_lt hre one_pos]
    have : (-s - 1 + 1) = -s := by ring
    rw [this]
    simp
  have hsplit : ∫ u in Ioi (1 : ℝ), ((Int.fract u : ℝ) : ℂ) * (u : ℂ) ^ (-s - 1) =
      1 / 2 * (∫ x in Ioi (1 : ℝ), (x : ℂ) ^ (-s - 1)) -
        ∫ x in Ioi (1 : ℝ), (((1 / 2 - Int.fract x : ℝ)) : ℂ) * (x : ℂ) ^ (-s - 1) := by
    rw [← integral_const_mul, ← integral_sub (ipow.const_mul _) i1]
    congr 1
    ext x
    push_cast
    ring
  rw [hsplit, hpow]
  set J := ∫ u in Ioi (1 : ℝ), (((Int.fract u) ^ 2 - Int.fract u + 1 / 6 : ℝ) : ℂ) *
    (u : ℂ) ^ (-s - 2)
  set I1 := ∫ x in Ioi (1 : ℝ), (((1 / 2 - Int.fract x : ℝ)) : ℂ) * (x : ℂ) ^ (-s - 1)
  have hI1 : I1 = 1 / 12 - (s + 1) / 2 * J := by linear_combination hI
  rw [hI1]
  field_simp
  ring


/-- `|B₃({x})/3| ≤ 1`, a crude bound. -/
lemma abs_B3_le (x : ℝ) : |((Int.fract x) ^ 3 - 3 / 2 * (Int.fract x) ^ 2 + 1 / 2 * Int.fract x) / 3| ≤ 1 := by
  have h0 := Int.fract_nonneg x
  have h1 := Int.fract_lt_one x
  rw [abs_le]; constructor <;> nlinarith [mul_nonneg h0 h0, mul_nonneg (mul_nonneg h0 h0) h0]

/-- `|B₄({x})/12| ≤ 1/360`, since `B₄(y) = y²(1-y)² - 1/30`. -/
lemma abs_B4_le (x : ℝ) :
    |((Int.fract x) ^ 4 - 2 * (Int.fract x) ^ 3 + (Int.fract x) ^ 2 - 1 / 30) / 12| ≤ 1 / 360 := by
  have h0 := Int.fract_nonneg x
  have h1 := Int.fract_lt_one x
  have e : (Int.fract x) ^ 4 - 2 * (Int.fract x) ^ 3 + (Int.fract x) ^ 2 =
      (Int.fract x * (1 - Int.fract x)) ^ 2 := by ring
  have hy : 0 ≤ Int.fract x * (1 - Int.fract x) := mul_nonneg h0 (by linarith)
  have hy' : Int.fract x * (1 - Int.fract x) ≤ 1 / 4 := by nlinarith [sq_nonneg (Int.fract x - 1 / 2)]
  rw [abs_le]; constructor <;> nlinarith

/-- `|B₃({x})|/3 ≤ 1`. -/
lemma abs_B3d_le (x : ℝ) : |(Int.fract x) ^ 3 - 3 / 2 * (Int.fract x) ^ 2 + 1 / 2 * Int.fract x| / 3 ≤ 1 := by
  have := abs_B3_le x
  rw [abs_div, abs_of_pos (by norm_num : (0:ℝ) < 3)] at this
  exact this

/-- step three: `∫ B₂ x^(-s-2) = (s+2) ∫ (B₃/3) x^(-s-3)`. -/
lemma ibp3 {s : ℂ} (hs : 0 < s.re) :
    (∫ x in Ioi (1 : ℝ), (((Int.fract x) ^ 2 - Int.fract x + 1 / 6 : ℝ) : ℂ) * (x : ℂ) ^ (-s - 2)) =
      (s + 2) * ∫ x in Ioi (1 : ℝ), ((((Int.fract x) ^ 3 - 3 / 2 * (Int.fract x) ^ 2 +
        1 / 2 * Int.fract x) / 3 : ℝ) : ℂ) * (x : ℂ) ^ (-s - 3) := by
  have hmf : Measurable (Int.fract : ℝ → ℝ) := measurable_fract
  have hc : Continuous fun x : ℝ =>
      ((Int.fract x) ^ 3 - 3 / 2 * (Int.fract x) ^ 2 + 1 / 2 * Int.fract x) / 3 := by
    have := ContinuousOn.comp_fract'' (f := fun y : ℝ => (y ^ 3 - 3 / 2 * y ^ 2 + 1 / 2 * y) / 3)
      (by fun_prop) (by norm_num)
    exact this
  have hd : ∀ x : ℝ, HasDerivWithinAt (fun x : ℝ =>
      ((Int.fract x) ^ 3 - 3 / 2 * (Int.fract x) ^ 2 + 1 / 2 * Int.fract x) / 3)
      ((Int.fract x) ^ 2 - Int.fract x + 1 / 6) (Ioi x) x := by
    intro x
    have hf := hasDerivWithinAt_fract x
    have := ((((hf.pow 3).sub ((hf.pow 2).const_mul (3 / 2))).add (hf.const_mul (1 / 2)))).div_const 3
    convert this using 1
    simp
    ring
  have h := ibp_gen hc hd (by fun_prop) (((hmf.pow_const 2).sub hmf).add_const _)
    abs_B3_le abs_B2_le (P0 := 0) (by intro n; simp) (a := -s - 2) (by simp; linarith)
  have e : (-s - 2 - 1) = -s - 3 := by ring
  rw [e] at h
  push_cast at h ⊢
  linear_combination h

/-- step four: `∫ (B₃/3) x^(-s-3) = 1/360 + (s+3) ∫ (B₄/12) x^(-s-4)`. -/
lemma ibp4 {s : ℂ} (hs : 0 < s.re) :
    (∫ x in Ioi (1 : ℝ), ((((Int.fract x) ^ 3 - 3 / 2 * (Int.fract x) ^ 2 +
        1 / 2 * Int.fract x) / 3 : ℝ) : ℂ) * (x : ℂ) ^ (-s - 3)) =
      1 / 360 + (s + 3) * ∫ x in Ioi (1 : ℝ), ((((Int.fract x) ^ 4 - 2 * (Int.fract x) ^ 3 +
        (Int.fract x) ^ 2 - 1 / 30) / 12 : ℝ) : ℂ) * (x : ℂ) ^ (-s - 4) := by
  have hmf : Measurable (Int.fract : ℝ → ℝ) := measurable_fract
  have hc : Continuous fun x : ℝ =>
      ((Int.fract x) ^ 4 - 2 * (Int.fract x) ^ 3 + (Int.fract x) ^ 2 - 1 / 30) / 12 := by
    have := ContinuousOn.comp_fract''
      (f := fun y : ℝ => (y ^ 4 - 2 * y ^ 3 + y ^ 2 - 1 / 30) / 12) (by fun_prop) (by norm_num)
    exact this
  have hd : ∀ x : ℝ, HasDerivWithinAt (fun x : ℝ =>
      ((Int.fract x) ^ 4 - 2 * (Int.fract x) ^ 3 + (Int.fract x) ^ 2 - 1 / 30) / 12)
      (((Int.fract x) ^ 3 - 3 / 2 * (Int.fract x) ^ 2 + 1 / 2 * Int.fract x) / 3) (Ioi x) x := by
    intro x
    have hf := hasDerivWithinAt_fract x
    have := ((((hf.pow 4).sub ((hf.pow 3).const_mul 2)).add (hf.pow 2)).sub_const
      (1 / 30 : ℝ)).div_const 12
    convert this using 1
    simp
    ring
  have h := ibp_gen hc hd (by fun_prop) (by fun_prop) abs_B4_le abs_B3_le
    (P0 := -1 / 360) (by intro n; simp; norm_num) (a := -s - 3) (by simp; linarith)
  have e : (-s - 3 - 1) = -s - 4 := by ring
  rw [e] at h
  push_cast at h ⊢
  linear_combination h

/-- second order Euler Maclaurin: `ζ(s) = M₂(s) - s(s+1)(s+2)/720 - s(s+1)(s+2)(s+3)/2 · ∫ (B₄({u})/12) u^(-s-4)`. -/
theorem riemannZeta_eq_EM4 {s : ℂ} (hs : 0 < s.re) (h1 : s ≠ 1) :
    riemannZeta s = (s + 2) * (s + 3) / (12 * (s - 1)) - s * (s + 1) * (s + 2) / 720 -
      s * (s + 1) * (s + 2) * (s + 3) / 2 * ∫ x in Ioi (1 : ℝ),
        ((((Int.fract x) ^ 4 - 2 * (Int.fract x) ^ 3 + (Int.fract x) ^ 2 - 1 / 30) / 12 : ℝ) : ℂ) *
          (x : ℂ) ^ (-s - 4) := by
  rw [riemannZeta_eq_EM2 hs h1, ibp3 hs, ibp4 hs]
  ring

/-- a bounded real weight against `x^a` on `Ioi 1`: `‖∫‖ ≤ C / (-Re a - 1)`. -/
lemma norm_weight_int_le {g : ℝ → ℝ} (hg : Measurable g) {C : ℝ} (hC : ∀ x, |g x| ≤ C)
    {a : ℂ} (ha : a.re < -1) :
    ‖∫ x in Ioi (1 : ℝ), ((g x : ℝ) : ℂ) * (x : ℂ) ^ a‖ ≤ C / (-a.re - 1) := by
  have hint : IntegrableOn (fun x : ℝ => C * x ^ a.re) (Ioi 1) :=
    (integrableOn_Ioi_rpow_of_lt ha zero_lt_one).const_mul C
  refine (norm_integral_le_integral_norm _).trans ?_
  have hI := integral_Ioi_rpow_of_lt ha one_pos
  have hval : ∫ x in Ioi (1 : ℝ), C * x ^ a.re = C / (-a.re - 1) := by
    rw [integral_const_mul, hI, Real.one_rpow]
    have hp : a.re + 1 ≠ 0 := by linarith
    have hq : -a.re - 1 ≠ 0 := by linarith
    field_simp
    ring
  rw [← hval]
  refine integral_mono_ae ?_ hint ?_
  · exact (integrableOn_weight_cpow hg hC ha).norm
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    rw [mem_Ioi] at hx
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
      Complex.norm_cpow_eq_rpow_re_of_pos (by linarith)]
    exact mul_le_mul_of_nonneg_right (hC x) (Real.rpow_nonneg (by linarith) _)

/-- PROVED burst S126, was LEAF MEDIUM: the box inequality for the Euler Maclaurin formula
with two Bernoulli terms on `0 < Re s < 1`, `1 < Im s ≤ 4`. Crude bounds suffice: the remainder
is below `522/2160`, the cubic term below `93/720`, and the rational term at least `3/8`, since
`(t² + 4)(t² + 9) - (81/4)(1 + t²) = t⁴ - (29/4) t² + 63/4 > 0`. -/
lemma zeta_box_one_four_ineq (s : ℂ) (h0 : 0 < s.re) (h1 : s.re < 1) (ht0 : 1 < s.im)
    (ht1 : s.im ≤ 4) :
    ‖s‖ * ‖s + 1‖ * ‖s + 2‖ * ‖s + 3‖ / (720 * (s.re + 3)) <
      ‖(s + 2) * (s + 3) / (12 * (s - 1)) - s * (s + 1) * (s + 2) / 720‖ := by
  set σ := s.re with hσ
  set t := s.im with ht
  have hsq : ∀ z : ℂ, ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
    intro z; rw [Complex.sq_norm, Complex.normSq_apply]; ring
  have n0 : ‖s‖ ^ 2 ≤ 17 := by rw [hsq]; nlinarith
  have n1 : ‖s + 1‖ ^ 2 ≤ 20 := by rw [hsq]; simp only [add_re, one_re, add_im, one_im]; nlinarith
  have n2 : ‖s + 2‖ ^ 2 ≤ 25 := by rw [hsq]; simp only [add_re, add_im, re_ofNat, im_ofNat]; nlinarith
  have n3 : ‖s + 3‖ ^ 2 ≤ 32 := by rw [hsq]; simp only [add_re, add_im, re_ofNat, im_ofNat]; nlinarith
  have p0 : 0 ≤ ‖s‖ := norm_nonneg _
  have p1 : 0 ≤ ‖s + 1‖ := norm_nonneg _
  have p2 : 0 ≤ ‖s + 2‖ := norm_nonneg _
  have p3 : 0 ≤ ‖s + 3‖ := norm_nonneg _
  -- remainder side
  have hP : ‖s‖ * ‖s + 1‖ * ‖s + 2‖ * ‖s + 3‖ < 522 := by
    have hsq' : (‖s‖ * ‖s + 1‖ * ‖s + 2‖ * ‖s + 3‖) ^ 2 ≤ 17 * 20 * 25 * 32 := by
      have e : (‖s‖ * ‖s + 1‖ * ‖s + 2‖ * ‖s + 3‖) ^ 2 =
          ‖s‖ ^ 2 * ‖s + 1‖ ^ 2 * ‖s + 2‖ ^ 2 * ‖s + 3‖ ^ 2 := by ring
      rw [e]
      have q1 := mul_le_mul n0 n1 (by positivity) (by norm_num)
      have q2 := mul_le_mul q1 n2 (by positivity) (by norm_num)
      exact mul_le_mul q2 n3 (by positivity) (by norm_num)
    have : (‖s‖ * ‖s + 1‖ * ‖s + 2‖ * ‖s + 3‖) ^ 2 < 522 ^ 2 := by linarith
    exact lt_of_pow_lt_pow_left₀ 2 (by norm_num) this
  have hE : ‖s‖ * ‖s + 1‖ * ‖s + 2‖ * ‖s + 3‖ / (720 * (σ + 3)) < 522 / 2160 := by
    rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
    have : 0 ≤ ‖s‖ * ‖s + 1‖ * ‖s + 2‖ * ‖s + 3‖ := by positivity
    nlinarith
  -- cubic term
  have hB : ‖s * (s + 1) * (s + 2) / 720‖ < 93 / 720 := by
    rw [norm_div, norm_mul, norm_mul, Complex.norm_ofNat]
    have hsq' : (‖s‖ * ‖s + 1‖ * ‖s + 2‖) ^ 2 ≤ 17 * 20 * 25 := by
      have e : (‖s‖ * ‖s + 1‖ * ‖s + 2‖) ^ 2 = ‖s‖ ^ 2 * ‖s + 1‖ ^ 2 * ‖s + 2‖ ^ 2 := by ring
      rw [e]
      have q1 := mul_le_mul n0 n1 (by positivity) (by norm_num)
      exact mul_le_mul q1 n2 (by positivity) (by norm_num)
    have : (‖s‖ * ‖s + 1‖ * ‖s + 2‖) ^ 2 < 93 ^ 2 := by linarith
    have h93 := lt_of_pow_lt_pow_left₀ 2 (by norm_num) this
    rw [div_lt_div_iff_of_pos_right (by norm_num)]
    exact h93
  -- main rational term
  have hn1 : 0 < ‖s - 1‖ := by
    rw [norm_pos_iff]; intro h
    have := congrArg Complex.im h; simp at this; linarith
  have hA : 3 / 8 ≤ ‖(s + 2) * (s + 3) / (12 * (s - 1))‖ := by
    rw [norm_div, norm_mul, norm_mul, Complex.norm_ofNat, le_div_iff₀ (by positivity)]
    have key : (9 / 2 * ‖s - 1‖) ^ 2 ≤ (‖s + 2‖ * ‖s + 3‖) ^ 2 := by
      have e1 : (‖s + 2‖ * ‖s + 3‖) ^ 2 = ‖s + 2‖ ^ 2 * ‖s + 3‖ ^ 2 := by ring
      rw [e1, mul_pow, hsq (s - 1), hsq (s + 2), hsq (s + 3)]
      simp only [add_re, add_im, sub_re, sub_im, re_ofNat, im_ofNat, one_re, one_im]
      nlinarith [sq_nonneg (t ^ 2 - 29 / 8), mul_pos h0 h0, sq_nonneg t, mul_pos h0 (by positivity : (0:ℝ) < t ^ 2)]
    have h2 : 9 / 2 * ‖s - 1‖ ≤ ‖s + 2‖ * ‖s + 3‖ :=
      le_of_pow_le_pow_left₀ two_ne_zero (by positivity) key
    linarith
  have htri := norm_sub_norm_le ((s + 2) * (s + 3) / (12 * (s - 1))) (s * (s + 1) * (s + 2) / 720)
  linarith

/-- `ζ` has no zero with `0 < Re ρ < 1` and `1 < Im ρ ≤ 4`, from the second order formula, the remainder bound `‖∫‖ ≤ 1/(360(Re ρ + 3))` and the box inequality. -/
theorem riemannZeta_ne_zero_one_four (ρ : ℂ) (h0 : 0 < ρ.re) (h1 : ρ.re < 1) (ht0 : 1 < ρ.im)
    (ht1 : ρ.im ≤ 4) : riemannZeta ρ ≠ 0 := by
  intro hz
  have hρ1 : ρ ≠ 1 := by
    intro h; rw [h] at h1; simp at h1
  have hEM := riemannZeta_eq_EM4 h0 hρ1
  set I := ∫ x in Ioi (1 : ℝ),
    ((((Int.fract x) ^ 4 - 2 * (Int.fract x) ^ 3 + (Int.fract x) ^ 2 - 1 / 30) / 12 : ℝ) : ℂ) *
      (x : ℂ) ^ (-ρ - 4) with hI
  have hmain : (ρ + 2) * (ρ + 3) / (12 * (ρ - 1)) - ρ * (ρ + 1) * (ρ + 2) / 720 =
      ρ * (ρ + 1) * (ρ + 2) * (ρ + 3) / 2 * I := by
    rw [hz] at hEM; linear_combination -hEM
  have hIle : ‖I‖ ≤ 1 / 360 / (-(-ρ - 4).re - 1) :=
    norm_weight_int_le (by fun_prop) abs_B4_le (by simp; linarith)
  have hre : (-(-ρ - 4).re - 1) = ρ.re + 3 := by simp; ring
  rw [hre] at hIle
  have hlt := zeta_box_one_four_ineq ρ h0 h1 ht0 ht1
  rw [hmain, norm_mul, norm_div, norm_mul, norm_mul, norm_mul, Complex.norm_ofNat] at hlt
  have hpos : 0 ≤ ‖ρ‖ * ‖ρ + 1‖ * ‖ρ + 2‖ * ‖ρ + 3‖ / 2 := by positivity
  have := mul_le_mul_of_nonneg_left hIle hpos
  have hσ : 0 < ρ.re + 3 := by linarith
  have e : ‖ρ‖ * ‖ρ + 1‖ * ‖ρ + 2‖ * ‖ρ + 3‖ / 2 * (1 / 360 / (ρ.re + 3)) =
      ‖ρ‖ * ‖ρ + 1‖ * ‖ρ + 2‖ * ‖ρ + 3‖ / (720 * (ρ.re + 3)) := by
    field_simp
    ring
  linarith

private lemma integrableOn_weight_cpow_N {N : ℕ} (hN : 1 ≤ N) {g : ℝ → ℝ} (hg : Measurable g) {C : ℝ}
    (hC : ∀ x, |g x| ≤ C) {a : ℂ} (ha : a.re < -1) :
    IntegrableOn (fun x : ℝ => ((g x : ℝ) : ℂ) * (x : ℂ) ^ a) (Ioi (N : ℝ)) :=
  (integrableOn_weight_cpow hg hC ha).mono_set (Ioi_subset_Ioi (by exact_mod_cast hN))

/-- Integration by parts on `(N, ∞)` against a continuous weight `P` with right derivative `p`
and constant value `P0` at the integers, the step of Edwards 1974 Section 6.2 that raises the
order of the Euler Maclaurin formula; `Feed1122ZetaEM4.ibp_gen` with lower limit `N`. -/
private lemma ibp_genN {N : ℕ} (hN : 1 ≤ N) {P p : ℝ → ℝ} (hPc : Continuous P)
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
private theorem riemannZeta_eq_EM4N {N : ℕ} (hN : 1 ≤ N) {s : ℂ} (hs : 0 < s.re) (h1 : s ≠ 1) :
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
private lemma norm_weight_int_le_N {N : ℕ} (hN : 1 ≤ N) {g : ℝ → ℝ} (hg : Measurable g) {C : ℝ}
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
private theorem riemannZeta_ne_zero_of_EM4N_main_gt {N : ℕ} (hN : 1 ≤ N) (ρ : ℂ) (h0 : 0 < ρ.re)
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
private lemma cpow_neg_line {x : ℝ} (hx : 0 < x) (t : ℝ) :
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

private lemma zeta_box_four_six_poly (x t : ℝ) (h0 : 0 < x) (h1 : x < 1) (ht0 : 4 < t) (ht1 : t ≤ 6) :
    (x ^ 2 + t ^ 2) * ((x + 1) ^ 2 + t ^ 2) * ((x + 3) ^ 2 + t ^ 2) * ((x - 1) ^ 2 + t ^ 2) <
      (x + 3) ^ 2 * ((61 * x + 180 - x ^ 3 + 3 * x * t ^ 2) ^ 2 +
        (61 * t - 3 * x ^ 2 * t + t ^ 3) ^ 2) := by
  have e : (x + 3) ^ 2 * ((61 * x + 180 - x ^ 3 + 3 * x * t ^ 2) ^ 2 +
        (61 * t - 3 * x ^ 2 * t + t ^ 3) ^ 2) -
      (x ^ 2 + t ^ 2) * ((x + 1) ^ 2 + t ^ 2) * ((x + 3) ^ 2 + t ^ 2) * ((x - 1) ^ 2 + t ^ 2) =
      -(t ^ 2) ^ 4 - (3 * x ^ 2 + 2) * (t ^ 2) ^ 3 +
        (-3 * x ^ 4 + 120 * x ^ 2 + 720 * x + 1079) * (t ^ 2) ^ 2 +
        (-x ^ 6 + 2 * x ^ 4 + 1080 * x ^ 3 + 10199 * x ^ 2 + 32040 * x + 33480) * t ^ 2 +
        (-120 * x ^ 6 - 1080 * x ^ 5 + 480 * x ^ 4 + 41040 * x ^ 3 + 197640 * x ^ 2 +
          392040 * x + 291600) := by
    ring
  have hu0 : 16 < t ^ 2 := by nlinarith
  have hu1 : t ^ 2 ≤ 36 := by nlinarith
  rw [← sub_pos, e]
  generalize t ^ 2 = u at hu0 hu1 ⊢
  have hx0 := h0.le
  have hx2 : x ^ 2 < 1 := pow_lt_one₀ hx0 h1 (by norm_num)
  have hx4 : x ^ 4 < 1 := pow_lt_one₀ hx0 h1 (by norm_num)
  have hx5 : x ^ 5 < 1 := pow_lt_one₀ hx0 h1 (by norm_num)
  have hx6 : x ^ 6 < 1 := pow_lt_one₀ hx0 h1 (by norm_num)
  have hx2p : 0 ≤ x ^ 2 := by positivity
  have hx3p : 0 ≤ x ^ 3 := by positivity
  have hx4p : 0 ≤ x ^ 4 := by positivity
  have hupos : 0 < u := by linarith
  have hu2 : 0 < u ^ 2 := by positivity
  have hu3 : 0 < u ^ 3 := by positivity
  have k3 : 0 ≤ 3 - 3 * x ^ 2 := by linarith
  have k2 : 0 ≤ 3 - 3 * x ^ 4 + 120 * x ^ 2 + 720 * x := by linarith
  have k1 : 0 ≤ 1 - x ^ 6 + 2 * x ^ 4 + 1080 * x ^ 3 + 10199 * x ^ 2 + 32040 * x := by linarith
  have c3 : -(3 * x ^ 2 + 2) * u ^ 3 ≥ -5 * u ^ 3 := by nlinarith [mul_nonneg k3 hu3.le]
  have c2 : (-3 * x ^ 4 + 120 * x ^ 2 + 720 * x + 1079) * u ^ 2 ≥ 1076 * u ^ 2 := by
    nlinarith [mul_nonneg k2 hu2.le]
  have c1 : (-x ^ 6 + 2 * x ^ 4 + 1080 * x ^ 3 + 10199 * x ^ 2 + 32040 * x + 33480) * u ≥
      33479 * u := by
    nlinarith [mul_nonneg k1 hupos.le]
  have c0 : -120 * x ^ 6 - 1080 * x ^ 5 + 480 * x ^ 4 + 41040 * x ^ 3 + 197640 * x ^ 2 +
      392040 * x + 291600 ≥ 290400 := by linarith
  have k36 : 0 ≤ 36 - u := by linarith
  have g4 : u ^ 4 ≤ 36 * u ^ 3 := by nlinarith [mul_nonneg k36 hu3.le]
  have g3 : u ^ 3 ≤ 36 * u ^ 2 := by nlinarith [mul_nonneg k36 hu2.le]
  have g2 : u ^ 2 ≤ 36 * u := by nlinarith [mul_nonneg k36 hupos.le]
  have hg : 0 < -u ^ 4 - 5 * u ^ 3 + 1076 * u ^ 2 + 33479 * u + 290400 := by linarith
  linarith

/-- The box inequality for the Euler Maclaurin formula with two Bernoulli terms on
`0 < Re s < 1`, `4 < Im s ≤ 6`, the two main terms combined as
`(s+2)(61s + 180 - s³)/(720(s-1))`. -/
private lemma zeta_box_four_six_ineq (s : ℂ) (h0 : 0 < s.re) (h1 : s.re < 1) (ht0 : 4 < s.im)
    (ht1 : s.im ≤ 6) :
    ‖s‖ * ‖s + 1‖ * ‖s + 2‖ * ‖s + 3‖ / (720 * (s.re + 3)) <
      ‖(s + 2) * (s + 3) / (12 * (s - 1)) - s * (s + 1) * (s + 2) / 720‖ := by
  have hs1 : s - 1 ≠ 0 := by
    intro h; have := congrArg Complex.im h; simp at this; linarith
  have heq : (s + 2) * (s + 3) / (12 * (s - 1)) - s * (s + 1) * (s + 2) / 720 =
      (s + 2) * (61 * s + 180 - s ^ 3) / (720 * (s - 1)) := by
    field_simp
    ring
  rw [heq, norm_div, norm_mul, norm_mul, Complex.norm_ofNat]
  have hn1 : 0 < ‖s - 1‖ := norm_pos_iff.mpr hs1
  have hn2 : 0 < ‖s + 2‖ := by
    rw [norm_pos_iff]; intro h; have := congrArg Complex.re h; simp at this; linarith
  have hσ : 0 < s.re + 3 := by linarith
  have hsq : ∀ z : ℂ, ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
    intro z; rw [Complex.sq_norm, Complex.normSq_apply]; ring
  have key : ‖s‖ * ‖s + 1‖ * ‖s + 3‖ * ‖s - 1‖ < (s.re + 3) * ‖61 * s + 180 - s ^ 3‖ := by
    apply lt_of_pow_lt_pow_left₀ 2 (by positivity)
    rw [mul_pow, mul_pow, mul_pow, mul_pow, hsq s, hsq (s + 1), hsq (s + 3), hsq (s - 1),
      hsq (61 * s + 180 - s ^ 3)]
    have hre : (61 * s + 180 - s ^ 3).re = 61 * s.re + 180 - s.re ^ 3 + 3 * s.re * s.im ^ 2 := by
      simp [pow_succ, mul_re, mul_im]; ring
    have him : (61 * s + 180 - s ^ 3).im = 61 * s.im - 3 * s.re ^ 2 * s.im + s.im ^ 3 := by
      simp [pow_succ, mul_re, mul_im]; ring
    rw [hre, him]
    simp only [add_re, add_im, sub_re, sub_im, one_re, one_im, re_ofNat, im_ofNat, add_zero,
      sub_zero]
    exact zeta_box_four_six_poly s.re s.im h0 h1 ht0 ht1
  rw [div_lt_div_iff₀ (by positivity) (by positivity)]
  have hp : 0 < ‖s + 2‖ * 720 := by positivity
  have := mul_lt_mul_of_pos_left key hp
  nlinarith [this]

/-- `ζ` has no zero with `0 < Re ρ < 1` and `4 < Im ρ ≤ 6`: the second order Euler Maclaurin
formula `riemannZeta_eq_EM4`, the remainder bound `norm_weight_int_le` and the box inequality
`zeta_box_four_six_ineq`; the same assembly as `riemannZeta_ne_zero_one_four`. -/
private theorem riemannZeta_ne_zero_four_six (ρ : ℂ) (h0 : 0 < ρ.re) (h1 : ρ.re < 1) (ht0 : 4 < ρ.im)
    (ht1 : ρ.im ≤ 6) : riemannZeta ρ ≠ 0 := by
  intro hz
  have hρ1 : ρ ≠ 1 := by
    intro h; rw [h] at h1; simp at h1
  have hEM := riemannZeta_eq_EM4 h0 hρ1
  set I := ∫ x in Set.Ioi (1 : ℝ),
    ((((Int.fract x) ^ 4 - 2 * (Int.fract x) ^ 3 + (Int.fract x) ^ 2 - 1 / 30) / 12 : ℝ) : ℂ) *
      (x : ℂ) ^ (-ρ - 4) with hI
  have hmain : (ρ + 2) * (ρ + 3) / (12 * (ρ - 1)) - ρ * (ρ + 1) * (ρ + 2) / 720 =
      ρ * (ρ + 1) * (ρ + 2) * (ρ + 3) / 2 * I := by
    rw [hz] at hEM; linear_combination -hEM
  have hIle : ‖I‖ ≤ 1 / 360 / (-(-ρ - 4).re - 1) :=
    norm_weight_int_le (by fun_prop) abs_B4_le (by simp; linarith)
  have hre : (-(-ρ - 4).re - 1) = ρ.re + 3 := by simp; ring
  rw [hre] at hIle
  have hlt := zeta_box_four_six_ineq ρ h0 h1 ht0 ht1
  rw [hmain, norm_mul, norm_div, norm_mul, norm_mul, norm_mul, Complex.norm_ofNat] at hlt
  have hpos : 0 ≤ ‖ρ‖ * ‖ρ + 1‖ * ‖ρ + 2‖ * ‖ρ + 3‖ / 2 := by positivity
  have := mul_le_mul_of_nonneg_left hIle hpos
  have hσ : 0 < ρ.re + 3 := by linarith
  have e : ‖ρ‖ * ‖ρ + 1‖ * ‖ρ + 2‖ * ‖ρ + 3‖ / 2 * (1 / 360 / (ρ.re + 3)) =
      ‖ρ‖ * ‖ρ + 1‖ * ‖ρ + 2‖ * ‖ρ + 3‖ / (720 * (ρ.re + 3)) := by
    field_simp
    ring
  linarith

private lemma abs_B5_le (x : ℝ) : |((Int.fract x) ^ 5 - 5 / 2 * (Int.fract x) ^ 4 +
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
private lemma abs_B6_le (x : ℝ) : |((Int.fract x) ^ 6 - 3 * (Int.fract x) ^ 5 +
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

/-- step five: `∫ (B₄/12) x^(-s-4) = (s+4) ∫ (B₅/60) x^(-s-5)`. -/
private lemma ibp5 {s : ℂ} (hs : 0 < s.re) :
    (∫ x in Ioi (1 : ℝ), ((((Int.fract x) ^ 4 - 2 * (Int.fract x) ^ 3 +
        (Int.fract x) ^ 2 - 1 / 30) / 12 : ℝ) : ℂ) * (x : ℂ) ^ (-s - 4)) =
      (s + 4) * ∫ x in Ioi (1 : ℝ), ((((Int.fract x) ^ 5 - 5 / 2 * (Int.fract x) ^ 4 +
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
  have h := ibp_gen hc hd (by fun_prop) (by fun_prop) abs_B5_le abs_B4_le
    (P0 := 0) (by intro n; simp) (a := -s - 4) (by simp; linarith)
  have e : (-s - 4 - 1) = -s - 5 := by ring
  rw [e] at h
  push_cast at h ⊢
  linear_combination h

/-- step six: `∫ (B₅/60) x^(-s-5) = -1/15120 + (s+5) ∫ (B₆/360) x^(-s-6)`. -/
private lemma ibp6 {s : ℂ} (hs : 0 < s.re) :
    (∫ x in Ioi (1 : ℝ), ((((Int.fract x) ^ 5 - 5 / 2 * (Int.fract x) ^ 4 +
        5 / 3 * (Int.fract x) ^ 3 - 1 / 6 * Int.fract x) / 60 : ℝ) : ℂ) * (x : ℂ) ^ (-s - 5)) =
      -1 / 15120 + (s + 5) * ∫ x in Ioi (1 : ℝ), ((((Int.fract x) ^ 6 -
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
  have h := ibp_gen hc hd (by fun_prop) (by fun_prop) abs_B6_le abs_B5_le
    (P0 := 1 / 15120) (by intro n; simp; norm_num) (a := -s - 5) (by simp; linarith)
  have e : (-s - 5 - 1) = -s - 6 := by ring
  rw [e] at h
  push_cast at h ⊢
  linear_combination h

/-- third order Euler Maclaurin, Edwards 1974 Chapter 6:
`ζ(s) = M₂(s) - s(s+1)(s+2)/720 + s⋯(s+4)/30240 - s⋯(s+5)/2 · ∫ (B₆({u})/360) u^(-s-6)`. -/
private theorem riemannZeta_eq_EM6 {s : ℂ} (hs : 0 < s.re) (h1 : s ≠ 1) :
    riemannZeta s = (s + 2) * (s + 3) / (12 * (s - 1)) - s * (s + 1) * (s + 2) / 720 +
      s * (s + 1) * (s + 2) * (s + 3) * (s + 4) / 30240 -
      s * (s + 1) * (s + 2) * (s + 3) * (s + 4) * (s + 5) / 2 * ∫ x in Ioi (1 : ℝ),
        ((((Int.fract x) ^ 6 - 3 * (Int.fract x) ^ 5 + 5 / 2 * (Int.fract x) ^ 4 -
          1 / 2 * (Int.fract x) ^ 2 + 1 / 42) / 360 : ℝ) : ℂ) * (x : ℂ) ^ (-s - 6) := by
  rw [riemannZeta_eq_EM4 hs h1, ibp5 hs, ibp6 hs]
  ring

/-- The polynomial `Σ c_k(x) u^k` of `zeta_box_six_seven_half_poly` is positive on
`0 < x < 1`, `36 < u ≤ 57`. -/
private lemma zeta_box_six_seven_half_upoly (x u : ℝ) (h0 : 0 < x) (h1 : x < 1) (hu0 : 36 < u)
    (hu1 : u ≤ 57) :
    0 < -u ^ 6 + (-5 * x ^ 2 - 14 * x - 27) * u ^ 5 +
      (-10 * x ^ 4 - 56 * x ^ 3 - 68 * x ^ 2 + 644 * x + 1905) * u ^ 4 +
      (-10 * x ^ 6 - 84 * x ^ 5 - 126 * x ^ 4 + 560 * x ^ 3 + 3703 * x ^ 2 + 44590 * x +
        148787) * u ^ 3 +
      (-5 * x ^ 8 - 56 * x ^ 7 - 240 * x ^ 6 - 2240 * x ^ 5 - 41125 * x ^ 4 - 306544 * x ^ 3 -
        628082 * x ^ 2 + 1851192 * x + 6591756) * u ^ 2 +
      (-x ^ 10 - 14 * x ^ 9 - 239 * x ^ 8 - 3584 * x ^ 7 - 44939 * x ^ 6 - 496538 * x ^ 5 -
        3429925 * x ^ 4 - 10524276 * x ^ 3 + 4434972 * x ^ 2 + 100339260 * x + 165204900) *
        u +
      (-84 * x ^ 10 - 1428 * x ^ 9 - 2016 * x ^ 8 + 96516 * x ^ 7 + 612864 * x ^ 6 +
        264852 * x ^ 5 + 50736 * x ^ 4 + 89906460 * x ^ 3 + 602626500 * x ^ 2 +
        1535436000 * x + 1428840000) := by
  have hx0 := h0.le
  have hx1 := h1.le
  have p2 : x ^ 2 ≤ 1 := pow_le_one₀ hx0 hx1
  have p3 : x ^ 3 ≤ 1 := pow_le_one₀ hx0 hx1
  have p4 : x ^ 4 ≤ 1 := pow_le_one₀ hx0 hx1
  have p5 : x ^ 5 ≤ 1 := pow_le_one₀ hx0 hx1
  have p6 : x ^ 6 ≤ 1 := pow_le_one₀ hx0 hx1
  have p7 : x ^ 7 ≤ 1 := pow_le_one₀ hx0 hx1
  have p8 : x ^ 8 ≤ 1 := pow_le_one₀ hx0 hx1
  have p9 : x ^ 9 ≤ 1 := pow_le_one₀ hx0 hx1
  have p10 : x ^ 10 ≤ 1 := pow_le_one₀ hx0 hx1
  have q2 : 0 ≤ x ^ 2 := pow_nonneg hx0 2
  have q3 : 0 ≤ x ^ 3 := pow_nonneg hx0 3
  have q4 : 0 ≤ x ^ 4 := pow_nonneg hx0 4
  have q5 : 0 ≤ x ^ 5 := pow_nonneg hx0 5
  have q6 : 0 ≤ x ^ 6 := pow_nonneg hx0 6
  have q7 : 0 ≤ x ^ 7 := pow_nonneg hx0 7
  have q8 : 0 ≤ x ^ 8 := pow_nonneg hx0 8
  have q9 : 0 ≤ x ^ 9 := pow_nonneg hx0 9
  have q10 : 0 ≤ x ^ 10 := pow_nonneg hx0 10
  have hu : 0 < u := by linarith
  have u2 : 0 < u ^ 2 := by positivity
  have u3 : 0 < u ^ 3 := by positivity
  have u4 : 0 < u ^ 4 := by positivity
  have u5 : 0 < u ^ 5 := by positivity
  have k5 : 0 ≤ (-5 * x ^ 2 - 14 * x - 27) - (-46) := by linarith
  have k4 : 0 ≤ (-10 * x ^ 4 - 56 * x ^ 3 - 68 * x ^ 2 + 644 * x + 1905) - 1771 := by linarith
  have k3 : 0 ≤ (-10 * x ^ 6 - 84 * x ^ 5 - 126 * x ^ 4 + 560 * x ^ 3 + 3703 * x ^ 2 +
      44590 * x + 148787) - 148567 := by linarith
  have k2 : 0 ≤ (-5 * x ^ 8 - 56 * x ^ 7 - 240 * x ^ 6 - 2240 * x ^ 5 - 41125 * x ^ 4 -
      306544 * x ^ 3 - 628082 * x ^ 2 + 1851192 * x + 6591756) - 5613464 := by linarith
  have k1 : 0 ≤ (-x ^ 10 - 14 * x ^ 9 - 239 * x ^ 8 - 3584 * x ^ 7 - 44939 * x ^ 6 -
      496538 * x ^ 5 - 3429925 * x ^ 4 - 10524276 * x ^ 3 + 4434972 * x ^ 2 + 100339260 * x +
      165204900) - 150705384 := by linarith
  have k0 : 0 ≤ (-84 * x ^ 10 - 1428 * x ^ 9 - 2016 * x ^ 8 + 96516 * x ^ 7 + 612864 * x ^ 6 +
      264852 * x ^ 5 + 50736 * x ^ 4 + 89906460 * x ^ 3 + 602626500 * x ^ 2 +
      1535436000 * x + 1428840000) - 1428836472 := by linarith
  have m5 := mul_nonneg k5 u5.le
  have m4 := mul_nonneg k4 u4.le
  have m3 := mul_nonneg k3 u3.le
  have m2 := mul_nonneg k2 u2.le
  have m1 := mul_nonneg k1 hu.le
  have k57 : 0 ≤ 57 - u := by linarith
  have g6 : u ^ 6 ≤ 57 * u ^ 5 := by linarith [mul_nonneg k57 u5.le]
  have g5 : u ^ 5 ≤ 57 * u ^ 4 := by linarith [mul_nonneg k57 u4.le]
  have g4 : u ^ 4 ≤ 57 * u ^ 3 := by linarith [mul_nonneg k57 u3.le]
  have g3 : u ^ 3 ≤ 57 * u ^ 2 := by linarith [mul_nonneg k57 u2.le]
  have hg : 0 < -u ^ 6 - 46 * u ^ 5 + 1771 * u ^ 4 + 148567 * u ^ 3 + 5613464 * u ^ 2 +
      150705384 * u + 1428836472 := by linarith
  linarith [m5, m4, m3, m2, m1, k0, hg]

/-- The polynomial form of the box inequality on `0 < x < 1`, `6 < t ≤ 15/2`:
`|s|²|s+1|²|s+3|²|s+4|²|s+5|²|s-1|² < (x+5)²|Q(s)|²`. With `u = t²` the difference is
`Σ c_k(x) u^k`, and bounding each `c_k` below on `[0,1]` leaves
`-u⁶ - 46u⁵ + 1771u⁴ + 148567u³ + 5613464u² + 150705384u + 1428836472 > 0` for `u ≤ 57`. -/
private lemma zeta_box_six_seven_half_poly (x t : ℝ) (h0 : 0 < x) (h1 : x < 1) (ht0 : 6 < t)
    (ht1 : t ≤ 15 / 2) :
    (x ^ 2 + t ^ 2) * ((x + 1) ^ 2 + t ^ 2) * ((x + 3) ^ 2 + t ^ 2) * ((x + 4) ^ 2 + t ^ 2) *
        ((x + 5) ^ 2 + t ^ 2) * ((x - 1) ^ 2 + t ^ 2) <
      (x + 5) ^ 2 * ((5 * t ^ 4 * x + 7 * t ^ 4 - 10 * t ^ 2 * x ^ 3 - 42 * t ^ 2 * x ^ 2 +
          93 * t ^ 2 * x + 7 * t ^ 2 + x ^ 5 + 7 * x ^ 4 - 31 * x ^ 3 - 7 * x ^ 2 + 2550 * x +
          7560) ^ 2 +
        (t ^ 5 - 10 * t ^ 3 * x ^ 2 - 28 * t ^ 3 * x + 31 * t ^ 3 + 5 * t * x ^ 4 +
          28 * t * x ^ 3 - 93 * t * x ^ 2 - 14 * t * x + 2550 * t) ^ 2) := by
  have e : (x + 5) ^ 2 * ((5 * t ^ 4 * x + 7 * t ^ 4 - 10 * t ^ 2 * x ^ 3 - 42 * t ^ 2 * x ^ 2 +
          93 * t ^ 2 * x + 7 * t ^ 2 + x ^ 5 + 7 * x ^ 4 - 31 * x ^ 3 - 7 * x ^ 2 + 2550 * x +
          7560) ^ 2 +
        (t ^ 5 - 10 * t ^ 3 * x ^ 2 - 28 * t ^ 3 * x + 31 * t ^ 3 + 5 * t * x ^ 4 +
          28 * t * x ^ 3 - 93 * t * x ^ 2 - 14 * t * x + 2550 * t) ^ 2) -
      (x ^ 2 + t ^ 2) * ((x + 1) ^ 2 + t ^ 2) * ((x + 3) ^ 2 + t ^ 2) * ((x + 4) ^ 2 + t ^ 2) *
        ((x + 5) ^ 2 + t ^ 2) * ((x - 1) ^ 2 + t ^ 2) =
      -(t ^ 2) ^ 6 + (-5 * x ^ 2 - 14 * x - 27) * (t ^ 2) ^ 5 +
      (-10 * x ^ 4 - 56 * x ^ 3 - 68 * x ^ 2 + 644 * x + 1905) * (t ^ 2) ^ 4 +
      (-10 * x ^ 6 - 84 * x ^ 5 - 126 * x ^ 4 + 560 * x ^ 3 + 3703 * x ^ 2 + 44590 * x +
        148787) * (t ^ 2) ^ 3 +
      (-5 * x ^ 8 - 56 * x ^ 7 - 240 * x ^ 6 - 2240 * x ^ 5 - 41125 * x ^ 4 - 306544 * x ^ 3 -
        628082 * x ^ 2 + 1851192 * x + 6591756) * (t ^ 2) ^ 2 +
      (-x ^ 10 - 14 * x ^ 9 - 239 * x ^ 8 - 3584 * x ^ 7 - 44939 * x ^ 6 - 496538 * x ^ 5 -
        3429925 * x ^ 4 - 10524276 * x ^ 3 + 4434972 * x ^ 2 + 100339260 * x + 165204900) *
        t ^ 2 +
      (-84 * x ^ 10 - 1428 * x ^ 9 - 2016 * x ^ 8 + 96516 * x ^ 7 + 612864 * x ^ 6 +
        264852 * x ^ 5 + 50736 * x ^ 4 + 89906460 * x ^ 3 + 602626500 * x ^ 2 +
        1535436000 * x + 1428840000) := by
    ring
  have hu0 : 36 < t ^ 2 := by nlinarith
  have hu1 : t ^ 2 ≤ 57 := by nlinarith
  rw [← sub_pos, e]
  exact zeta_box_six_seven_half_upoly x (t ^ 2) h0 h1 hu0 hu1

/-- The box inequality for the formula with three Bernoulli terms on `0 < Re s < 1`,
`6 < Im s ≤ 15/2`, the main terms combined as `(s+2) Q(s)/(30240(s-1))`. -/
private lemma zeta_box_six_seven_half_ineq (s : ℂ) (h0 : 0 < s.re) (h1 : s.re < 1) (ht0 : 6 < s.im)
    (ht1 : s.im ≤ 15 / 2) :
    ‖s‖ * ‖s + 1‖ * ‖s + 2‖ * ‖s + 3‖ * ‖s + 4‖ * ‖s + 5‖ / (30240 * (s.re + 5)) <
      ‖(s + 2) * (s + 3) / (12 * (s - 1)) - s * (s + 1) * (s + 2) / 720 +
        s * (s + 1) * (s + 2) * (s + 3) * (s + 4) / 30240‖ := by
  have hs1 : s - 1 ≠ 0 := by
    intro h; have := congrArg Complex.im h; simp at this; linarith
  have heq : (s + 2) * (s + 3) / (12 * (s - 1)) - s * (s + 1) * (s + 2) / 720 +
      s * (s + 1) * (s + 2) * (s + 3) * (s + 4) / 30240 =
      (s + 2) * (2520 * (s + 3) - 42 * (s ^ 3 - s) + (s ^ 3 - s) * (s + 3) * (s + 4)) /
        (30240 * (s - 1)) := by
    field_simp
    ring
  rw [heq, norm_div, norm_mul, norm_mul, Complex.norm_ofNat]
  have hn1 : 0 < ‖s - 1‖ := norm_pos_iff.mpr hs1
  have hn2 : 0 < ‖s + 2‖ := by
    rw [norm_pos_iff]; intro h; have := congrArg Complex.re h; simp at this; linarith
  have hσ : 0 < s.re + 5 := by linarith
  have hsq : ∀ z : ℂ, ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
    intro z; rw [Complex.sq_norm, Complex.normSq_apply]; ring
  have key : ‖s‖ * ‖s + 1‖ * ‖s + 3‖ * ‖s + 4‖ * ‖s + 5‖ * ‖s - 1‖ <
      (s.re + 5) * ‖2520 * (s + 3) - 42 * (s ^ 3 - s) + (s ^ 3 - s) * (s + 3) * (s + 4)‖ := by
    apply lt_of_pow_lt_pow_left₀ 2 (by positivity)
    rw [mul_pow, mul_pow, mul_pow, mul_pow, mul_pow, mul_pow, hsq s, hsq (s + 1), hsq (s + 3),
      hsq (s + 4), hsq (s + 5), hsq (s - 1),
      hsq (2520 * (s + 3) - 42 * (s ^ 3 - s) + (s ^ 3 - s) * (s + 3) * (s + 4))]
    have hre : (2520 * (s + 3) - 42 * (s ^ 3 - s) + (s ^ 3 - s) * (s + 3) * (s + 4)).re =
        5 * s.im ^ 4 * s.re + 7 * s.im ^ 4 - 10 * s.im ^ 2 * s.re ^ 3 -
          42 * s.im ^ 2 * s.re ^ 2 + 93 * s.im ^ 2 * s.re + 7 * s.im ^ 2 + s.re ^ 5 +
          7 * s.re ^ 4 - 31 * s.re ^ 3 - 7 * s.re ^ 2 + 2550 * s.re + 7560 := by
      simp [pow_succ, mul_re, mul_im]; ring
    have him : (2520 * (s + 3) - 42 * (s ^ 3 - s) + (s ^ 3 - s) * (s + 3) * (s + 4)).im =
        s.im ^ 5 - 10 * s.im ^ 3 * s.re ^ 2 - 28 * s.im ^ 3 * s.re + 31 * s.im ^ 3 +
          5 * s.im * s.re ^ 4 + 28 * s.im * s.re ^ 3 - 93 * s.im * s.re ^ 2 -
          14 * s.im * s.re + 2550 * s.im := by
      simp [pow_succ, mul_re, mul_im]; ring
    rw [hre, him]
    simp only [add_re, add_im, sub_re, sub_im, one_re, one_im, re_ofNat, im_ofNat, add_zero,
      sub_zero]
    exact zeta_box_six_seven_half_poly s.re s.im h0 h1 ht0 ht1
  rw [div_lt_div_iff₀ (by positivity) (by positivity)]
  have hp : 0 < ‖s + 2‖ * 30240 := by positivity
  have := mul_lt_mul_of_pos_left key hp
  nlinarith [this]

/-- `ζ` has no zero with `0 < Re ρ < 1` and `6 < Im ρ ≤ 15/2`: the formula
`riemannZeta_eq_EM6`, the remainder bound `norm_weight_int_le` with `|B₆/360| ≤ 1/15120`, and
`zeta_box_six_seven_half_ineq`. -/
private theorem riemannZeta_ne_zero_six_seven_half (ρ : ℂ) (h0 : 0 < ρ.re) (h1 : ρ.re < 1)
    (ht0 : 6 < ρ.im) (ht1 : ρ.im ≤ 15 / 2) : riemannZeta ρ ≠ 0 := by
  intro hz
  have hρ1 : ρ ≠ 1 := by
    intro h; rw [h] at h1; simp at h1
  have hEM := riemannZeta_eq_EM6 h0 hρ1
  set I := ∫ x in Set.Ioi (1 : ℝ),
    ((((Int.fract x) ^ 6 - 3 * (Int.fract x) ^ 5 + 5 / 2 * (Int.fract x) ^ 4 -
      1 / 2 * (Int.fract x) ^ 2 + 1 / 42) / 360 : ℝ) : ℂ) * (x : ℂ) ^ (-ρ - 6) with hI
  have hmain : (ρ + 2) * (ρ + 3) / (12 * (ρ - 1)) - ρ * (ρ + 1) * (ρ + 2) / 720 +
      ρ * (ρ + 1) * (ρ + 2) * (ρ + 3) * (ρ + 4) / 30240 =
      ρ * (ρ + 1) * (ρ + 2) * (ρ + 3) * (ρ + 4) * (ρ + 5) / 2 * I := by
    rw [hz] at hEM; linear_combination -hEM
  have hIle : ‖I‖ ≤ 1 / 15120 / (-(-ρ - 6).re - 1) :=
    norm_weight_int_le (by fun_prop) abs_B6_le (by simp; linarith)
  have hre : (-(-ρ - 6).re - 1) = ρ.re + 5 := by simp; ring
  rw [hre] at hIle
  have hlt := zeta_box_six_seven_half_ineq ρ h0 h1 ht0 ht1
  rw [hmain, norm_mul, norm_div, norm_mul, norm_mul, norm_mul, norm_mul, norm_mul,
    Complex.norm_ofNat] at hlt
  have hpos : 0 ≤ ‖ρ‖ * ‖ρ + 1‖ * ‖ρ + 2‖ * ‖ρ + 3‖ * ‖ρ + 4‖ * ‖ρ + 5‖ / 2 := by positivity
  have := mul_le_mul_of_nonneg_left hIle hpos
  have hσ : 0 < ρ.re + 5 := by linarith
  have e : ‖ρ‖ * ‖ρ + 1‖ * ‖ρ + 2‖ * ‖ρ + 3‖ * ‖ρ + 4‖ * ‖ρ + 5‖ / 2 *
      (1 / 15120 / (ρ.re + 5)) =
      ‖ρ‖ * ‖ρ + 1‖ * ‖ρ + 2‖ * ‖ρ + 3‖ * ‖ρ + 4‖ * ‖ρ + 5‖ / (30240 * (ρ.re + 5)) := by
    field_simp
    ring
  linarith


private lemma cpow_neg_polar {x : ℝ} (hx : 0 < x) (s : ℂ) :
    (x : ℂ) ^ (-s) = ((x ^ (-s.re) : ℝ) : ℂ) *
      ((Real.cos (s.im * Real.log x) : ℝ) - (Real.sin (s.im * Real.log x) : ℝ) * I) := by
  have hx0 : (x : ℂ) ≠ 0 := by exact_mod_cast hx.ne'
  rw [Complex.cpow_def_of_ne_zero hx0, ← Complex.ofReal_log hx.le, Real.rpow_def_of_pos hx]
  have e : (Real.log x : ℂ) * -s =
      ((Real.log x * -s.re : ℝ) : ℂ) + ((-(s.im * Real.log x) : ℝ) : ℂ) * I := by
    conv_lhs => rw [← Complex.re_add_im s]
    push_cast
    ring
  rw [e, Complex.exp_add, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
    Real.cos_neg, Real.sin_neg, ← Complex.ofReal_exp]
  push_cast
  ring

/-- Edwards 1974 Section 6.4 at `N = 3` on the box `1/2 ≤ Re s < 1`, `15/2 < Im s ≤ 10`: the
main term `1 + 2^{-s} + 3^{-s} c(s)` beats the remainder bound
`|s||s+1||s+2||s+3| 3^{-Re s - 3} / (720 (Re s + 3))`. -/
private theorem zeta_box_EM4_three_gt_seven_half_ten {s : ℂ} (h0 : 1 / 2 ≤ s.re) (h1 : s.re < 1)
    (ht0 : 15 / 2 < s.im) (ht : s.im ≤ 10) :
    ‖s‖ * ‖s + 1‖ * ‖s + 2‖ * ‖s + 3‖ * ((3 : ℕ) : ℝ) ^ (-s.re - 3) / (720 * (s.re + 3)) <
      ‖(1 : ℂ) + (2 : ℂ) ^ (-s) + (3 : ℂ) ^ (-s) *
          (1 / 2 + 3 / (s - 1) + s / 36 - s * (s + 1) * (s + 2) / 19440)‖ := by
  have hsq : ∀ z : ℂ, ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
    intro z; rw [Complex.sq_norm, Complex.normSq_apply]; ring
  have hup : ∀ (z : ℂ) (B : ℝ), 0 ≤ B → z.re ^ 2 + z.im ^ 2 ≤ B ^ 2 → ‖z‖ ≤ B := by
    intro z B hB h
    by_contra hc
    rw [not_le] at hc
    nlinarith [norm_nonneg z, hsq z]
  have ht2 : s.im ^ 2 ≤ 100 := by nlinarith
  have hr2 : s.re ^ 2 ≤ 1 := by nlinarith
  -- the norms of the linear factors
  have b0 : ‖s‖ ≤ 1005 / 100 := hup _ _ (by norm_num) (by nlinarith)
  have b1 : ‖s + 1‖ ≤ 102 / 10 := hup _ _ (by norm_num) (by
    simp only [add_re, add_im, one_re, one_im]; nlinarith)
  have b2 : ‖s + 2‖ ≤ 1045 / 100 := hup _ _ (by norm_num) (by
    simp only [add_re, add_im, re_ofNat, im_ofNat]; nlinarith)
  have b3 : ‖s + 3‖ ≤ 1078 / 100 := hup _ _ (by norm_num) (by
    simp only [add_re, add_im, re_ofNat, im_ofNat]; nlinarith)
  have hm : (15 / 2 : ℝ) ≤ ‖s - 1‖ := by
    have h := Complex.abs_im_le_norm (s - 1)
    simp only [sub_im, one_im, sub_zero] at h
    have := le_abs_self s.im
    linarith
  -- the power 3^(-Re s)
  have h5 : (5 / 3 : ℝ) ≤ Real.sqrt 3 := by
    have := Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)
    nlinarith [Real.sqrt_nonneg 3]
  have ha3pos : 0 < (3 : ℝ) ^ (-(1 / 2 : ℝ)) := Real.rpow_pos_of_pos (by norm_num) _
  have ha3mul : (3 : ℝ) ^ (-(1 / 2 : ℝ)) * Real.sqrt 3 = 1 := by
    rw [Real.rpow_neg (by norm_num), ← Real.sqrt_eq_rpow]
    exact inv_mul_cancel₀ (by positivity)
  have ha3 : (3 : ℝ) ^ (-(1 / 2 : ℝ)) ≤ 3 / 5 := by
    nlinarith [mul_nonneg ha3pos.le (sub_nonneg.mpr h5)]
  have hw3pos : 0 < (3 : ℝ) ^ (-s.re) := Real.rpow_pos_of_pos (by norm_num) _
  have hw3 : (3 : ℝ) ^ (-s.re) ≤ 3 / 5 :=
    le_trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)) ha3
  have h27 : (3 : ℝ) ^ (3 : ℝ) = 27 := by
    rw [show (3 : ℝ) ^ (3 : ℝ) = (3 : ℝ) ^ ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    norm_num
  have hpw : ((3 : ℕ) : ℝ) ^ (-s.re - 3) = (3 : ℝ) ^ (-s.re) / 27 := by
    rw [Nat.cast_ofNat, Real.rpow_sub (by norm_num), h27]
  have hn3 : ‖(3 : ℂ) ^ (-s)‖ = (3 : ℝ) ^ (-s.re) := by
    have := Complex.norm_cpow_eq_rpow_re_of_pos (show (0 : ℝ) < 3 by norm_num) (-s)
    rw [Complex.ofReal_ofNat, Complex.neg_re] at this
    exact this
  -- the cosine of Im s · log 2 is nonnegative on the box
  have hl1 : (0.6931 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hl2 : Real.log 2 < (0.6932 : ℝ) := by linarith [Real.log_two_lt_d9]
  have hθlo : 15 / 2 * (0.6931 : ℝ) ≤ s.im * Real.log 2 :=
    mul_le_mul ht0.le hl1.le (by norm_num) (by linarith)
  have hθhi : s.im * Real.log 2 ≤ 10 * (0.6932 : ℝ) :=
    mul_le_mul ht hl2.le (by linarith) (by norm_num)
  have hcos : 0 ≤ Real.cos (s.im * Real.log 2) := by
    rw [← Real.cos_sub_two_pi]
    apply Real.cos_nonneg_of_mem_Icc
    have hπ1 := Real.pi_gt_three
    have hπ2 := Real.pi_lt_d2
    constructor <;> linarith
  have hw2 : 0 ≤ (2 : ℝ) ^ (-s.re) := Real.rpow_nonneg (by norm_num) _
  have h2re : 0 ≤ ((2 : ℂ) ^ (-s)).re := by
    have p2 := cpow_neg_polar (x := 2) (by norm_num) s
    rw [Complex.ofReal_ofNat] at p2
    rw [p2, Complex.re_ofReal_mul]
    have e1 : (((Real.cos (s.im * Real.log 2) : ℝ) : ℂ) -
        ((Real.sin (s.im * Real.log 2) : ℝ) : ℂ) * I).re = Real.cos (s.im * Real.log 2) := by
      simp only [Complex.sub_re, Complex.ofReal_re, Complex.mul_I_re, Complex.ofReal_im,
        neg_zero, sub_zero]
    rw [e1]
    exact mul_nonneg hw2 hcos
  -- the bracket
  set c : ℂ := 1 / 2 + 3 / (s - 1) + s / 36 - s * (s + 1) * (s + 2) / 19440 with hc
  have hcn : ‖c‖ ≤ 1 / 2 + 3 / ‖s - 1‖ + ‖s‖ / 36 + ‖s‖ * ‖s + 1‖ * ‖s + 2‖ / 19440 := by
    have a1 : ‖c‖ ≤ ‖(1 / 2 : ℂ) + 3 / (s - 1) + s / 36‖ + ‖s * (s + 1) * (s + 2) / 19440‖ :=
      norm_sub_le _ _
    have a2 : ‖(1 / 2 : ℂ) + 3 / (s - 1) + s / 36‖ ≤ ‖(1 / 2 : ℂ) + 3 / (s - 1)‖ + ‖s / 36‖ :=
      norm_add_le _ _
    have a3 : ‖(1 / 2 : ℂ) + 3 / (s - 1)‖ ≤ ‖(1 / 2 : ℂ)‖ + ‖3 / (s - 1)‖ := norm_add_le _ _
    have e1 : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by rw [norm_div, norm_one, Complex.norm_ofNat]
    have e2 : ‖3 / (s - 1)‖ = 3 / ‖s - 1‖ := by rw [norm_div, Complex.norm_ofNat]
    have e3 : ‖s / 36‖ = ‖s‖ / 36 := by rw [norm_div, Complex.norm_ofNat]
    have e4 : ‖s * (s + 1) * (s + 2) / 19440‖ = ‖s‖ * ‖s + 1‖ * ‖s + 2‖ / 19440 := by
      rw [norm_div, norm_mul, norm_mul, Complex.norm_ofNat]
    linarith
  have n0 := norm_nonneg s
  have n1 := norm_nonneg (s + 1)
  have n2 := norm_nonneg (s + 2)
  have n3 := norm_nonneg (s + 3)
  have p2 : ‖s‖ * ‖s + 1‖ ≤ 1005 / 100 * (102 / 10) := mul_le_mul b0 b1 n1 (by norm_num)
  have p3 : ‖s‖ * ‖s + 1‖ * ‖s + 2‖ ≤ 1005 / 100 * (102 / 10) * (1045 / 100) :=
    mul_le_mul p2 b2 n2 (by norm_num)
  have p4 : ‖s‖ * ‖s + 1‖ * ‖s + 2‖ * ‖s + 3‖ ≤
      1005 / 100 * (102 / 10) * (1045 / 100) * (1078 / 100) :=
    mul_le_mul p3 b3 n3 (by norm_num)
  have hdiv : 3 / ‖s - 1‖ ≤ 2 / 5 := by
    rw [div_le_iff₀ (by linarith)]
    linarith
  have hK : ‖c‖ ≤ 5 / 4 := by linarith
  -- the remainder side
  have hL : ‖s‖ * ‖s + 1‖ * ‖s + 2‖ * ‖s + 3‖ * ((3 : ℕ) : ℝ) ^ (-s.re - 3) /
      (720 * (s.re + 3)) ≤ 11 / 100 := by
    rw [hpw, div_le_iff₀ (by linarith)]
    have := mul_le_mul p4 (show (3 : ℝ) ^ (-s.re) / 27 ≤ 1 / 45 by linarith)
      (by positivity) (by norm_num)
    linarith
  -- the main side through the real part
  have hthird : -(3 / 5 * (5 / 4)) ≤ ((3 : ℂ) ^ (-s) * c).re := by
    have hn : ‖(3 : ℂ) ^ (-s) * c‖ ≤ 3 / 5 * (5 / 4) := by
      rw [norm_mul, hn3]
      exact mul_le_mul hw3 hK (norm_nonneg _) (by norm_num)
    have := Complex.abs_re_le_norm ((3 : ℂ) ^ (-s) * c)
    have := neg_abs_le ((3 : ℂ) ^ (-s) * c).re
    linarith
  have hMre : ((1 : ℂ) + (2 : ℂ) ^ (-s) + (3 : ℂ) ^ (-s) * c).re =
      1 + ((2 : ℂ) ^ (-s)).re + ((3 : ℂ) ^ (-s) * c).re := by
    rw [Complex.add_re, Complex.add_re, Complex.one_re]
  have hge := le_trans (le_abs_self _)
    (Complex.abs_re_le_norm ((1 : ℂ) + (2 : ℂ) ^ (-s) + (3 : ℂ) ^ (-s) * c))
  rw [hMre] at hge
  linarith

/-- The inequality of `zeta_box_EM4_three_gt_seven_half_ten` in the form the criterion
`ZetaLineEMN1129.riemannZeta_ne_zero_of_EM4N_main_gt` takes at `N = 3`. The powers `3^{1-s}`,
`3^{-s-1}`, `3^{-s-3}` are `3 · 3^{-s}`, `3^{-s}/3`, `3^{-s}/27`. -/
private theorem zeta_box_EM4_three_main_gt_seven_half_ten {s : ℂ} (h0 : 1 / 2 ≤ s.re) (h1 : s.re < 1)
    (ht0 : 15 / 2 < s.im) (ht : s.im ≤ 10) :
    ‖s‖ * ‖s + 1‖ * ‖s + 2‖ * ‖s + 3‖ * ((3 : ℕ) : ℝ) ^ (-s.re - 3) / (720 * (s.re + 3)) <
      ‖(∑ n ∈ Finset.range (3 + 1), 1 / (n : ℂ) ^ s) +
        ((3 : ℕ) : ℂ) ^ (1 - s) / (s - 1) - ((3 : ℕ) : ℂ) ^ (-s) / 2 +
        s * ((3 : ℕ) : ℂ) ^ (-s - 1) / 12 -
        s * (s + 1) * (s + 2) / 720 * ((3 : ℕ) : ℂ) ^ (-s - 3)‖ := by
  have hs0 : s ≠ 0 := by
    intro h; rw [h] at h0; norm_num at h0
  have h3 : (3 : ℂ) ≠ 0 := by norm_num
  have e0 : ((3 : ℕ) : ℂ) = 3 := by norm_num
  have e1 : (3 : ℂ) ^ (1 - s) = 3 * (3 : ℂ) ^ (-s) := by
    rw [show (1 - s) = 1 + -s by ring, Complex.cpow_add _ _ h3, Complex.cpow_one]
  have e2 : (3 : ℂ) ^ (-s - 1) = (3 : ℂ) ^ (-s) / 3 := by
    rw [Complex.cpow_sub _ _ h3, Complex.cpow_one]
  have e3 : (3 : ℂ) ^ (-s - 3) = (3 : ℂ) ^ (-s) / 27 := by
    rw [Complex.cpow_sub _ _ h3, Complex.cpow_ofNat]
    norm_num
  have hsum : (∑ n ∈ Finset.range (3 + 1), 1 / (n : ℂ) ^ s) =
      1 + (2 : ℂ) ^ (-s) + (3 : ℂ) ^ (-s) := by
    have hz : (0 : ℂ) ^ s = 0 := Complex.zero_cpow hs0
    rw [Complex.cpow_neg, Complex.cpow_neg]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.cast_zero, Nat.cast_one,
      Nat.cast_ofNat, hz, Complex.one_cpow, one_div, zero_add, inv_zero, inv_one]
  have key := zeta_box_EM4_three_gt_seven_half_ten h0 h1 ht0 ht
  rw [hsum, e0, e1, e2, e3]
  convert key using 2
  ring

/-- The box `1/2 ≤ Re < 1`, `15/2 < Im ≤ 10` has no zero of zeta. Book Part I section 3.7.3.3
page 86 with [Edw74, section 6.1]. No open step. -/
private theorem riemannZeta_ne_zero_right_half_seven_half_ten {ρ : ℂ} (h0 : 1 / 2 ≤ ρ.re)
    (h1 : ρ.re < 1) (ht0 : 15 / 2 < ρ.im) (ht : ρ.im ≤ 10) : riemannZeta ρ ≠ 0 := by
  have hρ1 : ρ ≠ 1 := by
    intro h; rw [h] at h1; norm_num at h1
  exact riemannZeta_ne_zero_of_EM4N_main_gt (N := 3) (by norm_num) ρ (by linarith) hρ1
    (zeta_box_EM4_three_main_gt_seven_half_ten h0 h1 ht0 ht)

private theorem zeta_phase_taylor_nine {d : ℝ} (hd : |d| ≤ 1) :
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

/-- Certified coordinates of the four prime powers at height 14.134.
Every composite up to ten factors over these four primes. -/

private theorem zeta_phase_cell {θ d e C S : ℝ} (k : ℕ) (hd : |d| ≤ 1)
    (hθ : |θ - (2*d+k*Real.pi)| ≤ e)
    (hc : let p := (362880 - 181440*d^2 + 15120*d^4 - 504*d^6 + 9*d^8)/362880
          |(-1:ℝ)^k*(2*p^2-1)-C| ≤ 0.000002)
    (hs : let p := (362880 - 181440*d^2 + 15120*d^4 - 504*d^6 + 9*d^8)/362880
          let q := (362880*d - 60480*d^3 + 3024*d^5 - 72*d^7 + d^9)/362880
          |(-1:ℝ)^k*(2*q*p)-S| ≤ 0.000002) :
    Real.cos θ ∈ Icc (C-e-0.00001) (C+e+0.00001) ∧
    Real.sin θ ∈ Icc (S-e-0.00001) (S+e+0.00001) := by
  let p := (362880 - 181440*d^2 + 15120*d^4 - 504*d^6 + 9*d^8)/362880
  let q := (362880*d - 60480*d^3 + 3024*d^5 - 72*d^7 + d^9)/362880
  obtain ⟨h1,h2⟩ := zeta_phase_taylor_nine hd
  have hp : |Real.cos d-p| ≤ 0.000001 := by rw [abs_le] at *; dsimp [p]; constructor <;> linarith
  have hq : |Real.sin d-q| ≤ 0.000001 := by rw [abs_le] at *; dsimp [q]; constructor <;> linarith
  have hpn : |p| ≤ 1.000001 := by rw [abs_le] at hp ⊢; constructor <;> linarith [Real.neg_one_le_cos d,Real.cos_le_one d]
  have hsign : |(-1:ℝ)^k|=1 := by simp
  have hcs : |Real.cos (2*d+k*Real.pi)-(-1:ℝ)^k*(2*p^2-1)| ≤ 0.000005 := by
    rw [Real.cos_add_nat_mul_pi,Real.cos_two_mul,←mul_sub,abs_mul,hsign,one_mul]
    rw [show 2*Real.cos d^2-1-(2*p^2-1)=2*(Real.cos d-p)*(Real.cos d+p) by ring,abs_mul,abs_mul]
    have hb := (abs_add_le (Real.cos d) p).trans (add_le_add (Real.abs_cos_le_one d) hpn)
    have hmul := mul_le_mul hp hb (abs_nonneg _) (by norm_num : (0:ℝ) ≤ 0.000001)
    rw [abs_of_pos (by norm_num : (0:ℝ)<2)]
    nlinarith only [hmul]
  have hss : |Real.sin (2*d+k*Real.pi)-(-1:ℝ)^k*(2*q*p)| ≤ 0.000005 := by
    rw [Real.sin_add_nat_mul_pi,Real.sin_two_mul,←mul_sub,abs_mul,hsign,one_mul]
    rw [show 2*Real.sin d*Real.cos d-2*q*p = 2*(Real.sin d*(Real.cos d-p)+(Real.sin d-q)*p) by ring,abs_mul]
    have h := abs_add_le (Real.sin d*(Real.cos d-p)) ((Real.sin d-q)*p)
    rw [abs_mul,abs_mul] at h
    calc _ ≤ 2*(|Real.sin d| * |Real.cos d-p|+|Real.sin d-q| * |p|) := by norm_num; linarith
         _ ≤ 2*(1*0.000001+0.000001*1.000001) := by gcongr; exact Real.abs_sin_le_one d
         _ ≤ _ := by norm_num
  have hcos := (Real.abs_cos_sub_cos_le θ (2*d+k*Real.pi)).trans hθ
  have hsin := (Real.abs_sin_sub_sin_le θ (2*d+k*Real.pi)).trans hθ
  change |(-1:ℝ)^k*(2*p^2-1)-C| ≤ _ at hc
  change |(-1:ℝ)^k*(2*q*p)-S| ≤ _ at hs
  rw [abs_le] at hc hs hcs hss hcos hsin
  exact ⟨⟨by linarith only [hc.1,hcs.1,hcos.1],by linarith only [hc.2,hcs.2,hcos.2]⟩,
    ⟨by linarith only [hs.1,hss.1,hsin.1],by linarith only [hs.2,hss.2,hsin.2]⟩⟩


private theorem zeta_amplitude_cell {n i j : ℕ} {x l h : ℝ} (hn : 1 ≤ n)
    (hx : (i:ℝ)/64 ≤ x) (hx' : x ≤ (j:ℝ)/64) (hl : 0 ≤ l) (hh : 0 ≤ h)
    (hL : l^64*(n:ℝ)^j ≤ 1) (hH : 1 ≤ h^64*(n:ℝ)^i) :
    (n:ℝ)^(-x) ∈ Icc l h := by
  have hpos : 0 < (n:ℝ) := by exact_mod_cast (show 0<n by omega)
  have one : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have he (m : ℕ) : ((n:ℝ)^(-((m:ℝ)/64)))^64 = ((n:ℝ)^m)⁻¹ := by
    rw [← Real.rpow_natCast _ 64, ← Real.rpow_mul hpos.le]
    norm_num

  constructor
  · refine le_trans ?_ (Real.rpow_le_rpow_of_exponent_le one (neg_le_neg hx'))
    apply (pow_le_pow_iff_left₀ hl (Real.rpow_nonneg hpos.le _) (by decide : 64 ≠ 0)).mp
    rw [he,←one_div]
    exact (le_div_iff₀ (pow_pos hpos j)).mpr hL
  · refine (Real.rpow_le_rpow_of_exponent_le one (neg_le_neg hx)).trans ?_
    apply (pow_le_pow_iff_left₀ (Real.rpow_nonneg hpos.le _) hh (by decide : 64 ≠ 0)).mp
    rw [he,←one_div]
    exact (div_le_iff₀ (pow_pos hpos i)).mpr hH


set_option maxHeartbeats 45000000 in
set_option maxRecDepth 12000 in
private theorem zeta_five_interval_phases_aux :
    let RI : Fin 30 → ℚ × ℚ := ![(10, 10.5), (10.5, 11), (11, 11.5), (11.5, 12), (12, 12.5), (12.5, 12.75), (12.75, 13), (13, 13.25), (13.25, 13.375), (13.375, 13.5), (13.5, 13.625), (13.625, 13.6875), (13.625, 13.75), (13.6875, 13.75), (13.75, 13.8125), (13.8125, 13.84375), (13.8125, 13.875), (13.84375, 13.875), (13.875, 13.90625), (13.875, 13.9375), (13.90625, 13.9375), (13.9375, 13.953125), (13.9375, 13.96875), (13.9375, 14), (13.953125, 13.96875), (13.96875, 13.984375), (13.96875, 14), (13.984375, 13.9921875), (13.984375, 14), (13.9921875, 14)]
    let RP : Fin 30 → Fin 4 → ℚ × ℚ :=
![![⟨0.68107006,0.73221826⟩, ⟨0.26210389,(-0.96503966)⟩, ⟨(-0.07228716),0.99738386⟩, ⟨(-0.70471473),(-0.70949076)⟩],
![⟨0.39185727,0.92002602⟩, ⟨0.72738794,(-0.68622649)⟩, ⟨(-0.69289576),0.72103777⟩, ⟨0.02269601,(-0.99974241)⟩],
![⟨0.05604647,0.99842816⟩, ⟨0.97865552,(-0.20550762)⟩, ⟨(-0.99371759),0.11191675⟩, ⟨0.73618565,(-0.67677964)⟩],
![⟨(-0.28642914),0.95810143⟩, ⟨0.94197717,0.33567694⟩, ⟨(-0.83591669),(-0.54885634)⟩, ⟨0.99811932,0.06130109⟩],
![⟨(-0.59484381),0.80384131⟩, ⟨0.62814462,0.77809661⟩, ⟨(-0.29232169),(-0.95632005)⟩, ⟨0.64783413,0.76178143⟩],
![⟨(-0.78145951),0.62395596⟩, ⟨0.2640191,0.96451745⟩, ⟨0.22135792,(-0.97519263)⟩, ⟨0.10102596,0.99488379⟩],
![⟨(-0.8773389),0.4798713⟩, ⟨(-0.00746621),0.99997213⟩, ⟨0.53944707,(-0.84201951)⟩, ⟨(-0.29662903),0.95499278⟩],
![⟨(-0.94693914),0.32141293⟩, ⟨(-0.27839184),0.96046759⟩, ⟨0.79338745,(-0.60871697)⟩, ⟨(-0.6469062),0.76256958⟩],
![⟨(-0.98060801),0.1959794⟩, ⟨(-0.46895669),0.88322116⟩, ⟨0.92318415,(-0.38435794)⟩, ⟨(-0.84431738),0.53584342⟩],
![⟨(-0.99388865),0.1103873⟩, ⟨(-0.58545054),0.81070812⟩, ⟨0.97562929,(-0.21942537)⟩, ⟨(-0.93436391),0.3563202⟩],
![⟨(-0.99971275),0.02396703⟩, ⟨(-0.69092097),0.72293029⟩, ⟨0.99885116,(-0.04792029)⟩, ⟨(-0.98672104),0.16242411⟩],
![⟨(-0.99915908),(-0.04100173)⟩, ⟨(-0.76158615),0.64806368⟩, ⟨0.99663772,0.08193449⟩, ⟨(-0.99992482),0.01226178⟩],
![⟨(-0.99803662),(-0.06263305)⟩, ⟨(-0.78338208),0.62154044⟩, ⟨0.9921542,0.12502016⟩, ⟨(-0.99927684),(-0.03802368)⟩],
![⟨(-0.99644592),(-0.08423499)⟩, ⟨(-0.80425476),0.59428468⟩, ⟨0.98580893,0.16787122⟩, ⟨(-0.99610164),(-0.08821298)⟩],
![⟨(-0.99186295),(-0.12731018)⟩, ⟨(-0.84313309),0.53770493⟩, ⟨0.96758423,0.25254851⟩, ⟨(-0.98220807),(-0.18779592)⟩],
![⟨(-0.98720371),(-0.15946421)⟩, ⟨(-0.86969354),0.49359208⟩, ⟨0.94914233,0.31484732⟩, ⟨(-0.96525991),(-0.26129161)⟩],
![⟨(-0.98541878),(-0.17014649)⟩, ⟨(-0.87803791),0.47859109⟩, ⟨0.94210035,0.33533108⟩, ⟨(-0.95838458),(-0.28548028)⟩],
![⟨(-0.98351826),(-0.1808088)⟩, ⟨(-0.88612355),0.46344908⟩, ⟨0.93461635,0.35565752⟩, ⟨(-0.95090321),(-0.30948842)⟩],
![⟨(-0.97937138),(-0.20206856)⟩, ⟨(-0.90150922),0.43275989⟩, ⟨0.91833659,0.39580033⟩, ⟨(-0.93414163),(-0.35690252)⟩],
![⟨(-0.97712549),(-0.21266351)⟩, ⟨(-0.90880472),0.41722175⟩, ⟨0.90954846,0.41559788⟩, ⟨(-0.92487203),(-0.38027849)⟩],
![⟨(-0.974765),(-0.22323352)⟩, ⟨(-0.91583242),0.40156067⟩, ⟨0.90033359,0.43520043⟩, ⟨(-0.91501757),(-0.403414)⟩],
![⟨(-0.97100996),(-0.23903904)⟩, ⟨(-0.92586738),0.37784865⟩, ⟨0.88572067,0.46421858⟩, ⟨(-0.89915301),(-0.4376344)⟩],
![⟨(-0.96970128),(-0.24429373)⟩, ⟨(-0.92907627),0.36988819⟩, ⟨0.88064114,0.47378389⟩, ⟨(-0.89357938),(-0.44890522)⟩],
![⟨(-0.96699865),(-0.25478148)⟩, ⟨(-0.93528852),0.35388613⟩, ⟨0.8701728,0.49274669⟩, ⟨(-0.88200921),(-0.47123217)⟩],
![⟨(-0.96836417),(-0.24954127)⟩, ⟨(-0.93221673),0.36190049⟩, ⟨0.87545831,0.48329364⟩, ⟨(-0.88786448),(-0.46010507)⟩],
![⟨(-0.96560479),(-0.26001422)⟩, ⟨(-0.9382914),0.3458457⟩, ⟨0.86478521,0.50214195⟩, ⟨(-0.87601449),(-0.48228478)⟩],
![⟨(-0.9641826),(-0.26523934)⟩, ⟨(-0.94122517),0.33777979⟩, ⟨0.85929619,0.51147831⟩, ⟨(-0.86988128),(-0.49326114)⟩],
![⟨(-0.96346091),(-0.26784899)⟩, ⟨(-0.94266606),0.33373747⟩, ⟨0.85651384,0.51612406⟩, ⟨(-0.86676305),(-0.49872018)⟩],
![⟨(-0.96273215),(-0.27045668)⟩, ⟨(-0.9440896),0.329689⟩, ⟨0.85370637,0.52075467⟩, ⟨(-0.86361055),(-0.50415951)⟩],
![⟨(-0.96199633),(-0.27306238)⟩, ⟨(-0.94549574),0.32563446⟩, ⟨0.85087387,0.52537002⟩, ⟨(-0.86042392),(-0.50957892)⟩]]
    ∀ (i : Fin 30) (j : Fin 4) (t : ℝ),
      t ∈ Icc ((RI i).1 : ℝ) ((RI i).2 : ℝ) →
      let L : Fin 4 → ℝ := ![0.69314718,1.09861229,1.38629436,1.60943791]
      let θ := t*Real.log ((j.val+2:ℕ):ℝ)
      let w := (((RI i).2 : ℝ)-((RI i).1 : ℝ))/2*L j + 0.00002
      Real.cos θ ∈ Icc ((((RP i j).1 : ℚ) : ℝ)-w) ((((RP i j).1 : ℚ) : ℝ)+w) ∧
      Real.sin θ ∈ Icc ((((RP i j).2 : ℚ) : ℝ)-w) ((((RP i j).2 : ℚ) : ℝ)+w) := by
  intro RI RP i j t ht
  let L : Fin 4 → ℝ := ![0.69314718,1.09861229,1.38629436,1.60943791]
  let K : Fin 30 → Fin 4 → ℕ :=
    ![![2, 4, 5, 5],
    ![2, 4, 5, 6],
    ![2, 4, 5, 6],
    ![3, 4, 5, 6],
    ![3, 4, 5, 6],
    ![3, 4, 6, 6],
    ![3, 5, 6, 7],
    ![3, 5, 6, 7],
    ![3, 5, 6, 7],
    ![3, 5, 6, 7],
    ![3, 5, 6, 7],
    ![3, 5, 6, 7],
    ![3, 5, 6, 7],
    ![3, 5, 6, 7],
    ![3, 5, 6, 7],
    ![3, 5, 6, 7],
    ![3, 5, 6, 7],
    ![3, 5, 6, 7],
    ![3, 5, 6, 7],
    ![3, 5, 6, 7],
    ![3, 5, 6, 7],
    ![3, 5, 6, 7],
    ![3, 5, 6, 7],
    ![3, 5, 6, 7],
    ![3, 5, 6, 7],
    ![3, 5, 6, 7],
    ![3, 5, 6, 7],
    ![3, 5, 6, 7],
    ![3, 5, 6, 7],
    ![3, 5, 6, 7]]
  let DR : Fin 30 → Fin 4 → ℚ :=
    ![![0.41078665, (-0.65279733), (-0.74922303), 0.39438767],
    ![0.58407344, (-0.37814426), (-0.40264944), (-0.77404918)],
    ![0.75736024, (-0.10349118), (-0.05607585), (-0.3716897)],
    ![(-0.64014929), 0.17116189, 0.29049774, 0.03066977],
    ![(-0.4668625), 0.44581496, 0.63707133, 0.43302925],
    ![(-0.3368974), 0.65180477, (-0.67379481), 0.73479886],
    ![(-0.25025401), (-0.78166503), (-0.50050801), (-0.63481773)],
    ![(-0.16361061), (-0.64433849), (-0.32722122), (-0.43363799)],
    ![(-0.09862806), (-0.54134359), (-0.19725612), (-0.28275318)],
    ![(-0.05530636), (-0.47268032), (-0.11061272), (-0.18216331)],
    ![(-0.01198466), (-0.40401705), (-0.02396932), (-0.08157344)],
    ![0.02050661, (-0.3525196), 0.04101322, (-0.00613104)],
    ![0.03133704, (-0.33535378), 0.06267407, 0.01901643],
    ![0.04216746, (-0.31818797), 0.08433492, 0.04416389],
    ![0.06382831, (-0.28385633), 0.12765662, 0.09445883],
    ![0.08007395, (-0.25810761), 0.1601479, 0.13218003],
    ![0.08548916, (-0.2495247), 0.17097832, 0.14475376],
    ![0.09090437, (-0.24094179), 0.18180874, 0.1573275],
    ![0.1017348, (-0.22377597), 0.20346959, 0.18247496],
    ![0.10715001, (-0.21519306), 0.21430002, 0.1950487],
    ![0.11256522, (-0.20661016), 0.22513044, 0.20762243],
    ![0.12068804, (-0.19373579), 0.24137608, 0.22648303],
    ![0.12339565, (-0.18944434), 0.24679129, 0.2327699],
    ![0.12881086, (-0.18086143), 0.25762172, 0.24534363],
    ![0.12610325, (-0.18515288), 0.25220651, 0.23905677],
    ![0.13151847, (-0.17656998), 0.26303693, 0.2516305],
    ![0.13422607, (-0.17227852), 0.26845214, 0.25791737],
    ![0.13557987, (-0.17013279), 0.27115975, 0.2610608],
    ![0.13693368, (-0.16798707), 0.27386735, 0.26420423],
    ![0.13828748, (-0.16584134), 0.27657496, 0.26734767]]
  let D (u : Fin 30) (v : Fin 4) : ℝ := DR u v
  let a := ((RI i).1 : ℝ)
  let b := ((RI i).2 : ℝ)
  let m := (a+b)/2
  let r := (b-a)/2
  let logn := Real.log ((j.val+2:ℕ):ℝ)
  let k := K i j
  let d := D i j
  let C := (((RP i j).1 : ℚ) : ℝ)
  let S := (((RP i j).2 : ℚ) : ℝ)
  have hlog : |logn-L j| ≤ 0.00000002 := by
    have h4 : Real.log 4=2*Real.log 2 := by rw [show (4:ℝ)=2^2 by norm_num,Real.log_pow]; norm_num
    fin_cases j <;> norm_num [logn,L,h4,abs_le] <;> constructor <;>
      linarith [Real.log_two_gt_d9,Real.log_two_lt_d9,Real.log_three_gt_d9,Real.log_three_lt_d9,
        Real.log_five_gt_d9,Real.log_five_lt_d9]
  have htimes : 10 ≤ a ∧ b ≤ 14 := by
    have hh : ∀ u : Fin 30, (10:ℚ) ≤ (RI u).1 ∧ (RI u).2 ≤ 14 := by decide +kernel
    obtain ⟨h1,h2⟩ := hh i
    constructor
    · change 10 ≤ ((RI i).1 : ℝ); exact_mod_cast h1
    · change ((RI i).2 : ℝ) ≤ 14; exact_mod_cast h2
  have ht' : t ∈ Icc a b := ht
  have ht0 : 0 ≤ t := by linarith [htimes.1,ht'.1]
  have ht14 : t ≤ 14 := ht'.2.trans htimes.2
  have hl : 0 ≤ L j := by fin_cases j <;> norm_num [L]
  have hn : (k:ℝ) ≤ 8 := by
    have hh : ∀ (u : Fin 30) (v : Fin 4), K u v ≤ 8 := by decide +kernel
    exact_mod_cast hh i j
  have hpi : |(3.14159265:ℝ)-Real.pi| ≤ 0.00000001 := by
    rw [abs_le]; constructor <;> linarith [Real.pi_gt_d20,Real.pi_lt_d20]
  let LR : Fin 4 → ℚ := ![0.69314718,1.09861229,1.38629436,1.60943791]
  have calcRat : ∀ (i : Fin 30) (j : Fin 4),
    let d := DR i j
    let k := K i j
    let m := ((RI i).1+(RI i).2)/2
    let p := (362880-181440*d^2+15120*d^4-504*d^6+9*d^8)/362880
    let v := (362880*d-60480*d^3+3024*d^5-72*d^7+d^9)/362880
    |d| ≤ 1 ∧ |m*LR j-(2*d+(k:ℚ)*3.14159265)| ≤ 0.000001 ∧
      |(-1:ℚ)^k*(2*p^2-1)-(RP i j).1| ≤ 0.000002 ∧
      |(-1:ℚ)^k*(2*v*p)-(RP i j).2| ≤ 0.000002 := by decide +kernel
  have logCast : (LR j:ℝ) = L j := by fin_cases j <;> norm_num [LR,L]
  have hnum : |d| ≤ 1 ∧
      |m*L j-(2*d+k*3.14159265)| ≤ 0.000001 ∧
      (let p := (362880-181440*d^2+15120*d^4-504*d^6+9*d^8)/362880
       let q := (362880*d-60480*d^3+3024*d^5-72*d^7+d^9)/362880
       |(-1:ℝ)^k*(2*p^2-1)-C| ≤ 0.000002 ∧ |(-1:ℝ)^k*(2*q*p)-S| ≤ 0.000002) := by
    rw [← logCast]
    dsimp only [d,D,k,m,a,b,C,S]
    obtain ⟨h0,h1,h2,h3⟩ := calcRat i j
    refine ⟨?_,?_,?_,?_⟩
    · exact_mod_cast h0
    · have H := (Rat.cast_le (K := ℝ)).mpr h1
      push_cast at H
      simpa only [Rat.cast_ofScientific] using H
    · have H := (Rat.cast_le (K := ℝ)).mpr h2
      push_cast at H
      simpa only [Rat.cast_ofScientific] using H
    · have H := (Rat.cast_le (K := ℝ)).mpr h3
      push_cast at H
      simpa only [Rat.cast_ofScientific] using H
  have hr : |t-m| ≤ r := by rw [abs_le]; dsimp [r,m]; constructor <;> linarith [ht'.1,ht'.2]
  have he : |t*logn-(2*d+k*Real.pi)| ≤ r*L j+0.00001 := by
    rw [show t*logn-(2*d+k*Real.pi)=(t-m)*L j+t*(logn-L j)+
      (m*L j-(2*d+k*3.14159265))+k*(3.14159265-Real.pi) by ring]
    calc _ ≤ (|(t-m)*L j| + |t*(logn-L j)| + |m*L j-(2*d+k*3.14159265)|) +
        |(k:ℝ)*(3.14159265-Real.pi)| := by
              apply (abs_add_le _ _).trans
              gcongr
              exact (abs_add_le _ _).trans (add_le_add_left (abs_add_le _ _) _)
         _ ≤ r*L j+14*0.00000002+0.000001+8*0.00000001 := by
              simp only [abs_mul,abs_of_nonneg hl,abs_of_nonneg ht0,abs_of_nonneg (Nat.cast_nonneg k : (0:ℝ)≤k)]
              gcongr <;> first | exact hr | exact hlog | exact hnum.2.1 | exact hpi | exact hn | exact ht14
         _ ≤ _ := by linarith
  obtain ⟨hc,hs⟩ := zeta_phase_cell k hnum.1 he hnum.2.2.1 hnum.2.2.2
  change Real.cos (t*logn) ∈ Icc (C-(r*L j+0.00002)) (C+(r*L j+0.00002)) ∧
    Real.sin (t*logn) ∈ Icc (S-(r*L j+0.00002)) (S+(r*L j+0.00002))
  exact ⟨⟨by linarith only [hc.1],by linarith only [hc.2]⟩,⟨by linarith only [hs.1],by linarith only [hs.2]⟩⟩

set_option maxHeartbeats 80000000 in
set_option maxRecDepth 18000 in
private theorem zeta_five_rectangle_projection (s : ℂ) (hr : 1/2 ≤ s.re) (hr' : s.re ≤ 1)
    (hi : 10 ≤ s.im) (hi' : s.im ≤ 14) :
    let F := 5/(s-1)+1/2+s/60-s*(s+1)*(s+2)/90000
    let M := 1+(2:ℂ)^(-s)+(3:ℂ)^(-s)+(4:ℂ)^(-s)+(5:ℂ)^(-s)*F
    0.097 ≤ M.re-M.im := by
  let RI : Fin 30 → ℚ × ℚ := ![(10, 10.5), (10.5, 11), (11, 11.5), (11.5, 12), (12, 12.5), (12.5, 12.75), (12.75, 13), (13, 13.25), (13.25, 13.375), (13.375, 13.5), (13.5, 13.625), (13.625, 13.6875), (13.625, 13.75), (13.6875, 13.75), (13.75, 13.8125), (13.8125, 13.84375), (13.8125, 13.875), (13.84375, 13.875), (13.875, 13.90625), (13.875, 13.9375), (13.90625, 13.9375), (13.9375, 13.953125), (13.9375, 13.96875), (13.9375, 14), (13.953125, 13.96875), (13.96875, 13.984375), (13.96875, 14), (13.984375, 13.9921875), (13.984375, 14), (13.9921875, 14)]
  let RP : Fin 30 → Fin 4 → ℚ × ℚ :=
![![⟨0.68107006,0.73221826⟩, ⟨0.26210389,(-0.96503966)⟩, ⟨(-0.07228716),0.99738386⟩, ⟨(-0.70471473),(-0.70949076)⟩],
![⟨0.39185727,0.92002602⟩, ⟨0.72738794,(-0.68622649)⟩, ⟨(-0.69289576),0.72103777⟩, ⟨0.02269601,(-0.99974241)⟩],
![⟨0.05604647,0.99842816⟩, ⟨0.97865552,(-0.20550762)⟩, ⟨(-0.99371759),0.11191675⟩, ⟨0.73618565,(-0.67677964)⟩],
![⟨(-0.28642914),0.95810143⟩, ⟨0.94197717,0.33567694⟩, ⟨(-0.83591669),(-0.54885634)⟩, ⟨0.99811932,0.06130109⟩],
![⟨(-0.59484381),0.80384131⟩, ⟨0.62814462,0.77809661⟩, ⟨(-0.29232169),(-0.95632005)⟩, ⟨0.64783413,0.76178143⟩],
![⟨(-0.78145951),0.62395596⟩, ⟨0.2640191,0.96451745⟩, ⟨0.22135792,(-0.97519263)⟩, ⟨0.10102596,0.99488379⟩],
![⟨(-0.8773389),0.4798713⟩, ⟨(-0.00746621),0.99997213⟩, ⟨0.53944707,(-0.84201951)⟩, ⟨(-0.29662903),0.95499278⟩],
![⟨(-0.94693914),0.32141293⟩, ⟨(-0.27839184),0.96046759⟩, ⟨0.79338745,(-0.60871697)⟩, ⟨(-0.6469062),0.76256958⟩],
![⟨(-0.98060801),0.1959794⟩, ⟨(-0.46895669),0.88322116⟩, ⟨0.92318415,(-0.38435794)⟩, ⟨(-0.84431738),0.53584342⟩],
![⟨(-0.99388865),0.1103873⟩, ⟨(-0.58545054),0.81070812⟩, ⟨0.97562929,(-0.21942537)⟩, ⟨(-0.93436391),0.3563202⟩],
![⟨(-0.99971275),0.02396703⟩, ⟨(-0.69092097),0.72293029⟩, ⟨0.99885116,(-0.04792029)⟩, ⟨(-0.98672104),0.16242411⟩],
![⟨(-0.99915908),(-0.04100173)⟩, ⟨(-0.76158615),0.64806368⟩, ⟨0.99663772,0.08193449⟩, ⟨(-0.99992482),0.01226178⟩],
![⟨(-0.99803662),(-0.06263305)⟩, ⟨(-0.78338208),0.62154044⟩, ⟨0.9921542,0.12502016⟩, ⟨(-0.99927684),(-0.03802368)⟩],
![⟨(-0.99644592),(-0.08423499)⟩, ⟨(-0.80425476),0.59428468⟩, ⟨0.98580893,0.16787122⟩, ⟨(-0.99610164),(-0.08821298)⟩],
![⟨(-0.99186295),(-0.12731018)⟩, ⟨(-0.84313309),0.53770493⟩, ⟨0.96758423,0.25254851⟩, ⟨(-0.98220807),(-0.18779592)⟩],
![⟨(-0.98720371),(-0.15946421)⟩, ⟨(-0.86969354),0.49359208⟩, ⟨0.94914233,0.31484732⟩, ⟨(-0.96525991),(-0.26129161)⟩],
![⟨(-0.98541878),(-0.17014649)⟩, ⟨(-0.87803791),0.47859109⟩, ⟨0.94210035,0.33533108⟩, ⟨(-0.95838458),(-0.28548028)⟩],
![⟨(-0.98351826),(-0.1808088)⟩, ⟨(-0.88612355),0.46344908⟩, ⟨0.93461635,0.35565752⟩, ⟨(-0.95090321),(-0.30948842)⟩],
![⟨(-0.97937138),(-0.20206856)⟩, ⟨(-0.90150922),0.43275989⟩, ⟨0.91833659,0.39580033⟩, ⟨(-0.93414163),(-0.35690252)⟩],
![⟨(-0.97712549),(-0.21266351)⟩, ⟨(-0.90880472),0.41722175⟩, ⟨0.90954846,0.41559788⟩, ⟨(-0.92487203),(-0.38027849)⟩],
![⟨(-0.974765),(-0.22323352)⟩, ⟨(-0.91583242),0.40156067⟩, ⟨0.90033359,0.43520043⟩, ⟨(-0.91501757),(-0.403414)⟩],
![⟨(-0.97100996),(-0.23903904)⟩, ⟨(-0.92586738),0.37784865⟩, ⟨0.88572067,0.46421858⟩, ⟨(-0.89915301),(-0.4376344)⟩],
![⟨(-0.96970128),(-0.24429373)⟩, ⟨(-0.92907627),0.36988819⟩, ⟨0.88064114,0.47378389⟩, ⟨(-0.89357938),(-0.44890522)⟩],
![⟨(-0.96699865),(-0.25478148)⟩, ⟨(-0.93528852),0.35388613⟩, ⟨0.8701728,0.49274669⟩, ⟨(-0.88200921),(-0.47123217)⟩],
![⟨(-0.96836417),(-0.24954127)⟩, ⟨(-0.93221673),0.36190049⟩, ⟨0.87545831,0.48329364⟩, ⟨(-0.88786448),(-0.46010507)⟩],
![⟨(-0.96560479),(-0.26001422)⟩, ⟨(-0.9382914),0.3458457⟩, ⟨0.86478521,0.50214195⟩, ⟨(-0.87601449),(-0.48228478)⟩],
![⟨(-0.9641826),(-0.26523934)⟩, ⟨(-0.94122517),0.33777979⟩, ⟨0.85929619,0.51147831⟩, ⟨(-0.86988128),(-0.49326114)⟩],
![⟨(-0.96346091),(-0.26784899)⟩, ⟨(-0.94266606),0.33373747⟩, ⟨0.85651384,0.51612406⟩, ⟨(-0.86676305),(-0.49872018)⟩],
![⟨(-0.96273215),(-0.27045668)⟩, ⟨(-0.9440896),0.329689⟩, ⟨0.85370637,0.52075467⟩, ⟨(-0.86361055),(-0.50415951)⟩],
![⟨(-0.96199633),(-0.27306238)⟩, ⟨(-0.94549574),0.32563446⟩, ⟨0.85087387,0.52537002⟩, ⟨(-0.86042392),(-0.50957892)⟩]]
  let I : Fin 30 → ℝ × ℝ := fun i => (((RI i).1 : ℝ), ((RI i).2 : ℝ))
  let P : Fin 30 → Fin 4 → ℂ := fun i j => ⟨(RP i j).1, (RP i j).2⟩
  let L : Fin 4 → ℝ := ![0.69314718,1.09861229,1.38629436,1.60943791]
  let LQ : Fin 4 → ℚ := ![0.69314718,1.09861229,1.38629436,1.60943791]
  let cells : Fin 58 → Fin 30 × ℕ × ℕ := ![(0, 32, 64), (1, 32, 64), (2, 32, 64), (3, 32, 64), (4, 32, 64), (5, 32, 64), (6, 32, 64), (7, 32, 64), (8, 32, 64), (9, 32, 64), (10, 32, 48), (10, 48, 64), (11, 32, 48), (13, 32, 40), (13, 40, 48), (12, 48, 64), (14, 32, 40), (14, 40, 48), (15, 32, 40), (17, 32, 36), (17, 36, 40), (16, 40, 48), (14, 48, 64), (16, 48, 64), (18, 32, 36), (18, 36, 40), (20, 32, 34), (20, 34, 36), (20, 36, 40), (18, 40, 48), (20, 40, 48), (21, 32, 34), (24, 32, 34), (21, 34, 36), (24, 34, 36), (22, 36, 38), (22, 38, 40), (25, 32, 33), (25, 33, 34), (27, 32, 33), (29, 32, 33), (27, 33, 34), (29, 33, 34), (25, 34, 36), (28, 34, 35), (28, 35, 36), (25, 36, 38), (28, 36, 38), (26, 38, 40), (22, 40, 44), (22, 44, 48), (26, 40, 42), (26, 42, 44), (26, 44, 48), (19, 48, 56), (19, 56, 64), (23, 48, 56), (23, 56, 64)]
  let ampsQ : Fin 58 → Fin 4 → ℚ × ℚ :=
    ![![(0.5, 0.707107), (0.333333, 0.577351), (0.25, 0.5), (0.2, 0.447214)],
    ![(0.5, 0.707107), (0.333333, 0.577351), (0.25, 0.5), (0.2, 0.447214)],
    ![(0.5, 0.707107), (0.333333, 0.577351), (0.25, 0.5), (0.2, 0.447214)],
    ![(0.5, 0.707107), (0.333333, 0.577351), (0.25, 0.5), (0.2, 0.447214)],
    ![(0.5, 0.707107), (0.333333, 0.577351), (0.25, 0.5), (0.2, 0.447214)],
    ![(0.5, 0.707107), (0.333333, 0.577351), (0.25, 0.5), (0.2, 0.447214)],
    ![(0.5, 0.707107), (0.333333, 0.577351), (0.25, 0.5), (0.2, 0.447214)],
    ![(0.5, 0.707107), (0.333333, 0.577351), (0.25, 0.5), (0.2, 0.447214)],
    ![(0.5, 0.707107), (0.333333, 0.577351), (0.25, 0.5), (0.2, 0.447214)],
    ![(0.5, 0.707107), (0.333333, 0.577351), (0.25, 0.5), (0.2, 0.447214)],
    ![(0.594603, 0.707107), (0.438691, 0.577351), (0.353553, 0.5), (0.299069, 0.447214)],
    ![(0.5, 0.594604), (0.333333, 0.438692), (0.25, 0.353554), (0.2, 0.29907)],
    ![(0.594603, 0.707107), (0.438691, 0.577351), (0.353553, 0.5), (0.299069, 0.447214)],
    ![(0.648419, 0.707107), (0.503267, 0.577351), (0.420448, 0.5), (0.365715, 0.447214)],
    ![(0.594603, 0.64842), (0.438691, 0.503268), (0.353553, 0.420449), (0.299069, 0.365716)],
    ![(0.5, 0.594604), (0.333333, 0.438692), (0.25, 0.353554), (0.2, 0.29907)],
    ![(0.648419, 0.707107), (0.503267, 0.577351), (0.420448, 0.5), (0.365715, 0.447214)],
    ![(0.594603, 0.64842), (0.438691, 0.503268), (0.353553, 0.420449), (0.299069, 0.365716)],
    ![(0.648419, 0.707107), (0.503267, 0.577351), (0.420448, 0.5), (0.365715, 0.447214)],
    ![(0.677127, 0.707107), (0.539037, 0.577351), (0.458502, 0.5), (0.404416, 0.447214)],
    ![(0.648419, 0.677128), (0.503267, 0.539038), (0.420448, 0.458503), (0.365715, 0.404417)],
    ![(0.594603, 0.64842), (0.438691, 0.503268), (0.353553, 0.420449), (0.299069, 0.365716)],
    ![(0.5, 0.594604), (0.333333, 0.438692), (0.25, 0.353554), (0.2, 0.29907)],
    ![(0.5, 0.594604), (0.333333, 0.438692), (0.25, 0.353554), (0.2, 0.29907)],
    ![(0.677127, 0.707107), (0.539037, 0.577351), (0.458502, 0.5), (0.404416, 0.447214)],
    ![(0.648419, 0.677128), (0.503267, 0.539038), (0.420448, 0.458503), (0.365715, 0.404417)],
    ![(0.691954, 0.707107), (0.557865, 0.577351), (0.478801, 0.5), (0.425277, 0.447214)],
    ![(0.677127, 0.691955), (0.539037, 0.557866), (0.458502, 0.478802), (0.404416, 0.425278)],
    ![(0.648419, 0.677128), (0.503267, 0.539038), (0.420448, 0.458503), (0.365715, 0.404417)],
    ![(0.594603, 0.64842), (0.438691, 0.503268), (0.353553, 0.420449), (0.299069, 0.365716)],
    ![(0.594603, 0.64842), (0.438691, 0.503268), (0.353553, 0.420449), (0.299069, 0.365716)],
    ![(0.691954, 0.707107), (0.557865, 0.577351), (0.478801, 0.5), (0.425277, 0.447214)],
    ![(0.691954, 0.707107), (0.557865, 0.577351), (0.478801, 0.5), (0.425277, 0.447214)],
    ![(0.677127, 0.691955), (0.539037, 0.557866), (0.458502, 0.478802), (0.404416, 0.425278)],
    ![(0.677127, 0.691955), (0.539037, 0.557866), (0.458502, 0.478802), (0.404416, 0.425278)],
    ![(0.662618, 0.677128), (0.520845, 0.539038), (0.439063, 0.458503), (0.384579, 0.404417)],
    ![(0.648419, 0.662619), (0.503267, 0.520846), (0.420448, 0.439064), (0.365715, 0.38458)],
    ![(0.699489, 0.707107), (0.567524, 0.577351), (0.489286, 0.5), (0.436107, 0.447214)],
    ![(0.691954, 0.69949), (0.557865, 0.567525), (0.478801, 0.489287), (0.425277, 0.436108)],
    ![(0.699489, 0.707107), (0.567524, 0.577351), (0.489286, 0.5), (0.436107, 0.447214)],
    ![(0.699489, 0.707107), (0.567524, 0.577351), (0.489286, 0.5), (0.436107, 0.447214)],
    ![(0.691954, 0.69949), (0.557865, 0.567525), (0.478801, 0.489287), (0.425277, 0.436108)],
    ![(0.691954, 0.69949), (0.557865, 0.567525), (0.478801, 0.489287), (0.425277, 0.436108)],
    ![(0.677127, 0.691955), (0.539037, 0.557866), (0.458502, 0.478802), (0.404416, 0.425278)],
    ![(0.684501, 0.691955), (0.54837, 0.557866), (0.468541, 0.478802), (0.414715, 0.425278)],
    ![(0.677127, 0.684502), (0.539037, 0.548371), (0.458502, 0.468542), (0.404416, 0.414716)],
    ![(0.662618, 0.677128), (0.520845, 0.539038), (0.439063, 0.458503), (0.384579, 0.404417)],
    ![(0.662618, 0.677128), (0.520845, 0.539038), (0.439063, 0.458503), (0.384579, 0.404417)],
    ![(0.648419, 0.662619), (0.503267, 0.520846), (0.420448, 0.439064), (0.365715, 0.38458)],
    ![(0.620928, 0.64842), (0.469871, 0.503268), (0.385552, 0.420449), (0.330718, 0.365716)],
    ![(0.594603, 0.620929), (0.438691, 0.469872), (0.353553, 0.385553), (0.299069, 0.330719)],
    ![(0.634525, 0.64842), (0.486283, 0.503268), (0.402622, 0.420449), (0.347777, 0.365716)],
    ![(0.620928, 0.634526), (0.469871, 0.486284), (0.385552, 0.402623), (0.330718, 0.347778)],
    ![(0.594603, 0.620929), (0.438691, 0.469872), (0.353553, 0.385553), (0.299069, 0.330719)],
    ![(0.545253, 0.594604), (0.3824, 0.438692), (0.297301, 0.353554), (0.244568, 0.29907)],
    ![(0.5, 0.545254), (0.333333, 0.382401), (0.25, 0.297302), (0.2, 0.244569)],
    ![(0.545253, 0.594604), (0.3824, 0.438692), (0.297301, 0.353554), (0.244568, 0.29907)],
    ![(0.5, 0.545254), (0.333333, 0.382401), (0.25, 0.297302), (0.2, 0.244569)]]
  let invQ : Fin 30 → ℚ × ℚ := ![(0.009049, 0.01), (0.008247, 0.009071), (0.007547, 0.008265), (0.006932, 0.007562), (0.006389, 0.006945), (0.006142, 0.0064), (0.005908, 0.006152), (0.005687, 0.005918), (0.005582, 0.005696), (0.005479, 0.005591), (0.005379, 0.005487), (0.00533, 0.005387), (0.005282, 0.005387), (0.005282, 0.005338), (0.005234, 0.00529), (0.005211, 0.005242), (0.005187, 0.005242), (0.005187, 0.005218), (0.005164, 0.005195), (0.005141, 0.005195), (0.005141, 0.005172), (0.005129, 0.005148), (0.005118, 0.005148), (0.005095, 0.005148), (0.005118, 0.005137), (0.005106, 0.005125), (0.005095, 0.005125), (0.005101, 0.005114), (0.005095, 0.005114), (0.005095, 0.005108)]
  let amps (i : Fin 58) (j : Fin 4) : ℝ × ℝ := ((ampsQ i j).1,(ampsQ i j).2)
  let reciprocal (k : Fin 30) : ℝ × ℝ := ((invQ k).1,(invQ k).2)
  have cover (x t : ℝ) (h0 : 0.5 ≤ x) (h1 : x ≤ 1) (h2 : 10 ≤ t) (h3 : t ≤ 14) :
      ∃ i : Fin 58, x ∈ Icc ((((cells i).2.1:ℕ):ℝ)/64) ((((cells i).2.2:ℕ):ℝ)/64) ∧ t ∈ Icc ((I (cells i).1).1) ((I (cells i).1).2) := by
    by_cases cut : t ≤ 12
    ·
      by_cases cut : t ≤ 11
      ·
        by_cases cut : t ≤ 10.5
        ·
          refine ⟨0,?_⟩
          change x ∈ Icc ((32:ℝ)/64) ((64:ℝ)/64) ∧ t ∈ Icc 10 10.5
          constructor <;> constructor <;> norm_num <;> linarith
        ·
          refine ⟨1,?_⟩
          change x ∈ Icc ((32:ℝ)/64) ((64:ℝ)/64) ∧ t ∈ Icc 10.5 11
          constructor <;> constructor <;> norm_num <;> linarith
      ·
        by_cases cut : t ≤ 11.5
        ·
          refine ⟨2,?_⟩
          change x ∈ Icc ((32:ℝ)/64) ((64:ℝ)/64) ∧ t ∈ Icc 11 11.5
          constructor <;> constructor <;> norm_num <;> linarith
        ·
          refine ⟨3,?_⟩
          change x ∈ Icc ((32:ℝ)/64) ((64:ℝ)/64) ∧ t ∈ Icc 11.5 12
          constructor <;> constructor <;> norm_num <;> linarith
    ·
      by_cases cut : t ≤ 13
      ·
        by_cases cut : t ≤ 12.5
        ·
          refine ⟨4,?_⟩
          change x ∈ Icc ((32:ℝ)/64) ((64:ℝ)/64) ∧ t ∈ Icc 12 12.5
          constructor <;> constructor <;> norm_num <;> linarith
        ·
          by_cases cut : t ≤ 12.75
          ·
            refine ⟨5,?_⟩
            change x ∈ Icc ((32:ℝ)/64) ((64:ℝ)/64) ∧ t ∈ Icc 12.5 12.75
            constructor <;> constructor <;> norm_num <;> linarith
          ·
            refine ⟨6,?_⟩
            change x ∈ Icc ((32:ℝ)/64) ((64:ℝ)/64) ∧ t ∈ Icc 12.75 13
            constructor <;> constructor <;> norm_num <;> linarith
      ·
        by_cases cut : t ≤ 13.5
        ·
          by_cases cut : t ≤ 13.25
          ·
            refine ⟨7,?_⟩
            change x ∈ Icc ((32:ℝ)/64) ((64:ℝ)/64) ∧ t ∈ Icc 13 13.25
            constructor <;> constructor <;> norm_num <;> linarith
          ·
            by_cases cut : t ≤ 13.375
            ·
              refine ⟨8,?_⟩
              change x ∈ Icc ((32:ℝ)/64) ((64:ℝ)/64) ∧ t ∈ Icc 13.25 13.375
              constructor <;> constructor <;> norm_num <;> linarith
            ·
              refine ⟨9,?_⟩
              change x ∈ Icc ((32:ℝ)/64) ((64:ℝ)/64) ∧ t ∈ Icc 13.375 13.5
              constructor <;> constructor <;> norm_num <;> linarith
        ·
          by_cases cut : t ≤ 13.75
          ·
            by_cases cut : t ≤ 13.625
            ·
              by_cases cut : x ≤ 0.75
              ·
                refine ⟨10,?_⟩
                change x ∈ Icc ((32:ℝ)/64) ((48:ℝ)/64) ∧ t ∈ Icc 13.5 13.625
                constructor <;> constructor <;> norm_num <;> linarith
              ·
                refine ⟨11,?_⟩
                change x ∈ Icc ((48:ℝ)/64) ((64:ℝ)/64) ∧ t ∈ Icc 13.5 13.625
                constructor <;> constructor <;> norm_num <;> linarith
            ·
              by_cases cut : x ≤ 0.75
              ·
                by_cases cut : t ≤ 13.6875
                ·
                  refine ⟨12,?_⟩
                  change x ∈ Icc ((32:ℝ)/64) ((48:ℝ)/64) ∧ t ∈ Icc 13.625 13.6875
                  constructor <;> constructor <;> norm_num <;> linarith
                ·
                  by_cases cut : x ≤ 0.625
                  ·
                    refine ⟨13,?_⟩
                    change x ∈ Icc ((32:ℝ)/64) ((40:ℝ)/64) ∧ t ∈ Icc 13.6875 13.75
                    constructor <;> constructor <;> norm_num <;> linarith
                  ·
                    refine ⟨14,?_⟩
                    change x ∈ Icc ((40:ℝ)/64) ((48:ℝ)/64) ∧ t ∈ Icc 13.6875 13.75
                    constructor <;> constructor <;> norm_num <;> linarith
              ·
                refine ⟨15,?_⟩
                change x ∈ Icc ((48:ℝ)/64) ((64:ℝ)/64) ∧ t ∈ Icc 13.625 13.75
                constructor <;> constructor <;> norm_num <;> linarith
          ·
            by_cases cut : t ≤ 13.875
            ·
              by_cases cut : t ≤ 13.8125
              ·
                by_cases cut : x ≤ 0.75
                ·
                  by_cases cut : x ≤ 0.625
                  ·
                    refine ⟨16,?_⟩
                    change x ∈ Icc ((32:ℝ)/64) ((40:ℝ)/64) ∧ t ∈ Icc 13.75 13.8125
                    constructor <;> constructor <;> norm_num <;> linarith
                  ·
                    refine ⟨17,?_⟩
                    change x ∈ Icc ((40:ℝ)/64) ((48:ℝ)/64) ∧ t ∈ Icc 13.75 13.8125
                    constructor <;> constructor <;> norm_num <;> linarith
                ·
                  refine ⟨22,?_⟩
                  change x ∈ Icc ((48:ℝ)/64) ((64:ℝ)/64) ∧ t ∈ Icc 13.75 13.8125
                  constructor <;> constructor <;> norm_num <;> linarith
              ·
                by_cases cut : x ≤ 0.75
                ·
                  by_cases cut : x ≤ 0.625
                  ·
                    by_cases cut : t ≤ 13.84375
                    ·
                      refine ⟨18,?_⟩
                      change x ∈ Icc ((32:ℝ)/64) ((40:ℝ)/64) ∧ t ∈ Icc 13.8125 13.84375
                      constructor <;> constructor <;> norm_num <;> linarith
                    ·
                      by_cases cut : x ≤ 0.5625
                      ·
                        refine ⟨19,?_⟩
                        change x ∈ Icc ((32:ℝ)/64) ((36:ℝ)/64) ∧ t ∈ Icc 13.84375 13.875
                        constructor <;> constructor <;> norm_num <;> linarith
                      ·
                        refine ⟨20,?_⟩
                        change x ∈ Icc ((36:ℝ)/64) ((40:ℝ)/64) ∧ t ∈ Icc 13.84375 13.875
                        constructor <;> constructor <;> norm_num <;> linarith
                  ·
                    refine ⟨21,?_⟩
                    change x ∈ Icc ((40:ℝ)/64) ((48:ℝ)/64) ∧ t ∈ Icc 13.8125 13.875
                    constructor <;> constructor <;> norm_num <;> linarith
                ·
                  refine ⟨23,?_⟩
                  change x ∈ Icc ((48:ℝ)/64) ((64:ℝ)/64) ∧ t ∈ Icc 13.8125 13.875
                  constructor <;> constructor <;> norm_num <;> linarith
            ·
              by_cases cut : t ≤ 13.9375
              ·
                by_cases cut : x ≤ 0.75
                ·
                  by_cases cut : t ≤ 13.90625
                  ·
                    by_cases cut : x ≤ 0.625
                    ·
                      by_cases cut : x ≤ 0.5625
                      ·
                        refine ⟨24,?_⟩
                        change x ∈ Icc ((32:ℝ)/64) ((36:ℝ)/64) ∧ t ∈ Icc 13.875 13.90625
                        constructor <;> constructor <;> norm_num <;> linarith
                      ·
                        refine ⟨25,?_⟩
                        change x ∈ Icc ((36:ℝ)/64) ((40:ℝ)/64) ∧ t ∈ Icc 13.875 13.90625
                        constructor <;> constructor <;> norm_num <;> linarith
                    ·
                      refine ⟨29,?_⟩
                      change x ∈ Icc ((40:ℝ)/64) ((48:ℝ)/64) ∧ t ∈ Icc 13.875 13.90625
                      constructor <;> constructor <;> norm_num <;> linarith
                  ·
                    by_cases cut : x ≤ 0.625
                    ·
                      by_cases cut : x ≤ 0.5625
                      ·
                        by_cases cut : x ≤ 0.53125
                        ·
                          refine ⟨26,?_⟩
                          change x ∈ Icc ((32:ℝ)/64) ((34:ℝ)/64) ∧ t ∈ Icc 13.90625 13.9375
                          constructor <;> constructor <;> norm_num <;> linarith
                        ·
                          refine ⟨27,?_⟩
                          change x ∈ Icc ((34:ℝ)/64) ((36:ℝ)/64) ∧ t ∈ Icc 13.90625 13.9375
                          constructor <;> constructor <;> norm_num <;> linarith
                      ·
                        refine ⟨28,?_⟩
                        change x ∈ Icc ((36:ℝ)/64) ((40:ℝ)/64) ∧ t ∈ Icc 13.90625 13.9375
                        constructor <;> constructor <;> norm_num <;> linarith
                    ·
                      refine ⟨30,?_⟩
                      change x ∈ Icc ((40:ℝ)/64) ((48:ℝ)/64) ∧ t ∈ Icc 13.90625 13.9375
                      constructor <;> constructor <;> norm_num <;> linarith
                ·
                  by_cases cut : x ≤ 0.875
                  ·
                    refine ⟨54,?_⟩
                    change x ∈ Icc ((48:ℝ)/64) ((56:ℝ)/64) ∧ t ∈ Icc 13.875 13.9375
                    constructor <;> constructor <;> norm_num <;> linarith
                  ·
                    refine ⟨55,?_⟩
                    change x ∈ Icc ((56:ℝ)/64) ((64:ℝ)/64) ∧ t ∈ Icc 13.875 13.9375
                    constructor <;> constructor <;> norm_num <;> linarith
              ·
                by_cases cut : x ≤ 0.75
                ·
                  by_cases cut : t ≤ 13.96875
                  ·
                    by_cases cut : x ≤ 0.625
                    ·
                      by_cases cut : x ≤ 0.5625
                      ·
                        by_cases cut : t ≤ 13.953125
                        ·
                          by_cases cut : x ≤ 0.53125
                          ·
                            refine ⟨31,?_⟩
                            change x ∈ Icc ((32:ℝ)/64) ((34:ℝ)/64) ∧ t ∈ Icc 13.9375 13.953125
                            constructor <;> constructor <;> norm_num <;> linarith
                          ·
                            refine ⟨33,?_⟩
                            change x ∈ Icc ((34:ℝ)/64) ((36:ℝ)/64) ∧ t ∈ Icc 13.9375 13.953125
                            constructor <;> constructor <;> norm_num <;> linarith
                        ·
                          by_cases cut : x ≤ 0.53125
                          ·
                            refine ⟨32,?_⟩
                            change x ∈ Icc ((32:ℝ)/64) ((34:ℝ)/64) ∧ t ∈ Icc 13.953125 13.96875
                            constructor <;> constructor <;> norm_num <;> linarith
                          ·
                            refine ⟨34,?_⟩
                            change x ∈ Icc ((34:ℝ)/64) ((36:ℝ)/64) ∧ t ∈ Icc 13.953125 13.96875
                            constructor <;> constructor <;> norm_num <;> linarith
                      ·
                        by_cases cut : x ≤ 0.59375
                        ·
                          refine ⟨35,?_⟩
                          change x ∈ Icc ((36:ℝ)/64) ((38:ℝ)/64) ∧ t ∈ Icc 13.9375 13.96875
                          constructor <;> constructor <;> norm_num <;> linarith
                        ·
                          refine ⟨36,?_⟩
                          change x ∈ Icc ((38:ℝ)/64) ((40:ℝ)/64) ∧ t ∈ Icc 13.9375 13.96875
                          constructor <;> constructor <;> norm_num <;> linarith
                    ·
                      by_cases cut : x ≤ 0.6875
                      ·
                        refine ⟨49,?_⟩
                        change x ∈ Icc ((40:ℝ)/64) ((44:ℝ)/64) ∧ t ∈ Icc 13.9375 13.96875
                        constructor <;> constructor <;> norm_num <;> linarith
                      ·
                        refine ⟨50,?_⟩
                        change x ∈ Icc ((44:ℝ)/64) ((48:ℝ)/64) ∧ t ∈ Icc 13.9375 13.96875
                        constructor <;> constructor <;> norm_num <;> linarith
                  ·
                    by_cases cut : x ≤ 0.625
                    ·
                      by_cases cut : x ≤ 0.5625
                      ·
                        by_cases cut : t ≤ 13.984375
                        ·
                          by_cases cut : x ≤ 0.53125
                          ·
                            by_cases cut : x ≤ 0.515625
                            ·
                              refine ⟨37,?_⟩
                              change x ∈ Icc ((32:ℝ)/64) ((33:ℝ)/64) ∧ t ∈ Icc 13.96875 13.984375
                              constructor <;> constructor <;> norm_num <;> linarith
                            ·
                              refine ⟨38,?_⟩
                              change x ∈ Icc ((33:ℝ)/64) ((34:ℝ)/64) ∧ t ∈ Icc 13.96875 13.984375
                              constructor <;> constructor <;> norm_num <;> linarith
                          ·
                            refine ⟨43,?_⟩
                            change x ∈ Icc ((34:ℝ)/64) ((36:ℝ)/64) ∧ t ∈ Icc 13.96875 13.984375
                            constructor <;> constructor <;> norm_num <;> linarith
                        ·
                          by_cases cut : x ≤ 0.53125
                          ·
                            by_cases cut : t ≤ 13.9921875
                            ·
                              by_cases cut : x ≤ 0.515625
                              ·
                                refine ⟨39,?_⟩
                                change x ∈ Icc ((32:ℝ)/64) ((33:ℝ)/64) ∧ t ∈ Icc 13.984375 13.9921875
                                constructor <;> constructor <;> norm_num <;> linarith
                              ·
                                refine ⟨41,?_⟩
                                change x ∈ Icc ((33:ℝ)/64) ((34:ℝ)/64) ∧ t ∈ Icc 13.984375 13.9921875
                                constructor <;> constructor <;> norm_num <;> linarith
                            ·
                              by_cases cut : x ≤ 0.515625
                              ·
                                refine ⟨40,?_⟩
                                change x ∈ Icc ((32:ℝ)/64) ((33:ℝ)/64) ∧ t ∈ Icc 13.9921875 14
                                constructor <;> constructor <;> norm_num <;> linarith
                              ·
                                refine ⟨42,?_⟩
                                change x ∈ Icc ((33:ℝ)/64) ((34:ℝ)/64) ∧ t ∈ Icc 13.9921875 14
                                constructor <;> constructor <;> norm_num <;> linarith
                          ·
                            by_cases cut : x ≤ 0.546875
                            ·
                              refine ⟨44,?_⟩
                              change x ∈ Icc ((34:ℝ)/64) ((35:ℝ)/64) ∧ t ∈ Icc 13.984375 14
                              constructor <;> constructor <;> norm_num <;> linarith
                            ·
                              refine ⟨45,?_⟩
                              change x ∈ Icc ((35:ℝ)/64) ((36:ℝ)/64) ∧ t ∈ Icc 13.984375 14
                              constructor <;> constructor <;> norm_num <;> linarith
                      ·
                        by_cases cut : x ≤ 0.59375
                        ·
                          by_cases cut : t ≤ 13.984375
                          ·
                            refine ⟨46,?_⟩
                            change x ∈ Icc ((36:ℝ)/64) ((38:ℝ)/64) ∧ t ∈ Icc 13.96875 13.984375
                            constructor <;> constructor <;> norm_num <;> linarith
                          ·
                            refine ⟨47,?_⟩
                            change x ∈ Icc ((36:ℝ)/64) ((38:ℝ)/64) ∧ t ∈ Icc 13.984375 14
                            constructor <;> constructor <;> norm_num <;> linarith
                        ·
                          refine ⟨48,?_⟩
                          change x ∈ Icc ((38:ℝ)/64) ((40:ℝ)/64) ∧ t ∈ Icc 13.96875 14
                          constructor <;> constructor <;> norm_num <;> linarith
                    ·
                      by_cases cut : x ≤ 0.6875
                      ·
                        by_cases cut : x ≤ 0.65625
                        ·
                          refine ⟨51,?_⟩
                          change x ∈ Icc ((40:ℝ)/64) ((42:ℝ)/64) ∧ t ∈ Icc 13.96875 14
                          constructor <;> constructor <;> norm_num <;> linarith
                        ·
                          refine ⟨52,?_⟩
                          change x ∈ Icc ((42:ℝ)/64) ((44:ℝ)/64) ∧ t ∈ Icc 13.96875 14
                          constructor <;> constructor <;> norm_num <;> linarith
                      ·
                        refine ⟨53,?_⟩
                        change x ∈ Icc ((44:ℝ)/64) ((48:ℝ)/64) ∧ t ∈ Icc 13.96875 14
                        constructor <;> constructor <;> norm_num <;> linarith
                ·
                  by_cases cut : x ≤ 0.875
                  ·
                    refine ⟨56,?_⟩
                    change x ∈ Icc ((48:ℝ)/64) ((56:ℝ)/64) ∧ t ∈ Icc 13.9375 14
                    constructor <;> constructor <;> norm_num <;> linarith
                  ·
                    refine ⟨57,?_⟩
                    change x ∈ Icc ((56:ℝ)/64) ((64:ℝ)/64) ∧ t ∈ Icc 13.9375 14
                    constructor <;> constructor <;> norm_num <;> linarith
  have numerical (i : Fin 58) (x t v a2 a3 a4 a5 c2 s2 c3 s3 c4 s4 c5 s5 : ℝ)
      (hx : x ∈ Icc ((((cells i).2.1:ℕ):ℝ)/64) ((((cells i).2.2:ℕ):ℝ)/64)) (ht : t ∈ Icc ((I (cells i).1).1) ((I (cells i).1).2))
      (hv : v ∈ Icc (reciprocal (cells i).1).1 (reciprocal (cells i).1).2)
      (ha2 : a2 ∈ Icc (amps i 0).1 (amps i 0).2)
      (hc2 : c2 ∈ Icc ((P (cells i).1 0).re-(((I (cells i).1).2-(I (cells i).1).1)/2*L 0+0.00002)) ((P (cells i).1 0).re+(((I (cells i).1).2-(I (cells i).1).1)/2*L 0+0.00002)))
      (hs2 : s2 ∈ Icc ((P (cells i).1 0).im-(((I (cells i).1).2-(I (cells i).1).1)/2*L 0+0.00002)) ((P (cells i).1 0).im+(((I (cells i).1).2-(I (cells i).1).1)/2*L 0+0.00002)))
      (ha3 : a3 ∈ Icc (amps i 1).1 (amps i 1).2)
      (hc3 : c3 ∈ Icc ((P (cells i).1 1).re-(((I (cells i).1).2-(I (cells i).1).1)/2*L 1+0.00002)) ((P (cells i).1 1).re+(((I (cells i).1).2-(I (cells i).1).1)/2*L 1+0.00002)))
      (hs3 : s3 ∈ Icc ((P (cells i).1 1).im-(((I (cells i).1).2-(I (cells i).1).1)/2*L 1+0.00002)) ((P (cells i).1 1).im+(((I (cells i).1).2-(I (cells i).1).1)/2*L 1+0.00002)))
      (ha4 : a4 ∈ Icc (amps i 2).1 (amps i 2).2)
      (hc4 : c4 ∈ Icc ((P (cells i).1 2).re-(((I (cells i).1).2-(I (cells i).1).1)/2*L 2+0.00002)) ((P (cells i).1 2).re+(((I (cells i).1).2-(I (cells i).1).1)/2*L 2+0.00002)))
      (hs4 : s4 ∈ Icc ((P (cells i).1 2).im-(((I (cells i).1).2-(I (cells i).1).1)/2*L 2+0.00002)) ((P (cells i).1 2).im+(((I (cells i).1).2-(I (cells i).1).1)/2*L 2+0.00002)))
      (ha5 : a5 ∈ Icc (amps i 3).1 (amps i 3).2)
      (hc5 : c5 ∈ Icc ((P (cells i).1 3).re-(((I (cells i).1).2-(I (cells i).1).1)/2*L 3+0.00002)) ((P (cells i).1 3).re+(((I (cells i).1).2-(I (cells i).1).1)/2*L 3+0.00002)))
      (hs5 : s5 ∈ Icc ((P (cells i).1 3).im-(((I (cells i).1).2-(I (cells i).1).1)/2*L 3+0.00002)) ((P (cells i).1 3).im+(((I (cells i).1).2-(I (cells i).1).1)/2*L 3+0.00002)))
      : 8730 ≤ 90000*(1+a2*(c2+s2)+a3*(c3+s3)+a4*(c4+s4))+a5*(
      (c5+s5)*(45000+1500*x+450000*(x-1)*v-
        (x*(x+1)*(x+2)-3*(x+1)*t^2))+
      (s5-c5)*(1500*t-450000*t*v-((3*x^2+6*x+2)*t-t^3))) := by
    let J (a : ℚ × ℚ) := Icc (a.1:ℝ) (a.2:ℝ)
    let lit (n : ℕ) : ℚ × ℚ := (n,n)
    let add (a b : ℚ × ℚ) := (a.1+b.1,a.2+b.2)
    let sub (a b : ℚ × ℚ) := (a.1-b.2,a.2-b.1)
    let mul (a b : ℚ × ℚ) :=
      (min (min (a.1*b.1) (a.2*b.1)) (min (a.1*b.2) (a.2*b.2)),
       max (max (a.1*b.1) (a.2*b.1)) (max (a.1*b.2) (a.2*b.2)))
    have constM (n : ℕ) : (n:ℝ) ∈ J (lit n) := by simp [J,lit]
    have addM {a b : ℚ × ℚ} {x y : ℝ} (h : x ∈ J a) (k : y ∈ J b) : x+y ∈ J (add a b) := by
      simpa [J,add] using And.intro (add_le_add h.1 k.1) (add_le_add h.2 k.2)
    have subM {a b : ℚ × ℚ} {x y : ℝ} (h : x ∈ J a) (k : y ∈ J b) : x-y ∈ J (sub a b) := by
      simpa [J,sub] using And.intro (sub_le_sub h.1 k.2) (sub_le_sub h.2 k.1)
    have linear (l u z b : ℝ) (h : z ∈ Icc l u) :
        min (l*b) (u*b) ≤ z*b ∧ z*b ≤ max (l*b) (u*b) := by
      by_cases hb : 0 ≤ b
      · exact ⟨(min_le_left _ _).trans (mul_le_mul_of_nonneg_right h.1 hb),
          (mul_le_mul_of_nonneg_right h.2 hb).trans (le_max_right _ _)⟩
      · exact ⟨(min_le_right _ _).trans (mul_le_mul_of_nonpos_right h.2 (le_of_not_ge hb)),
          (mul_le_mul_of_nonpos_right h.1 (le_of_not_ge hb)).trans (le_max_left _ _)⟩
    have mulM {a b : ℚ × ℚ} {x y : ℝ} (h : x ∈ J a) (k : y ∈ J b) : x*y ∈ J (mul a b) := by
      have e := linear _ _ x (b.1:ℝ) h
      have f := linear _ _ x (b.2:ℝ) h
      have g := linear _ _ y x k
      rw [mul_comm (b.1:ℝ) x,mul_comm (b.2:ℝ) x,mul_comm y x] at g
      dsimp [J,mul]
      push_cast
      exact ⟨(le_min ((min_le_left _ _).trans e.1) ((min_le_right _ _).trans f.1)).trans g.1,
        g.2.trans (max_le (e.2.trans (le_max_left _ _)) (f.2.trans (le_max_right _ _)))⟩
    let phase (u : Fin 58) (j : Fin 4) (imag : Bool) : ℚ × ℚ :=
      let k := (cells u).1
      let p := RP k j
      let c := if imag then p.2 else p.1
      let v := RI k
      let w := (v.2-v.1)/2*LQ j+0.00002
      (c-w,c+w)
    let box (u : Fin 58) : Fin 15 → ℚ × ℚ := ![
      (((cells u).2.1:ℚ)/64,((cells u).2.2:ℚ)/64),RI (cells u).1,invQ (cells u).1,
      ampsQ u 0,ampsQ u 1,ampsQ u 2,ampsQ u 3,phase u 0 false,phase u 0 true,
      phase u 1 false,phase u 1 true,phase u 2 false,phase u 2 true,phase u 3 false,phase u 3 true]
    let poly (vs : Fin 15 → ℚ × ℚ) := (add (mul (lit 90000) (add (add (add (lit 1) (mul (vs 3) (add (vs 7) (vs 8)))) (mul (vs 4) (add (vs 9) (vs 10)))) (mul (vs 5) (add (vs 11) (vs 12))))) (mul (vs 6) (add (mul (add (vs 13) (vs 14)) (sub (add (add (lit 45000) (mul (lit 1500) (vs 0))) (mul (mul (lit 450000) (sub (vs 0) (lit 1))) (vs 2))) (sub (mul (mul (vs 0) (add (vs 0) (lit 1))) (add (vs 0) (lit 2))) (mul (mul (lit 3) (add (vs 0) (lit 1))) (mul (vs 1) (vs 1)))))) (mul (sub (vs 14) (vs 13)) (sub (sub (mul (lit 1500) (vs 1)) (mul (mul (lit 450000) (vs 1)) (vs 2))) (sub (mul (add (add (mul (lit 3) (mul (vs 0) (vs 0))) (mul (lit 6) (vs 0))) (lit 2)) (vs 1)) (mul (mul (vs 1) (vs 1)) (vs 1))))))))
    have verified : ∀ u, (8730:ℚ) ≤ (poly (box u)).1 := by decide +kernel
    have lc (j : Fin 4) : (LQ j:ℝ) = L j := by fin_cases j <;> rfl
    have Hx : x ∈ J (box i 0) := by
      simpa [J,box] using hx
    have Ht : t ∈ J (box i 1) := by
      exact ht
    have Hv : v ∈ J (box i 2) := by
      exact hv
    have Ha2 : a2 ∈ J (box i 3) := by
      exact ha2
    have Ha3 : a3 ∈ J (box i 4) := by
      exact ha3
    have Ha4 : a4 ∈ J (box i 5) := by
      exact ha4
    have Ha5 : a5 ∈ J (box i 6) := by
      exact ha5
    have Hc2 : c2 ∈ J (box i 7) := by
      simpa [J,box,phase,I,P,Rat.cast_ofScientific,lc] using hc2
    have Hs2 : s2 ∈ J (box i 8) := by
      simpa [J,box,phase,I,P,Rat.cast_ofScientific,lc] using hs2
    have Hc3 : c3 ∈ J (box i 9) := by
      simpa [J,box,phase,I,P,Rat.cast_ofScientific,lc] using hc3
    have Hs3 : s3 ∈ J (box i 10) := by
      simpa [J,box,phase,I,P,Rat.cast_ofScientific,lc] using hs3
    have Hc4 : c4 ∈ J (box i 11) := by
      simpa [J,box,phase,I,P,Rat.cast_ofScientific,lc] using hc4
    have Hs4 : s4 ∈ J (box i 12) := by
      simpa [J,box,phase,I,P,Rat.cast_ofScientific,lc] using hs4
    have Hc5 : c5 ∈ J (box i 13) := by
      simpa [J,box,phase,I,P,Rat.cast_ofScientific,lc] using hc5
    have Hs5 : s5 ∈ J (box i 14) := by
      simpa [J,box,phase,I,P,Rat.cast_ofScientific,lc] using hs5
    have bound := (addM (mulM (constM 90000) (addM (addM (addM (constM 1) (mulM Ha2 (addM Hc2 Hs2))) (mulM Ha3 (addM Hc3 Hs3))) (mulM Ha4 (addM Hc4 Hs4)))) (mulM Ha5 (addM (mulM (addM Hc5 Hs5) (subM (addM (addM (constM 45000) (mulM (constM 1500) Hx)) (mulM (mulM (constM 450000) (subM Hx (constM 1))) Hv)) (subM (mulM (mulM Hx (addM Hx (constM 1))) (addM Hx (constM 2))) (mulM (mulM (constM 3) (addM Hx (constM 1))) (mulM Ht Ht))))) (mulM (subM Hs5 Hc5) (subM (subM (mulM (constM 1500) Ht) (mulM (mulM (constM 450000) Ht) Hv)) (subM (mulM (addM (addM (mulM (constM 3) (mulM Hx Hx)) (mulM (constM 6) Hx)) (constM 2)) Ht) (mulM (mulM Ht Ht) Ht)))))))
    have lower := (Rat.cast_le (K := ℝ)).mpr (verified i)
    have num := lower.trans (show ((poly (box i)).1:ℝ) ≤ _ from bound.1)
    simpa only [Rat.cast_ofNat,Rat.cast_one,Nat.cast_ofNat,Nat.cast_one,pow_zero,pow_succ,one_mul,mul_one] using num
  have invTest (k : Fin 30) :
      0 ≤ (reciprocal k).1 ∧ 0 ≤ (reciprocal k).2 ∧ 0 ≤ (I k).1 ∧
      (reciprocal k).1*(0.25+(I k).2^2) ≤ 1 ∧
      1 ≤ (reciprocal k).2*(I k).1^2 := by
    have qtest : ∀ k : Fin 30, 0 ≤ (invQ k).1 ∧ 0 ≤ (invQ k).2 ∧ 0 ≤ (RI k).1 ∧
        (invQ k).1*(0.25+(RI k).2^2) ≤ 1 ∧ 1 ≤ (invQ k).2*(RI k).1^2 := by decide +kernel
    obtain ⟨h1,h2,h3,h4,h5⟩ := qtest k
    dsimp only [reciprocal,I]
    refine ⟨by exact_mod_cast h1,by exact_mod_cast h2,by exact_mod_cast h3,?_,?_⟩
    · have H := (Rat.cast_le (K := ℝ)).mpr h4
      push_cast at H
      simpa only [Rat.cast_ofScientific] using H
    · exact_mod_cast h5
  have invOk (i : Fin 58) (x t : ℝ) (hx : x ∈ Icc 0.5 1)
      (ht : t ∈ Icc (I (cells i).1).1 (I (cells i).1).2)
      (hD : 0 < (x-1)^2+t^2) : 1/((x-1)^2+t^2) ∈ Icc (reciprocal (cells i).1).1 (reciprocal (cells i).1).2 := by
    obtain ⟨ha,hb,hl,hlo,hhi⟩ := invTest (cells i).1
    have ht0 := hl.trans ht.1
    have hm : (x-1)^2 ≤ 0.25 := by nlinarith [mul_nonneg (sub_nonneg.mpr hx.1) (by linarith [hx.2] : 0 ≤ 1.5-x)]
    have hu := sq_le_sq₀ ht0 (ht0.trans ht.2) |>.mpr ht.2
    have hlow := sq_le_sq₀ hl ht0 |>.mpr ht.1
    constructor
    · apply (le_div_iff₀ hD).mpr
      exact (mul_le_mul_of_nonneg_left (add_le_add hm hu) ha).trans hlo
    · apply (div_le_iff₀ hD).mpr
      exact hhi.trans (mul_le_mul_of_nonneg_left (by linarith only [hlow,sq_nonneg (x-1)]) hb)
  have ampOk (i : Fin 58) (j : Fin 4) (x : ℝ)
      (hx : x ∈ Icc ((((cells i).2.1:ℕ):ℝ)/64) ((((cells i).2.2:ℕ):ℝ)/64)) :
      (↑(j.val+2:ℕ):ℝ)^(-x) ∈ Icc (amps i j).1 (amps i j).2 := by
    let xl : Fin 21 → ℕ × ℕ := ![(32, 33), (32, 34), (32, 36), (32, 40), (32, 48), (32, 64), (33, 34), (34, 35), (34, 36), (35, 36), (36, 38), (36, 40), (38, 40), (40, 42), (40, 44), (40, 48), (42, 44), (44, 48), (48, 56), (48, 64), (56, 64)]
    let azQ : Fin 21 → Fin 4 → ℚ × ℚ :=
      ![![(0.699489, 0.707107), (0.567524, 0.577351), (0.489286, 0.5), (0.436107, 0.447214)],
    ![(0.691954, 0.707107), (0.557865, 0.577351), (0.478801, 0.5), (0.425277, 0.447214)],
    ![(0.677127, 0.707107), (0.539037, 0.577351), (0.458502, 0.5), (0.404416, 0.447214)],
    ![(0.648419, 0.707107), (0.503267, 0.577351), (0.420448, 0.5), (0.365715, 0.447214)],
    ![(0.594603, 0.707107), (0.438691, 0.577351), (0.353553, 0.5), (0.299069, 0.447214)],
    ![(0.5, 0.707107), (0.333333, 0.577351), (0.25, 0.5), (0.2, 0.447214)],
    ![(0.691954, 0.69949), (0.557865, 0.567525), (0.478801, 0.489287), (0.425277, 0.436108)],
    ![(0.684501, 0.691955), (0.54837, 0.557866), (0.468541, 0.478802), (0.414715, 0.425278)],
    ![(0.677127, 0.691955), (0.539037, 0.557866), (0.458502, 0.478802), (0.404416, 0.425278)],
    ![(0.677127, 0.684502), (0.539037, 0.548371), (0.458502, 0.468542), (0.404416, 0.414716)],
    ![(0.662618, 0.677128), (0.520845, 0.539038), (0.439063, 0.458503), (0.384579, 0.404417)],
    ![(0.648419, 0.677128), (0.503267, 0.539038), (0.420448, 0.458503), (0.365715, 0.404417)],
    ![(0.648419, 0.662619), (0.503267, 0.520846), (0.420448, 0.439064), (0.365715, 0.38458)],
    ![(0.634525, 0.64842), (0.486283, 0.503268), (0.402622, 0.420449), (0.347777, 0.365716)],
    ![(0.620928, 0.64842), (0.469871, 0.503268), (0.385552, 0.420449), (0.330718, 0.365716)],
    ![(0.594603, 0.64842), (0.438691, 0.503268), (0.353553, 0.420449), (0.299069, 0.365716)],
    ![(0.620928, 0.634526), (0.469871, 0.486284), (0.385552, 0.402623), (0.330718, 0.347778)],
    ![(0.594603, 0.620929), (0.438691, 0.469872), (0.353553, 0.385553), (0.299069, 0.330719)],
    ![(0.545253, 0.594604), (0.3824, 0.438692), (0.297301, 0.353554), (0.244568, 0.29907)],
    ![(0.5, 0.594604), (0.333333, 0.438692), (0.25, 0.353554), (0.2, 0.29907)],
    ![(0.5, 0.545254), (0.333333, 0.382401), (0.25, 0.297302), (0.2, 0.244569)]]
    let az (u : Fin 21) (v : Fin 4) : ℝ × ℝ := ((azQ u v).1,(azQ u v).2)
    let xi : Fin 58 → Fin 21 := ![5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 4, 19, 4, 3, 15, 19, 3, 15, 3, 2, 11, 15, 19, 19, 2, 11, 1, 8, 11, 15, 15, 1, 1, 8, 8, 10, 12, 0, 6, 0, 0, 6, 6, 8, 7, 9, 10, 10, 12, 14, 17, 13, 16, 17, 18, 20, 18, 20]
    have matchX (k : Fin 58) : (cells k).2=xl (xi k) ∧ amps k=az (xi k) := by
      fin_cases k <;> exact ⟨rfl,rfl⟩
    have result (k : Fin 21) (j : Fin 4) (x : ℝ)
        (h : x ∈ Icc (((xl k).1:ℝ)/64) (((xl k).2:ℝ)/64)) :
        ((j.val+2:ℕ):ℝ)^(-x) ∈ Icc (az k j).1 (az k j).2 := by
      apply zeta_amplitude_cell (i := (xl k).1) (j := (xl k).2) (by omega) h.1 h.2
      all_goals
        have qtest : ∀ (u : Fin 21) (v : Fin 4), 0 ≤ (azQ u v).1 ∧ 0 ≤ (azQ u v).2 ∧
            (azQ u v).1^64*((v.val+2:ℕ):ℚ)^(xl u).2 ≤ 1 ∧
            1 ≤ (azQ u v).2^64*((v.val+2:ℕ):ℚ)^(xl u).1 := by decide +kernel
        obtain ⟨h1,h2,h3,h4⟩ := qtest k j
        dsimp only [az]
        first | exact_mod_cast h1 | exact_mod_cast h2 | exact_mod_cast h3 | exact_mod_cast h4
    rw [(matchX i).2]
    rw [(matchX i).1] at hx
    exact result (xi i) j x hx
  let x := s.re
  let t := s.im
  obtain ⟨i,hx,ht⟩ := cover x t (by dsimp [x]; linarith) hr' hi hi'
  let v := 1/((x-1)^2+t^2)
  have himpos : 0 < s.im := by linarith
  have hD : 0 < (x-1)^2+t^2 := by dsimp [t]; positivity
  have hv := invOk i x t ⟨by dsimp [x]; linarith,hr'⟩ ht hD
  have amps_ok (j : Fin 4) := ampOk i j x hx
  let angle (n : ℕ) := t*Real.log (n:ℝ)
  let amp (n : ℕ) := (n:ℝ)^(-x)
  have h2 := zeta_five_interval_phases_aux (i := (cells i).1) 0 t ht
  have h3 := zeta_five_interval_phases_aux (i := (cells i).1) 1 t ht
  have h4 := zeta_five_interval_phases_aux (i := (cells i).1) 2 t ht
  have h5 := zeta_five_interval_phases_aux (i := (cells i).1) 3 t ht
  have hnum := numerical i x t v (amp 2) (amp 3) (amp 4) (amp 5)
    (Real.cos (angle 2)) (Real.sin (angle 2)) (Real.cos (angle 3)) (Real.sin (angle 3))
    (Real.cos (angle 4)) (Real.sin (angle 4)) (Real.cos (angle 5)) (Real.sin (angle 5))
    hx ht hv (amps_ok 0) h2.1 h2.2 (amps_ok 1) h3.1 h3.2 (amps_ok 2) h4.1 h4.2 (amps_ok 3) h5.1 h5.2
  let F := 5/(s-1)+1/2+s/60-s*(s+1)*(s+2)/90000
  have hre : F.re = 0.5+x/60+5*(x-1)*v-(x*(x+1)*(x+2)-3*(x+1)*t^2)/90000 := by
    dsimp [F,x,t,v]
    norm_num [div_re,mul_re,mul_im,add_re,add_im,sub_re,sub_im,Complex.normSq_apply]
    ring
  have him : F.im = t/60-5*t*v-((3*x^2+6*x+2)*t-t^3)/90000 := by
    dsimp [F,x,t,v]
    norm_num [div_im,mul_re,mul_im,add_re,add_im,sub_re,sub_im,Complex.normSq_apply]
    ring
  have trig (n : ℕ) (hn : 0<n) :
      ((n:ℂ)^(-s)).re = amp n*Real.cos (angle n) ∧ ((n:ℂ)^(-s)).im = -amp n*Real.sin (angle n) := by
    have hpos : 0<(n:ℝ) := by exact_mod_cast hn
    rw [← Complex.ofReal_natCast,Complex.cpow_def_of_ne_zero (by exact_mod_cast hn.ne'),
      ← Complex.ofReal_log hpos.le,Complex.exp_re,Complex.exp_im]
    simp only [mul_re,mul_im,ofReal_re,ofReal_im,neg_re,neg_im,zero_mul,sub_zero,add_zero]
    dsimp [amp,angle,x,t]
    rw [Real.rpow_def_of_pos hpos]
    simp only [mul_neg,Real.cos_neg,Real.sin_neg]
    constructor <;> congr 1 <;> ring
  let M := 1+(2:ℂ)^(-s)+(3:ℂ)^(-s)+(4:ℂ)^(-s)+(5:ℂ)^(-s)*F
  change 0.097 ≤ M.re-M.im
  have h₂ := trig 2 (by decide)
  have h₃ := trig 3 (by decide)
  have h₄ := trig 4 (by decide)
  have h₅ := trig 5 (by decide)
  norm_num only [Nat.cast_ofNat] at h₂ h₃ h₄ h₅
  dsimp only [M]
  simp only [add_re,add_im,one_re,one_im,mul_re,mul_im,h₂.1,h₂.2,h₃.1,h₃.2,h₄.1,h₄.2,h₅.1,h₅.2,hre,him]
  linarith only [hnum]

private theorem zeta_right_ten_fourteen_nonzero (s : ℂ) (hr : 1/2 ≤ s.re) (hr' : s.re ≤ 1)
    (hl : 10 ≤ s.im) (hu : s.im ≤ 14) : riemannZeta s ≠ 0 := by
  have hs0 : s ≠ 0 := by intro h; norm_num [h] at hl
  have hs1 : s ≠ 1 := by intro h; norm_num [h] at hl
  apply riemannZeta_ne_zero_of_EM4N_main_gt (N := 5) (by decide) s (by linarith) hs1
  have hnorm (k : ℕ) (hk : k ≤ 3) : ‖s+k‖ ≤ 14.6 := by
    have hkr : (k:ℝ) ∈ Icc 0 3 := ⟨Nat.cast_nonneg _,by exact_mod_cast hk⟩
    apply (sq_le_sq₀ (norm_nonneg _) (by norm_num : (0:ℝ)≤14.6)).mp
    rw [Complex.sq_norm,Complex.normSq_apply]
    simp only [add_re,add_im,natCast_re,natCast_im,add_zero]
    nlinarith [mul_nonneg (show 0≤4-(s.re+k) by linarith [hkr.2])
      (show 0≤4+(s.re+k) by linarith [hkr.1]),mul_nonneg (sub_nonneg.mpr hu) (show 0≤14+s.im by linarith)]
  have h0 : ‖s‖ ≤ 14.6 := by simpa using hnorm 0 (by decide)
  have h1 : ‖s+1‖ ≤ 14.6 := by simpa using hnorm 1 (by decide)
  have h2 : ‖s+2‖ ≤ 14.6 := by simpa using hnorm 2 (by decide)
  have h3 : ‖s+3‖ ≤ 14.6 := by simpa using hnorm 3 (by decide)
  have hrpow : (5:ℝ)^(-s.re-3) ≤ 0.0036 := by
    refine (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ)≤5)
      (show -s.re-3 ≤ -(1/2:ℝ)-3 by linarith)).trans ?_
    rw [Real.rpow_sub (by norm_num),Real.rpow_neg (by norm_num),←Real.sqrt_eq_rpow]
    norm_num
    have hs := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 5)
    have hpos : 0 < Real.sqrt 5 := Real.sqrt_pos.mpr (by norm_num)
    have hh : (Real.sqrt 5)⁻¹ ≤ 0.45 := by
      apply (inv_le_comm₀ hpos (by norm_num)).2
      nlinarith
    linarith
  have hrem : ‖s‖ * ‖s+1‖ * ‖s+2‖ * ‖s+3‖ * (5:ℝ)^(-s.re-3)/(720*(s.re+3)) < 0.065 := by
    have hN : ‖s‖ * ‖s+1‖ * ‖s+2‖ * ‖s+3‖ * (5:ℝ)^(-s.re-3) ≤
        14.6*14.6*14.6*14.6*0.0036 := by gcongr
    apply (div_lt_iff₀ (by linarith)).mpr
    linarith only [hN,hr]
  let F := 5/(s-1)+1/2+s/60-s*(s+1)*(s+2)/90000
  let M := 1+(2:ℂ)^(-s)+(3:ℂ)^(-s)+(4:ℂ)^(-s)+(5:ℂ)^(-s)*F
  have hm : 0.065 ≤ ‖M‖ := by
    have h := zeta_five_rectangle_projection s hr hr' hl hu
    change 0.097 ≤ M.re-M.im at h
    have hsq : ‖M‖^2=M.re^2+M.im^2 := by rw [Complex.sq_norm,Complex.normSq_apply]; ring
    by_contra! hh
    nlinarith [sq_nonneg (M.re+M.im),mul_nonneg (sub_nonneg.mpr h) (show 0≤M.re-M.im+0.097 by linarith),norm_nonneg M]
  refine hrem.trans_le (hm.trans_eq ?_)
  congr 1
  have hs : (∑ n ∈ Finset.range (5+1), 1/(n:ℂ)^s) =
      1 + (2:ℂ)^(-s) + (3:ℂ)^(-s) + (4:ℂ)^(-s) + (5:ℂ)^(-s) := by
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.cast_zero, Nat.cast_one,
      Nat.cast_ofNat, Complex.zero_cpow hs0, Complex.one_cpow, Complex.cpow_neg, one_div,
      zero_add, inv_zero, inv_one]
  rw [hs]
  norm_num only [Nat.cast_ofNat]
  rw [show (5:ℂ)^(1-s) = 5*(5:ℂ)^(-s) by
      rw [sub_eq_add_neg, Complex.cpow_add _ _ (by norm_num), Complex.cpow_one],
    Complex.cpow_sub _ 1 (by norm_num : (5:ℂ) ≠ 0), Complex.cpow_one,
    Complex.cpow_sub _ 3 (by norm_num : (5:ℂ) ≠ 0), Complex.cpow_ofNat]
  dsimp only [M,F]
  ring



private theorem zeta_zero_conj_aux {ρ : ℂ} (hz : riemannZeta ρ = 0) : riemannZeta (conj ρ) = 0 := by
  rw [riemannZeta_conj, hz, map_zero]

private theorem zeta_zero_one_sub_aux {ρ : ℂ} (hz : riemannZeta ρ = 0) (h0 : 0 < ρ.re) (h1 : ρ.re < 1) :
    riemannZeta (1 - ρ) = 0 := by
  have hs : ∀ n : ℕ, ρ ≠ -n := by
    intro n h
    have hre := congrArg Complex.re h
    simp only [neg_re, natCast_re] at hre
    have : (0 : ℝ) ≤ n := n.cast_nonneg
    linarith
  have hs' : ρ ≠ 1 := by
    intro h
    rw [h, one_re] at h1
    exact lt_irrefl _ h1
  rw [riemannZeta_one_sub hs hs', hz, mul_zero]

private theorem zeta_reflect_zero {ρ : ℂ} (hz : riemannZeta ρ = 0) (h0 : 0 < ρ.re) (h1 : ρ.re < 1) :
    riemannZeta (1 - conj ρ) = 0 ∧ 0 < (1 - conj ρ).re ∧ (1 - conj ρ).re < 1 ∧ (1 - conj ρ).im = ρ.im := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact zeta_zero_one_sub_aux (zeta_zero_conj_aux hz) (by simpa using h0) (by simpa using h1)
  · simp only [sub_re, one_re, conj_re]; linarith
  · simp only [sub_re, one_re, conj_re]; linarith
  · simp only [sub_im, one_im, conj_im]; ring

private theorem zeta_zero_above_four_below_ten (z : ℂ) (hz : riemannZeta z = 0)
    (h0 : 0 < z.re) (h1 : z.re < 1) (h4 : 4 < z.im) (h10 : z.im ≤ 10) : False := by
  have hright : ∀ u : ℂ, riemannZeta u = 0 → 0 < u.re → u.re < 1 → 1/2 ≤ u.re →
      4 < u.im → u.im ≤ 10 → False := by
    intro u hu hu0 hu1 hur hu4 hu10
    by_cases h6 : u.im ≤ 6
    · exact riemannZeta_ne_zero_four_six u hu0 hu1 hu4 h6 hu
    by_cases h75 : u.im ≤ 15/2
    · exact riemannZeta_ne_zero_six_seven_half u hu0 hu1 (not_le.mp h6) h75 hu
    · exact riemannZeta_ne_zero_right_half_seven_half_ten hur hu1 (not_le.mp h75) hu10 hu
  by_cases hr : 1/2 ≤ z.re
  · exact hright z hz h0 h1 hr h4 h10
  · obtain ⟨hz', h0', h1', him'⟩ := zeta_reflect_zero hz h0 h1
    have hzr : z.re < 1 / 2 := not_le.mp hr
    exact hright (1 - conj z) hz' h0' h1' (by simp only [sub_re, one_re, conj_re]; linarith)
      (by rw [him']; exact h4) (by rw [him']; exact h10)

private theorem zeta_zero_ten_fourteen (z : ℂ) (hz : riemannZeta z = 0)
    (h0 : 0 < z.re) (h1 : z.re < 1) (h10 : 10 ≤ z.im) (h14 : z.im ≤ 14) : False := by
  have hright : ∀ u : ℂ, riemannZeta u = 0 → 0 < u.re → u.re < 1 → 1/2 ≤ u.re →
      10 ≤ u.im → u.im ≤ 14 → False := by
    intro u hu hu0 hu1 hur hu10 hu14
    exact zeta_right_ten_fourteen_nonzero u hur (le_of_lt hu1) hu10 hu14 hu
  by_cases hr : 1/2 ≤ z.re
  · exact hright z hz h0 h1 hr h10 h14
  · obtain ⟨hz', h0', h1', him'⟩ := zeta_reflect_zero hz h0 h1
    have hzr : z.re < 1 / 2 := not_le.mp hr
    exact hright (1 - conj z) hz' h0' h1' (by simp only [sub_re, one_re, conj_re]; linarith)
      (by rw [him']; exact h10) (by rw [him']; exact h14)

/-- LEAF: Helfgott arXiv 1305.2897v4 Section 4.6 page 56, Platt's verification [Pla11], and the
first zero tables of `ζ`, Gram 1903 and Backlund 1914: no zero of `ζ` in the open strip has
ordinate in `(4, 14]`; the first ordinate is `14.1347…`. Class HARD: a certified zero free
rectangle, many term Euler Maclaurin with certified enclosures of `Σ n^(-s)`. -/
theorem zeta_zero_free_four_fourteen (ρ : ℂ) (h0 : riemannZeta ρ = 0) (hre0 : 0 < ρ.re)
    (hre1 : ρ.re < 1) (him : 4 < ρ.im) : 14 < ρ.im := by
  by_contra h14
  rw [not_lt] at h14
  by_cases h10 : ρ.im ≤ 10
  · exact zeta_zero_above_four_below_ten ρ h0 hre0 hre1 him h10
  · exact zeta_zero_ten_fourteen ρ h0 hre0 hre1 (le_of_lt (not_le.mp h10)) h14

/-- `card1_zeta_zero_free_below_fourteen`, exactly its statement, from the proved range
`(1, 4]` and the HARD leaf on `(4, 14]`. -/
theorem card1_zeta_zero_free_below_fourteen_split (ρ : ℂ) (h0 : riemannZeta ρ = 0)
    (hre0 : 0 < ρ.re) (hre1 : ρ.re < 1) (him1 : 1 < ρ.im) : 14 < ρ.im := by
  by_cases h4 : ρ.im ≤ 4
  · exact absurd h0 (riemannZeta_ne_zero_one_four ρ hre0 hre1 him1 h4)
  · exact zeta_zero_free_four_fourteen ρ h0 hre0 hre1 (not_le.mp h4)

end LeanLab.HelfgottMajor.Feed1122ZetaEM4
