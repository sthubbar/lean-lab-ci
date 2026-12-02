import LeanLab.ExceptionalSet.KarLemma5Complex753
import Mathlib.NumberTheory.ZetaValues

/-! The uniform zeta truncation estimate of Karacuba Lemma 5.
AI wrote the Lean code. -/

namespace LeanLab.ExceptionalSet.Task753

open Complex MeasureTheory Set intervalIntegral AddCircle Filter
open scoped Topology

/-- Integration by parts for a complex power times an exponential.
The logarithmic derivative stays a positive distance from zero. -/
private theorem norm_integral_cpow_exp_le {a b δ A μ : ℝ} {z : ℂ}
    (ha : 0 < a) (hab : a ≤ b) (hδ : 0 < δ) (hz : z.re < 0)
    (hA : ‖z‖ ≤ A * a)
    (hspeed : ∀ x ∈ Icc a b, δ ≤ ‖(μ : ℂ) * I + z / (x : ℂ)‖) :
    ‖∫ x in a..b, (x : ℂ) ^ z * cexp ((μ : ℂ) * I * x)‖ ≤
      (2 / δ + A / δ ^ 2) * a ^ z.re := by
  let E (x : ℝ) : ℂ := cexp ((μ : ℂ) * I * x)
  let W (x : ℝ) : ℂ := (x : ℂ) ^ z * E x
  let v (x : ℝ) : ℂ := (μ : ℂ) * I + z / (x : ℂ)
  let R (x : ℝ) : ℂ := W x / v x
  let G (x : ℝ) : ℂ := W x * (z / (x : ℂ) ^ 2) / (v x) ^ 2
  have hxpos (x : ℝ) (hx : x ∈ Icc a b) : 0 < x := ha.trans_le hx.1
  have hv0 (x : ℝ) (hx : x ∈ Icc a b) : v x ≠ 0 := by
    exact norm_pos_iff.mp (hδ.trans_le (hspeed x hx))
  have hz0 : z ≠ 0 := by rintro rfl; simp at hz
  have hW (x : ℝ) (hx : x ∈ Icc a b) : HasDerivAt W (v x * W x) x := by
    have hx0 := hxpos x hx
    have hc0 : (x : ℂ) ≠ 0 := ofReal_ne_zero.mpr hx0.ne'
    have hE : HasDerivAt E ((((μ : ℂ) * I) * E x)) x := by
      have hc : HasDerivAt (fun y : ℝ => (y : ℂ)) (1 : ℂ) x :=
        Complex.ofRealCLM.hasDerivAt
      simpa [E, mul_comm] using (hc.const_mul ((μ : ℂ) * I)).cexp
    convert (hasDerivAt_ofReal_cpow_const hx0.ne' hz0).mul hE using 1
    dsimp only [W, v]
    rw [cpow_sub _ _ hc0, cpow_one]
    ring
  have hv (x : ℝ) (hx : x ∈ Icc a b) :
      HasDerivAt v (-(z / (x : ℂ) ^ 2)) x := by
    have hc : HasDerivAt (fun y : ℝ => (y : ℂ)) (1 : ℂ) x :=
      Complex.ofRealCLM.hasDerivAt
    have hd := (hasDerivAt_const x z).div hc (ofReal_ne_zero.mpr (hxpos x hx).ne')
    simpa [v, neg_div] using hd.const_add ((μ : ℂ) * I)
  have hR (x : ℝ) (hx : x ∈ uIcc a b) : HasDerivAt R (W x + G x) x := by
    rw [uIcc_of_le hab] at hx
    unfold R
    convert (hW x hx).div (hv x hx) (hv0 x hx) using 1
    dsimp only [G]
    field_simp [hv0 x hx]
    ring
  have hWcont : ContinuousOn W (uIcc a b) := by
    rw [uIcc_of_le hab]
    exact fun x hx => (hW x hx).continuousAt.continuousWithinAt
  have hvcont : ContinuousOn v (uIcc a b) := by
    rw [uIcc_of_le hab]
    exact fun x hx => (hv x hx).continuousAt.continuousWithinAt
  have hp : ContinuousOn (fun x : ℝ => (x : ℂ) ^ 2) (uIcc a b) := by fun_prop
  have hGcont : ContinuousOn G (uIcc a b) := by
    apply (hWcont.mul (continuousOn_const.div hp ?_)).div (hvcont.pow 2)
    · intro x hx
      rw [uIcc_of_le hab] at hx
      exact pow_ne_zero _ (hv0 x hx)
    · intro x hx
      rw [uIcc_of_le hab] at hx
      exact pow_ne_zero _ (ofReal_ne_zero.mpr (hxpos x hx).ne')
  have hWi := hWcont.intervalIntegrable (μ := volume)
  have hGi := hGcont.intervalIntegrable (μ := volume)
  have heq := integral_eq_sub_of_hasDerivAt hR (hWi.add hGi)
  rw [integral_add hWi hGi] at heq
  have hWnorm (x : ℝ) (hx : x ∈ Icc a b) : ‖W x‖ = x ^ z.re := by
    have he : ‖E x‖ = 1 := by simp [E, Complex.norm_exp]
    dsimp only [W]
    rw [norm_mul, he, mul_one, norm_cpow_eq_rpow_re_of_pos (hxpos x hx)]
  have hRnorm (x : ℝ) (hx : x ∈ Icc a b) : ‖R x‖ ≤ a ^ z.re / δ := by
    rw [show R x = W x / v x from rfl, norm_div, hWnorm x hx]
    exact div_le_div₀ (by positivity) (Real.rpow_le_rpow_of_nonpos ha hx.1 hz.le) hδ
      (hspeed x hx)
  have hGnorm (x : ℝ) (hx : x ∈ Icc a b) :
      ‖G x‖ ≤ (‖z‖ / δ ^ 2) * x ^ (z.re - 2) := by
    have hx0 := hxpos x hx
    dsimp only [G]
    rw [norm_div, norm_mul, norm_div, norm_pow, norm_pow,
      hWnorm x hx, Complex.norm_of_nonneg hx0.le]
    refine (div_le_div_of_nonneg_left (by positivity) (by positivity)
      (pow_le_pow_left₀ hδ.le (hspeed x hx) 2)).trans_eq ?_
    rw [Real.rpow_sub hx0, Real.rpow_two]
    ring
  have hmajor : IntegrableOn (fun x : ℝ => (‖z‖ / δ ^ 2) * x ^ (z.re - 2)) (Ioi a) :=
    (integrableOn_Ioi_rpow_of_lt (by linarith) ha).const_mul _
  have hGi' : ‖∫ x in a..b, G x‖ ≤ (‖z‖ / δ ^ 2) * (a ^ (z.re - 1) / (1 - z.re)) := by
    rw [integral_of_le hab]
    calc
      _ ≤ ∫ x in Ioc a b, ‖G x‖ := norm_integral_le_integral_norm G
      _ ≤ ∫ x in Ioc a b, (‖z‖ / δ ^ 2) * x ^ (z.re - 2) := by
        apply setIntegral_mono_on (hGi.norm.1) (hmajor.mono_set Ioc_subset_Ioi_self)
          measurableSet_Ioc
        intro x hx
        exact hGnorm x ⟨hx.1.le, hx.2⟩
      _ ≤ ∫ x in Ioi a, (‖z‖ / δ ^ 2) * x ^ (z.re - 2) :=
        setIntegral_mono_set hmajor
          ((ae_restrict_mem measurableSet_Ioi).mono fun x hx =>
            mul_nonneg (by positivity) (Real.rpow_nonneg (ha.trans hx).le _))
          (Filter.Eventually.of_forall Ioc_subset_Ioi_self)
      _ = _ := by
        rw [MeasureTheory.integral_const_mul, integral_Ioi_rpow_of_lt (by linarith) ha]
        rw [show z.re - 2 + 1 = z.re - 1 by ring]
        rw [show z.re - 1 = -(1 - z.re) by ring, neg_div_neg_eq]
  have hGi'' : ‖∫ x in a..b, G x‖ ≤ (A / δ ^ 2) * a ^ z.re := by
    refine hGi'.trans ?_
    have hβ : 0 < a ^ (z.re - 1) := Real.rpow_pos_of_pos ha _
    have hA0 : 0 ≤ A := by nlinarith [norm_nonneg z]
    have hfirst : a ^ (z.re - 1) / (1 - z.re) ≤ a ^ (z.re - 1) :=
      div_le_self hβ.le (by linarith)
    calc
      _ ≤ (‖z‖ / δ ^ 2) * a ^ (z.re - 1) := mul_le_mul_of_nonneg_left hfirst (by positivity)
      _ ≤ (A * a / δ ^ 2) * a ^ (z.re - 1) :=
        mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hA (by positivity)) hβ.le
      _ = _ := by
        rw [Real.rpow_sub ha, Real.rpow_one]
        field_simp
  change ‖∫ x in a..b, W x‖ ≤ _
  rw [eq_sub_of_add_eq heq]
  refine (norm_sub_le _ _).trans ?_
  have hends := (norm_sub_le (R b) (R a)).trans
      (add_le_add (hRnorm b ⟨hab, le_rfl⟩) (hRnorm a ⟨le_rfl, hab⟩))
  calc
    _ ≤ _ := add_le_add hends hGi''
    _ = _ := by ring

open AddCircle

/-- Integer Fourier modes are unchanged by removing the integer part. -/
private theorem exp_two_pi_I_fract (n : ℤ) (y : ℝ) :
    Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (n : ℂ) * ((Int.fract y : ℝ) : ℂ))
      = Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (n : ℂ) * (y : ℂ)) := by
  have hfloor : ((Int.fract y : ℝ) + ((⌊y⌋ : ℤ) : ℝ)) = y := Int.fract_add_floor y
  have hy : (y : ℂ) = ((Int.fract y : ℝ) : ℂ) + ((⌊y⌋ : ℤ) : ℂ) := by
    calc (y : ℂ) = (((Int.fract y : ℝ) + ((⌊y⌋ : ℤ) : ℝ) : ℝ) : ℂ) := by rw [hfloor]
      _ = ((Int.fract y : ℝ) : ℂ) + ((⌊y⌋ : ℤ) : ℂ) := by push_cast; ring
  rw [hy]
  have hsplit : 2 * (Real.pi : ℂ) * Complex.I * (n : ℂ)
        * (((Int.fract y : ℝ) : ℂ) + ((⌊y⌋ : ℤ) : ℂ))
      = 2 * (Real.pi : ℂ) * Complex.I * (n : ℂ) * ((Int.fract y : ℝ) : ℂ)
        + ((n * ⌊y⌋ : ℤ) : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by
    push_cast; ring
  rw [hsplit, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

/-- The absolutely convergent Fourier expansion of the second Bernoulli function. -/
private theorem B2_fourier_tsum (y : ℝ) :
    (∑' n : ℤ, (1 / (n : ℂ) ^ 2) *
        Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (n : ℂ) * (y : ℂ)))
      = 2 * (Real.pi : ℂ) ^ 2 * ((bernoulliFun 2 (Int.fract y) : ℝ) : ℂ) := by
  have hx : Int.fract y ∈ Set.Icc (0:ℝ) 1 :=
    ⟨Int.fract_nonneg y, le_of_lt (Int.fract_lt_one y)⟩
  have h := hasSum_one_div_pow_mul_fourier_mul_bernoulliFun (k := 2) (by norm_num) hx
  have hval : (-(2 * (Real.pi : ℂ) * Complex.I) ^ 2 / ((Nat.factorial 2 : ℕ) : ℂ))
        * ((bernoulliFun 2 (Int.fract y) : ℝ) : ℂ)
      = 2 * (Real.pi : ℂ) ^ 2 * ((bernoulliFun 2 (Int.fract y) : ℝ) : ℂ) := by
    have h2 : ((Nat.factorial 2 : ℕ) : ℂ) = 2 := by norm_num
    have hsq : (2 * (Real.pi : ℂ) * Complex.I) ^ 2 = -(4 * (Real.pi : ℂ) ^ 2) := by
      linear_combination (4 * (Real.pi : ℂ) ^ 2) * Complex.I_mul_I
    rw [h2, hsq]
    ring
  rw [← hval, ← h.tsum_eq]
  refine tsum_congr (fun n => ?_)
  have hf : fourier n ((Int.fract y : ℝ) : UnitAddCircle)
      = Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (n : ℂ) * ((Int.fract y : ℝ) : ℂ)) := by
    rw [fourier_coe_apply]
    norm_num
  rw [hf, exp_two_pi_I_fract]


/-- The Bernoulli remainder integral in the nonresonant region. -/
private theorem norm_bernoulli_two_integral_le {a δ A : ℝ} {z : ℂ}
    (ha : 0 < a) (hδ : 0 < δ) (hδπ : δ ≤ 2 * Real.pi) (hz : z.re < -1)
    (hA : ‖z‖ ≤ A * a) (him : |z.im| ≤ (2 * Real.pi - δ) * a) :
    ‖∫ x in Ioi a, ((bernoulliFun 2 (Int.fract x) : ℝ) : ℂ) * (x : ℂ) ^ z‖ ≤
      (2 / δ + A / δ ^ 2) / (2 * Real.pi ^ 2) * (∑' n : ℤ, 1 / (n : ℝ) ^ 2) * a ^ z.re := by
  let c (n : ℤ) : ℂ := 1 / (n : ℂ) ^ 2
  let C (n : ℤ) : ℝ := 1 / (n : ℝ) ^ 2
  let E (n : ℤ) (x : ℝ) : ℂ :=
    cexp (2 * (Real.pi : ℂ) * I * (n : ℂ) * x)
  let W (n : ℤ) (x : ℝ) : ℂ := (x : ℂ) ^ z * E n x
  let F (n : ℤ) (x : ℝ) : ℂ := c n * W n x
  let K : ℝ := (2 / δ + A / δ ^ 2) * a ^ z.re
  have hA0 : 0 ≤ A := by nlinarith [norm_nonneg z]
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have hc (n : ℤ) : ‖c n‖ = C n := by
    simp [c, C, sq_abs]
  have hC (n : ℤ) : 0 ≤ C n := by dsimp [C]; positivity
  have hsum : Summable C := (Real.summable_one_div_int_pow (p := 2)).2 (by decide)
  have hWnorm (n : ℤ) (x : ℝ) (hx : x ∈ Ioi a) : ‖W n x‖ = x ^ z.re := by
    have he : ‖E n x‖ = 1 := by simp [E, Complex.norm_exp]
    simp only [W, norm_mul, he, mul_one, norm_cpow_eq_rpow_re_of_pos (ha.trans hx)]
  have hpow : IntegrableOn (fun x : ℝ => x ^ z.re) (Ioi a) :=
    integrableOn_Ioi_rpow_of_lt hz ha
  have hWi (n : ℤ) : IntegrableOn (W n) (Ioi a) := by
    have hWc : ContinuousOn (W n) (Ioi a) := by
      have hp : ContinuousOn (fun x : ℝ => (x : ℂ) ^ z) (Ioi a) :=
        Complex.continuous_ofReal.continuousOn.cpow_const
          (fun x hx => Complex.ofReal_mem_slitPlane.mpr (ha.trans hx))
      have he : Continuous (E n) := by dsimp [E]; fun_prop
      exact hp.mul he.continuousOn
    exact hpow.mono' (hWc.aestronglyMeasurable measurableSet_Ioi)
      ((ae_restrict_mem measurableSet_Ioi).mono fun x hx => (hWnorm n x hx).le)
  have hFi (n : ℤ) : IntegrableOn (F n) (Ioi a) := (hWi n).const_mul _
  have hnorm (n : ℤ) :
      (∫ x in Ioi a, ‖F n x‖) = C n * ∫ x in Ioi a, x ^ z.re := by
    calc
      _ = ∫ x in Ioi a, C n * x ^ z.re := by
        apply setIntegral_congr_fun measurableSet_Ioi
        intro x hx
        change ‖c n * W n x‖ = _
        rw [norm_mul, hc, hWnorm n x hx]
      _ = _ := MeasureTheory.integral_const_mul _ _
  have hFsum : Summable fun n : ℤ => ∫ x in Ioi a, ‖F n x‖ := by
    simp_rw [hnorm]
    exact hsum.mul_right _
  have hpoint (x : ℝ) :
      (∑' n : ℤ, F n x) =
        (2 * (Real.pi : ℂ) ^ 2) * (((bernoulliFun 2 (Int.fract x) : ℝ) : ℂ) * (x : ℂ) ^ z) := by
    have hF (n : ℤ) : F n x = (c n * E n x) * (x : ℂ) ^ z := by
      dsimp [F, W]
      ring
    simp only [hF, tsum_mul_right]
    change (∑' n : ℤ, 1 / (n : ℂ) ^ 2 * E n x) * (x : ℂ) ^ z = _
    rw [show (∑' n : ℤ, 1 / (n : ℂ) ^ 2 * E n x) =
      2 * (Real.pi : ℂ) ^ 2 * ((bernoulliFun 2 (Int.fract x) : ℝ) : ℂ) from B2_fourier_tsum x]
    ring
  have hintegral :
      (∑' n : ℤ, ∫ x in Ioi a, F n x) = (2 * (Real.pi : ℂ) ^ 2) *
        (∫ x in Ioi a, ((bernoulliFun 2 (Int.fract x) : ℝ) : ℂ) * (x : ℂ) ^ z) := by
    rw [integral_tsum_of_summable_integral_norm hFi hFsum]
    simp_rw [hpoint, MeasureTheory.integral_const_mul]
  have hmode (n : ℤ) (hn : n ≠ 0) : ‖∫ x in Ioi a, W n x‖ ≤ K := by
    have hm : (1 : ℝ) ≤ |(n : ℝ)| := by
      have hni : 1 ≤ |n| := le_of_not_gt fun h => hn (Int.abs_lt_one_iff.mp h)
      exact_mod_cast hni
    have hspeed (x : ℝ) (hx : a ≤ x) :
        δ ≤ ‖((2 * Real.pi * (n : ℝ) : ℝ) : ℂ) * I + z / (x : ℂ)‖ := by
      have hx0 : 0 < x := ha.trans_le hx
      have himx : |z.im / x| ≤ 2 * Real.pi - δ := by
        rw [abs_div, abs_of_pos hx0, div_le_iff₀ hx0]
        exact him.trans (mul_le_mul_of_nonneg_left hx (sub_nonneg.mpr hδπ))
      have hlo : 2 * Real.pi ≤ |2 * Real.pi * (n : ℝ)| := by
        rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2 * Real.pi)]
        exact le_mul_of_one_le_right (by positivity) hm
      have htri := abs_add_le (2 * Real.pi * (n : ℝ) + z.im / x) (-(z.im / x))
      rw [add_neg_cancel_right, abs_neg] at htri
      refine le_trans ?_ (Complex.abs_im_le_norm _)
      simp only [add_im, mul_im, ofReal_re, I_im, mul_one, ofReal_im, I_re, zero_mul,
        add_zero, div_ofReal_im]
      linarith only [htri, hlo, himx]
    refine le_of_tendsto ((intervalIntegral_tendsto_integral_Ioi a (hWi n)
      (Filter.tendsto_id : Filter.Tendsto id Filter.atTop (Filter.atTop : Filter ℝ))).norm) ?_
    filter_upwards [Filter.eventually_ge_atTop a] with b hb
    have h := norm_integral_cpow_exp_le (a := a) (b := b) (μ := 2 * Real.pi * n)
      ha hb hδ (by linarith) hA (fun x hx => hspeed x hx.1)
    have hE (x : ℝ) : cexp ((↑(2 * Real.pi * (n : ℝ)) : ℂ) * I * x) = E n x := by
      dsimp [E]
      congr 1
      push_cast
      ring
    change ‖∫ x in a..b, W n x‖ ≤ K
    simpa only [W, K, hE] using h
  have hFn (n : ℤ) : ‖∫ x in Ioi a, F n x‖ ≤ C n * K := by
    by_cases hn : n = 0
    · subst n
      simp [F, c, C]
    rw [show (∫ x in Ioi a, F n x) = c n * (∫ x in Ioi a, W n x)
      from MeasureTheory.integral_const_mul _ _, norm_mul, hc]
    exact mul_le_mul_of_nonneg_left (hmode n hn) (hC n)
  have hFb : Summable fun n : ℤ => ‖∫ x in Ioi a, F n x‖ :=
    (hsum.mul_right K).of_nonneg_of_le (fun _ => norm_nonneg _) hFn
  have hmajor := (norm_tsum_le_tsum_norm hFb).trans (hFb.tsum_le_tsum hFn (hsum.mul_right K))
  rw [tsum_mul_right, hintegral, norm_mul] at hmajor
  have hπ : ‖2 * (Real.pi : ℂ) ^ 2‖ = 2 * Real.pi ^ 2 := by
    rw [norm_mul, norm_pow, Complex.norm_of_nonneg Real.pi_pos.le]
    norm_num
  rw [hπ] at hmajor
  calc
    _ ≤ (∑' n : ℤ, C n) * K / (2 * Real.pi ^ 2) :=
      (le_div_iff₀ (by positivity)).mpr (by simpa only [mul_comm] using hmajor)
    _ = _ := by dsimp [K, C]; ring

/-- Integrating the periodic first Bernoulli function on a unit interval
gives the second Bernoulli boundary term and remainder. -/
private theorem centered_remainder_unit (k : ℕ) (hk : 1 ≤ k) {z : ℂ} (hz : z ≠ 0) :
    (∫ x in (k : ℝ)..((k : ℝ) + 1), ((⌊x⌋ : ℂ) + 1 / 2 - x) * (x : ℂ) ^ z) =
      ((k : ℂ) ^ z - ((k : ℂ) + 1) ^ z) / 12 +
        z / 2 * (∫ x in (k : ℝ)..((k : ℝ) + 1),
          ((bernoulliFun 2 (Int.fract x) : ℝ) : ℂ) * (x : ℂ) ^ (z - 1)) := by
  let a : ℝ := k
  let b : ℝ := a + 1
  let p (x : ℝ) := (x - a) ^ 2 - (x - a) + 1 / 6
  let u (x : ℝ) : ℂ := p x
  let u' (x : ℝ) : ℂ := ((2 * (x - a) - 1 : ℝ) : ℂ)
  let v (x : ℝ) : ℂ := (x : ℂ) ^ z
  let v' (x : ℝ) : ℂ := z * (x : ℂ) ^ (z - 1)
  have hab : a ≤ b := by dsimp [b]; linarith
  have ha : 0 < a := by
    change (0 : ℝ) < (k : ℝ)
    exact_mod_cast (show 0 < k by omega)
  have hpos (x : ℝ) (hx : x ∈ uIcc a b) : 0 < x :=
    ha.trans_le ((uIcc_of_le hab ▸ hx).1)
  have hu (x : ℝ) (_ : x ∈ uIcc a b) : HasDerivAt u (u' x) x := by
    have hd : HasDerivAt (fun x : ℝ => x - a) 1 x := (hasDerivAt_id x).sub_const a
    have hp := ((hd.pow 2).sub hd).add_const (1 / 6)
    change HasDerivAt p (2 * (x - a) ^ (2 - 1) * 1 - 1) x at hp
    simpa only [u, u', Nat.reduceSub, pow_one, mul_one] using hp.ofReal_comp
  have hv (x : ℝ) (hx : x ∈ uIcc a b) : HasDerivAt v (v' x) x :=
    hasDerivAt_ofReal_cpow_const (hpos x hx).ne' hz
  have hui : IntervalIntegrable u' volume a b := by
    apply Continuous.intervalIntegrable
    dsimp [u']
    fun_prop
  have hvi : IntervalIntegrable v' volume a b := by
    apply ContinuousOn.intervalIntegrable
    apply ContinuousOn.const_mul _ _
    apply Complex.continuous_ofReal.continuousOn.cpow_const
    exact fun x hx => ofReal_mem_slitPlane.mpr (hpos x hx)
  have he := intervalIntegral.integral_mul_deriv_eq_deriv_mul hu hv hui hvi
  have hfloor : ∀ᵐ x : ℝ ∂volume, x ∈ uIoc a b → ⌊x⌋ = (k : ℤ) := by
    have hh : ∀ᵐ x : ℝ ∂volume, x ≠ b := by rw [MeasureTheory.ae_iff]; simp
    filter_upwards [hh] with x hb hx
    rw [uIoc_of_le hab] at hx
    exact Int.floor_eq_iff.mpr ⟨hx.1.le, lt_of_le_of_ne hx.2 hb⟩
  have h1 : (∫ x in a..b, u' x * v x) =
      -2 * (∫ x in a..b, ((⌊x⌋ : ℂ) + 1 / 2 - x) * (x : ℂ) ^ z) := by
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr_ae
    filter_upwards [hfloor] with x hx h
    have hf := hx h
    dsimp [a, u', v]
    rw [hf]
    push_cast
    ring
  have h2 : (∫ x in a..b, u x * v' x) =
      z * (∫ x in a..b, ((bernoulliFun 2 (Int.fract x) : ℝ) : ℂ) *
        (x : ℂ) ^ (z - 1)) := by
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr_ae
    filter_upwards [hfloor] with x hx h
    have hf := hx h
    dsimp [u, p, a, v']
    rw [Int.fract, hf, bernoulliFun_two]
    push_cast
    norm_num
    ring
  have hua : u a = 1 / 6 := by norm_num [u, p]
  have hub : u b = 1 / 6 := by norm_num [u, p, b]
  rw [h1, hua, hub, h2] at he
  dsimp only [a, b, v] at he
  push_cast at he
  linear_combination (-1 / 2 : ℂ) * he

/-- The integral remainder after the second Euler Maclaurin boundary correction. -/
private theorem centered_remainder_second (N : ℕ) (hN : 1 ≤ N) {s : ℂ} (hs : 0 < s.re) :
    (∫ x in Ioi (N : ℝ), ((⌊x⌋ : ℂ) + 1 / 2 - x) * (x : ℂ) ^ (-(s + 1))) =
      (N : ℂ) ^ (-(s + 1)) / 12 - (s + 1) / 2 *
        (∫ x in Ioi (N : ℝ), ((bernoulliFun 2 (Int.fract x) : ℝ) : ℂ) *
          (x : ℂ) ^ (-(s + 2))) := by
  let z : ℂ := -(s + 1)
  let F (x : ℝ) : ℂ := ((⌊x⌋ : ℂ) + 1 / 2 - x) * (x : ℂ) ^ z
  let G (x : ℝ) : ℂ := ((bernoulliFun 2 (Int.fract x) : ℝ) : ℂ) * (x : ℂ) ^ (z - 1)
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  have hzre : z.re < -1 := by dsimp [z]; simp; linarith
  have hz : z ≠ 0 := by rintro h; simp [h] at hzre; linarith
  have hFi : IntegrableOn F (Ioi (N : ℝ)) := integrableOn_of_Zeta0_fun hN hs
  have hGi : IntegrableOn G (Ioi (N : ℝ)) := by
    have hP : IntegrableOn (fun x : ℝ => x ^ (z - 1).re) (Ioi (N : ℝ)) :=
      integrableOn_Ioi_rpow_of_lt (by simp; linarith) hN0
    refine hP.mono' ?_ ?_
    · have hp : ContinuousOn (fun x : ℝ => (x : ℂ) ^ (z - 1)) (Ioi (N : ℝ)) :=
        Complex.continuous_ofReal.continuousOn.cpow_const
          (fun x hx => Complex.ofReal_mem_slitPlane.mpr (hN0.trans hx))
      refine AEStronglyMeasurable.mul ?_ (hp.aestronglyMeasurable measurableSet_Ioi)
      exact (Complex.continuous_ofReal.measurable.comp
        ((Polynomial.continuous _).measurable.comp measurable_fract)).aestronglyMeasurable
    · filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with x hx
      dsimp [G]
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
        norm_cpow_eq_rpow_re_of_pos (hN0.trans hx), bernoulliFun_two]
      refine mul_le_of_le_one_left (Real.rpow_nonneg (hN0.trans hx).le _) ?_
      apply abs_le.mpr
      have h₀ := Int.fract_nonneg x
      have h₁ := (Int.fract_lt_one x).le
      constructor <;> nlinarith [sq_nonneg (Int.fract x - 1 / 2),
        mul_nonneg h₀ (sub_nonneg.mpr h₁)]
  have hFi' (a b : ℕ) (ha : N ≤ a) (hab : a ≤ b) :
      IntervalIntegrable F volume (a : ℝ) (b : ℝ) := by
    refine (intervalIntegrable_iff_integrableOn_Ioc_of_le (by exact_mod_cast hab)).2
      (hFi.mono_set fun x hx => ?_)
    exact (show (N : ℝ) ≤ a by exact_mod_cast ha).trans_lt hx.1
  have hGi' (a b : ℕ) (ha : N ≤ a) (hab : a ≤ b) :
      IntervalIntegrable G volume (a : ℝ) (b : ℝ) := by
    refine (intervalIntegrable_iff_integrableOn_Ioc_of_le (by exact_mod_cast hab)).2
      (hGi.mono_set fun x hx => ?_)
    exact (show (N : ℝ) ≤ a by exact_mod_cast ha).trans_lt hx.1
  have hfinite (M : ℕ) (hM : N ≤ M) :
      (∫ x in (N : ℝ)..(M : ℝ), F x) =
        ((N : ℂ) ^ z - (M : ℂ) ^ z) / 12 + z / 2 * (∫ x in (N : ℝ)..(M : ℝ), G x) := by
    induction M, hM using Nat.le_induction with
    | base => simp
    | succ k hk ih =>
      have hstep := centered_remainder_unit k (hN.trans hk) hz
      have hs' : (∫ x in (k : ℝ)..((k+1 : ℕ) : ℝ), F x) =
          ((k : ℂ) ^ z - ((k+1 : ℕ) : ℂ) ^ z) / 12 +
            z / 2 * (∫ x in (k : ℝ)..((k+1 : ℕ) : ℝ), G x) := by
        simpa only [Nat.cast_add, Nat.cast_one, F, G] using hstep
      rw [← integral_add_adjacent_intervals (hFi' N k le_rfl hk) (hFi' k (k+1) hk (by omega)),
        ← integral_add_adjacent_intervals (hGi' N k le_rfl hk) (hGi' k (k+1) hk (by omega)),
        ih, hs']
      ring
  have hnorm : Tendsto (fun M : ℕ => ‖(M : ℂ) ^ z‖) atTop (𝓝 0) := by
    refine ((tendsto_rpow_neg_atTop (y := -z.re) (by linarith)).comp
      tendsto_natCast_atTop_atTop).congr' ?_
    filter_upwards [eventually_ge_atTop 1] with M hM
    simp only [Function.comp_apply, neg_neg]
    exact (norm_cpow_eq_rpow_re_of_pos
      (by exact_mod_cast (show 0 < M by omega) : (0 : ℝ) < M) z).symm
  have hpow0 := tendsto_zero_iff_norm_tendsto_zero.mpr hnorm
  have hF := intervalIntegral_tendsto_integral_Ioi (N : ℝ) hFi tendsto_natCast_atTop_atTop
  have hG := intervalIntegral_tendsto_integral_Ioi (N : ℝ) hGi tendsto_natCast_atTop_atTop
  have hsame : Tendsto (fun M : ℕ => ∫ x in (N : ℝ)..(M : ℝ), F x) atTop
      (𝓝 ((N : ℂ) ^ z / 12 + z / 2 * ∫ x in Ioi (N : ℝ), G x)) := by
    have ht := (((tendsto_const_nhds (x := (N : ℂ) ^ z)).sub hpow0).div_const 12).add
      (hG.const_mul (z / 2))
    simp only [sub_zero] at ht
    refine ht.congr' ?_
    filter_upwards [eventually_ge_atTop N] with M hM
    exact (hfinite M hM).symm
  have hresult := tendsto_nhds_unique hF hsame
  have hz2 : z - 1 = -(s + 2) := by dsimp [z]; ring
  simpa only [F, G, hz2, z, neg_div, sub_eq_add_neg, neg_mul] using hresult


/-- The zeta truncation estimate at integer cutoffs with a fixed frequency margin. -/
private theorem karLemma5_integer_margin (δ : ℝ) (hδ : 0 < δ) (hδπ : δ ≤ 2 * Real.pi) :
    ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, 1 ≤ N →
      ∀ s : ℂ, 0 < s.re → s ≠ 1 → |s.im| ≤ (2 * Real.pi - δ) * N →
        ‖riemannZeta s - (∑ n ∈ Finset.Icc 1 N, 1 / (n : ℂ) ^ s) -
            (N : ℂ) ^ (1 - s) / (s - 1)‖ ≤ C * (N : ℝ) ^ (-s.re) := by
  let A : ℝ := 3 + 2 * Real.pi
  let K : ℝ := (2 / δ + A / δ ^ 2) / (2 * Real.pi ^ 2) * ∑' n : ℤ, 1 / (n : ℝ) ^ 2
  have hA : 0 < A := by dsimp [A]; positivity
  have hK : 0 ≤ K := by
    dsimp only [K]
    exact mul_nonneg (by positivity) (tsum_nonneg fun n => by positivity)
  refine ⟨1 + A + A ^ 2 * K + Real.pi, by positivity, ?_⟩
  intro N hN s hs hs1 hheight
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hN0 : (0 : ℝ) < N := by linarith
  have hheight' : |s.im| ≤ (2 * Real.pi) * N := by
    refine hheight.trans (mul_le_mul_of_nonneg_right (by linarith) hN0.le)
  by_cases hlarge : (N : ℝ) ≤ s.re
  · refine (karLemma5_bounded_height N hN hs (abs_nonneg s.im) le_rfl le_rfl hs1).trans ?_
    apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg hN0.le _)
    have ht : |s.im| / (2 * s.re) ≤ Real.pi := by
      apply (div_le_iff₀ (by positivity)).2
      calc |s.im| ≤ 2 * Real.pi * N := hheight'
        _ ≤ 2 * Real.pi * s.re := mul_le_mul_of_nonneg_left hlarge (by positivity)
        _ = _ := by ring
    linarith [mul_nonneg (sq_nonneg A) hK]
  have hsN : s.re ≤ N := le_of_lt (lt_of_not_ge hlarge)
  have hzc (j : ℕ) (hj : j ≤ 2) : ‖s + (j : ℂ)‖ ≤ A * (N : ℝ) := by
    have hjr : (j : ℝ) ≤ 2 := by exact_mod_cast hj
    have hbound := Complex.norm_le_abs_re_add_abs_im (s + (j : ℂ))
    simp only [add_re, natCast_re, add_im, natCast_im, add_zero] at hbound
    rw [abs_of_nonneg (by positivity : 0 ≤ s.re + (j : ℝ))] at hbound
    have hjN : (j : ℝ) ≤ 2 * N := by linarith
    dsimp [A]
    nlinarith [hbound]
  have hsNorm : ‖s‖ ≤ A * (N : ℝ) := by simpa using hzc 0 (by decide)
  have hs1Norm : ‖s + 1‖ ≤ A * (N : ℝ) := by simpa using hzc 1 (by decide)
  have hs2Norm : ‖-(s + 2)‖ ≤ A * (N : ℝ) := by
    rw [norm_neg]
    simpa using hzc 2 (by decide)
  let J := ∫ x in Ioi (N : ℝ), ((bernoulliFun 2 (Int.fract x) : ℝ) : ℂ) * (x : ℂ) ^ (-(s + 2))
  have hJ : ‖J‖ ≤ K * (N : ℝ) ^ (-s.re - 2) := by
    have h := norm_bernoulli_two_integral_le hN0 hδ hδπ (z := -(s + 2))
      (by simp; linarith) hs2Norm (by simpa using hheight)
    have hre : (-(s + 2)).re = -s.re - 2 := by simp; ring
    rw [hre] at h
    exact h
  have hs0 : s ≠ 0 := by rintro rfl; simp at hs
  have hsum : (∑ n ∈ Finset.range (N + 1), 1 / (n : ℂ) ^ s) =
      ∑ n ∈ Finset.Icc 1 N, 1 / (n : ℂ) ^ s := by
    have hr : Finset.range (N + 1) = insert 0 (Finset.Icc 1 N) := by
      ext n
      simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]
      omega
    rw [hr, Finset.sum_insert (by simp)]
    simp [Complex.zero_cpow hs0]
  have hmain : (- (N : ℂ) ^ (1 - s)) / (1 - s) = (N : ℂ) ^ (1 - s) / (s - 1) := by
    rw [show 1 - s = -(s - 1) by ring, neg_div_neg_eq]
  have hE :
      riemannZeta s - (∑ n ∈ Finset.Icc 1 N, 1 / (n : ℂ) ^ s) -
          (N : ℂ) ^ (1 - s) / (s - 1) =
        -(N : ℂ) ^ (-s) / 2 + s * ((N : ℂ) ^ (-(s + 1)) / 12) - (s * (s + 1) / 2) * J := by
    rw [← Zeta0EqZeta hN hs hs1, riemannZeta0_apply, hsum, hmain, centered_remainder_second N hN hs]
    dsimp [J]
    ring
  have hP0 : ‖(N : ℂ) ^ (-s)‖ = (N : ℝ) ^ (-s.re) := by
    simpa using norm_cpow_eq_rpow_re_of_pos hN0 (-s)
  have hP1 : ‖(N : ℂ) ^ (-(s + 1))‖ = (N : ℝ) ^ (-s.re - 1) := by
    have hre : (-(s + 1)).re = -s.re - 1 := by simp; ring
    simpa only [Complex.ofReal_natCast, hre] using norm_cpow_eq_rpow_re_of_pos hN0 (-(s + 1))
  have h2 : ‖(2 : ℂ)‖ = 2 := by norm_num
  have h12 : ‖(12 : ℂ)‖ = 12 := by norm_num
  rw [hE]
  refine (norm_sub_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl) |>.trans ?_
  rw [norm_div, norm_neg, hP0, h2, norm_mul, norm_div, hP1, h12,
    norm_mul, norm_div, norm_mul, h2]
  calc
    _ ≤ (N : ℝ) ^ (-s.re) / 2 + A * (N : ℝ) * ((N : ℝ) ^ (-s.re - 1) / 12) +
        (A * (N : ℝ) * (A * (N : ℝ)) / 2) * (K * (N : ℝ) ^ (-s.re - 2)) := by
      gcongr
    _ = (1 / 2 + A / 12 + A ^ 2 * K / 2) * (N : ℝ) ^ (-s.re) := by
      rw [Real.rpow_sub hN0, Real.rpow_one, Real.rpow_sub hN0, Real.rpow_two]
      field_simp
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      nlinarith [Real.pi_pos, mul_nonneg (sq_nonneg A) hK]

/-- Karacuba 1971, page 244, Lemma 5 with the margin `c > 1` from Titchmarsh
Theorem 4.11. The constant is uniform at every positive real cutoff. -/
theorem karLemma5_uniform753 (c : ℝ) (hc : 1 < c) :
    ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, 0 < x →
      ∀ s : ℂ, 0 < s.re → s ≠ 1 → |s.im| < 2 * Real.pi * x / c →
        ‖riemannZeta s - (∑ n ∈ Finset.Icc 1 ⌊x⌋₊, 1 / (n : ℂ) ^ s) -
            (x : ℂ) ^ (1 - s) / (s - 1)‖ ≤ C * x ^ (-s.re) := by
  have hc0 : 0 < c := by linarith
  let δ : ℝ := 2 * Real.pi - 2 * Real.pi / c
  have hδ : 0 < δ := by
    dsimp [δ]
    exact sub_pos.mpr (div_lt_self (by positivity) hc)
  have hδπ : δ ≤ 2 * Real.pi := by dsimp [δ]; linarith [div_pos (by positivity : 0 < 2 * Real.pi) hc0]
  obtain ⟨D, hD, hmain⟩ := karLemma5_integer_margin δ hδ hδπ
  refine ⟨D + 2, by positivity, ?_⟩
  intro x hx s hs hs1 hheight
  let N : ℕ := ⌈x⌉₊
  have hxN : x ≤ (N : ℝ) := Nat.le_ceil x
  have hN1 : 1 ≤ N := by
    have hp : (0 : ℝ) < N := hx.trans_le hxN
    exact_mod_cast hp
  have hN0 : (0 : ℝ) < N := hx.trans_le hxN
  have hNle : (N : ℝ) < x + 1 := Nat.ceil_lt_add_one hx.le
  have hmargin : |s.im| ≤ (2 * Real.pi - δ) * N := by
    have he : 2 * Real.pi - δ = 2 * Real.pi / c := by dsimp [δ]; ring
    rw [he, div_mul_eq_mul_div]
    exact hheight.le.trans (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left hxN (by positivity)) hc0.le)
  have hE := hmain N hN1 s hs hs1 hmargin
  have hrpow : (N : ℝ) ^ (-s.re) ≤ x ^ (-s.re) :=
    Real.rpow_le_rpow_of_nonpos hx hxN (by linarith)
  have hsum :
      ‖(∑ n ∈ Finset.Icc 1 N, 1 / (n : ℂ) ^ s) -
        (∑ n ∈ Finset.Icc 1 ⌊x⌋₊, 1 / (n : ℂ) ^ s)‖ ≤ x ^ (-s.re) := by
    have hFN : ⌊x⌋₊ ≤ N := Nat.floor_le_of_le hxN
    have hNF : N ≤ ⌊x⌋₊ + 1 := Nat.ceil_le_floor_add_one x
    rcases eq_or_ne N ⌊x⌋₊ with heq | hne
    · rw [heq, sub_self, norm_zero]
      positivity
    have hsucc : N = ⌊x⌋₊ + 1 := by omega
    have hset : Finset.Icc 1 N = insert N (Finset.Icc 1 ⌊x⌋₊) := by
      ext n
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    rw [hset, Finset.sum_insert (by simp; omega), add_sub_cancel_right,
      one_div_cpow_eq_cpow_neg]
    have hnorm : ‖(N : ℂ) ^ (-s)‖ = (N : ℝ) ^ (-s.re) := by
      simpa using norm_cpow_eq_rpow_re_of_pos hN0 (-s)
    exact hnorm.trans_le hrpow
  have hterm :
      ‖(N : ℂ) ^ (1 - s) / (s - 1) - (x : ℂ) ^ (1 - s) / (s - 1)‖ ≤ x ^ (-s.re) := by
    have hI := intervalIntegral.norm_integral_le_of_norm_le_const (a := x) (b := (N : ℝ))
      (f := fun y => (y : ℂ) ^ (-s)) (C := x ^ (-s.re)) ?_
    · have hvalue : (∫ y in x..(N : ℝ), (y : ℂ) ^ (-s)) =
          -((N : ℂ) ^ (1 - s) / (s - 1) - (x : ℂ) ^ (1 - s) / (s - 1)) := by
        rw [integral_cpow (Or.inr ⟨by simpa using hs1, ?_⟩)]
        · rw [show -s + 1 = 1 - s by ring, ofReal_natCast,
            show 1 - s = -(s - 1) by ring, div_neg, sub_div]
        · rw [uIcc_of_le hxN]
          exact fun h => (not_le_of_gt hx) h.1
      rw [hvalue, norm_neg, abs_of_nonneg (sub_nonneg.mpr hxN)] at hI
      exact hI.trans (by nlinarith [Real.rpow_nonneg hx.le (-s.re)])
    · intro y hy
      rw [uIoc_of_le hxN] at hy
      rw [norm_cpow_eq_rpow_re_of_pos (hx.trans hy.1), neg_re]
      exact Real.rpow_le_rpow_of_nonpos hx hy.1.le (by linarith)
  have hsplit :
      riemannZeta s - (∑ n ∈ Finset.Icc 1 ⌊x⌋₊, 1 / (n : ℂ) ^ s) -
          (x : ℂ) ^ (1 - s) / (s - 1) =
        (riemannZeta s - (∑ n ∈ Finset.Icc 1 N, 1 / (n : ℂ) ^ s) -
          (N : ℂ) ^ (1 - s) / (s - 1)) +
        ((∑ n ∈ Finset.Icc 1 N, 1 / (n : ℂ) ^ s) -
          (∑ n ∈ Finset.Icc 1 ⌊x⌋₊, 1 / (n : ℂ) ^ s)) +
        ((N : ℂ) ^ (1 - s) / (s - 1) - (x : ℂ) ^ (1 - s) / (s - 1)) := by ring
  rw [hsplit]
  refine (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl) |>.trans ?_
  calc
    _ ≤ D * x ^ (-s.re) + x ^ (-s.re) + x ^ (-s.re) :=
      add_le_add (add_le_add (hE.trans (mul_le_mul_of_nonneg_left hrpow hD.le)) hsum) hterm
    _ = _ := by ring

#print axioms norm_integral_cpow_exp_le
#print axioms exp_two_pi_I_fract
#print axioms B2_fourier_tsum
#print axioms norm_bernoulli_two_integral_le
#print axioms centered_remainder_unit
#print axioms centered_remainder_second
#print axioms karLemma5_integer_margin
#print axioms karLemma5_uniform753

end LeanLab.ExceptionalSet.Task753
