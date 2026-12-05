/- AI wrote this Lean code for AGY task133. Goldbach is open.
Helper proof for delay_partial_sums in Decomp327a.lean via the linear sieve
adjoint functions p(s) = ∫₀^∞ exp(-s*t - I(t)) dt and q(s) = s - 1. -/
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.NumberTheory.Harmonic.EulerMascheroni

namespace LeanLab.BS2022GRH.Delay327a
open Real Finset MeasureTheory Filter
open scoped Topology
noncomputable section

/-! ## Step 1: The Euler-Mascheroni integral I(t) = ∫₀^t (1 - e^{-u})/u du -/

/-- The integrand `(1 - exp (-u)) / u`, extended continuously by `1` at `u = 0`. -/
def einIntegrand (u : ℝ) : ℝ :=
  if u = 0 then 1 else (1 - exp (-u)) / u

/-- The integral `I(t) = ∫ u in 0..t, (1 - exp (-u)) / u`. -/
def einInt (t : ℝ) : ℝ :=
  ∫ u in (0 : ℝ)..t, einIntegrand u

private lemma einIntegrand_eq_of_ne_zero {u : ℝ} (hu : u ≠ 0) :
    einIntegrand u = (1 - exp (-u)) / u := by
  simp [einIntegrand, hu]

private lemma one_sub_mul_einIntegrand (u : ℝ) : 1 - u * einIntegrand u = exp (-u) := by
  by_cases h0 : u = 0
  · simp [h0]
  · rw [einIntegrand_eq_of_ne_zero h0, mul_div_cancel₀ _ h0]
    ring

private lemma einIntegrand_nonneg {u : ℝ} (hu : 0 ≤ u) : 0 ≤ einIntegrand u := by
  by_cases h0 : u = 0
  · simp [einIntegrand, h0]
  · rw [einIntegrand_eq_of_ne_zero h0]
    have h1 : exp (-u) ≤ 1 := exp_le_one_iff.mpr (by linarith)
    exact div_nonneg (by linarith) hu

private lemma einIntegrand_le_one {u : ℝ} (hu : 0 ≤ u) : einIntegrand u ≤ 1 := by
  by_cases h0 : u = 0
  · simp [einIntegrand, h0]
  · rw [einIntegrand_eq_of_ne_zero h0]
    have hpos : 0 < u := lt_of_le_of_ne hu (Ne.symm h0)
    rw [div_le_one hpos]
    have := add_one_le_exp (-u)
    linarith

private lemma half_le_einIntegrand {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) : 1 / 2 ≤ einIntegrand u := by
  by_cases h0 : u = 0
  · simp [einIntegrand, h0]; norm_num
  · rw [einIntegrand_eq_of_ne_zero h0]
    have hpos : 0 < u := lt_of_le_of_ne hu0 (Ne.symm h0)
    have h1 : (1 + u) * exp (-u) ≤ 1 := by
      calc (1 + u) * exp (-u)
          ≤ exp u * exp (-u) := mul_le_mul_of_nonneg_right (by linarith [add_one_le_exp u]) (exp_pos _).le
        _ = 1 := by rw [← exp_add, add_neg_cancel, exp_zero]
    have h2 : exp (-u) ≤ 1 / (1 + u) := (le_div_iff₀ (by linarith)).mpr (by linarith)
    rw [le_div_iff₀ hpos]
    have h3 : 1 / 2 * u ≤ 1 - 1 / (1 + u) := by
      have : 1 - 1 / (1 + u) = u / (1 + u) := by field_simp; ring
      rw [this]
      rw [le_div_iff₀ (by linarith)]
      nlinarith
    linarith

private lemma continuous_einIntegrand : Continuous einIntegrand := by
  rw [continuous_iff_continuousAt]
  intro u
  by_cases h0 : u = 0
  · subst h0
    rw [ContinuousAt, einIntegrand, ite_eq_left_iff.mpr (fun h => absurd rfl h)]
    have hd : HasDerivAt (fun x : ℝ => 1 - exp (-x)) 1 0 := by
      have h1 : HasDerivAt (fun x : ℝ => exp (-x)) (-1) 0 := by
        simpa using (hasDerivAt_neg (0 : ℝ)).exp
      simpa using (hasDerivAt_const (0 : ℝ) (1 : ℝ)).fun_sub h1
    have hlim := hd.tendsto_slope_zero
    rw [Metric.tendsto_nhdsWithin_nhds] at hlim
    rw [Metric.tendsto_nhds]
    intro ε hε
    obtain ⟨δ, hδ, h⟩ := hlim ε hε
    rw [Filter.eventually_iff]
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hδ] with x hx
    by_cases hx0 : x = 0
    · simp [einIntegrand, hx0, hε]
    · rw [einIntegrand_eq_of_ne_zero hx0]
      have hx' := h (show x ∈ ({0} : Set ℝ)ᶜ from hx0) hx
      simpa [div_eq_inv_mul] using hx'
  · have heq : einIntegrand =ᶠ[𝓝 u] fun x => (1 - exp (-x)) / x := by
      filter_upwards [eventually_ne_nhds h0] with x hx
      exact einIntegrand_eq_of_ne_zero hx
    exact (ContinuousAt.div (continuousAt_const.sub (continuous_exp.continuousAt.comp continuousAt_neg))
      continuousAt_id h0).congr heq.symm

private lemma hasDerivAt_einInt (t : ℝ) : HasDerivAt einInt (einIntegrand t) t := by
  unfold einInt
  exact intervalIntegral.integral_hasDerivAt_right
    (continuous_einIntegrand.intervalIntegrable 0 t)
    (continuous_einIntegrand.stronglyMeasurableAtFilter volume (𝓝 t))
    continuous_einIntegrand.continuousAt

private lemma continuous_einInt : Continuous einInt :=
  continuous_iff_continuousAt.mpr (fun t => (hasDerivAt_einInt t).continuousAt)

private lemma einInt_zero : einInt 0 = 0 := by
  simp [einInt]

private lemma einInt_nonneg {t : ℝ} (ht : 0 ≤ t) : 0 ≤ einInt t := by
  unfold einInt
  exact intervalIntegral.integral_nonneg ht (fun u hu => einIntegrand_nonneg hu.1)

private lemma einInt_le_self {t : ℝ} (ht : 0 ≤ t) : einInt t ≤ t := by
  unfold einInt
  calc ∫ u in (0 : ℝ)..t, einIntegrand u
      ≤ ∫ _ in (0 : ℝ)..t, (1 : ℝ) :=
        intervalIntegral.integral_mono_on ht
          (continuous_einIntegrand.intervalIntegrable 0 t)
          intervalIntegrable_const
          (fun u hu => einIntegrand_le_one hu.1)
    _ = t := by simp

private lemma half_mul_le_einInt {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) : t / 2 ≤ einInt t := by
  unfold einInt
  calc t / 2
      = ∫ _ in (0 : ℝ)..t, (1 / 2 : ℝ) := by simp; ring
    _ ≤ ∫ u in (0 : ℝ)..t, einIntegrand u :=
        intervalIntegral.integral_mono_on ht0
          intervalIntegrable_const
          (continuous_einIntegrand.intervalIntegrable 0 t)
          (fun u hu => half_le_einIntegrand hu.1 (hu.2.trans ht1))

private lemma einInt_mono {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) : einInt a ≤ einInt b := by
  unfold einInt
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (continuous_einIntegrand.intervalIntegrable 0 a)
    (continuous_einIntegrand.intervalIntegrable a b)]
  have hnn : 0 ≤ ∫ u in a..b, einIntegrand u :=
    intervalIntegral.integral_nonneg hab (fun u hu => einIntegrand_nonneg (ha.trans hu.1))
  linarith

/-- `(1 - u / n) ^ n → exp (-u)` as `n → ∞`. -/
private lemma tendsto_one_sub_div_pow_exp (u : ℝ) :
    Tendsto (fun n : ℕ => (1 - u / n) ^ n) atTop (𝓝 (exp (-u))) := by
  have hd : HasDerivAt (fun x : ℝ => log (1 - u * x)) (-u) 0 := by
    have h1 : HasDerivAt (fun x : ℝ => 1 - u * x) (-u) 0 := by
      simpa using (hasDerivAt_const (0 : ℝ) (1 : ℝ)).fun_sub ((hasDerivAt_id (0 : ℝ)).const_mul u)
    simpa using h1.log (by norm_num)
  have hslope : Tendsto (fun x : ℝ => (log (1 - u * x) - log (1 - u * 0)) / x)
      (𝓝[≠] 0) (𝓝 (-u)) := by
    simpa [div_eq_inv_mul] using hd.tendsto_slope_zero
  have hinv : Tendsto (fun n : ℕ => (n : ℝ)⁻¹) atTop (𝓝[≠] 0) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop, ?_⟩
    filter_upwards [eventually_ge_atTop 1] with n hn
    simp only [Set.mem_compl_iff, Set.mem_singleton_iff, inv_eq_zero, Nat.cast_eq_zero]
    omega
  have hlog_lim : Tendsto (fun n : ℕ => (n : ℝ) * log (1 - u / n)) atTop (𝓝 (-u)) := by
    refine (hslope.comp hinv).congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n _
    simp [div_eq_mul_inv, mul_comm]
  refine (Real.continuous_exp.continuousAt.tendsto.comp hlog_lim).congr' ?_
  filter_upwards [eventually_gt_atTop (Nat.ceil |u|)] with n hn
  have hpos : 0 < 1 - u / n := by
    have hn0 : (0 : ℝ) < n := by
      have : (0 : ℝ) ≤ Nat.ceil |u| := Nat.cast_nonneg _
      have : (Nat.ceil |u| : ℝ) < n := by exact_mod_cast hn
      linarith
    have hlt : u < n := by
      calc u ≤ |u| := le_abs_self u
        _ ≤ Nat.ceil |u| := Nat.le_ceil |u|
        _ < n := by exact_mod_cast hn
    rw [sub_pos, div_lt_one hn0]
    exact hlt
  change exp ((n : ℝ) * log (1 - u / n)) = (1 - u / n) ^ n
  rw [← rpow_natCast, rpow_def_of_pos hpos, mul_comm]

/-- Harmonic number identity: `∫ x in 0..1, ∑ k < n, (1 - x)^k = harmonic n`. -/
private lemma integral_one_sub_pow_div (n : ℕ) :
    ∫ x in (0 : ℝ)..1, (∑ k ∈ range n, (1 - x) ^ k) = (harmonic n : ℝ) := by
  rw [intervalIntegral.integral_finsetSum]
  · simp only [harmonic, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast]
    apply Finset.sum_congr rfl
    intro k _
    have hsub : ∫ x in (0 : ℝ)..1, (1 - x) ^ k = ∫ x in (0 : ℝ)..1, x ^ k := by
      simp [intervalIntegral.integral_comp_sub_left (fun x : ℝ => x ^ k) (1 : ℝ)]
    rw [hsub, integral_pow]
    norm_num
  · intro k _
    exact ((continuous_const.sub continuous_id).pow k).intervalIntegrable 0 1

/-- Express `harmonic n - log n` as a difference of integrals matching `einInt`. -/
private lemma harmonic_sub_log_eq (n : ℕ) (hn : 1 ≤ n) :
    (harmonic n : ℝ) - log n =
      (∫ u in Set.Ioc (0 : ℝ) 1, (1 - (1 - u / n) ^ n) / u) -
        (∫ u in Set.Ioi (1 : ℝ), Set.indicator (Set.Iic (n : ℝ)) (fun u => (1 - u / n) ^ n / u) u) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hne0 : ∀ᵐ u : ℝ ∂volume, u ≠ 0 := by
    rw [ae_iff]
    simpa using (Set.countable_singleton (0 : ℝ)).measure_zero volume
  have hgeom_eq : ∀ u : ℝ, u ≠ 0 →
      (1 - (1 - u / n) ^ n) / u = (∑ k ∈ range n, (1 - u / n) ^ k) / n := by
    intro u hu0
    have hgeom : (∑ k ∈ range n, (1 - u / n) ^ k) * (u / n) = 1 - (1 - u / n) ^ n := by
      have := geom_sum_mul_neg (1 - u / n) n
      linarith
    rw [← hgeom]
    field_simp [hu0, hn0.ne']
  have h1 : (harmonic n : ℝ) = ∫ u in (0 : ℝ)..(n : ℝ), (1 - (1 - u / n) ^ n) / u := by
    rw [← integral_one_sub_pow_div n]
    have hchg : ∫ u in (0 : ℝ)..(n : ℝ), (∑ k ∈ range n, (1 - u / n) ^ k) / n =
        ∫ x in (0 : ℝ)..1, ∑ k ∈ range n, (1 - x) ^ k := by
      have hdiv := intervalIntegral.integral_comp_div (fun x : ℝ => ∑ k ∈ range n, (1 - x) ^ k)
        (a := (0 : ℝ)) (b := (n : ℝ)) (c := (n : ℝ)) hn0.ne'
      simp only [zero_div, div_self hn0.ne', smul_eq_mul] at hdiv
      rw [intervalIntegral.integral_div, hdiv, mul_div_cancel_left₀ _ hn0.ne']
    rw [← hchg]
    apply intervalIntegral.integral_congr_ae
    filter_upwards [hne0] with u hu _
    exact (hgeom_eq u hu).symm
  have hcont_poly : Continuous (fun u : ℝ => (∑ k ∈ range n, (1 - u / n) ^ k) / n) := by
    fun_prop
  have hae_eq : ∀ᵐ u : ℝ ∂volume, (1 - (1 - u / n) ^ n) / u =
      (∑ k ∈ range n, (1 - u / n) ^ k) / n := by
    filter_upwards [hne0] with u hu
    exact hgeom_eq u hu
  have hint_all : ∀ a b : ℝ, IntervalIntegrable (fun u : ℝ => (1 - (1 - u / n) ^ n) / u) volume a b := by
    intro a b
    exact (hcont_poly.intervalIntegrable a b).congr_ae
      (ae_restrict_of_ae (hae_eq.mono fun _ h => h.symm))
  have hsplit : ∫ u in (0 : ℝ)..(n : ℝ), (1 - (1 - u / n) ^ n) / u =
      (∫ u in (0 : ℝ)..1, (1 - (1 - u / n) ^ n) / u) +
        (∫ u in (1 : ℝ)..(n : ℝ), (1 - (1 - u / n) ^ n) / u) :=
    (intervalIntegral.integral_add_adjacent_intervals (hint_all 0 1) (hint_all 1 n)).symm
  have hlog : log (n : ℝ) = ∫ u in (1 : ℝ)..(n : ℝ), 1 / u := by
    rw [integral_one_div_of_pos (by norm_num) hn0, div_one]
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hint_inv : IntervalIntegrable (fun u : ℝ => 1 / u) volume 1 n := by
    apply ContinuousOn.intervalIntegrable
    rw [Set.uIcc_of_le hn1]
    exact continuousOn_const.div continuousOn_id (fun u hu => by linarith [hu.1])
  have hsub_int : (∫ u in (1 : ℝ)..(n : ℝ), (1 - (1 - u / n) ^ n) / u) -
      (∫ u in (1 : ℝ)..(n : ℝ), 1 / u) =
      -(∫ u in (1 : ℝ)..(n : ℝ), (1 - u / n) ^ n / u) := by
    rw [← intervalIntegral.integral_sub (hint_all 1 n) hint_inv, ← intervalIntegral.integral_neg]
    apply intervalIntegral.integral_congr
    intro u _
    dsimp only
    ring
  have hIoc : ∫ u in (0 : ℝ)..1, (1 - (1 - u / n) ^ n) / u =
      ∫ u in Set.Ioc (0 : ℝ) 1, (1 - (1 - u / n) ^ n) / u := by
    rw [intervalIntegral.integral_of_le (by norm_num)]
  have hIoi : ∫ u in (1 : ℝ)..(n : ℝ), (1 - u / n) ^ n / u =
      ∫ u in Set.Ioi (1 : ℝ), Set.indicator (Set.Iic (n : ℝ)) (fun u => (1 - u / n) ^ n / u) u := by
    rw [intervalIntegral.integral_of_le hn1, ← integral_indicator measurableSet_Ioc,
      ← integral_indicator measurableSet_Ioi]
    congr 1; funext u
    by_cases h1 : 1 < u <;> by_cases h2 : u ≤ (n : ℝ) <;> simp [Set.indicator, h1, h2]
  rw [h1, hsplit, hlog, add_sub_assoc, hsub_int, hIoc, hIoi, sub_eq_add_neg]

private lemma eulerMascheroniConstant_eq_integral :
    eulerMascheroniConstant =
      (∫ u in Set.Ioc (0 : ℝ) 1, einIntegrand u) -
        (∫ u in Set.Ioi (1 : ℝ), exp (-u) / u) := by
  have hA : Tendsto (fun n : ℕ => ∫ u in Set.Ioc (0 : ℝ) 1, (1 - (1 - u / n) ^ n) / u)
      atTop (𝓝 (∫ u in Set.Ioc (0 : ℝ) 1, einIntegrand u)) := by
    apply MeasureTheory.tendsto_integral_of_dominated_convergence (fun _ => (1 : ℝ))
    · intro n
      refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioc
      refine (continuousOn_const.sub ((continuousOn_const.sub (continuousOn_id.div_const _)).pow n)).div
        continuousOn_id (fun u hu => ne_of_gt hu.1)
    · exact integrableOn_const (by simp)
    · intro n
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
      rw [Real.norm_eq_abs]
      rcases eq_or_ne n 0 with rfl | hn
      · simp
      · have hn0 : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
        have hle1 : u / n ≤ 1 := (div_le_one hn0).mpr (hu.2.trans (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn))
        have hnn : 0 ≤ 1 - u / n := by linarith
        have hpow_le : (1 - u / n) ^ n ≤ 1 := pow_le_one₀ hnn (by linarith [div_nonneg hu.1.le hn0.le])
        have hgeom : 1 - (1 - u / n) ^ n = (∑ k ∈ range n, (1 - u / n) ^ k) * (u / n) := by
          have := geom_sum_mul_neg (1 - u / n) n
          linarith
        have hnonneg : 0 ≤ (1 - (1 - u / n) ^ n) / u := div_nonneg (by linarith) hu.1.le
        rw [abs_of_nonneg hnonneg, div_le_one hu.1, hgeom]
        have hsum_le : ∑ k ∈ range n, (1 - u / n) ^ k ≤ n := by
          calc ∑ k ∈ range n, (1 - u / n) ^ k
              ≤ ∑ _k ∈ range n, (1 : ℝ) := Finset.sum_le_sum (fun k _ => pow_le_one₀ hnn (by linarith [div_nonneg hu.1.le hn0.le]))
            _ = n := by simp
        calc (∑ k ∈ range n, (1 - u / n) ^ k) * (u / n)
            ≤ (n : ℝ) * (u / n) := mul_le_mul_of_nonneg_right hsum_le (div_nonneg hu.1.le hn0.le)
          _ = u := mul_div_cancel₀ u hn0.ne'
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
      rw [einIntegrand_eq_of_ne_zero (ne_of_gt hu.1)]
      exact (tendsto_const_nhds.sub (tendsto_one_sub_div_pow_exp u)).div_const u
  have hB : Tendsto (fun n : ℕ => ∫ u in Set.Ioi (1 : ℝ),
        Set.indicator (Set.Iic (n : ℝ)) (fun u => (1 - u / n) ^ n / u) u)
      atTop (𝓝 (∫ u in Set.Ioi (1 : ℝ), exp (-u) / u)) := by
    apply MeasureTheory.tendsto_integral_of_dominated_convergence (fun u => exp (-u))
    · intro n
      refine AEStronglyMeasurable.indicator ?_ measurableSet_Iic
      refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi
      exact ((continuousOn_const.sub (continuousOn_id.div_const _)).pow n).div
        continuousOn_id (fun u hu => ne_of_gt (lt_trans zero_lt_one hu))
    · exact integrableOn_exp_neg_Ioi 1
    · intro n
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
      rw [Real.norm_eq_abs]
      by_cases hun : u ∈ Set.Iic (n : ℝ)
      · rw [Set.indicator_of_mem hun]
        have hun' : u ≤ n := Set.mem_Iic.mp hun
        have hn0 : (0 : ℝ) < n := lt_of_lt_of_le (lt_trans zero_lt_one hu) hun'
        have hnn : 0 ≤ 1 - u / n := sub_nonneg.mpr ((div_le_one hn0).mpr hun')
        have hle_exp : (1 - u / n) ^ n ≤ exp (-u) := by
          calc (1 - u / n) ^ n
              ≤ (exp (-(u / n))) ^ n := pow_le_pow_left₀ hnn (by linarith [add_one_le_exp (-(u / n))]) n
            _ = exp (n * -(u / n)) := by rw [← exp_nat_mul]
            _ = exp (-u) := by congr 1; field_simp [hn0.ne']
        have hpos : 0 < u := lt_trans zero_lt_one hu
        rw [abs_of_nonneg (div_nonneg (pow_nonneg hnn n) hpos.le)]
        calc (1 - u / n) ^ n / u
            ≤ exp (-u) / 1 := div_le_div₀ (exp_pos _).le hle_exp zero_lt_one hu.le
          _ = exp (-u) := div_one _
      · rw [Set.indicator_of_notMem hun, abs_zero]
        exact (exp_pos _).le
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
      have hlim : Tendsto (fun n : ℕ => (1 - u / n) ^ n / u) atTop (𝓝 (exp (-u) / u)) :=
        (tendsto_one_sub_div_pow_exp u).div_const u
      apply hlim.congr'
      filter_upwards [eventually_ge_atTop (Nat.ceil u)] with n hn
      have hun : u ∈ Set.Iic (n : ℝ) := Set.mem_Iic.mpr (le_trans (Nat.le_ceil u) (by exact_mod_cast hn))
      exact (Set.indicator_of_mem hun _).symm
  have hsub := hA.sub hB
  have hcongr : Tendsto (fun n : ℕ => (harmonic n : ℝ) - log n) atTop
      (𝓝 ((∫ u in Set.Ioc (0 : ℝ) 1, einIntegrand u) -
        (∫ u in Set.Ioi (1 : ℝ), exp (-u) / u))) := by
    apply hsub.congr'
    filter_upwards [eventually_ge_atTop 1] with n hn
    exact (harmonic_sub_log_eq n hn).symm
  exact tendsto_nhds_unique Real.tendsto_harmonic_sub_log hcongr

private lemma tendsto_einInt_sub_log :
    Tendsto (fun T : ℝ => einInt T - log T) atTop (𝓝 eulerMascheroniConstant) := by
  rw [eulerMascheroniConstant_eq_integral]
  have hint_exp : IntegrableOn (fun u : ℝ => exp (-u) / u) (Set.Ioi 1) := by
    refine (integrableOn_exp_neg_Ioi 1).mono' ?_ ?_
    · exact (ContinuousOn.aestronglyMeasurable
        ((continuous_exp.comp continuous_neg).continuousOn.div continuousOn_id
          (fun u hu => ne_of_gt (lt_trans zero_lt_one hu))) measurableSet_Ioi)
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
      have hpos : 0 < u := lt_trans zero_lt_one hu
      rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (exp_pos _).le hpos.le)]
      exact div_le_self (exp_pos _).le hu.le
  have htail : Tendsto (fun T : ℝ => ∫ u in (1 : ℝ)..T, exp (-u) / u)
      atTop (𝓝 (∫ u in Set.Ioi (1 : ℝ), exp (-u) / u)) :=
    intervalIntegral_tendsto_integral_Ioi 1 hint_exp tendsto_id
  have hlim : Tendsto (fun T : ℝ => (∫ u in Set.Ioc (0 : ℝ) 1, einIntegrand u) -
      ∫ u in (1 : ℝ)..T, exp (-u) / u) atTop
      (𝓝 ((∫ u in Set.Ioc (0 : ℝ) 1, einIntegrand u) -
        ∫ u in Set.Ioi (1 : ℝ), exp (-u) / u)) :=
    tendsto_const_nhds.sub htail
  apply hlim.congr'
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with T hT
  have hTpos : 0 < T := lt_of_lt_of_le zero_lt_one hT
  have h1 : einInt T = (∫ u in (0 : ℝ)..1, einIntegrand u) +
      ∫ u in (1 : ℝ)..T, einIntegrand u := by
    unfold einInt
    exact (intervalIntegral.integral_add_adjacent_intervals
      (continuous_einIntegrand.intervalIntegrable 0 1)
      (continuous_einIntegrand.intervalIntegrable 1 T)).symm
  have h2 : log T = ∫ u in (1 : ℝ)..T, 1 / u := by
    rw [integral_one_div_of_pos zero_lt_one hTpos, div_one]
  have hint_inv : IntervalIntegrable (fun u : ℝ => 1 / u) volume 1 T := by
    apply ContinuousOn.intervalIntegrable
    rw [Set.uIcc_of_le hT]
    exact continuousOn_const.div continuousOn_id (fun u hu => by linarith [hu.1])
  have h3 : (∫ u in (1 : ℝ)..T, einIntegrand u) - (∫ u in (1 : ℝ)..T, 1 / u) =
      -(∫ u in (1 : ℝ)..T, exp (-u) / u) := by
    rw [← intervalIntegral.integral_sub (continuous_einIntegrand.intervalIntegrable 1 T) hint_inv,
      ← intervalIntegral.integral_neg]
    apply intervalIntegral.integral_congr
    intro u hu
    rw [Set.uIcc_of_le hT] at hu
    dsimp only
    rw [einIntegrand_eq_of_ne_zero (by linarith [hu.1])]
    ring
  rw [h1, h2, add_sub_assoc, h3, intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1),
    sub_eq_add_neg]

/-! ## Step 2: The adjoint function p(s) = ∫₀^∞ exp(-s*t - I(t)) dt -/

/-- The linear-sieve adjoint function `p(s) = ∫ t in Set.Ioi 0, exp (-s * t - einInt t)`. -/
def adjP (s : ℝ) : ℝ :=
  ∫ t in Set.Ioi (0 : ℝ), exp (-s * t - einInt t)

private lemma continuous_exp_neg_mul_sub_einInt (s : ℝ) :
    Continuous (fun t : ℝ => exp (-s * t - einInt t)) :=
  continuous_exp.comp ((continuous_const.mul continuous_id).sub continuous_einInt)

private lemma integrableOn_adjP {s : ℝ} (hs : 0 < s) :
    IntegrableOn (fun t : ℝ => exp (-s * t - einInt t)) (Set.Ioi 0) := by
  refine (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hs) 0).mono' ?_ ?_
  · exact (continuous_exp_neg_mul_sub_einInt s).aestronglyMeasurable
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    rw [Real.norm_eq_abs, abs_of_nonneg (exp_pos _).le]
    exact exp_le_exp.mpr (by linarith [einInt_nonneg ht.le])

private lemma inv_add_one_le_adjP {s : ℝ} (hs : 0 < s) : 1 / (s + 1) ≤ adjP s := by
  have h1 : ∫ t in Set.Ioi (0 : ℝ), exp (-(s + 1) * t) = 1 / (s + 1) := by
    rw [integral_exp_mul_Ioi (by linarith) 0]
    field_simp [show (s + 1 : ℝ) ≠ 0 by linarith]
    simp
  rw [← h1, adjP]
  apply setIntegral_mono_on (integrableOn_exp_mul_Ioi (by linarith) 0) (integrableOn_adjP hs)
    measurableSet_Ioi
  intro t ht
  exact exp_le_exp.mpr (by linarith [einInt_le_self ht.le])

private lemma adjP_pos {s : ℝ} (hs : 0 < s) : 0 < adjP s :=
  lt_of_lt_of_le (by positivity) (inv_add_one_le_adjP hs)

private lemma adjP_le_inv {s : ℝ} (hs : 0 < s) : adjP s ≤ 1 / s := by
  have h1 : ∫ t in Set.Ioi (0 : ℝ), exp (-s * t) = 1 / s := by
    rw [integral_exp_mul_Ioi (by linarith) 0]
    simp
  rw [← h1, adjP]
  apply setIntegral_mono_on (integrableOn_adjP hs) (integrableOn_exp_mul_Ioi (by linarith) 0)
    measurableSet_Ioi
  intro t ht
  exact exp_le_exp.mpr (by linarith [einInt_nonneg ht.le])

private lemma hasDerivAt_mul_exp_neg_einInt (s t : ℝ) :
    HasDerivAt (fun x : ℝ => x * exp (-s * x - einInt x))
      (exp (-(s + 1) * t - einInt t) + (-s * t) * exp (-s * t - einInt t)) t := by
  have h1 : HasDerivAt (fun x : ℝ => -s * x - einInt x) (-s - einIntegrand t) t := by
    simpa using ((hasDerivAt_id' t).const_mul (-s)).fun_sub (hasDerivAt_einInt t)
  have h2 : HasDerivAt (fun x : ℝ => exp (-s * x - einInt x))
      (exp (-s * t - einInt t) * (-s - einIntegrand t)) t := h1.exp
  have h3 := (hasDerivAt_id' t).fun_mul h2
  convert h3 using 1
  have he : exp (-(s + 1) * t - einInt t) = exp (-t) * exp (-s * t - einInt t) := by
    rw [← exp_add]; congr 1; ring
  rw [he, ← one_sub_mul_einIntegrand t]
  ring

private lemma adjP_one : adjP 1 = exp (-eulerMascheroniConstant) := by
  have hlim1 : Tendsto (fun T : ℝ => ∫ t in (0 : ℝ)..T, exp (-1 * t - einInt t))
      atTop (𝓝 (adjP 1)) :=
    intervalIntegral_tendsto_integral_Ioi 0 (integrableOn_adjP zero_lt_one) tendsto_id
  have hlim2 : Tendsto (fun T : ℝ => T * exp (-einInt T))
      atTop (𝓝 (exp (-eulerMascheroniConstant))) := by
    refine (Real.continuous_exp.continuousAt.tendsto.comp tendsto_einInt_sub_log.neg).congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT
    change exp (-(einInt T - log T)) = T * exp (-einInt T)
    rw [neg_sub, exp_sub, exp_log hT, div_eq_mul_inv, ← exp_neg]
  have heq : ∀ T : ℝ, ∫ t in (0 : ℝ)..T, exp (-1 * t - einInt t) = T * exp (-einInt T) := by
    intro T
    have hderiv : ∀ x ∈ Set.uIcc (0 : ℝ) T,
        HasDerivAt (fun x : ℝ => x * exp (-einInt x)) (exp (-1 * x - einInt x)) x := by
      intro x _
      have h := hasDerivAt_mul_exp_neg_einInt 0 x
      simpa using h
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      ((continuous_exp_neg_mul_sub_einInt 1).intervalIntegrable 0 T)]
    simp
  simp_rw [heq] at hlim1
  exact tendsto_nhds_unique hlim1 hlim2

private lemma hasDerivAt_adjP {s : ℝ} (hs : 0 < s) : HasDerivAt adjP (-adjP (s + 1) / s) s := by
  have hball : Metric.ball s (s / 2) ∈ 𝓝 s := Metric.ball_mem_nhds s (by linarith)
  have hbound_int : IntegrableOn (fun t : ℝ => (4 / s) * exp (-(s / 4) * t)) (Set.Ioi 0) :=
    (integrableOn_exp_mul_Ioi (by linarith) 0).const_mul (4 / s)
  have hparam := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := volume.restrict (Set.Ioi (0 : ℝ)))
    (F := fun x t => exp (-x * t - einInt t))
    (F' := fun x t => -t * exp (-x * t - einInt t))
    (bound := fun t => (4 / s) * exp (-(s / 4) * t))
    hball
    (by
      filter_upwards with x
      exact (continuous_exp_neg_mul_sub_einInt x).aestronglyMeasurable)
    (integrableOn_adjP hs)
    (by
      exact (continuous_id.neg.mul (continuous_exp_neg_mul_sub_einInt s)).aestronglyMeasurable)
    (by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht x hx
      rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hx
      have hx_lb : s / 2 < x := by linarith
      rw [Real.norm_eq_abs, abs_mul, abs_neg, abs_of_nonneg ht.le, abs_of_nonneg (exp_pos _).le]
      have h1 : exp (-x * t - einInt t) ≤ exp (-(s / 2) * t) := by
        apply exp_le_exp.mpr
        have hmul : (s / 2) * t ≤ x * t := mul_le_mul_of_nonneg_right hx_lb.le ht.le
        linarith [einInt_nonneg ht.le]
      have h2 : t * exp (-(s / 2) * t) ≤ (4 / s) * exp (-(s / 4) * t) := by
        have hexp : (s / 4) * t ≤ exp ((s / 4) * t) := by linarith [add_one_le_exp ((s / 4) * t)]
        have hmul : ((s / 4) * t) * exp (-(s / 2) * t) ≤ exp ((s / 4) * t) * exp (-(s / 2) * t) :=
          mul_le_mul_of_nonneg_right hexp (exp_pos _).le
        rw [← exp_add, show (s / 4) * t + -(s / 2) * t = -(s / 4) * t by ring] at hmul
        have := mul_le_mul_of_nonneg_left hmul (show 0 ≤ 4 / s by positivity)
        have hsimp : (4 / s) * ((s / 4) * t * exp (-(s / 2) * t)) = t * exp (-(s / 2) * t) := by
          field_simp [hs.ne']
        linarith
      exact le_trans (mul_le_mul_of_nonneg_left h1 ht.le) h2)
    hbound_int
    (by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t _ x _
      have h1 : HasDerivAt (fun y : ℝ => -y * t - einInt t) (-t) x := by
        simpa using ((hasDerivAt_id' x).neg.mul_const t).sub_const (einInt t)
      have h2 := h1.exp
      convert h2 using 1
      ring)
  have hint_deriv : IntegrableOn (fun t : ℝ => -t * exp (-s * t - einInt t)) (Set.Ioi 0) :=
    hparam.1
  have hderiv_eq : ∫ t in Set.Ioi (0 : ℝ), -t * exp (-s * t - einInt t) = -adjP (s + 1) / s := by
    have hlim_int : Tendsto (fun T : ℝ =>
        (∫ t in (0 : ℝ)..T, exp (-(s + 1) * t - einInt t)) +
        s * (∫ t in (0 : ℝ)..T, -t * exp (-s * t - einInt t)))
        atTop (𝓝 (adjP (s + 1) + s * ∫ t in Set.Ioi (0 : ℝ), -t * exp (-s * t - einInt t))) :=
      (intervalIntegral_tendsto_integral_Ioi 0 (integrableOn_adjP (by linarith)) tendsto_id).add
        ((intervalIntegral_tendsto_integral_Ioi 0 hint_deriv tendsto_id).const_mul s)
    have hlim_zero : Tendsto (fun T : ℝ => T * exp (-s * T - einInt T)) atTop (𝓝 0) := by
      refine squeeze_zero_norm' (a := fun T : ℝ => (2 / s) * exp (-(s / 2) * T)) ?_ ?_
      · filter_upwards [eventually_ge_atTop (0 : ℝ)] with T hT
        rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hT (exp_pos _).le)]
        have h1 : exp (-s * T - einInt T) ≤ exp (-s * T) :=
          exp_le_exp.mpr (by linarith [einInt_nonneg hT])
        have hexp : (s / 2) * T ≤ exp ((s / 2) * T) := by linarith [add_one_le_exp ((s / 2) * T)]
        have hmul : ((s / 2) * T) * exp (-s * T) ≤ exp ((s / 2) * T) * exp (-s * T) :=
          mul_le_mul_of_nonneg_right hexp (exp_pos _).le
        rw [← exp_add, show (s / 2) * T + -s * T = -(s / 2) * T by ring] at hmul
        have := mul_le_mul_of_nonneg_left hmul (show 0 ≤ 2 / s by positivity)
        have hsimp : (2 / s) * ((s / 2) * T * exp (-s * T)) = T * exp (-s * T) := by
          field_simp [hs.ne']
        exact le_trans (mul_le_mul_of_nonneg_left h1 hT) (by linarith)
      · have hneg : Tendsto (fun T : ℝ => -(s / 2) * T) atTop atBot :=
          Tendsto.const_mul_atTop_of_neg (by linarith) tendsto_id
        simpa using (tendsto_exp_atBot.comp hneg).const_mul (2 / s)
    have hftc : ∀ T : ℝ,
        (∫ t in (0 : ℝ)..T, exp (-(s + 1) * t - einInt t)) +
        s * (∫ t in (0 : ℝ)..T, -t * exp (-s * t - einInt t)) =
        T * exp (-s * T - einInt T) := by
      intro T
      have hcont1 := continuous_exp_neg_mul_sub_einInt (s + 1)
      have hcont2 : Continuous (fun t : ℝ => (-s * t) * exp (-s * t - einInt t)) :=
        (continuous_const.mul continuous_id).mul (continuous_exp_neg_mul_sub_einInt s)
      have hsum : (∫ t in (0 : ℝ)..T, exp (-(s + 1) * t - einInt t)) +
          s * (∫ t in (0 : ℝ)..T, -t * exp (-s * t - einInt t)) =
          ∫ t in (0 : ℝ)..T, (exp (-(s + 1) * t - einInt t) + (-s * t) * exp (-s * t - einInt t)) := by
        rw [← intervalIntegral.integral_const_mul,
          ← intervalIntegral.integral_add (hcont1.intervalIntegrable 0 T)]
        · apply intervalIntegral.integral_congr
          intro t _
          dsimp only
          ring
        · exact ((continuous_const.mul (continuous_id.neg.mul
            (continuous_exp_neg_mul_sub_einInt s))).intervalIntegrable 0 T)
      rw [hsum, intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun x _ => hasDerivAt_mul_exp_neg_einInt s x)
        ((hcont1.add hcont2).intervalIntegrable 0 T)]
      simp
    simp_rw [hftc] at hlim_int
    have hzero := tendsto_nhds_unique hlim_int hlim_zero
    rw [eq_div_iff hs.ne']
    linarith
  rw [← hderiv_eq]
  exact hparam.2

private lemma continuousOn_adjP : ContinuousOn adjP (Set.Ioi 0) :=
  fun _ hs => (hasDerivAt_adjP hs).continuousAt.continuousWithinAt

private lemma adjP_two_add_integral :
    adjP 2 + ∫ t in (1 : ℝ)..2, adjP (t + 1) / t = adjP 1 := by
  have hderiv : ∀ t ∈ Set.uIcc (1 : ℝ) 2,
      HasDerivAt (fun x => -adjP x) (adjP (t + 1) / t) t := by
    intro t ht
    rw [Set.uIcc_of_le (by norm_num : (1 : ℝ) ≤ 2)] at ht
    have h := (hasDerivAt_adjP (by linarith [ht.1])).fun_neg
    simpa [neg_div] using h
  have hint : IntervalIntegrable (fun t : ℝ => adjP (t + 1) / t) volume 1 2 := by
    apply ContinuousOn.intervalIntegrable
    rw [Set.uIcc_of_le (by norm_num : (1 : ℝ) ≤ 2)]
    refine (continuousOn_adjP.comp (continuousOn_id.add continuousOn_const)
      (fun t ht => by show (0 : ℝ) < t + 1; linarith [ht.1])).div
      continuousOn_id (fun t ht => by linarith [ht.1])
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  ring

private lemma adjP_two_le : adjP 2 ≤ 5 / 12 := by
  have hsplit : adjP 2 = (∫ t in Set.Ioc (0 : ℝ) 1, exp (-2 * t - einInt t)) +
      (∫ t in Set.Ioi (1 : ℝ), exp (-2 * t - einInt t)) := by
    unfold adjP
    have hunion : Set.Ioi (0 : ℝ) = Set.Ioc 0 1 ∪ Set.Ioi 1 := by
      ext t; simp only [Set.mem_Ioi, Set.mem_union, Set.mem_Ioc]
      constructor
      · intro ht; by_cases h : t ≤ 1 <;> [exact Or.inl ⟨ht, h⟩; exact Or.inr (by linarith)]
      · rintro (⟨ht, _⟩ | ht) <;> linarith
    rw [hunion, setIntegral_union Set.Ioc_disjoint_Ioi_same measurableSet_Ioi
      ((integrableOn_adjP (s := 2) (by norm_num)).mono_set (fun t ht => ht.1))
      ((integrableOn_adjP (s := 2) (by norm_num)).mono_set (fun t ht => lt_trans zero_lt_one (Set.mem_Ioi.mp ht)))]
  have hpart1 : ∫ t in Set.Ioc (0 : ℝ) 1, exp (-2 * t - einInt t) ≤
      (2 / 5 : ℝ) * (1 - exp (-(5 / 2 : ℝ))) := by
    have hcont : Continuous (fun t : ℝ => exp (-(5 / 2 : ℝ) * t)) :=
      continuous_exp.comp (continuous_const.mul continuous_id)
    have hval : ∫ t in Set.Ioc (0 : ℝ) 1, exp (-(5 / 2 : ℝ) * t) =
        (2 / 5 : ℝ) * (1 - exp (-(5 / 2 : ℝ))) := by
      rw [← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
      have hd : ∀ x ∈ Set.uIcc (0 : ℝ) 1,
          HasDerivAt (fun t : ℝ => -(2 / 5 : ℝ) * exp (-(5 / 2 : ℝ) * t))
            (exp (-(5 / 2 : ℝ) * x)) x := by
        intro x _
        have h1 : HasDerivAt (fun t : ℝ => -(5 / 2 : ℝ) * t) (-(5 / 2 : ℝ)) x := by
          simpa using (hasDerivAt_id' x).const_mul (-(5 / 2 : ℝ))
        have h2 := h1.exp.const_mul (-(2 / 5 : ℝ))
        convert h2 using 1
        ring
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hcont.intervalIntegrable 0 1)]
      simp; ring
    rw [← hval]
    apply setIntegral_mono_on
      ((integrableOn_adjP (s := 2) (by norm_num)).mono_set (fun t ht => ht.1))
      hcont.integrableOn_Ioc measurableSet_Ioc
    intro t ht
    exact exp_le_exp.mpr (by linarith [half_mul_le_einInt ht.1.le ht.2])
  have hpart2 : ∫ t in Set.Ioi (1 : ℝ), exp (-2 * t - einInt t) ≤
      exp (-(5 / 2 : ℝ)) / 2 := by
    have hval : ∫ t in Set.Ioi (1 : ℝ), exp (-(1 / 2 : ℝ)) * exp (-2 * t) =
        exp (-(5 / 2 : ℝ)) / 2 := by
      rw [integral_const_mul, integral_exp_mul_Ioi (a := -2) (by norm_num) 1]
      have : exp (-(1 / 2 : ℝ)) * exp (-2 * 1) = exp (-(5 / 2 : ℝ)) := by
        rw [← exp_add]; congr 1; norm_num
      linarith [show exp (-(1 / 2 : ℝ)) * (-exp (-2 * 1) / -2) =
        exp (-(1 / 2 : ℝ)) * exp (-2 * 1) / 2 by ring]
    rw [← hval]
    apply setIntegral_mono_on
      ((integrableOn_adjP (s := 2) (by norm_num)).mono_set (fun t ht => lt_trans zero_lt_one (Set.mem_Ioi.mp ht)))
      ((integrableOn_exp_mul_Ioi (a := -2) (by norm_num) 1).const_mul _) measurableSet_Ioi
    intro t ht
    rw [← exp_add]
    have hI : 1 / 2 ≤ einInt t := le_trans (by norm_num : (1 / 2 : ℝ) ≤ 1 / 2)
      (le_trans (by simpa using half_mul_le_einInt (by norm_num : (0 : ℝ) ≤ 1) le_rfl)
        (einInt_mono (by norm_num) ht.le))
    exact exp_le_exp.mpr (by linarith)
  have hexp_ub : exp (-(5 / 2 : ℝ)) ≤ 1 / 6 := by
    rw [exp_neg]
    have hlb : (6 : ℝ) ≤ exp (5 / 2) := by
      have h := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 5 / 2) 3
      simp [Finset.sum_range_succ, Nat.factorial] at h
      linarith
    exact (inv_le_comm₀ (exp_pos _) (by norm_num)).mpr (by linarith)
  linarith

private lemma adjP_two_mul_log_three_le_adjP_one : adjP 2 * log 3 ≤ adjP 1 := by
  have h1 : (1 / 2 : ℝ) ≤ adjP 1 := by
    have := inv_add_one_le_adjP zero_lt_one
    norm_num at this
    exact this
  have hlog3 : log 3 ≤ 6 / 5 := by
    rw [log_le_iff_le_exp (by norm_num)]
    have h := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 6 / 5) 4
    simp [Finset.sum_range_succ, Nat.factorial] at h
    linarith
  have h2 := adjP_two_le
  have hnn : 0 ≤ log 3 := log_nonneg (by norm_num)
  nlinarith [adjP_pos (show (0 : ℝ) < 2 by norm_num)]

/-! ## Step 3: Compactly supported Ioi integrals and delay partial-sum recursions -/

private lemma setIntegral_Ioi_eq_intervalIntegral_of_eq_zero {g : ℝ → ℝ} {a b : ℝ}
    (hab : a ≤ b) (hzero : ∀ t, b ≤ t → g t = 0) :
    ∫ t in Set.Ioi a, g t = ∫ t in a..b, g t := by
  rw [intervalIntegral.integral_of_le hab, ← integral_indicator measurableSet_Ioi,
    ← integral_indicator measurableSet_Ioc]
  congr 1; funext t
  by_cases h1 : a < t
  · by_cases h2 : t ≤ b
    · simp [Set.indicator, h1, h2]
    · have hgt : b ≤ t := le_of_not_ge h2
      simp [Set.indicator, h1, h2, hzero t hgt]
  · simp [Set.indicator, h1]

private lemma integrableOn_Ioi_of_continuousOn_of_eq_zero {g : ℝ → ℝ} {a b : ℝ}
    (hab : a ≤ b) (hcont : ContinuousOn g (Set.Icc a b))
    (hzero : ∀ t, b ≤ t → g t = 0) :
    IntegrableOn g (Set.Ioi a) := by
  rw [← integrable_indicator_iff measurableSet_Ioi]
  have heq : Set.indicator (Set.Ioi a) g = Set.indicator (Set.Ioc a b) g := by
    funext t
    by_cases h1 : a < t
    · by_cases h2 : t ≤ b
      · simp [Set.indicator, h1, h2]
      · simp [Set.indicator, h1, h2, hzero t (le_of_not_ge h2)]
    · simp [Set.indicator, h1]
  rw [heq, integrable_indicator_iff measurableSet_Ioc]
  exact hcont.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self

private lemma continuousOn_setIntegral_Ioi_of_eq_zero {g : ℝ → ℝ} {c M : ℝ}
    (hcont : ContinuousOn g (Set.Ici c)) (hzero : ∀ t, M ≤ t → g t = 0) :
    ContinuousOn (fun s => ∫ t in Set.Ioi s, g t) (Set.Ici c) := by
  intro s hs
  let B := max (s + 1) M
  have hs_lt_B : s < B := lt_of_lt_of_le (lt_add_one s) (le_max_left _ _)
  have hB_ge : c ≤ B := le_trans hs hs_lt_B.le
  have hcont_cB : ContinuousOn g (Set.Icc c B) := hcont.mono (fun t ht => ht.1)
  have hint_cB : IntegrableOn g (Set.uIcc c B) volume := by
    rw [Set.uIcc_of_le hB_ge]; exact hcont_cB.integrableOn_Icc
  have hprim : ContinuousOn (fun x => ∫ t in x..B, g t) (Set.Icc c B) := by
    have h1 : ContinuousOn (fun x => ∫ t in c..x, g t) (Set.Icc c B) := by
      have := intervalIntegral.continuousOn_primitive_interval (a := c) (b := B) hint_cB
      rwa [Set.uIcc_of_le hB_ge] at this
    have h2 : ContinuousOn (fun x => (∫ t in c..B, g t) - (∫ t in c..x, g t)) (Set.Icc c B) :=
      continuousOn_const.sub h1
    refine h2.congr (fun x hx => ?_)
    have hadd := intervalIntegral.integral_add_adjacent_intervals
      ((hcont_cB.mono (by rw [Set.uIcc_of_le hx.1]; exact Set.Icc_subset_Icc_right hx.2)).intervalIntegrable (μ := volume))
      ((hcont_cB.mono (by rw [Set.uIcc_of_le hx.2]; exact Set.Icc_subset_Icc_left hx.1)).intervalIntegrable (μ := volume))
    linarith
  have hmem : Set.Icc c B ∈ 𝓝[Set.Ici c] s := by
    rw [mem_nhdsWithin]
    refine ⟨Set.Iio B, isOpen_Iio, hs_lt_B, fun x ⟨hx1, hx2⟩ => ⟨hx2, hx1.le⟩⟩
  have hcont_at : ContinuousWithinAt (fun x => ∫ t in x..B, g t) (Set.Ici c) s :=
    (hprim s ⟨hs, hs_lt_B.le⟩).mono_of_mem_nhdsWithin hmem
  refine hcont_at.congr_of_eventuallyEq ?_ ?_
  · rw [eventuallyEq_iff_exists_mem]
    refine ⟨Set.Icc c B, hmem, fun x hx => ?_⟩
    exact setIntegral_Ioi_eq_intervalIntegral_of_eq_zero hx.2
      (fun t ht => hzero t (le_trans (le_max_right _ _) ht))
  · exact setIntegral_Ioi_eq_intervalIntegral_of_eq_zero hs_lt_B.le
      (fun t ht => hzero t (le_trans (le_max_right _ _) ht))

private lemma hasDerivAt_setIntegral_Ioi_of_eq_zero {g : ℝ → ℝ} {c M s : ℝ}
    (hs : c < s) (hcont : ContinuousOn g (Set.Ici c)) (hzero : ∀ t, M ≤ t → g t = 0) :
    HasDerivAt (fun x => ∫ t in Set.Ioi x, g t) (-g s) s := by
  let B := max (s + 1) M
  have hB : s < B := lt_of_lt_of_le (lt_add_one s) (le_max_left _ _)
  let g' : ℝ → ℝ := fun t => g (max c t)
  have hg'_cont : Continuous g' :=
    hcont.comp_continuous (continuous_const.max continuous_id) (fun t => le_max_left c t)
  have hd : HasDerivAt (fun x => ∫ t in x..B, g' t) (-g' s) s :=
    intervalIntegral.integral_hasDerivAt_left
      (hg'_cont.intervalIntegrable s B)
      (hg'_cont.stronglyMeasurableAtFilter volume (𝓝 s))
      hg'_cont.continuousAt
  have hgs : g' s = g s := by simp [g', max_eq_right hs.le]
  rw [hgs] at hd
  refine hd.congr_of_eventuallyEq ?_
  filter_upwards [isOpen_Ioo.mem_nhds ⟨hs, hB⟩] with x hx
  rw [setIntegral_Ioi_eq_intervalIntegral_of_eq_zero hx.2.le
    (fun t ht => hzero t (le_trans (le_max_right _ _) ht))]
  apply intervalIntegral.integral_congr
  intro t ht
  rw [Set.uIcc_of_le hx.2.le] at ht
  simp [g', max_eq_right (le_trans hx.1.le ht.1)]

private lemma monotone_two_to_M {g : ℝ → ℝ} {M : ℝ} (hM : 3 ≤ M)
    (hcont : ContinuousOn g (Set.Icc 2 M))
    (h1 : ∀ s ∈ Set.Ioo (2 : ℝ) 3, ∃ g', HasDerivAt g g' s ∧ 0 ≤ g')
    (h2 : ∀ s ∈ Set.Ioo (3 : ℝ) M, ∃ g', HasDerivAt g g' s ∧ 0 ≤ g') :
    g 2 ≤ g M := by
  have h23 : g 2 ≤ g 3 := by
    obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope g (fun s => deriv g s)
      (by norm_num : (2 : ℝ) < 3)
      (hcont.mono (Set.Icc_subset_Icc_right hM))
      (fun s hs => by obtain ⟨g', hg', _⟩ := h1 s hs; exact hg'.deriv ▸ hg')
    obtain ⟨g', hg', hnn⟩ := h1 c hc
    rw [hg'.deriv] at hslope
    have : (g 3 - g 2) / (3 - 2) = g' := hslope.symm
    linarith
  have h3M : g 3 ≤ g M := by
    rcases eq_or_lt_of_le hM with rfl | hlt
    · exact le_rfl
    · obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope g (fun s => deriv g s)
        hlt
        (hcont.mono (Set.Icc_subset_Icc_left (by norm_num : (2 : ℝ) ≤ 3)))
        (fun s hs => by obtain ⟨g', hg', _⟩ := h2 s hs; exact hg'.deriv ▸ hg')
      obtain ⟨g', hg', hnn⟩ := h2 c hc
      rw [hg'.deriv] at hslope
      have hpos : 0 < M - 3 := by linarith
      have : 0 ≤ (g M - g 3) / (M - 3) := by linarith
      have := (div_nonneg_iff.mp this)
      rcases this with ⟨hnum, _⟩ | ⟨_, hden⟩ <;> linarith
  exact le_trans h23 h3M

private lemma continuousOn_sliding_integral {w : ℝ → ℝ} {c : ℝ}
    (hw : ContinuousOn w (Set.Ici c)) :
    ContinuousOn (fun s => ∫ t in (s - 1)..s, w t) (Set.Ici (c + 1)) := by
  intro s hs
  let B := s + 1
  have hB : c ≤ B := by linarith [Set.mem_Ici.mp hs]
  have hw_cc : ContinuousOn w (Set.Icc c B) := hw.mono (fun t ht => ht.1)
  have hint_cB : IntegrableOn w (Set.uIcc c B) volume := by
    rw [Set.uIcc_of_le hB]; exact hw_cc.integrableOn_Icc
  have hprim : ContinuousOn (fun x => ∫ t in c..x, w t) (Set.Icc c B) := by
    have := intervalIntegral.continuousOn_primitive_interval (a := c) (b := B) hint_cB
    rwa [Set.uIcc_of_le hB] at this
  have hsub : ContinuousOn (fun x => (∫ t in c..x, w t) - (∫ t in c..(x - 1), w t)) (Set.Icc (c + 1) B) :=
    (hprim.mono (Set.Icc_subset_Icc_left (by linarith))).sub
      (hprim.comp (continuousOn_id.sub continuousOn_const)
        (fun x hx => ⟨by linarith [hx.1], by linarith [hx.2]⟩))
  have hmem : Set.Icc (c + 1) B ∈ 𝓝[Set.Ici (c + 1)] s := by
    rw [mem_nhdsWithin]
    refine ⟨Set.Iio B, isOpen_Iio, lt_add_one s, fun x ⟨hx1, hx2⟩ => ⟨hx2, hx1.le⟩⟩
  have hcat := (hsub s ⟨hs, (lt_add_one s).le⟩).mono_of_mem_nhdsWithin hmem
  refine hcat.congr_of_eventuallyEq ?_ ?_
  · rw [eventuallyEq_iff_exists_mem]
    refine ⟨Set.Icc (c + 1) B, hmem, fun x hx => ?_⟩
    have hadd := intervalIntegral.integral_add_adjacent_intervals (μ := volume) (a := c) (b := x - 1) (c := x)
      ((hw_cc.mono (by rw [Set.uIcc_of_le (by linarith [hx.1])]; exact fun t ht => ⟨ht.1, by linarith [ht.2, hx.2]⟩)).intervalIntegrable)
      ((hw_cc.mono (by rw [Set.uIcc_of_le (by linarith : x - 1 ≤ x)]; exact fun t ht => ⟨by linarith [ht.1, hx.1], ht.2.trans hx.2⟩)).intervalIntegrable)
    linarith
  · have hadd := intervalIntegral.integral_add_adjacent_intervals (μ := volume) (a := c) (b := s - 1) (c := s)
      ((hw_cc.mono (by rw [Set.uIcc_of_le (by linarith [Set.mem_Ici.mp hs])]; exact fun t ht => ⟨ht.1, by linarith [ht.2]⟩)).intervalIntegrable)
      ((hw_cc.mono (by rw [Set.uIcc_of_le (by linarith : s - 1 ≤ s)]; exact fun t ht => ⟨by linarith [ht.1, Set.mem_Ici.mp hs], by linarith [ht.2]⟩)).intervalIntegrable)
    linarith

private lemma hasDerivAt_sliding_integral {w : ℝ → ℝ} {c s : ℝ}
    (hs : c + 1 < s) (hw : ContinuousOn w (Set.Ici c)) :
    HasDerivAt (fun x => ∫ t in (x - 1)..x, w t) (w s - w (s - 1)) s := by
  let w' : ℝ → ℝ := fun t => w (max c t)
  have hw'_cont : Continuous w' :=
    hw.comp_continuous (continuous_const.max continuous_id) (fun t => le_max_left c t)
  have hd1 : HasDerivAt (fun x => ∫ t in c..x, w' t) (w' s) s :=
    intervalIntegral.integral_hasDerivAt_right
      (hw'_cont.intervalIntegrable c s)
      (hw'_cont.stronglyMeasurableAtFilter volume (𝓝 s))
      hw'_cont.continuousAt
  have hd2 : HasDerivAt (fun x => ∫ t in c..(x - 1), w' t) (w' (s - 1)) s := by
    have h := intervalIntegral.integral_hasDerivAt_right
      (hw'_cont.intervalIntegrable c (s - 1))
      (hw'_cont.stronglyMeasurableAtFilter volume (𝓝 (s - 1)))
      hw'_cont.continuousAt
    have hcomp := h.comp s ((hasDerivAt_id' s).sub_const 1)
    simpa [Function.comp_def] using hcomp
  have hw1 : w' s = w s := by simp [w', max_eq_right (by linarith : c ≤ s)]
  have hw2 : w' (s - 1) = w (s - 1) := by simp [w', max_eq_right (by linarith : c ≤ s - 1)]
  rw [hw1] at hd1
  rw [hw2] at hd2
  refine (hd1.fun_sub hd2).congr_of_eventuallyEq ?_
  filter_upwards [isOpen_Ioi.mem_nhds hs] with x hx
  have h1 : ∫ t in c..x, w' t = ∫ t in c..x, w t := by
    apply intervalIntegral.integral_congr
    intro t ht; rw [Set.uIcc_of_le (by linarith [Set.mem_Ioi.mp hx])] at ht
    simp [w', max_eq_right ht.1]
  have h2 : ∫ t in c..(x - 1), w' t = ∫ t in c..(x - 1), w t := by
    apply intervalIntegral.integral_congr
    intro t ht; rw [Set.uIcc_of_le (by linarith [Set.mem_Ioi.mp hx])] at ht
    simp [w', max_eq_right ht.1]
  rw [h1, h2]
  have hadd := intervalIntegral.integral_add_adjacent_intervals (μ := volume) (a := c) (b := x - 1) (c := x)
    ((hw.mono (by rw [Set.uIcc_of_le (by linarith [Set.mem_Ioi.mp hx])]; exact fun t ht => ht.1)).intervalIntegrable)
    ((hw.mono (by rw [Set.uIcc_of_le (by linarith : x - 1 ≤ x)]; exact fun t ht => by show c ≤ t; linarith [ht.1, Set.mem_Ioi.mp hx])).intervalIntegrable)
  linarith

private lemma continuousOn_max_sliding_integral {w : ℝ → ℝ} (hw : ContinuousOn w (Set.Ici 2)) :
    ContinuousOn (fun s => ∫ t in (max (2 : ℝ) (s - 1))..s, w t) (Set.Ici 2) := by
  intro s hs
  let B := s + 1
  have hB : (2 : ℝ) ≤ B := by linarith [Set.mem_Ici.mp hs]
  have hw_cc : ContinuousOn w (Set.Icc 2 B) := hw.mono (fun t ht => ht.1)
  have hint_2B : IntegrableOn w (Set.uIcc 2 B) volume := by
    rw [Set.uIcc_of_le hB]; exact hw_cc.integrableOn_Icc
  have hprim : ContinuousOn (fun x => ∫ t in (2 : ℝ)..x, w t) (Set.Icc 2 B) := by
    have := intervalIntegral.continuousOn_primitive_interval (a := 2) (b := B) hint_2B
    rwa [Set.uIcc_of_le hB] at this
  have hsub : ContinuousOn (fun x => (∫ t in (2 : ℝ)..x, w t) - (∫ t in (2 : ℝ)..(max 2 (x - 1)), w t))
      (Set.Icc 2 B) :=
    hprim.sub (hprim.comp (continuousOn_const.sup (continuousOn_id.sub continuousOn_const))
      (fun x hx => ⟨le_max_left _ _, max_le hB (by linarith [hx.2])⟩))
  have hmem : Set.Icc 2 B ∈ 𝓝[Set.Ici 2] s := by
    rw [mem_nhdsWithin]
    refine ⟨Set.Iio B, isOpen_Iio, lt_add_one s, fun x ⟨hx1, hx2⟩ => ⟨hx2, hx1.le⟩⟩
  have hcat := (hsub s ⟨hs, (lt_add_one s).le⟩).mono_of_mem_nhdsWithin hmem
  refine hcat.congr_of_eventuallyEq ?_ ?_
  · rw [eventuallyEq_iff_exists_mem]
    refine ⟨Set.Icc 2 B, hmem, fun x hx => ?_⟩
    have hle : max (2 : ℝ) (x - 1) ≤ x := max_le hx.1 (by linarith)
    have hadd := intervalIntegral.integral_add_adjacent_intervals (μ := volume) (a := 2) (b := max 2 (x - 1)) (c := x)
      ((hw_cc.mono (by rw [Set.uIcc_of_le (le_max_left _ _)]; exact fun t ht => ⟨ht.1, ht.2.trans (hle.trans hx.2)⟩)).intervalIntegrable)
      ((hw_cc.mono (by rw [Set.uIcc_of_le hle]; exact fun t ht => ⟨le_trans (le_max_left _ _) ht.1, ht.2.trans hx.2⟩)).intervalIntegrable)
    linarith
  · have hle : max (2 : ℝ) (s - 1) ≤ s := max_le hs (by linarith)
    have hadd := intervalIntegral.integral_add_adjacent_intervals (μ := volume) (a := 2) (b := max 2 (s - 1)) (c := s)
      ((hw_cc.mono (by rw [Set.uIcc_of_le (le_max_left _ _)]; exact fun t ht => ⟨ht.1, by linarith [ht.2, hle]⟩)).intervalIntegrable)
      ((hw_cc.mono (by rw [Set.uIcc_of_le hle]; exact fun t ht => ⟨le_trans (le_max_left _ _) ht.1, by linarith [ht.2]⟩)).intervalIntegrable)
    linarith

private lemma hasDerivAt_max_sliding_Ioo {w : ℝ → ℝ} {s : ℝ} (hs2 : 2 < s) (hs3 : s < 3)
    (hw : ContinuousOn w (Set.Ici 2)) :
    HasDerivAt (fun x => ∫ t in (max (2 : ℝ) (x - 1))..x, w t) (w s) s := by
  let w' : ℝ → ℝ := fun t => w (max 2 t)
  have hw'_cont : Continuous w' :=
    hw.comp_continuous (continuous_const.max continuous_id) (fun t => le_max_left 2 t)
  have hd : HasDerivAt (fun x => ∫ t in (2 : ℝ)..x, w' t) (w' s) s :=
    intervalIntegral.integral_hasDerivAt_right
      (hw'_cont.intervalIntegrable 2 s)
      (hw'_cont.stronglyMeasurableAtFilter volume (𝓝 s))
      hw'_cont.continuousAt
  have hws : w' s = w s := by simp [w', max_eq_right hs2.le]
  rw [hws] at hd
  refine hd.congr_of_eventuallyEq ?_
  filter_upwards [isOpen_Ioo.mem_nhds ⟨hs2, hs3⟩] with x hx
  rw [max_eq_left (by linarith [hx.2])]
  apply intervalIntegral.integral_congr
  intro t ht
  rw [Set.uIcc_of_le hx.1.le] at ht
  simp [w', max_eq_right ht.1]

private lemma hasDerivAt_max_sliding_Ioi {w : ℝ → ℝ} {s : ℝ} (hs3 : 3 < s)
    (hw : ContinuousOn w (Set.Ici 2)) :
    HasDerivAt (fun x => ∫ t in (max (2 : ℝ) (x - 1))..x, w t) (w s - w (s - 1)) s := by
  have hd := hasDerivAt_sliding_integral (c := 2) (by linarith) hw
  refine hd.congr_of_eventuallyEq ?_
  filter_upwards [isOpen_Ioi.mem_nhds hs3] with x hx
  rw [max_eq_right (by linarith [Set.mem_Ioi.mp hx])]

/-- Odd partial sum of a delay-term sequence. -/
def oddPart (d : ℕ → ℝ → ℝ) (N : ℕ) (s : ℝ) : ℝ :=
  ∑ n ∈ range N, if n % 2 = 1 then d n s else 0

/-- Even partial sum of a delay-term sequence. -/
def evenPart (d : ℕ → ℝ → ℝ) (N : ℕ) (s : ℝ) : ℝ :=
  ∑ n ∈ range N, if 0 < n ∧ n % 2 = 0 then d n s else 0

/-- Upper sieve partial function `F_N = 1 + O_N`. -/
def FN (d : ℕ → ℝ → ℝ) (N : ℕ) (s : ℝ) : ℝ := 1 + oddPart d N s

/-- Lower sieve partial function `f_N = 1 - E_N`. -/
def fN (d : ℕ → ℝ → ℝ) (N : ℕ) (s : ℝ) : ℝ := 1 - evenPart d N s

/-- Constant value `C_N = 3 + ∫₃^∞ E_{N-1}(t - 1) dt` of `s * F_N(s)` on `[1, 3]`. -/
def CN (d : ℕ → ℝ → ℝ) (N : ℕ) : ℝ :=
  3 + ∫ t in Set.Ioi (3 : ℝ), evenPart d (N - 1) (t - 1)

section DelayRec
variable (d : ℕ → ℝ → ℝ)
  (hd0 : ∀ s, d 0 s = 0)
  (hd1 : ∀ s, d 1 s = max (3 - s) 0 / s)
  (hd2 : ∀ n s, d (n + 2) s =
    (∫ t in Set.Ioi (if (n + 2) % 2 = 1 then max s 3 else s), d (n + 1) (t - 1)) / s)

include hd0 hd1 hd2

private lemma d_nonneg (n : ℕ) (s : ℝ) (hs : if n % 2 = 1 then 1 ≤ s else 2 ≤ s) : 0 ≤ d n s := by
  induction n using Nat.twoStepInduction generalizing s with
  | zero => rw [hd0]
  | one =>
      norm_num at hs
      rw [hd1]
      positivity
  | more n _ ih1 =>
      rw [hd2]
      apply div_nonneg
      · apply setIntegral_nonneg measurableSet_Ioi
        intro t ht
        have ht' := Set.mem_Ioi.mp ht
        apply ih1
        by_cases ho : (n + 2) % 2 = 1
        · have hp : (n + 1) % 2 ≠ 1 := by omega
          rw [if_neg hp]
          rw [if_pos ho] at ht'
          linarith [le_max_right s 3]
        · have hp : (n + 1) % 2 = 1 := by omega
          rw [if_pos hp]
          rw [if_neg ho] at ht' hs
          linarith
      · split_ifs at hs <;> linarith

private lemma d_eq_zero_of_ge (n : ℕ) (s : ℝ) (hs : (n : ℝ) + 2 ≤ s) : d n s = 0 := by
  induction n using Nat.twoStepInduction generalizing s with
  | zero => rw [hd0]
  | one =>
      simp only [Nat.cast_one] at hs
      rw [hd1, max_eq_right (by linarith : 3 - s ≤ 0), zero_div]
  | more n _ ih1 =>
      rw [hd2, setIntegral_eq_zero_of_forall_eq_zero, zero_div]
      intro t ht
      apply ih1
      have ht' := Set.mem_Ioi.mp ht
      by_cases ho : (n + 2) % 2 = 1
      · rw [if_pos ho] at ht'
        push_cast at hs ⊢
        linarith [le_max_left s 3]
      · rw [if_neg ho] at ht'
        push_cast at hs ⊢
        linarith

private lemma d_continuousOn (n : ℕ) :
    ContinuousOn (d n) (if n % 2 = 1 then Set.Ici 1 else Set.Ici 2) := by
  induction n using Nat.twoStepInduction with
  | zero =>
      simp only [Nat.zero_mod, zero_ne_one, ↓reduceIte]
      exact continuousOn_const.congr (fun s _ => hd0 s)
  | one =>
      simp only [Nat.one_mod, ↓reduceIte]
      have hc : ContinuousOn (fun s : ℝ => max (3 - s) 0 / s) (Set.Ici 1) :=
        ((continuousOn_const.sub continuousOn_id).sup continuousOn_const).div
          continuousOn_id (fun s hs => by linarith [Set.mem_Ici.mp hs])
      exact hc.congr (fun s _ => hd1 s)
  | more n _ ih1 =>
      have hshift_zero : ∀ t : ℝ, (n : ℝ) + 4 ≤ t → d (n + 1) (t - 1) = 0 := by
        intro t ht
        apply d_eq_zero_of_ge d hd0 hd1 hd2 (n + 1) (t - 1)
        push_cast; linarith
      by_cases ho : (n + 2) % 2 = 1
      · have hp : (n + 1) % 2 ≠ 1 := by omega
        rw [if_neg hp] at ih1
        rw [if_pos ho]
        have hshift_cont : ContinuousOn (fun t : ℝ => d (n + 1) (t - 1)) (Set.Ici 3) :=
          ih1.comp (continuousOn_id.sub continuousOn_const)
            (fun t ht => by show (2 : ℝ) ≤ t - 1; linarith [Set.mem_Ici.mp ht])
        have hint_cont : ContinuousOn (fun u : ℝ => ∫ t in Set.Ioi u, d (n + 1) (t - 1)) (Set.Ici 3) :=
          continuousOn_setIntegral_Ioi_of_eq_zero hshift_cont hshift_zero
        have hcomp : ContinuousOn (fun s : ℝ => ∫ t in Set.Ioi (max s 3), d (n + 1) (t - 1)) (Set.Ici 1) :=
          hint_cont.comp (continuousOn_id.sup continuousOn_const)
            (fun s _ => Set.mem_Ici.mpr (le_max_right s 3))
        have hdiv : ContinuousOn (fun s : ℝ => (∫ t in Set.Ioi (max s 3), d (n + 1) (t - 1)) / s) (Set.Ici 1) :=
          hcomp.div continuousOn_id (fun s hs => by linarith [Set.mem_Ici.mp hs])
        exact hdiv.congr (fun s _ => by rw [hd2, if_pos ho])
      · have hp : (n + 1) % 2 = 1 := by omega
        rw [if_pos hp] at ih1
        rw [if_neg ho]
        have hshift_cont : ContinuousOn (fun t : ℝ => d (n + 1) (t - 1)) (Set.Ici 2) :=
          ih1.comp (continuousOn_id.sub continuousOn_const)
            (fun t ht => by show (1 : ℝ) ≤ t - 1; linarith [Set.mem_Ici.mp ht])
        have hint_cont : ContinuousOn (fun u : ℝ => ∫ t in Set.Ioi u, d (n + 1) (t - 1)) (Set.Ici 2) :=
          continuousOn_setIntegral_Ioi_of_eq_zero hshift_cont hshift_zero
        have hdiv : ContinuousOn (fun s : ℝ => (∫ t in Set.Ioi s, d (n + 1) (t - 1)) / s) (Set.Ici 2) :=
          hint_cont.div continuousOn_id (fun s hs => by linarith [Set.mem_Ici.mp hs])
        exact hdiv.congr (fun s _ => by rw [hd2, if_neg ho])

private lemma d_integrableOn_shift (n : ℕ) (a : ℝ) (ha : if n % 2 = 1 then 2 ≤ a else 3 ≤ a) :
    IntegrableOn (fun t : ℝ => d n (t - 1)) (Set.Ioi a) := by
  let B := max a ((n : ℝ) + 3)
  refine integrableOn_Ioi_of_continuousOn_of_eq_zero (b := B) (le_max_left _ _) ?_ ?_
  · have hc := d_continuousOn d hd0 hd1 hd2 n
    by_cases ho : n % 2 = 1
    · rw [if_pos ho] at hc ha
      exact hc.comp (continuousOn_id.sub continuousOn_const)
        (fun t ht => by show (1 : ℝ) ≤ t - 1; linarith [ht.1])
    · rw [if_neg ho] at hc ha
      exact hc.comp (continuousOn_id.sub continuousOn_const)
        (fun t ht => by show (2 : ℝ) ≤ t - 1; linarith [ht.1])
  · intro t ht
    exact d_eq_zero_of_ge d hd0 hd1 hd2 n (t - 1) (by linarith [le_max_right a ((n : ℝ) + 3)])

private lemma oddPart_nonneg (N : ℕ) {s : ℝ} (hs : 1 ≤ s) : 0 ≤ oddPart d N s := by
  unfold oddPart
  apply Finset.sum_nonneg
  intro n _
  split_ifs with h
  · exact d_nonneg d hd0 hd1 hd2 n s (by rw [if_pos h]; exact hs)
  · exact le_rfl

private lemma evenPart_nonneg (N : ℕ) {s : ℝ} (hs : 2 ≤ s) : 0 ≤ evenPart d N s := by
  unfold evenPart
  apply Finset.sum_nonneg
  intro n _
  split_ifs with h
  · exact d_nonneg d hd0 hd1 hd2 n s (by rw [if_neg (by omega)]; exact hs)
  · exact le_rfl

private lemma oddPart_mono_N {N M : ℕ} (hNM : N ≤ M) {s : ℝ} (hs : 1 ≤ s) :
    oddPart d N s ≤ oddPart d M s := by
  unfold oddPart
  apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hNM)
  intro n _ _
  split_ifs with h
  · exact d_nonneg d hd0 hd1 hd2 n s (by rw [if_pos h]; exact hs)
  · exact le_rfl

private lemma evenPart_mono_N {N M : ℕ} (hNM : N ≤ M) {s : ℝ} (hs : 2 ≤ s) :
    evenPart d N s ≤ evenPart d M s := by
  unfold evenPart
  apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hNM)
  intro n _ _
  split_ifs with h
  · exact d_nonneg d hd0 hd1 hd2 n s (by rw [if_neg (by omega)]; exact hs)
  · exact le_rfl

private lemma oddPart_eq_zero_of_ge (N : ℕ) {s : ℝ} (hs : (N : ℝ) + 2 ≤ s) : oddPart d N s = 0 := by
  unfold oddPart
  apply Finset.sum_eq_zero
  intro n hn
  split_ifs
  · exact d_eq_zero_of_ge d hd0 hd1 hd2 n s (by
      have : (n : ℝ) < N := by exact_mod_cast Finset.mem_range.mp hn
      linarith)
  · rfl

private lemma evenPart_eq_zero_of_ge (N : ℕ) {s : ℝ} (hs : (N : ℝ) + 2 ≤ s) : evenPart d N s = 0 := by
  unfold evenPart
  apply Finset.sum_eq_zero
  intro n hn
  split_ifs
  · exact d_eq_zero_of_ge d hd0 hd1 hd2 n s (by
      have : (n : ℝ) < N := by exact_mod_cast Finset.mem_range.mp hn
      linarith)
  · rfl

private lemma continuousOn_oddPart (N : ℕ) : ContinuousOn (oddPart d N) (Set.Ici 1) := by
  unfold oddPart
  apply continuousOn_finset_sum
  intro n _
  by_cases h : n % 2 = 1
  · simp only [h, ↓reduceIte]
    have := d_continuousOn d hd0 hd1 hd2 n
    rwa [if_pos h] at this
  · simp only [h, ↓reduceIte]
    exact continuousOn_const

private lemma continuousOn_evenPart (N : ℕ) : ContinuousOn (evenPart d N) (Set.Ici 2) := by
  unfold evenPart
  apply continuousOn_finset_sum
  intro n _
  by_cases h : 0 < n ∧ n % 2 = 0
  · simp only [h, and_self, ↓reduceIte]
    have := d_continuousOn d hd0 hd1 hd2 n
    rwa [if_neg (by omega)] at this
  · simp only [h, ↓reduceIte]
    exact continuousOn_const

private lemma oddPart_rec (N : ℕ) (hN : 2 ≤ N) (s : ℝ) :
    oddPart d N s = max (3 - s) 0 / s +
      (∫ t in Set.Ioi (max s 3), evenPart d (N - 1) (t - 1)) / s := by
  obtain ⟨k, rfl⟩ : ∃ k, N = k + 2 := ⟨N - 2, by omega⟩
  unfold oddPart evenPart
  rw [show k + 2 - 1 = k + 1 by omega]
  rw [Finset.sum_range_succ', Finset.sum_range_succ']
  simp only [Nat.zero_mod, zero_ne_one, ↓reduceIte, add_zero, Nat.one_mod, hd1]
  rw [add_comm]
  congr 1
  rw [integral_finset_sum]
  · rw [Finset.sum_div, Finset.sum_range_succ']
    simp only [lt_self_iff_false, false_and, ↓reduceIte, integral_zero, zero_div, add_zero]
    apply Finset.sum_congr rfl
    intro m _
    by_cases hm : m % 2 = 1
    · have h1 : (m + 2) % 2 = 1 := by omega
      have h2 : 0 < m + 1 ∧ (m + 1) % 2 = 0 := by omega
      simp only [h1, h2, and_self, ↓reduceIte]
      rw [hd2 m s, if_pos h1]
    · have h1 : (m + 2) % 2 ≠ 1 := by omega
      have h2 : ¬(0 < m + 1 ∧ (m + 1) % 2 = 0) := by omega
      simp only [h1, h2, ↓reduceIte, integral_zero, zero_div]
  · intro m _
    by_cases hm : 0 < m ∧ m % 2 = 0
    · simp only [hm, and_self, ↓reduceIte]
      exact d_integrableOn_shift d hd0 hd1 hd2 m (max s 3)
        (by rw [if_neg (by omega)]; exact le_max_right s 3)
    · simp only [hm, ↓reduceIte]
      exact integrableOn_zero

private lemma evenPart_rec (N : ℕ) (hN : 1 ≤ N) (s : ℝ) (hs : 2 ≤ s) :
    evenPart d N s = (∫ t in Set.Ioi s, oddPart d (N - 1) (t - 1)) / s := by
  obtain ⟨k, rfl⟩ : ∃ k, N = k + 1 := ⟨N - 1, by omega⟩
  unfold evenPart oddPart
  simp only [Nat.add_sub_cancel]
  rw [Finset.sum_range_succ']
  simp only [lt_self_iff_false, false_and, ↓reduceIte, add_zero]
  rw [integral_finset_sum]
  · rw [Finset.sum_div]
    apply Finset.sum_congr rfl
    intro m _
    by_cases hm : m % 2 = 1
    · obtain ⟨j, rfl⟩ : ∃ j, m = j + 1 := ⟨m - 1, by omega⟩
      have h1 : 0 < j + 2 ∧ (j + 2) % 2 = 0 := by omega
      have h2 : (j + 2) % 2 ≠ 1 := by omega
      simp only [hm, h1, and_self, ↓reduceIte]
      rw [hd2 j s, if_neg h2]
    · have h1 : ¬(0 < m + 1 ∧ (m + 1) % 2 = 0) := by omega
      simp only [hm, h1, ↓reduceIte, integral_zero, zero_div]
  · intro m _
    by_cases hm : m % 2 = 1
    · simp only [hm, ↓reduceIte]
      exact d_integrableOn_shift d hd0 hd1 hd2 m s (by rw [if_pos hm]; exact hs)
    · simp only [hm, ↓reduceIte]
      exact integrableOn_zero

private lemma mul_FN_eq_of_le_three {N : ℕ} (hN : 2 ≤ N) {s : ℝ} (hs1 : 1 ≤ s) (hs3 : s ≤ 3) :
    s * FN d N s = CN d N := by
  have hs0 : s ≠ 0 := by linarith
  unfold FN CN
  rw [oddPart_rec d hd0 hd1 hd2 N hN s, max_eq_left (by linarith : 0 ≤ 3 - s),
    max_eq_right hs3]
  field_simp [hs0]
  ring

private lemma mul_FN_eq_of_ge_three {N : ℕ} (hN : 2 ≤ N) {s : ℝ} (hs3 : 3 ≤ s) :
    s * FN d N s = s + ∫ t in Set.Ioi s, evenPart d (N - 1) (t - 1) := by
  have hs0 : s ≠ 0 := by linarith
  unfold FN
  rw [oddPart_rec d hd0 hd1 hd2 N hN s, max_eq_right (by linarith : 3 - s ≤ 0),
    max_eq_left hs3, zero_div, zero_add]
  field_simp [hs0]

private lemma mul_fN_eq {N : ℕ} (hN : 1 ≤ N) {s : ℝ} (hs2 : 2 ≤ s) :
    s * fN d N s = s - ∫ t in Set.Ioi s, oddPart d (N - 1) (t - 1) := by
  have hs0 : s ≠ 0 := by linarith
  unfold fN
  rw [evenPart_rec d hd0 hd1 hd2 N hN s hs2]
  field_simp [hs0]

private lemma hasDerivAt_mul_FN_Ioo {N : ℕ} (hN : 2 ≤ N) {s : ℝ} (hs1 : 1 < s) (hs3 : s < 3) :
    HasDerivAt (fun x => x * FN d N x) 0 s := by
  refine (hasDerivAt_const s (CN d N)).congr_of_eventuallyEq ?_
  filter_upwards [isOpen_Ioo.mem_nhds ⟨hs1, hs3⟩] with x hx
  exact mul_FN_eq_of_le_three d hd0 hd1 hd2 hN hx.1.le hx.2.le

private lemma hasDerivAt_mul_FN_Ioi {N : ℕ} (hN : 2 ≤ N) {s : ℝ} (hs3 : 3 < s) :
    HasDerivAt (fun x => x * FN d N x) (fN d (N - 1) (s - 1)) s := by
  have hshift_cont : ContinuousOn (fun t : ℝ => evenPart d (N - 1) (t - 1)) (Set.Ici 3) :=
    (continuousOn_evenPart d hd0 hd1 hd2 (N - 1)).comp (continuousOn_id.sub continuousOn_const)
      (fun t ht => by show (2 : ℝ) ≤ t - 1; linarith [Set.mem_Ici.mp ht])
  have hshift_zero : ∀ t : ℝ, ((N - 1 : ℕ) : ℝ) + 3 ≤ t → evenPart d (N - 1) (t - 1) = 0 :=
    fun t ht => evenPart_eq_zero_of_ge d hd0 hd1 hd2 (N - 1) (by linarith)
  have hd_int := hasDerivAt_setIntegral_Ioi_of_eq_zero hs3 hshift_cont hshift_zero
  have hd : HasDerivAt (fun x => x + ∫ t in Set.Ioi x, evenPart d (N - 1) (t - 1))
      (1 - evenPart d (N - 1) (s - 1)) s := by
    simpa [sub_eq_add_neg] using (hasDerivAt_id' s).fun_add hd_int
  refine hd.congr_of_eventuallyEq ?_
  filter_upwards [isOpen_Ioi.mem_nhds hs3] with x hx
  exact mul_FN_eq_of_ge_three d hd0 hd1 hd2 hN hx.le

private lemma hasDerivAt_mul_fN {N : ℕ} (hN : 1 ≤ N) {s : ℝ} (hs2 : 2 < s) :
    HasDerivAt (fun x => x * fN d N x) (FN d (N - 1) (s - 1)) s := by
  have hshift_cont : ContinuousOn (fun t : ℝ => oddPart d (N - 1) (t - 1)) (Set.Ici 2) :=
    (continuousOn_oddPart d hd0 hd1 hd2 (N - 1)).comp (continuousOn_id.sub continuousOn_const)
      (fun t ht => by show (1 : ℝ) ≤ t - 1; linarith [Set.mem_Ici.mp ht])
  have hshift_zero : ∀ t : ℝ, ((N - 1 : ℕ) : ℝ) + 3 ≤ t → oddPart d (N - 1) (t - 1) = 0 :=
    fun t ht => oddPart_eq_zero_of_ge d hd0 hd1 hd2 (N - 1) (by linarith)
  have hd_int := hasDerivAt_setIntegral_Ioi_of_eq_zero hs2 hshift_cont hshift_zero
  have hd : HasDerivAt (fun x => x - ∫ t in Set.Ioi x, oddPart d (N - 1) (t - 1))
      (1 + oddPart d (N - 1) (s - 1)) s := by
    simpa [sub_neg_eq_add] using (hasDerivAt_id' s).fun_sub hd_int
  refine hd.congr_of_eventuallyEq ?_
  filter_upwards [isOpen_Ioi.mem_nhds hs2] with x hx
  exact mul_fN_eq d hd0 hd1 hd2 hN hx.le

private lemma mul_fN_eq_of_le_four {N : ℕ} (hN : 3 ≤ N) {s : ℝ} (hs2 : 2 ≤ s) (hs4 : s ≤ 4) :
    s * fN d N s = 2 * fN d N 2 + CN d (N - 1) * log (s - 1) := by
  have hcont : ContinuousOn (fun x => x * fN d N x) (Set.Icc 2 s) :=
    continuousOn_id.mul ((continuousOn_const.sub (continuousOn_evenPart d hd0 hd1 hd2 N)).mono
      (fun x hx => hx.1))
  have hderiv : ∀ x ∈ Set.Ioo (2 : ℝ) s,
      HasDerivAt (fun x => x * fN d N x) (CN d (N - 1) / (x - 1)) x := by
    intro x hx
    have hd := hasDerivAt_mul_fN d hd0 hd1 hd2 (by omega : 1 ≤ N) hx.1
    have hval : FN d (N - 1) (x - 1) = CN d (N - 1) / (x - 1) := by
      have hm := mul_FN_eq_of_le_three d hd0 hd1 hd2 (N := N - 1) (by omega)
        (s := x - 1) (by linarith [hx.1]) (by linarith [hx.2, hs4])
      rw [eq_div_iff (by linarith [hx.1]), mul_comm]
      exact hm
    rwa [hval] at hd
  have hint : IntervalIntegrable (fun x : ℝ => CN d (N - 1) / (x - 1)) volume 2 s := by
    apply ContinuousOn.intervalIntegrable
    rw [Set.uIcc_of_le hs2]
    exact continuousOn_const.div (continuousOn_id.sub continuousOn_const)
      (fun x hx => by linarith [hx.1])
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hs2 hcont hderiv hint
  have hlog_int : ∫ x in (2 : ℝ)..s, CN d (N - 1) / (x - 1) = CN d (N - 1) * log (s - 1) := by
    have h1 : ∫ x in (2 : ℝ)..s, CN d (N - 1) / (x - 1) =
        CN d (N - 1) * ∫ x in (2 : ℝ)..s, 1 / (x - 1) := by
      rw [← intervalIntegral.integral_const_mul]
      apply intervalIntegral.integral_congr
      intro x _; dsimp only; ring
    rw [h1]
    have h2 : ∫ x in (2 : ℝ)..s, 1 / (x - 1) = ∫ u in (1 : ℝ)..(s - 1), 1 / u := by
      simpa [show (2 : ℝ) - 1 = 1 by norm_num] using
        intervalIntegral.integral_comp_sub_right (fun u : ℝ => 1 / u) (1 : ℝ) (a := 2) (b := s)
    rw [h2, integral_one_div_of_pos zero_lt_one (by linarith), div_one]
  linarith

/-! ## Step 4: Adjoint monotonicity (J_N, Φ_N, Ψ_N) and final assembly -/

/-- Lemma J: `f_N(2) ≥ 0` (i.e. `E_N(2) ≤ 1`) for all `N ≥ 2`. -/
private lemma fN_two_nonneg {N : ℕ} (hN : 2 ≤ N) : 0 ≤ fN d N 2 := by
  let wF : ℝ → ℝ := fun t => t * FN d N t
  let wf : ℝ → ℝ := fun t => t * fN d N t
  let J : ℝ → ℝ := fun s =>
    (s - 1) * (wF s - wf s) - (∫ t in (s - 1)..s, wF t) + (∫ t in (max (2 : ℝ) (s - 1))..s, wf t)
  have hwF_cont : ContinuousOn wF (Set.Ici 1) :=
    continuousOn_id.mul (continuousOn_const.add (continuousOn_oddPart d hd0 hd1 hd2 N))
  have hwf_cont : ContinuousOn wf (Set.Ici 2) :=
    continuousOn_id.mul (continuousOn_const.sub (continuousOn_evenPart d hd0 hd1 hd2 N))
  let M : ℝ := (N : ℝ) + 4
  have hM : 3 ≤ M := by dsimp [M]; linarith [show (0 : ℝ) ≤ N by positivity]
  have hJ_cont : ContinuousOn J (Set.Icc 2 M) := by
    refine (((continuousOn_id.sub continuousOn_const).mul
      ((hwF_cont.mono (fun x hx => by show (1 : ℝ) ≤ x; linarith [hx.1])).sub
        (hwf_cont.mono (fun x hx => hx.1)))).sub
      ((continuousOn_sliding_integral hwF_cont).mono (fun x hx => by show (1 : ℝ) + 1 ≤ x; linarith [hx.1]))).add
      ((continuousOn_max_sliding_integral hwf_cont).mono (fun x hx => hx.1))
  have hJ_le : J 2 ≤ J M := by
    apply monotone_two_to_M hM hJ_cont
    · intro s hs
      have hdF := hasDerivAt_mul_FN_Ioo d hd0 hd1 hd2 hN (by linarith [hs.1]) hs.2
      have hdf := hasDerivAt_mul_fN d hd0 hd1 hd2 (N := N) (by omega) hs.1
      have hd_sub := hdF.fun_sub hdf
      have hd_prod := ((hasDerivAt_id' s).sub_const 1).fun_mul hd_sub
      have hd_iF := hasDerivAt_sliding_integral (c := 1) (s := s) (by linarith [hs.1]) hwF_cont
      have hd_if := hasDerivAt_max_sliding_Ioo hs.1 hs.2 hwf_cont
      refine ⟨(s - 1) * (FN d N (s - 1) - FN d (N - 1) (s - 1)), ?_, ?_⟩
      · convert (hd_prod.fun_sub hd_iF).fun_add hd_if using 1
        dsimp only [wF, wf]
        ring
      · apply mul_nonneg (by linarith [hs.1])
        unfold FN
        linarith [oddPart_mono_N d hd0 hd1 hd2 (Nat.sub_le N 1) (by linarith [hs.1] : (1 : ℝ) ≤ s - 1)]
    · intro s hs
      have hdF := hasDerivAt_mul_FN_Ioi d hd0 hd1 hd2 hN hs.1
      have hdf := hasDerivAt_mul_fN d hd0 hd1 hd2 (N := N) (by omega) (s := s) (by linarith [hs.1])
      have hd_sub := hdF.fun_sub hdf
      have hd_prod := ((hasDerivAt_id' s).sub_const 1).fun_mul hd_sub
      have hd_iF := hasDerivAt_sliding_integral (c := 1) (s := s) (by linarith [hs.1]) hwF_cont
      have hd_if := hasDerivAt_max_sliding_Ioi hs.1 hwf_cont
      refine ⟨(s - 1) * ((FN d N (s - 1) - FN d (N - 1) (s - 1)) +
          (fN d (N - 1) (s - 1) - fN d N (s - 1))), ?_, ?_⟩
      · convert (hd_prod.fun_sub hd_iF).fun_add hd_if using 1
        dsimp only [wF, wf]
        ring
      · apply mul_nonneg (by linarith [hs.1])
        unfold FN fN
        have h1 := oddPart_mono_N d hd0 hd1 hd2 (Nat.sub_le N 1) (by linarith [hs.1] : (1 : ℝ) ≤ s - 1)
        have h2 := evenPart_mono_N d hd0 hd1 hd2 (Nat.sub_le N 1) (by linarith [hs.1] : (2 : ℝ) ≤ s - 1)
        linarith
  have hJM : J M = 0 := by
    have hFN_M : ∀ t, M - 1 ≤ t → FN d N t = 1 := fun t ht => by
      unfold FN; rw [oddPart_eq_zero_of_ge d hd0 hd1 hd2 N (by dsimp [M] at ht; linarith), add_zero]
    have hfN_M : ∀ t, M - 1 ≤ t → fN d N t = 1 := fun t ht => by
      unfold fN; rw [evenPart_eq_zero_of_ge d hd0 hd1 hd2 N (by dsimp [M] at ht; linarith), sub_zero]
    dsimp only [J, wF, wf]
    rw [hFN_M M (by linarith), hfN_M M (by linarith), max_eq_right (by dsimp [M]; linarith [show (0 : ℝ) ≤ N by positivity])]
    have hcongr : ∫ t in (M - 1)..M, t * FN d N t = ∫ t in (M - 1)..M, t * fN d N t := by
      apply intervalIntegral.integral_congr
      intro t ht
      rw [Set.uIcc_of_le (by linarith : M - 1 ≤ M)] at ht
      dsimp only
      rw [hFN_M t ht.1, hfN_M t ht.1]
    rw [hcongr]
    ring
  have hJ2 : J 2 = -2 * fN d N 2 := by
    dsimp only [J, wF, wf]
    norm_num
    have hF2 : 2 * FN d N 2 = CN d N :=
      mul_FN_eq_of_le_three d hd0 hd1 hd2 hN (by norm_num) (by norm_num)
    have hint : ∫ t in (1 : ℝ)..2, t * FN d N t = CN d N := by
      have hcongr : ∫ t in (1 : ℝ)..2, t * FN d N t = ∫ _ in (1 : ℝ)..2, CN d N := by
        apply intervalIntegral.integral_congr
        intro t ht
        rw [Set.uIcc_of_le (by norm_num : (1 : ℝ) ≤ 2)] at ht
        exact mul_FN_eq_of_le_three d hd0 hd1 hd2 hN ht.1 (by linarith [ht.2])
      rw [hcongr]
      simp; ring
    rw [hF2, hint]
    ring
  linarith

/-- Helper to evaluate `s * (F + f) * p + ∫ F * p(t+1) + ∫ f * p(t+1)` at `s = 2`. -/
private lemma adj_pair_at_two {A B : ℕ} (hA : 2 ≤ A) :
    2 * (FN d A 2 + fN d B 2) * adjP 2 +
      (∫ t in (1 : ℝ)..2, FN d A t * adjP (t + 1)) +
      (∫ t in (max (2 : ℝ) (2 - 1))..2, fN d B t * adjP (t + 1)) =
    CN d A * adjP 1 + 2 * fN d B 2 * adjP 2 := by
  norm_num
  have hF2 : 2 * FN d A 2 = CN d A :=
    mul_FN_eq_of_le_three d hd0 hd1 hd2 hA (by norm_num) (by norm_num)
  have hint : ∫ t in (1 : ℝ)..2, FN d A t * adjP (t + 1) =
      CN d A * ∫ t in (1 : ℝ)..2, adjP (t + 1) / t := by
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro t ht
    rw [Set.uIcc_of_le (by norm_num : (1 : ℝ) ≤ 2)] at ht
    have hm := mul_FN_eq_of_le_three d hd0 hd1 hd2 hA ht.1 (by linarith [ht.2])
    have ht0 : t ≠ 0 := by linarith [ht.1]
    dsimp only
    rw [show FN d A t = CN d A / t from by rw [eq_div_iff ht0]; linarith]
    ring
  rw [hint]
  have hcomb : 2 * (FN d A 2 + fN d B 2) * adjP 2 + CN d A * ∫ t in (1 : ℝ)..2, adjP (t + 1) / t =
      CN d A * (adjP 2 + ∫ t in (1 : ℝ)..2, adjP (t + 1) / t) + 2 * fN d B 2 * adjP 2 := by
    have : 2 * (FN d A 2 + fN d B 2) * adjP 2 =
        (2 * FN d A 2) * adjP 2 + 2 * fN d B 2 * adjP 2 := by ring
    rw [this, hF2]
    ring
  rw [hcomb, adjP_two_add_integral]

/-- Lemma Φ: `C_N * p(1) + 2 * f_{N+1}(2) * p(2) ≤ 2` for `N ≥ 2`. -/
private lemma Phi_two_le_two {N : ℕ} (hN : 2 ≤ N) :
    CN d N * adjP 1 + 2 * fN d (N + 1) 2 * adjP 2 ≤ 2 := by
  let wF : ℝ → ℝ := fun t => FN d N t * adjP (t + 1)
  let wf : ℝ → ℝ := fun t => fN d (N + 1) t * adjP (t + 1)
  let Phi : ℝ → ℝ := fun s =>
    (s * FN d N s + s * fN d (N + 1) s) * adjP s +
      (∫ t in (s - 1)..s, wF t) + (∫ t in (max (2 : ℝ) (s - 1))..s, wf t)
  have hp_shift_cont : ContinuousOn (fun t : ℝ => adjP (t + 1)) (Set.Ici 1) :=
    continuousOn_adjP.comp (continuousOn_id.add continuousOn_const)
      (fun t ht => by show (0 : ℝ) < t + 1; linarith [Set.mem_Ici.mp ht])
  have hwF_cont : ContinuousOn wF (Set.Ici 1) :=
    (continuousOn_const.add (continuousOn_oddPart d hd0 hd1 hd2 N)).mul hp_shift_cont
  have hwf_cont : ContinuousOn wf (Set.Ici 2) :=
    (continuousOn_const.sub (continuousOn_evenPart d hd0 hd1 hd2 (N + 1))).mul
      (hp_shift_cont.mono (fun t ht => by show (1 : ℝ) ≤ t; linarith [Set.mem_Ici.mp ht]))
  have hPhi_le : ∀ M : ℝ, (N : ℝ) + 5 ≤ M → Phi 2 ≤ 2 + 2 / M := by
    intro M hM
    have hM3 : 3 ≤ M := by linarith [show (0 : ℝ) ≤ N by positivity]
    have hPhi_cont : ContinuousOn Phi (Set.Icc 2 M) := by
      have h1 : ContinuousOn (fun s => (s * FN d N s + s * fN d (N + 1) s) * adjP s) (Set.Icc 2 M) :=
        ((continuousOn_id.mul ((continuousOn_const.add (continuousOn_oddPart d hd0 hd1 hd2 N)).mono
          (fun x hx => by show (1 : ℝ) ≤ x; linarith [hx.1]))).add
          (continuousOn_id.mul ((continuousOn_const.sub (continuousOn_evenPart d hd0 hd1 hd2 (N + 1))).mono
            (fun x hx => hx.1)))).mul
          (continuousOn_adjP.mono (fun x hx => by show (0 : ℝ) < x; linarith [hx.1]))
      exact (h1.add ((continuousOn_sliding_integral hwF_cont).mono (fun x hx => by show (1 : ℝ) + 1 ≤ x; linarith [hx.1]))).add
        ((continuousOn_max_sliding_integral hwf_cont).mono (fun x hx => hx.1))
    have hmono : Phi 2 ≤ Phi M := by
      apply monotone_two_to_M hM3 hPhi_cont
      · intro s hs
        have hdF := hasDerivAt_mul_FN_Ioo d hd0 hd1 hd2 hN (by linarith [hs.1]) hs.2
        have hdf := hasDerivAt_mul_fN d hd0 hd1 hd2 (N := N + 1) (by omega) hs.1
        have hdp := hasDerivAt_adjP (by linarith [hs.1] : 0 < s)
        have hd_prod := (hdF.fun_add hdf).fun_mul hdp
        have hd_iF := hasDerivAt_sliding_integral (c := 1) (s := s) (by linarith [hs.1]) hwF_cont
        have hd_if := hasDerivAt_max_sliding_Ioo hs.1 hs.2 hwf_cont
        refine ⟨0, ?_, le_rfl⟩
        convert (hd_prod.fun_add hd_iF).fun_add hd_if using 1
        dsimp only [wF, wf]
        simp only [Nat.add_sub_cancel]
        have hs0 : s ≠ 0 := by linarith [hs.1]
        field_simp [hs0]
        ring
      · intro s hs
        have hdF := hasDerivAt_mul_FN_Ioi d hd0 hd1 hd2 hN hs.1
        have hdf := hasDerivAt_mul_fN d hd0 hd1 hd2 (N := N + 1) (by omega) (s := s) (by linarith [hs.1])
        have hdp := hasDerivAt_adjP (by linarith [hs.1] : 0 < s)
        have hd_prod := (hdF.fun_add hdf).fun_mul hdp
        have hd_iF := hasDerivAt_sliding_integral (c := 1) (s := s) (by linarith [hs.1]) hwF_cont
        have hd_if := hasDerivAt_max_sliding_Ioi hs.1 hwf_cont
        refine ⟨(fN d (N - 1) (s - 1) - fN d (N + 1) (s - 1)) * adjP s, ?_, ?_⟩
        · convert (hd_prod.fun_add hd_iF).fun_add hd_if using 1
          dsimp only [wF, wf]
          simp only [Nat.add_sub_cancel]
          have hs0 : s ≠ 0 := by linarith [hs.1]
          field_simp [hs0]
          ring
        · apply mul_nonneg _ (adjP_pos (by linarith [hs.1])).le
          unfold fN
          linarith [evenPart_mono_N d hd0 hd1 hd2 (show N - 1 ≤ N + 1 by omega)
            (by linarith [hs.1] : (2 : ℝ) ≤ s - 1)]
    have hPhiM : Phi M ≤ 2 + 2 / M := by
      have hFN_M : ∀ t, M - 1 ≤ t → FN d N t = 1 := fun t ht => by
        unfold FN; rw [oddPart_eq_zero_of_ge d hd0 hd1 hd2 N (by linarith), add_zero]
      have hfN_M : ∀ t, M - 1 ≤ t → fN d (N + 1) t = 1 := fun t ht => by
        unfold fN; rw [evenPart_eq_zero_of_ge d hd0 hd1 hd2 (N + 1) (by push_cast; linarith), sub_zero]
      have hMpos : 0 < M := by linarith
      have h1 : (M * FN d N M + M * fN d (N + 1) M) * adjP M ≤ 2 := by
        rw [hFN_M M (by linarith), hfN_M M (by linarith)]
        have hpM := adjP_le_inv hMpos
        have hmul : (2 * M) * adjP M ≤ (2 * M) * (1 / M) :=
          mul_le_mul_of_nonneg_left hpM (by linarith)
        have h2 : (2 * M) * (1 / M) = 2 := by field_simp [hMpos.ne']
        linarith
      have h2 : ∫ t in (M - 1)..M, wF t ≤ 1 / M := by
        have hcongr : ∫ t in (M - 1)..M, wF t = ∫ t in (M - 1)..M, adjP (t + 1) := by
          apply intervalIntegral.integral_congr
          intro t ht
          rw [Set.uIcc_of_le (by linarith : M - 1 ≤ M)] at ht
          dsimp only [wF]; rw [hFN_M t ht.1, one_mul]
        rw [hcongr]
        calc ∫ t in (M - 1)..M, adjP (t + 1)
            ≤ ∫ _ in (M - 1)..M, (1 / M : ℝ) := by
              apply intervalIntegral.integral_mono_on (by linarith)
              · exact (hp_shift_cont.mono (by rw [Set.uIcc_of_le (by linarith)]; exact fun t ht => by show (1 : ℝ) ≤ t; linarith [ht.1])).intervalIntegrable
              · exact intervalIntegrable_const
              · intro t ht
                exact le_trans (adjP_le_inv (by linarith [ht.1]))
                  (one_div_le_one_div_of_le hMpos (by linarith [ht.1]))
          _ = 1 / M := by simp
      have h3 : ∫ t in (max (2 : ℝ) (M - 1))..M, wf t ≤ 1 / M := by
        rw [max_eq_right (by linarith)]
        have hcongr : ∫ t in (M - 1)..M, wf t = ∫ t in (M - 1)..M, adjP (t + 1) := by
          apply intervalIntegral.integral_congr
          intro t ht
          rw [Set.uIcc_of_le (by linarith : M - 1 ≤ M)] at ht
          dsimp only [wf]; rw [hfN_M t ht.1, one_mul]
        rw [hcongr]
        calc ∫ t in (M - 1)..M, adjP (t + 1)
            ≤ ∫ _ in (M - 1)..M, (1 / M : ℝ) := by
              apply intervalIntegral.integral_mono_on (by linarith)
              · exact (hp_shift_cont.mono (by rw [Set.uIcc_of_le (by linarith)]; exact fun t ht => by show (1 : ℝ) ≤ t; linarith [ht.1])).intervalIntegrable
              · exact intervalIntegrable_const
              · intro t ht
                exact le_trans (adjP_le_inv (by linarith [ht.1]))
                  (one_div_le_one_div_of_le hMpos (by linarith [ht.1]))
          _ = 1 / M := by simp
      dsimp only [Phi]
      have hdiv_add : 1 / M + 1 / M = 2 / M := by ring
      linarith
    exact le_trans hmono hPhiM
  have hPhi2 : Phi 2 = CN d N * adjP 1 + 2 * fN d (N + 1) 2 * adjP 2 := by
    have h := adj_pair_at_two d hd0 hd1 hd2 (A := N) (B := N + 1) hN
    dsimp only [Phi, wF, wf]
    rw [show (2 : ℝ) - 1 = 1 by norm_num] at h ⊢
    linarith
  rw [← hPhi2]
  by_contra hlt
  push Not at hlt
  set ε := Phi 2 - 2 with hε_def
  have hε : 0 < ε := by linarith
  let M := max ((N : ℝ) + 5) (4 / ε)
  have h1 := hPhi_le M (le_max_left _ _)
  have hMpos : 0 < M := lt_of_lt_of_le (by positivity) (le_max_left _ _)
  have h2 : 2 / M ≤ ε / 2 := by
    rw [div_le_iff₀ hMpos]
    have hge : 4 / ε ≤ M := le_max_right _ _
    have := mul_le_mul_of_nonneg_left hge (show 0 ≤ ε / 2 by linarith)
    have hsimp : (ε / 2) * (4 / ε) = 2 := by field_simp [hε.ne']; ring
    linarith
  linarith

private lemma CN_le_two_exp {N : ℕ} (hN : 2 ≤ N) : CN d N ≤ 2 * exp eulerMascheroniConstant := by
  have h1 := Phi_two_le_two d hd0 hd1 hd2 hN
  have hf := fN_two_nonneg d hd0 hd1 hd2 (show 2 ≤ N + 1 by omega)
  have hp2 := adjP_pos (show (0 : ℝ) < 2 by norm_num)
  have h2 : CN d N * adjP 1 ≤ 2 := by nlinarith
  rw [adjP_one, exp_neg] at h2
  have h3 := mul_le_mul_of_nonneg_right h2 (exp_pos eulerMascheroniConstant).le
  rw [mul_assoc, inv_mul_cancel₀ (exp_pos _).ne', mul_one] at h3
  exact h3

/-- Lemma Ψ: `2 ≤ C_{N+1} * p(1) + 2 * f_N(2) * p(2)` for `N ≥ 2`. -/
private lemma two_le_Psi_two {N : ℕ} (hN : 2 ≤ N) :
    2 ≤ CN d (N + 1) * adjP 1 + 2 * fN d N 2 * adjP 2 := by
  let wF : ℝ → ℝ := fun t => FN d (N + 1) t * adjP (t + 1)
  let wf : ℝ → ℝ := fun t => fN d N t * adjP (t + 1)
  let Psi : ℝ → ℝ := fun s =>
    (s * FN d (N + 1) s + s * fN d N s) * adjP s +
      (∫ t in (s - 1)..s, wF t) + (∫ t in (max (2 : ℝ) (s - 1))..s, wf t)
  have hp_shift_cont : ContinuousOn (fun t : ℝ => adjP (t + 1)) (Set.Ici 1) :=
    continuousOn_adjP.comp (continuousOn_id.add continuousOn_const)
      (fun t ht => by show (0 : ℝ) < t + 1; linarith [Set.mem_Ici.mp ht])
  have hwF_cont : ContinuousOn wF (Set.Ici 1) :=
    (continuousOn_const.add (continuousOn_oddPart d hd0 hd1 hd2 (N + 1))).mul hp_shift_cont
  have hwf_cont : ContinuousOn wf (Set.Ici 2) :=
    (continuousOn_const.sub (continuousOn_evenPart d hd0 hd1 hd2 N)).mul
      (hp_shift_cont.mono (fun t ht => by show (1 : ℝ) ≤ t; linarith [Set.mem_Ici.mp ht]))
  have hPsi_ge : ∀ M : ℝ, (N : ℝ) + 5 ≤ M → 2 * M / (M + 1) ≤ Psi 2 := by
    intro M hM
    have hM3 : 3 ≤ M := by linarith [show (0 : ℝ) ≤ N by positivity]
    have hPsi_cont : ContinuousOn Psi (Set.Icc 2 M) := by
      have h1 : ContinuousOn (fun s => (s * FN d (N + 1) s + s * fN d N s) * adjP s) (Set.Icc 2 M) :=
        ((continuousOn_id.mul ((continuousOn_const.add (continuousOn_oddPart d hd0 hd1 hd2 (N + 1))).mono
          (fun x hx => by show (1 : ℝ) ≤ x; linarith [hx.1]))).add
          (continuousOn_id.mul ((continuousOn_const.sub (continuousOn_evenPart d hd0 hd1 hd2 N)).mono
            (fun x hx => hx.1)))).mul
          (continuousOn_adjP.mono (fun x hx => by show (0 : ℝ) < x; linarith [hx.1]))
      exact (h1.add ((continuousOn_sliding_integral hwF_cont).mono (fun x hx => by show (1 : ℝ) + 1 ≤ x; linarith [hx.1]))).add
        ((continuousOn_max_sliding_integral hwf_cont).mono (fun x hx => hx.1))
    have hanti : Psi M ≤ Psi 2 := by
      have h := monotone_two_to_M (g := fun s => -Psi s) hM3 hPsi_cont.neg
        (fun s hs => by
          have hdF := hasDerivAt_mul_FN_Ioo d hd0 hd1 hd2 (N := N + 1) (by omega) (by linarith [hs.1]) hs.2
          have hdf := hasDerivAt_mul_fN d hd0 hd1 hd2 (N := N) (by omega) hs.1
          have hdp := hasDerivAt_adjP (by linarith [hs.1] : 0 < s)
          have hd_prod := (hdF.fun_add hdf).fun_mul hdp
          have hd_iF := hasDerivAt_sliding_integral (c := 1) (s := s) (by linarith [hs.1]) hwF_cont
          have hd_if := hasDerivAt_max_sliding_Ioo hs.1 hs.2 hwf_cont
          refine ⟨(FN d (N + 1) (s - 1) - FN d (N - 1) (s - 1)) * adjP s, ?_, ?_⟩
          · convert ((hd_prod.fun_add hd_iF).fun_add hd_if).fun_neg using 1
            dsimp only [wF, wf]
            have hs0 : s ≠ 0 := by linarith [hs.1]
            field_simp [hs0]
            ring
          · apply mul_nonneg _ (adjP_pos (by linarith [hs.1])).le
            unfold FN
            linarith [oddPart_mono_N d hd0 hd1 hd2 (show N - 1 ≤ N + 1 by omega)
              (by linarith [hs.1] : (1 : ℝ) ≤ s - 1)])
        (fun s hs => by
          have hdF := hasDerivAt_mul_FN_Ioi d hd0 hd1 hd2 (N := N + 1) (by omega) hs.1
          have hdf := hasDerivAt_mul_fN d hd0 hd1 hd2 (N := N) (by omega) (s := s) (by linarith [hs.1])
          have hdp := hasDerivAt_adjP (by linarith [hs.1] : 0 < s)
          have hd_prod := (hdF.fun_add hdf).fun_mul hdp
          have hd_iF := hasDerivAt_sliding_integral (c := 1) (s := s) (by linarith [hs.1]) hwF_cont
          have hd_if := hasDerivAt_max_sliding_Ioi hs.1 hwf_cont
          refine ⟨(FN d (N + 1) (s - 1) - FN d (N - 1) (s - 1)) * adjP s, ?_, ?_⟩
          · convert ((hd_prod.fun_add hd_iF).fun_add hd_if).fun_neg using 1
            dsimp only [wF, wf]
            simp only [Nat.add_sub_cancel]
            have hs0 : s ≠ 0 := by linarith [hs.1]
            field_simp [hs0]
            ring
          · apply mul_nonneg _ (adjP_pos (by linarith [hs.1])).le
            unfold FN
            linarith [oddPart_mono_N d hd0 hd1 hd2 (show N - 1 ≤ N + 1 by omega)
              (by linarith [hs.1] : (1 : ℝ) ≤ s - 1)])
      linarith
    have hPsiM : 2 * M / (M + 1) ≤ Psi M := by
      have hFN_M : ∀ t, M - 1 ≤ t → FN d (N + 1) t = 1 := fun t ht => by
        unfold FN; rw [oddPart_eq_zero_of_ge d hd0 hd1 hd2 (N + 1) (by push_cast; linarith), add_zero]
      have hfN_M : ∀ t, M - 1 ≤ t → fN d N t = 1 := fun t ht => by
        unfold fN; rw [evenPart_eq_zero_of_ge d hd0 hd1 hd2 N (by linarith), sub_zero]
      have hMpos : 0 < M := by linarith
      have h1 : 2 * M / (M + 1) ≤ (M * FN d (N + 1) M + M * fN d N M) * adjP M := by
        rw [hFN_M M (by linarith), hfN_M M (by linarith)]
        have hpM := inv_add_one_le_adjP hMpos
        have := mul_le_mul_of_nonneg_left hpM (show 0 ≤ 2 * M by linarith)
        have hsimp : (2 * M) * (1 / (M + 1)) = 2 * M / (M + 1) := by ring
        linarith
      have h2 : 0 ≤ ∫ t in (M - 1)..M, wF t := by
        apply intervalIntegral.integral_nonneg (by linarith)
        intro t ht
        dsimp only [wF]; rw [hFN_M t ht.1, one_mul]
        exact (adjP_pos (by linarith [ht.1])).le
      have h3 : 0 ≤ ∫ t in (max (2 : ℝ) (M - 1))..M, wf t := by
        rw [max_eq_right (by linarith)]
        apply intervalIntegral.integral_nonneg (by linarith)
        intro t ht
        dsimp only [wf]; rw [hfN_M t ht.1, one_mul]
        exact (adjP_pos (by linarith [ht.1])).le
      dsimp only [Psi]
      linarith
    exact le_trans hPsiM hanti
  have hPsi2 : Psi 2 = CN d (N + 1) * adjP 1 + 2 * fN d N 2 * adjP 2 := by
    have h := adj_pair_at_two d hd0 hd1 hd2 (A := N + 1) (B := N) (by omega)
    dsimp only [Psi, wF, wf]
    rw [show (2 : ℝ) - 1 = 1 by norm_num] at h ⊢
    linarith
  rw [← hPsi2]
  by_contra hlt
  push Not at hlt
  set ε := 2 - Psi 2 with hε_def
  have hε : 0 < ε := by linarith
  let M := max ((N : ℝ) + 5) (4 / ε)
  have h1 := hPsi_ge M (le_max_left _ _)
  have hMpos : 0 < M := lt_of_lt_of_le (by positivity) (le_max_left _ _)
  have h2 : 2 - ε / 2 ≤ 2 * M / (M + 1) := by
    rw [le_div_iff₀ (by linarith)]
    have hge : 4 / ε ≤ M := le_max_right _ _
    have hmul : (ε / 2) * (4 / ε) ≤ (ε / 2) * M := mul_le_mul_of_nonneg_left hge (by linarith)
    have hsimp : (ε / 2) * (4 / ε) = 2 := by field_simp [hε.ne']; ring
    nlinarith
  linarith

/-- Main theorem for any sequence satisfying the `delayTerm` recurrence. -/
theorem delay_partial_sums_of_rec (s : ℝ) (N : ℕ) :
    (1 ≤ s → s ≤ 3 →
      oddPart d N s ≤ 2 * exp eulerMascheroniConstant / s - 1) ∧
    (2 ≤ s → s ≤ 4 →
      evenPart d N s ≤ 1 - 2 * exp eulerMascheroniConstant * log (s - 1) / s) := by
  constructor
  · intro hs1 hs3
    have hmono : oddPart d N s ≤ oddPart d (max N 2) s :=
      oddPart_mono_N d hd0 hd1 hd2 (le_max_left N 2) hs1
    have hC := CN_le_two_exp d hd0 hd1 hd2 (le_max_right N 2)
    have hm := mul_FN_eq_of_le_three d hd0 hd1 hd2 (le_max_right N 2) hs1 hs3
    have hs0 : 0 < s := by linarith
    have hle : FN d (max N 2) s ≤ 2 * exp eulerMascheroniConstant / s := by
      rw [le_div_iff₀ hs0]
      linarith
    unfold FN at hle
    linarith
  · intro hs2 hs4
    -- Pass to the limit in N to get C∞ and f∞
    have hC_mono : Monotone (fun k : ℕ => CN d (k + 2)) := by
      intro a b hab
      dsimp only
      unfold CN
      rw [show a + 2 - 1 = a + 1 by omega, show b + 2 - 1 = b + 1 by omega]
      have h1 : IntegrableOn (fun t : ℝ => evenPart d (a + 1) (t - 1)) (Set.Ioi 3) := by
        apply integrableOn_Ioi_of_continuousOn_of_eq_zero (b := ((a + 1 : ℕ) : ℝ) + 3)
          (by linarith [show (0 : ℝ) ≤ (a + 1 : ℕ) by positivity])
        · exact (continuousOn_evenPart d hd0 hd1 hd2 (a + 1)).comp
            (continuousOn_id.sub continuousOn_const)
            (fun t ht => by show (2 : ℝ) ≤ t - 1; linarith [ht.1])
        · intro t ht; exact evenPart_eq_zero_of_ge d hd0 hd1 hd2 (a + 1) (by linarith)
      have h2 : IntegrableOn (fun t : ℝ => evenPart d (b + 1) (t - 1)) (Set.Ioi 3) := by
        apply integrableOn_Ioi_of_continuousOn_of_eq_zero (b := ((b + 1 : ℕ) : ℝ) + 3)
          (by linarith [show (0 : ℝ) ≤ (b + 1 : ℕ) by positivity])
        · exact (continuousOn_evenPart d hd0 hd1 hd2 (b + 1)).comp
            (continuousOn_id.sub continuousOn_const)
            (fun t ht => by show (2 : ℝ) ≤ t - 1; linarith [ht.1])
        · intro t ht; exact evenPart_eq_zero_of_ge d hd0 hd1 hd2 (b + 1) (by linarith)
      linarith [setIntegral_mono_on h1 h2 measurableSet_Ioi
        (fun t ht => evenPart_mono_N d hd0 hd1 hd2 (by omega) (by linarith [Set.mem_Ioi.mp ht]))]
    have hC_bdd : BddAbove (Set.range (fun k : ℕ => CN d (k + 2))) :=
      ⟨2 * exp eulerMascheroniConstant, by rintro _ ⟨k, rfl⟩; exact CN_le_two_exp d hd0 hd1 hd2 (by omega)⟩
    let Cinf := ⨆ k : ℕ, CN d (k + 2)
    have hC_lim : Tendsto (fun k : ℕ => CN d (k + 2)) atTop (𝓝 Cinf) :=
      tendsto_atTop_ciSup hC_mono hC_bdd
    have hE_mono : Monotone (fun k : ℕ => evenPart d (k + 2) 2) :=
      fun a b hab => evenPart_mono_N d hd0 hd1 hd2 (by omega) le_rfl
    have hE_bdd : BddAbove (Set.range (fun k : ℕ => evenPart d (k + 2) 2)) :=
      ⟨1, by rintro _ ⟨k, rfl⟩; have := fN_two_nonneg d hd0 hd1 hd2 (N := k + 2) (by omega); unfold fN at this; linarith⟩
    let Einf := ⨆ k : ℕ, evenPart d (k + 2) 2
    have hE_lim : Tendsto (fun k : ℕ => evenPart d (k + 2) 2) atTop (𝓝 Einf) :=
      tendsto_atTop_ciSup hE_mono hE_bdd
    let finf := 1 - Einf
    have hf_lim : Tendsto (fun k : ℕ => fN d (k + 2) 2) atTop (𝓝 finf) :=
      tendsto_const_nhds.sub hE_lim
    have hfinf_nn : 0 ≤ finf := by
      apply ge_of_tendsto hf_lim
      filter_upwards with k
      exact fN_two_nonneg d hd0 hd1 hd2 (by omega)
    have hPsi_lim : 2 ≤ Cinf * adjP 1 + 2 * finf * adjP 2 := by
      have hlim : Tendsto (fun k : ℕ => CN d (k + 3) * adjP 1 + 2 * fN d (k + 2) 2 * adjP 2)
          atTop (𝓝 (Cinf * adjP 1 + 2 * finf * adjP 2)) :=
        ((hC_lim.comp (tendsto_add_atTop_nat 1)).mul_const (adjP 1)).add
          ((hf_lim.const_mul 2).mul_const (adjP 2))
      apply ge_of_tendsto hlim
      filter_upwards with k
      exact two_le_Psi_two d hd0 hd1 hd2 (N := k + 2) (by omega)
    have hs_fN_ge : 2 * finf + Cinf * log (s - 1) ≤ s * fN d N s := by
      have hlim : Tendsto (fun k : ℕ => 2 * fN d (k + 3) 2 + CN d (k + 2) * log (s - 1))
          atTop (𝓝 (2 * finf + Cinf * log (s - 1))) :=
        ((hf_lim.comp (tendsto_add_atTop_nat 1)).const_mul 2).add (hC_lim.mul_const _)
      apply le_of_tendsto hlim
      filter_upwards [eventually_ge_atTop N] with k hk
      have hm := mul_fN_eq_of_le_four d hd0 hd1 hd2 (N := k + 3) (by omega) hs2 hs4
      rw [show k + 3 - 1 = k + 2 by omega] at hm
      rw [← hm]
      have hle : fN d (k + 3) s ≤ fN d N s := by
        unfold fN
        linarith [evenPart_mono_N d hd0 hd1 hd2 (by omega : N ≤ k + 3) hs2]
      exact mul_le_mul_of_nonneg_left hle (by linarith)
    have hlog_nn : 0 ≤ log (s - 1) := log_nonneg (by linarith)
    have hlog_le : log (s - 1) ≤ log 3 := log_le_log (by linarith) (by linarith)
    have hp1_pos : 0 < adjP 1 := adjP_pos zero_lt_one
    have hp2_pos : 0 < adjP 2 := adjP_pos (by norm_num)
    have hcoeff : adjP 2 * log (s - 1) ≤ adjP 1 :=
      le_trans (mul_le_mul_of_nonneg_left hlog_le hp2_pos.le) adjP_two_mul_log_three_le_adjP_one
    have hfinal_mul : 2 * exp eulerMascheroniConstant * log (s - 1) ≤
        2 * finf + Cinf * log (s - 1) := by
      have hmul := mul_le_mul_of_nonneg_right hPsi_lim hlog_nn
      have h1 : 2 * log (s - 1) ≤ Cinf * log (s - 1) * adjP 1 + 2 * finf * (adjP 2 * log (s - 1)) := by
        linarith
      have h2 : 2 * finf * (adjP 2 * log (s - 1)) ≤ 2 * finf * adjP 1 :=
        mul_le_mul_of_nonneg_left hcoeff (by linarith)
      have h3 : 2 * log (s - 1) ≤ (2 * finf + Cinf * log (s - 1)) * adjP 1 := by linarith
      rw [adjP_one, exp_neg] at h3
      have h4 := mul_le_mul_of_nonneg_right h3 (exp_pos eulerMascheroniConstant).le
      rw [mul_assoc (2 * finf + Cinf * log (s - 1)), inv_mul_cancel₀ (exp_pos _).ne', mul_one] at h4
      linarith
    have hsf : 2 * exp eulerMascheroniConstant * log (s - 1) ≤ s * fN d N s :=
      le_trans hfinal_mul hs_fN_ge
    have hs0 : 0 < s := by linarith
    have hdiv : 2 * exp eulerMascheroniConstant * log (s - 1) / s ≤ fN d N s :=
      (div_le_iff₀ hs0).mpr (by linarith)
    unfold fN at hdiv
    linarith

end DelayRec

end
end LeanLab.BS2022GRH.Delay327a
