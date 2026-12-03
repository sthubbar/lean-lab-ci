import LeanLab.RieselVaughan1983.S143LogIntegralSub

/-! Split of the HARD leaf `S143LogIntegralSub.integral_log_one_add_div`, Riesel and
Vaughan 1983, Ark. Mat. 21, page 53: the integral of log(1+t)/t from 1/z to 1 as the
difference of the integrals from 0, the termwise series for the integral from 0 to w,
and the alternating Basel value pi^2/12. Each leaf was checked numerically with mpmath
at w = 0.37 before it was stated. The assembly has no sorry of its own.
AI wrote the Lean code. Binary Goldbach is OPEN.
-/

namespace LeanLab.RieselVaughan1983.S143LogIntegralSeries
open Real MeasureTheory
open LeanLab.RieselVaughan1983.S143SplitLemma3
noncomputable section

/-- Page 53, additivity of the integral of log(1+t)/t over 0 < t ≤ 1, which is
integrable there since the integrand is bounded by 1. PROVED. -/
theorem integral_split_at (z : ℝ) (hz : 1 ≤ z) :
    (∫ t in Set.Ioc (1 / z) 1, log (1 + t) / t) =
      (∫ t in Set.Ioc 0 1, log (1 + t) / t) - (∫ t in Set.Ioc 0 (1 / z), log (1 + t) / t) := by
  have hz0 : 0 < z := by linarith
  have hle : 1 / z ≤ 1 := by rw [div_le_one hz0]; exact hz
  have ha : 0 < 1 / z := by positivity
  have hI : IntegrableOn (fun t : ℝ => log (1 + t) / t) (Set.Ioc 0 1) := by
    refine Measure.integrableOn_of_bounded (M := 1) measure_Ioc_lt_top.ne ?_ ?_
    · exact ((measurable_log.comp (measurable_const.add measurable_id)).div
        measurable_id).aestronglyMeasurable
    · refine (ae_restrict_iff' measurableSet_Ioc).2 (Filter.Eventually.of_forall ?_)
      intro t ht
      have ht0 : 0 < t := ht.1
      have hl0 : 0 ≤ log (1 + t) := log_nonneg (by linarith)
      have hl1 : log (1 + t) ≤ t := by
        have := log_le_sub_one_of_pos (by linarith : (0:ℝ) < 1 + t); linarith
      rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg hl0 ht0.le), div_le_one ht0]
      exact hl1
  have hab : IntervalIntegrable (fun t : ℝ => log (1 + t) / t) volume 0 (1 / z) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le ha.le).2
      (hI.mono_set (Set.Ioc_subset_Ioc_right hle))
  have hbc : IntervalIntegrable (fun t : ℝ => log (1 + t) / t) volume (1 / z) 1 :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hle).2
      (hI.mono_set (Set.Ioc_subset_Ioc_left ha.le))
  rw [← intervalIntegral.integral_of_le hle, ← intervalIntegral.integral_of_le zero_le_one,
    ← intervalIntegral.integral_of_le ha.le]
  have := intervalIntegral.integral_add_adjacent_intervals hab hbc
  linarith

/-- LEAF: page 53, the series log(1+t)/t = sum (-1)^h t^h/(h+1) integrated termwise
from 0 to w, for 0 < w ≤ 1. HARD -/
theorem integral_log_one_add_div_series (w : ℝ) (hw0 : 0 < w) (hw1 : w ≤ 1) :
    (∫ t in Set.Ioc 0 w, log (1 + t) / t) =
      ∑' h : ℕ, (-1 : ℝ) ^ h * w ^ (h + 1) / ((h : ℝ) + 1) ^ 2 := by
  have h_inv_sub : ∀ (N : ℕ) (u : ℝ), 0 ≤ u →
      1 / (1 + u) - ∑ h ∈ Finset.range N, (-1 : ℝ) ^ h * u ^ h =
        (-1 : ℝ) ^ N * u ^ N / (1 + u) := by
    intro N u hu
    have h1u : (1 : ℝ) + u ≠ 0 := by linarith
    induction N with
    | zero => simp
    | succ N ih =>
      rw [Finset.sum_range_succ, ← sub_sub, ih]
      field_simp
      ring
  have h_log_sub : ∀ (N : ℕ) (t : ℝ), 0 < t →
      log (1 + t) - ∑ h ∈ Finset.range N, (-1 : ℝ) ^ h * t ^ (h + 1) / ((h : ℝ) + 1) =
        ∫ u in (0 : ℝ)..t, (-1 : ℝ) ^ N * u ^ N / (1 + u) := by
    intro N t ht
    have hlog : log (1 + t) = ∫ u in (0 : ℝ)..t, 1 / (1 + u) := by
      have hderiv : ∀ u ∈ Set.uIcc (0 : ℝ) t,
          HasDerivAt (fun x : ℝ => log (1 + x)) (1 / (1 + u)) u := by
        intro u hu
        rw [Set.uIcc_of_le ht.le] at hu
        have h1u : (1 : ℝ) + u ≠ 0 := by linarith [hu.1]
        have h1 : HasDerivAt (fun x : ℝ => (1 : ℝ) + x) 1 u := by
          simpa using (hasDerivAt_id u).const_add (1 : ℝ)
        simpa [one_div] using h1.log h1u
      have hint : IntervalIntegrable (fun u : ℝ => 1 / (1 + u)) volume 0 t := by
        refine ContinuousOn.intervalIntegrable ?_
        rw [Set.uIcc_of_le ht.le]
        intro u hu
        exact (continuousAt_const.div (continuousAt_const.add continuousAt_id)
          (by show (1 : ℝ) + u ≠ 0; linarith [hu.1])).continuousWithinAt
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
      simp only [add_zero, log_one, sub_zero] at hftc
      exact hftc.symm
    have hsum : ∑ h ∈ Finset.range N, (-1 : ℝ) ^ h * t ^ (h + 1) / ((h : ℝ) + 1) =
        ∫ u in (0 : ℝ)..t, ∑ h ∈ Finset.range N, (-1 : ℝ) ^ h * u ^ h := by
      rw [intervalIntegral.integral_finsetSum]
      · refine Finset.sum_congr rfl fun h _ => ?_
        rw [intervalIntegral.integral_const_mul, integral_pow, zero_pow (Nat.succ_ne_zero h),
          sub_zero, mul_div_assoc]
      · intro h _
        exact (continuous_const.mul (continuous_pow h)).intervalIntegrable 0 t
    have hint1 : IntervalIntegrable (fun u : ℝ => 1 / (1 + u)) volume 0 t := by
      refine ContinuousOn.intervalIntegrable ?_
      rw [Set.uIcc_of_le ht.le]
      intro u hu
      exact (continuousAt_const.div (continuousAt_const.add continuousAt_id)
        (by show (1 : ℝ) + u ≠ 0; linarith [hu.1])).continuousWithinAt
    have hint2 : IntervalIntegrable
        (fun u : ℝ => ∑ h ∈ Finset.range N, (-1 : ℝ) ^ h * u ^ h) volume 0 t := by
      refine Continuous.intervalIntegrable ?_ 0 t
      exact continuous_finsetSum _ fun h _ => continuous_const.mul (continuous_pow h)
    rw [hlog, hsum, ← intervalIntegral.integral_sub hint1 hint2]
    refine intervalIntegral.integral_congr fun u hu => ?_
    rw [Set.uIcc_of_le ht.le] at hu
    exact h_inv_sub N u hu.1
  have h_bound : ∀ (N : ℕ) (t : ℝ), 0 < t → t ≤ 1 →
      |log (1 + t) / t - ∑ h ∈ Finset.range N, (-1 : ℝ) ^ h * t ^ h / ((h : ℝ) + 1)| ≤
        1 / ((N : ℝ) + 1) := by
    intro N t ht ht1
    have hrewrite :
        log (1 + t) / t - ∑ h ∈ Finset.range N, (-1 : ℝ) ^ h * t ^ h / ((h : ℝ) + 1) =
          (log (1 + t) -
            ∑ h ∈ Finset.range N, (-1 : ℝ) ^ h * t ^ (h + 1) / ((h : ℝ) + 1)) / t := by
      rw [sub_div, Finset.sum_div]
      congr 1
      refine Finset.sum_congr rfl fun h _ => ?_
      rw [pow_succ]
      have ht0 : t ≠ 0 := ht.ne'
      field_simp
    rw [hrewrite, h_log_sub N t ht, abs_div, abs_of_pos ht]
    have habs : |∫ u in (0 : ℝ)..t, (-1 : ℝ) ^ N * u ^ N / (1 + u)| ≤
        t ^ (N + 1) / ((N : ℝ) + 1) := by
      calc |∫ u in (0 : ℝ)..t, (-1 : ℝ) ^ N * u ^ N / (1 + u)|
          ≤ ∫ u in (0 : ℝ)..t, |(-1 : ℝ) ^ N * u ^ N / (1 + u)| :=
            intervalIntegral.abs_integral_le_integral_abs ht.le
        _ ≤ ∫ u in (0 : ℝ)..t, u ^ N := by
            refine intervalIntegral.integral_mono_on ht.le ?_
              ((continuous_pow N).intervalIntegrable 0 t) ?_
            · refine ContinuousOn.intervalIntegrable ?_
              rw [Set.uIcc_of_le ht.le]
              intro u hu
              exact (((continuousAt_const.mul (continuous_pow N).continuousAt).div
                (continuousAt_const.add continuousAt_id)
                (by show (1 : ℝ) + u ≠ 0; linarith [hu.1])).abs).continuousWithinAt
            · intro u hu
              have hu0 : 0 ≤ u := hu.1
              have h1u : 1 ≤ 1 + u := by linarith
              rw [abs_div, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
                abs_of_nonneg (pow_nonneg hu0 N), abs_of_pos (by linarith : (0 : ℝ) < 1 + u)]
              exact div_le_self (pow_nonneg hu0 N) h1u
        _ = t ^ (N + 1) / ((N : ℝ) + 1) := by
            rw [integral_pow, zero_pow (Nat.succ_ne_zero N), sub_zero]
    have hdiv : |∫ u in (0 : ℝ)..t, (-1 : ℝ) ^ N * u ^ N / (1 + u)| / t ≤
        t ^ N / ((N : ℝ) + 1) := by
      have := div_le_div_of_nonneg_right habs ht.le
      refine this.trans_eq ?_
      rw [pow_succ]
      have ht0 : t ≠ 0 := ht.ne'
      field_simp
    refine hdiv.trans ?_
    exact div_le_div_of_nonneg_right (pow_le_one₀ ht.le ht1) (by positivity)
  have hI : IntegrableOn (fun t : ℝ => log (1 + t) / t) (Set.Ioc 0 w) := by
    refine Measure.integrableOn_of_bounded (M := 1) measure_Ioc_lt_top.ne ?_ ?_
    · exact ((measurable_log.comp (measurable_const.add measurable_id)).div
        measurable_id).aestronglyMeasurable
    · refine (ae_restrict_iff' measurableSet_Ioc).2 (Filter.Eventually.of_forall ?_)
      intro t ht
      have ht0 : 0 < t := ht.1
      have hl0 : 0 ≤ log (1 + t) := log_nonneg (by linarith)
      have hl1 : log (1 + t) ≤ t := by
        have := log_le_sub_one_of_pos (by linarith : (0 : ℝ) < 1 + t); linarith
      rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg hl0 ht0.le), div_le_one ht0]
      exact hl1
  have h_int_sum : ∀ N : ℕ,
      (∫ t in Set.Ioc 0 w, ∑ h ∈ Finset.range N, (-1 : ℝ) ^ h * t ^ h / ((h : ℝ) + 1)) =
        ∑ h ∈ Finset.range N, (-1 : ℝ) ^ h * w ^ (h + 1) / ((h : ℝ) + 1) ^ 2 := by
    intro N
    rw [← intervalIntegral.integral_of_le hw0.le, intervalIntegral.integral_finsetSum]
    · refine Finset.sum_congr rfl fun h _ => ?_
      rw [intervalIntegral.integral_div, intervalIntegral.integral_const_mul,
        integral_pow, zero_pow (Nat.succ_ne_zero h), sub_zero]
      have hh : (h : ℝ) + 1 ≠ 0 := by positivity
      field_simp
    · intro h _
      exact ((continuous_const.mul (continuous_pow h)).div_const _).intervalIntegrable 0 w
  have h_tendsto_int : Filter.Tendsto
      (fun N : ℕ => ∑ h ∈ Finset.range N, (-1 : ℝ) ^ h * w ^ (h + 1) / ((h : ℝ) + 1) ^ 2)
      Filter.atTop (nhds (∫ t in Set.Ioc 0 w, log (1 + t) / t)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (g := fun N : ℕ => w * ((N : ℝ) + 1)⁻¹)
      (fun _ => norm_nonneg _) (fun N => ?_) ?_
    · have hS_int : IntegrableOn
          (fun t : ℝ => ∑ h ∈ Finset.range N, (-1 : ℝ) ^ h * t ^ h / ((h : ℝ) + 1))
          (Set.Ioc 0 w) :=
        (continuous_finsetSum _ fun h _ =>
          (continuous_const.mul (continuous_pow h)).div_const _).integrableOn_Ioc
      rw [← h_int_sum N, norm_sub_rev, ← integral_sub hI hS_int]
      have hle : ‖∫ t in Set.Ioc 0 w,
          (log (1 + t) / t - ∑ h ∈ Finset.range N, (-1 : ℝ) ^ h * t ^ h / ((h : ℝ) + 1))‖ ≤
          (1 / ((N : ℝ) + 1)) * (volume (Set.Ioc 0 w)).toReal := by
        refine norm_setIntegral_le_of_norm_le_const measure_Ioc_lt_top ?_
        intro t ht
        rw [Real.norm_eq_abs]
        exact h_bound N t ht.1 (ht.2.trans hw1)
      simpa [Real.volume_Ioc, sub_zero, ENNReal.toReal_ofReal hw0.le, one_div,
        mul_comm] using hle
    · have h1 : Filter.Tendsto (fun N : ℕ => w * ((N : ℝ) + 1)⁻¹) Filter.atTop (nhds (w * 0)) := by
        refine Filter.Tendsto.const_mul w ?_
        exact tendsto_inv_atTop_zero.comp
          (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      simpa [mul_zero] using h1
  have h_summable : Summable (fun h : ℕ => (-1 : ℝ) ^ h * w ^ (h + 1) / ((h : ℝ) + 1) ^ 2) := by
    have hzeta : Summable (fun h : ℕ => (1 : ℝ) / ((h : ℝ) + 1) ^ 2) := by
      have h := (hasSum_nat_add_iff' 1).2 hasSum_zeta_two
      simp only [Finset.range_one, Finset.sum_singleton, Nat.cast_zero] at h
      exact (by simpa [Nat.cast_add, Nat.cast_one] using h :
        HasSum (fun h : ℕ => (1 : ℝ) / ((h : ℝ) + 1) ^ 2) (π ^ 2 / 6)).summable
    refine Summable.of_norm_bounded hzeta fun h => ?_
    rw [Real.norm_eq_abs, abs_div, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
      abs_of_nonneg (pow_nonneg hw0.le _), abs_of_nonneg (sq_nonneg _)]
    exact div_le_div_of_nonneg_right (pow_le_one₀ hw0.le hw1) (sq_nonneg _)
  exact tendsto_nhds_unique h_tendsto_int h_summable.hasSum.tendsto_sum_nat

/-- Page 53, the alternating Basel value sum (-1)^h/(h+1)^2 = pi^2/12, from
zeta 2 = pi^2/6 by splitting even and odd terms. PROVED. -/
theorem alternating_basel :
    (∑' h : ℕ, (-1 : ℝ) ^ h / ((h : ℝ) + 1) ^ 2) = π ^ 2 / 12 := by
  set f : ℕ → ℝ := fun h => 1 / ((h : ℝ) + 1) ^ 2 with hf
  have hS : HasSum f (π ^ 2 / 6) := by
    have h := (hasSum_nat_add_iff' 1).2 hasSum_zeta_two
    simp only [Finset.range_one, Finset.sum_singleton, Nat.cast_zero] at h
    simpa [hf, Nat.cast_add, Nat.cast_one] using h
  have hfs : Summable f := hS.summable
  have he : Summable fun k => f (2 * k) :=
    hfs.comp_injective (fun a b h => by simpa using h)
  have ho : Summable fun k => f (2 * k + 1) :=
    hfs.comp_injective (fun a b h => by simpa using h)
  have hodd : (fun k => f (2 * k + 1)) = fun k => (1 / 4 : ℝ) * f k := by
    funext k; simp only [hf]; push_cast
    have : (0:ℝ) < (k:ℝ) + 1 := by positivity
    field_simp; ring
  set g : ℕ → ℝ := fun h => (-1 : ℝ) ^ h / ((h : ℝ) + 1) ^ 2 with hg
  have hge : (fun k => g (2 * k)) = fun k => f (2 * k) := by
    funext k; simp only [hg, hf, pow_mul]; norm_num
  have hgo : (fun k => g (2 * k + 1)) = fun k => -(1 / 4 : ℝ) * f k := by
    funext k
    have := congrFun hodd k
    simp only [hg, pow_succ, pow_mul] at this ⊢
    norm_num at this ⊢
    rw [← this]; simp only [hf]; push_cast; ring
  have hgs_e : Summable fun k => g (2 * k) := by rw [hge]; exact he
  have hgs_o : Summable fun k => g (2 * k + 1) := by rw [hgo]; exact hfs.mul_left _
  rw [← tsum_even_add_odd hgs_e hgs_o, hge, hgo, tsum_mul_left]
  have hf2 := tsum_even_add_odd he ho
  rw [hodd, tsum_mul_left, hS.tsum_eq] at hf2
  rw [hS.tsum_eq]
  linarith

/-- Page 53, T z / 2 is the series of the integral from 0 to 1/z. PROVED. -/
theorem T_half_eq (z : ℝ) (hz : 1 ≤ z) :
    T z / 2 = ∑' h : ℕ, (-1 : ℝ) ^ h * (1 / z) ^ (h + 1) / ((h : ℝ) + 1) ^ 2 := by
  have hz0 : 0 < z := by linarith
  unfold T
  rw [← tsum_div_const]
  congr 1
  funext h
  rw [div_pow, one_pow]
  field_simp

/-- Assembly of `integral_log_one_add_div` from the four leaves above. CONDITIONAL ON them. -/
theorem integral_log_one_add_div_of_leaves :
    type_of% @LeanLab.RieselVaughan1983.S143LogIntegralSub.integral_log_one_add_div := by
  intro z hz
  have hz0 : 0 < z := by linarith
  have hle : 1 / z ≤ 1 := by rw [div_le_one hz0]; exact hz
  rw [integral_split_at z hz, integral_log_one_add_div_series 1 one_pos le_rfl,
    integral_log_one_add_div_series (1 / z) (by positivity) hle, ← T_half_eq z hz]
  simp only [one_pow, mul_one]
  rw [alternating_basel]

end
end LeanLab.RieselVaughan1983.S143LogIntegralSeries
#print axioms LeanLab.RieselVaughan1983.S143LogIntegralSeries.T_half_eq
#print axioms LeanLab.RieselVaughan1983.S143LogIntegralSeries.integral_split_at
#print axioms LeanLab.RieselVaughan1983.S143LogIntegralSeries.alternating_basel
