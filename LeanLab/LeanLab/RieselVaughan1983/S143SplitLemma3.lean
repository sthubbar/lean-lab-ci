import LeanLab.RieselVaughan1983.Lemma3ErrorIntegral
import LeanLab.RieselVaughan1983.S143SplitBracketA6

/-! Split of the leaf `S106SplitDecomp93.lemma3_eq314`, Lemma 3 display 3.14.
Riesel and Vaughan 1983, Ark. Mat. 21, pages 52 and 53, proof of Lemma 3.
The error term, display 3.16, is already proved as `Lemma3.eq316`.
The main term is split into the paper's integration by parts, the two integrals
on page 53, the bracket of the alternating series, and the cited constant
inequality 0 < A4 < A3 - 2 from display 2.14.
The assembly `lemma3_eq314_of_leaves` has no sorry of its own.
AI wrote the Lean code. Binary Goldbach is OPEN.
-/

namespace LeanLab.RieselVaughan1983.S143SplitLemma3
open Real MeasureTheory
open LeanLab.RieselVaughan1983.Lemma2 LeanLab.RieselVaughan1983.Lemma3
noncomputable section

/-- The alternating series of page 53, the sum over h at least 1 of
2 (-1)^(h-1) z^(-h) h^(-2). The index here is h - 1. -/
def T (z : ℝ) : ℝ := ∑' h : ℕ, 2 * (-1 : ℝ) ^ h / (z ^ (h + 1) * ((h : ℝ) + 1) ^ 2)

/-- Riesel and Vaughan 1983 page 52, integration by parts of the integral of
z M(u) / (z+u)^2 over 1 < u ≤ z, with M from display 3.15 and M(1) = A4. PROVED. -/
theorem parts_identity (z : ℝ) (hz : 1 ≤ z) :
    M z / 2 + (∫ u in Set.Ioc 1 z, z * M u / (z + u) ^ 2) =
      z * A4 / (z + 1) + (∫ u in Set.Ioc 1 z, 2 * z * log u / (u * (z + u))) +
        (∫ u in Set.Ioc 1 z, z * A3 / (u * (z + u))) := by
  have hz0 : 0 < z := by linarith
  have hpos : ∀ u ∈ Set.uIcc 1 z, 0 < u := by
    intro u hu; rw [Set.uIcc_of_le hz] at hu; linarith [hu.1]
  have hMd : ∀ u ∈ Set.uIcc 1 z,
      HasDerivAt M (2 * log u * u⁻¹ + A3 * u⁻¹) u := by
    intro u hu
    have hu0 := hpos u hu
    have h := (((hasDerivAt_log hu0.ne').pow 2).add
      ((hasDerivAt_log hu0.ne').const_mul A3)).add_const A4
    have hfun : M = fun y => log y ^ 2 + A3 * log y + A4 := by
      funext y; rfl
    rw [hfun]
    convert h using 1
    push_cast
    ring
  have hvd : ∀ u ∈ Set.uIcc 1 z,
      HasDerivAt (fun u => -(z / (z + u))) (z / (z + u) ^ 2) u := by
    intro u hu
    rw [Set.uIcc_of_le hz] at hu
    have := (kernel_hasDerivAt z u hz hu).neg
    convert this using 1
    ring
  have hc1 : ContinuousOn (fun u : ℝ => 2 * log u * u⁻¹ + A3 * u⁻¹) (Set.uIcc 1 z) := by
    apply continuousOn_of_forall_continuousAt
    intro u hu
    have hu0 := (hpos u hu).ne'
    fun_prop (disch := exact hu0)
  have hc2 : ContinuousOn (fun u : ℝ => z / (z + u) ^ 2) (Set.uIcc 1 z) := by
    apply continuousOn_of_forall_continuousAt
    intro u hu
    have hu0 : (z + u) ^ 2 ≠ 0 := by have := hpos u hu; positivity
    fun_prop (disch := exact hu0)
  have hc3 : ContinuousOn (fun u : ℝ => 2 * z * log u / (u * (z + u))) (Set.uIcc 1 z) := by
    apply continuousOn_of_forall_continuousAt
    intro u hu
    have hu1 := (hpos u hu).ne'
    have hu0 : u * (z + u) ≠ 0 := by have := hpos u hu; positivity
    fun_prop (disch := assumption)
  have hc4 : ContinuousOn (fun u : ℝ => z * A3 / (u * (z + u))) (Set.uIcc 1 z) := by
    apply continuousOn_of_forall_continuousAt
    intro u hu
    have hu0 : u * (z + u) ≠ 0 := by have := hpos u hu; positivity
    fun_prop (disch := exact hu0)
  have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul hMd hvd
    hc1.intervalIntegrable hc2.intervalIntegrable
  simp only [← intervalIntegral.integral_of_le hz]
  have e1 : (∫ u in (1 : ℝ)..z, z * M u / (z + u) ^ 2) =
      ∫ u in (1 : ℝ)..z, M u * (z / (z + u) ^ 2) := by
    congr 1; funext u; ring
  have e2 : (∫ u in (1 : ℝ)..z, (2 * log u * u⁻¹ + A3 * u⁻¹) * -(z / (z + u))) =
      -((∫ u in (1 : ℝ)..z, 2 * z * log u / (u * (z + u))) +
        ∫ u in (1 : ℝ)..z, z * A3 / (u * (z + u))) := by
    rw [← intervalIntegral.integral_add hc3.intervalIntegrable hc4.intervalIntegrable,
      ← intervalIntegral.integral_neg]
    congr 1; funext u; simp only [div_eq_mul_inv, mul_inv]; ring
  have hM1 : M 1 = A4 := by
    show log 1 ^ 2 + A3 * log 1 + A4 = A4
    simp
  have hzz : z / (z + z) = 1 / 2 := by field_simp; ring
  rw [e1, hibp, e2, hM1, hzz]
  ring

/-- Riesel and Vaughan 1983 page 53, the elementary integral of z A3 / (u (z+u))
over 1 < u ≤ z, equal to A3 times log z - log 2 + log (1 + 1/z). PROVED. -/
theorem a3_integral (z : ℝ) (hz : 1 ≤ z) :
    (∫ u in Set.Ioc 1 z, z * A3 / (u * (z + u))) =
      A3 * (log z - log 2 + log (1 + 1 / z)) := by
  have hz0 : 0 < z := by linarith
  rw [← intervalIntegral.integral_of_le hz]
  have hcongr : Set.EqOn (fun u : ℝ => z * A3 / (u * (z + u)))
      (fun u => A3 * (u⁻¹ - (z + u)⁻¹)) (Set.uIcc 1 z) := by
    intro u hu
    rw [Set.uIcc_of_le hz] at hu
    have hu0 : 0 < u := by linarith [hu.1]
    have hzu : 0 < z + u := by linarith
    simp only
    field_simp
    ring
  rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_const_mul]
  have hi1 : IntervalIntegrable (fun u : ℝ => u⁻¹) volume 1 z := by
    apply intervalIntegral.intervalIntegrable_inv
    · intro u hu; rw [Set.uIcc_of_le hz] at hu; linarith [hu.1]
    · exact continuousOn_id
  have hi2 : IntervalIntegrable (fun u : ℝ => (z + u)⁻¹) volume 1 z := by
    apply intervalIntegral.intervalIntegrable_inv
    · intro u hu; rw [Set.uIcc_of_le hz] at hu; linarith [hu.1]
    · exact (continuousOn_const.add continuousOn_id)
  rw [intervalIntegral.integral_sub hi1 hi2, integral_inv_of_pos one_pos hz0,
    intervalIntegral.integral_comp_add_left (fun u : ℝ => u⁻¹) z,
    integral_inv_of_pos (by linarith) (by linarith)]
  have h1 : (1 : ℝ) + 1 / z = (z + 1) / z := by field_simp
  rw [h1, div_one, log_div (by linarith) hz0.ne', log_div (by linarith) (by linarith),
    show z + z = 2 * z by ring, log_mul (by norm_num) hz0.ne']
  ring


/-- Page 53, partial fraction z / (u (z+u)) = 1/u - 1/(z+u) under the integral,
with integrability of both pieces on 1 < u ≤ z. PROVED. -/
private theorem s143_partial_fraction_split (z : ℝ) (hz : 1 ≤ z) :
    (∫ u in Set.Ioc 1 z, 2 * z * log u / (u * (z + u))) =
      2 * (∫ u in Set.Ioc 1 z, log u / u) - 2 * (∫ u in Set.Ioc 1 z, log u / (z + u)) := by
  simp only [← intervalIntegral.integral_of_le hz]
  have hpos : ∀ u ∈ Set.uIcc 1 z, 0 < u := by
    intro u hu; rw [Set.uIcc_of_le hz] at hu; linarith [hu.1]
  have hlog : ContinuousOn log (Set.uIcc 1 z) :=
    continuousOn_log.mono (fun u hu => (hpos u hu).ne')
  have h1 : IntervalIntegrable (fun u => log u / u) volume 1 z :=
    (hlog.div continuousOn_id (fun u hu => (hpos u hu).ne')).intervalIntegrable
  have h2 : IntervalIntegrable (fun u => log u / (z + u)) volume 1 z :=
    (hlog.div (continuousOn_const.add continuousOn_id)
      (fun u hu => by have := hpos u hu; dsimp; linarith)).intervalIntegrable
  have hcongr : (∫ u in (1:ℝ)..z, 2 * z * log u / (u * (z + u))) =
      ∫ u in (1:ℝ)..z, (2 * (log u / u) - 2 * (log u / (z + u))) := by
    apply intervalIntegral.integral_congr
    intro u hu
    have hu0 := hpos u hu
    have hzu : 0 < z + u := by linarith
    dsimp
    field_simp
    ring
  rw [hcongr, intervalIntegral.integral_sub (h1.const_mul 2) (h2.const_mul 2),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]

/-- Page 53, the elementary integral of log u / u from 1 to z is (log z)^2 / 2. PROVED. -/
private theorem s143_integral_log_div_self (z : ℝ) (hz : 1 ≤ z) :
    (∫ u in Set.Ioc 1 z, log u / u) = log z ^ 2 / 2 := by
  rw [← intervalIntegral.integral_of_le hz]
  have hpos : ∀ u ∈ Set.uIcc 1 z, 0 < u := by
    intro u hu; rw [Set.uIcc_of_le hz] at hu; linarith [hu.1]
  have hd : ∀ u ∈ Set.uIcc 1 z, HasDerivAt (fun y => log y ^ 2 / 2) (log u / u) u := by
    intro u hu
    have h := ((hasDerivAt_log (hpos u hu).ne').pow 2).div_const 2
    convert h using 1
    field_simp
    norm_num
    ring
  have hcont : ContinuousOn (fun u => log u / u) (Set.uIcc 1 z) := by
    apply ContinuousOn.div
    · exact continuousOn_log.mono (fun u hu => (hpos u hu).ne')
    · exact continuousOn_id
    · exact fun u hu => (hpos u hu).ne'
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hcont.intervalIntegrable)]
  simp

/-- Page 53, the substitution u = z t in the integral of log u / (z+u) over
1 < u ≤ z, with log (z t) = log z + log t. PROVED. -/
private theorem s143_subst_zt (z : ℝ) (hz : 1 ≤ z) :
    (∫ u in Set.Ioc 1 z, log u / (z + u)) =
      log z * (∫ t in Set.Ioc (1 / z) 1, 1 / (1 + t)) +
        (∫ t in Set.Ioc (1 / z) 1, log t / (1 + t)) := by
  have hz0 : 0 < z := by linarith
  have hle : 1 / z ≤ 1 := by rw [div_le_one hz0]; exact hz
  rw [← intervalIntegral.integral_of_le hz, ← intervalIntegral.integral_of_le hle,
    ← intervalIntegral.integral_of_le hle]
  have hpos : ∀ t ∈ Set.uIcc (1 / z) 1, 0 < t := by
    intro t ht; rw [Set.uIcc_of_le hle] at ht; have : 0 < 1 / z := by positivity
    linarith [ht.1]
  have key := intervalIntegral.integral_comp_mul_left (fun u => log u / (z + u))
    (a := 1 / z) (b := 1) hz0.ne'
  have hza : z * (1 / z) = 1 := by field_simp
  rw [hza, mul_one, smul_eq_mul] at key
  have hmain : (∫ u in (1:ℝ)..z, log u / (z + u)) = z * ∫ t in (1 / z)..1, log (z * t) / (z + z * t) := by
    rw [key]; field_simp
  rw [hmain]
  have h1 : IntervalIntegrable (fun t => 1 / (1 + t)) volume (1 / z) 1 :=
    (continuousOn_const.div (continuousOn_const.add continuousOn_id)
      (fun t ht => by have := hpos t ht; dsimp; linarith)).intervalIntegrable
  have h2 : IntervalIntegrable (fun t => log t / (1 + t)) volume (1 / z) 1 :=
    ((continuousOn_log.mono (fun t ht => (hpos t ht).ne')).div
      (continuousOn_const.add continuousOn_id)
      (fun t ht => by have := hpos t ht; dsimp; linarith)).intervalIntegrable
  have hcongr : (∫ t in (1 / z)..1, log (z * t) / (z + z * t)) =
      ∫ t in (1 / z)..1, z⁻¹ * (log z * (1 / (1 + t)) + log t / (1 + t)) := by
    apply intervalIntegral.integral_congr
    intro t ht
    have ht0 := hpos t ht
    have h1t : 0 < 1 + t := by linarith
    dsimp
    rw [log_mul hz0.ne' ht0.ne']
    field_simp
  rw [hcongr, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_add (h1.const_mul _) h2, intervalIntegral.integral_const_mul]
  field_simp

/-- Page 53, the elementary integral of 1/(1+t) from 1/z to 1. PROVED. -/
private theorem s143_integral_inv_one_add (z : ℝ) (hz : 1 ≤ z) :
    (∫ t in Set.Ioc (1 / z) 1, 1 / (1 + t)) = log 2 - log (1 + 1 / z) := by
  have hz0 : 0 < z := by linarith
  have hle : 1 / z ≤ 1 := by rw [div_le_one hz0]; exact hz
  have ha : 0 < 1 / z := by positivity
  rw [← intervalIntegral.integral_of_le hle]
  have hpos : ∀ t ∈ Set.uIcc (1 / z) 1, 0 < 1 + t := by
    intro t ht; rw [Set.uIcc_of_le hle] at ht; linarith [ht.1]
  have hd : ∀ t ∈ Set.uIcc (1 / z) 1, HasDerivAt (fun y => log (1 + y)) (1 / (1 + t)) t := by
    intro t ht
    have h := ((hasDerivAt_id t).const_add 1).log (hpos t ht).ne'
    simpa [id] using h
  have hcont : ContinuousOn (fun t => 1 / (1 + t)) (Set.uIcc (1 / z) 1) :=
    continuousOn_const.div (continuousOn_const.add continuousOn_id)
      (fun t ht => (hpos t ht).ne')
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hcont.intervalIntegrable]
  norm_num

/-- Page 53, integration by parts of log t / (1+t) from 1/z to 1,
with boundary term log(1/z) log(1+1/z). PROVED. -/
private theorem s143_parts_log_div_one_add (z : ℝ) (hz : 1 ≤ z) :
    (∫ t in Set.Ioc (1 / z) 1, log t / (1 + t)) =
      log z * log (1 + 1 / z) - (∫ t in Set.Ioc (1 / z) 1, log (1 + t) / t) := by
  have hz0 : 0 < z := by linarith
  have hle : 1 / z ≤ 1 := by rw [div_le_one hz0]; exact hz
  have ha : 0 < 1 / z := by positivity
  rw [← intervalIntegral.integral_of_le hle, ← intervalIntegral.integral_of_le hle]
  have hpos : ∀ t ∈ Set.uIcc (1 / z) 1, 0 < t := by
    intro t ht; rw [Set.uIcc_of_le hle] at ht; linarith [ht.1]
  have hu : ∀ t ∈ Set.uIcc (1 / z) 1, HasDerivAt log t⁻¹ t :=
    fun t ht => hasDerivAt_log (hpos t ht).ne'
  have hv : ∀ t ∈ Set.uIcc (1 / z) 1, HasDerivAt (fun y => log (1 + y)) (1 / (1 + t)) t := by
    intro t ht
    have h := ((hasDerivAt_id t).const_add 1).log (by have := hpos t ht; simp only [id]; linarith : (1 + id t) ≠ 0)
    simpa [id] using h
  have hu' : IntervalIntegrable (fun t => t⁻¹) volume (1 / z) 1 :=
    (continuousOn_inv₀.mono (fun t ht => (hpos t ht).ne')).intervalIntegrable
  have hv' : IntervalIntegrable (fun t => 1 / (1 + t)) volume (1 / z) 1 :=
    (continuousOn_const.div (continuousOn_const.add continuousOn_id)
      (fun t ht => by have := hpos t ht; dsimp; linarith)).intervalIntegrable
  have hparts := intervalIntegral.integral_mul_deriv_eq_deriv_mul hu hv hu' hv'
  have e1 : (∫ t in (1 / z)..1, log t / (1 + t)) =
      ∫ t in (1 / z)..1, log t * (1 / (1 + t)) := by
    congr 1; funext t; ring
  have e2 : (∫ t in (1 / z)..1, log (1 + t) / t) =
      ∫ t in (1 / z)..1, t⁻¹ * log (1 + t) := by
    congr 1; funext t; ring
  rw [e1, e2, hparts]
  simp only [log_one, zero_mul, one_div, log_inv]
  ring

/-- Page 53, additivity of the integral of log(1+t)/t over 0 < t ≤ 1, which is
integrable there since the integrand is bounded by 1. PROVED. -/
private theorem s143_integral_split_at (z : ℝ) (hz : 1 ≤ z) :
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

/-- page 53, the series log(1+t)/t = sum (-1)^h t^h/(h+1) integrated termwise
from 0 to w, for 0 < w ≤ 1. HARD -/
private theorem s143_integral_log_one_add_div_series (w : ℝ) (hw0 : 0 < w) (hw1 : w ≤ 1) :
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
private theorem s143_alternating_basel :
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
private theorem s143_T_half_eq (z : ℝ) (hz : 1 ≤ z) :
    T z / 2 = ∑' h : ℕ, (-1 : ℝ) ^ h * (1 / z) ^ (h + 1) / ((h : ℝ) + 1) ^ 2 := by
  have hz0 : 0 < z := by linarith
  unfold T
  rw [← tsum_div_const]
  congr 1
  funext h
  rw [div_pow, one_pow]
  field_simp

/-- Page 53, the integral of log(1+t)/t from 1/z to 1, assembled from the
termwise series and the alternating Basel value. -/
private theorem s143_integral_log_one_add_div (z : ℝ) (hz : 1 ≤ z) :
    (∫ t in Set.Ioc (1 / z) 1, log (1 + t) / t) = π ^ 2 / 12 - T z / 2 := by
  have hz0 : 0 < z := by linarith
  have hle : 1 / z ≤ 1 := by rw [div_le_one hz0]; exact hz
  rw [s143_integral_split_at z hz, s143_integral_log_one_add_div_series 1 one_pos le_rfl,
    s143_integral_log_one_add_div_series (1 / z) (by positivity) hle, ← s143_T_half_eq z hz]
  simp only [one_pow, mul_one]
  rw [s143_alternating_basel]

/-- Page 53, the integral of log u / (z+u) from 1 to z. -/
private theorem s143_integral_log_div_add (z : ℝ) (hz : 1 ≤ z) :
    (∫ u in Set.Ioc 1 z, log u / (z + u)) = log 2 * log z - π ^ 2 / 12 + T z / 2 := by
  rw [s143_subst_zt z hz, s143_integral_inv_one_add z hz, s143_parts_log_div_one_add z hz,
    s143_integral_log_one_add_div z hz]
  ring


/-- LEAF: Riesel and Vaughan 1983 page 53, the series expansion of the integral of
2 z log u / (u (z+u)) over 1 < u ≤ z, equal to
(log z)^2 - 2 (log 2) (log z) + pi^2/6 - T z. HARD. -/
theorem log_integral_series (z : ℝ) (hz : 1 ≤ z) :
    (∫ u in Set.Ioc 1 z, 2 * z * log u / (u * (z + u))) =
      log z ^ 2 - 2 * log 2 * log z + π ^ 2 / 6 - T z := by
  rw [s143_partial_fraction_split z hz, s143_integral_log_div_self z hz,
    s143_integral_log_div_add z hz]
  ring

/-- Riesel and Vaughan 1983 page 53, the alternating series T z lies between
0 and 2/z, since its terms decrease in absolute value and alternate in sign. PROVED. -/
theorem T_bracket (z : ℝ) (hz : 1 ≤ z) : 0 ≤ T z ∧ T z ≤ 2 / z := by
  have hz0 : 0 < z := by linarith
  set f : ℕ → ℝ := fun h => 2 / (z ^ (h + 1) * ((h : ℝ) + 1) ^ 2) with hf
  have hterm : (fun h : ℕ => 2 * (-1 : ℝ) ^ h / (z ^ (h + 1) * ((h : ℝ) + 1) ^ 2)) =
      fun h => (-1 : ℝ) ^ h * f h := by
    funext h; simp only [hf]; ring
  have hanti : Antitone f := by
    apply antitone_nat_of_succ_le
    intro h
    simp only [hf]
    apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
    have h1 : z ^ (h + 1) ≤ z ^ (h + 1 + 1) := pow_le_pow_right₀ hz (by omega)
    have h2 : ((h : ℝ) + 1) ^ 2 ≤ (((h + 1 : ℕ) : ℝ) + 1) ^ 2 := by
      have := (Nat.cast_nonneg h : (0:ℝ) ≤ h)
      push_cast; nlinarith
    exact mul_le_mul h1 h2 (by positivity) (by positivity)
  have hs0 : Summable (fun h : ℕ => 2 * (1 / ((h : ℝ) + 1) ^ 2)) := by
    have := (summable_nat_add_iff 1).mpr (Real.summable_one_div_nat_pow.mpr one_lt_two)
    have h2 := this.mul_left 2
    simpa [Nat.cast_add, Nat.cast_one] using h2
  have hbound : ∀ h : ℕ, ‖(-1 : ℝ) ^ h * f h‖ ≤ 2 * (1 / ((h : ℝ) + 1) ^ 2) := by
    intro h
    rw [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, Real.norm_eq_abs,
      abs_of_nonneg (by simp only [hf]; positivity)]
    simp only [hf]
    rw [mul_one_div]
    apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
    have : (1 : ℝ) ≤ z ^ (h + 1) := one_le_pow₀ hz
    nlinarith [sq_nonneg ((h : ℝ) + 1)]
  have hsum : Summable (fun h : ℕ => (-1 : ℝ) ^ h * f h) :=
    (hs0.of_nonneg_of_le (fun h => norm_nonneg _) hbound).of_norm
  have hlim := hsum.hasSum.tendsto_sum_nat
  have hT : T z = ∑' h : ℕ, (-1 : ℝ) ^ h * f h := by
    unfold T; rw [hterm]
  rw [hT]
  constructor
  · have := hanti.alternating_series_le_tendsto hlim 0
    simpa using this
  · have := hanti.tendsto_le_alternating_series hlim 0
    simpa [hf] using this

/-- LEAF: Riesel and Vaughan 1983 page 46 display 2.14, lower bound 1.114073 < A4. HARD, cited numerical evaluation of A0, A2, Euler's constant and the Stieltjes constant. -/
theorem a4_lower_214 : (1114073 / 1000000 : ℝ) < A4 := by
  sorry

/-- LEAF: Riesel and Vaughan 1983 page 46 display 2.14, upper bound A4 < 1.114074. HARD, cited numerical evaluation of A0, A2, Euler's constant and the Stieltjes constant. -/
theorem a4_upper_214 : A4 < (1114074 / 1000000 : ℝ) := by
  sorry

/-- Page 53, the inequalities 0 < A4 < A3 - 2 quoted from display 2.14.
CONDITIONAL ON the display 2.14 leaves `a4_lower_214`, `a4_upper_214` and
`S143SplitBracketA6.a3_lower_214`. -/
theorem a4_bounds_214 : 0 < A4 ∧ A4 < A3 - 2 := by
  have h1 := a4_lower_214
  have h2 := a4_upper_214
  have h3 := S143SplitBracketA6.a3_lower_214
  constructor <;> linarith

/-- Page 53, the closed form of the main term, from the leaves above. -/
theorem main_term_closed_form (z : ℝ) (hz : 1 ≤ z) :
    M z / 2 + (∫ u in Set.Ioc 1 z, z * M u / (z + u) ^ 2) =
      log z ^ 2 + (A3 - 2 * log 2) * log z + A4 + π ^ 2 / 6 - A3 * log 2 - T z -
        A4 / (z + 1) + A3 * log (1 + 1 / z) := by
  have hz1 : z + 1 ≠ 0 := by linarith
  rw [parts_identity z hz, a3_integral z hz, log_integral_series z hz]
  have h : z * A4 / (z + 1) = A4 - A4 / (z + 1) := by
    field_simp
    ring
  rw [h]
  ring

/-- Page 53, the main term bound: the closed form differs from the polynomial of
display 3.14 by at most A3 / z. CONDITIONAL ON the leaves above. -/
theorem main_term_bound (z : ℝ) (hz : 1 ≤ z) :
    |M z / 2 + (∫ u in Set.Ioc 1 z, z * M u / (z + u) ^ 2) -
      (log z ^ 2 + A6one / 2 * log z + A7one / 4)| ≤ A3 / z := by
  have hz0 : 0 < z := by linarith
  obtain ⟨hT0, hT1⟩ := T_bracket z hz
  obtain ⟨hA4, hA43⟩ := a4_bounds_214
  have hA3 : 0 ≤ A3 := by linarith
  have hzi : 0 ≤ 1 / z := by positivity
  have hl0 : 0 ≤ log (1 + 1 / z) := log_nonneg (by linarith)
  have hl1 : log (1 + 1 / z) ≤ 1 / z := by
    have := log_le_sub_one_of_pos (by positivity : (0 : ℝ) < 1 + 1 / z)
    linarith
  have hq0 : 0 ≤ A4 / (z + 1) := by positivity
  have hq1 : A4 / (z + 1) ≤ A4 / z :=
    div_le_div_of_nonneg_left hA4.le hz0 (by linarith)
  have hm1 : A3 * log (1 + 1 / z) ≤ A3 * (1 / z) := mul_le_mul_of_nonneg_left hl1 hA3
  have hm0 : 0 ≤ A3 * log (1 + 1 / z) := mul_nonneg hA3 hl0
  have hsum : 2 / z + A4 / z ≤ A3 / z := by
    rw [← add_div]
    exact div_le_div_of_nonneg_right (by linarith) hz0.le
  have hA3z : A3 * (1 / z) = A3 / z := by ring
  rw [main_term_closed_form z hz]
  unfold A6one A7one
  rw [abs_le]
  constructor <;> nlinarith

/-- Lemma 3, display 3.14 on page 53, assembled from display 3.16 and the
main term leaves. CONDITIONAL ON the leaves of this file. -/
theorem lemma3_eq314_of_leaves : Lemma3ApproxP := by
  intro z hz
  have hz0 : 0 < z := by linarith
  have h316 := eq316 z hz
  have hmain := main_term_bound z hz
  have hneg : z ^ (-1 : ℝ) = 1 / z := by rw [rpow_neg_one, one_div]
  have h8 : A8one / 4 * z ^ (-(1 / 3 : ℝ)) = 2 * A5 * z ^ (-(1 / 3 : ℝ)) := by
    unfold A8one; ring
  have h9 : A9one / 4 * z ^ (-1 : ℝ) = A3 / z := by
    rw [hneg]; unfold A9one; ring
  rw [h8, h9]
  calc |2 * Ctw * S2 z - log z ^ 2 - A6one / 2 * log z - A7one / 4|
      = |(2 * Ctw * S2 z - M z / 2 - (∫ u in Set.Ioc 1 z, z * M u / (z + u) ^ 2)) +
          (M z / 2 + (∫ u in Set.Ioc 1 z, z * M u / (z + u) ^ 2) -
            (log z ^ 2 + A6one / 2 * log z + A7one / 4))| := by ring_nf
    _ ≤ |2 * Ctw * S2 z - M z / 2 - (∫ u in Set.Ioc 1 z, z * M u / (z + u) ^ 2)| +
          |M z / 2 + (∫ u in Set.Ioc 1 z, z * M u / (z + u) ^ 2) -
            (log z ^ 2 + A6one / 2 * log z + A7one / 4)| := abs_add_le _ _
    _ < 2 * A5 * z ^ (-(1 / 3 : ℝ)) + A3 / z := add_lt_add_of_lt_of_le h316 hmain

end
end LeanLab.RieselVaughan1983.S143SplitLemma3

#print axioms LeanLab.RieselVaughan1983.S143SplitLemma3.parts_identity
#print axioms LeanLab.RieselVaughan1983.S143SplitLemma3.a3_integral
#print axioms LeanLab.RieselVaughan1983.S143SplitLemma3.T_bracket
#print axioms LeanLab.RieselVaughan1983.S143SplitLemma3.main_term_closed_form
#print axioms LeanLab.RieselVaughan1983.S143SplitLemma3.main_term_bound
#print axioms LeanLab.RieselVaughan1983.S143SplitLemma3.lemma3_eq314_of_leaves
