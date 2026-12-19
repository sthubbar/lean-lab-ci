import Mathlib.NumberTheory.Chebyshev
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic
import LeanLab.BHP1997.T131PrimeMeasure1208

/-
P0069 page 42. Prime measure on the logarithmic scale.
AI wrote the Lean code. Goldbach is open.
-/
namespace LeanLab.BHP1997.T131PrimeLogMass1208
open Finset MeasureTheory Set Real

/-- P0069 page 42. Partial summation transfers a relative Chebyshev error to
the reciprocal prime sum weighted by log p. -/
theorem prime_log_div_sub_log_le {u v e : ℝ} (hu : 0 < u) (huv : u ≤ v)
    (hθ : ∀ t ∈ Set.Icc u v, |Chebyshev.theta t - t| ≤ e * t) :
    |(∑ p ∈ (Finset.Ioc ⌊u⌋₊ ⌊v⌋₊).filter Nat.Prime, Real.log p / (p : ℝ)) -
      Real.log (v / u)| ≤ e * (2 + Real.log (v / u)) := by
  have hv : 0 < v := hu.trans_le huv
  have he : 0 ≤ e := nonneg_of_mul_nonneg_left
    ((abs_nonneg _).trans (hθ u ⟨le_rfl, huv⟩)) hu
  let c (n : ℕ) : ℝ := if n.Prime then Real.log n else 0
  have hsum (t : ℝ) : (∑ n ∈ Finset.Icc 0 ⌊t⌋₊, c n) = Chebyshev.theta t := by
    rw [Chebyshev.theta_eq_sum_Icc, Finset.sum_filter]
  have hcont : ContinuousOn (fun t : ℝ => t⁻¹) (Set.Icc u v) :=
    continuousOn_id.inv₀ fun _ ht => (hu.trans_le ht.1).ne'
  have hcont2 : ContinuousOn (fun t : ℝ => (t ^ 2)⁻¹) (Set.Icc u v) := by
    exact (continuousOn_id.pow 2).inv₀ fun t ht => pow_ne_zero 2 (hu.trans_le ht.1).ne'
  have hab := sum_mul_eq_sub_sub_integral_mul c (f := fun t : ℝ => t⁻¹) hu.le huv
    (fun _ ht => (hasDerivAt_inv (hu.trans_le ht.1).ne').differentiableAt)
    (by
      rw [deriv_inv']
      exact hcont2.neg.integrableOn_compact isCompact_Icc)
  simp_rw [hsum, deriv_inv, neg_mul, integral_neg, sub_neg_eq_add] at hab
  have hc : (∑ p ∈ Finset.Ioc ⌊u⌋₊ ⌊v⌋₊, (p : ℝ)⁻¹ * c p) =
      ∑ p ∈ (Finset.Ioc ⌊u⌋₊ ⌊v⌋₊).filter Nat.Prime, Real.log p / (p : ℝ) := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun p _ => ?_
    by_cases hp : Nat.Prime p <;> simp [hp, c, div_eq_mul_inv, mul_comm]
  rw [hc] at hab
  have hinv : (∫ t in Set.Ioc u v, t⁻¹) = Real.log (v / u) := by
    rw [← intervalIntegral.integral_of_le huv, integral_inv_of_pos hu hv]
  have hsub : Set.Ioc u v ⊆ Set.Icc u v := Set.Ioc_subset_Icc_self
  have hdiv (t : ℝ) (ht : t ∈ Set.Ioc u v) :
      |(t ^ 2)⁻¹ * (Chebyshev.theta t - t)| ≤ e * t⁻¹ := by
    have ht0 : 0 < t := hu.trans ht.1
    rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (t ^ 2)⁻¹)]
    calc (t ^ 2)⁻¹ * |Chebyshev.theta t - t| ≤ (t ^ 2)⁻¹ * (e * t) :=
          mul_le_mul_of_nonneg_left (hθ t (hsub ht)) (by positivity)
      _ = e * t⁻¹ := by field_simp
  have hti : IntegrableOn (fun t : ℝ => (t ^ 2)⁻¹ * Chebyshev.theta t) (Set.Ioc u v) := by
    refine ((integrableOn_const (C := (u ^ 2)⁻¹ * Chebyshev.theta v)
        (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top))).mono' ?_ ?_
    · exact (measurable_id.pow_const 2).inv.mul Chebyshev.theta_mono.measurable |>.aestronglyMeasurable
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
      have ht0 : 0 < t := hu.trans ht.1
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (by positivity) (Chebyshev.theta_nonneg _))]
      exact mul_le_mul (inv_anti₀ (by positivity) (pow_le_pow_left₀ hu.le ht.1.le 2))
        (Chebyshev.theta_mono ht.2) (Chebyshev.theta_nonneg t) (by positivity)
  have hri : IntegrableOn (fun t : ℝ => t⁻¹) (Set.Ioc u v) :=
    (hcont.integrableOn_compact isCompact_Icc).mono_set hsub
  have heint : |∫ t in Set.Ioc u v, (t ^ 2)⁻¹ * (Chebyshev.theta t - t)| ≤
      e * Real.log (v / u) := by
    rw [← Real.norm_eq_abs, ← hinv, ← integral_const_mul]
    refine norm_integral_le_of_norm_le (hri.const_mul e) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    simpa only [Real.norm_eq_abs] using hdiv t ht
  have hsplit : (∫ t in Set.Ioc u v, (t ^ 2)⁻¹ * (Chebyshev.theta t - t)) =
      (∫ t in Set.Ioc u v, (t ^ 2)⁻¹ * Chebyshev.theta t) - Real.log (v / u) := by
    rw [← hinv, ← integral_sub hti hri]
    apply setIntegral_congr_fun measurableSet_Ioc
    intro t ht
    have ht0 : 0 < t := hu.trans ht.1
    field_simp
  have hpoint (t : ℝ) (ht : t ∈ Set.Icc u v) :
      |t⁻¹ * Chebyshev.theta t - 1| ≤ e := by
    have ht0 : 0 < t := hu.trans_le ht.1
    rw [show t⁻¹ * Chebyshev.theta t - 1 = (Chebyshev.theta t - t) / t by field_simp,
      abs_div, abs_of_pos ht0, div_le_iff₀ ht0]
    exact hθ t ht
  rw [hab, show v⁻¹ * Chebyshev.theta v - u⁻¹ * Chebyshev.theta u +
      (∫ t in Set.Ioc u v, (t ^ 2)⁻¹ * Chebyshev.theta t) - Real.log (v / u) =
      (v⁻¹ * Chebyshev.theta v - 1) - (u⁻¹ * Chebyshev.theta u - 1) +
        ∫ t in Set.Ioc u v, (t ^ 2)⁻¹ * (Chebyshev.theta t - t) by rw [hsplit]; ring]
  have h1 := abs_sub (v⁻¹ * Chebyshev.theta v - 1) (u⁻¹ * Chebyshev.theta u - 1)
  have h2 := abs_add_le ((v⁻¹ * Chebyshev.theta v - 1) - (u⁻¹ * Chebyshev.theta u - 1))
    (∫ t in Set.Ioc u v, (t ^ 2)⁻¹ * (Chebyshev.theta t - t))
  linarith only [h1, h2, hpoint v ⟨huv, le_rfl⟩, hpoint u ⟨le_rfl, huv⟩, heint]

open Classical
open scoped ENNReal

set_option quotPrecheck false

private noncomputable abbrev logPrimes (x : ℝ) : Finset ℕ :=
  (Finset.Ioc ⌊x ^ (1 / 10 : ℝ)⌋₊ ⌊x⌋₊).filter Nat.Prime

/-- P0069 page 42. The logarithmic prime measure on the exponent interval
from one tenth to one, with atom weight log p divided by p log x. -/
noncomputable def logPrimeMeasure (x : ℝ) : Measure ℝ :=
  ∑ p ∈ logPrimes x, ENNReal.ofReal (Real.log p / (p : ℝ) / Real.log x) •
    Measure.dirac (Real.log p / Real.log x)

/-- P0069 page 42. The logarithmic prime measure has finite total mass. -/
theorem logPrimeMeasure_finite (x : ℝ) : IsFiniteMeasure (logPrimeMeasure x) := by
  refine ⟨?_⟩
  simp only [logPrimeMeasure, Measure.finsetSum_apply, Measure.smul_apply,
    Measure.dirac_apply_of_mem (mem_univ _), smul_eq_mul, mul_one]
  exact ENNReal.sum_lt_top.mpr (fun _ _ => ENNReal.ofReal_lt_top)

/-- P0069 page 42. The mass of a set is the weighted sum of the primes whose
logarithmic exponents belong to it. -/
theorem logPrimeMeasure_real_apply {x : ℝ} (hx : 1 < x) (s : Set ℝ) :
    (logPrimeMeasure x).real s =
      ∑ p ∈ (logPrimes x).filter (fun p : ℕ => Real.log (p : ℝ) / Real.log x ∈ s),
        Real.log p / (p : ℝ) / Real.log x := by
  rw [measureReal_def, logPrimeMeasure, Measure.finsetSum_apply, ENNReal.toReal_sum]
  · conv_rhs => rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro p hp
    have hnonneg : 0 ≤ Real.log (p : ℝ) / (p : ℝ) / Real.log x :=
      div_nonneg (div_nonneg (Real.log_natCast_nonneg p) (Nat.cast_nonneg p)) (Real.log_pos hx).le
    by_cases h : Real.log p / Real.log x ∈ s
    · simp [Measure.smul_apply, smul_eq_mul, h, ENNReal.toReal_ofReal hnonneg]
    · simp [Measure.smul_apply, smul_eq_mul, Measure.dirac_apply, h]
  · intro p hp
    rcases Measure.dirac_apply_eq_zero_or_one (a := Real.log p / Real.log x) (s := s) with h | h
    · simp [Measure.smul_apply, smul_eq_mul, h]
    · simp [Measure.smul_apply, smul_eq_mul, h]

/-- P0069 page 42. Taking the logarithm changes a prime window with power
endpoints to the corresponding interval of exponents. -/
theorem logPrimeMeasure_Ioc {x a b : ℝ} (hx : 1 < x) (ha : 1 / 10 ≤ a)
    (_hab : a ≤ b) (hb : b ≤ 1) :
    (logPrimeMeasure x).real (Set.Ioc a b) =
      (∑ p ∈ (Finset.Ioc ⌊x ^ a⌋₊ ⌊x ^ b⌋₊).filter Nat.Prime, Real.log p / (p : ℝ)) /
        Real.log x := by
  have hx0 : 0 < x := zero_lt_one.trans hx
  have hL : 0 < Real.log x := Real.log_pos hx
  have hwin (p : ℕ) (hp : p.Prime) :
      Real.log p / Real.log x ∈ Set.Ioc a b ↔ p ∈ Finset.Ioc ⌊x ^ a⌋₊ ⌊x ^ b⌋₊ := by
    have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.pos
    rw [Finset.mem_Ioc, Nat.floor_lt (by positivity), Nat.le_floor_iff (by positivity), Set.mem_Ioc,
      lt_div_iff₀ hL, div_le_iff₀ hL, ← Real.log_rpow hx0, ← Real.log_rpow hx0,
      Real.log_lt_log_iff (by positivity) hp0, Real.log_le_log_iff hp0 (by positivity)]
  rw [logPrimeMeasure_real_apply hx, Finset.sum_div
    ((Finset.Ioc ⌊x ^ a⌋₊ ⌊x ^ b⌋₊).filter Nat.Prime)
    (fun p : ℕ => Real.log p / (p : ℝ)) (Real.log x)]
  refine Finset.sum_congr ?_ (fun _ _ => rfl)
  ext p
  simp only [Finset.mem_filter]
  constructor
  · rintro ⟨⟨_, hp⟩, h⟩
    exact ⟨(hwin p hp).mp h, hp⟩
  · rintro ⟨h, hp⟩
    have hlow := Nat.floor_le_floor (Real.rpow_le_rpow_of_exponent_le hx.le ha)
    have hhigh := Nat.floor_le_floor (Real.rpow_le_rpow_of_exponent_le hx.le hb)
    rw [Real.rpow_one] at hhigh
    exact ⟨⟨Finset.mem_Ioc.mpr ⟨hlow.trans_lt (Finset.mem_Ioc.mp h).1,
      (Finset.mem_Ioc.mp h).2.trans hhigh⟩, hp⟩, (hwin p hp).mpr h⟩

/-- P0069 page 42. The mass of either single endpoint of an exponent
interval is at most the reciprocal of x to the one tenth. -/
theorem logPrimeMeasure_singleton_le {x : ℝ} (hx : 1 < x) (a : ℝ) :
    (logPrimeMeasure x).real {a} ≤ (x ^ (1 / 10 : ℝ))⁻¹ := by
  rw [logPrimeMeasure_real_apply hx]
  let P := (logPrimes x).filter (fun p : ℕ => Real.log (p : ℝ) / Real.log x ∈ ({a} : Set ℝ))
  have hcard : P.card ≤ 1 := Finset.card_le_one.mpr fun p hp q hq => by
    obtain ⟨hp, hpa⟩ := Finset.mem_filter.mp hp
    obtain ⟨hq, hqa⟩ := Finset.mem_filter.mp hq
    have hpp := (Finset.mem_filter.mp hp).2
    have hqp := (Finset.mem_filter.mp hq).2
    have hab : Real.log p = Real.log q := by
      simp only [Set.mem_singleton_iff] at hpa hqa
      exact (div_left_inj' (Real.log_pos hx).ne').mp (hpa.trans hqa.symm)
    exact_mod_cast (Real.log_injOn_pos (show (0 : ℝ) < p by exact_mod_cast hpp.pos)
      (show (0 : ℝ) < q by exact_mod_cast hqp.pos) hab)
  have hterm (p : ℕ) (hp : p ∈ P) :
      Real.log (p : ℝ) / (p : ℝ) / Real.log x ≤ (x ^ (1 / 10 : ℝ))⁻¹ := by
    obtain ⟨hwin, hpr⟩ := Finset.mem_filter.mp (Finset.mem_filter.mp hp).1
    obtain ⟨hlo, hhi⟩ := Finset.mem_Ioc.mp hwin
    have hxpow : 0 < x ^ (1 / 10 : ℝ) := by positivity
    have hpl : x ^ (1 / 10 : ℝ) < (p : ℝ) := (Nat.floor_lt hxpow.le).mp hlo
    have hph : (p : ℝ) ≤ x := (Nat.le_floor_iff (by positivity)).mp hhi
    have hlog := Real.log_le_log (by exact_mod_cast hpr.pos) hph
    rw [div_right_comm]
    exact (div_le_div_of_nonneg_right ((div_le_one (Real.log_pos hx)).mpr hlog)
      (Nat.cast_nonneg p)).trans (by simpa only [one_div] using inv_anti₀ hxpow hpl.le)
  calc ∑ p ∈ P, Real.log (p : ℝ) / (p : ℝ) / Real.log x
      ≤ ∑ _ ∈ P, (x ^ (1 / 10 : ℝ))⁻¹ := Finset.sum_le_sum hterm
    _ ≤ _ := by
      simp only [Finset.sum_const, nsmul_eq_mul]
      simpa using mul_le_mul_of_nonneg_right (by exact_mod_cast hcard : (P.card : ℝ) ≤ 1)
        (by positivity : 0 ≤ (x ^ (1 / 10 : ℝ))⁻¹)


/-- P0069 page 42. A uniform relative theta error on the range of prime
factors gives a uniform interval discrepancy in logarithmic exponents. -/
theorem logPrimeMeasure_Ioc_discrepancy {x e a b : ℝ} (hx : 1 < x)
    (hL : 1 ≤ Real.log x) (he : 0 ≤ e) (ha : (1 / 10 : ℝ) ≤ a) (hab : a ≤ b) (hb : b ≤ 1)
    (hθ : ∀ t ∈ Set.Icc (x ^ (1 / 10 : ℝ)) x, |Chebyshev.theta t - t| ≤ e * t) :
    |(logPrimeMeasure x).real (Set.Ioc a b) - (b - a)| ≤ 3 * e := by
  have hx0 : 0 < x := zero_lt_one.trans hx
  have hL0 : 0 < Real.log x := Real.log_pos hx
  have hlow : x ^ (1 / 10 : ℝ) ≤ x ^ a := Real.rpow_le_rpow_of_exponent_le hx.le ha
  have huv : x ^ a ≤ x ^ b := Real.rpow_le_rpow_of_exponent_le hx.le hab
  have hhigh : x ^ b ≤ x := by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hx.le hb
  have h := prime_log_div_sub_log_le (by positivity : 0 < x ^ a) huv
    (fun t ht => hθ t ⟨hlow.trans ht.1, ht.2.trans hhigh⟩)
  have hlog : Real.log (x ^ b / x ^ a) = (b - a) * Real.log x := by
    rw [Real.log_div (by positivity) (by positivity), Real.log_rpow hx0, Real.log_rpow hx0]
    ring
  have hlog_le : Real.log (x ^ b / x ^ a) ≤ Real.log x := by
    rw [hlog]
    exact mul_le_of_le_one_left hL0.le (by linarith)
  rw [logPrimeMeasure_Ioc hx ha hab hb]
  let S := ∑ p ∈ (Finset.Ioc ⌊x ^ a⌋₊ ⌊x ^ b⌋₊).filter Nat.Prime, Real.log p / (p : ℝ)
  change |S / Real.log x - (b - a)| ≤ _
  rw [show S / Real.log x - (b - a) = (S - (b - a) * Real.log x) / Real.log x by field_simp,
    abs_div, abs_of_pos hL0, div_le_iff₀ hL0]
  rw [hlog] at h
  calc
    _ ≤ e * (2 + (b - a) * Real.log x) := h
    _ ≤ 3 * e * Real.log x := by
      rw [hlog] at hlog_le
      nlinarith only [mul_nonneg he (sub_nonneg.mpr hL),
        mul_nonneg he (sub_nonneg.mpr hlog_le)]

/-- P0069 page 42. The logarithmic prime measure and Lebesgue measure give
nearby masses to a bounded order-connected set of admissible exponents. -/
theorem logPrimeMeasure_discrepancy {x e : ℝ} (hx : 1 < x) (hL : 1 ≤ Real.log x) (he : 0 ≤ e)
    (hθ : ∀ t ∈ Set.Icc (x ^ (1 / 10 : ℝ)) x, |Chebyshev.theta t - t| ≤ e * t)
    {s : Set ℝ} (hs : s.OrdConnected) (hs' : s ⊆ Set.Icc (1 / 10) 1) :
    |(logPrimeMeasure x).real s - (volume : Measure ℝ).real s| ≤
      3 * e + (x ^ (1 / 10 : ℝ))⁻¹ := by
  let μ := logPrimeMeasure x
  let B := Set.Icc (1 / 10 : ℝ) 1
  let ν := (volume : Measure ℝ).restrict B
  have hμ : IsFiniteMeasure μ := logPrimeMeasure_finite x
  have hν : IsFiniteMeasure ν := ⟨by simp [ν, B, Real.volume_Icc]⟩
  have hsM : MeasurableSet s := hs.measurableSet
  have hall (t : Set ℝ) (ht : MeasurableSet t) (ht' : t ⊆ B) : ν.real t = volume.real t := by
    change ((volume : Measure ℝ).restrict B).real t = _
    rw [measureReal_restrict_apply ht, Set.inter_eq_left.mpr ht']
  rw [← hall s hsM hs']
  refine LeanLab.BHP1997.T131PrimeMeasure1208.measureReal_sub_le_of_ordConnected hs
    (by positivity) hs' ?_ ?_
  · intro u v hu huv hv
    rw [hall _ measurableSet_Icc (Set.Icc_subset_Icc hu hv), Real.volume_real_Icc, max_eq_left (sub_nonneg.mpr huv)]
    have h := (abs_le.mp (logPrimeMeasure_Ioc_discrepancy hx hL he hu huv hv hθ)).1
    have hsub : Set.Ioc u v ⊆ Set.Ioo u v ∪ {v} := by
      intro w hw
      rcases lt_or_eq_of_le hw.2 with h | rfl
      · exact Or.inl ⟨hw.1, h⟩
      · exact Or.inr rfl
    have hb := (measureReal_mono (μ := μ) hsub).trans (measureReal_union_le _ _)
    linarith only [h, hb, logPrimeMeasure_singleton_le hx v]
  · intro u v hu huv hv
    rw [hall _ measurableSet_Ioo ((Set.Ioo_subset_Icc_self).trans (Set.Icc_subset_Icc hu hv)),
      Real.volume_real_Ioo, max_eq_left (sub_nonneg.mpr huv)]
    have h := (abs_le.mp (logPrimeMeasure_Ioc_discrepancy hx hL he hu huv hv hθ)).2
    have hsub : Set.Icc u v ⊆ Set.Ioc u v ∪ {u} := by
      intro w hw
      rcases lt_or_eq_of_le hw.1 with h | rfl
      · exact Or.inl ⟨h, hw.2⟩
      · exact Or.inr rfl
    have hb := (measureReal_mono (μ := μ) hsub).trans (measureReal_union_le _ _)
    linarith only [h, hb, logPrimeMeasure_singleton_le hx u]

/-- P0069 page 42. For small enough relative theta error the logarithmic
prime measure has mass at most one. -/
theorem logPrimeMeasure_univ_le_one {x e : ℝ} (hx : 1 < x) (hL : 1 ≤ Real.log x)
    (he : 0 ≤ e) (he' : 3 * e ≤ 1 / 10)
    (hθ : ∀ t ∈ Set.Icc (x ^ (1 / 10 : ℝ)) x, |Chebyshev.theta t - t| ≤ e * t) :
    logPrimeMeasure x univ ≤ 1 := by
  have hfin := logPrimeMeasure_finite x
  have heq : (logPrimeMeasure x).real univ = (logPrimeMeasure x).real (Set.Ioc (1 / 10) 1) := by
    rw [logPrimeMeasure_real_apply hx, logPrimeMeasure_real_apply hx]
    apply Finset.sum_congr _ (fun _ _ => rfl)
    ext p
    simp only [Finset.mem_filter, mem_univ, and_true]
    refine ⟨fun hp => ⟨hp, ?_⟩, And.left⟩
    obtain ⟨hpI, hpp⟩ := hp
    have hp0 : (0 : ℝ) < p := by exact_mod_cast hpp.pos
    rw [Finset.mem_Ioc] at hpI
    have hL0 := Real.log_pos hx
    refine ⟨(lt_div_iff₀ hL0).mpr ?_, (div_le_one hL0).mpr ?_⟩
    · rw [← Real.log_rpow (by positivity : 0 < x)]
      exact Real.log_lt_log (by positivity) ((Nat.floor_lt (by positivity)).mp hpI.1)
    · exact Real.log_le_log hp0 ((Nat.le_floor_iff (by positivity)).mp hpI.2)
  apply (ENNReal.toReal_le_toReal (measure_ne_top _ _) (by simp)).mp
  change (logPrimeMeasure x).real univ ≤ (1 : ℝ≥0∞).toReal
  rw [heq, ENNReal.toReal_one]
  have h := (abs_le.mp (logPrimeMeasure_Ioc_discrepancy hx hL he
    (le_refl (1 / 10 : ℝ)) (by norm_num) le_rfl hθ)).2
  linarith only [h, he']

end LeanLab.BHP1997.T131PrimeLogMass1208
