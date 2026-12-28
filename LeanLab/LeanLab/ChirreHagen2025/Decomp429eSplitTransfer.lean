import LeanLab.ChirreHagen2025.Decomp391a
import LeanLab.ChirreHagen2025.Decomp429e
import LeanLab.PNTPort.StrongPNT.MediumPNT

/-!
Split of `Decomp429e.mangoldt_psi_transfer`, burst-20261122, session S88.
Ramare 2013 pages 118 to 120 and JRT 2023 page 3 proof of Lemma 9.
The weighted Mangoldt sum is written by partial summation as
log x - gamma + (psi x - x)/x minus a tail integral of (psi t - t)/t^2,
and the tail integral is bounded by the explicit formula.
AI wrote this Lean code. Goldbach is open.
-/
namespace LeanLab.ChirreHagen2025.Decomp429eSplitTransfer
open ArithmeticFunction LeanLab.ChirreHagen2025.Decomp429e
open MeasureTheory Set

/-- Ramare 2013 page 118, Abel partial summation of the Mangoldt sum with weight
1/n, written as psi x / x plus the integral over (1, x] of psi t / t^2. PROVED S123 by
Mathlib's Abel summation `sum_mul_eq_sub_sub_integral_mul`. -/
private theorem mangoldt_abel_finite (x : ℝ) (hx : 1 ≤ x) :
    (∑ n ∈ Finset.Icc 1 ⌊x⌋₊, vonMangoldt n / (n : ℝ)) =
      Chebyshev.psi x / x + ∫ t in Set.Ioc 1 x, Chebyshev.psi t / t ^ 2 := by
  have hx1 : (1 : ℝ) ≤ x := hx
  have hfl : 1 ≤ ⌊x⌋₊ := Nat.le_floor (by exact_mod_cast hx1)
  have hA := sum_mul_eq_sub_sub_integral_mul (fun n : ℕ => (vonMangoldt n : ℝ))
    (f := fun t : ℝ => t⁻¹) (a := 1) (b := x) zero_le_one hx1
    (fun t ht => differentiableAt_inv (by linarith [ht.1]))
    (by
      have : ContinuousOn (fun t : ℝ => -(t ^ 2)⁻¹) (Set.Icc 1 x) := by
        apply ContinuousOn.neg
        apply ContinuousOn.inv₀ (continuousOn_id.pow 2)
        intro t ht; have : (1:ℝ) ≤ t := ht.1; exact pow_ne_zero 2 (lt_of_lt_of_le one_pos this).ne'
      refine (this.integrableOn_Icc).congr_fun (fun t _ => ?_) measurableSet_Icc
      simp [deriv_inv])
  have hL : (∑ n ∈ Finset.Icc 1 ⌊x⌋₊, vonMangoldt n / (n : ℝ)) =
      ∑ k ∈ Finset.Ioc ⌊(1 : ℝ)⌋₊ ⌊x⌋₊, (fun t : ℝ => t⁻¹) (k : ℝ) * (vonMangoldt k : ℝ) := by
    rw [← Finset.add_sum_Ioc_eq_sum_Icc hfl]
    simp [div_eq_inv_mul]
  rw [hL, hA, ← Chebyshev.psi_eq_sum_Icc]
  have h01 : (∑ k ∈ Finset.Icc 0 ⌊(1 : ℝ)⌋₊, (vonMangoldt k : ℝ)) = 0 := by
    simp [Finset.sum_Icc_succ_top]
  rw [h01]
  have hI : (∫ t in Set.Ioc 1 x, deriv (fun t : ℝ => t⁻¹) t *
      ∑ k ∈ Finset.Icc 0 ⌊t⌋₊, (vonMangoldt k : ℝ)) =
      -∫ u in Set.Ioc 1 x, Chebyshev.psi u / u ^ 2 := by
    rw [← MeasureTheory.integral_neg]
    refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
    simp only [deriv_inv, ← Chebyshev.psi_eq_sum_Icc]
    ring
  rw [hI]
  simp [div_eq_inv_mul]


/-- On `(1, 2]` the Mangoldt sum has not started, so the error integrand is exactly `-1/t`.
PROVED FREE-cursor task4775. -/
private theorem integrable_psi_error_Ioc_one_two :
    IntegrableOn (fun t : ℝ => (Chebyshev.psi t - t) / t ^ 2) (Ioc 1 2) := by
  have h12 : (1 : ℝ) ≤ 2 := by norm_num
  have hpsi : IntervalIntegrable Chebyshev.psi volume 1 2 := Chebyshev.psi_mono.intervalIntegrable
  have hdiff : IntervalIntegrable (fun t : ℝ => Chebyshev.psi t - t) volume 1 2 :=
    hpsi.sub (continuous_id.intervalIntegrable 1 2)
  have hinv : ContinuousOn (fun t : ℝ => t ^ (-2 : ℤ)) (uIcc 1 2) := by
    rw [uIcc_of_le h12]
    exact continuousOn_id.zpow₀ (-2) (fun x hx => Or.inl (ne_of_gt (lt_of_lt_of_le one_pos hx.1)))
  have hmul := hdiff.mul_continuousOn hinv
  have hii : IntervalIntegrable (fun t : ℝ => (Chebyshev.psi t - t) / t ^ 2) volume 1 2 :=
    hmul.congr (fun t ht => by simpa [div_eq_mul_inv, zpow_neg, zpow_two])
  rwa [intervalIntegrable_iff_integrableOn_Ioc_of_le h12] at hii

/-- The same integrability on `(1, T]` for an arbitrary `T ≥ 1`, by copying the argument of
`integrable_psi_error_Ioc_one_two` with `2` replaced by `T`. Needed to glue the small range to
the tail at an unspecified cut-off. -/
private theorem integrable_psi_error_Ioc (T : ℝ) (hT : (1 : ℝ) ≤ T) :
    IntegrableOn (fun t : ℝ => (Chebyshev.psi t - t) / t ^ 2) (Ioc 1 T) := by
  have hpsi : IntervalIntegrable Chebyshev.psi volume 1 T := Chebyshev.psi_mono.intervalIntegrable
  have hdiff : IntervalIntegrable (fun t : ℝ => Chebyshev.psi t - t) volume 1 T :=
    hpsi.sub (continuous_id.intervalIntegrable 1 T)
  have hinv : ContinuousOn (fun t : ℝ => t ^ (-2 : ℤ)) (uIcc 1 T) := by
    rw [uIcc_of_le hT]
    exact continuousOn_id.zpow₀ (-2) (fun x hx => Or.inl (ne_of_gt (lt_of_lt_of_le one_pos hx.1)))
  have hmul := hdiff.mul_continuousOn hinv
  have hii : IntervalIntegrable (fun t : ℝ => (Chebyshev.psi t - t) / t ^ 2) volume 1 T :=
    hmul.congr (fun t ht => by simpa [div_eq_mul_inv, zpow_neg, zpow_two])
  rwa [intervalIntegrable_iff_integrableOn_Ioc_of_le hT] at hii

/-- `x ↦ exp (-c * x ^ p)` is integrable on a half line when `c > 0` and `p > 0`: it is
eventually below `x ↦ x ^ (-2)`, because `log =o (x ^ p)` at infinity. -/
private theorem integrableOn_exp_neg_mul_rpow (c p : ℝ) (hc : 0 < c) (hp : 0 < p) (A : ℝ) :
    IntegrableOn (fun x : ℝ => Real.exp (-c * x ^ p)) (Set.Ioi A) := by
  have hcont : Continuous fun x : ℝ => Real.exp (-c * x ^ p) := by fun_prop
  have hcmp : ∀ᶠ x : ℝ in Filter.atTop, Real.exp (-c * x ^ p) ≤ x ^ (-2 : ℝ) := by
    have hlit : Real.log =o[Filter.atTop] (fun x : ℝ => x ^ p) := isLittleO_log_rpow_atTop hp
    rw [Asymptotics.isLittleO_iff] at hlit
    filter_upwards [hlit (c := c / 2) (by linarith),
      Filter.eventually_ge_atTop (1 : ℝ)] with x hx hx1
    have hx0 : (0 : ℝ) < x := by linarith
    rw [Real.norm_of_nonneg (Real.log_nonneg hx1),
      Real.norm_of_nonneg (Real.rpow_nonneg hx0.le p)] at hx
    have h4 : Real.exp (-(2 * Real.log x)) = x ^ (-2 : ℝ) := by
      rw [Real.rpow_def_of_pos hx0]; congr 1; ring
    rw [← h4]
    exact Real.exp_le_exp.mpr (by linarith)
  obtain ⟨b, hb⟩ := Filter.eventually_atTop.1 hcmp
  have hA : A ≤ max A (max b 1) := le_max_left _ _
  have hBb : b ≤ max A (max b 1) :=
    le_trans (le_max_left b 1) (le_max_right A (max b 1))
  have hB0 : (0 : ℝ) < max A (max b 1) := by
    have h1 : (1 : ℝ) ≤ max b 1 := le_max_right _ _
    have h2 : max b 1 ≤ max A (max b 1) := le_max_right _ _
    linarith
  have htail : IntegrableOn (fun x : ℝ => Real.exp (-c * x ^ p))
      (Set.Ioi (max A (max b 1))) := by
    have hmaj : IntegrableOn (fun x : ℝ => x ^ (-2 : ℝ)) (Set.Ioi (max A (max b 1))) :=
      integrableOn_Ioi_rpow_of_lt (by norm_num) hB0
    have haesm : AEStronglyMeasurable (fun x : ℝ => Real.exp (-c * x ^ p))
        (volume.restrict (Set.Ioi (max A (max b 1)))) :=
      hcont.measurable.aestronglyMeasurable.mono_measure Measure.restrict_le_self
    refine Integrable.mono' hmaj haesm ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    rw [Real.norm_of_nonneg (Real.exp_pos _).le]
    exact hb x (le_trans hBb (le_of_lt hx))
  have hcomp : IntegrableOn (fun x : ℝ => Real.exp (-c * x ^ p))
      (Set.Ioc A (max A (max b 1))) := by
    have hii : IntervalIntegrable (fun x : ℝ => Real.exp (-c * x ^ p)) volume A
        (max A (max b 1)) := hcont.intervalIntegrable _ _
    rwa [intervalIntegrable_iff_integrableOn_Ioc_of_le hA] at hii
  rw [← Set.Ioc_union_Ioi_eq_Ioi hA]
  exact hcomp.union htail

/-- Change of variables `t = exp x` turns `exp (-c * (log t) ^ p) / t` on `(T, ∞)` into
`exp (-c * x ^ p)` on `(log T, ∞)`. -/
private theorem integrableOn_exp_neg_log_rpow_div (c p : ℝ) (hc : 0 < c) (hp : 0 < p) {T : ℝ}
    (hT : 0 < T) :
    IntegrableOn (fun t : ℝ => Real.exp (-c * (Real.log t) ^ p) / t) (Set.Ioi T) := by
  have hiff := MeasureTheory.integrableOn_comp_exp_Ioi
    (E := ℝ) (fun t : ℝ => Real.exp (-c * (Real.log t) ^ p) / t) (Real.log T)
  rw [Real.exp_log hT] at hiff
  rw [← hiff]
  have hcongr : (fun x : ℝ => Real.exp x •
      (fun t : ℝ => Real.exp (-c * (Real.log t) ^ p) / t) (Real.exp x))
      = fun x : ℝ => Real.exp (-c * x ^ p) := by
    funext x
    simp only [smul_eq_mul, Real.log_exp]
    field_simp
  rw [hcongr]
  exact integrableOn_exp_neg_mul_rpow c p hc hp (Real.log T)

/-- `t ↦ log t * t ^ a` is integrable on `(1, ∞)` for `a < -1`: `log t ≤ t ^ ε / ε` gives it
at the price of an arbitrarily small increase of the exponent. -/
private theorem integrableOn_log_mul_rpow {a : ℝ} (ha : a < -1) :
    IntegrableOn (fun t : ℝ => Real.log t * t ^ a) (Set.Ioi 1) := by
  set ε := (-a - 1) / 2 with hεdef
  have hε : 0 < ε := by rw [hεdef]; linarith
  have hae : a + ε < -1 := by rw [hεdef]; linarith
  have hmaj : IntegrableOn (fun t : ℝ => ε⁻¹ * t ^ (a + ε)) (Set.Ioi 1) :=
    (integrableOn_Ioi_rpow_of_lt hae one_pos).const_mul ε⁻¹
  have hlog : ContinuousOn (fun t : ℝ => Real.log t) (Set.Ioi 1) :=
    Real.continuousOn_log.mono (fun x hx => by
      simp only [Set.mem_compl_iff, Set.mem_singleton_iff]
      exact ne_of_gt (lt_trans zero_lt_one hx))
  have hrp : ContinuousOn (fun t : ℝ => t ^ a) (Set.Ioi 1) := by
    refine continuousOn_id.rpow_const ?_
    intro t ht
    exact Or.inl (ne_of_gt (lt_trans zero_lt_one ht))
  have hcont : ContinuousOn (fun t : ℝ => Real.log t * t ^ a) (Set.Ioi 1) := hlog.mul hrp
  refine Integrable.mono' hmaj (hcont.aestronglyMeasurable measurableSet_Ioi) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  have ht1 : (1 : ℝ) ≤ t := le_of_lt ht
  have ht0 : (0 : ℝ) < t := by linarith
  have hlog0 : (0 : ℝ) ≤ Real.log t := Real.log_nonneg ht1
  rw [Real.norm_of_nonneg (mul_nonneg hlog0 (Real.rpow_nonneg ht0.le a))]
  calc Real.log t * t ^ a ≤ (t ^ ε / ε) * t ^ a :=
        mul_le_mul_of_nonneg_right (Real.log_le_rpow_div ht0.le hε) (Real.rpow_nonneg ht0.le a)
    _ = ε⁻¹ * t ^ (a + ε) := by rw [Real.rpow_add ht0]; ring

/-- `psi t * t ^ (-sigma - 1)` is integrable on `(1, ∞)` for `sigma > 1`, from Chebyshev's
elementary bound `psi t ≤ log 4 * t + 2 * sqrt t * log t`. -/
private theorem integrableOn_psi_mul_rpow_neg {σ : ℝ} (hσ : 1 < σ) :
    IntegrableOn (fun t : ℝ => Chebyshev.psi t * t ^ (-σ - 1)) (Set.Ioi 1) := by
  have hA : IntegrableOn (fun t : ℝ => t ^ (-σ)) (Set.Ioi 1) :=
    integrableOn_Ioi_rpow_of_lt (by linarith : -σ < -1) one_pos
  have hB : IntegrableOn (fun t : ℝ => Real.log t * t ^ (-σ)) (Set.Ioi 1) :=
    integrableOn_log_mul_rpow (by linarith : -σ < -1)
  have hmaj : IntegrableOn
      (fun t : ℝ => Real.log 4 * t ^ (-σ) + 2 * (Real.log t * t ^ (-σ))) (Set.Ioi 1) :=
    (hA.const_mul (Real.log 4)).add (hB.const_mul 2)
  have hmeasψ : AEStronglyMeasurable (fun t : ℝ => Chebyshev.psi t)
      (volume.restrict (Set.Ioi 1)) :=
    Chebyshev.psi_mono.measurable.aestronglyMeasurable.mono_measure Measure.restrict_le_self
  have hmeasr : AEStronglyMeasurable (fun t : ℝ => t ^ (-σ - 1))
      (volume.restrict (Set.Ioi 1)) := by
    have hc : ContinuousOn (fun t : ℝ => t ^ (-σ - 1)) (Set.Ioi 1) := by
      refine continuousOn_id.rpow_const ?_
      intro t ht
      exact Or.inl (ne_of_gt (lt_trans zero_lt_one ht))
    exact hc.aestronglyMeasurable measurableSet_Ioi
  refine Integrable.mono' hmaj (hmeasψ.mul hmeasr) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  have ht1 : (1 : ℝ) ≤ t := le_of_lt ht
  have ht0 : (0 : ℝ) < t := by linarith
  have hk : (0 : ℝ) ≤ t ^ (-σ - 1) := Real.rpow_nonneg ht0.le _
  have hpsi : Chebyshev.psi t ≤ Real.log 4 * t + 2 * Real.sqrt t * Real.log t :=
    Chebyshev.psi_le ht1
  have hlog0 : (0 : ℝ) ≤ Real.log t := Real.log_nonneg ht1
  have hsqrt : Real.sqrt t ≤ t := by
    have h2 : t ≤ t * t := by nlinarith
    calc Real.sqrt t ≤ Real.sqrt (t * t) := Real.sqrt_le_sqrt h2
      _ = t := Real.sqrt_mul_self ht0.le
  rw [Real.norm_of_nonneg (mul_nonneg (Chebyshev.psi_nonneg t) hk)]
  have step : Chebyshev.psi t * t ^ (-σ - 1) ≤
      (Real.log 4 * t + 2 * Real.sqrt t * Real.log t) * t ^ (-σ - 1) :=
    mul_le_mul_of_nonneg_right hpsi hk
  have hsplit : (Real.log 4 * t + 2 * Real.sqrt t * Real.log t) * t ^ (-σ - 1)
      ≤ (Real.log 4 * t + 2 * t * Real.log t) * t ^ (-σ - 1) := by
    apply mul_le_mul_of_nonneg_right _ hk
    nlinarith [hlog0]
  have h1 : t * t ^ (-σ - 1) = t ^ (-σ) := by
    have h2 : t ^ (1 : ℝ) * t ^ (-σ - 1) = t ^ (-σ) := by
      rw [← Real.rpow_add ht0, show (1 : ℝ) + (-σ - 1) = -σ by ring]
    simpa using h2
  have heq : (Real.log 4 * t + 2 * t * Real.log t) * t ^ (-σ - 1)
      = Real.log 4 * t ^ (-σ) + 2 * (Real.log t * t ^ (-σ)) := by
    calc (Real.log 4 * t + 2 * t * Real.log t) * t ^ (-σ - 1)
        = Real.log 4 * (t * t ^ (-σ - 1)) + 2 * Real.log t * (t * t ^ (-σ - 1)) := by ring
      _ = Real.log 4 * t ^ (-σ) + 2 * (Real.log t * t ^ (-σ)) := by rw [h1]; ring
  linarith [step, hsplit, heq.le, heq.ge]

/-- Abel summation of the Mangoldt sum with weight `n ^ (-σ)`: the finite identity
`sum_{n <= N} Λ n * n ^ (-σ) = ψ N * N ^ (-σ) + σ * ∫_1^N ψ t * t ^ (-σ - 1)`. -/
private theorem mangoldt_abel_weighted (σ N : ℝ) (hN : 1 ≤ N) :
    (∑ k ∈ Finset.Icc 1 ⌊N⌋₊, (k : ℝ) ^ (-σ) * vonMangoldt k) =
      N ^ (-σ) * Chebyshev.psi N +
        σ * ∫ t in Set.Ioc 1 N, Chebyshev.psi t * t ^ (-σ - 1) := by
  have hderiv_eq : ∀ t ∈ Set.Icc (1 : ℝ) N,
      deriv (fun t : ℝ => t ^ (-σ)) t = -σ * t ^ (-σ - 1) := by
    intro t ht
    have ht0 : (0 : ℝ) < t := lt_of_lt_of_le zero_lt_one ht.1
    exact (Real.hasDerivAt_rpow_const (Or.inl (ne_of_gt ht0))).deriv
  have hcont_deriv : ContinuousOn (fun t : ℝ => -σ * t ^ (-σ - 1)) (Set.Icc 1 N) := by
    refine continuousOn_const.mul ?_
    refine continuousOn_id.rpow_const ?_
    intro t ht
    exact Or.inl (ne_of_gt (lt_of_lt_of_le zero_lt_one ht.1))
  have hf_int : IntegrableOn (deriv (fun t : ℝ => t ^ (-σ))) (Set.Icc 1 N) :=
    (hcont_deriv.integrableOn_compact isCompact_Icc).congr_fun
      (fun t ht => (hderiv_eq t ht).symm) measurableSet_Icc
  have hmain := sum_mul_eq_sub_integral_mul₀
    (c := fun n : ℕ => (vonMangoldt n : ℝ)) (f := fun t : ℝ => t ^ (-σ))
    (by simp) N (fun t ht => (Real.hasDerivAt_rpow_const
      (Or.inl (ne_of_gt (lt_of_lt_of_le zero_lt_one ht.1)))).differentiableAt) hf_int
  -- identify the two sums and the derivative inside the integral
  have hpsi : (∑ k ∈ Finset.Icc 0 ⌊N⌋₊, (vonMangoldt k : ℝ)) = Chebyshev.psi N :=
    (Chebyshev.psi_eq_sum_Icc N).symm
  have hderiv_on : ∀ t ∈ Set.Ioc 1 N, deriv (fun t : ℝ => t ^ (-σ)) t = -σ * t ^ (-σ - 1) :=
    fun t ht => hderiv_eq t ⟨le_of_lt ht.1, ht.2⟩
  have hint_eq : ∫ t in Set.Ioc 1 N, deriv (fun t : ℝ => t ^ (-σ)) t *
        (∑ k ∈ Finset.Icc 0 ⌊t⌋₊, (vonMangoldt k : ℝ)) =
      ∫ t in Set.Ioc 1 N, (-σ * t ^ (-σ - 1)) * Chebyshev.psi t := by
    refine setIntegral_congr_fun measurableSet_Ioc (fun t ht => ?_)
    rw [hderiv_on t ht, Chebyshev.psi_eq_sum_Icc]
  rw [hpsi, hint_eq] at hmain
  -- the left sum starts at 1
  have hfl : 1 ≤ ⌊N⌋₊ := Nat.le_floor (by exact_mod_cast hN)
  have hsplit : ∑ k ∈ Finset.Icc 0 ⌊N⌋₊, (k : ℝ) ^ (-σ) * (vonMangoldt k : ℝ) =
      ∑ k ∈ Finset.Icc 1 ⌊N⌋₊, (k : ℝ) ^ (-σ) * (vonMangoldt k : ℝ) := by
    have hins : Finset.Icc 0 ⌊N⌋₊ = insert 0 (Finset.Icc 1 ⌊N⌋₊) := by
      ext k
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    rw [hins, Finset.sum_insert (by simp)]
    simp
  rw [hsplit] at hmain
  -- pull the constant out of the integral
  have hconst : ∫ t in Set.Ioc 1 N, (-σ * t ^ (-σ - 1)) * Chebyshev.psi t =
      -σ * ∫ t in Set.Ioc 1 N, Chebyshev.psi t * t ^ (-σ - 1) := by
    rw [← MeasureTheory.integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioc (fun t ht => ?_)
    ring
  rw [hconst] at hmain
  linarith [hmain]

/-- The tail integrability `∫_2^∞ |psi t - t| / t^2 < ∞`, from `MediumPNT`, the prime
number theorem with a power saving error: `psi t - t = O (t exp (-c (log t)^(1/10)))`. -/
private theorem integrable_psi_error_Ioi_two :
    IntegrableOn (fun t : ℝ => (Chebyshev.psi t - t) / t ^ 2) (Set.Ioi 2) := by
  -- Prime number theorem with a power saving error, `MediumPNT` (the port of
  -- PrimeNumberTheoremAnd): `psi x - x = O (x * exp (-c * (log x)^(1/10)))`.
  obtain ⟨c, hc, hO⟩ := MediumPNT
  have hO' : (fun x : ℝ => Chebyshev.psi x - x) =O[Filter.atTop]
      (fun x : ℝ => x * Real.exp (-c * Real.log x ^ ((1 : ℝ) / 10))) := by
    rw [Asymptotics.isBigO_iff] at hO ⊢
    obtain ⟨C, hC⟩ := hO
    refine ⟨C, ?_⟩
    filter_upwards [hC] with x hx
    simpa only [Pi.sub_apply, id_eq] using hx
  obtain ⟨C, hC⟩ := Asymptotics.IsBigO.bound hO'
  obtain ⟨x₀, hx₀⟩ := Filter.eventually_atTop.1 hC
  have hT1 : (1 : ℝ) ≤ max 2 (max x₀ 1) := by
    have h2 := le_max_right (2 : ℝ) (max x₀ 1)
    have h3 := le_max_right x₀ (1 : ℝ)
    linarith
  have hx₀T : x₀ ≤ max 2 (max x₀ 1) := by
    have h2 := le_max_right (2 : ℝ) (max x₀ 1)
    have h3 := le_max_left x₀ (1 : ℝ)
    linarith
  have hT0 : (0 : ℝ) < max 2 (max x₀ 1) := by linarith
  -- the model function is integrable on the tail
  have hmaj : IntegrableOn (fun t : ℝ => Real.exp (-c * (Real.log t) ^ ((1 : ℝ) / 10)) / t)
      (Set.Ioi (max 2 (max x₀ 1))) :=
    integrableOn_exp_neg_log_rpow_div c ((1 : ℝ) / 10) hc (by norm_num) hT0
  -- pointwise comparison with it on the tail
  have hpt : ∀ t ∈ Set.Ioi (max 2 (max x₀ 1)),
      ‖(Chebyshev.psi t - t) / t ^ 2‖ ≤
        C * (Real.exp (-c * (Real.log t) ^ ((1 : ℝ) / 10)) / t) := by
    intro t ht
    have htT : max 2 (max x₀ 1) ≤ t := le_of_lt ht
    have ht0 : (0 : ℝ) < t := by linarith
    have h1 : ‖Chebyshev.psi t - t‖ ≤
        C * (t * Real.exp (-c * (Real.log t) ^ ((1 : ℝ) / 10))) := by
      have h := hx₀ t (by linarith)
      have e2 : ‖t * Real.exp (-c * Real.log t ^ ((1 : ℝ) / 10))‖ =
          t * Real.exp (-c * (Real.log t) ^ ((1 : ℝ) / 10)) :=
        Real.norm_of_nonneg (by positivity)
      rw [e2] at h
      exact h
    calc ‖(Chebyshev.psi t - t) / t ^ 2‖ = ‖Chebyshev.psi t - t‖ / t ^ 2 := by
          rw [Real.norm_eq_abs, abs_div, abs_of_pos (by positivity : (0 : ℝ) < t ^ 2),
            Real.norm_eq_abs]
      _ ≤ C * (t * Real.exp (-c * (Real.log t) ^ ((1 : ℝ) / 10))) / t ^ 2 :=
          div_le_div_of_nonneg_right h1 (by positivity)
      _ = C * (Real.exp (-c * (Real.log t) ^ ((1 : ℝ) / 10)) / t) := by
          field_simp
  have hInt : IntegrableOn (fun t : ℝ => (Chebyshev.psi t - t) / t ^ 2)
      (Set.Ioi (max 2 (max x₀ 1))) := by
    have hC' : Integrable
        (fun t : ℝ => C * (Real.exp (-c * (Real.log t) ^ ((1 : ℝ) / 10)) / t))
        (volume.restrict (Set.Ioi (max 2 (max x₀ 1)))) := by
      simpa only [smul_eq_mul] using hmaj.const_mul C
    refine Integrable.mono' hC' ?_ ?_
    · have hpsi : Measurable Chebyshev.psi := Chebyshev.psi_mono.measurable
      have hmeas : Measurable (fun t : ℝ => (Chebyshev.psi t - t) / t ^ 2) := by fun_prop
      exact hmeas.aestronglyMeasurable.mono_measure Measure.restrict_le_self
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      exact hpt t ht
  have hIoc : IntegrableOn (fun t : ℝ => (Chebyshev.psi t - t) / t ^ 2)
      (Set.Ioc 1 (max 2 (max x₀ 1))) := integrable_psi_error_Ioc _ hT1
  have hIoc2 : IntegrableOn (fun t : ℝ => (Chebyshev.psi t - t) / t ^ 2)
      (Set.Ioc 2 (max 2 (max x₀ 1))) :=
    hIoc.mono_set (Set.Ioc_subset_Ioc_left (by norm_num : (1 : ℝ) ≤ 2))
  rw [← Set.Ioc_union_Ioi_eq_Ioi (le_max_left (2 : ℝ) (max x₀ 1))]
  exact hIoc2.union hInt

/-- `‖(psi t - t) / t ^ 2‖` is integrable on `(1, ∞)`: the compact piece `(1, 2]` is continuous
and the tail is `integrable_psi_error_Ioi_two`. -/
private theorem integrable_psi_error_norm_Ioi_one :
    Integrable (fun t : ℝ => ‖(Chebyshev.psi t - t) / t ^ 2‖)
      (volume.restrict (Set.Ioi 1)) := by
  have h1 : IntegrableOn (fun t : ℝ => (Chebyshev.psi t - t) / t ^ 2) (Set.Ioc 1 2) :=
    integrable_psi_error_Ioc_one_two
  have h2 : IntegrableOn (fun t : ℝ => (Chebyshev.psi t - t) / t ^ 2) (Set.Ioi 2) :=
    integrable_psi_error_Ioi_two
  have hall : IntegrableOn (fun t : ℝ => (Chebyshev.psi t - t) / t ^ 2) (Set.Ioi 1) := by
    rw [← Set.Ioc_union_Ioi_eq_Ioi (by norm_num : (1 : ℝ) ≤ 2)]
    exact h1.union h2
  exact hall.norm

/-- `log x * x ^ r → 0` at infinity for `r < 0`. -/
private theorem tendsto_log_mul_rpow_neg_atTop {r : ℝ} (hr : r < 0) :
    Filter.Tendsto (fun x : ℝ => Real.log x * x ^ r) Filter.atTop (nhds 0) := by
  set ε := -r / 2 with hεdef
  have hε : 0 < ε := by rw [hεdef]; linarith
  have hε' : r + ε < 0 := by rw [hεdef]; linarith
  have hlog : (fun x : ℝ => Real.log x) =o[Filter.atTop] (fun x : ℝ => x ^ ε) :=
    isLittleO_log_rpow_atTop hε
  have hmul : (fun x : ℝ => Real.log x * x ^ r) =o[Filter.atTop]
      (fun x : ℝ => x ^ ε * x ^ r) :=
    hlog.mul_isBigO (Asymptotics.isBigO_refl _ _)
  have heq : (fun x : ℝ => x ^ ε * x ^ r) =ᶠ[Filter.atTop] (fun x : ℝ => x ^ (ε + r)) := by
    filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with x hx
    exact (Real.rpow_add hx ε r).symm
  have hz : Filter.Tendsto (fun x : ℝ => x ^ (ε + r)) Filter.atTop (nhds 0) := by
    have h := tendsto_rpow_neg_atTop (y := -(ε + r)) (by linarith : (0 : ℝ) < -(ε + r))
    have h2 : (fun x : ℝ => x ^ (- -(ε + r))) = (fun x : ℝ => x ^ (ε + r)) := by
      funext x; rw [show - -(ε + r) = ε + r by ring]
    rwa [h2] at h
  have hz' : Filter.Tendsto (fun x : ℝ => x ^ ε * x ^ r) Filter.atTop (nhds 0) := hz.congr' heq.symm
  rw [Asymptotics.isLittleO_iff] at hmul
  have hznorm : Filter.Tendsto (fun x : ℝ => ‖x ^ ε * x ^ r‖) Filter.atTop (nhds 0) := by
    simpa using hz'.norm
  refine squeeze_zero_norm' (a := fun x : ℝ => ‖x ^ ε * x ^ r‖) ?_ hznorm
  filter_upwards [hmul (c := (1 / 2 : ℝ)) (by norm_num)] with x hx
  calc ‖Real.log x * x ^ r‖ ≤ (1 / 2) * ‖x ^ ε * x ^ r‖ := hx
    _ ≤ ‖x ^ ε * x ^ r‖ := by linarith [norm_nonneg (x ^ ε * x ^ r)]

/-- The Mellin (Abel summation) identity for the Mangoldt function at a real exponent `σ > 1`:
`sum' Λ n * n ^ (-σ) = σ * ∫_1^∞ ψ t * t ^ (-σ - 1)`. -/
private theorem mangoldt_tsum_eq_mul_integral {σ : ℝ} (hσ : 1 < σ) :
    (∑' n : ℕ, (vonMangoldt n : ℝ) * (n : ℝ) ^ (-σ)) =
      σ * ∫ t in Set.Ioi 1, Chebyshev.psi t * t ^ (-σ - 1) := by
  have hψint : IntegrableOn (fun t : ℝ => Chebyshev.psi t * t ^ (-σ - 1)) (Set.Ioi 1) :=
    integrableOn_psi_mul_rpow_neg hσ
  have hlogterm : Filter.Tendsto (fun N : ℝ => Real.log N * N ^ ((1 : ℝ) / 2 - σ)) Filter.atTop (nhds 0) :=
    tendsto_log_mul_rpow_neg_atTop (by linarith)
  -- the boundary term vanishes
  have hupper : Filter.Tendsto (fun N : ℝ => Real.log 4 * N ^ (-(σ - 1)) +
      2 * (Real.log N * N ^ ((1 : ℝ) / 2 - σ))) Filter.atTop (nhds 0) := by
    have h1 : Filter.Tendsto (fun N : ℝ => Real.log 4 * N ^ (-(σ - 1))) Filter.atTop (nhds 0) := by
      have := (tendsto_rpow_neg_atTop (y := σ - 1) (by linarith)).const_mul (Real.log 4)
      simpa using this
    have h2 : Filter.Tendsto (fun N : ℝ => 2 * (Real.log N * N ^ ((1 : ℝ) / 2 - σ))) Filter.atTop (nhds 0) := by
      have := hlogterm.const_mul 2
      simpa using this
    simpa using h1.add h2
  have hbound : ∀ᶠ N : ℝ in Filter.atTop, ‖N ^ (-σ) * Chebyshev.psi N‖ ≤
      Real.log 4 * N ^ (-(σ - 1)) + 2 * (Real.log N * N ^ ((1 : ℝ) / 2 - σ)) := by
    filter_upwards [Filter.eventually_ge_atTop (1 : ℝ)] with N hN
    have hN0 : (0 : ℝ) < N := by linarith
    have hk : (0 : ℝ) ≤ N ^ (-σ) := Real.rpow_nonneg hN0.le _
    rw [Real.norm_of_nonneg (mul_nonneg hk (Chebyshev.psi_nonneg N))]
    have hpsi := Chebyshev.psi_le hN
    have hmono : N ^ (-σ) * Chebyshev.psi N ≤
        N ^ (-σ) * (Real.log 4 * N + 2 * Real.sqrt N * Real.log N) :=
      mul_le_mul_of_nonneg_left hpsi hk
    have hsq : Real.sqrt N * N ^ (-σ) = N ^ ((1 : ℝ) / 2 - σ) := by
      have h : N ^ ((1 : ℝ) / 2) * N ^ (-σ) = N ^ ((1 : ℝ) / 2 - σ) := by
        rw [← Real.rpow_add hN0, sub_eq_add_neg]
      simpa [Real.sqrt_eq_rpow] using h
    have hstep : N * N ^ (-σ) = N ^ (-(σ - 1)) := by
      have h : N ^ (1 : ℝ) * N ^ (-σ) = N ^ (-(σ - 1)) := by
        rw [← Real.rpow_add hN0, show -(σ - 1) = 1 + -σ by ring]
      simpa using h
    have hexp : N ^ (-σ) * (Real.log 4 * N + 2 * Real.sqrt N * Real.log N)
        = Real.log 4 * N ^ (-(σ - 1)) + 2 * (Real.log N * N ^ ((1 : ℝ) / 2 - σ)) := by
      calc N ^ (-σ) * (Real.log 4 * N + 2 * Real.sqrt N * Real.log N)
          = Real.log 4 * (N * N ^ (-σ)) +
              2 * (Real.log N * (Real.sqrt N * N ^ (-σ))) := by ring
        _ = _ := by rw [hstep, hsq]
    rw [hexp] at hmono
    exact hmono
  have hlim1 : Filter.Tendsto (fun N : ℝ => N ^ (-σ) * Chebyshev.psi N) Filter.atTop (nhds 0) :=
    squeeze_zero_norm' hbound hupper
  -- the integrals converge to the improper integral
  have hlim2 : Filter.Tendsto (fun N : ℝ => ∫ t in Set.Ioc 1 N, Chebyshev.psi t * t ^ (-σ - 1)) Filter.atTop
      (nhds (∫ t in Set.Ioi 1, Chebyshev.psi t * t ^ (-σ - 1))) := by
    have h := intervalIntegral_tendsto_integral_Ioi (μ := volume) (a := (1 : ℝ)) hψint Filter.tendsto_id
    refine h.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop (1 : ℝ)] with N hN
    exact intervalIntegral.integral_of_le hN
  -- assembly along real `N`
  have hTend : Filter.Tendsto (fun N : ℝ => ∑ k ∈ Finset.Icc 1 ⌊N⌋₊, (k : ℝ) ^ (-σ) * (vonMangoldt k : ℝ))
      Filter.atTop (nhds (σ * ∫ t in Set.Ioi 1, Chebyshev.psi t * t ^ (-σ - 1))) := by
    have hsum : Filter.Tendsto (fun N : ℝ => N ^ (-σ) * Chebyshev.psi N +
        σ * ∫ t in Set.Ioc 1 N, Chebyshev.psi t * t ^ (-σ - 1)) Filter.atTop
        (nhds (σ * ∫ t in Set.Ioi 1, Chebyshev.psi t * t ^ (-σ - 1))) := by
      have h := hlim1.add (hlim2.const_mul σ)
      simpa using h
    refine hsum.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop (1 : ℝ)] with N hN
    exact (mangoldt_abel_weighted σ N hN).symm
  -- along the integers, and back to the `range` partial sums
  have hbridge : ∀ n : ℕ,
      (∑ k ∈ Finset.Icc 1 ⌊(n : ℝ)⌋₊, (k : ℝ) ^ (-σ) * (vonMangoldt k : ℝ)) =
        ∑ i ∈ Finset.range (n + 1), (vonMangoldt i : ℝ) * (i : ℝ) ^ (-σ) := by
    intro n
    rw [Nat.floor_natCast, Nat.range_succ_eq_Icc_zero]
    rcases Nat.eq_zero_or_pos n with h0 | h0
    · subst h0
      simp [Real.zero_rpow (by linarith : -σ ≠ 0)]
    · have hins : Finset.Icc 0 n = insert 0 (Finset.Icc 1 n) := by
        ext k
        simp only [Finset.mem_Icc, Finset.mem_insert]
        omega
      rw [hins, Finset.sum_insert (by simp)]
      simp only [Nat.cast_zero, Real.zero_rpow (by linarith : -σ ≠ 0), mul_zero, zero_add]
      exact Finset.sum_congr rfl (fun k _ => mul_comm _ _)
  have hnat : Filter.Tendsto
      (fun n : ℕ => ∑ k ∈ Finset.Icc 1 ⌊(n : ℝ)⌋₊, (k : ℝ) ^ (-σ) * (vonMangoldt k : ℝ))
      Filter.atTop (nhds (σ * ∫ t in Set.Ioi 1, Chebyshev.psi t * t ^ (-σ - 1))) :=
    hTend.comp tendsto_natCast_atTop_atTop
  have hshift : Filter.Tendsto
      (fun n : ℕ => ∑ i ∈ Finset.range (n + 1), (vonMangoldt i : ℝ) * (i : ℝ) ^ (-σ))
      Filter.atTop (nhds (σ * ∫ t in Set.Ioi 1, Chebyshev.psi t * t ^ (-σ - 1))) :=
    hnat.congr' (Filter.Eventually.of_forall hbridge)
  have hfin : Filter.Tendsto (fun n : ℕ => ∑ i ∈ Finset.range n, (vonMangoldt i : ℝ) * (i : ℝ) ^ (-σ))
      Filter.atTop (nhds (σ * ∫ t in Set.Ioi 1, Chebyshev.psi t * t ^ (-σ - 1))) :=
    (Filter.tendsto_add_atTop_iff_nat
      (f := fun n : ℕ => ∑ i ∈ Finset.range n, (vonMangoldt i : ℝ) * (i : ℝ) ^ (-σ)) 1).mp hshift
  have hnonneg : ∀ n : ℕ, 0 ≤ (vonMangoldt n : ℝ) * (n : ℝ) ^ (-σ) := fun n =>
    mul_nonneg vonMangoldt_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) _)
  exact ((hasSum_iff_tendsto_nat_of_nonneg hnonneg _).mpr hfin).tsum_eq

/-- `(psi t - t) / t ^ (sigma + 1)` is integrable on `(1, infinity)` for `sigma > 1`, dominated
by the `sigma = 1` integrand. -/
private theorem integrableOn_psi_error_rpow {σ : ℝ} (hσ : 1 < σ) :
    IntegrableOn (fun t : ℝ => (Chebyshev.psi t - t) / t ^ (σ + 1)) (Set.Ioi 1) := by
  have hmaj : Integrable (fun t : ℝ => ‖(Chebyshev.psi t - t) / t ^ 2‖)
      (volume.restrict (Set.Ioi 1)) := integrable_psi_error_norm_Ioi_one
  have hψ : Measurable Chebyshev.psi := Chebyshev.psi_mono.measurable
  refine Integrable.mono' hmaj ?_ ?_
  · have h1 : AEStronglyMeasurable (fun t : ℝ => Chebyshev.psi t - t)
        (volume.restrict (Set.Ioi 1)) :=
      (hψ.sub measurable_id).aestronglyMeasurable.mono_measure Measure.restrict_le_self
    have h2 : AEStronglyMeasurable (fun t : ℝ => t ^ (σ + 1))
        (volume.restrict (Set.Ioi 1)) := by
      have hc : ContinuousOn (fun t : ℝ => t ^ (σ + 1)) (Set.Ioi 1) := by
        refine continuousOn_id.rpow_const ?_
        intro t ht
        exact Or.inl (ne_of_gt (lt_trans zero_lt_one ht))
      exact hc.aestronglyMeasurable measurableSet_Ioi
    have h2b : AEStronglyMeasurable (fun t : ℝ => t ^ (-(σ + 1)))
        (volume.restrict (Set.Ioi 1)) := by
      have hc : ContinuousOn (fun t : ℝ => t ^ (-(σ + 1))) (Set.Ioi 1) := by
        refine continuousOn_id.rpow_const ?_
        intro t ht
        exact Or.inl (ne_of_gt (lt_trans zero_lt_one ht))
      exact hc.aestronglyMeasurable measurableSet_Ioi
    have hmul := h1.mul h2b
    refine hmul.congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    show (Chebyshev.psi t - t) * t ^ (-(σ + 1)) = (Chebyshev.psi t - t) / t ^ (σ + 1)
    rw [Real.rpow_neg (le_of_lt (lt_trans zero_lt_one ht)), div_eq_mul_inv]
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht1 : (1 : ℝ) ≤ t := le_of_lt ht
    have ht0 : (0 : ℝ) < t := by linarith
    rw [Real.norm_eq_abs, abs_div, abs_of_pos (Real.rpow_pos_of_pos ht0 _), Real.norm_eq_abs,
      abs_div, abs_of_pos (by positivity : (0 : ℝ) < t ^ 2)]
    have hle : t ^ 2 ≤ t ^ (σ + 1) := by
      calc t ^ 2 = t ^ (2 : ℝ) := (Real.rpow_natCast t 2).symm
        _ ≤ t ^ (σ + 1) := Real.rpow_le_rpow_of_exponent_le ht1 (by linarith)
    exact div_le_div_of_nonneg_left (abs_nonneg _) (by positivity) hle

/-- Splitting `∫ psi t * t ^ (-σ-1)` into the main term `1/(σ-1)` and the error integral. -/
private theorem psi_integral_split {σ : ℝ} (hσ : 1 < σ) :
    ∫ t in Set.Ioi 1, Chebyshev.psi t * t ^ (-σ - 1) =
      1 / (σ - 1) + ∫ t in Set.Ioi 1, (Chebyshev.psi t - t) / t ^ (σ + 1) := by
  have hA : Integrable (fun t : ℝ => t ^ (-σ)) (volume.restrict (Set.Ioi 1)) :=
    integrableOn_Ioi_rpow_of_lt (by linarith : -σ < -1) one_pos
  have hB : Integrable (fun t : ℝ => (Chebyshev.psi t - t) / t ^ (σ + 1))
      (volume.restrict (Set.Ioi 1)) := integrableOn_psi_error_rpow hσ
  have hsum : Integrable (fun t : ℝ => (Chebyshev.psi t - t) / t ^ (σ + 1) + t ^ (-σ))
      (volume.restrict (Set.Ioi 1)) := hB.add hA
  have hpt : ∀ t ∈ Set.Ioi 1, Chebyshev.psi t * t ^ (-σ - 1) =
      ((Chebyshev.psi t - t) / t ^ (σ + 1) + t ^ (-σ)) := by
    intro t ht
    have ht0 : (0 : ℝ) < t := lt_trans zero_lt_one ht
    have h3 : t ^ (-σ) = t * (t ^ (σ + 1))⁻¹ := by
      rw [show (-σ : ℝ) = 1 - (σ + 1) by ring, Real.rpow_sub ht0, Real.rpow_one,
        div_eq_mul_inv]
    have h4 : t ^ (-σ - 1) = (t ^ (σ + 1))⁻¹ := by
      rw [show (-σ - 1 : ℝ) = -(σ + 1) by ring, Real.rpow_neg ht0.le]
    rw [h3, h4, div_eq_mul_inv]
    ring
  have hcongr : ∫ t in Set.Ioi 1, Chebyshev.psi t * t ^ (-σ - 1) =
      ∫ t in Set.Ioi 1, ((Chebyshev.psi t - t) / t ^ (σ + 1) + t ^ (-σ)) :=
    setIntegral_congr_fun measurableSet_Ioi hpt
  rw [hcongr, integral_add hB hA]
  have hrpow : ∫ t in Set.Ioi 1, t ^ (-σ) = 1 / (σ - 1) := by
    rw [integral_Ioi_rpow_of_lt (by linarith : -σ < -1) one_pos]
    rw [show -σ + 1 = -(σ - 1) by ring, Real.one_rpow, one_div]
    field_simp
  rw [hrpow]
  exact add_comm _ _

/-- The error integral `∫_Ioi 1 (psi t - t)/t^(σ+1)` converges to its `σ = 1` value as `σ → 1+`. -/
private theorem psi_error_integral_tendsto :
    Filter.Tendsto (fun σ : ℝ => ∫ t in Set.Ioi 1, (Chebyshev.psi t - t) / t ^ (σ + 1))
      (nhdsWithin 1 (Set.Ioi 1))
      (nhds (∫ t in Set.Ioi 1, (Chebyshev.psi t - t) / t ^ 2)) := by
  have hψ : Measurable Chebyshev.psi := Chebyshev.psi_mono.measurable
  have hmaj : Integrable (fun t : ℝ => ‖(Chebyshev.psi t - t) / t ^ 2‖)
      (volume.restrict (Set.Ioi 1)) := integrable_psi_error_norm_Ioi_one
  refine MeasureTheory.tendsto_integral_filter_of_dominated_convergence
    (μ := volume.restrict (Set.Ioi 1))
    (F := fun σ : ℝ => fun t : ℝ => (Chebyshev.psi t - t) / t ^ (σ + 1))
    (f := fun t : ℝ => (Chebyshev.psi t - t) / t ^ 2)
    (l := nhdsWithin 1 (Set.Ioi 1)) (fun t : ℝ => ‖(Chebyshev.psi t - t) / t ^ 2‖) ?_ ?_ hmaj ?_
  · filter_upwards with σ
    have h1 : AEStronglyMeasurable (fun t : ℝ => Chebyshev.psi t - t)
        (volume.restrict (Set.Ioi 1)) :=
      (hψ.sub measurable_id).aestronglyMeasurable.mono_measure Measure.restrict_le_self
    have h2 : AEStronglyMeasurable (fun t : ℝ => t ^ (σ + 1))
        (volume.restrict (Set.Ioi 1)) := by
      have hc : ContinuousOn (fun t : ℝ => t ^ (σ + 1)) (Set.Ioi 1) := by
        refine continuousOn_id.rpow_const ?_
        intro t ht
        exact Or.inl (ne_of_gt (lt_trans zero_lt_one ht))
      exact hc.aestronglyMeasurable measurableSet_Ioi
    have h2b : AEStronglyMeasurable (fun t : ℝ => t ^ (-(σ + 1)))
        (volume.restrict (Set.Ioi 1)) := by
      have hc : ContinuousOn (fun t : ℝ => t ^ (-(σ + 1))) (Set.Ioi 1) := by
        refine continuousOn_id.rpow_const ?_
        intro t ht
        exact Or.inl (ne_of_gt (lt_trans zero_lt_one ht))
      exact hc.aestronglyMeasurable measurableSet_Ioi
    have hmul := h1.mul h2b
    refine hmul.congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    show (Chebyshev.psi t - t) * t ^ (-(σ + 1)) = (Chebyshev.psi t - t) / t ^ (σ + 1)
    rw [Real.rpow_neg (le_of_lt (lt_trans zero_lt_one ht)), div_eq_mul_inv]
  · filter_upwards [self_mem_nhdsWithin] with σ hσ
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht1 : (1 : ℝ) ≤ t := le_of_lt ht
    have ht0 : (0 : ℝ) < t := by linarith
    rw [Real.norm_eq_abs, abs_div, abs_of_pos (Real.rpow_pos_of_pos ht0 _), Real.norm_eq_abs,
      abs_div, abs_of_pos (by positivity : (0 : ℝ) < t ^ 2)]
    have hle : t ^ 2 ≤ t ^ (σ + 1) := by
      calc t ^ 2 = t ^ (2 : ℝ) := (Real.rpow_natCast t 2).symm
        _ ≤ t ^ (σ + 1) :=
          Real.rpow_le_rpow_of_exponent_le ht1 (by linarith [Set.mem_Ioi.mp hσ])
    exact div_le_div_of_nonneg_left (abs_nonneg _) (by positivity) hle
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht0 : (0 : ℝ) < t := lt_trans zero_lt_one ht
    have hcont : ContinuousAt (fun u : ℝ => t ^ u) (-2) := by
      have hfun : (fun u : ℝ => t ^ u) = fun u : ℝ => Real.exp (u * Real.log t) := by
        funext u
        rw [Real.rpow_def_of_pos ht0]
        ring_nf
      rw [hfun]
      fun_prop
    have harg : Filter.Tendsto (fun σ : ℝ => -(σ + 1)) (nhdsWithin 1 (Set.Ioi 1)) (nhds (-2)) := by
      have hc : Continuous fun σ : ℝ => -(σ + 1) := by fun_prop
      have h := (hc.tendsto (1 : ℝ)).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 1))
      have h3 : (-(1 + 1) : ℝ) = -2 := by norm_num
      rwa [h3] at h
    have hpow : Filter.Tendsto (fun σ : ℝ => t ^ (-(σ + 1))) (nhdsWithin 1 (Set.Ioi 1))
        (nhds (t ^ (-2 : ℝ))) := hcont.tendsto.comp harg
    have hlim := (hpow.const_mul (Chebyshev.psi t - t))
    have heq : (fun σ : ℝ => (Chebyshev.psi t - t) / t ^ (σ + 1))
        = fun σ : ℝ => (Chebyshev.psi t - t) * t ^ (-(σ + 1)) := by
      funext σ
      rw [div_eq_mul_inv, Real.rpow_neg ht0.le]
    have hrpow2 : t ^ 2 = t ^ (2 : ℝ) := (Real.rpow_natCast t 2).symm
    have heq2 : (Chebyshev.psi t - t) / t ^ 2 = (Chebyshev.psi t - t) * t ^ (-2 : ℝ) := by
      rw [div_eq_mul_inv, hrpow2, show (-2 : ℝ) = -(2 : ℝ) by norm_num, Real.rpow_neg ht0.le]
    rw [heq, heq2]
    exact hlim

/-- The real Mangoldt sum at `σ` is `-ζ'/ζ` at the complex point `σ`, in `ℂ`. -/
private theorem ofReal_mangoldt_tsum {σ : ℝ} (hσ : 1 < σ) :
    ((∑' n : ℕ, (vonMangoldt n : ℝ) * (n : ℝ) ^ (-σ) : ℝ) : ℂ) =
      ∑' n : ℕ, (vonMangoldt n : ℂ) / (n : ℂ) ^ (σ : ℂ) := by
  rw [Complex.ofReal_tsum]
  refine tsum_congr (fun n => ?_)
  rcases Nat.eq_zero_or_pos n with h0 | h0
  · subst h0; simp
  · have hn : (0 : ℝ) < (n : ℝ) := by exact_mod_cast h0
    have h1 : (n : ℝ) ^ (-σ) = ((n : ℝ) ^ σ)⁻¹ := Real.rpow_neg hn.le σ
    rw [h1, div_eq_mul_inv, Complex.ofReal_mul, Complex.ofReal_inv, Complex.ofReal_rpow hn,
      Complex.ofReal_natCast]

/-- `-ζ'/ζ` at a real `σ > 1` is the real Mangoldt sum, by `MediumPNT.LogDerivativeDirichlet`. -/
private theorem mangoldt_deriv_zeta {σ : ℝ} (hσ : 1 < σ) :
    ((∑' n : ℕ, (vonMangoldt n : ℝ) * (n : ℝ) ^ (-σ) : ℝ) : ℂ) =
      - deriv riemannZeta (σ : ℂ) / riemannZeta (σ : ℂ) := by
  rw [ofReal_mangoldt_tsum hσ]
  exact (LogDerivativeDirichlet (σ : ℂ) (by simpa using hσ)).symm

/-- The Mertens constant limit for the weighted Mangoldt sum, from the Mathlib expansion of
`-ζ'/ζ` at `s = 1`: `sum Λ n * n ^ (-σ) - 1/(σ-1) → -γ` as `σ → 1+`. -/
private theorem mangoldt_sum_minus_inv_tendsto :
    Filter.Tendsto
      (fun σ : ℝ => (↑(∑' n : ℕ, (vonMangoldt n : ℝ) * (n : ℝ) ^ (-σ)) : ℂ) -
        ↑((σ - 1)⁻¹ : ℝ))
      (nhdsWithin 1 (Set.Ioi 1)) (nhds (-((Real.eulerMascheroniConstant : ℝ) : ℂ))) := by
  have hζ := log_deriv_riemannZeta_add_inv_sub_sub_isLittleO
  rw [Asymptotics.isLittleO_one_iff] at hζ
  -- restrict the complex statement to the real points `σ > 1`
  have hφ : Filter.Tendsto (fun σ : ℝ => (σ : ℂ)) (nhdsWithin 1 (Set.Ioi 1))
      (nhdsWithin 1 {1}ᶜ) := by
    rw [tendsto_nhdsWithin_iff]
    constructor
    · have h1 : Filter.Tendsto (fun σ : ℝ => ((σ : ℝ) : ℂ)) (nhdsWithin 1 (Set.Ioi 1))
          (nhds ((1 : ℝ) : ℂ)) :=
        (Complex.continuous_ofReal.tendsto 1).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 1))
      simpa using h1
    · filter_upwards [self_mem_nhdsWithin] with σ hσ
      simp only [Set.mem_compl_iff, Set.mem_singleton_iff]
      have hσ1 : (1 : ℝ) < σ := hσ
      exact_mod_cast ne_of_gt hσ1
  have hcomp := hζ.comp hφ
  have hstep : Filter.Tendsto
      (fun σ : ℝ => -(deriv riemannZeta (σ : ℂ) / riemannZeta (σ : ℂ) +
        ((σ : ℂ) - 1)⁻¹ - ((Real.eulerMascheroniConstant : ℝ) : ℂ)) -
          ((Real.eulerMascheroniConstant : ℝ) : ℂ))
      (nhdsWithin 1 (Set.Ioi 1)) (nhds (-((Real.eulerMascheroniConstant : ℝ) : ℂ))) := by
    have hneg := hcomp.neg
    have := hneg.sub_const ((Real.eulerMascheroniConstant : ℝ) : ℂ)
    simpa using this
  refine hstep.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with σ hσ
  have hσ1 : (1 : ℝ) < σ := hσ
  have hdz := mangoldt_deriv_zeta hσ1
  have hcast : ((σ : ℂ) - 1) = ((σ - 1 : ℝ) : ℂ) := by push_cast; ring
  rw [hcast, Complex.ofReal_inv, hdz]
  ring

/-- LEAF: Ramare 2013 pages 118 to 120 and Montgomery-Vaughan Theorem 5.7, the
total integral of the error term of the weighted Mangoldt sum, the integral over
`Ioi 1` of `(psi t - t) / t^2` is `-(1 + gamma)`. This is the Mertens constant
identity and it is equivalent to the prime number theorem, so it is not
available from the imports of the existing file. Class HARD.
CONDITIONAL ON the Laurent expansion of zeta at one with its constant term,
which Mathlib does not have. -/
private theorem psi_minus_id_total_integral :
    (∫ t in Set.Ioi (1 : ℝ), (Chebyshev.psi t - t) / t ^ 2) =
      -(Real.eulerMascheroniConstant + 1) := by
  set L := ∫ t in Set.Ioi (1 : ℝ), (Chebyshev.psi t - t) / t ^ 2 with hL
  -- the `σ`-family of error integrals tends to `L`, in `ℂ`
  have hJc : Filter.Tendsto
      (fun σ : ℝ => (↑(∫ t in Set.Ioi 1, (Chebyshev.psi t - t) / t ^ (σ + 1)) : ℂ))
      (nhdsWithin 1 (Set.Ioi 1)) (nhds (↑L : ℂ)) :=
    (Complex.continuous_ofReal.tendsto L).comp psi_error_integral_tendsto
  have hsig : Filter.Tendsto (fun σ : ℝ => ((σ : ℝ) : ℂ)) (nhdsWithin 1 (Set.Ioi 1))
      (nhds ((1 : ℝ) : ℂ)) :=
    (Complex.continuous_ofReal.tendsto 1).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 1))
  have hprod := hsig.mul hJc
  -- the Mertens limit, in `ℂ`
  have hother : Filter.Tendsto
      (fun σ : ℝ => (↑(∑' n : ℕ, (vonMangoldt n : ℝ) * (n : ℝ) ^ (-σ)) : ℂ) -
        ↑((σ - 1)⁻¹ : ℝ) - 1)
      (nhdsWithin 1 (Set.Ioi 1)) (nhds (-((Real.eulerMascheroniConstant : ℝ) : ℂ) - 1)) := by
    have := mangoldt_sum_minus_inv_tendsto.sub_const (1 : ℂ)
    simpa using this
  -- the two functions agree for `σ > 1`
  have heq : ∀ᶠ σ : ℝ in nhdsWithin 1 (Set.Ioi 1),
      ((σ : ℝ) : ℂ) * (↑(∫ t in Set.Ioi 1, (Chebyshev.psi t - t) / t ^ (σ + 1)) : ℂ) =
        (↑(∑' n : ℕ, (vonMangoldt n : ℝ) * (n : ℝ) ^ (-σ)) : ℂ) -
          ↑((σ - 1)⁻¹ : ℝ) - 1 := by
    filter_upwards [self_mem_nhdsWithin] with σ hσ
    have hσ1 : (1 : ℝ) < σ := hσ
    have h1 := mangoldt_tsum_eq_mul_integral hσ1
    have h2 := psi_integral_split hσ1
    rw [one_div] at h2
    rw [h2, mul_add] at h1
    have h3 : σ * (σ - 1)⁻¹ = 1 + (σ - 1)⁻¹ := by
      have hne : (σ - 1) ≠ 0 := by linarith
      field_simp
      ring
    have key : σ * (∫ t in Set.Ioi 1, (Chebyshev.psi t - t) / t ^ (σ + 1)) =
        (∑' n : ℕ, (vonMangoldt n : ℝ) * (n : ℝ) ^ (-σ)) - (σ - 1)⁻¹ - 1 := by
      linarith [h1, h3]
    have hcast : ((σ * (∫ t in Set.Ioi 1, (Chebyshev.psi t - t) / t ^ (σ + 1)) : ℝ) : ℂ) =
        (((∑' n : ℕ, (vonMangoldt n : ℝ) * (n : ℝ) ^ (-σ)) - (σ - 1)⁻¹ - 1 : ℝ) : ℂ) := by
      rw [key]
    rw [Complex.ofReal_mul, Complex.ofReal_sub, Complex.ofReal_sub, Complex.ofReal_one] at hcast
    exact hcast
  have hprod' : Filter.Tendsto
      (fun σ : ℝ => (↑(∑' n : ℕ, (vonMangoldt n : ℝ) * (n : ℝ) ^ (-σ)) : ℂ) -
        ↑((σ - 1)⁻¹ : ℝ) - 1)
      (nhdsWithin 1 (Set.Ioi 1)) (nhds (((1 : ℝ) : ℂ) * (↑L : ℂ))) :=
    hprod.congr' heq
  have huniq := tendsto_nhds_unique hother hprod'
  have hval : ((1 : ℝ) : ℂ) * (↑L : ℂ) = -((Real.eulerMascheroniConstant : ℝ) : ℂ) - 1 :=
    huniq.symm
  rw [Complex.ofReal_one, one_mul] at hval
  have hLc : ((L : ℝ) : ℂ) = ((-(Real.eulerMascheroniConstant + 1) : ℝ) : ℂ) := by
    rw [hval]
    push_cast
    ring
  exact Complex.ofReal_injective hLc

/-- LEAF: Ramare 2013 pages 118 to 120, integrability on `Ioi 1` of the
integrand of the tail integral of `mangoldt_partial_summation_identity`, used to
split the improper integral at `floor x`. True from the prime number theorem
with a power saving error term, `psi t - t` being `O(t exp(-c (log t)^(3/5) /
(log log t)^(1/5)))` by the Vinogradov-Korobov zero free region, which Mathlib
does not have. Class HARD.
CONDITIONAL ON that explicit error term for psi. -/

private theorem psi_sub_id_tail_integrable :
    IntegrableOn (fun t : ℝ => (Chebyshev.psi t - t) / t ^ 2) (Set.Ioi (1 : ℝ)) := by
  -- the compact piece and the tail, glued at `2`
  have h1 : IntegrableOn (fun t : ℝ => (Chebyshev.psi t - t) / t ^ 2) (Set.Ioc 1 2) :=
    integrable_psi_error_Ioc_one_two
  have h2 : IntegrableOn (fun t : ℝ => (Chebyshev.psi t - t) / t ^ 2) (Set.Ioi 2) :=
    integrable_psi_error_Ioi_two
  rw [← Set.Ioc_union_Ioi_eq_Ioi (by norm_num : (1 : ℝ) ≤ 2)]
  exact h1.union h2

/-- LEAF: JRT 2023 page 3 proof of Lemma 9 and Ramare 2013 page 118, the exact
partial summation identity for the weighted Mangoldt sum, using
1 + gamma + integral over [1, infinity) of (psi t - t)/t^2 = 0. Class HARD.
The improper integral is the Bochner integral over Ioi x; the integrand is
integrable there by the prime number theorem with error term. -/
theorem mangoldt_partial_summation_identity (x : ℝ) (hx : 100000 ≤ x) :
    (∑ n ∈ Finset.Icc 1 ⌊x⌋₊, vonMangoldt n / (n : ℝ)) =
      Real.log x - Real.eulerMascheroniConstant + (Chebyshev.psi x - x) / x -
        ∫ t in Set.Ioi x, (Chebyshev.psi t - t) / t ^ 2 := by
  have hx1 : (1 : ℝ) ≤ x := by linarith
  have hx0 : (0 : ℝ) < x := by linarith
  have hI := psi_sub_id_tail_integrable
  have hIoc : IntegrableOn (fun t : ℝ => (Chebyshev.psi t - t) / t ^ 2) (Set.Ioc 1 x) :=
    hI.mono_set Set.Ioc_subset_Ioi_self
  have hIoi : IntegrableOn (fun t : ℝ => (Chebyshev.psi t - t) / t ^ 2) (Set.Ioi x) :=
    hI.mono_set (Set.Ioi_subset_Ioi hx1)
  have hsplit : ∫ t in Set.Ioi (1 : ℝ), (Chebyshev.psi t - t) / t ^ 2 =
      (∫ t in Set.Ioc 1 x, (Chebyshev.psi t - t) / t ^ 2) +
        ∫ t in Set.Ioi x, (Chebyshev.psi t - t) / t ^ 2 := by
    rw [← Set.Ioc_union_Ioi_eq_Ioi hx1]
    exact setIntegral_union (Set.Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi hIoc hIoi
  have hinv : IntegrableOn (fun t : ℝ => t⁻¹) (Set.Ioc 1 x) := by
    have : ContinuousOn (fun t : ℝ => t⁻¹) (Set.Icc 1 x) :=
      continuousOn_inv₀.mono (fun t ht => by
        simp only [Set.mem_compl_iff, Set.mem_singleton_iff]; linarith [ht.1])
    exact (this.integrableOn_compact isCompact_Icc).mono_set Set.Ioc_subset_Icc_self
  have hlog : ∫ t in Set.Ioc 1 x, t⁻¹ = Real.log x := by
    rw [← intervalIntegral.integral_of_le hx1, integral_inv_of_pos one_pos hx0, div_one]
  have hpt : ∫ t in Set.Ioc 1 x, Chebyshev.psi t / t ^ 2 =
      ∫ t in Set.Ioc 1 x, ((Chebyshev.psi t - t) / t ^ 2 + t⁻¹) := by
    refine setIntegral_congr_fun measurableSet_Ioc (fun t ht => ?_)
    have ht0 : t ≠ 0 := by linarith [ht.1]
    field_simp
    ring
  have hadd : ∫ t in Set.Ioc 1 x, ((Chebyshev.psi t - t) / t ^ 2 + t⁻¹) =
      (∫ t in Set.Ioc 1 x, (Chebyshev.psi t - t) / t ^ 2) + ∫ t in Set.Ioc 1 x, t⁻¹ :=
    integral_add hIoc hinv
  rw [mangoldt_abel_finite x hx1, hpt, hadd, hlog]
  have hc := psi_minus_id_total_integral
  rw [hsplit] at hc
  have hxx : (Chebyshev.psi x - x) / x = Chebyshev.psi x / x - 1 := by
    field_simp
  rw [hxx]
  linarith

/-- Ramaré 2013 pages 118 to 120, the tail in equation 5.1.
The corrected explicit formula supplies the identity. CONDITIONAL on
Decomp391a.zero_sum_bound, whose quantitative zero estimate remains open. -/
theorem tail_integral_explicit_bound (x : ℝ) (hx : 100000 ≤ x) :
    -(∫ t in Set.Ioi x, (Chebyshev.psi t - t) / t ^ 2) ≤
      0.047 / Real.sqrt x + (Real.log (2 * Real.pi) + 0.0001) / x +
        zeroTailError x := by
  have hpartial := mangoldt_partial_summation_identity x hx
  have hexplicit := (Decomp391a.weighted_explicit_formula x hx).2
  have hzero := Decomp391a.zero_sum_bound x hx
  have hre := Complex.re_le_norm (-(∑' ρ, Decomp391a.zeroTerm x ρ))
  simp only [Complex.neg_re, norm_neg] at hre
  have htrivial := Decomp391a.remainder_integral_le x (by linarith)
  have hconstant : Real.log (2 * Real.pi) / x ≤ (Real.log (2 * Real.pi) + 0.0001) / x :=
    div_le_div_of_nonneg_right (by linarith) (by linarith)
  linarith only [hpartial, hexplicit, hzero, hre, htrivial, hconstant]

/-- Exact parent statement `Decomp429e.mangoldt_psi_transfer`.
CONDITIONAL ON the two LEAFs above. -/
theorem mangoldt_psi_transfer_of_leaves (x : ℝ) (hx : 100000 ≤ x) :
    (∑ n ∈ Finset.Icc 1 ⌊x⌋₊, vonMangoldt n / (n : ℝ)) - Real.log x +
        Real.eulerMascheroniConstant ≤
      |Chebyshev.psi x - x| / x + 0.047 / Real.sqrt x +
        (Real.log (2 * Real.pi) + 0.0001) / x + zeroTailError x := by
  have hx0 : 0 < x := by linarith
  have h1 := mangoldt_partial_summation_identity x hx
  have h2 := tail_integral_explicit_bound x hx
  have h3 : (Chebyshev.psi x - x) / x ≤ |Chebyshev.psi x - x| / x :=
    div_le_div_of_nonneg_right (le_abs_self _) hx0.le
  rw [h1]
  linarith

end LeanLab.ChirreHagen2025.Decomp429eSplitTransfer
