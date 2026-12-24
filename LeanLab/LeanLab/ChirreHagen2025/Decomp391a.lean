import LeanLab.ChirreHagen2025.Decomp429e
import LeanLab.PNTPort.ExplicitPsi1.TrivialLimit

/-!
Supply for Decomp358d.mangoldt_large_range through the existing Decomp429e split.
JRT 2023 page 3 Lemma 9 and page 4 Lemma 10.
Chirre, Hagen and Simonic page 4 equation 3.3 and Remark 7.
Ramare 2013 pages 118 to 120, equation 5.1 and its zero estimate.
https://arxiv.org/abs/2303.13785
https://arxiv.org/abs/2206.00819
https://doi.org/10.4064/aa159-2-2
AI wrote this Lean code. Goldbach is open.
-/
namespace LeanLab.ChirreHagen2025.Decomp391a
open ArithmeticFunction MeasureTheory Set

/-- CHS page 4 equation 3.3, a zero term with analytic multiplicity.
The subtype includes every nontrivial zero in the open critical strip. -/
noncomputable def zeroTerm (x : ℝ)
    (ρ : {s : ℂ // riemannZeta s = 0 ∧ 0 < s.re ∧ s.re < 1}) : ℂ :=
  (analyticOrderNatAt riemannZeta ρ : ℂ) *
    (x : ℂ) ^ ((ρ : ℂ) - 1) / ((ρ : ℂ) * ((ρ : ℂ) - 1))

/-- CHS page 4 equation 3.3, the elementary remainder integrand. -/
noncomputable def remainderKernel (u : ℝ) : ℝ :=
  (Real.log (2 * Real.pi) + 1 / 2 * Real.log (1 - 1 / u ^ 2)) / u ^ 2

/-- JRT page 3 Lemma 9, inverse-square integration on a positive tail. -/
theorem inverse_square_tail (x : ℝ) (hx : 0 < x) :
    IntegrableOn (fun u : ℝ => 1 / u ^ 2) (Ioi x) ∧
      (∫ u in Ioi x, 1 / u ^ 2) = 1 / x := by
  have heq : (fun u : ℝ => u ^ (-2 : ℝ)) =ᵐ[volume.restrict (Ioi x)]
      (fun u : ℝ => 1 / u ^ 2) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    rw [Real.rpow_neg (hx.trans hu).le, Real.rpow_two]
    simp only [one_div]
  constructor
  · exact (integrableOn_Ioi_rpow_of_lt (by norm_num : (-2 : ℝ) < -1) hx).congr heq
  · rw [← integral_congr_ae heq, integral_Ioi_rpow_of_lt (by norm_num : (-2 : ℝ) < -1) hx]
    norm_num [Real.rpow_neg_one]

/-- JRT page 3 Lemma 9, the logarithmic correction is nonpositive. -/
theorem remainderKernel_le (u : ℝ) (hu : 1 < u) :
    remainderKernel u ≤ Real.log (2 * Real.pi) / u ^ 2 := by
  have hu2 : 1 < u ^ 2 := by nlinarith
  have hq : 0 < 1 / u ^ 2 := by positivity
  have hq1 : 1 / u ^ 2 < 1 := (div_lt_one (by positivity)).mpr hu2
  have hl := Real.log_nonpos (by linarith : 0 ≤ 1 - 1 / u ^ 2)
    (by linarith : 1 - 1 / u ^ 2 ≤ 1)
  unfold remainderKernel
  apply div_le_div_of_nonneg_right _ (sq_nonneg u)
  linarith

/-- JRT page 3 Lemma 9, actual integrability of its elementary remainder. -/
theorem remainder_integrable (x : ℝ) (hx : 1 < x) :
    IntegrableOn remainderKernel (Ioi x) := by
  have hx0 : 0 < x := by linarith
  have hbase : 0 < 1 - 1 / x ^ 2 := by
    have h : 1 / x ^ 2 < 1 := (div_lt_one (by positivity)).mpr (by nlinarith)
    linarith
  have harg (u : ℝ) (hu : u ∈ Ioi x) :
      1 - 1 / x ^ 2 ≤ 1 - 1 / u ^ 2 ∧ 1 - 1 / u ^ 2 ≤ 1 := by
    have hxu : x ^ 2 ≤ u ^ 2 := by
      have hxu : x < u := hu
      nlinarith
    have hh := one_div_le_one_div_of_le (by positivity : 0 < x ^ 2) hxu
    constructor <;> linarith [show 0 ≤ 1 / u ^ 2 by positivity]
  have hden : ContinuousOn (fun u : ℝ => u ^ 2) (Ioi x) := continuousOn_id.pow 2
  have hnz (u : ℝ) (hu : u ∈ Ioi x) : u ^ 2 ≠ 0 :=
    pow_ne_zero _ (ne_of_gt (hx0.trans hu))
  have hinv : ContinuousOn (fun u : ℝ => 1 / u ^ 2) (Ioi x) :=
    continuousOn_const.div hden hnz
  have hlog : ContinuousOn (fun u : ℝ => Real.log (1 - 1 / u ^ 2)) (Ioi x) :=
    (continuousOn_const.sub hinv).log (fun u hu => ne_of_gt (hbase.trans_le (harg u hu).1))
  have hcont : ContinuousOn remainderKernel (Ioi x) :=
    (continuousOn_const.add (continuousOn_const.mul hlog)).div hden hnz
  let C := |Real.log (2 * Real.pi)| + |Real.log (1 - 1 / x ^ 2)|
  apply ((inverse_square_tail x hx0).1.const_mul C).mono' (hcont.aestronglyMeasurable measurableSet_Ioi)
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
  have hu0 : 0 < u := hx0.trans hu
  have ha := harg u hu
  have hlo := Real.log_le_log hbase ha.1
  have hhi := Real.log_nonpos (hbase.le.trans ha.1) ha.2
  have hlabs : |Real.log (1 - 1 / u ^ 2)| ≤ |Real.log (1 - 1 / x ^ 2)| := by
    rw [abs_of_nonpos hhi, abs_of_nonpos (hlo.trans hhi)]
    linarith
  rw [Real.norm_eq_abs, remainderKernel, abs_div, abs_of_nonneg (sq_nonneg u)]
  have hn : |Real.log (2 * Real.pi) + 1 / 2 * Real.log (1 - 1 / u ^ 2)| ≤ C := by
    calc
      _ ≤ |Real.log (2 * Real.pi)| + |1 / 2 * Real.log (1 - 1 / u ^ 2)| := abs_add_le _ _
      _ ≤ C := by
        rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
        dsimp [C]
        linarith [abs_nonneg (Real.log (1 - 1 / x ^ 2))]
  simpa only [mul_one_div] using div_le_div_of_nonneg_right hn (sq_nonneg u)

/-- JRT page 3 Lemma 9, a one-sided remainder bound needs no 0.0001 loss. -/
theorem remainder_integral_le (x : ℝ) (hx : 1 < x) :
    (∫ u in Ioi x, remainderKernel u) ≤ Real.log (2 * Real.pi) / x := by
  have hi := inverse_square_tail x (by linarith)
  have hh : (∫ u in Ioi x, remainderKernel u) ≤
      ∫ u in Ioi x, Real.log (2 * Real.pi) * (1 / u ^ 2) :=
    integral_mono_ae (remainder_integrable x hx)
    (hi.1.const_mul (Real.log (2 * Real.pi)))
    (by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
      simpa only [mul_one_div] using remainderKernel_le u (hx.trans hu))
  rw [integral_const_mul, hi.2] at hh
  simpa only [mul_one_div] using hh

/-- JRT page 3 proof of Lemma 9, the elementary 0.0001 allowance at 71. -/
theorem half_log_correction (u : ℝ) (hu : 71 ≤ u) :
    1 / 2 * |Real.log (1 - 1 / u ^ 2)| ≤ 0.0001 := by
  have hu2 : (5041 : ℝ) ≤ u ^ 2 := by nlinarith
  have hq : 1 / u ^ 2 ≤ (1 / 5041 : ℝ) :=
    one_div_le_one_div_of_le (by norm_num) hu2
  have hq0 : 0 ≤ 1 / u ^ 2 := by positivity
  have hb : (5040 / 5041 : ℝ) ≤ 1 - 1 / u ^ 2 := by linarith
  have hp : 0 < 1 - 1 / u ^ 2 := lt_of_lt_of_le (by norm_num) hb
  have hi := one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 5040 / 5041) hb
  norm_num only [one_div_div, one_div] at hi
  have hl := Real.one_sub_inv_le_log_of_pos hp
  have hh := Real.log_nonpos hp.le (by linarith : 1 - 1 / u ^ 2 ≤ 1)
  rw [abs_of_nonpos hh]
  simp only [one_div] at hl ⊢
  linarith

/-- JRT page 3 proof of Lemma 9, the full elementary remainder envelope. -/
theorem remainder_abs_pointwise (u : ℝ) (hu : 71 ≤ u) :
    |remainderKernel u| ≤ (Real.log (2 * Real.pi) + 0.0001) / u ^ 2 := by
  have hl : 0 ≤ Real.log (2 * Real.pi) := Real.log_nonneg (by linarith [Real.pi_gt_three])
  have hc := half_log_correction u hu
  rw [remainderKernel, abs_div, abs_of_nonneg (sq_nonneg u)]
  apply div_le_div_of_nonneg_right _ (sq_nonneg u)
  calc
    _ ≤ |Real.log (2 * Real.pi)| + |1 / 2 * Real.log (1 - 1 / u ^ 2)| := abs_add_le _ _
    _ ≤ _ := by
      rw [abs_of_nonneg hl, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
      linarith

/-- JRT page 3 proof of Lemma 9, the absolute integral bound with convergence. -/
theorem remainder_integral_abs_le (x : ℝ) (hx : 71 ≤ x) :
    |∫ u in Ioi x, remainderKernel u| ≤ (Real.log (2 * Real.pi) + 0.0001) / x := by
  have hi := inverse_square_tail x (by linarith)
  have hrem : IntegrableOn (fun u => |remainderKernel u|) (Ioi x) := by
    simpa only [IntegrableOn, Real.norm_eq_abs] using (remainder_integrable x (by linarith)).norm
  have hh : (∫ u in Ioi x, |remainderKernel u|) ≤
      ∫ u in Ioi x, (Real.log (2 * Real.pi) + 0.0001) * (1 / u ^ 2) := by
    apply integral_mono_ae hrem (hi.1.const_mul _)
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    simpa only [mul_one_div] using remainder_abs_pointwise u (hx.trans hu.le)
  rw [integral_const_mul, hi.2] at hh
  exact abs_integral_le_integral_abs.trans (by simpa only [mul_one_div] using hh)

open Complex Filter Topology Finset
open LeanLab.PNTPort.ExplicitPsi1 LeanLab.PNTPort.ExplicitPsi1.Trivial LeanLab.PNTPort.ZetaZeros
open scoped Topology

private theorem psi_explicit_strong_loc_k7q2 : ∃ c : ℝ, 0 < c ∧ ∃ K : ℝ, ∀ x : ℝ, 2 ≤ x →
    |Chebyshev.psi x - x| ≤ K * x * Real.exp (-c * Real.sqrt (Real.log x)) := by
  obtain ⟨c, hc, hO⟩ := StrongPNT
  obtain ⟨C, hC⟩ := hO.bound
  obtain ⟨x0, hx0⟩ := Filter.eventually_atTop.mp hC
  set X := max x0 2 with hXdef
  have hX2 : 2 ≤ X := le_max_right _ _
  set m := 2 * Real.exp (-c * Real.sqrt (Real.log X)) with hm
  have hmpos : 0 < m := by positivity
  refine ⟨c, hc, max C ((Chebyshev.psi X + X) / m), fun x hx => ?_⟩
  have hxpos : 0 < x := by linarith
  have hE : 0 < x * Real.exp (-c * Real.sqrt (Real.log x)) := by positivity
  rcases le_total X x with hXx | hxX
  · have h := hx0 x (le_trans (le_max_left _ _) hXx)
    simp only [Pi.sub_apply, id, Real.norm_eq_abs] at h
    rw [← Real.sqrt_eq_rpow, abs_of_pos hE] at h
    calc |Chebyshev.psi x - x| ≤ C * (x * Real.exp (-c * Real.sqrt (Real.log x))) := h
      _ ≤ max C ((Chebyshev.psi X + X) / m) * (x * Real.exp (-c * Real.sqrt (Real.log x))) :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) hE.le
      _ = _ := by ring
  · have h1 : |Chebyshev.psi x - x| ≤ Chebyshev.psi X + X := by
      have := Chebyshev.psi_nonneg x
      have := Chebyshev.psi_mono hxX
      rw [abs_le]; constructor <;> linarith
    have h2 : m ≤ x * Real.exp (-c * Real.sqrt (Real.log x)) := by
      have hl : Real.log x ≤ Real.log X := Real.log_le_log hxpos hxX
      have hs : Real.sqrt (Real.log x) ≤ Real.sqrt (Real.log X) := Real.sqrt_le_sqrt hl
      have he : Real.exp (-c * Real.sqrt (Real.log X)) ≤ Real.exp (-c * Real.sqrt (Real.log x)) := by
        apply Real.exp_le_exp.mpr; nlinarith
      exact mul_le_mul hx he (by positivity) (by linarith)
    have h0 : 0 ≤ Chebyshev.psi X + X := by have := Chebyshev.psi_nonneg X; linarith
    have hK : Chebyshev.psi X + X ≤
        (Chebyshev.psi X + X) / m * (x * Real.exp (-c * Real.sqrt (Real.log x))) := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hmpos]
      exact mul_le_mul_of_nonneg_left h2 h0
    calc |Chebyshev.psi x - x| ≤ Chebyshev.psi X + X := h1
      _ ≤ (Chebyshev.psi X + X) / m * (x * Real.exp (-c * Real.sqrt (Real.log x))) := hK
      _ ≤ max C ((Chebyshev.psi X + X) / m) * (x * Real.exp (-c * Real.sqrt (Real.log x))) :=
          mul_le_mul_of_nonneg_right (le_max_right _ _) hE.le
      _ = _ := by ring

private theorem integrable_psi_error_Ioc_k7q2 (T : ℝ) (hT : (1 : ℝ) ≤ T) :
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
private theorem integrableOn_exp_neg_mul_rpow_k7q2 (c p : ℝ) (hc : 0 < c) (hp : 0 < p) (A : ℝ) :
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
private theorem integrableOn_exp_neg_log_rpow_div_k7q2 (c p : ℝ) (hc : 0 < c) (hp : 0 < p) {T : ℝ}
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
  exact integrableOn_exp_neg_mul_rpow_k7q2 c p hc hp (Real.log T)

/-- `t ↦ log t * t ^ a` is integrable on `(1, ∞)` for `a < -1`: `log t ≤ t ^ ε / ε` gives it
at the price of an arbitrarily small increase of the exponent. -/
private theorem integrableOn_log_mul_rpow_k7q2 {a : ℝ} (ha : a < -1) :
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
private theorem integrableOn_psi_mul_rpow_neg_k7q2 {σ : ℝ} (hσ : 1 < σ) :
    IntegrableOn (fun t : ℝ => Chebyshev.psi t * t ^ (-σ - 1)) (Set.Ioi 1) := by
  have hA : IntegrableOn (fun t : ℝ => t ^ (-σ)) (Set.Ioi 1) :=
    integrableOn_Ioi_rpow_of_lt (by linarith : -σ < -1) one_pos
  have hB : IntegrableOn (fun t : ℝ => Real.log t * t ^ (-σ)) (Set.Ioi 1) :=
    integrableOn_log_mul_rpow_k7q2 (by linarith : -σ < -1)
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
private theorem mangoldt_abel_weighted_k7q2 (σ N : ℝ) (hN : 1 ≤ N) :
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

/-- The tail integrability `∫_2^∞ |psi t - t| / t^2 < ∞`, from `psi_explicit_strong`, the
prime number theorem with a de la Vallee Poussin error: `psi t - t = O (t exp (-c sqrt (log t)))`. -/
private theorem integrable_psi_error_Ioi_two_k7q2 :
    IntegrableOn (fun t : ℝ => (Chebyshev.psi t - t) / t ^ 2) (Set.Ioi 2) := by
  obtain ⟨c, hc, K, hK⟩ := psi_explicit_strong_loc_k7q2
  -- the model function `exp (-c * sqrt (log t)) / t` is integrable on the tail
  have hmaj : IntegrableOn (fun t : ℝ => Real.exp (-c * (Real.log t) ^ ((1 : ℝ) / 2)) / t)
      (Set.Ioi 2) :=
    integrableOn_exp_neg_log_rpow_div_k7q2 c ((1 : ℝ) / 2) hc (by norm_num) (by norm_num)
  have hInt : IntegrableOn
      (fun t : ℝ => K * (Real.exp (-c * (Real.log t) ^ ((1 : ℝ) / 2)) / t)) (Set.Ioi 2) :=
    hmaj.const_mul K
  refine Integrable.mono' hInt ?_ ?_
  · have hmeas : Measurable (fun t : ℝ => (Chebyshev.psi t - t) / t ^ 2) :=
      (Chebyshev.psi_mono.measurable.sub measurable_id).div (measurable_id.pow_const 2)
    exact hmeas.aestronglyMeasurable.mono_measure Measure.restrict_le_self
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht2 : (2 : ℝ) ≤ t := le_of_lt ht
    have ht0 : (0 : ℝ) < t := by linarith
    have h1 : |Chebyshev.psi t - t| ≤ K * (t * Real.exp (-c * Real.sqrt (Real.log t))) := by
      have h := hK t ht2
      calc |Chebyshev.psi t - t| ≤ K * t * Real.exp (-c * Real.sqrt (Real.log t)) := h
        _ = K * (t * Real.exp (-c * Real.sqrt (Real.log t))) := by ring
    rw [Real.sqrt_eq_rpow] at h1
    have hE : 0 < Real.exp (-c * (Real.log t) ^ ((1 : ℝ) / 2)) := Real.exp_pos _
    calc ‖(Chebyshev.psi t - t) / t ^ 2‖ = |Chebyshev.psi t - t| / t ^ 2 := by
          rw [Real.norm_eq_abs, abs_div, abs_of_pos (by positivity : (0 : ℝ) < t ^ 2)]
      _ ≤ K * (t * Real.exp (-c * (Real.log t) ^ ((1 : ℝ) / 2))) / t ^ 2 :=
          div_le_div_of_nonneg_right h1 (by positivity)
      _ = K * (Real.exp (-c * (Real.log t) ^ ((1 : ℝ) / 2)) / t) := by
          field_simp [ht0.ne']

/-- `‖(psi t - t) / t ^ 2‖` is integrable on `(1, ∞)`: the compact piece `(1, 2]` is continuous
and the tail is `integrable_psi_error_Ioi_two_k7q2`. -/
private theorem integrable_psi_error_norm_Ioi_one_k7q2 :
    Integrable (fun t : ℝ => ‖(Chebyshev.psi t - t) / t ^ 2‖)
      (volume.restrict (Set.Ioi 1)) := by
  have h1 : IntegrableOn (fun t : ℝ => (Chebyshev.psi t - t) / t ^ 2) (Set.Ioc 1 2) :=
    integrable_psi_error_Ioc_k7q2 2 (by norm_num)
  have h2 : IntegrableOn (fun t : ℝ => (Chebyshev.psi t - t) / t ^ 2) (Set.Ioi 2) :=
    integrable_psi_error_Ioi_two_k7q2
  have hall : IntegrableOn (fun t : ℝ => (Chebyshev.psi t - t) / t ^ 2) (Set.Ioi 1) := by
    rw [← Set.Ioc_union_Ioi_eq_Ioi (by norm_num : (1 : ℝ) ≤ 2)]
    exact h1.union h2
  exact hall.norm

/-- `log x * x ^ r → 0` at infinity for `r < 0`. -/
private theorem tendsto_log_mul_rpow_neg_atTop_k7q2 {r : ℝ} (hr : r < 0) :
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
private theorem mangoldt_tsum_eq_mul_integral_k7q2 {σ : ℝ} (hσ : 1 < σ) :
    (∑' n : ℕ, (vonMangoldt n : ℝ) * (n : ℝ) ^ (-σ)) =
      σ * ∫ t in Set.Ioi 1, Chebyshev.psi t * t ^ (-σ - 1) := by
  have hψint : IntegrableOn (fun t : ℝ => Chebyshev.psi t * t ^ (-σ - 1)) (Set.Ioi 1) :=
    integrableOn_psi_mul_rpow_neg_k7q2 hσ
  have hlogterm : Filter.Tendsto (fun N : ℝ => Real.log N * N ^ ((1 : ℝ) / 2 - σ)) Filter.atTop (nhds 0) :=
    tendsto_log_mul_rpow_neg_atTop_k7q2 (by linarith)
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
    exact (mangoldt_abel_weighted_k7q2 σ N hN).symm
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
private theorem integrableOn_psi_error_rpow_k7q2 {σ : ℝ} (hσ : 1 < σ) :
    IntegrableOn (fun t : ℝ => (Chebyshev.psi t - t) / t ^ (σ + 1)) (Set.Ioi 1) := by
  have hmaj : Integrable (fun t : ℝ => ‖(Chebyshev.psi t - t) / t ^ 2‖)
      (volume.restrict (Set.Ioi 1)) := integrable_psi_error_norm_Ioi_one_k7q2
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
private theorem psi_integral_split_k7q2 {σ : ℝ} (hσ : 1 < σ) :
    ∫ t in Set.Ioi 1, Chebyshev.psi t * t ^ (-σ - 1) =
      1 / (σ - 1) + ∫ t in Set.Ioi 1, (Chebyshev.psi t - t) / t ^ (σ + 1) := by
  have hA : Integrable (fun t : ℝ => t ^ (-σ)) (volume.restrict (Set.Ioi 1)) :=
    integrableOn_Ioi_rpow_of_lt (by linarith : -σ < -1) one_pos
  have hB : Integrable (fun t : ℝ => (Chebyshev.psi t - t) / t ^ (σ + 1))
      (volume.restrict (Set.Ioi 1)) := integrableOn_psi_error_rpow_k7q2 hσ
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
private theorem psi_error_integral_tendsto_k7q2 :
    Filter.Tendsto (fun σ : ℝ => ∫ t in Set.Ioi 1, (Chebyshev.psi t - t) / t ^ (σ + 1))
      (nhdsWithin 1 (Set.Ioi 1))
      (nhds (∫ t in Set.Ioi 1, (Chebyshev.psi t - t) / t ^ 2)) := by
  have hψ : Measurable Chebyshev.psi := Chebyshev.psi_mono.measurable
  have hmaj : Integrable (fun t : ℝ => ‖(Chebyshev.psi t - t) / t ^ 2‖)
      (volume.restrict (Set.Ioi 1)) := integrable_psi_error_norm_Ioi_one_k7q2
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
private theorem ofReal_mangoldt_tsum_k7q2 {σ : ℝ} (hσ : 1 < σ) :
    ((∑' n : ℕ, (vonMangoldt n : ℝ) * (n : ℝ) ^ (-σ) : ℝ) : ℂ) =
      ∑' n : ℕ, (vonMangoldt n : ℂ) / (n : ℂ) ^ (σ : ℂ) := by
  rw [Complex.ofReal_tsum]
  refine tsum_congr (fun n => ?_)
  rcases Nat.eq_zero_or_pos n with h0 | h0
  · subst h0; simp
  · have hn : (0 : ℝ) < (n : ℝ) := by exact_mod_cast h0
    have h1 : (n : ℝ) ^ (-σ) = ((n : ℝ) ^ σ)⁻¹ := Real.rpow_neg hn.le σ
    rw [h1, div_eq_mul_inv, Complex.ofReal_mul, Complex.ofReal_inv,
      Complex.ofReal_cpow hn.le, Complex.ofReal_natCast]

/-- `-ζ'/ζ` at a complex `s` with `1 < re s` is the Mangoldt `L`-series, from Mathlib's
`LSeries_vonMangoldt_eq_deriv_riemannZeta_div`. -/
private theorem mangoldt_LSeries_eq_k7q2 (s : ℂ) (hs : 1 < s.re) :
    (∑' n : ℕ, (vonMangoldt n : ℂ) / (n : ℂ) ^ s) =
      - deriv riemannZeta s / riemannZeta s := by
  rw [← ArithmeticFunction.LSeries_vonMangoldt_eq_deriv_riemannZeta_div hs]
  refine tsum_congr (fun n => ?_)
  rcases Nat.eq_zero_or_pos n with h0 | hpos
  · subst h0; simp [LSeries.term_def]
  · rw [LSeries.term_def, if_neg (Nat.pos_iff_ne_zero.mp hpos)]

/-- `-ζ'/ζ` at a real `σ > 1` is the real Mangoldt sum. -/
private theorem mangoldt_deriv_zeta_k7q2 {σ : ℝ} (hσ : 1 < σ) :
    ((∑' n : ℕ, (vonMangoldt n : ℝ) * (n : ℝ) ^ (-σ) : ℝ) : ℂ) =
      - deriv riemannZeta (σ : ℂ) / riemannZeta (σ : ℂ) := by
  rw [ofReal_mangoldt_tsum_k7q2 hσ]
  exact mangoldt_LSeries_eq_k7q2 (σ : ℂ) (by simpa using hσ)

/-- The Mertens constant limit for the weighted Mangoldt sum, from the Mathlib expansion of
`-ζ'/ζ` at `s = 1`: `sum Λ n * n ^ (-σ) - 1/(σ-1) → -γ` as `σ → 1+`. -/
private theorem mangoldt_sum_minus_inv_tendsto_k7q2 :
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
  have hdz := mangoldt_deriv_zeta_k7q2 hσ1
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
private theorem psi_minus_id_total_integral_k7q2 :
    (∫ t in Set.Ioi (1 : ℝ), (Chebyshev.psi t - t) / t ^ 2) =
      -(Real.eulerMascheroniConstant + 1) := by
  set L := ∫ t in Set.Ioi (1 : ℝ), (Chebyshev.psi t - t) / t ^ 2 with hL
  -- the `σ`-family of error integrals tends to `L`, in `ℂ`
  have hJc : Filter.Tendsto
      (fun σ : ℝ => (↑(∫ t in Set.Ioi 1, (Chebyshev.psi t - t) / t ^ (σ + 1)) : ℂ))
      (nhdsWithin 1 (Set.Ioi 1)) (nhds (↑L : ℂ)) :=
    (Complex.continuous_ofReal.tendsto L).comp psi_error_integral_tendsto_k7q2
  have hsig : Filter.Tendsto (fun σ : ℝ => ((σ : ℝ) : ℂ)) (nhdsWithin 1 (Set.Ioi 1))
      (nhds ((1 : ℝ) : ℂ)) :=
    (Complex.continuous_ofReal.tendsto 1).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 1))
  have hprod := hsig.mul hJc
  -- the Mertens limit, in `ℂ`
  have hother : Filter.Tendsto
      (fun σ : ℝ => (↑(∑' n : ℕ, (vonMangoldt n : ℝ) * (n : ℝ) ^ (-σ)) : ℂ) -
        ↑((σ - 1)⁻¹ : ℝ) - 1)
      (nhdsWithin 1 (Set.Ioi 1)) (nhds (-((Real.eulerMascheroniConstant : ℝ) : ℂ) - 1)) := by
    have := mangoldt_sum_minus_inv_tendsto_k7q2.sub_const (1 : ℂ)
    simpa using this
  -- the two functions agree for `σ > 1`
  have heq : ∀ᶠ σ : ℝ in nhdsWithin 1 (Set.Ioi 1),
      ((σ : ℝ) : ℂ) * (↑(∫ t in Set.Ioi 1, (Chebyshev.psi t - t) / t ^ (σ + 1)) : ℂ) =
        (↑(∑' n : ℕ, (vonMangoldt n : ℝ) * (n : ℝ) ^ (-σ)) : ℂ) -
          ↑((σ - 1)⁻¹ : ℝ) - 1 := by
    filter_upwards [self_mem_nhdsWithin] with σ hσ
    have hσ1 : (1 : ℝ) < σ := hσ
    have h1 := mangoldt_tsum_eq_mul_integral_k7q2 hσ1
    have h2 := psi_integral_split_k7q2 hσ1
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

/-- Ramare 2013 page 118, the prime number theorem with error term, used to make
the improper integral of (psi t - t)/t^2 over (1, infinity) absolutely convergent.
PROVED: the tail is dominated by the de la Vallee Poussin error of
`psi_explicit_strong_loc_k7q2`. -/
private theorem psi_error_integrableOn_k7q2 :
    IntegrableOn (fun t : ℝ => (Chebyshev.psi t - t) / t ^ 2) (Set.Ioi 1) := by
  have h1 : IntegrableOn (fun t : ℝ => (Chebyshev.psi t - t) / t ^ 2) (Set.Ioc 1 2) :=
    integrable_psi_error_Ioc_k7q2 2 (by norm_num)
  have h2 : IntegrableOn (fun t : ℝ => (Chebyshev.psi t - t) / t ^ 2) (Set.Ioi 2) :=
    integrable_psi_error_Ioi_two_k7q2
  rw [← Set.Ioc_union_Ioi_eq_Ioi (by norm_num : (1 : ℝ) ≤ 2)]
  exact h1.union h2

/-- JRT 2023 page 3 proof of Lemma 9, the constant identity
1 + gamma + integral over (1, infinity) of (psi t - t)/t^2 = 0.
PROVED: from the Laurent expansion of `zeta` at one (Mathlib `ZetaAsymp`). -/
private theorem psi_error_integral_const_k7q2 :
    ∫ t in Set.Ioi (1 : ℝ), (Chebyshev.psi t - t) / t ^ 2 =
      -1 - Real.eulerMascheroniConstant := by
  have h := psi_minus_id_total_integral_k7q2
  rw [h]
  ring


/-! ### Private helpers for the integrated explicit formula -/

/-- ζ has no zero in a fixed ball around `1`. -/
private lemma exists_zeta_ne_zero_ball_k7q2 :
    ∃ δ : ℝ, 0 < δ ∧ ∀ s : ℂ, dist s 1 < δ → riemannZeta s ≠ 0 := by
  have h := riemannZeta_eventually_ne_zero_nhds_one
  rw [Metric.eventually_nhds_iff] at h
  obtain ⟨δ, hδ, hball⟩ := h
  exact ⟨δ, hδ, fun s hs => hball hs⟩

/-- ζ has no zero with `-1/2 ≤ Re s ≤ 0`. -/
private theorem zeta_ne_zero_left_loc_k7q2 {s : ℂ} (h1 : -1 / 2 ≤ s.re) (h2 : s.re ≤ 0) :
    riemannZeta s ≠ 0 := by
  rcases eq_or_lt_of_le h2 with h0 | hneg
  · by_cases him : s.im = 0
    · have : s = 0 := Complex.ext h0 him
      rw [this, riemannZeta_zero]; norm_num
    · exact zeta_ne_zero_of_re_nonpos h2 him
  set w := 1 - s with hw
  have hwre : w.re = 1 - s.re := by rw [hw]; simp
  have hw1 : w ≠ 1 := by intro h; have := congr_arg Complex.re h; simp at this; linarith
  have e : riemannZeta s = feF w * riemannZeta w := by
    have := riemannZeta_one_sub (not_neg_nat_of_re_pos (by linarith : 0 < w.re)) hw1
    rw [show 1 - w = s by rw [hw]; ring] at this
    rw [this]; rfl
  have hodd : ∀ k : ℤ, w ≠ 2 * k + 1 := by
    intro k hk
    have hre := congr_arg Complex.re hk
    simp at hre
    have a : (0 : ℝ) < k := by linarith
    have b : (k : ℝ) < 1 / 2 := by linarith
    have a' : (0 : ℤ) < k := by exact_mod_cast a
    have b' : k < 1 := by
      have : (k : ℝ) < 1 := by linarith
      exact_mod_cast this
    omega
  rw [e]
  exact mul_ne_zero (feF_ne_zero (by linarith) hodd)
    (riemannZeta_ne_zero_of_one_le_re (by linarith))

/-- `Zall` is the set of zeros of ζ in the open critical strip. -/
private theorem Zall_eq_loc_k7q2 : Zall = {ρ : ℂ | riemannZeta ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1} := by
  ext ρ
  constructor
  · rintro ⟨hz, hre⟩
    refine ⟨hz, ?_, Zall_re_lt ⟨hz, hre⟩⟩
    by_contra h
    exact zeta_ne_zero_left_loc_k7q2 hre (not_lt.mp h) hz
  · rintro ⟨hz, h0, _⟩
    exact ⟨hz, by linarith⟩

/-- Reindex a sum over `Zall` as a sum over the open-strip zero subtype. -/
private lemma tsum_Zall_eq_subtype_k7q2 (f : ℂ → ℂ) :
    (∑' ρ : Zall, f ρ.1) =
      ∑' ρ : {s : ℂ // riemannZeta s = 0 ∧ 0 < s.re ∧ s.re < 1}, f ρ.1 := by
  rw [Zall_eq_loc_k7q2]; rfl


/-- Positive real part of a point of `Zall`. -/
private lemma Zall_re_pos_loc_k7q2 {ρ : ℂ} (h : ρ ∈ Zall) : 0 < ρ.re := by
  have h' : ρ ∈ {z : ℂ | riemannZeta z = 0 ∧ 0 < z.re ∧ z.re < 1} := Zall_eq_loc_k7q2 ▸ h
  exact h'.2.1

/-- The zero set in the critical strip is countable. -/
private lemma Zall_countable_loc_k7q2 : Zall.Countable := by
  refine (Set.countable_iUnion fun n : ℕ => (zeros_rect_finite 2 n).countable).mono ?_
  intro ρ hρ
  rw [Set.mem_iUnion]
  refine ⟨⌈|ρ.im|⌉₊, ?_, hρ.1⟩
  rw [mem_rect (by norm_num) (by positivity)]
  have hc := Nat.le_ceil |ρ.im|
  exact ⟨⟨hρ.2, by linarith [Zall_re_lt hρ]⟩, abs_le.mp hc⟩

/-- `ζ'(0)/ζ(0) = log(2π)`. -/
private theorem logDeriv_zeta_zero_loc_k7q2 :
    deriv riemannZeta 0 / riemannZeta 0 = Real.log (2 * Real.pi) := by
  rw [deriv_riemannZeta_zero, riemannZeta_zero]
  have hlog : Complex.log (2 * (Real.pi : ℂ)) = ((Real.log (2 * Real.pi) : ℝ) : ℂ) := by
    rw [show (2 : ℂ) * (Real.pi : ℂ) = ((2 * Real.pi : ℝ) : ℂ) by push_cast; ring,
      Complex.ofReal_log (by positivity)]
  rw [hlog]
  field_simp

/-- The complex explicit-formula left side equals `H(y)/y`, with
`H(y) = Σ_{n ≤ y} (y - n) Λ(n)`. -/
private theorem tsum_w1_eq_H_k7q2 (y : ℝ) (hy : 0 < y) :
    (∑' n : ℕ, (vonMangoldt n : ℂ) * (w1 (n / y) : ℂ)) =
      (((∑ n ∈ Finset.Iic ⌊y⌋₊, (y - (n : ℝ)) * vonMangoldt n) / y : ℝ) : ℂ) := by
  rw [tsum_eq_sum (s := Finset.Iic ⌊y⌋₊) ?_]
  · push_cast
    rw [Finset.sum_div]
    apply Finset.sum_congr rfl
    intro n hn
    have hny : (n : ℝ) ≤ y := (Nat.le_floor_iff hy.le).mp (Finset.mem_Iic.mp hn)
    have hw : w1 (n / y) = (y - n) / y := by
      unfold w1
      rw [max_eq_right]
      · field_simp
      · rw [sub_nonneg, div_le_one hy]; exact hny
    rw [hw]
    have hy0 : (y : ℂ) ≠ 0 := by exact_mod_cast hy.ne'
    push_cast
    field_simp
  · intro n hn
    have hlt : ⌊y⌋₊ < n := by
      have := Finset.mem_Iic.not.mp hn; omega
    have hyn : y < n := Nat.lt_of_floor_lt hlt
    have hw : w1 (n / y) = 0 := by
      unfold w1
      apply max_eq_left
      rw [sub_nonpos, le_div_iff₀ hy]; linarith
    rw [hw]; simp

/-- The trivial-zero term is a positive real number. -/
private lemma tterm_eq_real_k7q2 (y : ℝ) (hy : 0 < y) (n : ℕ) :
    tterm y n = ((y ^ (-2 * ((n : ℝ) + 1)) / ((2 * n + 2) * (2 * n + 1)) : ℝ) : ℂ) := by
  unfold tterm
  have e : (-2 * ((n : ℂ) + 1)) = ((-2 * ((n : ℝ) + 1) : ℝ) : ℂ) := by push_cast; ring
  rw [e, ← Complex.ofReal_cpow hy.le]
  push_cast
  ring

/-- Real part of a trivial-zero term. -/
private lemma tterm_re_k7q2 (y : ℝ) (hy : 0 < y) (n : ℕ) :
    (tterm y n).re = y ^ (-2 * ((n : ℝ) + 1)) / ((2 * n + 2) * (2 * n + 1)) := by
  rw [tterm_eq_real_k7q2 y hy n]
  exact Complex.ofReal_re _

/-- The real trivial-zero series is summable for `y ≥ 1`. -/
private lemma summable_triv_k7q2 (y : ℝ) (hy : 1 ≤ y) :
    Summable (fun n : ℕ => y ^ (-2 * ((n : ℝ) + 1)) / ((2 * n + 2) * (2 * n + 1))) := by
  have hy0 : 0 < y := by linarith
  refine Summable.of_nonneg_of_le (fun n => ?_) (fun n => ?_) (by
    have := (summable_nat_add_iff 1).mpr (Real.summable_one_div_nat_pow.mpr one_lt_two)
    simpa using this)
  · exact div_nonneg (Real.rpow_nonneg hy0.le _) (by positivity)
  · rw [← tterm_re_k7q2 y hy0 n]
    refine (le_abs_self _).trans ((Complex.abs_re_le_norm (tterm y n)).trans ?_)
    simpa [one_div] using norm_tterm_le hy n

/-- Real explicit formula for `H(y)/y`, `H(y) = Σ_{n ≤ y} (y - n) Λ(n)`. -/
private theorem H_div_explicit_k7q2 (y : ℝ) (hy : 1 < y) :
    (∑ n ∈ Finset.Iic ⌊y⌋₊, (y - (n : ℝ)) * vonMangoldt n) / y =
      y / 2 - Real.log (2 * Real.pi) -
        (∑' ρ : Zall, zterm y ρ).re +
        (deriv riemannZeta (-1) / riemannZeta (-1)).re / y -
        ∑' n : ℕ, y ^ (-2 * ((n : ℝ) + 1)) / ((2 * n + 2) * (2 * n + 1)) := by
  have hy0 : 0 < y := by linarith
  have h := explicit_formula_psi1_trivial hy
  rw [tsum_w1_eq_H_k7q2 y hy0, logDeriv_zeta_zero_loc_k7q2] at h
  have hy_inv : (y : ℂ) ^ (-1 : ℂ) = ((y⁻¹ : ℝ) : ℂ) := by
    rw [show (-1 : ℂ) = ((-1 : ℝ) : ℂ) by norm_num,
      ← Complex.ofReal_cpow hy0.le (-1)]
    norm_num [Real.rpow_neg_one]
  rw [hy_inv] at h
  have hs_t : Summable (fun n : ℕ => tterm y n) := summable_tterm hy.le
  have hre_ts : (∑' n : ℕ, tterm y n).re = ∑' n : ℕ, (tterm y n).re := Complex.re_tsum hs_t
  simp_rw [tterm_re_k7q2 y hy0] at hre_ts
  have hCm : (deriv riemannZeta (-1) / riemannZeta (-1) * ((y⁻¹ : ℝ) : ℂ)).re =
      (deriv riemannZeta (-1) / riemannZeta (-1)).re / y := by
    rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
    simp [div_eq_mul_inv]
  have hreR : (↑y / 2 - ↑(Real.log (2 * Real.pi)) - ∑' ρ : Zall, zterm y ρ +
        deriv riemannZeta (-1) / riemannZeta (-1) * ((y⁻¹ : ℝ) : ℂ) -
        ∑' n : ℕ, tterm y n).re =
      y / 2 - Real.log (2 * Real.pi) - (∑' ρ : Zall, zterm y ρ).re +
        (deriv riemannZeta (-1) / riemannZeta (-1)).re / y -
        ∑' n : ℕ, y ^ (-2 * ((n : ℝ) + 1)) / ((2 * n + 2) * (2 * n + 1)) := by
    rw [Complex.sub_re, Complex.add_re, Complex.sub_re, Complex.sub_re,
      Complex.div_ofNat_re, Complex.ofReal_re, Complex.ofReal_re, hre_ts, hCm]
  have hre := congr_arg Complex.re h
  rw [Complex.ofReal_re, hreR] at hre
  exact hre

/-- `H(y) = Σ_{n ≤ y} (y - n) Λ(n)` is the integral of `ψ` from `1` to `y`. -/
private theorem H_eq_integral_psi_k7q2 (y : ℝ) (hy : 1 ≤ y) :
    (∑ n ∈ Finset.Iic ⌊y⌋₊, (y - (n : ℝ)) * vonMangoldt n) =
      ∫ t in (1 : ℝ)..y, Chebyshev.psi t := by
  have hmain := sum_mul_eq_sub_integral_mul₀
    (c := fun n : ℕ => vonMangoldt n) (f := fun t : ℝ => t)
    (by simp) y
    (fun t _ => differentiableAt_id)
    (by
      have hcont : ContinuousOn (fun _ : ℝ => (1 : ℝ)) (Set.Icc 1 y) := continuousOn_const
      have hint : IntegrableOn (fun _ : ℝ => (1 : ℝ)) (Set.Icc 1 y) :=
        hcont.integrableOn_compact isCompact_Icc
      exact hint.congr_fun (fun t _ => by simp) measurableSet_Icc)
  have hpsi : ∀ t : ℝ, (∑ k ∈ Finset.Icc 0 ⌊t⌋₊, vonMangoldt k) = Chebyshev.psi t :=
    fun t => (Chebyshev.psi_eq_sum_Icc t).symm
  have hint : ∫ t in Set.Ioc (1 : ℝ) y, deriv (fun t : ℝ => t) t *
        (∑ k ∈ Finset.Icc 0 ⌊t⌋₊, vonMangoldt k) =
      ∫ t in (1 : ℝ)..y, Chebyshev.psi t := by
    rw [intervalIntegral.integral_of_le hy]
    refine setIntegral_congr_fun measurableSet_Ioc (fun t ht => ?_)
    simp [hpsi]
  rw [hpsi y, hint] at hmain
  have hfl : Finset.Icc 0 ⌊y⌋₊ = Finset.Iic ⌊y⌋₊ := by
    ext n; simp [Nat.zero_le]
  have hsplit : (∑ n ∈ Finset.Iic ⌊y⌋₊, (y - (n : ℝ)) * vonMangoldt n) =
      y * (∑ n ∈ Finset.Iic ⌊y⌋₊, vonMangoldt n) -
        ∑ n ∈ Finset.Iic ⌊y⌋₊, (n : ℝ) * vonMangoldt n := by
    rw [mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl (fun n _ => by ring)
  rw [hsplit]
  have hsum : (∑ n ∈ Finset.Iic ⌊y⌋₊, vonMangoldt n) = Chebyshev.psi y := by
    rw [← hfl, Chebyshev.psi_eq_sum_Icc]
  have hsumK : (∑ n ∈ Finset.Iic ⌊y⌋₊, (n : ℝ) * vonMangoldt n) =
      ∑ n ∈ Finset.Icc 0 ⌊y⌋₊, (n : ℝ) * vonMangoldt n := by
    rw [← hfl]
  rw [hsum, hsumK, hmain]
  ring

/-- `ψ` is constant on a right neighbourhood of every nonnegative point. -/
private lemma psi_eventually_eq_right_k7q2 (x : ℝ) (hx : 0 ≤ x) :
    ∀ᶠ u : ℝ in 𝓝[>] x, Chebyshev.psi u = Chebyshev.psi x := by
  have hlt : x < (⌊x⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one x
  have hev : ∀ᶠ u : ℝ in 𝓝[>] x, u < (⌊x⌋₊ : ℝ) + 1 :=
    Filter.Eventually.filter_mono nhdsWithin_le_nhds (Iio_mem_nhds hlt)
  filter_upwards [self_mem_nhdsWithin, hev] with u hu huLt
  have hux : x < u := hu
  have hge : (⌊x⌋₊ : ℝ) ≤ x := Nat.floor_le hx
  have hfloor : ⌊u⌋₊ = ⌊x⌋₊ :=
    (Nat.floor_eq_iff (le_trans hx hux.le)).mpr ⟨le_trans hge hux.le, huLt⟩
  rw [Chebyshev.psi_eq_sum_Icc, Chebyshev.psi_eq_sum_Icc, hfloor]

/-- Right derivative of `H(y) = Σ_{n ≤ y} (y - n) Λ(n)` is `ψ(y)`. -/
private lemma H_hasDerivWithinAt_right_k7q2 (x : ℝ) (hx : 1 ≤ x) :
    HasDerivWithinAt
      (fun u : ℝ => ∑ n ∈ Finset.Iic ⌊u⌋₊, (u - (n : ℝ)) * vonMangoldt n)
      (Chebyshev.psi x) (Ioi x) x := by
  have hder0 := intervalIntegral.integral_hasDerivWithinAt_right
    (f := Chebyshev.psi) (a := (1 : ℝ)) (b := x) (s := Ici x) (t := Ioi x)
    (Chebyshev.psi_mono.intervalIntegrable)
    (Chebyshev.psi_mono.measurable.aestronglyMeasurable.stronglyMeasurableAtFilter)
    (by
      have hev := psi_eventually_eq_right_k7q2 x (by linarith)
      exact (tendsto_const_nhds (x := Chebyshev.psi x)).congr'
        (hev.mono fun u hu => hu.symm))
  have hder := hder0.mono (Set.Ioi_subset_Ici_self)
  have heq : (fun u : ℝ => ∑ n ∈ Finset.Iic ⌊u⌋₊, (u - (n : ℝ)) * vonMangoldt n)
      =ᶠ[𝓝[Ioi x] x] (fun u : ℝ => ∫ t in (1 : ℝ)..u, Chebyshev.psi t) := by
    filter_upwards [self_mem_nhdsWithin (s := Ioi x)] with u hu
    exact H_eq_integral_psi_k7q2 u (le_trans hx hu.le)
  have hxeq : (∑ n ∈ Finset.Iic ⌊x⌋₊, (x - (n : ℝ)) * vonMangoldt n) =
      ∫ t in (1 : ℝ)..x, Chebyshev.psi t := H_eq_integral_psi_k7q2 x hx
  exact hder.congr_of_eventuallyEq heq hxeq

/-- Integration by parts: `∫_a^b ψ/u² = H(b)/b² - H(a)/a² + 2 ∫_a^b H/u³`. -/
private theorem integral_psi_div_sq_eq_H_k7q2 (a b : ℝ) (ha : 1 ≤ a) (hab : a ≤ b) :
    ∫ u in a..b, Chebyshev.psi u / u ^ 2 =
      (∑ n ∈ Finset.Iic ⌊b⌋₊, (b - (n : ℝ)) * vonMangoldt n) / b ^ 2
      - (∑ n ∈ Finset.Iic ⌊a⌋₊, (a - (n : ℝ)) * vonMangoldt n) / a ^ 2
      + 2 * ∫ u in a..b, (∑ n ∈ Finset.Iic ⌊u⌋₊, (u - (n : ℝ)) * vonMangoldt n) / u ^ 3 := by
  let H : ℝ → ℝ := fun u => ∑ n ∈ Finset.Iic ⌊u⌋₊, (u - (n : ℝ)) * vonMangoldt n
  let v : ℝ → ℝ := fun u => u ^ (-2 : ℤ)
  let v' : ℝ → ℝ := fun u => ((-2 : ℤ) : ℝ) * u ^ (-3 : ℤ)
  have hu_cont : ContinuousOn H (uIcc a b) := by
    have hGcont : ContinuousOn (fun u : ℝ => ∫ t in (1 : ℝ)..u, Chebyshev.psi t)
        (uIcc (1 : ℝ) b) :=
      intervalIntegral.continuousOn_primitive_interval' Chebyshev.psi_mono.intervalIntegrable
        (by rw [uIcc_of_le (by linarith : (1 : ℝ) ≤ b)]; exact ⟨le_rfl, by linarith⟩)
    have hsub : uIcc a b ⊆ uIcc (1 : ℝ) b := by
      rw [uIcc_of_le hab, uIcc_of_le (by linarith : (1 : ℝ) ≤ b)]
      exact Icc_subset_Icc ha le_rfl
    refine (hGcont.mono hsub).congr (fun u hu => ?_)
    rw [uIcc_of_le hab] at hu
    exact H_eq_integral_psi_k7q2 u (le_trans ha hu.1)
  have hv_cont : ContinuousOn v (uIcc a b) := by
    refine continuousOn_id.zpow₀ (-2) ?_
    intro u hu
    rw [uIcc_of_le hab] at hu
    exact Or.inl (ne_of_gt (lt_of_lt_of_le zero_lt_one (le_trans ha hu.1)))
  have hv'_cont : ContinuousOn v' (uIcc a b) := by
    refine continuousOn_const.mul (continuousOn_id.zpow₀ (-3) ?_)
    intro u hu
    rw [uIcc_of_le hab] at hu
    exact Or.inl (ne_of_gt (lt_of_lt_of_le zero_lt_one (le_trans ha hu.1)))
  have hu' : IntervalIntegrable Chebyshev.psi volume a b :=
    Chebyshev.psi_mono.intervalIntegrable
  have hv'_int : IntervalIntegrable v' volume a b := hv'_cont.intervalIntegrable
  have huu' : ∀ x ∈ Ioo (min a b) (max a b), HasDerivWithinAt H (Chebyshev.psi x) (Ioi x) x := by
    intro x hx
    rw [min_eq_left hab, max_eq_right hab] at hx
    exact H_hasDerivWithinAt_right_k7q2 x (le_trans ha hx.1.le)
  have hvv' : ∀ x ∈ Ioo (min a b) (max a b), HasDerivWithinAt v (v' x) (Ioi x) x := by
    intro x hx
    rw [min_eq_left hab, max_eq_right hab] at hx
    have hx0 : x ≠ 0 := ne_of_gt (lt_of_lt_of_le zero_lt_one (le_trans ha hx.1.le))
    have h0 := hasDerivAt_zpow (-2 : ℤ) x (Or.inl hx0)
    have hz : ((-2 : ℤ) - 1) = (-3 : ℤ) := by norm_num
    have h : HasDerivAt v (v' x) x := by
      simpa [v, v', hz] using h0
    exact h.hasDerivWithinAt
  have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDeriv_right
    (u := H) (v := v) (u' := Chebyshev.psi) (v' := v') hu_cont hv_cont huu' hvv' hu' hv'_int
  -- convert the integration by parts identity to the stated form
  have hL : (∫ x in a..b, H x * v' x) = -2 * ∫ x in a..b, H x / x ^ 3 := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr (fun x hx => ?_)
    have hx0 : x ≠ 0 := by
      rw [Set.uIcc_of_le hab] at hx
      exact ne_of_gt (lt_of_lt_of_le zero_lt_one (le_trans ha hx.1))
    simp only [v', zpow_neg, zpow_ofNat, one_div, div_eq_mul_inv, mul_inv, inv_pow]
    push_cast
    ring
  have hR : (∫ x in a..b, Chebyshev.psi x * v x) =
      ∫ x in a..b, Chebyshev.psi x / x ^ 2 := by
    refine intervalIntegral.integral_congr (fun x hx => ?_)
    simp [v, zpow_neg, zpow_ofNat, div_eq_mul_inv]
  have hvb : v b = 1 / b ^ 2 := by
    simp only [v, zpow_neg, zpow_ofNat, one_div, inv_pow]
  have hva : v a = 1 / a ^ 2 := by
    simp only [v, zpow_neg, zpow_ofNat, one_div, inv_pow]
  rw [hL, hR, hvb, hva] at hibp
  -- hibp: -2 * ∫ H/u³ = H b * (1/b²) - H a * (1/a²) - ∫ ψ/u²
  have hH : H b = ∑ n ∈ Finset.Iic ⌊b⌋₊, (b - (n : ℝ)) * vonMangoldt n := rfl
  have hHa : H a = ∑ n ∈ Finset.Iic ⌊a⌋₊, (a - (n : ℝ)) * vonMangoldt n := rfl
  rw [hH, hHa] at hibp
  change ∫ u in a..b, Chebyshev.psi u / u ^ 2 =
      (∑ n ∈ Finset.Iic ⌊b⌋₊, (b - (n : ℝ)) * vonMangoldt n) / b ^ 2
      - (∑ n ∈ Finset.Iic ⌊a⌋₊, (a - (n : ℝ)) * vonMangoldt n) / a ^ 2
      + 2 * ∫ u in a..b, (∑ n ∈ Finset.Iic ⌊u⌋₊, (u - (n : ℝ)) * vonMangoldt n) / u ^ 3
  simp only [div_eq_mul_inv] at hibp ⊢
  linarith


/-- Uniform bound of a zero term by the summable weight `hw`. -/
private theorem zeroTerm_bound_Zall_k7q2 :
    ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, 1 ≤ x → ∀ ρ : Zall,
      ‖(analyticOrderNatAt riemannZeta (ρ : ℂ) : ℂ) * (x : ℂ) ^ ((ρ : ℂ) - 1) /
          ((ρ : ℂ) * ((ρ : ℂ) - 1))‖ ≤ C * hw (ρ : ℂ) := by
  obtain ⟨δ, hδ, hball⟩ := exists_zeta_ne_zero_ball_k7q2
  set C : ℝ := max 3 (3 / δ) with hCdef
  have hCpos : 0 < C := lt_of_lt_of_le (by norm_num) (le_max_left 3 (3 / δ))
  refine ⟨C, hCpos, fun x hx ρ => ?_⟩
  have hmem : (ρ : ℂ) ∈ {z : ℂ | riemannZeta z = 0 ∧ 0 < z.re ∧ z.re < 1} :=
    Zall_eq_loc_k7q2 ▸ ρ.2
  obtain ⟨hz, hre0, hre1⟩ := hmem
  have hδle : δ ≤ ‖(ρ : ℂ) - 1‖ := by
    by_contra h
    push_neg at h
    exact hball (ρ : ℂ) (by simpa [dist_eq_norm] using h) hz
  have hplus : ‖(ρ : ℂ) + 1‖ ≤ C * ‖(ρ : ℂ) - 1‖ := by
    have htri : ‖(ρ : ℂ) + 1‖ ≤ ‖(ρ : ℂ) - 1‖ + 2 := by
      have := norm_add_le ((ρ : ℂ) - 1) (2 : ℂ)
      have he : ((ρ : ℂ) - 1) + 2 = (ρ : ℂ) + 1 := by ring
      simpa [he] using this
    rcases le_or_gt 1 ‖(ρ : ℂ) - 1‖ with hd | hd
    · have hC3 : (3 : ℝ) ≤ C := le_max_left _ _
      nlinarith
    · have hC3 : (3 / δ) ≤ C := le_max_right _ _
      have hstep : 3 ≤ C * δ := by
        have := mul_le_mul_of_nonneg_right hC3 hδ.le
        have hmul : (3 / δ) * δ = 3 := by field_simp [hδ.ne']
        linarith
      have hstep2 : C * δ ≤ C * ‖(ρ : ℂ) - 1‖ := mul_le_mul_of_nonneg_left hδle hCpos.le
      linarith
  have hx0 : 0 < x := by linarith
  have hpow : ‖(x : ℂ) ^ ((ρ : ℂ) - 1)‖ ≤ 1 := by
    rw [Complex.norm_cpow_eq_rpow_re_of_pos hx0]
    have hre : ((ρ : ℂ) - 1).re = (ρ : ℂ).re - 1 := by simp
    rw [hre]
    exact Real.rpow_le_one_of_one_le_of_nonpos hx (by linarith)
  have hnorm : ‖(analyticOrderNatAt riemannZeta (ρ : ℂ) : ℂ) * (x : ℂ) ^ ((ρ : ℂ) - 1) /
      ((ρ : ℂ) * ((ρ : ℂ) - 1))‖ =
      (analyticOrderNatAt riemannZeta (ρ : ℂ) : ℝ) * ‖(x : ℂ) ^ ((ρ : ℂ) - 1)‖ /
        (‖(ρ : ℂ)‖ * ‖(ρ : ℂ) - 1‖) := by
    rw [norm_div, norm_mul, Complex.norm_natCast, norm_mul]
  rw [hnorm]
  have hm : (0 : ℝ) ≤ (analyticOrderNatAt riemannZeta (ρ : ℂ) : ℝ) := Nat.cast_nonneg _
  have hzpos : 0 < ‖(ρ : ℂ)‖ := by
    by_contra h
    push_neg at h
    have h0 : ‖(ρ : ℂ)‖ = 0 := le_antisymm h (norm_nonneg _)
    have hz0 : (ρ : ℂ) = 0 := norm_eq_zero.mp h0
    have := congr_arg Complex.re hz0; simp at this; linarith
  have hdpos : 0 < ‖(ρ : ℂ) - 1‖ := lt_of_lt_of_le hδ hδle
  have hppos : 0 < ‖(ρ : ℂ) + 1‖ := by
    by_contra h
    push_neg at h
    have h0 : ‖(ρ : ℂ) + 1‖ = 0 := le_antisymm h (norm_nonneg _)
    have hz0 : (ρ : ℂ) + 1 = 0 := norm_eq_zero.mp h0
    have := congr_arg Complex.re hz0; simp at this; linarith
  have h1 : (analyticOrderNatAt riemannZeta (ρ : ℂ) : ℝ) * ‖(x : ℂ) ^ ((ρ : ℂ) - 1)‖ /
        (‖(ρ : ℂ)‖ * ‖(ρ : ℂ) - 1‖) ≤
      (analyticOrderNatAt riemannZeta (ρ : ℂ) : ℝ) / (‖(ρ : ℂ)‖ * ‖(ρ : ℂ) - 1‖) := by
    apply div_le_div_of_nonneg_right _ (by positivity)
    nlinarith [hpow, hm]
  have h2 : (analyticOrderNatAt riemannZeta (ρ : ℂ) : ℝ) / (‖(ρ : ℂ)‖ * ‖(ρ : ℂ) - 1‖) ≤
      C * ((analyticOrderNatAt riemannZeta (ρ : ℂ) : ℝ) / (‖(ρ : ℂ)‖ * ‖(ρ : ℂ) + 1‖)) := by
    have hratio : 1 / ‖(ρ : ℂ) - 1‖ ≤ C / ‖(ρ : ℂ) + 1‖ := by
      rw [div_le_div_iff₀ hdpos hppos]
      simpa using hplus
    calc (analyticOrderNatAt riemannZeta (ρ : ℂ) : ℝ) / (‖(ρ : ℂ)‖ * ‖(ρ : ℂ) - 1‖)
        = ((analyticOrderNatAt riemannZeta (ρ : ℂ) : ℝ) / ‖(ρ : ℂ)‖) * (1 / ‖(ρ : ℂ) - 1‖) := by
          field_simp [hzpos.ne', hdpos.ne']
      _ ≤ ((analyticOrderNatAt riemannZeta (ρ : ℂ) : ℝ) / ‖(ρ : ℂ)‖) *
            (C / ‖(ρ : ℂ) + 1‖) := by gcongr
      _ = C * ((analyticOrderNatAt riemannZeta (ρ : ℂ) : ℝ) /
            (‖(ρ : ℂ)‖ * ‖(ρ : ℂ) + 1‖)) := by
          field_simp [hzpos.ne', hppos.ne']
  have hhw : hw (ρ : ℂ) = (analyticOrderNatAt riemannZeta (ρ : ℂ) : ℝ) /
      (‖(ρ : ℂ)‖ * ‖(ρ : ℂ) + 1‖) := by
    rw [hw, norm_mul]
  rw [hhw]
  linarith

/-- Uniform bound of the constant zero-series term by `hw`. -/
private theorem const_zeroTerm_bound_Zall_k7q2 :
    ∃ C : ℝ, 0 < C ∧ ∀ ρ : Zall,
      ‖(analyticOrderNatAt riemannZeta (ρ : ℂ) : ℂ) * 2 /
          ((ρ : ℂ) * ((ρ : ℂ) + 1) * ((ρ : ℂ) - 1))‖ ≤ C * hw (ρ : ℂ) := by
  obtain ⟨δ, hδ, hball⟩ := exists_zeta_ne_zero_ball_k7q2
  refine ⟨2 / δ, by positivity, fun ρ => ?_⟩
  have hmem : (ρ : ℂ) ∈ {z : ℂ | riemannZeta z = 0 ∧ 0 < z.re ∧ z.re < 1} :=
    Zall_eq_loc_k7q2 ▸ ρ.2
  obtain ⟨hz, hre0, hre1⟩ := hmem
  have hδle : δ ≤ ‖(ρ : ℂ) - 1‖ := by
    by_contra h
    push_neg at h
    exact hball (ρ : ℂ) (by simpa [dist_eq_norm] using h) hz
  have hdpos : 0 < ‖(ρ : ℂ) - 1‖ := lt_of_lt_of_le hδ hδle
  have hzpos : 0 < ‖(ρ : ℂ)‖ := by
    by_contra h
    push_neg at h
    have h0 : ‖(ρ : ℂ)‖ = 0 := le_antisymm h (norm_nonneg _)
    have hz0 : (ρ : ℂ) = 0 := norm_eq_zero.mp h0
    have := congr_arg Complex.re hz0; simp at this; linarith
  have hppos : 0 < ‖(ρ : ℂ) + 1‖ := by
    by_contra h
    push_neg at h
    have h0 : ‖(ρ : ℂ) + 1‖ = 0 := le_antisymm h (norm_nonneg _)
    have hz0 : (ρ : ℂ) + 1 = 0 := norm_eq_zero.mp h0
    have := congr_arg Complex.re hz0; simp at this; linarith
  have hnorm : ‖(analyticOrderNatAt riemannZeta (ρ : ℂ) : ℂ) * 2 /
        ((ρ : ℂ) * ((ρ : ℂ) + 1) * ((ρ : ℂ) - 1))‖ =
      ((analyticOrderNatAt riemannZeta (ρ : ℂ) : ℝ) /
          (‖(ρ : ℂ)‖ * ‖(ρ : ℂ) + 1‖)) * (2 / ‖(ρ : ℂ) - 1‖) := by
    rw [norm_div, norm_mul, norm_mul, norm_mul, Complex.norm_natCast, Complex.norm_ofNat]
    field_simp [hzpos.ne', hppos.ne', hdpos.ne']
  rw [hnorm]
  have hm : (0 : ℝ) ≤ (analyticOrderNatAt riemannZeta (ρ : ℂ) : ℝ) := Nat.cast_nonneg _
  have hhw : hw (ρ : ℂ) = (analyticOrderNatAt riemannZeta (ρ : ℂ) : ℝ) /
      (‖(ρ : ℂ)‖ * ‖(ρ : ℂ) + 1‖) := by rw [hw, norm_mul]
  rw [hhw]
  have hratio : 2 / ‖(ρ : ℂ) - 1‖ ≤ 2 / δ := by gcongr
  calc ((analyticOrderNatAt riemannZeta (ρ : ℂ) : ℝ) /
          (‖(ρ : ℂ)‖ * ‖(ρ : ℂ) + 1‖)) * (2 / ‖(ρ : ℂ) - 1‖)
      ≤ ((analyticOrderNatAt riemannZeta (ρ : ℂ) : ℝ) /
          (‖(ρ : ℂ)‖ * ‖(ρ : ℂ) + 1‖)) * (2 / δ) := by gcongr
    _ = 2 / δ * ((analyticOrderNatAt riemannZeta (ρ : ℂ) : ℝ) /
          (‖(ρ : ℂ)‖ * ‖(ρ : ℂ) + 1‖)) := by ring

/-- Absolute summability of the zero sum over `Zall` for `x ≥ 1`. -/
private theorem summable_zeroTerm_Zall_k7q2 (x : ℝ) (hx : 1 ≤ x) :
    Summable (fun ρ : Zall => (analyticOrderNatAt riemannZeta (ρ : ℂ) : ℂ) *
      (x : ℂ) ^ ((ρ : ℂ) - 1) / ((ρ : ℂ) * ((ρ : ℂ) - 1))) := by
  obtain ⟨C, hC, hb⟩ := zeroTerm_bound_Zall_k7q2
  exact Summable.of_norm_bounded (summable_hw.mul_left C) (fun ρ => hb x hx ρ)

/-- Absolute summability of the constant zero sum over `Zall`. -/
private theorem summable_const_zeroTerm_Zall_k7q2 :
    Summable (fun ρ : Zall => (analyticOrderNatAt riemannZeta (ρ : ℂ) : ℂ) * 2 /
      ((ρ : ℂ) * ((ρ : ℂ) + 1) * ((ρ : ℂ) - 1))) := by
  obtain ⟨C, hC, hb⟩ := const_zeroTerm_bound_Zall_k7q2
  exact Summable.of_norm_bounded (summable_hw.mul_left C) (fun ρ => hb ρ)

/-- The zero sum over `Zall` tends to `0` as `x → ∞`. -/
private theorem tendsto_zeroTerm_Zall_zero_k7q2 :
    Tendsto (fun x : ℝ => ∑' ρ : Zall,
      (analyticOrderNatAt riemannZeta (ρ : ℂ) : ℂ) * (x : ℂ) ^ ((ρ : ℂ) - 1) /
        ((ρ : ℂ) * ((ρ : ℂ) - 1))) atTop (𝓝 0) := by
  obtain ⟨C, hC, hb⟩ := zeroTerm_bound_Zall_k7q2
  have hconv : ∀ ρ : Zall, Tendsto (fun x : ℝ =>
      (analyticOrderNatAt riemannZeta (ρ : ℂ) : ℂ) * (x : ℂ) ^ ((ρ : ℂ) - 1) /
        ((ρ : ℂ) * ((ρ : ℂ) - 1))) atTop (𝓝 0) := by
    intro ρ
    have hmem : (ρ : ℂ) ∈ {z : ℂ | riemannZeta z = 0 ∧ 0 < z.re ∧ z.re < 1} :=
      Zall_eq_loc_k7q2 ▸ ρ.2
    obtain ⟨hz, hre0, hre1⟩ := hmem
    have hpow : Tendsto (fun x : ℝ => x ^ ((ρ : ℂ).re - 1)) atTop (𝓝 0) := by
      have h := tendsto_rpow_neg_atTop (y := 1 - (ρ : ℂ).re) (by linarith)
      refine h.congr' ?_
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
      congr 1
      ring
    have hbound : ∀ᶠ x : ℝ in atTop,
        ‖(analyticOrderNatAt riemannZeta (ρ : ℂ) : ℂ) * (x : ℂ) ^ ((ρ : ℂ) - 1) /
          ((ρ : ℂ) * ((ρ : ℂ) - 1))‖ =
        ((analyticOrderNatAt riemannZeta (ρ : ℂ) : ℝ) / ‖(ρ : ℂ) * ((ρ : ℂ) - 1)‖) *
          x ^ ((ρ : ℂ).re - 1) := by
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
      rw [norm_div, norm_mul, Complex.norm_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hx]
      simp only [Complex.sub_re, Complex.one_re]
      ring_nf
    have hnorm : Tendsto (fun x : ℝ => ‖(analyticOrderNatAt riemannZeta (ρ : ℂ) : ℂ) *
          (x : ℂ) ^ ((ρ : ℂ) - 1) / ((ρ : ℂ) * ((ρ : ℂ) - 1))‖) atTop (𝓝 0) := by
      have h := hpow.const_mul ((analyticOrderNatAt riemannZeta (ρ : ℂ) : ℝ) /
          ‖(ρ : ℂ) * ((ρ : ℂ) - 1)‖)
      simpa using h.congr' (hbound.mono fun x hx => hx.symm)
    exact tendsto_zero_iff_norm_tendsto_zero.mpr hnorm
  have hdom : ∀ᶠ x : ℝ in atTop, ∀ ρ : Zall,
      ‖(analyticOrderNatAt riemannZeta (ρ : ℂ) : ℂ) * (x : ℂ) ^ ((ρ : ℂ) - 1) /
        ((ρ : ℂ) * ((ρ : ℂ) - 1))‖ ≤ C * hw (ρ : ℂ) := by
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
    intro ρ
    exact hb x hx ρ
  have hlim := tendsto_tsum_of_dominated_convergence
    (𝓕 := Filter.atTop)
    (f := fun (x : ℝ) (ρ : Zall) =>
      (analyticOrderNatAt riemannZeta (ρ : ℂ) : ℂ) * (x : ℂ) ^ ((ρ : ℂ) - 1) /
        ((ρ : ℂ) * ((ρ : ℂ) - 1)))
    (g := fun _ : Zall => (0 : ℂ))
    (bound := fun ρ : Zall => C * hw (ρ : ℂ))
    (summable_hw.mul_left C) hconv hdom
  simpa using hlim

/-- Integral of a single zero summand against `u^{-2}`. -/
private lemma integral_zterm_div_sq_k7q2 (ρ : Zall) (x : ℝ) (hx : 1 < x) :
    (∫ u : ℝ in (1 : ℝ)..x, zterm u (ρ : ℂ) / ((u : ℂ) ^ 2)) =
      (analyticOrderNatAt riemannZeta (ρ : ℂ) : ℂ) / ((ρ : ℂ) * ((ρ : ℂ) + 1)) *
        (((x : ℂ) ^ ((ρ : ℂ) - 1) - 1) / ((ρ : ℂ) - 1)) := by
  have hmem : (ρ : ℂ) ∈ {z : ℂ | riemannZeta z = 0 ∧ 0 < z.re ∧ z.re < 1} :=
    Zall_eq_loc_k7q2 ▸ ρ.2
  obtain ⟨hz, hre0, hre1⟩ := hmem
  have hz0 : (ρ : ℂ) ≠ 0 := by
    intro h; have := congr_arg Complex.re h; simp at this; linarith
  have hzp1 : (ρ : ℂ) + 1 ≠ 0 := by
    intro h; have := congr_arg Complex.re h; simp at this; linarith
  have hzm1 : (ρ : ℂ) - 1 ≠ 0 := by
    intro h; have := congr_arg Complex.re h; simp at this; linarith
  have hcongr : ∀ u ∈ Set.uIoc (1 : ℝ) x,
      zterm u (ρ : ℂ) / ((u : ℂ) ^ 2) =
        ((analyticOrderNatAt riemannZeta (ρ : ℂ) : ℂ) / ((ρ : ℂ) * ((ρ : ℂ) + 1))) *
          ((u : ℂ) ^ ((ρ : ℂ) - 2)) := by
    intro u hu
    rw [Set.uIoc_of_le hx.le] at hu
    have hu0 : (u : ℝ) ≠ 0 := by linarith [hu.1]
    have huC : (u : ℂ) ≠ 0 := by exact_mod_cast hu0
    have hpow : (u : ℂ) ^ (ρ : ℂ) / ((u : ℂ) ^ 2) = (u : ℂ) ^ ((ρ : ℂ) - 2) := by
      have h2 : (2 : ℂ) = ((2 : ℕ) : ℂ) := by norm_num
      rw [← Complex.cpow_natCast (u : ℂ) 2, h2,
        ← Complex.cpow_sub (ρ : ℂ) ((2 : ℕ) : ℂ) huC]
    calc zterm u (ρ : ℂ) / ((u : ℂ) ^ 2)
        = ((analyticOrderNatAt riemannZeta (ρ : ℂ) : ℂ) / ((ρ : ℂ) * ((ρ : ℂ) + 1))) *
            ((u : ℂ) ^ (ρ : ℂ) / ((u : ℂ) ^ 2)) := by
          unfold zterm
          field_simp [huC, mul_ne_zero hz0 hzp1]
      _ = _ := by rw [hpow]
  rw [intervalIntegral.integral_congr_ae (Filter.Eventually.of_forall hcongr),
    intervalIntegral.integral_const_mul]
  have hint := integral_cpow (a := (1 : ℝ)) (b := x) (r := (ρ : ℂ) - 2) (by
    right
    constructor
    · intro h
      have := congr_arg Complex.re h
      simp at this
      linarith
    · rw [Set.uIcc_of_le hx.le]
      intro h0
      have := h0.1
      norm_num at this)
  rw [hint]
  have hsub : (ρ : ℂ) - 2 + 1 = (ρ : ℂ) - 1 := by ring
  rw [hsub, Complex.ofReal_one, Complex.one_cpow]

/-- Integral of a single trivial-zero summand against `u^{-2}`. -/
private lemma integral_triv_div_sq_k7q2 (n : ℕ) (x : ℝ) (hx : 1 < x) :
    (∫ u : ℝ in (1 : ℝ)..x, (tterm u n).re / u ^ 2) =
      (1 / ((2 * (n : ℝ) + 2) * (2 * (n : ℝ) + 1))) *
        ((1 - x ^ (-(2 * (n : ℝ) + 3))) / (2 * (n : ℝ) + 3)) := by
  have hcongr : ∀ u ∈ Set.uIoc (1 : ℝ) x,
      (tterm u n).re / u ^ 2 =
        (1 / ((2 * (n : ℝ) + 2) * (2 * (n : ℝ) + 1))) * u ^ (-(2 * (n : ℝ) + 4)) := by
    intro u hu
    rw [Set.uIoc_of_le hx.le] at hu
    have hu0 : 0 < u := by linarith [hu.1]
    rw [tterm_re_k7q2 u hu0 n]
    have hpow : u ^ (-2 * ((n : ℝ) + 1)) / u ^ 2 = u ^ (-(2 * (n : ℝ) + 4)) := by
      rw [show (-2 * ((n : ℝ) + 1)) = (-(2 * (n : ℝ) + 4)) + 2 by ring,
        Real.rpow_add hu0, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      field_simp [pow_ne_zero 2 (ne_of_gt hu0)]
    calc (u ^ (-2 * ((n : ℝ) + 1)) / ((2 * (n : ℝ) + 2) * (2 * (n : ℝ) + 1))) / u ^ 2
        = (1 / ((2 * (n : ℝ) + 2) * (2 * (n : ℝ) + 1))) *
            (u ^ (-2 * ((n : ℝ) + 1)) / u ^ 2) := by
          field_simp [pow_ne_zero 2 (ne_of_gt hu0)]
      _ = _ := by rw [hpow]
  rw [intervalIntegral.integral_congr_ae (Filter.Eventually.of_forall hcongr),
    intervalIntegral.integral_const_mul]
  have hint := integral_rpow (a := (1 : ℝ)) (b := x) (r := -(2 * (n : ℝ) + 4)) (by
    right
    constructor
    · intro h
      have : (n : ℝ) = -3 / 2 := by linarith
      have : (n : ℝ) ≥ 0 := Nat.cast_nonneg n
      linarith
    · rw [Set.uIcc_of_le hx.le]
      intro h0
      have := h0.1
      norm_num at this)
  rw [hint]
  have hsimp : -(2 * (n : ℝ) + 4) + 1 = -(2 * (n : ℝ) + 3) := by ring
  rw [hsimp, Real.one_rpow]
  have hden : (2 * (n : ℝ) + 3) ≠ 0 := by positivity
  field_simp [hden]
  ring


/-- Pointwise bound for the real part of a zero summand divided by `u²`. -/
private lemma zterm_re_div_sq_le_k7q2 (ρ : Zall) {u : ℝ} (hu : 1 < u) :
    ‖(zterm u (ρ : ℂ)).re / u ^ 2‖ ≤ hw (ρ : ℂ) := by
  have hmem : (ρ : ℂ) ∈ {z : ℂ | riemannZeta z = 0 ∧ 0 < z.re ∧ z.re < 1} :=
    Zall_eq_loc_k7q2 ▸ ρ.2
  obtain ⟨hz, hre0, hre1⟩ := hmem
  have hu0 : 0 < u := by linarith
  have hzpos : 0 < ‖(ρ : ℂ)‖ := by
    by_contra h
    push_neg at h
    have h0 : ‖(ρ : ℂ)‖ = 0 := le_antisymm h (norm_nonneg _)
    have hz0 : (ρ : ℂ) = 0 := norm_eq_zero.mp h0
    have := congr_arg Complex.re hz0; simp at this; linarith
  have hppos : 0 < ‖(ρ : ℂ) + 1‖ := by
    by_contra h
    push_neg at h
    have h0 : ‖(ρ : ℂ) + 1‖ = 0 := le_antisymm h (norm_nonneg _)
    have hz0 : (ρ : ℂ) + 1 = 0 := norm_eq_zero.mp h0
    have := congr_arg Complex.re hz0; simp at this; linarith
  have hdenpos : 0 < ‖(ρ : ℂ)‖ * ‖(ρ : ℂ) + 1‖ := mul_pos hzpos hppos
  rw [Real.norm_eq_abs, abs_div, abs_of_pos (by positivity : (0 : ℝ) < u ^ 2)]
  have h1 : |(zterm u (ρ : ℂ)).re| ≤ ‖zterm u (ρ : ℂ)‖ := Complex.abs_re_le_norm _
  refine (div_le_div_of_nonneg_right h1 (by positivity)).trans ?_
  unfold zterm hw
  rw [norm_mul, norm_div, Complex.norm_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hu0,
    norm_mul]
  have hm0 : 0 ≤ (analyticOrderNatAt riemannZeta (ρ : ℂ) : ℝ) := Nat.cast_nonneg _
  have hup : u ^ (ρ : ℂ).re / u ^ 2 ≤ 1 := by
    rw [div_le_one (by positivity)]
    calc u ^ (ρ : ℂ).re ≤ u ^ (2 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hu.le (by linarith)
      _ = u ^ 2 := Real.rpow_natCast u 2
  have heq : (analyticOrderNatAt riemannZeta (ρ : ℂ) : ℝ) *
        (u ^ (ρ : ℂ).re / (‖(ρ : ℂ)‖ * ‖(ρ : ℂ) + 1‖)) / u ^ 2 =
      ((analyticOrderNatAt riemannZeta (ρ : ℂ) : ℝ) * (u ^ (ρ : ℂ).re / u ^ 2)) /
        (‖(ρ : ℂ)‖ * ‖(ρ : ℂ) + 1‖) := by
    field_simp [hdenpos.ne', (pow_pos hu0 2).ne']
  rw [heq]
  exact div_le_div_of_nonneg_right (mul_le_of_le_one_right hm0 hup) hdenpos.le

/-- Real integral of a single zero summand against `u^{-2}`. -/
private lemma integral_zterm_re_div_sq_k7q2 (ρ : Zall) (x : ℝ) (hx : 1 < x) :
    (∫ u : ℝ in (1 : ℝ)..x, (zterm u (ρ : ℂ)).re / u ^ 2) =
      ((analyticOrderNatAt riemannZeta (ρ : ℂ) : ℂ) / ((ρ : ℂ) * ((ρ : ℂ) + 1)) *
        (((x : ℂ) ^ ((ρ : ℂ) - 1) - 1) / ((ρ : ℂ) - 1))).re := by
  have hmem : (ρ : ℂ) ∈ {z : ℂ | riemannZeta z = 0 ∧ 0 < z.re ∧ z.re < 1} :=
    Zall_eq_loc_k7q2 ▸ ρ.2
  obtain ⟨hz, hre0, hre1⟩ := hmem
  have hcont : ContinuousOn (fun u : ℝ => zterm u (ρ : ℂ) / ((u : ℂ) ^ 2))
      (uIcc (1 : ℝ) x) := by
    have hcp : ContinuousOn (fun u : ℝ => (u : ℂ) ^ (ρ : ℂ)) (uIcc (1 : ℝ) x) :=
      (Complex.continuous_ofReal_cpow_const hre0).continuousOn
    have hnum : ContinuousOn (fun u : ℝ => zterm u (ρ : ℂ)) (uIcc (1 : ℝ) x) := by
      unfold zterm
      exact continuousOn_const.mul (hcp.div_const _)
    have hden : ContinuousOn (fun u : ℝ => (u : ℂ) ^ 2) (uIcc (1 : ℝ) x) := by fun_prop
    have hnz : ∀ u ∈ uIcc (1 : ℝ) x, (u : ℂ) ^ 2 ≠ 0 := by
      intro u hu
      rw [uIcc_of_le hx.le] at hu
      have hu0 : (u : ℂ) ≠ 0 := by
        exact_mod_cast (ne_of_gt (by linarith [hu.1] : (0 : ℝ) < u))
      exact pow_ne_zero 2 hu0
    exact hnum.div hden hnz
  have hI : IntervalIntegrable (fun u : ℝ => zterm u (ρ : ℂ) / ((u : ℂ) ^ 2)) volume 1 x :=
    hcont.intervalIntegrable
  have hcongr : ∀ u ∈ Set.uIoc (1 : ℝ) x, (zterm u (ρ : ℂ)).re / u ^ 2 =
      (zterm u (ρ : ℂ) / ((u : ℂ) ^ 2)).re := by
    intro u hu
    have hsq : ((u : ℂ) ^ 2) = ((u ^ 2 : ℝ) : ℂ) := by push_cast; ring
    rw [hsq, Complex.div_ofReal_re]
  have hre_int : (∫ u in (1 : ℝ)..x, (zterm u (ρ : ℂ) / ((u : ℂ) ^ 2)).re) =
      (∫ u in (1 : ℝ)..x, zterm u (ρ : ℂ) / ((u : ℂ) ^ 2)).re := by
    simpa [RCLike.re_to_complex] using intervalIntegral.intervalIntegral_re hI
  rw [intervalIntegral.integral_congr_ae (Filter.Eventually.of_forall hcongr), hre_int]
  exact congrArg Complex.re (integral_zterm_div_sq_k7q2 ρ x hx)

/-- Summability of the integrated zero-summands series. -/
private lemma summable_integral_zterm_Zall_k7q2 (x : ℝ) (hx : 1 ≤ x) :
    Summable (fun ρ : Zall =>
      (analyticOrderNatAt riemannZeta (ρ : ℂ) : ℂ) / ((ρ : ℂ) * ((ρ : ℂ) + 1)) *
        (((x : ℂ) ^ ((ρ : ℂ) - 1) - 1) / ((ρ : ℂ) - 1))) := by
  have hx0 : 0 < x := by linarith
  have hK1 : Summable (fun ρ : Zall =>
      (analyticOrderNatAt riemannZeta (ρ : ℂ) : ℂ) * (x : ℂ) ^ ((ρ : ℂ) - 1) /
        ((ρ : ℂ) * ((ρ : ℂ) - 1) * ((ρ : ℂ) + 1))) := by
    refine Summable.of_norm_bounded (summable_zeroTerm_Zall_k7q2 x hx).norm (fun ρ => ?_)
    have hmem : (ρ : ℂ) ∈ {z : ℂ | riemannZeta z = 0 ∧ 0 < z.re ∧ z.re < 1} :=
      Zall_eq_loc_k7q2 ▸ ρ.2
    obtain ⟨hz, hre0, hre1⟩ := hmem
    have hppos : 1 ≤ ‖(ρ : ℂ) + 1‖ := by
      have hre : 1 < ((ρ : ℂ) + 1).re := by simp; linarith
      calc (1 : ℝ) ≤ |((ρ : ℂ) + 1).re| := by
            rw [abs_of_pos (by linarith)]; linarith
        _ ≤ ‖(ρ : ℂ) + 1‖ := Complex.abs_re_le_norm _
    have hdenNorm : ‖(ρ : ℂ) * ((ρ : ℂ) - 1) * ((ρ : ℂ) + 1)‖ =
        ‖(ρ : ℂ) * ((ρ : ℂ) - 1)‖ * ‖(ρ : ℂ) + 1‖ :=
      norm_mul ((ρ : ℂ) * ((ρ : ℂ) - 1)) ((ρ : ℂ) + 1)
    calc ‖(analyticOrderNatAt riemannZeta (ρ : ℂ) : ℂ) * (x : ℂ) ^ ((ρ : ℂ) - 1) /
          ((ρ : ℂ) * ((ρ : ℂ) - 1) * ((ρ : ℂ) + 1))‖
        = ‖(analyticOrderNatAt riemannZeta (ρ : ℂ) : ℂ) * (x : ℂ) ^ ((ρ : ℂ) - 1)‖ /
            (‖(ρ : ℂ) * ((ρ : ℂ) - 1)‖ * ‖(ρ : ℂ) + 1‖) := by
          rw [norm_div, hdenNorm]
      _ = ‖(analyticOrderNatAt riemannZeta (ρ : ℂ) : ℂ) * (x : ℂ) ^ ((ρ : ℂ) - 1) /
            ((ρ : ℂ) * ((ρ : ℂ) - 1))‖ / ‖(ρ : ℂ) + 1‖ := by
          rw [norm_div, div_div]
      _ ≤ ‖(analyticOrderNatAt riemannZeta (ρ : ℂ) : ℂ) * (x : ℂ) ^ ((ρ : ℂ) - 1) /
            ((ρ : ℂ) * ((ρ : ℂ) - 1))‖ :=
          div_le_self (norm_nonneg _) hppos
  have hK2 : Summable (fun ρ : Zall =>
      (analyticOrderNatAt riemannZeta (ρ : ℂ) : ℂ) /
        ((ρ : ℂ) * ((ρ : ℂ) + 1) * ((ρ : ℂ) - 1))) := by
    have h := summable_const_zeroTerm_Zall_k7q2.div_const 2
    refine h.congr (fun ρ => ?_)
    ring
  have hK := hK1.sub hK2
  refine hK.congr (fun ρ => ?_)
  have hzm1 : (ρ : ℂ) - 1 ≠ 0 := by
    have hmem : (ρ : ℂ) ∈ {z : ℂ | riemannZeta z = 0 ∧ 0 < z.re ∧ z.re < 1} :=
      Zall_eq_loc_k7q2 ▸ ρ.2
    intro h; have := congr_arg Complex.re h; simp at this; linarith [hmem.2.2]
  have hzp1 : (ρ : ℂ) + 1 ≠ 0 := by
    have hmem : (ρ : ℂ) ∈ {z : ℂ | riemannZeta z = 0 ∧ 0 < z.re ∧ z.re < 1} :=
      Zall_eq_loc_k7q2 ▸ ρ.2
    intro h; have := congr_arg Complex.re h; simp at this; linarith [hmem.2.1]
  have hz0 : (ρ : ℂ) ≠ 0 := by
    have hmem : (ρ : ℂ) ∈ {z : ℂ | riemannZeta z = 0 ∧ 0 < z.re ∧ z.re < 1} :=
      Zall_eq_loc_k7q2 ▸ ρ.2
    intro h; have := congr_arg Complex.re h; simp at this; linarith [hmem.2.1]
  field_simp [hzm1, hzp1, hz0]

/-- Integral of the real zero sum divided by `u²`. -/
private theorem integral_Zre_div_sq_k7q2 (x : ℝ) (hx : 1 < x) :
    (∫ u in (1 : ℝ)..x, (∑' ρ : Zall, zterm u (ρ : ℂ)).re / u ^ 2) =
      (∑' ρ : Zall,
        (analyticOrderNatAt riemannZeta (ρ : ℂ) : ℂ) / ((ρ : ℂ) * ((ρ : ℂ) + 1)) *
          (((x : ℂ) ^ ((ρ : ℂ) - 1) - 1) / ((ρ : ℂ) - 1))).re := by
  haveI : Countable Zall := Zall_countable_loc_k7q2.to_subtype
  rw [intervalIntegral.integral_of_le hx.le]
  have hpt : ∀ u ∈ Set.Ioc (1 : ℝ) x,
      (∑' ρ : Zall, zterm u (ρ : ℂ)).re / u ^ 2 =
        ∑' ρ : Zall, (zterm u (ρ : ℂ)).re / u ^ 2 := by
    intro u hu
    have hu0 : 0 < u := by linarith [hu.1]
    rw [Complex.re_tsum (summable_zterm hu0)]
    rw [← tsum_div_const]
  rw [setIntegral_congr_fun measurableSet_Ioc hpt]
  have hF_int : ∀ ρ : Zall, IntegrableOn (fun u : ℝ => (zterm u (ρ : ℂ)).re / u ^ 2)
      (Set.Ioc 1 x) := by
    intro ρ
    have hmem : (ρ : ℂ) ∈ {z : ℂ | riemannZeta z = 0 ∧ 0 < z.re ∧ z.re < 1} :=
      Zall_eq_loc_k7q2 ▸ ρ.2
    obtain ⟨hz, hre0, hre1⟩ := hmem
    have hcont : ContinuousOn (fun u : ℝ => (zterm u (ρ : ℂ)).re / u ^ 2) (Set.Ioc 1 x) := by
      have hc1 : Continuous (fun u : ℝ => zterm u (ρ : ℂ)) := by
        unfold zterm
        exact continuous_const.mul ((Complex.continuous_ofReal_cpow_const hre0).div_const _)
      have hc2 : Continuous (fun u : ℝ => (zterm u (ρ : ℂ)).re) := Complex.continuous_re.comp hc1
      refine hc2.continuousOn.div (continuousOn_id.pow 2) ?_
      intro u hu
      exact pow_ne_zero 2 (by linarith [hu.1])
    have hfin : volume (Set.Ioc (1 : ℝ) x) < ⊤ := by
      rw [Real.volume_Ioc]; exact ENNReal.ofReal_lt_top
    refine IntegrableOn.of_bound hfin
      (hcont.aestronglyMeasurable measurableSet_Ioc) (hw (ρ : ℂ)) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
    exact zterm_re_div_sq_le_k7q2 ρ hu.1
  have hF_sum : Summable (fun ρ : Zall => ∫ u in Set.Ioc (1 : ℝ) x,
      ‖(zterm u (ρ : ℂ)).re / u ^ 2‖) := by
    refine Summable.of_nonneg_of_le (fun ρ => integral_nonneg (fun u => norm_nonneg _))
      (fun ρ => ?_) (summable_hw.mul_left (x - 1))
    calc ∫ u in Set.Ioc (1 : ℝ) x, ‖(zterm u (ρ : ℂ)).re / u ^ 2‖
        ≤ ∫ u in Set.Ioc (1 : ℝ) x, hw (ρ : ℂ) := by
          refine setIntegral_mono_ae_restrict (hF_int ρ).norm (integrableOn_const (by
            rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top)) ?_
          filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
          exact zterm_re_div_sq_le_k7q2 ρ hu.1
      _ = (x - 1) * hw (ρ : ℂ) := by
          rw [setIntegral_const, Real.volume_real_Ioc_of_le hx.le, smul_eq_mul]
  have hswap := MeasureTheory.integral_tsum_of_summable_integral_norm
    (μ := volume.restrict (Set.Ioc (1 : ℝ) x))
    (F := fun ρ : Zall => fun u : ℝ => (zterm u (ρ : ℂ)).re / u ^ 2)
    hF_int hF_sum
  rw [← hswap]
  have hterm : ∀ ρ : Zall,
      (∫ u in Set.Ioc (1 : ℝ) x, (zterm u (ρ : ℂ)).re / u ^ 2) =
        ((analyticOrderNatAt riemannZeta (ρ : ℂ) : ℂ) / ((ρ : ℂ) * ((ρ : ℂ) + 1)) *
          (((x : ℂ) ^ ((ρ : ℂ) - 1) - 1) / ((ρ : ℂ) - 1))).re := by
    intro ρ
    rw [← intervalIntegral.integral_of_le hx.le]
    exact integral_zterm_re_div_sq_k7q2 ρ x hx
  rw [tsum_congr hterm]
  exact (Complex.re_tsum (summable_integral_zterm_Zall_k7q2 x hx.le)).symm


/-- Bound for a trivial-zero summand divided by `u²`. -/
private lemma triv_term_norm_le_k7q2 (n : ℕ) {u : ℝ} (hu : 1 < u) :
    ‖u ^ (-2 * ((n : ℝ) + 1)) / ((2 * (n : ℝ) + 2) * (2 * (n : ℝ) + 1)) / u ^ 2‖ ≤
      1 / ((2 * (n : ℝ) + 2) * (2 * (n : ℝ) + 1)) := by
  have hu0 : 0 < u := by linarith
  have hle : u ^ (-2 * ((n : ℝ) + 1)) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos hu.le (by
      have := Nat.cast_nonneg (α := ℝ) n; linarith)
  have hden : 0 < (2 * (n : ℝ) + 2) * (2 * (n : ℝ) + 1) := by positivity
  have hden2 : 0 < u ^ 2 := by positivity
  have hle2 : u ^ (-2 * ((n : ℝ) + 1)) / u ^ 2 ≤ 1 := by
    rw [div_le_one hden2]
    exact hle.trans (by nlinarith [hu])
  rw [Real.norm_eq_abs,
    abs_of_nonneg (by positivity :
      0 ≤ u ^ (-2 * ((n : ℝ) + 1)) / ((2 * (n : ℝ) + 2) * (2 * (n : ℝ) + 1)) / u ^ 2)]
  calc u ^ (-2 * ((n : ℝ) + 1)) / ((2 * (n : ℝ) + 2) * (2 * (n : ℝ) + 1)) / u ^ 2
      = (u ^ (-2 * ((n : ℝ) + 1)) / u ^ 2) /
          ((2 * (n : ℝ) + 2) * (2 * (n : ℝ) + 1)) := by
        field_simp [hden.ne', hden2.ne']
    _ ≤ 1 / ((2 * (n : ℝ) + 2) * (2 * (n : ℝ) + 1)) :=
        div_le_div_of_nonneg_right hle2 hden.le

private lemma summable_one_div_nat_add_sq_k7q2 :
    Summable (fun n : ℕ => 1 / ((n : ℝ) + 1) ^ 2) := by
  have := (summable_nat_add_iff 1).mpr (Real.summable_one_div_nat_pow.mpr one_lt_two)
  simpa using this

private lemma summable_of_inv_sq_bound_k7q2 {f : ℕ → ℝ} {C : ℝ} (hC : 0 ≤ C)
    (hf : ∀ n, |f n| ≤ C / ((n : ℝ) + 1) ^ 2) : Summable f := by
  refine Summable.of_norm_bounded (summable_one_div_nat_add_sq_k7q2.mul_left C) (fun n => ?_)
  rw [Real.norm_eq_abs]
  simpa [div_eq_mul_inv] using hf n

/-- Integral of the real trivial-zero series divided by `u²`. -/
private theorem integral_Tre_div_sq_k7q2 (x : ℝ) (hx : 1 < x) :
    (∫ u in (1 : ℝ)..x,
      (∑' n : ℕ, u ^ (-2 * ((n : ℝ) + 1)) /
        ((2 * (n : ℝ) + 2) * (2 * (n : ℝ) + 1))) / u ^ 2) =
      ∑' n : ℕ, (1 / ((2 * (n : ℝ) + 2) * (2 * (n : ℝ) + 1))) *
        ((1 - x ^ (-(2 * (n : ℝ) + 3))) / (2 * (n : ℝ) + 3)) := by
  rw [intervalIntegral.integral_of_le hx.le]
  have hpt : ∀ u ∈ Set.Ioc (1 : ℝ) x,
      (∑' n : ℕ, u ^ (-2 * ((n : ℝ) + 1)) /
        ((2 * (n : ℝ) + 2) * (2 * (n : ℝ) + 1))) / u ^ 2 =
        ∑' n : ℕ, u ^ (-2 * ((n : ℝ) + 1)) /
          ((2 * (n : ℝ) + 2) * (2 * (n : ℝ) + 1)) / u ^ 2 := by
    intro u hu
    rw [← tsum_div_const]
  rw [setIntegral_congr_fun measurableSet_Ioc hpt]
  have hF_int : ∀ n : ℕ, IntegrableOn (fun u : ℝ =>
      u ^ (-2 * ((n : ℝ) + 1)) /
        ((2 * (n : ℝ) + 2) * (2 * (n : ℝ) + 1)) / u ^ 2) (Set.Ioc 1 x) := by
    intro n
    have hcont : ContinuousOn (fun u : ℝ =>
        u ^ (-2 * ((n : ℝ) + 1)) /
          ((2 * (n : ℝ) + 2) * (2 * (n : ℝ) + 1)) / u ^ 2) (Set.Ioc 1 x) := by
      have h1 : ContinuousOn (fun u : ℝ => u ^ (-2 * ((n : ℝ) + 1))) (Set.Ioc 1 x) := by
        refine continuousOn_id.rpow_const ?_
        intro u hu
        exact Or.inl (ne_of_gt (by linarith [hu.1] : (0 : ℝ) < u))
      refine ((h1.div_const _).div (continuousOn_id.pow 2) ?_)
      intro u hu
      exact pow_ne_zero 2 (by linarith [hu.1])
    have hfin : volume (Set.Ioc (1 : ℝ) x) < ⊤ := by
      rw [Real.volume_Ioc]; exact ENNReal.ofReal_lt_top
    refine IntegrableOn.of_bound hfin
      (hcont.aestronglyMeasurable measurableSet_Ioc)
      (1 / ((2 * (n : ℝ) + 2) * (2 * (n : ℝ) + 1))) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
    exact triv_term_norm_le_k7q2 n hu.1
  have hF_sum : Summable (fun n : ℕ => ∫ u in Set.Ioc (1 : ℝ) x,
      ‖u ^ (-2 * ((n : ℝ) + 1)) /
        ((2 * (n : ℝ) + 2) * (2 * (n : ℝ) + 1)) / u ^ 2‖) := by
    refine Summable.of_nonneg_of_le (fun n => integral_nonneg (fun u => norm_nonneg _))
      (fun n => ?_) (summable_one_div_nat_add_sq_k7q2.mul_left (x - 1))
    calc ∫ u in Set.Ioc (1 : ℝ) x, ‖u ^ (-2 * ((n : ℝ) + 1)) /
          ((2 * (n : ℝ) + 2) * (2 * (n : ℝ) + 1)) / u ^ 2‖
        ≤ ∫ u in Set.Ioc (1 : ℝ) x, 1 / ((2 * (n : ℝ) + 2) * (2 * (n : ℝ) + 1)) := by
          refine setIntegral_mono_ae_restrict (hF_int n).norm (integrableOn_const (by
            rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top)) ?_
          filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
          exact triv_term_norm_le_k7q2 n hu.1
      _ = (x - 1) * (1 / ((2 * (n : ℝ) + 2) * (2 * (n : ℝ) + 1))) := by
          rw [setIntegral_const, Real.volume_real_Ioc_of_le hx.le, smul_eq_mul]
      _ ≤ (x - 1) * (1 / ((n : ℝ) + 1) ^ 2) := by
          apply mul_le_mul_of_nonneg_left _ (by linarith)
          apply one_div_le_one_div_of_le (by positivity)
          nlinarith [Nat.cast_nonneg (α := ℝ) n]
  have hswap := MeasureTheory.integral_tsum_of_summable_integral_norm
    (μ := volume.restrict (Set.Ioc (1 : ℝ) x))
    (F := fun n : ℕ => fun u : ℝ => u ^ (-2 * ((n : ℝ) + 1)) /
      ((2 * (n : ℝ) + 2) * (2 * (n : ℝ) + 1)) / u ^ 2)
    hF_int hF_sum
  rw [← hswap]
  have hterm : ∀ n : ℕ, (∫ u in Set.Ioc (1 : ℝ) x,
      u ^ (-2 * ((n : ℝ) + 1)) /
        ((2 * (n : ℝ) + 2) * (2 * (n : ℝ) + 1)) / u ^ 2) =
      (1 / ((2 * (n : ℝ) + 2) * (2 * (n : ℝ) + 1))) *
        ((1 - x ^ (-(2 * (n : ℝ) + 3))) / (2 * (n : ℝ) + 3)) := by
    intro n
    rw [← intervalIntegral.integral_of_le hx.le]
    rw [show (∫ u in (1 : ℝ)..x, u ^ (-2 * ((n : ℝ) + 1)) /
          ((2 * (n : ℝ) + 2) * (2 * (n : ℝ) + 1)) / u ^ 2) =
        ∫ u in (1 : ℝ)..x, (tterm u n).re / u ^ 2 by
      refine intervalIntegral.integral_congr (fun u hu => ?_)
      rw [Set.uIcc_of_le hx.le] at hu
      rw [tterm_re_k7q2 u (by linarith [hu.1]) n]]
    exact integral_triv_div_sq_k7q2 n x hx
  exact tsum_congr hterm

/-- The elementary trivial-zero combination in integrated form. -/
private theorem lawTriv_eq_k7q2 (x : ℝ) (hx : 1 < x) :
    (∑' n : ℕ, x ^ (-2 * ((n : ℝ) + 1)) /
        ((2 * (n : ℝ) + 2) * (2 * (n : ℝ) + 1))) / x
      + 2 * (∑' n : ℕ, (1 / ((2 * (n : ℝ) + 2) * (2 * (n : ℝ) + 1))) *
          ((1 - x ^ (-(2 * (n : ℝ) + 3))) / (2 * (n : ℝ) + 3)))
    = (∑' n : ℕ, 2 / (((2 * (n : ℝ) + 2) * (2 * (n : ℝ) + 1)) * (2 * (n : ℝ) + 3)))
      + (∑' n : ℕ, x ^ (-(2 * (n : ℝ) + 3)) /
          ((2 * (n : ℝ) + 2) * (2 * (n : ℝ) + 3))) := by
  have hx0 : 0 < x := by linarith
  have hx1 : 1 ≤ x := hx.le
  have hpow_le : ∀ n : ℕ, |x ^ (-(2 * (n : ℝ) + 3))| ≤ 1 := by
    intro n
    rw [abs_of_nonneg (Real.rpow_nonneg hx0.le _)]
    exact Real.rpow_le_one_of_one_le_of_nonpos hx1 (by
      have := Nat.cast_nonneg (α := ℝ) n; linarith)
  have hpow_le2 : ∀ n : ℕ, |x ^ (-2 * ((n : ℝ) + 1))| ≤ 1 := by
    intro n
    rw [abs_of_nonneg (Real.rpow_nonneg hx0.le _)]
    exact Real.rpow_le_one_of_one_le_of_nonpos hx1 (by
      have := Nat.cast_nonneg (α := ℝ) n; linarith)
  have hden_ge : ∀ n : ℕ,
      ((n : ℝ) + 1) ^ 2 ≤ (2 * (n : ℝ) + 2) * (2 * (n : ℝ) + 1) := by
    intro n
    nlinarith [Nat.cast_nonneg (α := ℝ) n]
  have hden_ge2 : ∀ n : ℕ,
      ((n : ℝ) + 1) ^ 2 ≤ (2 * (n : ℝ) + 2) * (2 * (n : ℝ) + 3) := by
    intro n
    nlinarith [Nat.cast_nonneg (α := ℝ) n]
  have hden_ge3 : ∀ n : ℕ,
      ((n : ℝ) + 1) ^ 2 ≤ ((2 * (n : ℝ) + 2) * (2 * (n : ℝ) + 1)) * (2 * (n : ℝ) + 3) := by
    intro n
    have h := hden_ge n
    have hq : (1 : ℝ) ≤ 2 * (n : ℝ) + 3 := by
      have := Nat.cast_nonneg (α := ℝ) n; linarith
    calc ((n : ℝ) + 1) ^ 2 ≤ (2 * (n : ℝ) + 2) * (2 * (n : ℝ) + 1) := h
      _ = ((2 * (n : ℝ) + 2) * (2 * (n : ℝ) + 1)) * 1 := by ring
      _ ≤ ((2 * (n : ℝ) + 2) * (2 * (n : ℝ) + 1)) * (2 * (n : ℝ) + 3) := by gcongr
  have hsum_f : Summable (fun n : ℕ => (x ^ (-2 * ((n : ℝ) + 1)) /
      ((2 * (n : ℝ) + 2) * (2 * (n : ℝ) + 1))) / x) := by
    refine summable_of_inv_sq_bound_k7q2 (C := 1) (by norm_num) (fun n => ?_)
    have hD : 0 < (2 * (n : ℝ) + 2) * (2 * (n : ℝ) + 1) := by positivity
    have hden := hden_ge n
    have h1 : 0 ≤ x ^ (-2 * ((n : ℝ) + 1)) := Real.rpow_nonneg hx0.le _
    have hle : x ^ (-2 * ((n : ℝ) + 1)) ≤ 1 := by
      rw [← abs_of_nonneg h1]; exact hpow_le2 n
    have hxinv : 1 / x ≤ 1 := by rw [div_le_one hx0]; linarith
    rw [abs_div, abs_of_pos hx0,
      abs_of_nonneg (div_nonneg h1 hD.le), div_div]
    rw [div_le_div_iff₀ (by positivity : (0 : ℝ) < (2 * (n : ℝ) + 2) * (2 * (n : ℝ) + 1) * x)
      (by positivity : (0 : ℝ) < ((n : ℝ) + 1) ^ 2)]
    have h2 : x ^ (-2 * ((n : ℝ) + 1)) * ((n : ℝ) + 1) ^ 2 ≤ ((n : ℝ) + 1) ^ 2 := by
      calc x ^ (-2 * ((n : ℝ) + 1)) * ((n : ℝ) + 1) ^ 2
          ≤ 1 * ((n : ℝ) + 1) ^ 2 := mul_le_mul_of_nonneg_right hle (by positivity)
        _ = ((n : ℝ) + 1) ^ 2 := one_mul _
    have h3 : ((n : ℝ) + 1) ^ 2 ≤
        (2 * (n : ℝ) + 2) * (2 * (n : ℝ) + 1) * x := by
      calc ((n : ℝ) + 1) ^ 2 ≤ (2 * (n : ℝ) + 2) * (2 * (n : ℝ) + 1) := hden
        _ = ((2 * (n : ℝ) + 2) * (2 * (n : ℝ) + 1)) * 1 := by ring
        _ ≤ ((2 * (n : ℝ) + 2) * (2 * (n : ℝ) + 1)) * x :=
              mul_le_mul_of_nonneg_left hx1 hD.le
    simpa using le_trans h2 h3
  have hsum_g : Summable (fun n : ℕ => 2 * ((1 / ((2 * (n : ℝ) + 2) * (2 * (n : ℝ) + 1))) *
      ((1 - x ^ (-(2 * (n : ℝ) + 3))) / (2 * (n : ℝ) + 3)))) := by
    refine summable_of_inv_sq_bound_k7q2 (C := 2) (by norm_num) (fun n => ?_)
    have hq : 0 < 2 * (n : ℝ) + 3 := by positivity
    have hD : 0 < (2 * (n : ℝ) + 2) * (2 * (n : ℝ) + 1) := by positivity
    have hdiff : |1 - x ^ (-(2 * (n : ℝ) + 3))| ≤ 1 := by
      have h0 := Real.rpow_nonneg hx0.le (-(2 * (n : ℝ) + 3))
      have hb := abs_le.mp (hpow_le n)
      rw [abs_le]; constructor <;> linarith
    have h1D : |1 / ((2 * (n : ℝ) + 2) * (2 * (n : ℝ) + 1))| =
        1 / ((2 * (n : ℝ) + 2) * (2 * (n : ℝ) + 1)) := abs_of_pos (by positivity)
    have hY : |(1 - x ^ (-(2 * (n : ℝ) + 3))) / (2 * (n : ℝ) + 3)| =
        |1 - x ^ (-(2 * (n : ℝ) + 3))| / (2 * (n : ℝ) + 3) := by
      rw [abs_div, abs_of_pos hq]
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_mul, h1D, hY]
    have hden := hden_ge3 n
    have hstep : |1 - x ^ (-(2 * (n : ℝ) + 3))| / (2 * (n : ℝ) + 3) ≤
        1 / (2 * (n : ℝ) + 3) := by
      rw [div_le_div_iff₀ hq hq]
      nlinarith [hdiff, hq]
    calc 2 * (1 / ((2 * (n : ℝ) + 2) * (2 * (n : ℝ) + 1)) *
          (|1 - x ^ (-(2 * (n : ℝ) + 3))| / (2 * (n : ℝ) + 3)))
        ≤ 2 * (1 / ((2 * (n : ℝ) + 2) * (2 * (n : ℝ) + 1)) * (1 / (2 * (n : ℝ) + 3))) := by
          apply mul_le_mul_of_nonneg_left _ (by norm_num : (0 : ℝ) ≤ 2)
          exact mul_le_mul_of_nonneg_left hstep (by positivity)
      _ = 2 / (((2 * (n : ℝ) + 2) * (2 * (n : ℝ) + 1)) * (2 * (n : ℝ) + 3)) := by
          field_simp [hD.ne', hq.ne']; try ring
      _ ≤ 2 / ((n : ℝ) + 1) ^ 2 := by
          exact div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 2) (by positivity) hden
  have hsum_h : Summable (fun n : ℕ => 2 /
      (((2 * (n : ℝ) + 2) * (2 * (n : ℝ) + 1)) * (2 * (n : ℝ) + 3))) := by
    refine summable_of_inv_sq_bound_k7q2 (C := 2) (by norm_num) (fun n => ?_)
    have hDq : 0 < ((2 * (n : ℝ) + 2) * (2 * (n : ℝ) + 1)) * (2 * (n : ℝ) + 3) := by positivity
    rw [abs_of_nonneg (div_nonneg (by norm_num) hDq.le)]
    have hden := hden_ge3 n
    calc 2 / (((2 * (n : ℝ) + 2) * (2 * (n : ℝ) + 1)) * (2 * (n : ℝ) + 3))
        ≤ 2 / ((n : ℝ) + 1) ^ 2 := by
          gcongr
      _ = 2 / ((n : ℝ) + 1) ^ 2 := rfl
  have hsum_k : Summable (fun n : ℕ => x ^ (-(2 * (n : ℝ) + 3)) /
      ((2 * (n : ℝ) + 2) * (2 * (n : ℝ) + 3))) := by
    refine summable_of_inv_sq_bound_k7q2 (C := 1) (by norm_num) (fun n => ?_)
    have hq := Real.rpow_nonneg hx0.le (-(2 * (n : ℝ) + 3))
    have hDq : 0 < (2 * (n : ℝ) + 2) * (2 * (n : ℝ) + 3) := by positivity
    have hle : x ^ (-(2 * (n : ℝ) + 3)) ≤ 1 := by
      rw [← abs_of_nonneg hq]; exact hpow_le n
    rw [abs_of_nonneg (div_nonneg hq hDq.le)]
    have hden := hden_ge2 n
    calc x ^ (-(2 * (n : ℝ) + 3)) / ((2 * (n : ℝ) + 2) * (2 * (n : ℝ) + 3))
        ≤ 1 / ((2 * (n : ℝ) + 2) * (2 * (n : ℝ) + 3)) :=
          div_le_div_of_nonneg_right hle hDq.le
      _ ≤ 1 / ((n : ℝ) + 1) ^ 2 := by
          apply one_div_le_one_div_of_le (by positivity)
          exact hden
  have hLsum : (∑' n : ℕ, x ^ (-2 * ((n : ℝ) + 1)) /
        ((2 * (n : ℝ) + 2) * (2 * (n : ℝ) + 1))) / x
      + 2 * (∑' n : ℕ, (1 / ((2 * (n : ℝ) + 2) * (2 * (n : ℝ) + 1))) *
          ((1 - x ^ (-(2 * (n : ℝ) + 3))) / (2 * (n : ℝ) + 3))) =
      ∑' n : ℕ, ((x ^ (-2 * ((n : ℝ) + 1)) /
          ((2 * (n : ℝ) + 2) * (2 * (n : ℝ) + 1))) / x
        + 2 * ((1 / ((2 * (n : ℝ) + 2) * (2 * (n : ℝ) + 1))) *
          ((1 - x ^ (-(2 * (n : ℝ) + 3))) / (2 * (n : ℝ) + 3)))) := by
    rw [div_eq_mul_inv, ← tsum_mul_right, ← tsum_mul_left]
    exact (hsum_f.tsum_add hsum_g).symm
  have hRsum : (∑' n : ℕ, 2 / (((2 * (n : ℝ) + 2) * (2 * (n : ℝ) + 1)) * (2 * (n : ℝ) + 3)))
      + (∑' n : ℕ, x ^ (-(2 * (n : ℝ) + 3)) /
          ((2 * (n : ℝ) + 2) * (2 * (n : ℝ) + 3))) =
      ∑' n : ℕ, (2 / (((2 * (n : ℝ) + 2) * (2 * (n : ℝ) + 1)) * (2 * (n : ℝ) + 3))
        + x ^ (-(2 * (n : ℝ) + 3)) / ((2 * (n : ℝ) + 2) * (2 * (n : ℝ) + 3))) :=
    (hsum_h.tsum_add hsum_k).symm
  rw [hLsum, hRsum]
  refine tsum_congr (fun n => ?_)
  have hD : 0 < (2 * (n : ℝ) + 2) * (2 * (n : ℝ) + 1) := by positivity
  have hq : 0 < 2 * (n : ℝ) + 3 := by positivity
  have hxpow : x ^ (-2 * ((n : ℝ) + 1)) / x = x ^ (-(2 * (n : ℝ) + 3)) := by
    calc x ^ (-2 * ((n : ℝ) + 1)) / x
        = x ^ (-2 * ((n : ℝ) + 1)) / x ^ (1 : ℝ) := by rw [Real.rpow_one]
      _ = x ^ (-2 * ((n : ℝ) + 1) - 1) := by rw [← Real.rpow_sub hx0]
      _ = x ^ (-(2 * (n : ℝ) + 3)) := by congr 1; ring
  have hf : (x ^ (-2 * ((n : ℝ) + 1)) /
        ((2 * (n : ℝ) + 2) * (2 * (n : ℝ) + 1))) / x =
      x ^ (-(2 * (n : ℝ) + 3)) / ((2 * (n : ℝ) + 2) * (2 * (n : ℝ) + 1)) := by
    calc (x ^ (-2 * ((n : ℝ) + 1)) / ((2 * (n : ℝ) + 2) * (2 * (n : ℝ) + 1))) / x
        = (x ^ (-2 * ((n : ℝ) + 1)) / x) / ((2 * (n : ℝ) + 2) * (2 * (n : ℝ) + 1)) := by
          field_simp [hD.ne']
      _ = _ := by rw [hxpow]
  rw [hf]
  field_simp [hD.ne', hq.ne']
  ring

/-- The tail trivial series tends to `0` at infinity. -/
private theorem tendsto_Ktail_zero_k7q2 :
    Tendsto (fun x : ℝ => ∑' n : ℕ, x ^ (-(2 * (n : ℝ) + 3)) /
      ((2 * (n : ℝ) + 2) * (2 * (n : ℝ) + 3))) atTop (𝓝 0) := by
  have hconv : ∀ n : ℕ, Tendsto (fun x : ℝ =>
      x ^ (-(2 * (n : ℝ) + 3)) /
        ((2 * (n : ℝ) + 2) * (2 * (n : ℝ) + 3))) atTop (𝓝 0) := by
    intro n
    have hq : 0 < 2 * (n : ℝ) + 3 := by positivity
    have hlim : Tendsto (fun x : ℝ => x ^ (-(2 * (n : ℝ) + 3))) atTop (𝓝 0) := by
      simpa using tendsto_rpow_neg_atTop (y := 2 * (n : ℝ) + 3) hq
    have hD : (2 * (n : ℝ) + 2) * (2 * (n : ℝ) + 3) ≠ 0 := by positivity
    simpa [div_eq_mul_inv] using
      hlim.mul_const (1 / ((2 * (n : ℝ) + 2) * (2 * (n : ℝ) + 3)))
  have hdom : ∀ᶠ x : ℝ in atTop, ∀ n : ℕ,
      ‖x ^ (-(2 * (n : ℝ) + 3)) /
        ((2 * (n : ℝ) + 2) * (2 * (n : ℝ) + 3))‖ ≤ 1 / ((n : ℝ) + 1) ^ 2 := by
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
    intro n
    have hx0 : (0 : ℝ) < x := by linarith
    have hD : 0 < (2 * (n : ℝ) + 2) * (2 * (n : ℝ) + 3) := by positivity
    rw [Real.norm_eq_abs, abs_div, abs_of_pos hD,
      abs_of_nonneg (Real.rpow_nonneg hx0.le _)]
    have hpow : x ^ (-(2 * (n : ℝ) + 3)) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos hx (by
        have := Nat.cast_nonneg (α := ℝ) n; linarith)
    have hden : ((n : ℝ) + 1) ^ 2 ≤ (2 * (n : ℝ) + 2) * (2 * (n : ℝ) + 3) := by
      nlinarith [Nat.cast_nonneg (α := ℝ) n]
    calc x ^ (-(2 * (n : ℝ) + 3)) / ((2 * (n : ℝ) + 2) * (2 * (n : ℝ) + 3))
        ≤ 1 / ((2 * (n : ℝ) + 2) * (2 * (n : ℝ) + 3)) :=
          div_le_div_of_nonneg_right hpow hD.le
      _ ≤ 1 / ((n : ℝ) + 1) ^ 2 := by
          apply one_div_le_one_div_of_le (by positivity)
          exact hden
  have hlim := tendsto_tsum_of_dominated_convergence
    (𝓕 := Filter.atTop)
    (f := fun (x : ℝ) (n : ℕ) => x ^ (-(2 * (n : ℝ) + 3)) /
      ((2 * (n : ℝ) + 2) * (2 * (n : ℝ) + 3)))
    (g := fun _ : ℕ => (0 : ℝ))
    (bound := fun n : ℕ => 1 / ((n : ℝ) + 1) ^ 2)
    summable_one_div_nat_add_sq_k7q2 hconv hdom
  simpa using hlim

/-- The logarithmic part of the remainder kernel integrated over `(x, ∞)`. -/
private theorem integral_log_one_sub_inv_sq_k7q2 (x : ℝ) (hx : 1 < x) :
    (∫ u in Set.Ioi x, Real.log (1 - 1 / u ^ 2) / u ^ 2) =
      -2 * ∑' n : ℕ, x ^ (-(2 * (n : ℝ) + 3)) /
        ((2 * (n : ℝ) + 2) * (2 * (n : ℝ) + 3)) := by
  have hx0 : 0 < x := by linarith
  have hpt : ∀ u ∈ Set.Ioi x,
      Real.log (1 - 1 / u ^ 2) / u ^ 2 =
        ∑' n : ℕ, -(1 / ((n : ℝ) + 1)) * u ^ (-(2 * (n : ℝ) + 4)) := by
    intro u hu
    have hu1 : 1 < u := hx.trans hu
    have hu0 : 0 < u := by linarith
    have hz : |1 / u ^ 2| < 1 := by
      rw [abs_of_pos (by positivity : (0 : ℝ) < 1 / u ^ 2), div_lt_one (by positivity)]
      nlinarith
    have hsum := Real.hasSum_pow_div_log_of_abs_lt_one hz
    have hlog : Real.log (1 - 1 / u ^ 2) =
        -∑' n : ℕ, (1 / u ^ 2) ^ (n + 1) / ((n : ℝ) + 1) := by
      have h := hsum.tsum_eq
      linarith
    rw [hlog, neg_div, ← tsum_div_const, ← tsum_neg]
    refine tsum_congr (fun n => ?_)
    have hA : (1 / u ^ 2) ^ (n + 1) / ((n : ℝ) + 1) / u ^ 2 =
        (1 / ((n : ℝ) + 1)) * (1 / u ^ (2 * (n + 1) + 2)) := by
      rw [one_div_pow, div_div, ← pow_mul]
      field_simp [pow_ne_zero (2 * (n + 1)) hu0.ne', pow_ne_zero 2 hu0.ne']
      ring
    have hB : u ^ (-(2 * (n : ℝ) + 4)) = 1 / u ^ (2 * (n + 1) + 2) := by
      rw [show -(2 * (n : ℝ) + 4) = -((2 * (n + 1) + 2 : ℕ) : ℝ) by push_cast; ring,
        Real.rpow_neg hu0.le, Real.rpow_natCast, one_div]
    rw [hA, hB]
    ring
  rw [setIntegral_congr_fun measurableSet_Ioi hpt]
  have hF_int : ∀ n : ℕ, IntegrableOn (fun u : ℝ =>
      -(1 / ((n : ℝ) + 1)) * u ^ (-(2 * (n : ℝ) + 4))) (Set.Ioi x) := by
    intro n
    have ha : -(2 * (n : ℝ) + 4) < -1 := by
      have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      linarith
    have h : IntegrableOn (fun u : ℝ => (-(1 / ((n : ℝ) + 1))) *
        u ^ (-(2 * (n : ℝ) + 4))) (Set.Ioi x) :=
      (integrableOn_Ioi_rpow_of_lt (a := -(2 * (n : ℝ) + 4)) (c := x) ha hx0).const_mul
        (-(1 / ((n : ℝ) + 1)))
    refine h.congr_fun (fun u hu => ?_) measurableSet_Ioi
    ring
  have hF_sum : Summable (fun n : ℕ => ∫ u in Set.Ioi x,
      ‖-(1 / ((n : ℝ) + 1)) * u ^ (-(2 * (n : ℝ) + 4))‖) := by
    refine Summable.of_nonneg_of_le (fun n => integral_nonneg fun u => norm_nonneg _)
      (fun n => ?_) summable_one_div_nat_add_sq_k7q2
    have ha : -(2 * (n : ℝ) + 4) < -1 := by
      have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      linarith
    have hconst : IntegrableOn (fun u : ℝ => (1 / ((n : ℝ) + 1)) *
        u ^ (-(2 * (n : ℝ) + 4))) (Set.Ioi x) :=
      (integrableOn_Ioi_rpow_of_lt (a := -(2 * (n : ℝ) + 4)) (c := x) ha hx0).const_mul _
    calc ∫ u in Set.Ioi x, ‖-(1 / ((n : ℝ) + 1)) * u ^ (-(2 * (n : ℝ) + 4))‖
        = ∫ u in Set.Ioi x, (1 / ((n : ℝ) + 1)) * u ^ (-(2 * (n : ℝ) + 4)) := by
          refine setIntegral_congr_fun measurableSet_Ioi (fun u hu => ?_)
          have hu' : x < u := hu
          have hu0 : 0 < u := by linarith
          rw [Real.norm_eq_abs, abs_mul, abs_neg, abs_of_pos (by positivity),
            abs_of_nonneg (Real.rpow_nonneg hu0.le _)]
      _ = (1 / ((n : ℝ) + 1)) * (x ^ (-(2 * (n : ℝ) + 3)) / (2 * (n : ℝ) + 3)) := by
          rw [integral_const_mul, integral_Ioi_rpow_of_lt ha hx0]
          rw [show -(2 * (n : ℝ) + 4) + 1 = -(2 * (n : ℝ) + 3) by ring]
          field_simp
          try ring
      _ ≤ 1 / ((n : ℝ) + 1) ^ 2 := by
          have hpow : x ^ (-(2 * (n : ℝ) + 3)) ≤ 1 :=
            Real.rpow_le_one_of_one_le_of_nonpos hx.le (by
              have := Nat.cast_nonneg (α := ℝ) n; linarith)
          have hq : (n : ℝ) + 1 ≤ 2 * (n : ℝ) + 3 := by
            have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
            linarith
          have hqpos : 0 < 2 * (n : ℝ) + 3 := by positivity
          calc (1 / ((n : ℝ) + 1)) * (x ^ (-(2 * (n : ℝ) + 3)) / (2 * (n : ℝ) + 3))
              ≤ (1 / ((n : ℝ) + 1)) * (1 / (2 * (n : ℝ) + 3)) := by
                gcongr
            _ ≤ (1 / ((n : ℝ) + 1)) * (1 / ((n : ℝ) + 1)) := by
                gcongr
            _ = 1 / ((n : ℝ) + 1) ^ 2 := by
                have hn1 : (n : ℝ) + 1 ≠ 0 := by positivity
                field_simp [hn1]
  have hswap := MeasureTheory.integral_tsum_of_summable_integral_norm
    (μ := volume.restrict (Set.Ioi x))
    (F := fun n : ℕ => fun u : ℝ =>
      -(1 / ((n : ℝ) + 1)) * u ^ (-(2 * (n : ℝ) + 4)))
    hF_int hF_sum
  rw [← hswap]
  have hterm : ∀ n : ℕ, (∫ u in Set.Ioi x,
      -(1 / ((n : ℝ) + 1)) * u ^ (-(2 * (n : ℝ) + 4))) =
      -2 * (x ^ (-(2 * (n : ℝ) + 3)) /
        ((2 * (n : ℝ) + 2) * (2 * (n : ℝ) + 3))) := by
    intro n
    have ha : -(2 * (n : ℝ) + 4) < -1 := by
      have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      linarith
    rw [integral_const_mul, integral_Ioi_rpow_of_lt ha hx0]
    rw [show -(2 * (n : ℝ) + 4) + 1 = -(2 * (n : ℝ) + 3) by ring]
    have h1 : (n : ℝ) + 1 ≠ 0 := by positivity
    have h2 : 2 * (n : ℝ) + 3 ≠ 0 := by positivity
    field_simp [h1, h2]
    try ring
  rw [tsum_congr hterm]
  rw [show (∑' n : ℕ, -2 * (x ^ (-(2 * (n : ℝ) + 3)) /
        ((2 * (n : ℝ) + 2) * (2 * (n : ℝ) + 3)))) =
      -2 * ∑' n : ℕ, x ^ (-(2 * (n : ℝ) + 3)) /
        ((2 * (n : ℝ) + 2) * (2 * (n : ℝ) + 3)) by
    rw [tsum_mul_left]]

/-- Integral of the elementary remainder kernel over `(x, ∞)`. -/
private theorem integral_remainderKernel_k7q2 (x : ℝ) (hx : 1 < x) :
    (∫ u in Set.Ioi x, remainderKernel u) =
      Real.log (2 * Real.pi) / x
        - ∑' n : ℕ, x ^ (-(2 * (n : ℝ) + 3)) /
          ((2 * (n : ℝ) + 2) * (2 * (n : ℝ) + 3)) := by
  have hx0 : 0 < x := by linarith
  have hbase := (inverse_square_tail x hx0)
  have hrem := remainder_integrable x hx
  have hg_int : IntegrableOn (fun u : ℝ => Real.log (1 - 1 / u ^ 2) / u ^ 2) (Set.Ioi x) := by
    have h2 := hbase.1.const_mul (Real.log (2 * Real.pi))
    have hsub : IntegrableOn (fun u : ℝ => remainderKernel u -
        Real.log (2 * Real.pi) * (1 / u ^ 2)) (Set.Ioi x) := hrem.sub h2
    have hmul : IntegrableOn (fun u : ℝ => 2 * (remainderKernel u -
        Real.log (2 * Real.pi) * (1 / u ^ 2))) (Set.Ioi x) := hsub.const_mul 2
    refine hmul.congr_fun (fun u hu => ?_) measurableSet_Ioi
    unfold remainderKernel
    have hu' : x < u := hu
    have hu0 : u ≠ 0 := by linarith
    field_simp [hu0]
    try ring
  have hEq : ∀ u ∈ Set.Ioi x, remainderKernel u =
      Real.log (2 * Real.pi) * (1 / u ^ 2) + (1 / 2) *
        (Real.log (1 - 1 / u ^ 2) / u ^ 2) := by
    intro u hu
    unfold remainderKernel
    have hu' : x < u := hu
    have hu0 : u ≠ 0 := by linarith
    field_simp [hu0]
    try ring
  rw [setIntegral_congr_fun measurableSet_Ioi hEq]
  rw [integral_add (hbase.1.const_mul _) (hg_int.const_mul _)]
  rw [integral_const_mul, hbase.2, integral_const_mul,
    integral_log_one_sub_inv_sq_k7q2 x hx]
  ring


/-- Norm bound for a zero summand divided by `u²`. -/
private lemma zterm_norm_div_sq_le_k7q2 (ρ : Zall) {u : ℝ} (hu : 1 < u) :
    ‖zterm u (ρ : ℂ)‖ / u ^ 2 ≤ hw (ρ : ℂ) := by
  have hmem : (ρ : ℂ) ∈ {z : ℂ | riemannZeta z = 0 ∧ 0 < z.re ∧ z.re < 1} :=
    Zall_eq_loc_k7q2 ▸ ρ.2
  obtain ⟨hz, hre0, hre1⟩ := hmem
  have hu0 : 0 < u := by linarith
  have hzpos : 0 < ‖(ρ : ℂ)‖ := by
    by_contra h
    push_neg at h
    have h0 : ‖(ρ : ℂ)‖ = 0 := le_antisymm h (norm_nonneg _)
    have hz0 : (ρ : ℂ) = 0 := norm_eq_zero.mp h0
    have := congr_arg Complex.re hz0; simp at this; linarith
  have hppos : 0 < ‖(ρ : ℂ) + 1‖ := by
    by_contra h
    push_neg at h
    have h0 : ‖(ρ : ℂ) + 1‖ = 0 := le_antisymm h (norm_nonneg _)
    have hz0 : (ρ : ℂ) + 1 = 0 := norm_eq_zero.mp h0
    have := congr_arg Complex.re hz0; simp at this; linarith
  have hdenpos : 0 < ‖(ρ : ℂ)‖ * ‖(ρ : ℂ) + 1‖ := mul_pos hzpos hppos
  have hhw : hw (ρ : ℂ) = (analyticOrderNatAt riemannZeta (ρ : ℂ) : ℝ) /
      (‖(ρ : ℂ)‖ * ‖(ρ : ℂ) + 1‖) := by rw [hw, norm_mul]
  have hnorm : ‖zterm u (ρ : ℂ)‖ = (analyticOrderNatAt riemannZeta (ρ : ℂ) : ℝ) *
      u ^ (ρ : ℂ).re / (‖(ρ : ℂ)‖ * ‖(ρ : ℂ) + 1‖) := by
    unfold zterm
    rw [norm_mul, norm_div, Complex.norm_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hu0,
      norm_mul]
    ring
  rw [hnorm, hhw]
  have hm0 : 0 ≤ (analyticOrderNatAt riemannZeta (ρ : ℂ) : ℝ) := Nat.cast_nonneg _
  have hup : u ^ (ρ : ℂ).re / u ^ 2 ≤ 1 := by
    rw [div_le_one (by positivity)]
    calc u ^ (ρ : ℂ).re ≤ u ^ (2 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hu.le (by linarith)
      _ = u ^ 2 := Real.rpow_natCast u 2
  have heq : (analyticOrderNatAt riemannZeta (ρ : ℂ) : ℝ) * u ^ (ρ : ℂ).re /
        (‖(ρ : ℂ)‖ * ‖(ρ : ℂ) + 1‖) / u ^ 2 =
      ((analyticOrderNatAt riemannZeta (ρ : ℂ) : ℝ) * (u ^ (ρ : ℂ).re / u ^ 2)) /
        (‖(ρ : ℂ)‖ * ‖(ρ : ℂ) + 1‖) := by
    field_simp [hdenpos.ne', (pow_pos hu0 2).ne']
  rw [heq]
  exact div_le_div_of_nonneg_right (mul_le_of_le_one_right hm0 hup) hdenpos.le

/-- Measurability of the real zero sum divided by `u²`. -/
private lemma measurable_Zre_div_sq_k7q2 :
    Measurable (fun u : ℝ => (∑' ρ : Zall, zterm u (ρ : ℂ)).re / u ^ 2) := by
  haveI : Countable Zall := Zall_countable_loc_k7q2.to_subtype
  have hterm : ∀ ρ : Zall, Measurable (fun u : ℝ => zterm u (ρ : ℂ)) := by
    intro ρ
    have hmem : (ρ : ℂ) ∈ {z : ℂ | riemannZeta z = 0 ∧ 0 < z.re ∧ z.re < 1} :=
      Zall_eq_loc_k7q2 ▸ ρ.2
    have hc : Continuous (fun u : ℝ => zterm u (ρ : ℂ)) := by
      unfold zterm
      exact continuous_const.mul ((Complex.continuous_ofReal_cpow_const hmem.2.1).div_const _)
    exact hc.measurable
  have htsum : Measurable (fun u : ℝ => ∑' ρ : Zall, zterm u (ρ : ℂ)) :=
    Measurable.tsum hterm
  exact (Complex.continuous_re.measurable.comp htsum).div (measurable_id.pow_const 2)

private lemma intervalIntegrable_Zre_div_sq_k7q2 (x : ℝ) (hx : 1 < x) :
    IntervalIntegrable (fun u : ℝ => (∑' ρ : Zall, zterm u (ρ : ℂ)).re / u ^ 2)
      volume 1 x := by
  haveI : Countable Zall := Zall_countable_loc_k7q2.to_subtype
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hx.le]
  have hmeas : AEStronglyMeasurable
      (fun u : ℝ => (∑' ρ : Zall, zterm u (ρ : ℂ)).re / u ^ 2)
      (volume.restrict (Set.Ioc (1 : ℝ) x)) :=
    measurable_Zre_div_sq_k7q2.aestronglyMeasurable.mono_measure Measure.restrict_le_self
  have hfin : volume (Set.Ioc (1 : ℝ) x) < ⊤ := by
    rw [Real.volume_Ioc]; exact ENNReal.ofReal_lt_top
  refine IntegrableOn.of_bound hfin hmeas (∑' ρ : Zall, hw (ρ : ℂ)) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
  have hu1 : 1 < u := hu.1
  have hu0 : 0 < u := by linarith
  have hsum := summable_zterm hu0
  calc ‖(∑' ρ : Zall, zterm u (ρ : ℂ)).re / u ^ 2‖
      ≤ ‖∑' ρ : Zall, zterm u (ρ : ℂ)‖ / u ^ 2 := by
        have hu2 : ‖u ^ 2‖ = u ^ 2 := by
          rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg hu0.le 2)]
        rw [norm_div, hu2]
        gcongr
        simpa [Real.norm_eq_abs] using
          Complex.abs_re_le_norm (∑' ρ : Zall, zterm u (ρ : ℂ))
    _ ≤ (∑' ρ : Zall, ‖zterm u (ρ : ℂ)‖) / u ^ 2 := by
        gcongr
        exact norm_tsum_le_tsum_norm hsum.norm
    _ = ∑' ρ : Zall, ‖zterm u (ρ : ℂ)‖ / u ^ 2 := by rw [tsum_div_const]
    _ ≤ ∑' ρ : Zall, hw (ρ : ℂ) :=
        Summable.tsum_le_tsum (fun ρ => zterm_norm_div_sq_le_k7q2 ρ hu1)
          (hsum.norm.div_const (u ^ 2)) summable_hw

private lemma measurable_Tre_div_sq_k7q2 :
    Measurable (fun u : ℝ => (∑' n : ℕ, u ^ (-2 * ((n : ℝ) + 1)) /
      ((2 * (n : ℝ) + 2) * (2 * (n : ℝ) + 1))) / u ^ 2) := by
  have hterm : ∀ n : ℕ, Measurable (fun u : ℝ => u ^ (-2 * ((n : ℝ) + 1)) /
      ((2 * (n : ℝ) + 2) * (2 * (n : ℝ) + 1))) := by
    intro n
    have hcont : ContinuousOn (fun u : ℝ => u ^ (-2 * ((n : ℝ) + 1)) /
        ((2 * (n : ℝ) + 2) * (2 * (n : ℝ) + 1))) ({0}ᶜ : Set ℝ) := by
      intro u hu
      have hu0 : u ≠ 0 := hu
      have h1 : ContinuousAt (fun u : ℝ => u ^ (-2 * ((n : ℝ) + 1))) u :=
        Real.continuousAt_rpow_const u _ (Or.inl hu0)
      exact (h1.div_const _).continuousWithinAt
    exact measurable_of_continuousOn_compl_singleton 0 hcont
  have htsum : Measurable (fun u : ℝ => ∑' n : ℕ, u ^ (-2 * ((n : ℝ) + 1)) /
      ((2 * (n : ℝ) + 2) * (2 * (n : ℝ) + 1))) := Measurable.tsum hterm
  exact htsum.div (measurable_id.pow_const 2)

private lemma intervalIntegrable_Tre_div_sq_k7q2 (x : ℝ) (hx : 1 < x) :
    IntervalIntegrable (fun u : ℝ => (∑' n : ℕ, u ^ (-2 * ((n : ℝ) + 1)) /
      ((2 * (n : ℝ) + 2) * (2 * (n : ℝ) + 1))) / u ^ 2) volume 1 x := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hx.le]
  have hmeas : AEStronglyMeasurable
      (fun u : ℝ => (∑' n : ℕ, u ^ (-2 * ((n : ℝ) + 1)) /
        ((2 * (n : ℝ) + 2) * (2 * (n : ℝ) + 1))) / u ^ 2)
      (volume.restrict (Set.Ioc (1 : ℝ) x)) :=
    measurable_Tre_div_sq_k7q2.aestronglyMeasurable.mono_measure Measure.restrict_le_self
  have hfin : volume (Set.Ioc (1 : ℝ) x) < ⊤ := by
    rw [Real.volume_Ioc]; exact ENNReal.ofReal_lt_top
  have hsumD : Summable (fun n : ℕ => 1 / ((2 * (n : ℝ) + 2) * (2 * (n : ℝ) + 1))) := by
    refine Summable.of_nonneg_of_le (fun n => by positivity) (fun n => ?_) summable_one_div_nat_add_sq_k7q2
    apply one_div_le_one_div_of_le (by positivity)
    nlinarith [Nat.cast_nonneg (α := ℝ) n]
  refine IntegrableOn.of_bound hfin hmeas
    (∑' n : ℕ, 1 / ((2 * (n : ℝ) + 2) * (2 * (n : ℝ) + 1))) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
  have hu1 : 1 < u := hu.1
  have hu0 : 0 < u := by linarith
  have hrewrite : (∑' n : ℕ, u ^ (-2 * ((n : ℝ) + 1)) /
        ((2 * (n : ℝ) + 2) * (2 * (n : ℝ) + 1))) / u ^ 2 =
      ∑' n : ℕ, u ^ (-2 * ((n : ℝ) + 1)) /
        ((2 * (n : ℝ) + 2) * (2 * (n : ℝ) + 1)) / u ^ 2 := by
    rw [tsum_div_const]
  rw [hrewrite]
  have hnormsum : Summable (fun n : ℕ => ‖u ^ (-2 * ((n : ℝ) + 1)) /
      ((2 * (n : ℝ) + 2) * (2 * (n : ℝ) + 1)) / u ^ 2‖) :=
    Summable.of_nonneg_of_le (fun n => norm_nonneg _) (fun n => triv_term_norm_le_k7q2 n hu1) hsumD
  calc ‖∑' n : ℕ, u ^ (-2 * ((n : ℝ) + 1)) /
        ((2 * (n : ℝ) + 2) * (2 * (n : ℝ) + 1)) / u ^ 2‖
      ≤ ∑' n : ℕ, ‖u ^ (-2 * ((n : ℝ) + 1)) /
          ((2 * (n : ℝ) + 2) * (2 * (n : ℝ) + 1)) / u ^ 2‖ :=
        norm_tsum_le_tsum_norm hnormsum
    _ ≤ ∑' n : ℕ, 1 / ((2 * (n : ℝ) + 2) * (2 * (n : ℝ) + 1)) :=
        Summable.tsum_le_tsum (fun n => triv_term_norm_le_k7q2 n hu1) hnormsum hsumD

/-- Real formula for `H(y)/y²`. -/
private theorem H_div_sq_explicit_k7q2 (y : ℝ) (hy : 1 < y) :
    (∑ n ∈ Finset.Iic ⌊y⌋₊, (y - (n : ℝ)) * vonMangoldt n) / y ^ 2 =
      1 / 2 - Real.log (2 * Real.pi) / y -
        (∑' ρ : Zall, zterm y (ρ : ℂ)).re / y +
        (deriv riemannZeta (-1) / riemannZeta (-1)).re / y ^ 2 -
        (∑' n : ℕ, y ^ (-2 * ((n : ℝ) + 1)) /
          ((2 * (n : ℝ) + 2) * (2 * (n : ℝ) + 1))) / y := by
  have h := H_div_explicit_k7q2 y hy
  have hy0 : y ≠ 0 := by linarith
  calc (∑ n ∈ Finset.Iic ⌊y⌋₊, (y - (n : ℝ)) * vonMangoldt n) / y ^ 2
      = ((∑ n ∈ Finset.Iic ⌊y⌋₊, (y - (n : ℝ)) * vonMangoldt n) / y) / y := by
        field_simp [hy0]
    _ = (1 / 2 - Real.log (2 * Real.pi) / y -
        (∑' ρ : Zall, zterm y (ρ : ℂ)).re / y +
        (deriv riemannZeta (-1) / riemannZeta (-1)).re / y ^ 2 -
        (∑' n : ℕ, y ^ (-2 * ((n : ℝ) + 1)) /
          ((2 * (n : ℝ) + 2) * (2 * (n : ℝ) + 1))) / y) := by
        rw [h]
        field_simp [hy0]

/-- Explicit formula for `H(u)/u³` on `(1, x]`. -/
private theorem integral_H_div_cube_explicit_k7q2 (x : ℝ) (hx : 1 < x) :
    (∫ u in (1 : ℝ)..x,
      (∑ n ∈ Finset.Iic ⌊u⌋₊, (u - (n : ℝ)) * vonMangoldt n) / u ^ 3) =
      ∫ u in (1 : ℝ)..x,
        (1 / (2 * u) - Real.log (2 * Real.pi) / u ^ 2
         - (∑' ρ : Zall, zterm u (ρ : ℂ)).re / u ^ 2
         + (deriv riemannZeta (-1) / riemannZeta (-1)).re / u ^ 3
         - (∑' n : ℕ, u ^ (-2 * ((n : ℝ) + 1)) /
              ((2 * (n : ℝ) + 2) * (2 * (n : ℝ) + 1))) / u ^ 2) := by
  refine intervalIntegral.integral_congr_ae (Filter.Eventually.of_forall fun u hu => ?_)
  rw [Set.uIoc_of_le hx.le] at hu
  have hu1 : 1 < u := hu.1
  have hu0 : u ≠ 0 := by linarith
  have h := H_div_sq_explicit_k7q2 u hu1
  calc (∑ n ∈ Finset.Iic ⌊u⌋₊, (u - (n : ℝ)) * vonMangoldt n) / u ^ 3
      = ((∑ n ∈ Finset.Iic ⌊u⌋₊, (u - (n : ℝ)) * vonMangoldt n) / u ^ 2) / u := by
        field_simp [hu0]
    _ = (1 / (2 * u) - Real.log (2 * Real.pi) / u ^ 2
         - (∑' ρ : Zall, zterm u (ρ : ℂ)).re / u ^ 2
         + (deriv riemannZeta (-1) / riemannZeta (-1)).re / u ^ 3
         - (∑' n : ℕ, u ^ (-2 * ((n : ℝ) + 1)) /
              ((2 * (n : ℝ) + 2) * (2 * (n : ℝ) + 1))) / u ^ 2) := by
        rw [h]
        field_simp [hu0]


/-- Pointwise integrated zero combination rewritten as `S - A`. -/
private theorem zero_combination_eq_k7q2 (x : ℝ) (hx : 1 ≤ x) :
    (∑' ρ : Zall, zterm x (ρ : ℂ)).re / x
      + 2 * (∑' ρ : Zall,
        (analyticOrderNatAt riemannZeta (ρ : ℂ) : ℂ) / ((ρ : ℂ) * ((ρ : ℂ) + 1)) *
          (((x : ℂ) ^ ((ρ : ℂ) - 1) - 1) / ((ρ : ℂ) - 1))).re
    = (∑' ρ : Zall, (analyticOrderNatAt riemannZeta (ρ : ℂ) : ℂ) * (x : ℂ) ^ ((ρ : ℂ) - 1) /
        ((ρ : ℂ) * ((ρ : ℂ) - 1))).re
      - (∑' ρ : Zall, (analyticOrderNatAt riemannZeta (ρ : ℂ) : ℂ) * 2 /
        ((ρ : ℂ) * ((ρ : ℂ) + 1) * ((ρ : ℂ) - 1))).re := by
  have hx0 : 0 < x := by linarith
  haveI : Countable Zall := Zall_countable_loc_k7q2.to_subtype
  have hZ := summable_zterm hx0
  have hK := summable_integral_zterm_Zall_k7q2 x hx
  have hS := summable_zeroTerm_Zall_k7q2 x hx
  have hA := summable_const_zeroTerm_Zall_k7q2
  have hZx : Summable (fun ρ : Zall => zterm x (ρ : ℂ) * (x : ℂ)⁻¹) := hZ.mul_right _
  have hK2 : Summable (fun ρ : Zall => 2 * ((analyticOrderNatAt riemannZeta (ρ : ℂ) : ℂ) /
      ((ρ : ℂ) * ((ρ : ℂ) + 1)) * (((x : ℂ) ^ ((ρ : ℂ) - 1) - 1) / ((ρ : ℂ) - 1)))) :=
    hK.mul_left 2
  have hC : (∑' ρ : Zall, zterm x (ρ : ℂ)) / x
        + 2 * (∑' ρ : Zall,
          (analyticOrderNatAt riemannZeta (ρ : ℂ) : ℂ) / ((ρ : ℂ) * ((ρ : ℂ) + 1)) *
            (((x : ℂ) ^ ((ρ : ℂ) - 1) - 1) / ((ρ : ℂ) - 1))) =
      (∑' ρ : Zall, (analyticOrderNatAt riemannZeta (ρ : ℂ) : ℂ) * (x : ℂ) ^ ((ρ : ℂ) - 1) /
        ((ρ : ℂ) * ((ρ : ℂ) - 1))) -
      (∑' ρ : Zall, (analyticOrderNatAt riemannZeta (ρ : ℂ) : ℂ) * 2 /
        ((ρ : ℂ) * ((ρ : ℂ) + 1) * ((ρ : ℂ) - 1))) := by
    rw [div_eq_mul_inv, ← tsum_mul_right, ← tsum_mul_left]
    rw [← hZx.tsum_add hK2, ← hS.tsum_sub hA]
    refine tsum_congr (fun ρ => ?_)
    have hmem : (ρ : ℂ) ∈ {z : ℂ | riemannZeta z = 0 ∧ 0 < z.re ∧ z.re < 1} :=
      Zall_eq_loc_k7q2 ▸ ρ.2
    obtain ⟨hz, hre0, hre1⟩ := hmem
    have hx0C : (x : ℂ) ≠ 0 := by exact_mod_cast hx0.ne'
    have hz0 : (ρ : ℂ) ≠ 0 := by
      intro h; have := congr_arg Complex.re h; simp at this; linarith
    have hzp1 : (ρ : ℂ) + 1 ≠ 0 := by
      intro h; have := congr_arg Complex.re h; simp at this; linarith
    have hzm1 : (ρ : ℂ) - 1 ≠ 0 := by
      intro h; have := congr_arg Complex.re h; simp at this; linarith
    have hxpow : (x : ℂ) ^ (ρ : ℂ) / (x : ℂ) = (x : ℂ) ^ ((ρ : ℂ) - 1) := by
      have h1 : (1 : ℂ) = ((1 : ℕ) : ℂ) := by norm_num
      calc (x : ℂ) ^ (ρ : ℂ) / (x : ℂ)
          = (x : ℂ) ^ (ρ : ℂ) / (x : ℂ) ^ ((1 : ℕ) : ℂ) := by
              rw [Complex.cpow_natCast, pow_one]
        _ = (x : ℂ) ^ ((ρ : ℂ) - ((1 : ℕ) : ℂ)) := by
              rw [← Complex.cpow_sub (ρ : ℂ) ((1 : ℕ) : ℂ) hx0C]
        _ = (x : ℂ) ^ ((ρ : ℂ) - 1) := by rw [h1]
    unfold zterm
    rw [← hxpow]
    field_simp [hx0C, hz0, hzp1, hzm1]
    try ring
  have hre := congr_arg Complex.re hC
  have hre1 : ((∑' ρ : Zall, zterm x (ρ : ℂ)) / x).re =
      (∑' ρ : Zall, zterm x (ρ : ℂ)).re / x :=
    Complex.div_ofReal_re _ _
  have hre2 : (2 * (∑' ρ : Zall,
      (analyticOrderNatAt riemannZeta (ρ : ℂ) : ℂ) / ((ρ : ℂ) * ((ρ : ℂ) + 1)) *
        (((x : ℂ) ^ ((ρ : ℂ) - 1) - 1) / ((ρ : ℂ) - 1)))).re =
      2 * (∑' ρ : Zall,
        (analyticOrderNatAt riemannZeta (ρ : ℂ) : ℂ) / ((ρ : ℂ) * ((ρ : ℂ) + 1)) *
          (((x : ℂ) ^ ((ρ : ℂ) - 1) - 1) / ((ρ : ℂ) - 1))).re := by
    simp [Complex.mul_re]
  have hre3 : ((∑' ρ : Zall, (analyticOrderNatAt riemannZeta (ρ : ℂ) : ℂ) *
        (x : ℂ) ^ ((ρ : ℂ) - 1) / ((ρ : ℂ) * ((ρ : ℂ) - 1))) -
      (∑' ρ : Zall, (analyticOrderNatAt riemannZeta (ρ : ℂ) : ℂ) * 2 /
        ((ρ : ℂ) * ((ρ : ℂ) + 1) * ((ρ : ℂ) - 1)))).re =
      (∑' ρ : Zall, (analyticOrderNatAt riemannZeta (ρ : ℂ) : ℂ) *
        (x : ℂ) ^ ((ρ : ℂ) - 1) / ((ρ : ℂ) * ((ρ : ℂ) - 1))).re -
      (∑' ρ : Zall, (analyticOrderNatAt riemannZeta (ρ : ℂ) : ℂ) * 2 /
        ((ρ : ℂ) * ((ρ : ℂ) + 1) * ((ρ : ℂ) - 1))).re := Complex.sub_re _ _
  rw [Complex.add_re, hre1, hre2, hre3] at hre
  exact hre

/-- Integrated explicit formula with an explicit constant. -/
private theorem I_eq_explicit_k7q2 (x : ℝ) (hx : 1 < x) :
    (∫ u in (1 : ℝ)..x, Chebyshev.psi u / u ^ 2) =
      Real.log x + (1 / 2 - 2 * Real.log (2 * Real.pi) +
        (deriv riemannZeta (-1) / riemannZeta (-1)).re +
        (∑' ρ : Zall, (analyticOrderNatAt riemannZeta (ρ : ℂ) : ℂ) * 2 /
          ((ρ : ℂ) * ((ρ : ℂ) + 1) * ((ρ : ℂ) - 1))).re -
        (∑' n : ℕ, 2 / (((2 * (n : ℝ) + 2) * (2 * (n : ℝ) + 1)) * (2 * (n : ℝ) + 3))))
      - (∑' ρ : Zall, (analyticOrderNatAt riemannZeta (ρ : ℂ) : ℂ) * (x : ℂ) ^ ((ρ : ℂ) - 1) /
          ((ρ : ℂ) * ((ρ : ℂ) - 1))).re
      + Real.log (2 * Real.pi) / x
      - ∑' n : ℕ, x ^ (-(2 * (n : ℝ) + 3)) / ((2 * (n : ℝ) + 2) * (2 * (n : ℝ) + 3)) := by
  have hx0 : 0 < x := by linarith
  have hH1 : (∑ n ∈ Finset.Iic ⌊(1 : ℝ)⌋₊, ((1 : ℝ) - (n : ℝ)) * vonMangoldt n) = 0 := by
    have hfl : ⌊(1 : ℝ)⌋₊ = 1 := by norm_num
    have hIic : Finset.Iic 1 = Finset.Icc 0 1 := by ext m; simp
    rw [hfl, hIic]
    simp [Finset.sum_Icc_succ_top]
  have h1 : IntervalIntegrable (fun u : ℝ => 1 / (2 * u)) volume 1 x := by
    refine ContinuousOn.intervalIntegrable ?_
    refine continuousOn_const.div (continuousOn_const.mul continuousOn_id) ?_
    intro u hu
    rw [uIcc_of_le hx.le] at hu
    have : (0 : ℝ) < u := by linarith [hu.1]
    positivity
  have h2 : IntervalIntegrable (fun u : ℝ => Real.log (2 * Real.pi) / u ^ 2) volume 1 x := by
    refine ContinuousOn.intervalIntegrable ?_
    refine continuousOn_const.div (continuousOn_id.pow 2) ?_
    intro u hu
    rw [uIcc_of_le hx.le] at hu
    exact pow_ne_zero 2 (by linarith [hu.1])
  have h3 := intervalIntegrable_Zre_div_sq_k7q2 x hx
  have h4 : IntervalIntegrable
      (fun u : ℝ => (deriv riemannZeta (-1) / riemannZeta (-1)).re / u ^ 3) volume 1 x := by
    refine ContinuousOn.intervalIntegrable ?_
    refine continuousOn_const.div (continuousOn_id.pow 3) ?_
    intro u hu
    rw [uIcc_of_le hx.le] at hu
    exact pow_ne_zero 3 (by linarith [hu.1])
  have h5 := intervalIntegrable_Tre_div_sq_k7q2 x hx
  have h123 := h1.sub h2 |>.sub h3
  have h1234 := h123.add h4
  have hsplitInt :
      (∫ u in (1 : ℝ)..x,
        (1 / (2 * u) - Real.log (2 * Real.pi) / u ^ 2
         - (∑' ρ : Zall, zterm u (ρ : ℂ)).re / u ^ 2
         + (deriv riemannZeta (-1) / riemannZeta (-1)).re / u ^ 3
         - (∑' n : ℕ, u ^ (-2 * ((n : ℝ) + 1)) /
              ((2 * (n : ℝ) + 2) * (2 * (n : ℝ) + 1))) / u ^ 2)) =
      (∫ u in (1 : ℝ)..x, 1 / (2 * u))
        - (∫ u in (1 : ℝ)..x, Real.log (2 * Real.pi) / u ^ 2)
        - (∫ u in (1 : ℝ)..x, (∑' ρ : Zall, zterm u (ρ : ℂ)).re / u ^ 2)
        + (∫ u in (1 : ℝ)..x, (deriv riemannZeta (-1) / riemannZeta (-1)).re / u ^ 3)
        - (∫ u in (1 : ℝ)..x, (∑' n : ℕ, u ^ (-2 * ((n : ℝ) + 1)) /
              ((2 * (n : ℝ) + 2) * (2 * (n : ℝ) + 1))) / u ^ 2) := by
    rw [intervalIntegral.integral_sub h1234 h5,
      intervalIntegral.integral_add h123 h4,
      intervalIntegral.integral_sub (h1.sub h2) h3,
      intervalIntegral.integral_sub h1 h2]
  have hInt1 : (∫ u in (1 : ℝ)..x, 1 / (2 * u)) = Real.log x / 2 := by
    have heq : (fun u : ℝ => 1 / (2 * u)) = fun u : ℝ => (1 / 2) * u⁻¹ := by
      funext u; field_simp
    rw [heq, intervalIntegral.integral_const_mul,
      integral_inv_of_pos one_pos hx0, div_one]
    ring
  have hInt2 : (∫ u in (1 : ℝ)..x, Real.log (2 * Real.pi) / u ^ 2) =
      Real.log (2 * Real.pi) * (1 - 1 / x) := by
    have hbase : (∫ u in (1 : ℝ)..x, u ^ (-2 : ℝ)) = 1 - 1 / x := by
      have h := integral_rpow (a := (1 : ℝ)) (b := x) (r := -2) (by
        right
        constructor
        · norm_num
        · rw [Set.uIcc_of_le hx.le]
          intro h0
          have := h0.1
          norm_num at this)
      rw [show (-2 : ℝ) + 1 = -1 by norm_num, Real.one_rpow] at h
      rw [Real.rpow_neg_one] at h
      rw [h]
      field_simp
      ring
    calc (∫ u in (1 : ℝ)..x, Real.log (2 * Real.pi) / u ^ 2)
        = ∫ u in (1 : ℝ)..x, Real.log (2 * Real.pi) * u ^ (-2 : ℝ) := by
          refine intervalIntegral.integral_congr_ae (Filter.Eventually.of_forall fun u hu => ?_)
          rw [Set.uIoc_of_le hx.le] at hu
          have hu0 : 0 < u := by linarith [hu.1]
          rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg hu0.le,
            Real.rpow_natCast, div_eq_mul_inv]
      _ = Real.log (2 * Real.pi) * (1 - 1 / x) := by
          rw [intervalIntegral.integral_const_mul, hbase]
  have hInt4 : (∫ u in (1 : ℝ)..x,
      (deriv riemannZeta (-1) / riemannZeta (-1)).re / u ^ 3) =
      (deriv riemannZeta (-1) / riemannZeta (-1)).re * ((1 - 1 / x ^ 2) / 2) := by
    have hbase : (∫ u in (1 : ℝ)..x, u ^ (-3 : ℝ)) = (1 - 1 / x ^ 2) / 2 := by
      have h := integral_rpow (a := (1 : ℝ)) (b := x) (r := -3) (by
        right
        constructor
        · norm_num
        · rw [Set.uIcc_of_le hx.le]
          intro h0
          have := h0.1
          norm_num at this)
      rw [show (-3 : ℝ) + 1 = -2 by norm_num, Real.one_rpow] at h
      have hx2 : x ^ (-2 : ℝ) = 1 / x ^ 2 := by
        rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg hx0.le,
          Real.rpow_natCast, one_div]
      rw [hx2] at h
      rw [h]; ring
    calc (∫ u in (1 : ℝ)..x,
          (deriv riemannZeta (-1) / riemannZeta (-1)).re / u ^ 3)
        = ∫ u in (1 : ℝ)..x, (deriv riemannZeta (-1) / riemannZeta (-1)).re *
            u ^ (-3 : ℝ) := by
          refine intervalIntegral.integral_congr_ae (Filter.Eventually.of_forall fun u hu => ?_)
          rw [Set.uIoc_of_le hx.le] at hu
          have hu0 : 0 < u := by linarith [hu.1]
          rw [show (-3 : ℝ) = -((3 : ℕ) : ℝ) by norm_num, Real.rpow_neg hu0.le,
            Real.rpow_natCast, div_eq_mul_inv]
      _ = (deriv riemannZeta (-1) / riemannZeta (-1)).re * ((1 - 1 / x ^ 2) / 2) := by
          rw [intervalIntegral.integral_const_mul, hbase]
  have hp := integral_psi_div_sq_eq_H_k7q2 1 x (by norm_num) hx.le
  rw [hH1, zero_div, sub_zero, H_div_sq_explicit_k7q2 x hx,
    integral_H_div_cube_explicit_k7q2 x hx] at hp
  rw [hsplitInt, hInt1, hInt2, integral_Zre_div_sq_k7q2 x hx, hInt4,
    integral_Tre_div_sq_k7q2 x hx] at hp
  have hzw := zero_combination_eq_k7q2 x hx.le
  have hlt := lawTriv_eq_k7q2 x hx
  rw [hp]
  linear_combination (-1 : ℝ) * hzw + (-1 : ℝ) * hlt

/-- LEAF: CHS page 4 equation 3.3 and Remark 7, the integral of the explicit formula for psi
against u to the minus two, with the constant log x minus gamma minus 1, the zero sum and the
elementary tail remainder. Class HARD. -/

private theorem tendsto_zeroTerm_re_zero_k7q2 :
    Tendsto (fun y : ℝ => (∑' ρ : Zall,
      (analyticOrderNatAt riemannZeta (ρ : ℂ) : ℂ) * (y : ℂ) ^ ((ρ : ℂ) - 1) /
        ((ρ : ℂ) * ((ρ : ℂ) - 1))).re) atTop (𝓝 0) := by
  have h := (Complex.continuous_re.tendsto (0 : ℂ)).comp tendsto_zeroTerm_Zall_zero_k7q2
  simpa [Function.comp_def] using h

private lemma zeroTerm_tsum_Zall_eq_subtype_k7q2 (x : ℝ) :
    (∑' ρ : Zall, (analyticOrderNatAt riemannZeta (ρ : ℂ) : ℂ) * (x : ℂ) ^ ((ρ : ℂ) - 1) /
        ((ρ : ℂ) * ((ρ : ℂ) - 1))) =
      ∑' ρ : {s : ℂ // riemannZeta s = 0 ∧ 0 < s.re ∧ s.re < 1}, zeroTerm x ρ := by
  rw [tsum_Zall_eq_subtype_k7q2 (fun z => (analyticOrderNatAt riemannZeta z : ℂ) *
      (x : ℂ) ^ (z - 1) / (z * (z - 1)))]
  rfl

/-- LEAF: CHS page 4, the partial summation step behind equation 3.3:
the sum of Lambda n over n up to x equals psi x over x plus the integral from 1 to x
of psi u over u squared. Class MEDIUM. -/
private theorem mangoldt_partial_summation_k7q2 (x : ℝ) (hx : 100000 ≤ x) :
    (∑ n ∈ Finset.Icc 1 ⌊x⌋₊, vonMangoldt n / (n : ℝ)) =
      Chebyshev.psi x / x + ∫ u in (1 : ℝ)..x, Chebyshev.psi u / u ^ 2 := by
  have hx1 : (1 : ℝ) ≤ x := by linarith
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
  rw [hL, hA, ← Chebyshev.psi_eq_sum_Icc, intervalIntegral.integral_of_le hx1]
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

/-- CHS page 4 equation 3.3, comparison of shifted zero denominators outside a disk. -/
private theorem shifted_denominator_comparison_k7q2 (z : ℂ) (hz : 2 ≤ ‖z‖) :
    ‖z + 1‖ ≤ 3 * ‖z - 1‖ := by
  have hm := norm_sub_norm_le z (1 : ℂ)
  simp only [norm_one] at hm
  have hh := norm_add_le (z - 1) (2 : ℂ)
  rw [show z - 1 + 2 = z + 1 by ring] at hh
  norm_num at hh
  linarith

/-- CHS page 4 equation 3.3, domination by the existing convergent zero-count weight. -/
private theorem zero_term_norm_le_k7q2 (x : ℝ) (hx : 1 ≤ x)
    (ρ : ℂ) (hre0 : 0 < ρ.re) (hre1 : ρ.re < 1) (hρ : 2 ≤ ‖ρ‖) (m : ℕ) :
    ‖(m : ℂ) * (x : ℂ) ^ (ρ - 1) / (ρ * (ρ - 1))‖ ≤
      3 * ((m : ℝ) / ‖ρ * (ρ + 1)‖) := by
  have hx0 : 0 < x := by linarith
  have hz0 : (ρ : ℂ) ≠ 0 := by intro h; have := hre0; simp [h] at this
  have hzm : (ρ : ℂ) - 1 ≠ 0 := by
    intro h
    have hh : (ρ : ℂ) = 1 := sub_eq_zero.mp h
    have := hre1
    simp [hh] at this
  have hzp : (ρ : ℂ) + 1 ≠ 0 := by
    intro h
    have hh := congrArg Complex.re h
    have := hre0
    simp only [Complex.add_re, Complex.one_re, Complex.zero_re] at hh
    linarith
  have hdm : 0 < ‖(ρ : ℂ) * ((ρ : ℂ) - 1)‖ := norm_pos_iff.mpr (mul_ne_zero hz0 hzm)
  have hdp : 0 < ‖(ρ : ℂ) * ((ρ : ℂ) + 1)‖ := norm_pos_iff.mpr (mul_ne_zero hz0 hzp)
  have hp := Real.rpow_le_one_of_one_le_of_nonpos hx (sub_nonpos.mpr hre1.le)
  have hc := shifted_denominator_comparison_k7q2 ρ hρ
  rw [norm_div, norm_mul, Complex.norm_natCast,
    Complex.norm_cpow_eq_rpow_re_of_pos hx0]
  simp only [Complex.sub_re, Complex.one_re]
  calc
    _ ≤ (m : ℝ) / ‖(ρ : ℂ) * ((ρ : ℂ) - 1)‖ := by
      apply div_le_div_of_nonneg_right _ hdm.le
      simpa using mul_le_mul_of_nonneg_left hp (Nat.cast_nonneg m)
    _ ≤ _ := by
      rw [← mul_div_assoc]
      apply (div_le_div_iff₀ hdm hdp).mpr
      calc
        _ = ((m : ℝ) * ‖(ρ : ℂ)‖) * ‖(ρ : ℂ) + 1‖ := by
          rw [norm_mul]; ring
        _ ≤ ((m : ℝ) * ‖(ρ : ℂ)‖) * (3 * ‖(ρ : ℂ) - 1‖) :=
          mul_le_mul_of_nonneg_left hc (by positivity)
        _ = _ := by rw [norm_mul]; ring

/-- CHS page 4 equation 3.3, absolute convergence of its zero expansion. -/
private theorem zeroTerm_summable_k7q2 (x : ℝ) (hx : 1 ≤ x) :
    Summable (zeroTerm x) := by
  let i : {s : ℂ // riemannZeta s = 0 ∧ 0 < s.re ∧ s.re < 1} →
      LeanLab.PNTPort.ExplicitPsi1.Zall :=
    fun ρ => ⟨ρ, ρ.2.1, by linarith [ρ.2.2.1]⟩
  have hi : Function.Injective i := by
    intro a b h
    apply Subtype.ext
    exact congrArg (fun z : LeanLab.PNTPort.ExplicitPsi1.Zall => (z : ℂ)) h
  have hw : Summable (fun ρ : {s : ℂ // riemannZeta s = 0 ∧ 0 < s.re ∧ s.re < 1} =>
      (analyticOrderNatAt riemannZeta ρ : ℝ) / ‖(ρ : ℂ) * ((ρ : ℂ) + 1)‖) := by
    simpa [i, Function.comp_def, LeanLab.PNTPort.ExplicitPsi1.hw] using
      (LeanLab.PNTPort.ExplicitPsi1.summable_hw.comp_injective hi)
  have hc := (isCompact_closedBall (0 : ℂ) 2).inter_riemannZetaZeros_finite
  have hpre : ((fun ρ : {s : ℂ // riemannZeta s = 0 ∧ 0 < s.re ∧ s.re < 1} => (ρ : ℂ)) ⁻¹'
      (Metric.closedBall (0 : ℂ) 2 ∩ riemannZetaZeros)).Finite :=
    hc.preimage (fun a _ b _ h => Subtype.ext h)
  have hf : {ρ : {s : ℂ // riemannZeta s = 0 ∧ 0 < s.re ∧ s.re < 1} | ¬ 2 ≤ ‖(ρ : ℂ)‖}.Finite := by
    apply hpre.subset
    intro ρ hρ
    refine ⟨?_, ρ.2.1⟩
    simpa only [Metric.mem_closedBall, dist_zero_right] using (lt_of_not_ge hρ).le
  apply (hw.mul_left 3).of_norm_bounded_eventually
  filter_upwards [eventually_cofinite.mpr hf] with ρ hρ
  simpa only [zeroTerm] using
    zero_term_norm_le_k7q2 x hx ρ ρ.2.2.1 ρ.2.2.2 hρ (analyticOrderNatAt riemannZeta ρ)

private theorem psi_integral_explicit_k7q2 (x : ℝ) (hx : 100000 ≤ x) :
    (∫ u in (1 : ℝ)..x, Chebyshev.psi u / u ^ 2) =
      Real.log x - Real.eulerMascheroniConstant - 1 -
        (∑' ρ, zeroTerm x ρ).re + ∫ u in Ioi x, remainderKernel u := by
  have hx1 : 1 < x := by linarith
  set K : ℝ := 1 / 2 - 2 * Real.log (2 * Real.pi) +
        (deriv riemannZeta (-1) / riemannZeta (-1)).re +
        (∑' ρ : Zall, (analyticOrderNatAt riemannZeta (ρ : ℂ) : ℂ) * 2 /
          ((ρ : ℂ) * ((ρ : ℂ) + 1) * ((ρ : ℂ) - 1))).re -
        (∑' n : ℕ, 2 / (((2 * (n : ℝ) + 2) * (2 * (n : ℝ) + 1)) * (2 * (n : ℝ) + 3))) with hKdef
  have hformula : ∀ y : ℝ, 1 < y →
      (∫ u in (1 : ℝ)..y, Chebyshev.psi u / u ^ 2) =
        Real.log y + K -
          (∑' ρ : Zall, (analyticOrderNatAt riemannZeta (ρ : ℂ) : ℂ) *
            (y : ℂ) ^ ((ρ : ℂ) - 1) / ((ρ : ℂ) * ((ρ : ℂ) - 1))).re
          + Real.log (2 * Real.pi) / y
          - ∑' n : ℕ, y ^ (-(2 * (n : ℝ) + 3)) / ((2 * (n : ℝ) + 2) * (2 * (n : ℝ) + 3)) := by
    intro y hy
    rw [I_eq_explicit_k7q2 y hy, hKdef]
  have hKlim : Tendsto (fun y : ℝ =>
      (∫ u in (1 : ℝ)..y, Chebyshev.psi u / u ^ 2) - Real.log y) atTop (𝓝 K) := by
    have hSlim := tendsto_zeroTerm_re_zero_k7q2
    have hTlim := tendsto_Ktail_zero_k7q2
    have hC0lim : Tendsto (fun y : ℝ => Real.log (2 * Real.pi) / y) atTop (𝓝 0) := by
      simpa using (tendsto_const_nhds (x := Real.log (2 * Real.pi))).div_atTop tendsto_id
    have hlim : Tendsto (fun y : ℝ =>
        K - (∑' ρ : Zall, (analyticOrderNatAt riemannZeta (ρ : ℂ) : ℂ) *
            (y : ℂ) ^ ((ρ : ℂ) - 1) / ((ρ : ℂ) * ((ρ : ℂ) - 1))).re
          + Real.log (2 * Real.pi) / y
          - ∑' n : ℕ, y ^ (-(2 * (n : ℝ) + 3)) / ((2 * (n : ℝ) + 2) * (2 * (n : ℝ) + 3)))
        atTop (𝓝 K) := by
      simpa using ((tendsto_const_nhds.sub hSlim).add hC0lim).sub hTlim
    refine hlim.congr' ?_
    filter_upwards [eventually_gt_atTop (1 : ℝ)] with y hy
    rw [hformula y hy]
    ring
  have hMertens : Tendsto (fun y : ℝ =>
      (∫ u in (1 : ℝ)..y, Chebyshev.psi u / u ^ 2) - Real.log y) atTop
      (𝓝 (-Real.eulerMascheroniConstant - 1)) := by
    have hIoi := intervalIntegral_tendsto_integral_Ioi (μ := volume) (a := (1 : ℝ))
      psi_error_integrableOn_k7q2 tendsto_id
    have hEq : (fun y : ℝ => (∫ u in (1 : ℝ)..y, Chebyshev.psi u / u ^ 2) - Real.log y)
        =ᶠ[atTop] (fun y : ℝ => ∫ t in Set.Ioc (1 : ℝ) y, (Chebyshev.psi t - t) / t ^ 2) := by
      filter_upwards [eventually_gt_atTop (1 : ℝ)] with y hy
      have hy0 : 0 < y := by linarith
      have hy1 : 1 ≤ y := hy.le
      have hlog : Real.log y = ∫ t in Set.Ioc (1 : ℝ) y, t⁻¹ := by
        rw [← intervalIntegral.integral_of_le hy1, integral_inv_of_pos one_pos hy0, div_one]
      have h1 : IntegrableOn (fun t : ℝ => t⁻¹) (Set.Ioc (1 : ℝ) y) := by
        have hc : ContinuousOn (fun t : ℝ => t⁻¹) (Set.Icc 1 y) := by
          refine continuousOn_inv₀.mono ?_
          intro t ht
          simp only [Set.mem_compl_iff, Set.mem_singleton_iff]
          exact ne_of_gt (by linarith [ht.1])
        exact (hc.integrableOn_compact isCompact_Icc).mono_set Set.Ioc_subset_Icc_self
      have h2 : IntegrableOn (fun t : ℝ => Chebyshev.psi t / t ^ 2) (Set.Ioc (1 : ℝ) y) := by
        have hsum := (integrable_psi_error_Ioc_k7q2 y hy1).add h1
        refine hsum.congr_fun (fun t ht => ?_) measurableSet_Ioc
        have ht0 : t ≠ 0 := by linarith [ht.1]
        change (Chebyshev.psi t - t) / t ^ 2 + t⁻¹ = Chebyshev.psi t / t ^ 2
        field_simp [ht0]
        try ring
      have hsub := integral_sub h2 h1
      rw [hlog]
      have hcongr : ∫ t in Set.Ioc (1 : ℝ) y, (Chebyshev.psi t / t ^ 2 - t⁻¹) =
          ∫ t in Set.Ioc (1 : ℝ) y, (Chebyshev.psi t - t) / t ^ 2 := by
        refine setIntegral_congr_fun measurableSet_Ioc (fun t ht => ?_)
        have ht0 : t ≠ 0 := by linarith [ht.1]
        field_simp [ht0]
        try ring
      rw [← hcongr, hsub]
      rw [show (∫ u in (1 : ℝ)..y, Chebyshev.psi u / u ^ 2) =
          ∫ u in Set.Ioc (1 : ℝ) y, Chebyshev.psi u / u ^ 2 by
        rw [intervalIntegral.integral_of_le hy1]]
    have hf_eq : (fun i : ℝ => ∫ x in (1 : ℝ)..i, (Chebyshev.psi x - x) / x ^ 2)
        =ᶠ[atTop] (fun y : ℝ => ∫ t in Set.Ioc (1 : ℝ) y, (Chebyshev.psi t - t) / t ^ 2) := by
      filter_upwards [eventually_ge_atTop (1 : ℝ)] with y hy
      rw [intervalIntegral.integral_of_le hy]
    have hIoi' : Tendsto (fun y : ℝ => ∫ t in Set.Ioc (1 : ℝ) y, (Chebyshev.psi t - t) / t ^ 2)
        atTop (𝓝 (∫ x in Set.Ioi (1 : ℝ), (Chebyshev.psi x - x) / x ^ 2)) :=
      Tendsto.congr' hf_eq hIoi
    have hIoi'' := Tendsto.congr' hEq.symm hIoi'
    rw [psi_error_integral_const_k7q2] at hIoi''
    convert hIoi'' using 1
    try ring
  have hK : K = -Real.eulerMascheroniConstant - 1 :=
    tendsto_nhds_unique hKlim hMertens
  rw [hformula x hx1, hK, zeroTerm_tsum_Zall_eq_subtype_k7q2 x, integral_remainderKernel_k7q2 x hx1]
  ring

/-- LEAF. CHS page 4 equation 3.3 and Remark 7.
This is the exact corrected explicit formula without a quantitative psi bound.
Absolute convergence is part of the statement to rule out a default tsum. -/
theorem weighted_explicit_formula (x : ℝ) (hx : 100000 ≤ x) :
    Summable (zeroTerm x) ∧
    (∑ n ∈ Finset.Icc 1 ⌊x⌋₊, vonMangoldt n / (n : ℝ)) =
      Real.log x - Real.eulerMascheroniConstant + (Chebyshev.psi x - x) / x -
        (∑' ρ, zeroTerm x ρ).re + ∫ u in Ioi x, remainderKernel u := by
  refine ⟨zeroTerm_summable_k7q2 x (by linarith), ?_⟩
  have hx0 : x ≠ 0 := by intro h; rw [h] at hx; norm_num at hx
  rw [mangoldt_partial_summation_k7q2 x hx, psi_integral_explicit_k7q2 x hx]
  have : (Chebyshev.psi x - x) / x = Chebyshev.psi x / x - 1 := by
    field_simp
  rw [this]
  ring

/-- LEAF. Ramare pages 118 to 120, equation 5.1 and its following estimates.
This controls only the zero contribution. It contains no Mangoldt sum or psi.
The branch transition is on log x as written on page 119. -/
theorem zero_sum_bound (x : ℝ) (hx : 100000 ≤ x) :
    ‖∑' ρ, zeroTerm x ρ‖ ≤ 0.047 / Real.sqrt x + Decomp429e.zeroTailError x := by
  sorry

/-- Exact existing Decomp429e transfer statement.
CONDITIONAL ON the corrected explicit formula and the zero estimate. -/
theorem mangoldt_psi_transfer (x : ℝ) (hx : 100000 ≤ x) :
    (∑ n ∈ Finset.Icc 1 ⌊x⌋₊, vonMangoldt n / (n : ℝ)) - Real.log x +
        Real.eulerMascheroniConstant ≤
      |Chebyshev.psi x - x| / x + 0.047 / Real.sqrt x +
        (Real.log (2 * Real.pi) + 0.0001) / x + Decomp429e.zeroTailError x := by
  have hx0 : 0 < x := by linarith
  have hpsi := div_le_div_of_nonneg_right (le_abs_self (Chebyshev.psi x - x)) hx0.le
  have hz := Complex.re_le_norm (-(∑' ρ, zeroTerm x ρ))
  simp only [Complex.neg_re, norm_neg] at hz
  have hb := zero_sum_bound x hx
  have hi := remainder_integral_le x (by linarith)
  rw [(weighted_explicit_formula x hx).2]
  have hc : Real.log (2 * Real.pi) / x ≤ (Real.log (2 * Real.pi) + 0.0001) / x := by
    apply div_le_div_of_nonneg_right _ hx0.le
    linarith
  linarith

/-- Exact sealed Decomp358d large-range statement.
CONDITIONAL ON two explicit-formula inputs and the two existing pure psi leaves.
The scalar budget is the existing proved Decomp429e theorem. -/
theorem mangoldt_large_range (m : ℕ) (hm : 100000 ≤ m) :
    (∑ n ∈ Finset.Icc 1 m, vonMangoldt n / (n : ℝ)) ≤
      Real.log (m : ℝ) - Real.eulerMascheroniConstant +
        0.67 / Real.log (m : ℝ) ^ 2 := by
  have hm' : (100000 : ℝ) ≤ m := by exact_mod_cast hm
  have hm0 : (0 : ℝ) < m := by linarith
  have hpsi : |Chebyshev.psi m - (m : ℝ)| / (m : ℝ) ≤
      if (m : ℝ) ≤ 10 ^ 19 then 0.94 / Real.sqrt m else 0.64673 / Real.log (m : ℝ) ^ 2 := by
    split_ifs with hsmall
    · have hp := Decomp429e.psi_finite_range m hm' hsmall
      have hs : 0 < Real.sqrt (m : ℝ) := Real.sqrt_pos.mpr hm0
      calc
        _ ≤ (0.94 * Real.sqrt m) / (m : ℝ) := div_le_div_of_nonneg_right hp hm0.le
        _ = _ := by field_simp; nlinarith [Real.sq_sqrt hm0.le]
    · have hp := Decomp429e.psi_logarithmic_error m hm'
      have hh := div_le_div_of_nonneg_right hp hm0.le
      convert hh using 1 <;> field_simp
  have ht := mangoldt_psi_transfer m hm'
  simp only [Nat.floor_natCast] at ht
  have hb := Decomp429e.transfer_numeric_budget m hm'
  linarith

end LeanLab.ChirreHagen2025.Decomp391a
