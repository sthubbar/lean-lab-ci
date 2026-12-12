/-
P0059, arXiv 1407.7902v1, page 9 display 2.64 and page 13 Table 2.
AI wrote this Lean code. Goldbach is open.
-/
import LeanLab.KadiriLumley2014.Row59Budget
import LeanLab.KadiriLumley2014.SPLIT_Decomp92_table_endpoint_budget
import LeanLab.KadiriLumley2014.RosserIntegral399
import Batteries.Tactic.OpenPrivate

namespace LeanLab.KadiriLumley2014.Task807

open Real Set MeasureTheory Task64 Task92 Task259 Task399 Task796 Row59Budget

open private StripZero squareRootLowerQ zeroS3UpperQ smoothingCoefficientQ
  row_certificate_facts row_endpoint_bounds row_smoothing_coefficient_le
  strip_zero_re_half_of_verified_height lowZeroBudgetQ low_zero_budget_eq
  logThresholdUpperQ logBrunTitchmarshLowerQ row_log_bounds tailMassUpperQ
  from LeanLab.KadiriLumley2014.SPLIT_Decomp92_table_endpoint_budget

/-- LEAF. P0059 page 9 display 2.64 and page 13 Table 2 with the actual zero sum.
CONDITIONAL ON Platt and Trudgian Theorem 1 on arXiv page 2 and Rosser page 223
Theorem 19 as quoted in P0059 page 6 display 2.32 and page 11 Theorem 3.2 part d.
The count premise uses the inclusive ordinate convention and a nonstrict bound.
Class EASY. -/
theorem table_endpoint_budget_of_published_inputs {r : PrintedRow} (hr : r ∈ tableTwo)
    (hPlattTrudgian : PlattTrudgianHeight) (hRosser : RosserTheorem19) :
    (2.05022 * 10 ^ (-3 : ℤ)) * Real.sqrt (rowEndpointX r) +
      tailCoefficient r.deltaQ r.uQ (rowEndpointX r) * tailMass r.m ((r.aQ : ℝ) + 1 / 10000) /
        (∫ t in (0 : ℝ)..1, weight r.m t) + (r.uQ : ℝ) / (2 * rowEndpointX r) <
      (Real.exp r.uQ - 1) * rowEndpointX r *
        (1 + (r.deltaQ : ℝ) / 2 - zeroError r.m r.deltaQ r.uQ (rowEndpointX r)) := by
  refine table_endpoint_budget_of_rosser_height hr (fun z hz ha hb hc hd => ?_) ?_
  · exact hPlattTrudgian z hz ha hb hc (hd.trans (by norm_num))
  · apply rosserCountBound_of_inclusive
    intro T hT
    rw [inclusiveCount_eq_tsum_zeta_order]
    exact hRosser T hT

/-- LEAF. P0059 page 7 displays 2.42 and 2.47 with a variable lower height.
A finite selection above the cutoff is bounded by the full reciprocal-power
estimate of the same degree. CONDITIONAL ON Rosser's count. Class MEDIUM. -/
theorem finite_power_tail_le_of_cutoff {m : ℕ} (hm : 0 < m) {V : ℝ} (hV : 1132491 ≤ V)
    (hRosser : RosserCountBound)
    (s : Finset {z : ℂ // riemannZeta z = 0 ∧ 0 < z.re ∧ z.re < 1})
    (hs : ∀ ρ ∈ s, V < ρ.1.im) :
    ∑ ρ ∈ s, (analyticOrderNatAt riemannZeta (ρ : ℂ) : ℝ) / ρ.1.im ^ (m + 1) ≤
      (1 / (2 * π) + countQ V) * logPowerPrimitive m (2 * π) V +
        2 * countRemainder V / V ^ (m + 1) := by
  classical
  let W := V + (∑ ρ ∈ s, |ρ.1.im|) + 1
  have hV0 : 0 < V := by linarith
  have hVW : V ≤ W := by
    dsimp [W]
    linarith [Finset.sum_nonneg (s := s) (fun ρ _ => abs_nonneg ρ.1.im)]
  have hW ρ (hρ : ρ ∈ s) : ρ.1.im ≤ W := by
    have hm := Finset.single_le_sum (s := s) (f := fun z => |z.1.im|)
      (fun z _ => abs_nonneg z.1.im) hρ
    dsimp [W]
    linarith [le_abs_self ρ.1.im]
  let φ (t : ℝ) := 1 / t ^ (m + 1)
  let φ' (t : ℝ) := -((m : ℝ) + 1) / t ^ (m + 2)
  let f (z : ℂ) := if V < z.im ∧ z.im ≤ W then φ z.im else 0
  have hf0 (z : ℂ) : 0 ≤ f z := by
    unfold f
    split_ifs with hz
    · have := hV0.trans hz.1
      dsimp [φ]
      positivity
    · rfl
  have hfinite : ∑ ρ ∈ s, (analyticOrderNatAt riemannZeta (ρ : ℂ) : ℝ) / ρ.1.im ^ (m + 1)
      ≤ positiveZeroSum f := by
    rw [positiveZeroSum_eq_finite (W + 1) f (by
      intro ρ hρ
      simp [f, show ¬ρ.1.im ≤ W by linarith])]
    calc
      _ = ∑ ρ ∈ s, (analyticOrderNatAt riemannZeta (ρ : ℂ) : ℝ) * f ρ := by
        apply Finset.sum_congr rfl
        intro ρ hρ
        simp [f, φ, hs ρ hρ, hW ρ hρ, div_eq_mul_inv]
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg
        (fun ρ hρ => mem_positiveZerosBelow.mpr ⟨hV0.trans (hs ρ hρ), by linarith [hW ρ hρ]⟩)
        (fun ρ _ _ => mul_nonneg (by positivity) (hf0 ρ))
  have hcont : ContinuousOn φ (Icc V W) := by
    dsimp [φ]
    fun_prop (disch := intro t ht; positivity [hV0.trans_le ht.1])
  have hcont' : ContinuousOn φ' (Icc V W) := by
    dsimp [φ']
    fun_prop (disch := intro t ht; positivity [hV0.trans_le ht.1])
  have hwindow := rosser_window_bound_S1k hV hVW hcont
    (fun t ht => reciprocal_power_derivative m (hV0.trans_le ht.1))
    (hcont'.intervalIntegrable_of_Icc hVW)
    (fun t ht => by dsimp [φ]; positivity [hV0.trans_le ht.1])
    (fun t ht => div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (by positivity))
      (pow_nonneg (hV0.trans_le ht.1).le _)) hRosser
  change positiveZeroSum f ≤ (1 / (2 * π) + countQ V) *
    (∫ t in V..W, Real.log (t / (2 * π)) * (1 / t ^ (m + 1))) +
      2 * countRemainder V * (1 / V ^ (m + 1)) at hwindow
  simp_rw [mul_one_div] at hwindow
  rw [integral_log_power hm (by positivity) hV0 hVW] at hwindow
  have hlog : 0 ≤ Real.log (W / (2 * π)) := by
    apply Real.log_nonneg
    rw [le_div_iff₀ (by positivity)]
    linarith [Real.pi_lt_four]
  have hprim : 0 ≤ logPowerPrimitive m (2 * π) W := by
    unfold logPowerPrimitive
    positivity [hV0.trans_le hVW, hlog]
  have hcoeff : 0 ≤ 1 / (2 * π) + countQ V :=
    add_nonneg (by positivity) (countQ_pos hV).le
  exact hfinite.trans (hwindow.trans (add_le_add
    (mul_le_mul_of_nonneg_left (sub_le_self _ hprim) hcoeff) le_rfl))

/-- The rational tail bound from display 2.42 at cutoffs close to 31110000000. -/
private def powerTailUpperQ (V : ℚ) (m : ℕ) : ℚ :=
  (0.159156 * ((1 + (m : ℚ) * 22.33) / (m : ℚ) ^ 2) + 18 / V) / V ^ m

/-- LEAF. P0059 page 7 display 2.42 with the new height.
Rational bounds for the logarithm and the two Rosser corrections.
Class MEDIUM. -/
theorem tail_constants_at_31110000000 :
    Real.log ((31110000000 : ℝ) / (2 * π)) ≤ 22.33 ∧
      1 / (2 * π) + countQ 31110000000 ≤ 0.159156 ∧
      2 * countRemainder 31110000000 ≤ 18 := by
  let V : ℝ := 31110000000
  have hV : 0 < V := by norm_num [V]
  have hπ : 0 < 2 * π := by positivity
  have hlog : 1 ≤ Real.log V := by
    rw [Real.le_log_iff_exp_le hV]
    exact Real.exp_one_lt_three.le.trans (by norm_num [V])
  have hlog25 : Real.log V ≤ 25 := by
    rw [Real.log_le_iff_le_exp hV, show (25 : ℝ) = ((25 : ℕ) : ℝ) by norm_num,
      ← Real.exp_one_pow]
    exact (by norm_num [V] : V ≤ (2.7182818283 : ℝ) ^ 25).trans
      (pow_le_pow_left₀ (by norm_num) Real.exp_one_gt_d9.le 25)
  have hloglog : Real.log (Real.log V) ≤ 4 := by
    rw [Real.log_le_iff_le_exp (by linarith), show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num,
      ← Real.exp_one_pow]
    exact hlog25.trans ((by norm_num : (25 : ℝ) ≤ 2.7182818283 ^ 4).trans
      (pow_le_pow_left₀ (by norm_num) Real.exp_one_gt_d9.le 4))
  have hratio : 1 ≤ Real.log (V / (2 * π)) := by
    rw [Real.le_log_iff_exp_le (by positivity)]
    apply Real.exp_one_lt_three.le.trans
    rw [le_div_iff₀ hπ]
    linarith [Real.pi_lt_four, show V = 31110000000 from rfl]
  have hq : countQ V ≤ 1 / 10 ^ 9 := by
    change (0.137 * Real.log V + 0.443) / (V * Real.log V * Real.log (V / (2 * π))) ≤ _
    rw [div_le_iff₀ (by positivity)]
    have hscale := mul_le_mul_of_nonneg_left hratio (show 0 ≤ V * Real.log V by positivity)
    nlinarith only [hlog, hscale, show V = 31110000000 from rfl]
  have hp : 1 / (2 * π) ≤ (0.159155 : ℝ) := by
    rw [div_le_iff₀ hπ]
    linarith [Real.pi_gt_d6]
  have hz := log_ratio_le_of_exp_series (T := V) (k := 22) (f := 0.33)
    hV (by norm_num) (by norm_num [V, Finset.sum_range_succ, Nat.factorial])
  exact ⟨by norm_num [V] at hz ⊢; exact hz, by change 1 / (2 * π) + countQ V ≤ _; linarith,
    by change 2 * (0.137 * Real.log V + 0.443 * Real.log (Real.log V) + 1.588) ≤ _; linarith⟩

/-- LEAF. P0059 page 7 displays 2.42 and 2.47. The full reciprocal
power bounds every finite positive-ordinate tail above 31110000000.
CONDITIONAL ON Rosser's count. Class MEDIUM. -/
private theorem finite_power_tail_le_31110000000 {m : ℕ} (hm : 0 < m)
    (hRosser : RosserCountBound)
    (s : Finset {z : ℂ // riemannZeta z = 0 ∧ 0 < z.re ∧ z.re < 1})
    (hs : ∀ ρ ∈ s, (31110000000 : ℝ) < ρ.1.im) :
    ∑ ρ ∈ s, (analyticOrderNatAt riemannZeta (ρ : ℂ) : ℝ) / ρ.1.im ^ (m + 1) ≤
      (powerTailUpperQ 31110000000 m : ℝ) := by
  let V : ℝ := 31110000000
  have hV : (1132491 : ℝ) ≤ V := by norm_num [V]
  obtain ⟨hlog, hq, hR⟩ := tail_constants_at_31110000000
  have hLog0 : 0 ≤ Real.log (V / (2 * π)) := by
    apply Real.log_nonneg
    rw [le_div_iff₀ (by positivity)]
    linarith [Real.pi_lt_four]
  have hPrim0 : 0 ≤ logPowerPrimitive m (2 * π) V := by
    unfold logPowerPrimitive
    positivity [hLog0]
  have hPrim : logPowerPrimitive m (2 * π) V ≤
      (1 + (m : ℝ) * 22.33) / ((m : ℝ) ^ 2 * V ^ m) := by
    unfold logPowerPrimitive
    change Real.log (V / (2 * π)) ≤ 22.33 at hlog
    gcongr
  refine (finite_power_tail_le_of_cutoff hm hV hRosser s hs).trans ?_
  unfold powerTailUpperQ
  push_cast
  change _ ≤ (0.159156 * ((1 + (m : ℝ) * 22.33) / (m : ℝ) ^ 2) + 18 / V) / V ^ m
  calc
    _ ≤ 0.159156 * ((1 + (m : ℝ) * 22.33) / ((m : ℝ) ^ 2 * V ^ m)) +
        18 / V ^ (m + 1) :=
      add_le_add (mul_le_mul hq hPrim hPrim0 (by norm_num))
        (div_le_div_of_nonneg_right hR (by positivity))
    _ = _ := by rw [pow_succ]; ring

/-- The two tail allowances added after the original verified height.
The first term uses the critical line and the second uses the full strip. -/
private def smoothingTailUpperQAt (V : ℚ) (r : PrintedRow) : ℚ :=
  smoothingCoefficientQ r * (zeroS3UpperQ r.m * (2 / squareRootLowerQ r) +
    powerTailUpperQ V r.m * (1 + 1 / 10 ^ 18))

/-- LEAF. P0059 page 5 display 2.28, page 7 display 2.47 and page 13 Table 2.
The actual tail above the original verified height fits the new allowance.
CONDITIONAL ON verification through 31110000000 and Rosser's count.
Class MEDIUM. -/
private theorem row_smoothing_tail_le_31110000000 {r : PrintedRow} (hr : r ∈ tableTwo)
    (hHeight : VerifiedHeight 31110000000) (hRosser : RosserCountBound) (s : Finset StripZero) :
    ∑ ρ ∈ s.filter (fun ρ => ¬ |ρ.1.im| ≤ (30610000000 : ℝ)),
      zeroSummand r.m r.deltaQ r.uQ (rowEndpointX r) ρ ≤ (smoothingTailUpperQAt 31110000000 r : ℝ) := by
  classical
  let X := rowEndpointX r
  let C : ℝ := squareRootLowerQ r
  let H : ℝ := 30610000000
  let V : ℝ := 31110000000
  let K := higherFactor r.m r.deltaQ * (Real.exp r.uQ + 1) /
    ((Real.exp r.uQ - 1) * (r.deltaQ : ℝ) ^ r.m)
  have hHV : H ≤ V := by norm_num [H, V]
  have hH : 0 < H := by norm_num [H]
  have hC : (10 ^ 9 : ℝ) ≤ C := by
    dsimp [C]
    exact_mod_cast (row_certificate_facts r hr).1
  have hC0 : 0 < C := by linarith
  have hsq : C ^ 2 ≤ X := (row_endpoint_bounds hr).2.2.2
  have hXlarge : (10 ^ 18 : ℝ) ≤ X := by
    have h := (pow_le_pow_left₀ (by norm_num) hC 2).trans hsq
    norm_num at h ⊢
    exact h
  have hX : 1 ≤ X := by linarith
  have hX0 : 0 < X := by linarith
  have hm := (tableTwo_parameters r hr).1
  obtain ⟨hδ, hu, _⟩ := row_reals_S10f hr
  have hK0 : 0 ≤ K := by
    have := sub_nonneg.mpr (Real.one_le_exp hu.le)
    have := higherFactor_nonneg_S10 r.m hδ.le
    dsimp [K]
    positivity
  have hK := row_smoothing_coefficient_le hr
  let p (t : ℝ) := H < t ∧ t ≤ V
  let q (t : ℝ) := V < t
  have hNear (ρ : StripZero) (hρ : p |ρ.1.im|) :
      X ^ (ρ.1.re - 1) + X ^ (-ρ.1.re) ≤ 2 / C := by
    rw [strip_zero_re_half_of_verified_height hHeight ρ hρ.2,
      show (1 / 2 - 1 : ℝ) = -(1 / 2) by norm_num, Real.rpow_neg hX0.le, ← Real.sqrt_eq_rpow]
    have h := inv_anti₀ hC0 (Real.le_sqrt_of_sq_le hsq)
    rw [div_eq_mul_inv]
    linarith only [h]
  have hp := finite_reflected_smoothing_le (m := r.m) hδ hu hX p
    (fun _ ht => hH.trans ht.1) (by positivity) hNear
    (fun t ht => finite_positive_power_le hm hRosser t (fun ρ hρ => (ht ρ hρ).2.1)) s
  have hq := finite_reflected_smoothing_le (m := r.m) hδ hu hX q
    (fun _ ht => (hH.trans_le hHV).trans ht) (show 0 ≤ 1 + X⁻¹ by positivity)
    (fun ρ _ => by
      simpa [Real.rpow_neg_one] using reflected_power_le hX ρ.2.2.1.le (by simpa using ρ.2.2.2.le))
    (fun t ht => finite_power_tail_le_31110000000 (by omega) hRosser t (fun ρ hρ => (ht ρ hρ).2)) s
  have hsplit : ∑ ρ ∈ s.filter (fun ρ => ¬ |ρ.1.im| ≤ H), zeroSummand r.m r.deltaQ r.uQ X ρ =
      (∑ ρ ∈ s.filter (fun ρ => p |ρ.1.im|), zeroSummand r.m r.deltaQ r.uQ X ρ) +
        ∑ ρ ∈ s.filter (fun ρ => q |ρ.1.im|), zeroSummand r.m r.deltaQ r.uQ X ρ := by
    simp only [Finset.sum_filter, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro ρ _
    rcases le_or_gt |ρ.1.im| V with h | h
    · simp [p, q, h, not_lt.mpr h, not_le]
    · simp [p, q, h, h.not_ge, not_le, hHV.trans_lt h]
  have hFar : 1 + X⁻¹ ≤ 1 + 1 / 10 ^ 18 := by
    rw [one_div]
    exact add_le_add le_rfl (inv_anti₀ (by norm_num) hXlarge)
  have hPower0 : 0 ≤ (powerTailUpperQ 31110000000 r.m : ℝ) := by
    unfold powerTailUpperQ
    push_cast
    positivity
  have hNearPower : zeroS3 r.m ≤ (zeroS3UpperQ r.m : ℝ) := by
    unfold zeroS3UpperQ
    push_cast
    exact zeroS3_rational_bound (by omega)
  have hBudget := add_le_add (mul_le_mul_of_nonneg_right hNearPower (show 0 ≤ 2 / C by positivity))
    (mul_le_mul_of_nonneg_left hFar hPower0)
  have hZ0 : 0 ≤ zeroS3 r.m := by
    simpa using finite_positive_power_le hm hRosser ∅ (by simp)
  change (∑ ρ ∈ s.filter (fun ρ => ¬ |ρ.1.im| ≤ H), zeroSummand r.m r.deltaQ r.uQ X ρ) ≤ _
  rw [hsplit]
  refine (add_le_add hp hq).trans ?_
  rw [← mul_add]
  unfold smoothingTailUpperQAt
  push_cast
  exact mul_le_mul hK hBudget (by positivity) (hK0.trans hK)

/-- Rational upper bound for the three normalized costs of display 2.64. -/
private def endpointCostsQ (r : PrintedRow) : ℚ :=
  0.00205022 / (r.uQ * squareRootLowerQ r) +
    2 * (1 + r.deltaQ) * logThresholdUpperQ r * tailMassUpperQ r.logIndex / logBrunTitchmarshLowerQ r +
    1 / (2 * (squareRootLowerQ r) ^ 4)

set_option maxHeartbeats 16000000 in
/-- LEAF. P0059 page 9 display 2.64 and page 13 Table 2.
The rational certificate leaves a normalized margin above one divided by 5000.
Class MEDIUM. -/
private theorem endpoint_budget_certificate_31110000000 : ∀ r ∈ tableTwo,
    endpointCostsQ r <
      1 + r.deltaQ / 2 - (lowZeroBudgetQ r.logIndex + smoothingTailUpperQAt 31110000000 r + 1 / 5000) := by
  decide +kernel

set_option maxHeartbeats 2000000 in
/-- LEAF. P0059 page 9 display 2.64 and page 13 Table 2.
At row 150 the same rational upper bounds exceed the normalized budget at cutoff
31100000000. This tests the certificate at that cutoff. Class EASY. -/
private theorem endpoint_budget_certificate_31100000000_fails_at_row150 :
    let r : PrintedRow := ⟨150, 64, 4685, 21029543983, 96, 4641, 2442159714⟩
    1 + r.deltaQ / 2 <
      endpointCostsQ r + lowZeroBudgetQ r.logIndex + smoothingTailUpperQAt 31100000000 r := by
  decide +kernel

/-- LEAF. P0059 page 9 display 2.64 and page 13 Table 2.
The verified rational margin gives a strict real inequality at the new tail bound.
Class MEDIUM. -/
private theorem endpoint_numeric_budget_31110000000 {r : PrintedRow} (hr : r ∈ tableTwo) :
    (2.05022 * 10 ^ (-3 : ℤ)) * Real.sqrt (rowEndpointX r) +
      tailCoefficient r.deltaQ r.uQ (rowEndpointX r) * tailMass r.m ((r.aQ : ℝ) + 1 / 10000) /
        (∫ t in (0 : ℝ)..1, weight r.m t) + (r.uQ : ℝ) / (2 * rowEndpointX r) <
      (Real.exp r.uQ - 1) * rowEndpointX r *
        (1 + (r.deltaQ : ℝ) / 2 -
          ((lowZeroBudgetQ r.logIndex : ℝ) + (smoothingTailUpperQAt 31110000000 r : ℝ) + 1 / 5000)) := by
  let δ : ℝ := r.deltaQ
  let u : ℝ := r.uQ
  let X := rowEndpointX r
  let L := Real.log r.threshold
  let R := tailMass r.m ((r.aQ : ℝ) + 1 / 10000) / (∫ t in (0 : ℝ)..1, weight r.m t)
  let B := (lowZeroBudgetQ r.logIndex : ℝ) + (smoothingTailUpperQAt 31110000000 r : ℝ) + 1 / 5000
  let s : ℝ := squareRootLowerQ r
  let ell : ℝ := logBrunTitchmarshLowerQ r
  let c : ℝ := tailMassUpperQ r.logIndex
  obtain ⟨hs, _, _, _, _, hell, _, _, _, _, _, hratio, _⟩ := row_certificate_facts r hr
  obtain ⟨hδ, hu, _⟩ := row_reals_S10f hr
  obtain ⟨hT, _, hLhi, hsX⟩ := row_endpoint_bounds hr
  have hs' : (10 ^ 9 : ℝ) ≤ s := by
    dsimp [s]
    exact_mod_cast hs
  have hell' : 0 < ell := by
    dsimp [ell]
    exact_mod_cast hell
  have hthr : Real.exp u * X * (1 + δ) = Real.exp L := by
    rw [show L = Real.log r.threshold from rfl, Real.exp_log hT]
    unfold X rowEndpointX
    change Real.exp u * (r.threshold / (Real.exp u * (1 + δ))) * (1 + δ) = r.threshold
    calc
      _ = (r.threshold / (Real.exp u * (1 + δ))) * (Real.exp u * (1 + δ)) := by ring
      _ = _ := div_mul_cancel₀ _ (by positivity)
  have hL0 : 0 ≤ L := Real.log_nonneg (by
    have h := tableTwo_threshold_ge_base hr
    norm_num [evenBase] at h
    linarith)
  have ha := (tableTwo_rounding_arithmetic r hr).1.2.2.2
  have ha0 : (0 : ℝ) ≤ (r.aQ : ℝ) + 1 / 10000 := by
    have h : (0 : ℝ) ≤ r.aQ := by exact_mod_cast ha.1
    linarith
  have ha2 : (r.aQ : ℝ) + 1 / 10000 ≤ 1 / 2 := by
    have h := (Rat.cast_le (K := ℝ)).mpr ha.2.1
    push_cast at h
    exact h
  have hR0 : 0 ≤ R := (tailMass_ratio_bounds r.m ha0 ha2).1
  have hR : R ≤ c := by
    have h := tail_ratio_le_of_rat_S10e r.m (r.aQ + 1 / 10000) (tailMassUpperQ r.logIndex) hratio
    push_cast at h
    exact h
  have hnum := (Rat.cast_lt (K := ℝ)).mpr (endpoint_budget_certificate_31110000000 r hr)
  unfold endpointCostsQ at hnum
  push_cast at hnum
  change 0.00205022 / (u * s) +
    2 * (1 + δ) * (logThresholdUpperQ r : ℝ) * c / ell + 1 / (2 * s ^ 4) < 1 + δ / 2 - B at hnum
  have hmono : 2 * (1 + δ) * L * c / ell ≤ 2 * (1 + δ) * (logThresholdUpperQ r : ℝ) * c / ell :=
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hLhi (by positivity)) (hR0.trans hR)) hell'.le
  have hout := budget_generic_S10e (K := 0.00205022) (B := B) (by norm_num) hu hδ.le
    (show 0 < s by linarith) hsX hthr hell' (row_log_bounds hr).2 hL0 hR0 hR
    (by linarith only [hnum, hmono])
  rw [mul_div_assoc, show (2.05022 * 10 ^ (-3 : ℤ) : ℝ) = 0.00205022 by norm_num]
  exact hout

/-- P0059 page 9 display 2.64 and page 13 Table 2 with the actual zero sum.
The bound on every row follows from verification through 31110000000 and the
Rosser count. CONDITIONAL ON these two inputs. -/
theorem table_endpoint_budget_of_verified_height_31110000000 {r : PrintedRow} (hr : r ∈ tableTwo)
    (hHeight : VerifiedHeight 31110000000) (hRosser : RosserCountBound) :
    (2.05022 * 10 ^ (-3 : ℤ)) * Real.sqrt (rowEndpointX r) +
      tailCoefficient r.deltaQ r.uQ (rowEndpointX r) * tailMass r.m ((r.aQ : ℝ) + 1 / 10000) /
        (∫ t in (0 : ℝ)..1, weight r.m t) + (r.uQ : ℝ) / (2 * rowEndpointX r) <
      (Real.exp r.uQ - 1) * rowEndpointX r *
        (1 + (r.deltaQ : ℝ) / 2 - zeroError r.m r.deltaQ r.uQ (rowEndpointX r)) := by
  classical
  let B := (lowZeroBudgetQ r.logIndex : ℝ) + (smoothingTailUpperQAt 31110000000 r : ℝ)
  have hOriginal : VerifiedHeight 30610000000 :=
    fun z hz ha hb hc hd => hHeight z hz ha hb hc (hd.trans (by norm_num))
  have hLow (s : Finset StripZero) :=
    endpoint_low_height_envelope_of_rosser_height hr hOriginal hRosser s
  have hHigh (s : Finset StripZero) := row_smoothing_tail_le_31110000000 hr hHeight hRosser s
  have hB : 0 ≤ B := add_nonneg (by simpa [low_zero_budget_eq hr] using hLow ∅) (by simpa using hHigh ∅)
  have hZ : zeroError r.m r.deltaQ r.uQ (rowEndpointX r) ≤ B := by
    unfold zeroError
    refine tsum_le_of_sum_le' hB (fun s => ?_)
    rw [← Finset.sum_filter_add_sum_filter_not s (fun ρ => |ρ.1.im| ≤ (30610000000 : ℝ))]
    exact add_le_add (by simpa [low_zero_budget_eq hr] using hLow s) (hHigh s)
  have hu := (row_reals_S10f hr).2.1
  have hE := sub_nonneg.mpr (Real.one_le_exp hu.le)
  have hX := (sq_nonneg (squareRootLowerQ r : ℝ)).trans (row_endpoint_bounds hr).2.2.2
  exact (endpoint_numeric_budget_31110000000 hr).trans_le
    (mul_le_mul_of_nonneg_left (by linarith) (mul_nonneg hE hX))

end LeanLab.KadiriLumley2014.Task807
