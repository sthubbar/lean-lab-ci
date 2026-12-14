/-
P0059 arXiv 1407.7902v1, page 4 display 2.19, page 5 display 2.28,
page 9 display 2.64 and page 13 Table 2.
The Table 2 zero sum with its own oscillatory bound on the first tail band.
AI wrote the Lean code. Binary Goldbach is open.
-/
import LeanLab.KadiriLumley2014.EndpointInitialZeros834
import LeanLab.KadiriLumley2014.Kernel259
import LeanLab.KadiriLumley2014.EndpointKernel834
import LeanLab.KadiriLumley2014.EndpointBandCount834
import LeanLab.KadiriLumley2014.EndpointOscillationCertificate834
import LeanLab.KadiriLumley2014.PositiveEnvelope807
import Batteries.Tactic.OpenPrivate

namespace LeanLab.KadiriLumley2014.Task834

open Finset Real Task64 Task92 Task259 Task399 Task796

open private StripZero squareRootLowerQ row_certificate_facts row_endpoint_bounds
  row_smoothing_coefficient_le lowZeroBudgetQ smoothingCoefficientQ zeroS3UpperQ low_zero_budget_eq
  from LeanLab.KadiriLumley2014.SPLIT_Decomp92_table_endpoint_budget
open private oscillationRootLowerQ secondOscillationRootLowerQ oscillatoryScaleQ
  oscillatoryBandAllowanceQ oscillatoryTailAllowanceQ
  from LeanLab.KadiriLumley2014.EndpointOscillationCertificate834
open private criticalReflect criticalReflect_re criticalReflect_im criticalReflect_order
  criticalReflect_involutive sum_le_of_reflection_pair
  from LeanLab.KadiriLumley2014.PositiveEnvelope807

/-- The factor in the oscillatory smoothing bound changes at the second cutoff. -/
private noncomputable def rowPhaseFactor (r : PrintedRow) (t : ℝ) : ℝ :=
  1 / (if t ≤ 30800000000 then (oscillationRootLowerQ r : ℝ)
    else (secondOscillationRootLowerQ r : ℝ)) + 1 / 10000

/-- Page 5 display 2.28 and page 13 Table 2. The rational coefficient
controls the smoothing transform throughout the first endpoint tail band. -/
private theorem row_oscillatory_smoothing_le {r : PrintedRow} (hr : r ∈ tableTwo)
    {s : ℂ} (hσ : 0 < s.re) (hσ1 : s.re ≤ 1)
    (hlo : (30610000000 : ℝ) < s.im) (hhi : s.im ≤ 91830000000) :
    ‖smoothingG r.m r.deltaQ r.uQ s‖ ≤
      (oscillatoryScaleQ r : ℝ) * rowPhaseFactor r s.im / s.im ^ (r.m + 1) := by
  let δ : ℝ := r.deltaQ
  let u : ℝ := r.uQ
  let l : ℝ := oscillationRootLowerQ r
  let L : ℝ := secondOscillationRootLowerQ r
  let q := if s.im ≤ 30800000000 then l else L
  obtain ⟨hq0, hq01, hq1, hq2, he⟩ := oscillation_row_certificates r hr
  obtain ⟨hδ, hu, _⟩ := row_reals_S10f hr
  have hτ : 0 < s.im := by linarith
  have hl : 0 < l := by
    change 0 < (oscillationRootLowerQ r : ℝ)
    exact_mod_cast hq0
  have hlL : l ≤ L := by
    change (oscillationRootLowerQ r : ℝ) ≤ (secondOscillationRootLowerQ r : ℝ)
    exact_mod_cast hq01
  have hq : 0 < q := by dsimp [q]; split_ifs <;> linarith
  have hq' : q ^ 2 ≤ (s.im * δ / 2) ^ 2 - (r.m : ℝ) * (r.m + 1) := by
    have hterm {T : ℝ} (hT : 0 ≤ T) (hTs : T ≤ s.im) :
        (T * δ / 2) ^ 2 ≤ (s.im * δ / 2) ^ 2 :=
      pow_le_pow_left₀ (by positivity)
        (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hTs hδ.le) (by positivity)) 2
    dsimp [q]
    split_ifs with hs
    · have h := (Rat.cast_le (K := ℝ)).mpr hq1
      push_cast at h
      exact h.trans (sub_le_sub_right (hterm (by norm_num) hlo.le) _)
    · have h := (Rat.cast_le (K := ℝ)).mpr hq2
      push_cast at h
      exact h.trans (sub_le_sub_right (hterm (by norm_num) (le_of_not_ge hs)) _)
  have hPos : (r.m : ℝ) * (r.m + 1) < (s.im * δ / 2) ^ 2 := by
    linarith [sq_pos_of_pos hq]
  have hInv : 1 / Real.sqrt ((s.im * δ / 2) ^ 2 - (r.m : ℝ) * (r.m + 1)) ≤ 1 / q :=
    one_div_le_one_div_of_le hq (Real.le_sqrt_of_sq_le hq')
  have hErr : (1 + δ) ^ (r.m + 1) - 1 + s.im * δ ^ 2 / 2 ≤ 1 / 10000 := by
    have h := (Rat.cast_le (K := ℝ)).mpr he
    push_cast at h
    linarith [mul_le_mul_of_nonneg_right hhi (sq_nonneg δ)]
  have hPhase : 0 ≤ rowPhaseFactor r s.im := by change 0 ≤ 1 / q + 1 / 10000; positivity
  have hG := smoothingG_norm_fourier_le r.m hδ hu hσ hσ1 hτ hPos
    (show 1 / Real.sqrt _ + _ ≤ rowPhaseFactor r s.im from add_le_add hInv hErr)
  have hu8 : u ≤ 1 / 10 ^ 8 := by
    have h := (Rat.cast_le (K := ℝ)).mpr (row_certificate_facts r hr).2.2.2.2.2.2.1
    push_cast at h
    exact h
  have hExp : Real.exp u + 1 ≤ 2.000001 := by
    have h := (Real.exp_le_exp.mpr hu8).trans
      (Real.exp_bound_div_one_sub_of_interval (by norm_num) (by norm_num))
    norm_num at h
    linarith
  have huE : u ≤ Real.exp u - 1 := by linarith [Real.add_one_le_exp u]
  have hK :
      (((2 * r.m + 1).factorial : ℝ) / r.m.factorial * (Real.exp u + 1) /
        ((Real.exp u - 1) * δ ^ r.m)) ≤ (oscillatoryScaleQ r : ℝ) := by
    unfold oscillatoryScaleQ
    push_cast
    apply div_le_div₀ (by positivity)
    · exact mul_le_mul_of_nonneg_left hExp (by positivity)
    · positivity
    · exact mul_le_mul_of_nonneg_right huE (by positivity)
  exact hG.trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hK hPhase) (by positivity))

/-- Page 7 display 2.47. Weighted positive reciprocal powers on the
oscillatory band are bounded by its rational allocation.
CONDITIONAL ON Rosser's count. -/
private theorem row_oscillatory_power_sum_le {r : PrintedRow} (hr : r ∈ tableTwo)
    (hCount : RosserCountBound) (s : Finset StripZero)
    (hs : ∀ z ∈ s, (30610000000 : ℝ) < z.1.im ∧ z.1.im ≤ 91830000000) :
    ∑ z ∈ s, rowPhaseFactor r z.1.im *
        ((analyticOrderNatAt riemannZeta (z : ℂ) : ℝ) / z.1.im ^ (r.m + 1)) ≤
      (oscillatoryBandAllowanceQ r : ℝ) := by
  classical
  let a := 1 / (oscillationRootLowerQ r : ℝ) + 1 / 10000
  let b := 1 / (secondOscillationRootLowerQ r : ℝ) + 1 / 10000
  let M (z : StripZero) := (analyticOrderNatAt riemannZeta (z : ℂ) : ℝ) / z.1.im ^ (r.m + 1)
  let t := s.filter (fun z => z.1.im ≤ 30800000000)
  have hm := (tableTwo_parameters r hr).1
  have hsum : ∑ z ∈ s, M z ≤ (zeroS3UpperQ r.m : ℝ) := by
    refine (finite_positive_power_le hm hCount s (fun z hz => (hs z hz).1)).trans ?_
    unfold zeroS3UpperQ
    push_cast
    exact zeroS3_rational_bound (by omega)
  have hsmall : ∑ z ∈ t, M z ≤ 700000000 / (30610000000 : ℝ) ^ (r.m + 1) :=
    endpoint_near_power_le r.m hCount t (fun z hz => by
      obtain ⟨hzs, hzh⟩ := Finset.mem_filter.mp hz
      exact ⟨(hs z hzs).1, hzh⟩)
  obtain ⟨haQ, halQ, _⟩ := oscillation_row_certificates r hr
  have haR : (0 : ℝ) < (oscillationRootLowerQ r : ℝ) := by exact_mod_cast haQ
  have habR : (oscillationRootLowerQ r : ℝ) ≤ (secondOscillationRootLowerQ r : ℝ) := by exact_mod_cast halQ
  have hb0 : 0 ≤ b := by have := haR.trans_le habR; dsimp [b]; positivity
  have hba : b ≤ a := add_le_add (one_div_le_one_div_of_le haR habR) le_rfl
  have hsplit : ∑ z ∈ s, rowPhaseFactor r z.1.im * M z =
      b * (∑ z ∈ s, M z) + (a - b) * (∑ z ∈ t, M z) := by
    dsimp only [t]
    rw [Finset.sum_filter, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro z _
    by_cases hz : z.1.im ≤ 30800000000
    · simp [rowPhaseFactor, hz, a, b]
      ring
    · simp [rowPhaseFactor, hz, b]
  rw [hsplit]
  refine (add_le_add (mul_le_mul_of_nonneg_left hsum hb0)
    (mul_le_mul_of_nonneg_left hsmall (sub_nonneg.mpr hba))).trans_eq ?_
  unfold oscillatoryBandAllowanceQ
  push_cast
  dsimp [a, b]
  ring


/-- Pages 8 and 9, displays 2.59 to 2.64. The oscillatory portion
of the actual endpoint zero sum fits its rational allowance.
CONDITIONAL ON the Rosser count. -/
private theorem row_oscillatory_near_sum_le {r : PrintedRow} (hr : r ∈ tableTwo)
    (hCount : RosserCountBound) (hX : (10 ^ 18 : ℝ) ≤ rowEndpointX r) (s : Finset StripZero) :
    ∑ z ∈ s.filter (fun z => (30610000000 : ℝ) < |z.1.im| ∧ |z.1.im| ≤ 91830000000),
      zeroSummand r.m r.deltaQ r.uQ (rowEndpointX r) z ≤
      (oscillatoryScaleQ r : ℝ) * (1 + 1 / 10 ^ 18) * (oscillatoryBandAllowanceQ r : ℝ) := by
  classical
  let X := rowEndpointX r
  let c := (oscillatoryScaleQ r : ℝ)
  let R : ℝ := 1 + 1 / 10 ^ 18
  let f := zeroSummand r.m r.deltaQ r.uQ X
  let p (t : ℝ) := (30610000000 : ℝ) < t ∧ t ≤ 91830000000
  let W (z : StripZero) := rowPhaseFactor r z.1.im *
    ((analyticOrderNatAt riemannZeta (z : ℂ) : ℝ) / z.1.im ^ (r.m + 1))
  have hX0 : 0 ≤ X := by dsimp [X]; linarith
  have hX1 : 1 ≤ X := by dsimp [X]; linarith
  obtain ⟨hδ, hu, _⟩ := row_reals_S10f hr
  have hc : 0 ≤ c := by
    dsimp [c, oscillatoryScaleQ]
    push_cast
    positivity
  have hR : 0 ≤ R := by dsimp [R]; positivity
  have hW (z : StripZero) (hz : p z.1.im) : 0 ≤ W z := by
    have hz0 : 0 < z.1.im := by linarith [hz.1]
    obtain ⟨hl, hL, _⟩ := oscillation_row_certificates r hr
    have hlR : (0 : ℝ) < (oscillationRootLowerQ r : ℝ) := by exact_mod_cast hl
    have hLR : (oscillationRootLowerQ r : ℝ) ≤ (secondOscillationRootLowerQ r : ℝ) := by exact_mod_cast hL
    have hPos : (0 : ℝ) < (secondOscillationRootLowerQ r : ℝ) := hlR.trans_le hLR
    unfold W rowPhaseFactor
    split_ifs <;> positivity
  have hPoint (z : StripZero) (hz : p z.1.im) : f z ≤ c * W z * X ^ (z.1.re - 1) := by
    have h := row_oscillatory_smoothing_le hr z.2.2.1 z.2.2.2.le hz.1 hz.2
    calc
      _ ≤ (analyticOrderNatAt riemannZeta (z : ℂ) : ℝ) *
          (c * rowPhaseFactor r z.1.im / z.1.im ^ (r.m + 1)) * X ^ (z.1.re - 1) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h (by positivity)) (Real.rpow_nonneg hX0 _)
      _ = _ := by dsimp [W]; ring
  have hInv : X⁻¹ ≤ 1 / 10 ^ 18 := by
    rw [one_div]
    exact inv_anti₀ (by norm_num) hX
  have hReflect (z : StripZero) (hz : p z.1.im) :
      f z + f (criticalReflect z) ≤ c * R * W z := by
    have h₁ := hPoint z hz
    have hZ' : p (criticalReflect z).1.im := by rwa [criticalReflect_im]
    have h₂ := hPoint (criticalReflect z) hZ'
    have hEq : W (criticalReflect z) = W z := by
      dsimp [W]
      rw [criticalReflect_im, criticalReflect_order]
    rw [hEq, criticalReflect_re, show 1 - z.1.re - 1 = -z.1.re by ring] at h₂
    have hrp : X ^ (z.1.re - 1) + X ^ (-z.1.re) ≤ R := by
      have h := reflected_power_le (a := 0) hX1 z.2.2.1.le
        (by simpa only [sub_zero] using z.2.2.2.le)
      simp only [neg_zero, Real.rpow_zero, zero_sub, Real.rpow_neg_one] at h
      exact h.trans (add_le_add le_rfl hInv)
    calc
      _ ≤ c * W z * X ^ (z.1.re - 1) + c * W z * X ^ (-z.1.re) := add_le_add h₁ h₂
      _ = c * W z * (X ^ (z.1.re - 1) + X ^ (-z.1.re)) := by ring
      _ ≤ _ := by
        simpa only [mul_right_comm] using mul_le_mul_of_nonneg_left hrp (mul_nonneg hc (hW z hz))
  have hpos (t : Finset StripZero) (ht : ∀ z ∈ t, 0 < z.1.im ∧ p z.1.im) :
      ∑ z ∈ t, f z ≤ c * R * (oscillatoryBandAllowanceQ r : ℝ) / 2 := by
    refine sum_le_of_reflection_pair f (fun z => c * R * W z)
      (zeroSummand_nonneg r.m r.deltaQ r.uQ hX0) criticalReflect_involutive
      (fun z => p z.1.im) (fun z hz => by rwa [criticalReflect_im]) t
      (fun z hz => (ht z hz).2) hReflect ?_
    intro w hw
    rw [← Finset.mul_sum]
    have h := mul_le_mul_of_nonneg_left (row_oscillatory_power_sum_le hr hCount w hw) (mul_nonneg hc hR)
    linarith
  have h := sum_abs_ordinate_le p s f (zeroSummand_conj hδ.le) hpos
  change (∑ z ∈ s.filter (fun z => p |z.1.im|), f z) ≤ _
  linarith

/-- Pages 7 to 9, displays 2.47 and 2.64. The two tail bands of the
actual zero sum fit the full-strip oscillatory certificate.
CONDITIONAL ON the Rosser count. -/
private theorem row_oscillatory_tail_le {r : PrintedRow} (hr : r ∈ tableTwo)
    (hCount : RosserCountBound) (s : Finset StripZero) :
    ∑ z ∈ s.filter (fun z => ¬ |z.1.im| ≤ (30610000000 : ℝ)),
      zeroSummand r.m r.deltaQ r.uQ (rowEndpointX r) z ≤ (oscillatoryTailAllowanceQ r : ℝ) := by
  classical
  let X := rowEndpointX r
  let q (t : ℝ) := (91830000000 : ℝ) < t
  let p (t : ℝ) := (30610000000 : ℝ) < t ∧ t ≤ 91830000000
  let f := zeroSummand r.m r.deltaQ r.uQ X
  let δ : ℝ := r.deltaQ
  let u : ℝ := r.uQ
  let c := higherFactor r.m δ * (Real.exp u + 1) / ((Real.exp u - 1) * δ ^ r.m)
  let R : ℝ := 1 + 1 / 10 ^ 18
  have hX : (10 ^ 18 : ℝ) ≤ X := by
    have hsq := (row_endpoint_bounds hr).2.2.2
    have hs : (10 ^ 9 : ℝ) ≤ (squareRootLowerQ r : ℝ) := by exact_mod_cast (row_certificate_facts r hr).1
    have h := (pow_le_pow_left₀ (by norm_num) hs 2).trans hsq
    norm_num at h ⊢
    exact h
  have hX1 : 1 ≤ X := by linarith
  have hm := (tableTwo_parameters r hr).1
  obtain ⟨hδ, hu, _⟩ := row_reals_S10f hr
  have hR : 0 ≤ R := by dsimp [R]; positivity
  have hInv : X⁻¹ ≤ 1 / 10 ^ 18 := by
    rw [one_div]
    exact inv_anti₀ (by norm_num) hX
  have hRpow (z : StripZero) : X ^ (z.1.re - 1) + X ^ (-z.1.re) ≤ R := by
    have h := reflected_power_le (a := 0) hX1 z.2.2.1.le
      (by simpa only [sub_zero] using z.2.2.2.le)
    simp only [neg_zero, Real.rpow_zero, zero_sub, Real.rpow_neg_one] at h
    exact h.trans (add_le_add le_rfl hInv)
  have hFar := finite_reflected_smoothing_le (m := r.m) hδ hu hX1 q
    (fun t ht => by dsimp [q] at ht; linarith) hR (fun z _ => hRpow z)
    (fun w hw => far_power_sum_le hm hCount w (fun z hz => (hw z hz).2)) s
  have hNear := row_oscillatory_near_sum_le hr hCount hX s
  have hsplit : ∑ z ∈ s.filter (fun z => ¬ |z.1.im| ≤ (30610000000 : ℝ)), f z =
      (∑ z ∈ s.filter (fun z => p |z.1.im|), f z) + ∑ z ∈ s.filter (fun z => q |z.1.im|), f z := by
    simp only [Finset.sum_filter, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro z _
    by_cases h₁ : (30610000000 : ℝ) < |z.1.im|
    · by_cases h₂ : |z.1.im| ≤ 91830000000 <;> simp [p, q, h₁, h₂, not_lt.mpr]
    · have h₂ : |z.1.im| ≤ 91830000000 := by linarith
      simp [p, q, h₁, h₂, not_lt.mpr]
  have hZ : zeroS3 2 ≤ (zeroS3UpperQ 2 : ℝ) := by
    unfold zeroS3UpperQ
    push_cast
    exact zeroS3_rational_bound (by decide)
  have hZ0 : 0 ≤ zeroS3 2 := by
    simpa using finite_positive_power_le (m := 2) (by decide) hCount ∅ (by simp)
  have hK : c ≤ (smoothingCoefficientQ r : ℝ) := row_smoothing_coefficient_le hr
  have hK0 : 0 ≤ c := by
    dsimp [c]
    have hF := higherFactor_nonneg_S10 r.m hδ.le
    have hE := sub_nonneg.mpr (Real.one_le_exp hu.le)
    positivity
  have hV : 0 < (91830000000 : ℝ) ^ (r.m - 2) := by positivity
  have hFar' : ∑ z ∈ s.filter (fun z => q |z.1.im|), f z ≤
      (smoothingCoefficientQ r : ℝ) * ((zeroS3UpperQ 2 : ℝ) / (91830000000 : ℝ) ^ (r.m - 2) * R) :=
    hFar.trans (mul_le_mul hK (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hZ hV.le) hR)
      (mul_nonneg (div_nonneg hZ0 hV.le) hR) (hK0.trans hK))
  change ∑ z ∈ s.filter (fun z => ¬ |z.1.im| ≤ (30610000000 : ℝ)), f z ≤ _
  rw [hsplit]
  refine (add_le_add hNear hFar').trans_eq ?_
  unfold oscillatoryTailAllowanceQ
  push_cast
  dsimp [R]
  ring

/-- Page 4 display 2.19, page 9 display 2.64 and page 13 Table 2.
The actual endpoint zero sum is summable and fits the budget.
CONDITIONAL ON the original verified height and Rosser's count. -/
theorem endpoint_zero_sum_of_height_and_count {r : PrintedRow} (hr : r ∈ tableTwo)
    (hHeight : VerifiedHeight 30610000000) (hCount : RosserCountBound) :
    Summable (zeroSummand r.m r.deltaQ r.uQ (rowEndpointX r)) ∧
      zeroError r.m r.deltaQ r.uQ (rowEndpointX r) ≤
        1 + (r.deltaQ : ℝ) / 2 - (endpointCostQ r : ℝ) - 1 / 10000 := by
  classical
  let B := (lowZeroBudgetQ r.logIndex : ℝ) + (oscillatoryTailAllowanceQ r : ℝ)
  have hFinite (s : Finset StripZero) :
      ∑ z ∈ s, zeroSummand r.m r.deltaQ r.uQ (rowEndpointX r) z ≤ B := by
    rw [← Finset.sum_filter_add_sum_filter_not s (fun z => |z.1.im| ≤ (30610000000 : ℝ))]
    have hLow := endpoint_low_height_envelope_of_rosser_height hr hHeight hCount s
    exact add_le_add (by simpa only [low_zero_budget_eq hr] using hLow)
      (row_oscillatory_tail_le hr hCount s)
  have hS := summable_of_sum_le
    (zeroSummand_nonneg r.m r.deltaQ r.uQ (row_endpoint_pos hr).2.le) hFinite
  have hBudget := (Rat.cast_le (K := ℝ)).mpr (oscillatory_allowance_fits r hr)
  push_cast at hBudget
  exact ⟨hS, (hS.tsum_le_of_sum_le hFinite).trans hBudget⟩

/-- Page 4 display 2.19, page 9 display 2.64 and page 13 Table 2.
The height-200 certificate and the oscillatory tail leave two remaining inputs.
CONDITIONAL ON the original height verification and the Rosser estimate above 200. -/
theorem endpoint_zero_sum_of_height_and_count_above_200 {r : PrintedRow} (hr : r ∈ tableTwo)
    (hHeight : ∀ z : ℂ, riemannZeta z = 0 → 0 ≤ z.re → z.re ≤ 1 →
      200 < z.im → z.im ≤ 30610000000 → z.re = 1 / 2)
    (hCount : ∀ T : ℝ, 200 < T → |zeroCount T - countMain T| ≤ countRemainder T) :
    Summable (zeroSummand r.m r.deltaQ r.uQ (rowEndpointX r)) ∧
      zeroError r.m r.deltaQ r.uQ (rowEndpointX r) ≤
        1 + (r.deltaQ : ℝ) / 2 - (endpointCostQ r : ℝ) - 1 / 10000 := by
  refine endpoint_zero_sum_of_height_and_count hr ?_ (rosserCountBound_of_above_200 hCount)
  intro z hz h0 h1 hg hTop
  rcases le_or_gt z.im 200 with h | h
  · exact verified_height_through_200 z hz h0 h1 hg h
  · exact hHeight z hz h0 h1 h hTop


/-- Page 9 display 2.64 and page 13 Table 2. The full sealed endpoint
inequality follows from the elementary costs and the oscillatory zero bound.
CONDITIONAL ON the original height verification and the Rosser estimate above 200. -/
theorem table_endpoint_budget_of_height_and_count_above_200 {r : PrintedRow} (hr : r ∈ tableTwo)
    (hHeight : ∀ z : ℂ, riemannZeta z = 0 → 0 ≤ z.re → z.re ≤ 1 →
      200 < z.im → z.im ≤ 30610000000 → z.re = 1 / 2)
    (hCount : ∀ T : ℝ, 200 < T → |zeroCount T - countMain T| ≤ countRemainder T) :
    (2.05022 * 10 ^ (-3 : ℤ)) * Real.sqrt (rowEndpointX r) +
      tailCoefficient r.deltaQ r.uQ (rowEndpointX r) * tailMass r.m ((r.aQ : ℝ) + 1 / 10000) /
        (∫ t in (0 : ℝ)..1, weight r.m t) + (r.uQ : ℝ) / (2 * rowEndpointX r) <
      (Real.exp r.uQ - 1) * rowEndpointX r *
        (1 + (r.deltaQ : ℝ) / 2 - zeroError r.m r.deltaQ r.uQ (rowEndpointX r)) := by
  obtain ⟨hu, hX⟩ := row_endpoint_pos hr
  have hcost := endpoint_cost_le hr
  have hzeros := (endpoint_zero_sum_of_height_and_count_above_200 hr hHeight hCount).2
  exact (Task301.normalizedBudget_lt_iff r.m r.deltaQ _ hu hX).mp
    (by linarith only [hcost, hzeros])

/-- Page 4 display 2.19. The absolute zero series converges at every
Table 2 row endpoint by the integrated explicit formula. -/
theorem endpoint_zero_sum_summable {r : PrintedRow} (hr : r ∈ tableTwo) :
    Summable (zeroSummand r.m r.deltaQ r.uQ (rowEndpointX r)) := by
  obtain ⟨hδ, hu, _⟩ := row_reals_S10f hr
  have hm : 0 < r.m := by
    have h := (tableTwo_parameters r hr).1
    omega
  exact absolute_zero_summable hm hδ hu (row_endpoint_pos hr).2

end LeanLab.KadiriLumley2014.Task834
