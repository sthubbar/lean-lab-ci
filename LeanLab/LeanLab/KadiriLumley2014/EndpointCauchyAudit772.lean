/-
P0059 arXiv 1407.7902v1 page 8 display 2.58, page 10 Lemma 3.1 and page 13 Table 2.
Size check for the Cauchy Schwarz substitute in the third zero band.
AI wrote this Lean code. Goldbach is open.
-/
import LeanLab.KadiriLumley2014.EndpointLowZeros772
import LeanLab.KadiriLumley2014.Rodrigues

namespace LeanLab.KadiriLumley2014.Task92

open Real Set MeasureTheory intervalIntegral Task64 Task259

/-- The absolute Rodrigues integral on page 10 with the derivative normalization. -/
theorem higherFactor_eq_shiftedLegendre_integral (m : ℕ) (δ : ℝ) :
    higherFactor m δ = (4 : ℝ) ^ m * m.factorial *
      (∫ t in (0 : ℝ)..1, (1 + δ * t) ^ (m + 1) * |shiftedLegendreValue m t|) /
      (∫ t in (0 : ℝ)..1, weight m t) := by
  have hfactor : (0 : ℝ) ≤ (4 : ℝ) ^ m * m.factorial := by positivity
  have heq : (fun t : ℝ => (1 + δ * t) ^ (m + 1) * |iteratedDeriv m (weight m) t|) =
      fun t => ((4 : ℝ) ^ m * m.factorial) *
        ((1 + δ * t) ^ (m + 1) * |shiftedLegendreValue m t|) := by
    funext t
    rw [weight_rodrigues, abs_mul, abs_of_nonneg hfactor]
    ring
  unfold higherFactor
  rw [heq, intervalIntegral.integral_const_mul]

/-- At the first row, using the Lemma 3.1 bound in display 2.58 exceeds the recorded third-band budget. -/
theorem row_zero_sigma2_cauchy_exceeds_budget :
    let r : PrintedRow := ⟨0, 5, 35800, 272519712, 92, 2129, 36082898⟩
    envelopeB2BudgetS1k r.logIndex <
      2 * lambdaHigher r.m r.deltaQ / ((Real.exp ((r.uQ : ℝ) / 2) - 1) * (r.deltaQ : ℝ) ^ r.m) *
        zeroS2 r.m r.height * rowEndpointX r ^ (-(1 / 2) : ℝ) := by
  dsimp [envelopeB2BudgetS1k]
  let δ : ℝ := 0.0000000358
  let u : ℝ := 0.00000000716
  let T : ℝ := 272519712
  let H : ℝ := 30610000000
  let X : ℝ := (4 * 10 ^ 18) / (Real.exp u * (1 + δ))
  let L : ℝ := ((1 + 5 * 17.5) / (25 * T ^ 5) - (1 + 5 * 23) / (25 * H ^ 5))
  have hδ : 0 < δ := by norm_num [δ]
  have hu : 0 < u / 2 := by norm_num [u]
  have hT : 1 < T := by norm_num [T]
  have hlo : 17.5 ≤ Real.log (T / (2 * π)) := by
    rw [Real.le_log_iff_exp_le (by positivity : 0 < T / (2 * π)), le_div_iff₀ (by positivity)]
    have h17 : Real.exp 17 ≤ (2.72 : ℝ) ^ 17 := by
      rw [show (17 : ℝ) = ((17 : ℕ) : ℝ) by norm_num, ← Real.exp_one_pow]
      exact pow_le_pow_left₀ (Real.exp_pos _).le (by linarith [Real.exp_one_lt_d9]) _
    have hh : Real.exp (1 / 2) ≤ 1.65 := by
      rw [Real.exp_half]
      exact Real.sqrt_le_iff.mpr ⟨by norm_num, by linarith [Real.exp_one_lt_d9]⟩
    rw [show (17.5 : ℝ) = 17 + 1 / 2 by norm_num, Real.exp_add]
    have hπ := Real.pi_lt_d4.le
    calc
      _ ≤ (2.72 : ℝ) ^ 17 * 1.65 * (2 * 3.1416) := by gcongr
      _ ≤ T := by norm_num [T]
  have hhi : Real.log (H / (2 * π)) ≤ 23 := by
    rw [Real.log_le_iff_le_exp (by positivity : 0 < H / (2 * π)), div_le_iff₀ (by positivity)]
    have h23 : (2.7 : ℝ) ^ 23 ≤ Real.exp 23 := by
      rw [show (23 : ℝ) = ((23 : ℕ) : ℝ) by norm_num, ← Real.exp_one_pow]
      exact pow_le_pow_left₀ (by norm_num) (by linarith [Real.exp_one_gt_d9]) _
    have hπ : (3 : ℝ) ≤ π := Real.pi_gt_three.le
    calc
      H ≤ (2.7 : ℝ) ^ 23 * (2 * 3) := by norm_num [H]
      _ ≤ _ := by gcongr
  have hzero : L / 6.284 ≤ zeroS2 5 T := by
    have hL : 0 ≤ L := by norm_num [L, T, H]
    have hlog : 0 < Real.log T := Real.log_pos hT
    have hshift : 0 < Real.log (T / (2 * π)) := by linarith
    have hq : 0 ≤ countQ T := by unfold countQ; positivity
    have hrem : 0 ≤ countRemainder T := by
      have hlog1 : 1 ≤ Real.log T := (Real.le_log_iff_exp_le (by linarith)).mpr
        (Real.exp_one_lt_three.le.trans (by norm_num [T]))
      have := Real.log_nonneg hlog1
      unfold countRemainder
      positivity
    have hbase : (1 / 6.284 : ℝ) ≤ 1 / (2 * π) + countQ T := by
      have hπ : 2 * π ≤ 6.284 := by linarith [Real.pi_lt_d4]
      have hrecip := div_le_div_of_nonneg_left zero_le_one (by positivity : 0 < 2 * π) hπ
      linarith
    have hdiff : L ≤ (1 + 5 * Real.log (T / (2 * π))) / (25 * T ^ 5) -
        (1 + 5 * Real.log (H / (2 * π))) / (25 * H ^ 5) := by
      dsimp only [L]
      gcongr
    have hp := mul_le_mul hbase hdiff hL (by positivity : 0 ≤ 1 / (2 * π) + countQ T)
    unfold zeroS2
    norm_num only [Nat.cast_ofNat, Nat.reduceAdd] at *
    have htail : 0 ≤ 2 * countRemainder T / T ^ 6 := by positivity
    linarith
  have hlambda : 39916800 / (120 * 3.317 : ℝ) ≤ lambdaHigher 5 δ := by
    have hsq : (1 : ℝ) ≤ ((1 + δ) ^ 13 - 1) / (δ * 13) := by
      rw [le_div_iff₀ (by positivity)]
      norm_num [δ]
    have hK := Real.le_sqrt_of_sq_le (x := (1 : ℝ)) (by norm_num; exact hsq)
    have hs : Real.sqrt 11 ≤ (3.317 : ℝ) := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
    have hcalc : (39916800 : ℝ) / (120 * 3.317) ≤
        Real.sqrt (((1 + δ) ^ 13 - 1) / (δ * 13)) * 39916800 / (120 * Real.sqrt 11) :=
      div_le_div₀ (by norm_num) (le_mul_of_one_le_left (by norm_num) hK)
        (by positivity) (mul_le_mul_of_nonneg_left hs (by norm_num))
    convert hcalc using 1
    norm_num [lambdaHigher, Nat.factorial]
  have he : Real.exp (u / 2) - 1 ≤ (u / 2) / (1 - u / 2) := by
    have h := Real.exp_bound_div_one_sub_of_interval hu.le (by norm_num [u] : u / 2 < 1)
    have heq : 1 / (1 - u / 2) - 1 = (u / 2) / (1 - u / 2) := by
      field_simp [show 1 - u / 2 ≠ 0 by norm_num [u]]
      ring
    linarith
  have hx : (2000000000 : ℝ)⁻¹ ≤ X ^ (-(1 / 2) : ℝ) := by
    have hX : 0 < X := by unfold X; positivity
    have hd : 1 ≤ Real.exp u * (1 + δ) :=
      one_le_mul_of_one_le_of_one_le (Real.one_le_exp (by norm_num [u])) (by linarith)
    have hs : X ≤ (2000000000 : ℝ) ^ 2 := by
      dsimp [X]
      rw [div_le_iff₀ (by positivity)]
      rw [show (4 * 10 ^ 18 : ℝ) = (2000000000 : ℝ) ^ 2 by norm_num]
      exact le_mul_of_one_le_right (by positivity) hd
    rw [Real.rpow_neg hX.le, ← Real.sqrt_eq_rpow]
    exact inv_anti₀ (Real.sqrt_pos.mpr hX) (Real.sqrt_le_iff.mpr ⟨by norm_num, hs⟩)
  have hnum : (0.154281 : ℝ) <
      2 * (39916800 / (120 * 3.317 : ℝ)) / ((u / 2 / (1 - u / 2)) * δ ^ 5) *
        (L / 6.284) * (2000000000 : ℝ)⁻¹ := by norm_num [L, T, H, u, δ]
  have hcomp : 2 * (39916800 / (120 * 3.317 : ℝ)) / ((u / 2 / (1 - u / 2)) * δ ^ 5) *
        (L / 6.284) * (2000000000 : ℝ)⁻¹ ≤
      2 * lambdaHigher 5 δ / ((Real.exp (u / 2) - 1) * δ ^ 5) * zeroS2 5 T * X ^ (-(1 / 2) : ℝ) := by
    have hL : 0 ≤ L := by norm_num [L, T, H]
    have he0 : 0 < Real.exp (u / 2) - 1 := sub_pos.mpr (Real.one_lt_exp_iff.mpr hu)
    gcongr
  convert hnum.trans_le hcomp using 1
  norm_num [rowEndpointX, PrintedRow.threshold, PrintedRow.deltaQ, PrintedRow.uQ, evenBase, δ, u, T, X]

set_option maxHeartbeats 800000 in
/-- Absolute integral of the ordinary degree-five Legendre polynomial. -/
private theorem legendre_five_integral_aux :
    (∫ x in (0 : ℝ)..1, |x * (63 * x ^ 4 - 70 * x ^ 2 + 15) / 8|) =
      1 / 16 + 40 * Real.sqrt 70 / 1701 := by
  let p (x : ℝ) := x * (63 * x ^ 4 - 70 * x ^ 2 + 15) / 8
  let q (x : ℝ) := (21 * x ^ 6 - 35 * x ^ 4 + 15 * x ^ 2) / 16
  let D := Real.sqrt 70
  let a := (35 - 2 * D) / 63
  let b := (35 + 2 * D) / 63
  have hD := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 70)
  have hD0 : 0 ≤ D := Real.sqrt_nonneg _
  have hDsq : D ^ 2 = 70 := hD
  have hD9 : D ≤ 9 := by nlinarith
  have ha : 0 ≤ a := by dsimp [a]; linarith
  have hab : a ≤ b := by dsimp [a, b]; linarith
  have hb : b ≤ 1 := by dsimp [b]; linarith
  let A := Real.sqrt a
  let B := Real.sqrt b
  have hA : 0 ≤ A := Real.sqrt_nonneg _
  have hB : 0 ≤ B := Real.sqrt_nonneg _
  have hAB : A ≤ B := Real.sqrt_le_sqrt hab
  have hB1 : B ≤ 1 := Real.sqrt_le_iff.mpr ⟨by norm_num, by simpa using hb⟩
  have hA2 : A ^ 2 = a := Real.sq_sqrt ha
  have hB2 : B ^ 2 = b := Real.sq_sqrt (ha.trans hab)
  have hfac (x : ℝ) : p x = (63 / 8) * x * ((x ^ 2 - a) * (x ^ 2 - b)) := by
    dsimp [p, a, b]
    linear_combination (x / 126) * hDsq
  have hp : Continuous p := by dsimp only [p]; fun_prop
  have hderiv (x : ℝ) : HasDerivAt q (p x) x := by
    have h := ((((hasDerivAt_pow 6 x).const_mul 21).sub ((hasDerivAt_pow 4 x).const_mul 35)).add
      ((hasDerivAt_pow 2 x).const_mul 15)).div_const 16
    convert h using 1
    dsimp [p]
    ring
  have hInt (u v : ℝ) : (∫ x in u..v, p x) = q v - q u :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hderiv x) (hp.intervalIntegrable _ _)
  have hsign₁ (x) (hx : x ∈ Icc 0 A) : 0 ≤ p x := by
    rw [hfac]
    have hxa : x ^ 2 ≤ a := (pow_le_pow_left₀ hx.1 hx.2 2).trans_eq hA2
    exact mul_nonneg (by positivity [hx.1])
      (mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr hxa) (sub_nonpos.mpr (hxa.trans hab)))
  have hsign₂ (x) (hx : x ∈ Icc A B) : p x ≤ 0 := by
    rw [hfac]
    have hxa : a ≤ x ^ 2 := hA2.symm.le.trans (pow_le_pow_left₀ hA hx.1 2)
    have hxb : x ^ 2 ≤ b := (pow_le_pow_left₀ (hA.trans hx.1) hx.2 2).trans_eq hB2
    exact mul_nonpos_of_nonneg_of_nonpos (by positivity [hA.trans hx.1])
      (mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hxa) (sub_nonpos.mpr hxb))
  have hsign₃ (x) (hx : x ∈ Icc B 1) : 0 ≤ p x := by
    rw [hfac]
    have hxb : b ≤ x ^ 2 := hB2.symm.le.trans (pow_le_pow_left₀ hB hx.1 2)
    exact mul_nonneg (by positivity [hB.trans hx.1])
      (mul_nonneg (sub_nonneg.mpr (hab.trans hxb)) (sub_nonneg.mpr hxb))
  have hI₁ : (∫ x in (0 : ℝ)..A, |p x|) = ∫ x in (0 : ℝ)..A, p x := by
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le hA]
    exact fun x hx => abs_of_nonneg (hsign₁ x hx)
  have hI₂ : (∫ x in A..B, |p x|) = -(∫ x in A..B, p x) := by
    rw [← intervalIntegral.integral_neg]
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le hAB]
    exact fun x hx => abs_of_nonpos (hsign₂ x hx)
  have hI₃ : (∫ x in B..1, |p x|) = ∫ x in B..1, p x := by
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le hB1]
    exact fun x hx => abs_of_nonneg (hsign₃ x hx)
  change (∫ x in (0 : ℝ)..1, |p x|) = _
  rw [← intervalIntegral.integral_add_adjacent_intervals (hp.abs.intervalIntegrable 0 B)
      (hp.abs.intervalIntegrable B 1),
    ← intervalIntegral.integral_add_adjacent_intervals (hp.abs.intervalIntegrable 0 A)
      (hp.abs.intervalIntegrable A B), hI₁, hI₂, hI₃, hInt, hInt, hInt]
  have hq (x : ℝ) : q x = (21 * (x ^ 2) ^ 3 - 35 * (x ^ 2) ^ 2 + 15 * x ^ 2) / 16 := by
    dsimp [q]
    ring
  rw [hq A, hq B, hA2, hB2]
  change _ = 1 / 16 + 40 * D / 1701
  dsimp [q, a, b]
  linear_combination -(D * 2 / 11907) * hDsq

/-- Exact unweighted absolute Rodrigues integral in degree five for the first Table 2 row. -/
theorem shifted_legendre_five_abs_integral :
    (∫ t in (0 : ℝ)..1, |shiftedLegendreValue 5 t|) = 1 / 16 + 40 * Real.sqrt 70 / 1701 := by
  let p (x : ℝ) := x * (63 * x ^ 4 - 70 * x ^ 2 + 15) / 8
  have hpoly (t : ℝ) : shiftedLegendreValue 5 t = p (1 - 2 * t) := by
    norm_num [shiftedLegendreValue, Polynomial.shiftedLegendre, Finset.sum_range_succ, Nat.choose, p]
    ring
  have hcont : Continuous (fun x => |p x|) := by dsimp only [p]; fun_prop
  have hneg : (∫ x in (-1 : ℝ)..0, |p x|) = ∫ x in (0 : ℝ)..1, |p x| := by
    have h := intervalIntegral.integral_comp_neg (a := (0 : ℝ)) (b := 1) (fun x => |p x|)
    norm_num only [neg_zero] at h
    rw [← h]
    apply intervalIntegral.integral_congr
    intro x _
    change |p (-x)| = |p x|
    rw [show p (-x) = -p x by dsimp [p]; ring, abs_neg]
  simp_rw [hpoly]
  rw [intervalIntegral.integral_comp_sub_mul (fun x => |p x|) (c := (2 : ℝ)) (by norm_num) 1]
  norm_num only [mul_zero, sub_zero, mul_one]
  rw [
    ← intervalIntegral.integral_add_adjacent_intervals (hcont.intervalIntegrable (-1) 0)
      (hcont.intervalIntegrable 0 1), hneg]
  simp only [smul_eq_mul]
  have h := legendre_five_integral_aux
  change (∫ x in (0 : ℝ)..1, |p x|) = _ at h
  rw [h]
  ring

/-- The weighted derivative coefficient of display 2.58 in degree five. -/
theorem higherFactor_five_le {δ : ℝ} (hδ : 0 ≤ δ) :
    higherFactor 5 δ ≤ 332640 * (1 + δ) ^ 6 * 0.259245451 := by
  let f : ℝ → ℝ := fun t => |shiftedLegendreValue 5 t|
  have hf : Continuous f := by
    unfold f shiftedLegendreValue
    exact (Polynomial.continuous _).abs
  have hweighted : Continuous (fun t : ℝ => (1 + δ * t) ^ 6 * f t) := by fun_prop
  have hupper : Continuous (fun t : ℝ => (1 + δ) ^ 6 * f t) := continuous_const.mul hf
  have hI : (∫ t in (0 : ℝ)..1, (1 + δ * t) ^ 6 * f t) ≤
      (1 + δ) ^ 6 * ∫ t in (0 : ℝ)..1, f t := by
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_mono_on (by norm_num) (hweighted.intervalIntegrable _ _)
      (hupper.intervalIntegrable _ _)
    intro t ht
    have hpt : 0 ≤ 1 + δ * t := by positivity [ht.1]
    exact mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ hpt (by nlinarith [mul_nonneg hδ (sub_nonneg.mpr ht.2)]) 6) (abs_nonneg _)
  have hroot : Real.sqrt 70 ≤ 8.366600266 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
  have hIf : (∫ t in (0 : ℝ)..1, f t) ≤ 0.259245451 := by
    change (∫ t in (0 : ℝ)..1, |shiftedLegendreValue 5 t|) ≤ _
    rw [shifted_legendre_five_abs_integral]
    linarith
  have hI' := hI.trans (mul_le_mul_of_nonneg_left hIf (by positivity : 0 ≤ (1 + δ) ^ 6))
  have heq : higherFactor 5 δ = 332640 * (∫ t in (0 : ℝ)..1, (1 + δ * t) ^ 6 * f t) := by
    rw [higherFactor_eq_shiftedLegendre_integral, weight_mass]
    norm_num [Nat.factorial, f]
    ring
  rw [heq, mul_assoc]
  exact mul_le_mul_of_nonneg_left hI' (by norm_num)

/-- A rational upper bound for the S2 formula of display 2.41 at the first Table 2 row. -/
private theorem zeroS2_first_row_le :
    zeroS2 5 272519712 ≤ (1 / (2 * 3.141592) + 0.000000001) *
      (1 + 5 * 17.585345) / (25 * (272519712 : ℝ) ^ 5) + 16 / (272519712 : ℝ) ^ 6 := by
  let T : ℝ := 272519712
  let H : ℝ := 30610000000
  have hT : 0 < T := by norm_num [T]
  have hH : 0 < H := by norm_num [H]
  have hπ : (3.141592 : ℝ) ≤ π := Real.pi_gt_d6.le
  have h2π : 0 < 2 * π := by positivity
  have htlog : Real.log (T / (2 * π)) ≤ 17.585345 := by
    have h := log_ratio_le_of_exp_series (T := T) (k := 17) (f := 0.585345) hT (by norm_num)
      (by norm_num [T, Finset.sum_range_succ, Nat.factorial])
    norm_num at h ⊢
    exact h
  have hStrong : 16 ≤ Real.log (T / (2 * π)) := by
    rw [Real.le_log_iff_exp_le (by positivity), le_div_iff₀ h2π]
    have h16 : Real.exp 16 ≤ (2.8 : ℝ) ^ 16 := by
      rw [show (16 : ℝ) = ((16 : ℕ) : ℝ) by norm_num, ← Real.exp_one_pow]
      exact pow_le_pow_left₀ (Real.exp_pos _).le (by linarith [Real.exp_one_lt_d9]) 16
    exact (mul_le_mul h16 (by linarith [Real.pi_lt_four] : 2 * π ≤ 8)
      h2π.le (by norm_num)).trans (by norm_num [T])
  have hHlog : 0 ≤ Real.log (H / (2 * π)) := by
    apply Real.log_nonneg
    rw [le_div_iff₀ h2π]
    linarith [Real.pi_lt_four, show (8 : ℝ) ≤ H by norm_num [H]]
  have hlog1 : 1 ≤ Real.log T := (Real.le_log_iff_exp_le hT).mpr
    (Real.exp_one_lt_three.le.trans (by norm_num [T]))
  have hlog : Real.log T ≤ 20 := by
    rw [Real.log_le_iff_le_exp hT, show (20 : ℝ) = ((20 : ℕ) : ℝ) by norm_num, ← Real.exp_one_pow]
    exact (by norm_num [T] : T ≤ (2.7 : ℝ) ^ 20).trans
      (pow_le_pow_left₀ (by norm_num) (by linarith [Real.exp_one_gt_d9]) _)
  have hloglog : Real.log (Real.log T) ≤ 4 := by
    rw [Real.log_le_iff_le_exp (by linarith), show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, ← Real.exp_one_pow]
    exact hlog.trans ((by norm_num : (20 : ℝ) ≤ 2.7 ^ 4).trans
      (pow_le_pow_left₀ (by norm_num) (by linarith [Real.exp_one_gt_d9]) _))
  have hR : countRemainder T ≤ 8 := by unfold countRemainder; linarith
  have hQ0 : 0 ≤ countQ T := by
    have hlog0 : 0 ≤ Real.log T := by linarith
    have htlog0 : 0 ≤ Real.log (T / (2 * π)) := by linarith
    unfold countQ
    positivity
  have hQ : countQ T ≤ 0.000000001 := by
    unfold countQ
    have hlog0 : 0 < Real.log T := by linarith
    have htlog0 : 0 < Real.log (T / (2 * π)) := by linarith
    rw [div_le_iff₀ (by positivity)]
    have hprod : (16 : ℝ) ≤ Real.log T * Real.log (T / (2 * π)) := by
      simpa using mul_le_mul hlog1 hStrong (by norm_num : (0 : ℝ) ≤ 16) hlog0.le
    have h := mul_le_mul_of_nonneg_left hprod (show 0 ≤ 0.000000001 * T by positivity)
    have hnum' : 0.137 * Real.log T + 0.443 ≤ 0.000000001 * T * 16 := by
      norm_num [T]
      linarith
    linarith only [h, hnum']
  have hA : 1 / (2 * π) + countQ T ≤ 1 / (2 * 3.141592) + 0.000000001 :=
    add_le_add (div_le_div_of_nonneg_left zero_le_one (by norm_num) (by linarith)) hQ
  have hA0 : 0 ≤ 1 / (2 * π) + countQ T := by positivity
  have hp : (1 + 5 * Real.log (T / (2 * π))) / (25 * T ^ 5) -
      (1 + 5 * Real.log (H / (2 * π))) / (25 * H ^ 5) ≤ (1 + 5 * 17.585345) / (25 * T ^ 5) :=
    (sub_le_self _ (by positivity)).trans (div_le_div_of_nonneg_right (by linarith) (by positivity))
  have htop : 0 ≤ (1 + 5 * 17.585345) / (25 * T ^ 5) := by positivity
  have hmain := (mul_le_mul_of_nonneg_left hp hA0).trans (mul_le_mul_of_nonneg_right hA htop)
  have htail : 2 * countRemainder T / T ^ 6 ≤ 16 / T ^ 6 := by gcongr; linarith
  have hsum := add_le_add hmain htail
  rw [← mul_div_assoc] at hsum
  convert hsum using 1
  norm_num [zeroS2, T, H]

/-- The actual derivative factor in display 2.58 fits the first Table 2 row. -/
theorem row_zero_sigma2_derivative_le_budget :
    let r : PrintedRow := ⟨0, 5, 35800, 272519712, 92, 2129, 36082898⟩
    2 * higherFactor r.m r.deltaQ / ((Real.exp ((r.uQ : ℝ) / 2) - 1) * (r.deltaQ : ℝ) ^ r.m) *
      zeroS2 r.m r.height * rowEndpointX r ^ (-(1 / 2) : ℝ) ≤ envelopeB2BudgetS1k r.logIndex := by
  dsimp [envelopeB2BudgetS1k]
  let δ : ℝ := 0.0000000358
  let u : ℝ := 0.00000000716
  let T : ℝ := 272519712
  let X : ℝ := (4 * 10 ^ 18) / (Real.exp u * (1 + δ))
  let F : ℝ := 332640 * (1 + δ) ^ 6 * 0.259245451
  let S : ℝ := (1 / (2 * 3.141592) + 0.000000001) * (1 + 5 * 17.585345) / (25 * T ^ 5) + 16 / T ^ 6
  have hδ : 0 < δ := by norm_num [δ]
  have hu : 0 < u / 2 := by norm_num [u]
  have hden : u / 2 * δ ^ 5 ≤ (Real.exp (u / 2) - 1) * δ ^ 5 := by
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    linarith [Real.add_one_le_exp (u / 2)]
  have hf := higherFactor_five_le hδ.le
  have hz : 0 ≤ higherFactor 5 δ := higherFactor_nonneg_S10 5 hδ.le
  have hXp : 0 < X := by dsimp [X]; positivity
  have hx : X ^ (-(1 / 2) : ℝ) ≤ 1.0000001 / 2000000000 := by
    have he : Real.exp u ≤ 1 / (1 - u) :=
      Real.exp_bound_div_one_sub_of_interval (by norm_num [u]) (by norm_num [u])
    have hd : Real.exp u * (1 + δ) ≤ (1.0000001 : ℝ) ^ 2 := by
      refine (mul_le_mul_of_nonneg_right he (by positivity)).trans ?_
      norm_num [δ, u]
    have hY : 0 < Real.exp u * (1 + δ) := by positivity
    have hs := (Real.sqrt_le_iff.mpr ⟨by norm_num, hd⟩ : √(Real.exp u * (1 + δ)) ≤ 1.0000001)
    dsimp only [X]
    rw [Real.div_rpow (by norm_num) hY.le, Real.rpow_neg (by norm_num), Real.rpow_neg hY.le,
      ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow, div_inv_eq_mul,
      show (4 * 10 ^ 18 : ℝ) = 2000000000 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [div_eq_mul_inv, mul_comm (1.0000001 : ℝ)]
    exact mul_le_mul_of_nonneg_left hs (by norm_num)
  have hquot : 2 * higherFactor 5 δ / ((Real.exp (u / 2) - 1) * δ ^ 5) ≤ 2 * F / (u / 2 * δ ^ 5) :=
    div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hf (by norm_num)) (by positivity) hden
  have hquot0 : 0 ≤ 2 * higherFactor 5 δ / ((Real.exp (u / 2) - 1) * δ ^ 5) := by
    have hE := sub_nonneg.mpr (Real.one_le_exp hu.le)
    positivity
  have hS0 : 0 ≤ S := by norm_num [S, T]
  have hF0 : 0 ≤ 2 * F / (u / 2 * δ ^ 5) := by dsimp [F]; positivity
  have hcomp : 2 * higherFactor 5 δ / ((Real.exp (u / 2) - 1) * δ ^ 5) * zeroS2 5 T *
      X ^ (-(1 / 2) : ℝ) ≤ (2 * F / (u / 2 * δ ^ 5)) * S * (1.0000001 / 2000000000) := by
    have htop := (mul_le_mul_of_nonneg_left zeroS2_first_row_le hquot0).trans
      (mul_le_mul_of_nonneg_right hquot hS0)
    exact (mul_le_mul_of_nonneg_right htop (by positivity)).trans
      (mul_le_mul_of_nonneg_left hx (mul_nonneg hF0 hS0))
  have hfinal := hcomp.trans (show (2 * F / (u / 2 * δ ^ 5)) * S * (1.0000001 / 2000000000) ≤
    0.154281 by norm_num [δ, u, T, F, S])
  convert hfinal using 1
  norm_num [rowEndpointX, PrintedRow.threshold, PrintedRow.deltaQ, PrintedRow.uQ, evenBase, δ, u, T, X]

/-- The third-band inequality on the first row of Table 2.
CONDITIONAL ON the verified height and Rosser count. -/
theorem endpoint_sigma2_first_row_le_budget (hRH : VerifiedHeight 30610000000) (hCount : RosserCountBound)
    (s : Finset {z : ℂ // riemannZeta z = 0 ∧ 0 < z.re ∧ z.re < 1}) :
    let r : PrintedRow := ⟨0, 5, 35800, 272519712, 92, 2129, 36082898⟩
    ∑ ρ ∈ s.filter (fun ρ => (r.height : ℝ) < |ρ.1.im| ∧ |ρ.1.im| ≤ 30610000000),
        zeroSummand r.m r.deltaQ r.uQ (rowEndpointX r) ρ ≤ envelopeB2BudgetS1k r.logIndex := by
  dsimp only
  let r : PrintedRow := ⟨0, 5, 35800, 272519712, 92, 2129, 36082898⟩
  have hmem : r ∈ tableTwo := by decide +kernel
  obtain ⟨hδ, hu, _⟩ := row_reals_S10f hmem
  have hX : 0 ≤ rowEndpointX r := by
    unfold rowEndpointX PrintedRow.threshold
    norm_num [r, evenBase]
    positivity
  change ∑ ρ ∈ s.filter (fun ρ => (r.height : ℝ) < |ρ.1.im| ∧ |ρ.1.im| ≤ 30610000000),
      zeroSummand r.m r.deltaQ r.uQ (rowEndpointX r) ρ ≤ envelopeB2BudgetS1k r.logIndex
  exact (sigma2_smoothing_sum_le (by decide : 2 ≤ r.m) hδ hu hX
    (by norm_num [r] : (1132491 : ℝ) ≤ r.height) (by norm_num [r]) hRH hCount s).trans
    row_zero_sigma2_derivative_le_budget

end LeanLab.KadiriLumley2014.Task92
