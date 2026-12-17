/-
Teräväinen, Definition 6.3 and Remark 6.6, pages 21 and 22.
AI wrote the Lean code. Goldbach is open.
-/
import LeanLab.Teravainen2016.SieveStability

open Finset MeasureTheory intervalIntegral Set Filter
open scoped Topology

namespace LeanLab.Teravainen2016

private theorem unit_integral_monomial_sum {ι : Type*} (s : Finset ι)
    (c : ι → ℝ) (d : ι → ℕ) :
    (∫ y in (0 : ℝ)..1, ∑ i ∈ s, c i * y ^ d i) =
      ∑ i ∈ s, c i / ((d i : ℝ) + 1) := by
  have hi (i : ι) : IntervalIntegrable (fun y : ℝ => c i * y ^ d i) MeasureTheory.volume 0 1 :=
    (show Continuous (fun y : ℝ => c i * y ^ d i) by fun_prop).intervalIntegrable _ _
  rw [intervalIntegral.integral_finsetSum (fun i _ => hi i)]
  refine sum_congr rfl (fun i hi => ?_)
  rw [intervalIntegral.integral_const_mul, integral_pow, one_pow,
    zero_pow (Nat.succ_ne_zero _), sub_zero, mul_one_div]

private theorem sieve_385_left_bound : (309 : ℝ) / 500 ≤ sieveLeftClosed (77 / 200) 3 := by
  have h₁ : (10747 : ℝ) / 10000 ≤ Real.sqrt ((77 / 200 : ℝ) * 3) :=
    (Real.le_sqrt (by norm_num) (by norm_num)).mpr (by norm_num)
  have h₂ : (3933 : ℝ) / 10000 ≤ Real.sqrt ((77 / 200 : ℝ) * 3 - 1) :=
    (Real.le_sqrt (by norm_num) (by norm_num)).mpr (by norm_num)
  have hden : Real.sqrt (77 / 200 : ℝ) ≤ 6205 / 10000 :=
    Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
  have hlog := Real.sum_range_le_log_div (x := (117 : ℝ) / 617) (by norm_num) (by norm_num) 2
  norm_num [sum_range_succ] at hlog
  have hlog' : (383469 : ℝ) / 1000000 ≤ Real.log (1468 / 1000 : ℝ) := by
    norm_num at hlog ⊢
    linarith
  have hmono := Real.log_le_log (show (0 : ℝ) < 1468 / 1000 by norm_num)
    (show (1468 : ℝ) / 1000 ≤ Real.sqrt ((77 / 200 : ℝ) * 3) +
      Real.sqrt ((77 / 200 : ℝ) * 3 - 1) by linarith)
  unfold sieveLeftClosed
  apply (le_div_iff₀ (by positivity : 0 < Real.sqrt (77 / 200 : ℝ))).mpr
  linarith [mul_le_mul_of_nonneg_left hden (by norm_num : (0 : ℝ) ≤ 309 / 500)]

set_option maxHeartbeats 1000000 in
private theorem sieve_385_scaled_right_bound :
    (∫ y in (0 : ℝ)..1, Real.log (2 - y ^ 2) / (1 - y ^ 2 / 3)) ≤
      (731384425096321 : ℝ) / 1366678170000000 := by
  let C : ℝ := 693148 / 1000000
  let g (i : ℕ) : ℝ := (1 / 3 : ℝ) ^ i
  let b (j : ℕ) : ℝ := (1 / 2 : ℝ) ^ (j + 1) / ((j : ℝ) + 1)
  let G (y : ℝ) := ∑ i ∈ range 7, g i * y ^ (2 * i)
  let B (y : ℝ) := ∑ j ∈ range 6, b j * y ^ (2 * (j + 1))
  let P (y : ℝ) := C * (G y + (3 / 2) * g 7 * y ^ 14) - B y * G y
  have hG : Continuous G := by dsimp [G]; fun_prop
  have hB : Continuous B := by dsimp [B]; fun_prop
  have hP : Continuous P := by dsimp [P]; fun_prop
  have hF : ContinuousOn (fun y : ℝ => Real.log (2 - y ^ 2) / (1 - y ^ 2 / 3))
      (Set.Icc 0 1) := by
    apply ContinuousOn.div
    · refine (show ContinuousOn (fun y : ℝ => 2 - y ^ 2) (Set.Icc 0 1) by fun_prop).log ?_
      intro y hy
      have hy_sq : y ^ 2 ≤ 1 := by nlinarith [mul_nonneg hy.1 (sub_nonneg.mpr hy.2)]
      linarith
    · fun_prop
    · intro y hy
      have hy_sq : y ^ 2 ≤ 1 := by nlinarith [mul_nonneg hy.1 (sub_nonneg.mpr hy.2)]
      linarith
  have hpoint (y : ℝ) (hy : y ∈ Set.Icc 0 1) :
      Real.log (2 - y ^ 2) / (1 - y ^ 2 / 3) ≤ P y := by
    let z := y ^ 2 / 3
    let x := y ^ 2 / 2
    have hy_sq : y ^ 2 ≤ 1 := by nlinarith [mul_nonneg hy.1 (sub_nonneg.mpr hy.2)]
    have hx₀ : 0 ≤ x := by dsimp [x]; positivity
    have hx₁ : x ≤ 1 / 2 := by dsimp [x]; linarith
    have hz₀ : 0 ≤ z := by dsimp [z]; positivity
    have hz₁ : z ≤ 1 / 3 := by dsimp [z]; linarith
    have hden : 0 < 1 - z := by linarith
    have hsum := Real.hasSum_pow_div_log_of_abs_lt_one (x := x) (by rw [abs_of_nonneg hx₀]; linarith)
    have hser := hsum.summable.sum_le_tsum (range 6) (fun j _ =>
      div_nonneg (pow_nonneg hx₀ _) (by positivity))
    rw [hsum.tsum_eq] at hser
    have hBS : B y = ∑ j ∈ range 6, x ^ (j + 1) / (j + 1) := by
      refine sum_congr rfl (fun j _ => ?_)
      dsimp [b, x]
      conv_rhs => rw [div_pow, ← pow_mul]
      rw [show (1 / 2 : ℝ) ^ (j + 1) = 1 / (2 : ℝ) ^ (j + 1) by rw [div_pow, one_pow]]
      ring
    rw [← hBS] at hser
    have hlog : Real.log (2 - y ^ 2) ≤ C - B y := by
      rw [show (2 : ℝ) - y ^ 2 = 2 * (1 - x) by dsimp [x]; ring,
        Real.log_mul (by norm_num) (by linarith)]
      dsimp [C]
      linarith [Real.log_two_lt_d9]
    have hGfinite : G y * (1 - z) = 1 - z ^ 7 := by
      dsimp [G, g, z]
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty]
      ring
    have hGlo : G y ≤ (1 - z)⁻¹ := by
      rw [← one_div, le_div_iff₀ hden, hGfinite]
      linarith [pow_nonneg hz₀ 7]
    have hZ7 : z ^ 7 = g 7 * y ^ 14 := by dsimp [z, g]; ring
    have hGhi : (1 - z)⁻¹ ≤ G y + (3 / 2) * g 7 * y ^ 14 := by
      rw [← one_div, div_le_iff₀ hden, mul_assoc (3 / 2 : ℝ), ← hZ7, add_mul, hGfinite]
      have h := mul_le_mul_of_nonneg_right (show 1 ≤ (3 / 2 : ℝ) * (1 - z) by linarith)
        (pow_nonneg hz₀ 7)
      nlinarith only [h]
    have hBn : 0 ≤ B y := by
      refine sum_nonneg (fun j _ => ?_)
      exact mul_nonneg (div_nonneg (pow_nonneg (by norm_num) _) (by positivity))
        (pow_nonneg hy.1 _)
    have h1 := mul_le_mul_of_nonneg_right hlog (inv_nonneg.mpr hden.le)
    have h2 := mul_le_mul_of_nonneg_left hGhi (show 0 ≤ C by dsimp [C]; norm_num)
    have h3 := mul_le_mul_of_nonneg_left hGlo hBn
    change Real.log (2 - y ^ 2) / (1 - z) ≤ P y
    rw [div_eq_mul_inv]
    dsimp [P]
    nlinarith only [h1, h2, h3]
  have hFu : IntervalIntegrable (fun y : ℝ => Real.log (2 - y ^ 2) / (1 - y ^ 2 / 3))
      MeasureTheory.volume 0 1 := by
    apply ContinuousOn.intervalIntegrable
    simpa only [Set.uIcc_of_le (show (0 : ℝ) ≤ 1 by norm_num)] using hF
  have hineq := intervalIntegral.integral_mono_on zero_le_one hFu (hP.intervalIntegrable _ _) hpoint
  refine hineq.trans ?_
  have hPg : ∀ y, B y * G y = ∑ p ∈ range 6 ×ˢ range 7,
      (b p.1 * g p.2) * y ^ (2 * (p.1 + 1) + 2 * p.2) := by
    intro y
    dsimp [B, G]
    rw [sum_mul_sum, sum_product]
    refine sum_congr rfl (fun j _ => sum_congr rfl (fun i _ => ?_))
    rw [pow_add]
    ring
  have hcon (c : ℝ) (k : ℕ) : Continuous (fun y : ℝ => c * y ^ k) :=
    continuous_const.mul (continuous_id.pow k)
  have hunit14 : (∫ y in (0 : ℝ)..1, (3 / 2 : ℝ) * g 7 * y ^ 14) = (3 / 2) * g 7 / 15 := by
    rw [intervalIntegral.integral_const_mul, integral_pow]
    norm_num
  change (∫ y in (0 : ℝ)..1, C * (G y + (3 / 2) * g 7 * y ^ 14) - B y * G y) ≤ _
  have ht : IntervalIntegrable (fun y : ℝ => (3 / 2 : ℝ) * g 7 * y ^ 14) volume 0 1 :=
    (hcon _ _).intervalIntegrable _ _
  have hplus : IntervalIntegrable (fun y => G y + (3 / 2 : ℝ) * g 7 * y ^ 14) volume 0 1 :=
    (hG.intervalIntegrable _ _).add ht
  have hBG : IntervalIntegrable (fun y => B y * G y) volume 0 1 :=
    (hB.mul hG).intervalIntegrable _ _
  rw [intervalIntegral.integral_sub (hplus.const_mul C) hBG, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_add (hG.intervalIntegrable _ _) ht, hunit14]
  simp_rw [hPg]
  rw [unit_integral_monomial_sum (range 6 ×ˢ range 7)]
  dsimp only [G]
  rw [unit_integral_monomial_sum (range 7)]
  simp only [sum_product, g, b, C]
  norm_num [Finset.sum_range_succ]

/-- Remark 6.6. The integral inequality holds at the boundary values with
semilinear distribution exponent 0.385. -/
theorem sieveH_385_boundary : SieveH (1 / 2) (77 / 200) 3 := by
  have hr : generalSieveEndpoint 3 = Real.sqrt (1 / 3 : ℝ) := by
    unfold generalSieveEndpoint
    norm_num
  let r := generalSieveEndpoint 3
  have hr₀ : 0 < r := (generalSieveEndpoint_bounds (by norm_num) (by norm_num)).1
  have hr₂ : r ^ 2 = 1 / 3 := by
    rw [show r = Real.sqrt (1 / 3 : ℝ) from hr, Real.sq_sqrt (by norm_num)]
  have hs := intervalIntegral.smul_integral_comp_mul_left (f := generalSieveRight 3)
    (a := (0 : ℝ)) (b := (1 : ℝ)) r
  rw [mul_zero, mul_one, smul_eq_mul] at hs
  have he (y : ℝ) : generalSieveRight 3 (r * y) = Real.log (2 - y ^ 2) / (1 - y ^ 2 / 3) := by
    unfold generalSieveRight
    rw [mul_pow, hr₂,
      show (3 : ℝ) * (1 - 1 / 3 * y ^ 2) - 1 = 2 - y ^ 2 by ring,
      show (1 : ℝ) - 1 / 3 * y ^ 2 = 1 - y ^ 2 / 3 by ring]
  simp only [he] at hs
  have hrup : r ≤ (115471 : ℝ) / 200000 := by
    rw [show r = Real.sqrt (1 / 3 : ℝ) from hr, Real.sqrt_le_iff]
    norm_num
  have hR : 2 * (∫ u in (0 : ℝ)..r, generalSieveRight 3 u) ≤ 61795 / 100000 := by
    rw [← hs]
    have hle := mul_le_mul_of_nonneg_left sieve_385_scaled_right_bound
      (show 0 ≤ (2 : ℝ) * r by positivity)
    have hconst := mul_le_mul_of_nonneg_right hrup
      (by norm_num : 0 ≤ (2 : ℝ) * (731384425096321 / 1366678170000000))
    nlinarith only [hle, hconst]
  unfold SieveH
  rw [sieve_left_integral_eq (by norm_num) (by norm_num),
    general_sieve_right_substitution (by norm_num) (by norm_num)]
  rw [show (1 : ℝ) / (2 * (1 / 2)) = 1 by norm_num, one_mul]
  change _ > 2 * (∫ u in (0 : ℝ)..r, generalSieveRight 3 u) + 1 / (10 : ℝ) ^ 10
  linarith [sieve_385_left_bound, hR]

/-- Remark 6.6. The exponent 0.385 suffices in Definition 6.3 for all
sufficiently small positive epsilon. -/
theorem sieveH_385_small_perturbation :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 / 1000 ∧ ∀ ε : ℝ, 0 < ε → ε < δ →
      SieveH (1 / 2 - ε) (77 / 200) (3 + ε) := by
  let ρ (ε : ℝ) := sieveClip (2 / 5) (1 / 2) (1 / 2 - ε)
  let σ (ε : ℝ) := sieveClip 3 (7 / 2) (3 + ε)
  let gap (ε : ℝ) :=
    sieveLeftClosed (77 / 200) (σ ε) - (ρ ε)⁻¹ * stableSieveRightIntegral (σ ε) -
      1 / (10 : ℝ) ^ 10
  have hρ : Continuous ρ := by dsimp [ρ, sieveClip]; fun_prop
  have hσ : Continuous σ := by dsimp [σ, sieveClip]; fun_prop
  have hρmin (ε : ℝ) : (2 : ℝ) / 5 ≤ ρ ε :=
    (sieveClip_bounds (by norm_num : (2 : ℝ) / 5 ≤ 1 / 2) _).1
  have hσmin (ε : ℝ) : (3 : ℝ) ≤ σ ε :=
    (sieveClip_bounds (by norm_num : (3 : ℝ) ≤ 7 / 2) _).1
  have hσprod (ε : ℝ) : 1 < (77 / 200 : ℝ) * σ ε := by linarith [hσmin ε]
  have hprod : Continuous (fun ε => (77 / 200 : ℝ) * σ ε) := continuous_const.mul hσ
  have hsum : Continuous (fun ε => Real.sqrt ((77 / 200 : ℝ) * σ ε) +
      Real.sqrt ((77 / 200 : ℝ) * σ ε - 1)) :=
    (Real.continuous_sqrt.comp hprod).add
      (Real.continuous_sqrt.comp (hprod.sub continuous_const))
  have hL : Continuous (fun ε => sieveLeftClosed (77 / 200) (σ ε)) := by
    unfold sieveLeftClosed
    exact (hsum.log (fun ε => ne_of_gt (add_pos_of_pos_of_nonneg
      (Real.sqrt_pos.mpr (by linarith [hσprod ε])) (Real.sqrt_nonneg _)))).div
      continuous_const (fun _ => by positivity)
  have hR : Continuous (fun ε => (ρ ε)⁻¹ * stableSieveRightIntegral (σ ε)) :=
    (hρ.inv₀ (fun ε => by linarith [hρmin ε])).mul (continuous_stableSieveRightIntegral.comp hσ)
  have hG : Continuous gap := (hL.sub hR).sub continuous_const
  have hgap : 0 < gap 0 := by
    have hρ₀ : ρ 0 = 1 / 2 := by norm_num [ρ, sieveClip]
    have hσ₀ : σ 0 = 3 := by norm_num [σ, sieveClip]
    dsimp only [gap]
    rw [hρ₀, hσ₀, stableSieveRightIntegral_eq (by norm_num) (by norm_num)]
    have hp := sieveH_385_boundary
    unfold SieveH at hp
    rw [sieve_left_integral_eq (by norm_num) (by norm_num),
      general_sieve_right_substitution (by norm_num) (by norm_num)] at hp
    norm_num at hp ⊢
    linarith
  have hopen : IsOpen {ε : ℝ | 0 < gap ε} := isOpen_lt continuous_const hG
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp (hopen.mem_nhds hgap)
  refine ⟨min δ (1 / 1000), lt_min hδ (by norm_num), min_le_right _ _, ?_⟩
  intro ε hε he
  have heδ := he.trans_le (min_le_left δ (1 / 1000 : ℝ))
  have hes := he.trans_le (min_le_right δ (1 / 1000 : ℝ))
  have hp : 0 < gap ε := hball (Metric.mem_ball.mpr (by
    simpa [Real.dist_eq, abs_of_pos hε] using heδ))
  have hρε : ρ ε = 1 / 2 - ε := sieveClip_eq (by linarith) (by linarith)
  have hσε : σ ε = 3 + ε := sieveClip_eq (by linarith) (by linarith)
  have hs₀ : (3 : ℝ) ≤ 3 + ε := by linarith
  have hs₁ : (3 : ℝ) + ε ≤ 7 / 2 := by linarith
  dsimp only [gap] at hp
  rw [hρε, hσε, stableSieveRightIntegral_eq hs₀ hs₁] at hp
  unfold SieveH
  rw [sieve_left_integral_eq (by norm_num) (by linarith),
    general_sieve_right_substitution hs₀ hs₁,
    show (1 : ℝ) / (2 * (1 / 2 - ε)) = (1 / 2 - ε)⁻¹ / 2 by field_simp]
  linarith only [hp, show (1 / 2 - ε)⁻¹ / 2 *
      (2 * ∫ u in (0 : ℝ)..generalSieveEndpoint (3 + ε), generalSieveRight (3 + ε) u) =
      (1 / 2 - ε)⁻¹ *
        (∫ u in (0 : ℝ)..generalSieveEndpoint (3 + ε), generalSieveRight (3 + ε) u) by ring]

#print axioms unit_integral_monomial_sum
#print axioms sieve_385_left_bound
#print axioms sieve_385_scaled_right_bound
#print axioms sieveH_385_boundary
#print axioms sieveH_385_small_perturbation

end LeanLab.Teravainen2016
