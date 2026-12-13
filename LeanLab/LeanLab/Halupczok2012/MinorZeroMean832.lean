import LeanLab.Halupczok2012.Split398aMinor
import LeanLab.PerelliPintz1992.Decomp97a

/-!
The zero sum estimate before display 25 in Perelli Pintz 1993 page 48.
https://doi.org/10.1112/jlms/s2-47.1.41
AI wrote the Lean code. Goldbach is open.
-/

namespace LeanLab.Halupczok2012.Split398aMinor

open Finset MeasureTheory Set
open LeanLab.PerelliPintz1992.Section6

/-- The power increment has the rational ordinate weight used in the
mean square preceding display 25. Its value at ordinate zero is included. -/
theorem zero_increment_rational_weight {Θ : ℝ} {ρ : ℂ} (hΘ : 0 ≤ Θ) (hΘ₁ : Θ ≤ 1)
    (hβ : ρ.re ≤ 1) (hρ : ρ ≠ 0) :
    ‖((((1 + Θ : ℝ) : ℂ) ^ ρ - 1) / ρ)‖ ^ 2 ≤
      10 * (Θ ^ 2 / (1 + Θ ^ 2 * ρ.im ^ 2)) := by
  let d := ‖((((1 + Θ : ℝ) : ℂ) ^ ρ - 1) / ρ)‖
  have hdΘ : d ≤ Θ := zero_increment_le hΘ hβ hρ
  have hdρ : d ≤ 3 / ‖ρ‖ := (zero_increment_min_bound hΘ hΘ₁ hβ hρ).trans (min_le_right _ _)
  have him : d * |ρ.im| ≤ 3 := calc
    _ ≤ d * ‖ρ‖ := mul_le_mul_of_nonneg_left (Complex.abs_im_le_norm _) (norm_nonneg _)
    _ ≤ _ := (le_div_iff₀ (norm_pos_iff.mpr hρ)).mp hdρ
  have hdΘ₂ : d ^ 2 ≤ Θ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hdΘ 2
  have him₂ := pow_le_pow_left₀ (by positivity : 0 ≤ d * |ρ.im|) him 2
  rw [mul_pow, sq_abs] at him₂
  change d ^ 2 ≤ _
  rw [← mul_div_assoc, le_div_iff₀ (by positivity : 0 < 1 + Θ ^ 2 * ρ.im ^ 2)]
  nlinarith [mul_le_mul_of_nonneg_left him₂ (sq_nonneg Θ)]

set_option maxHeartbeats 500000 in
/-- The finite zero pair estimate with arbitrary increments and a uniform
unit height count. Multiplicity enters the final sum only once. -/
theorem finite_power_mean_square_of_unit_bound (Z : Finset ℂ) (m : ℂ → ℕ) (a : ℂ → ℂ)
    {M T B : ℝ} (hM : 0 < M) (_hT : 0 ≤ T) (hB : 0 ≤ B)
    (hZ : ∀ ρ ∈ Z, 0 ≤ ρ.re ∧ ρ.re ≤ 1 ∧ |ρ.im| ≤ T)
    (hunit : ∀ τ : ℝ,
      (∑ ρ ∈ Z.filter (fun ρ => |ρ.im - τ| ≤ 1 / 2), (m ρ : ℝ)) ≤ B) :
    (1 / M) * (∫ x : ℝ in M / 2..3 * M,
      ‖∑ ρ ∈ Z, (m ρ : ℂ) * a ρ * (x : ℂ) ^ (ρ - 1)‖ ^ 2) ≤
      40 * B * (1 + Real.log (⌈2 * T⌉₊ + 1 : ℝ)) *
        ∑ ρ ∈ Z, (m ρ : ℝ) * (‖a ρ‖ ^ 2 * M ^ (2 * ρ.re - 2)) := by
  classical
  let w : ℂ → ℝ := fun ρ => ‖a ρ‖ * M ^ (ρ.re - 1)
  let K : ℕ := ⌈2 * T⌉₊
  have hrow (ρ : ℂ) (hρ : ρ ∈ Z) :
      (∑ ρ' ∈ Z, (m ρ' : ℝ) / max 1 |ρ.im - ρ'.im|) ≤
        4 * B * (1 + Real.log (K + 1 : ℝ)) := by
    have hh := LeanLab.PerelliPintz1992.Section6.zero_kernel_row_bound Z
      (fun z => (m z : ℝ)) (fun z => z.im) ρ.im B K (fun _ _ => by positivity) hB
      (fun ρ' hρ' => (abs_sub _ _).trans ((by linarith [(hZ ρ hρ).2.2, (hZ ρ' hρ').2.2] :
        |ρ'.im| + |ρ.im| ≤ 2 * T).trans (Nat.le_ceil _))) hunit
    simpa only [abs_sub_comm] using hh
  have hp := LeanLab.PerelliPintz1992.Section6.weighted_zero_pair_schur Z
    (fun z => (m z : ℝ)) w (fun z => z.im) _ (fun _ _ => by positivity) hrow
  refine (finite_zero_mean_square_bound Z (fun z => (m z : ℂ) * a z) hM
    (fun ρ hρ => ⟨(hZ ρ hρ).1, (hZ ρ hρ).2.1⟩)).trans ?_
  have hpow (ρ ρ' : ℂ) :
      M ^ (ρ.re + ρ'.re - 2) = M ^ (ρ.re - 1) * M ^ (ρ'.re - 1) := by
    rw [← Real.rpow_add hM]
    congr 1
    ring
  have hsum : (∑ ρ ∈ Z, ∑ ρ' ∈ Z,
      ‖(m ρ : ℂ) * a ρ‖ * ‖(m ρ' : ℂ) * a ρ'‖ * M ^ (ρ.re + ρ'.re - 2) /
        max 1 |ρ.im - ρ'.im|) =
      ∑ ρ ∈ Z, ∑ ρ' ∈ Z, (m ρ : ℝ) * (m ρ' : ℝ) * w ρ * w ρ' /
        max 1 |ρ.im - ρ'.im| := by
    apply sum_congr rfl
    intro ρ _
    apply sum_congr rfl
    intro ρ' _
    rw [hpow, norm_mul, norm_mul, Complex.norm_natCast, Complex.norm_natCast]
    dsimp only [w]
    ring
  have hw (ρ : ℂ) : w ρ ^ 2 = ‖a ρ‖ ^ 2 * M ^ (2 * ρ.re - 2) := by
    dsimp only [w]
    rw [mul_pow, pow_two (M ^ _), ← Real.rpow_add hM]
    congr 2
    ring
  rw [hsum]
  simp_rw [hw] at hp
  exact (mul_le_mul_of_nonneg_left hp (by norm_num : (0 : ℝ) ≤ 10)).trans_eq (by dsimp [K]; ring)

/-- A unit height multiplicity bound controls the sum of the rational
weights by a constant times the relative window length. -/
theorem rational_weight_sum_of_unit_bound (Z : Finset ℂ) (m : ℂ → ℕ) {Θ T B : ℝ}
    (hΘ : 0 < Θ) (hΘ₁ : Θ ≤ 1) (hB : 0 ≤ B)
    (hheight : ∀ ρ ∈ Z, |ρ.im| ≤ T)
    (hunit : ∀ τ : ℝ,
      (∑ ρ ∈ Z.filter (fun ρ => |ρ.im - τ| ≤ 1 / 2), (m ρ : ℝ)) ≤ B) :
    (∑ ρ ∈ Z, (m ρ : ℝ) * (Θ ^ 2 / (1 + Θ ^ 2 * ρ.im ^ 2))) ≤ 8 * B * Θ := by
  classical
  let J := range (⌊T⌋₊ + 1)
  let W (t : ℝ) := Θ ^ 2 / (1 + Θ ^ 2 * t ^ 2)
  let F (k : ℕ) : ℝ := (1 + Θ * k)⁻¹
  have hmap : ∀ ρ ∈ Z, ⌊|ρ.im|⌋₊ ∈ J := by
    intro ρ hρ
    exact mem_range.mpr (Nat.lt_succ_of_le (Nat.floor_mono (hheight ρ hρ)))
  have hbin (k : ℕ) :
      (∑ ρ ∈ Z.filter (fun ρ => ⌊|ρ.im|⌋₊ = k), (m ρ : ℝ) * W ρ.im) ≤ 2 * B * W k := by
    calc
      _ ≤ ∑ ρ ∈ Z.filter (fun ρ => ⌊|ρ.im|⌋₊ = k), (m ρ : ℝ) * W k := by
        refine sum_le_sum fun ρ hρ => mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
        have hk := Nat.floor_le (abs_nonneg ρ.im)
        rw [(mem_filter.mp hρ).2] at hk
        have hsq := pow_le_pow_left₀ (Nat.cast_nonneg (α := ℝ) k) hk 2
        rw [sq_abs] at hsq
        exact div_le_div_of_nonneg_left (sq_nonneg _) (by positivity)
          (add_le_add_right (mul_le_mul_of_nonneg_left hsq (sq_nonneg Θ)) _)
      _ = (∑ ρ ∈ Z.filter (fun ρ => ⌊|ρ.im|⌋₊ = k), (m ρ : ℝ)) * W k :=
        (sum_mul _ _ _).symm
      _ ≤ _ := by
        have hmass := unit_bin_mass_bound Z (fun ρ => (m ρ : ℝ)) Complex.im 0 B k
          (fun _ _ => by positivity) hunit
        simp only [sub_zero] at hmass
        exact mul_le_mul_of_nonneg_right hmass (by dsimp [W]; positivity)
  have hdiff (k : ℕ) : W k ≤ 4 * Θ * (F k - F (k + 1)) := by
    let y := Θ * (k : ℝ)
    have hy : 0 ≤ y := by dsimp [y]; positivity
    have h₁ : 0 < 1 + y := by linarith
    have h₂ : 0 < 1 + y + Θ := by linarith
    have hden : (1 + y) * (1 + y + Θ) ≤ 4 * (1 + y ^ 2) := by
      nlinarith [mul_le_mul_of_nonneg_left hΘ₁ h₁.le, sq_nonneg (y - 1)]
    have he : 4 * Θ * (F k - F (k + 1)) =
        (4 * Θ ^ 2) / ((1 + y) * (1 + y + Θ)) := by
      dsimp [F]
      push_cast
      rw [mul_add, mul_one]
      rw [show 1 + (Θ * (k : ℝ) + Θ) = 1 + y + Θ by dsimp [y]; ring]
      change 4 * Θ * ((1 + y)⁻¹ - (1 + y + Θ)⁻¹) = _
      field_simp
      ring
    rw [he]
    simp only [W, ← mul_pow]
    change Θ ^ 2 / (1 + y ^ 2) ≤ _
    rw [div_le_div_iff₀ (by positivity) (mul_pos h₁ h₂)]
    nlinarith [mul_le_mul_of_nonneg_left hden (sq_nonneg Θ)]
  have htel (n : ℕ) : (∑ k ∈ range n, (F k - F (k + 1))) = 1 - F n := by
    induction n with
    | zero => simp [F]
    | succ n ih => rw [sum_range_succ, ih]; ring
  have hJ : (∑ k ∈ J, W k) ≤ 4 * Θ := by
    calc
      _ ≤ ∑ k ∈ J, 4 * Θ * (F k - F (k + 1)) := sum_le_sum (fun k _ => hdiff k)
      _ = 4 * Θ * (1 - F (⌊T⌋₊ + 1)) := by rw [← mul_sum, htel]
      _ ≤ _ := by
        have hf : 0 ≤ F (⌊T⌋₊ + 1) := by dsimp [F]; positivity
        nlinarith
  calc
    _ = ∑ k ∈ J, ∑ ρ ∈ Z.filter (fun ρ => ⌊|ρ.im|⌋₊ = k), (m ρ : ℝ) * W ρ.im :=
      (sum_fiberwise_of_maps_to hmap _).symm
    _ ≤ ∑ k ∈ J, 2 * B * W k := sum_le_sum (fun k _ => hbin k)
    _ = 2 * B * ∑ k ∈ J, W k := by rw [mul_sum]
    _ ≤ _ := (mul_le_mul_of_nonneg_left hJ (by positivity : 0 ≤ 2 * B)).trans_eq (by ring)

set_option maxHeartbeats 700000 in
/-- The finite mean square of relative zero increments. The part below
one half costs at most eight times the unit bound times the window length. -/
theorem finite_relative_zero_mean_square (Z : Finset ℂ) (m : ℂ → ℕ)
    {M Θ T B : ℝ} (hM : 1 ≤ M) (hΘ : 0 < Θ) (hΘ₁ : Θ ≤ 1) (hT : 0 ≤ T) (hB : 0 ≤ B)
    (hZ : ∀ ρ ∈ Z, 0 < ρ.re ∧ ρ.re ≤ 1 ∧ |ρ.im| ≤ T)
    (hunit : ∀ τ : ℝ,
      (∑ ρ ∈ Z.filter (fun ρ => |ρ.im - τ| ≤ 1 / 2), (m ρ : ℝ)) ≤ B) :
    (∫ x in Icc M (3 * M), ‖∑ ρ ∈ Z, (m ρ : ℂ) *
        ((((1 + Θ : ℝ) : ℂ) ^ ρ - 1) / ρ) * (x : ℂ) ^ ρ‖ ^ 2) ≤
      3600 * B * (1 + Real.log (⌈2 * T⌉₊ + 1 : ℝ)) * M *
        ((∑ ρ ∈ Z.filter (fun ρ => 1 / 2 ≤ ρ.re),
            (m ρ : ℝ) * M ^ (2 * ρ.re) * (Θ ^ 2 / (1 + Θ ^ 2 * ρ.im ^ 2))) + 8 * B * (M * Θ)) := by
  classical
  let a (ρ : ℂ) := (((1 + Θ : ℝ) : ℂ) ^ ρ - 1) / ρ
  let W (ρ : ℂ) := Θ ^ 2 / (1 + Θ ^ 2 * ρ.im ^ 2)
  let U (ρ : ℂ) := (m ρ : ℝ) * M ^ (2 * ρ.re) * W ρ
  let L := 1 + Real.log (⌈2 * T⌉₊ + 1 : ℝ)
  let F (x : ℝ) := ∑ ρ ∈ Z, (m ρ : ℂ) * a ρ * (x : ℂ) ^ (ρ - 1)
  let G (x : ℝ) := ∑ ρ ∈ Z, (m ρ : ℂ) * a ρ * (x : ℂ) ^ ρ
  have hM₀ : 0 < M := by linarith
  have hL : 0 ≤ L := by
    have hn : (1 : ℝ) ≤ (⌈2 * T⌉₊ + 1 : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) ⌈2 * T⌉₊]
    dsimp [L]
    linarith [Real.log_nonneg hn]
  have hsub := finite_power_mean_square_of_unit_bound Z m a hM₀ hT hB
    (fun ρ hρ => ⟨(hZ ρ hρ).1.le, (hZ ρ hρ).2⟩) hunit
  change (1 / M) * (∫ x in M / 2..3 * M, ‖F x‖ ^ 2) ≤
    40 * B * L * ∑ ρ ∈ Z, (m ρ : ℝ) * (‖a ρ‖ ^ 2 * M ^ (2 * ρ.re - 2)) at hsub
  have hsum :
      (∑ ρ ∈ Z, (m ρ : ℝ) * (‖a ρ‖ ^ 2 * M ^ (2 * ρ.re - 2))) ≤
        (10 / M ^ 2) * ∑ ρ ∈ Z, U ρ := by
    rw [mul_sum]
    refine sum_le_sum fun ρ hρ => ?_
    have hne : ρ ≠ 0 := by
      intro h
      simpa [h] using (hZ ρ hρ).1
    have hh := zero_increment_rational_weight hΘ.le hΘ₁ (hZ ρ hρ).2.1 hne
    change ‖a ρ‖ ^ 2 ≤ 10 * W ρ at hh
    calc
      _ ≤ (m ρ : ℝ) * (10 * W ρ * M ^ (2 * ρ.re - 2)) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right hh (Real.rpow_nonneg hM₀.le _)) (Nat.cast_nonneg _)
      _ = _ := by
        dsimp [U]
        rw [Real.rpow_sub hM₀, Real.rpow_two]
        ring
  have hlow : (∑ ρ ∈ Z.filter (fun ρ => ¬ 1 / 2 ≤ ρ.re), U ρ) ≤ 8 * B * (M * Θ) := by
    let S := Z.filter (fun ρ => ¬ 1 / 2 ≤ ρ.re)
    have hs : S ⊆ Z := filter_subset _ _
    have hunit' (τ : ℝ) : (∑ ρ ∈ S.filter (fun ρ => |ρ.im - τ| ≤ 1 / 2), (m ρ : ℝ)) ≤ B :=
      (sum_le_sum_of_subset_of_nonneg (filter_subset_filter _ hs) (fun _ _ _ => by positivity)).trans (hunit τ)
    calc
      _ ≤ ∑ ρ ∈ S, M * ((m ρ : ℝ) * W ρ) := by
        refine sum_le_sum fun ρ hρ => ?_
        have hr := (mem_filter.mp hρ).2
        have hp : M ^ (2 * ρ.re) ≤ M := by
          simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hM
            (show 2 * ρ.re ≤ 1 by linarith [not_le.mp hr])
        have hw : 0 ≤ W ρ := by dsimp [W]; positivity
        unfold U
        calc
          _ ≤ ((m ρ : ℝ) * M) * W ρ := by gcongr
          _ = _ := by ring
      _ ≤ M * (8 * B * Θ) := by
        rw [← mul_sum]
        exact mul_le_mul_of_nonneg_left
          (rational_weight_sum_of_unit_bound S m hΘ hΘ₁ hB (fun ρ hρ => (hZ ρ (hs hρ)).2.2) hunit') hM₀.le
      _ = _ := by ring
  have hF : ContinuousOn (fun x => ‖F x‖ ^ 2) (Icc (M / 2) (3 * M)) := by
    apply ContinuousOn.pow
    apply ContinuousOn.norm
    apply continuousOn_finsetSum
    intro ρ _
    apply ContinuousOn.const_mul
    intro x hx
    exact (Complex.continuousAt_ofReal_cpow_const x _ (Or.inr (by linarith [hx.1]))).continuousWithinAt
  have hG : ContinuousOn (fun x => ‖G x‖ ^ 2) (Icc M (3 * M)) := by
    apply ContinuousOn.pow
    apply ContinuousOn.norm
    apply continuousOn_finsetSum
    intro ρ _
    apply ContinuousOn.const_mul
    intro x hx
    exact (Complex.continuousAt_ofReal_cpow_const x _ (Or.inr (by linarith [hx.1]))).continuousWithinAt
  have hab : M ≤ 3 * M := by linarith
  have ha'b : M / 2 ≤ 3 * M := by linarith
  have hh : (∫ x in Icc M (3 * M), ‖G x‖ ^ 2) ≤
      (9 * M ^ 2) * (∫ x in M / 2..3 * M, ‖F x‖ ^ 2) := by
    rw [intervalIntegral.integral_of_le ha'b, ← integral_Icc_eq_integral_Ioc]
    rw [← integral_const_mul]
    have hmono : (∫ x in Icc M (3 * M), ‖G x‖ ^ 2) ≤
        ∫ x in Icc M (3 * M), (9 * M ^ 2) * ‖F x‖ ^ 2 := by
      refine setIntegral_mono_on (hG.integrableOn_compact isCompact_Icc)
        ((hF.mono (Icc_subset_Icc_left (by linarith))).integrableOn_compact isCompact_Icc |>.const_mul _)
        measurableSet_Icc ?_
      intro x hx
      have hx₀ : 0 < x := by linarith [hx.1]
      have he : G x = (x : ℂ) * F x := by
        dsimp [G, F]
        rw [mul_sum]
        refine sum_congr rfl fun ρ _ => ?_
        have hp : (x : ℂ) ^ ρ = (x : ℂ) * (x : ℂ) ^ (ρ - 1) := by
          calc
            _ = (x : ℂ) ^ (1 + (ρ - 1)) := by congr 1; ring
            _ = _ := by rw [Complex.cpow_add _ _ (Complex.ofReal_ne_zero.mpr hx₀.ne'), Complex.cpow_one]
        rw [hp]
        ring
      rw [he, norm_mul, mul_pow, Complex.norm_real, Real.norm_of_nonneg hx₀.le]
      have hx₂ := pow_le_pow_left₀ hx₀.le hx.2 2
      nlinarith [mul_le_mul_of_nonneg_right hx₂ (sq_nonneg ‖F x‖)]
    exact hmono.trans (setIntegral_mono_set
      ((hF.integrableOn_compact isCompact_Icc).const_mul _)
      (Filter.Eventually.of_forall fun x => by positivity)
      (Filter.Eventually.of_forall (Icc_subset_Icc_left (by linarith))))
  have hmain : (9 * M ^ 2) * (∫ x in M / 2..3 * M, ‖F x‖ ^ 2) ≤
      3600 * B * L * M * (∑ ρ ∈ Z, U ρ) := by
    have hmultip := hsub.trans (mul_le_mul_of_nonneg_left hsum (by positivity : 0 ≤ 40 * B * L))
    calc
      _ = (9 * M ^ 3) * ((1 / M) * ∫ x in M / 2..3 * M, ‖F x‖ ^ 2) := by
        field_simp
      _ ≤ (9 * M ^ 3) * (40 * B * L * ((10 / M ^ 2) * ∑ ρ ∈ Z, U ρ)) := by
        exact mul_le_mul_of_nonneg_left hmultip (by positivity)
      _ = _ := by field_simp; ring
  refine (hh.trans hmain).trans ?_
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [← sum_filter_add_sum_filter_not Z (fun ρ => 1 / 2 ≤ ρ.re)]
  exact add_le_add_right hlow _

end LeanLab.Halupczok2012.Split398aMinor
