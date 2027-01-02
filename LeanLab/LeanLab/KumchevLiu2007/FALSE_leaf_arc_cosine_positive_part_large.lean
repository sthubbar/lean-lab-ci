import LeanLab.KumchevLiu2007.SPLIT_leaf_arc_kernel_nonzero

namespace LeanLab.KumchevLiu2007.Task972

open Filter Real Complex MeasureTheory Task556a Task556d BlockSplit628
open scoped BigOperators Topology
attribute [local instance] Classical.propDecidable

private theorem cos_pos_part_periodic_k7q2f (θ : ℝ) :
    Function.Periodic (fun u : ℝ => max (Real.cos (2 * Real.pi * u - θ)) 0) 1 := by
  intro u
  dsimp only
  have harg : 2 * Real.pi * (u + 1) - θ = (2 * Real.pi * u - θ) + 2 * Real.pi := by ring
  rw [harg, Real.cos_add_two_pi]

private theorem cos_pos_part_integral_zero_interval_k7q2f :
    ∫ u in (0 : ℝ)..1, max (Real.cos (2 * Real.pi * u)) 0 = 1 / Real.pi := by
  let f : ℝ → ℝ := fun u => max (Real.cos (2 * Real.pi * u)) 0
  have hcont : Continuous f := by
    dsimp [f]
    fun_prop
  have hint : ∀ a b : ℝ, IntervalIntegrable f volume a b := fun a b =>
    hcont.intervalIntegrable a b
  have hL : ∫ u in (0 : ℝ)..(1 / 4), f u = 1 / (2 * Real.pi) := by
    have hc : ∫ u in (0 : ℝ)..(1 / 4), f u =
        ∫ u in (0 : ℝ)..(1 / 4), Real.cos (2 * Real.pi * u) := by
      apply intervalIntegral.integral_congr
      intro u hu
      rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1 / 4)] at hu
      have hu0 : (0 : ℝ) ≤ u := hu.1
      have hu1 : u ≤ 1 / 4 := hu.2
      have hcos : 0 ≤ Real.cos (2 * Real.pi * u) := by
        apply Real.cos_nonneg_of_neg_pi_div_two_le_of_le
        · nlinarith [Real.pi_pos, hu0]
        · nlinarith [Real.pi_pos, hu1]
      dsimp [f]
      exact max_eq_left hcos
    rw [hc]
    rw [intervalIntegral.integral_comp_mul_left (f := Real.cos) (a := (0 : ℝ))
      (b := (1 / 4 : ℝ)) (c := 2 * Real.pi) (by positivity)]
    rw [integral_cos]
    have hsin : Real.sin (2 * Real.pi * (1 / 4 : ℝ)) - Real.sin (2 * Real.pi * (0 : ℝ)) = 1 := by
      have hq : 2 * Real.pi * (1 / 4 : ℝ) = Real.pi / 2 := by ring
      have h0 : 2 * Real.pi * (0 : ℝ) = 0 := by ring
      rw [hq, h0, Real.sin_pi_div_two, Real.sin_zero, sub_zero]
    rw [hsin]
    simp [one_div]
  have hM : ∫ u in (1 / 4 : ℝ)..(3 / 4), f u = 0 := by
    calc ∫ u in (1 / 4 : ℝ)..(3 / 4), f u
        = ∫ u in (1 / 4 : ℝ)..(3 / 4), (0 : ℝ) := by
          apply intervalIntegral.integral_congr
          intro u hu
          rw [Set.uIcc_of_le (by norm_num : (1 / 4 : ℝ) ≤ 3 / 4)] at hu
          have hu1 : (1 / 4 : ℝ) ≤ u := hu.1
          have hu2 : u ≤ 3 / 4 := hu.2
          have hcos : Real.cos (2 * Real.pi * u) ≤ 0 := by
            apply Real.cos_nonpos_of_pi_div_two_le_of_le
            · nlinarith [Real.pi_pos, hu1]
            · nlinarith [Real.pi_pos, hu2]
          dsimp [f]
          exact max_eq_right hcos
      _ = 0 := by simp
  have hR : ∫ u in (3 / 4 : ℝ)..1, f u = 1 / (2 * Real.pi) := by
    have hc : ∫ u in (3 / 4 : ℝ)..1, f u =
        ∫ u in (3 / 4 : ℝ)..1, Real.cos (2 * Real.pi * u) := by
      apply intervalIntegral.integral_congr
      intro u hu
      rw [Set.uIcc_of_le (by norm_num : (3 / 4 : ℝ) ≤ 1)] at hu
      have hu1 : (3 / 4 : ℝ) ≤ u := hu.1
      have hu2 : u ≤ 1 := hu.2
      have hcos : 0 ≤ Real.cos (2 * Real.pi * u) := by
        have hz1 : -(Real.pi / 2) ≤ 2 * Real.pi * u - 2 * Real.pi := by
          nlinarith [Real.pi_pos, hu1]
        have hz2 : 2 * Real.pi * u - 2 * Real.pi ≤ Real.pi / 2 := by
          nlinarith [Real.pi_pos, hu2]
        have h := Real.cos_nonneg_of_neg_pi_div_two_le_of_le hz1 hz2
        have heq : 2 * Real.pi * u = (2 * Real.pi * u - 2 * Real.pi) + 2 * Real.pi := by ring
        rw [heq, Real.cos_add_two_pi]
        exact h
      dsimp [f]
      exact max_eq_left hcos
    rw [hc]
    rw [intervalIntegral.integral_comp_mul_left (f := Real.cos) (a := (3 / 4 : ℝ))
      (b := (1 : ℝ)) (c := 2 * Real.pi) (by positivity)]
    rw [integral_cos]
    have hsin : Real.sin (2 * Real.pi * (1 : ℝ)) - Real.sin (2 * Real.pi * (3 / 4 : ℝ)) = 1 := by
      have hq : 2 * Real.pi * (1 : ℝ) = 2 * Real.pi := by ring
      have hq3 : 2 * Real.pi * (3 / 4 : ℝ) = 2 * Real.pi - Real.pi / 2 := by ring
      rw [hq, hq3, Real.sin_two_pi, Real.sin_two_pi_sub, Real.sin_pi_div_two]
      norm_num
    rw [hsin]
    simp [one_div]
  have hsplit1 : ∫ u in (0 : ℝ)..1, f u =
      (∫ u in (0 : ℝ)..(1 / 4), f u) + (∫ u in (1 / 4 : ℝ)..1, f u) := by
    have h := intervalIntegral.integral_add_adjacent_intervals (hint 0 (1 / 4))
      (hint (1 / 4) 1)
    linarith [h]
  have hsplit2 : ∫ u in (1 / 4 : ℝ)..1, f u =
      (∫ u in (1 / 4 : ℝ)..(3 / 4), f u) + (∫ u in (3 / 4 : ℝ)..1, f u) := by
    have h := intervalIntegral.integral_add_adjacent_intervals (hint (1 / 4) (3 / 4))
      (hint (3 / 4) 1)
    linarith [h]
  calc ∫ u in (0 : ℝ)..1, f u
      = (∫ u in (0 : ℝ)..(1 / 4), f u) + (∫ u in (1 / 4 : ℝ)..1, f u) := hsplit1
    _ = (∫ u in (0 : ℝ)..(1 / 4), f u) +
          ((∫ u in (1 / 4 : ℝ)..(3 / 4), f u) + (∫ u in (3 / 4 : ℝ)..1, f u)) := by
          rw [hsplit2]
    _ = 1 / (2 * Real.pi) + (0 + 1 / (2 * Real.pi)) := by linarith [hL, hM, hR]
    _ = 1 / Real.pi := by
        have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
        field_simp
        ring

private theorem cos_pos_part_integral_shift_interval_k7q2f (θ : ℝ) :
    ∫ u in (0 : ℝ)..1, max (Real.cos (2 * Real.pi * u - θ)) 0 = 1 / Real.pi := by
  let g : ℝ → ℝ := fun u => max (Real.cos (2 * Real.pi * u)) 0
  let φ : ℝ := θ / (2 * Real.pi)
  have h2pi : (2 * Real.pi) ≠ 0 := by positivity
  have harg : ∀ u : ℝ, 2 * Real.pi * u - θ = 2 * Real.pi * (u - φ) := by
    intro u
    dsimp [φ]
    field_simp [h2pi]
  have hper : Function.Periodic g 1 := by
    have h := cos_pos_part_periodic_k7q2f 0
    simpa [g] using h
  have hcont : Continuous g := by
    dsimp [g]
    fun_prop
  have hint : ∀ a b : ℝ, IntervalIntegrable g volume a b := fun a b =>
    hcont.intervalIntegrable a b
  have hcongr : ∫ u in (0 : ℝ)..1, max (Real.cos (2 * Real.pi * u - θ)) 0 =
      ∫ u in (0 : ℝ)..1, g (u - φ) := by
    apply intervalIntegral.integral_congr
    intro u _
    dsimp [g]
    rw [harg u]
  rw [hcongr]
  have hsubst : ∫ u in (0 : ℝ)..1, g (u - φ) = ∫ v in (-φ)..(1 - φ), g v := by
    have h := intervalIntegral.integral_comp_add_right (f := g) (a := (0 : ℝ)) (b := 1) (-φ)
    simpa [sub_eq_add_neg] using h
  rw [hsubst]
  have hshift : ∫ v in (-φ)..(1 - φ), g v = ∫ v in (0 : ℝ)..1, g v := by
    have h := hper.intervalIntegral_add_eq (-φ) 0
    convert h using 2 <;> ring
  rw [hshift]
  have hbase := cos_pos_part_integral_zero_interval_k7q2f
  simpa [g] using hbase

private theorem cos_pos_part_integral_nat_interval_k7q2f (n : ℕ) (hn : 0 < n) (θ : ℝ) :
    ∫ x in (0 : ℝ)..1, max (Real.cos (2 * Real.pi * (n : ℝ) * x - θ)) 0 = 1 / Real.pi := by
  let g : ℝ → ℝ := fun u => max (Real.cos (2 * Real.pi * u - θ)) 0
  have hnR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hper : Function.Periodic g 1 := cos_pos_part_periodic_k7q2f θ
  have hcont : Continuous g := by
    dsimp [g]
    fun_prop
  have hint : ∀ a b : ℝ, IntervalIntegrable g volume a b := fun a b =>
    hcont.intervalIntegrable a b
  have hfun : (fun x : ℝ => max (Real.cos (2 * Real.pi * (n : ℝ) * x - θ)) 0) =
      fun x : ℝ => g ((n : ℝ) * x) := by
    funext x
    dsimp [g]
    congr 2
    ring
  rw [hfun]
  rw [intervalIntegral.integral_comp_mul_left (f := g) (a := (0 : ℝ)) (b := 1)
    (c := (n : ℝ)) hnR.ne']
  have hz : ∫ x in ((n : ℝ) * 0)..((n : ℝ) * 1), g x =
      (n : ℝ) • ∫ x in (0 : ℝ)..1, g x := by
    have h := hper.intervalIntegral_add_zsmul_eq (n := (n : ℤ)) (t := 0) hint
    have h' : ∫ x in (0 : ℝ)..((n : ℤ) : ℝ), g x =
        ((n : ℤ) : ℝ) • ∫ x in (0 : ℝ)..1, g x := by
      simpa [zsmul_eq_mul] using h
    have hncast : ((n : ℤ) : ℝ) = (n : ℝ) := by push_cast; ring
    simpa [hncast] using h'
  rw [hz]
  rw [smul_smul]
  rw [inv_mul_cancel₀ hnR.ne', one_smul]
  exact cos_pos_part_integral_shift_interval_k7q2f θ

private theorem cos_pos_part_integral_int_interval_k7q2f (t : ℤ) (ht : t ≠ 0) (θ : ℝ) :
    ∫ x in (0 : ℝ)..1, max (Real.cos (2 * Real.pi * (t : ℝ) * x - θ)) 0 = 1 / Real.pi := by
  have hnpos : 0 < t.natAbs := Int.natAbs_pos.mpr ht
  rcases le_total 0 t with hnonneg | hnonpos
  · have hcast : (t.natAbs : ℤ) = t := Int.natAbs_of_nonneg hnonneg
    have hcastR : (t.natAbs : ℝ) = (t : ℝ) := by
      have h2 : ((t.natAbs : ℤ) : ℝ) = (t : ℝ) := by
        exact congrArg (fun z : ℤ => (z : ℝ)) hcast
      rwa [Int.cast_natCast] at h2
    have h := cos_pos_part_integral_nat_interval_k7q2f t.natAbs hnpos θ
    simpa [hcastR] using h
  · have hcast : (t.natAbs : ℤ) = -t := Int.ofNat_natAbs_of_nonpos hnonpos
    have hcastR : (t : ℝ) = -(t.natAbs : ℝ) := by
      have h2 : ((t.natAbs : ℤ) : ℝ) = ((-t : ℤ) : ℝ) := by
        exact congrArg (fun z : ℤ => (z : ℝ)) hcast
      rw [Int.cast_neg, Int.cast_natCast] at h2
      linarith
    have hfun : (fun x : ℝ => max (Real.cos (2 * Real.pi * (t : ℝ) * x - θ)) 0) =
        fun x : ℝ => max (Real.cos (2 * Real.pi * (t.natAbs : ℝ) * x - (-θ))) 0 := by
      funext x
      have harg : 2 * Real.pi * (t : ℝ) * x - θ =
          -(2 * Real.pi * (t.natAbs : ℝ) * x - (-θ)) := by
        rw [hcastR]
        ring
      rw [harg, Real.cos_neg]
    rw [hfun]
    exact cos_pos_part_integral_nat_interval_k7q2f t.natAbs hnpos (-θ)


/-- Counterexample to the large-frequency positive-part leaf at t = 2, theta = 0.
The integral of the positive part of cos(4 pi alpha) over the unit interval is
1 / pi, while the stated right-hand side is 1 / (2 pi). -/
theorem not_leaf_arc_cosine_positive_part_large :
    ¬ (type_of% @leaf_arc_cosine_positive_part_large) := by
  intro h
  have h2 := h (2 : ℤ) (by norm_num) 0
  have hInt : ∫ α in Set.Ioc (0 : ℝ) 1,
      max (Real.cos (2 * Real.pi * ((2 : ℤ) : ℝ) * α - (0 : ℝ))) 0 = 1 / Real.pi := by
    rw [← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
    simpa using cos_pos_part_integral_int_interval_k7q2f (2 : ℤ) (by decide) 0
  have hR : (1 : ℝ) / (Real.pi * ((|(2 : ℤ)| : ℤ) : ℝ)) = 1 / (2 * Real.pi) := by
    norm_num
    ring
  rw [hInt, hR] at h2
  have hne : (1 : ℝ) / Real.pi ≠ 1 / (2 * Real.pi) := by
    intro hEq
    have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
    field_simp [hpi] at hEq
    linarith
  exact hne h2

end LeanLab.KumchevLiu2007.Task972
