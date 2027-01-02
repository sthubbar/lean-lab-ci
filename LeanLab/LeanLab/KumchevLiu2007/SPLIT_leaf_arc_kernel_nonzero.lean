/-
Split of the oscillatory arc kernel bound into smaller pieces. Each LEAF is
one identity or one estimate. The assembly rebuilds the sealed statement from
the leaves. AI wrote the Lean code.
-/
import LeanLab.KumchevLiu2007.SPLIT_leaf_one_root_band_size

namespace LeanLab.KumchevLiu2007.Task972

open Filter Real Complex MeasureTheory Task556a Task556d BlockSplit628
open scoped BigOperators Topology
attribute [local instance] Classical.propDecidable

private theorem cos_pos_part_periodic_k7q2 (θ : ℝ) :
    Function.Periodic (fun u : ℝ => max (Real.cos (2 * Real.pi * u - θ)) 0) 1 := by
  intro u
  dsimp only
  have harg : 2 * Real.pi * (u + 1) - θ = (2 * Real.pi * u - θ) + 2 * Real.pi := by ring
  rw [harg, Real.cos_add_two_pi]

private theorem cos_pos_part_integral_zero_interval_k7q2 :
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

private theorem cos_pos_part_integral_shift_interval_k7q2 (θ : ℝ) :
    ∫ u in (0 : ℝ)..1, max (Real.cos (2 * Real.pi * u - θ)) 0 = 1 / Real.pi := by
  let g : ℝ → ℝ := fun u => max (Real.cos (2 * Real.pi * u)) 0
  let φ : ℝ := θ / (2 * Real.pi)
  have h2pi : (2 * Real.pi) ≠ 0 := by positivity
  have harg : ∀ u : ℝ, 2 * Real.pi * u - θ = 2 * Real.pi * (u - φ) := by
    intro u
    dsimp [φ]
    field_simp [h2pi]
  have hper : Function.Periodic g 1 := by
    have h := cos_pos_part_periodic_k7q2 0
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
  have hbase := cos_pos_part_integral_zero_interval_k7q2
  simpa [g] using hbase

private theorem cos_pos_part_integral_nat_interval_k7q2 (n : ℕ) (hn : 0 < n) (θ : ℝ) :
    ∫ x in (0 : ℝ)..1, max (Real.cos (2 * Real.pi * (n : ℝ) * x - θ)) 0 = 1 / Real.pi := by
  let g : ℝ → ℝ := fun u => max (Real.cos (2 * Real.pi * u - θ)) 0
  have hnR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hper : Function.Periodic g 1 := cos_pos_part_periodic_k7q2 θ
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
  exact cos_pos_part_integral_shift_interval_k7q2 θ

private theorem cos_pos_part_integral_int_interval_k7q2 (t : ℤ) (ht : t ≠ 0) (θ : ℝ) :
    ∫ x in (0 : ℝ)..1, max (Real.cos (2 * Real.pi * (t : ℝ) * x - θ)) 0 = 1 / Real.pi := by
  have hnpos : 0 < t.natAbs := Int.natAbs_pos.mpr ht
  rcases le_total 0 t with hnonneg | hnonpos
  · have hcast : (t.natAbs : ℤ) = t := Int.natAbs_of_nonneg hnonneg
    have hcastR : (t.natAbs : ℝ) = (t : ℝ) := by
      have h2 : ((t.natAbs : ℤ) : ℝ) = (t : ℝ) := by
        exact congrArg (fun z : ℤ => (z : ℝ)) hcast
      rwa [Int.cast_natCast] at h2
    have h := cos_pos_part_integral_nat_interval_k7q2 t.natAbs hnpos θ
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
    exact cos_pos_part_integral_nat_interval_k7q2 t.natAbs hnpos (-θ)

/-- LEAF: phase rotation, the first step of the oscillatory kernel estimate.
A complex integral is rotated by a phase so that its norm equals the real
part of the rotated integral, which is the integral of a shifted cosine. -/
theorem leaf_arc_phase_rotation (E : Set ℝ) (hE : MeasurableSet E)
    (hsub : E ⊆ Set.Ioc (0 : ℝ) 1) (t : ℤ) :
    ∃ θ : ℝ,
      ‖∫ α in E, fourier t (α : AddCircle (1 : ℝ))‖ =
        ∫ α in E, Real.cos (2 * Real.pi * (t : ℝ) * α - θ) := by
  let x : ℝ → ℝ := fun α => 2 * Real.pi * (t : ℝ) * α
  let f : ℝ → ℂ := fun α => (Real.cos (x α) : ℂ) + (Real.sin (x α) : ℂ) * Complex.I
  have hfourier : ∀ α : ℝ, fourier t (α : AddCircle (1 : ℝ)) = f α := by
    intro α
    rw [fourier_coe_apply]
    dsimp [f]
    have harg : 2 * (Real.pi : ℂ) * Complex.I * (t : ℂ) * (α : ℂ) / (1 : ℂ) =
        ((x α : ℝ) : ℂ) * Complex.I := by
      dsimp [x]
      push_cast
      ring
    rw [harg, Complex.exp_ofReal_mul_I]
  have hEfinite : volume E ≠ ⊤ := by
    have hle : volume E ≤ volume (Set.Ioc (0 : ℝ) 1) := measure_mono hsub
    exact (lt_of_le_of_lt hle measure_Ioc_lt_top).ne
  have hfcont : Continuous f := by
    dsimp [f, x]
    fun_prop
  have hnorm_f : ∀ α : ℝ, ‖f α‖ = 1 := by
    intro α
    have h := Complex.norm_exp_ofReal_mul_I (x α)
    rw [Complex.exp_ofReal_mul_I] at h
    exact h
  have hfint : IntegrableOn f E volume := by
    apply Measure.integrableOn_of_bounded hEfinite hfcont.aestronglyMeasurable (M := 1)
    exact Eventually.of_forall fun α => (hnorm_f α).le
  let z : ℂ := ∫ α in E, fourier t (α : AddCircle (1 : ℝ))
  have hfint_fourier : IntegrableOn (fun α : ℝ => fourier t (α : AddCircle (1 : ℝ))) E volume := by
    have hfun : (fun α : ℝ => fourier t (α : AddCircle (1 : ℝ))) = f := funext hfourier
    rw [hfun]
    exact hfint
  let A : ℝ := ∫ α in E, Real.cos (x α)
  let B : ℝ := ∫ α in E, Real.sin (x α)
  have hcos_int : IntegrableOn (fun α : ℝ => Real.cos (x α)) E volume := by
    have hcont : Continuous (fun α : ℝ => Real.cos (x α)) := by
      dsimp [x]
      fun_prop
    apply Measure.integrableOn_of_bounded hEfinite hcont.aestronglyMeasurable (M := 1)
    refine Eventually.of_forall fun α => ?_
    simpa [Real.norm_eq_abs] using Real.abs_cos_le_one (x α)
  have hsin_int : IntegrableOn (fun α : ℝ => Real.sin (x α)) E volume := by
    have hcont : Continuous (fun α : ℝ => Real.sin (x α)) := by
      dsimp [x]
      fun_prop
    apply Measure.integrableOn_of_bounded hEfinite hcont.aestronglyMeasurable (M := 1)
    refine Eventually.of_forall fun α => ?_
    simpa [Real.norm_eq_abs] using Real.abs_sin_le_one (x α)
  have hz_decomp : z = (A : ℂ) + (B : ℂ) * Complex.I := by
    have h := setIntegral_re_add_im (i := E) hfint_fourier
    have hre : ∫ x in E, RCLike.re ((fourier t) (x : AddCircle (1 : ℝ))) = A := by
      apply setIntegral_congr_fun hE
      intro x _xmem
      dsimp only
      rw [hfourier x]
      dsimp [f]
      simp
    have him : ∫ x in E, RCLike.im ((fourier t) (x : AddCircle (1 : ℝ))) = B := by
      apply setIntegral_congr_fun hE
      intro x _xmem
      dsimp only
      rw [hfourier x]
      dsimp [f]
      simp [Complex.sin_ofReal_re]
    rw [hre, him] at h
    exact h.symm
  have hzre : z.re = A := by
    have h := congrArg Complex.re hz_decomp
    simpa using h
  have hzim : z.im = B := by
    have h := congrArg Complex.im hz_decomp
    simpa using h
  let θ : ℝ := Complex.arg z
  refine ⟨θ, ?_⟩
  change ‖z‖ = ∫ α in E, Real.cos (x α - θ)
  have hcos_decomp : ∫ α in E, Real.cos (x α - θ) =
      A * Real.cos θ + B * Real.sin θ := by
    have hpt : ∀ α : ℝ, Real.cos (x α - θ) =
        Real.cos (x α) * Real.cos θ + Real.sin (x α) * Real.sin θ := fun α =>
      Real.cos_sub (x α) θ
    have hint1 : IntegrableOn (fun α : ℝ => Real.cos (x α) * Real.cos θ) E volume :=
      hcos_int.mul_const _
    have hint2 : IntegrableOn (fun α : ℝ => Real.sin (x α) * Real.sin θ) E volume :=
      hsin_int.mul_const _
    calc ∫ α in E, Real.cos (x α - θ)
        = ∫ α in E, (Real.cos (x α) * Real.cos θ + Real.sin (x α) * Real.sin θ) := by
          apply setIntegral_congr_fun hE
          intro α _αmem
          dsimp only
          rw [hpt α]
      _ = (∫ α in E, Real.cos (x α) * Real.cos θ) +
            (∫ α in E, Real.sin (x α) * Real.sin θ) := integral_add hint1 hint2
      _ = A * Real.cos θ + B * Real.sin θ := by
          dsimp [A, B]
          rw [integral_mul_const, integral_mul_const]
  by_cases hz0 : z = 0
  · have hz_decomp0 : (A : ℂ) + (B : ℂ) * Complex.I = 0 := by
      rw [← hz_decomp]
      exact hz0
    have hA0 : A = 0 := by
      have hre := congrArg Complex.re hz_decomp0
      simpa using hre
    have hB0 : B = 0 := by
      have him := congrArg Complex.im hz_decomp0
      simpa using him
    rw [hcos_decomp, hA0, hB0]
    simp [hz0]
  · have hnormpos : 0 < ‖z‖ := norm_pos_iff.mpr hz0
    have hA : A = ‖z‖ * Real.cos θ := by
      have h := Complex.norm_mul_cos_arg z
      have hA' : A = z.re := hzre.symm
      have h' : ‖z‖ * Real.cos θ = A := by
        dsimp [θ]
        exact h.trans hzre
      exact h'.symm
    have hB : B = ‖z‖ * Real.sin θ := by
      have h := Complex.norm_mul_sin_arg z
      have h' : ‖z‖ * Real.sin θ = B := by
        dsimp [θ]
        exact h.trans hzim
      exact h'.symm
    rw [hcos_decomp, hA, hB]
    calc ‖z‖ = ‖z‖ * (Real.sin θ ^ 2 + Real.cos θ ^ 2) := by
          rw [Real.sin_sq_add_cos_sq]
          ring
      _ = ‖z‖ * Real.cos θ * Real.cos θ + ‖z‖ * Real.sin θ * Real.sin θ := by ring

/-- LEAF: pointwise cosine majorant, the second step of the oscillatory
kernel estimate. The integral of the shifted cosine over the measurable set
is at most the integral over the whole unit interval of the positive part of
that cosine, because the positive part dominates the cosine on the set and
is nonnegative outside it. -/
theorem leaf_arc_cosine_pointwise_majorant (E : Set ℝ) (hE : MeasurableSet E)
    (hsub : E ⊆ Set.Ioc (0 : ℝ) 1) (t : ℤ) (θ : ℝ) :
    ∫ α in E, Real.cos (2 * Real.pi * (t : ℝ) * α - θ) ≤
      ∫ α in Set.Ioc (0 : ℝ) 1,
        max (Real.cos (2 * Real.pi * (t : ℝ) * α - θ)) 0 := by
  let f : ℝ → ℝ := fun α => Real.cos (2 * Real.pi * (t : ℝ) * α - θ)
  let g : ℝ → ℝ := fun α => max (Real.cos (2 * Real.pi * (t : ℝ) * α - θ)) 0
  have hEfinite : volume E ≠ ⊤ := by
    have hle : volume E ≤ volume (Set.Ioc (0 : ℝ) 1) := measure_mono hsub
    exact (lt_of_le_of_lt hle measure_Ioc_lt_top).ne
  have hIfinite : volume (Set.Ioc (0 : ℝ) 1) ≠ ⊤ := measure_Ioc_lt_top.ne
  have hfcont : Continuous f := by
    dsimp [f]
    fun_prop
  have hgcont : Continuous g := by
    dsimp [g]
    fun_prop
  have hfE : IntegrableOn f E volume := by
    apply Measure.integrableOn_of_bounded hEfinite hfcont.aestronglyMeasurable (M := 1)
    refine Eventually.of_forall fun α => ?_
    dsimp [f]
    simpa [Real.norm_eq_abs] using Real.abs_cos_le_one (2 * Real.pi * (t : ℝ) * α - θ)
  have hgE : IntegrableOn g E volume := by
    apply Measure.integrableOn_of_bounded hEfinite hgcont.aestronglyMeasurable (M := 1)
    refine Eventually.of_forall fun α => ?_
    dsimp [g]
    have hmax0 : 0 ≤ max (Real.cos (2 * Real.pi * (t : ℝ) * α - θ)) 0 := le_max_right _ _
    have hmax1 : max (Real.cos (2 * Real.pi * (t : ℝ) * α - θ)) 0 ≤ 1 := by
      apply max_le
      · exact Real.cos_le_one _
      · norm_num
    simpa [Real.norm_eq_abs, abs_of_nonneg hmax0] using hmax1
  have hgI : IntegrableOn g (Set.Ioc (0 : ℝ) 1) volume := by
    apply Measure.integrableOn_of_bounded hIfinite hgcont.aestronglyMeasurable (M := 1)
    refine Eventually.of_forall fun α => ?_
    dsimp [g]
    have hmax0 : 0 ≤ max (Real.cos (2 * Real.pi * (t : ℝ) * α - θ)) 0 := le_max_right _ _
    have hmax1 : max (Real.cos (2 * Real.pi * (t : ℝ) * α - θ)) 0 ≤ 1 := by
      apply max_le
      · exact Real.cos_le_one _
      · norm_num
    simpa [Real.norm_eq_abs, abs_of_nonneg hmax0] using hmax1
  have h1 : ∫ α in E, f α ≤ ∫ α in E, g α := by
    apply MeasureTheory.setIntegral_mono_on hfE hgE hE
    intro α _αmem
    dsimp [f, g]
    exact le_max_left _ _
  have h2 : ∫ α in E, g α ≤ ∫ α in Set.Ioc (0 : ℝ) 1, g α := by
    apply MeasureTheory.setIntegral_mono_set hgI
    · exact Eventually.of_forall fun α => le_max_right _ _
    · exact Eventually.of_forall fun α hα => hsub hα
  exact le_trans h1 h2

/-- LEAF: unit frequency positive-part integral, the third step of the
oscillatory kernel estimate. When the integer frequency has absolute value
one, the shifted cosine runs through one period on the unit interval, and
the integral of its positive part equals one over pi. -/
theorem leaf_arc_cosine_positive_part_unit (t : ℤ) (ht : |t| = 1) (θ : ℝ) :
    ∫ α in Set.Ioc (0 : ℝ) 1,
      max (Real.cos (2 * Real.pi * (t : ℝ) * α - θ)) 0 =
        1 / Real.pi := by
  have htne : t ≠ 0 := by
    intro h0
    rw [h0] at ht
    norm_num at ht
  rw [← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
  exact cos_pos_part_integral_int_interval_k7q2 t htne θ

/-- LEAF: large frequency positive-part integral, the fourth step of the
oscillatory kernel estimate. This records the proposed value of the
positive-part cosine integral when the absolute frequency is at least two,
dividing the single-period value by the absolute frequency. -/
theorem leaf_arc_cosine_positive_part_large (t : ℤ) (ht : 2 ≤ |t|) (θ : ℝ) :
    ∫ α in Set.Ioc (0 : ℝ) 1,
      max (Real.cos (2 * Real.pi * (t : ℝ) * α - θ)) 0 =
        1 / (Real.pi * ((|t| : ℤ) : ℝ)) := by
  sorry

/-- Assembly of the oscillatory arc kernel bound from the leaves above.
The norm of the integral is written as a shifted cosine integral, dominated
by the positive part of the cosine on the unit interval, and evaluated by the
unit frequency or large frequency leaf according to the absolute value of t. -/
theorem leaf_arc_kernel_nonzero_split (E : Set ℝ) (hE : MeasurableSet E)
    (hsub : E ⊆ Set.Ioc (0 : ℝ) 1) (t : ℤ) (ht : t ≠ 0) :
    ‖∫ α in E, fourier t (α : AddCircle (1 : ℝ))‖ ≤ 1 / (Real.pi * ((|t| : ℤ) : ℝ)) := by
  by_cases h1 : |t| = 1
  · obtain ⟨θ, hθ⟩ := leaf_arc_phase_rotation E hE hsub t
    calc ‖∫ α in E, fourier t (α : AddCircle (1 : ℝ))‖
        = ∫ α in E, Real.cos (2 * Real.pi * (t : ℝ) * α - θ) := hθ
      _ ≤ ∫ α in Set.Ioc (0 : ℝ) 1,
            max (Real.cos (2 * Real.pi * (t : ℝ) * α - θ)) 0 :=
          leaf_arc_cosine_pointwise_majorant E hE hsub t θ
      _ = 1 / Real.pi := leaf_arc_cosine_positive_part_unit t h1 θ
      _ = 1 / (Real.pi * ((|t| : ℤ) : ℝ)) := by
          rw [h1]
          norm_num
  · have h2 : (2 : ℤ) ≤ |t| := by
      have hpos : (0 : ℤ) < |t| := abs_pos.mpr ht
      omega
    obtain ⟨θ, hθ⟩ := leaf_arc_phase_rotation E hE hsub t
    calc ‖∫ α in E, fourier t (α : AddCircle (1 : ℝ))‖
        = ∫ α in E, Real.cos (2 * Real.pi * (t : ℝ) * α - θ) := hθ
      _ ≤ ∫ α in Set.Ioc (0 : ℝ) 1,
            max (Real.cos (2 * Real.pi * (t : ℝ) * α - θ)) 0 :=
          leaf_arc_cosine_pointwise_majorant E hE hsub t θ
      _ = 1 / (Real.pi * ((|t| : ℤ) : ℝ)) :=
          leaf_arc_cosine_positive_part_large t h2 θ

end LeanLab.KumchevLiu2007.Task972
