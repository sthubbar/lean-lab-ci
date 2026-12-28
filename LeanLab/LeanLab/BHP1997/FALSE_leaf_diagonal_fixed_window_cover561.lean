/-
FALSE witness for leaf_diagonal_fixed_window_cover561 of
LeanLab.BHP1997.SPLIT_leaf_multiplicative_windows_bound_diagonal561.
The target statement is refuted by an explicit oscillatory coefficient block.
No existing statement is changed and no sorry is used. AI wrote the Lean code.
Goldbach is open.
-/
import LeanLab.BHP1997.SPLIT_leaf_multiplicative_windows_bound_diagonal561

namespace LeanLab.BHP1997.Decomp561d
open Classical Complex Thm2 MeasureTheory Set
open scoped ComplexConjugate

private lemma clamp_abs_sub_v8n3c (C W x y : ℝ) (hW : 0 < W) :
    |max 0 (min 1 (2 - 2 * |x - C| / W)) -
        max 0 (min 1 (2 - 2 * |y - C| / W))|
      ≤ (2 / W) * |x - y| := by
  have hWne : W ≠ 0 := ne_of_gt hW
  have hcoef : 0 ≤ 2 / W := by positivity
  have hg : |(2 - 2 * |x - C| / W) - (2 - 2 * |y - C| / W)|
      ≤ (2 / W) * |x - y| := by
    have hdiff : (2 - 2 * |x - C| / W) - (2 - 2 * |y - C| / W)
        = (2 / W) * (|y - C| - |x - C|) := by
      field_simp [hWne]; all_goals ring
    rw [hdiff, abs_mul, abs_of_nonneg hcoef]
    have hcomm : abs (abs (y - C) - abs (x - C)) =
        abs (abs (x - C) - abs (y - C)) := abs_sub_comm _ _
    rw [hcomm]
    refine mul_le_mul_of_nonneg_left ?_ hcoef
    have hle := abs_abs_sub_abs_le_abs_sub (x - C) (y - C)
    have hsub : (x - C) - (y - C) = x - y := by ring
    rw [hsub] at hle
    exact hle
  have h1 := abs_max_sub_max_le_max (0 : ℝ)
      (min 1 (2 - 2 * |x - C| / W)) 0 (min 1 (2 - 2 * |y - C| / W))
  have h1eq : max |(0 : ℝ) - 0| |min 1 (2 - 2 * |x - C| / W) -
      min 1 (2 - 2 * |y - C| / W)| =
      |min 1 (2 - 2 * |x - C| / W) - min 1 (2 - 2 * |y - C| / W)| := by
    rw [sub_self, abs_zero]
    exact max_eq_right (abs_nonneg _)
  rw [h1eq] at h1
  have h2 := abs_min_sub_min_le_max (1 : ℝ)
      (2 - 2 * |x - C| / W) 1 (2 - 2 * |y - C| / W)
  have h2eq : max |(1 : ℝ) - 1| |(2 - 2 * |x - C| / W) -
      (2 - 2 * |y - C| / W)| = |(2 - 2 * |x - C| / W) -
      (2 - 2 * |y - C| / W)| := by
    rw [sub_self, abs_zero]
    exact max_eq_right (abs_nonneg _)
  rw [h2eq] at h2
  exact h1.trans (h2.trans hg)

private lemma exp_phase_sub_le_v8n3c (nr x y : ℝ) (hnr : 0 < nr) :
    ‖Complex.exp (Complex.I * ((Real.pi * (x / nr) : ℝ) : ℂ)) -
      Complex.exp (Complex.I * ((Real.pi * (y / nr) : ℝ) : ℂ))‖
      ≤ (Real.pi / nr) * |x - y| := by
  have hAreal : Real.pi * (x / nr)
      = Real.pi * (y / nr) + Real.pi * ((x - y) / nr) := by
    field_simp [ne_of_gt hnr]
    all_goals ring
  have hA : ((Real.pi * (x / nr) : ℝ) : ℂ)
      = ((Real.pi * (y / nr) : ℝ) : ℂ) + ((Real.pi * ((x - y) / nr) : ℝ) : ℂ) := by
    have hcast := congrArg (fun t : ℝ => (t : ℂ)) hAreal
    push_cast at hcast
    simpa using hcast
  have hdiff : Complex.exp (Complex.I * ((Real.pi * (x / nr) : ℝ) : ℂ)) -
      Complex.exp (Complex.I * ((Real.pi * (y / nr) : ℝ) : ℂ))
      = Complex.exp (Complex.I * ((Real.pi * (y / nr) : ℝ) : ℂ)) *
        (Complex.exp (Complex.I * ((Real.pi * ((x - y) / nr) : ℝ) : ℂ)) - 1) := by
    rw [hA, mul_add, Complex.exp_add]
    ring
  rw [hdiff, norm_mul, Complex.norm_exp_I_mul_ofReal, one_mul]
  have hsub := Real.norm_exp_I_mul_ofReal_sub_one_le
      (x := Real.pi * ((x - y) / nr))
  refine hsub.trans ?_
  have hcalc : ‖Real.pi * ((x - y) / nr)‖ = (Real.pi / nr) * |x - y| := by
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos Real.pi_pos,
      abs_div, abs_of_pos hnr]
    ring
  rw [hcalc]

private lemma exp_shift_even_v8n3c (nr y : ℝ) (hnr : nr ≠ 0) (k : ℕ) :
    Complex.exp (Complex.I * ((Real.pi * ((y + 2 * (k : ℝ) * nr) / nr) : ℝ) : ℂ))
      = Complex.exp (Complex.I * ((Real.pi * (y / nr) : ℝ) : ℂ)) := by
  have hreal : Real.pi * ((y + 2 * (k : ℝ) * nr) / nr)
      = Real.pi * (y / nr) + (k : ℝ) * (2 * Real.pi) := by
    field_simp [hnr]
  have h1 : ((Real.pi * ((y + 2 * (k : ℝ) * nr) / nr) : ℝ) : ℂ)
      = ((Real.pi * (y / nr) : ℝ) : ℂ) + (k : ℂ) * (2 * (Real.pi : ℂ)) := by
    have hcast := congrArg (fun t : ℝ => (t : ℂ)) hreal
    push_cast at hcast
    simpa using hcast
  have harg : Complex.I * ((Real.pi * ((y + 2 * (k : ℝ) * nr) / nr) : ℝ) : ℂ)
      = Complex.I * ((Real.pi * (y / nr) : ℝ) : ℂ) +
        (k : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by
    rw [h1]
    ring
  rw [harg, Complex.exp_add, Complex.exp_nat_mul_two_pi_mul_I, mul_one]

private lemma exp_shift_odd_v8n3c (nr y : ℝ) (hnr : nr ≠ 0) :
    Complex.exp (Complex.I * ((Real.pi * ((y + 5 * nr) / nr) : ℝ) : ℂ))
      = - Complex.exp (Complex.I * ((Real.pi * (y / nr) : ℝ) : ℂ)) := by
  have hreal : Real.pi * ((y + 5 * nr) / nr)
      = Real.pi * (y / nr) + 5 * Real.pi := by
    field_simp [hnr]
  have h1 : ((Real.pi * ((y + 5 * nr) / nr) : ℝ) : ℂ)
      = ((Real.pi * (y / nr) : ℝ) : ℂ) + 5 * (Real.pi : ℂ) := by
    have hcast := congrArg (fun t : ℝ => (t : ℂ)) hreal
    push_cast at hcast
    simpa using hcast
  have harg : Complex.I * ((Real.pi * ((y + 5 * nr) / nr) : ℝ) : ℂ)
      = Complex.I * ((Real.pi * (y / nr) : ℝ) : ℂ) +
        ((2 : ℕ) : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) + (Real.pi : ℂ) * Complex.I := by
    rw [h1]
    ring
  rw [harg, Complex.exp_add, Complex.exp_add, Complex.exp_nat_mul_two_pi_mul_I,
    Complex.exp_pi_mul_I]
  ring

private lemma sum_Icc_b_eq_v8n3c (F : ℝ → ℂ) (A B : ℕ)
    (hA : 1 ≤ A) (hAB : A - 1 ≤ B) :
    (∑ m ∈ Finset.Icc A B, (F (m : ℝ) - F ((m : ℝ) - 1)))
      = F (B : ℝ) - F (((A - 1 : ℕ) : ℝ)) := by
  set G : ℕ → ℂ := fun k => F (k : ℝ) with hG
  have hterm : ∀ m ∈ Finset.Icc A B,
      F (m : ℝ) - F ((m : ℝ) - 1) = G m - G (m - 1) := by
    intro m hm
    have hm1 : 1 ≤ m := le_trans hA (Finset.mem_Icc.mp hm).1
    have hcastm : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by
      rw [Nat.cast_sub hm1]
      norm_num
    simp only [hG]
    rw [hcastm]
  rw [Finset.sum_congr rfl hterm]
  have hmain : ∀ B : ℕ, A - 1 ≤ B →
      (∑ m ∈ Finset.Icc A B, (G m - G (m - 1))) = G B - G (A - 1) := by
    intro B hB
    induction B, hB using Nat.le_induction with
    | base =>
        have hempty : Finset.Icc A (A - 1) = ∅ :=
          Finset.Icc_eq_empty (by omega)
        simp [hempty]
    | succ B hB ih =>
        have hAle : A ≤ B + 1 := by omega
        rw [Finset.sum_Icc_succ_top (f := fun m => G m - G (m - 1)) hAle, ih]
        have h2 : B + 1 - 1 = B := by omega
        rw [h2]
        ring
  simpa only [hG] using hmain B hAB

private lemma sum_filter_support_eq_v8n3c {Y u v : ℝ} {F : ℝ → ℂ} {b : ℕ → ℂ}
    (hb : ∀ m : ℕ, 0 < m → b m = F (m : ℝ) - F ((m : ℝ) - 1))
    (hY0 : 0 ≤ Y) (hu0 : 0 < u) (huv : u ≤ v) (huY : Y < u) (hv2Y : v ≤ 2 * Y) :
    (∑ m ∈ (support561 Y).filter (fun m : ℕ => u ≤ (m : ℝ) ∧ (m : ℝ) ≤ v), b m)
      = F (⌊v⌋₊ : ℝ) - F (((⌈u⌉₊ - 1 : ℕ) : ℝ)) := by
  have hA1 : 1 ≤ ⌈u⌉₊ := Nat.one_le_ceil_iff.mpr hu0
  have hAB : ⌈u⌉₊ - 1 ≤ ⌊v⌋₊ := by
    have h1 : ⌈u⌉₊ ≤ ⌈v⌉₊ := Nat.ceil_mono huv
    have h2 : ⌈v⌉₊ ≤ ⌊v⌋₊ + 1 := Nat.ceil_le_floor_add_one v
    omega
  have hv0 : 0 ≤ v := le_trans (le_of_lt hu0) huv
  have hfilter : (support561 Y).filter (fun m : ℕ => u ≤ (m : ℝ) ∧ (m : ℝ) ≤ v)
      = Finset.Icc ⌈u⌉₊ ⌊v⌋₊ := by
    apply Finset.ext
    intro m
    simp only [Finset.mem_filter, Finset.mem_Icc]
    constructor
    · rintro ⟨hms, h1, h2⟩
      exact ⟨Nat.ceil_le.mpr h1, Nat.le_floor h2⟩
    · rintro ⟨h1, h2⟩
      have hum : u ≤ (m : ℝ) := Nat.ceil_le.mp h1
      have hmv : (m : ℝ) ≤ v := (Nat.cast_le.mpr h2).trans (Nat.floor_le hv0)
      have hmY : (⌊Y⌋₊ : ℝ) < (m : ℝ) :=
        lt_of_le_of_lt (Nat.floor_le hY0) (lt_of_lt_of_le huY hum)
      have hsupport : m ∈ support561 Y := by
        rw [support561]
        refine Finset.mem_Ioc.mpr ⟨?_, ?_⟩
        · exact_mod_cast hmY
        · exact Nat.le_floor (hmv.trans hv2Y)
      exact ⟨hsupport, hum, hmv⟩
  rw [hfilter]
  have hterm : ∀ m ∈ Finset.Icc ⌈u⌉₊ ⌊v⌋₊,
      b m = F (m : ℝ) - F ((m : ℝ) - 1) := by
    intro m hm
    have hge : ⌈u⌉₊ ≤ m := (Finset.mem_Icc.mp hm).1
    have hmpos : 0 < m := lt_of_lt_of_le (by norm_num) (le_trans hA1 hge)
    exact hb m hmpos
  rw [Finset.sum_congr rfl hterm]
  exact sum_Icc_b_eq_v8n3c F ⌈u⌉₊ ⌊v⌋₊ hA1 hAB

private lemma window_sum_near_v8n3c {Y u v : ℝ} {F : ℝ → ℂ} {b : ℕ → ℂ} {L : ℝ}
    (hL : 0 ≤ L)
    (hb : ∀ m : ℕ, 0 < m → b m = F (m : ℝ) - F ((m : ℝ) - 1))
    (hFL : ∀ x y : ℝ, ‖F x - F y‖ ≤ L * |x - y|)
    (hY0 : 0 ≤ Y) (hu0 : 0 < u) (huv : u ≤ v) (huY : Y < u) (hv2Y : v ≤ 2 * Y) :
    ‖(∑ m ∈ (support561 Y).filter (fun m : ℕ => u ≤ (m : ℝ) ∧ (m : ℝ) ≤ v), b m) -
        (F v - F u)‖ ≤ 2 * L := by
  rw [sum_filter_support_eq_v8n3c hb hY0 hu0 huv huY hv2Y]
  have hA1 : 1 ≤ ⌈u⌉₊ := Nat.one_le_ceil_iff.mpr hu0
  have hcast : (((⌈u⌉₊ - 1 : ℕ) : ℝ)) = (⌈u⌉₊ : ℝ) - 1 := by
    rw [Nat.cast_sub hA1]
    norm_num
  have hre : (F (⌊v⌋₊ : ℝ) - F (((⌈u⌉₊ - 1 : ℕ) : ℝ))) - (F v - F u)
      = (F (⌊v⌋₊ : ℝ) - F v) + (F u - F (((⌈u⌉₊ - 1 : ℕ) : ℝ))) := by ring
  rw [hre]
  have hv0 : 0 ≤ v := le_trans (le_of_lt hu0) huv
  have hfloor : ‖F (⌊v⌋₊ : ℝ) - F v‖ ≤ L := by
    have h := hFL (⌊v⌋₊ : ℝ) v
    have hdist : |(⌊v⌋₊ : ℝ) - v| ≤ 1 := Nat.abs_floor_sub_le hv0
    simpa [mul_one] using h.trans (mul_le_mul_of_nonneg_left hdist hL)
  have hceil : ‖F u - F (((⌈u⌉₊ - 1 : ℕ) : ℝ))‖ ≤ L := by
    have h := hFL u (((⌈u⌉₊ - 1 : ℕ) : ℝ))
    have hdist : |u - (((⌈u⌉₊ - 1 : ℕ) : ℝ))| ≤ 1 := by
      rw [hcast]
      have hle := Nat.le_ceil u
      have hlt := Nat.ceil_lt_add_one (le_of_lt hu0)
      rw [abs_le]
      constructor <;> linarith
    simpa [mul_one] using h.trans (mul_le_mul_of_nonneg_left hdist hL)
  calc ‖(F (⌊v⌋₊ : ℝ) - F v) + (F u - F (((⌈u⌉₊ - 1 : ℕ) : ℝ)))‖
      ≤ ‖F (⌊v⌋₊ : ℝ) - F v‖ + ‖F u - F (((⌈u⌉₊ - 1 : ℕ) : ℝ))‖ := norm_add_le _ _
    _ ≤ L + L := add_le_add hfloor hceil
    _ = 2 * L := by ring

private lemma integral_le_of_subinterval_v8n3c {f : ℝ → ℝ}
    (hf : ∀ a c, IntervalIntegrable f volume a c) (hnn : ∀ x, 0 ≤ f x)
    {a b c d : ℝ} (h1 : a ≤ c) (h2 : c ≤ b) (h3 : b ≤ d) :
    (∫ x in c..b, f x) ≤ ∫ x in a..d, f x := by
  have e1 : (∫ x in a..d, f x) = (∫ x in a..c, f x) + (∫ x in c..d, f x) :=
    (intervalIntegral.integral_add_adjacent_intervals (hf a c) (hf c d)).symm
  have e2 : (∫ x in c..d, f x) = (∫ x in c..b, f x) + (∫ x in b..d, f x) :=
    (intervalIntegral.integral_add_adjacent_intervals (hf c b) (hf b d)).symm
  have h0a : 0 ≤ ∫ x in a..c, f x := intervalIntegral.integral_nonneg h1 (fun u _ => hnn u)
  have h0b : 0 ≤ ∫ x in b..d, f x := intervalIntegral.integral_nonneg h3 (fun u _ => hnn u)
  linarith

private lemma intervalIntegrable_window_pred_v8n3c
    (Y : ℝ) (b : ℕ → ℂ) (g : ℝ → ℝ) (hg : Continuous g) (a c : ℝ) :
    IntervalIntegrable (fun y : ℝ =>
      ‖∑ m ∈ (support561 Y).filter
          (fun m : ℕ => y ≤ (m : ℝ) ∧ (m : ℝ) ≤ y + g y), b m‖ ^ 2) volume a c := by
  rw [intervalIntegrable_iff]
  refine IntegrableOn.of_bound (C := (∑ m ∈ support561 Y, ‖b m‖) ^ 2) ?_ ?_ ?_
  · rw [Set.uIoc]
    exact measure_Ioc_lt_top
  · apply Measurable.aestronglyMeasurable
    have hrewrite : (fun y : ℝ =>
        ‖∑ m ∈ (support561 Y).filter
            (fun m : ℕ => y ≤ (m : ℝ) ∧ (m : ℝ) ≤ y + g y), b m‖ ^ 2)
        = fun y : ℝ =>
          ‖∑ m ∈ support561 Y,
            (if y ≤ (m : ℝ) ∧ (m : ℝ) ≤ y + g y then b m else 0)‖ ^ 2 := by
      funext y
      rw [Finset.sum_filter]
    rw [hrewrite]
    have hinner : Measurable (fun y : ℝ =>
        ∑ m ∈ support561 Y,
          (if y ≤ (m : ℝ) ∧ (m : ℝ) ≤ y + g y then b m else 0)) := by
      refine Finset.measurable_sum _ (fun m _ => ?_)
      have hset : MeasurableSet {y : ℝ | y ≤ (m : ℝ) ∧ (m : ℝ) ≤ y + g y} := by
        have h1 : MeasurableSet {y : ℝ | y ≤ (m : ℝ)} :=
          measurableSet_le measurable_id measurable_const
        have h2 : MeasurableSet {y : ℝ | (m : ℝ) ≤ y + g y} :=
          measurableSet_le measurable_const (measurable_id.add hg.measurable)
        exact h1.inter h2
      exact Measurable.ite hset measurable_const measurable_const
    exact (Measurable.norm hinner).pow_const 2
  · filter_upwards with y
    have hnn : (0 : ℝ) ≤ ‖∑ m ∈ (support561 Y).filter
        (fun m : ℕ => y ≤ (m : ℝ) ∧ (m : ℝ) ≤ y + g y), b m‖ ^ 2 := by positivity
    rw [Real.norm_of_nonneg hnn]
    set B : ℝ := ∑ m ∈ support561 Y, ‖b m‖ with hB
    have hle : ‖∑ m ∈ (support561 Y).filter
        (fun m : ℕ => y ≤ (m : ℝ) ∧ (m : ℝ) ≤ y + g y), b m‖ ≤ B :=
      (norm_sum_le _ _).trans (Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.filter_subset _ _) (fun x _ _ => norm_nonneg _))
    have hBnn : 0 ≤ B := Finset.sum_nonneg (fun _ _ => norm_nonneg _)
    have h1 : 0 ≤ B - ‖∑ m ∈ (support561 Y).filter
        (fun m : ℕ => y ≤ (m : ℝ) ∧ (m : ℝ) ≤ y + g y), b m‖ := by linarith
    have h2 : 0 ≤ B + ‖∑ m ∈ (support561 Y).filter
        (fun m : ℕ => y ≤ (m : ℝ) ∧ (m : ℝ) ≤ y + g y), b m‖ :=
      add_nonneg hBnn (norm_nonneg _)
    nlinarith [mul_nonneg h1 h2]

private lemma centered_q1_v0_v8n3c (Y : ℝ) (b : ℕ → ℂ)
    (χ : DirichletCharacter ℂ 1) (m : ℕ) :
    centered561 Y b 0 χ m = b m := by
  have hval : χ (m : ZMod 1) = 1 := by
    have h : (m : ZMod 1) = 1 := Subsingleton.elim _ _
    rw [h, map_one]
  simp [centered561, hval]

private lemma sum_chars_q1_v8n3c (f : DirichletCharacter ℂ 1 → ℝ) :
    (∑ χ ∈ ((Finset.univ : Finset (DirichletCharacter ℂ 1)) \
        (∅ : Finset (DirichletCharacter ℂ 1))), f χ) = f 1 := by
  have hsingle : (Finset.univ : Finset (DirichletCharacter ℂ 1)) = {1} := by
    rw [Finset.univ_unique]
    congr 1
  rw [hsingle]
  simp


private lemma num_bounds_v8n3c {nr Y T C W : ℝ} (h100 : 100 < nr)
    (hY : Y = 5 * nr ^ 3) (hT : T = 10 * nr)
    (hC : C = 6 * nr ^ 3) (hW : W = nr ^ 2) :
    (1 ≤ Y) ∧ (T ≤ Y) ∧ (Y < C - W / 4) ∧ (Y - T / 2 ≤ C - W / 4) ∧
      (C + W / 4 ≤ 3 * Y - T / 4) ∧ (C + W / 4 + T / 2 ≤ 2 * Y) ∧
      (5 * nr ≤ W / 4) ∧ (Y / 2 ≤ C - 2 * W) ∧ (C + W ≤ 3 * Y) ∧
      (Y < C - 2 * W) ∧ (C + W + 8 * nr + 4 / 3 ≤ 2 * Y) := by
  subst Y; subst T; subst C; subst W
  have hnrpos : 0 < nr := by linarith
  have hsq_ge : 100 * nr ≤ nr ^ 2 := by
    have h := mul_le_mul_of_nonneg_right (le_of_lt h100) (le_of_lt hnrpos)
    linarith
  have hcu_ge : 100 * nr ^ 2 ≤ nr ^ 3 := by
    have h : nr ^ 3 = nr * nr ^ 2 := by ring
    rw [h]
    exact mul_le_mul_of_nonneg_right (le_of_lt h100) (sq_nonneg nr)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    nlinarith [h100, hnrpos, hsq_ge, hcu_ge]

/-- FALSE as stated: `leaf_diagonal_fixed_window_cover561`. The comparison of the fixed
additive window moment with the sum of the three multiplicative window moments at the
fixed parameters z = 2^j / (3 n^2) fails for the oscillatory short coefficient block
supported near 6 n^3; the three multiplicative moments stay uniformly bounded while the
fixed additive window moment grows like n^2 / 2. -/
theorem not_leaf_diagonal_fixed_window_cover561 :
    ¬ (type_of% @leaf_diagonal_fixed_window_cover561) := by
  rintro ⟨K, hKpos, hK⟩
  obtain ⟨n, hn100, hnK⟩ :
      ∃ n : ℕ, (100 : ℝ) < (n : ℝ) ∧ K * 14400 < (n : ℝ) ^ 2 / 2 := by
    obtain ⟨n, hn⟩ := exists_nat_gt (max (100 : ℝ) (28800 * K + 1))
    refine ⟨n, ?_, ?_⟩
    · exact lt_of_le_of_lt (le_max_left _ _) hn
    · have h1 : (100 : ℝ) < (n : ℝ) := lt_of_le_of_lt (le_max_left _ _) hn
      have h2 : 28800 * K < (n : ℝ) := by
        have := lt_of_le_of_lt (le_max_right (100 : ℝ) (28800 * K + 1)) hn
        linarith
      have hn1 : (1 : ℝ) ≤ (n : ℝ) := by linarith
      have hsq : (n : ℝ) ≤ (n : ℝ) ^ 2 := by nlinarith
      nlinarith
  let nr : ℝ := (n : ℝ)
  have hnr100 : (100 : ℝ) < nr := by dsimp [nr]; exact hn100
  have hnrK : K * 14400 < nr ^ 2 / 2 := by dsimp [nr]; exact hnK
  have hnrpos : 0 < nr := by linarith
  let Y : ℝ := 5 * nr ^ 3
  let T : ℝ := 10 * nr
  let C : ℝ := 6 * nr ^ 3
  let W : ℝ := nr ^ 2
  have hWpos : 0 < W := by dsimp [W]; exact pow_pos hnrpos 2
  have hCpos : 0 < C := by dsimp [C]; exact mul_pos (by norm_num) (pow_pos hnrpos 3)
  have hYpos : 0 < Y := by dsimp [Y]; exact mul_pos (by norm_num) (pow_pos hnrpos 3)
  have hTpos : 0 < T := by dsimp [T]; exact mul_pos (by norm_num) hnrpos
  have hnr_sq_ge : 100 * nr ≤ nr ^ 2 := by
    have h := mul_le_mul_of_nonneg_right (le_of_lt hnr100) (le_of_lt hnrpos)
    linarith
  have hnr_cu_ge : 100 * nr ^ 2 ≤ nr ^ 3 := by
    have h : nr ^ 3 = nr * nr ^ 2 := by ring
    rw [h]
    exact mul_le_mul_of_nonneg_right (le_of_lt hnr100) (sq_nonneg nr)
  have hsq100 : (10000 : ℝ) ≤ nr ^ 2 := by
    have h := pow_le_pow_left₀ (show (0:ℝ) ≤ 100 by norm_num) (le_of_lt hnr100) 2
    norm_num at h ⊢
    exact h
  have hcu100 : (1000000 : ℝ) ≤ nr ^ 3 := by
    have h := pow_le_pow_left₀ (show (0:ℝ) ≤ 100 by norm_num) (le_of_lt hnr100) 3
    have h100 : (100 : ℝ) ^ 3 = 1000000 := by norm_num
    rwa [h100] at h
  let a : ℝ → ℝ := fun x => max 0 (min 1 (2 - 2 * |x - C| / W))
  let e : ℝ → ℂ := fun x => Complex.exp (Complex.I * ((Real.pi * (x / nr) : ℝ) : ℂ))
  let F : ℝ → ℂ := fun x => (a x : ℂ) * e x
  let b : ℕ → ℂ := fun m => if m = 0 then 0 else F (m : ℝ) - F ((m : ℝ) - 1)
  have ha_bounds : ∀ x : ℝ, 0 ≤ a x ∧ a x ≤ 1 := by
    intro x
    dsimp [a]
    constructor
    · exact le_max_left _ _
    · exact max_le (by norm_num) ((min_le_left _ _).trans (by norm_num))
  have ha_zero : ∀ x : ℝ, W ≤ |x - C| → a x = 0 := by
    intro x hx
    dsimp [a]
    have hcalc : 2 - 2 * |x - C| / W ≤ 0 := by
      have hle : 2 ≤ 2 * |x - C| / W := by
        rw [le_div_iff₀ hWpos]
        nlinarith [hx]
      linarith
    have hmin : min 1 (2 - 2 * |x - C| / W) ≤ 0 :=
      (min_le_right _ _).trans hcalc
    exact max_eq_left hmin
  have ha_one : ∀ x : ℝ, |x - C| ≤ W / 2 → a x = 1 := by
    intro x hx
    dsimp [a]
    have hcalc : 1 ≤ 2 - 2 * |x - C| / W := by
      have hle : 2 * |x - C| / W ≤ 1 := by
        rw [div_le_iff₀ hWpos]
        nlinarith [hx]
      linarith
    rw [min_eq_left hcalc, max_eq_right (by norm_num : (0 : ℝ) ≤ 1)]
  have ha_lip : ∀ x y : ℝ, |a x - a y| ≤ (2 / W) * |x - y| := by
    intro x y
    dsimp [a]
    exact clamp_abs_sub_v8n3c C W x y hWpos
  have he_norm : ∀ x : ℝ, ‖e x‖ = 1 := by
    intro x
    dsimp [e]
    exact Complex.norm_exp_I_mul_ofReal _
  have he_lip : ∀ x y : ℝ,
      ‖e x - e y‖ ≤ (Real.pi / nr) * |x - y| := by
    intro x y
    dsimp [e]
    exact exp_phase_sub_le_v8n3c nr x y hnrpos
  have hF_lip : ∀ x y : ℝ, ‖F x - F y‖ ≤ (5 / nr) * |x - y| := by
    intro x y
    have hdecomp : F x - F y =
        (((a x - a y : ℝ) : ℂ) * e x) + ((a y : ℂ) * (e x - e y)) := by
      dsimp [F]
      push_cast
      ring
    rw [hdecomp]
    have h1 : ‖((a x - a y : ℝ) : ℂ) * e x‖ ≤ (2 / W) * |x - y| := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, he_norm x, mul_one]
      exact ha_lip x y
    have h2 : ‖(a y : ℂ) * (e x - e y)‖ ≤ (Real.pi / nr) * |x - y| := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      have hayabs : |a y| = a y := abs_of_nonneg (ha_bounds y).1
      rw [hayabs]
      calc a y * ‖e x - e y‖ ≤ 1 * ‖e x - e y‖ :=
            mul_le_mul_of_nonneg_right (ha_bounds y).2 (norm_nonneg _)
        _ = ‖e x - e y‖ := one_mul _
        _ ≤ (Real.pi / nr) * |x - y| := he_lip x y
    calc ‖(((a x - a y : ℝ) : ℂ) * e x) + ((a y : ℂ) * (e x - e y))‖
        ≤ ‖((a x - a y : ℝ) : ℂ) * e x‖ + ‖(a y : ℂ) * (e x - e y)‖ := norm_add_le _ _
      _ ≤ (2 / W) * |x - y| + (Real.pi / nr) * |x - y| := add_le_add h1 h2
      _ = (2 / W + Real.pi / nr) * |x - y| := by ring
      _ ≤ (5 / nr) * |x - y| := by
          apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
          have hWval : W = nr ^ 2 := rfl
          have h2W : 2 / W ≤ 1 / nr := by
            rw [hWval, div_le_div_iff₀ (pow_pos hnrpos 2) hnrpos]
            have hnr2 : (2 : ℝ) ≤ nr := by linarith
            have hmul : 0 ≤ nr * (nr - 2) :=
              mul_nonneg (le_of_lt hnrpos) (by linarith)
            nlinarith
          have hpi : Real.pi / nr ≤ 4 / nr :=
            div_le_div_of_nonneg_right (le_of_lt Real.pi_lt_four) (le_of_lt hnrpos)
          have hone : (1 : ℝ) / nr + 4 / nr = 5 / nr := by ring
          linarith [h2W, hpi, hone]
  have hF_zero : ∀ x : ℝ, W ≤ |x - C| → F x = 0 := by
    intro x hx
    dsimp [F]
    rw [ha_zero x hx]
    simp
  have hb : ∀ m : ℕ, 0 < m → b m = F (m : ℝ) - F ((m : ℝ) - 1) := by
    intro m hm
    dsimp [b]
    rw [if_neg (Nat.pos_iff_ne_zero.mp hm)]
  have hCWnat : C + W = (((6 * n ^ 3 + n ^ 2 : ℕ)) : ℝ) := by
    dsimp [C, W, nr]
    push_cast
    ring
  have hb_zero_le : ∀ m : ℕ, (m : ℝ) ≤ C - W → b m = 0 := by
    intro m hm
    dsimp [b]
    by_cases h0 : m = 0
    · rw [if_pos h0]
    · rw [if_neg h0]
      have hmpos : 1 ≤ m := Nat.pos_of_ne_zero h0
      have hmC : (m : ℝ) ≤ C := by linarith [hm, hWpos]
      have hCge : W ≤ |(m : ℝ) - C| := by
        rw [abs_sub_comm, abs_of_nonneg (by linarith : 0 ≤ C - (m : ℝ))]
        linarith
      have hsm : W ≤ |((m : ℝ) - 1) - C| := by
        have hm1 : (m : ℝ) - 1 ≤ C := by linarith
        rw [abs_sub_comm, abs_of_nonneg (by linarith : 0 ≤ C - ((m : ℝ) - 1))]
        linarith
      rw [hF_zero (m : ℝ) hCge, hF_zero ((m : ℝ) - 1) hsm, sub_zero]
  have hb_zero_gt : ∀ m : ℕ, C + W < (m : ℝ) → b m = 0 := by
    intro m hm
    have hm_gt_nat : 6 * n ^ 3 + n ^ 2 < m := by
      rw [hCWnat] at hm
      exact_mod_cast hm
    have hmpos : 0 < m := by omega
    have hreal : C + W + 1 ≤ (m : ℝ) := by
      rw [hCWnat]
      push_cast
      have hNat : 6 * n ^ 3 + n ^ 2 + 1 ≤ m := by omega
      have h : (((6 * n ^ 3 + n ^ 2 + 1 : ℕ)) : ℝ) ≤ (m : ℝ) :=
        Nat.cast_le.mpr hNat
      push_cast at h
      linarith
    have hmC : C < (m : ℝ) := by linarith [hWpos]
    have hm1C : C ≤ ((m : ℝ) - 1) := by linarith
    dsimp [b]
    rw [if_neg (Nat.pos_iff_ne_zero.mp hmpos)]
    have hm_a : W ≤ |(m : ℝ) - C| := by
      rw [abs_of_pos (by linarith : (0 : ℝ) < (m : ℝ) - C)]
      linarith
    have hm1_a : W ≤ |((m : ℝ) - 1) - C| := by
      rw [abs_of_nonneg (by linarith : 0 ≤ ((m : ℝ) - 1) - C)]
      linarith
    rw [hF_zero (m : ℝ) hm_a, hF_zero ((m : ℝ) - 1) hm1_a, sub_zero]
  have hF_period_norm : ∀ y p : ℝ, (∃ k : ℕ, p = 2 * (k : ℝ) * nr) →
      ‖F (y + p) - F y‖ ≤ (2 / W) * |p| := by
    intro y p hp
    obtain ⟨k, rfl⟩ := hp
    have heq : e (y + 2 * (k : ℝ) * nr) = e y := by
      dsimp [e]
      exact exp_shift_even_v8n3c nr y hnrpos.ne' k
    have hfactor : F (y + 2 * (k : ℝ) * nr) - F y =
        (((a (y + 2 * (k : ℝ) * nr) - a y : ℝ) : ℂ) * e y) := by
      dsimp [F]
      rw [heq]
      push_cast
      ring
    rw [hfactor, norm_mul, Complex.norm_real, Real.norm_eq_abs, he_norm y, mul_one]
    have h := ha_lip (y + 2 * (k : ℝ) * nr) y
    have hdist : |(y + 2 * (k : ℝ) * nr) - y| = |2 * (k : ℝ) * nr| := by ring_nf
    rwa [hdist] at h
  have hF_shift_neg_norm : ∀ y : ℝ, a y = 1 → a (y + 5 * nr) = 1 →
      ‖F (y + 5 * nr) - F y‖ = 2 := by
    intro y hay hy'
    have heq : e (y + 5 * nr) = - e y := by
      dsimp [e]
      exact exp_shift_odd_v8n3c nr y hnrpos.ne'
    have hdiff : F (y + 5 * nr) - F y = -2 * e y := by
      dsimp [F]
      rw [heq, hay, hy']
      push_cast
      ring
    rw [hdiff, norm_mul, he_norm y, mul_one]
    norm_num
  have hT2 : T / 2 = 5 * nr := by dsimp [T]; ring
  obtain ⟨hnum_Y1, hnum_TY, hJ_left_gt_Y, hbig_a_le_j1, hJ_le_big_d,
      hJ_right_supp, h5leW4, hle_a, hle_c, hC2W_gt_Y, hnumU⟩ :=
    num_bounds_v8n3c (nr := nr) (Y := Y) (T := T) (C := C) (W := W)
      hnr100 (by dsimp [Y]) (by dsimp [T]) (by dsimp [C]) (by dsimp [W])
  have hJ_le : C - W / 4 ≤ C + W / 4 := by linarith [hWpos]
  have hfixed_ge : nr ^ 2 / 2 ≤
      (∑ χ ∈ ((Finset.univ : Finset (DirichletCharacter ℂ 1)) \
          (∅ : Finset (DirichletCharacter ℂ 1))),
        ∫ y in (Y - T / 2)..(3 * Y - T / 4),
          ‖∑ m ∈ (support561 Y).filter
              (fun m : ℕ => y ≤ (m : ℝ) ∧ (m : ℝ) ≤ y + T / 2),
            centered561 Y b 0 χ m‖ ^ 2) := by
    rw [sum_chars_q1_v8n3c]
    simp_rw [centered_q1_v0_v8n3c Y b]
    let ff : ℝ → ℝ := fun y =>
      ‖∑ m ∈ (support561 Y).filter
          (fun m : ℕ => y ≤ (m : ℝ) ∧ (m : ℝ) ≤ y + T / 2), b m‖ ^ 2
    change nr ^ 2 / 2 ≤ ∫ y in (Y - T / 2)..(3 * Y - T / 4), ff y
    have hff_int : ∀ a c, IntervalIntegrable ff volume a c := by
      intro a c
      dsimp [ff]
      exact intervalIntegrable_window_pred_v8n3c Y b (fun _ : ℝ => T / 2)
        continuous_const a c
    have hff_nn : ∀ y : ℝ, 0 ≤ ff y := by
      intro y
      dsimp [ff]
      positivity
    have hsub : (∫ y in (C - W / 4)..(C + W / 4), ff y) ≤
        ∫ y in (Y - T / 2)..(3 * Y - T / 4), ff y :=
      integral_le_of_subinterval_v8n3c hff_int hff_nn hbig_a_le_j1 hJ_le hJ_le_big_d
    have hpoint : ∀ y ∈ Set.Ioo (C - W / 4) (C + W / 4), (1 : ℝ) ≤ ff y := by
      intro y hy
      have hy_abs : |y - C| < W / 4 := by
        rw [abs_lt]
        constructor <;> linarith [hy.1, hy.2]
      have hay : a y = 1 := ha_one y (by linarith [hy_abs, hWpos])
      have hyY : Y < y := lt_trans hJ_left_gt_Y hy.1
      have hy0 : 0 < y := lt_trans hYpos hyY
      have hyUle : y + T / 2 ≤ 2 * Y := by
        have h1 : y + T / 2 < C + W / 4 + T / 2 := by linarith [hy.2]
        exact le_of_lt (lt_of_lt_of_le h1 hJ_right_supp)
      have huv : y ≤ y + T / 2 := by linarith [hTpos]
      have hnear := window_sum_near_v8n3c (Y := Y) (u := y) (v := y + T / 2)
        (F := F) (b := b) (L := 5 / nr) (by exact div_nonneg (by norm_num) (le_of_lt hnrpos)) hb hF_lip
        (le_of_lt hYpos) hy0 huv hyY hyUle
      have hshift : ‖F (y + T / 2) - F y‖ = 2 := by
        have harg : y + T / 2 = y + 5 * nr := by rw [hT2]
        rw [harg]
        refine hF_shift_neg_norm y hay ?_
        refine ha_one (y + 5 * nr) ?_
        have ht : |(y + 5 * nr) - C| ≤ |y - C| + 5 * nr := by
          calc |(y + 5 * nr) - C| = |(y - C) + 5 * nr| := by ring_nf
            _ ≤ |y - C| + |5 * nr| := abs_add_le _ _
            _ = |y - C| + 5 * nr := by
                rw [abs_of_nonneg (by positivity : (0 : ℝ) ≤ 5 * nr)]
        linarith [hy_abs, ht, h5leW4, hWpos]
      have hclose : ‖(F (y + T / 2) - F y) -
          (∑ m ∈ (support561 Y).filter
            (fun m : ℕ => y ≤ (m : ℝ) ∧ (m : ℝ) ≤ y + T / 2), b m)‖ ≤ 1 := by
        rw [norm_sub_rev]
        refine hnear.trans ?_
        have : (2 : ℝ) * (5 / nr) ≤ 1 := by
          have hr5 : (5 : ℝ) ≤ nr := by linarith
          field_simp [hnrpos.ne']
          all_goals linarith
        exact this
      have hnorm_ge : (1 : ℝ) ≤ ‖∑ m ∈ (support561 Y).filter
          (fun m : ℕ => y ≤ (m : ℝ) ∧ (m : ℝ) ≤ y + T / 2), b m‖ := by
        have h := ((le_abs_self (‖F (y + T / 2) - F y‖ -
          ‖∑ m ∈ (support561 Y).filter
            (fun m : ℕ => y ≤ (m : ℝ) ∧ (m : ℝ) ≤ y + T / 2), b m‖)).trans
          (abs_norm_sub_norm_le (F (y + T / 2) - F y)
            (∑ m ∈ (support561 Y).filter
              (fun m : ℕ => y ≤ (m : ℝ) ∧ (m : ℝ) ≤ y + T / 2), b m))).trans hclose
        rw [hshift] at h
        linarith
      dsimp [ff]
      have hsq := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1) hnorm_ge 2
      simpa using hsq
    have hmono : (∫ y in (C - W / 4)..(C + W / 4), (1 : ℝ)) ≤
        ∫ y in (C - W / 4)..(C + W / 4), ff y :=
      intervalIntegral.integral_mono_on_of_le_Ioo hJ_le intervalIntegrable_const
        (hff_int _ _) hpoint
    have hconst1 : (∫ y in (C - W / 4)..(C + W / 4), (1 : ℝ)) = W / 2 := by
      rw [intervalIntegral.integral_const]
      simp only [smul_eq_mul, mul_one]
      ring
    calc nr ^ 2 / 2 = W / 2 := by dsimp [W]
      _ = ∫ y in (C - W / 4)..(C + W / 4), (1 : ℝ) := hconst1.symm
      _ ≤ ∫ y in (C - W / 4)..(C + W / 4), ff y := hmono
      _ ≤ ∫ y in (Y - T / 2)..(3 * Y - T / 4), ff y := hsub
  have hmult_bound : ∀ z : ℝ, 0 ≤ z → z ≤ 4 / (3 * nr ^ 2) →
      (∃ k : ℕ, z * C = 2 * (k : ℝ) * nr) →
      multiplicativeWindowMoment561 Y z b 0 1 ∅ ≤ 4800 := by
    intro z hz0 hzmax hphase
    dsimp only [multiplicativeWindowMoment561]
    have hmain : (∫ y in (Y / 2)..(3 * Y),
        ‖∑ m ∈ (support561 Y).filter
            (fun m : ℕ => y ≤ (m : ℝ) ∧ (m : ℝ) ≤ y + y * z),
          centered561 Y b 0 (1 : DirichletCharacter ℂ 1) m‖ ^ 2) ≤ 4800 := by
      simp_rw [centered_q1_v0_v8n3c Y b]
      let ff : ℝ → ℝ := fun y =>
        ‖∑ m ∈ (support561 Y).filter
            (fun m : ℕ => y ≤ (m : ℝ) ∧ (m : ℝ) ≤ y + y * z), b m‖ ^ 2
      change (∫ y in (Y / 2)..(3 * Y), ff y) ≤ 4800
      have hff_int : ∀ a c, IntervalIntegrable ff volume a c := by
        intro a c
        dsimp [ff]
        exact intervalIntegrable_window_pred_v8n3c Y b (fun y : ℝ => y * z)
          (continuous_id.mul continuous_const) a c
      have hle_b : C - 2 * W ≤ C + W := by linarith [hWpos]
      have hz1 : ∀ y ∈ Set.uIoc (Y / 2) (C - 2 * W), ff y = 0 := by
        intro y hy
        rw [Set.uIoc_of_le hle_a] at hy
        have hy_le : y ≤ C - 2 * W := hy.2
        have hyC : y ≤ C := by linarith [hy_le, hWpos]
        have hyz : y * z ≤ 8 * nr := by
          calc y * z ≤ C * z := mul_le_mul_of_nonneg_right hyC hz0
            _ ≤ C * (4 / (3 * nr ^ 2)) :=
                mul_le_mul_of_nonneg_left hzmax (le_of_lt hCpos)
            _ = 8 * nr := by dsimp [C]; field_simp [hnrpos.ne']; all_goals ring
        have hU : y + y * z ≤ C - W := by
          have h8 : 8 * nr ≤ W := by
            dsimp [W]
            linarith [hnr_sq_ge]
          linarith [hy_le, hyz, h8]
        have hsum0 : (∑ m ∈ (support561 Y).filter
            (fun m : ℕ => y ≤ (m : ℝ) ∧ (m : ℝ) ≤ y + y * z), b m) = 0 := by
          apply Finset.sum_eq_zero
          intro m hm
          obtain ⟨_, _, hmy2⟩ := Finset.mem_filter.mp hm
          exact hb_zero_le m (by linarith [hmy2, hU])
        dsimp [ff]
        rw [hsum0]
        simp
      have hz3 : ∀ y ∈ Set.uIoc (C + W) (3 * Y), ff y = 0 := by
        intro y hy
        rw [Set.uIoc_of_le hle_c] at hy
        have hy_gt : C + W < y := hy.1
        have hsum0 : (∑ m ∈ (support561 Y).filter
            (fun m : ℕ => y ≤ (m : ℝ) ∧ (m : ℝ) ≤ y + y * z), b m) = 0 := by
          apply Finset.sum_eq_zero
          intro m hm
          obtain ⟨_, hmy1, _⟩ := Finset.mem_filter.mp hm
          exact hb_zero_gt m (by linarith [hy_gt, hmy1])
        dsimp [ff]
        rw [hsum0]
        simp
      have hpoint_mid : ∀ y ∈ Set.Ioo (C - 2 * W) (C + W), ff y ≤ (40 / nr) ^ 2 := by
        intro y hy
        have hyY : Y < y := lt_trans hC2W_gt_Y hy.1
        have hy0 : 0 < y := lt_trans hYpos hyY
        have hz_le : y * z ≤ (C + W) * (4 / (3 * nr ^ 2)) := by
          calc y * z ≤ (C + W) * z :=
                mul_le_mul_of_nonneg_right (le_of_lt hy.2) hz0
            _ ≤ (C + W) * (4 / (3 * nr ^ 2)) :=
                mul_le_mul_of_nonneg_left hzmax (by positivity)
        have hfrac : (C + W) * (4 / (3 * nr ^ 2)) = 8 * nr + 4 / 3 := by
          dsimp [C, W]
          field_simp [hnrpos.ne']
          all_goals ring
        have hUle : y + y * z ≤ 2 * Y := by
          linarith [hy.2, hz_le, hfrac, hnumU]
        have hyznn : 0 ≤ y * z := mul_nonneg (le_of_lt hy0) hz0
        have huv : y ≤ y + y * z := by linarith
        have hnear := window_sum_near_v8n3c (Y := Y) (u := y) (v := y + y * z)
          (F := F) (b := b) (L := 5 / nr) (by exact div_nonneg (by norm_num) (le_of_lt hnrpos)) hb hF_lip
          (le_of_lt hYpos) hy0 huv hyY hUle
        let p : ℝ := z * C
        obtain ⟨k, hk⟩ := hphase
        have hp_eq : p = 2 * (k : ℝ) * nr := hk
        have hnear_p : ‖F (y + y * z) - F (y + p)‖ ≤ 40 / (3 * nr) := by
          have h := hF_lip (y + y * z) (y + p)
          have hdiff : |(y + y * z) - (y + p)| ≤ (4 / (3 * nr ^ 2)) * (2 * W) := by
            have heq : (y + y * z) - (y + p) = z * (y - C) := by
              dsimp [p]; ring
            rw [heq, abs_mul, abs_of_nonneg hz0]
            have hyC : |y - C| ≤ 2 * W := by
              rw [abs_le]
              constructor <;> linarith [hy.1, hy.2]
            calc z * |y - C| ≤ z * (2 * W) :=
                  mul_le_mul_of_nonneg_left hyC hz0
              _ ≤ (4 / (3 * nr ^ 2)) * (2 * W) :=
                  mul_le_mul_of_nonneg_right hzmax (by positivity)
          refine h.trans ?_
          have hnn : 0 ≤ (5 : ℝ) / nr := by positivity
          calc (5 / nr) * |(y + y * z) - (y + p)|
              ≤ (5 / nr) * ((4 / (3 * nr ^ 2)) * (2 * W)) :=
                  mul_le_mul_of_nonneg_left hdiff hnn
            _ = 40 / (3 * nr) := by dsimp [W]; field_simp [hnrpos.ne']; all_goals ring
        have hp_nn : 0 ≤ p := mul_nonneg hz0 (le_of_lt hCpos)
        have hper := hF_period_norm y p ⟨k, hp_eq⟩
        have hper2 : ‖F (y + p) - F y‖ ≤ 16 / nr := by
          have hp_le : p ≤ 8 * nr := by
            calc p = z * C := rfl
              _ ≤ (4 / (3 * nr ^ 2)) * C :=
                  mul_le_mul_of_nonneg_right hzmax (le_of_lt hCpos)
              _ = 8 * nr := by dsimp [C]; field_simp [hnrpos.ne']; all_goals ring
          rw [abs_of_nonneg hp_nn] at hper
          refine hper.trans ?_
          calc (2 / W) * p ≤ (2 / W) * (8 * nr) :=
                mul_le_mul_of_nonneg_left hp_le (by positivity)
            _ = 16 / nr := by dsimp [W]; field_simp [hnrpos.ne']; all_goals ring
        have hFU : ‖F (y + y * z) - F y‖ ≤ 40 / (3 * nr) + 16 / nr := by
          have hd : F (y + y * z) - F y =
              (F (y + y * z) - F (y + p)) + (F (y + p) - F y) := by ring
          rw [hd]
          exact (norm_add_le _ _).trans (add_le_add hnear_p hper2)
        have hBle : ‖∑ m ∈ (support561 Y).filter
            (fun m : ℕ => y ≤ (m : ℝ) ∧ (m : ℝ) ≤ y + y * z), b m‖ ≤
            10 / nr + (40 / (3 * nr) + 16 / nr) := by
          let Bsum : ℂ := ∑ m ∈ (support561 Y).filter
            (fun m : ℕ => y ≤ (m : ℝ) ∧ (m : ℝ) ≤ y + y * z), b m
          change ‖Bsum‖ ≤ _
          have hrew : Bsum = (Bsum - (F (y + y * z) - F y)) +
              (F (y + y * z) - F y) := by ring
          rw [hrew]
          refine (norm_add_le _ _).trans (add_le_add ?_ hFU)
          calc ‖Bsum - (F (y + y * z) - F y)‖ ≤ 2 * (5 / nr) := hnear
            _ = 10 / nr := by ring
        have hBle40 : ‖∑ m ∈ (support561 Y).filter
            (fun m : ℕ => y ≤ (m : ℝ) ∧ (m : ℝ) ≤ y + y * z), b m‖ ≤ 40 / nr := by
          refine hBle.trans ?_
          have hfrac : 10 / nr + (40 / (3 * nr) + 16 / nr) ≤ 40 / nr := by
            field_simp [hnrpos.ne']
            all_goals linarith [hnrpos]
          exact hfrac
        dsimp [ff]
        exact pow_le_pow_left₀ (norm_nonneg _) hBle40 2
      have hzero1 : (∫ y in (Y / 2)..(C - 2 * W), ff y) = 0 := by
        apply intervalIntegral.integral_zero_ae
        filter_upwards with y hy
        exact hz1 y hy
      have hzero3 : (∫ y in (C + W)..(3 * Y), ff y) = 0 := by
        apply intervalIntegral.integral_zero_ae
        filter_upwards with y hy
        exact hz3 y hy
      have hmid_le : (∫ y in (C - 2 * W)..(C + W), ff y) ≤ 4800 := by
        have hmono : (∫ y in (C - 2 * W)..(C + W), ff y) ≤
            ∫ y in (C - 2 * W)..(C + W), ((40 / nr) ^ 2 : ℝ) :=
          intervalIntegral.integral_mono_on_of_le_Ioo hle_b
            (hff_int _ _) intervalIntegrable_const hpoint_mid
        have hconst : (∫ y in (C - 2 * W)..(C + W), ((40 / nr) ^ 2 : ℝ)) = 4800 := by
          rw [intervalIntegral.integral_const]
          simp only [smul_eq_mul]
          have hlen : (C + W) - (C - 2 * W) = 3 * W := by ring
          rw [hlen]
          dsimp [W]
          field_simp [hnrpos.ne']
          all_goals ring_nf
        rwa [hconst] at hmono
      have h12 : (∫ y in (Y / 2)..(3 * Y), ff y) =
          (∫ y in (Y / 2)..(C + W), ff y) + (∫ y in (C + W)..(3 * Y), ff y) :=
        (intervalIntegral.integral_add_adjacent_intervals (hff_int _ _) (hff_int _ _)).symm
      have h23 : (∫ y in (Y / 2)..(C + W), ff y) =
          (∫ y in (Y / 2)..(C - 2 * W), ff y) +
            (∫ y in (C - 2 * W)..(C + W), ff y) :=
        (intervalIntegral.integral_add_adjacent_intervals (hff_int _ _) (hff_int _ _)).symm
      rw [h12, h23, hzero1, hzero3]
      simpa using hmid_le
    refine (le_of_eq ?_).trans hmain
    exact Finset.sum_eq_single (1 : DirichletCharacter ℂ 1)
      (fun χ _ hne => absurd (Subsingleton.elim χ 1) hne)
      (fun hnot => absurd (by
        simp [show (1 : DirichletCharacter ℂ 1) = default from Subsingleton.elim _ _]) hnot)
  have hsum3 : ∀ j ∈ Finset.range 3,
      multiplicativeWindowMoment561 Y (T / (6 * Y) * 2 ^ j) b 0 1 ∅ ≤ 4800 := by
    intro j hj
    have hj3 : j < 3 := Finset.mem_range.mp hj
    have h2j1 : (1 : ℝ) ≤ (2 : ℝ) ^ j := one_le_pow₀ (a := (2 : ℝ)) (by norm_num)
    have h2j4 : (2 : ℝ) ^ j ≤ 4 := by
      have h2 : (2 : ℝ) ^ (2 : ℕ) = 4 := by norm_num
      calc (2 : ℝ) ^ j ≤ (2 : ℝ) ^ (2 : ℕ) :=
            pow_le_pow_right₀ (a := (2 : ℝ)) (by norm_num) (by omega : j ≤ 2)
        _ = 4 := h2
    have hT6Y : T / (6 * Y) = 1 / (3 * nr ^ 2) := by
      dsimp [T, Y]
      field_simp [hnrpos.ne']
      all_goals ring
    have hz0 : 0 ≤ T / (6 * Y) * 2 ^ j := by
      rw [hT6Y]
      positivity
    have hzmax : T / (6 * Y) * 2 ^ j ≤ 4 / (3 * nr ^ 2) := by
      rw [hT6Y]
      have hcoef : 0 ≤ 1 / (3 * nr ^ 2) := by positivity
      calc 1 / (3 * nr ^ 2) * (2 : ℝ) ^ j
          ≤ 1 / (3 * nr ^ 2) * 4 := mul_le_mul_of_nonneg_left h2j4 hcoef
        _ = 4 / (3 * nr ^ 2) := by ring
    have hphase : ∃ k : ℕ, (T / (6 * Y) * 2 ^ j) * C = 2 * (k : ℝ) * nr := by
      refine ⟨2 ^ j, ?_⟩
      rw [hT6Y]
      have hpowcast : ((2 ^ j : ℕ) : ℝ) = (2 : ℝ) ^ j := by push_cast; ring
      dsimp [C]
      rw [hpowcast]
      field_simp [hnrpos.ne']
      all_goals ring
    exact hmult_bound (T / (6 * Y) * 2 ^ j) hz0 hzmax hphase
  have hsum_le : (∑ j ∈ Finset.range 3,
      multiplicativeWindowMoment561 Y (T / (6 * Y) * 2 ^ j) b 0 1 ∅) ≤ 14400 := by
    calc (∑ j ∈ Finset.range 3,
          multiplicativeWindowMoment561 Y (T / (6 * Y) * 2 ^ j) b 0 1 ∅)
        ≤ ∑ j ∈ Finset.range 3, (4800 : ℝ) := Finset.sum_le_sum hsum3
      _ = 14400 := by norm_num
  have hle := hK Y T hnum_Y1 hTpos hnum_TY b 0 1 ∅
  have hKmul : K * (∑ j ∈ Finset.range 3,
      multiplicativeWindowMoment561 Y (T / (6 * Y) * 2 ^ j) b 0 1 ∅) ≤
      K * 14400 := mul_le_mul_of_nonneg_left hsum_le (le_of_lt hKpos)
  have hchain : nr ^ 2 / 2 ≤ K * 14400 :=
    le_trans hfixed_ge (le_trans hle hKmul)
  linarith [hchain, hnrK]

end LeanLab.BHP1997.Decomp561d
