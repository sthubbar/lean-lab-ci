import LeanLab.HelfgottArcs.SPLIT_a2_grid_certificate

namespace LeanLab.HelfgottArcs.Decomp119bLeavesA2
open MeasureTheory Set Real
open scoped FourierTransform
open scoped Interval

private lemma e_int_eq_one_x7m2q (n : ℤ) : e (n : ℝ) = 1 := by
  unfold e
  have h : 2 * (Real.pi : ℂ) * Complex.I * (n : ℝ) = (n : ℂ) * (2 * Real.pi * Complex.I) := by
    push_cast; ring
  rw [h]
  simp [Complex.exp_int_mul_two_pi_mul_I]

private lemma cnorm_real_x7m2q (δ : ℝ) :
    ‖(-2 * (Real.pi : ℂ) * Complex.I * (δ : ℂ))‖ = 2 * Real.pi * |δ| := by
  have h : (-2 * (Real.pi : ℂ) * Complex.I * (δ : ℂ)) =
      ((-(2 * Real.pi * δ) : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [h, norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_I, mul_one]
  rw [abs_neg, abs_mul, abs_mul, abs_of_pos pi_pos, abs_of_pos (by norm_num : (0:ℝ) < 2)]

private lemma integral_left_bound_x7m2q :
    ‖∫ x in (1 / 4 : ℝ)..(1 / 2 : ℝ),
      e (-(x * 800)) * (((-4 / x ^ 2 : ℝ)) : ℂ)‖ ≤ 0.1 := by
  have hcont1 : ContinuousOn (fun x : ℝ => -4 / x ^ 2) (uIcc (1 / 4 : ℝ) (1 / 2)) := by
    refine continuousOn_const.div (continuousOn_id.pow 2) ?_
    intro x hx
    rw [uIcc_of_le (by norm_num)] at hx
    exact pow_ne_zero 2 (by linarith [hx.1] : x ≠ 0)
  have hcont2 : ContinuousOn (fun x : ℝ => 8 / x ^ 3) (uIcc (1 / 4 : ℝ) (1 / 2)) := by
    refine continuousOn_const.div (continuousOn_id.pow 3) ?_
    intro x hx
    rw [uIcc_of_le (by norm_num)] at hx
    exact pow_ne_zero 3 (by linarith [hx.1] : x ≠ 0)
  have hder : ∀ x ∈ Ioo (min (1 / 4 : ℝ) (1 / 2)) (max (1 / 4 : ℝ) (1 / 2)),
      HasDerivAt (fun x : ℝ => -4 / x ^ 2) (8 / x ^ 3) x := by
    intro x hx
    norm_num at hx
    have hx0 : x ≠ 0 := by linarith [hx.1]
    have hpow : HasDerivAt (fun y : ℝ => y ^ 2) (2 * x) x := by
      simpa using hasDerivAt_pow 2 x
    have h := (hasDerivAt_const x (-4 : ℝ)).div hpow (pow_ne_zero 2 hx0)
    convert h using 1
    field_simp
    ring
  have hger := norm_interval_fourier_mul_le (1 / 4) (1 / 2) 800 (by norm_num)
    (fun x : ℝ => -4 / x ^ 2) (fun x : ℝ => 8 / x ^ 3) hcont1 hcont2 hder
  have hint : ∫ x in (1 / 4 : ℝ)..(1 / 2), |8 / x ^ 3| ≤ 128 := by
    have hC : ∀ x ∈ Set.uIoc (1 / 4 : ℝ) (1 / 2), ‖|8 / x ^ 3|‖ ≤ (512 : ℝ) := by
      intro x hx
      rw [Real.norm_eq_abs, abs_abs]
      rw [Set.uIoc_of_le (by norm_num : (1/4:ℝ) ≤ 1/2)] at hx
      have hx0 : (0:ℝ) < x := by linarith [hx.1]
      have hxq : (1/4:ℝ) ≤ x := le_of_lt hx.1
      rw [abs_of_nonneg (by positivity : (0:ℝ) ≤ 8 / x ^ 3)]
      rw [div_le_iff₀ (by positivity : (0:ℝ) < x ^ 3)]
      nlinarith [hxq, hx0, sq_nonneg x]
    have hb := intervalIntegral.norm_integral_le_of_norm_le_const hC
    have hlen : |(1 / 2 : ℝ) - 1 / 4| = 1 / 4 := by norm_num
    rw [hlen] at hb
    have h512 : (512 : ℝ) * (1 / 4) = 128 := by norm_num
    rw [h512] at hb
    exact (abs_le.mp hb).2
  have hrhs : |(-4 : ℝ) / (1 / 2) ^ 2| + |(-4 : ℝ) / (1 / 4) ^ 2| +
      ∫ x in (1 / 4 : ℝ)..(1 / 2), |8 / x ^ 3| ≤ 208 := by
    have h1 : |(-4 : ℝ) / (1 / 2) ^ 2| = 16 := by norm_num
    have h2 : |(-4 : ℝ) / (1 / 4) ^ 2| = 64 := by norm_num
    rw [h1, h2]; linarith
  have hb := hger.trans hrhs
  rw [norm_mul, cnorm_real_x7m2q 800] at hb
  have hc800 : 2 * Real.pi * |(800 : ℝ)| = 1600 * Real.pi := by rw [abs_of_pos (by norm_num : (0:ℝ) < 800)]; ring
  rw [hc800] at hb
  have hpi : 3 < Real.pi := Real.pi_gt_three
  have hA0 : 0 ≤ ‖∫ x in (1 / 4 : ℝ)..(1 / 2 : ℝ),
      e (-(x * 800)) * (((-4 / x ^ 2 : ℝ)) : ℂ)‖ := norm_nonneg _
  have : (4800 : ℝ) * ‖∫ x in (1 / 4 : ℝ)..(1 / 2 : ℝ),
      e (-(x * 800)) * (((-4 / x ^ 2 : ℝ)) : ℂ)‖ ≤ 208 := by nlinarith
  nlinarith

private lemma left_real_sum_le_x7m2q :
    (Finset.sum (Finset.range (200 + 1)) (fun i =>
      let x : ℝ := 1 / 4 + (i : ℝ) / (4 * ((200 : ℕ) : ℝ));
      (if i = 0 ∨ i = 200 then (1 : ℝ) else if i % 2 = 1 then 4 else 2) *
        (-4 / x ^ 2))) ≤ -2400 := by
  have hterm : ∀ i ∈ Finset.range (200 + 1),
      (let x : ℝ := 1 / 4 + (i : ℝ) / (4 * ((200 : ℕ) : ℝ));
        (if i = 0 ∨ i = 200 then (1 : ℝ) else if i % 2 = 1 then 4 else 2) *
          (-4 / x ^ 2)) ≤ -16 := by
    intro i hi
    rw [Finset.mem_range] at hi
    dsimp only
    set x : ℝ := 1 / 4 + (i : ℝ) / (4 * ((200 : ℕ) : ℝ)) with hx
    have hi201 : (i : ℝ) ≤ 200 := by exact_mod_cast Nat.le_of_lt_succ hi
    have hx0 : (0:ℝ) < x := by
      rw [hx]; push_cast; positivity
    have hxle : x ≤ 1 / 2 := by
      rw [hx]; push_cast
      have hden : (0:ℝ) < 4 * (200 : ℝ) := by norm_num
      have : (i : ℝ) / (4 * (200 : ℝ)) ≤ 1 / 4 := by
        rw [div_le_iff₀ hden]; nlinarith
      linarith
    have hw1 : (1:ℝ) ≤ (if i = 0 ∨ i = 200 then (1 : ℝ) else if i % 2 = 1 then 4 else 2) := by
      split_ifs <;> norm_num
    have hneg : -4 / x ^ 2 ≤ -16 := by
      have hx2pos : (0:ℝ) < x ^ 2 := by positivity
      have hge : (16:ℝ) ≤ 4 / x ^ 2 := by
        rw [le_div_iff₀ hx2pos]
        nlinarith [hx0, hxle, sq_nonneg x]
      have : -4 / x ^ 2 = -(4 / x ^ 2) := by ring
      rw [this]
      exact neg_le_neg hge
    calc (if i = 0 ∨ i = 200 then (1 : ℝ) else if i % 2 = 1 then 4 else 2) * (-4 / x ^ 2)
        ≤ (if i = 0 ∨ i = 200 then (1 : ℝ) else if i % 2 = 1 then 4 else 2) * (-16) := by
          have hw0 : (0:ℝ) ≤ (if i = 0 ∨ i = 200 then (1 : ℝ) else if i % 2 = 1 then 4 else 2) := by
            split_ifs <;> norm_num
          exact mul_le_mul_of_nonneg_left hneg hw0
      _ ≤ 1 * (-16) := by
          nlinarith [hw1]
      _ = -16 := by norm_num
  have h := Finset.sum_le_sum hterm
  have hcard : ((Finset.range (200 + 1)).card : ℝ) = 201 := by simp
  rw [Finset.sum_const, nsmul_eq_mul, hcard] at h
  nlinarith

private lemma left_complex_sum_ge_x7m2q :
    (1 : ℝ) ≤ ‖(((1 : ℝ) / (12 * ((200 : ℕ) : ℝ))) : ℂ) *
        (Finset.sum (Finset.range (200 + 1)) (fun i =>
          let x : ℝ := 1 / 4 + (i : ℝ) / (4 * ((200 : ℕ) : ℝ));
          (if i = 0 ∨ i = 200 then (1 : ℂ) else if i % 2 = 1 then 4 else 2) *
            e (-(x * 800)) * (((-4 / x ^ 2 : ℝ)) : ℂ)))‖ := by
  have hterm : ∀ i ∈ Finset.range (200 + 1),
      (let x : ℝ := 1 / 4 + (i : ℝ) / (4 * ((200 : ℕ) : ℝ));
        (if i = 0 ∨ i = 200 then (1 : ℂ) else if i % 2 = 1 then 4 else 2) *
          e (-(x * 800)) * (((-4 / x ^ 2 : ℝ)) : ℂ))
      = (((let x : ℝ := 1 / 4 + (i : ℝ) / (4 * ((200 : ℕ) : ℝ));
          (if i = 0 ∨ i = 200 then (1 : ℝ) else if i % 2 = 1 then 4 else 2) *
            (-4 / x ^ 2)) : ℝ) : ℂ) := by
    intro i hi
    rw [Finset.mem_range] at hi
    dsimp only
    set x : ℝ := 1 / 4 + (i : ℝ) / (4 * ((200 : ℕ) : ℝ)) with hx
    have hi201 : (i : ℝ) ≤ 200 := by exact_mod_cast Nat.le_of_lt_succ hi
    have he1 : e (-(x * 800)) = 1 := by
      have harg : -(x * 800) = ((-(200 + (i : ℤ)) : ℤ) : ℝ) := by
        rw [hx]; push_cast; ring_nf
      rw [harg, e_int_eq_one_x7m2q]
    rw [he1, mul_one]
    by_cases h0 : i = 0 ∨ i = 200
    · simp [h0]
    · by_cases h1 : i % 2 = 1 <;> simp [h0, h1]
  have hsum : (Finset.sum (Finset.range (200 + 1)) (fun i =>
      let x : ℝ := 1 / 4 + (i : ℝ) / (4 * ((200 : ℕ) : ℝ));
      (if i = 0 ∨ i = 200 then (1 : ℂ) else if i % 2 = 1 then 4 else 2) *
        e (-(x * 800)) * (((-4 / x ^ 2 : ℝ)) : ℂ)))
      = (((Finset.sum (Finset.range (200 + 1)) (fun i =>
          let x : ℝ := 1 / 4 + (i : ℝ) / (4 * ((200 : ℕ) : ℝ));
          (if i = 0 ∨ i = 200 then (1 : ℝ) else if i % 2 = 1 then 4 else 2) *
            (-4 / x ^ 2))) : ℝ) : ℂ) := by
    rw [Complex.ofReal_sum]
    exact Finset.sum_congr rfl hterm
  rw [hsum]
  have hmul : (((1 : ℝ) / (12 * ((200 : ℕ) : ℝ))) : ℂ) *
      (((Finset.sum (Finset.range (200 + 1)) (fun i =>
          let x : ℝ := 1 / 4 + (i : ℝ) / (4 * ((200 : ℕ) : ℝ));
          (if i = 0 ∨ i = 200 then (1 : ℝ) else if i % 2 = 1 then 4 else 2) *
            (-4 / x ^ 2))) : ℝ) : ℂ)
      = ((((1 : ℝ) / (12 * ((200 : ℕ) : ℝ))) *
          (Finset.sum (Finset.range (200 + 1)) (fun i =>
            let x : ℝ := 1 / 4 + (i : ℝ) / (4 * ((200 : ℕ) : ℝ));
            (if i = 0 ∨ i = 200 then (1 : ℝ) else if i % 2 = 1 then 4 else 2) *
              (-4 / x ^ 2))) : ℝ) : ℂ) := by
    push_cast; ring
  rw [hmul, Complex.norm_real, Real.norm_eq_abs]
  have hle := left_real_sum_le_x7m2q
  have hval : (1 : ℝ) ≤ -(((1 : ℝ) / (12 * ((200 : ℕ) : ℝ))) *
      (Finset.sum (Finset.range (200 + 1)) (fun i =>
        let x : ℝ := 1 / 4 + (i : ℝ) / (4 * ((200 : ℕ) : ℝ));
        (if i = 0 ∨ i = 200 then (1 : ℝ) else if i % 2 = 1 then 4 else 2) *
          (-4 / x ^ 2)))) := by
    have hm := mul_le_mul_of_nonneg_left hle (by positivity : (0:ℝ) ≤ (1 : ℝ) / (12 * ((200 : ℕ) : ℝ)))
    have h2400 : (12 * ((200 : ℕ) : ℝ)) = 2400 := by norm_num
    rw [h2400] at hm ⊢
    norm_num at hm ⊢
    linarith
  rw [abs_of_nonpos (by linarith)]
  linarith

theorem not_a2_grid_simpson_left_error : ¬ (type_of% @a2_grid_simpson_left_error) := by
  intro h
  have h1 := h 1 (by norm_num) 800
  set A : ℂ := ∫ x in (1 / 4 : ℝ)..(1 / 2 : ℝ), e (-(x * 800)) * (((-4 / x ^ 2 : ℝ)) : ℂ) with hA
  set S : ℂ := (((1 : ℝ) / (12 * ((200 : ℕ) : ℝ))) : ℂ) *
        (Finset.sum (Finset.range (200 + 1)) (fun i =>
          let x : ℝ := 1 / 4 + (i : ℝ) / (4 * ((200 : ℕ) : ℝ));
          (if i = 0 ∨ i = 200 then (1 : ℂ) else if i % 2 = 1 then 4 else 2) *
            e (-(x * 800)) * (((-4 / x ^ 2 : ℝ)) : ℂ))) with hS
  have hdiff : ‖A - S‖ ≤ 0.00001 := by
    rw [hA, hS]
    simpa only [Nat.mul_one] using h1
  have hAb : ‖A‖ ≤ 0.1 := by rw [hA]; exact integral_left_bound_x7m2q
  have hSb : (1 : ℝ) ≤ ‖S‖ := by rw [hS]; exact left_complex_sum_ge_x7m2q
  have htri : ‖S‖ ≤ ‖A - S‖ + ‖A‖ := by
    calc ‖S‖ = ‖(S - A) + A‖ := by rw [sub_add_cancel]
      _ ≤ ‖S - A‖ + ‖A‖ := norm_add_le _ _
      _ = ‖A - S‖ + ‖A‖ := by rw [norm_sub_rev]
  linarith

end LeanLab.HelfgottArcs.Decomp119bLeavesA2
