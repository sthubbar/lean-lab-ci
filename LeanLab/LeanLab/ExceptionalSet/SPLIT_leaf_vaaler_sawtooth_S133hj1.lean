import LeanLab.ExceptionalSet.Feed1122p3_S133_vaaler_hj1

/-!
Split of `leaf_vaaler_sawtooth_S133hj1` into a coefficient norm bound, a Fourier
identity for the explicit trigonometric polynomial, and its pointwise error
estimate.  The assembly theorem below recovers the sealed statement exactly.
AI wrote the Lean code. Binary Goldbach is open.
-/

namespace LeanLab.ExceptionalSet.Decomp553d

open Real Finset
open LeanLab.ExceptionalSet.U1539 (nu calE majorArcs eC)


private theorem sum_Icc_symm_z4h7 (H : ℕ) (f : ℤ → ℂ) :
    (∑ m ∈ Finset.Icc (-(H : ℤ)) (H : ℤ), f m) =
      f 0 + ∑ j ∈ Finset.Icc (1 : ℕ) H, (f (j : ℤ) + f (-(j : ℤ))) := by
  induction H with
  | zero => simp
  | succ H ih =>
      have hset : Finset.Icc (-(((H + 1 : ℕ) : ℤ))) (((H + 1 : ℕ) : ℤ)) =
          insert (-(((H + 1 : ℕ) : ℤ))) (insert (((H + 1 : ℕ) : ℤ))
            (Finset.Icc (-(H : ℤ)) (H : ℤ))) := by
        ext x
        simp only [Finset.mem_Icc, Finset.mem_insert]
        omega
      have h1 : (-(((H + 1 : ℕ) : ℤ))) ∉ insert (((H + 1 : ℕ) : ℤ))
            (Finset.Icc (-(H : ℤ)) (H : ℤ)) := by
        simp only [Finset.mem_insert, Finset.mem_Icc]
        omega
      have h2 : (((H + 1 : ℕ) : ℤ)) ∉ Finset.Icc (-(H : ℤ)) (H : ℤ) := by
        simp only [Finset.mem_Icc]
        omega
      rw [hset, Finset.sum_insert h1, Finset.sum_insert h2, ih]
      rw [Finset.sum_Icc_succ_top (by omega : (1 : ℕ) ≤ H + 1)]
      push_cast
      ring

private theorem eC_eq_cos_add_sin_z4h7 (x : ℝ) :
    eC x = ((Real.cos (2 * Real.pi * x) : ℝ) : ℂ) +
      ((Real.sin (2 * Real.pi * x) : ℝ) : ℂ) * Complex.I := by
  simp only [eC]
  rw [show (2 * (Real.pi : ℂ) * Complex.I * (x : ℂ)) =
      ((2 * Real.pi * x : ℝ) : ℂ) * Complex.I by push_cast; ring]
  exact Complex.exp_ofReal_mul_I (2 * Real.pi * x)

private theorem re_eC_z4h7 (x : ℝ) : (eC x).re = Real.cos (2 * Real.pi * x) := by
  simp only [eC]
  rw [show (2 * (Real.pi : ℂ) * Complex.I * (x : ℂ)) =
      ((2 * Real.pi * x : ℝ) : ℂ) * Complex.I by push_cast; ring]
  exact Complex.exp_ofReal_mul_I_re _

private theorem starRingEnd_eC_z4h7 (x : ℝ) : (starRingEnd ℂ) (eC x) = eC (-x) := by
  rw [eC_eq_cos_add_sin_z4h7 x, eC_eq_cos_add_sin_z4h7 (-x)]
  have hcos : Real.cos (2 * Real.pi * (-x)) = Real.cos (2 * Real.pi * x) := by
    rw [show 2 * Real.pi * (-x) = -(2 * Real.pi * x) by ring, Real.cos_neg]
  have hsin : Real.sin (2 * Real.pi * (-x)) = -Real.sin (2 * Real.pi * x) := by
    rw [show 2 * Real.pi * (-x) = -(2 * Real.pi * x) by ring, Real.sin_neg]
  rw [hcos, hsin]
  simp only [map_add, map_mul, map_neg, map_one, Complex.conj_ofReal, Complex.conj_I]
  push_cast
  ring

private theorem eC_add_neg_z4h7 (x : ℝ) :
    eC x + eC (-x) = ((2 * Real.cos (2 * Real.pi * x) : ℝ) : ℂ) := by
  rw [eC_eq_cos_add_sin_z4h7 x, eC_eq_cos_add_sin_z4h7 (-x)]
  have hcos : Real.cos (2 * Real.pi * (-x)) = Real.cos (2 * Real.pi * x) := by
    rw [show 2 * Real.pi * (-x) = -(2 * Real.pi * x) by ring, Real.cos_neg]
  have hsin : Real.sin (2 * Real.pi * (-x)) = -Real.sin (2 * Real.pi * x) := by
    rw [show 2 * Real.pi * (-x) = -(2 * Real.pi * x) by ring, Real.sin_neg]
  rw [hcos, hsin]
  push_cast
  ring

private theorem eC_sub_neg_z4h7 (x : ℝ) :
    eC x - eC (-x) = ((2 * Real.sin (2 * Real.pi * x) : ℝ) : ℂ) * Complex.I := by
  rw [eC_eq_cos_add_sin_z4h7 x, eC_eq_cos_add_sin_z4h7 (-x)]
  have hcos : Real.cos (2 * Real.pi * (-x)) = Real.cos (2 * Real.pi * x) := by
    rw [show 2 * Real.pi * (-x) = -(2 * Real.pi * x) by ring, Real.cos_neg]
  have hsin : Real.sin (2 * Real.pi * (-x)) = -Real.sin (2 * Real.pi * x) := by
    rw [show 2 * Real.pi * (-x) = -(2 * Real.pi * x) by ring, Real.sin_neg]
  rw [hcos, hsin]
  push_cast
  ring

private theorem cot_weight_bound_z4h7 (H : ℕ) (hH : 1 ≤ H) (r : ℝ)
    (hr1 : 1 ≤ r) (hrH : r ≤ H) :
    |(1 - r / ((H : ℝ) + 1)) *
      (Real.cos (Real.pi * r / ((H : ℝ) + 1)) /
       Real.sin (Real.pi * r / ((H : ℝ) + 1)))| ≤ ((H : ℝ) + 1) / 2 := by
  set N : ℝ := (H : ℝ) + 1 with hNdef
  have hN2 : (2 : ℝ) ≤ N := by
    dsimp [N]
    have h1 : (1 : ℝ) ≤ H := by exact_mod_cast hH
    linarith
  have hNpos : 0 < N := by linarith
  have hrN : r ≤ N - 1 := by dsimp [N]; linarith
  set x : ℝ := Real.pi * r / N with hxdef
  have hxpos : 0 < x := by dsimp [x]; positivity
  have hxlt : x < Real.pi := by
    rw [hxdef, div_lt_iff₀ hNpos]
    have hrlt : r < N := by linarith
    exact mul_lt_mul_of_pos_left hrlt Real.pi_pos
  have hsinpos : 0 < Real.sin x := Real.sin_pos_of_pos_of_lt_pi hxpos hxlt
  by_cases hle : r ≤ N / 2
  · have hx_le : x ≤ Real.pi / 2 := by
      rw [hxdef, div_le_iff₀ hNpos]
      nlinarith [Real.pi_pos, hle]
    have hjord := Real.mul_le_sin hxpos.le hx_le
    have hsin_ge : 2 * r / N ≤ Real.sin x := by
      have hxeq : (2 / Real.pi) * x = 2 * r / N := by
        rw [hxdef]; field_simp
      rwa [hxeq] at hjord
    have hw_nonneg : 0 ≤ 1 - r / N := by
      rw [sub_nonneg, div_le_one hNpos]; linarith
    have hw_le : 1 - r / N ≤ 1 := by
      have : 0 ≤ r / N := by positivity
      linarith
    have hcos_le : |Real.cos x| ≤ 1 := Real.abs_cos_le_one x
    calc |(1 - r / N) * (Real.cos x / Real.sin x)|
        = (1 - r / N) * (|Real.cos x| / Real.sin x) := by
            rw [abs_mul, abs_div, abs_of_nonneg hw_nonneg, abs_of_pos hsinpos]
      _ ≤ 1 * (1 / Real.sin x) := by
            have h1 : |Real.cos x| / Real.sin x ≤ 1 / Real.sin x :=
              div_le_div_of_nonneg_right hcos_le hsinpos.le
            exact mul_le_mul hw_le h1 (by positivity) zero_le_one
      _ = 1 / Real.sin x := one_mul _
      _ ≤ 1 / (2 * r / N) := by
            exact one_div_le_one_div_of_le (by positivity) hsin_ge
      _ = N / (2 * r) := by field_simp
      _ ≤ N / 2 := by
            rw [div_le_div_iff₀ (by positivity : (0 : ℝ) < 2 * r) (by norm_num : (0 : ℝ) < 2)]
            nlinarith [hNpos, hr1]
  · have hgt : N / 2 < r := lt_of_not_ge hle
    set y : ℝ := N - r with hydef
    have hypos : 0 < y := by dsimp [y]; linarith
    have hyle : y ≤ N / 2 := by dsimp [y]; linarith
    have hx'_pos : 0 < Real.pi * y / N := by positivity
    have hx'_le : Real.pi * y / N ≤ Real.pi / 2 := by
      rw [div_le_iff₀ hNpos]; nlinarith [Real.pi_pos, hyle]
    have hx'_lt : Real.pi * y / N < Real.pi := by linarith [hx'_le, Real.pi_pos]
    have hjord := Real.mul_le_sin hx'_pos.le hx'_le
    have hsin'_ge : 2 * y / N ≤ Real.sin (Real.pi * y / N) := by
      have hxeq : (2 / Real.pi) * (Real.pi * y / N) = 2 * y / N := by
        field_simp
      rwa [hxeq] at hjord
    have hx_eq : x = Real.pi - Real.pi * y / N := by
      rw [hxdef]; dsimp [y]; field_simp; ring
    have hsin_eq : Real.sin x = Real.sin (Real.pi * y / N) := by
      rw [hx_eq, Real.sin_pi_sub]
    have hsin_ge : 2 * y / N ≤ Real.sin x := by rwa [hsin_eq]
    have hw_eq : 1 - r / N = y / N := by dsimp [y]; field_simp
    have hw_nonneg : 0 ≤ 1 - r / N := by rw [hw_eq]; positivity
    have hcos_le : |Real.cos x| ≤ 1 := Real.abs_cos_le_one x
    calc |(1 - r / N) * (Real.cos x / Real.sin x)|
        = (y / N) * (|Real.cos x| / Real.sin x) := by
            rw [hw_eq, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < y / N), abs_div,
              abs_of_pos hsinpos]
      _ ≤ (y / N) * (1 / Real.sin x) := by
            have h1 : |Real.cos x| / Real.sin x ≤ 1 / Real.sin x :=
              div_le_div_of_nonneg_right hcos_le hsinpos.le
            exact mul_le_mul_of_nonneg_left h1 (by positivity)
      _ ≤ (y / N) * (1 / (2 * y / N)) := by
            apply mul_le_mul_of_nonneg_left _ (by positivity)
            exact one_div_le_one_div_of_le (by positivity) hsin_ge
      _ = 1 / 2 := by field_simp
      _ ≤ N / 2 := by linarith [hN2]

private theorem vaaler_bracket_bound_z4h7 (H : ℕ) (hH : 1 ≤ H) (r : ℝ)
    (hr1 : 1 ≤ r) (hrH : r ≤ H) :
    |(1 - r / ((H : ℝ) + 1)) *
        (Real.cos (Real.pi * r / ((H : ℝ) + 1)) /
         Real.sin (Real.pi * r / ((H : ℝ) + 1))) + 1 / Real.pi|
      ≤ ((H : ℝ) + 1) := by
  have hN2 : (2 : ℝ) ≤ (H : ℝ) + 1 := by
    have h1 : (1 : ℝ) ≤ H := by exact_mod_cast hH
    linarith
  have h1 := cot_weight_bound_z4h7 H hH r hr1 hrH
  have h2 : |1 / Real.pi| ≤ ((H : ℝ) + 1) / 2 := by
    rw [abs_of_pos (by positivity : (0 : ℝ) < 1 / Real.pi)]
    have hp3 : (3 : ℝ) < Real.pi := Real.pi_gt_three
    have hle1 : (1 : ℝ) / Real.pi ≤ 1 := by
      rw [div_le_one Real.pi_pos]; linarith
    have hhalf : (1 : ℝ) ≤ ((H : ℝ) + 1) / 2 := by linarith
    linarith
  calc |(1 - r / ((H : ℝ) + 1)) *
        (Real.cos (Real.pi * r / ((H : ℝ) + 1)) /
         Real.sin (Real.pi * r / ((H : ℝ) + 1))) + 1 / Real.pi|
      ≤ |(1 - r / ((H : ℝ) + 1)) *
          (Real.cos (Real.pi * r / ((H : ℝ) + 1)) /
           Real.sin (Real.pi * r / ((H : ℝ) + 1)))| + |1 / Real.pi| := abs_add_le _ _
    _ ≤ ((H : ℝ) + 1) / 2 + ((H : ℝ) + 1) / 2 := add_le_add h1 h2
    _ = ((H : ℝ) + 1) := by ring

private theorem vaaler_coeff_branch_norm_z4h7 (H : ℕ) (hH : 1 ≤ H) (m : ℤ)
    (hm0 : m ≠ 0) (hmH : |(m : ℝ)| ≤ (H : ℝ)) :
    ‖(Complex.I / (2 * ((H : ℂ) + 1))) *
          (((1 - |(m : ℝ)| / ((H : ℝ) + 1)) *
              (Real.cos (Real.pi * (m : ℝ) / ((H : ℝ) + 1)) /
               Real.sin (Real.pi * (m : ℝ) / ((H : ℝ) + 1))) : ℝ) : ℂ)
        + (if (0 : ℤ) < m then (Complex.I : ℂ) else (-Complex.I : ℂ)) /
            (2 * (Real.pi : ℂ) * ((H : ℂ) + 1))‖ ≤ 1 := by
  set N : ℝ := (H : ℝ) + 1 with hNdef
  have hNpos : 0 < N := by dsimp [N]; positivity
  have hNC : ((H : ℂ) + 1) = (N : ℂ) := by rw [hNdef]; push_cast; ring
  have hNc_ne : (N : ℂ) ≠ 0 := by exact_mod_cast hNpos.ne'
  have hpic_ne : (Real.pi : ℂ) ≠ 0 := by
    exact_mod_cast (Real.pi_pos.ne' : Real.pi ≠ 0)
  set r : ℝ := |(m : ℝ)| with hrdef
  have hr1 : 1 ≤ r := by
    rw [hrdef]
    have hmI : (0 : ℤ) < |m| := abs_pos.mpr hm0
    have hmI1 : (1 : ℤ) ≤ |m| := by omega
    have hcast : (↑(|m| : ℤ) : ℝ) = |(m : ℝ)| := by simp
    rw [← hcast]
    exact_mod_cast hmI1
  have hrH : r ≤ (H : ℝ) := by simpa [r] using hmH
  have hbr := vaaler_bracket_bound_z4h7 H hH r hr1 hrH
  set A : ℝ := (1 - r / N) * (Real.cos (Real.pi * r / N) / Real.sin (Real.pi * r / N))
    with hA
  have hbrA : |A + 1 / Real.pi| ≤ N := by
    simpa [hA, hNdef] using hbr
  set B : ℝ := (A + 1 / Real.pi) / (2 * N) with hB
  have hB_abs : |B| ≤ 1 := by
    rw [hB, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 * N)]
    have h2N : 0 < 2 * N := by positivity
    calc |A + 1 / Real.pi| / (2 * N) ≤ N / (2 * N) := by
          exact div_le_div_of_nonneg_right hbrA h2N.le
      _ = 1 / 2 := by field_simp
      _ ≤ 1 := by norm_num
  by_cases hmpos : (0 : ℤ) < m
  · have hmposR : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hmpos
    have hr_eq : r = (m : ℝ) := by
      rw [hrdef]; exact abs_of_pos hmposR
    have hratio : Real.cos (Real.pi * (m : ℝ) / N) / Real.sin (Real.pi * (m : ℝ) / N)
        = Real.cos (Real.pi * r / N) / Real.sin (Real.pi * r / N) := by
      rw [hr_eq]
    have hrep :
        (Complex.I / (2 * ((H : ℂ) + 1))) *
            (((1 - |(m : ℝ)| / ((H : ℝ) + 1)) *
                (Real.cos (Real.pi * (m : ℝ) / ((H : ℝ) + 1)) /
                 Real.sin (Real.pi * (m : ℝ) / ((H : ℝ) + 1))) : ℝ) : ℂ)
          + (if (0 : ℤ) < m then (Complex.I : ℂ) else (-Complex.I : ℂ)) /
              (2 * (Real.pi : ℂ) * ((H : ℂ) + 1))
        = Complex.I * ((B : ℝ) : ℂ) := by
      rw [hNC, if_pos hmpos, ← hNdef, ← hrdef, hratio, ← hA, hB]
      push_cast
      field_simp
    rw [hrep, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
    exact hB_abs
  · have hmneg : m < 0 := by omega
    have hmnegR : (m : ℝ) < 0 := by exact_mod_cast hmneg
    have hr_eq : r = -(m : ℝ) := by
      rw [hrdef]; exact abs_of_neg hmnegR
    have hmR_eq : (m : ℝ) = -r := by linarith
    have hratio : Real.cos (Real.pi * (m : ℝ) / N) / Real.sin (Real.pi * (m : ℝ) / N)
        = -(Real.cos (Real.pi * r / N) / Real.sin (Real.pi * r / N)) := by
      rw [hmR_eq]
      have hcos : Real.cos (Real.pi * (-r) / N) = Real.cos (Real.pi * r / N) := by
        rw [show Real.pi * (-r) / N = -(Real.pi * r / N) by ring, Real.cos_neg]
      have hsin : Real.sin (Real.pi * (-r) / N) = -Real.sin (Real.pi * r / N) := by
        rw [show Real.pi * (-r) / N = -(Real.pi * r / N) by ring, Real.sin_neg]
      rw [hcos, hsin, div_neg]
    have hrep :
        (Complex.I / (2 * ((H : ℂ) + 1))) *
            (((1 - |(m : ℝ)| / ((H : ℝ) + 1)) *
                (Real.cos (Real.pi * (m : ℝ) / ((H : ℝ) + 1)) /
                 Real.sin (Real.pi * (m : ℝ) / ((H : ℝ) + 1))) : ℝ) : ℂ)
          + (if (0 : ℤ) < m then (Complex.I : ℂ) else (-Complex.I : ℂ)) /
              (2 * (Real.pi : ℂ) * ((H : ℂ) + 1))
        = -(Complex.I * ((B : ℝ) : ℂ)) := by
      rw [hNC, if_neg (not_lt.mpr hmneg.le), ← hNdef, ← hrdef, hratio, mul_neg, ← hA, hB]
      push_cast
      field_simp
      ring
    rw [hrep, norm_neg, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
    exact hB_abs

private theorem vaaler_coeff_bound_z4h7 (H : ℕ) (hH : 1 ≤ H) (m : ℤ) :
    ‖(if m = 0 then (0 : ℂ)
      else if |(m : ℝ)| ≤ (H : ℝ) then
        (Complex.I / (2 * ((H : ℂ) + 1))) *
            (((1 - |(m : ℝ)| / ((H : ℝ) + 1)) *
                (Real.cos (Real.pi * (m : ℝ) / ((H : ℝ) + 1)) /
                 Real.sin (Real.pi * (m : ℝ) / ((H : ℝ) + 1))) : ℝ) : ℂ)
          + (if (0 : ℤ) < m then (Complex.I : ℂ) else (-Complex.I : ℂ)) /
              (2 * (Real.pi : ℂ) * ((H : ℂ) + 1))
      else (0 : ℂ))‖ ≤ 1 := by
  by_cases hm0 : m = 0
  · rw [if_pos hm0]
    simp
  · by_cases hmH : |(m : ℝ)| ≤ (H : ℝ)
    · rw [if_neg hm0, if_pos hmH]
      exact vaaler_coeff_branch_norm_z4h7 H hH m hm0 hmH
    · rw [if_neg hm0, if_neg hmH]
      simp

private theorem geom_weighted_range_z4h7 (N : ℕ) (z : ℂ) :
    (1 - z) * ∑ k ∈ Finset.range N, (k : ℂ) * z ^ k =
      (∑ k ∈ Finset.range N, z ^ k) - 1 - ((N : ℂ) - 1) * z ^ N := by
  induction N with
  | zero => simp
  | succ N ih =>
      rw [Finset.sum_range_succ, Finset.sum_range_succ, mul_add, ih, pow_succ]
      push_cast
      ring

private theorem sum_Icc_one_sub_eq_range_z4h7 (N : ℕ) (hN : 1 ≤ N) (f : ℕ → ℂ) :
    (∑ k ∈ Finset.Icc (1 : ℕ) (N - 1), f k) =
      (∑ k ∈ Finset.range N, f k) - f 0 := by
  have hIcc : Finset.Icc (1 : ℕ) (N - 1) = Finset.Ico (1 : ℕ) N := by
    ext k
    simp only [Finset.mem_Icc, Finset.mem_Ico]
    omega
  rw [hIcc, Finset.sum_Ico_eq_sub (f := f) hN]
  simp

private theorem eC_nat_mul_z4h7 (n : ℕ) (a : ℝ) :
    (eC a) ^ n = eC ((n : ℝ) * a) := by
  induction n with
  | zero => simp [eC]
  | succ n ih =>
      rw [pow_succ, ih, ← Feed1122p2S133hj1.eC_add]
      congr 1
      push_cast
      ring

private theorem eC_int_z4h7 (m : ℤ) : eC (m : ℝ) = 1 := by
  simp only [eC]
  push_cast
  rw [show (2 * (Real.pi : ℂ) * Complex.I * (m : ℂ)) =
      (m : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) by ring]
  exact Complex.exp_int_mul_two_pi_mul_I m

private theorem eC_eq_exp_z4h7 (x : ℝ) :
    eC x = Complex.exp (((2 * Real.pi * x : ℝ) : ℂ) * Complex.I) := by
  simp only [eC]
  congr 1
  push_cast
  ring

private theorem exp_two_mul_ne_one_z4h7 {a : ℝ} (ha : Real.sin a ≠ 0) :
    Complex.exp (((2 * a : ℝ) : ℂ) * Complex.I) ≠ 1 := by
  intro h
  have h2 : Complex.exp (((2 * a : ℝ) : ℂ) * Complex.I) =
      Complex.exp ((a : ℂ) * Complex.I) ^ 2 := by
    rw [← Complex.exp_nat_mul]
    congr 1
    push_cast
    ring
  have hs := Complex.two_sin (a : ℂ)
  have hu : Complex.exp ((a : ℂ) * Complex.I) ≠ 0 := Complex.exp_ne_zero _
  rw [neg_mul, Complex.exp_neg] at hs
  apply ha
  have : Complex.sin (a : ℂ) = 0 := by
    have hsq : Complex.exp ((a : ℂ) * Complex.I) ^ 2 = 1 := h2 ▸ h
    have hinv : (Complex.exp ((a : ℂ) * Complex.I))⁻¹ = Complex.exp ((a : ℂ) * Complex.I) :=
      inv_eq_of_mul_eq_one_right (by rw [← pow_two]; exact hsq)
    rw [hinv, sub_self, zero_mul] at hs
    linear_combination hs / 2
  exact_mod_cast this

private theorem cot_eq_exp_z4h7 {a : ℝ} (ha : Real.sin a ≠ 0) :
    ((Real.cos a / Real.sin a : ℝ) : ℂ) =
      Complex.I * (Complex.exp (((2 * a : ℝ) : ℂ) * Complex.I) + 1) /
        (Complex.exp (((2 * a : ℝ) : ℂ) * Complex.I) - 1) := by
  have hne := exp_two_mul_ne_one_z4h7 ha
  have h2 : Complex.exp (((2 * a : ℝ) : ℂ) * Complex.I) =
      Complex.exp ((a : ℂ) * Complex.I) ^ 2 := by
    rw [← Complex.exp_nat_mul]
    congr 1
    push_cast
    ring
  have hu : Complex.exp ((a : ℂ) * Complex.I) ≠ 0 := Complex.exp_ne_zero _
  have hc := Complex.two_cos (a : ℂ)
  have hs := Complex.two_sin (a : ℂ)
  rw [neg_mul, Complex.exp_neg] at hc hs
  have hsa : Complex.sin (a : ℂ) ≠ 0 := by exact_mod_cast ha
  have hd : Complex.exp (((2 * a : ℝ) : ℂ) * Complex.I) - 1 ≠ 0 := sub_ne_zero.2 hne
  rw [Complex.ofReal_div, Complex.ofReal_cos, Complex.ofReal_sin, div_eq_div_iff hsa hd]
  rw [h2] at hd ⊢
  set u := Complex.exp ((a : ℂ) * Complex.I)
  have hcos : Complex.cos a = (u + u⁻¹) / 2 := by linear_combination hc / 2
  have hsin : Complex.sin a = (u⁻¹ - u) * Complex.I / 2 := by linear_combination hs / 2
  rw [hcos, hsin]
  field_simp
  ring_nf
  rw [Complex.I_sq]
  ring

private theorem cot_eq_eC_z4h7 (x : ℝ) (hs : Real.sin (Real.pi * x) ≠ 0) :
    ((Real.cos (Real.pi * x) / Real.sin (Real.pi * x) : ℝ) : ℂ) =
      Complex.I * (eC x + 1) / (eC x - 1) := by
  have h := cot_eq_exp_z4h7 (a := Real.pi * x) hs
  have harg : ((2 * (Real.pi * x) : ℝ) : ℂ) = ((2 * Real.pi * x : ℝ) : ℂ) := by
    push_cast
    ring
  rw [harg] at h
  rw [← eC_eq_exp_z4h7 x] at h
  exact h

private theorem eC_neg_ratio_z4h7 (x : ℝ) (hs : Real.sin (Real.pi * x) ≠ 0) :
    (eC (-x) + 1) / (eC (-x) - 1) =
      Complex.I * ((Real.cos (Real.pi * x) / Real.sin (Real.pi * x) : ℝ) : ℂ) := by
  have hmul : eC x * eC (-x) = 1 := by
    rw [← Feed1122p2S133hj1.eC_add]
    have hx0 : x + -x = 0 := by ring
    rw [hx0]
    simp [eC]
  have hz0 : eC x ≠ 0 := by
    intro h
    have hnorm := Feed1122p2S133hj1.norm_eC x
    rw [h] at hnorm
    norm_num at hnorm
  have hinv : eC (-x) = (eC x)⁻¹ := eq_inv_of_mul_eq_one_right hmul
  have hz1 : eC x ≠ 1 := by
    rw [eC_eq_exp_z4h7]
    have harg : ((2 * Real.pi * x : ℝ) : ℂ) =
        ((2 * (Real.pi * x) : ℝ) : ℂ) := by push_cast; ring
    rw [harg]
    exact exp_two_mul_ne_one_z4h7 hs
  have hcot := cot_eq_eC_z4h7 x hs
  rw [hinv, hcot]
  have hz1ne : eC x - 1 ≠ 0 := sub_ne_zero.mpr hz1
  field_simp [hz0, hz1ne]
  ring_nf
  rw [Complex.I_sq]
  ring

private theorem geom_weighted_coeff_sum_z4h7 (H : ℕ) (hH : 1 ≤ H) (z : ℂ)
    (hz1 : z ≠ 1) (hzH : z ^ (H + 1) = 1) :
    (∑ k ∈ Finset.Icc (1 : ℕ) H,
        (((k : ℝ) / ((H : ℝ) + 1) - 1 / 2 : ℝ) : ℂ) * z ^ k)
      = (z + 1) / (2 * (z - 1)) := by
  set Nn : ℕ := H + 1 with hNndef
  have hNsub : Nn - 1 = H := by omega
  have hN1 : 1 ≤ Nn := by omega
  have hzN : z ^ Nn = 1 := by rwa [hNndef]
  have hgeom : (∑ k ∈ Finset.range Nn, z ^ k) = 0 := by
    rw [geom_sum_eq hz1 Nn, hzN]
    simp
  have hplain : (∑ k ∈ Finset.Icc (1 : ℕ) H, z ^ k) = -1 := by
    have := sum_Icc_one_sub_eq_range_z4h7 Nn hN1 (fun k : ℕ => z ^ k)
    rw [hNsub] at this
    rw [this, hgeom]
    simp
  have hgl := geom_weighted_range_z4h7 Nn z
  rw [hgeom, hzN] at hgl
  have hgl' : (1 - z) * (∑ k ∈ Finset.range Nn, (k : ℂ) * z ^ k) = -(Nn : ℂ) := by
    rw [hgl]
    ring
  have hz1ne : z - 1 ≠ 0 := sub_ne_zero.mpr hz1
  have hW_range : (∑ k ∈ Finset.range Nn, (k : ℂ) * z ^ k) = (Nn : ℂ) / (z - 1) := by
    rw [eq_div_iff hz1ne]
    calc (∑ k ∈ Finset.range Nn, (k : ℂ) * z ^ k) * (z - 1)
        = -((1 - z) * (∑ k ∈ Finset.range Nn, (k : ℂ) * z ^ k)) := by ring
      _ = -(-(Nn : ℂ)) := by rw [hgl']
      _ = (Nn : ℂ) := by ring
  have hW_Icc : (∑ k ∈ Finset.Icc (1 : ℕ) H, (k : ℂ) * z ^ k)
      = (∑ k ∈ Finset.range Nn, (k : ℂ) * z ^ k) := by
    have := sum_Icc_one_sub_eq_range_z4h7 Nn hN1 (fun k : ℕ => (k : ℂ) * z ^ k)
    rw [hNsub] at this
    rw [this]
    simp
  have htarget :
      (∑ k ∈ Finset.Icc (1 : ℕ) H,
          (((k : ℝ) / ((H : ℝ) + 1) - 1 / 2 : ℝ) : ℂ) * z ^ k)
        = (1 / (Nn : ℂ)) * (∑ k ∈ Finset.Icc (1 : ℕ) H, (k : ℂ) * z ^ k)
          - (1 / 2 : ℂ) * (∑ k ∈ Finset.Icc (1 : ℕ) H, z ^ k) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl (fun k hk => ?_)
    have hNcast : ((H : ℝ) + 1) = (Nn : ℝ) := by rw [hNndef]; push_cast; ring
    rw [hNcast]
    push_cast
    ring
  rw [htarget, hW_Icc, hW_range, hplain]
  have hNnC : (Nn : ℂ) ≠ 0 := by
    exact_mod_cast (show (Nn : ℕ) ≠ 0 by omega)
  field_simp [hz1ne, hNnC]
  ring

private theorem geom_weighted_Icc_cot_z4h7 (H : ℕ) (hH : 1 ≤ H) (m : ℤ)
    (hm0 : m ≠ 0) (hmH : |(m : ℝ)| ≤ (H : ℝ)) :
    (∑ k ∈ Finset.Icc (1 : ℕ) H,
        (((k : ℝ) / ((H : ℝ) + 1) - 1 / 2 : ℝ) : ℂ) *
          (eC (-((m : ℝ) / ((H : ℝ) + 1)))) ^ k)
      = (Complex.I / 2) *
          ((Real.cos (Real.pi * ((m : ℝ) / ((H : ℝ) + 1))) /
            Real.sin (Real.pi * ((m : ℝ) / ((H : ℝ) + 1))) : ℝ) : ℂ) := by
  set N : ℝ := (H : ℝ) + 1 with hNdef
  have hNpos : 0 < N := by dsimp [N]; positivity
  set x : ℝ := (m : ℝ) / N with hxdef
  have hm0R : (m : ℝ) ≠ 0 := by exact_mod_cast hm0
  have hx_ne : x ≠ 0 := by rw [hxdef]; exact div_ne_zero hm0R hNpos.ne'
  have hx_abs_lt : |x| < 1 := by
    rw [hxdef, abs_div, abs_of_pos hNpos, div_lt_one hNpos]
    dsimp [N]
    linarith [hmH]
  have ha_lt : -Real.pi < Real.pi * x ∧ Real.pi * x < Real.pi := by
    constructor <;> nlinarith [Real.pi_pos, abs_lt.mp hx_abs_lt]
  have hsinx : Real.sin (Real.pi * x) ≠ 0 := by
    intro h
    have h0 := (Real.sin_eq_zero_iff_of_lt_of_lt ha_lt.1 ha_lt.2).mp h
    have : x = 0 := by nlinarith [Real.pi_pos, h0]
    exact hx_ne this
  have hz1 : eC (-x) ≠ 1 := by
    have hsinneg : Real.sin (-(Real.pi * x)) ≠ 0 := by
      rw [Real.sin_neg]
      exact neg_ne_zero.mpr hsinx
    have harg : ((2 * Real.pi * (-x) : ℝ) : ℂ) =
        ((2 * (-(Real.pi * x)) : ℝ) : ℂ) := by push_cast; ring
    rw [eC_eq_exp_z4h7, harg]
    exact exp_two_mul_ne_one_z4h7 hsinneg
  have hzN : (eC (-x)) ^ (H + 1) = 1 := by
    rw [eC_nat_mul_z4h7]
    have harg : ((H + 1 : ℕ) : ℝ) * (-x) = -(m : ℝ) := by
      rw [hxdef, hNdef]
      field_simp
      push_cast
      ring
    rw [harg]
    simpa using eC_int_z4h7 (-m)
  have hsum := geom_weighted_coeff_sum_z4h7 H hH (eC (-x)) hz1 hzN
  rw [hsum]
  have hratio := eC_neg_ratio_z4h7 x hsinx
  have hz1ne : eC (-x) - 1 ≠ 0 := sub_ne_zero.mpr hz1
  calc (eC (-x) + 1) / (2 * (eC (-x) - 1))
      = (1 / 2 : ℂ) * ((eC (-x) + 1) / (eC (-x) - 1)) := by
        field_simp [hz1ne]
    _ = (1 / 2 : ℂ) * (Complex.I * ((Real.cos (Real.pi * x) / Real.sin (Real.pi * x) : ℝ) : ℂ)) := by
        rw [hratio]
    _ = (Complex.I / 2) * ((Real.cos (Real.pi * x) / Real.sin (Real.pi * x) : ℝ) : ℂ) := by
        ring

private theorem ofReal_sin_eq_z4h7 (x : ℝ) :
    ((Real.sin (2 * Real.pi * x) : ℝ) : ℂ) =
      (eC x - eC (-x)) / (2 * Complex.I) := by
  have hI : (2 * (Complex.I : ℂ)) ≠ 0 := by
    exact mul_ne_zero (by norm_num) Complex.I_ne_zero
  rw [eq_div_iff hI, eC_sub_neg_z4h7]
  push_cast
  ring

private theorem K_cast_re_z4h7 (H : ℕ) (u : ℝ) :
    (((∑ m ∈ Finset.Icc (-(H : ℤ)) H,
        ((1 - |(m : ℝ)| / ((H : ℝ) + 1) : ℝ) : ℂ) *
          eC ((m : ℝ) * u)).re : ℝ) : ℂ)
      = ∑ m ∈ Finset.Icc (-(H : ℤ)) H,
        ((1 - |(m : ℝ)| / ((H : ℝ) + 1) : ℝ) : ℂ) * eC ((m : ℝ) * u) := by
  set f : ℤ → ℂ := fun m =>
    ((1 - |(m : ℝ)| / ((H : ℝ) + 1) : ℝ) : ℂ) * eC ((m : ℝ) * u) with hf
  have hsym := sum_Icc_symm_z4h7 H f
  have him : (∑ m ∈ Finset.Icc (-(H : ℤ)) (H : ℤ), f m).im = 0 := by
    rw [hsym, Complex.add_im, Complex.im_sum]
    have h0 : (f 0).im = 0 := by
      rw [hf]
      simp [eC]
    rw [h0, zero_add]
    refine Finset.sum_eq_zero (fun j hj => ?_)
    have hpair : f (j : ℤ) + f (-(j : ℤ)) =
        ((2 * (1 - (j : ℝ) / ((H : ℝ) + 1)) *
            Real.cos (2 * Real.pi * (j : ℝ) * u) : ℝ) : ℂ) := by
      simp only [hf]
      have hjR : ((j : ℤ) : ℝ) = (j : ℝ) := by push_cast; ring
      have hnegR : ((-(j : ℤ) : ℤ) : ℝ) = -(j : ℝ) := by push_cast; ring
      rw [hjR, hnegR]
      have hj0 : (0 : ℝ) ≤ (j : ℝ) := by exact_mod_cast (Nat.zero_le j)
      rw [abs_of_nonneg hj0, abs_neg, abs_of_nonneg hj0]
      have harg : -(j : ℝ) * u = -((j : ℝ) * u) := by ring
      rw [harg]
      calc (((1 - (j : ℝ) / ((H : ℝ) + 1) : ℝ) : ℂ) * eC ((j : ℝ) * u) +
            ((1 - (j : ℝ) / ((H : ℝ) + 1) : ℝ) : ℂ) * eC (-((j : ℝ) * u)))
          = ((1 - (j : ℝ) / ((H : ℝ) + 1) : ℝ) : ℂ) *
              (eC ((j : ℝ) * u) + eC (-((j : ℝ) * u))) := by ring
        _ = ((1 - (j : ℝ) / ((H : ℝ) + 1) : ℝ) : ℂ) *
              ((2 * Real.cos (2 * Real.pi * ((j : ℝ) * u)) : ℝ) : ℂ) := by
              rw [eC_add_neg_z4h7]
        _ = ((2 * (1 - (j : ℝ) / ((H : ℝ) + 1)) *
              Real.cos (2 * Real.pi * (j : ℝ) * u) : ℝ) : ℂ) := by
              push_cast; ring
    rw [hpair, Complex.ofReal_im]
  apply Complex.ext
  · simp
  · simp [him]

private theorem first_term_expand_z4h7 (H : ℕ) (t : ℝ) :
    ((1 / ((H : ℝ) + 1) : ℝ) : ℂ) *
      (∑ k ∈ Finset.Icc (1 : ℕ) H,
        ((((k : ℝ) / ((H : ℝ) + 1) - 1 / 2 : ℝ)) : ℂ) *
          (∑ m ∈ Finset.Icc (-(H : ℤ)) H,
            ((1 - |(m : ℝ)| / ((H : ℝ) + 1) : ℝ) : ℂ) *
              eC ((m : ℝ) * (t - (k : ℝ) / ((H : ℝ) + 1)))))
      = ∑ m ∈ Finset.Icc (-(H : ℤ)) H,
          (((1 - |(m : ℝ)| / ((H : ℝ) + 1) : ℝ) : ℂ) * eC ((m : ℝ) * t)) *
            (((1 / ((H : ℝ) + 1) : ℝ) : ℂ) *
              ∑ k ∈ Finset.Icc (1 : ℕ) H,
                ((((k : ℝ) / ((H : ℝ) + 1) - 1 / 2 : ℝ)) : ℂ) *
                  eC (-((m : ℝ) * ((k : ℝ) / ((H : ℝ) + 1))))) := by
  set a : ℤ → ℂ := fun m => ((1 - |(m : ℝ)| / ((H : ℝ) + 1) : ℝ) : ℂ) with ha
  set b : ℕ → ℂ := fun k => ((((k : ℝ) / ((H : ℝ) + 1) - 1 / 2 : ℝ)) : ℂ) with hb
  set c : ℂ := ((1 / ((H : ℝ) + 1) : ℝ) : ℂ) with hc
  change c * ∑ k ∈ Finset.Icc (1 : ℕ) H,
      b k * ∑ m ∈ Finset.Icc (-(H : ℤ)) H,
        a m * eC ((m : ℝ) * (t - (k : ℝ) / ((H : ℝ) + 1)))
    = ∑ m ∈ Finset.Icc (-(H : ℤ)) H,
        (a m * eC ((m : ℝ) * t)) *
          (c * ∑ k ∈ Finset.Icc (1 : ℕ) H,
            b k * eC (-((m : ℝ) * ((k : ℝ) / ((H : ℝ) + 1)))))
  have hstep : ∀ k ∈ Finset.Icc (1 : ℕ) H,
      (∑ m ∈ Finset.Icc (-(H : ℤ)) H,
        a m * eC ((m : ℝ) * (t - (k : ℝ) / ((H : ℝ) + 1))))
      = ∑ m ∈ Finset.Icc (-(H : ℤ)) H,
          (a m * eC ((m : ℝ) * t)) *
            eC (-((m : ℝ) * ((k : ℝ) / ((H : ℝ) + 1)))) := by
    intro k hk
    refine Finset.sum_congr rfl (fun m hm => ?_)
    rw [show (m : ℝ) * (t - (k : ℝ) / ((H : ℝ) + 1)) =
        (m : ℝ) * t + (-((m : ℝ) * ((k : ℝ) / ((H : ℝ) + 1)))) by ring,
      Feed1122p2S133hj1.eC_add]
    ring
  have h1 : c * ∑ k ∈ Finset.Icc (1 : ℕ) H,
        b k * (∑ m ∈ Finset.Icc (-(H : ℤ)) H,
          a m * eC ((m : ℝ) * (t - (k : ℝ) / ((H : ℝ) + 1))))
      = c * ∑ k ∈ Finset.Icc (1 : ℕ) H,
          b k * (∑ m ∈ Finset.Icc (-(H : ℤ)) H,
            (a m * eC ((m : ℝ) * t)) *
              eC (-((m : ℝ) * ((k : ℝ) / ((H : ℝ) + 1))))) := by
    congr 1
    refine Finset.sum_congr rfl (fun k hk => ?_)
    rw [hstep k hk]
  have h2 : c * ∑ k ∈ Finset.Icc (1 : ℕ) H,
        b k * (∑ m ∈ Finset.Icc (-(H : ℤ)) H,
          (a m * eC ((m : ℝ) * t)) *
            eC (-((m : ℝ) * ((k : ℝ) / ((H : ℝ) + 1)))))
      = c * ∑ k ∈ Finset.Icc (1 : ℕ) H,
          ∑ m ∈ Finset.Icc (-(H : ℤ)) H,
            b k * ((a m * eC ((m : ℝ) * t)) *
              eC (-((m : ℝ) * ((k : ℝ) / ((H : ℝ) + 1))))) := by
    congr 1
    refine Finset.sum_congr rfl (fun k hk => ?_)
    rw [Finset.mul_sum]
  have h3 : c * ∑ k ∈ Finset.Icc (1 : ℕ) H,
        ∑ m ∈ Finset.Icc (-(H : ℤ)) H,
          b k * ((a m * eC ((m : ℝ) * t)) *
            eC (-((m : ℝ) * ((k : ℝ) / ((H : ℝ) + 1)))))
      = c * ∑ m ∈ Finset.Icc (-(H : ℤ)) H,
          ∑ k ∈ Finset.Icc (1 : ℕ) H,
            b k * ((a m * eC ((m : ℝ) * t)) *
              eC (-((m : ℝ) * ((k : ℝ) / ((H : ℝ) + 1))))) := by
    rw [Finset.sum_comm]
  have h4 : c * ∑ m ∈ Finset.Icc (-(H : ℤ)) H,
        ∑ k ∈ Finset.Icc (1 : ℕ) H,
          b k * ((a m * eC ((m : ℝ) * t)) *
            eC (-((m : ℝ) * ((k : ℝ) / ((H : ℝ) + 1)))))
      = c * ∑ m ∈ Finset.Icc (-(H : ℤ)) H,
          (a m * eC ((m : ℝ) * t)) *
            (∑ k ∈ Finset.Icc (1 : ℕ) H,
              b k * eC (-((m : ℝ) * ((k : ℝ) / ((H : ℝ) + 1))))) := by
    congr 1
    refine Finset.sum_congr rfl (fun m hm => ?_)
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun k hk => ?_)
    ring
  have h5 : c * ∑ m ∈ Finset.Icc (-(H : ℤ)) H,
        (a m * eC ((m : ℝ) * t)) *
          (∑ k ∈ Finset.Icc (1 : ℕ) H,
            b k * eC (-((m : ℝ) * ((k : ℝ) / ((H : ℝ) + 1)))))
      = ∑ m ∈ Finset.Icc (-(H : ℤ)) H,
          (a m * eC ((m : ℝ) * t)) *
            (c * ∑ k ∈ Finset.Icc (1 : ℕ) H,
              b k * eC (-((m : ℝ) * ((k : ℝ) / ((H : ℝ) + 1))))) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun m hm => ?_)
    ring
  rw [h1, h2, h3, h4, h5]

private theorem sum_weight_zero_z4h7 (H : ℕ) :
    (∑ k ∈ Finset.Icc (1 : ℕ) H,
        ((((k : ℝ) / ((H : ℝ) + 1) - 1 / 2 : ℝ)) : ℂ)) = 0 := by
  have hIcc : Finset.Icc (1 : ℕ) H = Finset.Ico (1 : ℕ) (H + 1) := by
    ext k
    simp only [Finset.mem_Icc, Finset.mem_Ico]
    omega
  have hreal : (∑ k ∈ Finset.range (H + 1),
      ((k : ℝ) / ((H : ℝ) + 1) - 1 / 2)) = -1 / 2 := by
    rw [Finset.sum_sub_distrib]
    have hsumk : (∑ k ∈ Finset.range (H + 1), (k : ℝ)) =
        ((H : ℝ) + 1) * (H : ℝ) / 2 := by
      have hnat := Finset.sum_range_id_mul_two (H + 1)
      have h2 : (∑ k ∈ Finset.range (H + 1), (k : ℝ)) * 2 =
          ((H : ℝ) + 1) * (H : ℝ) := by
        have hcast : (((∑ k ∈ Finset.range (H + 1), k) * 2 : ℕ) : ℝ) =
            (((H + 1) * (H + 1 - 1)) : ℕ) := by
          exact_mod_cast hnat
        push_cast at hcast
        simpa using hcast
      rw [eq_div_iff (by norm_num : (2 : ℝ) ≠ 0)]
      exact h2
    have hA : (∑ k ∈ Finset.range (H + 1), (k : ℝ) / ((H : ℝ) + 1)) =
        (H : ℝ) / 2 := by
      rw [← Finset.sum_div, hsumk]
      have hHp : (H : ℝ) + 1 ≠ 0 := by positivity
      field_simp
    have hconst : (∑ k ∈ Finset.range (H + 1), (1 / 2 : ℝ)) =
        ((H : ℝ) + 1) / 2 := by
      simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      push_cast
      ring
    rw [hA, hconst]
    ring
  have hsum : (∑ k ∈ Finset.range (H + 1),
      ((((k : ℝ) / ((H : ℝ) + 1) - 1 / 2 : ℝ)) : ℂ)) = (-1 / 2 : ℂ) := by
    rw [← Complex.ofReal_sum, hreal]
    norm_num
  rw [hIcc, Finset.sum_Ico_eq_sub
    (f := fun k : ℕ => ((((k : ℝ) / ((H : ℝ) + 1) - 1 / 2 : ℝ)) : ℂ))
    (by omega : 1 ≤ H + 1)]
  rw [Finset.sum_range_one, hsum]
  norm_num

private theorem inner_coeff_sum_z4h7 (H : ℕ) (hH : 1 ≤ H) (m : ℤ)
    (hm0 : m ≠ 0) (hmH : |(m : ℝ)| ≤ (H : ℝ)) :
    ((1 / ((H : ℝ) + 1) : ℝ) : ℂ) *
      (∑ k ∈ Finset.Icc (1 : ℕ) H,
        ((((k : ℝ) / ((H : ℝ) + 1) - 1 / 2 : ℝ)) : ℂ) *
          eC (-((m : ℝ) * ((k : ℝ) / ((H : ℝ) + 1)))))
      = (Complex.I / (2 * ((H : ℂ) + 1))) *
          ((Real.cos (Real.pi * ((m : ℝ) / ((H : ℝ) + 1))) /
            Real.sin (Real.pi * ((m : ℝ) / ((H : ℝ) + 1))) : ℝ) : ℂ) := by
  have hpow : ∀ k ∈ Finset.Icc (1 : ℕ) H,
      eC (-((m : ℝ) * ((k : ℝ) / ((H : ℝ) + 1)))) =
        (eC (-((m : ℝ) / ((H : ℝ) + 1)))) ^ k := by
    intro k hk
    rw [eC_nat_mul_z4h7 k (-((m : ℝ) / ((H : ℝ) + 1)))]
    congr 1
    push_cast
    ring
  have hsumrew : (∑ k ∈ Finset.Icc (1 : ℕ) H,
        ((((k : ℝ) / ((H : ℝ) + 1) - 1 / 2 : ℝ)) : ℂ) *
          eC (-((m : ℝ) * ((k : ℝ) / ((H : ℝ) + 1)))))
      = ∑ k ∈ Finset.Icc (1 : ℕ) H,
        ((((k : ℝ) / ((H : ℝ) + 1) - 1 / 2 : ℝ)) : ℂ) *
          (eC (-((m : ℝ) / ((H : ℝ) + 1)))) ^ k := by
    refine Finset.sum_congr rfl (fun k hk => ?_)
    rw [hpow k hk]
  rw [hsumrew, geom_weighted_Icc_cot_z4h7 H hH m hm0 hmH]
  have hNc : ((H : ℂ) + 1) ≠ 0 := by
    have : (0 : ℝ) < (H : ℝ) + 1 := by positivity
    exact_mod_cast this.ne'
  push_cast
  field_simp [hNc]

private theorem sum_Icc_shift_int_z4h7 (a b c : ℤ) (f : ℤ → ℂ) :
    (∑ m ∈ Finset.Icc a b, f (m + c)) =
      ∑ n ∈ Finset.Icc (a + c) (b + c), f n := by
  refine Finset.sum_nbij' (fun m => m + c) (fun n => n - c) ?_ ?_ ?_ ?_ ?_
  · intro m hm
    simp only [Finset.mem_Icc] at hm ⊢
    omega
  · intro n hn
    simp only [Finset.mem_Icc] at hn ⊢
    omega
  · intro m hm
    simp only [Finset.mem_Icc] at hm
    omega
  · intro n hn
    simp only [Finset.mem_Icc] at hn
    omega
  · intro m hm
    rfl

private theorem sum_Icc_int_upper_z4h7 (H : ℕ) (f : ℤ → ℂ) :
    (∑ n ∈ Finset.Icc (-(H : ℤ) + 1) ((H : ℤ) + 1), f n) =
      (∑ n ∈ Finset.Icc (-(H : ℤ)) (H : ℤ), f n) - f (-(H : ℤ)) + f ((H : ℤ) + 1) := by
  have hset : insert (-(H : ℤ)) (Finset.Icc (-(H : ℤ) + 1) ((H : ℤ) + 1)) =
      insert ((H : ℤ) + 1) (Finset.Icc (-(H : ℤ)) (H : ℤ)) := by
    ext n
    simp only [Finset.mem_insert, Finset.mem_Icc]
    omega
  have hn1 : (-(H : ℤ)) ∉ Finset.Icc (-(H : ℤ) + 1) ((H : ℤ) + 1) := by
    simp only [Finset.mem_Icc]
    omega
  have hn2 : ((H : ℤ) + 1) ∉ Finset.Icc (-(H : ℤ)) (H : ℤ) := by
    simp only [Finset.mem_Icc]
    omega
  have hsum := congrArg (fun s : Finset ℤ => ∑ n ∈ s, f n) hset
  rw [Finset.sum_insert hn1, Finset.sum_insert hn2] at hsum
  calc (∑ n ∈ Finset.Icc (-(H : ℤ) + 1) ((H : ℤ) + 1), f n)
      = (f (-(H : ℤ)) + ∑ n ∈ Finset.Icc (-(H : ℤ) + 1) ((H : ℤ) + 1), f n) -
          f (-(H : ℤ)) := by abel
    _ = (f ((H : ℤ) + 1) + ∑ n ∈ Finset.Icc (-(H : ℤ)) (H : ℤ), f n) -
          f (-(H : ℤ)) := by rw [hsum]
    _ = (∑ n ∈ Finset.Icc (-(H : ℤ)) (H : ℤ), f n) - f (-(H : ℤ)) +
          f ((H : ℤ) + 1) := by abel

private theorem sum_Icc_int_lower_z4h7 (H : ℕ) (f : ℤ → ℂ) :
    (∑ n ∈ Finset.Icc (-(H : ℤ) - 1) ((H : ℤ) - 1), f n) =
      (∑ n ∈ Finset.Icc (-(H : ℤ)) (H : ℤ), f n) - f (H : ℤ) + f (-(H : ℤ) - 1) := by
  have hset : insert (H : ℤ) (Finset.Icc (-(H : ℤ) - 1) ((H : ℤ) - 1)) =
      insert (-(H : ℤ) - 1) (Finset.Icc (-(H : ℤ)) (H : ℤ)) := by
    ext n
    simp only [Finset.mem_insert, Finset.mem_Icc]
    omega
  have hn1 : (H : ℤ) ∉ Finset.Icc (-(H : ℤ) - 1) ((H : ℤ) - 1) := by
    simp only [Finset.mem_Icc]
    omega
  have hn2 : (-(H : ℤ) - 1) ∉ Finset.Icc (-(H : ℤ)) (H : ℤ) := by
    simp only [Finset.mem_Icc]
    omega
  have hsum := congrArg (fun s : Finset ℤ => ∑ n ∈ s, f n) hset
  rw [Finset.sum_insert hn1, Finset.sum_insert hn2] at hsum
  calc (∑ n ∈ Finset.Icc (-(H : ℤ) - 1) ((H : ℤ) - 1), f n)
      = (f (H : ℤ) + ∑ n ∈ Finset.Icc (-(H : ℤ) - 1) ((H : ℤ) - 1), f n) -
          f (H : ℤ) := by abel
    _ = (f (-(H : ℤ) - 1) + ∑ n ∈ Finset.Icc (-(H : ℤ)) (H : ℤ), f n) -
          f (H : ℤ) := by rw [hsum]
    _ = (∑ n ∈ Finset.Icc (-(H : ℤ)) (H : ℤ), f n) - f (H : ℤ) +
          f (-(H : ℤ) - 1) := by abel

private theorem sine_part_eq_z4h7 (H : ℕ) (hH : 1 ≤ H) (t : ℝ) :
    (((1 / (2 * Real.pi * ((H : ℝ) + 1)) *
          Real.sin (2 * Real.pi * ((H : ℝ) + 1) * t) : ℝ) : ℂ))
      - (((1 / (2 * Real.pi) * Real.sin (2 * Real.pi * t) : ℝ) : ℂ)) *
        (∑ m ∈ Finset.Icc (-(H : ℤ)) H,
          ((1 - |(m : ℝ)| / ((H : ℝ) + 1) : ℝ) : ℂ) * eC ((m : ℝ) * t))
    = ∑ m ∈ Finset.Icc (-(H : ℤ)) H,
        ((if m = 0 then (0 : ℂ)
          else if (0 : ℤ) < m then (Complex.I : ℂ) else (-Complex.I : ℂ)) /
            (2 * (Real.pi : ℂ) * ((H : ℂ) + 1))) * eC ((m : ℝ) * t) := by
  set N : ℝ := (H : ℝ) + 1 with hNdef
  have hNpos : 0 < N := by dsimp [N]; positivity
  have hNc : ((H : ℂ) + 1) = (N : ℂ) := by rw [hNdef]; push_cast; ring
  have hNc_ne : (N : ℂ) ≠ 0 := by exact_mod_cast hNpos.ne'
  have hpiC : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_pos.ne'
  set I : Finset ℤ := Finset.Icc (-(H : ℤ)) H with hIdef
  set a : ℤ → ℂ := fun m => ((1 - |(m : ℝ)| / N : ℝ) : ℂ) with ha
  set K : ℂ := ∑ m ∈ I, a m * eC ((m : ℝ) * t) with hKdef
  rw [hNc]
  have htop : a (H : ℤ) = ((1 / N : ℝ) : ℂ) := by
    rw [ha]
    dsimp only
    rw [hNdef]
    have hcast : ((H : ℤ) : ℝ) = (H : ℝ) := by push_cast; ring
    rw [hcast]
    have hHnonneg : (0 : ℝ) ≤ (H : ℝ) := by exact_mod_cast (Nat.zero_le H)
    rw [abs_of_nonneg hHnonneg]
    congr 1
    field_simp
    ring
  have hnegtop : a (-(H : ℤ)) = ((1 / N : ℝ) : ℂ) := by
    rw [ha]
    dsimp only
    rw [hNdef]
    have hcast : ((-(H : ℤ) : ℤ) : ℝ) = -(H : ℝ) := by push_cast; ring
    rw [hcast, abs_neg]
    have hHnonneg : (0 : ℝ) ≤ (H : ℝ) := by exact_mod_cast (Nat.zero_le H)
    rw [abs_of_nonneg hHnonneg]
    congr 1
    field_simp
    ring
  have hbot : a (-(H : ℤ) - 1) = 0 := by
    rw [ha]
    dsimp only
    rw [hNdef]
    have hcast : ((-(H : ℤ) - 1 : ℤ) : ℝ) = -((H : ℝ) + 1) := by push_cast; ring
    rw [hcast, abs_neg]
    have hHp : (0 : ℝ) < (H : ℝ) + 1 := by positivity
    rw [abs_of_pos hHp]
    have hz : 1 - ((H : ℝ) + 1) / ((H : ℝ) + 1) = 0 := by field_simp; norm_num
    rw [hz]
    simp
  have htopzero : a ((H : ℤ) + 1) = 0 := by
    rw [ha]
    dsimp only
    rw [hNdef]
    have hcast : (((H : ℤ) + 1 : ℤ) : ℝ) = (H : ℝ) + 1 := by push_cast; ring
    rw [hcast]
    have hHp : (0 : ℝ) < (H : ℝ) + 1 := by positivity
    rw [abs_of_pos hHp]
    have hz : 1 - ((H : ℝ) + 1) / ((H : ℝ) + 1) = 0 := by field_simp; norm_num
    rw [hz]
    simp
  have hargN : 2 * Real.pi * N * t = 2 * Real.pi * (N * t) := by ring
  have hL :
      (((1 / (2 * Real.pi * N) * Real.sin (2 * Real.pi * N * t) : ℝ) : ℂ))
        - (((1 / (2 * Real.pi) * Real.sin (2 * Real.pi * t) : ℝ) : ℂ)) * K
      = (((1 / (2 * Real.pi * N) : ℝ) : ℂ)) *
            ((eC (N * t) - eC (-(N * t))) / (2 * Complex.I))
        - (((1 / (2 * Real.pi) : ℝ) : ℂ)) *
            ((eC t - eC (-t)) / (2 * Complex.I)) * K := by
    rw [hargN, Complex.ofReal_mul, Complex.ofReal_mul,
      ofReal_sin_eq_z4h7 (N * t), ofReal_sin_eq_z4h7 t]
  have hKpos : K * eC t = ∑ m ∈ I, a m * eC (((m + 1 : ℤ) : ℝ) * t) := by
    rw [hKdef, Finset.sum_mul]
    refine Finset.sum_congr rfl (fun m hm => ?_)
    rw [mul_assoc, ← Feed1122p2S133hj1.eC_add,
      show (m : ℝ) * t + t = (((m + 1 : ℤ) : ℝ) * t) by push_cast; ring]
  have hKneg : K * eC (-t) = ∑ m ∈ I, a m * eC (((m - 1 : ℤ) : ℝ) * t) := by
    rw [hKdef, Finset.sum_mul]
    refine Finset.sum_congr rfl (fun m hm => ?_)
    rw [mul_assoc, ← Feed1122p2S133hj1.eC_add,
      show (m : ℝ) * t + -t = (((m - 1 : ℤ) : ℝ) * t) by push_cast; ring]
  have hSpos : K * eC t =
      ∑ n ∈ Finset.Icc (-(H : ℤ) + 1) ((H : ℤ) + 1), a (n - 1) * eC ((n : ℝ) * t) := by
    rw [hKpos]
    have hshift := sum_Icc_shift_int_z4h7 (-(H : ℤ)) (H : ℤ) 1
      (fun n : ℤ => a (n - 1) * eC ((n : ℝ) * t))
    rw [← hshift]
    refine Finset.sum_congr rfl (fun m hm => ?_)
    have hsub : (m + 1 - 1 : ℤ) = m := by ring
    rw [hsub]
  have hSneg : K * eC (-t) =
      ∑ n ∈ Finset.Icc (-(H : ℤ) - 1) ((H : ℤ) - 1), a (n + 1) * eC ((n : ℝ) * t) := by
    rw [hKneg]
    simp only [sub_eq_add_neg]
    have hshift := sum_Icc_shift_int_z4h7 (-(H : ℤ)) (H : ℤ) (-1)
      (fun n : ℤ => a (n + 1) * eC ((n : ℝ) * t))
    rw [← hshift]
    refine Finset.sum_congr rfl (fun m hm => ?_)
    have hsub : (m + -1 + 1 : ℤ) = m := by ring
    rw [hsub]
  have hSposI : K * eC t =
      (∑ n ∈ I, a (n - 1) * eC ((n : ℝ) * t)) + ((1 / N : ℝ) : ℂ) * eC (N * t) := by
    rw [hSpos]
    rw [sum_Icc_int_upper_z4h7 H (fun n : ℤ => a (n - 1) * eC ((n : ℝ) * t))]
    have hftop : a ((H : ℤ) + 1 - 1) * eC ((((H : ℤ) + 1 : ℤ) : ℝ) * t) =
        ((1 / N : ℝ) : ℂ) * eC (N * t) := by
      have hsub : ((H : ℤ) + 1 - 1 : ℤ) = (H : ℤ) := by ring
      have harg : ((((H : ℤ) + 1 : ℤ) : ℝ) * t) = N * t := by
        rw [hNdef]; push_cast; ring
      rw [hsub, harg, htop]
    rw [hbot, zero_mul, hftop, sub_zero]
  have hSnegI : K * eC (-t) =
      (∑ n ∈ I, a (n + 1) * eC ((n : ℝ) * t)) + ((1 / N : ℝ) : ℂ) * eC (-(N * t)) := by
    rw [hSneg]
    rw [sum_Icc_int_lower_z4h7 H (fun n : ℤ => a (n + 1) * eC ((n : ℝ) * t))]
    have hfH : a ((H : ℤ) + 1) * eC (((H : ℤ) : ℝ) * t) = 0 := by
      rw [htopzero, zero_mul]
    have hfbot : a (-(H : ℤ) - 1 + 1) * eC (((-(H : ℤ) - 1 : ℤ) : ℝ) * t) =
        ((1 / N : ℝ) : ℂ) * eC (-(N * t)) := by
      have hsub : (-(H : ℤ) - 1 + 1 : ℤ) = -(H : ℤ) := by ring
      have harg : (((-(H : ℤ) - 1 : ℤ) : ℝ) * t) = -(N * t) := by
        rw [hNdef]; push_cast; ring
      rw [hsub, harg, hnegtop]
    rw [hfH, hfbot, sub_zero]
  have hDexp : K * eC t - K * eC (-t) =
      (∑ n ∈ I, (a (n - 1) - a (n + 1)) * eC ((n : ℝ) * t))
        + ((1 / N : ℝ) : ℂ) * (eC (N * t) - eC (-(N * t))) := by
    rw [hSposI, hSnegI]
    calc ((∑ n ∈ I, a (n - 1) * eC ((n : ℝ) * t)) + ((1 / N : ℝ) : ℂ) * eC (N * t))
          - ((∑ n ∈ I, a (n + 1) * eC ((n : ℝ) * t)) + ((1 / N : ℝ) : ℂ) * eC (-(N * t)))
        = ((∑ n ∈ I, a (n - 1) * eC ((n : ℝ) * t))
            - (∑ n ∈ I, a (n + 1) * eC ((n : ℝ) * t)))
          + (((1 / N : ℝ) : ℂ) * eC (N * t) - ((1 / N : ℝ) : ℂ) * eC (-(N * t))) := by abel
      _ = (∑ n ∈ I, (a (n - 1) - a (n + 1)) * eC ((n : ℝ) * t))
          + ((1 / N : ℝ) : ℂ) * (eC (N * t) - eC (-(N * t))) := by
          congr 1
          · rw [← Finset.sum_sub_distrib]
            refine Finset.sum_congr rfl (fun n hn => by ring)
          · ring
  have hL2 :
      (((1 / (2 * Real.pi * N) * Real.sin (2 * Real.pi * N * t) : ℝ) : ℂ))
        - (((1 / (2 * Real.pi) * Real.sin (2 * Real.pi * t) : ℝ) : ℂ)) * K
      = (1 / (4 * (Real.pi : ℂ) * (N : ℂ) * Complex.I)) *
            (eC (N * t) - eC (-(N * t)))
        - (1 / (4 * (Real.pi : ℂ) * Complex.I)) * (K * eC t - K * eC (-t)) := by
    rw [hL]
    push_cast
    field_simp [hpiC, hNc_ne, Complex.I_ne_zero]
    ring
  have hL3 :
      (((1 / (2 * Real.pi * N) * Real.sin (2 * Real.pi * N * t) : ℝ) : ℂ))
        - (((1 / (2 * Real.pi) * Real.sin (2 * Real.pi * t) : ℝ) : ℂ)) * K
      = -(1 / (4 * (Real.pi : ℂ) * Complex.I)) *
          ∑ n ∈ I, (a (n - 1) - a (n + 1)) * eC ((n : ℝ) * t) := by
    have hscalar : (1 / (4 * (Real.pi : ℂ) * (N : ℂ) * Complex.I)) *
        (eC (N * t) - eC (-(N * t))) =
        (1 / (4 * (Real.pi : ℂ) * Complex.I)) *
          (((1 / N : ℝ) : ℂ) * (eC (N * t) - eC (-(N * t)))) := by
      push_cast
      field_simp [hpiC, hNc_ne, Complex.I_ne_zero]
    rw [hL2, hDexp, hscalar]
    ring
  have hdiff : ∀ n ∈ I, a (n - 1) - a (n + 1) =
      (if n = 0 then (0 : ℂ)
       else if (0 : ℤ) < n then ((2 / N : ℝ) : ℂ) else -((2 / N : ℝ) : ℂ)) := by
    intro n hn
    have hnI : n ∈ Finset.Icc (-(H : ℤ)) H := by rwa [hIdef] at hn
    have hb := Finset.mem_Icc.mp hnI
    rw [ha]
    dsimp only
    by_cases hn0 : n = 0
    · subst n
      rw [if_pos rfl]
      have hc1 : (((0 : ℤ) - 1 : ℤ) : ℝ) = -1 := by norm_num
      have hc2 : (((0 : ℤ) + 1 : ℤ) : ℝ) = 1 := by norm_num
      rw [hc1, hc2, abs_neg, abs_one]
      push_cast
      ring
    · rw [if_neg hn0]
      by_cases hpos : (0 : ℤ) < n
      · rw [if_pos hpos]
        have hnm1_nonneg : (0 : ℝ) ≤ ((n - 1 : ℤ) : ℝ) := by
          exact_mod_cast (show (0 : ℤ) ≤ n - 1 by omega)
        have hnp1_nonneg : (0 : ℝ) ≤ ((n + 1 : ℤ) : ℝ) := by
          exact_mod_cast (show (0 : ℤ) ≤ n + 1 by omega)
        rw [abs_of_nonneg hnm1_nonneg, abs_of_nonneg hnp1_nonneg]
        push_cast
        field_simp [hNc_ne]
        ring
      · have hneg : n < 0 := by omega
        rw [if_neg hpos]
        have hnm1_neg : ((n - 1 : ℤ) : ℝ) < 0 := by
          exact_mod_cast (show n - 1 < 0 by omega)
        have hnp1_nonpos : ((n + 1 : ℤ) : ℝ) ≤ 0 := by
          exact_mod_cast (show n + 1 ≤ 0 by omega)
        rw [abs_of_neg hnm1_neg, abs_of_nonpos hnp1_nonpos]
        push_cast
        field_simp [hNc_ne]
        ring
  have hdiff_sum : (∑ n ∈ I, (a (n - 1) - a (n + 1)) * eC ((n : ℝ) * t))
      = ∑ n ∈ I,
          ((if n = 0 then (0 : ℂ)
            else if (0 : ℤ) < n then ((2 / N : ℝ) : ℂ) else -((2 / N : ℝ) : ℂ)) *
            eC ((n : ℝ) * t)) := by
    refine Finset.sum_congr rfl (fun n hn => ?_)
    rw [hdiff n hn]
  rw [hL3, hdiff_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun n hn => ?_)
  by_cases hn0 : n = 0
  · subst n
    simp
  · by_cases hpos : (0 : ℤ) < n
    · simp only [if_neg hn0, if_pos hpos]
      rw [← mul_assoc]
      have hscalar : -(1 / (4 * (Real.pi : ℂ) * Complex.I)) * ((2 / N : ℝ) : ℂ)
          = Complex.I / (2 * (Real.pi : ℂ) * (N : ℂ)) := by
        push_cast
        field_simp [hpiC, hNc_ne, Complex.I_ne_zero]
        ring_nf
        rw [Complex.I_sq]
        ring
      rw [hscalar]
    · simp only [if_neg hn0, if_neg hpos]
      rw [← mul_assoc]
      have hscalar : -(1 / (4 * (Real.pi : ℂ) * Complex.I)) * (-((2 / N : ℝ) : ℂ))
          = (-Complex.I) / (2 * (Real.pi : ℂ) * (N : ℂ)) := by
        push_cast
        field_simp [hpiC, hNc_ne, Complex.I_ne_zero]
        ring_nf
        rw [Complex.I_sq]
        ring
      rw [hscalar]

private theorem poly_rhs_complex_z4h7 (H : ℕ) (t : ℝ) :
    (((1 / ((H : ℝ) + 1)) *
        ∑ k ∈ Finset.Icc (1 : ℕ) H,
          ((k : ℝ) / ((H : ℝ) + 1) - 1 / 2) *
            (∑ m ∈ Finset.Icc (-(H : ℤ)) H,
              ((1 - |(m : ℝ)| / ((H : ℝ) + 1) : ℝ) : ℂ) *
                eC ((m : ℝ) * (t - (k : ℝ) / ((H : ℝ) + 1)))).re
      + 1 / (2 * Real.pi * ((H : ℝ) + 1)) *
          Real.sin (2 * Real.pi * ((H : ℝ) + 1) * t)
      - 1 / (2 * Real.pi) *
          (∑ m ∈ Finset.Icc (-(H : ℤ)) H,
              ((1 - |(m : ℝ)| / ((H : ℝ) + 1) : ℝ) : ℂ) *
                eC ((m : ℝ) * t)).re *
            Real.sin (2 * Real.pi * t) : ℝ) : ℂ)
    = ((1 / ((H : ℝ) + 1) : ℝ) : ℂ) *
        ∑ k ∈ Finset.Icc (1 : ℕ) H,
          ((((k : ℝ) / ((H : ℝ) + 1) - 1 / 2 : ℝ)) : ℂ) *
            (∑ m ∈ Finset.Icc (-(H : ℤ)) H,
              ((1 - |(m : ℝ)| / ((H : ℝ) + 1) : ℝ) : ℂ) *
                eC ((m : ℝ) * (t - (k : ℝ) / ((H : ℝ) + 1))))
      + (((1 / (2 * Real.pi * ((H : ℝ) + 1)) *
            Real.sin (2 * Real.pi * ((H : ℝ) + 1) * t) : ℝ) : ℂ))
      - (((1 / (2 * Real.pi) * Real.sin (2 * Real.pi * t) : ℝ) : ℂ)) *
          (∑ m ∈ Finset.Icc (-(H : ℤ)) H,
            ((1 - |(m : ℝ)| / ((H : ℝ) + 1) : ℝ) : ℂ) * eC ((m : ℝ) * t)) := by
  have hK : ∀ u : ℝ,
      (((∑ m ∈ Finset.Icc (-(H : ℤ)) H,
        ((1 - |(m : ℝ)| / ((H : ℝ) + 1) : ℝ) : ℂ) * eC ((m : ℝ) * u)).re : ℝ) : ℂ)
      = ∑ m ∈ Finset.Icc (-(H : ℤ)) H,
        ((1 - |(m : ℝ)| / ((H : ℝ) + 1) : ℝ) : ℂ) * eC ((m : ℝ) * u) :=
    fun u => K_cast_re_z4h7 H u
  simp only [Complex.ofReal_add, Complex.ofReal_sub, Complex.ofReal_mul,
    Complex.ofReal_sum, Complex.ofReal_div, Complex.ofReal_ofNat] at hK ⊢
  simp_rw [hK]
  ring

private theorem first_part_summand_z4h7 (H : ℕ) (hH : 1 ≤ H) (t : ℝ) (m : ℤ)
    (hm : m ∈ Finset.Icc (-(H : ℤ)) H) :
    (((1 - |(m : ℝ)| / ((H : ℝ) + 1) : ℝ) : ℂ) * eC ((m : ℝ) * t)) *
      (((1 / ((H : ℝ) + 1) : ℝ) : ℂ) *
        ∑ k ∈ Finset.Icc (1 : ℕ) H,
          ((((k : ℝ) / ((H : ℝ) + 1) - 1 / 2 : ℝ)) : ℂ) *
            eC (-((m : ℝ) * ((k : ℝ) / ((H : ℝ) + 1)))))
    = if m = 0 then (0 : ℂ)
      else (Complex.I / (2 * ((H : ℂ) + 1))) *
        (((1 - |(m : ℝ)| / ((H : ℝ) + 1)) *
            (Real.cos (Real.pi * (m : ℝ) / ((H : ℝ) + 1)) /
             Real.sin (Real.pi * (m : ℝ) / ((H : ℝ) + 1))) : ℝ) : ℂ) *
          eC ((m : ℝ) * t) := by
  by_cases hm0 : m = 0
  · subst m
    rw [if_pos rfl]
    have hz : (∑ k ∈ Finset.Icc (1 : ℕ) H,
        ((((k : ℝ) / ((H : ℝ) + 1) - 1 / 2 : ℝ)) : ℂ) *
          eC (-(((0 : ℤ) : ℝ) * ((k : ℝ) / ((H : ℝ) + 1))))) = 0 := by
      rw [← sum_weight_zero_z4h7 H]
      refine Finset.sum_congr rfl (fun k hk => ?_)
      have hzero : -(((0 : ℤ) : ℝ) * ((k : ℝ) / ((H : ℝ) + 1))) = 0 := by ring
      rw [hzero]
      have he0 : eC (0 : ℝ) = 1 := by simp [eC]
      rw [he0, mul_one]
    rw [hz]
    ring
  · rw [if_neg hm0]
    have hmI := Finset.mem_Icc.mp hm
    have hmle : (m : ℝ) ≤ (H : ℝ) := by exact_mod_cast hmI.2
    have hmge : -(H : ℝ) ≤ (m : ℝ) := by exact_mod_cast hmI.1
    have hmabs : |(m : ℝ)| ≤ (H : ℝ) := by
      rw [abs_le]
      exact ⟨hmge, hmle⟩
    have hinner := inner_coeff_sum_z4h7 H hH m hm0 hmabs
    rw [hinner]
    push_cast
    ring

private theorem vaaler_poly_eq_explicit_z4h7 (H : ℕ) (hH : 1 ≤ H) (t : ℝ) :
    ∑ m ∈ Finset.Icc (-(H : ℤ)) H,
        (if m = 0 then (0 : ℂ)
         else if |(m : ℝ)| ≤ (H : ℝ) then
           (Complex.I / (2 * ((H : ℂ) + 1))) *
               (((1 - |(m : ℝ)| / ((H : ℝ) + 1)) *
                   (Real.cos (Real.pi * (m : ℝ) / ((H : ℝ) + 1)) /
                    Real.sin (Real.pi * (m : ℝ) / ((H : ℝ) + 1))) : ℝ) : ℂ)
             + (if (0 : ℤ) < m then (Complex.I : ℂ) else (-Complex.I : ℂ)) /
                 (2 * (Real.pi : ℂ) * ((H : ℂ) + 1))
         else (0 : ℂ)) * eC ((m : ℝ) * t)
      = (((1 / ((H : ℝ) + 1)) *
            ∑ k ∈ Finset.Icc (1 : ℕ) H,
              ((k : ℝ) / ((H : ℝ) + 1) - 1 / 2) *
                (∑ m ∈ Finset.Icc (-(H : ℤ)) H,
                  ((1 - |(m : ℝ)| / ((H : ℝ) + 1) : ℝ) : ℂ) *
                    eC ((m : ℝ) * (t - (k : ℝ) / ((H : ℝ) + 1)))).re
          + 1 / (2 * Real.pi * ((H : ℝ) + 1)) *
              Real.sin (2 * Real.pi * ((H : ℝ) + 1) * t)
          - 1 / (2 * Real.pi) *
              (∑ m ∈ Finset.Icc (-(H : ℤ)) H,
                  ((1 - |(m : ℝ)| / ((H : ℝ) + 1) : ℝ) : ℂ) *
                    eC ((m : ℝ) * t)).re *
                Real.sin (2 * Real.pi * t) : ℝ) : ℂ) := by
  rw [poly_rhs_complex_z4h7 H t, add_sub_assoc]
  rw [first_term_expand_z4h7 H t, sine_part_eq_z4h7 H hH t]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun m hm => ?_)
  have hmI := Finset.mem_Icc.mp hm
  have hmle : (m : ℝ) ≤ (H : ℝ) := by exact_mod_cast hmI.2
  have hmge : -(H : ℝ) ≤ (m : ℝ) := by exact_mod_cast hmI.1
  have hmabs : |(m : ℝ)| ≤ (H : ℝ) := by
    rw [abs_le]
    exact ⟨hmge, hmle⟩
  by_cases hm0 : m = 0
  · subst m
    rw [if_pos rfl]
    rw [first_part_summand_z4h7 H hH t 0 hm]
    simp
  · rw [if_neg hm0, if_pos hmabs]
    rw [first_part_summand_z4h7 H hH t m hm]
    simp only [if_neg hm0]
    ring

private theorem sum_Icc_reflect_z4h7 {M : Type*} [AddCommMonoid M] (H : ℕ) (f : ℕ → M) :
    (∑ k ∈ Finset.Icc (0 : ℕ) H, f (H + 1 - k)) =
      ∑ j ∈ Finset.Icc (1 : ℕ) (H + 1), f j := by
  refine Finset.sum_nbij' (fun k => H + 1 - k) (fun j => H + 1 - j) ?_ ?_ ?_ ?_ ?_
  · intro k hk
    simp only [Finset.mem_Icc] at hk ⊢
    omega
  · intro j hj
    simp only [Finset.mem_Icc] at hj ⊢
    omega
  · intro k hk
    simp only [Finset.mem_Icc] at hk
    omega
  · intro j hj
    simp only [Finset.mem_Icc] at hj
    omega
  · intro k hk
    rfl

private theorem re_S_mul_conj_next_z4h7 (H : ℕ) (t : ℝ) :
    (((∑ k ∈ Finset.Icc (0 : ℕ) H, eC ((k : ℝ) * t)) *
      (starRingEnd ℂ) (eC (((H + 1 : ℕ) : ℝ) * t))).re)
      = ∑ j ∈ Finset.Icc (1 : ℕ) (H + 1), Real.cos (2 * Real.pi * (j : ℝ) * t) := by
  rw [starRingEnd_eC_z4h7, Finset.sum_mul]
  have hterm : ∀ k ∈ Finset.Icc (0 : ℕ) H,
      eC ((k : ℝ) * t) * eC (-(((H + 1 : ℕ) : ℝ) * t)) =
        eC (-(((H + 1 - k : ℕ) : ℝ) * t)) := by
    intro k hk
    rw [← Feed1122p2S133hj1.eC_add]
    congr 1
    simp only [Finset.mem_Icc] at hk
    have hk' : k ≤ H + 1 := by omega
    rw [Nat.cast_sub hk']
    push_cast
    ring
  rw [Finset.sum_congr rfl hterm, Complex.re_sum]
  have hre : ∀ k ∈ Finset.Icc (0 : ℕ) H,
      (eC (-(((H + 1 - k : ℕ) : ℝ) * t))).re =
        Real.cos (2 * Real.pi * ((H + 1 - k : ℕ) : ℝ) * t) := by
    intro k hk
    rw [re_eC_z4h7]
    rw [show 2 * Real.pi * (-(((H + 1 - k : ℕ) : ℝ) * t)) =
        -(2 * Real.pi * ((H + 1 - k : ℕ) : ℝ) * t) by ring, Real.cos_neg]
  rw [Finset.sum_congr rfl hre]
  exact sum_Icc_reflect_z4h7 H (fun j : ℕ => Real.cos (2 * Real.pi * (j : ℝ) * t))

private theorem weighted_fejer_norm_sq_z4h7 (H : ℕ) (t : ℝ) :
    ((H : ℝ) + 1) + 2 * ∑ j ∈ Finset.Icc (1 : ℕ) H,
        (((H : ℝ) + 1) - (j : ℝ)) * Real.cos (2 * Real.pi * (j : ℝ) * t)
      = ‖∑ k ∈ Finset.Icc (0 : ℕ) H, eC ((k : ℝ) * t)‖ ^ 2 := by
  induction H with
  | zero => simp [eC]
  | succ H ih =>
      set S : ℂ := ∑ k ∈ Finset.Icc (0 : ℕ) H, eC ((k : ℝ) * t) with hS
      set z : ℂ := eC (((H + 1 : ℕ) : ℝ) * t) with hz
      have hsum : (∑ k ∈ Finset.Icc (0 : ℕ) (H + 1), eC ((k : ℝ) * t)) = S + z := by
        rw [hS, hz, Finset.sum_Icc_succ_top (Nat.zero_le (H + 1))]
      rw [hsum]
      have hnorm : ‖S + z‖ ^ 2 = ‖S‖ ^ 2 + 1 + 2 * (S * (starRingEnd ℂ) z).re := by
        rw [Complex.sq_norm, Complex.normSq_add, ← Complex.sq_norm]
        have hz1 : Complex.normSq z = 1 := by
          rw [← Complex.sq_norm, hz, Feed1122p2S133hj1.norm_eC, one_pow]
        rw [hz1]
      have hcross : (S * (starRingEnd ℂ) z).re =
          ∑ j ∈ Finset.Icc (1 : ℕ) (H + 1), Real.cos (2 * Real.pi * (j : ℝ) * t) := by
        rw [hS, hz]
        exact re_S_mul_conj_next_z4h7 H t
      rw [hnorm, hcross, hS, ← ih]
      have hsplit : (∑ j ∈ Finset.Icc (1 : ℕ) (H + 1),
          ((((H + 1 : ℕ) : ℝ) + 1) - (j : ℝ)) * Real.cos (2 * Real.pi * (j : ℝ) * t))
          = (∑ j ∈ Finset.Icc (1 : ℕ) H,
              (((H : ℝ) + 1) - (j : ℝ)) * Real.cos (2 * Real.pi * (j : ℝ) * t))
            + (∑ j ∈ Finset.Icc (1 : ℕ) H, Real.cos (2 * Real.pi * (j : ℝ) * t))
            + Real.cos (2 * Real.pi * (((H + 1 : ℕ) : ℝ)) * t) := by
        rw [Finset.sum_Icc_succ_top (by omega : (1 : ℕ) ≤ H + 1)]
        have hcongr : ∀ j ∈ Finset.Icc (1 : ℕ) H,
            (((((H + 1 : ℕ) : ℝ) + 1) - (j : ℝ)) *
                Real.cos (2 * Real.pi * (j : ℝ) * t)) =
              ((((H : ℝ) + 1) - (j : ℝ)) * Real.cos (2 * Real.pi * (j : ℝ) * t))
                + Real.cos (2 * Real.pi * (j : ℝ) * t) := by
          intro j hj
          have hw : (((((H + 1 : ℕ) : ℝ) + 1) - (j : ℝ))) =
              (((H : ℝ) + 1 - (j : ℝ)) + 1) := by push_cast; ring
          rw [hw]
          ring
        rw [Finset.sum_congr rfl hcongr, Finset.sum_add_distrib]
        have hlast : (((((H + 1 : ℕ) : ℝ) + 1) - (((H + 1 : ℕ) : ℝ))) *
            Real.cos (2 * Real.pi * (((H + 1 : ℕ) : ℝ)) * t)) =
            Real.cos (2 * Real.pi * (((H + 1 : ℕ) : ℝ)) * t) := by
          norm_num
        rw [hlast]
      rw [hsplit]
      have hsplit_cos : (∑ j ∈ Finset.Icc (1 : ℕ) (H + 1),
          Real.cos (2 * Real.pi * (j : ℝ) * t))
          = (∑ j ∈ Finset.Icc (1 : ℕ) H,
              Real.cos (2 * Real.pi * (j : ℝ) * t))
            + Real.cos (2 * Real.pi * (((H + 1 : ℕ) : ℝ)) * t) := by
        rw [Finset.sum_Icc_succ_top (by omega : (1 : ℕ) ≤ H + 1)]
      rw [hsplit_cos]
      have hcast : ((H + 1 : ℕ) : ℝ) = (H : ℝ) + 1 := by push_cast; ring
      rw [hcast]
      ring

private theorem vaaler_fejer_identity_z4h7 (H : ℕ) (t : ℝ) :
    1 + 2 * ∑ j ∈ Finset.Icc (1 : ℕ) H,
        (1 - (j : ℝ) / ((H : ℝ) + 1)) * Real.cos (2 * Real.pi * (j : ℝ) * t)
      = (1 / ((H : ℝ) + 1)) *
        ‖∑ k ∈ Finset.Icc (0 : ℕ) H, eC ((k : ℝ) * t)‖ ^ 2 := by
  have hN : (H : ℝ) + 1 ≠ 0 := by positivity
  have h := weighted_fejer_norm_sq_z4h7 H t
  rw [← h]
  have hsum : 2 * ∑ j ∈ Finset.Icc (1 : ℕ) H,
        (1 - (j : ℝ) / ((H : ℝ) + 1)) * Real.cos (2 * Real.pi * (j : ℝ) * t)
      = (2 / ((H : ℝ) + 1)) * ∑ j ∈ Finset.Icc (1 : ℕ) H,
          (((H : ℝ) + 1) - (j : ℝ)) * Real.cos (2 * Real.pi * (j : ℝ) * t) := by
    calc 2 * ∑ j ∈ Finset.Icc (1 : ℕ) H,
          (1 - (j : ℝ) / ((H : ℝ) + 1)) * Real.cos (2 * Real.pi * (j : ℝ) * t)
        = ∑ j ∈ Finset.Icc (1 : ℕ) H,
            2 * ((1 - (j : ℝ) / ((H : ℝ) + 1)) *
              Real.cos (2 * Real.pi * (j : ℝ) * t)) := by rw [Finset.mul_sum]
      _ = ∑ j ∈ Finset.Icc (1 : ℕ) H,
            (2 / ((H : ℝ) + 1)) *
              ((((H : ℝ) + 1) - (j : ℝ)) *
                Real.cos (2 * Real.pi * (j : ℝ) * t)) := by
          refine Finset.sum_congr rfl (fun j _ => ?_)
          field_simp
      _ = (2 / ((H : ℝ) + 1)) * ∑ j ∈ Finset.Icc (1 : ℕ) H,
            (((H : ℝ) + 1) - (j : ℝ)) * Real.cos (2 * Real.pi * (j : ℝ) * t) := by
          rw [Finset.mul_sum]
  rw [hsum]
  set S : ℝ := ∑ j ∈ Finset.Icc (1 : ℕ) H,
      (((H : ℝ) + 1) - (j : ℝ)) * Real.cos (2 * Real.pi * (j : ℝ) * t) with hSdef
  change 1 + (2 / ((H : ℝ) + 1)) * S = (1 / ((H : ℝ) + 1)) * (((H : ℝ) + 1) + 2 * S)
  field_simp

private theorem mul_cos_le_sin_z4h7 {x : ℝ} (h0 : 0 ≤ x) (hπ : x ≤ π) : x * cos x ≤ sin x := by
  rcases lt_or_ge x (π / 2) with h | h
  · have hc : 0 < cos x := cos_pos_of_mem_Ioo ⟨by linarith [pi_pos], h⟩
    have ht := le_tan h0 h
    rw [tan_eq_sin_div_cos, le_div_iff₀ hc] at ht
    exact ht
  · have hc : cos x ≤ 0 := cos_nonpos_of_pi_div_two_le_of_le h (by linarith [pi_pos])
    have hs : 0 ≤ sin x := sin_nonneg_of_nonneg_of_le_pi h0 hπ
    nlinarith

private theorem sin_mul_cos_le_z4h7 {x : ℝ} (h0 : 0 ≤ x) : sin x * cos x ≤ x := by
  have := sin_le (x := 2 * x) (by linarith)
  rw [sin_two_mul] at this
  linarith

private theorem mul_cos_lt_sin_z4h7 {x : ℝ} (h0 : 0 < x) (hπ : x ≤ π) : x * cos x < sin x := by
  rcases lt_or_ge x (π / 2) with h | h
  · have hc : 0 < cos x := cos_pos_of_mem_Ioo ⟨by linarith [pi_pos], h⟩
    have ht := lt_tan h0 h
    rwa [tan_eq_sin_div_cos, lt_div_iff₀ hc] at ht
  · rcases hπ.eq_or_lt with rfl | hlt
    · simp [pi_pos]
    · have hc : cos x ≤ 0 := cos_nonpos_of_pi_div_two_le_of_le h (by linarith [pi_pos])
      have hs : 0 < sin x := sin_pos_of_pos_of_lt_pi h0 hlt
      nlinarith

private theorem sin_mul_cos_lt_z4h7 {x : ℝ} (h0 : 0 < x) : sin x * cos x < x := by
  have := sin_lt (x := 2 * x) (by linarith)
  rw [sin_two_mul] at this
  linarith

private theorem sin_sq_le_sq_z4h7 {x : ℝ} (h0 : 0 ≤ x) : sin x ^ 2 ≤ x ^ 2 := by
  have h1 := sin_le h0
  have h2 : -x ≤ sin x := by
    rcases le_or_gt x π with hx | hx
    · have := sin_nonneg_of_nonneg_of_le_pi h0 hx; linarith
    · have := neg_one_le_sin x; linarith [two_le_pi]
  nlinarith

/-! ### The secant inequality for `Γ(a) = -a cot a` -/

private theorem secant_cleared_z4h7 {a h : ℝ} (hh : 0 < h) (ha : a < π) (hb : -π < a - h) :
    0 ≤ sin (a - h) * (h * a * sin (a - h) - (a - h) * sin h * sin a) := by
  have hpi := pi_pos
  rcases le_or_gt 0 (a - h) with hb0 | hb0
  · -- `b ≥ 0`
    set b := a - h with hbdef
    have hab : a = b + h := by rw [hbdef]; ring
    have hsb : 0 ≤ sin b := sin_nonneg_of_nonneg_of_le_pi hb0 (by linarith)
    have P1 := mul_cos_le_sin_z4h7 hb0 (by linarith : b ≤ π)
    have P2 := sin_mul_cos_le_z4h7 hh.le
    have P3 := sin_sq_le_sq_z4h7 hh.le
    have P4 : 0 ≤ b * sin b := mul_nonneg hb0 hsb
    have hsa : sin a = sin b * cos h + cos b * sin h := by rw [hab, sin_add]
    have key : (a - h) * sin h * sin a ≤ h * a * sin b := by
      rw [hsa, ← hbdef, hab]
      have e1 := mul_le_mul_of_nonneg_left P2 P4
      have e2 := mul_le_mul_of_nonneg_right P1 (sq_nonneg (sin h))
      have e3 := mul_le_mul_of_nonneg_left P3 hsb
      nlinarith
    exact mul_nonneg hsb (by linarith)
  · rcases le_or_gt a 0 with ha0 | ha0
    · -- `a ≤ 0`, `b < 0`: put `p = -a`
      set p := -a with hp
      have hp0 : 0 ≤ p := by linarith
      have hpl : p + h < π := by linarith
      have hb' : a - h = -(p + h) := by rw [hp]; ring
      have ha' : a = -p := by rw [hp]; ring
      have hsb : sin (a - h) < 0 := by
        rw [hb']; rw [sin_neg]; have := sin_pos_of_pos_of_lt_pi (by linarith) hpl; linarith
      have Q1 := mul_cos_le_sin_z4h7 hp0 (by linarith : p ≤ π)
      have Q2 := mul_cos_le_sin_z4h7 hh.le (by linarith : h ≤ π)
      have sp : 0 ≤ sin p := sin_nonneg_of_nonneg_of_le_pi hp0 (by linarith)
      have sh : 0 ≤ sin h := sin_nonneg_of_nonneg_of_le_pi hh.le (by linarith)
      have key : h * a * sin (a - h) - (a - h) * sin h * sin a ≤ 0 := by
        rw [hb', ha', sin_neg, sin_neg, sin_add]
        have e1 := mul_le_mul_of_nonneg_left Q2 (mul_nonneg hp0 sp)
        have e2 := mul_le_mul_of_nonneg_left Q1 (mul_nonneg hh.le sh)
        nlinarith
      nlinarith
    · -- `a > 0`, `b < 0`: put `q = -b`
      set q := h - a with hq
      have hq0 : 0 < q := by linarith
      have hql : q < π := by linarith
      have hb' : a - h = -q := by rw [hq]; ring
      have hh' : h = a + q := by rw [hq]; ring
      have hsb : sin (a - h) < 0 := by
        rw [hb', sin_neg]; have := sin_pos_of_pos_of_lt_pi hq0 hql; linarith
      have R1 := sin_mul_cos_le_z4h7 ha0.le
      have R2 := mul_cos_le_sin_z4h7 hq0.le hql.le
      have R3 := sin_sq_le_sq_z4h7 ha0.le
      have sq : 0 ≤ sin q := sin_nonneg_of_nonneg_of_le_pi hq0.le hql.le
      have key : h * a * sin (a - h) - (a - h) * sin h * sin a ≤ 0 := by
        rw [hb', sin_neg, hh', sin_add]
        have e1 := mul_le_mul_of_nonneg_left R1 (mul_nonneg hq0.le sq)
        have e2 := mul_le_mul_of_nonneg_right R2 (sq_nonneg (sin a))
        have e3 := mul_le_mul_of_nonneg_left R3 sq
        nlinarith
      nlinarith

private theorem secant_cleared_pos_z4h7 {a h : ℝ} (hh : 0 < h) (ha : a < π) (hb : -π < a - h)
    (hsa0 : sin a ≠ 0) (hsb0 : sin (a - h) ≠ 0) :
    0 < sin (a - h) * (h * a * sin (a - h) - (a - h) * sin h * sin a) := by
  have hpi := pi_pos
  rcases le_or_gt 0 (a - h) with hb0 | hb0
  · -- `b ≥ 0`
    set b := a - h with hbdef
    have hab : a = b + h := by rw [hbdef]; ring
    have hb1 : 0 < b := hb0.lt_of_ne fun h => hsb0 (by rw [← h, sin_zero])
    have hsb : 0 < sin b := sin_pos_of_pos_of_lt_pi hb1 (by linarith)
    have P1 := mul_cos_le_sin_z4h7 hb0 (by linarith : b ≤ π)
    have P2 := sin_mul_cos_lt_z4h7 hh
    have P3 := sin_sq_le_sq_z4h7 hh.le
    have P4 : 0 < b * sin b := mul_pos hb1 hsb
    have hsa : sin a = sin b * cos h + cos b * sin h := by rw [hab, sin_add]
    have key : (a - h) * sin h * sin a < h * a * sin b := by
      rw [hsa, ← hbdef, hab]
      have e1 := mul_lt_mul_of_pos_left P2 P4
      have e2 := mul_le_mul_of_nonneg_right P1 (sq_nonneg (sin h))
      have e3 := mul_le_mul_of_nonneg_left P3 hsb.le
      nlinarith
    exact mul_pos hsb (by linarith)
  · rcases le_or_gt a 0 with ha0 | ha0
    · -- `a ≤ 0`, `b < 0`: put `p = -a`
      set p := -a with hp
      have hp0 : 0 < p := by
        have : a ≠ 0 := fun h => hsa0 (by rw [h, sin_zero])
        have := ha0.lt_of_ne this
        linarith
      have hpl : p + h < π := by linarith
      have hb' : a - h = -(p + h) := by rw [hp]; ring
      have ha' : a = -p := by rw [hp]; ring
      have hsb : sin (a - h) < 0 := by
        rw [hb']; rw [sin_neg]; have := sin_pos_of_pos_of_lt_pi (by linarith) hpl; linarith
      have Q1 := mul_cos_le_sin_z4h7 hp0.le (by linarith : p ≤ π)
      have Q2 := mul_cos_lt_sin_z4h7 hh (by linarith : h ≤ π)
      have sp : 0 < sin p := sin_pos_of_pos_of_lt_pi hp0 (by linarith)
      have sh : 0 ≤ sin h := sin_nonneg_of_nonneg_of_le_pi hh.le (by linarith)
      have key : h * a * sin (a - h) - (a - h) * sin h * sin a < 0 := by
        rw [hb', ha', sin_neg, sin_neg, sin_add]
        have e1 := mul_lt_mul_of_pos_left Q2 (mul_pos hp0 sp)
        have e2 := mul_le_mul_of_nonneg_left Q1 (mul_nonneg hh.le sh)
        nlinarith
      exact mul_pos_of_neg_of_neg hsb key
    · -- `a > 0`, `b < 0`: put `q = -b`
      set q := h - a with hq
      have hq0 : 0 < q := by linarith
      have hql : q < π := by linarith
      have hb' : a - h = -q := by rw [hq]; ring
      have hh' : h = a + q := by rw [hq]; ring
      have hsb : sin (a - h) < 0 := by
        rw [hb', sin_neg]; have := sin_pos_of_pos_of_lt_pi hq0 hql; linarith
      have R1 := sin_mul_cos_lt_z4h7 ha0
      have R2 := mul_cos_le_sin_z4h7 hq0.le hql.le
      have R3 := sin_sq_le_sq_z4h7 ha0.le
      have sq : 0 < sin q := sin_pos_of_pos_of_lt_pi hq0 hql
      have key : h * a * sin (a - h) - (a - h) * sin h * sin a < 0 := by
        rw [hb', sin_neg, hh', sin_add]
        have e1 := mul_lt_mul_of_pos_left R1 (mul_pos hq0 sq)
        have e2 := mul_le_mul_of_nonneg_right R2 (sq_nonneg (sin a))
        have e3 := mul_le_mul_of_nonneg_left R3 sq.le
        nlinarith
      exact mul_pos_of_neg_of_neg hsb key

private theorem two_cos_mul_one_sub_z4h7 (u y : ℝ) :
    2 * Real.cos u * (1 - Real.cos y) =
      2 * Real.cos u - Real.cos (u + y) - Real.cos (u - y) := by
  rw [Real.cos_add, Real.cos_sub]
  ring

private theorem D_mul_z4h7 (n : ℕ) (y : ℝ) :
    (1 + 2 * ∑ j ∈ Finset.range n, Real.cos (((j : ℝ) + 1) * y)) * (1 - Real.cos y) =
      Real.cos (n * y) - Real.cos ((n + 1) * y) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h : (1 + 2 * ∑ j ∈ Finset.range (n + 1), Real.cos (((j : ℝ) + 1) * y)) =
        (1 + 2 * ∑ j ∈ Finset.range n, Real.cos (((j : ℝ) + 1) * y)) +
          2 * Real.cos (((n : ℝ) + 1) * y) := by
      rw [Finset.sum_range_succ]
      ring
    rw [h, add_mul, ih, two_cos_mul_one_sub_z4h7]
    push_cast
    have e1 : ((n : ℝ) + 1) * y + y = ((n : ℝ) + 1 + 1) * y := by ring
    have e2 : ((n : ℝ) + 1) * y - y = (n : ℝ) * y := by ring
    rw [e1, e2]
    ring_nf

private theorem A_succ_z4h7 (n : ℕ) (y : ℝ) :
    ((n + 1 : ℕ) : ℝ) + 2 * ∑ j ∈ Finset.range (n + 1),
        (((n + 1 : ℕ) : ℝ) - ((j : ℝ) + 1)) * Real.cos (((j : ℝ) + 1) * y)
      = ((n : ℕ) : ℝ) + 2 * ∑ j ∈ Finset.range n,
          ((n : ℝ) - ((j : ℝ) + 1)) * Real.cos (((j : ℝ) + 1) * y)
        + (1 + 2 * ∑ j ∈ Finset.range n, Real.cos (((j : ℝ) + 1) * y)) := by
  rw [Finset.sum_range_succ]
  have hlast : (((n + 1 : ℕ) : ℝ) - (((n : ℝ) + 1))) *
      Real.cos (((n : ℝ) + 1) * y) = 0 := by
    push_cast
    ring
  rw [hlast, add_zero]
  have hsum : (∑ j ∈ Finset.range n,
        (((n + 1 : ℕ) : ℝ) - ((j : ℝ) + 1)) * Real.cos (((j : ℝ) + 1) * y))
      = (∑ j ∈ Finset.range n,
          ((n : ℝ) - ((j : ℝ) + 1)) * Real.cos (((j : ℝ) + 1) * y))
        + ∑ j ∈ Finset.range n, Real.cos (((j : ℝ) + 1) * y) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun j hj => ?_)
    push_cast
    ring
  rw [hsum]
  push_cast
  ring

private theorem A_mul_z4h7 (n : ℕ) (y : ℝ) :
    (((n : ℝ) + 2 * ∑ j ∈ Finset.range n,
        ((n : ℝ) - ((j : ℝ) + 1)) * Real.cos (((j : ℝ) + 1) * y))) *
        (1 - Real.cos y) = 1 - Real.cos (n * y) := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [A_succ_z4h7, add_mul, ih, D_mul_z4h7]
      push_cast
      ring

private theorem S_mul_z4h7 (n : ℕ) (θ : ℝ) :
    (∑ j ∈ Finset.range n, Real.sin (((j : ℝ) + 1) * θ)) *
        (2 * Real.sin (θ / 2)) =
      Real.cos (θ / 2) - Real.cos ((2 * n + 1) * θ / 2) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h : (∑ j ∈ Finset.range (n + 1), Real.sin (((j : ℝ) + 1) * θ)) =
        (∑ j ∈ Finset.range n, Real.sin (((j : ℝ) + 1) * θ)) +
          Real.sin (((n : ℝ) + 1) * θ) := by
      rw [Finset.sum_range_succ]
    rw [h, add_mul, ih]
    have e : Real.sin (((n : ℝ) + 1) * θ) * (2 * Real.sin (θ / 2)) =
        Real.cos ((2 * n + 1) * θ / 2) -
          Real.cos ((2 * (n + 1 : ℕ) + 1) * θ / 2) := by
      have e1 : (2 * (n : ℝ) + 1) * θ / 2 = ((n : ℝ) + 1) * θ - θ / 2 := by ring
      have e2 : (2 * ((n + 1 : ℕ) : ℝ) + 1) * θ / 2 =
          ((n : ℝ) + 1) * θ + θ / 2 := by push_cast; ring
      rw [e1, e2, Real.cos_sub, Real.cos_add]
      ring
    rw [e]
    push_cast
    ring

private theorem geom_sum_zero_of_pow_eq_one_z4h7 {z : ℂ} {N : ℕ}
    (hN : 0 < N) (hz1 : z ≠ 1) (hzN : z ^ N = 1) :
    (∑ k ∈ Finset.range N, z ^ k) = 0 := by
  rw [geom_sum_eq hz1 N, hzN]
  simp

private theorem cos_nodes_sum_z4h7 {N j : ℕ} (hN : N ≠ 0) (hj1 : 1 ≤ j) (hjN : j < N) (θ : ℝ) :
    ∑ k ∈ Finset.range N, Real.cos (j * (θ - 2 * Real.pi * k / N)) = 0 := by
  have hNr : (N : ℝ) ≠ 0 := by exact_mod_cast hN
  set φ : ℝ := (j : ℝ) * θ / (2 * Real.pi) with hφ
  set z : ℂ := eC (-((j : ℝ) / (N : ℝ))) with hz
  have hzN : z ^ N = 1 := by
    rw [hz, eC_nat_mul_z4h7]
    have harg : (N : ℝ) * (-((j : ℝ) / (N : ℝ))) = -((j : ℤ) : ℝ) := by
      field_simp
      push_cast
      ring
    rw [harg]
    simpa using eC_int_z4h7 (-(j : ℤ))
  have hz1 : z ≠ 1 := by
    rw [hz, eC_eq_exp_z4h7]
    have harg : ((2 * Real.pi * (-((j : ℝ) / (N : ℝ))) : ℝ) : ℂ) =
        ((2 * (-(Real.pi * ((j : ℝ) / (N : ℝ)))) : ℝ) : ℂ) := by push_cast; ring
    rw [harg]
    have hsin : Real.sin (-(Real.pi * ((j : ℝ) / (N : ℝ)))) ≠ 0 := by
      rw [Real.sin_neg]
      exact neg_ne_zero.mpr (by
        apply (Real.sin_pos_of_pos_of_lt_pi _ _).ne'
        · have hjpos : (0 : ℝ) < (j : ℝ) := by exact_mod_cast (show 0 < j by omega)
          positivity
        · have hjN' : (j : ℝ) < (N : ℝ) := by exact_mod_cast hjN
          have hNpos : (0 : ℝ) < (N : ℝ) := by positivity
          have hfrac : (j : ℝ) / (N : ℝ) < 1 := (div_lt_one hNpos).2 hjN'
          nlinarith [Real.pi_pos])
    exact exp_two_mul_ne_one_z4h7 hsin
  have hsum : (∑ k ∈ Finset.range N, eC (φ - (j : ℝ) * ((k : ℝ) / (N : ℝ)))) = 0 := by
    have hterm : ∀ k ∈ Finset.range N,
        eC (φ - (j : ℝ) * ((k : ℝ) / (N : ℝ))) = eC φ * z ^ k := by
      intro k hk
      rw [hz, eC_nat_mul_z4h7 k (-((j : ℝ) / (N : ℝ))), ← Feed1122p2S133hj1.eC_add]
      congr 1
      ring
    rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, geom_sum_eq hz1 N, hzN]
    simp
  have hre := congrArg Complex.re hsum
  simp only [Complex.re_sum, Complex.zero_re] at hre
  rw [← hre]
  refine Finset.sum_congr rfl (fun k hk => ?_)
  rw [re_eC_z4h7]
  congr 1
  rw [hφ]
  field_simp

private theorem A_nodes_sum_z4h7 {N : ℕ} (hN : N ≠ 0) (θ : ℝ) :
    ∑ k ∈ Finset.range N,
      ((N : ℝ) + 2 * ∑ j ∈ Finset.range N,
        ((N : ℝ) - ((j : ℝ) + 1)) * Real.cos (((j : ℝ) + 1) * (θ - 2 * Real.pi * k / N)))
      = (N : ℝ) ^ 2 := by
  simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range,
    nsmul_eq_mul, ← Finset.mul_sum]
  rw [Finset.sum_comm]
  have hzero : (∑ j ∈ Finset.range N, ∑ k ∈ Finset.range N,
      ((N : ℝ) - ((j : ℝ) + 1)) *
        Real.cos (((j : ℝ) + 1) * (θ - 2 * Real.pi * k / N))) = 0 := by
    refine Finset.sum_eq_zero (fun j hj => ?_)
    rw [← Finset.mul_sum]
    rcases lt_or_ge (j + 1) N with h | h
    · have hcast : ((j : ℝ) + 1) = ((j + 1 : ℕ) : ℝ) := by push_cast; ring
      have hcs := cos_nodes_sum_z4h7 (j := j + 1) hN (by omega) h θ
      rw [hcast, hcs, mul_zero]
    · have hjN : j + 1 = N := by have := Finset.mem_range.1 hj; omega
      have hcast : ((j : ℝ) + 1) = ((j + 1 : ℕ) : ℝ) := by push_cast; ring
      have hcoef : ((N : ℝ) - ((j : ℝ) + 1)) = 0 := by
        rw [hcast, hjN]
        push_cast
        ring
      rw [hcoef, zero_mul]
  rw [hzero, mul_zero, add_zero]
  ring

private theorem nodes_sum_z4h7 {N : ℕ} (hN : N ≠ 0) :
    ∑ k ∈ Finset.range N, 2 * Real.pi * k / N = Real.pi * ((N : ℝ) - 1) := by
  have hNr : (N : ℝ) ≠ 0 := by exact_mod_cast hN
  simp_rw [div_eq_mul_inv]
  rw [← Finset.sum_mul, ← Finset.mul_sum]
  have h := Finset.sum_range_id_mul_two N
  have hc : (∑ i ∈ Finset.range N, (i : ℝ)) * 2 = N * ((N : ℝ) - 1) := by
    have hcast : ((N - 1 : ℕ) : ℝ) = (N : ℝ) - 1 := by
      rw [Nat.cast_sub (Nat.one_le_iff_ne_zero.2 hN)]; simp
    rw [← hcast, ← Nat.cast_mul, ← h]; push_cast; ring
  field_simp
  linarith

private theorem sum_inv_sub_one_z4h7 {N : ℕ} (hN : N ≠ 0) {η W : ℂ} (hη : IsPrimitiveRoot η N)
    (hW : W ^ N ≠ 1) :
    ∑ k ∈ range N, 1 / (W * η ^ k - 1) = N / (W ^ N - 1) := by
  have hpow : ∀ k : ℕ, (W * η ^ k) ^ N = W ^ N := fun k => by
    rw [mul_pow, ← pow_mul, mul_comm k N, pow_mul, hη.pow_eq_one, one_pow, mul_one]
  have hne : ∀ k : ℕ, W * η ^ k ≠ 1 := fun k h => hW (by rw [← hpow k, h, one_pow])
  have hWd : W ^ N - 1 ≠ 0 := sub_ne_zero.2 hW
  have hgeom : ∀ k : ℕ, (W ^ N - 1) / (W * η ^ k - 1) =
      ∑ m ∈ range N, W ^ m * (η ^ m) ^ k := fun k => by
    rw [← hpow k, ← geom_sum_eq (hne k)]
    refine sum_congr rfl fun m _ => by rw [mul_pow, ← pow_mul, ← pow_mul]; ring
  have hinner : ∀ m ∈ range N, ∑ k ∈ range N, (η ^ m) ^ k = if m = 0 then (N : ℂ) else 0 := by
    intro m hm
    split_ifs with h0
    · simp [h0]
    · have h1 : η ^ m ≠ 1 := hη.pow_ne_one_of_pos_of_lt h0 (mem_range.1 hm)
      rw [geom_sum_eq h1, ← pow_mul, mul_comm, pow_mul, hη.pow_eq_one, one_pow, sub_self,
        zero_div]
  have htot : ∑ k ∈ range N, (W ^ N - 1) / (W * η ^ k - 1) = N := by
    simp_rw [hgeom]
    rw [sum_comm]
    simp_rw [← mul_sum]
    rw [sum_congr rfl fun m hm => by rw [hinner m hm]]
    simp [Finset.sum_ite_eq', mem_range, Nat.pos_of_ne_zero hN]
  have : ∑ k ∈ range N, 1 / (W * η ^ k - 1) * (W ^ N - 1) = N := by
    rw [← htot]; exact sum_congr rfl fun k _ => by field_simp
  rw [← sum_mul] at this
  field_simp
  exact this

private theorem sin_half_ne_z4h7 {N : ℕ} (hN : N ≠ 0) {θ : ℝ} (hs : Real.sin (N * θ / 2) ≠ 0) (k : ℕ) :
    Real.sin (θ / 2 - k * π / N) ≠ 0 := by
  intro h
  obtain ⟨m, hm⟩ := Real.sin_eq_zero_iff.1 h
  apply hs
  have hNr : (N : ℝ) ≠ 0 := by exact_mod_cast hN
  have : (N : ℝ) * θ / 2 = ((N * m + k : ℤ) : ℝ) * π := by
    push_cast
    have : θ / 2 = m * π + k * π / N := by linarith
    rw [show (N : ℝ) * θ / 2 = N * (θ / 2) by ring, this]
    field_simp
  rw [this, Real.sin_int_mul_pi]

private theorem cot_nodes_sum_z4h7 {N : ℕ} (hN : N ≠ 0) {θ : ℝ} (hs : Real.sin (N * θ / 2) ≠ 0) :
    ∑ k ∈ range N, Real.cos (θ / 2 - k * π / N) / Real.sin (θ / 2 - k * π / N) =
      N * (Real.cos (N * θ / 2) / Real.sin (N * θ / 2)) := by
  apply Complex.ofReal_injective
  set η : ℂ := (Complex.exp (2 * π * Complex.I / N))⁻¹
  have hη : IsPrimitiveRoot η N := (Complex.isPrimitiveRoot_exp N hN).inv
  set W : ℂ := Complex.exp ((θ : ℂ) * Complex.I)
  have hw : ∀ k : ℕ, Complex.exp (((2 * (θ / 2 - k * π / N)) : ℝ) * Complex.I) = W * η ^ k := fun k => by
    simp only [η, W]
    rw [inv_pow, ← Complex.exp_nat_mul, ← Complex.exp_neg, ← Complex.exp_add]
    congr 1; push_cast; field_simp; ring
  have hV : Complex.exp (((2 * (N * θ / 2)) : ℝ) * Complex.I) = W ^ N := by
    simp only [W]; rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring
  have hVne : W ^ N ≠ 1 := hV ▸ exp_two_mul_ne_one_z4h7 hs
  have hterm : ∀ k : ℕ, ((Real.cos (θ / 2 - k * π / N) / Real.sin (θ / 2 - k * π / N) : ℝ) : ℂ)
      = Complex.I * (1 + 2 * (1 / (W * η ^ k - 1))) := fun k => by
    rw [cot_eq_exp_z4h7 (sin_half_ne_z4h7 hN hs k), hw k]
    have hne : W * η ^ k - 1 ≠ 0 := by
      intro h0
      apply hVne
      have : W * η ^ k = 1 := by linear_combination h0
      rw [← one_pow N, ← this, mul_pow, ← pow_mul, mul_comm k N, pow_mul, hη.pow_eq_one,
        one_pow, mul_one]
    field_simp; ring
  rw [Complex.ofReal_sum, sum_congr rfl fun k _ => hterm k, ← mul_sum, sum_add_distrib,
    ← mul_sum, sum_inv_sub_one_z4h7 hN hη hVne, Complex.ofReal_mul, cot_eq_exp_z4h7 hs, hV]
  have hd : W ^ N - 1 ≠ 0 := sub_ne_zero.2 hVne
  simp only [sum_const, card_range, nsmul_eq_mul, mul_one]
  push_cast
  field_simp
  ring

private theorem secant_lt_z4h7 {a h : ℝ} (hh : 0 < h) (ha : a < π) (hb : -π < a - h)
    (hsa : Real.sin a ≠ 0) (hsb : Real.sin (a - h) ≠ 0) :
    Real.cos a / Real.sin a + (((-a * (Real.cos a / Real.sin a)) - (-(a - h) * (Real.cos (a - h) / Real.sin (a - h))))) / h < a / Real.sin a ^ 2 := by
  have hc := secant_cleared_pos_z4h7 hh ha hb hsa hsb
  have hid : Real.cos a * Real.sin (a - h) - Real.cos (a - h) * Real.sin a = -Real.sin h := by
    rw [Real.sin_sub, Real.cos_sub]
    linear_combination (-Real.sin h) * (Real.sin_sq_add_cos_sq a)
  have hD : 0 < h * Real.sin a ^ 2 * Real.sin (a - h) ^ 2 := by positivity
  have hX : (a / Real.sin a ^ 2 - (Real.cos a / Real.sin a + (((-a * (Real.cos a / Real.sin a)) - (-(a - h) * (Real.cos (a - h) / Real.sin (a - h))))) / h)) *
      (h * Real.sin a ^ 2 * Real.sin (a - h) ^ 2) =
      Real.sin (a - h) * (h * a * Real.sin (a - h) - (a - h) * Real.sin h * Real.sin a) := by
    have hh' : h ≠ 0 := hh.ne'
    field_simp
    linear_combination ((a - h) * Real.sin a) * hid
  have : 0 < a / Real.sin a ^ 2 - (Real.cos a / Real.sin a + (((-a * (Real.cos a / Real.sin a)) - (-(a - h) * (Real.cos (a - h) / Real.sin (a - h))))) / h) := by
    by_contra hneg
    push Not at hneg
    have := mul_nonpos_of_nonpos_of_nonneg hneg hD.le
    linarith
  linarith

private theorem secant_z4h7 {a h : ℝ} (hh : 0 < h) (ha : a < π) (hb : -π < a - h)
    (hsa : Real.sin a ≠ 0) (hsb : Real.sin (a - h) ≠ 0) :
    Real.cos a / Real.sin a + (((-a * (Real.cos a / Real.sin a)) - (-(a - h) * (Real.cos (a - h) / Real.sin (a - h))))) / h ≤ a / Real.sin a ^ 2 :=
  (secant_lt_z4h7 hh ha hb hsa hsb).le

private theorem cos_N_sub_node_z4h7 {N : ℕ} (hN : N ≠ 0) (θ : ℝ) (k : ℕ) :
    Real.cos (N * (θ - 2 * π * k / N)) = Real.cos (N * θ) := by
  have hNr : (N : ℝ) ≠ 0 := by exact_mod_cast hN
  have : (N : ℝ) * (θ - 2 * π * k / N) = N * θ - k * (2 * π) := by field_simp
  rw [this, Real.cos_sub_nat_mul_two_pi]

private theorem S_formula_z4h7 {N : ℕ} (hN : N ≠ 0) (θ : ℝ) :
    (∑ j ∈ Finset.range (N - 1), Real.sin (((j : ℝ) + 1) * θ)) * (2 * Real.sin (θ / 2)) =
      Real.cos (θ / 2) - Real.cos (N * θ - θ / 2) := by
  rw [S_mul_z4h7]
  congr 2
  rw [Nat.cast_sub (Nat.one_le_iff_ne_zero.2 hN)]
  push_cast
  ring

private theorem g_formula_z4h7 {N : ℕ} (hN : N ≠ 0) (θ : ℝ) :
    θ - ((1 / (N : ℝ) ^ 2) * ∑ k ∈ Finset.range N,
        (2 * Real.pi * k / N) *
          ((N : ℝ) + 2 * ∑ j ∈ Finset.range N,
        ((N : ℝ) - ((j : ℝ) + 1)) * Real.cos (((j : ℝ) + 1) * (θ - 2 * Real.pi * k / N))) -
      (2 / N) * (∑ j ∈ Finset.range (N - 1), Real.sin (((j : ℝ) + 1) * θ)))
      = (1 / (N : ℝ) ^ 2) * ∑ k ∈ Finset.range N,
          (θ - 2 * Real.pi * k / N) *
            ((N : ℝ) + 2 * ∑ j ∈ Finset.range N,
        ((N : ℝ) - ((j : ℝ) + 1)) * Real.cos (((j : ℝ) + 1) * (θ - 2 * Real.pi * k / N)))
        + (2 / N) * (∑ j ∈ Finset.range (N - 1), Real.sin (((j : ℝ) + 1) * θ)) := by
  let A : ℕ → ℝ → ℝ := fun (n : ℕ) (y : ℝ) =>
      (n : ℝ) + 2 * ∑ j ∈ Finset.range n,
        ((n : ℝ) - ((j : ℝ) + 1)) * Real.cos (((j : ℝ) + 1) * y)
  let S : ℕ → ℝ → ℝ := fun (n : ℕ) (θ : ℝ) =>
      ∑ j ∈ Finset.range n, Real.sin (((j : ℝ) + 1) * θ)
  let cert : ℕ → ℝ → ℝ := fun (N : ℕ) (θ : ℝ) =>
      (1 / (N : ℝ) ^ 2) * ∑ k ∈ Finset.range N,
        (2 * Real.pi * k / N) * A N (θ - 2 * Real.pi * k / N)
        - (2 / N) * S (N - 1) θ
  change θ - cert N θ = (1 / (N : ℝ) ^ 2) * ∑ k ∈ Finset.range N,
      (θ - 2 * Real.pi * k / N) * A N (θ - 2 * Real.pi * k / N)
      + (2 / N) * S (N - 1) θ
  have hNr : (N : ℝ) ≠ 0 := by exact_mod_cast hN
  have hAn : ∑ k ∈ Finset.range N, A N (θ - 2 * Real.pi * k / N) = (N : ℝ) ^ 2 := by
    dsimp only [A]
    exact A_nodes_sum_z4h7 hN θ
  have hP : (1 / (N : ℝ) ^ 2) * ∑ k ∈ Finset.range N,
      θ * A N (θ - 2 * Real.pi * k / N) = θ := by
    rw [← Finset.mul_sum, hAn]
    field_simp
  have hR : ∑ k ∈ Finset.range N,
        (θ - 2 * Real.pi * k / N) * A N (θ - 2 * Real.pi * k / N) =
      ∑ k ∈ Finset.range N, θ * A N (θ - 2 * Real.pi * k / N) -
        ∑ k ∈ Finset.range N,
          (2 * Real.pi * k / N) * A N (θ - 2 * Real.pi * k / N) := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl (fun k _ => by ring)
  dsimp only [cert]
  rw [hR]
  linear_combination -hP

private theorem cert_eq_node_z4h7 {N : ℕ} (hN : N ≠ 0) {θ : ℝ} (h0 : 0 ≤ θ) (h1 : θ < 2 * π)
    (hs : Real.sin (N * θ / 2) = 0) : ((1 / (N : ℝ) ^ 2) * ∑ k ∈ Finset.range N,
        (2 * Real.pi * k / N) *
          ((N : ℝ) + 2 * ∑ j ∈ Finset.range N,
        ((N : ℝ) - ((j : ℝ) + 1)) * Real.cos (((j : ℝ) + 1) * (θ - 2 * Real.pi * k / N))) -
      (2 / N) * (∑ j ∈ Finset.range (N - 1), Real.sin (((j : ℝ) + 1) * θ))) = θ := by
  let A : ℕ → ℝ → ℝ := fun (n : ℕ) (y : ℝ) =>
      (n : ℝ) + 2 * ∑ j ∈ Finset.range n,
        ((n : ℝ) - ((j : ℝ) + 1)) * Real.cos (((j : ℝ) + 1) * y)
  let S : ℕ → ℝ → ℝ := fun (n : ℕ) (θ : ℝ) =>
      ∑ j ∈ Finset.range n, Real.sin (((j : ℝ) + 1) * θ)
  let cert : ℕ → ℝ → ℝ := fun (N : ℕ) (θ : ℝ) =>
      (1 / (N : ℝ) ^ 2) * ∑ k ∈ Finset.range N,
        (2 * Real.pi * k / N) * A N (θ - 2 * Real.pi * k / N)
        - (2 / N) * S (N - 1) θ
  change cert N θ = θ
  have hpi := Real.pi_pos
  have hNr : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero hN
  have hcosN : Real.cos (N * θ) = 1 := by
    rw [show (N : ℝ) * θ = 2 * (N * θ / 2) by ring, Real.cos_two_mul,
      ← Real.sin_sq_add_cos_sq (N * θ / 2), hs]; ring
  have hsinN : Real.sin (N * θ) = 0 := by
    rw [show (N : ℝ) * θ = 2 * (N * θ / 2) by ring, Real.sin_two_mul, hs]; ring
  have hterm : ∀ k ∈ Finset.range N,
      (θ - 2 * Real.pi * k / N) * A N (θ - 2 * Real.pi * k / N) = 0 := by
    intro k hk
    have hAm : A N (θ - 2 * Real.pi * k / N) * (1 - Real.cos (θ - 2 * Real.pi * k / N)) =
        1 - Real.cos (N * (θ - 2 * Real.pi * k / N)) := by
      dsimp only [A]
      exact A_mul_z4h7 N (θ - 2 * Real.pi * k / N)
    rw [cos_N_sub_node_z4h7 hN, hcosN, sub_self] at hAm
    have hk' : (k : ℝ) < N := by exact_mod_cast Finset.mem_range.1 hk
    have hlo : -(2 * π) < θ - 2 * π * k / N := by
      have : 2 * π * k / N < 2 * π := by rw [div_lt_iff₀ hNr]; nlinarith
      linarith
    have hhi : θ - 2 * π * k / N < 2 * π := by
      have : 0 ≤ 2 * π * k / N := by positivity
      linarith
    by_cases hcy : Real.cos (θ - 2 * Real.pi * k / N) = 1
    · rw [(Real.cos_eq_one_iff_of_lt_of_lt hlo hhi).1 hcy, zero_mul]
    · rcases mul_eq_zero.1 hAm with h | h
      · rw [h, mul_zero]
      · exact absurd (by linarith : Real.cos (θ - 2 * Real.pi * k / N) = 1) hcy
  have hS0 : S (N - 1) θ = 0 := by
    have hSm : S (N - 1) θ * (2 * Real.sin (θ / 2)) =
        Real.cos (θ / 2) - Real.cos (N * θ - θ / 2) := by
      dsimp only [S]
      exact S_formula_z4h7 hN θ
    rw [Real.cos_sub, hcosN, hsinN] at hSm
    by_cases hθ : Real.sin (θ / 2) = 0
    · have hθ0 : θ = 0 := by
        obtain ⟨m, hm⟩ := Real.sin_eq_zero_iff.1 hθ
        have a1 : (0 : ℝ) ≤ m := by
          by_contra hneg; push Not at hneg; nlinarith
        have a2 : (m : ℝ) < 1 := by
          by_contra hneg; push Not at hneg; nlinarith
        have b1 : (0 : ℤ) ≤ m := by exact_mod_cast a1
        have b2 : m < (1 : ℤ) := by exact_mod_cast a2
        have : m = 0 := by omega
        rw [this] at hm; simp at hm; linarith
      have hSzero : S (N - 1) 0 = 0 := by dsimp only [S]; simp
      rw [hθ0]; exact hSzero
    · have h2 : S (N - 1) θ * (2 * Real.sin (θ / 2)) = 0 := by rw [hSm]; ring
      rcases mul_eq_zero.1 h2 with h | h
      · exact h
      · exact absurd (by linarith : Real.sin (θ / 2) = 0) hθ
  have hg : θ - cert N θ =
      (1 / (N : ℝ) ^ 2) * ∑ k ∈ Finset.range N,
        (θ - 2 * Real.pi * k / N) * A N (θ - 2 * Real.pi * k / N)
        + (2 / N) * S (N - 1) θ := by
      dsimp only [cert]
      exact g_formula_z4h7 hN θ
  rw [Finset.sum_eq_zero hterm, hS0] at hg
  linarith

private theorem cert_lt_offnode_z4h7 {N : ℕ} (hN : N ≠ 0) {θ : ℝ} (h0 : 0 ≤ θ)
    (h1 : θ < 2 * π) (hs : Real.sin (N * θ / 2) ≠ 0) :
    ((1 / (N : ℝ) ^ 2) * ∑ k ∈ Finset.range N,
        (2 * Real.pi * k / N) *
          ((N : ℝ) + 2 * ∑ j ∈ Finset.range N,
        ((N : ℝ) - ((j : ℝ) + 1)) * Real.cos (((j : ℝ) + 1) * (θ - 2 * Real.pi * k / N))) -
      (2 / N) * (∑ j ∈ Finset.range (N - 1), Real.sin (((j : ℝ) + 1) * θ))) < θ := by
  let A : ℕ → ℝ → ℝ := fun (n : ℕ) (y : ℝ) =>
      (n : ℝ) + 2 * ∑ j ∈ Finset.range n,
        ((n : ℝ) - ((j : ℝ) + 1)) * Real.cos (((j : ℝ) + 1) * y)
  let S : ℕ → ℝ → ℝ := fun (n : ℕ) (θ : ℝ) =>
      ∑ j ∈ Finset.range n, Real.sin (((j : ℝ) + 1) * θ)
  let cert : ℕ → ℝ → ℝ := fun (N : ℕ) (θ : ℝ) =>
      (1 / (N : ℝ) ^ 2) * ∑ k ∈ Finset.range N,
        (2 * Real.pi * k / N) * A N (θ - 2 * Real.pi * k / N)
        - (2 / N) * S (N - 1) θ
  let Gamma : ℝ → ℝ := fun a => -a * (Real.cos a / Real.sin a)
  change cert N θ < θ
  have hpi := Real.pi_pos
  have hNr : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero hN
  have hθpos : 0 < θ := by
    rcases h0.eq_or_lt with h | h
    · exfalso; apply hs; rw [← h]; simp
    · exact h
  set s := Real.sin (N * θ / 2) with hs_def
  set c := Real.cos (N * θ / 2) with hc_def
  set a : ℕ → ℝ := fun k => θ / 2 - k * π / N with ha_def
  have hsa : ∀ k, Real.sin (a k) ≠ 0 := fun k => sin_half_ne_z4h7 hN hs k
  have hcosN : Real.cos (N * θ) = 1 - 2 * s ^ 2 := by
    rw [show (N : ℝ) * θ = 2 * (N * θ / 2) by ring, Real.cos_two_mul,
      ← Real.sin_sq_add_cos_sq (N * θ / 2)]; ring
  have hsinN : Real.sin (N * θ) = 2 * s * c := by
    rw [show (N : ℝ) * θ = 2 * (N * θ / 2) by ring, Real.sin_two_mul]
  have hterm : ∀ k ∈ Finset.range N, (θ - 2 * π * k / N) * A N (θ - 2 * π * k / N) =
      2 * s ^ 2 * (a k / Real.sin (a k) ^ 2) := by
    intro k _
    have hy : θ - 2 * π * k / N = 2 * a k := by simp only [ha_def]; ring
    have hAm : A N (θ - 2 * π * k / N) * (1 - Real.cos (θ - 2 * π * k / N)) =
        1 - Real.cos (N * (θ - 2 * π * k / N)) := by
      dsimp only [A]
      exact A_mul_z4h7 N (θ - 2 * π * k / N)
    rw [cos_N_sub_node_z4h7 hN, hcosN, hy, Real.cos_two_mul,
      ← Real.sin_sq_add_cos_sq (a k)] at hAm
    have hAeq : A N (2 * a k) = s ^ 2 / Real.sin (a k) ^ 2 := by
      have hsk := hsa k
      field_simp
      linear_combination hAm / 2
    rw [hy, hAeq]; field_simp
  have hh : 0 < π / N := by positivity
  have hstep : ∀ k ∈ Finset.range N, Real.cos (a k) / Real.sin (a k) +
      (Gamma (a k) - Gamma (a (k + 1))) / (π / N) < a k / Real.sin (a k) ^ 2 := by
    intro k hk
    have hk' : (k : ℝ) + 1 ≤ N := by
      have := Finset.mem_range.1 hk; exact_mod_cast this
    have hak : a (k + 1) = a k - π / N := by simp only [ha_def]; push_cast; ring
    rw [hak]
    have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    apply secant_lt_z4h7 hh
    · simp only [ha_def]
      have : 0 ≤ k * π / N := by positivity
      linarith
    · rw [← hak]; simp only [ha_def]
      have : ((k + 1 : ℕ) : ℝ) * π / N ≤ π := by
        rw [div_le_iff₀ hNr]; push_cast; nlinarith
      linarith
    · exact hsa k
    · rw [← hak]; exact hsa (k + 1)
  have htel := Finset.sum_lt_sum_of_nonempty (Finset.nonempty_range_iff.2 hN) hstep
  rw [Finset.sum_add_distrib, ← Finset.sum_div,
    Finset.sum_range_sub' (fun k => Gamma (a k))] at htel
  have hcot : ∑ k ∈ Finset.range N, Real.cos (a k) / Real.sin (a k) = N * (c / s) := by
    have h := cot_nodes_sum_z4h7 hN (θ := θ) (by rw [← hs_def]; exact hs)
    dsimp only [a]
    exact h
  rw [hcot] at htel
  have hθ2 : Real.sin (θ / 2) ≠ 0 := by
    have := Real.sin_pos_of_pos_of_lt_pi (by linarith : 0 < θ / 2) (by linarith : θ / 2 < π)
    exact this.ne'
  have hGamma : Gamma (a 0) - Gamma (a N) = -π * (Real.cos (θ / 2) / Real.sin (θ / 2)) := by
    have e0 : a 0 = θ / 2 := by simp [ha_def]
    have eN : a N = θ / 2 - π := by simp only [ha_def]; field_simp
    rw [e0, eN]; dsimp only [Gamma]
    rw [Real.cos_sub_pi, Real.sin_sub_pi]
    field_simp; ring
  rw [hGamma] at htel
  have hSm : S (N - 1) θ * (2 * Real.sin (θ / 2)) =
      Real.cos (θ / 2) - Real.cos (N * θ - θ / 2) := by
    dsimp only [S]
    exact S_formula_z4h7 hN θ
  rw [Real.cos_sub, hcosN, hsinN] at hSm
  have hSval : S (N - 1) θ = s ^ 2 * (Real.cos (θ / 2) / Real.sin (θ / 2)) - s * c := by
    field_simp; linear_combination hSm / 2
  have hg : θ - cert N θ =
      (1 / (N : ℝ) ^ 2) * ∑ k ∈ Finset.range N,
        (θ - 2 * Real.pi * k / N) * A N (θ - 2 * Real.pi * k / N)
        + (2 / N) * S (N - 1) θ := by
    dsimp only [cert]
    exact g_formula_z4h7 hN θ
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, hSval] at hg
  have hsum_def : ∑ k ∈ Finset.range N, a k / Real.sin (a k) ^ 2 >
      N * (c / s) + -π * (Real.cos (θ / 2) / Real.sin (θ / 2)) / (π / N) := htel
  have hdiv : -π * (Real.cos (θ / 2) / Real.sin (θ / 2)) / (π / N) =
      -(N * (Real.cos (θ / 2) / Real.sin (θ / 2))) := by field_simp
  rw [hdiv] at hsum_def
  have hs2 : 0 < 2 * s ^ 2 / (N : ℝ) ^ 2 := by positivity
  have key := mul_lt_mul_of_pos_left hsum_def hs2
  have hfin : 2 * s ^ 2 / (N : ℝ) ^ 2 * (N * (c / s) + -(N * (Real.cos (θ / 2) /
      Real.sin (θ / 2)))) + 2 / N * (s ^ 2 * (Real.cos (θ / 2) / Real.sin (θ / 2)) - s * c) = 0 := by
    field_simp; ring
  have hgap : θ - cert N θ = 2 * s ^ 2 / (N : ℝ) ^ 2 * ∑ k ∈ Finset.range N, a k / Real.sin (a k) ^ 2 +
      2 / N * (s ^ 2 * (Real.cos (θ / 2) / Real.sin (θ / 2)) - s * c) := by
    rw [hg]; ring
  linarith

private theorem cert_le_z4h7 {N : ℕ} (hN : N ≠ 0) {θ : ℝ} (h0 : 0 ≤ θ) (h1 : θ < 2 * π) :
    ((1 / (N : ℝ) ^ 2) * ∑ k ∈ Finset.range N,
        (2 * Real.pi * k / N) *
          ((N : ℝ) + 2 * ∑ j ∈ Finset.range N,
        ((N : ℝ) - ((j : ℝ) + 1)) * Real.cos (((j : ℝ) + 1) * (θ - 2 * Real.pi * k / N))) -
      (2 / N) * (∑ j ∈ Finset.range (N - 1), Real.sin (((j : ℝ) + 1) * θ))) ≤ θ := by
  by_cases hs : Real.sin (N * θ / 2) = 0
  · exact (cert_eq_node_z4h7 hN h0 h1 hs).le
  · exact (cert_lt_offnode_z4h7 hN h0 h1 hs).le

private theorem sum_range_shift_z4h7 (n : ℕ) (f : ℕ → ℝ) :
    (∑ j ∈ Finset.range n, f (j + 1)) = ∑ k ∈ Finset.Icc (1 : ℕ) n, f k := by
  refine Finset.sum_nbij' (fun j => j + 1) (fun k => k - 1) ?_ ?_ ?_ ?_ ?_
  · intro j hj
    simp only [Finset.mem_range, Finset.mem_Icc] at hj ⊢
    omega
  · intro k hk
    simp only [Finset.mem_range, Finset.mem_Icc] at hk ⊢
    omega
  · intro j hj
    simp only [Finset.mem_range] at hj
    omega
  · intro k hk
    simp only [Finset.mem_Icc] at hk
    omega
  · intro j hj
    rfl

private theorem K_re_eq_z4h7 (H : ℕ) (u : ℝ) :
    (∑ m ∈ Finset.Icc (-(H : ℤ)) H,
      ((1 - |(m : ℝ)| / ((H : ℝ) + 1) : ℝ) : ℂ) * eC ((m : ℝ) * u)).re
      = 1 + 2 * ∑ j ∈ Finset.Icc (1 : ℕ) H,
          (1 - (j : ℝ) / ((H : ℝ) + 1)) * Real.cos (2 * Real.pi * (j : ℝ) * u) := by
  let f : ℤ → ℂ := fun m =>
    ((1 - |(m : ℝ)| / ((H : ℝ) + 1) : ℝ) : ℂ) * eC ((m : ℝ) * u)
  change (∑ m ∈ Finset.Icc (-(H : ℤ)) H, f m).re = _
  rw [sum_Icc_symm_z4h7 H f, Complex.add_re, Complex.re_sum]
  have h0 : (f 0).re = 1 := by
    dsimp only [f]
    have hc : ((1 - |((0 : ℤ) : ℝ)| / ((H : ℝ) + 1) : ℝ) : ℂ) = 1 := by norm_num
    rw [hc]
    have he0 : eC (((0 : ℤ) : ℝ) * u) = 1 := by
      rw [show ((0 : ℤ) : ℝ) * u = 0 by ring]
      simp [eC]
    rw [he0, one_mul]
    simp
  rw [h0]
  have hp : ∀ j ∈ Finset.Icc (1 : ℕ) H,
      (f (j : ℤ) + f (-(j : ℤ))).re =
        2 * ((1 - (j : ℝ) / ((H : ℝ) + 1)) * Real.cos (2 * Real.pi * (j : ℝ) * u)) := by
    intro j hj
    rw [Complex.add_re]
    dsimp only [f]
    have hjR : ((j : ℤ) : ℝ) = (j : ℝ) := by push_cast; ring
    have hjnegR : ((-(j : ℤ) : ℤ) : ℝ) = -(j : ℝ) := by push_cast; ring
    rw [hjR, hjnegR]
    have hj0 : (0 : ℝ) ≤ (j : ℝ) := by exact_mod_cast (Nat.zero_le j)
    rw [abs_of_nonneg hj0, abs_neg, abs_of_nonneg hj0]
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, re_eC_z4h7,
      zero_mul, sub_zero]
    have harg : 2 * Real.pi * (-(j : ℝ) * u) = -(2 * Real.pi * (j : ℝ) * u) := by ring
    rw [harg, Real.cos_neg]
    push_cast
    ring
  rw [Finset.sum_congr rfl hp, Finset.mul_sum]

private theorem A_eq_N_mul_K_z4h7 (H : ℕ) (hH : 1 ≤ H) (u : ℝ) :
    (((H + 1 : ℕ) : ℝ) + 2 * ∑ j ∈ Finset.range (H + 1),
        (((H + 1 : ℕ) : ℝ) - ((j : ℝ) + 1)) *
          Real.cos (((j : ℝ) + 1) * (2 * Real.pi * u)))
      = ((H : ℝ) + 1) *
          (1 + 2 * ∑ j ∈ Finset.Icc (1 : ℕ) H,
            (1 - (j : ℝ) / ((H : ℝ) + 1)) * Real.cos (2 * Real.pi * (j : ℝ) * u)) := by
  have hNcast : ((H + 1 : ℕ) : ℝ) = (H : ℝ) + 1 := by push_cast; ring
  rw [hNcast]
  have hshift := sum_range_shift_z4h7 (H + 1)
      (fun k : ℕ => (((H : ℝ) + 1) - (k : ℝ)) * Real.cos (2 * Real.pi * (k : ℝ) * u))
  have hrewrite : (∑ j ∈ Finset.range (H + 1),
        (((H : ℝ) + 1) - ((j : ℝ) + 1)) *
          Real.cos (((j : ℝ) + 1) * (2 * Real.pi * u)))
      = ∑ j ∈ Finset.range (H + 1),
          (((H : ℝ) + 1) - ((j + 1 : ℕ) : ℝ)) *
            Real.cos (2 * Real.pi * ((j + 1 : ℕ) : ℝ) * u) := by
    refine Finset.sum_congr rfl (fun j hj => ?_)
    push_cast
    ring
  rw [hrewrite, hshift, Finset.sum_Icc_succ_top (by omega : (1 : ℕ) ≤ H + 1)]
  have hlast : (((H : ℝ) + 1) - ((H + 1 : ℕ) : ℝ)) *
      Real.cos (2 * Real.pi * ((H + 1 : ℕ) : ℝ) * u) = 0 := by
    push_cast
    ring
  rw [hlast, add_zero]
  have hsum_eq : (∑ j ∈ Finset.Icc (1 : ℕ) H,
      (((H : ℝ) + 1) - (j : ℝ)) * Real.cos (2 * Real.pi * (j : ℝ) * u))
      = ((H : ℝ) + 1) * (∑ j ∈ Finset.Icc (1 : ℕ) H,
          (1 - (j : ℝ) / ((H : ℝ) + 1)) * Real.cos (2 * Real.pi * (j : ℝ) * u)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun j hj => ?_)
    have hNp : (H : ℝ) + 1 ≠ 0 := by positivity
    field_simp
  rw [hsum_eq]
  ring

private theorem D_sin_z4h7 (n : ℕ) (θ : ℝ) :
    (1 + 2 * ∑ j ∈ Finset.range n, Real.cos (((j : ℝ) + 1) * θ)) * Real.sin θ =
      Real.sin ((n : ℝ) * θ) + Real.sin (((n : ℝ) + 1) * θ) := by
  induction n with
  | zero => simp
  | succ n ih =>
      have hD : (1 + 2 * ∑ j ∈ Finset.range (n + 1), Real.cos (((j : ℝ) + 1) * θ)) =
          (1 + 2 * ∑ j ∈ Finset.range n, Real.cos (((j : ℝ) + 1) * θ)) +
            2 * Real.cos (((n : ℝ) + 1) * θ) := by
        rw [Finset.sum_range_succ]
        ring
      have e1 : 2 * Real.cos (((n : ℝ) + 1) * θ) * Real.sin θ =
          Real.sin ((((n : ℝ) + 1) * θ) + θ) -
            Real.sin ((((n : ℝ) + 1) * θ) - θ) := by
        rw [Real.sin_add, Real.sin_sub]
        ring
      rw [hD, add_mul, ih, e1]
      have hc1 : ((n : ℝ) + 1) * θ = ((n + 1 : ℕ) : ℝ) * θ := by push_cast; ring
      have hc2 : (((n : ℝ) + 1) * θ) - θ = (n : ℝ) * θ := by ring
      have hc3 : (((n : ℝ) + 1) * θ) + θ = (((n + 1 : ℕ) : ℝ) + 1) * θ := by
        push_cast; ring
      rw [hc2, hc3, hc1]
      ring

private theorem A_mul_sin_z4h7 (n : ℕ) (hn : 1 ≤ n) (θ : ℝ) :
    (((n : ℝ) + 2 * ∑ j ∈ Finset.range n,
        ((n : ℝ) - ((j : ℝ) + 1)) * Real.cos (((j : ℝ) + 1) * θ))) * Real.sin θ
      = 2 * (∑ j ∈ Finset.range (n - 1), Real.sin (((j : ℝ) + 1) * θ)) +
          Real.sin ((n : ℝ) * θ) := by
  induction n with
  | zero => omega
  | succ n ih =>
      by_cases hn0 : n = 0
      · subst n
        have hA1 : (((1 : ℕ) : ℝ) + 2 * ∑ j ∈ Finset.range 1,
            (((1 : ℕ) : ℝ) - ((j : ℝ) + 1)) * Real.cos (((j : ℝ) + 1) * θ)) = 1 := by
          simp
        rw [hA1]
        simp
      · have hn1 : 1 ≤ n := by omega
        have hsub1 : n + 1 - 1 = n := by omega
        rw [A_succ_z4h7, add_mul, ih hn1, D_sin_z4h7, hsub1]
        have hSsucc : (∑ j ∈ Finset.range n, Real.sin (((j : ℝ) + 1) * θ)) =
            (∑ j ∈ Finset.range (n - 1), Real.sin (((j : ℝ) + 1) * θ)) +
              Real.sin ((n : ℝ) * θ) := by
          have hcast : ((n - 1 : ℕ) : ℝ) + 1 = (n : ℝ) := by
            rw [Nat.cast_sub hn1]
            push_cast
            ring
          calc (∑ j ∈ Finset.range n, Real.sin (((j : ℝ) + 1) * θ))
              = ∑ j ∈ Finset.range ((n - 1) + 1),
                  Real.sin (((j : ℝ) + 1) * θ) := by
                  rw [Nat.sub_add_cancel hn1]
            _ = (∑ j ∈ Finset.range (n - 1), Real.sin (((j : ℝ) + 1) * θ)) +
                  Real.sin ((((n - 1 : ℕ) : ℝ) + 1) * θ) := by
                  rw [Finset.sum_range_succ]
            _ = (∑ j ∈ Finset.range (n - 1), Real.sin (((j : ℝ) + 1) * θ)) +
                  Real.sin ((n : ℝ) * θ) := by
                  rw [hcast]
        rw [hSsucc]
        push_cast
        ring

private theorem S_eq_K_z4h7 (H : ℕ) (hH : 1 ≤ H) (t : ℝ) :
    2 * (∑ j ∈ Finset.range H, Real.sin (((j : ℝ) + 1) * (2 * Real.pi * t)))
      = ((H : ℝ) + 1) *
          (1 + 2 * ∑ j ∈ Finset.Icc (1 : ℕ) H,
            (1 - (j : ℝ) / ((H : ℝ) + 1)) * Real.cos (2 * Real.pi * (j : ℝ) * t)) *
          Real.sin (2 * Real.pi * t) -
        Real.sin (2 * Real.pi * ((H : ℝ) + 1) * t) := by
  have hNcast : ((H + 1 : ℕ) : ℝ) = (H : ℝ) + 1 := by push_cast; ring
  have hsin := A_mul_sin_z4h7 (H + 1) (by omega) (2 * Real.pi * t)
  rw [show H + 1 - 1 = H by omega] at hsin
  rw [A_eq_N_mul_K_z4h7 H hH t, hNcast] at hsin
  have harg : ((H : ℝ) + 1) * (2 * Real.pi * t) =
      2 * Real.pi * ((H : ℝ) + 1) * t := by ring
  rw [harg] at hsin
  rw [hsin]
  ring

private theorem sum_K_shift_z4h7 (H : ℕ) (hH : 1 ≤ H) (t : ℝ) :
    (∑ k ∈ Finset.range (H + 1),
      (1 + 2 * ∑ j ∈ Finset.Icc (1 : ℕ) H,
        (1 - (j : ℝ) / ((H : ℝ) + 1)) *
          Real.cos (2 * Real.pi * (j : ℝ) * (t - (k : ℝ) / ((H : ℝ) + 1)))))
      = ((H : ℝ) + 1) := by
  set Nn : ℕ := H + 1 with hNndef
  have hNcast : (Nn : ℝ) = (H : ℝ) + 1 := by rw [hNndef]; push_cast; ring
  have hN : Nn ≠ 0 := by omega
  have hmemH : ∀ j ∈ Finset.Icc (1 : ℕ) H, j < Nn := by
    intro j hj
    have := Finset.mem_Icc.mp hj
    omega
  have hinner : ∀ k ∈ Finset.range Nn,
      (1 + 2 * ∑ j ∈ Finset.Icc (1 : ℕ) H,
        (1 - (j : ℝ) / ((H : ℝ) + 1)) *
          Real.cos (2 * Real.pi * (j : ℝ) * (t - (k : ℝ) / ((H : ℝ) + 1))))
      = 1 + 2 * ∑ j ∈ Finset.Icc (1 : ℕ) H,
          (1 - (j : ℝ) / ((H : ℝ) + 1)) *
            Real.cos ((j : ℝ) * (2 * Real.pi * t - 2 * Real.pi * (k : ℝ) / Nn)) := by
    intro k hk
    congr 1
    congr 1
    refine Finset.sum_congr rfl (fun j hj => ?_)
    have harg : 2 * Real.pi * (j : ℝ) * (t - (k : ℝ) / ((H : ℝ) + 1)) =
        (j : ℝ) * (2 * Real.pi * t - 2 * Real.pi * (k : ℝ) / Nn) := by
      rw [hNcast]
      field_simp
    rw [harg]
  rw [Finset.sum_congr rfl hinner, Finset.sum_add_distrib, Finset.sum_const,
    Finset.card_range, nsmul_eq_mul]
  have hzero : (∑ k ∈ Finset.range Nn,
      2 * ∑ j ∈ Finset.Icc (1 : ℕ) H,
        (1 - (j : ℝ) / ((H : ℝ) + 1)) *
          Real.cos ((j : ℝ) * (2 * Real.pi * t - 2 * Real.pi * (k : ℝ) / Nn))) = 0 := by
    rw [← Finset.mul_sum, Finset.sum_comm]
    have hz : ∀ j ∈ Finset.Icc (1 : ℕ) H,
        (1 - (j : ℝ) / ((H : ℝ) + 1)) *
          (∑ k ∈ Finset.range Nn,
            Real.cos ((j : ℝ) * (2 * Real.pi * t - 2 * Real.pi * (k : ℝ) / Nn))) = 0 := by
      intro j hj
      have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
      have hcs := cos_nodes_sum_z4h7 (N := Nn) (j := j) hN hj1 (hmemH j hj) (2 * Real.pi * t)
      rw [hcs, mul_zero]
    have hz' : ∀ j ∈ Finset.Icc (1 : ℕ) H,
        (∑ k ∈ Finset.range Nn,
          (1 - (j : ℝ) / ((H : ℝ) + 1)) *
            Real.cos ((j : ℝ) * (2 * Real.pi * t - 2 * Real.pi * (k : ℝ) / Nn))) = 0 := by
      intro j hj
      rw [← Finset.mul_sum]
      exact hz j hj
    rw [Finset.sum_eq_zero hz', mul_zero]
  rw [hzero, add_zero]
  have hNncast : (Nn : ℝ) * 1 = (H : ℝ) + 1 := by rw [hNcast]; ring
  exact hNncast

private theorem E_eq_K_form_z4h7 (H : ℕ) (t : ℝ) :
    ((1 / ((H : ℝ) + 1)) *
          ∑ k ∈ Finset.Icc (1 : ℕ) H,
            ((k : ℝ) / ((H : ℝ) + 1) - 1 / 2) *
              (∑ m ∈ Finset.Icc (-(H : ℤ)) H,
                ((1 - |(m : ℝ)| / ((H : ℝ) + 1) : ℝ) : ℂ) *
                  eC ((m : ℝ) * (t - (k : ℝ) / ((H : ℝ) + 1)))).re
        + 1 / (2 * Real.pi * ((H : ℝ) + 1)) *
            Real.sin (2 * Real.pi * ((H : ℝ) + 1) * t)
        - 1 / (2 * Real.pi) *
            (∑ m ∈ Finset.Icc (-(H : ℤ)) H,
                ((1 - |(m : ℝ)| / ((H : ℝ) + 1) : ℝ) : ℂ) *
                  eC ((m : ℝ) * t)).re *
              Real.sin (2 * Real.pi * t))
      = (1 / ((H : ℝ) + 1)) *
          ∑ k ∈ Finset.Icc (1 : ℕ) H,
            ((k : ℝ) / ((H : ℝ) + 1) - 1 / 2) *
              (1 + 2 * ∑ j ∈ Finset.Icc (1 : ℕ) H,
                (1 - (j : ℝ) / ((H : ℝ) + 1)) *
                  Real.cos (2 * Real.pi * (j : ℝ) * (t - (k : ℝ) / ((H : ℝ) + 1))))
        + 1 / (2 * Real.pi * ((H : ℝ) + 1)) *
            Real.sin (2 * Real.pi * ((H : ℝ) + 1) * t)
        - 1 / (2 * Real.pi) *
            (1 + 2 * ∑ j ∈ Finset.Icc (1 : ℕ) H,
                (1 - (j : ℝ) / ((H : ℝ) + 1)) *
                  Real.cos (2 * Real.pi * (j : ℝ) * t)) *
              Real.sin (2 * Real.pi * t) := by
  simp_rw [K_re_eq_z4h7 H]

private theorem K_periodic_z4h7 (H : ℕ) (t : ℝ) (n : ℤ) :
    1 + 2 * ∑ j ∈ Finset.Icc (1 : ℕ) H,
        (1 - (j : ℝ) / ((H : ℝ) + 1)) *
          Real.cos (2 * Real.pi * (j : ℝ) * (t + (n : ℝ))) =
      1 + 2 * ∑ j ∈ Finset.Icc (1 : ℕ) H,
        (1 - (j : ℝ) / ((H : ℝ) + 1)) *
          Real.cos (2 * Real.pi * (j : ℝ) * t) := by
  congr 1
  congr 1
  refine Finset.sum_congr rfl (fun j hj => ?_)
  congr 1
  have harg : 2 * Real.pi * (j : ℝ) * (t + (n : ℝ)) =
      2 * Real.pi * (j : ℝ) * t + (((j : ℤ) * n : ℤ) : ℝ) * (2 * Real.pi) := by
    push_cast
    ring
  rw [harg, Real.cos_add_int_mul_two_pi]

private theorem K_even_z4h7 (H : ℕ) (t : ℝ) :
    1 + 2 * ∑ j ∈ Finset.Icc (1 : ℕ) H,
        (1 - (j : ℝ) / ((H : ℝ) + 1)) *
          Real.cos (2 * Real.pi * (j : ℝ) * (-t)) =
      1 + 2 * ∑ j ∈ Finset.Icc (1 : ℕ) H,
        (1 - (j : ℝ) / ((H : ℝ) + 1)) *
          Real.cos (2 * Real.pi * (j : ℝ) * t) := by
  congr 1
  congr 1
  refine Finset.sum_congr rfl (fun j hj => ?_)
  congr 1
  rw [show 2 * Real.pi * (j : ℝ) * (-t) =
      -(2 * Real.pi * (j : ℝ) * t) by ring, Real.cos_neg]

private theorem sum_Icc_reflect_H_z4h7 (H : ℕ) (f : ℕ → ℝ) :
    (∑ k ∈ Finset.Icc (1 : ℕ) H, f (H + 1 - k)) =
      ∑ k ∈ Finset.Icc (1 : ℕ) H, f k := by
  refine Finset.sum_nbij' (fun k => H + 1 - k) (fun j => H + 1 - j) ?_ ?_ ?_ ?_ ?_
  · intro k hk
    simp only [Finset.mem_Icc] at hk ⊢
    omega
  · intro j hj
    simp only [Finset.mem_Icc] at hj ⊢
    omega
  · intro k hk
    simp only [Finset.mem_Icc] at hk
    omega
  · intro j hj
    simp only [Finset.mem_Icc] at hj
    omega
  · intro k hk
    rfl

private theorem EK_periodic_z4h7 (H : ℕ) (t : ℝ) (n : ℤ) :
    ((1 / ((H : ℝ) + 1)) *
          ∑ k ∈ Finset.Icc (1 : ℕ) H,
            ((k : ℝ) / ((H : ℝ) + 1) - 1 / 2) *
              (1 + 2 * ∑ j ∈ Finset.Icc (1 : ℕ) H,
                (1 - (j : ℝ) / ((H : ℝ) + 1)) *
                  Real.cos (2 * Real.pi * (j : ℝ) *
                    (t + (n : ℝ) - (k : ℝ) / ((H : ℝ) + 1))))
        + 1 / (2 * Real.pi * ((H : ℝ) + 1)) *
            Real.sin (2 * Real.pi * ((H : ℝ) + 1) * (t + (n : ℝ)))
        - 1 / (2 * Real.pi) *
            (1 + 2 * ∑ j ∈ Finset.Icc (1 : ℕ) H,
                (1 - (j : ℝ) / ((H : ℝ) + 1)) *
                  Real.cos (2 * Real.pi * (j : ℝ) * (t + (n : ℝ)))) *
              Real.sin (2 * Real.pi * (t + (n : ℝ))))
      = ((1 / ((H : ℝ) + 1)) *
          ∑ k ∈ Finset.Icc (1 : ℕ) H,
            ((k : ℝ) / ((H : ℝ) + 1) - 1 / 2) *
              (1 + 2 * ∑ j ∈ Finset.Icc (1 : ℕ) H,
                (1 - (j : ℝ) / ((H : ℝ) + 1)) *
                  Real.cos (2 * Real.pi * (j : ℝ) *
                    (t - (k : ℝ) / ((H : ℝ) + 1))))
        + 1 / (2 * Real.pi * ((H : ℝ) + 1)) *
            Real.sin (2 * Real.pi * ((H : ℝ) + 1) * t)
        - 1 / (2 * Real.pi) *
            (1 + 2 * ∑ j ∈ Finset.Icc (1 : ℕ) H,
                (1 - (j : ℝ) / ((H : ℝ) + 1)) *
                  Real.cos (2 * Real.pi * (j : ℝ) * t)) *
              Real.sin (2 * Real.pi * t)) := by
  let Kf : ℝ → ℝ := fun u => 1 + 2 * ∑ j ∈ Finset.Icc (1 : ℕ) H,
        (1 - (j : ℝ) / ((H : ℝ) + 1)) * Real.cos (2 * Real.pi * (j : ℝ) * u)
  change ((1 / ((H : ℝ) + 1)) *
          ∑ k ∈ Finset.Icc (1 : ℕ) H,
            ((k : ℝ) / ((H : ℝ) + 1) - 1 / 2) *
              Kf (t + (n : ℝ) - (k : ℝ) / ((H : ℝ) + 1))
        + 1 / (2 * Real.pi * ((H : ℝ) + 1)) *
            Real.sin (2 * Real.pi * ((H : ℝ) + 1) * (t + (n : ℝ)))
        - 1 / (2 * Real.pi) * Kf (t + (n : ℝ)) *
              Real.sin (2 * Real.pi * (t + (n : ℝ))))
      = ((1 / ((H : ℝ) + 1)) *
          ∑ k ∈ Finset.Icc (1 : ℕ) H,
            ((k : ℝ) / ((H : ℝ) + 1) - 1 / 2) *
              Kf (t - (k : ℝ) / ((H : ℝ) + 1))
        + 1 / (2 * Real.pi * ((H : ℝ) + 1)) *
            Real.sin (2 * Real.pi * ((H : ℝ) + 1) * t)
        - 1 / (2 * Real.pi) * Kf t * Real.sin (2 * Real.pi * t))
  have hsum : (∑ k ∈ Finset.Icc (1 : ℕ) H,
        ((k : ℝ) / ((H : ℝ) + 1) - 1 / 2) *
          Kf (t + (n : ℝ) - (k : ℝ) / ((H : ℝ) + 1)))
      = ∑ k ∈ Finset.Icc (1 : ℕ) H,
        ((k : ℝ) / ((H : ℝ) + 1) - 1 / 2) *
          Kf (t - (k : ℝ) / ((H : ℝ) + 1)) := by
    refine Finset.sum_congr rfl (fun k hk => ?_)
    congr 1
    have harg : t + (n : ℝ) - (k : ℝ) / ((H : ℝ) + 1)
        = (t - (k : ℝ) / ((H : ℝ) + 1)) + (n : ℝ) := by ring
    rw [harg]
    exact K_periodic_z4h7 H (t - (k : ℝ) / ((H : ℝ) + 1)) n
  have hKtop : Kf (t + (n : ℝ)) = Kf t := K_periodic_z4h7 H t n
  have hsinN : Real.sin (2 * Real.pi * ((H : ℝ) + 1) * (t + (n : ℝ)))
      = Real.sin (2 * Real.pi * ((H : ℝ) + 1) * t) := by
    have harg : 2 * Real.pi * ((H : ℝ) + 1) * (t + (n : ℝ))
        = 2 * Real.pi * ((H : ℝ) + 1) * t +
            ((((H + 1 : ℕ) : ℤ) * n : ℤ) : ℝ) * (2 * Real.pi) := by
      push_cast
      ring
    rw [harg, Real.sin_add_int_mul_two_pi]
  have hsin : Real.sin (2 * Real.pi * (t + (n : ℝ)))
      = Real.sin (2 * Real.pi * t) := by
    have harg : 2 * Real.pi * (t + (n : ℝ)) =
        2 * Real.pi * t + (n : ℝ) * (2 * Real.pi) := by ring
    rw [harg]
    exact Real.sin_add_int_mul_two_pi (2 * Real.pi * t) n
  rw [hsum, hKtop, hsinN, hsin]

private theorem EK_odd_z4h7 (H : ℕ) (t : ℝ) :
    ((1 / ((H : ℝ) + 1)) *
          ∑ k ∈ Finset.Icc (1 : ℕ) H,
            ((k : ℝ) / ((H : ℝ) + 1) - 1 / 2) *
              (1 + 2 * ∑ j ∈ Finset.Icc (1 : ℕ) H,
                (1 - (j : ℝ) / ((H : ℝ) + 1)) *
                  Real.cos (2 * Real.pi * (j : ℝ) *
                    (-t - (k : ℝ) / ((H : ℝ) + 1))))
        + 1 / (2 * Real.pi * ((H : ℝ) + 1)) *
            Real.sin (2 * Real.pi * ((H : ℝ) + 1) * (-t))
        - 1 / (2 * Real.pi) *
            (1 + 2 * ∑ j ∈ Finset.Icc (1 : ℕ) H,
                (1 - (j : ℝ) / ((H : ℝ) + 1)) *
                  Real.cos (2 * Real.pi * (j : ℝ) * (-t))) *
              Real.sin (2 * Real.pi * (-t)))
      = - ((1 / ((H : ℝ) + 1)) *
          ∑ k ∈ Finset.Icc (1 : ℕ) H,
            ((k : ℝ) / ((H : ℝ) + 1) - 1 / 2) *
              (1 + 2 * ∑ j ∈ Finset.Icc (1 : ℕ) H,
                (1 - (j : ℝ) / ((H : ℝ) + 1)) *
                  Real.cos (2 * Real.pi * (j : ℝ) *
                    (t - (k : ℝ) / ((H : ℝ) + 1))))
        + 1 / (2 * Real.pi * ((H : ℝ) + 1)) *
            Real.sin (2 * Real.pi * ((H : ℝ) + 1) * t)
        - 1 / (2 * Real.pi) *
            (1 + 2 * ∑ j ∈ Finset.Icc (1 : ℕ) H,
                (1 - (j : ℝ) / ((H : ℝ) + 1)) *
                  Real.cos (2 * Real.pi * (j : ℝ) * t)) *
              Real.sin (2 * Real.pi * t)) := by
  let Kf : ℝ → ℝ := fun u => 1 + 2 * ∑ j ∈ Finset.Icc (1 : ℕ) H,
        (1 - (j : ℝ) / ((H : ℝ) + 1)) * Real.cos (2 * Real.pi * (j : ℝ) * u)
  change ((1 / ((H : ℝ) + 1)) *
          ∑ k ∈ Finset.Icc (1 : ℕ) H,
            ((k : ℝ) / ((H : ℝ) + 1) - 1 / 2) *
              Kf (-t - (k : ℝ) / ((H : ℝ) + 1))
        + 1 / (2 * Real.pi * ((H : ℝ) + 1)) *
            Real.sin (2 * Real.pi * ((H : ℝ) + 1) * (-t))
        - 1 / (2 * Real.pi) * Kf (-t) * Real.sin (2 * Real.pi * (-t)))
      = - ((1 / ((H : ℝ) + 1)) *
          ∑ k ∈ Finset.Icc (1 : ℕ) H,
            ((k : ℝ) / ((H : ℝ) + 1) - 1 / 2) *
              Kf (t - (k : ℝ) / ((H : ℝ) + 1))
        + 1 / (2 * Real.pi * ((H : ℝ) + 1)) *
            Real.sin (2 * Real.pi * ((H : ℝ) + 1) * t)
        - 1 / (2 * Real.pi) * Kf t * Real.sin (2 * Real.pi * t))
  have hNne : (H : ℝ) + 1 ≠ 0 := by positivity
  have hsum_odd : (∑ k ∈ Finset.Icc (1 : ℕ) H,
        ((k : ℝ) / ((H : ℝ) + 1) - 1 / 2) *
          Kf (-t - (k : ℝ) / ((H : ℝ) + 1)))
      = - (∑ k ∈ Finset.Icc (1 : ℕ) H,
        ((k : ℝ) / ((H : ℝ) + 1) - 1 / 2) *
          Kf (t - (k : ℝ) / ((H : ℝ) + 1))) := by
    have hterm : ∀ k ∈ Finset.Icc (1 : ℕ) H,
        ((k : ℝ) / ((H : ℝ) + 1) - 1 / 2) *
          Kf (-t - (k : ℝ) / ((H : ℝ) + 1))
        = - (((((H + 1 - k : ℕ) : ℝ) / ((H : ℝ) + 1) - 1 / 2) *
          Kf (t - (((H + 1 - k : ℕ) : ℝ) / ((H : ℝ) + 1))))) := by
      intro k hk
      have hkI := Finset.mem_Icc.mp hk
      have hkle : k ≤ H + 1 := by omega
      have hsub : ((H + 1 - k : ℕ) : ℝ) = (H : ℝ) + 1 - (k : ℝ) := by
        rw [Nat.cast_sub hkle]
        push_cast
        ring
      have hK : Kf (-t - (k : ℝ) / ((H : ℝ) + 1))
          = Kf (t - (((H + 1 - k : ℕ) : ℝ) / ((H : ℝ) + 1))) := by
        have hstep1 : Kf (-t - (k : ℝ) / ((H : ℝ) + 1))
            = Kf (t + (k : ℝ) / ((H : ℝ) + 1)) := by
          have hargneg : -t - (k : ℝ) / ((H : ℝ) + 1)
              = -(t + (k : ℝ) / ((H : ℝ) + 1)) := by ring
          rw [hargneg]
          exact K_even_z4h7 H (t + (k : ℝ) / ((H : ℝ) + 1))
        rw [hstep1]
        have hper := K_periodic_z4h7 H
          (t - (((H + 1 - k : ℕ) : ℝ) / ((H : ℝ) + 1))) (1 : ℤ)
        have harg2 : t + (k : ℝ) / ((H : ℝ) + 1)
            = (t - (((H + 1 - k : ℕ) : ℝ) / ((H : ℝ) + 1))) + ((1 : ℤ) : ℝ) := by
          rw [hsub]
          norm_num
          field_simp
          ring
        rw [harg2]
        exact hper
      have hw : ((k : ℝ) / ((H : ℝ) + 1) - 1 / 2) =
          - (((((H + 1 - k : ℕ) : ℝ) / ((H : ℝ) + 1)) - 1 / 2)) := by
        rw [hsub]
        field_simp
        ring
      rw [hK, hw]
      ring
    rw [Finset.sum_congr rfl hterm, Finset.sum_neg_distrib]
    congr 1
    exact sum_Icc_reflect_H_z4h7 H
      (fun k : ℕ => ((k : ℝ) / ((H : ℝ) + 1) - 1 / 2) *
        Kf (t - (k : ℝ) / ((H : ℝ) + 1)))
  have hKneg : Kf (-t) = Kf t := K_even_z4h7 H t
  have hsinN : Real.sin (2 * Real.pi * ((H : ℝ) + 1) * (-t))
      = - Real.sin (2 * Real.pi * ((H : ℝ) + 1) * t) := by
    rw [show 2 * Real.pi * ((H : ℝ) + 1) * (-t)
        = -(2 * Real.pi * ((H : ℝ) + 1) * t) by ring, Real.sin_neg]
  have hsin : Real.sin (2 * Real.pi * (-t)) = - Real.sin (2 * Real.pi * t) := by
    rw [show 2 * Real.pi * (-t) = -(2 * Real.pi * t) by ring, Real.sin_neg]
  rw [hsum_odd, hKneg, hsinN, hsin]
  ring

private theorem K_zero_z4h7 (H : ℕ) :
    1 + 2 * ∑ j ∈ Finset.Icc (1 : ℕ) H,
        (1 - (j : ℝ) / ((H : ℝ) + 1)) * Real.cos (2 * Real.pi * (j : ℝ) * 0)
      = (H : ℝ) + 1 := by
  rw [vaaler_fejer_identity_z4h7 H 0]
  have hsum : (∑ k ∈ Finset.Icc (0 : ℕ) H, eC ((k : ℝ) * 0)) =
      ((H + 1 : ℕ) : ℂ) := by
    have h1 : ∀ k ∈ Finset.Icc (0 : ℕ) H, eC ((k : ℝ) * 0) = (1 : ℂ) := by
      intro k hk
      rw [mul_zero]
      simp [eC]
    rw [Finset.sum_congr rfl h1, Finset.sum_const, nsmul_eq_mul, mul_one]
    simp
  rw [hsum, Complex.norm_natCast]
  have hNne : (H : ℝ) + 1 ≠ 0 := by positivity
  push_cast
  field_simp

private theorem K_shift_sum_Icc_z4h7 (H : ℕ) (hH : 1 ≤ H) (t : ℝ) :
    (∑ k ∈ Finset.Icc (1 : ℕ) H,
      (1 + 2 * ∑ j ∈ Finset.Icc (1 : ℕ) H,
        (1 - (j : ℝ) / ((H : ℝ) + 1)) *
          Real.cos (2 * Real.pi * (j : ℝ) * (t - (k : ℝ) / ((H : ℝ) + 1)))))
      = ((H : ℝ) + 1) -
        (1 + 2 * ∑ j ∈ Finset.Icc (1 : ℕ) H,
          (1 - (j : ℝ) / ((H : ℝ) + 1)) *
            Real.cos (2 * Real.pi * (j : ℝ) * t)) := by
  have h := sum_K_shift_z4h7 H hH t
  rw [Finset.sum_range_succ'] at h
  have hf0 : (1 + 2 * ∑ j ∈ Finset.Icc (1 : ℕ) H,
        (1 - (j : ℝ) / ((H : ℝ) + 1)) *
          Real.cos (2 * Real.pi * (j : ℝ) *
            (t - ((0 : ℕ) : ℝ) / ((H : ℝ) + 1))))
      = 1 + 2 * ∑ j ∈ Finset.Icc (1 : ℕ) H,
        (1 - (j : ℝ) / ((H : ℝ) + 1)) *
          Real.cos (2 * Real.pi * (j : ℝ) * t) := by
    congr 1
    congr 1
    refine Finset.sum_congr rfl (fun j hj => ?_)
    congr 1
    ring
  rw [hf0] at h
  have hshift : (∑ j ∈ Finset.range H,
        (fun k : ℕ => 1 + 2 * ∑ i ∈ Finset.Icc (1 : ℕ) H,
          (1 - (i : ℝ) / ((H : ℝ) + 1)) *
            Real.cos (2 * Real.pi * (i : ℝ) *
              (t - (k : ℝ) / ((H : ℝ) + 1)))) (j + 1))
      = ∑ k ∈ Finset.Icc (1 : ℕ) H,
        (1 + 2 * ∑ j ∈ Finset.Icc (1 : ℕ) H,
          (1 - (j : ℝ) / ((H : ℝ) + 1)) *
            Real.cos (2 * Real.pi * (j : ℝ) *
              (t - (k : ℝ) / ((H : ℝ) + 1)))) := by
    exact sum_range_shift_z4h7 H
      (fun k : ℕ => 1 + 2 * ∑ j ∈ Finset.Icc (1 : ℕ) H,
        (1 - (j : ℝ) / ((H : ℝ) + 1)) *
          Real.cos (2 * Real.pi * (j : ℝ) *
            (t - (k : ℝ) / ((H : ℝ) + 1))))
  rw [hshift] at h
  linarith

private theorem cert_eq_EK_z4h7 (H : ℕ) (hH : 1 ≤ H) (t : ℝ) :
    ((1 / (((H : ℝ) + 1) ^ 2)) * ∑ k ∈ Finset.range (H + 1),
        (2 * Real.pi * k / ((H : ℝ) + 1)) *
          (((H : ℝ) + 1) + 2 * ∑ j ∈ Finset.range (H + 1),
            (((H : ℝ) + 1) - ((j : ℝ) + 1)) *
              Real.cos (((j : ℝ) + 1) *
                (2 * Real.pi * t - 2 * Real.pi * k / ((H : ℝ) + 1)))))
      - (2 / ((H : ℝ) + 1)) * (∑ j ∈ Finset.range H,
          Real.sin (((j : ℝ) + 1) * (2 * Real.pi * t)))
    = 2 * Real.pi *
        ((1 / ((H : ℝ) + 1)) *
          ∑ k ∈ Finset.Icc (1 : ℕ) H,
            ((k : ℝ) / ((H : ℝ) + 1) - 1 / 2) *
              (1 + 2 * ∑ j ∈ Finset.Icc (1 : ℕ) H,
                (1 - (j : ℝ) / ((H : ℝ) + 1)) *
                  Real.cos (2 * Real.pi * (j : ℝ) *
                    (t - (k : ℝ) / ((H : ℝ) + 1))))
        + 1 / (2 * Real.pi * ((H : ℝ) + 1)) *
            Real.sin (2 * Real.pi * ((H : ℝ) + 1) * t)
        - 1 / (2 * Real.pi) *
            (1 + 2 * ∑ j ∈ Finset.Icc (1 : ℕ) H,
                (1 - (j : ℝ) / ((H : ℝ) + 1)) *
                  Real.cos (2 * Real.pi * (j : ℝ) * t)) *
              Real.sin (2 * Real.pi * t))
      + Real.pi - Real.pi / ((H : ℝ) + 1) *
        (1 + 2 * ∑ j ∈ Finset.Icc (1 : ℕ) H,
          (1 - (j : ℝ) / ((H : ℝ) + 1)) *
            Real.cos (2 * Real.pi * (j : ℝ) * t)) := by
  let Kf : ℝ → ℝ := fun u => 1 + 2 * ∑ j ∈ Finset.Icc (1 : ℕ) H,
        (1 - (j : ℝ) / ((H : ℝ) + 1)) * Real.cos (2 * Real.pi * (j : ℝ) * u)
  change ((1 / (((H : ℝ) + 1) ^ 2)) * ∑ k ∈ Finset.range (H + 1),
        (2 * Real.pi * k / ((H : ℝ) + 1)) *
          (((H : ℝ) + 1) + 2 * ∑ j ∈ Finset.range (H + 1),
            (((H : ℝ) + 1) - ((j : ℝ) + 1)) *
              Real.cos (((j : ℝ) + 1) *
                (2 * Real.pi * t - 2 * Real.pi * k / ((H : ℝ) + 1)))))
      - (2 / ((H : ℝ) + 1)) * (∑ j ∈ Finset.range H,
          Real.sin (((j : ℝ) + 1) * (2 * Real.pi * t)))
    = 2 * Real.pi *
        ((1 / ((H : ℝ) + 1)) *
          ∑ k ∈ Finset.Icc (1 : ℕ) H,
            ((k : ℝ) / ((H : ℝ) + 1) - 1 / 2) *
              Kf (t - (k : ℝ) / ((H : ℝ) + 1))
        + 1 / (2 * Real.pi * ((H : ℝ) + 1)) *
            Real.sin (2 * Real.pi * ((H : ℝ) + 1) * t)
        - 1 / (2 * Real.pi) * Kf t * Real.sin (2 * Real.pi * t))
      + Real.pi - Real.pi / ((H : ℝ) + 1) * Kf t
  have hNpos : 0 < (H : ℝ) + 1 := by positivity
  have hNne : (H : ℝ) + 1 ≠ 0 := hNpos.ne'
  have hcast : ((H + 1 : ℕ) : ℝ) = (H : ℝ) + 1 := by push_cast; ring
  have hAeq : ∀ u : ℝ,
      (((H : ℝ) + 1) + 2 * ∑ j ∈ Finset.range (H + 1),
        (((H : ℝ) + 1) - ((j : ℝ) + 1)) *
          Real.cos (((j : ℝ) + 1) * (2 * Real.pi * u)))
      = ((H : ℝ) + 1) * Kf u := by
    intro u
    have h := A_eq_N_mul_K_z4h7 H hH u
    rw [hcast] at h
    exact h
  have hKk : ∀ k ∈ Finset.range (H + 1),
      (((H : ℝ) + 1) + 2 * ∑ j ∈ Finset.range (H + 1),
        (((H : ℝ) + 1) - ((j : ℝ) + 1)) *
          Real.cos (((j : ℝ) + 1) *
            (2 * Real.pi * t - 2 * Real.pi * k / ((H : ℝ) + 1))))
      = ((H : ℝ) + 1) * Kf (t - (k : ℝ) / ((H : ℝ) + 1)) := by
    intro k hk
    have harg : 2 * Real.pi * t - 2 * Real.pi * k / ((H : ℝ) + 1) =
        2 * Real.pi * (t - (k : ℝ) / ((H : ℝ) + 1)) := by ring
    rw [harg]
    exact hAeq (t - (k : ℝ) / ((H : ℝ) + 1))
  have hAsum : (1 / (((H : ℝ) + 1) ^ 2)) *
        ∑ k ∈ Finset.range (H + 1),
          (2 * Real.pi * k / ((H : ℝ) + 1)) *
            (((H : ℝ) + 1) + 2 * ∑ j ∈ Finset.range (H + 1),
              (((H : ℝ) + 1) - ((j : ℝ) + 1)) *
                Real.cos (((j : ℝ) + 1) *
                  (2 * Real.pi * t - 2 * Real.pi * k / ((H : ℝ) + 1))))
      = (2 * Real.pi / ((H : ℝ) + 1)) *
          ∑ k ∈ Finset.range (H + 1),
            ((k : ℝ) / ((H : ℝ) + 1)) *
              Kf (t - (k : ℝ) / ((H : ℝ) + 1)) := by
    rw [Finset.sum_congr rfl (fun k hk => by rw [hKk k hk])]
    simp only [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun k hk => ?_)
    field_simp
  have hrange2 : (∑ k ∈ Finset.range (H + 1),
        ((k : ℝ) / ((H : ℝ) + 1)) *
          Kf (t - (k : ℝ) / ((H : ℝ) + 1)))
      = ∑ k ∈ Finset.Icc (1 : ℕ) H,
        ((k : ℝ) / ((H : ℝ) + 1)) *
          Kf (t - (k : ℝ) / ((H : ℝ) + 1)) := by
    rw [Finset.sum_range_succ']
    have h0 : (((0 : ℕ) : ℝ) / ((H : ℝ) + 1)) *
          Kf (t - ((0 : ℕ) : ℝ) / ((H : ℝ) + 1)) = 0 := by ring
    rw [h0, add_zero]
    exact sum_range_shift_z4h7 H
      (fun k : ℕ => ((k : ℝ) / ((H : ℝ) + 1)) *
        Kf (t - (k : ℝ) / ((H : ℝ) + 1)))
  have hSterm : (2 / ((H : ℝ) + 1)) *
        (∑ j ∈ Finset.range H,
          Real.sin (((j : ℝ) + 1) * (2 * Real.pi * t)))
      = Kf t * Real.sin (2 * Real.pi * t) -
        1 / ((H : ℝ) + 1) *
          Real.sin (2 * Real.pi * ((H : ℝ) + 1) * t) := by
    have h2 : (2 / ((H : ℝ) + 1)) *
          (∑ j ∈ Finset.range H,
            Real.sin (((j : ℝ) + 1) * (2 * Real.pi * t)))
        = (1 / ((H : ℝ) + 1)) *
          (2 * (∑ j ∈ Finset.range H,
            Real.sin (((j : ℝ) + 1) * (2 * Real.pi * t)))) := by
      ring
    rw [h2, S_eq_K_z4h7 H hH t]
    change (1 / ((H : ℝ) + 1)) *
        (((H : ℝ) + 1) * Kf t * Real.sin (2 * Real.pi * t) -
          Real.sin (2 * Real.pi * ((H : ℝ) + 1) * t))
      = Kf t * Real.sin (2 * Real.pi * t) -
        1 / ((H : ℝ) + 1) * Real.sin (2 * Real.pi * ((H : ℝ) + 1) * t)
    set A := Kf t
    set B := Real.sin (2 * Real.pi * t)
    set C := Real.sin (2 * Real.pi * ((H : ℝ) + 1) * t)
    field_simp
  have hAminusB : (∑ k ∈ Finset.Icc (1 : ℕ) H,
        ((k : ℝ) / ((H : ℝ) + 1)) *
          Kf (t - (k : ℝ) / ((H : ℝ) + 1)))
      - (∑ k ∈ Finset.Icc (1 : ℕ) H,
        ((k : ℝ) / ((H : ℝ) + 1) - 1 / 2) *
          Kf (t - (k : ℝ) / ((H : ℝ) + 1)))
      = (1 / 2) * (∑ k ∈ Finset.Icc (1 : ℕ) H,
          Kf (t - (k : ℝ) / ((H : ℝ) + 1))) := by
    rw [← Finset.sum_sub_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun k hk => ?_)
    ring
  have hKsplit : (∑ k ∈ Finset.Icc (1 : ℕ) H,
        Kf (t - (k : ℝ) / ((H : ℝ) + 1)))
      = ((H : ℝ) + 1) - Kf t := by
    have h := sum_K_shift_z4h7 H hH t
    rw [Finset.sum_range_succ'] at h
    have hf0 : 1 + 2 * ∑ j ∈ Finset.Icc (1 : ℕ) H,
          (1 - (j : ℝ) / ((H : ℝ) + 1)) *
            Real.cos (2 * Real.pi * (j : ℝ) *
              (t - ((0 : ℕ) : ℝ) / ((H : ℝ) + 1)))
        = Kf t := by
      dsimp only [Kf]
      congr 1
      congr 1
      refine Finset.sum_congr rfl (fun j hj => ?_)
      congr 1
      ring
    rw [hf0] at h
    change (∑ j ∈ Finset.range H,
        Kf (t - ((j + 1 : ℕ) : ℝ) / ((H : ℝ) + 1))) + Kf t = (H : ℝ) + 1 at h
    have hshift : (∑ j ∈ Finset.range H,
        Kf (t - ((j + 1 : ℕ) : ℝ) / ((H : ℝ) + 1)))
        = ∑ k ∈ Finset.Icc (1 : ℕ) H,
          Kf (t - (k : ℝ) / ((H : ℝ) + 1)) := by
      exact sum_range_shift_z4h7 H
        (fun k : ℕ => Kf (t - (k : ℝ) / ((H : ℝ) + 1)))
    rw [hshift] at h
    linarith
  have hAeq' : (∑ k ∈ Finset.Icc (1 : ℕ) H,
        ((k : ℝ) / ((H : ℝ) + 1)) *
          Kf (t - (k : ℝ) / ((H : ℝ) + 1)))
      = (∑ k ∈ Finset.Icc (1 : ℕ) H,
          ((k : ℝ) / ((H : ℝ) + 1) - 1 / 2) *
            Kf (t - (k : ℝ) / ((H : ℝ) + 1)))
        + (1 / 2) * (((H : ℝ) + 1) - Kf t) := by
    linarith [hAminusB, hKsplit]
  rw [hAsum, hrange2, hSterm, hAeq']
  field_simp
  ring

private theorem vaaler_error_bound_sq_z4h7 (H : ℕ) (hH : 1 ≤ H) (t : ℝ) :
    ‖(((Int.fract t - 1 / 2 : ℝ)) : ℂ) -
        (((1 / ((H : ℝ) + 1)) *
            ∑ k ∈ Finset.Icc (1 : ℕ) H,
              ((k : ℝ) / ((H : ℝ) + 1) - 1 / 2) *
                (∑ m ∈ Finset.Icc (-(H : ℤ)) H,
                  ((1 - |(m : ℝ)| / ((H : ℝ) + 1) : ℝ) : ℂ) *
                    eC ((m : ℝ) * (t - (k : ℝ) / ((H : ℝ) + 1)))).re
          + 1 / (2 * Real.pi * ((H : ℝ) + 1)) *
              Real.sin (2 * Real.pi * ((H : ℝ) + 1) * t)
          - 1 / (2 * Real.pi) *
              (∑ m ∈ Finset.Icc (-(H : ℤ)) H,
                  ((1 - |(m : ℝ)| / ((H : ℝ) + 1) : ℝ) : ℂ) *
                    eC ((m : ℝ) * t)).re *
                Real.sin (2 * Real.pi * t) : ℝ) : ℂ)‖
      ≤ 1 / (2 * ((H : ℝ) + 1)) *
          (1 / ((H : ℝ) + 1) *
            ‖∑ k ∈ Finset.Icc (0 : ℕ) H, eC ((k : ℝ) * t)‖ ^ 2) := by
  set u : ℝ := Int.fract t with hu_def
  have hu0 : 0 ≤ u := by rw [hu_def]; exact Int.fract_nonneg t
  have hu1 : u < 1 := by rw [hu_def]; exact Int.fract_lt_one t
  have ht_eq : t = u + (⌊t⌋ : ℝ) := by
    rw [hu_def]
    linarith [Int.fract_add_floor t]
  rw [← vaaler_fejer_identity_z4h7 H t]
  rw [E_eq_K_form_z4h7 H t]
  have hEKtu := EK_periodic_z4h7 H u ⌊t⌋
  rw [← ht_eq] at hEKtu
  have hKtu := K_periodic_z4h7 H u ⌊t⌋
  rw [← ht_eq] at hKtu
  rw [hEKtu, hKtu]
  set E_u : ℝ :=
      ((1 / ((H : ℝ) + 1)) *
          ∑ k ∈ Finset.Icc (1 : ℕ) H,
            ((k : ℝ) / ((H : ℝ) + 1) - 1 / 2) *
              (1 + 2 * ∑ j ∈ Finset.Icc (1 : ℕ) H,
                (1 - (j : ℝ) / ((H : ℝ) + 1)) *
                  Real.cos (2 * Real.pi * (j : ℝ) * (u - (k : ℝ) / ((H : ℝ) + 1))))
        + 1 / (2 * Real.pi * ((H : ℝ) + 1)) *
            Real.sin (2 * Real.pi * ((H : ℝ) + 1) * u)
        - 1 / (2 * Real.pi) *
            (1 + 2 * ∑ j ∈ Finset.Icc (1 : ℕ) H,
                (1 - (j : ℝ) / ((H : ℝ) + 1)) *
                  Real.cos (2 * Real.pi * (j : ℝ) * u)) *
              Real.sin (2 * Real.pi * u))
    with hEu_def
  set K_u : ℝ :=
      1 + 2 * ∑ j ∈ Finset.Icc (1 : ℕ) H,
        (1 - (j : ℝ) / ((H : ℝ) + 1)) *
          Real.cos (2 * Real.pi * (j : ℝ) * u)
    with hKu_def
  have hnorm : ‖((u - 1 / 2 : ℝ) : ℂ) - ((E_u : ℝ) : ℂ)‖ = |u - 1 / 2 - E_u| := by
    rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
  rw [hnorm]
  have hNpos : 0 < (H : ℝ) + 1 := by positivity
  have hNne : (H : ℝ) + 1 ≠ 0 := hNpos.ne'
  have hcert_u := cert_eq_EK_z4h7 H hH u
  rw [← hEu_def, ← hKu_def] at hcert_u
  have hcle := cert_le_z4h7 (N := H + 1) (by omega)
      (θ := 2 * Real.pi * u) (by positivity) (by
        have h := mul_lt_mul_of_pos_left hu1 (show 0 < 2 * Real.pi by positivity)
        linarith)
  rw [show ((H + 1 : ℕ) : ℝ) = (H : ℝ) + 1 by push_cast; ring,
      show H + 1 - 1 = H by omega] at hcle
  rw [hcert_u] at hcle
  have hpos : 0 < 2 * Real.pi := by positivity
  have hlow : -(1 / (2 * ((H : ℝ) + 1)) * K_u) ≤ u - 1 / 2 - E_u := by
    have hmul : 0 ≤ 2 * Real.pi * (u - 1 / 2 - E_u + (1 / (2 * ((H : ℝ) + 1))) * K_u) := by
      have heq : 2 * Real.pi * (u - 1 / 2 - E_u + (1 / (2 * ((H : ℝ) + 1))) * K_u)
          = 2 * Real.pi * u - (2 * Real.pi * E_u + Real.pi - Real.pi / ((H : ℝ) + 1) * K_u) := by
        field_simp
        ring
      rw [heq]
      linarith [hcle]
    have hnn := (mul_nonneg_iff_of_pos_left hpos).mp hmul
    linarith
  have hup : u - 1 / 2 - E_u ≤ 1 / (2 * ((H : ℝ) + 1)) * K_u := by
    by_cases hu_eq : u = 0
    · rw [hu_eq] at hEu_def hKu_def
      have hE0 : E_u = 0 := by
        have ho := EK_odd_z4h7 H u
        rw [hu_eq, neg_zero] at ho
        rw [← hKu_def, ← hEu_def] at ho
        linarith
      have hK0 : K_u = (H : ℝ) + 1 := by
        have hk := K_zero_z4h7 H
        rw [← hKu_def] at hk
        exact hk
      rw [hu_eq, hE0, hK0]
      have hone : 1 / (2 * ((H : ℝ) + 1)) * ((H : ℝ) + 1) = 1 / 2 := by
        field_simp
      linarith
    · have hu_pos : 0 < u := lt_of_le_of_ne hu0 (Ne.symm hu_eq)
      have hv1 : 1 - u < 1 := by linarith
      have hcle_v := cert_le_z4h7 (N := H + 1) (by omega)
          (θ := 2 * Real.pi * (1 - u)) (by positivity) (by
            have h := mul_lt_mul_of_pos_left hv1 (show 0 < 2 * Real.pi by positivity)
            linarith)
      rw [show ((H + 1 : ℕ) : ℝ) = (H : ℝ) + 1 by push_cast; ring,
          show H + 1 - 1 = H by omega] at hcle_v
      have hcert_v := cert_eq_EK_z4h7 H hH (1 - u)
      have hEv := (EK_periodic_z4h7 H (-u) (1 : ℤ)).trans (EK_odd_z4h7 H u)
      rw [show -u + ((1 : ℤ) : ℝ) = 1 - u by norm_num; ring, ← hEu_def] at hEv
      have hKv := (K_periodic_z4h7 H (-u) (1 : ℤ)).trans (K_even_z4h7 H u)
      rw [show -u + ((1 : ℤ) : ℝ) = 1 - u by norm_num; ring, ← hKu_def] at hKv
      rw [hEv, hKv] at hcert_v
      rw [hcert_v] at hcle_v
      have hx : 0 ≤ -(u - 1 / 2 - E_u - (1 / (2 * ((H : ℝ) + 1))) * K_u) := by
        apply (mul_nonneg_iff_of_pos_left hpos).mp
        have heq : 2 * Real.pi * (-(u - 1 / 2 - E_u - (1 / (2 * ((H : ℝ) + 1))) * K_u))
            = 2 * Real.pi * (1 - u) - (2 * Real.pi * (-E_u) + Real.pi - Real.pi / ((H : ℝ) + 1) * K_u) := by
          field_simp
          ring
        rw [heq]
        linarith [hcle_v]
      linarith
  exact abs_le.mpr ⟨hlow, hup⟩

private theorem vaaler_coeff_full_eq_z4h7 (H : ℕ) (m : ℤ)
    (hm : m ∈ Finset.Icc (-(H : ℤ)) H) :
    (if m = 0 then (0 : ℂ) else Complex.I * ((1 - ((Int.natAbs m : ℕ) : ℝ) / ((H : ℝ) + 1)) * (Real.cos (π * (m : ℝ) / ((H : ℝ) + 1)) / Real.sin (π * (m : ℝ) / ((H : ℝ) + 1))) / (2 * ((H : ℝ) + 1)) + (((Int.natAbs (m + 1) : ℕ) : ℝ) - ((Int.natAbs (m - 1) : ℕ) : ℝ)) / (4 * π * ((H : ℝ) + 1)))) =
    (if m = 0 then (0 : ℂ) else if |(m : ℝ)| ≤ (H : ℝ) then
      (Complex.I / (2 * ((H : ℂ) + 1))) *
          (((1 - |(m : ℝ)| / ((H : ℝ) + 1)) *
              (Real.cos (Real.pi * (m : ℝ) / ((H : ℝ) + 1)) /
               Real.sin (Real.pi * (m : ℝ) / ((H : ℝ) + 1))) : ℝ) : ℂ)
        + (if (0 : ℤ) < m then (Complex.I : ℂ) else (-Complex.I : ℂ)) /
            (2 * (Real.pi : ℂ) * ((H : ℂ) + 1))
      else (0 : ℂ)) := by
  by_cases hm0 : m = 0
  · simp [hm0]
  · have hmI := Finset.mem_Icc.mp hm
    have hmle : (m : ℝ) ≤ (H : ℝ) := by exact_mod_cast hmI.2
    have hmge : -(H : ℝ) ≤ (m : ℝ) := by exact_mod_cast hmI.1
    have hmabs : |(m : ℝ)| ≤ (H : ℝ) := by
      rw [abs_le]
      exact ⟨hmge, hmle⟩
    rw [if_neg hm0, if_neg hm0, if_pos hmabs]
    simp only [Nat.cast_natAbs, Int.cast_abs]
    have hH0 : (H : ℝ) + 1 ≠ 0 := by positivity
    have hpi0 : Real.pi ≠ 0 := Real.pi_pos.ne'
    have hHC : (H : ℂ) + 1 ≠ 0 := by exact_mod_cast hH0
    have hpiC : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast hpi0
    by_cases hmpos : (0 : ℤ) < m
    · have hp1 : (0 : ℝ) ≤ (m : ℝ) + 1 := by
        exact_mod_cast (show 0 ≤ m + 1 by omega)
      have hp2 : (0 : ℝ) ≤ (m : ℝ) - 1 := by
        exact_mod_cast (show 0 ≤ m - 1 by omega)
      rw [if_pos hmpos]
      rw [show ((m + 1 : ℤ) : ℝ) = (m : ℝ) + 1 by push_cast; ring,
        show ((m - 1 : ℤ) : ℝ) = (m : ℝ) - 1 by push_cast; ring]
      rw [abs_of_nonneg hp1, abs_of_nonneg hp2]
      push_cast
      field_simp [hH0, hpi0, hHC, hpiC] <;> ring
    · have hmneg : m < 0 := by omega
      have hp1 : (m : ℝ) + 1 ≤ 0 := by
        exact_mod_cast (show m + 1 ≤ 0 by omega)
      have hp2 : (m : ℝ) - 1 ≤ 0 := by
        exact_mod_cast (show m - 1 ≤ 0 by omega)
      rw [if_neg hmpos]
      rw [show ((m + 1 : ℤ) : ℝ) = (m : ℝ) + 1 by push_cast; ring,
        show ((m - 1 : ℤ) : ℝ) = (m : ℝ) - 1 by push_cast; ring]
      rw [abs_of_nonpos hp1, abs_of_nonpos hp2]
      push_cast
      field_simp [hH0, hpi0, hHC, hpiC] <;> ring

/-- LEAF: coefficient norm bound for the explicit trigonometric polynomial
coefficients on the range `|m| ≤ H`. -/
theorem leaf_vaaler_coeff_bound_S133hj1 (H : ℕ) (hH : 1 ≤ H) :
    ∀ m ∈ Finset.Icc (-(H : ℤ)) H,
      ‖(if m = 0 then (0 : ℂ) else Complex.I * ((1 - ((Int.natAbs m : ℕ) : ℝ) / ((H : ℝ) + 1)) * (Real.cos (π * (m : ℝ) / ((H : ℝ) + 1)) / Real.sin (π * (m : ℝ) / ((H : ℝ) + 1))) / (2 * ((H : ℝ) + 1)) + (((Int.natAbs (m + 1) : ℕ) : ℝ) - ((Int.natAbs (m - 1) : ℕ) : ℝ)) / (4 * π * ((H : ℝ) + 1))))‖ ≤ 1 := by
  intro m hm
  rw [vaaler_coeff_full_eq_z4h7 H m hm]
  exact vaaler_coeff_bound_z4h7 H hH m


/-- LEAF: Fourier identity expressing the degree `H` exponential sum with
the explicit coefficients as the trigonometric polynomial written with Fejer
kernels at the shifted points `k/(H+1)`. -/
theorem leaf_vaaler_identity_S133hj1 (H : ℕ) (hH : 1 ≤ H) (t : ℝ) :
    (∑ m ∈ Finset.Icc (-(H : ℤ)) H,
        (if m = 0 then (0 : ℂ) else Complex.I * ((1 - ((Int.natAbs m : ℕ) : ℝ) / ((H : ℝ) + 1)) * (Real.cos (π * (m : ℝ) / ((H : ℝ) + 1)) / Real.sin (π * (m : ℝ) / ((H : ℝ) + 1))) / (2 * ((H : ℝ) + 1)) + (((Int.natAbs (m + 1) : ℕ) : ℝ) - ((Int.natAbs (m - 1) : ℕ) : ℝ)) / (4 * π * ((H : ℝ) + 1)))) * eC ((m : ℝ) * t)) =
      (((1 / ((H : ℝ) + 1)) * (∑ k ∈ Finset.Icc (1 : ℕ) H, ((k : ℝ) / ((H : ℝ) + 1) - 1 / 2) * (1 + 2 * ∑ j ∈ Finset.Icc (1 : ℕ) H, (1 - (j : ℝ) / ((H : ℝ) + 1)) * Real.cos (2 * π * j * (t - (k : ℝ) / ((H : ℝ) + 1)))))
      + 1 / (2 * π * ((H : ℝ) + 1)) * Real.sin (2 * π * ((H : ℝ) + 1) * t)
      - 1 / (2 * π) * (1 + 2 * ∑ j ∈ Finset.Icc (1 : ℕ) H, (1 - (j : ℝ) / ((H : ℝ) + 1)) * Real.cos (2 * π * j * t)) * Real.sin (2 * π * t) : ℝ) : ℂ) := by
  let c : ℤ → ℂ := fun m =>
    if m = 0 then (0 : ℂ) else if |(m : ℝ)| ≤ (H : ℝ) then
      (Complex.I / (2 * ((H : ℂ) + 1))) *
          (((1 - |(m : ℝ)| / ((H : ℝ) + 1)) *
              (Real.cos (Real.pi * (m : ℝ) / ((H : ℝ) + 1)) /
               Real.sin (Real.pi * (m : ℝ) / ((H : ℝ) + 1))) : ℝ) : ℂ)
        + (if (0 : ℤ) < m then (Complex.I : ℂ) else (-Complex.I : ℂ)) /
            (2 * (Real.pi : ℂ) * ((H : ℂ) + 1))
      else (0 : ℂ)
  have hsum : (∑ m ∈ Finset.Icc (-(H : ℤ)) H,
      (if m = 0 then (0 : ℂ) else Complex.I * ((1 - ((Int.natAbs m : ℕ) : ℝ) / ((H : ℝ) + 1)) * (Real.cos (π * (m : ℝ) / ((H : ℝ) + 1)) / Real.sin (π * (m : ℝ) / ((H : ℝ) + 1))) / (2 * ((H : ℝ) + 1)) + (((Int.natAbs (m + 1) : ℕ) : ℝ) - ((Int.natAbs (m - 1) : ℕ) : ℝ)) / (4 * π * ((H : ℝ) + 1)))) * eC ((m : ℝ) * t)) =
      ∑ m ∈ Finset.Icc (-(H : ℤ)) H, c m * eC ((m : ℝ) * t) := by
    refine Finset.sum_congr rfl ?_
    intro m hm
    dsimp only [c]
    rw [vaaler_coeff_full_eq_z4h7 H m hm]
  rw [hsum]
  dsimp only [c]
  rw [vaaler_poly_eq_explicit_z4h7 H hH t, E_eq_K_form_z4h7 H t]


/-- LEAF: pointwise error estimate for the trigonometric polynomial expression,
bounded by the Fejer kernel divided by `2(H+1)`. -/
theorem leaf_vaaler_error_bound_S133hj1 (H : ℕ) (hH : 1 ≤ H) (t : ℝ) :
    ‖(((Int.fract t - 1 / 2 : ℝ)) : ℂ) - (((1 / ((H : ℝ) + 1)) * (∑ k ∈ Finset.Icc (1 : ℕ) H, ((k : ℝ) / ((H : ℝ) + 1) - 1 / 2) * (1 + 2 * ∑ j ∈ Finset.Icc (1 : ℕ) H, (1 - (j : ℝ) / ((H : ℝ) + 1)) * Real.cos (2 * π * j * (t - (k : ℝ) / ((H : ℝ) + 1)))))
      + 1 / (2 * π * ((H : ℝ) + 1)) * Real.sin (2 * π * ((H : ℝ) + 1) * t)
      - 1 / (2 * π) * (1 + 2 * ∑ j ∈ Finset.Icc (1 : ℕ) H, (1 - (j : ℝ) / ((H : ℝ) + 1)) * Real.cos (2 * π * j * t)) * Real.sin (2 * π * t) : ℝ) : ℂ)‖ ≤
      1 / (2 * ((H : ℝ) + 1)) *
        (1 + 2 * ∑ j ∈ Finset.Icc (1 : ℕ) H, (1 - (j : ℝ) / ((H : ℝ) + 1)) *
          Real.cos (2 * π * j * t)) := by
  have h := vaaler_error_bound_sq_z4h7 H hH t
  rw [E_eq_K_form_z4h7 H t, ← vaaler_fejer_identity_z4h7 H t] at h
  exact h


theorem leaf_vaaler_sawtooth_S133hj1_split : ∀ H : ℕ, 1 ≤ H →
    ∃ v : ℤ → ℂ, (∀ m, ‖v m‖ ≤ 1) ∧ ∀ t : ℝ,
      ‖(((Int.fract t - 1 / 2 : ℝ)) : ℂ) - ∑ m ∈ Finset.Icc (-(H : ℤ)) H, v m * eC ((m : ℝ) * t)‖ ≤
        1 / (2 * ((H : ℝ) + 1)) *
          (1 + 2 * ∑ j ∈ Finset.Icc (1 : ℕ) H, (1 - (j : ℝ) / ((H : ℝ) + 1)) *
            Real.cos (2 * π * j * t)) := by
  intro H hH
  let v : ℤ → ℂ := fun m =>
    if m ∈ Finset.Icc (-(H : ℤ)) H then (if m = 0 then (0 : ℂ) else Complex.I * ((1 - ((Int.natAbs m : ℕ) : ℝ) / ((H : ℝ) + 1)) * (Real.cos (π * (m : ℝ) / ((H : ℝ) + 1)) / Real.sin (π * (m : ℝ) / ((H : ℝ) + 1))) / (2 * ((H : ℝ) + 1)) + (((Int.natAbs (m + 1) : ℕ) : ℝ) - ((Int.natAbs (m - 1) : ℕ) : ℝ)) / (4 * π * ((H : ℝ) + 1)))) else 0
  refine ⟨v, ?_, ?_⟩
  · intro m
    by_cases hm : m ∈ Finset.Icc (-(H : ℤ)) H
    · have hb := leaf_vaaler_coeff_bound_S133hj1 H hH m hm
      have hv : v m =
          (if m = 0 then (0 : ℂ) else Complex.I * ((1 - ((Int.natAbs m : ℕ) : ℝ) / ((H : ℝ) + 1)) * (Real.cos (π * (m : ℝ) / ((H : ℝ) + 1)) / Real.sin (π * (m : ℝ) / ((H : ℝ) + 1))) / (2 * ((H : ℝ) + 1)) + (((Int.natAbs (m + 1) : ℕ) : ℝ) - ((Int.natAbs (m - 1) : ℕ) : ℝ)) / (4 * π * ((H : ℝ) + 1)))) := by
        dsimp [v]; rw [if_pos hm]
      rw [hv]; exact hb
    · have hv : v m = 0 := by dsimp [v]; rw [if_neg hm]
      rw [hv]; norm_num
  · intro t
    have hid := leaf_vaaler_identity_S133hj1 H hH t
    have hV : (∑ m ∈ Finset.Icc (-(H : ℤ)) H, v m * eC ((m : ℝ) * t)) =
        (((1 / ((H : ℝ) + 1)) * (∑ k ∈ Finset.Icc (1 : ℕ) H, ((k : ℝ) / ((H : ℝ) + 1) - 1 / 2) * (1 + 2 * ∑ j ∈ Finset.Icc (1 : ℕ) H, (1 - (j : ℝ) / ((H : ℝ) + 1)) * Real.cos (2 * π * j * (t - (k : ℝ) / ((H : ℝ) + 1)))))
      + 1 / (2 * π * ((H : ℝ) + 1)) * Real.sin (2 * π * ((H : ℝ) + 1) * t)
      - 1 / (2 * π) * (1 + 2 * ∑ j ∈ Finset.Icc (1 : ℕ) H, (1 - (j : ℝ) / ((H : ℝ) + 1)) * Real.cos (2 * π * j * t)) * Real.sin (2 * π * t) : ℝ) : ℂ) := by
      have hsum : (∑ m ∈ Finset.Icc (-(H : ℤ)) H, v m * eC ((m : ℝ) * t)) =
          ∑ m ∈ Finset.Icc (-(H : ℤ)) H,
            (if m = 0 then (0 : ℂ) else Complex.I * ((1 - ((Int.natAbs m : ℕ) : ℝ) / ((H : ℝ) + 1)) * (Real.cos (π * (m : ℝ) / ((H : ℝ) + 1)) / Real.sin (π * (m : ℝ) / ((H : ℝ) + 1))) / (2 * ((H : ℝ) + 1)) + (((Int.natAbs (m + 1) : ℕ) : ℝ) - ((Int.natAbs (m - 1) : ℕ) : ℝ)) / (4 * π * ((H : ℝ) + 1)))) * eC ((m : ℝ) * t) := by
        refine Finset.sum_congr rfl ?_
        intro m hm
        have hv : v m =
            (if m = 0 then (0 : ℂ) else Complex.I * ((1 - ((Int.natAbs m : ℕ) : ℝ) / ((H : ℝ) + 1)) * (Real.cos (π * (m : ℝ) / ((H : ℝ) + 1)) / Real.sin (π * (m : ℝ) / ((H : ℝ) + 1))) / (2 * ((H : ℝ) + 1)) + (((Int.natAbs (m + 1) : ℕ) : ℝ) - ((Int.natAbs (m - 1) : ℕ) : ℝ)) / (4 * π * ((H : ℝ) + 1)))) := by
          dsimp [v]; rw [if_pos hm]
        rw [hv]
      rw [hsum]
      exact hid
    rw [hV]
    exact leaf_vaaler_error_bound_S133hj1 H hH t
