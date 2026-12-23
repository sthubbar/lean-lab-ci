/-
P0069 Baker Harman Pintz 1997, page 43 display 5.2. CLOUD S5, burst fable-20261129, step
m1-cutfar, stacked on Fable1129M1CutSteps.lean.

The next layer under the LEAF `Fable1129M1CutSteps.leaf_cut_main_far`, the far piece of the
lab truncation under display 5.2: the polynomial with the multiplier
`cutWeight (Y^3) N m - cutWeight (T0/2) N m`, shifts `T0/2 ≤ u ≤ Y^3` of the height. The
multiplier does not depend on the height, so the range of shifts splits at `u = 2Y` by pure
algebra:

* LEAF `leaf_far_mid`: shifts `T0/2 ≤ u ≤ 2Y`, where the shifted height can fall in all three
  zones, below `T0^(1/2)`, in the range of F, above Y.
* LEAF `leaf_far_top`: shifts `2Y ≤ u ≤ Y^3`, where for `|t| ≤ Y` every shifted height has
  modulus at least Y, so only the mean value theorem is needed.
* `leaf_cut_main_far_of_steps`: the assembly, same type as the parent LEAF, proved from the two.

AI wrote the Lean code. Goldbach is open.
-/
import LeanLab.BHP1997.Fable1129M1CutSteps
import LeanLab.BHP1997.Task792FarTop
import LeanLab.BHP1997.Fable1129DirichletMvtWeak

namespace LeanLab.BHP1997.Fable1129M1CutFar
open Classical Complex DecompC165b LowerShortC165 DQLeaf518Split Fable1129M1Split Fable1129M1Kept
open Fable1129M1Cut Fable1129M1CutSteps
open scoped BigOperators
open MeasureTheory

/-- The two ranges `a ≤ |t| ≤ Y` of display 5.2 of P0069 page 43, file local notation, the
same as in Fable1129M1CutSteps.lean. -/
local notation "I52[" S ", " c ", " T ", " a ", " Y "]" =>
  ((∫ t in (-Y)..(-a), ‖∑ m ∈ S, c m / (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 2 /
      (T ^ 2 + t ^ 2)) +
    (∫ t in a..Y, ‖∑ m ∈ S, c m / (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 2 /
      (T ^ 2 + t ^ 2)))

private lemma log_abs_ge_m4x7 {r : ℝ} (hr : 0 < r) (hr6 : r ≤ 6) :
    |r - 1| / 6 ≤ |Real.log r| := by
  rcases le_or_gt 1 r with h1 | h1
  · rw [abs_of_nonneg (sub_nonneg.mpr h1), abs_of_nonneg (Real.log_nonneg h1)]
    have h := Real.one_sub_inv_le_log_of_pos hr
    have h2 : (1 : ℝ) - r⁻¹ = (r - 1) / r := by field_simp
    rw [h2] at h
    have h3 : (r - 1) / 6 ≤ (r - 1) / r := by
      rw [div_le_div_iff₀ (by norm_num) hr]
      nlinarith
    exact h3.trans h
  · rw [abs_of_neg (sub_neg.mpr h1), abs_of_neg (Real.log_neg hr h1)]
    have h2 : -(r - 1) / 6 = (1 - r) / 6 := by ring
    rw [h2]
    have h := Real.one_sub_inv_le_log_of_pos (inv_pos.mpr hr)
    rw [inv_inv, Real.log_inv] at h
    have h3 : (1 - r) / 6 ≤ 1 - r := by
      have h0 : (0 : ℝ) ≤ 1 - r := by linarith
      nlinarith
    linarith

private lemma cutWeight_abs_le_m4x7 {U : ℝ} (hU : 0 ≤ U) (N : ℝ) (m : ℕ) :
    |cutWeight U N m| ≤ U * |Real.log (N / (m : ℝ))| := by
  unfold cutWeight
  have h := intervalIntegral.norm_integral_le_of_norm_le_const
    (a := (0 : ℝ)) (b := U) (C := |Real.log (N / (m : ℝ))|)
    (f := fun u : ℝ => Real.sin (u * Real.log (N / (m : ℝ))) / u) (fun u hu => by
      rw [Set.uIoc_of_le hU] at hu
      have hu0 : 0 < u := hu.1
      rw [Real.norm_eq_abs, abs_div, abs_of_pos hu0, div_le_iff₀ hu0]
      have := Real.abs_sin_le_abs (x := u * Real.log (N / (m : ℝ)))
      rw [abs_mul, abs_of_pos hu0] at this
      linarith)
  rw [Real.norm_eq_abs, sub_zero, abs_of_nonneg hU] at h
  rw [abs_mul]
  have hpi : |1 / Real.pi| ≤ 1 := by
    rw [abs_of_pos (by positivity)]
    rw [div_le_one Real.pi_pos]
    linarith [Real.pi_gt_three]
  calc |1 / Real.pi| * |∫ u in (0 : ℝ)..U, Real.sin (u * Real.log (N / (m : ℝ))) / u|
      ≤ 1 * (|Real.log (N / (m : ℝ))| * U) :=
        mul_le_mul hpi h (abs_nonneg _) zero_le_one
    _ = U * |Real.log (N / (m : ℝ))| := by ring

private lemma mid_setup_m4x7 {Y : ℝ} (hY : 2 ≤ Y) {i m : ℕ}
    (hi : i ∈ Finset.Icc ⌊Y⌋₊ ⌊2 * Y⌋₊) (hm : m ∈ Finset.Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊) :
    (Y < (m : ℝ) ∧ (m : ℝ) ≤ 2 * Y) ∧
    (Y / 2 < (i : ℝ) + 1 / 2 ∧ (i : ℝ) + 1 / 2 ≤ 3 * Y) ∧
    ((1 : ℝ) / 4 ≤ ((i : ℝ) + 1 / 2) / (m : ℝ) ∧
      ((i : ℝ) + 1 / 2) / (m : ℝ) ≤ 6) ∧
    ((1 : ℝ) / 2 ≤ |(i : ℝ) + 1 / 2 - (m : ℝ)|) ∧
    |(i : ℝ) + 1 / 2 - (m : ℝ)| / (12 * Y) ≤
      |Real.log (((i : ℝ) + 1 / 2) / (m : ℝ))| := by
  have hYm : Y < (m : ℝ) := by
    have h1 : ⌊Y⌋₊ < m := (Finset.mem_Ioc.mp hm).1
    have h2 : (⌊Y⌋₊ : ℝ) + 1 ≤ (m : ℝ) := by
      exact_mod_cast (show ⌊Y⌋₊ + 1 ≤ m by omega)
    have h3 : Y < (⌊Y⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one Y
    linarith
  have hm2Y : (m : ℝ) ≤ 2 * Y := by
    have h1 : m ≤ ⌊2 * Y⌋₊ := (Finset.mem_Ioc.mp hm).2
    have h2 : (⌊2 * Y⌋₊ : ℝ) ≤ 2 * Y := Nat.floor_le (by linarith)
    exact le_trans (Nat.cast_le.mpr h1) h2
  have hm0 : 0 < (m : ℝ) := by linarith
  have hiY1 : Y / 2 < (i : ℝ) + 1 / 2 := by
    have h1 : ⌊Y⌋₊ ≤ i := (Finset.mem_Icc.mp hi).1
    have h2 : (⌊Y⌋₊ : ℝ) ≤ (i : ℝ) := Nat.cast_le.mpr h1
    have h3 : Y - 1 < (⌊Y⌋₊ : ℝ) := by
      have := Nat.lt_floor_add_one Y; linarith
    linarith
  have hiY2 : (i : ℝ) + 1 / 2 ≤ 3 * Y := by
    have h1 : i ≤ ⌊2 * Y⌋₊ := (Finset.mem_Icc.mp hi).2
    have h2 : (i : ℝ) ≤ (⌊2 * Y⌋₊ : ℝ) := Nat.cast_le.mpr h1
    have h3 : (⌊2 * Y⌋₊ : ℝ) ≤ 2 * Y := Nat.floor_le (by linarith)
    linarith
  have hN0 : 0 < (i : ℝ) + 1 / 2 := by linarith
  have hrlo : (1 : ℝ) / 4 ≤ ((i : ℝ) + 1 / 2) / (m : ℝ) := by
    rw [le_div_iff₀ hm0]
    linarith
  have hrhi : ((i : ℝ) + 1 / 2) / (m : ℝ) ≤ 6 := by
    rw [div_le_iff₀ hm0]
    linarith
  have hd : (1 : ℝ) / 2 ≤ |(i : ℝ) + 1 / 2 - (m : ℝ)| := by
    rcases le_or_gt m i with h | h
    · have h' : (0 : ℝ) ≤ (i : ℝ) - (m : ℝ) := by
        have : (m : ℝ) ≤ (i : ℝ) := Nat.cast_le.mpr h
        linarith
      rw [abs_of_nonneg (by linarith)]
      linarith
    · have h' : i + 1 ≤ m := by omega
      have h'' : (i : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast h'
      rw [abs_of_neg (by linarith)]
      linarith
  have hlog : |(i : ℝ) + 1 / 2 - (m : ℝ)| / (12 * Y) ≤
      |Real.log (((i : ℝ) + 1 / 2) / (m : ℝ))| := by
    have hr0 : 0 < ((i : ℝ) + 1 / 2) / (m : ℝ) := div_pos hN0 hm0
    have h1 := log_abs_ge_m4x7 hr0 hrhi
    have h2 : |((i : ℝ) + 1 / 2) / (m : ℝ) - 1| =
        |(i : ℝ) + 1 / 2 - (m : ℝ)| / (m : ℝ) := by
      rw [show ((i : ℝ) + 1 / 2) / (m : ℝ) - 1 =
          ((i : ℝ) + 1 / 2 - (m : ℝ)) / (m : ℝ) by field_simp, abs_div, abs_of_pos hm0]
    rw [h2] at h1
    have h3 : |(i : ℝ) + 1 / 2 - (m : ℝ)| / (2 * Y) ≤
        |(i : ℝ) + 1 / 2 - (m : ℝ)| / (m : ℝ) := by
      apply div_le_div_of_nonneg_left (abs_nonneg _) hm0 hm2Y
    have h4 : |(i : ℝ) + 1 / 2 - (m : ℝ)| / (12 * Y) =
        (|(i : ℝ) + 1 / 2 - (m : ℝ)| / (2 * Y)) / 6 := by ring
    rw [h4]
    exact le_trans (div_le_div_of_nonneg_right h3 (by norm_num)) h1
  exact ⟨⟨hYm, hm2Y⟩, ⟨hiY1, hiY2⟩, ⟨hrlo, hrhi⟩, hd, hlog⟩


private lemma abs_sub_le_add_abs_m4x7 (a b : ℝ) : |a - b| ≤ |a| + |b| := by
  rw [abs_sub_le_iff]
  constructor
  · linarith [le_abs_self a, neg_le_abs b]
  · linarith [le_abs_self b, neg_le_abs a]

private lemma cut_diff_le_sum_m4x7 (x y sgn : ℝ) :
    |x - y| ≤ |x - sgn| + |y - sgn| := by
  have he : x - y = (x - sgn) - (y - sgn) := by ring
  rw [he]
  have h0 := abs_sub_le (x - sgn) 0 (y - sgn)
  simpa only [sub_zero, zero_sub, abs_neg] using h0

private lemma cut_weight_mid_bound_inv_m4x7 {Y T0 : ℝ} {i m : ℕ}
    (hY : 2 ≤ Y) (hT01 : 1 ≤ T0) (hT0Y : T0 ≤ Y)
    (hi : i ∈ Finset.Icc ⌊Y⌋₊ ⌊2 * Y⌋₊) (hm : m ∈ Finset.Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊) :
    |cutWeight (2 * Y) ((i : ℝ) + 1 / 2) m - cutWeight (T0 / 2) ((i : ℝ) + 1 / 2) m|
      ≤ 36 * Y / (T0 * |(i : ℝ) + 1 / 2 - (m : ℝ)|) := by
  obtain ⟨⟨hmY, hm2Y⟩, ⟨hNY1, hNY2⟩, ⟨hrlo, hrhi⟩, hd, hlog⟩ := mid_setup_m4x7 hY hi hm
  have hm0 : 0 < (m : ℝ) := by linarith
  have hY0 : 0 < Y := by linarith
  have hN0 : (0 : ℝ) < (i : ℝ) + 1 / 2 := by linarith
  set a : ℝ := Real.log (((i : ℝ) + 1 / 2) / (m : ℝ)) with hadef
  have ha_ge : |(i : ℝ) + 1 / 2 - (m : ℝ)| / (12 * Y) ≤ |a| := hlog
  have hdpos : 0 < |(i : ℝ) + 1 / 2 - (m : ℝ)| := by linarith [hd]
  have ha0 : 0 < |a| := lt_of_lt_of_le (by positivity) ha_ge
  have hane : a ≠ 0 := abs_pos.mp ha0
  have hU1 : (0 : ℝ) < 2 * Y := by linarith
  have hU2 : (0 : ℝ) < T0 / 2 := by linarith
  have h1d := dirichlet_integral (U := 2 * Y) (a := a) hU1 hane
  have h2d := dirichlet_integral (U := T0 / 2) (a := a) hU2 hane
  have h1c : |cutWeight (2 * Y) ((i : ℝ) + 1 / 2) m -
      (if 0 < a then (1 : ℝ) / 2 else -(1 / 2))| ≤ 1 / ((2 * Y) * |a|) := by
    simpa only [cutWeight] using h1d
  have h2c : |cutWeight (T0 / 2) ((i : ℝ) + 1 / 2) m -
      (if 0 < a then (1 : ℝ) / 2 else -(1 / 2))| ≤ 1 / ((T0 / 2) * |a|) := by
    simpa only [cutWeight] using h2d
  have htri : |cutWeight (2 * Y) ((i : ℝ) + 1 / 2) m - cutWeight (T0 / 2) ((i : ℝ) + 1 / 2) m|
      ≤ 1 / ((2 * Y) * |a|) + 1 / ((T0 / 2) * |a|) := by
    refine (cut_diff_le_sum_m4x7 (cutWeight (2 * Y) ((i : ℝ) + 1 / 2) m)
      (cutWeight (T0 / 2) ((i : ℝ) + 1 / 2) m)
      (if 0 < a then (1 : ℝ) / 2 else -(1 / 2))).trans ?_
    exact add_le_add h1c h2c
  refine htri.trans ?_
  have h2Y : T0 ≤ 2 * Y := by linarith
  have hstep1 : 1 / ((2 * Y) * |a|) ≤ 1 / (T0 * |a|) := by
    apply one_div_le_one_div_of_le (by positivity)
    exact mul_le_mul_of_nonneg_right h2Y ha0.le
  have hstep2 : 1 / ((T0 / 2) * |a|) = 2 / (T0 * |a|) := by
    field_simp
  have hstep3 : 1 / ((2 * Y) * |a|) + 1 / ((T0 / 2) * |a|) ≤ 3 / (T0 * |a|) := by
    rw [hstep2]
    have e : (3 : ℝ) / (T0 * |a|) = 1 / (T0 * |a|) + 2 / (T0 * |a|) := by ring
    rw [e]
    exact add_le_add hstep1 le_rfl
  refine hstep3.trans ?_
  have hmul : |(i : ℝ) + 1 / 2 - (m : ℝ)| ≤ 12 * Y * |a| := by
    have h1 := mul_le_mul_of_nonneg_right ha_ge (by positivity : (0 : ℝ) ≤ 12 * Y)
    rw [div_mul_cancel₀ _ (by positivity : (12 : ℝ) * Y ≠ 0)] at h1
    linarith
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have h2 := mul_le_mul_of_nonneg_left hmul (by positivity : (0 : ℝ) ≤ 3 * T0)
  linarith

private lemma cut_weight_mid_bound_const_m4x7 {Y T0 : ℝ} {i m : ℕ}
    (hY : 2 ≤ Y) (hT01 : 1 ≤ T0) (hT0Y : T0 ≤ Y)
    (hi : i ∈ Finset.Icc ⌊Y⌋₊ ⌊2 * Y⌋₊) (hm : m ∈ Finset.Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊) :
    |cutWeight (2 * Y) ((i : ℝ) + 1 / 2) m - cutWeight (T0 / 2) ((i : ℝ) + 1 / 2) m| ≤ 14 := by
  obtain ⟨⟨hmY, hm2Y⟩, ⟨hNY1, hNY2⟩, ⟨hrlo, hrhi⟩, hd, hlog⟩ := mid_setup_m4x7 hY hi hm
  have hm0 : 0 < (m : ℝ) := by linarith
  have hY0 : 0 < Y := by linarith
  have hN0 : (0 : ℝ) < (i : ℝ) + 1 / 2 := by linarith
  set a : ℝ := Real.log (((i : ℝ) + 1 / 2) / (m : ℝ)) with hadef
  have ha_ge : (1 : ℝ) / (24 * Y) ≤ |a| := by
    have h1 : |(i : ℝ) + 1 / 2 - (m : ℝ)| / (12 * Y) ≤ |a| := hlog
    have h2 : (1 : ℝ) / (24 * Y) = ((1 : ℝ) / 2) / (12 * Y) := by ring
    rw [h2]
    exact le_trans (div_le_div_of_nonneg_right hd (by positivity)) h1
  have ha0 : 0 < |a| := lt_of_lt_of_le (by positivity) ha_ge
  have hane : a ≠ 0 := abs_pos.mp ha0
  have hU1 : (0 : ℝ) < 2 * Y := by linarith
  have hU2 : (0 : ℝ) < T0 / 2 := by linarith
  have h1d := dirichlet_integral (U := 2 * Y) (a := a) hU1 hane
  have h2d := dirichlet_integral (U := T0 / 2) (a := a) hU2 hane
  have h1c : |cutWeight (2 * Y) ((i : ℝ) + 1 / 2) m -
      (if 0 < a then (1 : ℝ) / 2 else -(1 / 2))| ≤ 1 / ((2 * Y) * |a|) := by
    simpa only [cutWeight] using h1d
  have h2c : |cutWeight (T0 / 2) ((i : ℝ) + 1 / 2) m -
      (if 0 < a then (1 : ℝ) / 2 else -(1 / 2))| ≤ 1 / ((T0 / 2) * |a|) := by
    simpa only [cutWeight] using h2d
  have hbig : 1 / ((2 * Y) * |a|) ≤ 12 := by
    rw [div_le_iff₀ (by positivity)]
    have h1 := mul_le_mul_of_nonneg_right ha_ge (by positivity : (0 : ℝ) ≤ 24 * Y)
    rw [div_mul_cancel₀ _ (by positivity : (24 : ℝ) * Y ≠ 0)] at h1
    have h2 : (12 : ℝ) * ((2 * Y) * |a|) = |a| * (24 * Y) := by ring
    rw [h2]
    exact h1
  by_cases hcase : T0 * |a| ≤ 2
  · have hc1 : |cutWeight (T0 / 2) ((i : ℝ) + 1 / 2) m| ≤ 1 := by
      have h := cutWeight_abs_le_m4x7 (U := T0 / 2) (by linarith) ((i : ℝ) + 1 / 2) m
      have hle : (T0 / 2) * |a| ≤ 1 := by
        have he : (T0 / 2) * |a| = (T0 * |a|) / 2 := by ring
        linarith
      have hle' : (T0 / 2) * |Real.log (((i : ℝ) + 1 / 2) / (m : ℝ))| ≤ 1 := by
        rw [← hadef]; exact hle
      exact h.trans hle'
    have hcw2 : |cutWeight (2 * Y) ((i : ℝ) + 1 / 2) m| ≤ 13 := by
      have hsgn : |if 0 < a then (1 : ℝ) / 2 else -(1 / 2)| ≤ 1 := by
        split_ifs <;> norm_num
      have h1 : |cutWeight (2 * Y) ((i : ℝ) + 1 / 2) m| ≤
          |cutWeight (2 * Y) ((i : ℝ) + 1 / 2) m -
            (if 0 < a then (1 : ℝ) / 2 else -(1 / 2))| +
            |if 0 < a then (1 : ℝ) / 2 else -(1 / 2)| := by
        have := abs_add_le (cutWeight (2 * Y) ((i : ℝ) + 1 / 2) m -
            (if 0 < a then (1 : ℝ) / 2 else -(1 / 2))) (if 0 < a then (1 : ℝ) / 2 else -(1 / 2))
        simpa using this
      linarith [h1c, hsgn, hbig]
    have htri : |cutWeight (2 * Y) ((i : ℝ) + 1 / 2) m - cutWeight (T0 / 2) ((i : ℝ) + 1 / 2) m|
        ≤ |cutWeight (2 * Y) ((i : ℝ) + 1 / 2) m| + |cutWeight (T0 / 2) ((i : ℝ) + 1 / 2) m| :=
      abs_sub_le_add_abs_m4x7 _ _
    linarith
  · have hcase' : 2 < T0 * |a| := lt_of_not_ge hcase
    have h1' : 1 / ((T0 / 2) * |a|) ≤ 1 := by
      rw [div_le_one (by positivity)]
      nlinarith [hcase', ha0]
    have htri : |cutWeight (2 * Y) ((i : ℝ) + 1 / 2) m - cutWeight (T0 / 2) ((i : ℝ) + 1 / 2) m|
        ≤ 1 / ((2 * Y) * |a|) + 1 / ((T0 / 2) * |a|) := by
      refine (cut_diff_le_sum_m4x7 (cutWeight (2 * Y) ((i : ℝ) + 1 / 2) m)
        (cutWeight (T0 / 2) ((i : ℝ) + 1 / 2) m)
        (if 0 < a then (1 : ℝ) / 2 else -(1 / 2))).trans ?_
      exact add_le_add h1c h2c
    linarith

private lemma harmonic_le_log_m4x7 :
    ∀ n : ℕ, 1 ≤ n → ∑ k ∈ Finset.Icc 1 n, (1 : ℝ) / (k : ℝ) ≤ 1 + Real.log (n : ℝ) := by
  intro n
  induction n with
  | zero => intro h; omega
  | succ n ih =>
      intro _
      rcases Nat.eq_zero_or_pos n with h0 | hn
      · subst h0
        simp
      · have hprev := ih (by omega)
        rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ n + 1)]
        have hcast : (((n + 1 : ℕ)) : ℝ) = (n : ℝ) + 1 := by push_cast; ring
        have hstep : (1 : ℝ) / ((n : ℝ) + 1) ≤ Real.log ((n : ℝ) + 1) - Real.log (n : ℝ) := by
          have hnR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
          have hx : (0 : ℝ) < ((n : ℝ) + 1) / (n : ℝ) := by positivity
          have h := Real.one_sub_inv_le_log_of_pos hx
          rw [inv_div] at h
          have he : (1 : ℝ) - (n : ℝ) / ((n : ℝ) + 1) = 1 / ((n : ℝ) + 1) := by
            have hn1 : ((n : ℝ) + 1) ≠ 0 := by positivity
            rw [eq_div_iff hn1]
            have hc : (n : ℝ) / ((n : ℝ) + 1) * ((n : ℝ) + 1) = (n : ℝ) :=
              div_mul_cancel₀ _ hn1
            calc (1 - (n : ℝ) / ((n : ℝ) + 1)) * ((n : ℝ) + 1)
                = ((n : ℝ) + 1) - (n : ℝ) / ((n : ℝ) + 1) * ((n : ℝ) + 1) := by ring
              _ = ((n : ℝ) + 1) - (n : ℝ) := by rw [hc]
              _ = 1 := by ring
          rw [he] at h
          have hlog : Real.log (((n : ℝ) + 1) / (n : ℝ)) =
              Real.log ((n : ℝ) + 1) - Real.log (n : ℝ) := by
            rw [Real.log_div (by positivity) hnR.ne']
          rw [hlog] at h
          exact h
        rw [hcast]
        linarith

private lemma sum_inv_abs_le_m4x7 {Y : ℝ} (hY : 2 ≤ Y) {i : ℕ}
    (hi : i ∈ Finset.Icc ⌊Y⌋₊ ⌊2 * Y⌋₊) :
    ∑ m ∈ Finset.Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊, (1 : ℝ) / |(i : ℝ) + 1 / 2 - (m : ℝ)|
      ≤ 4 * (1 + Real.log ((⌊2 * Y⌋₊ : ℝ) + 1)) := by
  classical
  set S : Finset ℕ := Finset.Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊ with hSdef
  have hi_le : i ≤ ⌊2 * Y⌋₊ := (Finset.mem_Icc.mp hi).2
  have hYm : ∀ m ∈ S, Y < (m : ℝ) := by
    intro m hm
    have hm' : m ∈ Finset.Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊ := hm
    have h1 : ⌊Y⌋₊ < m := (Finset.mem_Ioc.mp hm').1
    have h2 : (⌊Y⌋₊ : ℝ) + 1 ≤ (m : ℝ) := by
      exact_mod_cast (show ⌊Y⌋₊ + 1 ≤ m by omega)
    have h3 : Y < (⌊Y⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one Y
    linarith
  have hmle : ∀ m ∈ S, m ≤ ⌊2 * Y⌋₊ := fun m hm => (Finset.mem_Ioc.mp hm).2
  have hsplit := Finset.sum_filter_add_sum_filter_not S (fun m => m ≤ i)
    (fun m => (1 : ℝ) / |(i : ℝ) + 1 / 2 - (m : ℝ)|)
  rw [← hsplit]
  have hH := harmonic_le_log_m4x7 (⌊2 * Y⌋₊ + 1) (by omega)
  have hH' : ∑ k ∈ Finset.Icc 1 (⌊2 * Y⌋₊ + 1), (1 : ℝ) / (k : ℝ) ≤
      1 + Real.log ((⌊2 * Y⌋₊ : ℝ) + 1) := by
    have hcast : (((⌊2 * Y⌋₊ + 1 : ℕ)) : ℝ) = ((⌊2 * Y⌋₊ : ℝ) + 1) := by push_cast; ring
    rw [hcast] at hH
    exact hH
  have hR : ∑ m ∈ S.filter (fun m => ¬ m ≤ i), (1 : ℝ) / |(i : ℝ) + 1 / 2 - (m : ℝ)|
      ≤ 2 * (1 + Real.log ((⌊2 * Y⌋₊ : ℝ) + 1)) := by
    have hpt : ∀ m ∈ S.filter (fun m => ¬ m ≤ i),
        (1 : ℝ) / |(i : ℝ) + 1 / 2 - (m : ℝ)| ≤ 2 / ((m : ℝ) - i) := by
      intro m hm
      obtain ⟨hmS, hmi⟩ := Finset.mem_filter.mp hm
      have hilt : i < m := by omega
      have hilt1 : i + 1 ≤ m := by omega
      have hiR1 : (i : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast hilt1
      have hm0 : 0 < (m : ℝ) := by linarith [hYm m hmS]
      have hneg : (i : ℝ) + 1 / 2 - (m : ℝ) < 0 := by linarith
      have habs : |(i : ℝ) + 1 / 2 - (m : ℝ)| = (m : ℝ) - i - 1 / 2 := by
        rw [abs_of_neg hneg]; ring
      rw [habs]
      have hj : (1 : ℝ) ≤ (m : ℝ) - i := by linarith
      have hge : ((m : ℝ) - i) / 2 ≤ (m : ℝ) - i - 1 / 2 := by linarith
      have hpos : 0 < (m : ℝ) - i - 1 / 2 := by linarith
      calc (1 : ℝ) / ((m : ℝ) - i - 1 / 2) ≤ 1 / (((m : ℝ) - i) / 2) :=
            one_div_le_one_div_of_le (by linarith) hge
        _ = 2 / ((m : ℝ) - i) := by
            have hj0 : ((m : ℝ) - i) ≠ 0 := by linarith
            field_simp
    refine (Finset.sum_le_sum hpt).trans ?_
    have hinj : Set.InjOn (fun m : ℕ => m - i)
        ((S.filter (fun m => ¬ m ≤ i) : Finset ℕ) : Set ℕ) := by
      intro a ha b hb hab
      simp only [Finset.mem_coe, Finset.mem_filter] at ha hb
      simp only at hab
      omega
    have himg : (S.filter (fun m => ¬ m ≤ i)).image (fun m : ℕ => m - i) ⊆
        Finset.Icc 1 (⌊2 * Y⌋₊ + 1) := by
      intro j hj
      obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp hj
      obtain ⟨hmS, hmi⟩ := Finset.mem_filter.mp hm
      have h1 : i < m := by omega
      have h2 : m ≤ ⌊2 * Y⌋₊ := hmle m hmS
      rw [Finset.mem_Icc]
      omega
    have hre : ∑ m ∈ S.filter (fun m => ¬ m ≤ i), 2 / ((m : ℝ) - i) =
        ∑ j ∈ (S.filter (fun m => ¬ m ≤ i)).image (fun m : ℕ => m - i), 2 / (j : ℝ) := by
      rw [Finset.sum_image hinj]
      refine Finset.sum_congr rfl fun m hm => ?_
      obtain ⟨hmS, hmi⟩ := Finset.mem_filter.mp hm
      have hile : i ≤ m := by omega
      congr 1
      rw [Nat.cast_sub hile]
    rw [hre]
    calc ∑ j ∈ (S.filter (fun m => ¬ m ≤ i)).image (fun m : ℕ => m - i), 2 / (j : ℝ)
        ≤ ∑ j ∈ Finset.Icc 1 (⌊2 * Y⌋₊ + 1), 2 / (j : ℝ) :=
          Finset.sum_le_sum_of_subset_of_nonneg himg (by intro j hj _; positivity)
      _ = 2 * ∑ j ∈ Finset.Icc 1 (⌊2 * Y⌋₊ + 1), (1 : ℝ) / (j : ℝ) := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl; intro j hj; ring
      _ ≤ 2 * (1 + Real.log ((⌊2 * Y⌋₊ : ℝ) + 1)) := by
          refine mul_le_mul_of_nonneg_left hH' (by norm_num)
  have hL : ∑ m ∈ S.filter (fun m => m ≤ i), (1 : ℝ) / |(i : ℝ) + 1 / 2 - (m : ℝ)|
      ≤ 2 * (1 + Real.log ((⌊2 * Y⌋₊ : ℝ) + 1)) := by
    have hpt : ∀ m ∈ S.filter (fun m => m ≤ i),
        (1 : ℝ) / |(i : ℝ) + 1 / 2 - (m : ℝ)| ≤ 2 / (((i - m + 1 : ℕ)) : ℝ) := by
      intro m hm
      obtain ⟨hmS, hmi⟩ := Finset.mem_filter.mp hm
      have hmi' : (m : ℝ) ≤ (i : ℝ) := Nat.cast_le.mpr hmi
      have hpos : (0 : ℝ) < (i : ℝ) + 1 / 2 - (m : ℝ) := by linarith
      have habs : |(i : ℝ) + 1 / 2 - (m : ℝ)| = (i : ℝ) - m + 1 / 2 := by
        rw [abs_of_pos hpos]; ring
      rw [habs]
      have hcast : (((i - m + 1 : ℕ)) : ℝ) = (i : ℝ) - m + 1 := by
        rw [Nat.cast_add, Nat.cast_sub hmi, Nat.cast_one]
      rw [hcast]
      have hge : ((i : ℝ) - m + 1) / 2 ≤ (i : ℝ) - m + 1 / 2 := by linarith
      calc (1 : ℝ) / ((i : ℝ) - m + 1 / 2) ≤ 1 / (((i : ℝ) - m + 1) / 2) :=
            one_div_le_one_div_of_le (by linarith) hge
        _ = 2 / ((i : ℝ) - m + 1) := by
            have hj0 : ((i : ℝ) - m + 1) ≠ 0 := by linarith
            field_simp
    refine (Finset.sum_le_sum hpt).trans ?_
    have hinj : Set.InjOn (fun m : ℕ => i - m + 1)
        ((S.filter (fun m => m ≤ i) : Finset ℕ) : Set ℕ) := by
      intro a ha b hb hab
      simp only [Finset.mem_coe, Finset.mem_filter] at ha hb
      simp only at hab
      omega
    have himg : (S.filter (fun m => m ≤ i)).image (fun m : ℕ => i - m + 1) ⊆
        Finset.Icc 1 (⌊2 * Y⌋₊ + 1) := by
      intro j hj
      obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp hj
      obtain ⟨hmS, hmi⟩ := Finset.mem_filter.mp hm
      rw [Finset.mem_Icc]
      omega
    have hre : ∑ m ∈ S.filter (fun m => m ≤ i), 2 / (((i - m + 1 : ℕ)) : ℝ) =
        ∑ j ∈ (S.filter (fun m => m ≤ i)).image (fun m : ℕ => i - m + 1), 2 / (j : ℝ) := by
      rw [Finset.sum_image hinj]
    rw [hre]
    calc ∑ j ∈ (S.filter (fun m => m ≤ i)).image (fun m : ℕ => i - m + 1), 2 / (j : ℝ)
        ≤ ∑ j ∈ Finset.Icc 1 (⌊2 * Y⌋₊ + 1), 2 / (j : ℝ) :=
          Finset.sum_le_sum_of_subset_of_nonneg himg (by intro j hj _; positivity)
      _ = 2 * ∑ j ∈ Finset.Icc 1 (⌊2 * Y⌋₊ + 1), (1 : ℝ) / (j : ℝ) := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl; intro j hj; ring
      _ ≤ 2 * (1 + Real.log ((⌊2 * Y⌋₊ : ℝ) + 1)) := by
          refine mul_le_mul_of_nonneg_left hH' (by norm_num)
  linarith

private lemma sum_weight_sq_le_m4x7 {ε x : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1 / 10 ^ 8)
    (hx : Real.exp 10000 ≤ x)
    {i : ℕ} (hi : i ∈ Finset.Icc ⌊x ^ (11 / 20 + ε)⌋₊ ⌊2 * x ^ (11 / 20 + ε)⌋₊) :
    ∑ m ∈ rightInterval ε x,
      (cutWeight (2 * x ^ (11 / 20 + ε)) ((i : ℝ) + 1 / 2) m -
        cutWeight (Real.exp (Real.log x ^ (1 / 3 : ℝ)) / 2) ((i : ℝ) + 1 / 2) m) ^ 2 / (m : ℝ)
      ≤ 4032 * Real.log x / Real.exp (Real.log x ^ (1 / 3 : ℝ)) := by
  have hx0 : 0 < x := lt_of_lt_of_le (Real.exp_pos 10000) hx
  have hL : 10000 ≤ Real.log x := by
    rw [Real.le_log_iff_exp_le hx0]; exact hx
  have hL0 : 0 ≤ Real.log x := by linarith
  set Y : ℝ := x ^ (11 / 20 + ε) with hYdef
  have hY0 : 0 < Y := by rw [hYdef]; exact Real.rpow_pos_of_pos hx0 _
  have hY2 : 2 ≤ Y := by
    have hYeq : Y = Real.exp (Real.log x * (11 / 20 + ε)) := by
      rw [hYdef, Real.rpow_def_of_pos hx0]
    rw [hYeq]
    have hexp2 : (2 : ℝ) ≤ Real.exp 1 := by
      have := Real.add_one_le_exp (1 : ℝ); linarith
    have hstep : (11 / 20 : ℝ) ≤ 11 / 20 + ε := by linarith
    have hmul : (11 / 20 : ℝ) * Real.log x ≤ Real.log x * (11 / 20 + ε) := by
      have h1 := mul_le_mul_of_nonneg_left hstep hL0
      nlinarith
    have hone : (1 : ℝ) ≤ Real.log x * (11 / 20 + ε) := by
      have h1 : (11 / 20 : ℝ) * 10000 ≤ (11 / 20 : ℝ) * Real.log x :=
        mul_le_mul_of_nonneg_left hL (by norm_num)
      linarith
    exact le_trans hexp2 (Real.exp_le_exp.mpr hone)
  set T0 : ℝ := Real.exp (Real.log x ^ (1 / 3 : ℝ)) with hT0def
  have hT01 : 1 ≤ T0 := by
    rw [hT0def]
    exact Real.one_le_exp (Real.rpow_nonneg hL0 _)
  have hT0Y : T0 ≤ Y := by
    have h := exp_cuberoot_le_Y hε (le_trans (Real.exp_le_exp.mpr (by norm_num)) hx)
    rw [← hT0def, ← hYdef] at h
    exact h
  have hi' : i ∈ Finset.Icc ⌊Y⌋₊ ⌊2 * Y⌋₊ := by simpa only [hYdef] using hi
  have hterm : ∀ m ∈ rightInterval ε x,
      (cutWeight (2 * Y) ((i : ℝ) + 1 / 2) m - cutWeight (T0 / 2) ((i : ℝ) + 1 / 2) m) ^ 2 / (m : ℝ)
        ≤ 1008 / (T0 * |(i : ℝ) + 1 / 2 - (m : ℝ)|) := by
    intro m hm
    have hm1 : m ∈ rightInterval ε x := hm
    unfold rightInterval at hm1
    have hm' : m ∈ Finset.Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊ := by
      rw [hYdef]; exact hm1
    obtain ⟨⟨hmY, hm2Y⟩, ⟨hNY1, hNY2⟩, ⟨hrlo, hrhi⟩, hd, hlog⟩ := mid_setup_m4x7 hY2 hi' hm'
    have hb1 := cut_weight_mid_bound_const_m4x7 hY2 hT01 hT0Y hi' hm'
    have hb2 := cut_weight_mid_bound_inv_m4x7 hY2 hT01 hT0Y hi' hm'
    have hw2 : (cutWeight (2 * Y) ((i : ℝ) + 1 / 2) m - cutWeight (T0 / 2) ((i : ℝ) + 1 / 2) m) ^ 2
        ≤ 504 * Y / (T0 * |(i : ℝ) + 1 / 2 - (m : ℝ)|) := by
      have h1 : (cutWeight (2 * Y) ((i : ℝ) + 1 / 2) m - cutWeight (T0 / 2) ((i : ℝ) + 1 / 2) m) ^ 2
          = |cutWeight (2 * Y) ((i : ℝ) + 1 / 2) m - cutWeight (T0 / 2) ((i : ℝ) + 1 / 2) m| ^ 2 := by
        rw [sq_abs]
      rw [h1, sq]
      have h2 : |cutWeight (2 * Y) ((i : ℝ) + 1 / 2) m - cutWeight (T0 / 2) ((i : ℝ) + 1 / 2) m| *
          |cutWeight (2 * Y) ((i : ℝ) + 1 / 2) m - cutWeight (T0 / 2) ((i : ℝ) + 1 / 2) m|
          ≤ 14 * (36 * Y / (T0 * |(i : ℝ) + 1 / 2 - (m : ℝ)|)) :=
        mul_le_mul hb1 hb2 (abs_nonneg _) (by norm_num)
      calc |cutWeight (2 * Y) ((i : ℝ) + 1 / 2) m - cutWeight (T0 / 2) ((i : ℝ) + 1 / 2) m| *
            |cutWeight (2 * Y) ((i : ℝ) + 1 / 2) m - cutWeight (T0 / 2) ((i : ℝ) + 1 / 2) m|
          ≤ 14 * (36 * Y / (T0 * |(i : ℝ) + 1 / 2 - (m : ℝ)|)) := h2
        _ = 504 * Y / (T0 * |(i : ℝ) + 1 / 2 - (m : ℝ)|) := by ring
    have h1m : (1 : ℝ) / (m : ℝ) ≤ 1 / Y := by
      apply one_div_le_one_div_of_le hY0
      exact le_of_lt hmY
    have hdpos : 0 < |(i : ℝ) + 1 / 2 - (m : ℝ)| := by linarith [hd]
    have hstep : (cutWeight (2 * Y) ((i : ℝ) + 1 / 2) m - cutWeight (T0 / 2) ((i : ℝ) + 1 / 2) m) ^ 2 / (m : ℝ)
        ≤ (504 * Y / (T0 * |(i : ℝ) + 1 / 2 - (m : ℝ)|)) * (1 / Y) := by
      have h1m' : (m : ℝ)⁻¹ ≤ Y⁻¹ := by simpa only [one_div] using h1m
      have hnn1 : (0 : ℝ) ≤ (m : ℝ)⁻¹ := inv_nonneg.mpr (Nat.cast_nonneg m)
      have hnn2 : (0 : ℝ) ≤ 504 * Y / (T0 * |(i : ℝ) + 1 / 2 - (m : ℝ)|) :=
        div_nonneg (by positivity) (mul_nonneg (by linarith) (abs_nonneg _))
      rw [div_eq_mul_inv]
      have hYinv : (1 : ℝ) / Y = Y⁻¹ := one_div Y
      rw [hYinv]
      exact mul_le_mul hw2 h1m' hnn1 hnn2
    refine hstep.trans ?_
    have heq : (504 * Y / (T0 * |(i : ℝ) + 1 / 2 - (m : ℝ)|)) * (1 / Y)
        = 504 / (T0 * |(i : ℝ) + 1 / 2 - (m : ℝ)|) := by
      have hYne : Y ≠ 0 := ne_of_gt hY0
      have hTne : T0 ≠ 0 := by linarith
      have hdne : |(i : ℝ) + 1 / 2 - (m : ℝ)| ≠ 0 := ne_of_gt hdpos
      field_simp
    rw [heq]
    have h608 : (504 : ℝ) / (T0 * |(i : ℝ) + 1 / 2 - (m : ℝ)|)
        ≤ 1008 / (T0 * |(i : ℝ) + 1 / 2 - (m : ℝ)|) := by
      apply div_le_div_of_nonneg_right (by norm_num)
      exact mul_nonneg (by linarith) (abs_nonneg _)
    exact h608
  have hsum : ∑ m ∈ rightInterval ε x,
      (cutWeight (2 * Y) ((i : ℝ) + 1 / 2) m - cutWeight (T0 / 2) ((i : ℝ) + 1 / 2) m) ^ 2 / (m : ℝ)
        ≤ ∑ m ∈ rightInterval ε x, 1008 / (T0 * |(i : ℝ) + 1 / 2 - (m : ℝ)|) :=
    Finset.sum_le_sum hterm
  have hS' : rightInterval ε x = Finset.Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊ := by
    unfold rightInterval
    rw [hYdef]
  rw [hS'] at hsum
  refine hsum.trans ?_
  have hrewrite : ∑ m ∈ Finset.Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊,
      1008 / (T0 * |(i : ℝ) + 1 / 2 - (m : ℝ)|)
      = (1008 / T0) * ∑ m ∈ Finset.Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊,
          1 / |(i : ℝ) + 1 / 2 - (m : ℝ)| := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro m hm
    obtain ⟨⟨_, _⟩, ⟨_, _⟩, ⟨_, _⟩, hd, _⟩ := mid_setup_m4x7 hY2 hi' hm
    have hdpos : 0 < |(i : ℝ) + 1 / 2 - (m : ℝ)| := by linarith
    have hTne : T0 ≠ 0 := by linarith
    field_simp
  rw [hrewrite]
  have hinv : ∑ m ∈ Finset.Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊, (1 : ℝ) / |(i : ℝ) + 1 / 2 - (m : ℝ)|
      ≤ 4 * Real.log x := by
    have h1 := sum_inv_abs_le_m4x7 hY2 hi'
    have hfloor_le : ((⌊2 * Y⌋₊ : ℝ) + 1) ≤ 4 * Y := by
      have h2 : (⌊2 * Y⌋₊ : ℝ) ≤ 2 * Y := Nat.floor_le (by linarith)
      linarith
    have hlogmono : Real.log ((⌊2 * Y⌋₊ : ℝ) + 1) ≤ Real.log (4 * Y) :=
      Real.log_le_log (by positivity) hfloor_le
    have hlogY : Real.log Y = (11 / 20 + ε) * Real.log x := by
      rw [hYdef, Real.log_rpow hx0]
    have hlog4Y : Real.log (4 * Y) ≤ 3 + (11 / 20 + ε) * Real.log x := by
      have h4 : Real.log 4 ≤ 2 := by
        have h2 : (0 : ℝ) < 2 := by norm_num
        rw [show (4 : ℝ) = 2 * 2 by norm_num, Real.log_mul h2.ne' h2.ne']
        have hlog2 : Real.log 2 ≤ 1 := by
          have := Real.log_le_sub_one_of_pos h2; linarith
        linarith
      rw [Real.log_mul (by norm_num : (4 : ℝ) ≠ 0) hY0.ne', hlogY]
      linarith
    have hεb : (11 / 20 + ε : ℝ) ≤ 3 / 5 := by linarith
    have hfinal : 4 * (1 + Real.log ((⌊2 * Y⌋₊ : ℝ) + 1)) ≤ 4 * Real.log x := by
      have h1' : 1 + Real.log ((⌊2 * Y⌋₊ : ℝ) + 1) ≤ 1 + Real.log (4 * Y) := by linarith
      have h2' : 1 + Real.log (4 * Y) ≤ Real.log x := by
        have hmul := mul_le_mul_of_nonneg_right hεb hL0
        linarith
      linarith
    linarith
  calc (1008 / T0) * ∑ m ∈ Finset.Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊, (1 : ℝ) / |(i : ℝ) + 1 / 2 - (m : ℝ)|
      ≤ (1008 / T0) * (4 * Real.log x) :=
        mul_le_mul_of_nonneg_left hinv
          (div_nonneg (by norm_num) (by linarith : (0 : ℝ) ≤ T0))
    _ = 4032 * Real.log x / T0 := by ring

/-- LEAF: the middle shifts of the far piece of the truncation under display 5.2 of P0069
page 43. Class MEDIUM. Shifts `T0/2 ≤ u ≤ 2Y` of the height, about `3 L` dyadic blocks with
Cauchy's inequality on each. Heights below `T0^(1/2)` are at distance at least `|t|/2` and
cost `M^2 D T0^(-1/2)`; heights in the range of F cost `L^2 (F + sqrt(F M^2 D))`; heights
between Y and 3Y cost `M^2 D L^2 T2/Y` by the mean value theorem of Montgomery Vaughan,
Multiplicative Number Theory I, Section 7.1 Corollary 3. -/
theorem leaf_far_mid {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1 / 10 ^ 8) :
    ∃ K k : ℝ, 0 ≤ K ∧ 0 ≤ k ∧ ∀ x : ℝ, K ≤ x → ∀ q : ℕ, 1 ≤ q → q ≤ sieveQ ε x →
      ∀ (c : ℕ → ℝ) (M : ℝ), (∀ m ∈ rightInterval ε x, |c m| ≤ M) →
      ∀ i ∈ Finset.Icc ⌊x ^ (11 / 20 + ε)⌋₊ ⌊2 * x ^ (11 / 20 + ε)⌋₊,
      I52[rightInterval ε x,
          fun m : ℕ => ((c m * (cutWeight (2 * x ^ (11 / 20 + ε)) ((i : ℝ) + 1 / 2) m -
              cutWeight (Real.exp (Real.log x ^ (1 / 3 : ℝ)) / 2) ((i : ℝ) + 1 / 2) m) : ℝ) : ℂ) *
            (1 : DirichletCharacter ℂ q) (m : ZMod q),
          x ^ (11 / 20 + ε) / (q * sieveQ ε x), Real.exp (Real.log x ^ (1 / 3 : ℝ)),
          x ^ (11 / 20 + ε)] ≤
        K * Real.log x ^ k *
          (I52[rightInterval ε x,
              fun m : ℕ => (c m : ℂ) * (1 : DirichletCharacter ℂ q) (m : ZMod q),
              x ^ (11 / 20 + ε) / (q * sieveQ ε x),
              Real.exp (1 / 2 * Real.log x ^ (1 / 3 : ℝ)), x ^ (11 / 20 + ε)] +
           Real.sqrt (I52[rightInterval ε x,
              fun m : ℕ => (c m : ℂ) * (1 : DirichletCharacter ℂ q) (m : ZMod q),
              x ^ (11 / 20 + ε) / (q * sieveQ ε x),
              Real.exp (1 / 2 * Real.log x ^ (1 / 3 : ℝ)), x ^ (11 / 20 + ε)] *
             (M ^ 2 * (x ^ (11 / 20 + ε) / (x ^ (11 / 20 + ε) / (q * sieveQ ε x)) ^ 2)))) +
        K * (M ^ 2 * (x ^ (11 / 20 + ε) / (x ^ (11 / 20 + ε) / (q * sieveQ ε x)) ^ 2)) *
          Real.exp (-(1 / 4) * Real.log x ^ (1 / 3 : ℝ)) := by
  
  obtain ⟨C, hC0, hMVT⟩ := LeanLab.BHP1997.Fable1129DirichletMvtWeak.dirichlet_mvt_weak
  refine ⟨max (24192 * 64 * C) (Real.exp 10000), 1, ?_, by norm_num, ?_⟩
  · exact le_trans (Real.exp_pos 10000).le (le_max_right _ _)
  · intro x hx q hq hqs c M hc i hi
    have hx10000 : Real.exp 10000 ≤ x := le_trans (le_max_right _ _) hx
    have hx0 : 0 < x := lt_of_lt_of_le (Real.exp_pos 10000) hx10000
    have hL : 10000 ≤ Real.log x := by
      rw [Real.le_log_iff_exp_le hx0]; exact hx10000
    have hL0 : 0 ≤ Real.log x := by linarith
    set Y : ℝ := x ^ (11 / 20 + ε) with hYdef
    have hY0 : 0 < Y := by rw [hYdef]; exact Real.rpow_pos_of_pos hx0 _
    have hY2 : 2 ≤ Y := by
      have hYeq : Y = Real.exp (Real.log x * (11 / 20 + ε)) := by
        rw [hYdef, Real.rpow_def_of_pos hx0]
      rw [hYeq]
      have hexp2 : (2 : ℝ) ≤ Real.exp 1 := by
        have := Real.add_one_le_exp (1 : ℝ); linarith
      have hstep : (11 / 20 : ℝ) ≤ 11 / 20 + ε := by linarith
      have hmul : (11 / 20 : ℝ) * Real.log x ≤ Real.log x * (11 / 20 + ε) := by
        have h1 := mul_le_mul_of_nonneg_left hstep hL0
        nlinarith
      have hone : (1 : ℝ) ≤ Real.log x * (11 / 20 + ε) := by
        have h1 : (11 / 20 : ℝ) * 10000 ≤ (11 / 20 : ℝ) * Real.log x :=
          mul_le_mul_of_nonneg_left hL (by norm_num)
        linarith
      exact le_trans hexp2 (Real.exp_le_exp.mpr hone)
    set s : ℝ := Real.log x ^ (1 / 3 : ℝ) with hsdef
    have hs0 : 0 ≤ s := by rw [hsdef]; exact Real.rpow_nonneg hL0 _
    have hs3 : s ^ 3 = Real.log x := by
      rw [hsdef, ← Real.rpow_natCast, ← Real.rpow_mul hL0]
      norm_num
    set T0 : ℝ := Real.exp s with hT0def
    have hT01 : 1 ≤ T0 := by rw [hT0def]; exact Real.one_le_exp hs0
    have hT0Y : T0 ≤ Y := by
      have h := exp_cuberoot_le_Y hε (le_trans (Real.exp_le_exp.mpr (by norm_num)) hx10000)
      rw [← hsdef, ← hT0def, ← hYdef] at h
      exact h
    set S : Finset ℕ := rightInterval ε x with hSdef
    set χ : ℕ → ℂ := fun m => (1 : DirichletCharacter ℂ q) (m : ZMod q) with hχdef
    set w : ℕ → ℝ := fun m => cutWeight (2 * Y) ((i : ℝ) + 1 / 2) m -
      cutWeight (T0 / 2) ((i : ℝ) + 1 / 2) m with hwdef
    set Dm : ℕ → ℂ := fun m => ((c m * w m : ℝ) : ℂ) * χ m with hDmdef
    set a : ℕ → ℂ := fun m => Dm m / (m : ℂ) ^ (1 / 2 : ℂ) with hadef
    set T : ℝ := Y / ((q : ℝ) * (sieveQ ε x : ℝ)) with hTdef
    have hSlt : ∀ m ∈ S, ⌊Y⌋₊ < m := by
      intro m hm
      have hm1 : m ∈ rightInterval ε x := hm
      unfold rightInterval at hm1
      have h1 : ⌊x ^ (11 / 20 + ε)⌋₊ < m := (Finset.mem_Ioc.mp hm1).1
      rw [hYdef]
      exact h1
    have hS1 : ∀ m ∈ S, 1 ≤ m := fun m hm => by
      have h := hSlt m hm
      omega
    have hSle : ∀ m ∈ S, (m : ℝ) ≤ 2 * Y := by
      intro m hm
      have hm1 : m ∈ rightInterval ε x := hm
      unfold rightInterval at hm1
      have h2 : m ≤ ⌊2 * x ^ (11 / 20 + ε)⌋₊ := (Finset.mem_Ioc.mp hm1).2
      have h2' : m ≤ ⌊2 * Y⌋₊ := by
        rw [hYdef]
        exact h2
      exact le_trans (Nat.cast_le.mpr h2') (Nat.floor_le (by linarith))
    have hSsum : ∑ m ∈ S, w m ^ 2 / (m : ℝ) ≤ 4032 * Real.log x / T0 := by
      have h := sum_weight_sq_le_m4x7 hε hε8 hx10000 (i := i) (by simpa only [hYdef] using hi)
      simpa only [hSdef, hwdef, hYdef, hT0def, hsdef] using h
    have hpoly : ∀ t : ℝ, ∑ m ∈ S, Dm m / (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)
        = ∑ m ∈ S, a m * (m : ℂ) ^ (-((t : ℂ) * I)) := by
      intro t
      refine Finset.sum_congr rfl fun m hm => ?_
      have hm1 : 1 ≤ m := hS1 m hm
      have hmC : (m : ℂ) ≠ 0 := by exact_mod_cast (show m ≠ 0 by omega)
      simp only [hadef, Complex.cpow_neg]
      rw [Complex.cpow_add (1 / 2 : ℂ) ((t : ℂ) * I) hmC]
      rw [div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv, mul_inv_rev]
      ring
    have hDm_le : ∀ m ∈ S, ‖Dm m‖ ≤ M * |w m| := by
      intro m hm
      have hcbound : |c m| ≤ M := hc m (by simpa only [hSdef] using hm)
      have hχ : ‖χ m‖ ≤ 1 := by
        rw [hχdef]
        exact DirichletCharacter.norm_le_one _ _
      have hM0 : 0 ≤ M := le_trans (abs_nonneg (c m)) hcbound
      have h2 : ‖Dm m‖ = |c m * w m| * ‖χ m‖ := by
        change ‖((c m * w m : ℝ) : ℂ) * χ m‖ = |c m * w m| * ‖χ m‖
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      rw [h2, abs_mul]
      calc |c m| * |w m| * ‖χ m‖ ≤ M * |w m| * 1 :=
            mul_le_mul (mul_le_mul_of_nonneg_right hcbound (abs_nonneg _)) hχ
              (norm_nonneg _) (mul_nonneg hM0 (abs_nonneg _))
        _ = M * |w m| := by ring
    have ha_norm : ∀ m ∈ S, ‖a m‖ ^ 2 = ‖Dm m‖ ^ 2 / (m : ℝ) := by
      intro m hm
      have hm1 : 1 ≤ m := hS1 m hm
      have hm0 : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
      have hbase : ‖(m : ℂ) ^ (1 / 2 : ℂ)‖ = Real.sqrt (m : ℝ) := by
        rw [Complex.norm_natCast_cpow_of_pos (by omega : 0 < m),
          show ((1 / 2 : ℂ)).re = (1 / 2 : ℝ) by norm_num]
        exact (Real.sqrt_eq_rpow (m : ℝ)).symm
      have h2 : ‖a m‖ ^ 2 = (‖Dm m‖ / ‖(m : ℂ) ^ (1 / 2 : ℂ)‖) ^ 2 := by
        rw [show a m = Dm m / (m : ℂ) ^ (1 / 2 : ℂ) from rfl, norm_div]
      rw [h2, hbase, div_pow, Real.sq_sqrt hm0.le]
    have ha_term : ∀ m ∈ S, ‖a m‖ ^ 2 ≤ M ^ 2 * (w m ^ 2 / (m : ℝ)) := by
      intro m hm
      have hm1 : 1 ≤ m := hS1 m hm
      have hm0 : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
      have hD := hDm_le m hm
      have hD2 : ‖Dm m‖ ^ 2 ≤ M ^ 2 * w m ^ 2 := by
        have h1 := pow_le_pow_left₀ (norm_nonneg (Dm m)) hD 2
        calc ‖Dm m‖ ^ 2 ≤ (M * |w m|) ^ 2 := h1
          _ = M ^ 2 * w m ^ 2 := by rw [mul_pow, sq_abs]
      rw [ha_norm m hm]
      rw [← mul_div_assoc]
      exact div_le_div_of_nonneg_right hD2 hm0.le
    have ha_sum : ∑ m ∈ S, ‖a m‖ ^ 2 ≤ M ^ 2 * (4032 * Real.log x / T0) := by
      calc ∑ m ∈ S, ‖a m‖ ^ 2 ≤ ∑ m ∈ S, M ^ 2 * (w m ^ 2 / (m : ℝ)) :=
            Finset.sum_le_sum ha_term
        _ = M ^ 2 * ∑ m ∈ S, w m ^ 2 / (m : ℝ) := by rw [Finset.mul_sum]
        _ ≤ M ^ 2 * (4032 * Real.log x / T0) :=
            mul_le_mul_of_nonneg_left hSsum (sq_nonneg M)
    have hIntEq : ∫ t in (-Y)..Y, ‖∑ m ∈ S, Dm m / (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 2
        = ∫ t in (-Y)..Y, ‖∑ m ∈ S, a m * (m : ℂ) ^ (-((t : ℂ) * I))‖ ^ 2 := by
      apply intervalIntegral.integral_congr
      intro t ht
      dsimp only
      rw [hpoly t]
    have hmvt := hMVT S a Y (le_of_lt hY0) hS1
    have hIntLe : ∫ t in (-Y)..Y, ‖∑ m ∈ S, Dm m / (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 2
        ≤ C * (3 * Y * (M ^ 2 * (4032 * Real.log x / T0))) := by
      rw [hIntEq]
      refine hmvt.trans ?_
      have hsum_le : ∑ m ∈ S, (Y + (m : ℝ)) * ‖a m‖ ^ 2 ≤ 3 * Y * ∑ m ∈ S, ‖a m‖ ^ 2 := by
        have h1 : ∀ m ∈ S, (Y + (m : ℝ)) * ‖a m‖ ^ 2 ≤ 3 * Y * ‖a m‖ ^ 2 := by
          intro m hm
          have hmle : (m : ℝ) ≤ 2 * Y := hSle m hm
          exact mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg (‖a m‖))
        calc ∑ m ∈ S, (Y + (m : ℝ)) * ‖a m‖ ^ 2
            ≤ ∑ m ∈ S, 3 * Y * ‖a m‖ ^ 2 := Finset.sum_le_sum h1
          _ = 3 * Y * ∑ m ∈ S, ‖a m‖ ^ 2 := by rw [Finset.mul_sum]
      have h4 : 3 * Y * (∑ m ∈ S, ‖a m‖ ^ 2) ≤ 3 * Y * (M ^ 2 * (4032 * Real.log x / T0)) :=
        mul_le_mul_of_nonneg_left ha_sum (by linarith)
      exact (mul_le_mul_of_nonneg_left hsum_le hC0).trans (mul_le_mul_of_nonneg_left h4 hC0)
    have hTpos : 0 < T := by
      rw [hTdef]
      have hq0 : (0 : ℝ) < (q : ℝ) * (sieveQ ε x : ℝ) := by
        have hqpos : (0 : ℝ) < (q : ℝ) := by
          have h1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
          linarith
        have hQpos : (0 : ℝ) < (sieveQ ε x : ℝ) := by
          have h1 : 1 ≤ sieveQ ε x := by omega
          have h2 : (1 : ℝ) ≤ (sieveQ ε x : ℝ) := by exact_mod_cast h1
          linarith
        exact mul_pos hqpos hQpos
      exact div_pos hY0 hq0
    have hT2pos : 0 < T ^ 2 := pow_pos hTpos 2
    have hcontP : Continuous fun t : ℝ => ∑ m ∈ S, Dm m / (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I) :=
      dirichlet_poly_continuous S Dm
    have hcont1 : Continuous fun t : ℝ =>
        ‖∑ m ∈ S, Dm m / (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 2 / (T ^ 2 + t ^ 2) :=
      (hcontP.norm.pow 2).div (by fun_prop)
        (fun t => ne_of_gt (by nlinarith [sq_nonneg t, hT2pos]))
    have hcont2 : Continuous fun t : ℝ =>
        ‖∑ m ∈ S, Dm m / (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 2 / T ^ 2 :=
      (hcontP.norm.pow 2).div_const _
    have hI52_eq : I52[S, fun m : ℕ => Dm m, T, T0, Y] =
        (∫ t in (-Y)..(-T0), ‖∑ m ∈ S, Dm m / (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 2 / (T ^ 2 + t ^ 2)) +
        (∫ t in T0..Y, ‖∑ m ∈ S, Dm m / (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 2 / (T ^ 2 + t ^ 2)) := rfl
    have hneg_le : (∫ t in (-Y)..(-T0),
          ‖∑ m ∈ S, Dm m / (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 2 / (T ^ 2 + t ^ 2))
        ≤ (1 / T ^ 2) * ∫ t in (-Y)..Y,
          ‖∑ m ∈ S, Dm m / (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 2 := by
      have hmono : (∫ t in (-Y)..(-T0),
            ‖∑ m ∈ S, Dm m / (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 2 / (T ^ 2 + t ^ 2))
          ≤ ∫ t in (-Y)..(-T0),
            ‖∑ m ∈ S, Dm m / (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 2 / T ^ 2 := by
        apply intervalIntegral.integral_mono_on (by linarith : -Y ≤ -T0)
          (hcont1.intervalIntegrable (-Y) (-T0)) (hcont2.intervalIntegrable (-Y) (-T0))
        intro t ht
        exact div_le_div_of_nonneg_left (sq_nonneg _) hT2pos (by nlinarith [sq_nonneg t])
      have hrew : (∫ t in (-Y)..(-T0),
            ‖∑ m ∈ S, Dm m / (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 2 / T ^ 2)
          = (1 / T ^ 2) * ∫ t in (-Y)..(-T0),
            ‖∑ m ∈ S, Dm m / (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 2 := by
        rw [show (∫ t in (-Y)..(-T0),
              ‖∑ m ∈ S, Dm m / (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 2 / T ^ 2)
            = ∫ t in (-Y)..(-T0), (1 / T ^ 2) *
              ‖∑ m ∈ S, Dm m / (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 2 by
              apply intervalIntegral.integral_congr; intro t _; ring]
        rw [intervalIntegral.integral_const_mul]
      refine hmono.trans ?_
      rw [hrew]
      apply mul_le_mul_of_nonneg_left _ (div_nonneg zero_le_one hT2pos.le)
      refine intervalIntegral.integral_mono_interval (c := -Y) (a := -Y) (b := -T0) (d := Y)
        le_rfl (by linarith) (by linarith) ?_ ((hcontP.norm.pow 2).intervalIntegrable _ _)
      filter_upwards with t
      exact sq_nonneg _
    have hpos_le : (∫ t in T0..Y,
          ‖∑ m ∈ S, Dm m / (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 2 / (T ^ 2 + t ^ 2))
        ≤ (1 / T ^ 2) * ∫ t in (-Y)..Y,
          ‖∑ m ∈ S, Dm m / (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 2 := by
      have hmono : (∫ t in T0..Y,
            ‖∑ m ∈ S, Dm m / (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 2 / (T ^ 2 + t ^ 2))
          ≤ ∫ t in T0..Y,
            ‖∑ m ∈ S, Dm m / (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 2 / T ^ 2 := by
        apply intervalIntegral.integral_mono_on hT0Y
          (hcont1.intervalIntegrable T0 Y) (hcont2.intervalIntegrable T0 Y)
        intro t ht
        exact div_le_div_of_nonneg_left (sq_nonneg _) hT2pos (by nlinarith [sq_nonneg t])
      have hrew : (∫ t in T0..Y,
            ‖∑ m ∈ S, Dm m / (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 2 / T ^ 2)
          = (1 / T ^ 2) * ∫ t in T0..Y,
            ‖∑ m ∈ S, Dm m / (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 2 := by
        rw [show (∫ t in T0..Y,
              ‖∑ m ∈ S, Dm m / (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 2 / T ^ 2)
            = ∫ t in T0..Y, (1 / T ^ 2) *
              ‖∑ m ∈ S, Dm m / (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 2 by
              apply intervalIntegral.integral_congr; intro t _; ring]
        rw [intervalIntegral.integral_const_mul]
      refine hmono.trans ?_
      rw [hrew]
      apply mul_le_mul_of_nonneg_left _ (div_nonneg zero_le_one hT2pos.le)
      refine intervalIntegral.integral_mono_interval (c := -Y) (a := T0) (b := Y) (d := Y)
        (by linarith) hT0Y le_rfl ?_ ((hcontP.norm.pow 2).intervalIntegrable _ _)
      filter_upwards with t
      exact sq_nonneg _
    have hI52_bound : I52[S, fun m : ℕ => Dm m, T, T0, Y]
        ≤ (2 / T ^ 2) * (C * (3 * Y * (M ^ 2 * (4032 * Real.log x / T0)))) := by
      rw [hI52_eq]
      have h1 := add_le_add hneg_le hpos_le
      have hnn : 0 ≤ 2 / T ^ 2 := div_nonneg (by norm_num) hT2pos.le
      calc (∫ t in (-Y)..(-T0),
              ‖∑ m ∈ S, Dm m / (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 2 / (T ^ 2 + t ^ 2)) +
            (∫ t in T0..Y,
              ‖∑ m ∈ S, Dm m / (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 2 / (T ^ 2 + t ^ 2))
          ≤ (1 / T ^ 2) * (∫ t in (-Y)..Y,
              ‖∑ m ∈ S, Dm m / (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 2) +
            (1 / T ^ 2) * (∫ t in (-Y)..Y,
              ‖∑ m ∈ S, Dm m / (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 2) := h1
        _ = (2 / T ^ 2) * (∫ t in (-Y)..Y,
              ‖∑ m ∈ S, Dm m / (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 2) := by ring
        _ ≤ (2 / T ^ 2) * (C * (3 * Y * (M ^ 2 * (4032 * Real.log x / T0)))) :=
            mul_le_mul_of_nonneg_left hIntLe hnn
    have hL_le : Real.log x / T0 ≤ 64 * Real.exp (-(1 / 4) * s) := by
      have hexp : 1 + s / 4 ≤ Real.exp (s / 4) := by
        have := Real.add_one_le_exp (s / 4); linarith
      have hbase : s / 4 ≤ 1 + s / 4 := by linarith
      have hcube0 : (s / 4) ^ 3 ≤ (1 + s / 4) ^ 3 :=
        pow_le_pow_left₀ (by positivity) hbase 3
      have hcube : (1 + s / 4) ^ 3 ≤ (Real.exp (s / 4)) ^ 3 :=
        pow_le_pow_left₀ (by positivity) hexp 3
      have hcube2 : (s / 4) ^ 3 = s ^ 3 / 64 := by ring
      have he3 : (Real.exp (s / 4)) ^ 3 = Real.exp (3 * (s / 4)) := by
        rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.exp_nat_mul (s / 4) 3]
      have hs3le : s ^ 3 ≤ 64 * Real.exp (3 * (s / 4)) := by
        have h1 : (s / 4) ^ 3 ≤ Real.exp (3 * (s / 4)) := by
          rw [← he3]; exact hcube0.trans hcube
        rw [hcube2] at h1
        linarith
      have hexpneg : Real.exp (3 * (s / 4)) * Real.exp (-(3 * (s / 4))) = 1 := by
        rw [← Real.exp_add]
        have : 3 * (s / 4) + -(3 * (s / 4)) = 0 := by ring
        rw [this, Real.exp_zero]
      have hexpneg2 : Real.exp (-s) = Real.exp (-(3 * (s / 4))) * Real.exp (-(1 / 4) * s) := by
        rw [← Real.exp_add]; congr 1; ring
      calc Real.log x / T0 = s ^ 3 * Real.exp (-s) := by
            rw [← hs3, hT0def, div_eq_mul_inv, ← Real.exp_neg]
        _ = s ^ 3 * (Real.exp (-(3 * (s / 4))) * Real.exp (-(1 / 4) * s)) := by rw [hexpneg2]
        _ = (s ^ 3 * Real.exp (-(3 * (s / 4)))) * Real.exp (-(1 / 4) * s) := by ring
        _ ≤ (64 * Real.exp (3 * (s / 4)) * Real.exp (-(3 * (s / 4)))) * Real.exp (-(1 / 4) * s) := by
            apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
            exact mul_le_mul_of_nonneg_right hs3le (Real.exp_pos _).le
        _ = 64 * Real.exp (-(1 / 4) * s) := by
            have h1 : 64 * Real.exp (3 * (s / 4)) * Real.exp (-(3 * (s / 4))) * Real.exp (-(1 / 4) * s)
                = 64 * (Real.exp (3 * (s / 4)) * Real.exp (-(3 * (s / 4)))) * Real.exp (-(1 / 4) * s) := by
              ring
            rw [h1, hexpneg]
            ring
    have hMDnn : 0 ≤ M ^ 2 * (Y / T ^ 2) :=
      mul_nonneg (sq_nonneg M) (div_nonneg hY0.le hT2pos.le)
    have hK0 : 0 ≤ max (24192 * 64 * C) (Real.exp 10000) :=
      le_trans (Real.exp_pos _).le (le_max_right _ _)
    have hfinal_bound : I52[S, fun m : ℕ => Dm m, T, T0, Y]
        ≤ max (24192 * 64 * C) (Real.exp 10000) * (M ^ 2 * (Y / T ^ 2)) *
            Real.exp (-(1 / 4) * s) := by
      refine hI52_bound.trans ?_
      have hcalc : (2 / T ^ 2) * (C * (3 * Y * (M ^ 2 * (4032 * Real.log x / T0))))
          = 24192 * C * (M ^ 2 * (Y / T ^ 2)) * (Real.log x / T0) := by ring
      rw [hcalc]
      have hCnn : 0 ≤ 24192 * C * (M ^ 2 * (Y / T ^ 2)) :=
        mul_nonneg (mul_nonneg (by norm_num) hC0) hMDnn
      calc 24192 * C * (M ^ 2 * (Y / T ^ 2)) * (Real.log x / T0)
          ≤ 24192 * C * (M ^ 2 * (Y / T ^ 2)) * (64 * Real.exp (-(1 / 4) * s)) :=
            mul_le_mul_of_nonneg_left hL_le hCnn
        _ = (24192 * 64 * C) * (M ^ 2 * (Y / T ^ 2)) * Real.exp (-(1 / 4) * s) := by ring
        _ ≤ max (24192 * 64 * C) (Real.exp 10000) * (M ^ 2 * (Y / T ^ 2)) *
              Real.exp (-(1 / 4) * s) := by
            apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
            apply mul_le_mul_of_nonneg_right _ hMDnn
            exact le_max_left _ _
    change I52[S, fun m : ℕ => Dm m, T, T0, Y] ≤
      max (24192 * 64 * C) (Real.exp 10000) * Real.log x ^ (1 : ℝ) *
          (I52[S, fun m : ℕ => (c m : ℂ) * χ m, T, Real.exp (1 / 2 * s), Y] +
           Real.sqrt (I52[S, fun m : ℕ => (c m : ℂ) * χ m, T, Real.exp (1 / 2 * s), Y] *
             (M ^ 2 * (Y / T ^ 2)))) +
        max (24192 * 64 * C) (Real.exp 10000) * (M ^ 2 * (Y / T ^ 2)) *
          Real.exp (-(1 / 4) * s)
    have hT1Y : Real.exp (1 / 2 * s) ≤ Y := by
      refine le_trans ?_ hT0Y
      apply Real.exp_le_exp.mpr
      linarith
    have hFnn : 0 ≤ I52[S, fun m : ℕ => (c m : ℂ) * χ m, T, Real.exp (1 / 2 * s), Y] := by
      apply add_nonneg
      · apply intervalIntegral.integral_nonneg (by linarith)
        intro t ht; positivity
      · apply intervalIntegral.integral_nonneg hT1Y
        intro t ht; positivity
    have hsqrtnn : 0 ≤ Real.sqrt (I52[S, fun m : ℕ => (c m : ℂ) * χ m, T, Real.exp (1 / 2 * s), Y] *
        (M ^ 2 * (Y / T ^ 2))) := Real.sqrt_nonneg _
    have hfirstnn : 0 ≤ max (24192 * 64 * C) (Real.exp 10000) * Real.log x ^ (1 : ℝ) *
        (I52[S, fun m : ℕ => (c m : ℂ) * χ m, T, Real.exp (1 / 2 * s), Y] +
          Real.sqrt (I52[S, fun m : ℕ => (c m : ℂ) * χ m, T, Real.exp (1 / 2 * s), Y] *
            (M ^ 2 * (Y / T ^ 2)))) := by
      apply mul_nonneg
      · apply mul_nonneg hK0
        exact Real.rpow_nonneg hL0 1
      · linarith
    exact hfinal_bound.trans (le_add_of_nonneg_left hfirstnn)

/-- The top shifts of the far piece of the truncation under display 5.2 of P0069
page 43. Shifts `2Y ≤ u ≤ Y^3` of the height: for `|t| ≤ Y` the shifted height has
modulus at least Y, outside the range of F. On a dyadic block `u ~ V ≥ 2Y` Cauchy's inequality
and the mean value theorem of Montgomery Vaughan, Multiplicative Number Theory I, Section 7.1
Corollary 3 give `≪ M^2`, there are at most `3 L` blocks, and the weight has integral at most
`π/T2`, in all `M^2 D L^2 T2/Y`, below `M^2 D exp(-L^(1/3)/4)` since `T2/Y = 1/(qQ)` is a
negative power of x. -/
theorem leaf_far_top {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1 / 10 ^ 8) :
    ∃ K k : ℝ, 0 ≤ K ∧ 0 ≤ k ∧ ∀ x : ℝ, K ≤ x → ∀ q : ℕ, 1 ≤ q → q ≤ sieveQ ε x →
      ∀ (c : ℕ → ℝ) (M : ℝ), (∀ m ∈ rightInterval ε x, |c m| ≤ M) →
      ∀ i ∈ Finset.Icc ⌊x ^ (11 / 20 + ε)⌋₊ ⌊2 * x ^ (11 / 20 + ε)⌋₊,
      I52[rightInterval ε x,
          fun m : ℕ => ((c m * (cutWeight ((x ^ (11 / 20 + ε)) ^ 3) ((i : ℝ) + 1 / 2) m -
              cutWeight (2 * x ^ (11 / 20 + ε)) ((i : ℝ) + 1 / 2) m) : ℝ) : ℂ) *
            (1 : DirichletCharacter ℂ q) (m : ZMod q),
          x ^ (11 / 20 + ε) / (q * sieveQ ε x), Real.exp (Real.log x ^ (1 / 3 : ℝ)),
          x ^ (11 / 20 + ε)] ≤
        K * Real.log x ^ k *
          (I52[rightInterval ε x,
              fun m : ℕ => (c m : ℂ) * (1 : DirichletCharacter ℂ q) (m : ZMod q),
              x ^ (11 / 20 + ε) / (q * sieveQ ε x),
              Real.exp (1 / 2 * Real.log x ^ (1 / 3 : ℝ)), x ^ (11 / 20 + ε)] +
           Real.sqrt (I52[rightInterval ε x,
              fun m : ℕ => (c m : ℂ) * (1 : DirichletCharacter ℂ q) (m : ZMod q),
              x ^ (11 / 20 + ε) / (q * sieveQ ε x),
              Real.exp (1 / 2 * Real.log x ^ (1 / 3 : ℝ)), x ^ (11 / 20 + ε)] *
             (M ^ 2 * (x ^ (11 / 20 + ε) / (x ^ (11 / 20 + ε) / (q * sieveQ ε x)) ^ 2)))) +
        K * (M ^ 2 * (x ^ (11 / 20 + ε) / (x ^ (11 / 20 + ε) / (q * sieveQ ε x)) ^ 2)) *
          Real.exp (-(1 / 4) * Real.log x ^ (1 / 3 : ℝ)) := by
  exact Task792FarTop.far_top hε hε8

/-- The far piece of the truncation under display 5.2 of P0069 page 43 from its middle and
top shifts. Same type as the parent LEAF `Fable1129M1CutSteps.leaf_cut_main_far`.
CONDITIONAL ON the two LEAFs `leaf_far_mid` and `leaf_far_top`. -/
theorem leaf_cut_main_far_of_steps {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1 / 10 ^ 8) :
    ∃ K k : ℝ, 0 ≤ K ∧ 0 ≤ k ∧ ∀ x : ℝ, K ≤ x → ∀ q : ℕ, 1 ≤ q → q ≤ sieveQ ε x →
      ∀ (c : ℕ → ℝ) (M : ℝ), (∀ m ∈ rightInterval ε x, |c m| ≤ M) →
      ∀ i ∈ Finset.Icc ⌊x ^ (11 / 20 + ε)⌋₊ ⌊2 * x ^ (11 / 20 + ε)⌋₊,
      I52[rightInterval ε x,
          fun m : ℕ => ((c m * (cutWeight ((x ^ (11 / 20 + ε)) ^ 3) ((i : ℝ) + 1 / 2) m -
              cutWeight (Real.exp (Real.log x ^ (1 / 3 : ℝ)) / 2) ((i : ℝ) + 1 / 2) m) : ℝ) : ℂ) *
            (1 : DirichletCharacter ℂ q) (m : ZMod q),
          x ^ (11 / 20 + ε) / (q * sieveQ ε x), Real.exp (Real.log x ^ (1 / 3 : ℝ)),
          x ^ (11 / 20 + ε)] ≤
        K * Real.log x ^ k *
          (I52[rightInterval ε x,
              fun m : ℕ => (c m : ℂ) * (1 : DirichletCharacter ℂ q) (m : ZMod q),
              x ^ (11 / 20 + ε) / (q * sieveQ ε x),
              Real.exp (1 / 2 * Real.log x ^ (1 / 3 : ℝ)), x ^ (11 / 20 + ε)] +
           Real.sqrt (I52[rightInterval ε x,
              fun m : ℕ => (c m : ℂ) * (1 : DirichletCharacter ℂ q) (m : ZMod q),
              x ^ (11 / 20 + ε) / (q * sieveQ ε x),
              Real.exp (1 / 2 * Real.log x ^ (1 / 3 : ℝ)), x ^ (11 / 20 + ε)] *
             (M ^ 2 * (x ^ (11 / 20 + ε) / (x ^ (11 / 20 + ε) / (q * sieveQ ε x)) ^ 2)))) +
        K * (M ^ 2 * (x ^ (11 / 20 + ε) / (x ^ (11 / 20 + ε) / (q * sieveQ ε x)) ^ 2)) *
          Real.exp (-(1 / 4) * Real.log x ^ (1 / 3 : ℝ)) := by
  obtain ⟨K1, k1, hK1, hk1, hmid⟩ := leaf_far_mid hε hε8
  obtain ⟨K2, k2, hK2, hk2, htop⟩ := leaf_far_top hε hε8
  refine ⟨3 * K1 + 3 * K2 + Real.exp 8, k1 + k2, by positivity, by positivity,
    fun x hx q hq hqs c M hc i hi => ?_⟩
  have he8 : Real.exp 8 ≤ x := by linarith
  have hxK1 : K1 ≤ x := by linarith [Real.exp_pos 8]
  have hxK2 : K2 ≤ x := by linarith [Real.exp_pos 8]
  have hx0 : 0 < x := lt_of_lt_of_le (Real.exp_pos 8) he8
  have hl1 : 1 ≤ Real.log x := by
    rw [Real.le_log_iff_exp_le hx0]
    exact le_trans (Real.exp_le_exp.mpr (by norm_num)) he8
  have hY : 0 < x ^ (11 / 20 + ε) := Real.rpow_pos_of_pos hx0 _
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  have hs : (0 : ℝ) < sieveQ ε x := by exact_mod_cast lt_of_lt_of_le hq hqs
  have hT : 0 < x ^ (11 / 20 + ε) / (q * sieveQ ε x) := div_pos hY (by positivity)
  have hD : 0 ≤ M ^ 2 * (x ^ (11 / 20 + ε) / (x ^ (11 / 20 + ε) / (q * sieveQ ε x)) ^ 2) := by
    positivity
  have hT0Y := exp_cuberoot_le_Y hε he8
  have hlp : 0 ≤ Real.log x ^ (1 / 3 : ℝ) := Real.rpow_nonneg (by linarith) _
  have hT10 : Real.exp (1 / 2 * Real.log x ^ (1 / 3 : ℝ)) ≤
      Real.exp (Real.log x ^ (1 / 3 : ℝ)) := Real.exp_le_exp.mpr (by linarith)
  have hT1Y := hT10.trans hT0Y
  have h3 := int52_three (rightInterval ε x) (rightInterval ε x)
    (fun m : ℕ => ((c m * (cutWeight ((x ^ (11 / 20 + ε)) ^ 3) ((i : ℝ) + 1 / 2) m -
        cutWeight (Real.exp (Real.log x ^ (1 / 3 : ℝ)) / 2) ((i : ℝ) + 1 / 2) m) : ℝ) : ℂ) * (1 : DirichletCharacter ℂ q) (m : ZMod q))
    (fun _ : ℕ => (0 : ℂ))
    (fun m : ℕ => ((c m * (cutWeight (2 * x ^ (11 / 20 + ε)) ((i : ℝ) + 1 / 2) m -
        cutWeight (Real.exp (Real.log x ^ (1 / 3 : ℝ)) / 2) ((i : ℝ) + 1 / 2) m) : ℝ) : ℂ) * (1 : DirichletCharacter ℂ q) (m : ZMod q))
    (fun m : ℕ => ((c m * (cutWeight ((x ^ (11 / 20 + ε)) ^ 3) ((i : ℝ) + 1 / 2) m -
        cutWeight (2 * x ^ (11 / 20 + ε)) ((i : ℝ) + 1 / 2) m) : ℝ) : ℂ) * (1 : DirichletCharacter ℂ q) (m : ZMod q))
    hT hT0Y
    (fun t => by
      simp only [zero_div, Finset.sum_const_zero, mul_zero, zero_add]
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun m _ => ?_
      push_cast
      ring)
  have hF := add_nonneg
    (integral52_nonneg (rightInterval ε x)
      (fun m : ℕ => (c m : ℂ) * (1 : DirichletCharacter ℂ q) (m : ZMod q))
      (x ^ (11 / 20 + ε) / (q * sieveQ ε x)) (neg_le_neg hT1Y))
    (integral52_nonneg (rightInterval ε x)
      (fun m : ℕ => (c m : ℂ) * (1 : DirichletCharacter ℂ q) (m : ZMod q))
      (x ^ (11 / 20 + ε) / (q * sieveQ ε x)) hT1Y)
  have hn := hmid x hxK1 q hq hqs c M hc i hi
  have hf := htop x hxK2 q hq hqs c M hc i hi
  exact main_arith h3 (int52_zero _ _ _ _) hF hl1 hk1 hk2 hK1 hK2 (Real.exp_pos 8).le hD
    (Real.exp_pos _).le hn hf

example : type_of% @leaf_cut_main_far_of_steps =
    type_of% @Fable1129M1CutSteps.leaf_cut_main_far := rfl

end LeanLab.BHP1997.Fable1129M1CutFar
