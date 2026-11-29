import LeanLab.ExceptionalSet.Decomp1539a
import LeanLab.Perelli1996.Kernel

/-!
The partial summation and arc tail steps of Montgomery and Vaughan 1975.
Page 364, display 6.10 in the exceptional character case.
https://doi.org/10.4064/aa-27-1-353-370
AI wrote the Lean code. Goldbach is open.
-/

namespace LeanLab.ExceptionalSet.Task736

open Finset MeasureTheory
open LeanLab.ExceptionalSet.U1539 (eC norm_eC)
open LeanLab.Perelli1996

/-- Partial summation bounds an exponential sum with decreasing nonnegative weights. -/
theorem norm_weighted_sum_le_prefix (w : ℕ → ℝ) (g : ℕ → ℂ) (L : ℕ) (B : ℝ)
    (hw : ∀ n, 0 ≤ w n) (hmono : Antitone w)
    (hg : ∀ n, ‖∑ i ∈ range n, g i‖ ≤ B) :
    ‖∑ i ∈ range L, w i • g i‖ ≤ w 0 * B := by
  rw [Finset.sum_range_by_parts]
  calc
    _ ≤ ‖w (L - 1) • ∑ i ∈ range L, g i‖ +
        ‖∑ i ∈ range (L - 1), (w (i + 1) - w i) • ∑ j ∈ range (i + 1), g j‖ :=
      norm_sub_le _ _
    _ ≤ w (L - 1) * B + ∑ i ∈ range (L - 1), (w i - w (i + 1)) * B := by
      refine add_le_add ?_ ((norm_sum_le _ _).trans (sum_le_sum fun i _ => ?_))
      · rw [norm_smul, Real.norm_of_nonneg (hw _)]
        exact mul_le_mul_of_nonneg_left (hg L) (hw _)
      · have hm := hmono (Nat.le_succ i)
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonpos (sub_nonpos.mpr hm), neg_sub]
        exact mul_le_mul_of_nonneg_left (hg _) (sub_nonneg.mpr hm)
    _ = _ := by
      rw [← Finset.sum_mul]
      have telescopes (n : ℕ) :
          ∑ i ∈ range n, (w i - w (i + 1)) = w 0 - w n := by
        induction n with
        | zero => simp
        | succ n ih => rw [Finset.sum_range_succ, ih]; ring
      rw [telescopes]
      ring

/-- The reciprocal bound for a decreasing power-weighted geometric sum. -/
theorem norm_weighted_geometric_le (β : ℝ) (hβ : β ≤ 1) (a L : ℕ) (ha : 1 ≤ a)
    (x : ℝ) (hx : x ≠ 0) (hhalf : |x| ≤ 1 / 2) :
    ‖∑ i ∈ range L, ((a + i : ℕ) : ℝ) ^ (β - 1) • eC (x * (a + i : ℕ))‖ ≤
      1 / (2 * |x|) := by
  let w (i : ℕ) := ((a + i : ℕ) : ℝ) ^ (β - 1)
  have hw₀ : w 0 ≤ 1 := by
    dsimp [w]
    exact Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast (show 1 ≤ a + 0 by omega))
      (by linarith)
  have hg (n : ℕ) :
      ‖∑ i ∈ range n, eC (x * ((a + i : ℕ) : ℝ))‖ ≤ 1 / (2 * |x|) := by
    have he (i : ℕ) : eC (x * ((a + i : ℕ) : ℝ)) = Kernel.e (((a + i : ℕ) : ℝ) * x) := by
      unfold eC Kernel.e
      congr 1
      push_cast
      ring
    simp_rw [he]
    exact Kernel.norm_T_le_inv a n hx hhalf
  refine (norm_weighted_sum_le_prefix w _ L _ (fun i => by dsimp [w]; positivity)
    ?_ hg).trans ?_
  · intro i j hij
    apply Real.rpow_le_rpow_of_nonpos
    · exact_mod_cast (show 0 < a + i by omega)
    · exact_mod_cast Nat.add_le_add_left hij a
    · linarith
  · exact mul_le_of_le_one_left (by positivity) hw₀

/-- A right tail bound for a continuous integrand with quadratic reciprocal decay. -/
private theorem integral_right_tail_le (f : ℝ → ℂ) (hf : Continuous f)
    {d : ℝ} (hd : 0 < d) (hhalf : d ≤ 1 / 2)
    (h : ∀ x ∈ Set.Icc d (1 / 2), ‖f x‖ ≤ 1 / (4 * x ^ 2)) :
    ‖∫ x in d..(1 / 2 : ℝ), f x‖ ≤ 1 / (4 * d) := by
  have hnz : (0 : ℝ) ∉ Set.uIcc d (1 / 2) := by
    rw [Set.uIcc_of_le hhalf]
    exact fun hx => (not_le_of_gt hd) hx.1
  have hg : IntervalIntegrable (fun x : ℝ => (x ^ 2)⁻¹) volume d (1 / 2) := by
    apply ContinuousOn.intervalIntegrable
    exact ContinuousOn.inv₀ (by fun_prop) (fun x hx =>
      pow_ne_zero _ (fun he => hnz (he ▸ hx)))
  have hmono := intervalIntegral.integral_mono_on hhalf (hf.norm.intervalIntegrable _ _)
    (hg.const_mul (1 / 4 : ℝ))
    (fun x hx => by simpa only [one_div, mul_inv] using h x hx)
  have hz := integral_zpow (a := d) (b := (1 / 2 : ℝ)) (n := (-2 : ℤ))
    (Or.inr ⟨by norm_num, hnz⟩)
  norm_num [zpow_neg, zpow_ofNat] at hz
  rw [intervalIntegral.integral_const_mul, hz] at hmono
  calc
    _ ≤ ∫ x in d..(1 / 2 : ℝ), ‖f x‖ := intervalIntegral.norm_integral_le_integral_norm hhalf
    _ ≤ (1 / 4 : ℝ) * (d⁻¹ - 2) := by linarith
    _ ≤ 1 / (4 * d) := by
      have he : 1 / (4 * d) = (1 / 4 : ℝ) * d⁻¹ := by field_simp
      rw [he]
      linarith

/-- For a continuous one-periodic integrand the arc error is controlled by the two tails. -/
theorem norm_arc_sub_period_le (f : ℝ → ℂ) (hf : Continuous f) (hp : Function.Periodic f 1)
    {d : ℝ} (hd : 0 < d) (hhalf : d ≤ 1 / 2)
    (h : ∀ x, d ≤ |x| → |x| ≤ 1 / 2 → ‖f x‖ ≤ 1 / (4 * x ^ 2)) :
    ‖(∫ x in (-d)..d, f x) - ∫ x in (0 : ℝ)..1, f x‖ ≤ 1 / (2 * d) := by
  have hpos : ‖∫ x in d..(1 / 2 : ℝ), f x‖ ≤ 1 / (4 * d) :=
    integral_right_tail_le f hf hd hhalf (fun x hx => h x
      (by rw [abs_of_nonneg (hd.le.trans hx.1)]; exact hx.1)
      (by rw [abs_of_nonneg (hd.le.trans hx.1)]; exact hx.2))
  have hneg : ‖∫ x in (-(1 / 2) : ℝ)..(-d), f x‖ ≤ 1 / (4 * d) := by
    have hh := integral_right_tail_le (fun x : ℝ => f (-x)) (hf.comp continuous_neg) hd hhalf
      (fun x hx => by
        have hx0 := hd.le.trans hx.1
        simpa only [abs_neg, abs_of_nonneg hx0, neg_sq] using
          h (-x) (by rw [abs_neg, abs_of_nonneg hx0]; exact hx.1)
            (by rw [abs_neg, abs_of_nonneg hx0]; exact hx.2))
    simpa only [intervalIntegral.integral_comp_neg] using hh
  have hperiod : (∫ x in (-(1 / 2) : ℝ)..(1 / 2 : ℝ), f x) = ∫ x in (0 : ℝ)..1, f x := by
    convert hp.intervalIntegral_add_eq (-(1 / 2)) 0 using 1 <;> norm_num
  have hL := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
    (hf.intervalIntegrable (-(1 / 2)) (-d)) (hf.intervalIntegrable (-d) d)
  have hR := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
    (hf.intervalIntegrable (-(1 / 2)) d) (hf.intervalIntegrable d (1 / 2))
  have he : (∫ x in (-d)..d, f x) - ∫ x in (0 : ℝ)..1, f x =
      -((∫ x in (-(1 / 2) : ℝ)..(-d), f x) + ∫ x in d..(1 / 2 : ℝ), f x) := by
    rw [← hperiod, ← hR, ← hL]
    abel
  rw [he, norm_neg]
  exact (norm_add_le _ _).trans (by linarith [add_le_add hneg hpos, show
    (1 / (4 * d : ℝ)) + 1 / (4 * d) = 1 / (2 * d) by field_simp; ring])

#print axioms integral_right_tail_le

end LeanLab.ExceptionalSet.Task736
