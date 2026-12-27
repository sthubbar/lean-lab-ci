/-
OPUS-EXCS. Refutation of the leaf `leaf_fejer_sum_representation` of
ExceptionalSet/SPLIT_leaf_one_sided_majorant.lean, line 440.

The statement below is the target statement copied verbatim, under a negation and with
its arguments turned into universally quantified variables. `eC` is the real
definition, imported from State1539Data264, which is the `eC` the target file opens.

Why it fails: the integrand on the right is a function of `x - t` alone, so after the
change of variable `u = x - t` and the period one of both factors, the right side does
not depend on `x`. The left side does. With `a = 0`, `b = 1 / 4`, `s = 0`, `H = 2` the
left side is `12 * re (I₁ * eC x)` with `I₁ = (1 - I) / (2 π)`, which takes the values
`6 / π` at `x = 0` and `-6 / π` at `x = 1 / 2`. AI wrote this file.
-/
import LeanLab.ExceptionalSet.State1539Data264

namespace LeanLab.ExceptionalSet.OpusEXCS
open MeasureTheory Set Real
open LeanLab.ExceptionalSet.U1539 (eC)

private lemma eC_add_nat (y : ℝ) (n : ℕ) : eC (y + n) = eC y := by
  unfold eC
  push_cast
  rw [mul_add, Complex.exp_add]
  have h := Complex.exp_nat_mul_two_pi_mul_I n
  rw [show 2 * (π : ℂ) * Complex.I * (n : ℂ) = n * (2 * π * Complex.I) by ring, h, mul_one]

private lemma fejer_shift (c w : ℝ) (H : ℕ) (x : ℝ) :
    (∫ t in (0 : ℝ)..1,
        (1 / (H : ℝ)) * ‖∑ k ∈ Finset.range H, eC (((k : ℝ) + 1) * (x - t))‖ ^ 2 *
          (if Int.fract (x - t - c) < w then (1 : ℝ) else 0)) =
      ∫ t in (0 : ℝ)..1,
        (1 / (H : ℝ)) * ‖∑ k ∈ Finset.range H, eC (((k : ℝ) + 1) * t)‖ ^ 2 *
          (if Int.fract (t - c) < w then (1 : ℝ) else 0) := by
  set G : ℝ → ℝ := fun u =>
    (1 / (H : ℝ)) * ‖∑ k ∈ Finset.range H, eC (((k : ℝ) + 1) * u)‖ ^ 2 *
      (if Int.fract (u - c) < w then (1 : ℝ) else 0) with hGdef
  have hG : Function.Periodic G 1 := by
    intro u
    simp only [hGdef]
    have hs : ∑ k ∈ Finset.range H, eC (((k : ℝ) + 1) * (u + 1)) =
        ∑ k ∈ Finset.range H, eC (((k : ℝ) + 1) * u) := by
      refine Finset.sum_congr rfl fun k _ => ?_
      have : ((k : ℝ) + 1) * (u + 1) = ((k : ℝ) + 1) * u + ((k + 1 : ℕ) : ℝ) := by
        push_cast; ring
      rw [this, eC_add_nat]
    have hf : Int.fract (u + 1 - c) = Int.fract (u - c) := by
      rw [show u + 1 - c = (u - c) + 1 by ring, Int.fract_add_one]
    rw [hs, hf]
  change (∫ t in (0 : ℝ)..1, G (x - t)) = ∫ t in (0 : ℝ)..1, G t
  rw [intervalIntegral.integral_comp_sub_left G x]
  have h := hG.intervalIntegral_add_eq (x - 1) 0
  simpa using h

private lemma eC_neg_eq (y : ℝ) : eC (-y) = Complex.exp ((-2 * π * Complex.I) * y) := by
  unfold eC
  congr 1
  push_cast
  ring

private lemma I1_value :
    (∫ y in (0 : ℝ)..1, (if Int.fract y < 1 / 4 then (1 : ℂ) else 0) * eC (-y)) =
      (1 - Complex.I) / (2 * π) := by
  rw [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo]
  rw [setIntegral_congr_fun measurableSet_Ioo
    (g := Set.indicator (Set.Iio (1 / 4 : ℝ)) (fun y => eC (-y)))]
  · rw [integral_indicator measurableSet_Iio, Measure.restrict_restrict measurableSet_Iio]
    have hset : Set.Iio (1 / 4 : ℝ) ∩ Set.Ioo 0 1 = Set.Ioo 0 (1 / 4) := by
      ext y
      simp only [Set.mem_inter_iff, Set.mem_Iio, Set.mem_Ioo]
      constructor
      · rintro ⟨h1, h2, _⟩; exact ⟨h2, h1⟩
      · rintro ⟨h1, h2⟩; exact ⟨h2, h1, by linarith⟩
    rw [hset, ← integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1 / 4)]
    simp_rw [eC_neg_eq]
    have hc : (-2 * (π : ℂ) * Complex.I) ≠ 0 := by
      have : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
      simp [this, Complex.I_ne_zero]
    rw [integral_exp_mul_complex hc]
    simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero]
    have e1 : (-2 * (π : ℂ) * Complex.I) * ((1 / 4 : ℝ) : ℂ) = ((-(π / 2) : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    rw [e1, Complex.exp_mul_I]
    push_cast
    rw [Complex.cos_neg, Complex.sin_neg, Complex.cos_pi_div_two, Complex.sin_pi_div_two]
    have : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
    field_simp
    ring_nf
    rw [Complex.I_sq]
    ring
  · intro y hy
    have hf : Int.fract y = y := Int.fract_eq_self.2 ⟨hy.1.le, hy.2⟩
    simp only [Set.indicator, Set.mem_Iio, hf]
    split_ifs <;> simp

theorem not_leaf_fejer_sum_representation :
    ¬ (∀ (a b s : ℝ) (H : ℕ) (hH : 1 ≤ H) (x : ℝ) (F : ℕ → ℂ)
      (hF : ∀ h, F h =
        (2 * 12 * (1 - ((h : ℝ) + 1) / (H : ℝ))) •
          ∫ y in (0 : ℝ)..1,
            (if Int.fract (y - (a - s)) < b - a + 2 * s then (1 : ℂ) else 0) *
              eC (-(((h : ℝ) + 1) * y))),
      (∑ h ∈ Finset.range H, (F h * eC (((h : ℝ) + 1) * x)).re) =
        12 * (∫ t in (0 : ℝ)..1,
          (1 / (H : ℝ)) * ‖∑ k ∈ Finset.range H, eC (((k : ℝ) + 1) * (x - t))‖ ^ 2 *
            (if Int.fract (x - t - (a - s)) < b - a + 2 * s then (1 : ℝ) else 0))
        - 12 * (∫ y in (0 : ℝ)..1,
            (if Int.fract (y - (a - s)) < b - a + 2 * s then (1 : ℝ) else 0))) := by
  intro hall
  let F : ℕ → ℂ := fun h =>
    (2 * 12 * (1 - ((h : ℝ) + 1) / ((2 : ℕ) : ℝ))) •
      ∫ y in (0 : ℝ)..1,
        (if Int.fract (y - (0 - 0)) < 1 / 4 - 0 + 2 * 0 then (1 : ℂ) else 0) *
          eC (-(((h : ℝ) + 1) * y))
  have h0 := hall 0 (1 / 4) 0 2 (by norm_num) 0 F (fun h => rfl)
  have h1 := hall 0 (1 / 4) 0 2 (by norm_num) (1 / 2) F (fun h => rfl)
  rw [fejer_shift] at h0 h1
  have hL : (∑ h ∈ Finset.range 2, (F h * eC (((h : ℝ) + 1) * 0)).re) =
      ∑ h ∈ Finset.range 2, (F h * eC (((h : ℝ) + 1) * (1 / 2))).re := by
    rw [h0, h1]
  set I1 : ℂ := ∫ y in (0 : ℝ)..1, (if Int.fract y < 1 / 4 then (1 : ℂ) else 0) * eC (-y)
    with hI1def
  have hF0 : F 0 = (12 : ℝ) • I1 := by
    simp only [F, hI1def]
    norm_num
  have hF1 : F 1 = 0 := by
    simp only [F]
    norm_num
  have he0 : eC ((((0 : ℕ) : ℝ) + 1) * 0) = 1 := by
    simp [eC]
  have he1 : eC ((((0 : ℕ) : ℝ) + 1) * (1 / 2)) = -1 := by
    unfold eC
    rw [show 2 * (π : ℂ) * Complex.I * (((((0 : ℕ) : ℝ) + 1) * (1 / 2) : ℝ) : ℂ) = π * Complex.I by
      push_cast; ring]
    exact Complex.exp_pi_mul_I
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_succ, Finset.sum_range_zero, Finset.sum_range_zero] at hL
  simp only [Nat.cast_one] at hL
  rw [hF1] at hL
  rw [he0, he1, hF0] at hL
  simp only [zero_mul, Complex.zero_re, add_zero, zero_add, mul_one, mul_neg,
    Complex.neg_re, Complex.smul_re, smul_eq_mul] at hL
  have hre : I1.re = 0 := by linarith
  rw [hI1def, I1_value] at hre
  have hpi : (0 : ℝ) < π := Real.pi_pos
  have : ((1 - Complex.I) / (2 * (π : ℂ))).re = 1 / (2 * π) := by
    rw [show (2 * (π : ℂ)) = ((2 * π : ℝ) : ℂ) by push_cast; ring, Complex.div_ofReal_re]
    simp
  rw [this] at hre
  have : (0 : ℝ) < 1 / (2 * π) := by positivity
  linarith

#print axioms not_leaf_fejer_sum_representation

end LeanLab.ExceptionalSet.OpusEXCS
