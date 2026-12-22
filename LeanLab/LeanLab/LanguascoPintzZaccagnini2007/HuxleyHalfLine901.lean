import LeanLab.LanguascoPintzZaccagnini2007.HuxleyEnvelope901
import LeanLab.LanguascoPintzZaccagnini2007.MontgomeryKernel855

/-!
Huxley 1972 page 169. The estimate on the half line controls the shifted detector integral.

AI wrote the Lean code. Goldbach is open.
-/

namespace LeanLab.LPZ2007

open Complex Finset Filter MeasureTheory Real
open LeanLab.BHP1997
open scoped ArithmeticFunction.Moebius Topology

/-- Huxley 1972 page 169, display 6.1. The truncated Möbius polynomial
on the half line is bounded by twice the square root of its cutoff. -/
theorem huxley_display61_901 (X : ℕ) (s : ℂ) (hs : s.re = 1 / 2) :
    ‖∑ n ∈ Finset.Icc 1 X, (μ n : ℂ) * (n : ℂ) ^ (-s)‖ ≤ 2 * Real.sqrt X := by
  have hterm (n : ℕ) (hn : n ∈ Finset.Icc 1 X) :
      ‖(μ n : ℂ) * (n : ℂ) ^ (-s)‖ ≤ 2 * (Real.sqrt n - Real.sqrt ((n : ℝ) - 1)) := by
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (Finset.mem_Icc.mp hn).1
    have hn0 : (0 : ℝ) < n := by linarith
    have hμ : (↑|μ n| : ℝ) ≤ 1 := by
      exact_mod_cast (ArithmeticFunction.abs_moebius_le_one (n := n))
    rw [norm_mul, Complex.norm_intCast, ← Int.cast_abs, ← Complex.ofReal_natCast,
      Complex.norm_cpow_eq_rpow_re_of_pos hn0, Complex.neg_re, hs,
      Real.rpow_neg hn0.le, ← Real.sqrt_eq_rpow]
    have hR : 0 < Real.sqrt (n : ℝ) := sqrt_pos.mpr hn0
    refine (mul_le_mul_of_nonneg_right hμ (by positivity)).trans ?_
    rw [one_mul, inv_le_iff_one_le_mul₀ hR]
    have hsq := sq_sqrt (Nat.cast_nonneg (α := ℝ) n)
    have hsq' := sq_sqrt (show 0 ≤ (n : ℝ) - 1 by linarith)
    nlinarith [sq_nonneg (Real.sqrt (n : ℝ) - Real.sqrt ((n : ℝ) - 1))]
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum hterm).trans_eq ?_)
  rw [← Finset.mul_sum]
  congr 1
  clear hterm
  induction X with
  | zero => simp
  | succ X ih =>
      rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ X + 1), ih]
      push_cast
      simp

/-- The left line of Huxley 1972 page 166. A power bound for zeta on
the half line yields a corresponding bound for the shifted integral.
CONDITIONAL ON the stated half-line power bound. -/
theorem huxley_left_integral_of_half_bound901 :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (ν B Y T : ℝ),
      0 ≤ ν → ν ≤ 1 → 0 ≤ B → 0 < Y → 2 ≤ T →
      (∀ t : ℝ, ‖riemannZeta (1 / 2 + (t : ℂ) * I)‖ ≤ B * (|t| + 2) ^ ν) →
      ∀ (ρ : ℂ), 5 / 6 ≤ ρ.re → ρ.re ≤ 1 → |ρ.im| ≤ T → ∀ X : ℕ,
      let M (s : ℂ) := ∑ n ∈ Finset.Icc 1 X, (μ n : ℂ) * (n : ℂ) ^ (-s)
      let F (w : ℂ) := riemannZeta (ρ + w) * M (ρ + w) * (Y : ℂ) ^ w * Gamma w
      ‖VerticalIntegral' F (1 / 2 - ρ.re)‖ ≤
        C * B * Real.sqrt X * Y ^ (1 / 2 - ρ.re) * (T + 3) ^ ν := by
  obtain ⟨G, hG, hgamma⟩ := Decomp560a.Gamma_bounded_on_positive_strip
    (by norm_num : (0 : ℝ) < 3) (by norm_num : (3 : ℝ) ≤ 6)
  let K : ℝ := G / (1 / 4 : ℝ) ^ 4
  have hK : 0 ≤ K := div_nonneg hG.le (by positivity)
  refine ⟨K, hK, ?_⟩
  intro ν B Y T hν hν' hB hY hT hz ρ hρ hρ' him X M F
  let a := 1 / 2 - ρ.re
  let w (t : ℝ) := (a : ℂ) + (t : ℂ) * I
  let D := K * B * Real.sqrt X * Y ^ a * (T + 3) ^ ν
  have ha : a ≤ -1 / 3 := by dsimp [a]; linarith
  have ha' : -1 / 2 ≤ a := by dsimp [a]; linarith
  have hD : 0 ≤ D := by dsimp [D]; positivity
  have hF (t : ℝ) : ‖F (w t)‖ ≤ (2 * D) * (1 + t ^ 2)⁻¹ := by
    have hre : (ρ + w t).re = 1 / 2 := by simp [w, a]
    have him' : (ρ + w t).im = ρ.im + t := by simp [w]
    have hwe : ρ + w t = 1 / 2 + (ρ.im + t : ℝ) * I := by
      apply Complex.ext <;> norm_num [hre, him', Complex.mul_re, Complex.mul_im]
    have harg : |ρ.im + t| + 2 ≤ (T + 3) * (1 + t ^ 2) := by
      have ht : |t| ≤ 1 + t ^ 2 := by nlinarith [sq_abs t, sq_nonneg (|t| - 1)]
      nlinarith [abs_add_le ρ.im t, mul_nonneg (show 0 ≤ T + 2 by linarith) (sq_nonneg t)]
    have hz' : ‖riemannZeta (ρ + w t)‖ ≤ B * ((T + 3) ^ ν * (1 + t ^ 2)) := by
      rw [hwe]
      refine (hz _).trans (mul_le_mul_of_nonneg_left ?_ hB)
      calc
        _ ≤ ((T + 3) * (1 + t ^ 2)) ^ ν := Real.rpow_le_rpow (by positivity) harg hν
        _ = (T + 3) ^ ν * (1 + t ^ 2) ^ ν := Real.mul_rpow (by positivity) (by positivity)
        _ ≤ _ := mul_le_mul_of_nonneg_left
          ((Real.rpow_le_rpow_of_exponent_le (by nlinarith : (1 : ℝ) ≤ 1 + t ^ 2) hν').trans_eq
            (Real.rpow_one _)) (by positivity)
    have hM := huxley_display61_901 X (ρ + w t) hre
    have hΓ := jutila_gamma_decay_task855 (by norm_num : (0 : ℝ) < 1 / 4)
      (by norm_num : (1 / 4 : ℝ) ≤ 1 / 2) hgamma (w t)
      (by simp [w]; linarith) (by simp [w]; linarith)
      (Or.inl (by simp [w, abs_of_nonpos (by linarith : a ≤ 0)]; linarith))
    have hΓ' : ‖Gamma (w t)‖ ≤ K * (1 + t ^ 2)⁻¹ ^ 2 := by simpa [K, w] using hΓ
    change ‖riemannZeta (ρ + w t) * M (ρ + w t) * (Y : ℂ) ^ w t * Gamma (w t)‖ ≤ _
    rw [norm_mul, norm_mul, norm_mul, norm_cpow_eq_rpow_re_of_pos hY, show (w t).re = a by simp [w]]
    calc
      _ ≤ B * ((T + 3) ^ ν * (1 + t ^ 2)) * (2 * Real.sqrt X) * Y ^ a *
          (K * (1 + t ^ 2)⁻¹ ^ 2) := by
        gcongr
      _ = _ := by
        dsimp [D]
        field_simp [show (1 + t ^ 2 : ℝ) ≠ 0 by positivity]
  have hIntegral := norm_integral_le_of_norm_le (integrable_inv_one_add_sq.const_mul (2 * D))
    (Filter.Eventually.of_forall hF)
  rw [integral_const_mul, integral_univ_inv_one_add_sq] at hIntegral
  change ‖(1 / (2 * (Real.pi : ℂ) * I)) * (I * ∫ t : ℝ, F (w t))‖ ≤ D
  rw [← mul_assoc]
  have hn : (1 / (2 * (Real.pi : ℂ) * I)) * I = ((1 / (2 * Real.pi) : ℝ) : ℂ) := by
    push_cast
    field_simp [ofReal_ne_zero.mpr Real.pi_ne_zero, I_ne_zero]
  rw [hn, norm_mul, norm_real, norm_of_nonneg (by positivity : 0 ≤ 1 / (2 * Real.pi))]
  apply (mul_le_mul_of_nonneg_left hIntegral (by positivity)).trans_eq
  field_simp [Real.pi_ne_zero]

#print axioms huxley_display61_901
#print axioms huxley_left_integral_of_half_bound901

end LeanLab.LPZ2007

namespace LeanLab.LPZ2007

open Complex Finset Filter Real
open scoped ArithmeticFunction.Moebius Topology

/-- Huxley 1972 page 169, displays 6.6 to 6.9. A zeta power bound on the half line
with exponent strictly below thirteen eightieths makes the shifted integral small
at the prescribed scales. CONDITIONAL ON the stated zeta bound. -/
theorem huxley_small_shift_of_half_bound901 (ν B : ℝ)
    (hν : 0 ≤ ν) (hν' : ν < 13 / 80) (hB : 0 ≤ B)
    (hz : ∀ t : ℝ, ‖riemannZeta (1 / 2 + (t : ℂ) * I)‖ ≤ B * (|t| + 2) ^ ν) :
    ∀ᶠ T : ℝ in atTop, ∀ (α : ℝ), 5 / 6 ≤ α → α ≤ 1 →
      ∀ ρ : ℂ, α ≤ ρ.re → ρ.re ≤ 1 → |ρ.im| ≤ T →
      ∀ X : ℕ, let Y := T ^ (3 / (12 * α - 4))
        (X : ℝ) ≤ T ^ (-(13 / 40 : ℝ)) * Y ^ (2 * α - 1) →
        let M (s : ℂ) := ∑ n ∈ Finset.Icc 1 X, (μ n : ℂ) * (n : ℂ) ^ (-s)
        let F (w : ℂ) := riemannZeta (ρ + w) * M (ρ + w) * (Y : ℂ) ^ w * Gamma w
        ‖VerticalIntegral' F (1 / 2 - ρ.re)‖ ≤ 1 / 3 := by
  obtain ⟨C, hC, hleft⟩ := huxley_left_integral_of_half_bound901
  have hlim : Tendsto (fun T : ℝ => (3 * C * B) * T ^ (ν - 13 / 80)) atTop (𝓝 0) := by
    simpa only [mul_zero, neg_sub] using
      (tendsto_rpow_neg_atTop (show 0 < 13 / 80 - ν by linarith)).const_mul (3 * C * B)
  filter_upwards [eventually_ge_atTop (2 : ℝ), hlim.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 3))]
    with T hT hsmall α hα hα' ρ hρ hρ' ht X Y hX M F
  let X₀ := T ^ (-(13 / 40 : ℝ)) * Y ^ (2 * α - 1)
  have ht1 : 1 < T := by linarith
  have ht0 : 0 < T := by linarith
  have hY : 1 ≤ Y := by
    dsimp [Y]
    exact one_le_rpow ht1.le (div_nonneg (by norm_num) (by linarith))
  have hy : 0 < Y := zero_lt_one.trans_le hY
  have hx : 0 < X₀ := by dsimp [X₀]; positivity
  have hscale₀ := (huxley_display69_901 α T hα ht1).1
  change X₀ ^ (-(1 / 2 : ℝ)) * Y ^ (α - 1 / 2) = T ^ (13 / 80 : ℝ) at hscale₀
  have hscale : X₀ ^ (1 / 2 : ℝ) * Y ^ (1 / 2 - α) = T ^ (-(13 / 80 : ℝ)) := by
    rw [rpow_neg ht0.le, ← hscale₀, mul_inv_rev, ← rpow_neg hx.le, ← rpow_neg hy.le, neg_neg,
      show -(α - 1 / 2) = 1 / 2 - α by ring, mul_comm]
  have hs : Real.sqrt X * Y ^ (1 / 2 - ρ.re) ≤ T ^ (-(13 / 80 : ℝ)) := by
    rw [← hscale, sqrt_eq_rpow]
    exact mul_le_mul (rpow_le_rpow (Nat.cast_nonneg X) hX (by norm_num))
      (rpow_le_rpow_of_exponent_le hY (by linarith)) (by positivity) (by positivity)
  have ht' : (T + 3) ^ ν ≤ 3 * T ^ ν := by
    calc
      _ ≤ (3 * T) ^ ν := rpow_le_rpow (by positivity) (by linarith) hν
      _ = (3 : ℝ) ^ ν * T ^ ν := mul_rpow (by norm_num) ht0.le
      _ ≤ 3 * T ^ ν := mul_le_mul_of_nonneg_right
        ((rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 3) (by linarith)).trans_eq
          (rpow_one _)) (by positivity)
  have hb := hleft ν B Y T hν (by linarith) hB hy hT hz ρ (hα.trans hρ) hρ' ht X
  refine le_of_lt (lt_of_le_of_lt (hb.trans ?_) hsmall)
  calc
    _ = C * B * (Real.sqrt X * Y ^ (1 / 2 - ρ.re)) * (T + 3) ^ ν := by ring
    _ ≤ C * B * T ^ (-(13 / 80 : ℝ)) * (3 * T ^ ν) := by
      exact mul_le_mul (mul_le_mul_of_nonneg_left hs (by positivity)) ht' (by positivity) (by positivity)
    _ = 3 * C * B * T ^ (ν - 13 / 80) := by
      rw [show ν - 13 / 80 = -(13 / 80) + ν by ring, rpow_add ht0]
      ring

#print axioms huxley_small_shift_of_half_bound901

end LeanLab.LPZ2007

namespace LeanLab.LPZ2007

open Complex Real

/-- Huxley 1972 page 169, display 6.7. Haneke's half-line estimate gives a
uniform exponent strictly below the exponent used for choosing the mollifier.
CONDITIONAL ON Haneke 1963, printed page 358. -/
theorem huxley_half_bound_of_haneke901 (A : ℝ) (hA : 0 ≤ A)
    (hHaneke : ∀ t : ℝ, Real.exp 1 ≤ |t| →
      ‖riemannZeta (1 / 2 + (t : ℂ) * I)‖ ≤
        A * |t| ^ (6 / 37 : ℝ) * Real.log (|t| + Real.exp 1)) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ t : ℝ,
      ‖riemannZeta (1 / 2 + (t : ℂ) * I)‖ ≤
        B * (|t| + 2) ^ (6 / 37 + 1 / 5920 : ℝ) := by
  let B := max 10 (11840 * A)
  have hB : 0 ≤ B := (by norm_num : 0 ≤ (10 : ℝ)).trans (le_max_left _ _)
  refine ⟨B, hB, fun t => ?_⟩
  have hpow : 1 ≤ (|t| + 2) ^ (6 / 37 + 1 / 5920 : ℝ) :=
    one_le_rpow (by linarith [abs_nonneg t]) (by norm_num)
  by_cases ht : Real.exp 1 ≤ |t|
  · have hlog := huxley_haneke_log_absorption_of_gap901 |t| (1 / 5920) ht (by norm_num)
    rw [show (2 : ℝ) / (1 / 5920) = 11840 by norm_num] at hlog
    refine (hHaneke t ht).trans ?_
    calc
      _ ≤ A * (11840 * |t| ^ (6 / 37 + 1 / 5920 : ℝ)) := by
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left hlog hA
      _ = (11840 * A) * |t| ^ (6 / 37 + 1 / 5920 : ℝ) := by ring
      _ ≤ _ := mul_le_mul (le_max_right _ _)
        (rpow_le_rpow (abs_nonneg t) (by linarith) (by norm_num)) (by positivity) hB
  · let s : ℂ := 1 / 2 + (t : ℂ) * I
    have hR : s.re = 1 / 2 := by norm_num [s]
    have hI : s.im = t := by norm_num [s]
    have hne : s ≠ 1 := by
      intro h
      rw [h, one_re] at hR
      norm_num at hR
    have hNorm : ‖s‖ ≤ 1 / 2 + |t| := by
      simpa [hR, hI] using Complex.norm_le_abs_re_add_abs_im s
    have hDen : 1 / 2 ≤ ‖s - 1‖ := by
      have h := Complex.abs_re_le_norm (s - 1)
      norm_num [sub_re, hR] at h
      exact h
    have hInv : ‖(s - 1)⁻¹‖ ≤ 2 := by
      rw [norm_inv, inv_le_iff_one_le_mul₀ (by linarith : 0 < ‖s - 1‖)]
      linarith
    have hreg := montgomery_zeta_regular_growth_task855 s hR.ge
    have ht3 := (lt_of_not_ge ht).trans Real.exp_one_lt_three
    change ‖riemannZeta s‖ ≤ _
    calc
      _ ≤ ‖(s - 1)⁻¹‖ + ‖riemannZeta₀ s‖ := by
        rw [riemannZeta_eq_inv_sub_add hne]
        exact norm_add_le _ _
      _ ≤ 10 := by linarith
      _ ≤ _ := (le_max_left _ _).trans (le_mul_of_one_le_right hB hpow)

#print axioms huxley_half_bound_of_haneke901

end LeanLab.LPZ2007
