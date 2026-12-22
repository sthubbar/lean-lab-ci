import LeanLab.PNTPort.ZetaZeros.GammaBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic

/-!
Huxley 1972 displays 3.8 and 3.9. The Gamma decay makes the residue small.

AI wrote the Lean code. Goldbach is open.
-/

namespace LeanLab.LPZ2007

open Complex Real
open scoped ComplexConjugate

/-- Huxley 1972 pages 166 and 167, displays 3.8 and 3.9. Outside
the logarithmic height interval, the shifted zeta residue has norm less than one tenth. -/
theorem huxley_display38_901 (T Y : ℝ) (hT : 2 ≤ T) (hY : 1 ≤ Y) (hYT : Y ≤ T ^ 2)
    (s m : ℂ) (hs : 0 < s.re) (hs' : s.re ≤ 1 / 2)
    (ht : 100 * Real.log T ≤ |s.im|) (hm : ‖m‖ ≤ Y) :
    ‖m * (Y : ℂ) ^ s * Gamma s‖ < 1 / 10 := by
  have hT₀ : 0 < T := by linarith
  have hlog : 1 / 2 ≤ Real.log T := by
    linarith [Real.log_two_gt_d9, Real.log_le_log (by norm_num : (0 : ℝ) < 2) hT]
  have hnorm : 1 ≤ ‖s‖ := by linarith [Complex.abs_im_le_norm s]
  have hs₀ : s ≠ 0 := by
    intro he
    norm_num [he] at hs
  have hΓ : ‖Gamma (s + 1)‖ ≤
      √(2 * Real.pi) * ‖s + 2‖ * Real.exp (-(Real.pi * |s.im| / 2)) := by
    by_cases hsign : 0 ≤ s.im
    · have h := LeanLab.PNTPort.ZetaZeros.norm_Gamma_le_PL (s := s + 1)
        (by simp; linarith) (by simp; linarith)
      simpa only [add_assoc, one_add_one_eq_two, add_im, one_im, add_zero, abs_of_nonneg hsign]
        using h
    · have h := LeanLab.PNTPort.ZetaZeros.norm_Gamma_le_PL (s := conj (s + 1))
        (by simp; linarith) (by simp; linarith)
      have hnorm₂ : ‖conj (s + 1) + 1‖ = ‖s + 2‖ := by
        rw [show conj (s + 1) + 1 = conj (s + 2) by simp [← one_add_one_eq_two, add_assoc],
          norm_conj]
      rw [Gamma_conj, norm_conj, Complex.conj_im, add_im, one_im, add_zero, hnorm₂] at h
      simpa only [abs_of_nonpos (le_of_not_ge hsign)] using h
  have hq : ‖s + 2‖ ≤ 3 * ‖s‖ := by
    have h := norm_add_le s (2 : ℂ)
    norm_num at h
    linarith
  have hG : ‖Gamma s‖ ≤ 3 * √(2 * Real.pi) * Real.exp (-(Real.pi * |s.im| / 2)) := by
    rw [Gamma_add_one _ hs₀, norm_mul] at hΓ
    have hle :
        √(2 * Real.pi) * ‖s + 2‖ * Real.exp (-(Real.pi * |s.im| / 2)) ≤
          √(2 * Real.pi) * (3 * ‖s‖) * Real.exp (-(Real.pi * |s.im| / 2)) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hq (Real.sqrt_nonneg _))
        (Real.exp_nonneg _)
    apply le_of_mul_le_mul_left _ (by linarith : 0 < ‖s‖)
    exact (hΓ.trans hle).trans_eq (by ring)
  have hG₀ : √(2 * Real.pi) ≤ 3 := by
    rw [Real.sqrt_le_left (by norm_num)]
    linarith [Real.pi_lt_four]
  have he : Real.exp (-(Real.pi * |s.im| / 2)) ≤ (T ^ (100 : ℕ))⁻¹ := by
    have ht' : 100 * Real.log T ≤ Real.pi * |s.im| / 2 := by
      have hpi : (1 : ℝ) ≤ Real.pi / 2 := by linarith [Real.pi_gt_three]
      have hm := mul_le_mul_of_nonneg_right hpi (abs_nonneg s.im)
      linarith
    rw [← Real.exp_log hT₀, ← Real.exp_nat_mul, ← Real.exp_neg]
    apply Real.exp_le_exp.mpr
    exact neg_le_neg (by norm_num; linarith)
  have hGs : ‖Gamma s‖ ≤ 9 * (T ^ (100 : ℕ))⁻¹ := by
    refine hG.trans ?_
    have := mul_le_mul (mul_le_mul_of_nonneg_left hG₀ (by norm_num : (0 : ℝ) ≤ 3)) he
      (Real.exp_nonneg _) (by norm_num : (0 : ℝ) ≤ 3 * 3)
    norm_num at this ⊢
    exact this
  have hpow : ‖(Y : ℂ) ^ s‖ ≤ Y := by
    rw [Complex.norm_cpow_eq_rpow_re_of_pos (by linarith : 0 < Y)]
    calc Y ^ s.re ≤ Y ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hY (by linarith)
      _ = Y := Real.rpow_one _
  rw [norm_mul, norm_mul]
  calc
    _ ≤ (T ^ (2 : ℕ)) * (T ^ (2 : ℕ)) * (9 * (T ^ (100 : ℕ))⁻¹) := by
      gcongr
      · exact hm.trans hYT
      · exact hpow.trans hYT
    _ = 9 / T ^ (96 : ℕ) := by
      rw [show (100 : ℕ) = 4 + 96 by norm_num, pow_add]
      field_simp [hT₀.ne']
    _ ≤ 9 / (2 : ℝ) ^ (96 : ℕ) :=
      div_le_div_of_nonneg_left (by norm_num) (by positivity)
        (pow_le_pow_left₀ (by norm_num) hT _)
    _ < 1 / 10 := by norm_num

#print axioms huxley_display38_901

end LeanLab.LPZ2007
