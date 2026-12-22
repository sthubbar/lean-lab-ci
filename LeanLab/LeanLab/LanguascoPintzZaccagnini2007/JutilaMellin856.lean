import LeanLab.HardyLittlewood1923.WeightedMellin
import LeanLab.LanguascoPintzZaccagnini2007.JutilaConvergence856
import Mathlib.Analysis.Complex.RemovableSingularity

/-!
Jutila 1977 page 50 display 2.11. Prachar appendix section 3 theorem 3.2.
AI wrote the Lean code. Goldbach is open.
-/

namespace LeanLab.LPZ2007

open Complex Real Set Filter MeasureTheory
open LeanLab.HardyLittlewood1923.Task52
open LeanLab.PNTPort.PsiChi (LSeries_eq_tsum)

/-- Mellin inversion on a right line with an absolutely summable Dirichlet series.
This uses the Gamma kernel and the Fubini argument of the weighted Mellin identity. -/
theorem jutila_right_line_mellin856 {a : ℕ → ℂ}
    {σ : ℝ} (hσ : 1 / 2 ≤ σ) (hσ2 : σ ≤ 3 / 2) {z : ℂ} (hz : 0 < z.re)
    (ha0 : a 0 = 0) (ha : Summable fun n : ℕ => ‖a n‖ / (n : ℝ) ^ σ) :
    (1 / (2 * (π : ℂ))) *
      (∫ t : ℝ, LSeries a ((σ : ℂ) + t * I) *
        (Complex.Gamma ((σ : ℂ) + t * I) * z ^ (-((σ : ℂ) + t * I)))) =
      ∑' n : ℕ, a n * Complex.exp (-(n : ℂ) * z) := by
  let H : ℝ → ℂ := fun t => Complex.Gamma ((σ : ℂ) + t * I) *
    z ^ (-((σ : ℂ) + t * I))
  let F : ℕ → ℝ → ℂ := fun n t => a n / (n : ℂ) ^ ((σ : ℂ) + t * I) * H t
  have hz0 : z ≠ 0 := by intro h; simp [h] at hz
  have hH : Integrable H := gamma_kernel_integrable hσ hσ2 hz
  have hn : ∀ n t, ‖F n t‖ = (‖a n‖ / (n : ℝ) ^ σ) * ‖H t‖ := by
    intro n t
    by_cases hn0 : n = 0
    · simp [F, hn0, ha0]
    · dsimp [F]
      rw [norm_mul, norm_div, norm_natCast_cpow_of_pos (Nat.pos_of_ne_zero hn0)]
      simp
  have hF : ∀ n : ℕ, Integrable (F n) := by
    intro n
    by_cases hn0 : n = 0
    · simp [F, hn0, ha0]
    have hnc : (n : ℂ) ≠ 0 := by exact_mod_cast hn0
    have hc : Continuous (fun t : ℝ => a n / (n : ℂ) ^ ((σ : ℂ) + t * I)) := by
      apply Continuous.div₀ continuous_const
        (Continuous.const_cpow (by fun_prop) (Or.inl hnc))
      intro t
      simp [Complex.cpow_eq_zero_iff, hnc]
    exact Integrable.mono' (hH.norm.const_mul (‖a n‖ / (n : ℝ) ^ σ))
      (hc.aestronglyMeasurable.mul hH.aestronglyMeasurable)
      (Eventually.of_forall fun t => (hn n t).le)
  have hsum : Summable (fun n : ℕ => ∫ t : ℝ, ‖F n t‖) := by
    have he : (fun n : ℕ => ∫ t : ℝ, ‖F n t‖) =
        (fun n : ℕ => (‖a n‖ / (n : ℝ) ^ σ) * ∫ t : ℝ, ‖H t‖) := by
      funext n
      simp_rw [hn]
      rw [integral_const_mul]
    rw [he]
    exact ha.mul_right _
  have hex := integral_tsum_of_summable_integral_norm hF hsum
  have hline : (fun t : ℝ => LSeries a ((σ : ℂ) + t * I) * H t) =
      (fun t : ℝ => ∑' n : ℕ, F n t) := by
    funext t
    rw [LSeries_eq_tsum ha0, ← tsum_mul_right]
  have hi : ∀ n : ℕ, (1 / (2 * (π : ℂ))) * (∫ t : ℝ, F n t) =
      a n * Complex.exp (-(n : ℂ) * z) := by
    intro n
    by_cases hn0 : n = 0
    · simp [F, hn0, ha0]
    have hnp : 0 < (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn0
    have hp : 0 < ((n : ℂ) * z).re := by simpa using mul_pos hnp hz
    have he : ∀ t : ℝ, F n t = a n *
        (Complex.Gamma ((σ : ℂ) + t * I) * ((n : ℂ) * z) ^ (-((σ : ℂ) + t * I))) := by
      intro t
      dsimp [F, H]
      have hscale := positive_scale_cpow hnp hz0 (-((σ : ℂ) + t * I))
      norm_cast at hscale
      rw [hscale]
      simp only [Complex.cpow_neg, div_eq_mul_inv]
      ring
    simp_rw [he]
    rw [integral_const_mul]
    calc _ = a n * ((1 / (2 * (π : ℂ))) *
          ∫ t : ℝ, Complex.Gamma ((σ : ℂ) + t * I) *
            ((n : ℂ) * z) ^ (-((σ : ℂ) + t * I))) := by ring
      _ = a n * Complex.exp (-((n : ℂ) * z)) := by
        rw [gamma_inverse_complex hσ hσ2 hp]
      _ = _ := by rw [neg_mul]
  change (1 / (2 * (π : ℂ))) * (∫ t : ℝ, LSeries a ((σ : ℂ) + t * I) * H t) = _
  rw [hline, ← hex, ← tsum_mul_left]
  exact tsum_congr hi

/-- The Jutila smoothed sum is its right line Mellin integral.
On this line the elementary coefficient bounds suffice for absolute Fubini. -/
theorem jutF_mellin_right856 (ε D : ℝ) (hD : 1 < D) (hε : 0 < ε)
    (z : Σ r : ℕ, DirichletCharacter ℂ r × ℂ) (hre : 1 / 2 < z.2.2.re) :
    let X := jutX1129 ε D
    let a (n : ℕ) :=
      (jutA1129 (jutZ1_1129 ε D) (jutZ2_1129 ε D) n : ℂ) *
      (jutC1129 (jutR1129 ε D) z.1 n : ℂ) * z.2.1 (n : ZMod z.1) * (n : ℂ) ^ (-z.2.2)
    (∑' n : ℕ, jutF1129 ε D z n) =
      (1 / (2 * (π : ℂ))) * ∫ t : ℝ, LSeries a (↑(3 / 2 : ℝ) + t * I) *
        (Gamma (↑(3 / 2 : ℝ) + t * I) * (↑(1 / X) : ℂ) ^ (-(↑(3 / 2 : ℝ) + t * I))) := by
  intro X a
  have hDpos : 0 < D := by linarith
  have hX : 0 < X := Real.rpow_pos_of_pos hDpos _
  have hXinv : 0 < (↑(1 / X) : ℂ).re := by
    simpa only [Complex.ofReal_re] using one_div_pos.mpr hX
  have hz1 : 0 < jutZ1_1129 ε D := Real.rpow_pos_of_pos hDpos _
  have hz12 : jutZ1_1129 ε D < jutZ2_1129 ε D :=
    Real.rpow_lt_rpow_of_exponent_lt hD (by linarith)
  have hR : 0 ≤ jutR1129 ε D := Real.rpow_nonneg hDpos.le _
  have ha0 : a 0 = 0 := by simp [a, jutA1129]
  have ha : Summable (fun n : ℕ => ‖a n‖ / (n : ℝ) ^ (3 / 2 : ℝ)) := by
    refine ((Real.summable_nat_rpow.mpr
      (show 1 - z.2.2.re - 3 / 2 < -1 by linarith)).mul_left (jutR1129 ε D + 1)).of_nonneg_of_le
      (fun _ => by positivity) ?_
    intro n
    by_cases hn : n = 0
    · simp [hn, ha0]
      positivity
    have hnpos : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn
    have hcoef : ‖a n‖ ≤ (jutR1129 ε D + 1) * (n : ℝ) * (n : ℝ) ^ (-z.2.2.re) := by
      dsimp only [a]
      rw [norm_mul, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
        Real.norm_eq_abs, Real.norm_eq_abs, Complex.norm_natCast_cpow_of_pos (Nat.pos_of_ne_zero hn),
        Complex.neg_re]
      have hA := jutA_abs_le1129 _ _ hz1 hz12 n
      have hC := jutC_abs_le1129 _ hR z.1 n
      have hχ := DirichletCharacter.norm_le_one z.2.1 (n : ZMod z.1)
      calc
        _ ≤ ((n : ℝ) * (jutR1129 ε D + 1) * 1) * (n : ℝ) ^ (-z.2.2.re) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul (mul_le_mul hA hC (abs_nonneg _) hnpos.le) hχ
              (norm_nonneg _) (by positivity)) (by positivity)
        _ = _ := by ring
    calc
      _ ≤ ((jutR1129 ε D + 1) * (n : ℝ) * (n : ℝ) ^ (-z.2.2.re)) /
          (n : ℝ) ^ (3 / 2 : ℝ) := div_le_div_of_nonneg_right hcoef (by positivity)
      _ = (jutR1129 ε D + 1) * (n : ℝ) ^ (1 - z.2.2.re - 3 / 2) := by
        rw [Real.rpow_sub hnpos, sub_eq_add_neg, Real.rpow_add hnpos, Real.rpow_one]
        ring
  have h := jutila_right_line_mellin856 (by norm_num : (1 / 2 : ℝ) ≤ 3 / 2)
    le_rfl hXinv ha0 ha
  rw [h]
  refine tsum_congr fun n => ?_
  dsimp only [jutF1129, a, X]
  rw [Complex.ofReal_mul, Complex.ofReal_exp]
  push_cast
  simp only [div_eq_mul_inv, one_mul, neg_mul]
  ring

/-- Two Gamma recurrences give a uniform bound on the left contour if its
real part is separated from minus one by a positive distance. -/
theorem jutila_shift_gamma_bound856 (η : ℝ) (hη : 0 < η) (s : ℂ)
    (hs₁ : η ≤ s.re + 1) (hs₂ : s.re ≤ -(1 / 2)) :
    ‖Gamma s‖ ≤ (7 * √(2 * π) * Real.exp (5 / 2) / η) *
      Real.exp (-(π * |s.im| / 2)) := by
  have hS : (1 / 2 : ℝ) ≤ ‖s‖ := by
    have hs' := Complex.abs_re_le_norm s
    rw [abs_of_nonpos (by linarith : s.re ≤ 0)] at hs'
    linarith
  have hS1 : η ≤ ‖s + 1‖ := by
    have h := Complex.re_le_norm (s + 1)
    simp only [Complex.add_re, Complex.one_re] at h
    exact hs₁.trans h
  have hS0 : 0 < ‖s‖ := by linarith
  have hS10 : 0 < ‖s + 1‖ := hη.trans_le hS1
  have hrec : ‖Gamma (s + 2)‖ = ‖s + 1‖ * ‖s‖ * ‖Gamma s‖ := by
    rw [show s + (2 : ℂ) = s + 1 + 1 by ring,
      Gamma_add_one _ (norm_pos_iff.mp hS10),
      Gamma_add_one _ (norm_pos_iff.mp hS0), norm_mul, norm_mul, mul_assoc]
  have hG := gamma_vertical (s := s + 2) (by simp; linarith) (by simp; linarith)
  have hS2 : 1 ≤ ‖s + 2 + 1‖ := by
    have h := Complex.re_le_norm (s + 2 + 1)
    simp at h
    linarith
  have hratio : ‖s + 2 + 1‖ ^ ((s + 2).re - 1 / 2) ≤ 7 * ‖s‖ := calc
    _ ≤ ‖s + 2 + 1‖ ^ (1 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hS2 (by simp; linarith)
    _ = ‖s + 3‖ := by rw [Real.rpow_one]; congr 1; ring
    _ ≤ ‖s‖ + ‖(3 : ℂ)‖ := norm_add_le _ _
    _ ≤ 7 * ‖s‖ := by norm_num; linarith
  have hbound : η * ‖s‖ * ‖Gamma s‖ ≤
      √(2 * π) * Real.exp (5 / 2) * (7 * ‖s‖) * Real.exp (-(π * |s.im| / 2)) := calc
    _ ≤ ‖s + 1‖ * ‖s‖ * ‖Gamma s‖ := by gcongr
    _ = ‖Gamma (s + 2)‖ := hrec.symm
    _ ≤ _ := by
      rw [show (s + 2).im = s.im by simp] at hG
      exact hG.trans (by gcongr)
  rw [div_mul_eq_mul_div, le_div_iff₀ hη]
  apply (mul_le_mul_iff_left₀ hS0).mp
  convert hbound using 1 <;> ring

/-- At a nonprincipal zero, the product of the Dirichlet L-function with
Gamma extends holomorphically across the origin on the shifted strip. -/
theorem jutila_mellin_pole_removable856 {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1) (ρ : ℂ)
    (hρ : DirichletCharacter.LFunction χ ρ = 0) :
    let F (w : ℂ) := DirichletCharacter.LFunction χ (ρ + w)
    let G (w : ℂ) := dslope F 0 w * Gamma (w + 1)
    DifferentiableOn ℂ G {w : ℂ | -1 < w.re} ∧
      ∀ w : ℂ, w ≠ 0 → G w = F w * Gamma w := by
  intro F G
  have hF : Differentiable ℂ F :=
    (DirichletCharacter.differentiable_LFunction hχ).comp (by fun_prop)
  have hF0 : F 0 = 0 := by simpa [F] using hρ
  have hds : DifferentiableOn ℂ (dslope F 0) (univ : Set ℂ) :=
    (Complex.differentiableOn_dslope (by simp)).mpr hF.differentiableOn
  constructor
  · refine (hds.mono (subset_univ _)).mul ?_
    intro w hw
    have hG : DifferentiableAt ℂ Complex.Gamma (w + 1) := by
      apply Complex.differentiableAt_Gamma
      intro n hn
      have h := congr_arg Complex.re hn
      simp at h
      have hw' : -1 < w.re := hw
      linarith [Nat.cast_nonneg (α := ℝ) n]
    exact (hG.comp w (differentiableAt_id.add_const 1)).differentiableWithinAt
  · intro w hw
    dsimp only [G]
    rw [Gamma_add_one _ hw, ← mul_assoc, mul_comm (dslope F 0 w) w]
    have h := sub_smul_dslope F (0 : ℂ) w
    simp only [sub_zero, smul_eq_mul, hF0] at h
    rw [h]

end LeanLab.LPZ2007
