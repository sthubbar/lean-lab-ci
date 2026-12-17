import LeanLab.LanguascoPintzZaccagnini2007.JutilaParameters850
import LeanLab.LanguascoPintzZaccagnini2007.SPLIT_jutila_wellspaced1129
import Mathlib.MeasureTheory.Integral.IntervalAverage

namespace LeanLab.LPZ2007

noncomputable section

/-- The cutoff choice for Jutila 1977 page 52 displays 3.4 and 3.5.
The form with nonnegative coefficients is smallest at the largest lower cutoff and
the smallest upper cutoff. The two exponential averages give its rectangle average.
AI wrote the Lean code. Goldbach is open. -/
theorem jutila_bilinear_cutoff_average864 (S : Finset ℕ) (w : ℕ → ℝ)
    (hw : ∀ n ∈ S, 0 ≤ w n) (a b u v : ℝ) (hab : a < b) (huv : u < v) :
    let F (y : ℝ) := ∑ n ∈ S, w n * Real.exp (-((n : ℝ) / Real.exp y)) / (n : ℝ)
    (∑ n ∈ S, w n * jutB1129 (Real.exp b) (Real.exp u) n) ≤
      (∫ y in u..v, F y) / (v - u) - (∫ x in a..b, F x) / (b - a) := by
  intro F
  have hF : Monotone F := by
    intro x y hxy
    apply Finset.sum_le_sum
    intro n hn
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg n)
    apply mul_le_mul_of_nonneg_left _ (hw n hn)
    apply Real.exp_le_exp.mpr
    exact neg_le_neg (div_le_div_of_nonneg_left (Nat.cast_nonneg n) (Real.exp_pos x)
      (Real.exp_le_exp.mpr hxy))
  have hcont : Continuous F := by
    apply continuous_finsetSum
    intro n _
    apply Continuous.div_const
    apply continuous_const.mul
    exact Real.continuous_exp.comp ((continuous_const.div Real.continuous_exp Real.exp_ne_zero).neg)
  have hu : F u ≤ (∫ y in u..v, F y) / (v - u) := by
    have h := intervalIntegral.integral_mono_on (μ := MeasureTheory.volume) huv.le intervalIntegrable_const
      (hcont.intervalIntegrable u v) (fun y hy => hF hy.1)
    rw [intervalIntegral.integral_const, smul_eq_mul] at h
    exact (le_div_iff₀ (sub_pos.mpr huv)).mpr (by simpa only [mul_comm] using h)
  have hb : (∫ x in a..b, F x) / (b - a) ≤ F b := by
    have h := intervalIntegral.integral_mono_on (μ := MeasureTheory.volume) hab.le (hcont.intervalIntegrable a b)
      intervalIntegrable_const (fun x hx => hF hx.2)
    rw [intervalIntegral.integral_const, smul_eq_mul] at h
    exact (div_le_iff₀ (sub_pos.mpr hab)).mpr (by simpa only [mul_comm] using h)
  calc
    _ = F u - F b := by
      change _ = (∑ n ∈ S, _) - ∑ n ∈ S, _
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun n _ => ?_
      unfold jutB1129
      ring
    _ ≤ _ := sub_le_sub hu hb

/-- Page 53 of Jutila with the parameters on page 52.
The error after the contour shift absorbs both modulus-weight logarithms.
The remaining factor is the power of the cutoff in the bilinear estimate. -/
theorem jutila_contour_scale_upper864 (ε : ℝ) (hε : 0 < ε) (hsmall : ε ≤ 1 / 100) :
    ∃ C : ℝ, 0 < C ∧ ∀ (D α M : ℝ), Real.exp 1 ≤ D → 1 - ε ≤ α → α ≤ 1 →
      jutZ1_1129 ε D ^ (1 - ε) ≤ M →
      D ^ (1 / 2 : ℝ) * M ^ (ε - 1) * (jutR1129 ε D) ^ 2 * Real.log D ^ 2 ≤
        C * (jutx1129 ε D) ^ (2 * α - 2) := by
  let δ := 3 * ε / 2
  have hδ : 0 < δ := by dsimp [δ]; positivity
  refine ⟨6 / δ ^ 3, by positivity, ?_⟩
  intro D α M hD hα hα₁ hM
  let L := Real.log D
  have hD₀ : 0 < D := (Real.exp_pos 1).trans_le hD
  have hD₁ : 1 ≤ D := (Real.one_le_exp (by norm_num)).trans hD
  have hL : 1 ≤ L := (Real.le_log_iff_exp_le hD₀).mpr hD
  have hL₀ : 0 < L := zero_lt_one.trans_le hL
  have hx : 0 < jutx1129 ε D := by
    change 0 < D ^ (1 + 12 * ε) * L ^ 2
    positivity
  let eM := -(1 / 2 + 7 * ε) * (1 - ε) ^ 2
  have hMb : M ^ (ε - 1) ≤ D ^ eM := by
    have hz : 0 < jutZ1_1129 ε D ^ (1 - ε) := by unfold jutZ1_1129; positivity
    refine (Real.rpow_le_rpow_of_nonpos hz hM (by linarith : ε - 1 ≤ 0)).trans_eq ?_
    unfold jutZ1_1129
    rw [← Real.rpow_mul hD₀.le, ← Real.rpow_mul hD₀.le]
    congr 1
    dsimp [eM]
    ring
  have hRpow : (jutR1129 ε D) ^ 2 = D ^ (2 * ε) := by
    unfold jutR1129
    rw [← Real.rpow_natCast (D ^ ε) 2, ← Real.rpow_mul hD₀.le]
    congr 1
    norm_num
    ring
  have hXpow : (jutx1129 ε D) ^ (2 - 2 * α) =
      D ^ ((1 + 12 * ε) * (2 - 2 * α)) * L ^ (2 * (2 - 2 * α)) := by
    change (D ^ (1 + 12 * ε) * L ^ (2 : ℕ)) ^ (2 - 2 * α) = _
    rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul hD₀.le,
      ← Real.rpow_natCast L 2, ← Real.rpow_mul hL₀.le, Nat.cast_ofNat]
  have hExp : eM + (1 / 2 + 2 * ε + (1 + 12 * ε) * (2 - 2 * α)) ≤ -δ := by
    have h := jutila_bilinear_error_exponent_task850 ε α hε hsmall hα
    dsimp [δ, eM]
    linarith
  have hLogExp : 2 + 2 * (2 - 2 * α) ≤ (3 : ℝ) := by linarith
  have hCast : (3 : ℝ) = ((3 : ℕ) : ℝ) := by norm_num
  have hbound :
      D ^ (1 / 2 : ℝ) * M ^ (ε - 1) * (jutR1129 ε D) ^ 2 * L ^ 2 *
        (jutx1129 ε D) ^ (2 - 2 * α) ≤ D ^ (-δ) * L ^ (3 : ℕ) := by
    rw [hRpow, hXpow]
    calc
      _ = M ^ (ε - 1) *
          (D ^ (1 / 2 : ℝ) * D ^ (2 * ε) * D ^ ((1 + 12 * ε) * (2 - 2 * α)) *
            (L ^ (2 : ℕ) * L ^ (2 * (2 - 2 * α)))) := by ring
      _ ≤ D ^ eM * _ := mul_le_mul_of_nonneg_right hMb (by positivity)
      _ = D ^ (eM + (1 / 2 + 2 * ε + (1 + 12 * ε) * (2 - 2 * α))) *
          L ^ (2 + 2 * (2 - 2 * α)) := by
        rw [← Real.rpow_natCast L 2, ← Real.rpow_add hL₀]
        rw [← Real.rpow_add hD₀, ← Real.rpow_add hD₀, ← mul_assoc, ← Real.rpow_add hD₀]
        norm_num
      _ ≤ _ := by
        apply mul_le_mul (Real.rpow_le_rpow_of_exponent_le hD₁ hExp)
        · rw [← Real.rpow_natCast, ← hCast]
          exact Real.rpow_le_rpow_of_exponent_le hL hLogExp
        · positivity
        · positivity
  have hLogAbsorb : L ^ (3 : ℕ) ≤ (6 / δ ^ 3) * D ^ δ := by
    have hexp : Real.exp (δ * L) = D ^ δ := by
      rw [Real.rpow_def_of_pos hD₀, mul_comm δ]
    have h := Real.pow_div_factorial_le_exp (δ * L) (by positivity) 3
    rw [hexp, mul_pow] at h
    norm_num [Nat.factorial] at h
    rw [div_mul_eq_mul_div, le_div_iff₀ (pow_pos hδ _)]
    linarith
  have hsmallBound : D ^ (-δ) * L ^ (3 : ℕ) ≤ 6 / δ ^ 3 := by
    calc
      _ ≤ D ^ (-δ) * ((6 / δ ^ 3) * D ^ δ) := mul_le_mul_of_nonneg_left hLogAbsorb (by positivity)
      _ = 6 / δ ^ 3 := by
        rw [show D ^ (-δ) * ((6 / δ ^ 3) * D ^ δ) = (6 / δ ^ 3) * (D ^ (-δ) * D ^ δ) by ring,
          ← Real.rpow_add hD₀, neg_add_cancel, Real.rpow_zero, mul_one]
  rw [show 2 * α - 2 = -(2 - 2 * α) by ring, Real.rpow_neg hx.le, ← div_eq_mul_inv]
  exact (le_div_iff₀ (Real.rpow_pos_of_pos hx _)).mpr (hbound.trans hsmallBound)

end

end LeanLab.LPZ2007

#print axioms LeanLab.LPZ2007.jutila_bilinear_cutoff_average864
#print axioms LeanLab.LPZ2007.jutila_contour_scale_upper864
