/-
P0069 page 52 display 5.22. A lab example at the subexponential contour height.
AI wrote the Lean code. Goldbach is open.
-/
import LeanLab.BHP1997.P04PrincipalBandObstruction
import LeanLab.BHP1997.Decomp386c

namespace LeanLab.BHP1997.DecompC165d
open Complex MeasureTheory Filter

/-- At the subexponential height, real bounded coefficients with arbitrarily small
logarithmic prefixes can retain frequency square integral proportional to their support.
The logarithm of m over N only changes the phase of the half-line polynomial.
This concerns general coefficients in the reduction for P0069 page 52 display 5.22. -/
theorem p04_subexponential_prefix_obstruction (B : ℝ) :
    ∃ X : ℝ, ∀ N : ℕ, X ≤ N → ∃ a : ℕ → ℝ,
      (∀ m, |a m| ≤ 1) ∧
      (∀ M : ℕ, N ≤ M → M ≤ 2 * N →
        |∑ m ∈ Finset.Ioc N M, a m| ≤ (N : ℝ) * Real.log N ^ (-B)) ∧
      let T := Real.exp (Real.log N ^ (1 / 3 : ℝ))
      (N : ℝ) / 64 ≤ ∫ t in (-T)..T, ‖∑ m ∈ Finset.Ioc N (2 * N),
        (a m : ℂ) * Complex.ofReal ((m : ℝ) ^ (-(1 / 2) : ℝ)) *
          Complex.exp (-(t * Real.log ((m : ℝ) / N) : ℝ) * I)‖ ^ 2 := by
  let T (x : ℝ) := Real.exp (Real.log x ^ (1 / 3 : ℝ))
  have hU := (tendsto_rpow_atTop (show 0 < (1 / 3 : ℝ) by norm_num)).comp Real.tendsto_log_atTop
  have hFast := ((isLittleO_rpow_exp_atTop (3 * B)).const_mul_left (12 : ℝ)).bound
    (show (0 : ℝ) < 1 by norm_num)
  have hLog := (isLittleO_log_rpow_rpow_atTop B (by norm_num : (0 : ℝ) < 1 / 2)).bound
    (show (0 : ℝ) < 1 by norm_num)
  have hScale : ∀ᶠ x : ℝ in atTop,
      Real.exp 1 ≤ x ∧ 12 * Real.log x ^ B ≤ T x ∧
        T x ≤ x ^ (1 / 2 : ℝ) ∧ Real.log x ^ B ≤ x ^ (1 / 2 : ℝ) := by
    filter_upwards [eventually_ge_atTop (Real.exp 1), hU.eventually hFast,
      Decomp386c.eventually_low_height_le_power (by norm_num : (0 : ℝ) < 1 / 2), hLog] with x hx hf ht hl
    have hx0 := (Real.exp_pos 1).trans_le hx
    have hL1 : 1 ≤ Real.log x := (Real.le_log_iff_exp_le hx0).mpr hx
    have hL : 0 ≤ Real.log x := by linarith
    have hTf : 0 ≤ T x := (Real.exp_pos _).le
    have hLogPow : 0 ≤ Real.log x ^ B := Real.rpow_nonneg hL _
    have hXPow : 0 ≤ x ^ (1 / 2 : ℝ) := Real.rpow_nonneg hx0.le _
    refine ⟨hx, ?_, ht, ?_⟩
    · change ‖12 * (Real.log x ^ (1 / 3 : ℝ)) ^ (3 * B)‖ ≤ 1 * ‖T x‖ at hf
      rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg hTf, one_mul,
        ← Real.rpow_mul hL, show (1 / 3 : ℝ) * (3 * B) = B by ring] at hf
      exact hf
    · simpa only [Real.norm_of_nonneg hLogPow, Real.norm_of_nonneg hXPow, one_mul] using hl
  obtain ⟨X, hX⟩ := eventually_atTop.mp hScale
  refine ⟨X, fun N hN => ?_⟩
  obtain ⟨hNe, hFastN, hTN, hLogN⟩ := hX N hN
  have hN0 : 0 < (N : ℝ) := (Real.exp_pos 1).trans_le hNe
  have hNpos : 0 < N := by exact_mod_cast hN0
  let L := Real.log (N : ℝ)
  have hL1 : 1 ≤ L := (Real.le_log_iff_exp_le hN0).mpr hNe
  have hL : 0 < L := by linarith
  let R := T N
  let U := R / 2
  have hR0 : 0 < R := Real.exp_pos _
  have hR2 : 2 ≤ R := by
    have h1 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp 1]
    exact h1.trans (Real.exp_le_exp.mpr (show 1 ≤ L ^ (1 / 3 : ℝ) from
      Real.one_le_rpow hL1 (by norm_num)))
  obtain ⟨a, ha, hEnergy, hPrefix⟩ := p04_real_bounded_band_lower hNpos (U := U) (R := R)
    (by dsimp [U]; positivity) (by dsimp [U]; linarith)
  refine ⟨a, ha, ?_, ?_⟩
  · intro M hNM hMN
    have hInv : L ^ (-B) * L ^ B = 1 := by rw [← Real.rpow_add hL, neg_add_cancel, Real.rpow_zero]
    have hFast1 : 6 * (N : ℝ) / R ≤ (N : ℝ) / 2 * L ^ (-B) := by
      rw [div_le_iff₀ hR0]
      calc
        _ = 6 * (N : ℝ) * (L ^ (-B) * L ^ B) := by rw [hInv, mul_one]
        _ = ((N : ℝ) / 2 * L ^ (-B)) * (12 * L ^ B) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left hFastN (by positivity)
    have hSlow1 : R ≤ (N : ℝ) * L ^ (-B) := by
      have hSq : (N : ℝ) ^ (1 / 2 : ℝ) * (N : ℝ) ^ (1 / 2 : ℝ) = N := by
        rw [← Real.rpow_add hN0, show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num, Real.rpow_one]
      calc
        _ ≤ (N : ℝ) ^ (1 / 2 : ℝ) := hTN
        _ = ((N : ℝ) ^ (1 / 2 : ℝ) * L ^ (-B)) * L ^ B := by rw [mul_assoc, hInv, mul_one]
        _ ≤ ((N : ℝ) ^ (1 / 2 : ℝ) * L ^ (-B)) * (N : ℝ) ^ (1 / 2 : ℝ) := by
          exact mul_le_mul_of_nonneg_left hLogN (by positivity)
        _ = _ := by rw [mul_right_comm, hSq]
    have hScalePrefix : 3 * (N : ℝ) / U + U ≤ (N : ℝ) * L ^ (-B) := by
      dsimp only [U]
      rw [div_div_eq_mul_div, show 3 * (N : ℝ) * 2 = 6 * N by ring]
      linarith
    exact (hPrefix M hNM hMN).trans hScalePrefix
  · let F (t : ℝ) := ∑ m ∈ Finset.Ioc N (2 * N),
        (a m : ℂ) * Complex.ofReal ((m : ℝ) ^ (-(1 / 2) : ℝ)) *
          Complex.exp (-(t * Real.log ((m : ℝ) / N) : ℝ) * I)
    have hF : Continuous F := by
      unfold F
      refine continuous_finsetSum _ (fun m _ => ?_)
      fun_prop
    have hW : Continuous (fun t => ‖F t‖ ^ 2 / (R ^ 2 + t ^ 2)) :=
      (hF.norm.pow 2).div (by fun_prop) (fun t => ne_of_gt (by positivity))
    have hI := (hF.norm.pow 2).intervalIntegrable (μ := volume)
    have hMon : (∫ t in U..(U + 1), ‖F t‖ ^ 2 / (R ^ 2 + t ^ 2)) ≤
        (∫ t in U..(U + 1), ‖F t‖ ^ 2) / R ^ 2 := by
      rw [← intervalIntegral.integral_div]
      refine intervalIntegral.integral_mono_on (by linarith) (hW.intervalIntegrable _ _)
        ((hF.norm.pow 2).div_const _ |>.intervalIntegrable _ _) (fun t _ => ?_)
      exact div_le_div_of_nonneg_left (sq_nonneg _) (sq_pos_of_pos hR0) (le_add_of_nonneg_right (sq_nonneg _))
    have hMid : (N : ℝ) / 64 ≤ ∫ t in U..(U + 1), ‖F t‖ ^ 2 := by
      have hc := (le_div_iff₀ (sq_pos_of_pos hR0)).mp (hEnergy.trans hMon)
      convert hc using 1
      field_simp
    change (N : ℝ) / 64 ≤ ∫ t in (-R)..R, ‖F t‖ ^ 2
    exact hMid.trans (intervalIntegral.integral_mono_interval (by dsimp [U]; linarith)
      (by linarith) (by dsimp [U]; linarith) (Eventually.of_forall fun _ => sq_nonneg _) (hI (-R) R))

end LeanLab.BHP1997.DecompC165d
