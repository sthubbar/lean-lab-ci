/-
P0088 page 11 display 42 in Case 2 and page 15 display 52.
AI wrote the Lean code. Goldbach is open.
-/
import LeanLab.KumchevLiu2007.TypeTwoSquareWindow788
import LeanLab.KumchevLiu2007.SecondDyadicInterior1122
import LeanLab.KumchevLiu2007.Split1122SecondDyadicBlock

namespace LeanLab.KumchevLiu2007.BlockSplit628

open MeasureTheory Task556a Eq33RouteD SecondDyadicInterior1122
open scoped BigOperators
attribute [local instance] Classical.propDecidable

/-- P0088 page 11 display 42 in Case 2 for a dyadic block of the prime
cofactor sum of display 52. Both coefficient bounds follow from divisors. -/
theorem second_dyadic_case_two_clean (A : ℝ) (hA : 0 < A) :
    type_of% (Split1122SecondDyadicBlock.case2_middle_D A hA) := by
  obtain ⟨B0, C, hB0, hC, h⟩ := type_two_square_window_both 1 A hA
  refine ⟨B0, hB0, fun B hB ε hε hεhi => ⟨C, Real.exp 3, hC, ?_, ?_⟩⟩
  · linarith [Real.add_one_le_exp (3 : ℝ)]
  intro X H hX hlo hhi α q a hcop hqlo hqhi hdir M _ _ _ D hDlo hDhi
  let Y := windowY X ε
  let P := Real.log X ^ B
  have hX4 : 4 ≤ X := (by linarith [Real.add_one_le_exp (3 : ℝ)] : (4 : ℝ) ≤ Real.exp 3).trans hX
  have hX0 : 0 < X := by linarith
  have hLX : 3 ≤ Real.log X := (Real.le_log_iff_exp_le hX0).2 hX
  have hY : 1 ≤ Y := Real.one_le_rpow (by linarith) (by linarith)
  have hYX : Y ≤ X := by
    simpa only [Y, windowY, Real.rpow_one] using
      Real.rpow_le_rpow_of_exponent_le (by linarith : (1 : ℝ) ≤ X)
        (show 7 / 12 + ε / 2 ≤ 1 by linarith)
  have hP : 0 < P := Real.rpow_pos_of_pos (by linarith) _
  have hP1 : 1 ≤ P := Real.one_le_rpow (by linarith) (hB0.trans_le hB).le
  have hH0 : 0 ≤ H := (mul_nonneg (Real.rpow_nonneg hX0.le _) (zpow_nonneg hP.le _)).trans hlo
  have hPinv : P ^ (-4 : ℤ) ≤ 1 := by
    rw [zpow_neg, zpow_ofNat]
    exact inv_le_one_of_one_le₀ (one_le_pow₀ hP1)
  have hHX : H ≤ X := hhi.trans ((mul_le_of_le_one_right (by linarith : 0 ≤ Y) hPinv).trans hYX)
  have hq : 0 < q := by exact_mod_cast hP.trans hqlo
  have hD : D ≤ H / Real.sqrt Y / P := by rwa [div_div]
  let Z := Y ^ (1 / 6 + ε / 2)
  let W := Y ^ (1 / 4 : ℝ) * P ^ (-2 : ℤ)
  have hmain := h B hB X Y H α D hX4 hLX hY hYX hH0 hHX q a hcop hqlo.le hqhi
    (display41_of_minor hq hqhi hdir).le hDlo.le hD (amC Z) (bkC Z W M)
      (fun n hn => by simpa only [pow_one, Real.rpow_one] using amC_bound Z n hn)
      (fun n hn => by simpa only [pow_one, Real.rpow_one] using bkC_bound Z W M n hn)
  refine (le_of_eq ?_).trans hmain
  unfold quadraticEnergy
  refine intervalIntegral.integral_congr fun t _ => ?_
  refine congrArg (fun s : ℂ => ‖s‖ ^ 2) (Finset.sum_congr rfl fun n hn => ?_)
  have hloN := (Finset.mem_filter.mp (Finset.mem_filter.mp hn).1).2.1
  have hn0 : n ≠ 0 := by
    have hh : (0 : ℝ) < n := (half_pos (Real.sqrt_pos.mpr (by linarith))).trans_le hloN
    exact (show 0 < n by exact_mod_cast hh).ne'
  rw [coeff_eq Z W M D n hn0]
  congr 1
  apply Finset.sum_congr ?_ fun _ _ => rfl
  ext d
  simp only [Finset.mem_filter, Finset.mem_range]
  constructor
  · rintro ⟨hd, _, hloD, hhiD⟩
    exact ⟨hd, hloD, hhiD⟩
  · rintro ⟨hd, hloD, hhiD⟩
    exact ⟨hd, Nat.lt_succ_of_le (Nat.le_floor hhiD.le), hloD, hhiD⟩

/-- P0088 pages 11 and 15. Restrict the whole clipped Case 2 estimate to
the interior that ends two window lengths before the upper boundary. -/
theorem second_dyadic_case_two_interior_clean (A : ℝ) (hA : 0 < A) :
    type_of% (SecondDyadicCases1122.case2_interior A hA) := by
  obtain ⟨B0, hB0, h⟩ := second_dyadic_case_two_clean A hA
  refine ⟨B0, hB0, fun B hB ε hε hεhi => ?_⟩
  obtain ⟨C, X0, hC, hX0, k⟩ := h B hB ε hε hεhi
  refine ⟨C, X0, hC, hX0, ?_⟩
  intro X H hX hlo hhi α q a hcop hqlo hqhi hdir M hM hMhi hMlo D hDlo hDhi
  let Y := windowY X ε
  let P := Real.log X ^ B
  let Z := Y ^ (1 / 6 + ε / 2)
  let W := Y ^ (1 / 4 : ℝ) * P ^ (-2 : ℤ)
  let f (n : ℕ) : ℂ :=
    (∑ p ∈ primeSet Z W M n,
      ∑ d ∈ ((n / p).divisors.filter (fun d : ℕ => ∀ r : ℕ, r.Prime → r ∣ d →
        (r : ℝ) < Z)).filter (fun d : ℕ => D ≤ (d : ℝ) ∧ (d : ℝ) < 2 * D),
        ((ArithmeticFunction.moebius d : ℤ) : ℂ)) *
      fourier ((n ^ 2 : ℕ) : ℤ) (α : AddCircle (1 : ℝ))
  let g (t : ℝ) := ‖∑ n ∈ (squareWindow Y).filter
      (fun n : ℕ => t < (n : ℝ) ^ 2 ∧ (n : ℝ) ^ 2 ≤ t + H), f n‖ ^ 2
  have hX0' : 0 < X := by linarith [hX0.trans hX]
  have hL : 0 < Real.log X := Real.log_pos (by linarith [hX0.trans hX])
  have hP : 0 < P := Real.rpow_pos_of_pos hL _
  have hH0 : 0 ≤ H := (mul_nonneg (Real.rpow_nonneg hX0'.le _) (zpow_nonneg hP.le _)).trans hlo
  have hInt (l r : ℝ) : IntervalIntegrable g volume l r :=
    short_sum_sq_intervalIntegrable (squareWindow Y) f H l r
  change (∫ t in Y / 4..Y - 2 * H, g t) ≤ _
  by_cases hle : Y / 4 ≤ Y - 2 * H
  · exact (intervalIntegral.integral_mono_interval le_rfl hle (by linarith)
      (Filter.Eventually.of_forall (fun t => sq_nonneg _)) (hInt _ _)).trans
        (k X H hX hlo hhi α q a hcop hqlo hqhi hdir M hM hMhi hMlo D hDlo hDhi)
  · rw [intervalIntegral.integral_symm (Y - 2 * H) (Y / 4)]
    exact (neg_nonpos.mpr (intervalIntegral.integral_nonneg (le_of_not_ge hle)
      (fun _ _ => sq_nonneg _))).trans (by positivity)

end LeanLab.KumchevLiu2007.BlockSplit628
