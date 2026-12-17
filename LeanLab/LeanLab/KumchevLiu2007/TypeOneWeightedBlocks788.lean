/-
P0088 page 10 Lemma 3.1 and pages 11 and 15 displays 42 and 52.
AI wrote the Lean code. Goldbach is open.
-/
import LeanLab.KumchevLiu2007.TypeOneWeightedWindow857
import LeanLab.KumchevLiu2007.SecondDyadicCaseTwo788
import LeanLab.KumchevLiu2007.Eq33RouteC
import LeanLab.KumchevLiu2007.SPLIT_leaf_case1_small_D

namespace LeanLab.KumchevLiu2007.BlockSplit628

open Filter MeasureTheory Task556a Eq33RouteD SecondDyadicInterior1122
open scoped BigOperators
attribute [local instance] Classical.propDecidable

/-- P0088 page 11 display 42 in Case 1 for one prime block of the second
sum of display 52. The prime and Möbius convolution is supported on two
adjacent Type I blocks. -/
theorem second_dyadic_case_one_clean (A : ℝ) (hA : 0 < A) :
    type_of% (Split1122SecondDyadicBlock.case1_small_D A hA) := by
  obtain ⟨B0, C, hB0, hC, h⟩ := type_one_weighted_square_blocks A hA
  refine ⟨B0, hB0, fun B hB ε hε hεhi => ?_⟩
  obtain ⟨X0, hX0, hwin⟩ := h B hB ε hε (by linarith)
  refine ⟨4 * C, max X0 (Real.exp 2), by positivity, hX0.trans (le_max_left _ _), ?_⟩
  intro X H hX hlo hhi α q a hcop hqlo hqhi hdir M hM hMhi _ D hD hDhi
  let Y := windowY X ε
  let P := Real.log X ^ B
  let Z := Y ^ (1 / 6 + ε / 2)
  let W := Y ^ (1 / 4 : ℝ) * P ^ (-2 : ℤ)
  let R := M * D
  have hX' := (le_max_left X0 (Real.exp 2)).trans hX
  have hXe := (le_max_right X0 (Real.exp 2)).trans hX
  have hX0' : 0 < X := (Real.exp_pos _).trans_le hXe
  have hLX : 2 ≤ Real.log X := (Real.le_log_iff_exp_le hX0').2 hXe
  have hL : 0 < Real.log X := by linarith
  have hP : 0 < P := Real.rpow_pos_of_pos hL _
  have hP1 : 1 ≤ P := Real.one_le_rpow (by linarith) (hB0.trans_le hB).le
  have hY : 0 < Y := Real.rpow_pos_of_pos hX0' _
  have hYX : Y ≤ X := by
    simpa only [Y, windowY, Real.rpow_one] using
      Real.rpow_le_rpow_of_exponent_le (by linarith [hX0.trans hX'] : (1 : ℝ) ≤ X)
        (show 7 / 12 + ε / 2 ≤ 1 by linarith)
  have hPinv : P ^ (-4 : ℤ) ≤ 1 := by
    rw [zpow_neg, zpow_ofNat]
    exact inv_le_one_of_one_le₀ (one_le_pow₀ hP1)
  have hHX : H ≤ X := hhi.trans ((mul_le_of_le_one_right hY.le hPinv).trans hYX)
  have hR : 1 ≤ R := one_le_mul_of_one_le_of_one_le hM hD
  have hRP : R * P ≤ Y ^ (1 / 4 : ℝ) := by
    calc
      _ ≤ (W * P) * P := by
        dsimp only [R]
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul hMhi.le hDhi (zero_le_one.trans hD) (by positivity)) hP.le
      _ = _ := by
        dsimp only [W]
        rw [zpow_neg, zpow_ofNat]
        field_simp
  have hR1 : R * P ≤ 2 * Y ^ (1 / 4 : ℝ) := hRP.trans (by
    have h := Real.rpow_nonneg hY.le (1 / 4 : ℝ)
    linarith)
  have hR2 : (2 * R) * P ≤ 2 * Y ^ (1 / 4 : ℝ) := by
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left hRP (by norm_num)
  let c := bC Z W M D
  have hc (n : ℕ) (hn : n ≠ 0) : ‖c n‖ ≤ (n.divisors.card : ℝ) := by
    simpa only [Real.rpow_one] using bC_bound Z W M D n hn
  have hT0 := hwin X H hX' hlo hHX α q a hcop hqlo hqhi hdir R hR hR1 c hc
  have hT1 := hwin X H hX' hlo hHX α q a hcop hqlo hqhi hdir (2 * R) (by linarith) hR2 c hc
  let f (j n : ℕ) : ℂ := if j = 0 then cofactorTypeIWeight R c n else cofactorTypeIWeight (2 * R) c n
  let χ (n : ℕ) := fourier ((n ^ 2 : ℕ) : ℤ) (α : AddCircle (1 : ℝ))
  have hPiece (j : ℕ) (hj : j ∈ Finset.range 2) :
      quadraticEnergy (squareWindow Y) H α (Y / 4) Y (f j) ≤ C * H ^ 2 / Real.log X ^ A := by
    have hj' : j = 0 ∨ j = 1 := by have hi := Finset.mem_range.mp hj; omega
    rcases hj' with rfl | rfl
    · simpa [f] using hT0
    · simpa [f] using hT1
  have hCombine := dyadic_mean_square_le (squareWindow Y) 2 f χ H (Y / 4) Y
    (C * H ^ 2 / Real.log X ^ A) (by linarith) hPiece
  have hFilter (S : Finset ℕ) (r : ℝ) :
      S.filter (fun n => n ∈ (Finset.range (⌊2 * r⌋₊ + 1)).filter
        (fun m : ℕ => r ≤ (m : ℝ) ∧ (m : ℝ) < 2 * r)) =
      S.filter (fun n : ℕ => r ≤ (n : ℝ) ∧ (n : ℝ) < 2 * r) := by
    ext n
    simp only [Finset.mem_filter, Finset.mem_range]
    constructor
    · rintro ⟨hn, _, hloN, hhiN⟩
      exact ⟨hn, hloN, hhiN⟩
    · rintro ⟨hn, hloN, hhiN⟩
      exact ⟨hn, Nat.lt_succ_of_le (Nat.le_floor hhiN.le), hloN, hhiN⟩
  have hJoin (n : ℕ) :
      (∑ r ∈ n.divisors, c r) = ∑ j ∈ Finset.range 2, f j n := by
    have he := coeff1_split Z W M D (zero_le_one.trans hM) (zero_le_one.trans hD) n
    simp only [hFilter] at he
    simpa [Finset.sum_range_succ, c, f, R, cofactorTypeIWeight] using he
  refine (le_of_eq ?_).trans (hCombine.trans_eq (by push_cast; ring))
  refine intervalIntegral.integral_congr fun t _ => ?_
  refine congrArg (fun s : ℂ => ‖s‖ ^ 2) (Finset.sum_congr rfl fun n hn => ?_)
  have hn' := (Finset.mem_filter.mp (Finset.mem_filter.mp hn).1).2.1
  have hn0 : n ≠ 0 := by
    have hp := (half_pos (Real.sqrt_pos.mpr hY)).trans_le hn'
    exact (show 0 < n by exact_mod_cast hp).ne'
  rw [coeff1_eq Z W M D n hn0, hJoin n]

/-- P0088 pages 11 and 15. Restrict the whole clipped Case 1 estimate to
the interior that ends two window lengths before the upper boundary. -/
theorem second_dyadic_case_one_interior_clean (A : ℝ) (hA : 0 < A) :
    type_of% (SecondDyadicCases1122.case1_interior A hA) := by
  obtain ⟨B0, hB0, h⟩ := second_dyadic_case_one_clean A hA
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
