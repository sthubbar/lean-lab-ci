/-
P0088 page 10 Lemma 3.1 and Liu and Zhan 1997 pages 381 to 385.
AI wrote the Lean code. Goldbach is open.
-/
import LeanLab.KumchevLiu2007.TypeOneSquareWindowWeighted788
import LeanLab.KumchevLiu2007.Eq33RouteC

namespace LeanLab.KumchevLiu2007.Eq33RouteD.LargeRight1122

open Real Complex MeasureTheory Filter Task556a Eq33RouteD BlockSplit628
open scoped BigOperators Topology

/-- P0088 page 10 Lemma 3.1 and Liu and Zhan pages 381 to 385.
The divisor-bounded Type I energy on the right half of the written window. -/
theorem leaf_lemma31_liu_zhan (c : ℕ) (A : ℝ) (hA : 0 < A) :
    ∃ B0 : ℝ, 0 < B0 ∧ ∀ B : ℝ, B0 ≤ B → ∀ ε : ℝ, 0 < ε →
      ∃ C X0 : ℝ, 0 < C ∧ 2 ≤ X0 ∧ ∀ X H : ℝ,
        X0 ≤ X → X ^ (7 / 18 + ε) ≤ H → H ≤ X ^ (1 - ε) →
        ∀ α : ℝ, ∀ q : ℕ, ∀ a : ℤ, IsCoprime a (q : ℤ) →
        Real.log X ^ B < (q : ℝ) → (q : ℝ) ≤ H / Real.log X ^ B →
        |(q : ℝ) * α - a| < (H / Real.log X ^ B)⁻¹ →
        ∀ w : ℕ → ℂ, (∀ d : ℕ, ‖w d‖ ≤ (d.divisors.card : ℝ) ^ c) →
        ∀ D : ℝ, 1 ≤ D → D * Real.log X ^ B ≤ windowY X ε ^ (1 / 4 : ℝ) →
        (∫ t in (windowY X ε / 2)..windowY X ε,
          ‖∑ m ∈ (squareWindow (windowY X ε)).filter
              (fun m : ℕ => t < (m : ℝ) ^ 2 ∧ (m : ℝ) ^ 2 ≤ t + H),
            (∑ d ∈ m.divisors.filter (fun d : ℕ => D ≤ (d : ℝ) ∧ (d : ℝ) < 2 * D), w d) *
              fourier ((m ^ 2 : ℕ) : ℤ) (α : AddCircle (1 : ℝ))‖ ^ 2) ≤
            C * H ^ 2 / Real.log X ^ A := by
  let B0 : ℝ := 2 * A + (2 ^ (2 * (2 * c + 3)) : ℕ) + 2
  let J : ℕ := 2 ^ ((c + 1) * 2) - 1
  let C : ℝ := 2 * 4 ^ J + 8 * Real.sqrt (240 * (2 : ℝ) ^ (2 ^ (2 * (2 * c + 3)) : ℕ))
  refine ⟨B0, by dsimp [B0]; positivity, fun B hB ε hε => ?_⟩
  obtain ⟨T, hT⟩ := eventually_atTop.mp
    (Eq33RouteC.log_rpow_le_eventually (A + (J : ℝ)) (7 / 72) 1 (by norm_num) zero_lt_one)
  refine ⟨C, max T (Real.exp 4), by dsimp [C]; positivity,
    (by linarith [Real.add_one_le_exp (4 : ℝ)] : (2 : ℝ) ≤ Real.exp 4).trans
      (le_max_right _ _), ?_⟩
  intro X H hX hlo hhi α q a hcop hqlo hqhi hclose w hw D hD hcap
  let Y := windowY X ε
  let P : ℝ := Real.log X ^ B
  let P' : ℝ := Real.log X ^ (B - 1)
  have hXe := (le_max_right T (Real.exp 4)).trans hX
  have hX3 := (show (3 : ℝ) ≤ Real.exp 4 by linarith [Real.add_one_le_exp (4 : ℝ)]).trans hXe
  have hX0 : 0 < X := by linarith
  have hL4 := (Real.le_log_iff_exp_le hX0).2 hXe
  have hL : 0 < Real.log X := by linarith
  have hL1 : 1 ≤ Real.log X := by linarith
  have hP0 : 0 < P := Real.rpow_pos_of_pos hL _
  have hP'0 : 0 < P' := Real.rpow_pos_of_pos hL _
  have hPP' : P' ≤ P := Real.rpow_le_rpow_of_exponent_le hL1 (by linarith)
  have hEqP : P' * Real.log X = P := by
    dsimp only [P, P']
    conv_lhs => rhs; rw [← Real.rpow_one (Real.log X)]
    rw [← Real.rpow_add hL, sub_add_cancel]
  have hq : 0 < q := by exact_mod_cast hP0.trans hqlo
  have hεhi := written_range_epsilon_le (by linarith : 1 < X) hlo hhi
  have hY : 1 ≤ Y := Real.one_le_rpow (by linarith) (by linarith)
  have hYX : Y ≤ X := by
    simpa only [Y, windowY, Real.rpow_one] using
      Real.rpow_le_rpow_of_exponent_le (by linarith : 1 ≤ X)
        (show 7 / 12 + ε / 2 ≤ 1 by linarith)
  have hHX : H ≤ X := by
    refine hhi.trans ?_
    simpa only [Real.rpow_one] using
      Real.rpow_le_rpow_of_exponent_le (by linarith : 1 ≤ X) (show 1 - ε ≤ 1 by linarith)
  have hH : 0 ≤ H := (Real.rpow_nonneg hX0.le _).trans hlo
  have hMargin : Real.sqrt Y * Real.log X ^ (A + (J : ℝ)) ≤ H := by
    have hLog : Real.log X ^ (A + (J : ℝ)) ≤ X ^ (7 / 72 : ℝ) := by
      simpa only [one_mul] using hT X ((le_max_left _ _).trans hX)
    calc
      _ ≤ Real.sqrt Y * X ^ (7 / 72 : ℝ) := mul_le_mul_of_nonneg_left hLog (Real.sqrt_nonneg _)
      _ = X ^ ((7 / 12 + ε / 2) * (1 / 2) + 7 / 72) := by
        rw [Real.rpow_add hX0, Real.sqrt_eq_rpow]
        simp only [Y, windowY, Real.rpow_mul hX0.le]
      _ ≤ H := (Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)).trans hlo
  have hCut : D ≤ (Y / 2) ^ (1 / 4 : ℝ) / P' := by
    apply (le_div_iff₀ hP'0).2
    have hbound : (D * P') * Real.log X ≤ Y ^ (1 / 4 : ℝ) := by
      rwa [mul_assoc, hEqP]
    have hhalf : (1 / 2 : ℝ) ≤ (1 / 2 : ℝ) ^ (1 / 4 : ℝ) := by
      simpa only [Real.rpow_one] using
        Real.rpow_le_rpow_of_exponent_ge (by norm_num : (0 : ℝ) < 1 / 2)
          (by norm_num : (1 / 2 : ℝ) ≤ 1) (by norm_num : (1 / 4 : ℝ) ≤ 1)
    calc
      _ ≤ 1 / 2 * Y ^ (1 / 4 : ℝ) := by
        linarith [mul_le_mul_of_nonneg_left (show 2 ≤ Real.log X by linarith)
          (show 0 ≤ D * P' by positivity)]
      _ ≤ (1 / 2 : ℝ) ^ (1 / 4 : ℝ) * Y ^ (1 / 4 : ℝ) :=
        mul_le_mul_of_nonneg_right hhalf (by positivity)
      _ = _ := by rw [show Y / 2 = (1 / 2 : ℝ) * Y by ring,
        Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 1 / 2) (by linarith : 0 ≤ Y)]
  have hB' : 2 * A + (2 ^ (2 * (2 * c + 3)) : ℕ) + 1 ≤ B - 1 := by
    dsimp [B0] at hB
    linarith
  have hqhi' : (q : ℝ) ≤ H / P' := hqhi.trans (div_le_div_of_nonneg_left hH hP'0 hPP')
  simpa only [quadraticEnergy, cofactorTypeIWeight, show 2 * (Y / 2) = Y by ring] using
    type_one_square_window_weighted_energy_power c A (B - 1) X Y (Y / 2) H α D q a hA.le
      hB' (by linarith) hY hYX (by linarith) hMargin hHX hD hCut hcop
      (hPP'.trans hqlo.le) hqhi' (display41_of_minor hq hqhi hclose).le w (fun m _ => hw m)

end LeanLab.KumchevLiu2007.Eq33RouteD.LargeRight1122

namespace LeanLab.KumchevLiu2007.BlockSplit628

open Filter Task556a Eq33RouteD

/-- P0088 page 10 Lemma 3.1 for the right half of the written window.
The lower length has a power margin over the square root endpoint. -/
theorem type_one_liu_zhan_right_clean (c : ℕ) (A : ℝ) (hA : 0 < A) :
    type_of% (LargeRight1122.leaf_lemma31_liu_zhan c A hA) := by
  exact LargeRight1122.leaf_lemma31_liu_zhan c A hA

end LeanLab.KumchevLiu2007.BlockSplit628
