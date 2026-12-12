/-
P0088 pages 11 and 12 display 42 and page 15 display 52.
AI wrote the Lean code. Goldbach is open.
-/
import LeanLab.KumchevLiu2007.CofactorClippedReductions788
import LeanLab.KumchevLiu2007.TypeTwoSquareWindow788
import LeanLab.KumchevLiu2007.Split1122SecondDyadicBlock
import LeanLab.KumchevLiu2007.Eq33RouteC
import LeanLab.KumchevLiu2007.BlockInputs628

namespace LeanLab.KumchevLiu2007.BlockSplit628

open Filter Task556a Eq33RouteD

/-- P0088 page 12 display 42 in Case 3. The power margin absorbs the four
logarithms lost in the translated block lower length. -/
theorem second_dyadic_case_three_clean (A : ℝ) (hA : 0 < A) :
    type_of% (Split1122SecondDyadicBlock.case3_large_D A hA) := by
  obtain ⟨B0, K, hB0, hK, hII⟩ := type_two_square_window_both 2 (A + 10) (by linarith)
  let b := max B0 1
  have hb1 : 1 ≤ b := le_max_right _ _
  refine ⟨2 * b, by linarith, fun B hB ε hε hεhi => ?_⟩
  obtain ⟨T, hT⟩ := eventually_atTop.mp
    (Eq33RouteC.log_rpow_le_eventually (6 * B) (ε / 4) 1 (by linarith) zero_lt_one)
  have h4exp : (4 : ℝ) ≤ Real.exp 4 := by linarith [Real.add_one_le_exp (4 : ℝ)]
  refine ⟨(9 * 5 ^ (8 : ℕ)) * K, max T (Real.exp 4), by positivity,
    (by linarith : (2 : ℝ) ≤ Real.exp 4).trans (le_max_right _ _), ?_⟩
  intro X H hX hlo hhi α q a hcop hqP hqQ hclose M _ _ _ D hD
  let Y := windowY X ε
  let P : ℝ := Real.log X ^ B
  let P' : ℝ := Real.log X ^ (B / 2)
  let z : ℝ := Y ^ (1 / 6 + ε / 2)
  let Z : ℝ := Y ^ (1 / 4 : ℝ) * P ^ (-2 : ℤ)
  let V : ℝ := H / (Real.sqrt Y * P)
  let E : ℝ := K * H ^ 2 / Real.log X ^ (A + 10)
  have hXe := (le_max_right T (Real.exp 4)).trans hX
  have hX4 := h4exp.trans hXe
  have hX0 : 0 < X := by linarith
  have hL4 := (Real.le_log_iff_exp_le hX0).2 hXe
  have hL : 0 < Real.log X := by linarith
  have hL1 : 1 ≤ Real.log X := by linarith
  have hb : b ≤ B / 2 := by linarith
  have hB' : B0 ≤ B / 2 := (le_max_left B0 1).trans hb
  have hP'4 : 4 ≤ P' :=
    hL4.trans (by
      simpa only [Real.rpow_one] using
        Real.rpow_le_rpow_of_exponent_le hL1 (show 1 ≤ B / 2 by linarith))
  have hP'0 : 0 < P' := by linarith
  have hP0 : 0 < P := Real.rpow_pos_of_pos hL _
  have hPmargin : 4 * P' ≤ P := by
    have hp : P' ^ 2 = P := by
      dsimp [P', P]
      rw [← Real.rpow_two, ← Real.rpow_mul hL.le, show (B / 2) * 2 = B by ring]
    rw [← hp, pow_two]
    exact mul_le_mul_of_nonneg_right hP'4 hP'0.le
  have hPP' : P' ≤ P := by linarith
  obtain ⟨_, hY, hYX, hHX⟩ := Task628.block_window_parameters (by linarith : 3 ≤ X)
    (by linarith : 0 ≤ B) hε hlo hhi
  have hs : 0 < Real.sqrt Y := Real.sqrt_pos.mpr (by linarith : 0 < Y)
  have hz : 1 ≤ z := Real.one_le_rpow hY (by linarith)
  have hH : 0 ≤ H := (by positivity : 0 ≤ X ^ (7 / 18 + ε) * P ^ (-4 : ℤ)).trans hlo
  have hab : Y / 4 ≤ Y := by linarith
  have hPz : P * z ≤ V := by
    have hLog : Real.log X ^ (6 * B) ≤ X ^ (ε / 4) := by
      simpa only [one_mul] using hT X ((le_max_left _ _).trans hX)
    have hP6 : P ^ 6 ≤ X ^ (ε / 4) := by
      dsimp only [P]
      rw [← Real.rpow_mul_natCast hL.le]
      simpa only [Nat.cast_ofNat, mul_comm B] using hLog
    have hMargin : z * Real.sqrt Y * X ^ (ε / 4) ≤ X ^ (7 / 18 + ε) := by
      dsimp [z, Y]
      rw [Real.sqrt_eq_rpow, ← Real.rpow_add (by unfold windowY; positivity),
        windowY, ← Real.rpow_mul hX0.le, ← Real.rpow_add hX0]
      refine Real.rpow_le_rpow_of_exponent_le (by linarith) ?_
      have he := short_square_exponent_margin hε.le (show ε ≤ 11 / 36 by linarith)
      nlinarith
    apply (le_div_iff₀ (mul_pos hs hP0)).2
    rw [zpow_neg, zpow_ofNat, ← div_eq_mul_inv] at hlo
    refine ((le_div_iff₀ (pow_pos hP0 4)).2 ?_).trans hlo
    calc
      _ = z * Real.sqrt Y * P ^ 6 := by ring
      _ ≤ z * Real.sqrt Y * X ^ (ε / 4) := mul_le_mul_of_nonneg_left hP6 (by positivity)
      _ ≤ _ := hMargin
  have hV1 : 1 < V := by
    have hp : 1 < P := by linarith
    exact hp.trans_le ((le_mul_of_one_le_right hP0.le hz).trans hPz)
  have hE : 0 ≤ E := by dsimp [E]; positivity
  have hc := cofactor_large_divisor_clipped (H := H) (α := α) (Z := Z) (M := M)
    (by linarith : 3 ≤ X) hY hab hYX (zero_lt_one.trans_le hz)
    hV1 hD.le hPz (show 2 * P' ≤ P by linarith) hE
  have hq : 0 < q := by exact_mod_cast hP0.trans hqP
  refine (hc ?_).trans_eq ?_
  · intro R hRP hRV c d _ hcn hdn
    have hr : R ≤ H / Real.sqrt Y / P' := by
      rw [div_div]
      exact hRV.trans (div_le_div_of_nonneg_left hH (mul_pos hs hP'0)
        (mul_le_mul_of_nonneg_left hPP' hs.le))
    have hc' (n : ℕ) (hn : n ≠ 0) : ‖c n‖ ≤ (n.divisors.card : ℝ) ^ 2 := by
      have hn1 : (1 : ℝ) ≤ n.divisors.card := by
        exact_mod_cast Finset.card_pos.mpr (Nat.nonempty_divisors.mpr hn)
      exact (hcn n).trans (by nlinarith)
    exact hII (B / 2) hB' X Y H α R hX4 (by linarith) hY hYX hH hHX q a hcop
      (hPP'.trans hqP.le) (hqQ.trans (div_le_div_of_nonneg_left hH hP'0 hPP'))
      (display41_of_minor hq hqQ hclose).le hRP.le hr c d hc' (fun n _ => hdn n)
  · dsimp [E]
    rw [show A + 10 = A + (↑(10 : ℕ) : ℝ) by norm_num, Real.rpow_add hL, Real.rpow_natCast]
    field_simp

end LeanLab.KumchevLiu2007.BlockSplit628
