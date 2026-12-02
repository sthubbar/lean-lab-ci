/-
Kumchev and Liu 2007, arXiv 0801.0130.
AI wrote the Lean code. Goldbach is open.
-/
import LeanLab.KumchevLiu2007.InteriorHalvesAux

namespace LeanLab.KumchevLiu2007.BlockSplit628

open Real Task556a

/-- P0088 page 11 Lemma 3.4 as used on page 15 after display 52.
On the lower half take x equal to Y over four. The block length gives
the power margin for Case 1 and the cutoff margin for Case 3. The same
parameter choice bounds the ratio of the two logarithms. -/
theorem lower_half_parameters (b B ε x0 : ℝ) (hb : 0 ≤ b) (hB : 0 < B)
    (hε : 0 < ε) (hε' : ε ≤ 7 / 18) :
    ∃ X0 : ℝ, 2 ≤ X0 ∧ ∀ X H : ℝ, X0 ≤ X →
      X ^ (7 / 18 + ε) * (Real.log X ^ B) ^ (-4 : ℤ) ≤ H →
      H ≤ windowY X ε * (Real.log X ^ B) ^ (-4 : ℤ) →
      let x := windowY X ε / 4
      max x0 3 ≤ x ∧ x ^ (3 / 5 : ℝ) ≤ H ∧ H ≤ x ∧
      0 < Real.log x ∧ Real.log x ≤ Real.log X ∧ Real.log X ≤ 2 * Real.log x ∧
      windowY X ε ^ (1 / 6 + ε / 2) ≤ H / Real.sqrt x / Real.log x ^ (2 * b) := by
  let δ := ε * (3 / 8 - ε / 4)
  have hδ : 0 < δ := mul_pos hε (by linarith)
  have eLog := (isLittleO_log_rpow_rpow_atTop (4 * B + 2 * b) hδ).bound one_pos
  have eP := ((tendsto_rpow_atTop hB).comp Real.tendsto_log_atTop).eventually_ge_atTop 2
  have eFour := (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 12)).eventually_ge_atTop 4
  have eSize := (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).eventually_ge_atTop
    (max x0 3)
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (eLog.and (eP.and (eFour.and eSize)))
  refine ⟨max N 3, by linarith [le_max_right N (3 : ℝ)], ?_⟩
  intro X H hX hlo hhi
  obtain ⟨hlogGap, hPtwo, hFour, hSize⟩ := hN X ((le_max_left _ _).trans hX)
  have hX3 : 3 ≤ X := (le_max_right _ _).trans hX
  have hX0 : 0 < X := by linarith
  have hX1 : 1 ≤ X := by linarith
  have hLX : 0 < Real.log X := Real.log_pos (by linarith)
  have hLX1 : 1 ≤ Real.log X :=
    (Real.le_log_iff_exp_le hX0).mpr (Real.exp_one_lt_three.le.trans hX3)
  let Y := windowY X ε
  let x := Y / 4
  let P := Real.log X ^ B
  have hY0 : 0 < Y := Real.rpow_pos_of_pos hX0 _
  have hY1 : 1 ≤ Y := Real.one_le_rpow hX1 (by linarith)
  have hx0 : 0 < x := by dsimp [x]; positivity
  have hYle : Y ≤ X := by
    change X ^ (7 / 12 + ε / 2) ≤ X
    calc
      _ ≤ X ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hX1 (by linarith)
      _ = _ := Real.rpow_one X
  have hxHalf : X ^ (1 / 2 : ℝ) ≤ x := by
    rw [show x = Y / 4 from rfl, le_div_iff₀ (by norm_num : (0 : ℝ) < 4)]
    calc
      X ^ (1 / 2 : ℝ) * 4 ≤ X ^ (1 / 2 : ℝ) * X ^ (1 / 12 : ℝ) := by gcongr
      _ = X ^ (7 / 12 : ℝ) := by rw [← Real.rpow_add hX0]; norm_num
      _ ≤ Y := Real.rpow_le_rpow_of_exponent_le hX1 (by linarith)
  have hlogx : Real.log X ≤ 2 * Real.log x := by
    have h := Real.log_le_log (Real.rpow_pos_of_pos hX0 _) hxHalf
    rw [Real.log_rpow hX0] at h
    linarith
  have hlx : 0 < Real.log x := by linarith
  have hxY : x ≤ Y := by dsimp [x]; linarith
  have hlogLe := Real.log_le_log hx0 (hxY.trans hYle)
  have hP0 : 0 < P := Real.rpow_pos_of_pos hLX _
  have hP4 : 0 < P ^ 4 := pow_pos hP0 4
  have he : (Real.log X ^ B) ^ (-4 : ℤ) = (P ^ (4 : ℕ))⁻¹ := by
    rw [zpow_neg, zpow_ofNat]
  rw [he, ← div_eq_mul_inv, div_le_iff₀ hP4] at hlo
  rw [he, ← div_eq_mul_inv] at hhi
  have hPge : 4 ≤ P ^ 4 := by
    have h := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) hPtwo 4
    norm_num at h
    linarith
  have Hyx : H ≤ x := hhi.trans (div_le_div_of_nonneg_left hY0.le (by norm_num) hPge)
  have hcut : Y ^ (1 / 6 + ε / 2) * Real.sqrt Y * Real.log X ^ (2 * b) ≤ H := by
    apply le_of_mul_le_mul_right _ hP4
    have hpow : P ^ (4 : ℕ) = Real.log X ^ (4 * B) := by
      dsimp [P]
      rw [← Real.rpow_natCast, ← Real.rpow_mul hLX.le]
      push_cast
      ring_nf
    have hgap : Real.log X ^ (4 * B + 2 * b) ≤ X ^ δ := by
      simpa only [Real.norm_of_nonneg (Real.rpow_nonneg hLX.le _),
        Real.norm_of_nonneg (Real.rpow_nonneg hX0.le _), one_mul] using hlogGap
    calc
      _ = (Y ^ (1 / 6 + ε / 2) * Real.sqrt Y) * Real.log X ^ (4 * B + 2 * b) := by
        rw [hpow, mul_assoc, ← Real.rpow_add hLX, add_comm (2 * b)]
      _ ≤ (Y ^ (1 / 6 + ε / 2) * Real.sqrt Y) * X ^ δ :=
        mul_le_mul_of_nonneg_left hgap (by positivity)
      _ = X ^ (7 / 18 + ε) := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_add hY0]
        dsimp only [Y, windowY]
        rw [← Real.rpow_mul hX0.le, ← Real.rpow_add hX0]
        congr 1
        dsimp [δ]
        ring
      _ ≤ H * P ^ 4 := hlo
  refine ⟨hSize.trans hxHalf, ?_, Hyx, hlx, hlogLe, hlogx, ?_⟩
  · calc
      x ^ (3 / 5 : ℝ) ≤ Y ^ (3 / 5 : ℝ) := Real.rpow_le_rpow hx0.le hxY (by norm_num)
      _ ≤ Y ^ (1 / 6 + ε / 2) * Real.sqrt Y := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_add hY0]
        exact Real.rpow_le_rpow_of_exponent_le hY1 (by linarith)
      _ ≤ Y ^ (1 / 6 + ε / 2) * Real.sqrt Y * Real.log X ^ (2 * b) :=
        le_mul_of_one_le_right (by positivity) (Real.one_le_rpow hLX1 (by positivity))
      _ ≤ H := hcut
  · rw [div_div, le_div_iff₀ (by positivity : 0 < Real.sqrt x * Real.log x ^ (2 * b))]
    calc
      _ ≤ Y ^ (1 / 6 + ε / 2) * (Real.sqrt Y * Real.log X ^ (2 * b)) := by
        gcongr
      _ = Y ^ (1 / 6 + ε / 2) * Real.sqrt Y * Real.log X ^ (2 * b) := by ring
      _ ≤ H := hcut

end LeanLab.KumchevLiu2007.BlockSplit628
