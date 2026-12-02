/-
P0088 page 15 after display 52.
AI wrote the Lean code. Goldbach is open.
-/
import LeanLab.KumchevLiu2007.InteriorHalvesAux

namespace LeanLab.KumchevLiu2007.BlockSplit628

open Real LeanLab.KumchevLiu2007 Task556a

/-- LEAF. Class EASY. P0088 page 15 after display 52.
At x equal to Y over two, the block range gives the square root lower
bound, the upper bound on the length and the rough cutoff bound.
The power margin absorbs the six logarithmic powers. -/
theorem upper_half_window_parameters (B ε x0 : ℝ) (hB : 0 < B) (hε : 0 < ε)
    (hεhi : ε ≤ 7 / 18) :
    ∃ X0 : ℝ, 2 ≤ X0 ∧ ∀ X H : ℝ, X0 ≤ X →
      X ^ (7 / 18 + ε) * (Real.log X ^ B) ^ (-4 : ℤ) ≤ H →
      H ≤ windowY X ε * (Real.log X ^ B) ^ (-4 : ℤ) →
      let x := windowY X ε / 2
      x0 ≤ x ∧ 0 < x ∧ 0 < Real.log x ∧
      Real.log x ≤ Real.log X ∧ Real.log X ≤ 2 * Real.log x ∧
      Real.sqrt x ≤ H ∧ H ≤ x ∧
      windowY X ε ^ (1 / 6 + ε / 2) ≤ H / Real.sqrt x / Real.log x ^ (2 * B) := by
  let δ := ε * (3 / 8 - ε / 4)
  have hδ : 0 < δ := mul_pos hε (by linarith)
  have h1 : ∀ᶠ X : ℝ in Filter.atTop, 2 ≤ Real.log X ^ B :=
    ((tendsto_rpow_atTop hB).comp Real.tendsto_log_atTop).eventually_ge_atTop 2
  have h2 := (isLittleO_log_rpow_rpow_atTop (6 * B) hδ).bound (by norm_num : (0 : ℝ) < 1)
  have h3 : ∀ᶠ X : ℝ in Filter.atTop, 2 ≤ X ^ (1 / 12 : ℝ) :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 12)).eventually_ge_atTop 2
  have h4 : ∀ᶠ X : ℝ in Filter.atTop, 2 * x0 ≤ X ^ (7 / 12 : ℝ) :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 7 / 12)).eventually_ge_atTop _
  obtain ⟨T, hT⟩ := Filter.eventually_atTop.mp (h1.and (h2.and (h3.and h4)))
  refine ⟨max T 2, le_max_right _ _, ?_⟩
  intro X H hTX hlo hhi x
  have hX2 : 2 ≤ X := (le_max_right _ _).trans hTX
  have hX : 0 < X := by linarith
  have hL : 0 < Real.log X := Real.log_pos (by linarith)
  let P := Real.log X ^ B
  obtain ⟨hP2, hgap, hhalf, hx0⟩ := hT X ((le_max_left _ _).trans hTX)
  have hP : 0 < P := by dsimp [P]; positivity
  have hP4 : 0 < P ^ 4 := pow_pos hP _
  have hpow : P ^ (-4 : ℤ) = (P ^ 4)⁻¹ := by rw [zpow_neg]; norm_cast
  change X ^ (7 / 18 + ε) * P ^ (-4 : ℤ) ≤ H at hlo
  change H ≤ windowY X ε * P ^ (-4 : ℤ) at hhi
  rw [hpow, ← div_eq_mul_inv, div_le_iff₀ hP4] at hlo
  rw [hpow, ← div_eq_mul_inv, le_div_iff₀ hP4] at hhi
  have hYpos : 0 < windowY X ε := Real.rpow_pos_of_pos hX _
  have hYlo : X ^ (7 / 12 : ℝ) ≤ windowY X ε :=
    Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
  have hYhi : windowY X ε ≤ X := by
    unfold windowY
    simpa using Real.rpow_le_rpow_of_exponent_le (by linarith : 1 ≤ X)
      (by linarith : 7 / 12 + ε / 2 ≤ (1 : ℝ))
  have hx : 0 < x := by dsimp [x]; positivity
  have hlog : Real.log X ≤ 2 * Real.log x := by
    have hsplit : X ^ (7 / 12 : ℝ) = X ^ (1 / 2 : ℝ) * X ^ (1 / 12 : ℝ) := by
      rw [← Real.rpow_add hX]
      norm_num
    have hpowx : X ^ (1 / 2 : ℝ) ≤ x := by
      dsimp [x]
      nlinarith only [hYlo, hsplit, hhalf,
        mul_nonneg (sub_nonneg.mpr hhalf) (Real.rpow_nonneg hX.le (1 / 2 : ℝ))]
    have h := Real.log_le_log (Real.rpow_pos_of_pos hX _) hpowx
    rw [Real.log_rpow hX] at h
    linarith
  have hlx : 0 < Real.log x := by linarith
  have hlogs : Real.log x ≤ Real.log X := Real.log_le_log hx (by dsimp [x]; linarith)
  have hP6 : P ^ 6 ≤ X ^ δ := by
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (Real.rpow_pos_of_pos hL _),
      abs_of_pos (Real.rpow_pos_of_pos hX _), one_mul] at hgap
    dsimp only [P]
    rw [← Real.rpow_natCast, ← Real.rpow_mul hL.le]
    convert hgap using 2
    norm_num
    ring
  have hP4le : P ^ 4 ≤ P ^ 6 := pow_le_pow_right₀ (by dsimp [P]; linarith) (by norm_num)
  have hroot : Real.sqrt (windowY X ε) = X ^ ((7 / 12 + ε / 2) / 2) := by
    rw [Real.sqrt_eq_rpow, windowY, ← Real.rpow_mul hX.le]
    ring_nf
  have hSqrt : Real.sqrt (windowY X ε) ≤ H := by
    apply le_of_mul_le_mul_right _ hP4
    calc
      _ ≤ X ^ ((7 / 12 + ε / 2) / 2) * X ^ δ := by
        rw [hroot]
        exact mul_le_mul_of_nonneg_left (hP4le.trans hP6) (Real.rpow_nonneg hX.le _)
      _ ≤ X ^ (7 / 18 + ε) := by
        rw [← Real.rpow_add hX]
        apply Real.rpow_le_rpow_of_exponent_le (by linarith)
        dsimp [δ]
        nlinarith
      _ ≤ _ := hlo
  have hH0 : 0 ≤ H := (Real.sqrt_nonneg _).trans hSqrt
  have hP4ge : (2 : ℝ) ≤ P ^ 4 := by
    have := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) hP2 4
    norm_num at this
    linarith
  have hHx : H ≤ x := by
    dsimp [x]
    nlinarith only [hhi, mul_nonneg hH0 (sub_nonneg.mpr hP4ge)]
  have hsx : Real.sqrt x ≤ Real.sqrt (windowY X ε) := Real.sqrt_le_sqrt (by dsimp [x]; linarith)
  have hp2 : Real.log x ^ (2 * B) ≤ P ^ 2 := by
    dsimp only [P]
    rw [← Real.rpow_natCast, ← Real.rpow_mul hL.le]
    push_cast
    rw [mul_comm B]
    exact Real.rpow_le_rpow hlx.le hlogs (by linarith)
  refine ⟨by dsimp [x]; linarith [hYlo], hx, hlx, hlogs, hlog, hsx.trans hSqrt, hHx, ?_⟩
  have hzpos := Real.rpow_nonneg hYpos.le (1 / 6 + ε / 2)
  have hsxp := Real.sqrt_pos.mpr hx
  have hpx := Real.rpow_pos_of_pos hlx (2 * B)
  -- Compare the cutoff times the two denominators, then cancel the block loss.
  rw [le_div_iff₀ hpx, le_div_iff₀ hsxp]
  have hmargin :
      windowY X ε ^ (1 / 6 + ε / 2) * Real.sqrt (windowY X ε) * P ^ 6 ≤ X ^ (7 / 18 + ε) := by
    rw [hroot, windowY, ← Real.rpow_mul hX.le, ← Real.rpow_add hX]
    calc
      _ ≤ X ^ ((7 / 12 + ε / 2) * (1 / 6 + ε / 2) + (7 / 12 + ε / 2) / 2) * X ^ δ :=
        mul_le_mul_of_nonneg_left hP6 (Real.rpow_nonneg hX.le _)
      _ = _ := by rw [← Real.rpow_add hX]; congr 1; dsimp [δ]; ring
  have hbound :
      windowY X ε ^ (1 / 6 + ε / 2) * (Real.sqrt x * Real.log x ^ (2 * B)) * P ^ 4 ≤ H * P ^ 4 := by
    calc
      _ ≤ windowY X ε ^ (1 / 6 + ε / 2) *
          (Real.sqrt (windowY X ε) * P ^ 2) * P ^ 4 :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
          (mul_le_mul hsx hp2 hpx.le (Real.sqrt_nonneg _)) hzpos) hP4.le
      _ = windowY X ε ^ (1 / 6 + ε / 2) * Real.sqrt (windowY X ε) * P ^ 6 := by ring
      _ ≤ _ := hmargin.trans hlo
  have hcan := le_of_mul_le_mul_right hbound hP4
  linarith only [hcan, show windowY X ε ^ (1 / 6 + ε / 2) *
    (Real.sqrt x * Real.log x ^ (2 * B)) =
    windowY X ε ^ (1 / 6 + ε / 2) * Real.log x ^ (2 * B) * Real.sqrt x by ring]

/-- LEAF. Class EASY. P0088 page 15 after display 52.
Replacing log x by log X in the saving costs at most two to the A
when log X is at most twice log x. -/
theorem upper_half_log_saving (C H x L A : ℝ) (hC : 0 ≤ C) (hA : 0 < A)
    (hL : 0 < L) (hlog : L ≤ 2 * Real.log x) :
    C * H ^ 2 / Real.log x ^ A ≤ C * 2 ^ A * H ^ 2 / L ^ A := by
  have h1 : (L / 2) ^ A ≤ Real.log x ^ A :=
    Real.rpow_le_rpow (by positivity) (by linarith) hA.le
  have h2 := Real.div_rpow hL.le (by norm_num : (0 : ℝ) ≤ 2) A
  calc
    _ ≤ C * H ^ 2 / (L / 2) ^ A := div_le_div_of_nonneg_left (by positivity) (by positivity) h1
    _ = _ := by rw [h2]; field_simp

end LeanLab.KumchevLiu2007.BlockSplit628
