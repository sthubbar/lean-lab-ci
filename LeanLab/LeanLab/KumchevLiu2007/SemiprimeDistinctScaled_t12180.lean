/-
Scaled-width square energy bound for hypothesis A2.2.
AI wrote the Lean code. Goldbach is open.
Cycle-free bridge for FREE-cursor task12180.
-/
import LeanLab.KumchevLiu2007.SPLIT_block_square_relative_width

namespace LeanLab.KumchevLiu2007.BlockSplit628

open MeasureTheory Task556a
open scoped BigOperators

theorem relative_square_energy_le_of_scaled_width_t12180 {Y δ W P K : ℝ} {c : ℕ → ℂ}
    (hY : 0 < Y) (hδ : 0 ≤ δ) (hP : 0 < P) (hK : 0 ≤ K)
    (hshort : δ * Y ≤ W / P ^ 2) (hscale : Real.sqrt Y * P ^ 2 ≤ W)
    (hc : ∀ m ∈ squareWindow Y, ‖c m‖ ≤ K) :
    relativeSquareEnergy Y δ c ≤ 4 * K ^ 2 * W ^ 2 * P ^ (-4 : ℤ) := by
  let R := Real.sqrt Y
  let L := W / P ^ 2
  have hR : 0 < R := Real.sqrt_pos.mpr hY
  have hRL : R ≤ L := (le_div_iff₀ (pow_pos hP 2)).mpr hscale
  have hpoints (t : ℝ) (ht : t ∈ Set.Icc (Y / 4) Y) :
      ‖∑ m ∈ (squareWindow Y).filter
        (fun m : ℕ => t < (m : ℝ) ^ 2 ∧ (m : ℝ) ^ 2 ≤ t + δ * t), c m‖ ^ 2 ≤
        (2 * K * L / R) ^ 2 := by
    let T := (squareWindow Y).filter
      (fun m : ℕ => t < (m : ℝ) ^ 2 ∧ (m : ℝ) ^ 2 ≤ t + δ * t)
    have hcard : (T.card : ℝ) ≤ 2 * L / R := calc
      _ ≤ δ * Y / R + 1 := card_relativeSquares_le hY hδ ht.2
      _ ≤ L / R + L / R :=
        add_le_add (div_le_div_of_nonneg_right hshort hR.le) ((one_le_div hR).mpr hRL)
      _ = _ := by ring
    apply pow_le_pow_left₀ (norm_nonneg _)
    have hn := norm_sum_le_of_le T (fun m hm => hc m (Finset.mem_filter.mp hm).1)
    rw [Finset.sum_const, nsmul_eq_mul] at hn
    calc
      _ ≤ (T.card : ℝ) * K := hn
      _ ≤ (2 * L / R) * K := mul_le_mul_of_nonneg_right hcard hK
      _ = _ := by ring
  have hInt := intervalIntegral.integral_mono_on (by linarith : Y / 4 ≤ Y)
    (relativeSquareEnergy_integrable Y δ c) intervalIntegrable_const hpoints
  change relativeSquareEnergy Y δ c ≤ _ at hInt
  rw [intervalIntegral.integral_const, smul_eq_mul] at hInt
  calc
    _ ≤ (Y - Y / 4) * (2 * K * L / R) ^ 2 := hInt
    _ ≤ Y * (2 * K * L / R) ^ 2 :=
      mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
    _ = R ^ 2 * (2 * K * L / R) ^ 2 := by rw [Real.sq_sqrt hY.le]
    _ = _ := by
      rw [zpow_neg, zpow_ofNat, ← div_eq_mul_inv]
      dsimp only [L]
      field_simp [hR.ne', hP.ne']
      ring

end LeanLab.KumchevLiu2007.BlockSplit628