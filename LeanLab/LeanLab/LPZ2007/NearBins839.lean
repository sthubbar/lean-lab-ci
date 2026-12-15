/-
Pintz 2018 pages 30 and 31, displays 9.10 to 9.12.
AI wrote the Lean code. Goldbach is open.
-/
import LeanLab.LPZ2007.HeightBins839
import LeanLab.LPZ2007.TruncationDensity839

namespace LeanLab.LPZ2007

open Finset Real

/-- The near-line density margin persists after summing all of the
geometric height bins at one conductor scale. -/
theorem eq25_near_line_density_height_sum839 (J : Finset ℕ) {X P R h ε : ℝ}
    (hX : 1 ≤ X) (hR : 1 ≤ R) (hRP : R ≤ P) (hP : P ≤ X ^ (41 / 100 : ℝ))
    (hh : 0 ≤ h) (hh' : h ≤ 1 / 1000) (hε : 0 ≤ ε) (hε' : ε ≤ 1 / 1000) :
    let a := (3 + ε) * (3 - 4 * h) / (4 * (1 - 4 * h) * (1 - 2 * h))
    let b := (3 + ε) / (2 * (1 - 4 * h))
    (∑ j ∈ J, ((2 : ℝ) ^ (j + 1) - 1) ^ (h * b - 1) *
      (R ^ a * (P / R) ^ b * X ^ (-1 + 3 * ε)) ^ h) ≤
        (1 - (2 : ℝ) ^ (-1 / 2 : ℝ))⁻¹ * X ^ (-(1 / 20 : ℝ) * h) := by
  intro a b
  have hbpos : 0 < 2 * (1 - 4 * h) := by linarith
  have hb0 : 0 ≤ b := div_nonneg (by positivity) hbpos.le
  have hb : b ≤ 2 := by
    dsimp [b]
    exact (div_le_iff₀ hbpos).mpr (by linarith)
  have he : h * b - 1 ≤ -1 / 2 := by
    have hprod := mul_le_mul hh' hb hb0 (by norm_num : (0 : ℝ) ≤ 1 / 1000)
    linarith
  have hsingle : (R ^ a * (P / R) ^ b * X ^ (-1 + 3 * ε)) ^ h ≤
      X ^ (-(1 / 20 : ℝ) * h) := by
    have h := eq25_near_line_density_margin839 (M := 1)
      hX hR hRP hP le_rfl hh hh' hε hε'
    simpa only [a, b, one_rpow, one_mul] using h
  calc
    _ ≤ ∑ j ∈ J, ((2 : ℝ) ^ (j + 1) - 1) ^ (h * b - 1) *
        X ^ (-(1 / 20 : ℝ) * h) := by
      apply sum_le_sum
      intro j _
      have hbase : (1 : ℝ) ≤ (2 : ℝ) ^ (j + 1) := one_le_pow₀ (by norm_num)
      exact mul_le_mul_of_nonneg_left hsingle (Real.rpow_nonneg (sub_nonneg.mpr hbase) _)
    _ ≤ _ := by
      rw [← sum_mul]
      exact mul_le_mul_of_nonneg_right (eq25_height_bin_weights839 J he (by norm_num)) (by positivity)

end LeanLab.LPZ2007
