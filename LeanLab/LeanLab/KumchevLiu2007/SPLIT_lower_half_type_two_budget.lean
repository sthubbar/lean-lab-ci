/-
Kumchev and Liu 2007, arXiv 0801.0130.
Liu and Zhan 1997, On a theorem of Hua, Archiv der Mathematik 69.
AI wrote the Lean code. Goldbach is open.
-/
import LeanLab.KumchevLiu2007.QuadraticEnergy674

namespace LeanLab.KumchevLiu2007.BlockSplit628

open Complex

set_option maxHeartbeats 1500000 in
/-- Liu and Zhan 1997 pages 382 and 383, applied to P0088 page 10
Lemma 3.2. Substitute the sizes of the three summation ranges after
Cauchy. The squared diagonal, the second diagonal and the reciprocal
count give the three terms of the quantitative estimate. -/
theorem type_two_budget (x y M : ℝ) (hx : 3 ≤ x) (hy : 0 ≤ y) (hM : 0 < M)
    (d k r : ℕ) (hd : (d : ℝ) ≤ 2 * M) (hk : (k : ℝ) ≤ 2 * Real.sqrt x / M)
    (hr : (r : ℝ) ≤ y / (M * Real.sqrt x)) (δ W : ℝ)
    (hδ0 : 0 ≤ δ) (hW : 0 ≤ W)
    (hδ : δ ≤ y * d * ((2 : ℝ) ^ (46 : ℕ) * k * Real.log x ^ (15 : ℕ)))
    (z : ℂ)
    (hz : ‖z‖ ^ 2 ≤
      ((2 : ℝ) ^ (46 : ℕ) * k * r * Real.log x ^ (15 : ℕ)) *
        ((d : ℝ) * r * k * y ^ 2 + 2 * y ^ 2 * W)) :
    ((d : ℝ) * (δ + 2 * z.re)) ^ 2 ≤
      (2 : ℝ) ^ (100 : ℕ) * Real.log x ^ (32 : ℕ) *
        (M ^ 2 * y ^ 2 * x + y ^ 4 / M + y ^ 3 * W) := by
  let C : ℝ := 2 ^ (46 : ℕ)
  let L := Real.log x
  let s := Real.sqrt x
  have hx0 : 0 < x := by linarith
  have hs : 0 < s := Real.sqrt_pos.2 hx0
  have hs₂ : s ^ 2 = x := Real.sq_sqrt hx0.le
  have hL : 1 ≤ L := (Real.le_log_iff_exp_le hx0).mpr (Real.exp_one_lt_three.le.trans hx)
  have hL0 : 0 ≤ L := by linarith
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hdk : (d : ℝ) * k ≤ 4 * s := calc
    _ ≤ (2 * M) * (2 * s / M) := by gcongr
    _ = _ := by field_simp; ring
  have hkr : (k : ℝ) * r ≤ 2 * y / M ^ 2 := calc
    _ ≤ (2 * s / M) * (y / (M * s)) := by gcongr
    _ = _ := by field_simp
  have hdkr : (d : ℝ) * r * k ≤ 4 * y / M := calc
    _ = (d : ℝ) * ((k : ℝ) * r) := by ring
    _ ≤ (2 * M) * (2 * y / M ^ 2) := by gcongr
    _ = _ := by field_simp; ring
  have hdkr₂ : (d : ℝ) ^ 2 * ((k : ℝ) * r) ≤ 8 * y := calc
    _ ≤ (2 * M) ^ 2 * (2 * y / M ^ 2) := by gcongr
    _ = _ := by field_simp; ring
  have hδ' : δ ≤ 4 * C * y * s * L ^ (15 : ℕ) := calc
    _ ≤ y * d * (C * k * L ^ (15 : ℕ)) := hδ
    _ = C * y * ((d : ℝ) * k) * L ^ (15 : ℕ) := by ring
    _ ≤ C * y * (4 * s) * L ^ (15 : ℕ) := by gcongr
    _ = _ := by ring
  have hδ₂ : (d : ℝ) ^ 2 * δ ^ 2 ≤
      64 * C ^ 2 * L ^ (30 : ℕ) * (M ^ 2 * y ^ 2 * x) := calc
    _ ≤ (2 * M) ^ 2 * (4 * C * y * s * L ^ (15 : ℕ)) ^ 2 := by gcongr
    _ = 64 * C ^ 2 * L ^ (30 : ℕ) * (M ^ 2 * y ^ 2 * s ^ 2) := by ring
    _ = _ := by rw [hs₂]
  have hDg : (d : ℝ) * r * k * y ^ 2 ≤ 4 * y ^ 3 / M := calc
    _ ≤ (4 * y / M) * y ^ 2 := by gcongr
    _ = _ := by ring
  have hz₂ : (d : ℝ) ^ 2 * ‖z‖ ^ 2 ≤
      32 * C * L ^ (15 : ℕ) * (y ^ 4 / M) + 16 * C * L ^ (15 : ℕ) * (y ^ 3 * W) := calc
    _ ≤ (d : ℝ) ^ 2 * ((C * k * r * L ^ (15 : ℕ)) *
        ((d : ℝ) * r * k * y ^ 2 + 2 * y ^ 2 * W)) :=
      mul_le_mul_of_nonneg_left hz (sq_nonneg _)
    _ = (C * ((d : ℝ) ^ 2 * ((k : ℝ) * r)) * L ^ (15 : ℕ)) *
        ((d : ℝ) * r * k * y ^ 2 + 2 * y ^ 2 * W) := by ring
    _ ≤ (C * (8 * y) * L ^ (15 : ℕ)) * (4 * y ^ 3 / M + 2 * y ^ 2 * W) := by gcongr
    _ = _ := by ring
  have hzRe : z.re ^ 2 ≤ ‖z‖ ^ 2 := sq_le_sq.mpr
    (by simpa only [abs_of_nonneg (norm_nonneg z)] using Complex.abs_re_le_norm z)
  have hLog₁ : L ^ (15 : ℕ) ≤ L ^ (32 : ℕ) := pow_le_pow_right₀ hL (by decide)
  have hLog₂ : L ^ (30 : ℕ) ≤ L ^ (32 : ℕ) := pow_le_pow_right₀ hL (by decide)
  have hCombine : (δ + 2 * z.re) ^ 2 ≤ 2 * δ ^ 2 + 8 * ‖z‖ ^ 2 := by
    nlinarith [sq_nonneg (δ - 2 * z.re)]
  change ((d : ℝ) * (δ + 2 * z.re)) ^ 2 ≤ _
  calc
    _ ≤ (d : ℝ) ^ 2 * (2 * δ ^ 2 + 8 * ‖z‖ ^ 2) := by
      rw [mul_pow]
      exact mul_le_mul_of_nonneg_left hCombine (sq_nonneg _)
    _ = 2 * ((d : ℝ) ^ 2 * δ ^ 2) + 8 * ((d : ℝ) ^ 2 * ‖z‖ ^ 2) := by ring
    _ ≤ 2 * (64 * C ^ 2 * L ^ (30 : ℕ) * (M ^ 2 * y ^ 2 * x)) +
          8 * (32 * C * L ^ (15 : ℕ) * (y ^ 4 / M) + 16 * C * L ^ (15 : ℕ) * (y ^ 3 * W)) := by
      gcongr
    _ = (128 * C ^ 2 * L ^ (30 : ℕ)) * (M ^ 2 * y ^ 2 * x) +
          (256 * C * L ^ (15 : ℕ)) * (y ^ 4 / M) +
          (128 * C * L ^ (15 : ℕ)) * (y ^ 3 * W) := by ring
    _ ≤ ((2 : ℝ) ^ (100 : ℕ) * L ^ (32 : ℕ)) * (M ^ 2 * y ^ 2 * x) +
          ((2 : ℝ) ^ (100 : ℕ) * L ^ (32 : ℕ)) * (y ^ 4 / M) +
          ((2 : ℝ) ^ (100 : ℕ) * L ^ (32 : ℕ)) * (y ^ 3 * W) := by
      gcongr <;> dsimp [C] <;> norm_num
    _ = _ := by ring

end LeanLab.KumchevLiu2007.BlockSplit628
