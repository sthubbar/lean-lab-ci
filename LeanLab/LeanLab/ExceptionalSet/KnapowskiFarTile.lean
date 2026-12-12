import LeanLab.ExceptionalSet.SPLIT_knapowski_sections3to6_1129

/-!
Knapowski 1962, pages 173 and 174, the upper left squares of section 5.
Source https://doi.org/10.5486/PMD.1962.9.1-2.18
AI wrote the Lean code. Goldbach is open.
-/

namespace LeanLab.ExceptionalSet.UpJ200.KnapowskiFarTile

open Complex Finset
open KnapowskiSec36Split1129

/-- Knapowski 1962, page 173. The residue coefficient to the left of the
center has exponential decay in the real distance and inverse decay in
any positive lower bound for the complex distance. -/
private theorem coefficient_left_bound (α : ℝ) (hα : 0 < α) (ρ z : ℂ) (hρ : ρ.re < 1)
    (hx : z.re ≤ ρ.re) (D : ℝ) (hD : 0 < D) (hZ : D ≤ ‖z - ρ‖) :
    ‖aKnap1129 α ρ z‖ ≤ Real.exp ((α / (1 - ρ.re)) * (z.re - ρ.re)) /
      ((α / (1 - ρ.re)) * D) := by
  let B := α / (1 - ρ.re)
  let w := z - ρ
  have hB : 0 < B := div_pos hα (sub_pos.mpr hρ)
  have hA : 2 * α / (1 - ρ.re) = 2 * B := by dsimp [B]; ring
  have hne : z ≠ ρ := by intro he; simp [he] at hZ; linarith
  have hre : w.re ≤ 0 := by simp only [w, sub_re]; linarith
  have hN : ‖Complex.exp ((B : ℂ) * w) - Complex.exp (-((B : ℂ) * w))‖ ≤
      2 * Real.exp (-B * w.re) := by
    calc _ ≤ ‖Complex.exp ((B : ℂ) * w)‖ + ‖Complex.exp (-((B : ℂ) * w))‖ := norm_sub_le _ _
      _ ≤ _ := by
        rw [Complex.norm_exp, Complex.norm_exp, Complex.neg_re, Complex.mul_re, Complex.ofReal_re,
          Complex.ofReal_im, zero_mul, sub_zero, two_mul, neg_mul]
        apply add_le_add_left
        apply Real.exp_le_exp.mpr
        have h := mul_nonpos_of_nonneg_of_nonpos hB.le hre
        linarith
  rw [aKnap1129, if_neg hne, hA]
  change ‖Complex.exp (((2 * B : ℝ) : ℂ) * w) *
      ((Complex.exp ((B : ℂ) * w) - Complex.exp (-((B : ℂ) * w))) / (2 * (B : ℂ) * w))‖ ≤
        Real.exp (B * w.re) / (B * D)
  rw [norm_mul, norm_div, norm_mul, norm_mul, norm_ofNat, Complex.norm_real,
    Real.norm_of_nonneg hB.le, norm_exp, mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero]
  calc _ ≤ Real.exp (2 * B * w.re) * (2 * Real.exp (-B * w.re) / (2 * B * D)) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact div_le_div₀ (by positivity) hN (by positivity)
          (mul_le_mul_of_nonneg_left hZ (by positivity))
    _ = (2 * (Real.exp (2 * B * w.re) * Real.exp (-B * w.re))) / (2 * B * D) := by ring
    _ = _ := by
        rw [← Real.exp_add, show 2 * B * w.re + -B * w.re = B * w.re by ring]
        rw [show 2 * B * D = 2 * (B * D) by ring, mul_div_mul_left _ _ (by norm_num : (2 : ℝ) ≠ 0)]

/-- LEAF. Class MEDIUM. Knapowski 1962, page 173, the estimate for an
upper left square in section 5. CONDITIONAL ON its multiplicity count
with the logarithmic factor bounded by the vertical square index. -/
theorem knapowski_left_tile_weighted_bound (α : ℝ) (hα : 0 < α) (ρ : ℂ) (hρ : ρ.re < 1)
    (μ ν r : ℕ) (hμ : 1 ≤ μ) (hν : 1 ≤ ν) (hr : 1 ≤ r)
    (F : Finset ℂ) (w : ℂ → ℝ) (hw : ∀ z ∈ F, 0 ≤ w z)
    (hTile : ∀ z ∈ F,
      z.re ≤ ρ.re - ((μ : ℝ) - 1) * (1 - ρ.re) ∧ (ν : ℝ) * (1 - ρ.re) ≤ ‖z - ρ‖)
    (C lam : ℝ) (hCount : ∑ z ∈ F, w z ≤ C * ((μ : ℝ) + 1) * (ν : ℝ) * lam) :
    (∑ z ∈ F, w z * ‖aKnap1129 α ρ z‖ ^ r) ≤
      C * ((μ : ℝ) + 1) * lam * Real.exp (-(α * ((μ : ℝ) - 1) * r)) /
        (α ^ r * (ν : ℝ) ^ (r - 1)) := by
  have hd : 0 < 1 - ρ.re := sub_pos.mpr hρ
  have hm : (1 : ℝ) ≤ μ := by exact_mod_cast hμ
  have hn : (0 : ℝ) < ν := by exact_mod_cast (show 0 < ν by omega)
  let q := Real.exp (-(α * ((μ : ℝ) - 1))) / (α * (ν : ℝ))
  have hq : 0 ≤ q := by dsimp [q]; positivity
  have hK (z : ℂ) (hz : z ∈ F) : ‖aKnap1129 α ρ z‖ ≤ q := by
    obtain ⟨hrz, hdist⟩ := hTile z hz
    have hx : z.re ≤ ρ.re := by nlinarith
    refine (coefficient_left_bound α hα ρ z hρ hx ((ν : ℝ) * (1 - ρ.re)) (by positivity) hdist).trans ?_
    have hden : α / (1 - ρ.re) * ((ν : ℝ) * (1 - ρ.re)) = α * (ν : ℝ) := by
      field_simp
    rw [hden]
    apply div_le_div_of_nonneg_right _ (by positivity)
    apply Real.exp_le_exp.mpr
    rw [div_mul_eq_mul_div, div_le_iff₀ hd]
    nlinarith
  calc
    _ ≤ ∑ z ∈ F, w z * q ^ r := Finset.sum_le_sum fun z hz =>
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hK z hz) r) (hw z hz)
    _ ≤ (C * ((μ : ℝ) + 1) * (ν : ℝ) * lam) * q ^ r := by
      rw [← Finset.sum_mul]
      exact mul_le_mul_of_nonneg_right hCount (pow_nonneg hq r)
    _ = _ := by
      dsimp [q]
      have hpow : (ν : ℝ) ^ r = (ν : ℝ) ^ (r - 1) * (ν : ℝ) := by
        nth_rw 1 [show r = r - 1 + 1 by omega]
        exact pow_succ _ _
      rw [div_pow, mul_pow, ← Real.exp_nat_mul, hpow]
      rw [show (r : ℝ) * -(α * ((μ : ℝ) - 1)) = -(α * ((μ : ℝ) - 1) * r) by ring]
      field_simp

end LeanLab.ExceptionalSet.UpJ200.KnapowskiFarTile
