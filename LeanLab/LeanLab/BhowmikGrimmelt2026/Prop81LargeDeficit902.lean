/-
The upper portion of the exceptional zero width in the Proposition 8.1 split.
AI wrote the Lean code. Goldbach is open.
-/
import LeanLab.BhowmikGrimmelt2026.BetaNearOne897
import Mathlib.Analysis.SpecialFunctions.Pow.Complex

namespace LeanLab.BhowmikGrimmelt2026

/-- In the part of the split width with deficit times log X at least one
quarter and log X at least eight, the secondary term fits inside half the
threshold when its singular coefficient is bounded by the ordinary series.
The coefficient bound is display 6.5 and the beta estimate uses display 6.9. -/
theorem character_term_le_half_threshold_of_large_deficit902
    (X δ S r φ : ℝ) (g : ℂ) (n : ℕ) (hX : 2 ≤ X) (hlog : 8 ≤ Real.log X)
    (hδ : 0 ≤ δ) (hδhi : δ ≤ (1 / 2) / Real.log X) (hδlo : 1 / 4 ≤ δ * Real.log X)
    (hn : 1 ≤ n) (hnX : (n : ℝ) ≤ X) (hr : 0 ≤ r) (hg : ‖g‖ ≤ S) :
    ‖g * (Complex.Gamma ((1 - δ : ℝ) : ℂ) * Complex.Gamma ((1 - δ : ℝ) : ℂ) /
        Complex.Gamma (((1 - δ : ℝ) : ℂ) + ((1 - δ : ℝ) : ℂ))) *
          (n : ℂ) ^ (2 * ((1 - δ : ℝ) : ℂ) - 1)‖ ≤
      (4 : ℝ) * (S * X * (δ * Real.log X) ^ ((1 : ℝ) / 10) +
        S * n * r / φ ^ 2 + X ^ (1 - (1 : ℝ) / 10)) / 2 := by
  have hlogpos : 0 < Real.log X := by linarith
  have hS : 0 ≤ S := (norm_nonneg _).trans hg
  have hX0 : 0 ≤ X := by linarith
  have hδ0 : (1 / 2 : ℝ) / Real.log X ≤ 1 / 4 := by
    rw [div_le_iff₀ hlogpos]
    linarith
  have hβ : 1 - (1 / 2 : ℝ) / Real.log X ≤ (((1 - δ : ℝ) : ℂ)).re := by
    simp only [Complex.ofReal_re]
    linarith
  have hBeta := betaC_near_one897 (show 1 < X by linarith) (show 0 ≤ (1 / 2 : ℝ) by norm_num)
    hδ0 hβ hβ
  have hBeta' : ‖Complex.Gamma ((1 - δ : ℝ) : ℂ) * Complex.Gamma ((1 - δ : ℝ) : ℂ) /
      Complex.Gamma (((1 - δ : ℝ) : ℂ) + ((1 - δ : ℝ) : ℂ))‖ ≤ 5 / 4 := by
    refine hBeta.trans ?_
    have hsmall : (2 : ℝ) / Real.log X ≤ 1 / 4 := by
      rw [div_le_iff₀ hlogpos]
      linarith
    linarith
  have hpow : ‖(n : ℂ) ^ (2 * ((1 - δ : ℝ) : ℂ) - 1)‖ ≤ (n : ℝ) := by
    rw [Complex.norm_natCast_cpow_of_pos (by omega : 0 < n)]
    have hre : (2 * ((1 - δ : ℝ) : ℂ) - 1).re = 1 - 2 * δ := by simp <;> ring
    rw [hre]
    calc
      _ ≤ (n : ℝ) ^ (1 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn) (by linarith)
      _ = _ := Real.rpow_one _
  have hroot : (3 / 4 : ℝ) ≤ (δ * Real.log X) ^ ((1 : ℝ) / 10) := by
    have h10 : (3 / 4 : ℝ) ^ (10 : ℕ) ≤ δ * Real.log X :=
      (by norm_num : (3 / 4 : ℝ) ^ (10 : ℕ) ≤ 1 / 4).trans hδlo
    have h := Real.rpow_le_rpow (by positivity) h10 (by norm_num : (0 : ℝ) ≤ 1 / 10)
    have hinv : (((3 / 4 : ℝ) ^ (10 : ℕ))) ^ ((10 : ℝ)⁻¹) = 3 / 4 := by
      exact Real.pow_rpow_inv_natCast (by norm_num) (by norm_num)
    rw [show (1 / 10 : ℝ) = (10 : ℝ)⁻¹ by norm_num, hinv] at h
    simpa [one_div] using h
  have hupper : ‖g * (Complex.Gamma ((1 - δ : ℝ) : ℂ) * Complex.Gamma ((1 - δ : ℝ) : ℂ) /
      Complex.Gamma (((1 - δ : ℝ) : ℂ) + ((1 - δ : ℝ) : ℂ))) *
        (n : ℂ) ^ (2 * ((1 - δ : ℝ) : ℂ) - 1)‖ ≤ S * (5 / 4) * X := by
    rw [norm_mul, norm_mul]
    exact mul_le_mul (mul_le_mul hg hBeta' (norm_nonneg _) hS) (hpow.trans hnX)
      (norm_nonneg _) (by positivity)
  have hmain := mul_le_mul_of_nonneg_left hroot (mul_nonneg hS hX0)
  have hcond : 0 ≤ S * n * r / φ ^ 2 := by positivity
  have hpower := Real.rpow_nonneg hX0 (1 - (1 : ℝ) / 10)
  have hscalar : S * (5 / 4) * X ≤
      (4 : ℝ) * (S * X * (δ * Real.log X) ^ ((1 : ℝ) / 10) +
        S * n * r / φ ^ 2 + X ^ (1 - (1 : ℝ) / 10)) / 2 := by
    nlinarith only [hmain, hcond, hpower, mul_nonneg hS hX0]
  exact hupper.trans hscalar

end LeanLab.BhowmikGrimmelt2026

#print axioms LeanLab.BhowmikGrimmelt2026.character_term_le_half_threshold_of_large_deficit902
