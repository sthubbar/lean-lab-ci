/-
P0069 pages 12, 48 and 49. The balance inequality for a direct application
of Theorem 4 to the three separately squared factors from Lemma 34.
AI wrote the Lean code. Goldbach is open.
-/
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Analysis.SpecialFunctions.Pow.Real

namespace LeanLab.BHP1997

/-- In both high prime bands, a divisor exponent within epsilon of the
support cap makes every pair of the three squared lengths fail display 3.6
at the Section 5 value of theta. -/
theorem lemma34_square_exponents_violate_balance {ε b p : ℝ}
    (hε : 0 < ε) (hε8 : ε ≤ 1 / 10 ^ 8)
    (hb₀ : 1 / 2 + 2 * (1 / 16 - 1 / 10 ^ 5) / 4 - 3 * ε ≤ b)
    (hb₁ : b ≤ 1 / 2 + 2 * (1 / 16 - 1 / 10 ^ 5) / 4 - 2 * ε)
    (hp₀ : 1 / 16 < p) (hp₁ : p ≤ 1 / 8) :
    let θ := 1 / 2 + 2 * (1 / 16 - 1 / 10 ^ 5) / 4
    let r := 1 - b - p
    2 * θ - 1 - ε < |b - r| ∧
      2 * θ - 1 - ε < |b - p| ∧
      2 * θ - 1 - ε < |r - p| := by
  dsimp
  refine ⟨?_, ?_, ?_⟩ <;> exact lt_of_lt_of_le (by linarith) (le_abs_self _)

/-- The short factor exponent obtained from the exact height relation in
Lemma 32 satisfies the moment inequalities of Lemma 2. -/
theorem lemma34_short_prime_moment_parameters {Y φ ε lam α : ℝ} {h : ℕ}
    (hY : 0 ≤ Y) (hφ : 0 ≤ φ) (hφ2 : φ ≤ 1 / 2)
    (hε : 0 < ε) (hε4 : ε ≤ 1 / 4) (hl : 0 < lam) (hl2 : lam ≤ 1 / 2)
    (hsize : ε ≤ (1 - φ) * lam) (hh : 1 ≤ h) (hα : 0 ≤ α) (hα1 : α ≤ 1)
    (hlower : 2 / (2 * (h : ℝ) + α) ≤ lam) :
    let β := 2 * ((h : ℝ) + α)
    let γ := (1 - φ - ε) / ((1 - φ) * lam)
    ((Y ^ (1 - φ)) ^ lam) ^ γ = Y ^ (1 - φ - ε) ∧
      1 ≤ γ ∧ γ < 1 / ε ∧ 4 * γ - 2 * (h : ℝ) + ε ≤ β ∧
      2 * (h : ℝ) - ε < β ∧ β < 6 * (h : ℝ) - ε := by
  let d := (1 - φ) * lam
  let γ := (1 - φ - ε) / d
  have hφ' : 0 < 1 - φ := by linarith
  have hd : 0 < d := mul_pos hφ' hl
  have hdle : d ≤ (1 - φ) / 2 := by
    exact (mul_le_mul_of_nonneg_left hl2 hφ'.le).trans_eq (by ring)
  have hh' : (1 : ℝ) ≤ h := by exact_mod_cast hh
  have hbase : 4 / lam ≤ 4 * (h : ℝ) + 2 * α := by
    rw [div_le_iff₀ hl, show (4 * (h : ℝ) + 2 * α) * lam =
      2 * (lam * (2 * (h : ℝ) + α)) by ring]
    linarith only [(div_le_iff₀ (by linarith : 0 < 2 * (h : ℝ) + α)).mp hlower]
  have hdiff : 4 / lam - 4 * γ = 4 * ε / d := by
    simp only [γ, d]
    field_simp
    ring
  have hmargin : ε ≤ 4 * ε / d := by
    rw [le_div_iff₀ hd]
    exact (mul_le_mul_of_nonneg_left (by linarith : d ≤ 4) hε.le).trans_eq (mul_comm ε 4)
  change ((Y ^ (1 - φ)) ^ lam) ^ γ = Y ^ (1 - φ - ε) ∧
    1 ≤ γ ∧ γ < 1 / ε ∧ 4 * γ - 2 * (h : ℝ) + ε ≤ 2 * (h + α) ∧
    2 * (h : ℝ) - ε < 2 * (h + α) ∧ 2 * (h + α) < 6 * h - ε
  refine ⟨?_, ?_, ?_, by linarith, by linarith, by linarith⟩
  · rw [← Real.rpow_mul hY, ← Real.rpow_mul hY]
    change Y ^ (d * ((1 - φ - ε) / d)) = _
    rw [mul_div_cancel₀ _ hd.ne']
  · rw [show γ = (1 - φ - ε) / d from rfl, le_div_iff₀ hd, one_mul]
    linarith
  · rw [show γ = (1 - φ - ε) / d from rfl, div_lt_div_iff₀ hd hε, one_mul]
    exact (mul_lt_of_lt_one_left hε (by linarith : 1 - φ - ε < 1)).trans_le hsize

/-- With a common positive epsilon in the two expressions, the height scale
from page 47 is larger than the printed short factor power in this range. -/
theorem lemma34_printed_short_power_lt_height {Y φ ε lam : ℝ} (hY : 1 < Y)
    (hε : 0 < ε) (hl : 0 < lam) (hsmall : lam < 1 - φ - ε) :
    ((Y ^ (1 - φ)) ^ lam) ^ (1 / (lam + ε)) < Y ^ (1 - φ - ε) := by
  have hY0 : 0 ≤ Y := by linarith
  rw [← Real.rpow_mul hY0, ← Real.rpow_mul hY0]
  apply Real.rpow_lt_rpow_of_exponent_lt hY
  rw [mul_one_div, div_lt_iff₀ (add_pos hl hε)]
  nlinarith [mul_pos hε (sub_pos.mpr hsmall)]

end LeanLab.BHP1997
