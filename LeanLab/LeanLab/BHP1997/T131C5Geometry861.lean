/-
P0069 pages 12 and 42. Exponent comparisons for the discarded five-variable regions.
AI wrote the Lean code. Goldbach is open.
-/
import LeanLab.BHP1997.Thm4Exponents

namespace LeanLab.BHP1997.T131C5Geometry861

/-- At the page 42 point with all six exponents equal to one sixth, grouping
the factors into three groups cannot satisfy both displays 3.6 and 3.7. -/
theorem equal_six_factors_fail_theorem4_grouping {θ ε : ℝ} (hθ : θ < 7 / 12)
    (hε : 0 ≤ ε) {m n l : ℕ} (hl : 0 < l) (htotal : m + n + l = 6) :
    ¬ (|(m : ℝ) / 6 - (n : ℝ) / 6| < 2 * θ - 1 - ε ∧
      (l : ℝ) / 6 < Thm4.gam θ - ε) := by
  intro ⟨hgap, hlength⟩
  have hnear : |(m : ℝ) / 6 - (n : ℝ) / 6| < (1 / 6 : ℝ) := by linarith
  obtain ⟨hleft, hright⟩ := abs_lt.mp hnear
  have hm : m < n + 1 := by
    exact_mod_cast (show (m : ℝ) < (n : ℝ) + 1 by linarith)
  have hn : n < m + 1 := by
    exact_mod_cast (show (n : ℝ) < (m : ℝ) + 1 by linarith)
  have hmn : m = n := by omega
  have hl2 : (2 : ℝ) ≤ l := by
    exact_mod_cast (show 2 ≤ l by omega)
  linarith [Thm4.gam_le_two θ]

/-- If the order of the last two factors cuts the reference window, their exponent
gap lies in a strip of width at most twice the relative window width over log x. -/
theorem last_factor_clip_exponent_bound {x y : ℝ} (hx : 1 < x) (hy : 0 ≤ y)
    (hyx : y ≤ x / 2) (α : Fin 5 → ℝ)
    (horder : α 4 ≤ 1 - ∑ i, α i)
    (hclip : x - y ≤ x ^ (∑ i, α i) * x ^ α 4) :
    0 ≤ 1 - (∑ i, α i) - α 4 ∧
      1 - (∑ i, α i) - α 4 ≤ 2 * y / (x * Real.log x) := by
  have hx0 : 0 < x := by linarith
  have hlogx := Real.log_pos hx
  let u := y / x
  have hu0 : 0 ≤ u := div_nonneg hy hx0.le
  have huHalf : u ≤ 1 / 2 := (div_le_iff₀ hx0).2 (by linarith)
  have hu1 : 0 < 1 - u := by linarith
  have hsplit : x - y = x * (1 - u) := by
    dsimp [u]
    field_simp [hx0.ne']
  have hinv : 1 / (1 - u) ≤ 1 + 2 * u := by
    apply (div_le_iff₀ hu1).2
    nlinarith [mul_nonneg hu0 (show 0 ≤ 1 - 2 * u by linarith)]
  have hlogu := Real.one_sub_inv_le_log_of_pos hu1
  rw [inv_eq_one_div] at hlogu
  have hneglog : -Real.log (1 - u) ≤ 2 * u := by linarith
  have hlogClip := Real.log_le_log (show 0 < x - y by linarith) hclip
  rw [hsplit, Real.log_mul hx0.ne' hu1.ne', ← Real.rpow_add hx0,
    Real.log_rpow hx0] at hlogClip
  have hgap : (1 - (∑ i, α i) - α 4) * Real.log x ≤ 2 * u := by
    linarith
  refine ⟨sub_nonneg.mpr horder, (le_div_iff₀ (mul_pos hx0 hlogx)).2 ?_⟩
  calc
    (1 - (∑ i, α i) - α 4) * (x * Real.log x) =
        ((1 - (∑ i, α i) - α 4) * Real.log x) * x := by ring
    _ ≤ (2 * u) * x := mul_le_mul_of_nonneg_right hgap hx0.le
    _ = 2 * y := by
      dsimp [u]
      rw [mul_assoc, div_mul_cancel₀ _ hx0.ne']

end LeanLab.BHP1997.T131C5Geometry861
