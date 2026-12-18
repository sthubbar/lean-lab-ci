import LeanLab.LanguascoPintzZaccagnini2007.JutilaDetectorCore855

/-!
Jutila 1977 page 52, displays 3.4 and 3.5.
The logarithmic cutoff intervals have positive width with explicit scale bounds.
AI wrote the Lean code. Goldbach is open.
-/

namespace LeanLab.LPZ2007

/-- At large D the printed lower and upper cutoff intervals are ordered.
Both widths are at least epsilon over two times log D, and their total
span is at most four times log D. -/
theorem jutila_log_cutoff_bounds869 {ε D : ℝ} (hε : 0 < ε) (hε₁ : ε ≤ 1 / 100)
    (hD : Real.exp 3 ≤ D) :
    let a := (1 - ε) * Real.log (jutZ1_1129 ε D)
    let b := Real.log (jutZ1_1129 ε D)
    let u := Real.log (jutx1129 ε D)
    let v := (1 + ε) * u
    0 ≤ a ∧ b < u ∧ (ε / 2) * Real.log D ≤ b - a ∧
      (ε / 2) * Real.log D ≤ v - u ∧ v - a ≤ 4 * Real.log D := by
  intro a b u v
  let L := Real.log D
  have hD₀ := (Real.exp_pos 3).trans_le hD
  have hL : 3 ≤ L := by
    simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos 3) hD
  have hL₀ : 0 < L := by linarith
  have hlogL : 0 ≤ Real.log L := Real.log_nonneg (by linarith)
  have hb : b = (1 / 2 + 7 * ε) * L := by
    dsimp [b, jutZ1_1129, L]
    rw [Real.log_rpow hD₀]
  have hu : u = (1 + 12 * ε) * L + 2 * Real.log L := by
    dsimp [u, jutx1129, jutX1129]
    change Real.log (D ^ (1 + 12 * ε) * L ^ 2) = _
    rw [Real.log_mul (Real.rpow_pos_of_pos hD₀ _).ne' (pow_ne_zero _ hL₀.ne'),
      Real.log_rpow hD₀, Real.log_pow]
    simp only [L]
    ring
  have hb₀ : 0 ≤ b := by rw [hb]; positivity
  have ha₀ : 0 ≤ a :=
    mul_nonneg (by linarith) hb₀
  have hbu : b < u := by
    rw [hb, hu]
    have hpos := mul_pos (show 0 < 1 / 2 + 5 * ε by positivity) hL₀
    linarith
  have hbl : L / 2 ≤ b := by
    rw [hb]
    nlinarith only [mul_nonneg hε.le hL₀.le]
  have hul : L ≤ u := by
    rw [hu]
    nlinarith only [hlogL, mul_nonneg hε.le hL₀.le]
  have hlu : u ≤ (3 + 12 * ε) * L := by
    rw [hu]
    linarith [Real.log_le_sub_one_of_pos hL₀]
  have hav : v ≤ 4 * L := by
    change (1 + ε) * u ≤ _
    have hε₂ : ε ^ 2 ≤ (1 / 100 : ℝ) * ε := by
      nlinarith only [mul_le_mul_of_nonneg_right hε₁ hε.le]
    have hcoeff : (1 + ε) * (3 + 12 * ε) ≤ 4 := by nlinarith only [hε₁, hε₂]
    exact (mul_le_mul_of_nonneg_left hlu (by positivity)).trans
      (by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hcoeff hL₀.le)
  refine ⟨ha₀, hbu, ?_, ?_, by linarith⟩
  · change (ε / 2) * L ≤ b - (1 - ε) * b
    nlinarith only [mul_le_mul_of_nonneg_left hbl hε.le]
  · change (ε / 2) * L ≤ (1 + ε) * u - u
    nlinarith only [mul_le_mul_of_nonneg_left hul hε.le, mul_nonneg hε.le hL₀.le]

end LeanLab.LPZ2007

#print axioms LeanLab.LPZ2007.jutila_log_cutoff_bounds869
