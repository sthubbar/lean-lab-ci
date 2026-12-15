/-
Pintz 2018 pages 27 and 28, displays 8.25 to 8.28.
AI wrote the Lean code. Binary Goldbach is open.
-/
import LeanLab.LPZ2007.SPLIT_Eq25_major_to_R3_836

namespace LeanLab.LPZ2007

/-- The power saving in the squared residual gives half that saving in
the binary integral. A common weight for the energies is retained. -/
theorem eq25_far_model_power_error839 (X P : ℝ) (n : ℕ)
    (f g : ℕ × ℕ → ℝ → ℂ) (hf : ∀ t, Continuous (f t)) (hg : ∀ t, Continuous (g t))
    (A B W σ : ℝ) (hX : 0 < X)
    (hFarEnergy : (∑ t ∈ eq25ArcIndices P, ∫ α in eq25ArcCell X P t, ‖f t α - g t α‖ ^ 2) ≤
      A * W * X ^ (1 - 2 * σ))
    (hSumEnergy : (∑ t ∈ eq25ArcIndices P, ∫ α in eq25ArcCell X P t, ‖f t α + g t α‖ ^ 2) ≤
      B * W * X) :
    ‖(∑ t ∈ eq25ArcIndices P, ∫ α in eq25ArcCell X P t, f t α ^ 2 * e (-(n * α))) -
      ∑ t ∈ eq25ArcIndices P, ∫ α in eq25ArcCell X P t, g t α ^ 2 * e (-(n * α))‖ ≤
        (A + B) * W / 2 * X ^ (1 - σ) := by
  let t := X ^ σ
  have ht : 0 < t := Real.rpow_pos_of_pos hX _
  have hfar : t * X ^ (1 - 2 * σ) = X ^ (1 - σ) := by
    unfold t
    rw [← Real.rpow_add hX]
    congr 1
    ring
  have hsum : t⁻¹ * X = X ^ (1 - σ) := by
    unfold t
    rw [← Real.rpow_neg hX.le, ← Real.rpow_add_one hX.ne']
    congr 1
    ring
  refine (eq25_cell_model_energy836 X P n f g hf hg ht).trans ?_
  calc
    _ ≤ (t * (A * W * X ^ (1 - 2 * σ)) + t⁻¹ * (B * W * X)) / 2 :=
      div_le_div_of_nonneg_right
        (add_le_add (mul_le_mul_of_nonneg_left hFarEnergy ht.le)
          (mul_le_mul_of_nonneg_left hSumEnergy (inv_nonneg.mpr ht.le))) (by norm_num)
    _ = (A * W * (t * X ^ (1 - 2 * σ)) + B * W * (t⁻¹ * X)) / 2 := by ring
    _ = _ := by rw [hfar, hsum]; ring

end LeanLab.LPZ2007
