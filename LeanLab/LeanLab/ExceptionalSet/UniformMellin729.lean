import LeanLab.ExceptionalSet.Decomp522a
import LeanLab.HardyLittlewood1923.InfiniteWeightedContour

/-!
A uniform nonprincipal weighted character estimate for P0029 displays 3.5 to 3.7.
Reuse the existing complex Mellin identity and contour shift from HardyLittlewood1923.
The constant is independent of the conductor and character.
CONDITIONAL ON ZeroFreeBeyond. AI wrote the Lean code. Binary Goldbach is open.
-/

namespace LeanLab.ExceptionalSet.BG2026.Supply729

open Complex Real MeasureTheory
open LeanLab.ExceptionalSet.BG2026.Decomp522a

/-- The shifted kernel estimate controls the actual exponentially weighted character sum,
with one constant for all primitive nonprincipal characters.
Source: P0029 page 11 display 3.5 and page 12 display 3.7, off center auxiliary estimate.
CONDITIONAL ON the displayed zero free half plane. -/
theorem uniform_nonprincipal_weighted_sum729 (Θ : ℝ) (hΘ : 1 / 2 ≤ Θ)
    (hZF : ZeroFreeBeyond Θ) (δ : ℝ) (hδ : 0 < δ) (hδ1 : Θ + δ ≤ 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q),
      χ.IsPrimitive → χ ≠ 1 → ∀ σ η : ℝ, Θ + δ ≤ σ → σ < 1 →
      0 < η → σ + η ≤ 3 / 2 → ∀ z : ℂ, 0 < z.re →
      ‖LeanLab.HardyLittlewood1923.Task52.weightedSum χ z‖ ≤
        C * (Real.log (2 * (q : ℝ) * LeanLab.PNTPort.DirichletZF.Z) *
          (∫ t : ℝ, ‖Complex.Gamma ((σ : ℂ) + I * t) *
            z ^ (-((σ : ℂ) + I * t))‖) +
          (1 / η) * (∫ t : ℝ, (|t| + 3) ^ η *
            ‖Complex.Gamma ((σ : ℂ) + I * t) * z ^ (-((σ : ℂ) + I * t))‖)) := by
  obtain ⟨C, hC, hbound⟩ := shifted_character_kernel_integrable Θ hΘ hZF δ hδ hδ1
  have hZ : LeanLab.HardyLittlewood1923.U1473.NoZerosRightPrim Θ := by
    intro q inst χ hχ s hs hs1
    exact hZF q χ s hs hs1
  refine ⟨C / (2 * Real.pi), by positivity, ?_⟩
  intro q inst χ hprim hχ σ η hσ hσ1 hη hση z hz
  have hq : q ≠ 1 := by
    intro he
    subst q
    apply hχ
    ext n
    have hn : n = 1 := Subsingleton.elim _ _
    rw [hn]
    simp
  have hshift := LeanLab.HardyLittlewood1923.Task52.weightedSum_shift_nonprincipal
    hZ hprim hq (by linarith : Θ < σ) (by linarith : 1 / 2 ≤ σ)
      (by linarith : σ ≤ 3 / 2) (ne_of_lt hσ1) hz
  have hk := (hbound q χ hχ σ η hσ hη hση z hz).2
  have hnorm : ‖∫ t : ℝ,
      LeanLab.HardyLittlewood1923.Task52.weightedKernel χ z ((σ : ℂ) + t * I)‖ =
      ‖∫ t : ℝ,
        (deriv (DirichletCharacter.LFunction χ) ((σ : ℂ) + I * t) /
          DirichletCharacter.LFunction χ ((σ : ℂ) + I * t)) *
            (Complex.Gamma ((σ : ℂ) + I * t) * z ^ (-((σ : ℂ) + I * t)))‖ := by
    simp_rw [LeanLab.HardyLittlewood1923.Task52.weightedKernel, neg_mul,
      mul_assoc, mul_comm I, integral_neg, norm_neg]
  rw [hshift, norm_mul, hnorm]
  have hc : ‖(1 : ℂ) / (2 * (Real.pi : ℂ))‖ = 1 / (2 * Real.pi) := by
    simp [norm_div, norm_mul, Complex.norm_real, abs_of_pos Real.pi_pos]
  rw [hc]
  calc
    _ ≤ (1 / (2 * Real.pi)) *
        (C * (Real.log (2 * (q : ℝ) * LeanLab.PNTPort.DirichletZF.Z) *
          (∫ t : ℝ, ‖Complex.Gamma ((σ : ℂ) + I * t) * z ^ (-((σ : ℂ) + I * t))‖) +
          (1 / η) * (∫ t : ℝ, (|t| + 3) ^ η *
            ‖Complex.Gamma ((σ : ℂ) + I * t) * z ^ (-((σ : ℂ) + I * t))‖))) :=
      mul_le_mul_of_nonneg_left hk (by positivity)
    _ = _ := by ring

#print axioms uniform_nonprincipal_weighted_sum729

end LeanLab.ExceptionalSet.BG2026.Supply729
