import LeanLab.ExceptionalSet.SPLIT_s5_S5_17d_trapezoid_series

/-!
P0082 page 370 display 40. The Fourier truncation of the parity trapezoid.
AI wrote the Lean code. Binary Goldbach is open.
-/

namespace LeanLab.ExceptionalSet.Feed1122ParityCore

open Finset
open LeanLab.ExceptionalSet.U1539 (eC)

/-- P0082 page 370 display 40. The parity trapezoid coefficients obey the finite
mass and truncation bounds in the sealed parity input. -/
theorem parity_trapezoid_fourier : type_of% @leaf_parity_trapezoid_fourier := by
  obtain ⟨C₁, hC₁, hseries⟩ := leaf_trapezoid_fourier_series_of_leaves
  obtain ⟨C₂, hC₂, hweights⟩ := leaf_trapezoid_weight_sums
  refine ⟨C₁ * C₂, mul_pos hC₁ hC₂, fun A hA hA4 H hH => ?_⟩
  obtain ⟨c, hc, htrapezoid⟩ := hseries A hA hA4
  obtain ⟨hmass, htail⟩ := hweights A hA hA4 H hH
  have hcoeff : ∀ S : Finset ℤ, ∑ h ∈ S, ‖c h‖ ≤ C₁ * ∑ h ∈ S, trapW A h := by
    intro S
    rw [mul_sum]
    exact sum_le_sum fun h _ => hc h
  refine ⟨c, ?_, fun x => ?_⟩
  · exact (hcoeff _).trans (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hmass hC₁.le)
  · obtain ⟨T, hT0, hT1, hTeq, hTs⟩ := htrapezoid x
    let I := Icc (-(H : ℤ)) H
    let P := ∑ h ∈ I, c h * eC ((h : ℝ) / 2 * x)
    have hTP : ‖(T : ℂ) - P‖ ≤ C₁ * C₂ / (A * H) := by
      apply norm_sub_partial_le_of_hasSum hTs I
      intro S hS
      simp_rw [norm_mul, eC_norm, mul_one]
      exact (hcoeff S).trans (by rw [mul_div_assoc]; exact mul_le_mul_of_nonneg_left (htail S hS) hC₁.le)
    change ‖(if Even ⌊x⌋ then (1 : ℂ) else 0) - P‖ ≤ _
    by_cases hoff : A ≤ Int.fract x ∧ Int.fract x ≤ 1 - A
    · rw [ite_eq_left hoff, ← hTeq hoff.1 hoff.2]
      exact hTP
    · have hsplit : (if Even ⌊x⌋ then (1 : ℂ) else 0) - P =
          ((if Even ⌊x⌋ then (1 : ℂ) else 0) - (T : ℂ)) + ((T : ℂ) - P) := by ring
      have hind : ‖(if Even ⌊x⌋ then (1 : ℂ) else 0)‖ ≤ 1 := by split_ifs <;> simp
      have hnormT : ‖(T : ℂ)‖ ≤ 1 := by simpa [Complex.norm_real, abs_of_nonneg hT0] using hT1
      rw [ite_eq_right hoff, hsplit]
      exact (norm_add_le _ _).trans
        (add_le_add ((norm_sub_le _ _).trans (by linarith)) hTP)

end LeanLab.ExceptionalSet.Feed1122ParityCore

#print axioms LeanLab.ExceptionalSet.Feed1122ParityCore.parity_trapezoid_fourier
