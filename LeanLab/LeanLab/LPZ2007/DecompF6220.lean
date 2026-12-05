import LeanLab.LPZ2007.Density637

/-!
Split of the integrated residue estimate in `LeanLab.LPZ2007.Density637`.

The assembly separates three steps. First it chooses the canonical smoothing
parameters. Next it compares the finite Gram kernel with the convergent full
kernel. Finally it applies the contour and residue estimate to the full kernel.
AI wrote this Lean code. Goldbach is open.
-/

namespace LeanLab.LPZ2007.DecompF6220

open Finset Real Complex
open LeanLab.LPZ2007.Density637

attribute [local instance] Classical.propDecidable

/-- LEAF: choose the left and right endpoints of the logarithmic smoothing
interval, with the strict ordering required by the positive window. -/
theorem leaf_smoothing_choice_F6220 (D : ℝ) (hD : Real.exp 1 ≤ D) :
    ∃ ξ η : ℝ,
      (99 / 100 : ℝ) * Real.log (D ^ (57 / 100 : ℝ)) ≤ ξ ∧
      ξ ≤ Real.log (D ^ (57 / 100 : ℝ)) ∧
      Real.log (D ^ (28 / 25 : ℝ) * Real.log D ^ 2) ≤ η ∧
      η ≤ (101 / 100 : ℝ) * Real.log (D ^ (28 / 25 : ℝ) * Real.log D ^ 2) ∧
      ξ < η := by
  exact Density637.smoothing_parameters hD

/-- LEAF: pass from the finite Gram kernel to the convergent full kernel by
adding the nonnegative weighted tail of the finite support. -/
theorem leaf_finite_kernel_le_full_F6220
    (X H D ξ η : ℝ) (s : Finset (Σ r : ℕ, DirichletCharacter ℂ r × ℂ))
    (ν : (Σ r : ℕ, DirichletCharacter ℂ r × ℂ) → ℂ)
    (hξη : ξ < η)
    (hsum : ∀ z ∈ s, ∀ w ∈ s,
      Summable (fun n => (window ξ η n : ℂ) * vector X H D z n *
        star (vector X H D w n))) :
    (∑ z ∈ s, ∑ w ∈ s, ν z * star (ν w) *
      (∑ n ∈ support D, (window ξ η n : ℂ) * vector X H D z n *
        star (vector X H D w n))).re ≤
      (∑ z ∈ s, ∑ w ∈ s, ν z * star (ν w) *
        (∑' n, (window ξ η n : ℂ) * vector X H D z n *
          star (vector X H D w n))).re := by
  sorry

/-- LEAF: the contour shift and residue summation bound the coefficient energy
times the full Gram kernel by the exponential main term and the prescribed
quadratic error. The full kernel is used so that the finite comparison is a
separate positivity step. -/
theorem leaf_contour_residue_F6220 :
    ∀ c : ℝ, 0 < c → ∃ B : ℝ, 0 < B ∧
      ∀ H T : ℝ, 1 ≤ H → 1 ≤ T → ∃ X0 : ℝ,
      ∀ X P : ℝ, X0 ≤ X → 2 ≤ P → T ≤ P → P ≤ Real.sqrt X →
      ∀ ξ η : ℝ,
        (99 / 100 : ℝ) * Real.log ((P ^ 2 * T) ^ (57 / 100 : ℝ)) ≤ ξ ∧
        ξ ≤ Real.log ((P ^ 2 * T) ^ (57 / 100 : ℝ)) ∧
        Real.log ((P ^ 2 * T) ^ (28 / 25 : ℝ) * Real.log (P ^ 2 * T) ^ 2) ≤ η ∧
        η ≤ (101 / 100 : ℝ) * Real.log
          ((P ^ 2 * T) ^ (28 / 25 : ℝ) * Real.log (P ^ 2 * T) ^ 2) ∧
        ξ < η →
      ∀ s : Finset (Σ r : ℕ, DirichletCharacter ℂ r × ℂ),
        (∀ z ∈ s, z ∈ EZero X H T P) →
        (∀ z ∈ s, ∀ w ∈ s, z ≠ w →
          (⟨z.1, z.2.1⟩ : Σ r : ℕ, DirichletCharacter ℂ r) = ⟨w.1, w.2.1⟩ →
            1 / Real.log (P ^ 2 * T) ≤ |z.2.2.im - w.2.2.im|) →
      ∀ ν : (Σ r : ℕ, DirichletCharacter ℂ r × ℂ) → ℂ,
        (∀ z, ‖ν z‖ = 1) →
        (∀ z ∈ s, ∀ w ∈ s,
          Summable (fun n => (window ξ η n : ℂ) * vector X H (P ^ 2 * T) z n *
            star (vector X H (P ^ 2 * T) w n))) ∧
          (∑ n ∈ support (P ^ 2 * T),
              ‖coefficient X H (P ^ 2 * T) n‖ ^ 2 / window ξ η n) *
            (∑ z ∈ s, ∑ w ∈ s, ν z * star (ν w) *
              (∑' n, (window ξ η n : ℂ) * vector X H (P ^ 2 * T) z n *
                star (vector X H (P ^ 2 * T) w n))).re ≤
              B * Real.exp ((15 / 4 : ℝ) * H) * s.card +
                (c ^ 2 / 2) * (s.card : ℝ) ^ 2 := by
  sorry

/-- The integrated residue estimate, assembled from smoothing, finite to full
kernel comparison, and the contour and residue estimate. -/
theorem integrated_residue_F6220 :
    ∀ c : ℝ, 0 < c → ∃ B : ℝ, 0 < B ∧
      ∀ H T : ℝ, 1 ≤ H → 1 ≤ T → ∃ X0 : ℝ,
      ∀ X P : ℝ, X0 ≤ X → 2 ≤ P → T ≤ P → P ≤ Real.sqrt X →
        ∀ s : Finset (Σ r : ℕ, DirichletCharacter ℂ r × ℂ),
          (∀ z ∈ s, z ∈ EZero X H T P) →
          (∀ z ∈ s, ∀ w ∈ s, z ≠ w →
            (⟨z.1, z.2.1⟩ : Σ r : ℕ, DirichletCharacter ℂ r) = ⟨w.1, w.2.1⟩ →
              1 / Real.log (P ^ 2 * T) ≤ |z.2.2.im - w.2.2.im|) →
        ∀ ν : (Σ r : ℕ, DirichletCharacter ℂ r × ℂ) → ℂ,
          (∀ z, ‖ν z‖ = 1) → ∃ ξ η : ℝ,
          (99 / 100 : ℝ) * Real.log ((P ^ 2 * T) ^ (57 / 100 : ℝ)) ≤ ξ ∧
          ξ ≤ Real.log ((P ^ 2 * T) ^ (57 / 100 : ℝ)) ∧
          Real.log ((P ^ 2 * T) ^ (28 / 25 : ℝ) * Real.log (P ^ 2 * T) ^ 2) ≤ η ∧
          η ≤ (101 / 100 : ℝ) * Real.log
            ((P ^ 2 * T) ^ (28 / 25 : ℝ) * Real.log (P ^ 2 * T) ^ 2) ∧
          ξ < η ∧
            (∑ n ∈ support (P ^ 2 * T),
                ‖coefficient X H (P ^ 2 * T) n‖ ^ 2 / window ξ η n) *
              (∑ z ∈ s, ∑ w ∈ s, ν z * star (ν w) *
                (∑ n ∈ support (P ^ 2 * T), (window ξ η n : ℂ) *
                  vector X H (P ^ 2 * T) z n * star (vector X H (P ^ 2 * T) w n))).re ≤
              B * Real.exp ((15 / 4 : ℝ) * H) * s.card +
                (c ^ 2 / 2) * (s.card : ℝ) ^ 2 := by
  intro c hc
  obtain ⟨B, hB, hres⟩ := leaf_contour_residue_F6220 c hc
  refine ⟨B, hB, ?_⟩
  intro H T hH hT
  obtain ⟨X0, hX0, hrest⟩ := hres H T hH hT
  refine ⟨X0, ?_⟩
  intro X P hX hP hTP hPX s hs hsep ν hν
  have hD : Real.exp 1 ≤ P ^ 2 * T := by
    have hfour : (4 : ℝ) ≤ P ^ 2 * T := by nlinarith
    have hone : Real.exp 1 < 4 := Real.exp_one_lt_d9.trans_le (by norm_num)
    linarith
  obtain ⟨ξ, η, hξη⟩ := leaf_smoothing_choice_F6220 (P ^ 2 * T) hD
  obtain ⟨hsum, hfull⟩ :=
    hrest X P hX hP hTP hPX ξ η hξη s hs hsep ν hν
  have hfinite := leaf_finite_kernel_le_full_F6220 X H (P ^ 2 * T) ξ η s ν
    hξη.2.2.2.2 hsum
  have henergy : 0 ≤
      ∑ n ∈ support (P ^ 2 * T),
        ‖coefficient X H (P ^ 2 * T) n‖ ^ 2 / window ξ η n := by
    apply Finset.sum_nonneg
    intro n hn
    apply div_nonneg
    · positivity
    · exact (Density637.window_pos hξη.2.2.2.2 (Density637.support_pos hn)).le
  refine ⟨ξ, η, hξη.1, hξη.2.1, hξη.2.2.1, hξη.2.2.2.1, hξη.2.2.2.2, ?_⟩
  exact (mul_le_mul_of_nonneg_left hfinite henergy).trans hfull

end LeanLab.LPZ2007.DecompF6220

#print axioms LeanLab.LPZ2007.DecompF6220.leaf_smoothing_choice_F6220
#print axioms LeanLab.LPZ2007.DecompF6220.leaf_finite_kernel_le_full_F6220
#print axioms LeanLab.LPZ2007.DecompF6220.leaf_contour_residue_F6220
#print axioms LeanLab.LPZ2007.DecompF6220.integrated_residue_F6220
