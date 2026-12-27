import Mathlib

/-!
OPUS-LPZS, 2026-12-27. Negation of `leaf_off_diagonal_spacing_1129 of DecompF10213.lean`, VERBATIM COPY route: this file imports only
Mathlib, because the import closure of the target module is not built on this machine. Every
definition the statement uses is copied word for word from its source; the statement uses only Mathlib, and the statement
inside the negation is the target statement word for word. The argument follows the existing
negation already in the folder, rebuilt here. AI wrote the Lean code. Goldbach is open.
-/

namespace LeanLab.LPZ2007.OpusLPZS.OffDiag

open Finset Real

noncomputable section

theorem leaf_off_diagonal_spacing_false_task855 :
    ¬ (∃ C₂ : ℝ, 0 ≤ C₂ ∧ ∀ (N : ℕ) (a : ℕ → ℂ) (P : Finset ℂ) (σ₀ δ T : ℝ),
      1 ≤ N → 0 ≤ σ₀ → σ₀ ≤ 1 → 0 < δ → 2 ≤ T →
      (∀ s ∈ P, σ₀ ≤ s.re ∧ |s.im| ≤ T) →
      (∀ s ∈ P, ∀ s' ∈ P, s ≠ s' → δ ≤ |s.im - s'.im|) →
        (∑ s ∈ P, ‖∑ n ∈ Finset.Icc N (2 * N), a n * (n : ℂ) ^ (-s)‖ ^ (2 : ℕ)) ≤
          C₂ * (1 + δ⁻¹) * (P.card : ℝ) *
            ∑ n ∈ Finset.Icc N (2 * N), ‖a n‖ ^ (2 : ℕ) * (n : ℝ) ^ (-2 * σ₀)) := by
  rintro ⟨C, hC, h⟩
  obtain ⟨N, hN⟩ := exists_nat_gt (2 * C + 1)
  have hN₁ : 1 ≤ N := by
    by_contra! hn
    have : N = 0 := by omega
    simp [this] at hN
    linarith
  have hpoint := h N (fun _ => 1) ({0} : Finset ℂ) 0 1 2 hN₁
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (fun s hs => by rw [mem_singleton] at hs; subst s; norm_num)
    (fun s hs t ht hst => by
      rw [mem_singleton] at hs ht
      exact False.elim (hst (hs.trans ht.symm)))
  have hcard : (Icc N (2 * N)).card = N + 1 := by rw [Nat.card_Icc]; omega
  have hnrm : ‖(N : ℂ) + 1‖ = (N : ℝ) + 1 := by
    rw [← Nat.cast_one, ← Nat.cast_add, Complex.norm_natCast]
    norm_num
  norm_num [hcard, hnrm] at hpoint
  nlinarith [mul_pos (show 0 < (N : ℝ) + 1 by positivity) (show 0 < (N : ℝ) + 1 - 2 * C by linarith)]

end

end LeanLab.LPZ2007.OpusLPZS.OffDiag

#print axioms LeanLab.LPZ2007.OpusLPZS.OffDiag.leaf_off_diagonal_spacing_false_task855
