import Mathlib

/-!
OPUS-LPZS, 2026-12-27. Negation of `leaf_diagonal_bound_1129 of DecompF10213.lean`, VERBATIM COPY route: this file imports only
Mathlib, because the import closure of the target module is not built on this machine. Every
definition the statement uses is copied word for word from its source; the statement uses only Mathlib, and the statement
inside the negation is the target statement word for word. The argument follows the existing
negation already in the folder, rebuilt here. AI wrote the Lean code. Goldbach is open.
-/

namespace LeanLab.LPZ2007.OpusLPZS.Diag

open Finset Real

noncomputable section

theorem leaf_diagonal_bound_false_task855 :
    ¬ (∃ C₃ : ℝ, 0 ≤ C₃ ∧ ∀ (N : ℕ) (a : ℕ → ℂ) (P : Finset ℂ) (σ₀ δ T : ℝ),
      1 ≤ N → 0 ≤ σ₀ → σ₀ ≤ 1 → 0 < δ → 2 ≤ T →
      (∀ s ∈ P, σ₀ ≤ s.re ∧ |s.im| ≤ T) →
      (∀ s ∈ P, ∀ s' ∈ P, s ≠ s' → δ ≤ |s.im - s'.im|) →
        (∑ s ∈ P, ‖∑ n ∈ Finset.Icc N (2 * N), a n * (n : ℂ) ^ (-s)‖ ^ (2 : ℕ)) ≤
          C₃ * (N : ℝ) *
            ∑ n ∈ Finset.Icc N (2 * N), ‖a n‖ ^ (2 : ℕ) * (n : ℝ) ^ (-2 * σ₀)) := by
  rintro ⟨C, _, h⟩
  obtain ⟨K, hK⟩ := exists_nat_gt C
  let J : ℕ ↪ ℂ :=
    ⟨fun n => (n : ℂ) * Complex.I, by
      intro a b hab
      have e : (a : ℝ) = b := by simpa using congrArg Complex.im hab
      exact_mod_cast e⟩
  have hJre (n : ℕ) : (J n).re = 0 := by change ((n : ℂ) * Complex.I).re = 0; simp
  have hJim (n : ℕ) : (J n).im = n := by change ((n : ℂ) * Complex.I).im = _; simp
  let P := (range K).map J
  let a (n : ℕ) : ℂ := if n = 1 then 1 else 0
  have hP (s : ℂ) (hs : s ∈ P) : 0 ≤ s.re ∧ |s.im| ≤ (K : ℝ) + 2 := by
    obtain ⟨n, hn, rfl⟩ := mem_map.mp hs
    rw [hJre, hJim, abs_of_nonneg (Nat.cast_nonneg _)]
    have hnK : (n : ℝ) ≤ K := by exact_mod_cast (mem_range.mp hn).le
    exact ⟨le_rfl, by linarith⟩
  have hsep (s : ℂ) (hs : s ∈ P) (t : ℂ) (ht : t ∈ P) (hne : s ≠ t) :
      (1 : ℝ) ≤ |s.im - t.im| := by
    obtain ⟨j, _, rfl⟩ := mem_map.mp hs
    obtain ⟨k, _, rfl⟩ := mem_map.mp ht
    have hjk : j ≠ k := fun e => hne (congrArg J e)
    rw [hJim, hJim]
    rcases lt_or_gt_of_ne hjk with hl | hg
    · have he : (j : ℝ) + 1 ≤ k := by exact_mod_cast Nat.succ_le_of_lt hl
      rw [abs_of_nonpos (by linarith)]
      linarith
    · have he : (k : ℝ) + 1 ≤ j := by exact_mod_cast Nat.succ_le_of_lt hg
      rw [abs_of_nonneg (by linarith)]
      linarith
  have hbound := h 1 a P 0 1 ((K : ℝ) + 2)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by linarith [Nat.cast_nonneg (α := ℝ) K]) hP hsep
  have hsum (s : ℂ) : ∑ n ∈ Icc 1 (2 * 1), a n * (n : ℂ) ^ (-s) = 1 := by
    rw [sum_eq_single 1]
    · simp [a]
    · intro n _ hn
      simp [a, hn]
    · norm_num
  have henergy : ∑ n ∈ Icc 1 (2 * 1), ‖a n‖ ^ (2 : ℕ) * (n : ℝ) ^ (-2 * 0 : ℝ) = 1 := by
    rw [sum_eq_single 1]
    · simp [a]
    · intro n _ hn
      simp [a, hn]
    · norm_num
  have hPK : P.card = K := by simp [P]
  simp only [hsum, norm_one, one_pow, sum_const, nsmul_eq_mul, mul_one, hPK,
    Nat.cast_one, henergy] at hbound
  exact (not_le.mpr hK) hbound

end

end LeanLab.LPZ2007.OpusLPZS.Diag

#print axioms LeanLab.LPZ2007.OpusLPZS.Diag.leaf_diagonal_bound_false_task855
