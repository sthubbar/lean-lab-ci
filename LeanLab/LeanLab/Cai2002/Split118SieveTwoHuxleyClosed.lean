/-
P0044, Cai 2002, pages 603 to 604, display 4.13: the exact statement of `leaf118Two_huxley` of
Split118SieveTwo.lean, X at most the integral of display 4.13 plus δ, times N^θ / log N. The proof is
the assembly of `leaf118Two_huxley_split` of Split118SieveTwoHuxley.lean, with the LEAF
`leaf118TwoH_prime_sum` replaced by the PROVED `leaf118TwoH_prime_sum_split118PS` of
Split118SieveTwoHuxleyPS.lean. So the exact statement of `leaf118Two_huxley` now holds CONDITIONAL
ON only the two prime number theorem LEAFs `leaf118TwoH_pnt_inner` and `leaf118TwoH_pnt_outer`.
AI wrote the Lean code, Claude, burst-20261210, session S4. Binary Goldbach is open.
-/
import Mathlib
import LeanLab.Cai2002.Split118SieveTwoHuxley
import LeanLab.Cai2002.Split118SieveTwoHuxleyPS

open Finset Real

noncomputable section
namespace LeanLab.Cai2002

/-- Page 603 to 604, display 4.13, the exact statement of `leaf118Two_huxley`, CONDITIONAL ON
`leaf118TwoH_pnt_inner` and `leaf118TwoH_pnt_outer` only. -/
theorem leaf118Two_huxley_closed118S4 (δ : ℝ) (hδ : 0 < δ) :
    ∃ N0 : ℕ, ∀ N : ℕ, N0 ≤ N →
      caiX118Two N 0.95 ≤
        ((∫ s in (2.29 : ℝ)..10, Real.log (2.29 - 3.29 / (s + 1)) / s) + δ) *
          ((N : ℝ) ^ (0.95 : ℝ) / Real.log N) := by
  obtain ⟨N1, h1⟩ := leaf118TwoH_endpoint
  obtain ⟨N2, h2⟩ := leaf118TwoH_prime_sum_split118PS δ hδ
  refine ⟨max N1 N2, fun N hN => ?_⟩
  refine le_trans ?_ (h2 N (le_of_max_le_right hN))
  unfold caiX118Two
  apply Finset.sum_le_sum
  intro e he
  obtain ⟨hep, h2e⟩ := h1 N (le_of_max_le_left hN) e he
  have heR : (0 : ℝ) < e := by exact_mod_cast hep
  have hNθ : 0 ≤ (N : ℝ) ^ (0.95 : ℝ) := Real.rpow_nonneg (Nat.cast_nonneg N) _
  have hab : ((N : ℝ) - (N : ℝ) ^ (0.95 : ℝ)) / e ≤ (N : ℝ) / e :=
    div_le_div_of_nonneg_right (by linarith) heR.le
  refine le_trans (li118_inc_le_H _ _ h2e hab) (le_of_eq ?_)
  have hl : 0 < Real.log (((N : ℝ) - (N : ℝ) ^ (0.95 : ℝ)) / e) := Real.log_pos (by linarith)
  field_simp
  ring

end LeanLab.Cai2002
