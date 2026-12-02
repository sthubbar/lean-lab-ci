/-
P0088 page 12, Case 3 of Lemma 3.4.
AI wrote the Lean code. Goldbach is open.
-/
import Mathlib

namespace LeanLab.KumchevLiu2007.BlockSplit628

/-- LEAF. Class EASY. P0088 page 12, the final use of Lemma 3.2 in Case 3.
A dyadic block of the first coefficient can be put into a dyadic interval
whose left endpoint lies in the allowed range from P to V. -/
theorem upper_half_dyadic_coefficients (P V D : ℝ) (hPV : P ≤ V) (a b : ℕ → ℂ)
    (ha : ∀ e : ℕ, ¬(P ≤ (e : ℝ) ∧ (e : ℝ) < V) → a e = 0) :
    ∃ M : ℝ, P ≤ M ∧ M ≤ V ∧ ∃ a' : ℕ → ℂ, (∀ e, ‖a' e‖ ≤ ‖a e‖) ∧
      ∀ n : ℕ,
        ∑ e ∈ n.divisors.filter (fun e : ℕ => D ≤ (e : ℝ) ∧ (e : ℝ) < 2 * D),
          a e * b (n / e) =
        ∑ e ∈ n.divisors.filter (fun e : ℕ => M ≤ (e : ℝ) ∧ (e : ℝ) < 2 * M),
          a' e * b (n / e) := by
  classical
  let M := min V (max P D)
  let a' (e : ℕ) := if D ≤ (e : ℝ) ∧ (e : ℝ) < 2 * D then a e else 0
  refine ⟨M, le_min hPV (le_max_left _ _), min_le_left _ _, a', ?_, ?_⟩
  · intro e
    dsimp only [a']
    split <;> simp
  · intro n
    simp only [Finset.sum_filter]
    refine Finset.sum_congr rfl fun e _ => ?_
    by_cases hD : D ≤ (e : ℝ) ∧ (e : ℝ) < 2 * D
    · by_cases he : P ≤ (e : ℝ) ∧ (e : ℝ) < V
      · have hM : M = max P D := min_eq_right (max_le he.1 hD.1 |>.trans he.2.le)
        have hL : M ≤ (e : ℝ) := by rw [hM]; exact max_le he.1 hD.1
        have hR : (e : ℝ) < 2 * M := by
          rw [hM]
          linarith [hD.2, le_max_right P D]
        simp [a', hD, hL, hR]
      · simp [a', hD, ha e he]
    · simp [a', hD]

end LeanLab.KumchevLiu2007.BlockSplit628
