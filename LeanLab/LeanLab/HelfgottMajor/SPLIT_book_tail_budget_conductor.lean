import LeanLab.HelfgottMajor.SPLIT_book_tail_rates_pos

/-!
Conductor dependence of the tail integral and endpoint budget.
AI wrote the Lean code. Binary Goldbach is open.
-/

namespace LeanLab.HelfgottMajor
open Real S16LargeSide S16LargeCount S16LargeNumeric

/-- LEAF. Class MEDIUM. Helfgott Part IV pages 431 and 438 to 439,
Lemmas 16.9 and 16.14. Divide the tangent integral and endpoint budget by
the main logarithm. This ratio decreases with the conductor. -/
theorem book_tail_budget_conductor {q₁ q₂ : ℕ} [NeZero q₁] [NeZero q₂] (hq : q₁ ≤ q₂)
    (δ T : ℝ) (hδ : δ ≠ 0) (hT : max (4 * π ^ 2 * |δ|) 100 ≤ T) :
    (bookEnv δ T * (log (q₂ * T / (2 * π)) / (2 * π * rateMain q₂ δ T) +
        1 / (4 * T * rateInv δ T)) + 2 * bookEnv δ T * ZeroCount1623.bookError q₂ T) /
        log (q₂ * T / (2 * π)) ≤
      (bookEnv δ T * (log (q₁ * T / (2 * π)) / (2 * π * rateMain q₁ δ T) +
        1 / (4 * T * rateInv δ T)) + 2 * bookEnv δ T * ZeroCount1623.bookError q₁ T) /
        log (q₁ * T / (2 * π)) := by
  have h100 := (le_max_right _ _).trans hT
  have hT0 : 0 < T := by linarith
  let L (q : ℕ) := log ((q : ℝ) * T / (2 * π))
  have hL (q : ℕ) [NeZero q] : 0 < L q := by
    apply log_pos
    rw [lt_div_iff₀ (by positivity)]
    have hq' : (1 : ℝ) ≤ q := by exact_mod_cast NeZero.one_le
    have hqT := mul_le_mul_of_nonneg_right hq' hT0.le
    nlinarith [pi_lt_four]
  have hLle : L q₁ ≤ L q₂ := by
    have hq₁ : (0 : ℝ) < q₁ := by exact_mod_cast NeZero.pos q₁
    apply log_le_log (by positivity)
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (by exact_mod_cast hq) hT0.le) (by positivity)
  let S := rateInv δ T
  let R (q : ℕ) := rateMain q δ T
  obtain ⟨hR₁, hS⟩ := book_tail_rates_pos q₁ δ T hδ hT
  obtain ⟨hR₂, _⟩ := book_tail_rates_pos q₂ δ T hδ hT
  have hRle : R q₁ ≤ R q₂ := by
    have h := one_div_le_one_div_of_le (mul_pos hT0 (hL q₁))
      (mul_le_mul_of_nonneg_left hLle hT0.le)
    exact sub_le_sub_left h S
  let C := 0.15 * log (2 * π) + 3.389
  have hC : 0 ≤ C := by
    dsimp [C]
    exact add_nonneg (mul_nonneg (by norm_num) (log_nonneg (by linarith [pi_gt_three])))
      (by norm_num)
  have hform (q : ℕ) [NeZero q] (hR : 0 < R q) :
      (bookEnv δ T * (L q / (2 * π * R q) + 1 / (4 * T * S)) +
        2 * bookEnv δ T * ZeroCount1623.bookError q T) / L q =
        bookEnv δ T * (1 / (2 * π * R q) + (1 / (4 * T * S)) / L q +
          2 * (0.15 + C / L q)) := by
    have hlog : log ((q : ℝ) * T) = L q + log (2 * π) := by
      have hq0 : (0 : ℝ) < q := by exact_mod_cast NeZero.pos q
      dsimp [L]
      rw [log_div (by positivity) (by positivity)]
      ring
    unfold ZeroCount1623.bookError
    rw [hlog]
    dsimp [C]
    field_simp [(hL q).ne', hR.ne', (show 0 < S from hS).ne', hT0.ne', pi_ne_zero]
    <;> ring
  change (bookEnv δ T * (L q₂ / (2 * π * R q₂) + 1 / (4 * T * S)) +
        2 * bookEnv δ T * ZeroCount1623.bookError q₂ T) / L q₂ ≤
      (bookEnv δ T * (L q₁ / (2 * π * R q₁) + 1 / (4 * T * S)) +
        2 * bookEnv δ T * ZeroCount1623.bookError q₁ T) / L q₁
  rw [hform q₂ hR₂, hform q₁ hR₁]
  have hfirst : 1 / (2 * π * R q₂) ≤ 1 / (2 * π * R q₁) :=
    one_div_le_one_div_of_le (mul_pos (by positivity) hR₁)
      (mul_le_mul_of_nonneg_left hRle (by positivity))
  have hsecond : (1 / (4 * T * S)) / L q₂ ≤ (1 / (4 * T * S)) / L q₁ :=
    div_le_div_of_nonneg_left (by have : 0 < S := hS; positivity) (hL q₁) hLle
  have hthird := div_le_div_of_nonneg_left hC (hL q₁) hLle
  exact mul_le_mul_of_nonneg_left
    (add_le_add (add_le_add hfirst hsecond)
      (mul_le_mul_of_nonneg_left (add_le_add_right hthird 0.15) (by norm_num)))
    (bookEnv_nonneg δ hT0)

end LeanLab.HelfgottMajor
