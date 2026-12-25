/- Job B1 unit 12: proof of leaf_polynomial512_L1_bound_F6082. AI wrote the Lean code. -/
import LeanLab.BHP1997.SPLIT_leaf_short_prefix_replacement561
import LeanLab.BHP1997.Task670SummationGrowth

/-!
The target statement is false: the interval `(-L)..L` has length `2 * L` while the right
side charges only `L` times the coefficient mass. With `I = {0}`, `b ≡ 1`, `L = 1` the left
side is `2` and the right side is `1`. This file proves the negation.
Goldbach is open.
-/

namespace LeanLab.BHP1997.Decomp561n
open Classical Complex Thm2 MeasureTheory Set Decomp561d Decomp561e Decomp561m

theorem leaf_polynomial512_L1_bound_F6082_b1_false :
    ¬ (∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε < ε₀ →
      ∀ (I : Finset ℕ) (b : ℕ → ℂ) (L : ℝ),
      0 ≤ L →
      (∫ t in (-L)..L, ‖polynomial512 I b t‖) ≤ L * ∑ m ∈ I, ‖b m‖) := by
  rintro ⟨ε₀, hε₀, h⟩
  have hε : 0 < ε₀ / 2 := by linarith
  have hlt : ε₀ / 2 < ε₀ := by linarith
  have hkey := h (ε₀ / 2) hε hlt ({0} : Finset ℕ) (fun _ => 1) 1 (by norm_num)
  have hnorm : ∀ t : ℝ, ‖polynomial512 ({0} : Finset ℕ) (fun _ => 1) t‖ = 1 := by
    intro t
    simp [polynomial512]
  have hint : (∫ t in (-1)..1, ‖polynomial512 ({0} : Finset ℕ) (fun _ => 1) t‖) = 2 := by
    simp only [hnorm]
    rw [intervalIntegral.integral_const]
    norm_num
  rw [hint] at hkey
  simp at hkey

end LeanLab.BHP1997.Decomp561n
