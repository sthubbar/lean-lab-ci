/-
Negation of leaf_polynomial512_L1_bound_F6082 from DecompF6082.lean, lines 84 to 88.
The interval from -L to L has length 2 L while the right side charges L times the
coefficient mass.  With I = {0}, b = 1 and L = 1 the integral is 2 and the bound says 1.
The definition polynomial512 is copied verbatim from Decomp512a.lean lines 94 to 96.
The proof follows the existing negation at DecompF6082.lean lines 61 to 78.
AI wrote the Lean code.  Goldbach is open.
-/
import Mathlib

namespace LeanLab.BHP1997.PBHP.Local
open Classical Complex MeasureTheory Set

/-- P0069 page 5: S with its finite support displayed. -/
noncomputable def polynomial512 (S : Finset ℕ) (a : ℕ → ℂ) (t : ℝ) : ℂ :=
  ∑ k ∈ S, a k * @fourier 1 (k : ℤ) (t : AddCircle (1 : ℝ))

theorem pbhp_U07_L1_bound_false :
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

end LeanLab.BHP1997.PBHP.Local
