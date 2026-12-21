/-
P0069 pages 22 and 23. Finite fourth-power estimates for the Perron argument.
AI wrote the Lean code. Goldbach is open.
-/
import LeanLab.BHP1997.MeanValue132
import LeanLab.BHP1997.Lemma9

namespace LeanLab.BHP1997.Decomp132b
open Classical Complex MeanValue132

/-- LEAF. Page 23, taking fourth powers in 3.36 and summing.
The factor 64 is the existing Lemma9.pow4_sum. -/
theorem fourth_moment_sum {α : Type*} (S : Finset α) (F J : α → ℂ)
    (a b c : α → ℝ)
    (h : ∀ p ∈ S, ‖F p‖ ≤ ‖J p‖ + a p + b p + c p) :
    (∑ p ∈ S, ‖F p‖ ^ 4) ≤ 64 * ((∑ p ∈ S, ‖J p‖ ^ 4) +
      ∑ p ∈ S, ((a p) ^ 4 + (b p) ^ 4 + (c p) ^ 4)) := by
  calc
    (∑ p ∈ S, ‖F p‖ ^ 4) ≤ ∑ p ∈ S,
        64 * (‖J p‖ ^ 4 + (a p) ^ 4 + (b p) ^ 4 + (c p) ^ 4) := by
      apply Finset.sum_le_sum
      intro p hp
      exact le_trans (pow_le_pow_left₀ (norm_nonneg _) (h p hp) 4)
        (LeanLab.BHP1997.Lemma9.pow4_sum _ _ _ _)
    _ = 64 * ((∑ p ∈ S, ‖J p‖ ^ 4) +
        ∑ p ∈ S, ((a p) ^ 4 + (b p) ^ 4 + (c p) ^ 4)) := by
      simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
      ring

/-- LEAF. Page 22, the error fourth powers in the displayed bound.
Reuse Lemma9.fourth_powers for the three square-root quotients. -/
theorem error_sum {q : ℕ} (x N T C : ℝ) (hN : 0 ≤ N) (hT : 0 ≤ T)
    (S : Finset (ℝ × DirichletCharacter ℂ q)) :
    (∑ p ∈ S, ((C * Real.log x * (Real.sqrt q / Real.sqrt T)) ^ 4 +
      (C * Real.log x * (Real.sqrt N / T)) ^ 4 +
      (C * (if p.2 = 1 then Real.sqrt N / (1 + |p.1|) else 0)) ^ 4)) =
        C ^ 4 * remainder x N T S := by
  have hp (t : ℝ) := LeanLab.BHP1997.Lemma9.fourth_powers
    (q := (q : ℝ)) (T := T) (N := N) (t := t) (Nat.cast_nonneg _) hT hN
  have hfirst : (C * Real.log x * (Real.sqrt q / Real.sqrt T)) ^ 4 =
      C ^ 4 * Real.log x ^ 4 * ((q : ℝ) ^ 2 / T ^ 2) := by
    rw [mul_pow, mul_pow, (hp 0).1]
  have hsecond : (C * Real.log x * (Real.sqrt N / T)) ^ 4 =
      C ^ 4 * Real.log x ^ 4 * (N ^ 2 / T ^ 4) := by
    rw [mul_pow, mul_pow, (hp 0).2.1]
  have hthird (p : ℝ × DirichletCharacter ℂ q) :
      (C * (if p.2 = 1 then Real.sqrt N / (1 + |p.1|) else 0)) ^ 4 =
        C ^ 4 * N ^ 2 * (if p.2 = 1 then 1 / (1 + |p.1|) ^ 4 else 0) := by
    by_cases hc : p.2 = 1
    · simp only [hc, ite_true, mul_pow, (hp p.1).2.2]
      ring
    · simp [hc]
  simp_rw [hfirst, hsecond, hthird]
  unfold remainder
  simp only [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul,
    ← Finset.mul_sum]
  ring

end LeanLab.BHP1997.Decomp132b
