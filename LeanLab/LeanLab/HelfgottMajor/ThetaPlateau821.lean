import Mathlib.NumberTheory.Chebyshev

/-! Checks for the prime reduction used with Rosser and Schoenfeld, Theorem 18.
AI wrote the Lean code. Binary Goldbach is open. -/

namespace LeanLab.HelfgottMajor.ThetaPlateau821

/-- Counterexample to the third leaf of DecompF6575. Every prime through two
is at most three, yet the upper sum gains log three. Source for the intended
application is Rosser and Schoenfeld, Theorem 18, page 72. -/
theorem theta_plateau_counterexample :
    (∀ q : ℕ, q.Prime → q ≤ 2 → q ≤ 3) ∧
      Chebyshev.theta 2 < Chebyshev.theta 3 := by
  refine ⟨fun _ _ h => h.trans (by decide), ?_⟩
  have h₂ : Nat.primesLE 2 = {2} := by decide
  have h₃ : Nat.primesLE 3 = {2, 3} := by decide
  change Chebyshev.theta ((2 : ℕ) : ℝ) < Chebyshev.theta ((3 : ℕ) : ℝ)
  rw [Chebyshev.theta_eq_sum_primesLE_log, Chebyshev.theta_eq_sum_primesLE_log, h₂, h₃]
  simpa using (Real.log_pos (by norm_num : (1 : ℝ) < 3))

/-- Rosser and Schoenfeld, Theorem 18, page 72, finite reduction.
At every natural number at least two the theta sum equals its value at
the largest prime up to that number. -/
theorem exists_largest_prime_with_theta (n : ℕ) (hn : 2 ≤ n) :
    ∃ p : ℕ, p.Prime ∧ p ≤ n ∧ (∀ q : ℕ, q.Prime → q ≤ n → q ≤ p) ∧
      Chebyshev.theta (n : ℝ) = Chebyshev.theta (p : ℝ) := by
  let p := Nat.findGreatest Nat.Prime n
  have hp : p.Prime := Nat.findGreatest_spec hn Nat.prime_two
  have hpn : p ≤ n := Nat.findGreatest_le n
  have hmax (q : ℕ) (hq : q.Prime) (hqn : q ≤ n) : q ≤ p :=
    Nat.le_findGreatest hqn hq
  refine ⟨p, hp, hpn, hmax, ?_⟩
  have hs : Nat.primesLE n = Nat.primesLE p := by
    ext q
    simp only [Nat.mem_primesLE]
    exact ⟨fun h => ⟨hmax q h.2 h.1, h.2⟩, fun h => ⟨h.1.trans hpn, h.2⟩⟩
  rw [Chebyshev.theta_eq_sum_primesLE_log, Chebyshev.theta_eq_sum_primesLE_log, hs]

end LeanLab.HelfgottMajor.ThetaPlateau821
