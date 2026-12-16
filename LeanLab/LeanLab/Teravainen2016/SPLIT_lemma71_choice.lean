import LeanLab.Teravainen2016.Prop51Split1122b

open Finset
open scoped Classical

namespace LeanLab.Teravainen2016

/-- LEAF: the elementary growth step that the logarithm of a large natural number is at least
one, so all logarithmic powers occurring in the choice of the modulus are at least one. -/
theorem leaf_lemma71_log_ge_one : ∃ N₁ : ℕ, ∀ N : ℕ, N₁ ≤ N → 1 ≤ Real.log (N : ℝ) := by
  sorry

/-- LEAF: the uniform weighted Dirichlet approximation step for each of the `C` frequencies
`α k`, with denominator at most `N / (log N)^(100 * A)` and error at most
`(log N)^(100 * A) * W / (q * N)`, with the integer numerator coprime to the denominator. -/
theorem leaf_lemma71_dirichlet {C : ℕ} (W : ℤ) (hW : 1 ≤ W) (A : ℕ) :
    ∃ N₁ : ℕ, ∀ (α : Fin C → ℝ) (N : ℕ), N₁ ≤ N → ∀ k : Fin C,
      ∃ a : ℤ, ∃ q : ℕ, ∃ εk : ℝ,
        α k = (W : ℝ) * a / q + εk ∧ IsCoprime a (q : ℤ) ∧ 1 ≤ q ∧
        (q : ℝ) ≤ N / Real.log (N : ℝ) ^ (100 * A) ∧
        |εk| ≤ Real.log (N : ℝ) ^ (100 * A) * W / (q * N) := by
  sorry

/-- LEAF: the finite pigeonhole choice of a modulus `Q ≥ 1` with `Q ≤ T ^ (3 ^ C - 1)` such
that for each denominator `q k` either `q k` divides `Q` or `q k / (q k, Q^2) ≥ T`. -/
theorem leaf_lemma71_pigeonhole {C : ℕ} (q : Fin C → ℕ) (hq : ∀ k, 1 ≤ q k)
    (T : ℝ) (hT : 1 ≤ T) :
    ∃ Q : ℕ, 1 ≤ Q ∧ (Q : ℝ) ≤ T ^ (3 ^ C - 1) ∧
      ∀ k, q k ∣ Q ∨ T ≤ (q k : ℝ) / (Nat.gcd (q k) (Q ^ 2) : ℝ) := by
  sorry

/-- LEAF: the exponent comparison turning the pigeonhole bound
`(T) ^ (3 ^ C - 1)` at `T = (log N) ^ (A * (3 * C) ^ C)` into
`(log N) ^ (A * (3 * C) ^ C)`. -/
theorem leaf_lemma71_exponent_le (C A : ℕ) :
    ∃ N₁ : ℕ, ∀ N : ℕ, N₁ ≤ N →
      (Real.log (N : ℝ) ^ (A * (3 * C) ^ C)) ^ (3 ^ C - 1) ≤
        Real.log (N : ℝ) ^ (A * (3 * C) ^ C) := by
  sorry

/-- The assembly: uniform Dirichlet approximation supplies the denominators for all
frequencies, the pigeonhole choice supplies the modulus, and the exponent comparison bounds
that modulus by the required logarithmic power. -/
theorem lemma71_choice_split : Lemma71Choice := by
  intro C A W hW
  obtain ⟨N_log, hLog⟩ := leaf_lemma71_log_ge_one
  obtain ⟨N_exp, hExp⟩ := leaf_lemma71_exponent_le C A
  obtain ⟨N_dir, hDir⟩ := leaf_lemma71_dirichlet (C := C) (W := W) hW A
  refine ⟨max N_log (max N_exp N_dir), ?_⟩
  intro α N hN
  have hNlog : N_log ≤ N := (le_max_left _ _).trans hN
  have hNexp : N_exp ≤ N :=
    (le_max_left _ _).trans ((le_max_right N_log (max N_exp N_dir)).trans hN)
  have hNdir : N_dir ≤ N :=
    (le_max_right _ _).trans ((le_max_right N_log (max N_exp N_dir)).trans hN)
  have hL1 : 1 ≤ Real.log (N : ℝ) := hLog N hNlog
  have hT1 : 1 ≤ Real.log (N : ℝ) ^ (A * (3 * C) ^ C) := one_le_pow₀ hL1
  have hD := hDir α N hNdir
  choose a q εk hα hcop hq1 hqM hε using hD
  obtain ⟨Q, hQ1, hQb, hQp⟩ :=
    leaf_lemma71_pigeonhole q hq1 (Real.log (N : ℝ) ^ (A * (3 * C) ^ C)) hT1
  refine ⟨Q, hQ1, ?_, ?_⟩
  · exact hQb.trans (hExp N hNexp)
  · intro k
    exact ⟨a k, q k, εk k, hα k, hcop k, hq1 k, hqM k, hε k, hQp k⟩

end LeanLab.Teravainen2016
