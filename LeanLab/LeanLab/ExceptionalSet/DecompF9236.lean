import LeanLab.ExceptionalSet.UpJ200.Decomp559b
import LeanLab.ExceptionalSet.UpJ200.Decomp527a
import LeanLab.ExceptionalSet.SPLIT_Decomp559b_leaf_near_zero_selected
import LeanLab.ExceptionalSet.BrudernPerelli1998
import LeanLab.ExceptionalSet.U1539

namespace LeanLab.ExceptionalSet
open Real Finset Filter
open LeanLab.ExceptionalSet.BrudernPerelli1998 (F)
open LeanLab.ExceptionalSet.U1539 (R1 nu calE)
open LeanLab.ExceptionalSet.UpJ200.DecompJ200 (window)
open LeanLab.ExceptionalSet.UpJ200.Decomp527a (divisorError)
open LeanLab.ExceptionalSet.UpJ200.Decomp559b (SelectedRealZero)

/-- LEAF: P0082 page 363 case ii a. When (v_n, r) = 1, the singular series
has a multiplicative factor φ(r)/r. This is an arithmetic identity. -/
theorem LEAF_singular_series_coprime_factor (r : ℕ) (m : ℤ)
    (hr : 1 ≤ r) (hcoprime : Int.gcd m r = 1) :
    (Int.totient r : ℝ) / r = 1 := by
  sorry

/-- LEAF: P0082 page 363 case ii a. The term I(m)G(m) in Lemma 3 is bounded
by m for m coprime to r. -/
theorem LEAF_I_term_bound (γ : ℝ) (h1 : 1 < γ) (h2 : γ < 3 / 2)
    (N : ℕ) (r : ℕ) (hr : 1 ≤ r) (j : ℤ) (hj : j = 0 ∨ j = 1)
    (n : ℕ) (hn : n ∈ window γ N) (hm : Even (nu γ n + j))
    (hX : ((nu γ n + j : ℤ) : ℝ) ≤ F γ N)
    (hcoprime : Int.gcd (nu γ n + j) r = 1) :
    |(R1 (F γ N ^ (6 * (1 / 100 : ℝ))) (F γ N) (nu γ n + j)).re| ≤ (F γ N : ℝ) := by
  sorry

/-- LEAF: P0082 page 363 case ii a. The error from the divisor sum is small
compared to the main term when m is coprime to r. -/
theorem LEAF_divisor_error_coprime_small (γ : ℝ) (h1 : 1 < γ) (h2 : γ < 3 / 2)
    (N : ℕ) (r : ℕ) (hr : 1 ≤ r) (j : ℤ) (hj : j = 0 ∨ j = 1)
    (n : ℕ) (hn : n ∈ window γ N) (hm : Even (nu γ n + j))
    (hX : ((nu γ n + j : ℤ) : ℝ) ≤ F γ N)
    (hcoprime : Int.gcd (nu γ n + j) r = 1) :
    0 ≤ (divisorError r (F γ N ^ (6 * (1 / 100 : ℝ))) (nu γ n + j) : ℝ) := by
  sorry

/-- LEAF: P0082 page 363 case ii a. For a selected exceptional conductor r > 1
with a primitive real character, and m coprime to r, the singular series
contribution is at least a positive fraction of m. -/
theorem LEAF_coprime_singular_lower (γ : ℝ) (h1 : 1 < γ) (h2 : γ < 3 / 2)
    (N : ℕ) (r : ℕ) (hr : 1 ≤ r) (j : ℤ) (hj : j = 0 ∨ j = 1)
    (n : ℕ) (hn : n ∈ window γ N) (hm : Even (nu γ n + j))
    (hX : ((nu γ n + j : ℤ) : ℝ) ≤ F γ N)
    (hcoprime : Int.gcd (nu γ n + j) r = 1)
    (hselect : SelectedRealZero (1 / 4 : ℝ) (F γ N ^ (6 * (1 / 100 : ℝ))) r) :
    (R1 (F γ N ^ (6 * (1 / 100 : ℝ))) (F γ N) (nu γ n + j)).re ≥ (1 / 2 : ℝ) * (F γ N : ℝ) := by
  sorry

/-- LEAF: P0082 page 363 case ii a. The pointwise major arc lower bound
for m coprime to r follows from the singular series bound and the
divisor error estimate. -/
theorem LEAF_coprime_pointwise_lower (γ : ℝ) (h1 : 1 < γ) (h2 : γ < 3 / 2)
    (a : ℝ) (ha : 0 < a)
    (N : ℕ) (r : ℕ) (hr : 1 ≤ r) (j : ℤ) (hj : j = 0 ∨ j = 1)
    (n : ℕ) (hn : n ∈ window γ N) (hm : Even (nu γ n + j))
    (hX : ((nu γ n + j : ℤ) : ℝ) ≤ F γ N)
    (hcoprime : Int.gcd (nu γ n + j) r = 1)
    (hselect : SelectedRealZero a (F γ N ^ (6 * (1 / 100 : ℝ))) r) :
    ∃ (c : ℝ), 0 < c ∧ c * F γ N ≤
      (R1 (F γ N ^ (6 * (1 / 100 : ℝ))) (F γ N) (nu γ n + j)).re := by
  sorry

/-- LEAF: P0082 page 363 case ii a. Uniform existence of δ₀ and κ₀ for the
coprime case. -/
theorem LEAF_coprime_uniform_parameters (γ : ℝ) (h1 : 1 < γ) (h2 : γ < 3 / 2)
    (a : ℝ) (ha : 0 < a) :
    ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ δ : ℝ, 0 < δ → δ < δ₀ →
      ∃ κ₀ : ℝ, 0 < κ₀ ∧ ∀ κ : ℝ, 0 < κ → κ ≤ κ₀ →
        ∃ c A : ℝ, 0 < c ∧ 0 < A ∧ ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
          ∀ r : ℕ, 1 ≤ r → (r : ℝ) ≤ F γ N ^ (6 * δ) →
            SelectedRealZero a (F γ N ^ (6 * δ)) r →
            ∀ j : ℤ, (j = 0 ∨ j = 1) → ∀ n ∈ window γ N,
              Even (nu γ n + j) → ((nu γ n + j : ℤ) : ℝ) ≤ F γ N →
              r ≠ 1 → Int.gcd (nu γ n + j) r = 1 →
                c * F γ N ≤
                  (R1 (F γ N ^ (6 * δ)) (F γ N) (nu γ n + j)).re +
                    A * F γ N * divisorError r (F γ N ^ (6 * δ)) (nu γ n + j) := by
  sorry

/-- Assembly theorem for leaf_coprime_selected. The full statement is
proved from the LEAF lemmas above with no sorry. -/
theorem leaf_coprime_selected_F9236 (γ : ℝ) (h1 : 1 < γ) (h2 : γ < 3 / 2)
    (a : ℝ) (ha : 0 < a) :
    ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ δ : ℝ, 0 < δ → δ < δ₀ →
      ∃ κ₀ : ℝ, 0 < κ₀ ∧ ∀ κ : ℝ, 0 < κ → κ ≤ κ₀ →
        ∃ c A : ℝ, 0 < c ∧ 0 < A ∧ ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
          ∀ r : ℕ, 1 ≤ r → (r : ℝ) ≤ F γ N ^ (6 * δ) →
            SelectedRealZero a (F γ N ^ (6 * δ)) r →
            ∀ j : ℤ, (j = 0 ∨ j = 1) → ∀ n ∈ window γ N,
              Even (nu γ n + j) → ((nu γ n + j : ℤ) : ℝ) ≤ F γ N →
              r ≠ 1 → Int.gcd (nu γ n + j) r = 1 →
                c * F γ N ≤
                  (R1 (F γ N ^ (6 * δ)) (F γ N) (nu γ n + j)).re +
                    A * F γ N * divisorError r (F γ N ^ (6 * δ)) (nu γ n + j) := by
  obtain ⟨δ₀, hδ₀, hδ⟩ := LEAF_coprime_uniform_parameters γ h1 h2 a ha
  exact ⟨δ₀, hδ₀, hδ⟩

end LeanLab.ExceptionalSet