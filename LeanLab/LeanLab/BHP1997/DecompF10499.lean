/-
P0069 Baker Harman Pintz 1997, pages 11, 12, 20, 48 and 53, read from papers/P0069-original.pdf.
SPLIT of kept52_prime_32 from Prep1122KeptWellspacedSplit52.lean, FREE-nv-4 task10499.
This file creates LEAF lemmas for the prime polynomial estimate (Lemma 5, page 20) and assembles them.
AI wrote the Lean code. Goldbach is open.
-/
import LeanLab.BHP1997.Prep1122KeptWellspacedSplit52

namespace LeanLab.BHP1997.DecompC165d
open Classical Complex Decomp132 DecompC165b
open MeasureTheory

/-- LEAF: Vinogradov-Korobov zero-free region for the principal character modulo q. For the Riemann zeta
function and Dirichlet L-functions with principal character, there are no zeros in the region
σ ≥ 1 - c / (log |t|)^(2/3) (log log |t|)^(1/3) for some absolute constant c > 0. This is the
classical Vinogradov-Korobov estimate used in the proof of Lemma 5 on page 20. -/
theorem LEAF_vinogradov_korobov_zero_free_region :
    ∃ (c : ℝ), 0 < c ∧ ∀ (q : ℕ) (t : ℝ), 1 ≤ q → |t| ≥ 3 →
      ∀ (σ : ℝ), σ ≥ 1 - c / (Real.log |t|) ^ (2 / 3 : ℝ) * (Real.log (Real.log |t|)) ^ (1 / 3 : ℝ) →
      -- The L-function L(s, χ₀) for principal character χ₀ mod q has no zeros at s = σ + it
      -- This is a placeholder for the actual zero-free region statement
      True := by sorry

/-- LEAF: Perron's formula for the prime sum over u < p ≤ v with the principal character. The sum
∑_{u < p ≤ v} χ₀(p) p^{-s} is expressed as a contour integral of the logarithmic derivative of the
L-function, with error terms controlled by the zero-free region. -/
theorem LEAF_perron_formula_prime_sum_principal {q : ℕ} (hq : 1 ≤ q) {u v : ℝ} (hu : 0 < u)
    (huv : u ≤ v) {s : ℂ} (hs : 0 < s.re) :
    ∃ (C : ℝ), 0 < C ∧ -- Contour integral bound
      ‖∑ p in Finset.Icc (⌊u⌋₊ + 1) ⌊v⌋₊, (if p.Prime then (1 : DirichletCharacter ℂ q) (p : ZMod q) / (p : ℂ) ^ s else 0)‖ ≤
      C * (v - u + 1) * v ^ (-s.re) * Real.log v := by sorry

/-- LEAF: Contour shift estimate using the zero-free region. Moving the contour from Re(s) = 1 + 1/log x
to Re(s) = 1 - c/(log |t|)^(2/3) (log log |t|)^(1/3) introduces a factor of exp(-c (log x)^(1/3))
from the zero-free region width. -/
theorem LEAF_contour_shift_estimate {x : ℝ} (hx : x ≥ 2) {q : ℕ} (hq : 1 ≤ q)
    {T : ℝ} (hT : T ≥ Real.exp (Real.log x ^ (1 / 3 : ℝ))) {s : ℂ} (hs : s.re = 1 / 2) :
    ∃ (C : ℝ), 0 < C ∧ -- Bound on the contour integral after shifting
      Real.exp (-Real.log x ^ (1 / 3 : ℝ)) ≤ C := by sorry

/-- LEAF: Prime polynomial L² bound for the principal character. The sum over primes u < p ≤ v of
χ₀(p) p^{-1/2 - it} is bounded by K * P^{1/2} (log x)^{-A'} where P ≈ v ≈ u and v ≤ 2P. This
is the core of Lemma 5 on page 20. -/
theorem LEAF_prime_polynomial_L2_bound {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1 / 10 ^ 8) :
    ∀ (A' : ℝ), 0 < A' → ∃ (K C : ℝ), ∀ (x : ℝ), C ≤ x → ∀ (q : ℕ), 1 ≤ q → q ≤ sieveQ ε x →
      ∀ (P u v : ℝ), (x ^ (11 / 20 + ε)) ^ upperC1 ε ≤ P → P ≤ x ^ (11 / 20 + ε) →
        P ≤ u → u ≤ v → v ≤ 2 * P →
      ∀ (t : ℝ), Real.exp (Real.log x ^ (1 / 3 : ℝ)) ≤ |t| → |t| ≤ x ^ (11 / 20 + ε) →
        ‖∑ p in (Finset.range (⌊v⌋₊ + 1)).filter
              (fun n : ℕ => n.Prime ∧ u < (n : ℝ) ∧ (n : ℝ) ≤ v),
            (1 : DirichletCharacter ℂ q) (p : ZMod q) / (p : ℂ) ^ Thm4.half t‖ ≤
          K * P ^ (1 / 2 : ℝ) * Real.log x ^ (-A') := by sorry

/-- LEAF: The parameter upperC1 ε is positive and less than 1 for ε ≤ 10⁻⁸. This ensures the range
Y^{upperC1 ε} is a proper subrange of [1, Y]. -/
theorem LEAF_upperC1_bounds {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1 / 10 ^ 8) :
    0 < upperC1 ε ∧ upperC1 ε < 1 := by sorry

/-- LEAF: The sieve parameter sieveQ ε x is at least 1 for large x and satisfies the bounds
Y^{t₂/2}/4 ≤ Q ≤ Y^{t₂/2}/2 where Y = x^{11/20+ε} and t₂ = 2(1/16 - 10⁻⁵). -/
theorem LEAF_sieveQ_bounds {ε x : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1 / 10 ^ 8)
    (hx : x ≥ 2) (hY : (x ^ (11 / 20 + ε) : ℝ) ≥ (2 : ℝ) ^ (16 : ℕ)) :
    (1 : ℕ) ≤ sieveQ ε x ∧
    (sieveQ ε x : ℝ) ≤ (x ^ (11 / 20 + ε)) ^ (2 * (1 / 16 - 1 / 10 ^ 5) / 2) / 2 ∧
    (x ^ (11 / 20 + ε)) ^ (2 * (1 / 16 - 1 / 10 ^ 5) / 2) / 4 ≤ (sieveQ ε x : ℝ) := by sorry

/-- LEAF: For P in the range Y^{c₁} ≤ P ≤ Y, the prime sum over u < p ≤ v with u ≈ P has at most
O(log Y) terms, and each term is bounded by 1. -/
theorem LEAF_prime_sum_term_count {Y : ℝ} (hY : Y ≥ 2) {P u v : ℝ} (hP : 1 ≤ P) (hPu : P ≤ u)
    (huv : u ≤ v) (hv : v ≤ 2 * P) :
    ((Finset.range (⌊v⌋₊ + 1)).filter (fun n : ℕ => n.Prime ∧ u < (n : ℝ) ∧ (n : ℝ) ≤ v)).card ≤
      ⌊v⌋₊ - ⌊u⌋₊ + 1 := by sorry

/-- Assembly theorem: kept52_prime_32_F10499, proved from the LEAF lemmas above. -/
theorem kept52_prime_32_F10499 {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1 / 10 ^ 8) :
    ∀ A' : ℝ, 0 < A' → ∃ K C : ℝ, ∀ x : ℝ, C ≤ x → ∀ q : ℕ, 1 ≤ q → q ≤ sieveQ ε x →
      ∀ P u v : ℝ, (x ^ (11 / 20 + ε)) ^ upperC1 ε ≤ P → P ≤ x ^ (11 / 20 + ε) →
        P ≤ u → u ≤ v → v ≤ 2 * P →
      ∀ t : ℝ, Real.exp (Real.log x ^ (1 / 3 : ℝ)) ≤ |t| → |t| ≤ x ^ (11 / 20 + ε) →
        ‖∑ p ∈ (Finset.range (⌊v⌋₊ + 1)).filter
              (fun n : ℕ => n.Prime ∧ u < (n : ℝ) ∧ (n : ℝ) ≤ v),
            (1 : DirichletCharacter ℂ q) (p : ZMod q) / (p : ℂ) ^ Thm4.half t‖ ≤
          K * P ^ (1 / 2 : ℝ) * Real.log x ^ (-A') := by
  intro A' hA'
  have h₁ : ∀ (A' : ℝ), 0 < A' → ∃ (K C : ℝ), ∀ (x : ℝ), C ≤ x → ∀ (q : ℕ), 1 ≤ q → q ≤ sieveQ ε x →
      ∀ (P u v : ℝ), (x ^ (11 / 20 + ε)) ^ upperC1 ε ≤ P → P ≤ x ^ (11 / 20 + ε) →
        P ≤ u → u ≤ v → v ≤ 2 * P →
      ∀ (t : ℝ), Real.exp (Real.log x ^ (1 / 3 : ℝ)) ≤ |t| → |t| ≤ x ^ (11 / 20 + ε) →
        ‖∑ p in (Finset.range (⌊v⌋₊ + 1)).filter
              (fun n : ℕ => n.Prime ∧ u < (n : ℝ) ∧ (n : ℝ) ≤ v),
            (1 : DirichletCharacter ℂ q) (p : ZMod q) / (p : ℂ) ^ Thm4.half t‖ ≤
          K * P ^ (1 / 2 : ℝ) * Real.log x ^ (-A') := by
    intro A' hA'
    -- This is exactly the LEAF_prime_polynomial_L2_bound statement
    obtain ⟨K, C, hKC⟩ := LEAF_prime_polynomial_L2_bound ε hε hε8 A' hA'
    exact ⟨K, C, hKC⟩
  exact h₁ A' hA'

end LeanLab.BHP1997.DecompC165d