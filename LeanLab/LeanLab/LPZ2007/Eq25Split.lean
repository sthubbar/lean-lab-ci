/-
P0045 Languasco, Pintz, Zaccagnini 2007: ROUTE SPLIT of the repaired (25), AGY task123.
`Repaired.eq25_twoC0` is proved from the two LEAF statements below by the triangle inequality.
They live in their own file because `Eq14FromCor42` and `D4Final`, which hold `R3`, `Cor42W` and
`R3Asymp`, import `Repaired`; so `R^(3)` is written inline here.

AI-written Lean code, Antigravity. Binary Goldbach is OPEN.
-/
import LeanLab.LPZ2007.Elementary
import LeanLab.LPZ2007.R3AsympClean

open Finset Real Filter

namespace LeanLab.LPZ2007

/-- LEAF. ROUTE SPLIT, AGY task123, part 1 of 2: displays (11) to (14) p.6 to 7. On the major
arcs `R''_𝔐(N)` is `R^(3)_k(N) = Σ_{ν ∈ [1, L']^k} n_ν 𝔖(n_ν)`, `n_ν = N − 2^{ν_1} − … − 2^{ν_k}`,
up to `O(η N L^k)`, uniformly in even `N ∈ J(X)`. The analytic part: it follows from
Corollary 4.2 on `[X/2, X]`, `Eq14FromCor42.Cor42W`, by the proof of
`Eq14FromCor42.eq25_twoC0_of_cor42_r3`, which `Repaired` cannot import. -/
theorem eq25_major_to_R3 : ∀ k : ℕ, 1 ≤ k → ∃ B η0 : ℝ, 0 < η0 ∧ ∀ η : ℝ, 0 < η → η < η0 →
    ∃ X0 : ℝ, ∀ X : ℝ, X0 ≤ X → ∃ P : ℝ, PRange X P ∧ ∀ N : ℕ, Even N → InJ X N →
      ‖RMpp k X P N - ((∑ ν ∈ tuples k ⌊Lp X⌋₊,
          ((N - pow2sum ν : ℕ) : ℝ) * sing (N - pow2sum ν) : ℝ) : ℂ)‖ ≤ B * η * N * Lg X ^ k := by
  sorry

/-- LEAF. ROUTE SPLIT, AGY task123, part 2 of 2: displays (15) to (24) p.7 to 8 with the factor
`2c0` of F-0038, `R^(3)_k(N) = 2c0 C(k, N) N L^k + o(N L^k)` uniformly in even `N ∈ J(X)`. This
is `Eq14FromCor42.R3Asymp` unfolded, PROVED as `D4Final.r3Asymp_proved`, which imports
`Repaired`, so here it stays a sorry. -/
theorem eq25_R3_asymp : ∀ k : ℕ, 1 ≤ k → ∀ η : ℝ, 0 < η → ∃ X0 : ℝ, ∀ X : ℝ, X0 ≤ X →
    ∀ N : ℕ, Even N → InJ X N →
      |(∑ ν ∈ tuples k ⌊Lp X⌋₊, ((N - pow2sum ν : ℕ) : ℝ) * sing (N - pow2sum ν)) -
        twoC0 * Ckn k N * N * Lg X ^ k| ≤ η * N * Lg X ^ k := by
  exact R3AsympClean.eq25_R3_asymp_proved

end LeanLab.LPZ2007
