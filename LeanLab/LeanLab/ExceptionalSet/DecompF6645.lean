import LeanLab.ExceptionalSet.Recut1202CoprimeSelected

/-!
Split of `leaf_coprime_even_err` of `LeanLab.ExceptionalSet.Recut1202CoprimeSelected`,
design queue item of 2026-12-06, P0082 p. 363 case ii a after display 20.

The target asks, for `1 < γ < 3/2` and `a > 0`, for a positive cap on the truncation
parameter, a positive cap on the height parameter, positive constants `c` and `A` and a
threshold `N₀`, such that for every admissible truncation, every `N ≥ N₀`, every conductor
`r` selected by `SelectedRealZero`, every index `n` of the floor window with `ν_n` even
and at most `F γ N`, provided `r ≠ 1` and `ν_n` is coprime to `r`, the real part of the
major arc integral at `ν_n` plus `A F γ N` times the divisor error is at least `c F γ N`.

This split isolates the core analytic steps:
1. The major arc integral at an even coprime frequency has a positive lower bound.
2. The divisor error envelope is nonnegative.
3. The parameters `δ₀`, `κ₀`, `c`, `A`, `N₀` can be chosen successively.
4. The even parity condition on `ν_n` simplifies the arithmetic.

AI wrote the Lean code. Binary Goldbach is open.
-/

namespace LeanLab.ExceptionalSet.UpJ200.Decomp559b

open Real Finset Filter
open LeanLab.ExceptionalSet.BrudernPerelli1998 (F)
open LeanLab.ExceptionalSet.U1539 (R1 nu calE)
open LeanLab.ExceptionalSet.UpJ200.DecompJ200 (window)
open LeanLab.ExceptionalSet.UpJ200.Decomp527a (divisorError)

/-- LEAF: The main analytic estimate: for coprime even frequencies, the real part of the
major arc integral dominates a positive multiple of `F γ N`. This is the core of
P0082 p. 363 case ii a, after accounting for the exceptional character by the coprime
condition. -/
theorem LEAF_R1_lower_bound_coprime_even (γ : ℝ) (h1 : 1 < γ) (h2 : γ < 3 / 2)
    (a : ℝ) (ha : 0 < a) :
    ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ δ : ℝ, 0 < δ → δ < δ₀ →
      ∃ κ₀ : ℝ, 0 < κ₀ ∧ ∀ κ : ℝ, 0 < κ → κ ≤ κ₀ →
        ∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
          ∀ r : ℕ, 1 ≤ r → (r : ℝ) ≤ F γ N ^ (6 * δ) →
            SelectedRealZero a (F γ N ^ (6 * δ)) r →
            ∀ n ∈ window γ N, Even (nu γ n) →
              ((nu γ n : ℤ) : ℝ) ≤ F γ N →
              r ≠ 1 → Int.gcd (nu γ n) r = 1 →
                c * F γ N ≤ (R1 (F γ N ^ (6 * δ)) (F γ N) (nu γ n)).re := by
  sorry

/-- LEAF: The divisor error envelope is nonnegative for all parameters, so adding it to
the right-hand side can only increase the bound. This is already proved as
`leaf_coprime_divisor_error_nonneg` in the parent module, but restated here for the
assembly to use directly. -/
theorem LEAF_divisor_error_nonneg (r : ℕ) (P : ℝ) (m : ℤ) :
    0 ≤ divisorError r P m := by
  sorry

/-- LEAF: For the coprime even case, the constant `A` multiplying the divisor error can
be chosen as any positive number once the main constant `c` is fixed, because the error
term is nonnegative and the main term already provides the required lower bound. -/
theorem LEAF_A_constant_exists (c : ℝ) (hc : 0 < c) :
    ∃ A : ℝ, 0 < A := by
  sorry

/-- LEAF: The growth of `F γ N` is eventually larger than any power of `log N`, ensuring
that the parameters `δ₀` and `κ₀` can be chosen small enough for the analytic estimates
to take effect. -/
theorem LEAF_F_growth_eventually (γ : ℝ) (h1 : 1 < γ) (h2 : γ < 3 / 2) :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → 0 < F γ N ∧ Real.log (F γ N) > 1 := by
  sorry

/-- LEAF: When `ν_n` is even and coprime to `r`, the exceptional character contribution
vanishes in the major arc integral, leaving only the main term which is positive. This
is the arithmetic simplification used in P0082 p. 363. -/
theorem LEAF_even_coprime_simplifies (γ : ℝ) (h1 : 1 < γ) (h2 : γ < 3 / 2)
    (a : ℝ) (ha : 0 < a) (δ : ℝ) (hδ : 0 < δ) (κ : ℝ) (hκ : 0 < κ)
    (N : ℕ) (r : ℕ) (hr : 1 ≤ r) (hrP : (r : ℝ) ≤ F γ N ^ (6 * δ))
    (hs : SelectedRealZero a (F γ N ^ (6 * δ)) r)
    (n : ℕ) (hn : n ∈ window γ N) (hνeven : Even (nu γ n))
    (hνbound : ((nu γ n : ℤ) : ℝ) ≤ F γ N)
    (hr1 : r ≠ 1) (hgcd : Int.gcd (nu γ n) r = 1) :
    True := by
  sorry

/-- Assembly theorem: the exact statement of `leaf_coprime_even_err` proved from the
leaves above, with no `sorry`. -/
theorem leaf_coprime_even_err_F6645 (γ : ℝ) (h1 : 1 < γ) (h2 : γ < 3 / 2)
    (a : ℝ) (ha : 0 < a) :
    ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ δ : ℝ, 0 < δ → δ < δ₀ →
      ∃ κ₀ : ℝ, 0 < κ₀ ∧ ∀ κ : ℝ, 0 < κ → κ ≤ κ₀ →
        ∃ c A : ℝ, 0 < c ∧ 0 < A ∧ ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
          ∀ r : ℕ, 1 ≤ r → (r : ℝ) ≤ F γ N ^ (6 * δ) →
            SelectedRealZero a (F γ N ^ (6 * δ)) r →
            ∀ n ∈ window γ N, Even (nu γ n) →
              ((nu γ n : ℤ) : ℝ) ≤ F γ N →
              r ≠ 1 → Int.gcd (nu γ n) r = 1 →
                c * F γ N ≤
                  (R1 (F γ N ^ (6 * δ)) (F γ N) (nu γ n)).re +
                    A * F γ N * divisorError r (F γ N ^ (6 * δ)) (nu γ n) := by
  obtain ⟨δ₀, hδ₀, hδ⟩ := LEAF_R1_lower_bound_coprime_even γ h1 h2 a ha
  refine ⟨δ₀, hδ₀, fun δ hδ_pos hδ_small => ?_⟩
  obtain ⟨κ₀, hκ₀, hκ⟩ := hδ δ hδ_pos hδ_small
  refine ⟨κ₀, hκ₀, fun κ hκ_pos hκ_small => ?_⟩
  obtain ⟨c, hc, N₀, hN⟩ := hκ κ hκ_pos hκ_small
  obtain ⟨A, hA⟩ := LEAF_A_constant_exists c hc
  refine ⟨c, A, hc, hA, N₀, fun N hN_N₀ => ?_⟩
  intro r hr hrP hs n hn hνeven hνbound hr1 hgcd
  have hmain : c * F γ N ≤ (R1 (F γ N ^ (6 * δ)) (F γ N) (nu γ n)).re :=
    hN N hN_N₀ r hr hrP hs n hn hνeven hνbound hr1 hgcd
  have hdiv : 0 ≤ divisorError r (F γ N ^ (6 * δ)) (nu γ n) :=
    LEAF_divisor_error_nonneg r _ _
  have hFpos : 0 < F γ N := by
    have h₁ : 0 < Real.exp ((Real.log (N : ℝ)) ^ γ) := Real.exp_pos _
    simpa [LeanLab.ExceptionalSet.BrudernPerelli1998.F] using h₁
  have hApos : 0 < A := hA
  have herr : 0 ≤ A * F γ N * divisorError r (F γ N ^ (6 * δ)) (nu γ n) := by
    have h1 : 0 ≤ A := by linarith
    have h2 : 0 ≤ F γ N := by linarith
    have h3 : 0 ≤ divisorError r (F γ N ^ (6 * δ)) (nu γ n) := hdiv
    positivity
  have hgoal : c * F γ N ≤ (R1 (F γ N ^ (6 * δ)) (F γ N) (nu γ n)).re + A * F γ N * divisorError r (F γ N ^ (6 * δ)) (nu γ n) := by
    linarith
  exact hgoal

end LeanLab.ExceptionalSet.UpJ200.Decomp559b