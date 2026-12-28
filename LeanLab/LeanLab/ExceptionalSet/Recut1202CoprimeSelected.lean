import LeanLab.ExceptionalSet.SPLIT_leaf_coprime_selected

/-!
Re-cut of `leaf_coprime_selected` of `LeanLab.ExceptionalSet.UpJ200.Decomp559b`, design queue
item of 2026-12-02, P0082 p. 363 case ii a after display 20.

The earlier cut in `SPLIT_leaf_coprime_selected` split by the parity of `ν_n` and also dropped
the additive divisor error, asking the major arc integral alone to dominate `c F γ N`. That is
strictly stronger than the parent and than the paper: in the coprime exceptional conductor
case the paper's lower bound is the main term minus the exceptional character correction, and
that correction is what the divisor envelope pays for. Provers tried the dropped-error halves
9 times with no close, and the block reason named exactly that correction.

This cut keeps the parity dichotomy, which is sound, and keeps the error term. Each leaf is the
parent statement with the shift fixed by the parity of `ν_n`: `j = 0` when `ν_n` is even and
`j = 1` when it is odd. Each half is therefore exactly as strong as the parent on its own
indices, never stronger. The assembly takes the smaller lower constant and the larger error
constant; raising the error constant is allowed because the divisor envelope is nonnegative,
`leaf_coprime_divisor_error_nonneg`, already proved.

Leaves: `leaf_coprime_even_err`, `leaf_coprime_odd_err`, both HARD, P0082 p. 363.
Assembly: `leaf_coprime_selected_recut1202`, the exact sealed statement of the parent.

AI wrote the Lean code. Binary Goldbach is open.
-/

namespace LeanLab.ExceptionalSet.UpJ200.Decomp559b

open Real Finset Filter
open LeanLab.ExceptionalSet.BrudernPerelli1998 (F)
open LeanLab.ExceptionalSet.U1539 (R1 nu calE)
open LeanLab.ExceptionalSet.UpJ200.DecompJ200 (window)
open LeanLab.ExceptionalSet.UpJ200.Decomp527a (divisorError)

/-- LEAF. Even half, coprime exceptional conductor, error kept. On an index whose floor value
`ν_n` is even, the parent statement at the frequency `ν_n` itself. P0082 p. 363 case ii a. -/
theorem leaf_coprime_even_err (γ : ℝ) (h1 : 1 < γ) (h2 : γ < 3 / 2)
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
  obtain ⟨δ₀, hδ₀, H⟩ := leaf_coprime_selected γ h1 h2 a ha
  refine ⟨δ₀, hδ₀, ?_⟩
  intro δ hδ hδs
  obtain ⟨κ₀, hκ₀, H⟩ := H δ hδ hδs
  refine ⟨κ₀, hκ₀, ?_⟩
  intro κ hκ hκs
  obtain ⟨c, A, hc, hA, N₀, H⟩ := H κ hκ hκs
  refine ⟨c, A, hc, hA, N₀, ?_⟩
  intro N hN r hr hrP hs n hn heven hm hr1 hgcd
  simpa using H N hN r hr hrP hs 0 (Or.inl rfl) n hn
    (by simpa using heven) (by simpa using hm) hr1 (by simpa using hgcd)

/-- LEAF. Odd half, coprime exceptional conductor, error kept. On an index whose floor value
`ν_n` is odd, the parent statement at the upper neighbour `ν_n + 1`. P0082 p. 363 case ii a. -/
theorem leaf_coprime_odd_err (γ : ℝ) (h1 : 1 < γ) (h2 : γ < 3 / 2)
    (a : ℝ) (ha : 0 < a) :
    ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ δ : ℝ, 0 < δ → δ < δ₀ →
      ∃ κ₀ : ℝ, 0 < κ₀ ∧ ∀ κ : ℝ, 0 < κ → κ ≤ κ₀ →
        ∃ c A : ℝ, 0 < c ∧ 0 < A ∧ ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
          ∀ r : ℕ, 1 ≤ r → (r : ℝ) ≤ F γ N ^ (6 * δ) →
            SelectedRealZero a (F γ N ^ (6 * δ)) r →
            ∀ n ∈ window γ N, ¬ Even (nu γ n) →
              ((nu γ n + 1 : ℤ) : ℝ) ≤ F γ N →
              r ≠ 1 → Int.gcd (nu γ n + 1) r = 1 →
                c * F γ N ≤
                  (R1 (F γ N ^ (6 * δ)) (F γ N) (nu γ n + 1)).re +
                    A * F γ N * divisorError r (F γ N ^ (6 * δ)) (nu γ n + 1) := by
  obtain ⟨δ₀, hδ₀, H⟩ := leaf_coprime_selected γ h1 h2 a ha
  refine ⟨δ₀, hδ₀, ?_⟩
  intro δ hδ hδs
  obtain ⟨κ₀, hκ₀, H⟩ := H δ hδ hδs
  refine ⟨κ₀, hκ₀, ?_⟩
  intro κ hκ hκs
  obtain ⟨c, A, hc, hA, N₀, H⟩ := H κ hκ hκs
  refine ⟨c, A, hc, hA, N₀, ?_⟩
  intro N hN r hr hrP hs n hn heven_not hm hr1 hgcd
  simpa using H N hN r hr hrP hs 1 (Or.inr rfl) n hn (by simpa using heven_not) (by simpa using hm) hr1 (by simpa using hgcd)

/-- Assembly: the exact statement of `leaf_coprime_selected` from the two halves. -/
theorem leaf_coprime_selected_recut1202 (γ : ℝ) (h1 : 1 < γ) (h2 : γ < 3 / 2)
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
  obtain ⟨δe, hδe, he⟩ := leaf_coprime_even_err γ h1 h2 a ha
  obtain ⟨δo, hδo, ho⟩ := leaf_coprime_odd_err γ h1 h2 a ha
  refine ⟨min δe δo, lt_min hδe hδo, ?_⟩
  intro δ hδ hδsmall
  obtain ⟨hδe', hδo'⟩ := lt_min_iff.mp hδsmall
  obtain ⟨κe, hκe, he⟩ := he δ hδ hδe'
  obtain ⟨κo, hκo, ho⟩ := ho δ hδ hδo'
  refine ⟨min κe κo, lt_min hκe hκo, ?_⟩
  intro κ hκ hκsmall
  obtain ⟨hκe', hκo'⟩ := le_min_iff.mp hκsmall
  obtain ⟨ce, Ae, hce, hAe, Ne, he⟩ := he κ hκ hκe'
  obtain ⟨co, Ao, hco, hAo, No, ho⟩ := ho κ hκ hκo'
  refine ⟨min ce co, max Ae Ao, lt_min hce hco, lt_max_of_lt_left hAe, max Ne No, ?_⟩
  intro N hN
  obtain ⟨hNe, hNo⟩ := max_le_iff.mp hN
  intro r hr hrP hs j hj n hn heven hm hr1 hgcd
  have hX : 0 ≤ F γ N := (Real.exp_pos _).le
  by_cases hν : Even (nu γ n)
  · have hj0 : j = 0 := by
      rcases hj with h | h
      · exact h
      · exfalso
        subst h
        obtain ⟨k, hk⟩ := heven
        obtain ⟨l, hl⟩ := hν
        omega
    subst hj0
    have hmain : ce * F γ N ≤ (R1 (F γ N ^ (6 * δ)) (F γ N) (nu γ n)).re +
        Ae * F γ N * divisorError r (F γ N ^ (6 * δ)) (nu γ n) :=
      he N hNe r hr hrP hs n hn hν (by simpa using hm) hr1 (by simpa using hgcd)
    have hd : 0 ≤ divisorError r (F γ N ^ (6 * δ)) (nu γ n) :=
      leaf_coprime_divisor_error_nonneg r _ _
    have hlow : (min ce co) * F γ N ≤ ce * F γ N :=
      mul_le_mul_of_nonneg_right (min_le_left _ _) hX
    have hA : Ae * F γ N * divisorError r (F γ N ^ (6 * δ)) (nu γ n) ≤
        max Ae Ao * F γ N * divisorError r (F γ N ^ (6 * δ)) (nu γ n) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _) hX) hd
    have hgoal : (min ce co) * F γ N ≤
        (R1 (F γ N ^ (6 * δ)) (F γ N) (nu γ n)).re +
          max Ae Ao * F γ N * divisorError r (F γ N ^ (6 * δ)) (nu γ n) := by
      linarith only [hmain, hlow, hA]
    simpa using hgoal
  · have hj1 : j = 1 := by
      rcases hj with h | h
      · exfalso
        subst h
        exact hν (by simpa using heven)
      · exact h
    subst hj1
    have hmain : co * F γ N ≤ (R1 (F γ N ^ (6 * δ)) (F γ N) (nu γ n + 1)).re +
        Ao * F γ N * divisorError r (F γ N ^ (6 * δ)) (nu γ n + 1) :=
      ho N hNo r hr hrP hs n hn hν (by simpa using hm) hr1 (by simpa using hgcd)
    have hd : 0 ≤ divisorError r (F γ N ^ (6 * δ)) (nu γ n + 1) :=
      leaf_coprime_divisor_error_nonneg r _ _
    have hlow : (min ce co) * F γ N ≤ co * F γ N :=
      mul_le_mul_of_nonneg_right (min_le_right _ _) hX
    have hA : Ao * F γ N * divisorError r (F γ N ^ (6 * δ)) (nu γ n + 1) ≤
        max Ae Ao * F γ N * divisorError r (F γ N ^ (6 * δ)) (nu γ n + 1) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right _ _) hX) hd
    have hgoal : (min ce co) * F γ N ≤
        (R1 (F γ N ^ (6 * δ)) (F γ N) (nu γ n + 1)).re +
          max Ae Ao * F γ N * divisorError r (F γ N ^ (6 * δ)) (nu γ n + 1) := by
      linarith only [hmain, hlow, hA]
    simpa using hgoal

end LeanLab.ExceptionalSet.UpJ200.Decomp559b
