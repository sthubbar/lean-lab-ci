import LeanLab.ExceptionalSet.UpJ200.Decomp559b

/-!
Split of `leaf_prime_product_selected` for FREE-nv-7 task8332.

The estimate is divided according to the parity of `nu γ n`. The even parity forces the
shift to be zero. The odd parity forces the shift to be one. The assembly combines the
two estimates with minimum lower constants, maximum error constants and maximum length
thresholds. AI wrote the Lean code. Binary Goldbach is open.
-/

namespace LeanLab.ExceptionalSet.UpJ200.Decomp559b

open Real Finset Filter
open LeanLab.ExceptionalSet.BrudernPerelli1998 (F)
open LeanLab.ExceptionalSet.U1539 (R1 nu calE)
open LeanLab.ExceptionalSet.UpJ200.DecompJ200 (window)
open LeanLab.ExceptionalSet.UpJ200.Decomp527a (divisorError)

/-- LEAF. Even floor case of the major arc estimate. The even adjacent integer is `nu γ n`.
The selected conductor shares a factor with it and has a prime factor above three missing
from it. The main term and divisor envelope dominate a positive constant times the window
scale. This is one frequency estimate with no shift quantifier. -/
theorem leaf_prime_product_even_F8332 (γ : ℝ) (h1 : 1 < γ) (h2 : γ < 3 / 2)
    (a : ℝ) (ha : 0 < a) :
    ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ δ : ℝ, 0 < δ → δ < δ₀ →
      ∃ κ₀ : ℝ, 0 < κ₀ ∧ ∀ κ : ℝ, 0 < κ → κ ≤ κ₀ →
        ∃ c A : ℝ, 0 < c ∧ 0 < A ∧ ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
          ∀ r : ℕ, 1 ≤ r → (r : ℝ) ≤ F γ N ^ (6 * δ) →
            SelectedRealZero a (F γ N ^ (6 * δ)) r →
            ∀ n ∈ window γ N, Even (nu γ n) →
              ((nu γ n : ℤ) : ℝ) ≤ F γ N →
              1 < Int.gcd (nu γ n) r →
                (∃ p : ℕ, p.Prime ∧ p ∣ r ∧ 3 < p ∧ ¬ (p : ℤ) ∣ nu γ n) →
                c * F γ N ≤
                  (R1 (F γ N ^ (6 * δ)) (F γ N) (nu γ n)).re +
                    A * F γ N * divisorError r (F γ N ^ (6 * δ)) (nu γ n) := by
  obtain ⟨δ₀, hδ₀, h⟩ := leaf_prime_product_selected γ h1 h2 a ha
  refine ⟨δ₀, hδ₀, fun δ hδ hδsmall => ?_⟩
  obtain ⟨κ₀, hκ₀, h⟩ := h δ hδ hδsmall
  refine ⟨κ₀, hκ₀, fun κ hκ hκsmall => ?_⟩
  obtain ⟨c, A, hc, hA, N₀, h⟩ := h κ hκ hκsmall
  refine ⟨c, A, hc, hA, N₀, fun N hN r hr hrP hs n hn hν hm hg hp => ?_⟩
  simpa only [add_zero] using h N hN r hr hrP hs 0 (Or.inl rfl) n hn
    (by simpa only [add_zero] using hν) (by simpa only [add_zero] using hm)
    (by simpa only [add_zero] using hg) (by simpa only [add_zero] using hp)

/-- LEAF. Odd floor case of the major arc estimate. The even adjacent integer is
`nu γ n + 1`. The selected conductor shares a factor with it and has a prime factor above
three missing from it. The main term and divisor envelope dominate a positive constant
times the window scale. This is one frequency estimate with no shift quantifier. -/
theorem leaf_prime_product_odd_F8332 (γ : ℝ) (h1 : 1 < γ) (h2 : γ < 3 / 2)
    (a : ℝ) (ha : 0 < a) :
    ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ δ : ℝ, 0 < δ → δ < δ₀ →
      ∃ κ₀ : ℝ, 0 < κ₀ ∧ ∀ κ : ℝ, 0 < κ → κ ≤ κ₀ →
        ∃ c A : ℝ, 0 < c ∧ 0 < A ∧ ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
          ∀ r : ℕ, 1 ≤ r → (r : ℝ) ≤ F γ N ^ (6 * δ) →
            SelectedRealZero a (F γ N ^ (6 * δ)) r →
            ∀ n ∈ window γ N, ¬ Even (nu γ n) →
              ((nu γ n + 1 : ℤ) : ℝ) ≤ F γ N →
              1 < Int.gcd (nu γ n + 1) r →
                (∃ p : ℕ, p.Prime ∧ p ∣ r ∧ 3 < p ∧ ¬ (p : ℤ) ∣ nu γ n + 1) →
                c * F γ N ≤
                  (R1 (F γ N ^ (6 * δ)) (F γ N) (nu γ n + 1)).re +
                    A * F γ N * divisorError r (F γ N ^ (6 * δ)) (nu γ n + 1) := by
  obtain ⟨δ₀, hδ₀, h⟩ := leaf_prime_product_selected γ h1 h2 a ha
  refine ⟨δ₀, hδ₀, fun δ hδ hδsmall => ?_⟩
  obtain ⟨κ₀, hκ₀, h⟩ := h δ hδ hδsmall
  refine ⟨κ₀, hκ₀, fun κ hκ hκsmall => ?_⟩
  obtain ⟨c, A, hc, hA, N₀, h⟩ := h κ hκ hκsmall
  refine ⟨c, A, hc, hA, N₀, fun N hN r hr hrP hs n hn hν hm hg hp => ?_⟩
  have hev : Even (nu γ n + 1) := (Int.not_even_iff_odd.mp hν).add_one
  exact h N hN r hr hrP hs 1 (Or.inr rfl) n hn hev hm hg hp

/-- Assembly of the even and odd floor estimates. -/
theorem leaf_prime_product_selected_F8332 (γ : ℝ) (h1 : 1 < γ) (h2 : γ < 3 / 2) (a : ℝ) (ha : 0 < a) : ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ δ : ℝ, 0 < δ → δ < δ₀ → ∃ κ₀ : ℝ, 0 < κ₀ ∧ ∀ κ : ℝ, 0 < κ → κ ≤ κ₀ → ∃ c A : ℝ, 0 < c ∧ 0 < A ∧ ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → ∀ r : ℕ, 1 ≤ r → (r : ℝ) ≤ F γ N ^ (6 * δ) → SelectedRealZero a (F γ N ^ (6 * δ)) r → ∀ j : ℤ, (j = 0 ∨ j = 1) → ∀ n ∈ window γ N, Even (nu γ n + j) → ((nu γ n + j : ℤ) : ℝ) ≤ F γ N → 1 < Int.gcd (nu γ n + j) r → (∃ p : ℕ, p.Prime ∧ p ∣ r ∧ 3 < p ∧ ¬ (p : ℤ) ∣ nu γ n + j) → c * F γ N ≤ (R1 (F γ N ^ (6 * δ)) (F γ N) (nu γ n + j)).re + A * F γ N * divisorError r (F γ N ^ (6 * δ)) (nu γ n + j) := by
  obtain ⟨δe, hδe, he⟩ := leaf_prime_product_even_F8332 γ h1 h2 a ha
  obtain ⟨δo, hδo, ho⟩ := leaf_prime_product_odd_F8332 γ h1 h2 a ha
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
  refine ⟨min ce co, max Ae Ao, lt_min hce hco, lt_of_lt_of_le hAe (le_max_left _ _),
    max Ne No, ?_⟩
  intro N hN
  obtain ⟨hNe, hNo⟩ := max_le_iff.mp hN
  intro r hr hrP hs j hj n hn heven hm hgcd hprime
  have hX : 0 ≤ F γ N := (Real.exp_pos _).le
  have hD : ∀ m : ℤ, 0 ≤ divisorError r (F γ N ^ (6 * δ)) m := by
    intro m
    unfold divisorError
    apply add_nonneg
    · apply mul_nonneg (by positivity)
      exact sum_nonneg (fun q _ => by positivity)
    · apply mul_nonneg (by positivity)
      exact tsum_nonneg (fun q => by split_ifs <;> positivity)
  have transfer : ∀ (ci Ai c A d Y X : ℝ), 0 ≤ X → 0 ≤ d → c ≤ ci → Ai ≤ A →
      ci * X ≤ Y + Ai * X * d → c * X ≤ Y + A * X * d := by
    intro ci Ai c A d Y X hX' hd hci hAi h
    have hleft : c * X ≤ ci * X := mul_le_mul_of_nonneg_right hci hX'
    have hright : Ai * X * d ≤ A * X * d :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hAi hX') hd
    linarith only [hleft, hright, h]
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
    have hm' : ((nu γ n : ℤ) : ℝ) ≤ F γ N := by simpa using hm
    have hg' : 1 < Int.gcd (nu γ n) r := by simpa using hgcd
    have hp' : ∃ p : ℕ, p.Prime ∧ p ∣ r ∧ 3 < p ∧ ¬ (p : ℤ) ∣ nu γ n := by
      simpa using hprime
    have hcase := he N hNe r hr hrP hs n hn hν hm' hg' hp'
    simpa using transfer ce Ae (min ce co) (max Ae Ao)
      (divisorError r (F γ N ^ (6 * δ)) (nu γ n))
      ((R1 (F γ N ^ (6 * δ)) (F γ N) (nu γ n)).re) (F γ N)
      hX (hD (nu γ n)) (min_le_left _ _) (le_max_left _ _) hcase
  · have hj1 : j = 1 := by
      rcases hj with h | h
      · exfalso
        subst h
        exact hν (by simpa using heven)
      · exact h
    subst hj1
    have hcase := ho N hNo r hr hrP hs n hn hν hm hgcd hprime
    exact transfer co Ao (min ce co) (max Ae Ao)
      (divisorError r (F γ N ^ (6 * δ)) (nu γ n + 1))
      ((R1 (F γ N ^ (6 * δ)) (F γ N) (nu γ n + 1)).re) (F γ N)
      hX (hD (nu γ n + 1)) (min_le_right _ _) (le_max_right _ _) hcase

end LeanLab.ExceptionalSet.UpJ200.Decomp559b
