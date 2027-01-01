/-
Split of the large primary box estimate of the P06 module into four restricted
estimates. The primary box parameter is D and the secondary one is R; the box
estimate is divided by whether the secondary box squared is at most the primary
box and by whether the shift j is in the lower or the upper half of its range.
Each restricted estimate keeps the outer quantifier prefix of the target so the
assembly takes the maximum cutoff, the sum of the four constants, and dispatches
to the appropriate restricted estimate. The parent module keeps its coefficient
envelope and product sum private, so those formulas are written out inline here.
Nothing is redefined and no existing file is changed.
-/
import LeanLab.Teravainen2016.SPLIT_leaf_977_typeII_modulus_boxes

open Finset ArithmeticFunction
open scoped Classical ArithmeticFunction.Moebius ArithmeticFunction.zeta

namespace LeanLab.Teravainen2016.P06

/-- LEAF: primary-dominant boxes, lower half of the shift range. This is the box
estimate when the secondary dyadic modulus squared is at most the primary dyadic
modulus, R ^ 2 ≤ D, and the endpoint increment lies in the lower half of its range,
2 * j ≤ X. One restricted box estimate, strictly easier than the full target. -/
theorem leaf_977_typeII_large_boxes_primary_dom_lo (S : ℕ) :
    let E := 16 * (S + 5000)
    ∀ ε : ℝ, 0 < ε → ε ≤ 1 / 100 →
    ∃ A₀ : ℕ, ∀ A B : ℕ, A₀ ≤ A → A ≤ B → ∀ W : ℤ, 0 < W →
      ∃ C : ℝ, 0 ≤ C ∧ ∃ N₀ : ℕ, ∀ N Q X : ℕ, N₀ ≤ N →
        1 ≤ Q → (Q : ℝ) ≤ Real.log N ^ B →
        N ≤ 3 * Q * (X + 1) → 3 * Q * X ≤ N + 3 * Q →
        let K := (Q : ℤ) * W
        ∀ b : ℤ, 0 ≤ b → b < K → IsCoprime b K →
        ∀ α : ℝ, FreqAdapted false α W N A B Q → ∀ j ≤ X,
        ∀ M : ℝ, ((K : ℝ) * X) ^ (1 / 2 : ℝ) ≤ M → M ≤ (X : ℝ) ^ (2 / 3 + ε ^ 2) →
        ∀ (a β : ℕ → ℝ),
          (∀ m, |a m| ≤ ((Nat.divisors m).card : ℝ) ^ 2 * (1 + Real.log m)) →
          (∀ n, |β n| ≤ ((Nat.divisors n).card : ℝ) ^ 2 * (1 + Real.log n)) →
          (∀ m, a m ≠ 0 → M / 2 ≤ (m : ℝ) ∧ (m : ℝ) < 2 * M) →
        let U := (X : ℝ) ^ (1 - ε ^ 2) / M
        let V := M * (X : ℝ) ^ (-ε ^ 2)
        let g := fun d r : ℕ =>
          if IsCoprime (d : ℤ) K ∧ IsCoprime (r : ℤ) K ∧ Nat.Coprime d r then
            ‖∑ m ∈ Icc 1 ((K * ((X + j : ℕ) : ℤ) - 1).toNat),
                ∑ n ∈ Icc 1 (((K * ((X + j : ℕ) : ℤ) - 1).toNat) / m),
                  ((↑(a m * β n) : ℂ)) *
                    (if K * (X : ℤ) ≤ ((m * n : ℕ) : ℤ) ∧
                        ((m * n : ℕ) : ℤ) < K * ((X + j : ℕ) : ℤ) ∧
                        ((m * n : ℕ) : ℤ) ≡ b [ZMOD K] ∧
                        ((d * r : ℕ) : ℤ) ∣ ((m * n : ℕ) : ℤ) - 1 then
                      eC (-((Q : ℝ) * α) / (K : ℝ) * ((m * n : ℕ) : ℝ))
                    else 0)‖
          else 0
        ∀ D R : ℕ, 0 < D → 0 < R → Real.log X ^ E ≤ (D : ℝ) → (D : ℝ) ≤ U →
          (D : ℝ) * R ^ 2 ≤ V →
          R ^ 2 ≤ D → 2 * j ≤ X →
          (∑ d ∈ Ico D (2 * D), ∑ r ∈ Ico R (2 * R), g d r)
            ≤ C * X / Real.log X ^ S := by
  sorry

/-- LEAF: primary-dominant boxes, upper half of the shift range. This is the box
estimate when the secondary dyadic modulus squared is at most the primary dyadic
modulus, R ^ 2 ≤ D, and the endpoint increment lies in the upper half of its range,
X < 2 * j. One restricted box estimate, strictly easier than the full target. -/
theorem leaf_977_typeII_large_boxes_primary_dom_hi (S : ℕ) :
    let E := 16 * (S + 5000)
    ∀ ε : ℝ, 0 < ε → ε ≤ 1 / 100 →
    ∃ A₀ : ℕ, ∀ A B : ℕ, A₀ ≤ A → A ≤ B → ∀ W : ℤ, 0 < W →
      ∃ C : ℝ, 0 ≤ C ∧ ∃ N₀ : ℕ, ∀ N Q X : ℕ, N₀ ≤ N →
        1 ≤ Q → (Q : ℝ) ≤ Real.log N ^ B →
        N ≤ 3 * Q * (X + 1) → 3 * Q * X ≤ N + 3 * Q →
        let K := (Q : ℤ) * W
        ∀ b : ℤ, 0 ≤ b → b < K → IsCoprime b K →
        ∀ α : ℝ, FreqAdapted false α W N A B Q → ∀ j ≤ X,
        ∀ M : ℝ, ((K : ℝ) * X) ^ (1 / 2 : ℝ) ≤ M → M ≤ (X : ℝ) ^ (2 / 3 + ε ^ 2) →
        ∀ (a β : ℕ → ℝ),
          (∀ m, |a m| ≤ ((Nat.divisors m).card : ℝ) ^ 2 * (1 + Real.log m)) →
          (∀ n, |β n| ≤ ((Nat.divisors n).card : ℝ) ^ 2 * (1 + Real.log n)) →
          (∀ m, a m ≠ 0 → M / 2 ≤ (m : ℝ) ∧ (m : ℝ) < 2 * M) →
        let U := (X : ℝ) ^ (1 - ε ^ 2) / M
        let V := M * (X : ℝ) ^ (-ε ^ 2)
        let g := fun d r : ℕ =>
          if IsCoprime (d : ℤ) K ∧ IsCoprime (r : ℤ) K ∧ Nat.Coprime d r then
            ‖∑ m ∈ Icc 1 ((K * ((X + j : ℕ) : ℤ) - 1).toNat),
                ∑ n ∈ Icc 1 (((K * ((X + j : ℕ) : ℤ) - 1).toNat) / m),
                  ((↑(a m * β n) : ℂ)) *
                    (if K * (X : ℤ) ≤ ((m * n : ℕ) : ℤ) ∧
                        ((m * n : ℕ) : ℤ) < K * ((X + j : ℕ) : ℤ) ∧
                        ((m * n : ℕ) : ℤ) ≡ b [ZMOD K] ∧
                        ((d * r : ℕ) : ℤ) ∣ ((m * n : ℕ) : ℤ) - 1 then
                      eC (-((Q : ℝ) * α) / (K : ℝ) * ((m * n : ℕ) : ℝ))
                    else 0)‖
          else 0
        ∀ D R : ℕ, 0 < D → 0 < R → Real.log X ^ E ≤ (D : ℝ) → (D : ℝ) ≤ U →
          (D : ℝ) * R ^ 2 ≤ V →
          R ^ 2 ≤ D → X < 2 * j →
          (∑ d ∈ Ico D (2 * D), ∑ r ∈ Ico R (2 * R), g d r)
            ≤ C * X / Real.log X ^ S := by
  sorry

/-- LEAF: secondary-dominant boxes, lower half of the shift range. This is the box
estimate when the primary dyadic modulus is below the secondary dyadic modulus
squared, D < R ^ 2, and the endpoint increment lies in the lower half of its range,
2 * j ≤ X. One restricted box estimate, strictly easier than the full target. -/
theorem leaf_977_typeII_large_boxes_secondary_dom_lo (S : ℕ) :
    let E := 16 * (S + 5000)
    ∀ ε : ℝ, 0 < ε → ε ≤ 1 / 100 →
    ∃ A₀ : ℕ, ∀ A B : ℕ, A₀ ≤ A → A ≤ B → ∀ W : ℤ, 0 < W →
      ∃ C : ℝ, 0 ≤ C ∧ ∃ N₀ : ℕ, ∀ N Q X : ℕ, N₀ ≤ N →
        1 ≤ Q → (Q : ℝ) ≤ Real.log N ^ B →
        N ≤ 3 * Q * (X + 1) → 3 * Q * X ≤ N + 3 * Q →
        let K := (Q : ℤ) * W
        ∀ b : ℤ, 0 ≤ b → b < K → IsCoprime b K →
        ∀ α : ℝ, FreqAdapted false α W N A B Q → ∀ j ≤ X,
        ∀ M : ℝ, ((K : ℝ) * X) ^ (1 / 2 : ℝ) ≤ M → M ≤ (X : ℝ) ^ (2 / 3 + ε ^ 2) →
        ∀ (a β : ℕ → ℝ),
          (∀ m, |a m| ≤ ((Nat.divisors m).card : ℝ) ^ 2 * (1 + Real.log m)) →
          (∀ n, |β n| ≤ ((Nat.divisors n).card : ℝ) ^ 2 * (1 + Real.log n)) →
          (∀ m, a m ≠ 0 → M / 2 ≤ (m : ℝ) ∧ (m : ℝ) < 2 * M) →
        let U := (X : ℝ) ^ (1 - ε ^ 2) / M
        let V := M * (X : ℝ) ^ (-ε ^ 2)
        let g := fun d r : ℕ =>
          if IsCoprime (d : ℤ) K ∧ IsCoprime (r : ℤ) K ∧ Nat.Coprime d r then
            ‖∑ m ∈ Icc 1 ((K * ((X + j : ℕ) : ℤ) - 1).toNat),
                ∑ n ∈ Icc 1 (((K * ((X + j : ℕ) : ℤ) - 1).toNat) / m),
                  ((↑(a m * β n) : ℂ)) *
                    (if K * (X : ℤ) ≤ ((m * n : ℕ) : ℤ) ∧
                        ((m * n : ℕ) : ℤ) < K * ((X + j : ℕ) : ℤ) ∧
                        ((m * n : ℕ) : ℤ) ≡ b [ZMOD K] ∧
                        ((d * r : ℕ) : ℤ) ∣ ((m * n : ℕ) : ℤ) - 1 then
                      eC (-((Q : ℝ) * α) / (K : ℝ) * ((m * n : ℕ) : ℝ))
                    else 0)‖
          else 0
        ∀ D R : ℕ, 0 < D → 0 < R → Real.log X ^ E ≤ (D : ℝ) → (D : ℝ) ≤ U →
          (D : ℝ) * R ^ 2 ≤ V →
          D < R ^ 2 → 2 * j ≤ X →
          (∑ d ∈ Ico D (2 * D), ∑ r ∈ Ico R (2 * R), g d r)
            ≤ C * X / Real.log X ^ S := by
  sorry

/-- LEAF: secondary-dominant boxes, upper half of the shift range. This is the box
estimate when the primary dyadic modulus is below the secondary dyadic modulus
squared, D < R ^ 2, and the endpoint increment lies in the upper half of its range,
X < 2 * j. One restricted box estimate, strictly easier than the full target. -/
theorem leaf_977_typeII_large_boxes_secondary_dom_hi (S : ℕ) :
    let E := 16 * (S + 5000)
    ∀ ε : ℝ, 0 < ε → ε ≤ 1 / 100 →
    ∃ A₀ : ℕ, ∀ A B : ℕ, A₀ ≤ A → A ≤ B → ∀ W : ℤ, 0 < W →
      ∃ C : ℝ, 0 ≤ C ∧ ∃ N₀ : ℕ, ∀ N Q X : ℕ, N₀ ≤ N →
        1 ≤ Q → (Q : ℝ) ≤ Real.log N ^ B →
        N ≤ 3 * Q * (X + 1) → 3 * Q * X ≤ N + 3 * Q →
        let K := (Q : ℤ) * W
        ∀ b : ℤ, 0 ≤ b → b < K → IsCoprime b K →
        ∀ α : ℝ, FreqAdapted false α W N A B Q → ∀ j ≤ X,
        ∀ M : ℝ, ((K : ℝ) * X) ^ (1 / 2 : ℝ) ≤ M → M ≤ (X : ℝ) ^ (2 / 3 + ε ^ 2) →
        ∀ (a β : ℕ → ℝ),
          (∀ m, |a m| ≤ ((Nat.divisors m).card : ℝ) ^ 2 * (1 + Real.log m)) →
          (∀ n, |β n| ≤ ((Nat.divisors n).card : ℝ) ^ 2 * (1 + Real.log n)) →
          (∀ m, a m ≠ 0 → M / 2 ≤ (m : ℝ) ∧ (m : ℝ) < 2 * M) →
        let U := (X : ℝ) ^ (1 - ε ^ 2) / M
        let V := M * (X : ℝ) ^ (-ε ^ 2)
        let g := fun d r : ℕ =>
          if IsCoprime (d : ℤ) K ∧ IsCoprime (r : ℤ) K ∧ Nat.Coprime d r then
            ‖∑ m ∈ Icc 1 ((K * ((X + j : ℕ) : ℤ) - 1).toNat),
                ∑ n ∈ Icc 1 (((K * ((X + j : ℕ) : ℤ) - 1).toNat) / m),
                  ((↑(a m * β n) : ℂ)) *
                    (if K * (X : ℤ) ≤ ((m * n : ℕ) : ℤ) ∧
                        ((m * n : ℕ) : ℤ) < K * ((X + j : ℕ) : ℤ) ∧
                        ((m * n : ℕ) : ℤ) ≡ b [ZMOD K] ∧
                        ((d * r : ℕ) : ℤ) ∣ ((m * n : ℕ) : ℤ) - 1 then
                      eC (-((Q : ℝ) * α) / (K : ℝ) * ((m * n : ℕ) : ℝ))
                    else 0)‖
          else 0
        ∀ D R : ℕ, 0 < D → 0 < R → Real.log X ^ E ≤ (D : ℝ) → (D : ℝ) ≤ U →
          (D : ℝ) * R ^ 2 ≤ V →
          D < R ^ 2 → X < 2 * j →
          (∑ d ∈ Ico D (2 * D), ∑ r ∈ Ico R (2 * R), g d r)
            ≤ C * X / Real.log X ^ S := by
  sorry

/-- Raising the implicit constant to a larger one keeps the bound, including the
degenerate cases S = 0 and Real.log X = 0 where the logarithm power vanishes and
division by zero yields 0 in Lean. -/
private theorem typeII_large_const_bound (Cb C X : ℝ) (S : ℕ) (hCbC : Cb ≤ C) (hx : 0 ≤ X)
    (hLX : 0 ≤ Real.log X) :
    Cb * X / Real.log X ^ S ≤ C * X / Real.log X ^ S := by
  rcases Nat.eq_zero_or_pos S with rfl | hS
  · rw [pow_zero, div_one, div_one]
    exact mul_le_mul_of_nonneg_right hCbC hx
  · by_cases hL : Real.log X = 0
    · rw [hL, zero_pow (Nat.pos_iff_ne_zero.mp hS), div_zero, div_zero]
    · have hLpos : 0 < Real.log X := lt_of_le_of_ne hLX (Ne.symm hL)
      have hLp := pow_pos hLpos S
      rw [div_le_div_iff_of_pos_right hLp]
      exact mul_le_mul_of_nonneg_right hCbC hx

/-- Assembly. The statement is the text of the large primary box estimate, with
the private parent formulas written out inline as above and nothing else changed,
proved from the four restricted box estimates by splitting on the relative size
of the two dyadic box scales and on the half of the shift range. -/
theorem leaf_977_typeII_large_boxes_split (S : ℕ) :
    let E := 16 * (S + 5000)
    ∀ ε : ℝ, 0 < ε → ε ≤ 1 / 100 →
    ∃ A₀ : ℕ, ∀ A B : ℕ, A₀ ≤ A → A ≤ B → ∀ W : ℤ, 0 < W →
      ∃ C : ℝ, 0 ≤ C ∧ ∃ N₀ : ℕ, ∀ N Q X : ℕ, N₀ ≤ N →
        1 ≤ Q → (Q : ℝ) ≤ Real.log N ^ B →
        N ≤ 3 * Q * (X + 1) → 3 * Q * X ≤ N + 3 * Q →
        let K := (Q : ℤ) * W
        ∀ b : ℤ, 0 ≤ b → b < K → IsCoprime b K →
        ∀ α : ℝ, FreqAdapted false α W N A B Q → ∀ j ≤ X,
        ∀ M : ℝ, ((K : ℝ) * X) ^ (1 / 2 : ℝ) ≤ M → M ≤ (X : ℝ) ^ (2 / 3 + ε ^ 2) →
        ∀ (a β : ℕ → ℝ),
          (∀ m, |a m| ≤ ((Nat.divisors m).card : ℝ) ^ 2 * (1 + Real.log m)) →
          (∀ n, |β n| ≤ ((Nat.divisors n).card : ℝ) ^ 2 * (1 + Real.log n)) →
          (∀ m, a m ≠ 0 → M / 2 ≤ (m : ℝ) ∧ (m : ℝ) < 2 * M) →
        let U := (X : ℝ) ^ (1 - ε ^ 2) / M
        let V := M * (X : ℝ) ^ (-ε ^ 2)
        let g := fun d r : ℕ =>
          if IsCoprime (d : ℤ) K ∧ IsCoprime (r : ℤ) K ∧ Nat.Coprime d r then
            ‖∑ m ∈ Icc 1 ((K * ((X + j : ℕ) : ℤ) - 1).toNat),
                ∑ n ∈ Icc 1 (((K * ((X + j : ℕ) : ℤ) - 1).toNat) / m),
                  ((↑(a m * β n) : ℂ)) *
                    (if K * (X : ℤ) ≤ ((m * n : ℕ) : ℤ) ∧
                        ((m * n : ℕ) : ℤ) < K * ((X + j : ℕ) : ℤ) ∧
                        ((m * n : ℕ) : ℤ) ≡ b [ZMOD K] ∧
                        ((d * r : ℕ) : ℤ) ∣ ((m * n : ℕ) : ℤ) - 1 then
                      eC (-((Q : ℝ) * α) / (K : ℝ) * ((m * n : ℕ) : ℝ))
                    else 0)‖
          else 0
        ∀ D R : ℕ, 0 < D → 0 < R → Real.log X ^ E ≤ (D : ℝ) → (D : ℝ) ≤ U →
          (D : ℝ) * R ^ 2 ≤ V →
          (∑ d ∈ Ico D (2 * D), ∑ r ∈ Ico R (2 * R), g d r)
            ≤ C * X / Real.log X ^ S := by
  dsimp only
  intro ε hε hε'
  have hl1 := leaf_977_typeII_large_boxes_primary_dom_lo S
  have hl2 := leaf_977_typeII_large_boxes_primary_dom_hi S
  have hl3 := leaf_977_typeII_large_boxes_secondary_dom_lo S
  have hl4 := leaf_977_typeII_large_boxes_secondary_dom_hi S
  dsimp only at hl1 hl2 hl3 hl4
  obtain ⟨A₁, hA₁⟩ := hl1 ε hε hε'
  obtain ⟨A₂, hA₂⟩ := hl2 ε hε hε'
  obtain ⟨A₃, hA₃⟩ := hl3 ε hε hε'
  obtain ⟨A₄, hA₄⟩ := hl4 ε hε hε'
  refine ⟨max (max A₁ A₂) (max A₃ A₄), ?_⟩
  intro A B hA hAB W hW
  have hA1 : A₁ ≤ A := le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hA)
  have hA2 : A₂ ≤ A := le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hA)
  have hA3 : A₃ ≤ A := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hA)
  have hA4 : A₄ ≤ A := le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hA)
  obtain ⟨C₁, hC₁, N₁, hN₁⟩ := hA₁ A B hA1 hAB W hW
  obtain ⟨C₂, hC₂, N₂, hN₂⟩ := hA₂ A B hA2 hAB W hW
  obtain ⟨C₃, hC₃, N₃, hN₃⟩ := hA₃ A B hA3 hAB W hW
  obtain ⟨C₄, hC₄, N₄, hN₄⟩ := hA₄ A B hA4 hAB W hW
  refine ⟨C₁ + C₂ + C₃ + C₄, add_nonneg (add_nonneg (add_nonneg hC₁ hC₂) hC₃) hC₄,
    max (max N₁ N₂) (max N₃ N₄), ?_⟩
  intro N Q X hN hQ hQlog hNle hXhi
  have hN1 : N₁ ≤ N := le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hN)
  have hN2 : N₂ ≤ N := le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hN)
  have hN3 : N₃ ≤ N := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hN)
  have hN4 : N₄ ≤ N := le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hN)
  have hn1 := hN₁ N Q X hN1 hQ hQlog hNle hXhi
  have hn2 := hN₂ N Q X hN2 hQ hQlog hNle hXhi
  have hn3 := hN₃ N Q X hN3 hQ hQlog hNle hXhi
  have hn4 := hN₄ N Q X hN4 hQ hQlog hNle hXhi
  intro b hb hbK hcop α hα j hj M hM1 hM2 a β ha hβ haM
  have h1 := hn1 b hb hbK hcop α hα j hj M hM1 hM2 a β ha hβ haM
  have h2 := hn2 b hb hbK hcop α hα j hj M hM1 hM2 a β ha hβ haM
  have h3 := hn3 b hb hbK hcop α hα j hj M hM1 hM2 a β ha hβ haM
  have h4 := hn4 b hb hbK hcop α hα j hj M hM1 hM2 a β ha hβ haM
  intro D R hD hR hE hDU hDR
  have hX0 : (0 : ℝ) ≤ (X : ℝ) := Nat.cast_nonneg X
  have hLX : (0 : ℝ) ≤ Real.log (X : ℝ) := Real.log_natCast_nonneg X
  have hC1 : C₁ ≤ C₁ + C₂ + C₃ + C₄ := by linarith [hC₂, hC₃, hC₄]
  have hC2 : C₂ ≤ C₁ + C₂ + C₃ + C₄ := by linarith [hC₁, hC₃, hC₄]
  have hC3 : C₃ ≤ C₁ + C₂ + C₃ + C₄ := by linarith [hC₁, hC₂, hC₄]
  have hC4 : C₄ ≤ C₁ + C₂ + C₃ + C₄ := by linarith [hC₁, hC₂, hC₃]
  by_cases hRD : R ^ 2 ≤ D
  · by_cases hj2 : 2 * j ≤ X
    · exact (h1 D R hD hR hE hDU hDR hRD hj2).trans
        (typeII_large_const_bound C₁ (C₁ + C₂ + C₃ + C₄) (X : ℝ) S hC1 hX0 hLX)
    · have hj2' : X < 2 * j := lt_of_not_ge hj2
      exact (h2 D R hD hR hE hDU hDR hRD hj2').trans
        (typeII_large_const_bound C₂ (C₁ + C₂ + C₃ + C₄) (X : ℝ) S hC2 hX0 hLX)
  · have hRD' : D < R ^ 2 := lt_of_not_ge hRD
    by_cases hj2 : 2 * j ≤ X
    · exact (h3 D R hD hR hE hDU hDR hRD' hj2).trans
        (typeII_large_const_bound C₃ (C₁ + C₂ + C₃ + C₄) (X : ℝ) S hC3 hX0 hLX)
    · have hj2' : X < 2 * j := lt_of_not_ge hj2
      exact (h4 D R hD hR hE hDU hDR hRD' hj2').trans
        (typeII_large_const_bound C₄ (C₁ + C₂ + C₃ + C₄) (X : ℝ) S hC4 hX0 hLX)

end LeanLab.Teravainen2016.P06
