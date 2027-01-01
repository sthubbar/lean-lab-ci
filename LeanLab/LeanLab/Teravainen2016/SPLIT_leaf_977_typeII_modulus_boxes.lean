/-
Split of the Type II modulus box estimate of the P06 module into its two
component bounds. The large primary boxes use the first bound and the small
primary boxes with secondary modulus one use the second bound. The two leaves
keep the outer quantifier prefix of the target so the assembly can take the
maximum cutoff and the sum of the two constants. The parent module keeps its
coefficient envelope and product sum private, so those formulas are written out
inline here. Nothing is redefined and no existing file is changed.
-/
import LeanLab.Teravainen2016.Recut977_P06SemilinearMinor

open Finset ArithmeticFunction
open scoped Classical ArithmeticFunction.Moebius ArithmeticFunction.zeta

namespace LeanLab.Teravainen2016.P06

/-- LEAF: large primary boxes. This is the first conjunct of the target: for every
dyadic primary box above the primary cutoff, with the two margin inequalities and
the box size condition, the double dyadic sum of the filtered product norms is
bounded by C times X over log X to the S. One estimate, strictly easier than the
conjunction in the target. -/
theorem leaf_977_typeII_large_boxes (S : ℕ) :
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
  sorry

/-- LEAF: small primary boxes. This is the second conjunct of the target: below
the primary cutoff, with secondary modulus one, the dyadic sum of the filtered
product norms is bounded by C times X over log X to the S. One estimate,
strictly easier than the conjunction in the target. -/
theorem leaf_977_typeII_small_boxes (S : ℕ) :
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
        ∀ D : ℕ, 0 < D → (D : ℝ) < Real.log X ^ E → (D : ℝ) ≤ U → (D : ℝ) ≤ V →
          (∑ d ∈ Ico D (2 * D), g d 1) ≤ C * X / Real.log X ^ S := by
  sorry

/-- Raising the implicit constant to a larger one keeps the bound, including the
degenerate cases S = 0 and Real.log X = 0 where the logarithm power vanishes
and division by zero yields 0 in Lean. -/
private theorem typeII_const_bound (Cb C X : ℝ) (S : ℕ) (hCbC : Cb ≤ C) (hx : 0 ≤ X)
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

/-- Assembly. This is the statement of the target theorem with the private
parent formulas written out inline, proved from the two leaf estimates by taking
the maximum cutoff and the sum of the two constants. -/
theorem leaf_977_typeII_modulus_boxes_split (S : ℕ) :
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
        (∀ D R : ℕ, 0 < D → 0 < R → Real.log X ^ E ≤ (D : ℝ) → (D : ℝ) ≤ U →
          (D : ℝ) * R ^ 2 ≤ V →
          (∑ d ∈ Ico D (2 * D), ∑ r ∈ Ico R (2 * R), g d r)
            ≤ C * X / Real.log X ^ S) ∧
        (∀ D : ℕ, 0 < D → (D : ℝ) < Real.log X ^ E → (D : ℝ) ≤ U → (D : ℝ) ≤ V →
          (∑ d ∈ Ico D (2 * D), g d 1) ≤ C * X / Real.log X ^ S) := by
  dsimp only
  intro ε hε hε'
  have hL := leaf_977_typeII_large_boxes S
  have hS := leaf_977_typeII_small_boxes S
  dsimp only at hL hS
  obtain ⟨A₁, hA₁⟩ := hL ε hε hε'
  obtain ⟨A₂, hA₂⟩ := hS ε hε hε'
  refine ⟨max A₁ A₂, ?_⟩
  intro A B hA hAB W hW
  have hA1 : A₁ ≤ A := le_trans (le_max_left _ _) hA
  have hA2 : A₂ ≤ A := le_trans (le_max_right _ _) hA
  obtain ⟨C₁, hC₁, N₁, hN₁⟩ := hA₁ A B hA1 hAB W hW
  obtain ⟨C₂, hC₂, N₂, hN₂⟩ := hA₂ A B hA2 hAB W hW
  refine ⟨C₁ + C₂, add_nonneg hC₁ hC₂, max N₁ N₂, ?_⟩
  intro N Q X hN hQ hQlog hNle hXhi
  have hN1 : N₁ ≤ N := le_trans (le_max_left _ _) hN
  have hN2 : N₂ ≤ N := le_trans (le_max_right _ _) hN
  have hN₁' := hN₁ N Q X hN1 hQ hQlog hNle hXhi
  have hN₂' := hN₂ N Q X hN2 hQ hQlog hNle hXhi
  intro b hb hbK hcop α hα j hj M hM1 hM2 a β ha hβ haM
  have hlarge := hN₁' b hb hbK hcop α hα j hj M hM1 hM2 a β ha hβ haM
  have hsmall := hN₂' b hb hbK hcop α hα j hj M hM1 hM2 a β ha hβ haM
  have hX0 : (0 : ℝ) ≤ (X : ℝ) := Nat.cast_nonneg X
  have hLX : (0 : ℝ) ≤ Real.log (X : ℝ) := Real.log_natCast_nonneg X
  constructor
  · intro D R hD hR hE hDU hDR
    exact (hlarge D R hD hR hE hDU hDR).trans
      (typeII_const_bound C₁ (C₁ + C₂) (X : ℝ) S (by linarith) hX0 hLX)
  · intro D hD hDlt hDU hDV
    exact (hsmall D hD hDlt hDU hDV).trans
      (typeII_const_bound C₂ (C₁ + C₂) (X : ℝ) S (by linarith) hX0 hLX)

end LeanLab.Teravainen2016.P06
