/-
Split of the small primary box estimate of the P06 module into its two
consecutive sub-boxes. The dyadic primary modulus box is parted at its midpoint
`D + D / 2` into a lower half and an upper half. The two leaves keep the outer
quantifier prefix of the target so the assembly can take the maximum cutoff
and the sum of the two constants. Nothing is redefined and no existing file is
changed.
-/
import LeanLab.Teravainen2016.SPLIT_leaf_977_typeII_modulus_boxes

open Finset ArithmeticFunction
open scoped Classical ArithmeticFunction.Moebius ArithmeticFunction.zeta

namespace LeanLab.Teravainen2016.P06

/-- LEAF: lower half of the dyadic primary modulus box. This is the contribution
of the moduli `d` in `Ico D (D + D / 2)` to the small primary box estimate with
secondary modulus one: the filtered product norms summed over the first half of
the dyadic box are bounded by C times X over log X to the S. One estimate,
strictly easier than the full box sum. -/
theorem leaf_977_typeII_small_boxes_lower (S : ℕ) :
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
          (∑ d ∈ Ico D (D + D / 2), g d 1) ≤ C * X / Real.log X ^ S := by
  sorry

/-- LEAF: upper half of the dyadic primary modulus box. This is the contribution
of the moduli `d` in `Ico (D + D / 2) (2 * D)` to the small primary box estimate
with secondary modulus one: the filtered product norms summed over the second
half of the dyadic box are bounded by C times X over log X to the S. One
estimate, strictly easier than the full box sum. -/
theorem leaf_977_typeII_small_boxes_upper (S : ℕ) :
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
          (∑ d ∈ Ico (D + D / 2) (2 * D), g d 1) ≤ C * X / Real.log X ^ S := by
  sorry

/-- Assembly. This is the statement of the target theorem with the private
parent formulas written out inline, proved from the two sub-box leaves by
splitting the dyadic box at its midpoint and taking the maximum cutoff and the
sum of the two constants. -/
theorem leaf_977_typeII_small_boxes_split (S : ℕ) :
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
  dsimp only
  intro ε hε hε'
  have h1 := leaf_977_typeII_small_boxes_lower S
  have h2 := leaf_977_typeII_small_boxes_upper S
  dsimp only at h1 h2
  obtain ⟨A₁, hA₁⟩ := h1 ε hε hε'
  obtain ⟨A₂, hA₂⟩ := h2 ε hε hε'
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
  have hb1 := hN₁ N Q X hN1 hQ hQlog hNle hXhi
  have hb2 := hN₂ N Q X hN2 hQ hQlog hNle hXhi
  intro b hb hbK hcop α hα j hj M hM1 hM2 a β ha hβ haM
  have hD1 := hb1 b hb hbK hcop α hα j hj M hM1 hM2 a β ha hβ haM
  have hD2 := hb2 b hb hbK hcop α hα j hj M hM1 hM2 a β ha hβ haM
  intro D hD hDlt hDU hDV
  have hlow := hD1 D hD hDlt hDU hDV
  have hupp := hD2 D hD hDlt hDU hDV
  let K : ℤ := (Q : ℤ) * W
  let g : ℕ → ℕ → ℝ := fun d r : ℕ =>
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
  have h1le : D ≤ D + D / 2 := Nat.le_add_right D (D / 2)
  have h2le : D + D / 2 ≤ 2 * D := by
    have hdiv : D / 2 ≤ D := Nat.div_le_self D 2
    calc
      D + D / 2 ≤ D + D := Nat.add_le_add_left hdiv D
      _ = 2 * D := by omega
  have hdisj : Disjoint (Finset.Ico D (D + D / 2)) (Finset.Ico (D + D / 2) (2 * D)) :=
    Finset.Ico_disjoint_Ico_consecutive D (D + D / 2) (2 * D)
  have hunion : Finset.Ico D (D + D / 2) ∪ Finset.Ico (D + D / 2) (2 * D) =
      Finset.Ico D (2 * D) :=
    Finset.Ico_union_Ico_eq_Ico h1le h2le
  have hsplit : (∑ d ∈ Finset.Ico D (2 * D), g d 1) =
      (∑ d ∈ Finset.Ico D (D + D / 2), g d 1) +
        (∑ d ∈ Finset.Ico (D + D / 2) (2 * D), g d 1) := by
    rw [← hunion, Finset.sum_union hdisj]
  calc
    (∑ d ∈ Ico D (2 * D), g d 1)
        = (∑ d ∈ Ico D (D + D / 2), g d 1) +
            (∑ d ∈ Ico (D + D / 2) (2 * D), g d 1) := hsplit
    _ ≤ C₁ * X / Real.log X ^ S + C₂ * X / Real.log X ^ S := add_le_add hlow hupp
    _ = (C₁ + C₂) * X / Real.log X ^ S := by
      rw [← add_div]
      ring

end LeanLab.Teravainen2016.P06
