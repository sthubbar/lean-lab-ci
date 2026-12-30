/-
Split of the sealed leaf `leaf_kept_sieve` of `LeanLab.BHP1997.Fable1129M1Kept`.
The sealed statement is unchanged and the sealed declaration is neither imported nor used.
Display 5.2 has two vertical integrals, one on the negative range of `t` and one on the
positive range. The bound on the sum of the two integrals is split into its two halves:
Leaf 1 bounds the negative-range integral uniformly in the prefix cut, and Leaf 2 bounds
the positive-range integral uniformly in the prefix cut. The assembly adds the two bounds
using nonnegativity of the common right-hand factor. No existing declaration is changed.
AI wrote the Lean code. Goldbach is open.
-/
import LeanLab.BHP1997.Fable1129M1Kept

namespace LeanLab.BHP1997.Fable1129M1Kept
open Classical Complex Decomp132 DecompC165b DecompC165d LowerShortC165 DQLeaf518Split
open Lower52Add1124
open scoped BigOperators
open MeasureTheory

/-- Adding a uniform negative-range bound and a uniform positive-range bound with the
same right-hand shape gives the full display 5.2 prefix bound. -/
private theorem prefix52_of_neg_pos {ε : ℝ} {b : ℝ → ℕ → ℝ}
    (hneg : ∀ A : ℝ, 0 < A → ∃ C : ℝ, ∀ x : ℝ, C ≤ x → ∀ q : ℕ, 1 ≤ q → q ≤ sieveQ ε x →
      ∀ i ∈ Finset.Icc ⌊x ^ (11 / 20 + ε)⌋₊ ⌊2 * x ^ (11 / 20 + ε)⌋₊,
      (∫ t in (-x ^ (11 / 20 + ε))..(-Real.exp (Real.log x ^ (1 / 3 : ℝ))),
          ‖∑ m ∈ (rightInterval ε x).filter (fun m => m ≤ i), (b x m : ℂ) *
              (1 : DirichletCharacter ℂ q) (m : ZMod q) / (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 2 /
            ((x ^ (11 / 20 + ε) / (q * sieveQ ε x)) ^ 2 + t ^ 2)) ≤
        C * (x ^ (11 / 20 + ε) / (x ^ (11 / 20 + ε) / (q * sieveQ ε x)) ^ 2) *
          Real.log x ^ (-A))
    (hpos : ∀ A : ℝ, 0 < A → ∃ C : ℝ, ∀ x : ℝ, C ≤ x → ∀ q : ℕ, 1 ≤ q → q ≤ sieveQ ε x →
      ∀ i ∈ Finset.Icc ⌊x ^ (11 / 20 + ε)⌋₊ ⌊2 * x ^ (11 / 20 + ε)⌋₊,
      (∫ t in (Real.exp (Real.log x ^ (1 / 3 : ℝ)))..(x ^ (11 / 20 + ε)),
          ‖∑ m ∈ (rightInterval ε x).filter (fun m => m ≤ i), (b x m : ℂ) *
              (1 : DirichletCharacter ℂ q) (m : ZMod q) / (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 2 /
            ((x ^ (11 / 20 + ε) / (q * sieveQ ε x)) ^ 2 + t ^ 2)) ≤
        C * (x ^ (11 / 20 + ε) / (x ^ (11 / 20 + ε) / (q * sieveQ ε x)) ^ 2) *
          Real.log x ^ (-A)) :
    Prefix52 ε b := by
  intro A hA
  obtain ⟨C1, hC1⟩ := hneg A hA
  obtain ⟨C2, hC2⟩ := hpos A hA
  refine ⟨max (max C1 C2) (max 1 (C1 + C2)), fun x hx q hq hqs i hi => ?_⟩
  have hxC : C1 + C2 ≤ x :=
    le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hx
  have hx1 : 1 ≤ x := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hx
  have hC1x : C1 ≤ x := le_trans (le_trans (le_max_left C1 C2) (le_max_left _ _)) hx
  have hC2x : C2 ≤ x := le_trans (le_trans (le_max_right C1 C2) (le_max_left _ _)) hx
  have e1 := hC1 x hC1x q hq hqs i hi
  have e2 := hC2 x hC2x q hq hqs i hi
  set T := x ^ (11 / 20 + ε) / (q * sieveQ ε x) with hTdef
  set K := x ^ (11 / 20 + ε) / T ^ 2 * Real.log x ^ (-A) with hK
  have hK0 : 0 ≤ K := by
    have hpow : 0 ≤ x ^ (11 / 20 + ε) := Real.rpow_nonneg (by linarith) _
    have hlog : 0 ≤ Real.log x := Real.log_nonneg hx1
    have hla : 0 ≤ Real.log x ^ (-A) := Real.rpow_nonneg hlog _
    have hden : 0 ≤ T ^ 2 := sq_nonneg T
    exact mul_nonneg (div_nonneg hpow hden) hla
  have hmulK : ∀ C : ℝ, C * (x ^ (11 / 20 + ε) / T ^ 2) * Real.log x ^ (-A) = C * K := by
    intro C; rw [hK]; ring
  rw [hmulK] at e1 e2 ⊢
  have hsum : (∫ t in (-x ^ (11 / 20 + ε))..(-Real.exp (Real.log x ^ (1 / 3 : ℝ))),
        ‖∑ m ∈ (rightInterval ε x).filter (fun m => m ≤ i), (b x m : ℂ) *
            (1 : DirichletCharacter ℂ q) (m : ZMod q) / (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 2 /
          ((x ^ (11 / 20 + ε) / (q * sieveQ ε x)) ^ 2 + t ^ 2)) +
      (∫ t in (Real.exp (Real.log x ^ (1 / 3 : ℝ)))..(x ^ (11 / 20 + ε)),
        ‖∑ m ∈ (rightInterval ε x).filter (fun m => m ≤ i), (b x m : ℂ) *
            (1 : DirichletCharacter ℂ q) (m : ZMod q) / (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 2 /
          ((x ^ (11 / 20 + ε) / (q * sieveQ ε x)) ^ 2 + t ^ 2)) ≤ (C1 + C2) * K := by
    linarith
  have hM : C1 + C2 ≤ max (max C1 C2) (max 1 (C1 + C2)) :=
    le_trans (le_max_right _ _) (le_max_right _ _)
  calc _ ≤ (C1 + C2) * K := hsum
    _ ≤ max (max C1 C2) (max 1 (C1 + C2)) * K := mul_le_mul_of_nonneg_right hM hK0

/-- LEAF: Step 1 of 2. Bound the negative-range vertical integral in display 5.2
uniformly in the prefix cut, for the coefficient `upperRough m (scaleZ ε x ^ c1)`.
This is one of the two integral halves of the sealed statement. -/
theorem leaf_kept_sieve_neg (h4 : Thm4.Theorem4Paper) (h9 : MeanValue132.Lemma9)
    {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1/10^8) :
    ∀ A : ℝ, 0 < A → ∃ C : ℝ, ∀ x : ℝ, C ≤ x → ∀ q : ℕ, 1 ≤ q → q ≤ sieveQ ε x →
      ∀ i ∈ Finset.Icc ⌊x ^ (11 / 20 + ε)⌋₊ ⌊2 * x ^ (11 / 20 + ε)⌋₊,
      (∫ t in (-x ^ (11 / 20 + ε))..(-Real.exp (Real.log x ^ (1 / 3 : ℝ))),
          ‖∑ m ∈ (rightInterval ε x).filter (fun m => m ≤ i),
              (upperRough m (scaleZ ε x ^ ((1+7*(2*(1/16-1/10^5)))/15-ε)) : ℂ) *
              (1 : DirichletCharacter ℂ q) (m : ZMod q) / (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 2 /
            ((x ^ (11 / 20 + ε) / (q * sieveQ ε x)) ^ 2 + t ^ 2)) ≤
        C * (x ^ (11 / 20 + ε) / (x ^ (11 / 20 + ε) / (q * sieveQ ε x)) ^ 2) *
          Real.log x ^ (-A) := by
  sorry

/-- LEAF: Step 2 of 2. Bound the positive-range vertical integral in display 5.2
uniformly in the prefix cut, for the coefficient `upperRough m (scaleZ ε x ^ c1)`.
This is the other integral half of the sealed statement. -/
theorem leaf_kept_sieve_pos (h4 : Thm4.Theorem4Paper) (h9 : MeanValue132.Lemma9)
    {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1/10^8) :
    ∀ A : ℝ, 0 < A → ∃ C : ℝ, ∀ x : ℝ, C ≤ x → ∀ q : ℕ, 1 ≤ q → q ≤ sieveQ ε x →
      ∀ i ∈ Finset.Icc ⌊x ^ (11 / 20 + ε)⌋₊ ⌊2 * x ^ (11 / 20 + ε)⌋₊,
      (∫ t in (Real.exp (Real.log x ^ (1 / 3 : ℝ)))..(x ^ (11 / 20 + ε)),
          ‖∑ m ∈ (rightInterval ε x).filter (fun m => m ≤ i),
              (upperRough m (scaleZ ε x ^ ((1+7*(2*(1/16-1/10^5)))/15-ε)) : ℂ) *
              (1 : DirichletCharacter ℂ q) (m : ZMod q) / (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 2 /
            ((x ^ (11 / 20 + ε) / (q * sieveQ ε x)) ^ 2 + t ^ 2)) ≤
        C * (x ^ (11 / 20 + ε) / (x ^ (11 / 20 + ε) / (q * sieveQ ε x)) ^ 2) *
          Real.log x ^ (-A) := by
  sorry

/-- Assemble the two integral halves of display 5.2 into the sealed prefix bound. -/
theorem leaf_kept_sieve_split (h4 : Thm4.Theorem4Paper) (h9 : MeanValue132.Lemma9)
    {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1/10^8) :
    Prefix52 ε (fun x m => upperRough m (scaleZ ε x ^ ((1+7*(2*(1/16-1/10^5)))/15-ε))) := by
  exact prefix52_of_neg_pos
    (b := fun x m => upperRough m (scaleZ ε x ^ ((1+7*(2*(1/16-1/10^5)))/15-ε)))
    (leaf_kept_sieve_neg h4 h9 hε hε8)
    (leaf_kept_sieve_pos h4 h9 hε hε8)

end LeanLab.BHP1997.Fable1129M1Kept
