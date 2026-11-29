/-
P0069 Baker Harman Pintz 1997, pages 12 and 48, read from papers/P0069-original.pdf.
Burst burst-20261129, unit S2-05 on the LEAF kept52_lemma33_block of
Prep1122KeptWellspacedSplit52.lean.

That LEAF is Lemma 33 on page 48 for one product LMN on one block of length T2, for
(beta1, beta2) in R, P1 or P2. The paper proves the three regions by three applications of
Theorem 4, and the third is the second after a change of variable. This file splits it once
into two LEAFs, each one application of Theorem 4 as the paper cites it:
1. kept52_lemma33_R, HARD, CONDITIONAL on Theorem 4: "for (beta1, beta2) in R we apply
   Theorem 4 with N^2 L, LM, M, T2 in place of M, N, L, T". Only M needs (3.2).
2. kept52_lemma33_P1, HARD, CONDITIONAL on Theorem 4: "for P1 with M^2 N, L^2, N". Only N needs
   (3.2), and the exponents enter only through |4 beta1 + 3 beta2 - 2| and the range of beta2.
kept52_lemma33_block_of_leaves has the exact statement of kept52_lemma33_block and is PROVED
from them: R and P1 directly, and P2 from the P1 LEAF by the paper's change of variable
beta1 to 1 - beta1 - beta2, which swaps the roles of L and M.

New file, no new definition, no existing statement changed. AI wrote the Lean code.
Goldbach is open.
-/
import LeanLab.BHP1997.Prep1122KeptWellspacedSplit52

namespace LeanLab.BHP1997.DecompC165d
open Classical Complex Decomp132 DecompC165b
open MeasureTheory

/-- LEAF: P0069 page 48, proof of Lemma 33, the region R: "for (beta1, beta2) in R we apply
Theorem 4 with N^2 L, LM, M, T2 in place of M, N, L, T. Thus (3.5) holds with X = Y^2", ending
"||LMN||_2^2 << Y L^-A if t is in [T, T + T2]", for the principal character. Here
alpha1 = (1 + beta2 - beta1)/2 and alpha2 = (1 - beta2)/2; (3.6) follows from (5.14) and (3.7)
from beta1 <= c2, for theta just below 1/2 + theta2/4. The polynomial in the place of L of
Theorem 4 is M, so only M needs (3.2). CONDITIONAL on Theorem 4. HARD. -/
theorem kept52_lemma33_R (h4 : Thm4.Theorem4Paper) {ε : ℝ} (hε : 0 < ε)
    (hε8 : ε ≤ 1 / 10 ^ 8) :
    ∀ B c₁ c₂ : ℝ, 0 < c₁ → c₁ < c₂ → ∀ K : ℝ → ℝ, ∀ A : ℝ, 0 < A → ∃ C : ℝ,
      ∀ x : ℝ, C ≤ x → ∀ q : ℕ, 1 ≤ q → q ≤ sieveQ ε x →
      ∀ a b : ℝ, a ≤ b → b - a ≤ x ^ (11 / 20 + ε) / (q * sieveQ ε x) →
      ∀ S : Finset ℝ, (∀ t ∈ S, a ≤ t ∧ t ≤ b) →
        (∀ t ∈ S, ∀ t' ∈ S, t ≠ t' → 1 ≤ |t - t'|) →
      ∀ β₁ β₂ : ℝ, β₂ ≤ β₁ → (1+7*(2*(1/16-1/10^5)))/15-ε ≤ β₂ →
        2*β₂-(2*(1/16-1/10^5))+ε ≤ β₁ → β₁ ≤ (36*(2*(1/16-1/10^5))-2)/11-ε →
      ∀ eL eM eN : ℕ → ℂ, Thm4.CoeffBound eL B → Thm4.CoeffBound eM B →
        Thm4.CoeffBound eN B →
        (∀ A' : ℝ, 0 < A' → ∀ t ∈ S,
          ‖Thm4.dirPoly eM c₁ c₂ ((x ^ (11 / 20 + ε)) ^ β₁) (1 : DirichletCharacter ℂ q)
              (Thm4.half t)‖ ≤
            K A' * ((x ^ (11 / 20 + ε)) ^ β₁) ^ (1 / 2 : ℝ) * Real.log x ^ (-A')) →
        ∑ t ∈ S, ‖Thm4.dirPoly eL c₁ c₂ ((x ^ (11 / 20 + ε)) ^ (1 - β₁ - β₂))
              (1 : DirichletCharacter ℂ q) (Thm4.half t) *
            Thm4.dirPoly eM c₁ c₂ ((x ^ (11 / 20 + ε)) ^ β₁) (1 : DirichletCharacter ℂ q)
              (Thm4.half t) *
            Thm4.dirPoly eN c₁ c₂ ((x ^ (11 / 20 + ε)) ^ β₂) (1 : DirichletCharacter ℂ q)
              (Thm4.half t)‖ ^ 2 ≤
          C * x ^ (11 / 20 + ε) * Real.log x ^ (-A) := by
  sorry

/-- LEAF: P0069 page 48, proof of Lemma 33, the region P1: "to get P1 we use M^2 N, L^2, N in
place of M, N, L", with X = Y^2 and T2 in place of T, for the principal character. Here
alpha1 = (2 beta1 + beta2)/2 and alpha2 = 1 - beta1 - beta2, so (3.6) is the P1 inequality
|4 beta1 + 3 beta2 - 2| <= theta2 - eps and (3.7) follows from beta2 <= c2. The polynomial in
the place of L of Theorem 4 is N, so only N needs (3.2). The hypotheses keep beta1 and
1 - beta1 - beta2 between 29/100 and 1/2. CONDITIONAL on Theorem 4. HARD. -/
theorem kept52_lemma33_P1 (h4 : Thm4.Theorem4Paper) {ε : ℝ} (hε : 0 < ε)
    (hε8 : ε ≤ 1 / 10 ^ 8) :
    ∀ B c₁ c₂ : ℝ, 0 < c₁ → c₁ < c₂ → ∀ K : ℝ → ℝ, ∀ A : ℝ, 0 < A → ∃ C : ℝ,
      ∀ x : ℝ, C ≤ x → ∀ q : ℕ, 1 ≤ q → q ≤ sieveQ ε x →
      ∀ a b : ℝ, a ≤ b → b - a ≤ x ^ (11 / 20 + ε) / (q * sieveQ ε x) →
      ∀ S : Finset ℝ, (∀ t ∈ S, a ≤ t ∧ t ≤ b) →
        (∀ t ∈ S, ∀ t' ∈ S, t ≠ t' → 1 ≤ |t - t'|) →
      ∀ β₁ β₂ : ℝ, (1+7*(2*(1/16-1/10^5)))/15-ε ≤ β₂ →
        β₂ ≤ (36*(2*(1/16-1/10^5))-2)/11-ε →
        |4*β₁+3*β₂-2| ≤ 2*(1/16-1/10^5)-ε →
      ∀ eL eM eN : ℕ → ℂ, Thm4.CoeffBound eL B → Thm4.CoeffBound eM B →
        Thm4.CoeffBound eN B →
        (∀ A' : ℝ, 0 < A' → ∀ t ∈ S,
          ‖Thm4.dirPoly eN c₁ c₂ ((x ^ (11 / 20 + ε)) ^ β₂) (1 : DirichletCharacter ℂ q)
              (Thm4.half t)‖ ≤
            K A' * ((x ^ (11 / 20 + ε)) ^ β₂) ^ (1 / 2 : ℝ) * Real.log x ^ (-A')) →
        ∑ t ∈ S, ‖Thm4.dirPoly eL c₁ c₂ ((x ^ (11 / 20 + ε)) ^ (1 - β₁ - β₂))
              (1 : DirichletCharacter ℂ q) (Thm4.half t) *
            Thm4.dirPoly eM c₁ c₂ ((x ^ (11 / 20 + ε)) ^ β₁) (1 : DirichletCharacter ℂ q)
              (Thm4.half t) *
            Thm4.dirPoly eN c₁ c₂ ((x ^ (11 / 20 + ε)) ^ β₂) (1 : DirichletCharacter ℂ q)
              (Thm4.half t)‖ ^ 2 ≤
          C * x ^ (11 / 20 + ε) * Real.log x ^ (-A) := by
  sorry

/-- P0069 page 48, Lemma 33 on one block: the exact statement of the LEAF kept52_lemma33_block
of Prep1122KeptWellspacedSplit52, from the LEAFs kept52_lemma33_R and kept52_lemma33_P1. The
three alternatives of upperPairRegion are taken in turn: R by the first LEAF, P1 by the second,
and P2 by the second after the paper's change of variable beta1 to 1 - beta1 - beta2, which
swaps L and M and turns |4 beta1 + beta2 - 2| into |4 beta1' + 3 beta2 - 2|. PROVED from those
LEAFs, so CONDITIONAL on them and on the cited Theorem 4. -/
theorem kept52_lemma33_block_of_leaves (h4 : Thm4.Theorem4Paper) {ε : ℝ} (hε : 0 < ε)
    (hε8 : ε ≤ 1 / 10 ^ 8) :
    ∀ B c₁ c₂ : ℝ, 0 < c₁ → c₁ < c₂ → ∀ K : ℝ → ℝ, ∀ A : ℝ, 0 < A → ∃ C : ℝ,
      ∀ x : ℝ, C ≤ x → ∀ q : ℕ, 1 ≤ q → q ≤ sieveQ ε x →
      ∀ a b : ℝ, a ≤ b → b - a ≤ x ^ (11 / 20 + ε) / (q * sieveQ ε x) →
      ∀ S : Finset ℝ, (∀ t ∈ S, a ≤ t ∧ t ≤ b) →
        (∀ t ∈ S, ∀ t' ∈ S, t ≠ t' → 1 ≤ |t - t'|) →
      ∀ β₁ β₂ : ℝ, upperPairRegion ε β₁ β₂ →
      ∀ eL eM eN : ℕ → ℂ, Thm4.CoeffBound eL B → Thm4.CoeffBound eM B →
        Thm4.CoeffBound eN B →
        (∀ A' : ℝ, 0 < A' → ∀ t ∈ S,
          ‖Thm4.dirPoly eM c₁ c₂ ((x ^ (11 / 20 + ε)) ^ β₁) (1 : DirichletCharacter ℂ q)
              (Thm4.half t)‖ ≤
            K A' * ((x ^ (11 / 20 + ε)) ^ β₁) ^ (1 / 2 : ℝ) * Real.log x ^ (-A')) →
        (∀ A' : ℝ, 0 < A' → ∀ t ∈ S,
          ‖Thm4.dirPoly eN c₁ c₂ ((x ^ (11 / 20 + ε)) ^ β₂) (1 : DirichletCharacter ℂ q)
              (Thm4.half t)‖ ≤
            K A' * ((x ^ (11 / 20 + ε)) ^ β₂) ^ (1 / 2 : ℝ) * Real.log x ^ (-A')) →
        ∑ t ∈ S, ‖Thm4.dirPoly eL c₁ c₂ ((x ^ (11 / 20 + ε)) ^ (1 - β₁ - β₂))
              (1 : DirichletCharacter ℂ q) (Thm4.half t) *
            Thm4.dirPoly eM c₁ c₂ ((x ^ (11 / 20 + ε)) ^ β₁) (1 : DirichletCharacter ℂ q)
              (Thm4.half t) *
            Thm4.dirPoly eN c₁ c₂ ((x ^ (11 / 20 + ε)) ^ β₂) (1 : DirichletCharacter ℂ q)
              (Thm4.half t)‖ ^ 2 ≤
          C * x ^ (11 / 20 + ε) * Real.log x ^ (-A) := by
  intro B c₁ c₂ hc₁ hc₂ K A hA
  obtain ⟨CR, hR⟩ := kept52_lemma33_R h4 hε hε8 B c₁ c₂ hc₁ hc₂ K A hA
  obtain ⟨CP, hP⟩ := kept52_lemma33_P1 h4 hε hε8 B c₁ c₂ hc₁ hc₂ K A hA
  refine ⟨max (max CR CP) 1, ?_⟩
  intro x hx q hq hqQ a b hab hlen S hS hsp β₁ β₂ hreg eL eM eN hL hM hN h32M h32N
  have hxR : CR ≤ x := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hx
  have hxP : CP ≤ x := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hx
  have hx1 : (1 : ℝ) ≤ x := le_trans (le_max_right _ _) hx
  have hpos : 0 ≤ x ^ (11 / 20 + ε) * Real.log x ^ (-A) :=
    mul_nonneg (Real.rpow_nonneg (by linarith) _) (Real.rpow_nonneg (Real.log_nonneg hx1) _)
  have hmono : ∀ C' : ℝ, C' ≤ max (max CR CP) 1 →
      C' * x ^ (11 / 20 + ε) * Real.log x ^ (-A) ≤
        max (max CR CP) 1 * x ^ (11 / 20 + ε) * Real.log x ^ (-A) := by
    intro C' hC'
    have := mul_le_mul_of_nonneg_right hC' hpos
    linarith
  have hCR : CR ≤ max (max CR CP) 1 := le_trans (le_max_left _ _) (le_max_left _ _)
  have hCP : CP ≤ max (max CR CP) 1 := le_trans (le_max_right _ _) (le_max_left _ _)
  obtain ⟨hnm, hm, hn1, hn2, hcase⟩ := hreg
  rcases hcase with ⟨h1, h2⟩ | h | h
  · exact le_trans (hR x hxR q hq hqQ a b hab hlen S hS hsp β₁ β₂ hnm hn1 h1 h2
      eL eM eN hL hM hN h32M) (hmono CR hCR)
  · exact le_trans (hP x hxP q hq hqQ a b hab hlen S hS hsp β₁ β₂ hn1 hn2 h
      eL eM eN hL hM hN h32N) (hmono CP hCP)
  · have habs : |4*(1 - β₁ - β₂)+3*β₂-2| ≤ 2*(1/16-1/10^5)-ε := by
      have e : 4*(1 - β₁ - β₂)+3*β₂-2 = -(4*β₁+β₂-2) := by ring
      rw [e, abs_neg]
      exact h
    have key := hP x hxP q hq hqQ a b hab hlen S hS hsp (1 - β₁ - β₂) β₂ hn1 hn2 habs
      eM eL eN hM hL hN h32N
    have e : 1 - (1 - β₁ - β₂) - β₂ = β₁ := by ring
    rw [e] at key
    refine le_trans (le_of_eq ?_) (le_trans key (hmono CP hCP))
    refine Finset.sum_congr rfl (fun t _ => ?_)
    rw [mul_comm (Thm4.dirPoly eL _ _ _ _ _) (Thm4.dirPoly eM _ _ _ _ _)]

end LeanLab.BHP1997.DecompC165d
