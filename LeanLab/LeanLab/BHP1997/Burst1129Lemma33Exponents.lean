/-
P0069 Baker Harman Pintz 1997, pages 12 and 48, read from papers/P0069-original.pdf, page 48
rendered and compared.
Burst burst-20261129, unit S2-05, support for the LEAFs kept52_lemma33_R_centred and
kept52_lemma33_P1_centred of Burst1129Lemma33ShiftSplit.lean.

The proof of Lemma 33 on page 48 says "(3.7) follows from beta1 <= c2, and (3.6) follows from
(5.14)" for the region R, and "(3.6) becomes |4 beta1 + 3 beta2 - 2| <= theta2 - eps and (3.7)
becomes beta2 <= c2" for P1, with theta = 1/2 + theta2/4. The Lean Theorem 4, Thm4.Theorem4,
has strict inequalities with its own eps' and needs q T = X^(1 - theta) with room for the block
length, so theta has to sit a little below 1/2 + theta2/4. This file fixes
theta = 1/2 + theta2/4 - eps/16 and eps' = eps/16 and proves every exponent condition of
Theorem 4 for both regions. All PROVED, no sorry.

New file, no new definition, no existing statement changed. AI wrote the Lean code.
Goldbach is open.
-/
import LeanLab.BHP1997.Thm4Statement

namespace LeanLab.BHP1997.DecompC165d

/-- P0069 page 48, proof of Lemma 33, the choice of theta: with theta2 = 2(1/16 - 1/10^5) and
theta = 1/2 + theta2/4 - eps/16, the range 1/2 + eps' < theta < 7/12 of Theorem 4 holds for
eps' = eps/16, and 2(1 - theta) exceeds 1 - theta2/2 by eps/8, the room that lets
X^(1 - theta) = Y^(2(1 - theta)) dominate q T2 = Y / Q. PROVED. -/
theorem lemma33_theta_range {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1 / 10 ^ 8) :
    1 / 2 + ε / 16 < 1 / 2 + 2 * (1 / 16 - 1 / 10 ^ 5) / 4 - ε / 16 ∧
    1 / 2 + 2 * (1 / 16 - 1 / 10 ^ 5) / 4 - ε / 16 < 7 / 12 ∧
    2 * (1 - (1 / 2 + 2 * (1 / 16 - 1 / 10 ^ 5) / 4 - ε / 16)) =
      1 - 2 * (1 / 16 - 1 / 10 ^ 5) / 2 + ε / 8 := by
  norm_num at hε8 ⊢
  refine ⟨by linarith, by linarith, by ring⟩

/-- P0069 page 48, proof of Lemma 33, the region R: with alpha1 = (1 + beta2 - beta1)/2 and
alpha2 = (1 - beta2)/2, display (3.6) follows from (5.14) and display (3.7) from beta1 <= c2,
in the strict form of Thm4.Theorem4 with theta = 1/2 + theta2/4 - eps/16 and eps' = eps/16.
The three exponents alpha1, alpha2 and 1 - alpha1 - alpha2 = beta1/2 lie between 1/20 and 1.
PROVED. -/
theorem lemma33_R_exponents {ε β₁ β₂ : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1 / 10 ^ 8)
    (_h1 : β₂ ≤ β₁) (h2 : (1+7*(2*(1/16-1/10^5)))/15-ε ≤ β₂)
    (h3 : 2*β₂-(2*(1/16-1/10^5))+ε ≤ β₁) (h4 : β₁ ≤ (36*(2*(1/16-1/10^5))-2)/11-ε) :
    |(1 + β₂ - β₁) / 2 - (1 - β₂) / 2| <
        2 * (1 / 2 + 2 * (1 / 16 - 1 / 10 ^ 5) / 4 - ε / 16) - 1 - ε / 16 ∧
    1 - ((1 + β₂ - β₁) / 2 + (1 - β₂) / 2) <
        Thm4.gam (1 / 2 + 2 * (1 / 16 - 1 / 10 ^ 5) / 4 - ε / 16) - ε / 16 ∧
    1 / 20 ≤ (1 + β₂ - β₁) / 2 ∧ (1 + β₂ - β₁) / 2 ≤ 1 ∧
    1 / 20 ≤ (1 - β₂) / 2 ∧ (1 - β₂) / 2 ≤ 1 ∧
    1 / 20 ≤ 1 - (1 + β₂ - β₁) / 2 - (1 - β₂) / 2 ∧
    1 - (1 + β₂ - β₁) / 2 - (1 - β₂) / 2 ≤ 1 := by
  unfold Thm4.gam
  norm_num at hε8 h2 h3 h4 ⊢
  refine ⟨?_, ?_, by linarith, by linarith, by linarith, by linarith, by linarith, by linarith⟩
  · rw [abs_lt]
    constructor <;> linarith
  · rw [lt_sub_iff_add_lt, lt_min_iff, lt_min_iff]
    refine ⟨by linarith, by linarith, by linarith⟩

/-- P0069 page 48, proof of Lemma 33, the region P1: with alpha1 = (2 beta1 + beta2)/2 and
alpha2 = 1 - beta1 - beta2, "(3.6) becomes |4 beta1 + 3 beta2 - 2| <= theta2 - eps and (3.7)
becomes beta2 <= c2", in the strict form of Thm4.Theorem4 with
theta = 1/2 + theta2/4 - eps/16 and eps' = eps/16. The three exponents alpha1, alpha2 and
1 - alpha1 - alpha2 = beta2/2 lie between 1/20 and 1. PROVED. -/
theorem lemma33_P1_exponents {ε β₁ β₂ : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1 / 10 ^ 8)
    (h1 : (1+7*(2*(1/16-1/10^5)))/15-ε ≤ β₂) (h2 : β₂ ≤ (36*(2*(1/16-1/10^5))-2)/11-ε)
    (h3 : |4*β₁+3*β₂-2| ≤ 2*(1/16-1/10^5)-ε) :
    |(2 * β₁ + β₂) / 2 - (1 - β₁ - β₂)| <
        2 * (1 / 2 + 2 * (1 / 16 - 1 / 10 ^ 5) / 4 - ε / 16) - 1 - ε / 16 ∧
    1 - ((2 * β₁ + β₂) / 2 + (1 - β₁ - β₂)) <
        Thm4.gam (1 / 2 + 2 * (1 / 16 - 1 / 10 ^ 5) / 4 - ε / 16) - ε / 16 ∧
    1 / 20 ≤ (2 * β₁ + β₂) / 2 ∧ (2 * β₁ + β₂) / 2 ≤ 1 ∧
    1 / 20 ≤ 1 - β₁ - β₂ ∧ 1 - β₁ - β₂ ≤ 1 ∧
    1 / 20 ≤ 1 - (2 * β₁ + β₂) / 2 - (1 - β₁ - β₂) ∧
    1 - (2 * β₁ + β₂) / 2 - (1 - β₁ - β₂) ≤ 1 := by
  obtain ⟨h3a, h3b⟩ := abs_le.mp h3
  unfold Thm4.gam
  norm_num at hε8 h1 h2 h3a h3b ⊢
  refine ⟨?_, ?_, by linarith, by linarith, by linarith, by linarith, by linarith, by linarith⟩
  · rw [abs_lt]
    constructor <;> linarith
  · rw [lt_sub_iff_add_lt, lt_min_iff, lt_min_iff]
    refine ⟨by linarith, by linarith, by linarith⟩

end LeanLab.BHP1997.DecompC165d
