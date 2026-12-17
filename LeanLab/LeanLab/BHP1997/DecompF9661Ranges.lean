/-
P0069 pages 47 to 50. Exponent checks for the extra sieve block in DecompF9661.
The comparisons are stated over an ordered field.
AI wrote the Lean code. Binary Goldbach is open.
-/
import Init.Grind
import Lean.Elab.Tactic.Grind

namespace LeanLab.BHP1997.Fable1129M1Lemma34

open Lean.Grind.OrderedRing
open Std

variable {R : Type} [Lean.Grind.Field R] [LE R] [LT R] [Std.IsLinearOrder R]
  [Std.LawfulOrderLT R] [Lean.Grind.OrderedRing R]

/-- P0069 pages 48 to 49. The exponent regions of Lemma 33 at the original epsilon
miss a permitted configuration for the added Buchstab block. -/
theorem lemma33_fixed_epsilon_gap (ε β : R) (hε : 0 < ε) (hε8 : ε ≤ 1 / 10 ^ 8)
    (hβ : (1 + 7 * (2 * (1 / 16 - 1 / 10 ^ 5))) / 15 - ε < β)
    (hβ8 : β ≤ 1 / 8) :
    let θ : R := 2 * (1 / 16 - 1 / 10 ^ 5)
    let c₁ := (1 + 7 * θ) / 15 - ε
    let c₂ := (36 * θ - 2) / 11 - ε
    let n : R := 13 / 25
    let r := 1 - n - β
    let eligible := fun m b : R =>
      0 ≤ b ∧ b ≤ m ∧ m ≤ 1 / 2 ∧
        ((ε ≤ b ∧ b ≤ c₁) ∨
          (c₁ < b ∧ 2 * b - θ + ε ≤ m ∧ m ≤ c₂) ∨
          (c₁ ≤ b ∧ b ≤ c₂ ∧ -(θ - ε) ≤ 4 * m + 3 * b - 2 ∧
            4 * m + 3 * b - 2 ≤ θ - ε) ∨
          (c₁ ≤ b ∧ b ≤ c₂ ∧ -(θ - ε) ≤ 4 * m + b - 2 ∧
            4 * m + b - 2 ≤ θ - ε))
    n ≤ 1 / 2 + θ / 4 - 2 * ε ∧ β < r ∧ r < n ∧
      ¬ eligible n β ∧ ¬ eligible n r ∧ ¬ eligible r β ∧
      ¬ eligible (n + β) r ∧ ¬ eligible (n + r) β ∧ ¬ eligible n (β + r) := by
  dsimp
  grind

/-- P0069 pages 47 and 49 to 50. In logarithmic coordinates the shifted prime interval
fits strictly below the Lemma 32 cutoff at half the original epsilon for large Y. -/
theorem log_base_shift_inside_half_epsilon (ε logY logFour logP : R)
    (hε : 0 < ε) (hε8 : ε ≤ 1 / 10 ^ 8) (hY : 0 ≤ logY)
    (hFour : 0 ≤ logFour) (hFour2 : logFour ≤ 2) (hlarge : 1 ≤ ε * logY)
    (hlower : ((1 + 7 * (2 * (1 / 16 - 1 / 10 ^ 5))) / 15 - ε) * logY ≤ logP)
    (hupper : logP < ((1 + 7 * (2 * (1 / 16 - 1 / 10 ^ 5))) / 15 - ε) * (logY + logFour)) :
    (ε / 2) * logY ≤ logP ∧
      logP < ((1 + 7 * (2 * (1 / 16 - 1 / 10 ^ 5))) / 15 - ε / 2) * logY := by
  have hC1 : ((1 + 7 * (2 * (1 / 16 - 1 / 10 ^ 5))) / 15 - ε : R) ≤ 1 / 8 := by
    grind
  have hFourBudget :=
    le_trans (mul_le_mul_of_nonneg_right hC1 hFour)
      (mul_le_mul_of_nonneg_left hFour2 (by grind : (0 : R) ≤ 1 / 8))
  have hLowerBudget := mul_le_mul_of_nonneg_right
    (by grind : ε / 2 ≤ (1 + 7 * (2 * (1 / 16 - 1 / 10 ^ 5))) / 15 - ε) hY
  grind

/-- P0069 pages 1, 43 and 47. Holding the length Y fixed while halving epsilon
requires a larger log x, which raises the lower height cutoff. -/
theorem fixed_length_increases_log_height (ε logX logX' : R) (hε : 0 < ε)
    (hX : 0 < logX) (hY : (11 / 20 + ε / 2) * logX' = (11 / 20 + ε) * logX) :
    logX < logX' := by
  have hSlope : 0 < (11 / 20 + ε / 2 : R) := by grind
  have hContribution := mul_pos hε hX
  by_cases h : logX < logX'
  · exact h
  · have hle : logX' ≤ logX := by grind
    have := mul_le_mul_of_nonneg_left hle (by grind : (0 : R) ≤ 11 / 20 + ε / 2)
    grind

/-- P0069 pages 43 and 46 to 50. With j equal to eight and the window length fixed,
the shifted prime scale meets the exact Lemma 32 range at a quarter of epsilon.
The modulus rounding is represented by the two bounds on log Q. -/
theorem shifted_block_lemma32_window (ε logY logFour logQ φ logP : R)
    (hε : 0 < ε) (hε8 : ε ≤ 1 / 10 ^ 8) (hY : 0 < logY)
    (hFour : 0 ≤ logFour) (hFour2 : logFour ≤ 2) (hlarge : 5 ≤ ε * logY)
    (hQlo : (1 / 16 - 1 / 10 ^ 5) * logY - logFour ≤ logQ)
    (hQhi : logQ ≤ (1 / 16 - 1 / 10 ^ 5) * logY)
    (hφ : φ * logY = logQ - ε / 4 * logY)
    (hPlo : ((1 + 7 * (2 * (1 / 16 - 1 / 10 ^ 5))) / 15 - ε) * logY ≤ logP)
    (hPupper : logP < ((1 + 7 * (2 * (1 / 16 - 1 / 10 ^ 5))) / 15 - ε) *
      (logY + logFour)) :
    (1 / 18 : R) < φ ∧ φ ≤ 1 / 16 ∧ ε / 4 * logY ≤ logP ∧
      logP < (φ + (1 - φ) / 15 - ε / 4) * logY := by
  have hC1 : ((1 + 7 * (2 * (1 / 16 - 1 / 10 ^ 5))) / 15 - ε : R) ≤ 1 / 8 := by
    grind
  have hFourBudget :=
    le_trans (mul_le_mul_of_nonneg_right hC1 hFour)
      (mul_le_mul_of_nonneg_left hFour2 (by grind : (0 : R) ≤ 1 / 8))
  have hLowerBudget := mul_le_mul_of_nonneg_right
    (by grind : ε / 4 ≤ (1 + 7 * (2 * (1 / 16 - 1 / 10 ^ 5))) / 15 - ε) (by grind : (0 : R) ≤ logY)
  have hEpsilonBudget := mul_le_mul_of_nonneg_right
    (by grind : ε ≤ (1 / 16 - 1 / 10 ^ 5) - ε / 4 - 1 / 18) (by grind : (0 : R) ≤ logY)
  have hφlo : (1 / 18 : R) < φ := by
    by_cases h : (1 / 18 : R) < φ
    · exact h
    · have hle : φ ≤ 1 / 18 := by grind
      have := mul_le_mul_of_nonneg_right hle (by grind : (0 : R) ≤ logY)
      grind
  have hφhi : φ ≤ (1 / 16 : R) := by
    by_cases h : φ ≤ (1 / 16 : R)
    · exact h
    · have hlt : (1 / 16 : R) < φ := by grind
      have := mul_lt_mul_of_pos_right hlt hY
      grind
  refine ⟨hφlo, hφhi, le_trans hLowerBudget hPlo, ?_⟩
  grind

/-- P0069 pages 49 to 50. The cofactor in the shifted Buchstab block is long
enough for the rough polynomial bound. Its logarithm is less than eight times
the prime logarithm, so it has at most seven rough prime factors. -/
theorem shifted_block_cofactor_scales (ε logY logTwo logN logP logM : R)
    (hε : 0 < ε) (hε8 : ε ≤ 1 / 10 ^ 8) (hY : 0 < logY)
    (hTwo : 0 ≤ logTwo) (hTwo1 : logTwo ≤ 1) (hlarge : 5 ≤ ε * logY)
    (hN0 : 0 ≤ logN)
    (hN : logN ≤ (1 / 2 + (2 * (1 / 16 - 1 / 10 ^ 5)) / 4 - 2 * ε) * logY)
    (hPlo : ((1 + 7 * (2 * (1 / 16 - 1 / 10 ^ 5))) / 15 - ε) * logY ≤ logP)
    (hPupper : logP < ((1 + 7 * (2 * (1 / 16 - 1 / 10 ^ 5))) / 15 - ε) *
      (logY + 2 * logTwo))
    (hJlo : logY ≤ logN + logP + logM)
    (hJhi : logN + logP + logM ≤ logY + logTwo) :
    (11 / 32 : R) * logY < logM ∧ logM < 8 * logP := by
  have hY0 : 0 ≤ logY := by grind
  have hC1 : ((1 + 7 * (2 * (1 / 16 - 1 / 10 ^ 5))) / 15 - ε : R) ≤ 1 / 8 := by
    grind
  have hPbudget :=
    mul_le_mul_of_nonneg_right
      (by grind : (1 + 7 * (2 * (1 / 16 - 1 / 10 ^ 5))) / 15 - ε ≤ 1 / 8 - ε) hY0
  have hTwoBudget :=
    mul_le_mul_of_nonneg_right hC1 (by grind : 0 ≤ 2 * logTwo)
  have hNbudget := mul_le_mul_of_nonneg_right
    (by grind : 1 / 2 + (2 * (1 / 16 - 1 / 10 ^ 5)) / 4 - 2 * ε ≤ 17 / 32) hY0
  have hLowerBudget := mul_le_mul_of_nonneg_right
    (by grind : (3 / 25 : R) ≤ (1 + 7 * (2 * (1 / 16 - 1 / 10 ^ 5))) / 15 - ε) hY0
  have hUpperEps := mul_le_mul_of_nonneg_right (by grind : ε ≤ (2 / 25 : R)) hY0
  grind

/-- P0069 pages 3, 43 and 49 to 50. Every prime in the shifted block
lies above the maximum character modulus. -/
theorem shifted_block_modulus_below_prime (ε logY logQ logP : R)
    (hε8 : ε ≤ 1 / 10 ^ 8) (hY : 0 < logY)
    (hQ : logQ ≤ (1 / 16 - 1 / 10 ^ 5) * logY)
    (hP : ((1 + 7 * (2 * (1 / 16 - 1 / 10 ^ 5))) / 15 - ε) * logY ≤ logP) :
    logQ < logP := by
  have hGap := mul_lt_mul_of_pos_right
    (show (1 / 16 - 1 / 10 ^ 5 : R) <
      (1 + 7 * (2 * (1 / 16 - 1 / 10 ^ 5))) / 15 - ε by grind) hY
  grind

/-- P0069 pages 11, 15 and 46 to 50. The shifted block supports a fixed
sixteenth moment for the prime factor and a sixteen-sevenths moment for the
long factor. The inequalities include the exponent loss in display 3.18. -/
theorem shifted_block_fixed_moment_budget (ε logY logFour logQ logP : R)
    (hε : 0 < ε) (hε8 : ε ≤ 1 / 10 ^ 8) (hY : 0 < logY)
    (hFour : 0 ≤ logFour) (hFour2 : logFour ≤ 2) (hlarge : 5 ≤ ε * logY)
    (hQ : (1 / 16 - 1 / 10 ^ 5) * logY - logFour ≤ logQ)
    (hPlo : ((1 + 7 * (2 * (1 / 16 - 1 / 10 ^ 5))) / 15 - ε) * logY ≤ logP)
    (hPupper : logP ≤ ((1 + 7 * (2 * (1 / 16 - 1 / 10 ^ 5))) / 15 - ε) *
      (logY + logFour)) :
    let logQT := logY - logQ
    let logM := logY - logP
    logQT ≤ 8 * logP ∧ 8 * logP ≤ logY ∧ 0 < logM ∧
      4 * logQT ≤ (2 + 16 / 7 - ε) * logM := by
  dsimp
  have hY0 : 0 ≤ logY := by grind
  have hGap := mul_le_mul_of_nonneg_right
    (show (1 - (1 / 16 - 1 / 10 ^ 5) : R) + ε ≤
      8 * ((1 + 7 * (2 * (1 / 16 - 1 / 10 ^ 5))) / 15 - ε) by grind) hY0
  have hSmall := mul_le_mul_of_nonneg_right
    (show ((1 + 7 * (2 * (1 / 16 - 1 / 10 ^ 5))) / 15 : R) ≤ 1 / 8 by grind) hY0
  have hRound := mul_le_mul_of_nonneg_right
    (show ((1 + 7 * (2 * (1 / 16 - 1 / 10 ^ 5))) / 15 - ε : R) ≤ 1 / 8 by grind) hFour
  have hP0 : 0 ≤ logP := by
    have h := mul_nonneg
      (show 0 ≤ ((1 + 7 * (2 * (1 / 16 - 1 / 10 ^ 5))) / 15 - ε : R) by grind) hY0
    grind
  have hεP := mul_nonneg (by grind : 0 ≤ ε) hP0
  grind

/-- P0069 pages 49 to 50. A term changed by lowering the rough cutoff to the
left endpoint of a prime box has a second prime divisor in that box. -/
theorem shifted_block_rough_cutoff_witness
    (isPrime : Nat → Prop) {lower p n k : Nat} (hn : n ∣ k) (hp : p ∣ k / n)
    (hLower : ∀ d, isPrime d → d ∣ k / n / p → lower ≤ d)
    (hCut : ¬ ∀ d, isPrime d → d ∣ k / n / p → p ≤ d) :
    ∃ d, isPrime d ∧ lower ≤ d ∧ d < p ∧ p * d ∣ k := by
  classical
  have hBad : ∃ d, isPrime d ∧ d ∣ k / n / p ∧ d < p := by grind
  obtain ⟨d, hPrime, hdiv, hlt⟩ := hBad
  refine ⟨d, hPrime, hLower d hPrime hdiv, hlt, ?_⟩
  obtain ⟨r, hr⟩ := hdiv
  refine ⟨r * n, ?_⟩
  calc
    k = k / n * n := (Nat.div_mul_cancel hn).symm
    _ = k / n / p * p * n := by rw [Nat.div_mul_cancel hp]
    _ = p * d * (r * n) := by
      rw [hr]
      simp only [Nat.mul_left_comm, Nat.mul_comm]

/-- P0069 pages 1 and 49 to 50. A multiplicative box crossing either endpoint
of J is supported within fourteen times eta times Y of that endpoint. -/
theorem shifted_block_product_boundary {Y η lo hi m : R}
    (hY : 0 < Y) (hη0 : 0 ≤ η) (hη1 : η ≤ 1) (hlo : 0 ≤ lo)
    (hmlo : lo ≤ m) (hmhi : m ≤ hi)
    (hwidth : hi ≤ (1 + η) ^ 3 * lo)
    (hcut : (lo ≤ Y ∧ Y ≤ hi) ∨ (lo ≤ 2 * Y ∧ 2 * Y ≤ hi)) :
    (Y - 14 * η * Y ≤ m ∧ m ≤ Y + 14 * η * Y) ∨
      (2 * Y - 14 * η * Y ≤ m ∧ m ≤ 2 * Y + 14 * η * Y) := by
  have hsq := mul_le_mul_of_nonneg_right hη1 hη0
  have hcub := mul_le_mul_of_nonneg_right hsq hη0
  have hWidth := mul_le_mul_of_nonneg_right
    (show (1 + η) ^ 3 ≤ 1 + 7 * η by grind) hlo
  have hdist (b : R) (hblo : lo ≤ b) (hbhi : b ≤ hi) (hbY : b ≤ 2 * Y) :
      b - 14 * η * Y ≤ m ∧ m ≤ b + 14 * η * Y := by
    have hOnLo := mul_le_mul_of_nonneg_left hbY (show 0 ≤ 7 * η by grind)
    have hUpper := mul_le_mul_of_nonneg_left hblo (show 0 ≤ 1 + 7 * η by grind)
    by_cases hm : b ≤ m
    · grind
    · have hLower := mul_le_mul_of_nonneg_left hmlo (show 0 ≤ 1 + 7 * η by grind)
      have hmLe := mul_le_mul_of_nonneg_left
        (show m ≤ b by grind) (show 0 ≤ 7 * η by grind)
      grind
  rcases hcut with ⟨ha, hb⟩ | ⟨ha, hb⟩
  · exact Or.inl (hdist Y ha hb (by grind))
  · exact Or.inr (hdist (2 * Y) ha hb (by grind))

end LeanLab.BHP1997.Fable1129M1Lemma34
