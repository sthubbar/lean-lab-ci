/-
Split of the logarithmic-window character-remainder estimate into a
large-modulus estimate and a small-modulus estimate, separated at the
seven-twentieths power of the prime cutoff.
-/
import LeanLab.Perelli1996.SPLIT_leaf_logarithmic_minor_estimate

namespace LeanLab.Perelli1996.LogarithmicWindows

open Finset Real Polynomial
open LeanLab.Perelli1996.Section3
open scoped Classical
open MeasureTheory LeanLab.Perelli1996.Decomp88 LeanLab.Perelli1996.Decomp103

/-- LEAF: the large-modulus range of the character-remainder square-integral
estimate on the logarithmic window, where the modulus is at least the
seven-twentieths power of the prime cutoff. -/
theorem leaf_lcr_large_modulus (F : ℤ[X]) (hF : Admissible F)
    (c : ℝ) (hc : 0 < c) (B : ℝ) (hB : 0 < B) :
    ∃ C N₀ : ℝ, 0 < C ∧ 3 ≤ N₀ ∧ ∀ N H : ℝ, N₀ ≤ N → 0 ≤ H →
      H ≤ N ^ (1 / (F.natDegree : ℝ)) →
      ∀ q : ℕ, 0 < q →
      (⌊c * N⌋₊ : ℝ) ^ (7 / 20 : ℝ) ≤ (q : ℝ) →
      (q : ℝ) ≤ fareyOrder F N H B →
      ∀ a : ℤ, Nat.Coprime a.natAbs q →
      (∫ η in (-(1 / ((q : ℝ) * fareyOrder F N H B)))..
        (1 / ((q : ℝ) * fareyOrder F N H B)),
        ‖characterRemainder ⌊c * N⌋₊ q a η‖ ^ 2) ≤ C * N * Real.log N ^ (-B) := by
  sorry

/-- LEAF: the small-modulus range of the character-remainder square-integral
estimate on the logarithmic window, where the modulus is at most the
seven-twentieths power of the prime cutoff. -/
theorem leaf_lcr_small_modulus (F : ℤ[X]) (hF : Admissible F)
    (c : ℝ) (hc : 0 < c) (D B : ℝ) (hD : 0 < D) (hB : 0 < B) :
    ∃ C N₀ : ℝ, 0 < C ∧ 3 ≤ N₀ ∧ ∀ N H : ℝ, N₀ ≤ N →
      N ^ (1 / (3 * (F.natDegree : ℝ))) * Real.log N ^ D ≤ H →
      H ≤ N ^ (1 / (F.natDegree : ℝ)) →
      ∀ q : ℕ, 0 < q →
      (q : ℝ) ≤ (⌊c * N⌋₊ : ℝ) ^ (7 / 20 : ℝ) →
      (q : ℝ) ≤ fareyOrder F N H B →
      ∀ a : ℤ, Nat.Coprime a.natAbs q →
      (∫ η in (-(1 / ((q : ℝ) * fareyOrder F N H B)))..
        (1 / ((q : ℝ) * fareyOrder F N H B)),
        ‖characterRemainder ⌊c * N⌋₊ q a η‖ ^ 2) ≤ C * N * Real.log N ^ (-B) := by
  sorry

/-- Assembly of the logarithmic-window character-remainder estimate from the
large-modulus and small-modulus leaves, with a final case split on the size of
the modulus relative to the seven-twentieths power of the prime cutoff. -/
theorem leaf_logarithmic_character_remainder_split (F : ℤ[X]) (hF : Admissible F)
    (c : ℝ) (hc : 0 < c) (D B : ℝ) (hD : 0 < D) (hB : 0 < B) :
    ∃ C N₀ : ℝ, 0 < C ∧ 3 ≤ N₀ ∧ ∀ N H : ℝ, N₀ ≤ N →
      N ^ (1 / (3 * (F.natDegree : ℝ))) * Real.log N ^ D ≤ H →
      H ≤ N ^ (1 / (F.natDegree : ℝ)) →
      ∀ q : ℕ, 0 < q → (q : ℝ) ≤ fareyOrder F N H B →
      ∀ a : ℤ, Nat.Coprime a.natAbs q →
      (∫ η in (-(1 / ((q : ℝ) * fareyOrder F N H B)))..
        (1 / ((q : ℝ) * fareyOrder F N H B)),
        ‖characterRemainder ⌊c * N⌋₊ q a η‖ ^ 2) ≤ C * N * Real.log N ^ (-B) := by
  obtain ⟨C1, N1, hC1, hN1, hlarge⟩ :=
    leaf_lcr_large_modulus F hF c hc B hB
  obtain ⟨C2, N2, hC2, hN2, hsmall⟩ :=
    leaf_lcr_small_modulus F hF c hc D B hD hB
  refine ⟨C1 + C2, max N1 N2, add_pos hC1 hC2,
    le_trans hN1 (le_max_left N1 N2), ?_⟩
  intro N H hN hHlo hHhi q hq hqQ a hcop
  have hN1' : N1 ≤ N := (le_max_left N1 N2).trans hN
  have hN2' : N2 ≤ N := (le_max_right N1 N2).trans hN
  have hN3 : 3 ≤ N := hN1.trans hN1'
  have hN0 : 0 < N := by linarith
  have hlog0 : 0 < Real.log N := Real.log_pos (by linarith)
  have hH0 : 0 ≤ H := by
    have hp : 0 < N ^ (1 / (3 * (F.natDegree : ℝ))) * Real.log N ^ D :=
      mul_pos (Real.rpow_pos_of_pos hN0 _) (Real.rpow_pos_of_pos hlog0 _)
    exact hp.le.trans hHlo
  have hC1le : C1 * N ≤ (C1 + C2) * N :=
    mul_le_mul_of_nonneg_right (by linarith [hC2]) hN0.le
  have hC2le : C2 * N ≤ (C1 + C2) * N :=
    mul_le_mul_of_nonneg_right (by linarith [hC1]) hN0.le
  have hlogpow : 0 ≤ Real.log N ^ (-B) := Real.rpow_nonneg hlog0.le _
  rcases le_or_gt ((⌊c * N⌋₊ : ℝ) ^ (7 / 20 : ℝ)) (q : ℝ) with hqge | hqlt
  · exact (hlarge N H hN1' hH0 hHhi q hq hqge hqQ a hcop).trans
      (mul_le_mul_of_nonneg_right hC1le hlogpow)
  · have hqle : (q : ℝ) ≤ (⌊c * N⌋₊ : ℝ) ^ (7 / 20 : ℝ) := hqlt.le
    exact (hsmall N H hN2' hHlo hHhi q hq hqle hqQ a hcop).trans
      (mul_le_mul_of_nonneg_right hC2le hlogpow)

end LeanLab.Perelli1996.LogarithmicWindows
