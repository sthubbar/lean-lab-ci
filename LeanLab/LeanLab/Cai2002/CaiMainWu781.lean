/-
Cai 2002 pages 597 and 598 and page 604. The two Rosser bounds
are supplied by the uniform reciprocal totient dimension.
Source https://doi.org/10.1007/s101140200168
AI wrote the Lean code. Binary Goldbach is open.
-/
import LeanLab.Cai2002.CaiLowerAsymptotic781
import LeanLab.Cai2002.CaiSieveOne781
import LeanLab.Cai2002.SelbergSwitching777
import LeanLab.Cai2002.WuLiteral

open Real
noncomputable section
namespace LeanLab.Cai2002

/-- The exact Cai theorem at theta 0.95. Cai pages 597 and 598 and
the assembly on page 604. CONDITIONAL ON Cai page 599 Lemma 4,
the short interval mean value estimate from Wu 1993. -/
theorem cai_main_of_wu_lemma4_781 (hWu : WuLemma4Stmt) : MainTheorem := by
  obtain ⟨nLoss, hLoss⟩ := leaf118_loss
  obtain ⟨nLower, hLower⟩ := cai_lower_asymptotic_jr781
  obtain ⟨nOne, hOne⟩ := cai_sieve_one_jr781
  obtain ⟨⟨nTwo, hTwo⟩, ⟨nThree, hThree⟩⟩ :=
    sieve_two_three_of_wu777 (wuUniform_of_lemma4 hWu)
  refine ⟨max 177147 (max nLoss (max nLower (max nOne (max nTwo nThree)))), ?_⟩
  intro N he hN
  simp only [max_le_iff] at hN
  obtain ⟨hcut, hnLoss, hnLower, hnOne, hnTwo, hnThree⟩ := hN
  have hp := leaf118_scale_pos N (by omega)
  have hw := leaf118_weighted N hcut
  have hl := hLoss N hnLoss
  have hs := hLower N he hnLower
  have hs1 := hOne N he hnOne
  have hs2 := hTwo N he hnTwo
  have hs3 := hThree N he hnThree
  have htarget :
      0.01 * (C N * (N : ℝ) ^ (0.95 : ℝ) / log N ^ 2) < (S N 0.95 : ℝ) := by
    linarith only [hp, hw, hl, hs, hs1, hs2, hs3]
  simpa only [mul_div_assoc, mul_assoc] using htarget

end LeanLab.Cai2002
