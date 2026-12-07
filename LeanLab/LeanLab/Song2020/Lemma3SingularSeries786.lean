/-
AI wrote the Lean code. CODEX task786.
Source: https://arxiv.org/pdf/2012.06322v1, page 3, Lemma 3.
Binary Goldbach is open.
-/
import LeanLab.Song2020.State1562
import LeanLab.Zhan1991.SingIdentityProof1122d
import LeanLab.Zhan1991.SingTailProof1122d

namespace LeanLab.Song2020.Lemma3SingularSeries786

open LeanLab.Song2020.State1562

noncomputable section

/-- Song page 3, Lemma 3, the singular series display. The Ramanujan series
from Zhan page 271 sums to the same Euler product. -/
theorem singular3_hasSum_ramanujan786 (n : ℕ) (hn : Odd n) :
    HasSum (LeanLab.Zhan1991.singTerm n) (singular3 n) :=
  LeanLab.Zhan1991.singSeriesIdentity_proof n hn

/-- Song page 3, Lemma 3, the singular series display. For sufficiently
large logarithmic cutoffs, the Ramanujan series truncation has inverse
logarithm error. This is Zhan page 271 with the Song Euler product. -/
theorem singular3_truncation_error786 :
    ∃ d₀ : ℝ, 0 < d₀ ∧ ∀ d ≥ d₀, ∃ K N₀ : ℝ, ∀ n : ℕ, Odd n → N₀ ≤ n →
      |LeanLab.Zhan1991.singTrunc n (Real.log (n : ℝ) ^ d) - singular3 n| ≤
        K / Real.log (n : ℝ) :=
  LeanLab.Zhan1991.singTruncEval_of_parts
    LeanLab.Zhan1991.singSeriesIdentity_proof LeanLab.Zhan1991.singSeriesTail_proof

end

end LeanLab.Song2020.Lemma3SingularSeries786
