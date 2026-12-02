import LeanLab.HelfgottMajor.BookT143All

/-!
The two decay rates in Helfgott Major arcs pages 41 and 42, compared with E from
Helfgott Part IV display 15.2. https://arxiv.org/abs/1305.2897
AI wrote the Lean code. Binary Goldbach is open.
-/

namespace LeanLab.HelfgottMajor.BookTail757
open Real Set

/-- At every positive ratio, one of the exponential and Gaussian rates is at most E. -/
theorem tail_decay_rate_ge_min {r : ℝ} (hr : 0 < r) :
    min 0.1598 (0.1065 * r) ≤ BookE.E r := by
  have hmid : 0.159826 ≤ BookE.E 1.5 := by
    have ht : (0.56472285 : ℝ) ≤ arctan 0.63355174 :=
      BookT143Range.atanA_19 (by norm_num) (by norm_num [BookT143Range.P19])
    have hs := BookT143Range.E_at (b := 1.5) (sL := 1.80277563) (sU := 1.80277564)
      (XL := 0.63355174) (uU := 1.18380228) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) ht
    linarith
  rcases le_or_gt r 1.5 with hlow | hhigh
  · apply (min_le_right _ _).trans
    have h := BookL1523.lemma_15_23 (show r ∈ Ioi (0 : ℝ) from hr)
      (show (1.5 : ℝ) ∈ Ioi 0 by norm_num) hlow
    change BookE.E 1.5 / 1.5 ≤ BookE.E r / r at h
    have hdiv : 0.1065 ≤ BookE.E r / r := by
      refine le_trans ?_ h
      exact (le_div_iff₀ (by norm_num : (0 : ℝ) < 1.5)).2 (by linarith)
    exact (le_div_iff₀ hr).mp hdiv
  · apply (min_le_left _ _).trans
    have h := BookT143All.E_mono (show (1.5 : ℝ) ∈ Ioi 0 by norm_num)
      (show r ∈ Ioi (0 : ℝ) from hr) hhigh.le
    linarith

end LeanLab.HelfgottMajor.BookTail757
