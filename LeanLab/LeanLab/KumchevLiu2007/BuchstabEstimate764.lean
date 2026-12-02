import LeanLab.KumchevLiu2007.Decomp556a

/-!
Kumchev and Liu 2007, P0088 page 12 Lemma 3.6.
Source https://arxiv.org/abs/0801.0130.
AI wrote the Lean code. Goldbach is open.
-/

namespace LeanLab.KumchevLiu2007.Task764

open scoped BigOperators

/-- CITED. P0088 page 12 Lemma 3.6. For a fixed range exponent c,
the Buchstab model approximates the rough count to every logarithmic order. -/
def lemma36BuchstabEstimate (c : ℝ) : Prop :=
  ∀ A : ℝ, 0 < A → ∃ C x0 : ℝ, 0 < C ∧ 2 ≤ x0 ∧
    ∀ w : ℝ → ℝ, ContinuousOn w (Set.Ioi 1) →
      (∀ t : ℝ, 1 < t → t ≤ 2 → w t = t⁻¹) →
      (∀ t : ℝ, 2 < t → HasDerivAt (fun u : ℝ => u * w u) (w (t - 1)) t) →
      ∀ x z : ℝ, x0 ≤ x → 2 ≤ z → z ≤ x → x ≤ z ^ c →
        |(∑ m ∈ Finset.Icc 1 ⌊x⌋₊, (Task556a.roughWeight z m).re) -
          (1 / Real.log z) * (∑ m ∈ Finset.Ioc ⌊z⌋₊ ⌊x⌋₊,
            w (Real.log (m : ℝ) / Real.log z))| ≤ C * x * Real.log x ^ (-A)

end LeanLab.KumchevLiu2007.Task764
