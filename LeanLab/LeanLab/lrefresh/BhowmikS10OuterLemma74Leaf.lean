import LeanLab.BhowmikGrimmelt2026.Statements
import LeanLab.BhowmikGrimmelt2026.Eq74
import LeanLab.BhowmikGrimmelt2026.Decomp107
import LeanLab.PNTPort.DirichletZF.U1482Jensen

/-!
Leaf file for the honest reopen of `leaf_outer_lemma74_S10` in
`LeanLab/LeanLab/BhowmikGrimmelt2026/S10_prop75merged.lean`. The proof that branch
claude/lrefresh-honest-reopen-circular-1231 removed rested on the unproved parent `prop75`; the
statement is restored as an open LEAF here and the existing theorem delegates to this leaf.
The local definitions `PsiS10`, `innerExpS10` and `polePoleS10` of the existing file are written
unfolded, because the existing file imports this leaf file.
-/

namespace LeanLab.BhowmikGrimmelt2026

open Real Filter Topology MeasureTheory ArithmeticFunction

attribute [local instance] Classical.propDecidable

/-- LEAF: the display with lines (pole-pole), (pole-zero), (zero-zero), page 28, the second use
of Lemma 7.4 on the outer sum over `n₁`, summed against `A_q` and regrouped by the definitions
7.15 of `𝓜` and 7.16 of `𝒵`. Class HARD: the outer weight
`u ↦ φ(u/N) ∫₀^∞ φ(t/N) G_T(N - u - t) t^{ρ₂ - 1} dt` is complex valued and the zero sums must
be interchanged with the sums over `q` and the characters. -/
theorem leaf_outer_lemma74_S10_leaf (ϕ G : ℝ → ℝ) (hϕ : IsPhi ϕ) (hG : IsMajorWeight G)
    (ϑ : ℝ) (hϑ0 : 0 < ϑ) (hϑ : ϑ < 4 / 9) :
    ∃ C : ℝ, ∀ X : ℕ, 2 ≤ X →
      ∑ N ∈ Finset.Icc 1 X,
        ‖(∑ r₁ ∈ Finset.range ⌊(X : ℝ) ^ ϑ⌋₊, ∑ r₂ ∈ Finset.range ⌊(X : ℝ) ^ ϑ⌋₊,
            ∑ χ₁ : DirichletCharacter ℂ (r₁ + 1), ∑ χ₂ : DirichletCharacter ℂ (r₂ + 1),
              if χ₁.IsPrimitive ∧ χ₂.IsPrimitive then
                ∑ q ∈ Finset.range ⌊(X : ℝ) ^ ϑ⌋₊, Aq χ₁ χ₂ N (q + 1) *
                  ∑ n₁ ∈ Finset.range (N + 1), (vonMangoldt n₁ : ℂ) * χ₁ n₁ *
                    ((if χ₂ = 1 then
                        ∫ t in Set.Ioi (0 : ℝ),
                          ((ϕ (n₁ / N) * ϕ (t / N) *
                            GT G (((X : ℝ) ^ ϑ) ^ (-(1 / 4) : ℝ) * X * ((q + 1 : ℕ) : ℝ) / (X : ℝ) ^ ϑ)
                              ((N : ℝ) - n₁ - t) : ℝ) : ℂ)
                      else 0) -
                     ∑' ρ : {ρ : ℂ // DirichletCharacter.LFunction χ₂ ρ = 0},
                       (mult χ₂ ρ : ℂ) *
                         mellinR (fun t =>
                           ϕ (n₁ / N) * ϕ (t / N) *
                             GT G (((X : ℝ) ^ ϑ) ^ (-(1 / 4) : ℝ) * X * ((q + 1 : ℕ) : ℝ) / (X : ℝ) ^ ϑ)
                               ((N : ℝ) - n₁ - t)) ρ)
              else 0) -
          (∑ q ∈ Finset.range ⌊(X : ℝ) ^ ϑ⌋₊,
            Aq chi1 chi1 N (q + 1) *
              Iphi ϕ G N (((X : ℝ) ^ ϑ) ^ (-(1 / 4) : ℝ) * X * ((q + 1 : ℕ) : ℝ) / (X : ℝ) ^ ϑ) 1 1) -
          Mterm ϕ G N ((X : ℝ) ^ ϑ)
            (fun q => ((X : ℝ) ^ ϑ) ^ (-(1 / 4) : ℝ) * X * q / (X : ℝ) ^ ϑ) -
          Zterm ϕ G N ((X : ℝ) ^ ϑ)
            (fun q => ((X : ℝ) ^ ϑ) ^ (-(1 / 4) : ℝ) * X * q / (X : ℝ) ^ ϑ)‖ ^ 2 ≤
        C * ((X : ℝ) ^ (3 - ϑ) + (X : ℝ) ^ (13 / 5 : ℝ)) * Real.log X ^ 5 := by
  sorry

end LeanLab.BhowmikGrimmelt2026
