/-
P0076 J. Teräväinen, arXiv 1611.08585: the re-cut of Proposition 5.1, page 18, onto display
(7.1), page 30, with the exponents of Lemma 7.1 in the order the paper uses.

Why this file exists. The live cut `prop51_dyad_of_leaves` of Prop51Split1122b.lean reaches
Proposition 5.1 through the LEAF `lemma71_choice`, whose statement passes `A (3C)^C` into the
threshold slot of `Lemma71Adapted` and `A` into the denominator slot. That statement is FALSE
and is refuted in this folder by `lemma71_choice_false` of Lemma71Choice1122d.lean, with the
two-prime counterexample at `C = 2`, `A = 1`. Lemma 7.1 as printed, with the slots the other way
round, is PROVED in the same file as `lemma71_choice_paper`. So Proposition 5.1 needs display
(7.1) stated against the printed adapted hypothesis, the threshold `(log N)^A` rather than
`(log N)^{A (3C)^C)}`, which is what Sections 8 to 10 actually prove on the minor arcs. That
statement is `Display71PaperOn` below, and it is the one remaining analytic wall on this route.

AI wrote the Lean code. The binary Goldbach conjecture is OPEN.
-/
import LeanLab.Teravainen2016.Lemma71Choice1122d

open Finset
open scoped Classical

namespace LeanLab.Teravainen2016

/-- Display (7.1), page 30, on the summation range `R N`, with the exponents of Lemma 7.1 in the
printed order: the modulus satisfies `Q ≤ (log N)^{A (3C)^C}` and the adapted approximation of
the frequencies carries the threshold `(log N)^A` and the denominator bound
`N / (log N)^{100 A (3C)^C}`. This is `Display71On` of Prop51Split1122b.lean with the threshold
and denominator slots of `Lemma71Adapted` exchanged, and it is the hypothesis slot of
`prop51On_of_paper_display71`. -/
def Display71PaperOn (R : ℕ → Finset ℕ) : Prop :=
  ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ Cc : ℕ, ∃ A : ℕ, ∀ J w : ℕ, 5 ≤ J → wBig ≤ w → (Cc : ℝ) ^ 20 ≤ w →
    ∀ ε : ℝ, 0 < ε → ∃ N₀ : ℕ, ∀ χ : ℤ → ℝ, (∀ n, 0 ≤ χ n) →
    ∀ (c : Fin Cc → ℂ) (α : Fin Cc → ℝ), (∀ k, ‖c k‖ ≤ Cc) →
      (∀ n : ℤ, (χ n : ℂ) = ∑ k, c k * eC (α k * n)) →
    ∀ N : ℕ, N₀ ≤ N → ∀ Q : ℕ, 1 ≤ Q → (Q : ℝ) ≤ Real.log N ^ (A * (3 * Cc) ^ Cc) →
    Lemma71Adapted α (WW J w) N A (A * (3 * Cc) ^ Cc) Q →
    ∀ b : ℤ, 0 ≤ b → b < WW J w → Amenable (WW J w) b →
    ∀ t : ℤ, |(t : ℝ)| ≤ 5 * (N : ℝ) / 3 → ∀ c₀ ∈ QRes Q (WW J w) b,
      δ₀ * singularS ((Q : ℤ) * WW J w) (WW J w * c₀ + b) *
          (∑ n ∈ (R N).filter (fun n => n % Q = c₀), χ (t - n) - ε * N / Q) ≤
        Real.log ((N : ℝ) / (3 * Q)) ^ ((3 : ℝ) / 2) *
          ∑ n ∈ ((R N).filter (fun n : ℕ => Good (WW J w * (n : ℤ) + b))).filter
            (fun n => n % Q = c₀), χ (t - n)

/-! ### The leaves -/

/-- LEAF: display (7.1), page 30, for `n ∼ N/3`, against the printed adapted hypothesis.
Class HARD. Theorem 6.5, page 22, applied to `ω_m = χ(t - (Q m + c₀))` and
`L(m) = Q W m + W c₀ + b`, once Hypothesis 6.4 holds with the parameters (7.2); by (2.2) and
Lemma 7.1 this is Hypothesis 6.4 for `e(ξ m)` with `ξ` as in (7.3), proved in Section 10 on the
major arcs, Subsections 10.1 to 10.3, and on the minor arcs, Subsections 10.4 and 10.5, from
Lemmas 8.1, 8.2, 9.1 and 9.2; the numerical input is `H(1/2 - ε, 3/7 - ε, 3 + ε)` of page 22.
The minor arc argument uses the threshold `(log N)^A` with `A` large in terms of `C`, as on
page 29, which is the slot order of this statement. -/
theorem display71_paper_dyad : Display71PaperOn dyad := by sorry

/-- LEAF: display (7.1), page 30, with `N/3 < n < N/2` in place of `n ∼ N/3`, against the
printed adapted hypothesis. Class HARD. Not printed: the paper states (7.1) and Proposition 5.1
for dyadic ranges only; the remark on page 11 claims Sections 6 to 10 work for this interval
as well. -/
theorem display71_paper_half : Display71PaperOn half := by sorry

/-! ### Assembly -/

/-- Proposition 5.1 for `n ∼ N/3` from the printed display (7.1), Lemma 7.1 as printed and the
singular series comparison. This replaces `prop51_dyad_of_leaves`, which routes through the
refuted `lemma71_choice`. -/
theorem prop51_dyad_of_paper : Prop51On dyad :=
  prop51On_of_paper_display71 dyad display71_paper_dyad

/-- Proposition 5.1 for `N/3 < n < N/2` from the printed display (7.1). -/
theorem prop51_half_of_paper : Prop51On half :=
  prop51On_of_paper_display71 half display71_paper_half

/-- Twin check: the assembly has the type of the LEAF `prop51_dyad` of
WeightedPrimeSplit.lean. -/
theorem prop51_dyad_paper_twin : type_of% @LeanLab.Teravainen2016.prop51_dyad :=
  prop51_dyad_of_paper

/-- Twin check: the assembly has the type of the LEAF `prop51_half` of
WeightedPrimeSplit.lean. -/
theorem prop51_half_paper_twin : type_of% @LeanLab.Teravainen2016.prop51_half :=
  prop51_half_of_paper

end LeanLab.Teravainen2016

#print axioms LeanLab.Teravainen2016.prop51_dyad_paper_twin
#print axioms LeanLab.Teravainen2016.prop51_half_paper_twin
