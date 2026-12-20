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

/-! ### The elementary leaves for the dyad range -/

/-- LEAF: for each natural exponent `B`, once `N` is large enough, every `Q ≥ 1` satisfying
`Q ≤ (log N)^B` also satisfies the range condition `3 Q ≤ N`. This is the elementary
logarithmic-power estimate needed to supply `3 Q ≤ N` to the analytic core below. The
statement is the same as the `half` leaf of SPLIT_display71_paper_half.lean; the range does
not enter. -/
private theorem dyad_paper_large_N_quarter (B : ℕ) :
    ∃ N₁ : ℕ, ∀ N : ℕ, N₁ ≤ N → ∀ Q : ℕ, 1 ≤ Q →
      (Q : ℝ) ≤ Real.log (N : ℝ) ^ B → 3 * Q ≤ N := by
  obtain ⟨N₁, hN₁⟩ := eventually_log_rpow_le_sqrt 3 (B : ℝ)
  refine ⟨max N₁ 1, fun N hN Q hQ hQle => ?_⟩
  have hN₁le : N₁ ≤ N := le_trans (le_max_left _ _) hN
  have hN1 : 1 ≤ N := le_trans (le_max_right _ _) hN
  have h := hN₁ N hN₁le
  rw [Real.rpow_natCast] at h
  have hsq : Real.sqrt (N : ℝ) ≤ (N : ℝ) := by
    have h1 : (1 : ℝ) ≤ Real.sqrt N := by
      rw [Real.one_le_sqrt]
      exact_mod_cast hN1
    have h2 := Real.mul_self_sqrt (show (0 : ℝ) ≤ (N : ℝ) from Nat.cast_nonneg N)
    nlinarith
  have h3 : (3 : ℝ) * (Q : ℝ) ≤ (N : ℝ) := by
    have hQle' : (Q : ℝ) ≤ Real.log (N : ℝ) ^ B := hQle
    nlinarith [h, hsq, hQle']
  have h3nat : ((3 * Q : ℕ) : ℝ) ≤ (N : ℝ) := by
    push_cast
    exact h3
  exact_mod_cast h3nat

/-! ### The leaves -/

/-- LEAF: display (7.1), page 30, for `n ∼ N/3`, against the printed adapted hypothesis.
Class HARD. Theorem 6.5, page 22, applied to `ω_m = χ(t - (Q m + c₀))` and
`L(m) = Q W m + W c₀ + b`, once Hypothesis 6.4 holds with the parameters (7.2); by (2.2) and
Lemma 7.1 this is Hypothesis 6.4 for `e(ξ m)` with `ξ` as in (7.3), proved in Section 10 on the
major arcs, Subsections 10.1 to 10.3, and on the minor arcs, Subsections 10.4 and 10.5, from
Lemmas 8.1, 8.2, 9.1 and 9.2; the numerical input is `H(1/2 - ε, 3/7 - ε, 3 + ε)` of page 22.
The minor arc argument uses the threshold `(log N)^A` with `A` large in terms of `C`, as on
page 29, which is the slot order of this statement. -/
theorem display71_paper_dyad : Display71PaperOn dyad := by
  -- The analytic core: display (7.1), page 30, on the dyad range with the singular product
  -- kept as printed and the range condition `3 Q ≤ N` added. This is Teräväinen's Theorem 6.5,
  -- page 22, applied to `ω_m = χ(t - (Q m + c₀))` and `L(m) = Q W m + W c₀ + b`, once
  -- Hypothesis 6.4 holds with the parameters (7.2); by (2.2) and Lemma 7.1 as printed this is
  -- Hypothesis 6.4 for `e(ξ m)` with `ξ` as in (7.3), proved in Section 10 on the major arcs,
  -- Subsections 10.1 to 10.3, and on the minor arcs, Subsections 10.4 and 10.5, from Lemmas
  -- 8.1, 8.2, 9.1 and 9.2; the numerical input is `H(1/2 - ε, 3/7 - ε, 3 + ε)` of page 22.
  -- This one input is the only remaining step; everything else in the statement below is
  -- discharged mechanically by the assembly that follows.
  have hCore : ∃ δ₁ : ℝ, 0 < δ₁ ∧ ∀ Cc : ℕ, ∃ A : ℕ, ∀ J w : ℕ, 5 ≤ J → wBig ≤ w →
      (Cc : ℝ) ^ 20 ≤ w →
      ∀ ε : ℝ, 0 < ε → ∃ N₀ : ℕ, ∀ χ : ℤ → ℝ, (∀ n, 0 ≤ χ n) →
      ∀ (c : Fin Cc → ℂ) (α : Fin Cc → ℝ), (∀ k, ‖c k‖ ≤ Cc) →
        (∀ n : ℤ, (χ n : ℂ) = ∑ k, c k * eC (α k * n)) →
      ∀ N : ℕ, N₀ ≤ N → ∀ Q : ℕ, 1 ≤ Q → (Q : ℝ) ≤ Real.log N ^ (A * (3 * Cc) ^ Cc) →
      Lemma71Adapted α (WW J w) N A (A * (3 * Cc) ^ Cc) Q → 3 * Q ≤ N →
      ∀ b : ℤ, 0 ≤ b → b < WW J w → Amenable (WW J w) b →
      ∀ t : ℤ, |(t : ℝ)| ≤ 5 * (N : ℝ) / 3 → ∀ c₀ ∈ QRes Q (WW J w) b,
        δ₁ * singularS ((Q : ℤ) * WW J w) (WW J w * c₀ + b) *
            (∑ n ∈ (dyad N).filter (fun n => n % Q = c₀), χ (t - n) - ε * N / Q) ≤
          Real.log ((N : ℝ) / (3 * Q)) ^ ((3 : ℝ) / 2) *
            ∑ n ∈ ((dyad N).filter (fun n : ℕ => Good (WW J w * (n : ℤ) + b))).filter
              (fun n => n % Q = c₀), χ (t - n) := by
    sorry
  obtain ⟨δ₁, hδ₁, hCore⟩ := hCore
  refine ⟨δ₁, hδ₁, fun Cc => ?_⟩
  obtain ⟨A, hA⟩ := hCore Cc
  refine ⟨A, fun J w hJ hw hCw ε hε => ?_⟩
  obtain ⟨N₀, hN₀⟩ := hA J w hJ hw hCw ε hε
  obtain ⟨N₁, hN₁⟩ := dyad_paper_large_N_quarter (A * (3 * Cc) ^ Cc)
  refine ⟨max N₀ N₁, fun χ hχ c α hc hrep N hN Q hQ hQle hAd b hb0 hbW hamen t ht c₀ hc₀ => ?_⟩
  have hQN : 3 * Q ≤ N := hN₁ N (le_trans (le_max_right _ _) hN) Q hQ hQle
  exact hN₀ χ hχ c α hc hrep N (le_trans (le_max_left _ _) hN) Q hQ hQle hAd hQN
    b hb0 hbW hamen t ht c₀ hc₀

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
