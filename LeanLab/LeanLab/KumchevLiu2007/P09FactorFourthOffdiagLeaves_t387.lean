import LeanLab.KumchevLiu2007.Recut893_SPLIT_SPLIT_leaf_block_square_semiprime_

/-!
Split leaves for `leaf_P09_factor_fourth_offdiag_t372` in
`P09NonprincipalFactorFourthLeaves_t372.lean`.
Decomposes the off-diagonal oscillatory fourth-moment estimate for `1 / 10 ≤ B`
into four self-contained steps: the reduction from the off-diagonal real part
to the fourth power integral, the elementary small-value level-set bound via
the mean-square estimate, the intermediate large-value fourth-moment bound,
and the pointwise Vinogradov-Korobov sup-norm bound on the band.
AI wrote the Lean code. Goldbach is open.
-/

namespace LeanLab.KumchevLiu2007.BlockSplit628

open Filter MeasureTheory Set Task556a
open LeanLab.KumchevLiu2007.BlockSplit628.Recut893
open scoped BigOperators Topology
attribute [local instance] Classical.propDecidable

noncomputable section

/-- LEAF. Class EASY. Step 1 of `leaf_P09_factor_fourth_offdiag_t372`.
Off-diagonal to fourth-moment reduction: for any finite set `S` of primes, any
modulus `q`, any Dirichlet character `χ` modulo `q`, and any real endpoints
`a` and `b`, the band integral over `a ≤ |t| ≤ b` of the real part of the
strictly off-diagonal double exponential sum is at most the band integral of
`‖logPolynomial S (fun p => χ p) t‖ ^ 4`. This follows pointwise from the
weighted fourth-moment expansion and nonnegativity of the diagonal norm-square
sum. -/
theorem leaf_P09_offdiag_le_fourth_moment_t387
    (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime)
    (q : ℕ) (χ : DirichletCharacter ℂ q) (a b : ℝ) :
    (∫ t in {t : ℝ | a ≤ |t| ∧ |t| ≤ b},
      (∑ x ∈ S ×ˢ S, ∑ y ∈ S ×ˢ S,
        if x.1 * x.2 = y.1 * y.2 then (0 : ℂ) else
          (χ x.1 * χ x.2) * star (χ y.1 * χ y.2) *
            LeanLab.PNTPort.LargeSieve.e (Real.log ((x.1 * x.2 : ℕ) : ℝ) * t) *
            star (LeanLab.PNTPort.LargeSieve.e (Real.log ((y.1 * y.2 : ℕ) : ℝ) * t))).re) ≤
      ∫ t in {t : ℝ | a ≤ |t| ∧ |t| ≤ b},
        ‖logPolynomial S (fun p => χ p) t‖ ^ 4 := by
  sorry

/-- LEAF. Class EASY. Step 2 of `leaf_P09_factor_fourth_offdiag_t372`.
Small-value level-set bound on the enlarged middle band: for `1 / 10 ≤ B`,
`0 < ε ≤ 7 / 18`, every conductor `2 ≤ q ≤ P`, and every primitive character
`χ` modulo `q`, the fourth-power integral of `logPolynomial S (fun p => χ p) t`
restricted to band points where its norm is at most `Y ^ (3 / 16) * P ^ (-10)`
is at most `Y * P ^ (-12) / 4` for all sufficiently large `X`. Bounding the
fourth power by the threshold squared times the square norm reduces this to
the Montgomery-Vaughan mean-square bound `2 * (2 * T' + M) * S.card`. -/
theorem leaf_P09_fourth_small_values_t387 (B ε : ℝ)
    (hB : 1 / 10 ≤ B) (hε : 0 < ε) (hε' : ε ≤ 7 / 18) :
    ∀ᶠ X : ℝ in atTop, let Y := windowY X ε
      let P := Real.log X ^ B
      let T' := highCutoff Y P * P ^ 2
      let S := factorSupport (Real.sqrt Y) (Task506b.z0 X B ε)
      ∀ (q : ℕ), 2 ≤ q → (q : ℝ) ≤ P →
        ∀ χ : DirichletCharacter ℂ q, χ.IsPrimitive →
          (∫ t in {t : ℝ | P ^ (64 : ℕ) / 2 ≤ |t| ∧ |t| ≤ 2 * T' ∧
              ‖logPolynomial S (fun p => χ p) t‖ ≤ Y ^ (3 / 16 : ℝ) * P ^ (-10 : ℤ)},
            ‖logPolynomial S (fun p => χ p) t‖ ^ 4) ≤
            Y * P ^ (-12 : ℤ) / 4 := by
  sorry

/-- LEAF. Class MEDIUM. Step 3 of `leaf_P09_factor_fourth_offdiag_t372`.
Intermediate large-value fourth-moment bound on the enlarged middle band: for
`1 / 10 ≤ B`, `0 < ε ≤ 7 / 18`, every conductor `2 ≤ q ≤ P`, and every
primitive character `χ` modulo `q`, the fourth-power integral of
`logPolynomial S (fun p => χ p) t` restricted to band points where its norm
lies strictly above `Y ^ (3 / 16) * P ^ (-10)` and at most
`Y ^ (1 / 4) * P ^ (-40)` is at most `Y * P ^ (-12) / 4` for all sufficiently
large `X`. This isolates the large-values and zero-density estimate on the
intermediate amplitude range. -/
theorem leaf_P09_fourth_intermediate_values_t387 (B ε : ℝ)
    (hB : 1 / 10 ≤ B) (hε : 0 < ε) (hε' : ε ≤ 7 / 18) :
    ∀ᶠ X : ℝ in atTop, let Y := windowY X ε
      let P := Real.log X ^ B
      let T' := highCutoff Y P * P ^ 2
      let S := factorSupport (Real.sqrt Y) (Task506b.z0 X B ε)
      ∀ (q : ℕ), 2 ≤ q → (q : ℝ) ≤ P →
        ∀ χ : DirichletCharacter ℂ q, χ.IsPrimitive →
          (∫ t in {t : ℝ | P ^ (64 : ℕ) / 2 ≤ |t| ∧ |t| ≤ 2 * T' ∧
              Y ^ (3 / 16 : ℝ) * P ^ (-10 : ℤ) < ‖logPolynomial S (fun p => χ p) t‖ ∧
              ‖logPolynomial S (fun p => χ p) t‖ ≤ Y ^ (1 / 4 : ℝ) * P ^ (-40 : ℤ)},
            ‖logPolynomial S (fun p => χ p) t‖ ^ 4) ≤
            Y * P ^ (-12 : ℤ) / 4 := by
  sorry

/-- LEAF. Class MEDIUM. Step 4 of `leaf_P09_factor_fourth_offdiag_t372`.
Pointwise sup-norm bound for the twisted prime factor polynomial on the
enlarged middle band: for `1 / 10 ≤ B`, `0 < ε ≤ 7 / 18`, every conductor
`2 ≤ q ≤ P`, every primitive character `χ` modulo `q`, and every frequency `t`
with `P ^ 64 / 2 ≤ |t| ≤ 2 * T'`, the norm `‖logPolynomial S (fun p => χ p) t‖`
is at most `Y ^ (1 / 4) * P ^ (-40)` for all sufficiently large `X`. This
isolates the Vinogradov-Korobov zero-free region and Perron-formula bound that
eliminates amplitudes above `Y ^ (1 / 4) * P ^ (-40)`. -/
theorem leaf_P09_factor_poly_sup_bound_t387 (B ε : ℝ)
    (hB : 1 / 10 ≤ B) (hε : 0 < ε) (hε' : ε ≤ 7 / 18) :
    ∀ᶠ X : ℝ in atTop, let Y := windowY X ε
      let P := Real.log X ^ B
      let T' := highCutoff Y P * P ^ 2
      let S := factorSupport (Real.sqrt Y) (Task506b.z0 X B ε)
      ∀ (q : ℕ), 2 ≤ q → (q : ℝ) ≤ P →
        ∀ χ : DirichletCharacter ℂ q, χ.IsPrimitive →
          ∀ t : ℝ, P ^ (64 : ℕ) / 2 ≤ |t| → |t| ≤ 2 * T' →
            ‖logPolynomial S (fun p => χ p) t‖ ≤ Y ^ (1 / 4 : ℝ) * P ^ (-40 : ℤ) := by
  sorry

end

end LeanLab.KumchevLiu2007.BlockSplit628
