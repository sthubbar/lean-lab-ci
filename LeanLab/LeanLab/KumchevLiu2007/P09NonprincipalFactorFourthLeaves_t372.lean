import LeanLab.KumchevLiu2007.Recut893_SPLIT_SPLIT_leaf_block_square_semiprime_

/-!
Split leaves for `leaf_P09_nonprincipal_factor_fourth_moment_t369` in
`P09NonprincipalOneWidthLeaves_t369.lean`.
Decomposes the fourth moment of the twisted prime factor polynomial on the
enlarged middle band into the diagonal and off-diagonal decomposition, the
diagonal pair-count bound, the elementary small-exponent range `B < 1 / 10`,
and the off-diagonal oscillatory core for `1 / 10 ≤ B`.
AI wrote the Lean code. Goldbach is open.
-/

namespace LeanLab.KumchevLiu2007.BlockSplit628

open Filter MeasureTheory Set Task556a
open LeanLab.KumchevLiu2007.BlockSplit628.Recut893
open scoped BigOperators Topology
attribute [local instance] Classical.propDecidable

noncomputable section

/-- LEAF. Class EASY. Step 1 of `leaf_P09_nonprincipal_factor_fourth_moment_t369`.
Diagonal and off-diagonal decomposition for the fourth moment of a prime
logarithmic polynomial: for any finite set `S` of primes, any coefficient
function `c` bounded in norm by one on `S`, and any real band endpoints `a`
and `b`, the integral of the fourth power of `logPolynomial S c t` over
`a ≤ |t| ≤ b` is at most the band integral of the diagonal pair count plus
the band integral of the real part of the off-diagonal double exponential sum. -/
theorem leaf_P09_factor_fourth_decompose_t372
    (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime)
    (c : ℕ → ℂ) (hc : ∀ p ∈ S, ‖c p‖ ≤ 1) (a b : ℝ) :
    (∫ t in {t : ℝ | a ≤ |t| ∧ |t| ≤ b}, ‖logPolynomial S c t‖ ^ 4) ≤
      (∫ t in {t : ℝ | a ≤ |t| ∧ |t| ≤ b},
        (∑ x ∈ S ×ˢ S, ∑ y ∈ S ×ˢ S,
          if x.1 * x.2 = y.1 * y.2 then (1 : ℝ) else 0)) +
      (∫ t in {t : ℝ | a ≤ |t| ∧ |t| ≤ b},
        (∑ x ∈ S ×ˢ S, ∑ y ∈ S ×ˢ S,
          if x.1 * x.2 = y.1 * y.2 then (0 : ℂ) else
            (c x.1 * c x.2) * star (c y.1 * c y.2) *
              LeanLab.PNTPort.LargeSieve.e (Real.log ((x.1 * x.2 : ℕ) : ℝ) * t) *
              star (LeanLab.PNTPort.LargeSieve.e (Real.log ((y.1 * y.2 : ℕ) : ℝ) * t))).re) := by
  sorry

/-- LEAF. Class EASY. Step 2 of `leaf_P09_nonprincipal_factor_fourth_moment_t369`.
Diagonal band bound for the prime factor fourth moment: for positive B and
epsilon, the integral over the enlarged frequency band `P ^ 64 / 2 ≤ |t| ≤ 2 * T'`
of the diagonal count of ordered prime pairs in `factorSupport (Real.sqrt Y) z0`
with equal product is at most half of `Y * P ^ (-12 : ℤ)` for all sufficiently
large X. Unique prime factorization bounds the diagonal count by `2 * S.card ^ 2`,
the band measure is at most `4 * T'`, and `Y ^ (7 / 8) * P ^ 8` is eventually
dominated by `Y * P ^ (-12) / 2`. -/
theorem leaf_P09_factor_fourth_diagonal_t372 (B ε : ℝ)
    (hB : 0 < B) (hε : 0 < ε) :
    ∀ᶠ X : ℝ in atTop, let Y := windowY X ε
      let P := Real.log X ^ B
      let T' := highCutoff Y P * P ^ 2
      let S := factorSupport (Real.sqrt Y) (Task506b.z0 X B ε)
      (∫ t in {t : ℝ | P ^ (64 : ℕ) / 2 ≤ |t| ∧ |t| ≤ 2 * T'},
        (∑ x ∈ S ×ˢ S, ∑ y ∈ S ×ˢ S,
          if x.1 * x.2 = y.1 * y.2 then (1 : ℝ) else 0)) ≤
        Y * P ^ (-12 : ℤ) / 2 := by
  sorry

/-- LEAF. Class MEDIUM. Step 3 of `leaf_P09_nonprincipal_factor_fourth_moment_t369`.
Small-exponent fourth moment on the enlarged middle band: for `0 < B < 1 / 10`
and positive `ε`, the Chebyshev prime count and the Montgomery-Vaughan mean
value theorem applied to the square of the prime factor polynomial bound the
fourth moment over `P ^ 64 / 2 ≤ |t| ≤ 2 * T'` by `Y * P ^ (-12 : ℤ)` for all
sufficiently large X and every primitive Dirichlet character of modulus `q ≥ 2`
up to `P`. -/
theorem leaf_P09_factor_fourth_small_B_t372 (B ε : ℝ)
    (hB : 0 < B) (hB' : B < 1 / 10) (hε : 0 < ε) :
    ∀ᶠ X : ℝ in atTop, let Y := windowY X ε
      let P := Real.log X ^ B
      let T' := highCutoff Y P * P ^ 2
      ∀ (q : ℕ), 2 ≤ q → (q : ℝ) ≤ P →
        ∀ χ : DirichletCharacter ℂ q, χ.IsPrimitive →
          (∫ t in {t : ℝ | P ^ (64 : ℕ) / 2 ≤ |t| ∧ |t| ≤ 2 * T'},
            ‖logPolynomial (factorSupport (Real.sqrt Y) (Task506b.z0 X B ε))
              (fun p => χ p) t‖ ^ 4) ≤ Y * P ^ (-12 : ℤ) := by
  sorry

/-- LEAF. Class MEDIUM. Step 4 of `leaf_P09_nonprincipal_factor_fourth_moment_t369`.
Off-diagonal oscillatory fourth-moment bound for `1 / 10 ≤ B`: for positive `ε`
at most `7 / 18`, every conductor `q` from `2` to `P`, and every primitive
Dirichlet character `χ` modulo `q`, the band integral over
`P ^ 64 / 2 ≤ |t| ≤ 2 * T'` of the real part of the off-diagonal double
exponential sum for `factorSupport (Real.sqrt Y) (Task506b.z0 X B ε)` is at
most `Y * P ^ (-12 : ℤ) / 2` for all sufficiently large X. -/
theorem leaf_P09_factor_fourth_offdiag_t372 (B ε : ℝ)
    (hB : 1 / 10 ≤ B) (hε : 0 < ε) (hε' : ε ≤ 7 / 18) :
    ∀ᶠ X : ℝ in atTop, let Y := windowY X ε
      let P := Real.log X ^ B
      let T' := highCutoff Y P * P ^ 2
      let S := factorSupport (Real.sqrt Y) (Task506b.z0 X B ε)
      ∀ (q : ℕ), 2 ≤ q → (q : ℝ) ≤ P →
        ∀ χ : DirichletCharacter ℂ q, χ.IsPrimitive →
          (∫ t in {t : ℝ | P ^ (64 : ℕ) / 2 ≤ |t| ∧ |t| ≤ 2 * T'},
            (∑ x ∈ S ×ˢ S, ∑ y ∈ S ×ˢ S,
              if x.1 * x.2 = y.1 * y.2 then (0 : ℂ) else
                (χ x.1 * χ x.2) * star (χ y.1 * χ y.2) *
                  LeanLab.PNTPort.LargeSieve.e (Real.log ((x.1 * x.2 : ℕ) : ℝ) * t) *
                  star (LeanLab.PNTPort.LargeSieve.e (Real.log ((y.1 * y.2 : ℕ) : ℝ) * t))).re) ≤
            Y * P ^ (-12 : ℤ) / 2 := by
  sorry

end

end LeanLab.KumchevLiu2007.BlockSplit628
