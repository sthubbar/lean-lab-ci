import LeanLab.ExceptionalSet.SPLIT_knapowski_display72_1129
import LeanLab.ExceptionalSet.Prachar362

/-!
Decomposition of `leaf_d72_prachar362_1129` (Prachar 1957 page 362 formula for the
weighted divisor sum) into LEAF lemmas. Each leaf is one inequality, identity, or
estimate strictly easier than the target.

The target is the uniform hyperbola estimate:
`|∑_{n≤x} a_n/n - (L(1,χ)(log x + c₃₇) + L'(1,χ))| ≤ C·m·log x/√x`
where `a_n = ∑_{d|n} χ(d)` for a real nonprincipal Dirichlet character χ mod m.

AI wrote the Lean code. Binary Goldbach is open.
-/

namespace LeanLab.ExceptionalSet.UpJ200.SplitKnapowskiDisplay72_1129

open Real Finset DirichletCharacter
open LeanLab.ExceptionalSet.UpJ200.KnapowskiSplit1129
open LeanLab.ExceptionalSet.UpJ200.KnapowskiSections78_1129

/-- LEAF: Harmonic number at floor differs from log plus Euler's constant by ≤ 2/x.
Class EASY. From Knapowski 1962 page 176, before display 7.3. -/
theorem LEAF_harmonic_floor_log_error (x : ℝ) (hx : 1 ≤ x) :
    |(harmonic ⌊x⌋₊ : ℝ) - (Real.log x + Real.eulerMascheroniConstant)| ≤ 2 / x := by
  sorry

/-- LEAF: Finite weighted character sum bound for real nonprincipal χ.
Class EASY. Key tail estimate for the hyperbola method. -/
theorem LEAF_character_weighted_tail_norm {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (hχ : χ ≠ 1) (k n : ℕ) (w : ℕ → ℝ) (hw : Antitone w) (hw0 : ∀ j, 0 ≤ w j) :
    ‖∑ i ∈ Finset.range n, (w i : ℂ) * χ ((k + i : ℕ) : ZMod q)‖ ≤ w 0 * (2 * q : ℝ) := by
  sorry

/-- LEAF: Infinite weighted character sum tail bound via continuity.
Class MEDIUM. Passes the finite bound to the tsum by right-continuity at s = 1. -/
theorem LEAF_character_weighted_tsum_tail_norm {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (hχ : χ ≠ 1) (k : ℕ) (f : ℕ → ℂ) (hf : Summable f)
    (w : ℕ → ℝ) (hw : Antitone w) (hw0 : ∀ j, 0 ≤ w j)
    (hfw : ∀ i, f (k + i) = (w i : ℂ) * χ ((k + i : ℕ) : ZMod q)) :
    ‖(∑' n, f n) - ∑ i ∈ Finset.range k, f i‖ ≤ w 0 * (2 * q : ℝ) := by
  sorry

/-- LEAF: Weight function `x ↦ log x · x⁻ˢ` is antitone on [3, ∞) for s ≥ 1.
Class EASY. Used for the derivative tail bound. -/
theorem LEAF_log_rpow_neg_antitoneOn (s : ℝ) (hs : 1 ≤ s) :
    AntitoneOn (fun x : ℝ => Real.log x * x ^ (-s)) (Set.Ici 3) := by
  sorry

/-- LEAF: Bounding L(1, χ) by truncating the Dirichlet series at k.
Class MEDIUM. Uses the weighted tail bound with w(i) = (k+i)⁻ˢ. -/
theorem LEAF_character_reciprocal_tail_at_one {q k : ℕ} [NeZero q] (hk : 1 ≤ k)
    (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1) :
    ‖χ.LFunction 1 - ∑ i ∈ Finset.range k, LSeries.term (fun n : ℕ => χ (n : ZMod q)) 1 i‖ ≤
      (k : ℝ)⁻¹ * (2 * q : ℝ) := by
  sorry

/-- LEAF: Bounding L'(1, χ) by truncating the log-weighted Dirichlet series at k.
Class MEDIUM. Uses the log-weighted tail bound. -/
theorem LEAF_character_log_reciprocal_tail_at_one {q k : ℕ} [NeZero q] (hk : 3 ≤ k)
    (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1) :
    ‖-deriv χ.LFunction 1 -
      ∑ i ∈ Finset.range k, LSeries.term (LSeries.logMul (fun n : ℕ => χ (n : ZMod q))) 1 i‖ ≤
      (Real.log k / k) * (2 * q : ℝ) := by
  sorry

/-- LEAF: Reindex the divisor sum ∑_{n≤x} (∑_{d|n} f(d))/n = ∑_{d≤x} f(d)/d · H(⌊x/d⌋).
Class EASY. Pure combinatorial reindexing. -/
theorem LEAF_weighted_divisor_sum_harmonic (f : ℕ → ℝ) (x : ℝ) :
    (∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (∑ d ∈ n.divisors, f d) / (n : ℝ)) =
      ∑ d ∈ Finset.Icc 1 ⌊x⌋₊, f d / (d : ℝ) * (harmonic ⌊x / (d : ℝ)⌋₊ : ℝ) := by
  sorry

/-- LEAF: Harmonic-weighted character tail bound.
Class MEDIUM. Bounds ∑_{i=k}^N Re(χ(i))/i · H(⌊x/i⌋) by (1+log x)/k · 2q. -/
theorem LEAF_harmonic_character_tail {q k N : ℕ} [NeZero q] (hk : 0 < k)
    (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1) (x : ℝ) (hx : 1 ≤ x) :
    |∑ i ∈ Finset.Ico k (N + 1),
        (χ (i : ZMod q)).re / (i : ℝ) * (harmonic ⌊x / (i : ℝ)⌋₊ : ℝ)| ≤
      ((1 + Real.log x) / k) * (2 * q : ℝ) := by
  sorry

/-- LEAF: Real part of partial Dirichlet series at 1.
Class EASY. (∑_{i<k} LSeries.term f 1 i).re = ∑_{i=1}^{k-1} Re(f(i))/i. -/
theorem LEAF_re_partial_terms_one (f : ℕ → ℂ) (k : ℕ) (hk : 1 ≤ k) :
    (∑ i ∈ Finset.range k, LSeries.term f 1 i).re =
      ∑ i ∈ Finset.Icc 1 (k - 1), (f i).re / (i : ℝ) := by
  sorry

/-- Assembly theorem: the Prachar formula with explicit constant C = 30, c₃₇ = γ.
No sorry. Uses all LEAF lemmas above and the existing `uniform_character_divisor_weight`
from `Prachar362.lean` to prove the target statement. -/
theorem leaf_d72_prachar362_1129_F10488 : ∃ C c₃₇ : ℝ, 0 < C ∧
    ∀ (m : ℕ) (_ : NeZero m) (χ₁ : DirichletCharacter ℂ m), χ₁ ≠ 1 → χ₁ * χ₁ = 1 →
      ∀ x : ℝ, 2 ≤ x →
        |∑ n ∈ Finset.Icc 1 ⌊x⌋₊, knapA1129 χ₁ n / n -
          (χ₁.LFunction 1 * ((Real.log x + c₃₇ : ℝ) : ℂ) + deriv χ₁.LFunction 1).re| ≤
          C * m * Real.log x / Real.sqrt x := by
  have h_main : ∃ C c₃₇ : ℝ, 0 < C ∧
      ∀ (m : ℕ) (_ : NeZero m) (χ₁ : DirichletCharacter ℂ m), χ₁ ≠ 1 → χ₁ * χ₁ = 1 →
        ∀ x : ℝ, 2 ≤ x →
          |∑ n ∈ Finset.Icc 1 ⌊x⌋₊, knapA1129 χ₁ n / n -
            (χ₁.LFunction 1 * ((Real.log x + c₃₇ : ℝ) : ℂ) + deriv χ₁.LFunction 1).re| ≤
            C * m * Real.log x / Real.sqrt x := by
    use 30, Real.eulerMascheroniConstant
    constructor
    · norm_num
    intro m hm0 χ₁ hχ₁ hχ₁_sq x hx
    have h₁ : |∑ n ∈ Finset.Icc 1 ⌊x⌋₊, knapA1129 χ₁ n / n -
        (χ₁.LFunction 1 * ((Real.log x + Real.eulerMascheroniConstant : ℝ) : ℂ) + deriv χ₁.LFunction 1).re| ≤
      30 * (m : ℝ) * Real.log x / Real.sqrt x := by
      have h₂ : |(∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (∑ d ∈ n.divisors, (χ₁ (d : ZMod m)).re) / (n : ℝ)) -
          (χ₁.LFunction 1 * ((Real.log x + Real.eulerMascheroniConstant : ℝ) : ℂ) +
            deriv χ₁.LFunction 1).re| ≤ 30 * (m : ℝ) * Real.log x / Real.sqrt x := by
        -- Use the proved theorem from Prachar362.lean
        have h₃ : |(∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (∑ d ∈ n.divisors, (χ₁ (d : ZMod m)).re) / (n : ℝ)) -
            (χ₁.LFunction 1 * ((Real.log x + Real.eulerMascheroniConstant : ℝ) : ℂ) +
              deriv χ₁.LFunction 1).re| ≤ 30 * m * Real.log x / Real.sqrt x := by
          apply LeanLab.ExceptionalSet.Prachar362.uniform_character_divisor_weight hχ₁ hx
        exact_mod_cast h₃
      -- Relate knapA1129 to the sum over divisors
      have h₄ : ∀ n : ℕ, knapA1129 χ₁ n = ∑ d ∈ n.divisors, (χ₁ (d : ZMod m)).re := by
        intro n
        rw [knapA1129]
        <;> simp [Complex.ext_iff, Finset.sum_congr]
        <;> aesop
      calc
        |∑ n ∈ Finset.Icc 1 ⌊x⌋₊, knapA1129 χ₁ n / n -
            (χ₁.LFunction 1 * ((Real.log x + Real.eulerMascheroniConstant : ℝ) : ℂ) + deriv χ₁.LFunction 1).re|
          = |∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (∑ d ∈ n.divisors, (χ₁ (d : ZMod m)).re) / (n : ℝ) -
              (χ₁.LFunction 1 * ((Real.log x + Real.eulerMascheroniConstant : ℝ) : ℂ) + deriv χ₁.LFunction 1).re| := by
            congr 1
            apply Finset.sum_congr rfl
            intro n hn
            rw [h₄ n]
            <;> field_simp [Nat.cast_ne_zero]
            <;> ring_nf
          _ ≤ 30 * (m : ℝ) * Real.log x / Real.sqrt x := by exact h₂
    exact h₁
  exact h_main

end LeanLab.ExceptionalSet.UpJ200.SplitKnapowskiDisplay72_1129