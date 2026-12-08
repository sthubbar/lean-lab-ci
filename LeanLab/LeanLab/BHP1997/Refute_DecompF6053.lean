/-
Refutation of `Decomp312a.leaf_nonprincipal_window_sum_F6053` in `DecompF6053.lean`,
P0069 Baker Harman Pintz 1997 pages 24 to 27, display 4.2.
AGY task136.

`leaf_nonprincipal_window_sum_F6053` quantifies over every coefficient family `c0` with no
hypothesis at all, asserting that the unnormalised character-weighted window sum over
`(x - referenceWidth x, x]` is at most `C * referenceWidth x * (log x)^(-A)` for every
non-principal character of modulus `q ≤ (log x)^A`. Dividing by the positive width
`referenceWidth x` recovers `leaf_nonprincipal_reference_average`, which is already
refuted in `Refute_leaf_reference_average_S2.lean` by the spike family `c0 x k = x ^ 2`
at `k = ⌊x⌋₊` and zero elsewhere, with `A = 1`, `q = 4`, the non-principal character mod 4,
and `x = p` a sufficiently large prime.

No sealed statement on main is changed. This file imports only
`Refute_leaf_reference_average_S2` and proves the negation cleanly with no sorry.
AI wrote the Lean code. Binary Goldbach is open.
-/
import LeanLab.BHP1997.Refute_leaf_reference_average_S2

namespace LeanLab.BHP1997.RefuteDecompF6053
open Classical Complex
open LeanLab.BHP1997.DecompC165b LeanLab.BHP1997.Decomp312c
open scoped BigOperators

/-- FALSE as stated: `Decomp312a.leaf_nonprincipal_window_sum_F6053` of `DecompF6053.lean`
cannot hold for every coefficient family `c0`. Dividing by `referenceWidth x > 0` for
`x ≥ max X 1` would yield `leaf_nonprincipal_reference_average`, contradicting
`S2ReferenceFalse.leaf_nonprincipal_reference_average_false` via the spike family
`c0 x k = if k = ⌊x⌋₊ then x ^ 2 else 0` at `A = 1`, `q = 4`, `χ = χ₄`, and large prime
`x = p`. -/
theorem leaf_nonprincipal_window_sum_F6053_false :
    ¬ ∀ c0 : ℝ → ℕ → ℝ,
      ∀ A : ℝ, 0 < A → ∃ C X : ℝ, ∀ x : ℝ, X ≤ x → ∀ q : ℕ,
        1 ≤ q → (q : ℝ) ≤ Real.log x ^ A →
        ∀ χ : DirichletCharacter ℂ q, χ ≠ 1 →
          ‖∑ k ∈ Finset.Ioc ⌊x - referenceWidth x⌋₊ ⌊x⌋₊,
            (section4SiftedFamily c0 x k : ℂ) * χ (k : ZMod q)‖ ≤
              C * referenceWidth x * Real.log x ^ (-A) := by
  intro h
  apply S2ReferenceFalse.leaf_nonprincipal_reference_average_false
  intro c0 A hA
  obtain ⟨C, X, hsum⟩ := h c0 A hA
  refine ⟨C, max X 1, ?_⟩
  intro x hx q hq hlog χ hχ
  have hxX : X ≤ x := le_trans (le_max_left _ _) hx
  have hx1 : 1 ≤ x := le_trans (le_max_right _ _) hx
  have hx0 : 0 < x := by linarith
  have hw0 : 0 < referenceWidth x := referenceWidth_pos hx0
  rw [referenceAverage, norm_div, Complex.norm_real, Real.norm_of_nonneg hw0.le,
    div_le_iff₀ hw0]
  calc
    _ ≤ C * referenceWidth x * Real.log x ^ (-A) :=
      hsum x hxX q hq hlog χ hχ
    _ = C * Real.log x ^ (-A) * referenceWidth x := by ring

end LeanLab.BHP1997.RefuteDecompF6053
