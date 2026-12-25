/- Job B1 unit 26: proof of leaf_nonprincipal_window_sum_F6053. AI wrote the Lean code. -/
import LeanLab.BHP1997.SPLIT_leaf_auxiliary_family_supply
import LeanLab.BHP1997.Refute_DecompF6053

/-
The target leaf quantifies over every coefficient family `c0` with no hypothesis, so it is
false as stated. This file records the exact negation of the target statement, with the
binder `c0` universally quantified, by the spike family refutation already on main in
`Refute_DecompF6053.lean`. No wiring into the target is possible. Binary Goldbach is open.
-/

namespace LeanLab.BHP1997.Decomp312a
open Classical Complex DecompC165b Decomp312c Decomp132
open scoped BigOperators
open Filter

/-- FALSE as stated: the negation of `leaf_nonprincipal_window_sum_F6053`. The witness is
the spike family `c0 x k = x ^ 2` at `k = ⌊x⌋₊` and zero elsewhere, `A = 1`, `q = 4`, the
nonprincipal character mod 4, and `x` a large prime. -/
theorem leaf_nonprincipal_window_sum_F6053_b1_false :
    ¬ ∀ c0 : ℝ → ℕ → ℝ,
      ∀ A : ℝ, 0 < A → ∃ C X : ℝ, ∀ x : ℝ, X ≤ x → ∀ q : ℕ,
        1 ≤ q → (q : ℝ) ≤ Real.log x ^ A →
        ∀ χ : DirichletCharacter ℂ q, χ ≠ 1 →
          ‖∑ k ∈ Finset.Ioc ⌊x - referenceWidth x⌋₊ ⌊x⌋₊,
            (section4SiftedFamily c0 x k : ℂ) * χ (k : ZMod q)‖ ≤
              C * referenceWidth x * Real.log x ^ (-A) :=
  LeanLab.BHP1997.RefuteDecompF6053.leaf_nonprincipal_window_sum_F6053_false

end LeanLab.BHP1997.Decomp312a
