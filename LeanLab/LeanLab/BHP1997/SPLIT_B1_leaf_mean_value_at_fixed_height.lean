/- Job B1 unit 43: proof of leaf_mean_value_at_fixed_height. AI wrote the Lean code. -/
/-
The target statement is false. This file restates its negation verbatim and closes it
with the existing checked refutation `leaf_mean_value_at_fixed_height_false` from
Refute_leaf_mean_value_at_fixed_height, which uses the bounded cosine and sine families
coherent at the lower height. That module imports the target file, so no wiring is
possible and none is intended. Goldbach is open.
-/
import LeanLab.BHP1997.Refute_leaf_mean_value_at_fixed_height

namespace LeanLab.BHP1997.Decomp312a
open Classical Complex DecompC165b Decomp312c Decomp132
open scoped BigOperators
open Filter

theorem leaf_mean_value_at_fixed_height_b1_false :
    ¬ (∀ (B0 : ℝ) (hB0 : 1 ≤ B0) (ε : ℝ) (hε : 0 < ε) (hε10 : ε ≤ 1 / 10)
    (c0 : ℝ → ℕ → ℝ)
    (hc0 : ∃ C : ℝ, ∀ x k, |section4SiftedFamily c0 x k| ≤
      C * ((k.divisors.card : ℕ) : ℝ) ^ B0)
    (σ : ℝ) (hσ : σ ∈ ({-1, 1} : Finset ℝ)),
    ∀ A : ℝ, 0 < A → ∃ C X : ℝ, ∀ x : ℝ, X ≤ x → ∀ q : ℕ,
      1 ≤ q → (q : ℝ) ≤ Real.log x ^ A → ∀ χ : DirichletCharacter ℂ q,
        (∫ t in (Real.exp (Real.log x ^ (1 / 3 : ℝ)))..(x ^ (0.45 - 2 * ε / 3)),
          ‖∑ k ∈ Finset.Ioc ⌊x / 2⌋₊ ⌊2 * x⌋₊,
            (section4SiftedFamily c0 x k : ℂ) * χ (k : ZMod q) /
              (k : ℂ) ^ Thm4.half (σ * t)‖) ≤
          C * x ^ (1 / 2 : ℝ) * Real.log x ^ (-A)) :=
  leaf_mean_value_at_fixed_height_false

end LeanLab.BHP1997.Decomp312a
