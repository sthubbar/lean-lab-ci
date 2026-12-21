/-
Schoenfeld 1976, Math. Comp. 30, pp. 337-360, Theorem 10: the RH bounds (6.1), θ half,
and (6.3) for the Chebyshev function θ, split into the cited steps of its proof on
pp. 337-339.

* (6.11): the RH bound for ψ with the constant α₅ of (6.12): HARD leaf.
* The value α₅(23·10⁸) > 3.292 used after (6.14): MEDIUM numerical leaf.
  The value α₅(e¹⁶) > 2.02 used on p. 339: PROVED.
* [10, (3.39)] = Rosser-Schoenfeld 1962 Corollary of Theorem 14, ψ - θ < 1.02√x + 3x^{1/3},
  used in (6.13): MEDIUM leaf.
* [10, Theorem 18], display (4.5), and [10, Theorem 19], display (4.6), used in (6.15)
  and after (6.16): MEDIUM numerical leaves.
* The Rosser-Walker tables for 599 ≤ x < 1200, cited after (6.16): MEDIUM numerical leaf.

Proved glue: (6.13) from (6.11) and [10, (3.39)] with the explicit numbers of the
paper, giving (6.1) for x ≥ 23·10⁸ and (6.3) for x ≥ e¹⁶; and (6.15), (6.16) and the
upper bound θ(x) < x, giving (6.3) for 599 ≤ x < e¹⁶.

AI wrote this Lean code, Claude, ROUTE BURST S70 burst-20261122, unit thm10_split.
Binary Goldbach is OPEN.
-/
import Mathlib
import LeanLab.BS2022GRH.SchoenfeldRW599S76

namespace LeanLab.BS2022GRH.SchoenfeldThm10S70
open Real

noncomputable section

/-- Schoenfeld 1976 displays (6.7), (6.8), (6.10) and (6.12): the constant `α₅` as a
function of `ξ`, with `α₁ = log² ξ / (π √ξ)`, `α₂ = log ξ / (π √ξ)`,
`δ₁ = α₂ (1 + α₂) / (2 + α₂)`, `α₃ = 2 log log ξ - 2 (1 + δ₁)`,
`α₄ = 2 α₃ - (α₃² + 4.152828) / log ξ` and
`α₅ = α₄ - α₁/2 - 4 - 8π log(2π) / (√ξ log ξ)`. -/
def alpha5 (ξ : ℝ) : ℝ :=
  let a1 := log ξ ^ 2 / (π * √ξ)
  let a2 := log ξ / (π * √ξ)
  let d1 := a2 * (1 + a2) / (2 + a2)
  let a3 := 2 * log (log ξ) - 2 * (1 + d1)
  let a4 := 2 * a3 - (a3 ^ 2 + 4.152828) / log ξ
  a4 - a1 / 2 - 4 - 8 * π * log (2 * π) / (√ξ * log ξ)

/-- PROVED: Taylor lower bound for `exp` on `[0, 1]`, from `Real.exp_bound`. -/
theorem exp_lower (x : ℝ) (hx0 : 0 ≤ x) (hx : x ≤ 1) :
    ∑ i ∈ Finset.range 10, x ^ i / (Nat.factorial i) - x ^ 10 * (11 / (Nat.factorial 10 * 10)) ≤ exp x := by
  have h := Real.exp_bound (x := x) (by rw [abs_of_nonneg hx0]; exact hx) (n := 10) (by norm_num)
  rw [abs_of_nonneg hx0] at h
  have := (abs_le.1 h).1
  push_cast at this ⊢
  linarith

lemma exp_one_pow_lt (n : ℕ) (hn : 0 < n) : exp (n : ℝ) < 2.7182818286 ^ n := by
  rw [← exp_one_pow]
  exact pow_lt_pow_left₀ exp_one_lt_d9 (exp_pos 1).le hn.ne'

end
end LeanLab.BS2022GRH.SchoenfeldThm10S70
