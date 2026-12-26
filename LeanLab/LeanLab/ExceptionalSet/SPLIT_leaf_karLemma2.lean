import LeanLab.ExceptionalSet.KaracubaSplit

/-!
Split of `LeanLab.ExceptionalSet.U1539.KaracubaSplit.leaf_karLemma2`, the estimate of a Weyl sum
from a rational approximation of one coefficient, Karacuba's Lemma 2, p. 243-244.

The statement there is a single inequality. Under `1 ≤ n`, `0 < m`, `0 < P`, `2 ≤ r ≤ n + 1`, a
rational approximation `α r = a/q + θ/q²` of the coefficient of `x^r` with coprime `a, q`,
`1 < q < P^r` and `|θ| ≤ 1`, the Weyl sum `Σ_{x=1}^{P} e(m Σ_{j ≤ n+1} α_j x^j)` is smaller than
`(8n)^(n l/2) · m^(2ρ/τ) · P^(1-ρ)`, where `τ` is `karTau P q r`, `l = log(12 n (n+1)/τ)` and
`ρ = τ/(3 n² l)`.

`karTau` is defined by three cases in the size of the denominator `q` against the powers
`P^1, ..., P^(r-1)` of the range, which are the diminishing ranges of the method, and `τ` is the
quantity that case produces. The split is that case analysis, one leaf per case, each stating the
same bound with `τ` already at its value for its own case:

* `leaf_karLemma2_q_small`, `q ≤ P`: there `τ = log q / log P`, so the saving is
  `ρ = log q / (3 n² l log P)`;
* `leaf_karLemma2_q_unit`, `P < q ≤ P^(r-1)`: there `τ = 1`, so `l = log(12 n (n+1))` and
  `ρ = 1/(3 n² l)`;
* `leaf_karLemma2_q_large`, `P^(r-1) < q`: there `τ = r - log q / log P`.

The three ranges of `q` are disjoint and cover every `q` with `1 < q < P^r`, so each leaf is one
estimate on one range, strictly weaker than the target, and the three together lose nothing.
`P = 1` lies in no range, because `1 < q < P^r = 1` has no solution, so the `log P` in the first
and third ranges is never a Lean division by zero. Each range is inhabited: `n = 1, P = 8, r = 2,
q = 2` lies in the first, `n = 2, P = 2, r = 3, q = 3` in the second, and `n = 1, P = 2, r = 2,
q = 3` in the third.

The assembly `leaf_karLemma2_split` splits on `q ≤ P` and then on `q ≤ P^(r-1)`, rewrites
`karTau` by the matching branch of its definition, and applies the leaf of the case at hand. It
uses no further input, and the statement of the target is left exactly as it is.

AI wrote this Lean code. Binary Goldbach is OPEN.
-/

namespace LeanLab.ExceptionalSet.U1539.KaracubaSplit

open LeanLab.ExceptionalSet.U1539

/-- LEAF. The first range of the estimate, `q ≤ P`: for `1 ≤ n`, `0 < m`, `0 < P`, `2 ≤ r ≤ n+1`,
a coefficient `α r = a/q + θ/q²` with `(a, q) = 1`, `1 < q < P^r`, `|θ| ≤ 1` and `q ≤ P`, the Weyl
sum is smaller than `(8n)^(n l/2) · m^(2ρ/τ) · P^(1-ρ)` with `τ = log q / log P`, `l` and `ρ` as
written below. This is the target's inequality on the small denominator range only, with `τ` at the
value `karTau` gives there; it asks for nothing on the other two ranges. Nonempty: `n = 1, m = 1,
P = 8, r = 2, a = 1, q = 2, θ = 0, α 2 = 1/2, α 1 = 0`. -/
theorem leaf_karLemma2_q_small :
    ∀ n m P : ℕ, 1 ≤ n → 0 < m → 0 < P → ∀ α : ℕ → ℝ, ∀ r : ℕ, 2 ≤ r → r ≤ n + 1 →
      ∀ (a : ℤ) (q : ℕ) (θ : ℝ), Int.gcd a q = 1 → 1 < q → (q : ℝ) < (P : ℝ) ^ r → |θ| ≤ 1 →
        α r = a / q + θ / (q : ℝ) ^ 2 → (q : ℝ) ≤ (P : ℝ) →
        let τ := Real.log (q : ℝ) / Real.log (P : ℝ)
        let l := Real.log (12 * n * (n + 1) / τ)
        let ρ := τ / (3 * (n : ℝ) ^ 2 * l)
        ‖∑ x ∈ Finset.Icc 1 P, eC (m * ∑ j ∈ Finset.Icc 1 (n + 1), α j * (x : ℝ) ^ j)‖ <
          (8 * n : ℝ) ^ (0.5 * n * l) * (m : ℝ) ^ (2 * ρ / τ) * (P : ℝ) ^ (1 - ρ) := by
  sorry

/-- LEAF. The second range of the estimate, `P < q ≤ P^(r-1)`: under the same hypotheses on
`n, m, P, r, α, a, q, θ` plus `P < q` and `q ≤ P^(r-1)`, the same Weyl sum is smaller than
`(8n)^(n l/2) · m^(2ρ/τ) · P^(1-ρ)` with `τ = 1` there, so `l = log(12 n (n+1))` and
`ρ = 1/(3 n² l)`. This is the second range only; it says nothing about `q ≤ P` or `P^(r-1) < q`.
For `r = 2` the range is empty, as it must be, since `P^(r-1) = P`; it is inhabited for `r ≥ 3`,
for example `n = 2, m = 1, P = 2, r = 3, a = 1, q = 3, θ = 0, α 3 = 1/3, α 1 = α 2 = 0`. -/
theorem leaf_karLemma2_q_unit :
    ∀ n m P : ℕ, 1 ≤ n → 0 < m → 0 < P → ∀ α : ℕ → ℝ, ∀ r : ℕ, 2 ≤ r → r ≤ n + 1 →
      ∀ (a : ℤ) (q : ℕ) (θ : ℝ), Int.gcd a q = 1 → 1 < q → (q : ℝ) < (P : ℝ) ^ r → |θ| ≤ 1 →
        α r = a / q + θ / (q : ℝ) ^ 2 → (P : ℝ) < (q : ℝ) →
        (q : ℝ) ≤ (P : ℝ) ^ (r - 1) →
        let τ := (1 : ℝ)
        let l := Real.log (12 * n * (n + 1) / τ)
        let ρ := τ / (3 * (n : ℝ) ^ 2 * l)
        ‖∑ x ∈ Finset.Icc 1 P, eC (m * ∑ j ∈ Finset.Icc 1 (n + 1), α j * (x : ℝ) ^ j)‖ <
          (8 * n : ℝ) ^ (0.5 * n * l) * (m : ℝ) ^ (2 * ρ / τ) * (P : ℝ) ^ (1 - ρ) := by
  sorry

/-- LEAF. The third range of the estimate, `P^(r-1) < q`: under the same hypotheses on
`n, m, P, r, α, a, q, θ` plus `P < q` and `P^(r-1) < q`, the same Weyl sum is smaller than
`(8n)^(n l/2) · m^(2ρ/τ) · P^(1-ρ)` with `τ = r - log q / log P` there. This is the third range
only, the one where the approximation carries the largest `τ`; it says nothing about the two ranges
below it. Nonempty: `n = 1, m = 1, P = 2, r = 2, a = 1, q = 3, θ = 0, α 2 = 1/3, α 1 = 0`, where
`τ = 2 - log 3 / log 2 > 0`. -/
theorem leaf_karLemma2_q_large :
    ∀ n m P : ℕ, 1 ≤ n → 0 < m → 0 < P → ∀ α : ℕ → ℝ, ∀ r : ℕ, 2 ≤ r → r ≤ n + 1 →
      ∀ (a : ℤ) (q : ℕ) (θ : ℝ), Int.gcd a q = 1 → 1 < q → (q : ℝ) < (P : ℝ) ^ r → |θ| ≤ 1 →
        α r = a / q + θ / (q : ℝ) ^ 2 → (P : ℝ) < (q : ℝ) →
        (P : ℝ) ^ (r - 1) < (q : ℝ) →
        let τ := (r : ℝ) - Real.log (q : ℝ) / Real.log (P : ℝ)
        let l := Real.log (12 * n * (n + 1) / τ)
        let ρ := τ / (3 * (n : ℝ) ^ 2 * l)
        ‖∑ x ∈ Finset.Icc 1 P, eC (m * ∑ j ∈ Finset.Icc 1 (n + 1), α j * (x : ℝ) ^ j)‖ <
          (8 * n : ℝ) ^ (0.5 * n * l) * (m : ℝ) ^ (2 * ρ / τ) * (P : ℝ) ^ (1 - ρ) := by
  sorry

/-- Assembly of `KarLemma2` from the three range leaves. The denominator is compared with `P` and
then with `P^(r-1)`; those two comparisons exhaust every `q`, and `karTau` is the matching branch
of its definition in each case, so the leaf of the case at hand has exactly the goal's shape. No
other input is used, and `sorry` is not used. -/
theorem leaf_karLemma2_split : KarLemma2 := by
  intro n m P hn hm hP α r hr2 hr1 a q θ hgcd hq1 hqr hθ hαr
  by_cases hsmall : (q : ℝ) ≤ (P : ℝ)
  · simpa only [karTau, if_pos hsmall]
      using leaf_karLemma2_q_small n m P hn hm hP α r hr2 hr1 a q θ hgcd hq1 hqr hθ hαr hsmall
  · have hPq : (P : ℝ) < (q : ℝ) := lt_of_not_ge hsmall
    by_cases hunit : (q : ℝ) ≤ (P : ℝ) ^ (r - 1)
    · simpa only [karTau, if_neg hsmall, if_pos hunit]
        using leaf_karLemma2_q_unit n m P hn hm hP α r hr2 hr1 a q θ hgcd hq1 hqr hθ hαr hPq hunit
    · have hlarge : (P : ℝ) ^ (r - 1) < (q : ℝ) := lt_of_not_ge hunit
      simpa only [karTau, if_neg hsmall, if_neg hunit]
        using leaf_karLemma2_q_large n m P hn hm hP α r hr2 hr1 a q θ hgcd hq1 hqr hθ hαr hPq hlarge

end LeanLab.ExceptionalSet.U1539.KaracubaSplit
