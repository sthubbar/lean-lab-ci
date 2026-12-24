/-
LEAF file for the principal part R1 of Wu 1993, Quart. J. Math. Oxford 44 (1993), 109 to 128,
display 3.3, page 117, split in Split118WuChar.lean as leaf_split118_wu_R1_principal.
Branch repair omos/fix-free-nv-8-task12027 moved the two open steps that the rejected free-nv-8
branch had inserted into Split118WuChar.lean out of that existing file and into the two LEAF
declarations below. Split118WuChar.lean keeps main's version of every statement and its two
pre-existing sorries. AI wrote the Lean code. Binary Goldbach is open.
-/
import LeanLab.Cai2002.Split118WuChar

open Finset Real
noncomputable section
namespace LeanLab.Cai2002

/-- LEAF: Wu 1993 display 3.3, page 117, the small-`h` trivial bound used in the proof of
`leaf_split118_wu_R1_principal`: for `x ≥ 2`, `θ > 0`, `1 ≤ q`, `1 ≤ l`, `0 ≤ h ≤ x ^ θ`,
`x / 2 < z ≤ x`, `|gq| ≤ 1`, the principal-character term satisfies
`|gq * wuE0 z h q l| ≤ 3 * (h / l + 1) * log x + h / l`, from the fact that the interval
`z < l n ≤ z + h` contains at most `h / l + 1` integers, each with von Mangoldt weight at
most `log x + log 2 ≤ 3 log x` for `x ≥ 2`. -/
theorem leaf_split118_wu_R1_trivial_bound :
    ∀ (θ : ℝ) (x : ℝ), 2 ≤ x → ∀ (q : ℕ), 1 ≤ q → ∀ (l : ℕ), 1 ≤ l → ∀ (h z : ℝ),
      0 ≤ h → h ≤ x ^ θ → x / 2 < z → z ≤ x → ∀ (gq : ℝ), |gq| ≤ 1 →
        |gq * wuE0 z h q l| ≤ 3 * (h / l + 1) * Real.log x + h / l := by
  sorry

/-- LEAF: Huxley's short-interval prime number theorem in the logarithmic saving form needed
by the large-`h` case of `leaf_split118_wu_R1_principal` (Wu 1993 display 3.3, page 117):
for every `C > 0` there are `K > 0` and `x0 > 0` with
`|ψ(T + Δ) - ψ(T) - Δ| ≤ K * Δ / (log T) ^ C` for `T ≥ x0` and `Δ > 0`, where
`ψ(T + Δ) - ψ(T)` is the von Mangoldt sum over `T < n ≤ T + Δ`. This is the analytic input
that the branch recorded as missing from Mathlib and from the lab. -/
theorem leaf_split118_wu_R1_huxley_short_interval :
    ∀ C : ℝ, 0 < C → ∃ K : ℝ, 0 < K ∧ ∃ x0 : ℝ, 0 < x0 ∧
      ∀ T Δ : ℝ, x0 ≤ T → 0 < Δ →
        |(∑ n ∈ Finset.Ioc ⌊T⌋₊ ⌊T + Δ⌋₊,
            (ArithmeticFunction.vonMangoldt n : ℝ)) - Δ| ≤
          K * Δ / (Real.log T) ^ C := by
  sorry

end LeanLab.Cai2002
