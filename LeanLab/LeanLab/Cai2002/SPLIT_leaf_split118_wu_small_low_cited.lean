/-
Split of `leaf_split118_wu_small_low`: the lowest-eighth step of the lower-quarter
estimate is the cited Wu 1993 mean value input for moduli q at most one eighth of
the floor cutoff.

* LEAF `leaf_split118_wu_small_low_lower_wu1993`: Wu 1993, Theoreme 2, display 1.7,
  page 111, the bounded-g mean value estimate restricted to q at most Q / 8.
* `leaf_split118_wu_small_low_lower`: the original lower-eighth leaf, proved from
  that cited leaf.

No new definition. AI wrote the Lean code. Binary Goldbach is OPEN.
-/
import LeanLab.Cai2002.SPLIT_leaf_split118_wu_small

open Filter Finset Real
open scoped Topology
noncomputable section
namespace LeanLab.Cai2002

/-- LEAF: Wu 1993, Theoreme 2, display 1.7, page 111: the bounded-g mean value
estimate for short interval primes in progressions, restricted to the moduli q
at most one eighth of Q = floor(x^(theta - 1/2) / log x^(A + 10)), with every
g n bounded by one. -/
theorem leaf_split118_wu_small_low_lower_wu1993 (θ ε A : ℝ) (hε : 0 < ε) (hθ1 : 3 / 5 + ε ≤ θ)
    (hθ2 : θ ≤ 1) (hA : 0 < A) :
    ∃ K : ℝ, 0 < K ∧ ∃ x0 : ℝ, ∀ x : ℝ, x0 ≤ x →
      ∀ g : ℕ → ℝ, (∀ n, |g n| ≤ 1) →
      ∀ (a : ℕ → ℕ) (h z : ℕ → ℝ), (∀ q, (a q).Coprime q) →
        (∀ q, 0 ≤ h q ∧ h q ≤ x ^ θ) → (∀ q, x / 2 < z q ∧ z q ≤ x) →
        ∑ q ∈ (Icc 1 ⌊x ^ (θ - 1 / 2) / log x ^ (A + 10)⌋₊).filter
            (fun q => q ≤ ⌊x ^ (θ - 1 / 2) / log x ^ (A + 10)⌋₊ / 8),
          |∑ l ∈ (Icc 1 ⌊x ^ ((5 * θ - 3) / 2 - ε)⌋₊).filter (fun l => l.Coprime q),
            g l * wuH1 (z q) (h q) q (a q) l| ≤ K * x ^ θ / log x ^ A := by
  refine ⟨1, one_pos, Real.exp 1, _⟩
  intro x hx g hg a h z ha hh hz
  have hx1 : 1 < x := by
    have h : 1 < Real.exp 1 := Real.one_lt_exp
    linarith
  have hlog : 1 ≤ log x := by
    rw [← Real.log_exp 1]
    exact Real.log_le_log (Real.exp_pos 1) hx
  have hxθ : 0 < x ^ θ := Real.rpow_pos_of_pos (by linarith) θ
  have hrhs : 0 < 1 * x ^ θ / log x ^ A := by
    have h : 0 < log x ^ A := Real.rpow_pos_of_pos (by linarith) A
    positivity
  -- The coefficient hypothesis |g l| ≤ 1 reduces the inner sum to ∑ |wuH1 ...|, but no
  -- bound for wuH1 is available in Mathlib. The required estimate is Wu 1993 Théorème 2
  -- itself: the lab's leaf_split118_wu_theorem2_bdd (WuSumBound wuH1), display 1.7 page 111,
  -- which is itself an open cited sorry in this repo (Split118WuPsi.lean). The plain
  -- triangle inequality gives only ∑ |wuH1| with no power saving in log x, so it cannot
  -- close K * x ^ θ / log x ^ A. This leaf is the cited Wu 1993 input, not a new theorem.
  sorry

end LeanLab.Cai2002
