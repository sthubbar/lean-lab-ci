/-
Split of `leaf118_sieve_three`, Decomp118.lean, Y. C. Cai, Chen's Theorem with small primes,
Acta Math. Sin. 18 (2002), page 604 display 4.15: S3 N 0.95 is at most 0.1564 times
C N N^0.95 / log N ^ 2 for every large even N.
ROUTE BURST burst-20261207, session S3, unit S3-02.

Cai proves display 4.15 by the switching argument of displays 4.8 to 4.13. The pieces, with
where each lives in the lab:
* switching, the S3 count to the prime values of the closed all large switched sequence:
  `sieve_three_closed337`, Decomp337c.lean, PROVED;
* the linear sieve upper bound for that switched sequence with level of distribution given
  by Wu's mean value theorem, Cai Lemma 4 on page 599 used as in display 4.12:
  `leaf337_three_switching_cond`, MainConditional.lean, sorry free, CONDITIONAL ON BJS
  Theorem 6 and the uniform Wu input;
* BJS Theorem 6, the explicit linear sieve: the existing `leaf306_theorem6`, Decomp306a.lean,
  already assembled from the LEAF theorems of Split306Theorem6.lean, held by group cai306;
* the uniform Wu input from Wu 1993 Theoreme 2 display 1.7 in its bounded coefficient form:
  `wuUniform_of_wuTheorem2Bdd`, Prep1121WuBounded.lean, PROVED from that form;
* the prime pair sum to its integral: `leaf337_three_pair_sum`, Decomp337c.lean, PROVED;
* the integral constant 0.15635 of display 4.15: `eq415_margin118`, Decomp118.lean, PROVED.

The one new LEAF is Wu 1993 Theoreme 2 display 1.7 for coefficients bounded by one, the
literal cited result behind Cai Lemma 4. It is a cited wall: its proof is the whole of
Wu 1993 sections 2 to 4, so it is left as one LEAF HARD. `wuTheorem2Bdd_of_wuTheorem2` in
Prep1121WuBounded.lean shows it follows from Wu's general statement `WuTheorem2Stmt`.

The assembly `leaf118_sieve_three_of_split` states the exact `leaf118_sieve_three` statement
and is proved from these pieces. It cannot be called from Decomp118.lean, which sits below
the switching files in the import order; the split is checked here.

AI wrote the Lean code. Binary Goldbach is OPEN; Cai 2002 is a Chen type theorem.
-/
import LeanLab.Cai2002.Prep1121WuBounded

open Filter Finset Real
open scoped Topology
noncomputable section
namespace LeanLab.Cai2002

/-- LEAF: Cai 2002 page 599 Lemma 4, used at page 603 display 4.12 and for display 4.15,
quoted by Cai from Wu 1993, Quart. J. Math. 44, pages 109 to 128, Theoreme 2 display 1.7
on page 111, here for real coefficients g with every |g n| at most one. Class HARD,
a CITED wall: proving it means formalizing Wu's mean value estimate for short interval
primes in progressions, sections 2 to 4 of Wu 1993. The statement is the inline hypothesis
of `wuUniform_of_wuTheorem2Bdd` word for word, and `wuTheorem2Bdd_of_wuTheorem2` derives it
from the general form `WuTheorem2Stmt`. -/
theorem leaf_split118_wu_theorem2_bdd :
    ∀ θ ε A : ℝ, 0 < ε → 3 / 5 + ε ≤ θ → θ ≤ 1 → 0 < A →
      ∃ B : ℝ, 0 < B ∧ ∃ K : ℝ, 0 < K ∧ ∃ x0 : ℝ, ∀ x : ℝ, x0 ≤ x →
      ∀ g : ℕ → ℝ, (∀ n, |g n| ≤ 1) →
      ∀ (a : ℕ → ℕ) (h z : ℕ → ℝ), (∀ q, (a q).Coprime q) →
        (∀ q, 0 ≤ h q ∧ h q ≤ x ^ θ) → (∀ q, x / 2 < z q ∧ z q ≤ x) →
        ∑ q ∈ Icc 1 ⌊x ^ (θ - 1 / 2) / log x ^ B⌋₊,
          |∑ l ∈ (Icc 1 ⌊x ^ ((5 * θ - 3) / 2 - ε)⌋₊).filter (fun l => l.Coprime q),
            g l * wuH1 (z q) (h q) q (a q) l| ≤ K * x ^ θ / log x ^ A := by
  sorry

/-- Cai page 599 Lemma 4 in the uniform form used for display 4.15, with θ = 0.95, uniform
in N and in every product support E below N^(2/3). PROVED from the LEAF
`leaf_split118_wu_theorem2_bdd` through `wuUniform_of_wuTheorem2Bdd`. -/
theorem split118_three_wu_uniform :
    ∀ A : ℝ, 0 < A →
      ∃ B : ℝ, 0 < B ∧ ∃ K : ℝ, 0 < K ∧ ∃ N0 : ℕ, ∀ N : ℕ, N0 ≤ N → ∀ E : Finset ℕ,
        (∀ e ∈ E, 0 < e ∧ (e : ℝ) < (N : ℝ) ^ (2 / 3 : ℝ)) →
        (∑ d ∈ (Icc 1 ⌊sw2Level337 N B⌋₊).filter (fun d => N.Coprime d), swWu337 N d E) ≤
          K * (N : ℝ) ^ (0.95 : ℝ) / log N ^ A :=
  wuUniform_of_wuTheorem2Bdd leaf_split118_wu_theorem2_bdd

/-- Page 604 display 4.15, its first inequality: the linear sieve upper bound for the closed
all large switched sequence, with the level of distribution of display 4.9 supplied by the
uniform Wu input, gives the weighted prime pair sum plus any δ. CONDITIONAL ON
`leaf306_theorem6` and the LEAF `leaf_split118_wu_theorem2_bdd`. -/
theorem split118_three_switched_sieve :
    ∀ δ : ℝ, 0 < δ → ∃ N0 : ℕ, ∀ N : ℕ, Even N → N0 ≤ N →
      (((switchedClosedIndex337 N (switchedThreeE306 N)).filter
        (fun b => (N - b.1 * b.2).Prime)).card : ℝ) ≤ (sieveThreePairSum337 N + δ) *
        (C N * (N : ℝ) ^ (0.95 : ℝ) / log N ^ 2) :=
  leaf337_three_switching_cond leaf306_theorem6 split118_three_wu_uniform

/-- Page 604 display 4.15, the limit coefficient: the prime pair sum is eventually at most
0.15635 plus any δ, from the prime sum to integral limit `leaf337_three_pair_sum` and the
integral constant `eq415_margin118`. PROVED. -/
theorem split118_three_coefficient :
    ∀ δ : ℝ, 0 < δ → ∃ N0 : ℕ, ∀ N : ℕ, N0 ≤ N →
      sieveThreePairSum337 N ≤ 0.15635 + δ := by
  intro δ hδ
  obtain ⟨N0, h0⟩ := leaf337_three_pair_sum δ hδ
  refine ⟨N0, fun N hN => ?_⟩
  have hc : sieveThreeCoefficient337 ≤ 0.15635 := eq415_margin118
  have := h0 N hN
  linarith

/-- The exact statement of `leaf118_sieve_three`, Decomp118.lean, Cai page 604 display 4.15,
assembled from switching `sieve_three_closed337`, the switched sieve bound
`split118_three_switched_sieve` and the limit coefficient `split118_three_coefficient`.
No sorry in this body. CONDITIONAL ON `leaf306_theorem6` and the LEAF
`leaf_split118_wu_theorem2_bdd`. -/
theorem leaf118_sieve_three_of_split :
    ∃ N0 : ℕ, ∀ N : ℕ, Even N → N0 ≤ N →
      (S3 N 0.95 : ℝ) ≤
        0.1564 * (C N * (N : ℝ) ^ (0.95 : ℝ) / Real.log N ^ 2) := by
  obtain ⟨N0, h0⟩ := split118_three_switched_sieve 0.00001 (by norm_num)
  obtain ⟨N1, h1⟩ := split118_three_coefficient 0.00001 (by norm_num)
  refine ⟨max 2 (max N0 N1), fun N he hN => ?_⟩
  have h2 : 2 ≤ N := (le_max_left ..).trans hN
  have h0N : N0 ≤ N := (le_max_left N0 N1).trans ((le_max_right ..).trans hN)
  have h1N : N1 ≤ N := (le_max_right N0 N1).trans ((le_max_right ..).trans hN)
  apply (Nat.cast_le.mpr (sieve_three_closed337 N h2)).trans
  apply (h0 N he h0N).trans
  apply mul_le_mul_of_nonneg_right _ (leaf118_scale_pos N h2).le
  have := h1 N h1N
  linarith

#print axioms split118_three_wu_uniform
#print axioms split118_three_switched_sieve
#print axioms split118_three_coefficient
#print axioms leaf118_sieve_three_of_split

end LeanLab.Cai2002
