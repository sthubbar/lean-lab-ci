/-
Split of the HARD LEAF `leaf118TwoH_prime_sum`, Split118SieveTwoHuxley.lean, P0044, Cai 2002,
pages 603 to 604, display 4.13: the double prime sum over e = p1 p2 in E of
N^theta / (e log((N - N^theta)/e)) against the integral of log(2.29 - 3.29/(s + 1))/s from
2.29 to 10. ROUTE BURST burst-20261210, session S3, KEEP GOING on target Cai2002.

With p1 = N^alpha and p2 = N^beta, E is 1/11 <= alpha < 1/3.29, 1/3.29 <= beta < (1 - alpha)/2,
and the prime number theorem turns the sum into N^theta / log N times the double integral
J = integral over alpha in [1/11, 1/3.29] of the integral over beta in [1/3.29, (1 - alpha)/2] of
1 / (alpha beta (1 - alpha - beta)). The split follows the two steps of the paper:

* LEAF `leaf118TwoPS_pnt_double_sum`, class HARD, cited PNT: the prime sum is at most
  (J + delta) N^theta / log N for N large, by partial summation in p2 and in p1 with
  pi(t) = li(t) + O(t / log^2 t), and log((N - N^theta)/e) = log(N/e) + o(1).
* LEAF `leaf118TwoPS_integral_eval`, class MEDIUM, calculus: J equals the integral of display
  4.13. The inner integral is log(3.29 (1 - alpha) - 1)/(1 - alpha) by the partial fractions
  1/(beta (c - beta)) = (1/c)(1/beta + 1/(c - beta)), c = 1 - alpha; then s = (1 - alpha)/alpha
  maps [1/11, 1/3.29] onto [2.29, 10] with d alpha / (alpha (1 - alpha)) = - ds / s and
  3.29 s/(s + 1) - 1 = 2.29 - 3.29/(s + 1).
* PROVED `leaf118TwoH_prime_sum_of_split`: the exact statement of `leaf118TwoH_prime_sum`.

No new definition. AI wrote the Lean code. Binary Goldbach is OPEN.
-/
import LeanLab.Cai2002.Split118SieveTwoHuxley

open Finset Real
noncomputable section
namespace LeanLab.Cai2002

/-- LEAF: Cai 2002 pages 603 to 604, display 4.13, the prime number theorem step: for every
delta > 0 and N large, the sum over e = p1 p2 in E of N^theta / (e log((N - N^theta)/e)),
theta = 0.95, is at most (J + delta) N^theta / log N, J the double integral over
1/11 <= alpha <= 1/3.29, 1/3.29 <= beta <= (1 - alpha)/2 of 1/(alpha beta (1 - alpha - beta)).
Partial summation in p2 and then in p1 with the prime number theorem
pi(t) = li(t) + O(t / log^2 t); the coprimality to N only removes terms, and
log((N - N^theta)/e) = log(N/e) + O(N^(theta - 1)). Class HARD, cited PNT input. -/
theorem leaf118TwoPS_pnt_double_sum (δ : ℝ) (hδ : 0 < δ) :
    ∃ N0 : ℕ, ∀ N : ℕ, N0 ≤ N →
      ∑ e ∈ caiE118Two N, (N : ℝ) ^ (0.95 : ℝ) /
          ((e : ℝ) * Real.log (((N : ℝ) - (N : ℝ) ^ (0.95 : ℝ)) / e)) ≤
        ((∫ α in (1 / 11 : ℝ)..(1 / 3.29), ∫ β in (1 / 3.29 : ℝ)..((1 - α) / 2),
            1 / (α * β * (1 - α - β))) + δ) *
          ((N : ℝ) ^ (0.95 : ℝ) / Real.log N) := by
  sorry

/-- LEAF: Cai 2002 page 604, display 4.13, the evaluation of the double integral: the integral
over alpha in [1/11, 1/3.29] of the integral over beta in [1/3.29, (1 - alpha)/2] of
1/(alpha beta (1 - alpha - beta)) equals the integral of log(2.29 - 3.29/(s + 1))/s from 2.29
to 10. Inner integral by partial fractions in beta, equal to log(3.29 (1 - alpha) - 1)/(1 - alpha)
over alpha; outer by s = (1 - alpha)/alpha. Class MEDIUM. -/
theorem leaf118TwoPS_integral_eval :
    (∫ α in (1 / 11 : ℝ)..(1 / 3.29), ∫ β in (1 / 3.29 : ℝ)..((1 - α) / 2),
        1 / (α * β * (1 - α - β))) =
      ∫ s in (2.29 : ℝ)..10, Real.log (2.29 - 3.29 / (s + 1)) / s := by
  sorry

/-- The exact statement of `leaf118TwoH_prime_sum` from the two LEAFs of this file, by
rewriting the double integral with `leaf118TwoPS_integral_eval`. CONDITIONAL ON both. -/
theorem leaf118TwoH_prime_sum_of_split : type_of% @leaf118TwoH_prime_sum := by
  intro δ hδ
  obtain ⟨N0, h⟩ := leaf118TwoPS_pnt_double_sum δ hδ
  refine ⟨N0, fun N hN => ?_⟩
  have := h N hN
  rwa [leaf118TwoPS_integral_eval] at this

#print axioms leaf118TwoH_prime_sum_of_split

end LeanLab.Cai2002
