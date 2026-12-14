/-
Split of the HARD LEAF `leaf118TwoPS_pnt_double_sum`, Split118SieveTwoPrimeSum.lean, P0044,
Cai 2002 pages 603 to 604, display 4.13. ROUTE BURST burst-20261210, session S3, KEEP GOING on
target Cai2002, part p3 of claude/Cai2002-S3-b1210-ps.

The sum carries log((N - N^theta)/e) where the prime number theorem naturally gives log(N/e).
The split separates the elementary replacement of the logarithm from the analytic input:

* LEAF `leaf118TwoPNT_log_shift`, class EASY: for every delta' > 0 and N large, each term
  N^theta / (e log((N - N^theta)/e)) is at most (1 + delta') N^theta / (e log(N/e)) for e in E:
  log(N/e) >= log N / 3 since e < N^(2/3), and the two logarithms differ by
  -log(1 - N^(theta - 1)) <= 2 N^(theta - 1).
* LEAF `leaf118TwoPNT_mertens_double`, class HARD, cited PNT: the sum over e = p1 p2 in E of
  1/(e log(N/e)) is at most (J + delta)/log N, J the double integral of display 4.13 in the
  variables alpha = log p1/log N, beta = log p2/log N; partial summation in p2 and p1 with the
  prime number theorem.
* PROVED `leaf118TwoPS_pnt_double_sum_of_split`: the exact statement of
  `leaf118TwoPS_pnt_double_sum`, with delta' = min(1, delta/(4 (|J| + 1))) and delta/4 in the
  two LEAFs.

No new definition. AI wrote the Lean code. Binary Goldbach is OPEN.
-/
import LeanLab.Cai2002.Split118SieveTwoPrimeSum

open Finset Real
noncomputable section
namespace LeanLab.Cai2002

/-- LEAF: Cai 2002 page 604, display 4.13, the logarithm in the Li increment: for e = p1 p2 in E,
e < N^(2/3), so log(N/e) >= log N / 3, while log(N/e) - log((N - N^theta)/e) =
-log(1 - N^(theta - 1)) <= 2 N^(theta - 1), theta = 0.95; hence for every delta' > 0 and N large
each term with log((N - N^theta)/e) is at most 1 + delta' times the term with log(N/e).
Class EASY. -/
theorem leaf118TwoPNT_log_shift (δ' : ℝ) (hδ' : 0 < δ') :
    ∃ N0 : ℕ, ∀ N : ℕ, N0 ≤ N →
      ∑ e ∈ caiE118Two N, (N : ℝ) ^ (0.95 : ℝ) /
          ((e : ℝ) * Real.log (((N : ℝ) - (N : ℝ) ^ (0.95 : ℝ)) / e)) ≤
        (1 + δ') * ∑ e ∈ caiE118Two N, (N : ℝ) ^ (0.95 : ℝ) /
          ((e : ℝ) * Real.log ((N : ℝ) / e)) := by
  sorry

/-- LEAF: Cai 2002 pages 603 to 604, display 4.13, the prime number theorem step proper: for
every delta > 0 and N large, the sum over e = p1 p2 in E of 1/(e log(N/e)) is at most
(J + delta) / log N, J the double integral over 1/11 <= alpha <= 1/3.29,
1/3.29 <= beta <= (1 - alpha)/2 of 1/(alpha beta (1 - alpha - beta)), with p1 = N^alpha,
p2 = N^beta; partial summation in p2 and then in p1 with pi(t) = li(t) + O(t / log^2 t).
Class HARD, cited PNT input. -/
theorem leaf118TwoPNT_mertens_double (δ : ℝ) (hδ : 0 < δ) :
    ∃ N0 : ℕ, ∀ N : ℕ, N0 ≤ N →
      ∑ e ∈ caiE118Two N, (N : ℝ) ^ (0.95 : ℝ) / ((e : ℝ) * Real.log ((N : ℝ) / e)) ≤
        ((∫ α in (1 / 11 : ℝ)..(1 / 3.29), ∫ β in (1 / 3.29 : ℝ)..((1 - α) / 2),
            1 / (α * β * (1 - α - β))) + δ) *
          ((N : ℝ) ^ (0.95 : ℝ) / Real.log N) := by
  sorry

/-- The exact statement of `leaf118TwoPS_pnt_double_sum` from the two LEAFs of this file.
CONDITIONAL ON both. -/
theorem leaf118TwoPS_pnt_double_sum_of_split : type_of% @leaf118TwoPS_pnt_double_sum := by
  intro δ hδ
  set J := ∫ α in (1 / 11 : ℝ)..(1 / 3.29), ∫ β in (1 / 3.29 : ℝ)..((1 - α) / 2),
    1 / (α * β * (1 - α - β)) with hJ
  set δ1 := min 1 (δ / (4 * (|J| + 1))) with hδ1
  have hJ1 : 0 < |J| + 1 := by positivity
  have hδ1pos : 0 < δ1 := lt_min one_pos (by positivity)
  have hδ1le : δ1 ≤ δ / (4 * (|J| + 1)) := min_le_right _ _
  have hδ1one : δ1 ≤ 1 := min_le_left _ _
  obtain ⟨N1, h1⟩ := leaf118TwoPNT_log_shift δ1 hδ1pos
  obtain ⟨N2, h2⟩ := leaf118TwoPNT_mertens_double (δ / 4) (by positivity)
  refine ⟨max (max N1 N2) 2, fun N hN => ?_⟩
  have hN1 : N1 ≤ N := (le_max_left _ _).trans ((le_max_left _ _).trans hN)
  have hN2 : N2 ≤ N := (le_max_right _ _).trans ((le_max_left _ _).trans hN)
  have hN3 : 2 ≤ N := (le_max_right _ _).trans hN
  have hX : 0 ≤ (N : ℝ) ^ (0.95 : ℝ) / Real.log N :=
    div_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _)
      (Real.log_nonneg (by exact_mod_cast (show 1 ≤ N by omega)))
  have e1 := h1 N hN1
  have e2 := h2 N hN2
  have hc : (1 + δ1) * (J + δ / 4) ≤ J + δ := by
    have hA : δ1 * J ≤ δ1 * |J| := mul_le_mul_of_nonneg_left (le_abs_self J) hδ1pos.le
    have hB : δ1 * (|J| + 1) ≤ δ / 4 := by
      calc δ1 * (|J| + 1) ≤ δ / (4 * (|J| + 1)) * (|J| + 1) :=
            mul_le_mul_of_nonneg_right hδ1le hJ1.le
        _ = δ / 4 := by field_simp
    have hC : δ1 * (δ / 4) ≤ δ / 4 := by nlinarith
    nlinarith
  calc _ ≤ (1 + δ1) * ∑ e ∈ caiE118Two N, (N : ℝ) ^ (0.95 : ℝ) /
          ((e : ℝ) * Real.log ((N : ℝ) / e)) := e1
    _ ≤ (1 + δ1) * ((J + δ / 4) * ((N : ℝ) ^ (0.95 : ℝ) / Real.log N)) :=
        mul_le_mul_of_nonneg_left e2 (by linarith)
    _ = ((1 + δ1) * (J + δ / 4)) * ((N : ℝ) ^ (0.95 : ℝ) / Real.log N) := by ring
    _ ≤ (J + δ) * ((N : ℝ) ^ (0.95 : ℝ) / Real.log N) := mul_le_mul_of_nonneg_right hc hX

#print axioms leaf118TwoPS_pnt_double_sum_of_split

end LeanLab.Cai2002
