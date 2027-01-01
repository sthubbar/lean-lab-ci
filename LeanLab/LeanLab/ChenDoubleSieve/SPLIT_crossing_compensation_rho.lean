import LeanLab.ChenDoubleSieve.Feed1122_S120_rho_compensation

/-!
Split of the rho compensation leaf into a finite split of the crossing defect
at the one quarter power of N and two band estimates for the resulting parts.
The first band is paid by the S3 raising surplus; the second band is paid by the
rho tail pair reserve and the S4 reserve. Both bands keep an explicit power error.
AI wrote the Lean code. Binary Goldbach is open.
-/

noncomputable section
open Real Finset
open scoped Classical
namespace LeanLab.ChenDoubleSieve.Task315.Feed1122S120
open Task275 Task347
open Wu41 (S PS)

/-- LEAF: the finite split step. The crossing defect is cut by the filter on the
first prime being below the one quarter power of N, so it equals the sum of the
below one quarter part and its complement, both carrying the same summand. One
identity for every natural N. -/
theorem crossingDefect_split_at_rho (N : ℕ) :
    crossingDefect N =
      ((∑ q ∈ (crossingPairs N).filter (fun q => (q.1 : ℝ) < (N : ℝ) ^ (1 / 4 : ℝ)),
    if (q.2 : ℝ) < (N : ℝ) ^ sigma1 then
      S (primeSequence N) (q.1 * q.2) (N * q.1 * q.2) ((N : ℝ) ^ sigma1)
    else 0 : ℕ) : ℝ) +
      ((∑ q ∈ (crossingPairs N).filter (fun q => ¬ (q.1 : ℝ) < (N : ℝ) ^ (1 / 4 : ℝ)),
    if (q.2 : ℝ) < (N : ℝ) ^ sigma1 then
      S (primeSequence N) (q.1 * q.2) (N * q.1 * q.2) ((N : ℝ) ^ sigma1)
    else 0 : ℕ) : ℝ) := by
  unfold crossingDefect
  have h := Finset.sum_filter_add_sum_filter_not (crossingPairs N)
    (fun q : ℕ × ℕ => (q.1 : ℝ) < (N : ℝ) ^ (1 / 4 : ℝ))
    (fun q => if (q.2 : ℝ) < (N : ℝ) ^ sigma1 then
      S (primeSequence N) (q.1 * q.2) (N * q.1 * q.2) ((N : ℝ) ^ sigma1)
    else 0)
  rw [← h, Nat.cast_add]

/-- LEAF: the low first prime band of the crossing defect. On the part of the
crossing pairs whose first prime is below the one quarter power of N, the defect
count is bounded by the S3 raising surplus reserve, namely exemptUpsilon10 plus
tripleTerms 2 minus S3 at kappa two and sigma two, up to C times N to eleven
twelfths. One eventual estimate for even N. -/
theorem crossingDefect_low_p_le_s3_surplus :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ N0 : ℕ,
      ∀ N : ℕ, Even N → N0 ≤ N →
        ((∑ q ∈ (crossingPairs N).filter (fun q => (q.1 : ℝ) < (N : ℝ) ^ (1 / 4 : ℝ)),
    if (q.2 : ℝ) < (N : ℝ) ^ sigma1 then
      S (primeSequence N) (q.1 * q.2) (N * q.1 * q.2) ((N : ℝ) ^ sigma1)
    else 0 : ℕ) : ℝ) ≤
          (exemptUpsilon10 N + tripleTerms N 2 -
          (Wu08.S₃ (primeSequence N) N ((N : ℝ) ^ kappa2) ((N : ℝ) ^ sigma2) : ℝ)) +
          C * ((N : ℝ) ^ (11 / 12 : ℝ)) := by
  sorry

/-- LEAF: the high first prime band of the crossing defect. On the part of the
crossing pairs whose first prime is at least the one quarter power of N, the
defect count is bounded by the rho tail pair reserve, namely the crossing pair sum
at lowerCrossingPairs minus the one quarter cutoff pair sum, plus the S4 reserve,
up to C times N to eleven twelfths. One eventual estimate for even N. -/
theorem crossingDefect_high_p_le_pair_s4 :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ N0 : ℕ,
      ∀ N : ℕ, Even N → N0 ≤ N →
        ((∑ q ∈ (crossingPairs N).filter (fun q => ¬ (q.1 : ℝ) < (N : ℝ) ^ (1 / 4 : ℝ)),
    if (q.2 : ℝ) < (N : ℝ) ^ sigma1 then
      S (primeSequence N) (q.1 * q.2) (N * q.1 * q.2) ((N : ℝ) ^ sigma1)
    else 0 : ℕ) : ℝ) ≤
          (((∑ q ∈ lowerCrossingPairs N, S (primeSequence N) (q.1 * q.2) N q.1) : ℝ) -
          ((∑ q ∈ Wu08Sum.P2 N (fun p q => (N : ℝ) ^ kappa1 ≤ p ∧
              (p : ℝ) < (N : ℝ) ^ kappa2 ∧ (N : ℝ) ^ kappa2 ≤ q ∧
              (q : ℝ) < (N : ℝ) ^ (1 / 4 : ℝ)),
            S (primeSequence N) (q.1 * q.2) N q.1 : ℕ) : ℝ)) +
          (Wu08.S₄ (primeSequence N) N ((N : ℝ) ^ kappa2) ((N : ℝ) ^ sigma2) : ℝ) +
          C * ((N : ℝ) ^ (11 / 12 : ℝ)) := by
  sorry

/-- Assembly of the two band estimates using the finite rho split of the crossing
defect and the target statement unchanged. -/
theorem crossing_compensation_rho_split : ∃ C : ℝ, 0 ≤ C ∧ ∃ N0 : ℕ,
    ∀ N : ℕ, Even N → N0 ≤ N →
      crossingDefect N ≤
        (((∑ q ∈ lowerCrossingPairs N, S (primeSequence N) (q.1 * q.2) N q.1) : ℝ) -
          ((∑ q ∈ Wu08Sum.P2 N (fun p q => (N : ℝ) ^ kappa1 ≤ p ∧
              (p : ℝ) < (N : ℝ) ^ kappa2 ∧ (N : ℝ) ^ kappa2 ≤ q ∧
              (q : ℝ) < (N : ℝ) ^ (1 / 4 : ℝ)),
            S (primeSequence N) (q.1 * q.2) N q.1 : ℕ) : ℝ)) +
        (exemptUpsilon10 N + tripleTerms N 2 -
          (Wu08.S₃ (primeSequence N) N ((N : ℝ) ^ kappa2) ((N : ℝ) ^ sigma2) : ℝ)) +
        (Wu08.S₄ (primeSequence N) N ((N : ℝ) ^ kappa2) ((N : ℝ) ^ sigma2) : ℝ) +
        C * (N : ℝ) ^ (11 / 12 : ℝ) := by
  obtain ⟨C1, hC1, N1, hN1⟩ := crossingDefect_low_p_le_s3_surplus
  obtain ⟨C2, hC2, N2, hN2⟩ := crossingDefect_high_p_le_pair_s4
  refine ⟨C1 + C2, add_nonneg hC1 hC2, max N1 N2, ?_⟩
  intro N hEven hN
  have hN1' : N1 ≤ N := le_trans (le_max_left _ _) hN
  have hN2' : N2 ≤ N := le_trans (le_max_right _ _) hN
  have h1 := hN1 N hEven hN1'
  have h2 := hN2 N hEven hN2'
  have hid := crossingDefect_split_at_rho N
  have hsum : ((∑ q ∈ (crossingPairs N).filter (fun q => (q.1 : ℝ) < (N : ℝ) ^ (1 / 4 : ℝ)),
    if (q.2 : ℝ) < (N : ℝ) ^ sigma1 then
      S (primeSequence N) (q.1 * q.2) (N * q.1 * q.2) ((N : ℝ) ^ sigma1)
    else 0 : ℕ) : ℝ) +
      ((∑ q ∈ (crossingPairs N).filter (fun q => ¬ (q.1 : ℝ) < (N : ℝ) ^ (1 / 4 : ℝ)),
    if (q.2 : ℝ) < (N : ℝ) ^ sigma1 then
      S (primeSequence N) (q.1 * q.2) (N * q.1 * q.2) ((N : ℝ) ^ sigma1)
    else 0 : ℕ) : ℝ) ≤
      ((exemptUpsilon10 N + tripleTerms N 2 -
          (Wu08.S₃ (primeSequence N) N ((N : ℝ) ^ kappa2) ((N : ℝ) ^ sigma2) : ℝ)) +
          C1 * ((N : ℝ) ^ (11 / 12 : ℝ))) +
        ((((∑ q ∈ lowerCrossingPairs N, S (primeSequence N) (q.1 * q.2) N q.1) : ℝ) -
          ((∑ q ∈ Wu08Sum.P2 N (fun p q => (N : ℝ) ^ kappa1 ≤ p ∧
              (p : ℝ) < (N : ℝ) ^ kappa2 ∧ (N : ℝ) ^ kappa2 ≤ q ∧
              (q : ℝ) < (N : ℝ) ^ (1 / 4 : ℝ)),
            S (primeSequence N) (q.1 * q.2) N q.1 : ℕ) : ℝ)) +
          (Wu08.S₄ (primeSequence N) N ((N : ℝ) ^ kappa2) ((N : ℝ) ^ sigma2) : ℝ) +
          C2 * ((N : ℝ) ^ (11 / 12 : ℝ))) := add_le_add h1 h2
  have hrew : ((exemptUpsilon10 N + tripleTerms N 2 -
          (Wu08.S₃ (primeSequence N) N ((N : ℝ) ^ kappa2) ((N : ℝ) ^ sigma2) : ℝ)) +
          C1 * ((N : ℝ) ^ (11 / 12 : ℝ))) +
        ((((∑ q ∈ lowerCrossingPairs N, S (primeSequence N) (q.1 * q.2) N q.1) : ℝ) -
          ((∑ q ∈ Wu08Sum.P2 N (fun p q => (N : ℝ) ^ kappa1 ≤ p ∧
              (p : ℝ) < (N : ℝ) ^ kappa2 ∧ (N : ℝ) ^ kappa2 ≤ q ∧
              (q : ℝ) < (N : ℝ) ^ (1 / 4 : ℝ)),
            S (primeSequence N) (q.1 * q.2) N q.1 : ℕ) : ℝ)) +
          (Wu08.S₄ (primeSequence N) N ((N : ℝ) ^ kappa2) ((N : ℝ) ^ sigma2) : ℝ) +
          C2 * ((N : ℝ) ^ (11 / 12 : ℝ))) = (((∑ q ∈ lowerCrossingPairs N, S (primeSequence N) (q.1 * q.2) N q.1) : ℝ) -
          ((∑ q ∈ Wu08Sum.P2 N (fun p q => (N : ℝ) ^ kappa1 ≤ p ∧
              (p : ℝ) < (N : ℝ) ^ kappa2 ∧ (N : ℝ) ^ kappa2 ≤ q ∧
              (q : ℝ) < (N : ℝ) ^ (1 / 4 : ℝ)),
            S (primeSequence N) (q.1 * q.2) N q.1 : ℕ) : ℝ)) + (exemptUpsilon10 N + tripleTerms N 2 -
          (Wu08.S₃ (primeSequence N) N ((N : ℝ) ^ kappa2) ((N : ℝ) ^ sigma2) : ℝ)) + (Wu08.S₄ (primeSequence N) N ((N : ℝ) ^ kappa2) ((N : ℝ) ^ sigma2) : ℝ) +
        (C1 + C2) * ((N : ℝ) ^ (11 / 12 : ℝ)) := by ring
  rw [hid]
  exact hsum.trans (le_of_eq hrew)
end LeanLab.ChenDoubleSieve.Task315.Feed1122S120
