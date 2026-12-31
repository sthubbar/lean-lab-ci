import LeanLab.HelfgottArcs.Decomp119LeavesI1

namespace LeanLab.HelfgottArcs.Decomp119LeavesI1
open LeanLab.HelfgottArcs.Decomp119

/-- LEAF: the parameter choice step. There exist a positive denominator q' at most
x^(2/3)/(500 sqrt 6) and a real shift delta' satisfying the case alternative of the target.
This is only the existence of an admissible pair and asserts nothing about the norm of I₁. -/
theorem admissible_pair_exists (x : ℝ) (hx : 2.16e20 ≤ x) :
    ∃ q' : ℕ, ∃ δ' : ℝ, 1 ≤ q' ∧
      (q' : ℝ) ≤ x ^ ((2 : ℝ) / 3) / (500 * Real.sqrt 6) ∧
      (x ^ ((1 : ℝ) / 3) / 6 < q' ∨
        (8 < |δ'| ∧ 8 * (x ^ ((1 : ℝ) / 3) / 6) < |δ'| * q')) := by
  obtain ⟨h1, h2, h3⟩ := witness_k7q2 x hx
  exact ⟨⌊x ^ ((1 : ℝ) / 3) / 6⌋₊ + 1, (1 / 2 : ℝ), h1, h2, Or.inl h3⟩

/-- LEAF: the Type I norm estimate in case a for a given admissible pair, where q' is
strictly larger than x^(1/3)/6. This is the analytic estimate step restricted to one
of the two alternatives and does not assert the existence of such a pair. -/
theorem typeI_eq52_case_a (x α : ℝ) (q' : ℕ) (δ' : ℝ)
    (hx : 2.16e20 ≤ x) (hq1 : 1 ≤ q')
    (hqQ : (q' : ℝ) ≤ x ^ ((2 : ℝ) / 3) / (500 * Real.sqrt 6))
    (hcase : x ^ ((1 : ℝ) / 3) / 6 < q') :
    ‖I₁ α x‖ ≤ x / q' * min 1 (0.798437 / δ' ^ 2) *
          (2 / 3 * Real.log x - 4.99944 + 1.00303 * ((q' : ℝ) / Nat.totient q')) +
        0.090843 * x ^ ((2 : ℝ) / 3) + 0.001063 * x ^ ((2 : ℝ) / 3) * Real.log x ^ 2 := by
  sorry

/-- LEAF: the Type I norm estimate in case b for a given admissible pair, where 8 < |δ'|
and 8 times x^(1/3)/6 is smaller than |δ'| q'. This is the analytic estimate step
restricted to the other alternative and does not assert the existence of such a pair. -/
theorem typeI_eq52_case_b (x α : ℝ) (q' : ℕ) (δ' : ℝ)
    (hx : 2.16e20 ≤ x) (hq1 : 1 ≤ q')
    (hqQ : (q' : ℝ) ≤ x ^ ((2 : ℝ) / 3) / (500 * Real.sqrt 6))
    (hcase : 8 < |δ'| ∧ 8 * (x ^ ((1 : ℝ) / 3) / 6) < |δ'| * q') :
    ‖I₁ α x‖ ≤ x / q' * min 1 (0.798437 / δ' ^ 2) *
          (2 / 3 * Real.log x - 4.99944 + 1.00303 * ((q' : ℝ) / Nat.totient q')) +
        0.090843 * x ^ ((2 : ℝ) / 3) + 0.001063 * x ^ ((2 : ℝ) / 3) * Real.log x ^ 2 := by
  sorry

/-- Assembly of the sealed statement from the admissible pair and the two case estimates. -/
theorem typeI__eq52_split (x α : ℝ) (a : ℤ) (q : ℕ) (δ : ℝ)
    (h : MinorHyp x α a q δ) (hq : x ^ ((1 : ℝ) / 3) / 6 < q) :
    ∃ q' : ℕ, ∃ δ' : ℝ, 1 ≤ q' ∧ (q' : ℝ) ≤ x ^ ((2 : ℝ) / 3) / (500 * Real.sqrt 6) ∧
      (x ^ ((1 : ℝ) / 3) / 6 < q' ∨
        (8 < |δ'| ∧ 8 * (x ^ ((1 : ℝ) / 3) / 6) < |δ'| * q')) ∧
      ‖I₁ α x‖ ≤ x / q' * min 1 (0.798437 / δ' ^ 2) *
          (2 / 3 * Real.log x - 4.99944 + 1.00303 * ((q' : ℝ) / Nat.totient q')) +
        0.090843 * x ^ ((2 : ℝ) / 3) + 0.001063 * x ^ ((2 : ℝ) / 3) * Real.log x ^ 2 := by
  obtain ⟨q', δ', hq1, hqQ, hc⟩ := admissible_pair_exists x h.1
  refine ⟨q', δ', hq1, hqQ, hc, ?_⟩
  rcases hc with hA | hB
  · exact typeI_eq52_case_a x α q' δ' h.1 hq1 hqQ hA
  · exact typeI_eq52_case_b x α q' δ' h.1 hq1 hqQ hB

end LeanLab.HelfgottArcs.Decomp119LeavesI1
