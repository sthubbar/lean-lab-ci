import LeanLab.HelfgottMajor.Decomp526a

/-!
Signed interval counts from the cumulative count in Part IV page 431.
At the two radii the error terms add. The mean term is differenced.
AI wrote the Lean code. Binary Goldbach is open.
-/

namespace LeanLab.HelfgottMajor
open Set ZeroCount1623

/-- The multiplicity sum for minus b at most the ordinate below minus a
differs from the mean increment by at most the sum of the two endpoint errors.
The cited input is the book count for the inverse character. -/
theorem negative_window_count_error_of_book_count {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) {a b T : ℝ} (ha : 1 ≤ a) (hab : a ≤ b) (hbT : b ≤ T)
    (hbook : ∀ t : ℝ, 1 ≤ t → |bookCount χ⁻¹ t - bookMain q t| ≤ bookError q t) :
    |(∑' z : ZeroIdx χ T, Set.indicator {z | -b ≤ z.val.im ∧ z.val.im < -a}
      (fun z => (mult χ z.val : ℝ)) z) - (bookMain q b - bookMain q a)| ≤
      bookError q b + bookError q a := by
  classical
  let W (t : ℝ) := (stripZeros_finite χ t).toFinset.filter (fun z => 0 ≤ -z.im)
  let weight (z : ℂ) := if -z.im = 0 then (mult χ z : ℝ) / 2 else (mult χ z : ℝ)
  let N (t : ℝ) := ∑ z ∈ W t, weight z
  have herr (t : ℝ) (ht : 1 ≤ t) : |N t - bookMain q t| ≤ bookError q t := by
    simpa [N, W, weight, neg_one_mul] using
      Decomp526a.signed_finite_count_bound χ t (-1) ht (Or.inr rfl)
        (by simpa only [ite_eq_right (by norm_num : (-1 : ℝ) ≠ 1)] using hbook)
  have hcut (t : ℝ) (ht : t ≤ T) : N t =
      ∑ z ∈ W T, if -z.im ≤ t then weight z else 0 := by
    simpa [N, W, neg_one_mul] using
      (Decomp526a.signed_strip_cutoff_sum χ weight T t (-1) ht (Or.inr rfl)).symm
  have heq : (∑' z : ZeroIdx χ T, Set.indicator {z | -b ≤ z.val.im ∧ z.val.im < -a}
      (fun z => (mult χ z.val : ℝ)) z) = N b - N a := by
    let F (z : ℂ) := if -b ≤ z.im ∧ z.im < -a then (mult χ z : ℝ) else 0
    have hrep : (∑' z : ZeroIdx χ T, Set.indicator {z | -b ≤ z.val.im ∧ z.val.im < -a}
        (fun z => (mult χ z.val : ℝ)) z) = ∑' z : ZeroIdx χ T, F z.val := by
      apply tsum_congr
      intro z
      by_cases h : -b ≤ z.val.im ∧ z.val.im < -a <;> simp [Set.indicator, F, h]
    rw [hrep, tsum_zeroIdx, hcut b hbT, hcut a (hab.trans hbT), ← Finset.sum_sub_distrib]
    dsimp only [F]
    dsimp only [W]
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro z _
    by_cases hneg : 0 ≤ -z.im
    · rw [ite_eq_left hneg]
      by_cases hza : -z.im ≤ a
      · simp [hza, hza.trans hab, show ¬ z.im < -a by linarith]
      · by_cases hzb : -z.im ≤ b
        · have hw : -b ≤ z.im ∧ z.im < -a := ⟨by linarith, by linarith⟩
          simp [hw, hza, hzb, weight, show z.im ≠ 0 by linarith]
        · simp [hza, hzb, show ¬ -b ≤ z.im by linarith]
    · simp [hneg, show ¬ z.im < -a by linarith]
  rw [heq]
  have hdiff : N b - N a - (bookMain q b - bookMain q a) =
      (N b - bookMain q b) - (N a - bookMain q a) := by ring
  rw [hdiff]
  exact (abs_sub _ _).trans (add_le_add (herr b (ha.trans hab)) (herr a ha))

end LeanLab.HelfgottMajor
